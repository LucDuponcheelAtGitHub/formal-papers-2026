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

public import Papers.arxiv_2605_08588.WordRAM.SparseLoops
public import CslibFrontier.Computability.WordRAM.Compile

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Section 4 Extension: Sparse Graphs (`SparseNWT`)

Formalizes the executable deterministic standard Word-RAM algorithm for **Sparse Graphs**
(Section 4, `main.tex:534-539`, [AYZ1997], [CL2009]):

* **`SparseNWT.code mm`**, **`SparseNWT.program mm`**: runs `parseAndShift`, `buildPartition`,
  `buildAdjH`, low-degree neighbor-pair enumeration `loopA` (one low-degree vertex, two high-degree
  neighbors), two-low-degree-vertex marking scan `loopB` (avoiding re-clearing `mark` via epochs
  `u + 1`), and `UnsignedNWT.code mm` on the induced high-degree subgraph (`|H| ≤ 2m/Δ`).
* **`theorem_sparse_wordRAM`**: solves `HasZeroTriangle G wt` on any `n`-vertex `m`-edge graph
  (`1 ≤ n`, threshold `1 ≤ Δ`) with weights `|wt v| ≤ W` in
  `≤ 900 * (n + m * Δ + mm.time (max 1 (2 * m / Δ)))` charged Word-RAM instructions.
* **`theorem_sparse_exponent_wordRAM`**, **`theorem_sparse_omega_two_wordRAM`**: under an
  exponent bound `mm.time s ≤ C * s^ω` (`ω ≥ 2`), choosing `Δ = ⌊m^((ω-1)/(ω+1))⌋₊` yields
  `O(n + m^{2ω/(ω+1)})` (and `O(m^{2ω/(ω+1)})` when `n ≤ 2m`), specializing at `ω = 2` to
  `O(n + m^{4/3})` (and `O(m^{4/3})` when `n ≤ 2m`).
* **`theorem_sparse_naive_witness`**: unconditional non-vacuity witness with `naiveSquareMMCallee`.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

namespace SparseNWT

private def copyToUNWT {r : ℕ} : Code .standard (totalRegs r) := ram[
  ⟪.op (.copy (unwtBank UnsignedNWT.rN) rH)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rAdj) rAdjH)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rWt) rWtH)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rTarget) rS)⟫;
  ⟪.op (.copy (unwtBank UnsignedNWT.rWork) rWorkH)⟫ ]

/-- Calls `UnsignedNWT.code mm` on the induced high-degree subgraph `H` (`h = |H| ≤ 2m/Δ`). -/
def callH {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) :=
  (copyToUNWT.seq ((UnsignedNWT.code mm).rename unwtBank)).seq
    (.branch (.lt rOut (unwtBank UnsignedNWT.rOut))
      (.op (.copy rOut (unwtBank UnsignedNWT.rOut))) (.op (.copy rOut rOut)))

/-- Complete Section 4 sparse-graph Word-RAM algorithm. -/
def code {r : ℕ} (mm : SquareMMCallee r) : Code .standard (totalRegs r) := ram[
  ⟪parseAndShift⟫;
  ⟪buildPartition⟫;
  ⟪buildAdjH⟫;
  ⟪loopA⟫;
  ⟪loopB⟫;
  ⟪callH mm⟫ ]

/-- Compiled flat Word-RAM program for Section 4 Sparse Graphs (`main.tex:534-539`). -/
def program {r : ℕ} (mm : SquareMMCallee r) : Program .standard (totalRegs r) :=
  (code mm).program rOut

private theorem hasTargetTriangle_shifted_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (wt : Fin n → ℤ) {B : ℕ} (hB : ∀ v, |wt v| ≤ B) :
    HasTargetTriangle G (shiftedWeight wt B) (3 * B) ↔ HasZeroTriangle G wt := by
  constructor
  · rintro ⟨x, y, z, h1, h2, h3, hsum⟩
    refine ⟨x, y, z, h1, h2, h3, ?_⟩
    have hx := shiftedWeight_eq_cast hB x
    have hy := shiftedWeight_eq_cast hB y
    have hz := shiftedWeight_eq_cast hB z
    have hsumZ : ((shiftedWeight wt B x : ℤ) + shiftedWeight wt B y + shiftedWeight wt B z) =
        (3 * B : ℕ) := by exact_mod_cast hsum
    omega
  · rintro ⟨x, y, z, h1, h2, h3, hsum⟩
    refine ⟨x, y, z, h1, h2, h3, ?_⟩
    have hx := shiftedWeight_eq_cast hB x
    have hy := shiftedWeight_eq_cast hB y
    have hz := shiftedWeight_eq_cast hB z
    have hsumZ : ((shiftedWeight wt B x + shiftedWeight wt B y + shiftedWeight wt B z : ℕ) : ℤ) =
        ((3 * B : ℕ) : ℤ) := by push_cast; omega
    exact Int.ofNat.inj hsumZ

private theorem exec_aux {r w n Δ W : ℕ} (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt : Fin n → ℤ)
    (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 mm.widthCoeff *
      Nat.clog 2 (4 * (n * n) + 15 * n + 2 * G.edgeFinset.card + 6 * W + Δ + 8) ≤ w) :
    let m := G.edgeFinset.card
    ∃ q : Data (totalRegs r),
      ExecWithin w (code mm) (Data.init (encodeSparseNWT n Δ G wt)) q
        (900 * (n + m * Δ + mm.time (max 1 (2 * m / Δ))) - 1) ∧
      q.regs rOut ≤ 1 ∧ (q.regs rOut = 1 ↔ HasZeroTriangle G wt) := by
  classical
  intro m
  let h := (hiVerts G Δ).length
  have hn_le_h : h ≤ n := (List.length_filter_le _ _).trans_eq List.length_finRange
  let X := 4 * (n * n) + 15 * n + 2 * m + 6 * W + Δ + 8
  have h2_le_w : 2 * Nat.clog 2 X ≤ w :=
    (Nat.mul_le_mul_right _ (le_max_left 2 mm.widthCoeff)).trans hw
  have hw_mm : mm.widthCoeff * Nat.clog 2 X ≤ w :=
    (Nat.mul_le_mul_right _ (le_max_right 2 mm.widthCoeff)).trans hw
  have hfit_X : Fits w X := fits_of_two_mul_clog_le h2_le_w (by
    have hX2 : 2 ≤ X := by omega
    calc X = 1 * X := (Nat.one_mul X).symm
      _ < X * X := Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hmem_le_X :
      4 + 6 * n + 2 * m + h * h + h + 7 * h + 3 * (h * h) + h + 2 ≤ X := by
    have hh2 : h * h ≤ n * n := Nat.mul_le_mul hn_le_h hn_le_h
    omega
  have hfit_mem :
      Fits w (4 + 6 * n + 2 * m + h * h + h + 7 * h + 3 * (h * h) + h + 2) :=
    hfit_X.of_le hmem_le_X
  have hfit_wt : Fits w (6 * W + 1) := hfit_X.of_le (by omega)
  have hfit_p1 : Fits w (4 + 7 * n + 2 * m + 2) := hfit_X.of_le (by omega)
  have hfit_p2 : Fits w (4 + 6 * n + 2 * m + n * n + n + 2) :=
    hfit_X.of_le (by have := Nat.mul_le_mul hn hn; omega)
  obtain ⟨u1, B, e1, hBW, hBall, u0, u1', uN, uM, uD, uE, uDeg, uOff, uNb, uWt, uIdx, uMk, uAH,
    uB, uS, uO, uH, hmDeg, hmOff, hmNbrs, hmBWt⟩ :=
    exec_parseAndShift (r := r) (Δ := Δ) G wt hW hfit_p1 (hfit_X.of_le (by omega))
  let wt' := shiftedWeight wt B
  have hwt_le : ∀ v, wt' v ≤ 2 * B := shiftedWeight_le hBall
  have hfit_6B : Fits w (6 * B + 1) := hfit_wt.of_le (by omega)
  obtain ⟨u2, e2, h2Fix, h2Out, h2Pres, h2Mark0, h2Idx, h2WtH⟩ :=
    exec_buildPartition u1 G wt' hfit_p2 u0 u1' uN uM uD uE uDeg uOff uNb uWt uIdx uMk uAH
      uB uS uH hmDeg hmBWt
  have h2Deg : ∀ a : Fin n, u2.mem (4 + n + a.val) = csrDeg G a := fun a => by
    rw [h2Pres _ (by have := a.isLt; omega)]; exact hmDeg a
  have h2Off : ∀ a : Fin n, u2.mem (4 + 2 * n + a.val) = csrOff G a := fun a => by
    rw [h2Pres _ (by have := a.isLt; omega)]; exact hmOff a
  have h2Nbrs : ∀ a : Fin n, ∀ k (hk : k < csrDeg G a),
      u2.mem (4 + 3 * n + csrOff G a + k) = (csrNbrs G a)[k]'(by rw [csrNbrs_length]; exact hk) :=
    fun a k hk => by
      have hle := csrOff_add_deg_le G a
      rw [h2Pres _ (by omega)]; exact hmNbrs a k hk
  have h2BWt : ∀ a : Fin n, u2.mem (4 + 3 * n + 2 * m + a.val) = wt' a := fun a => by
    rw [h2Pres _ (by have := a.isLt; omega)]; exact hmBWt a
  obtain ⟨u3, e3, h3Fix, h3Out, h3Pres, h3AdjH⟩ :=
    exec_buildAdjH u2 G (hfit_mem.of_le (by dsimp [h]; omega)) h2Fix h2Deg h2Off h2Nbrs h2Idx
  have h3Deg : ∀ a : Fin n, u3.mem (4 + n + a.val) = csrDeg G a := fun a => by
    rw [h3Pres _ (Or.inl (by have := a.isLt; omega))]; exact h2Deg a
  have h3Off : ∀ a : Fin n, u3.mem (4 + 2 * n + a.val) = csrOff G a := fun a => by
    rw [h3Pres _ (Or.inl (by have := a.isLt; omega))]; exact h2Off a
  have h3Nbrs : ∀ a : Fin n, ∀ k (hk : k < csrDeg G a),
      u3.mem (4 + 3 * n + csrOff G a + k) = (csrNbrs G a)[k]'(by rw [csrNbrs_length]; exact hk) :=
    fun a k hk => by
      have hle := csrOff_add_deg_le G a
      rw [h3Pres _ (Or.inl (by omega))]; exact h2Nbrs a k hk
  have h3BWt : ∀ a : Fin n, u3.mem (4 + 3 * n + 2 * m + a.val) = wt' a := fun a => by
    rw [h3Pres _ (Or.inl (by have := a.isLt; omega))]; exact h2BWt a
  have h3Idx : ∀ a : Fin n, u3.mem (4 + 4 * n + 2 * m + a.val) =
      if Δ < csrDeg G a then hiPrefix G Δ a.val else n := fun a => by
    rw [h3Pres _ (Or.inl (by have := a.isLt; omega))]; exact h2Idx a
  have h3Mark0 : ∀ a : Fin n, u3.mem (4 + 5 * n + 2 * m + a.val) = 0 := fun a => by
    rw [h3Pres _ (Or.inl (by have := a.isLt; omega))]; exact h2Mark0 a
  have h3WtH : ∀ k : Fin h,
      u3.mem (4 + 6 * n + 2 * m + h * h + k.val) = wt' ((hiVerts G Δ)[k.val]'k.isLt) := fun k => by
    rw [h3Pres _ (Or.inr (by dsimp [h]; omega))]; exact h2WtH k
  obtain ⟨u4, e4, h4Fix, h4Mem, h4OLe, h4OIff⟩ :=
    exec_loopA u3 G wt' (hfit_mem.of_le (by dsimp [h]; omega)) hfit_6B hwt_le h3Fix
      (h3Out.trans (h2Out.trans uO)) h3Deg h3Off h3Nbrs h3BWt h3Idx h3AdjH rfl
  obtain ⟨u5, e5, h5Fix, h5Pres, h5OLe, h5OIff⟩ :=
    exec_loopB u4 G wt' (hfit_mem.of_le (by omega)) hfit_6B hwt_le h4Fix h4OLe
      (fun a => h4Mem.symm ▸ h3Deg a) (fun a => h4Mem.symm ▸ h3Off a)
      (fun a k hk => h4Mem.symm ▸ h3Nbrs a k hk) (fun a => h4Mem.symm ▸ h3BWt a)
      (fun a => h4Mem.symm ▸ h3Mark0 a) rfl
  have h5AdjH : ∀ a b : Fin h,
      u5.mem (4 + 6 * n + 2 * m + a.val * h + b.val) =
        let _ := Classical.decRel G.Adj
        if G.Adj ((hiVerts G Δ)[a.val]'a.isLt) ((hiVerts G Δ)[b.val]'b.isLt) then 1 else 0 := by
    intro a b
    have ha1 : (a.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h a.isLt
    rw [Nat.add_mul, Nat.one_mul] at ha1; have := b.isLt
    rw [h5Pres _ (Or.inr (by omega)), h4Mem]; exact h3AdjH a b
  have h5WtH : ∀ k : Fin h,
      u5.mem (4 + 6 * n + 2 * m + h * h + k.val) = wt' ((hiVerts G Δ)[k.val]'k.isLt) := fun k => by
    rw [h5Pres _ (Or.inr (by omega)), h4Mem]; exact h3WtH k
  let GH : SimpleGraph (Fin h) :=
    SimpleGraph.comap (fun a : Fin h => (hiVerts G Δ)[a.val]'a.isLt) G
  let wtH : Fin h → ℕ := fun a => wt' ((hiVerts G Δ)[a.val]'a.isLt)
  have hcopy : ∃ p0, ExecWithin w copyToUNWT u5 p0 5 ∧
      (∀ k : Fin (totalRegs r), k.val < callerRegs → p0.regs k = u5.regs k) ∧
      p0.regs (unwtBank UnsignedNWT.rN) = h ∧
      p0.regs (unwtBank UnsignedNWT.rAdj) = 4 + 6 * n + 2 * m ∧
      p0.regs (unwtBank UnsignedNWT.rWt) = 4 + 6 * n + 2 * m + h * h ∧
      p0.regs (unwtBank UnsignedNWT.rTarget) = 3 * B ∧
      p0.regs (unwtBank UnsignedNWT.rWork) = 4 + 6 * n + 2 * m + h * h + h ∧
      p0.mem = u5.mem := by
    refine WP.exists_execWithin ?_; unfold copyToUNWT; wram_exec []
    have hrH_lt : (rH (r := r)).val < callerRegs := by rw [callerRegs_eq]; dsimp; omega
    have hrAdjH_lt : (rAdjH (r := r)).val < callerRegs := by rw [callerRegs_eq]; dsimp; omega
    have hrWtH_lt : (rWtH (r := r)).val < callerRegs := by rw [callerRegs_eq]; dsimp; omega
    have hrS_lt : (rS (r := r)).val < callerRegs := by rw [callerRegs_eq]; dsimp; omega
    have hrWorkH_lt : (rWorkH (r := r)).val < callerRegs := by rw [callerRegs_eq]; dsimp; omega
    have hne_u : ∀ (a b : Fin (UnsignedNWT.totalRegs (r + 16))),
        a.val ≠ b.val → unwtBank (r := r) a ≠ unwtBank b :=
      fun a b hab h => hab (congrArg Fin.val (unwtBank_injective h))
    have hne_c : ∀ {k : Fin (totalRegs r)} (_ : k.val < callerRegs)
        (j : Fin (UnsignedNWT.totalRegs (r + 16))), k ≠ unwtBank j :=
      fun hk j h => caller_ne_unwtBank _ hk j h.symm
    refine ⟨fun k hk => by
        simp only [Data.set_regs, Function.update_of_ne (caller_ne_unwtBank k hk _).symm],
      ?_, ?_, ?_, ?_, ?_, rfl⟩
    · dsimp only [Data.set_regs]
      rw [Function.update_of_ne (hne_u _ _ (by simp)),
        Function.update_of_ne (hne_u _ _ (by simp)),
        Function.update_of_ne (hne_u _ _ (by simp)),
        Function.update_of_ne (hne_u _ _ (by simp)),
        Function.update_self]
      exact h5Fix.hrH
    · dsimp only [Data.set_regs]
      rw [Function.update_of_ne (hne_u _ _ (by simp)),
        Function.update_of_ne (hne_u _ _ (by simp)),
        Function.update_of_ne (hne_u _ _ (by simp)),
        Function.update_self, Function.update_of_ne (hne_c hrAdjH_lt UnsignedNWT.rN)]
      exact h5Fix.hrAdjH
    · dsimp only [Data.set_regs]
      rw [Function.update_of_ne (hne_u _ _ (by simp)),
        Function.update_of_ne (hne_u _ _ (by simp)),
        Function.update_self, Function.update_of_ne (hne_c hrWtH_lt UnsignedNWT.rAdj),
        Function.update_of_ne (hne_c hrWtH_lt UnsignedNWT.rN)]
      exact h5Fix.hrWtH
    · dsimp only [Data.set_regs]
      rw [Function.update_of_ne (hne_u _ _ (by simp)),
        Function.update_self, Function.update_of_ne (hne_c hrS_lt UnsignedNWT.rWt),
        Function.update_of_ne (hne_c hrS_lt UnsignedNWT.rAdj),
        Function.update_of_ne (hne_c hrS_lt UnsignedNWT.rN)]
      exact h5Fix.hrS
    · dsimp only [Data.set_regs]
      rw [Function.update_self, Function.update_of_ne (hne_c hrWorkH_lt UnsignedNWT.rTarget),
        Function.update_of_ne (hne_c hrWorkH_lt UnsignedNWT.rWt),
        Function.update_of_ne (hne_c hrWorkH_lt UnsignedNWT.rAdj),
        Function.update_of_ne (hne_c hrWorkH_lt UnsignedNWT.rN)]
      exact h5Fix.hrWorkH
  obtain ⟨p0, ep0, hp0Fr, hp0N, hp0Adj, hp0Wt, hp0T, hp0Work, hp0Mem⟩ := hcopy
  have hw_unwt : mm.widthCoeff *
      Nat.clog 2 ((4 + 6 * n + 2 * m + h * h + h) + 7 * h + 3 * (h * h) + h + 2) ≤ w :=
    (Nat.mul_le_mul_left mm.widthCoeff (Nat.clog_mono_right _ (by omega))).trans hw_mm
  obtain ⟨u6, e6, ⟨_, _, _, _, _, h6OLe, h6OIff, _, _⟩, h6Fr⟩ :=
    ExecWithin.rename_post unwtBank_injective
      (UnsignedNWT.exec (adjBase := 4 + 6 * n + 2 * m) (wtBase := 4 + 6 * n + 2 * m + h * h)
        (workBase := 4 + 6 * n + 2 * m + h * h + h) (maxW := 2 * B)
        mm hMM (p0.comap unwtBank) GH wtH (by omega) (by omega)
        (fun a => hwt_le _) hfit_mem (hfit_6B.of_le (by omega)) hw_unwt
        hp0N hp0Adj hp0Wt hp0T hp0Work
        (fun a b => by change p0.mem _ = _; rw [hp0Mem]; exact h5AdjH a b)
        (fun a => by change p0.mem _ = _; rw [hp0Mem]; exact h5WtH a))
  have h6Out5 : u6.regs rOut = u5.regs rOut := by
    rw [h6Fr rOut (caller_ne_unwtBank rOut (by simp [callerRegs_eq])),
      hp0Fr rOut (by simp [callerRegs_eq])]
  have h6UOLe : u6.regs (unwtBank UnsignedNWT.rOut) ≤ 1 := h6OLe
  have hcond : ∃ q, ExecWithin w
      (Code.branch (Cond.lt rOut (unwtBank UnsignedNWT.rOut))
        (Code.op (.copy rOut (unwtBank UnsignedNWT.rOut))) (Code.op (.copy rOut rOut)) :
        Code .standard (totalRegs r)) u6 q 3 ∧
      q.regs rOut ≤ 1 ∧
      (q.regs rOut = 1 ↔ u5.regs rOut = 1 ∨ u6.regs (unwtBank UnsignedNWT.rOut) = 1) := by
    by_cases hlt : u6.regs rOut < u6.regs (unwtBank UnsignedNWT.rOut)
    · refine (WP.exists_execWithin (T := 2) ?_).elim fun q hq => ⟨q, hq.1.mono (by decide), hq.2⟩
      wram_exec [hlt]
      exact ⟨by wram_simp [h6UOLe], by wram_simp [h6UOLe, h6Out5]; omega⟩
    · refine (WP.exists_execWithin ?_).elim fun q hq => ⟨q, hq.1, hq.2⟩
      wram_exec [hlt]
      refine ⟨by wram_simp [h6Out5, h5OLe], ?_⟩
      wram_simp [h6Out5]
      have : u6.regs (unwtBank UnsignedNWT.rOut) ≤ u5.regs rOut := by omega
      omega
  obtain ⟨q, e7, hqOLe, hqOIff⟩ := hcond
  have hcallH :
      ExecWithin w (callH mm) u5 q (5 + (if h = 0 then 8 else 854 * mm.time h) + 3) := by
    unfold callH
    exact ((ep0.seq e6).seq e7).mono (by omega)
  have hlen_hi : h ≤ 2 * m / Δ := by
    have hcard := card_highDegVerts_mul_le G Δ
    rw [← hiVerts_length_eq G Δ] at hcard
    exact Nat.le_div_iff_mul_le hΔ |>.mpr hcard
  have hsq_hi : h * h ≤ mm.time (max 1 (2 * m / Δ)) := by
    by_cases hh : h = 0
    · simp [hh]
    · have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh
      have hsq := mm.sq_le_time hMM hh1
      have hmo := hMM.mono hh1 (le_trans hlen_hi (le_max_right 1 (2 * m / Δ)))
      calc h * h = h ^ 2 := (sq h).symm
        _ ≤ mm.time h := hsq
        _ ≤ mm.time (max 1 (2 * m / Δ)) := hmo
  have hmm_hi : (if h = 0 then 8 else 854 * mm.time h) ≤ 854 * mm.time (max 1 (2 * m / Δ)) + 8 := by
    split_ifs with hh
    · omega
    · have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh
      have hmo := hMM.mono hh1 (le_trans hlen_hi (le_max_right 1 (2 * m / Δ)))
      omega
  have hlow_scan' : ∑ v ∈ lowDegVerts G Δ, G.degree v ^ 2 ≤ 2 * (m * Δ) := by
    simpa [m, Nat.mul_assoc] using lowDeg_scan_cost_le G Δ
  have hm_le_mD : m ≤ m * Δ := Nat.le_mul_of_pos_right m hΔ
  have h1_mm : 1 ≤ mm.time (max 1 (2 * m / Δ)) := mm.one_le_time (le_max_left _ _)
  have ha2 : (hiVerts G Δ).length * (hiVerts G Δ).length ≤ mm.time (max 1 (2 * m / Δ)) := by
    simpa [h] using hsq_hi
  have hfull : ExecWithin w (code mm) (Data.init (encodeSparseNWT n Δ G wt)) q
      (900 * (n + m * Δ + mm.time (max 1 (2 * m / Δ))) - 1) := by
    unfold code
    have ha1 : 36 * G.edgeFinset.card * Δ = 36 * (m * Δ) := by simp [m, Nat.mul_assoc]
    rw [ha1] at e5
    have htime_tot :
        (21 * n + 36) + ((25 * n + 9) +
          ((6 * ((hiVerts G Δ).length * (hiVerts G Δ).length) + 20 * n + 26 * m + 12) +
            ((34 * ∑ v ∈ lowDegVerts G Δ, G.degree v ^ 2 + 13 * n + 3) +
              ((36 * (m * Δ) + 44 * m + 20 * n + 3) +
                (5 + (if h = 0 then 8 else 854 * mm.time h) + 3))))) ≤
          900 * (n + m * Δ + mm.time (max 1 (2 * m / Δ))) - 1 :=
      Nat.le_sub_of_add_le (by linarith only [hlow_scan', ha2, hmm_hi, hm_le_mD, h1_mm, hn])
    exact (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq hcallH))))).mono htime_tot
  refine ⟨q, hfull, hqOLe, ?_⟩
  have h6OIff' : u6.regs (unwtBank UnsignedNWT.rOut) = 1 ↔ HasTargetTriangle GH wtH (3 * B) :=
    h6OIff
  rw [hqOIff, h5OIff, h4OIff, h6OIff']
  constructor
  · rintro ((⟨v, u1', w1', _, _, _, hvu, hvw, huw, hs⟩ |
        ⟨v, u1', w1', _, _, hvu, hvw, huw, hs⟩) | ⟨a, b, c, hab, hbc, hac, hs⟩)
    · exact (hasTargetTriangle_shifted_iff G wt hBall).mp ⟨v, u1', w1', hvu, huw, hvw, hs⟩
    · exact (hasTargetTriangle_shifted_iff G wt hBall).mp ⟨v, u1', w1', hvu, hvw, huw, hs⟩
    · exact (hasTargetTriangle_shifted_iff G wt hBall).mp
        ⟨(hiVerts G Δ)[a.val]'a.isLt, (hiVerts G Δ)[b.val]'b.isLt, (hiVerts G Δ)[c.val]'c.isLt,
          hab, hbc, hac, hs⟩
  · intro htri
    rcases (hasTargetTriangle_shifted_iff G wt hBall).mpr htri with ⟨a, b, c, hab, hbc, hac, hsum⟩
    by_cases haH : Δ < csrDeg G a <;> by_cases hbH : Δ < csrDeg G b <;>
      by_cases hcH : Δ < csrDeg G c
    · right
      obtain ⟨hia, haEq⟩ := hiVerts_getElem_hiPrefix G Δ a haH
      obtain ⟨hib, hbEq⟩ := hiVerts_getElem_hiPrefix G Δ b hbH
      obtain ⟨hic, hcEq⟩ := hiVerts_getElem_hiPrefix G Δ c hcH
      refine ⟨⟨hiPrefix G Δ a.val, hia⟩, ⟨hiPrefix G Δ b.val, hib⟩,
        ⟨hiPrefix G Δ c.val, hic⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [GH, wtH, wt', haEq, hbEq, hcEq, hab, hbc, hac, hsum]
    · left; left
      exact ⟨c, a, b, Nat.le_of_not_lt hcH, haH, hbH, (G.adj_comm _ _).mp hac,
        (G.adj_comm _ _).mp hbc, hab, by dsimp [wt']; omega⟩
    · left; left
      exact ⟨b, a, c, Nat.le_of_not_lt hbH, haH, hcH, (G.adj_comm _ _).mp hab, hbc, hac,
        by dsimp [wt']; omega⟩
    · left; right
      exact ⟨b, c, a, Nat.le_of_not_lt hbH, Nat.le_of_not_lt hcH, hbc,
        (G.adj_comm _ _).mp hac, (G.adj_comm _ _).mp hab, by dsimp [wt']; omega⟩
    · left; left
      exact ⟨a, b, c, Nat.le_of_not_lt haH, hbH, hcH, hab, hac, hbc, hsum⟩
    · left; right
      exact ⟨a, c, b, Nat.le_of_not_lt haH, Nat.le_of_not_lt hcH, hac,
        (G.adj_comm _ _).mp hbc, hab, by dsimp [wt']; omega⟩
    · left; right
      exact ⟨a, b, c, Nat.le_of_not_lt haH, Nat.le_of_not_lt hbH, hab, hbc, hac, hsum⟩
    · left; right
      exact ⟨a, b, c, Nat.le_of_not_lt haH, Nat.le_of_not_lt hbH, hab, hbc, hac, hsum⟩

theorem exec {r w n Δ W : ℕ} (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt : Fin n → ℤ)
    (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 mm.widthCoeff *
      Nat.clog 2 (4 * (n * n) + 15 * n + 2 * G.edgeFinset.card + 6 * W + Δ + 8) ≤ w) :
    let m := G.edgeFinset.card
    ∃ q : Data (totalRegs r),
      ExecWithin w (code mm) (Data.init (encodeSparseNWT n Δ G wt)) q
        (900 * (n + m * Δ + mm.time (max 1 (2 * m / Δ)))) ∧
      q.regs rOut ≤ 1 ∧ (q.regs rOut = 1 ↔ HasZeroTriangle G wt) := by
  obtain ⟨q, hEx, hOLe, hOIff⟩ := exec_aux mm hMM G wt hn hΔ hW hw
  exact ⟨q, hEx.mono (Nat.sub_le _ _), hOLe, hOIff⟩

end SparseNWT

/-- **Section 4 — Sparse Graphs (`main.tex:534-539`, [AYZ1997], [CL2009]) on the Standard Word
RAM**: for any degree threshold `1 ≤ Δ`, `SparseNWT.program mm` decides `HasZeroTriangle G wt` on
any `n`-vertex `m`-edge graph (`1 ≤ n`) with integer weights `|wt v| ≤ W` at logarithmic word width
`w ≥ max 2 mm.widthCoeff * ⌈log₂ (4 n² + 15 n + 2 m + 6 W + Δ + 8)⌉` in
`≤ 900 * (n + m * Δ + mm.time (max 1 (2 * m / Δ)))` charged Word-RAM instructions. -/
theorem theorem_sparse_wordRAM {r : ℕ} (mm : SquareMMCallee r) (hMM : IsMMMonotone mm.time)
    {n m Δ W w : ℕ} (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm : G.edgeFinset.card = m) (wt : Fin n → ℤ) (hW : ∀ v, |wt v| ≤ W)
    (hw : max 2 mm.widthCoeff *
      Nat.clog 2 (4 * (n * n) + 15 * n + 2 * m + 6 * W + Δ + 8) ≤ w) :
    Program.Answers (SparseNWT.program mm) w (encodeSparseNWT n Δ G wt) (HasZeroTriangle G wt)
      (900 * (n + m * Δ + mm.time (max 1 (2 * m / Δ)))) := by
  subst hm
  obtain ⟨q, hEx, hOLe, hOIff⟩ := SparseNWT.exec_aux mm hMM G wt hn hΔ hW hw
  have hans : (SparseNWT.code mm).Answers SparseNWT.rOut w (encodeSparseNWT n Δ G wt)
      (HasZeroTriangle G wt)
      (900 * (n + G.edgeFinset.card * Δ + mm.time (max 1 (2 * G.edgeFinset.card / Δ))) - 1) :=
    ⟨q, hEx, hOLe, hOIff⟩
  unfold SparseNWT.program
  exact hans.program.mono (Nat.le_of_eq (Nat.sub_add_cancel (by
    have : 1 ≤ 900 * (n + G.edgeFinset.card * Δ + mm.time (max 1 (2 * G.edgeFinset.card / Δ))) := by
      omega
    exact this)))

/-- **Section 4 — Sparse Graphs Exponent Bound on the Standard Word RAM (`main.tex:535-539`)**:
whenever `mm.time` satisfies `HasMMExponentBound mm.time ω` (`ω ≥ 2`), choosing
`Δ = max 1 ⌊m^((ω - 1)/(ω + 1))⌋₊` solves `HasZeroTriangle G wt` on the Word RAM in
`O(n + m^{2ω/(ω+1)})` instructions (and `O(m^{2ω/(ω+1)})` whenever `n ≤ 2 * m`). -/
theorem theorem_sparse_exponent_wordRAM {r : ℕ} (mm : SquareMMCallee r)
    (hMM : IsMMMonotone mm.time) {ω : ℝ} (hExp : HasMMExponentBound mm.time ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n m W w : ℕ} (_ : 1 ≤ n) (_ : 1 ≤ m)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (_ : G.edgeFinset.card = m)
      (wt : Fin n → ℤ), (∀ v, |wt v| ≤ W) →
      max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 15 * n + 2 * m + 6 * W + m + 8) ≤ w →
      ∃ Δ : ℕ, 1 ≤ Δ ∧ Δ ≤ m ∧
        ∃ t : ℕ, (t : ℝ) ≤ K * ((n : ℝ) + (m : ℝ) ^ (2 * ω / (ω + 1))) ∧
          Program.Answers (SparseNWT.program mm) w (encodeSparseNWT n Δ G wt)
            (HasZeroTriangle G wt) t := by
  obtain ⟨hω, C, hC, hBound⟩ := hExp
  have h_pos_denom : 0 < ω + 1 := by linarith
  refine ⟨900 * (2 + C * (4 : ℝ) ^ ω), by positivity,
    fun {n m W w} hn hm G _ hcard wt hW hw => ?_⟩
  let Δ := max 1 ⌊(m : ℝ) ^ ((ω - 1) / (ω + 1))⌋₊
  have hΔ1 : 1 ≤ Δ := le_max_left 1 _
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hΔ_le_real : (⌊(m : ℝ) ^ ((ω - 1) / (ω + 1))⌋₊ : ℝ) ≤ (m : ℝ) ^ ((ω - 1) / (ω + 1)) :=
    Nat.floor_le (by positivity)
  have hrpow_le_m : (m : ℝ) ^ ((ω - 1) / (ω + 1)) ≤ (m : ℝ) := by
    calc (m : ℝ) ^ ((ω - 1) / (ω + 1)) ≤ (m : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hm_real
          rw [div_le_one h_pos_denom]; linarith
      _ = (m : ℝ) := Real.rpow_one _
  have hΔ_le : Δ ≤ m := max_le hm (by exact_mod_cast (hΔ_le_real.trans hrpow_le_m))
  have hw' : max 2 mm.widthCoeff *
      Nat.clog 2 (4 * (n * n) + 15 * n + 2 * m + 6 * W + Δ + 8) ≤ w :=
    le_trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (by omega))) hw
  refine ⟨Δ, hΔ1, hΔ_le, 900 * (n + m * Δ + mm.time (max 1 (2 * m / Δ))), ?_,
    theorem_sparse_wordRAM mm hMM hn hΔ1 G hcard wt hW hw'⟩
  have h2m_div : ((max 1 (2 * m / Δ) : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ (2 / (ω + 1)) := by
    have hrpow_ge_1 : (1 : ℝ) ≤ (m : ℝ) ^ ((ω - 1) / (ω + 1)) :=
      Real.one_le_rpow hm_real (div_nonneg (by linarith) h_pos_denom.le)
    have hfloor_ge : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    have hΔ_ge_half : (m : ℝ) ^ ((ω - 1) / (ω + 1)) / 2 ≤ (Δ : ℝ) := by
      have hf1 :
          (m : ℝ) ^ ((ω - 1) / (ω + 1)) - 1 < (⌊(m : ℝ) ^ ((ω - 1) / (ω + 1))⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor _
      have hf2 : (m : ℝ) ^ ((ω - 1) / (ω + 1)) - 1 ≤ (Δ : ℝ) :=
        hf1.le.trans (by exact_mod_cast (le_max_right 1 ⌊(m : ℝ) ^ ((ω - 1) / (ω + 1))⌋₊))
      have h12 : (1 : ℝ) ≤ (Δ : ℝ) := hfloor_ge
      linarith
    have hdiv_le : ((2 * m / Δ : ℕ) : ℝ) ≤ 2 * (m : ℝ) / (Δ : ℝ) := by
      calc ((2 * m / Δ : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) / (Δ : ℝ) := Nat.cast_div_le
        _ = 2 * (m : ℝ) / (Δ : ℝ) := by push_cast; ring
    have hrpow_eq : (m : ℝ) / (m : ℝ) ^ ((ω - 1) / (ω + 1)) = (m : ℝ) ^ (2 / (ω + 1)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      rw [← Real.rpow_sub hm_pos]
      congr 1; field_simp; ring
    have h2 : 2 * (m : ℝ) / (Δ : ℝ) ≤ 4 * (m : ℝ) ^ (2 / (ω + 1)) := by
      have hrpos : 0 < (m : ℝ) ^ ((ω - 1) / (ω + 1)) := by positivity
      calc 2 * (m : ℝ) / (Δ : ℝ)
          ≤ 2 * (m : ℝ) / ((m : ℝ) ^ ((ω - 1) / (ω + 1)) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hΔ_ge_half
        _ = 4 * ((m : ℝ) / (m : ℝ) ^ ((ω - 1) / (ω + 1))) := by ring
        _ = 4 * (m : ℝ) ^ (2 / (ω + 1)) := by rw [hrpow_eq]
    have h1_le : (1 : ℝ) ≤ 4 * (m : ℝ) ^ (2 / (ω + 1)) := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ (2 / (ω + 1)) :=
        Real.one_le_rpow hm_real (div_nonneg (by norm_num) h_pos_denom.le)
      linarith
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le h1_le (hdiv_le.trans h2)
  have hmΔ_le : ((m * Δ : ℕ) : ℝ) ≤ (m : ℝ) ^ (2 * ω / (ω + 1)) := by
    have hΔ_le' : (Δ : ℝ) ≤ (m : ℝ) ^ ((ω - 1) / (ω + 1)) := by
      have hr1 : (1 : ℝ) ≤ (m : ℝ) ^ ((ω - 1) / (ω + 1)) :=
        Real.one_le_rpow hm_real (div_nonneg (by linarith) h_pos_denom.le)
      have hfl : 1 ≤ ⌊(m : ℝ) ^ ((ω - 1) / (ω + 1))⌋₊ := Nat.le_floor (by simpa using hr1)
      have hΔ_eq : Δ = ⌊(m : ℝ) ^ ((ω - 1) / (ω + 1))⌋₊ := max_eq_right hfl
      rw [hΔ_eq]
      exact hΔ_le_real
    have hmul : (m : ℝ) * (m : ℝ) ^ ((ω - 1) / (ω + 1)) = (m : ℝ) ^ (2 * ω / (ω + 1)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]
      congr 1; field_simp; ring
    push_cast
    calc (m : ℝ) * (Δ : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ ((ω - 1) / (ω + 1)) :=
          mul_le_mul_of_nonneg_left hΔ_le' (by positivity)
      _ = (m : ℝ) ^ (2 * ω / (ω + 1)) := hmul
  have hmm_le : (mm.time (max 1 (2 * m / Δ)) : ℝ) ≤
      C * (4 : ℝ) ^ ω * (m : ℝ) ^ (2 * ω / (ω + 1)) := by
    have h1 := hBound (max 1 (2 * m / Δ)) (le_max_left _ _)
    have hpow : ((max 1 (2 * m / Δ) : ℕ) : ℝ) ^ ω ≤ (4 * (m : ℝ) ^ (2 / (ω + 1))) ^ ω :=
      Real.rpow_le_rpow (by positivity) h2m_div (by linarith)
    have hsplit : (4 * (m : ℝ) ^ (2 / (ω + 1))) ^ ω =
        (4 : ℝ) ^ ω * ((m : ℝ) ^ (2 / (ω + 1))) ^ ω :=
      Real.mul_rpow (by norm_num) (by positivity)
    have hrpow : ((m : ℝ) ^ (2 / (ω + 1))) ^ ω = (m : ℝ) ^ (2 * ω / (ω + 1)) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1; ring
    calc (mm.time (max 1 (2 * m / Δ)) : ℝ)
        ≤ C * ((max 1 (2 * m / Δ) : ℕ) : ℝ) ^ ω := h1
      _ ≤ C * ((4 * (m : ℝ) ^ (2 / (ω + 1))) ^ ω) :=
          mul_le_mul_of_nonneg_left hpow hC.le
      _ = C * (4 : ℝ) ^ ω * (m : ℝ) ^ (2 * ω / (ω + 1)) := by rw [hsplit, hrpow]; ring
  have h1m : (n : ℝ) ≤ (n : ℝ) + (m : ℝ) ^ (2 * ω / (ω + 1)) := by
    have : 0 ≤ (m : ℝ) ^ (2 * ω / (ω + 1)) := by positivity
    linarith
  have hm2 : (m : ℝ) ^ (2 * ω / (ω + 1)) ≤ (n : ℝ) + (m : ℝ) ^ (2 * ω / (ω + 1)) := by
    have : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  push_cast at hmΔ_le ⊢
  calc 900 * ((n : ℝ) + (m : ℝ) * (Δ : ℝ) + (mm.time (max 1 (2 * m / Δ)) : ℝ))
      ≤ 900 * ((n : ℝ) + (m : ℝ) ^ (2 * ω / (ω + 1)) +
          C * (4 : ℝ) ^ ω * (m : ℝ) ^ (2 * ω / (ω + 1))) := by linarith
    _ ≤ 900 * (2 * ((n : ℝ) + (m : ℝ) ^ (2 * ω / (ω + 1))) +
          C * (4 : ℝ) ^ ω * ((n : ℝ) + (m : ℝ) ^ (2 * ω / (ω + 1)))) := by
        have hposC : 0 ≤ C * (4 : ℝ) ^ ω * (n : ℝ) := by positivity
        linarith
    _ = 900 * (2 + C * (4 : ℝ) ^ ω) * ((n : ℝ) + (m : ℝ) ^ (2 * ω / (ω + 1))) := by ring

/-- **Section 4 — Sparse Graphs at `ω = 2` on the Standard Word RAM (`main.tex:538-539`)**:
when `mm.time s = O(s^2)`, `SparseNWT.program mm` runs in `O(n + m^{4/3})` instructions. -/
theorem theorem_sparse_omega_two_wordRAM {r : ℕ} (mm : SquareMMCallee r)
    (hMM : IsMMMonotone mm.time) (hExp : HasMMExponentBound mm.time 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n m W w : ℕ} (_ : 1 ≤ n) (_ : 1 ≤ m)
      (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (_ : G.edgeFinset.card = m)
      (wt : Fin n → ℤ), (∀ v, |wt v| ≤ W) →
      max 2 mm.widthCoeff * Nat.clog 2 (4 * (n * n) + 15 * n + 2 * m + 6 * W + m + 8) ≤ w →
      ∃ Δ : ℕ, 1 ≤ Δ ∧ Δ ≤ m ∧
        ∃ t : ℕ, (t : ℝ) ≤ K * ((n : ℝ) + (m : ℝ) ^ ((4 : ℝ) / 3)) ∧
          Program.Answers (SparseNWT.program mm) w (encodeSparseNWT n Δ G wt)
            (HasZeroTriangle G wt) t := by
  obtain ⟨K, hK, hmain⟩ := theorem_sparse_exponent_wordRAM mm hMM hExp
  refine ⟨K, hK, fun hn hm G _ hcard wt hW hw => ?_⟩
  obtain ⟨Δ, hΔ1, hΔm, t, ht, hAns⟩ := hmain hn hm G hcard wt hW hw
  refine ⟨Δ, hΔ1, hΔm, t, ?_, hAns⟩
  simpa only [show (2 : ℝ) * 2 / (2 + 1) = (4 : ℝ) / 3 by norm_num] using ht

/-- **Concrete Non-Vacuity Witness for `theorem_sparse_wordRAM`**:
instantiates `SparseNWT.program naiveSquareMMCallee` unconditionally on `K₄` with weights
`![1, -2, 1, 5]` (degree threshold `Δ = 1`) and `C₄` with weights `![1, -1, 1, -1]`
(threshold `Δ = 2`). -/
theorem theorem_sparse_naive_witness :
    let G1 : SimpleGraph (Fin 4) := ⊤
    let wt1 : Fin 4 → ℤ := ![1, -2, 1, 5]
    let G2 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b : Fin 4 =>
      (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val)
    let wt2 : Fin 4 → ℤ := ![1, -1, 1, -1]
    HasZeroTriangle G1 wt1 ∧
    Program.Answers (SparseNWT.program naiveSquareMMCallee) 32
      (encodeSparseNWT 4 1 G1 wt1) (HasZeroTriangle G1 wt1)
      (900 * (4 + G1.edgeFinset.card * 1 +
        naiveSquareMMCallee.time (max 1 (2 * G1.edgeFinset.card / 1)))) ∧
    ¬HasZeroTriangle G2 wt2 ∧
    Program.Answers (SparseNWT.program naiveSquareMMCallee) 32
      (encodeSparseNWT 4 2 G2 wt2) (HasZeroTriangle G2 wt2)
      (900 * (4 + G2.edgeFinset.card * 2 +
        naiveSquareMMCallee.time (max 1 (2 * G2.edgeFinset.card / 2)))) := by
  let G1 : SimpleGraph (Fin 4) := ⊤
  let wt1 : Fin 4 → ℤ := ![1, -2, 1, 5]
  let G2 : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun a b : Fin 4 =>
    (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val)
  let wt2 : Fin 4 → ℤ := ![1, -1, 1, -1]
  refine ⟨⟨0, 1, 2, by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · have hw : max 2 naiveSquareMMCallee.widthCoeff *
        Nat.clog 2 (4 * (4 * 4) + 15 * 4 + 2 * (⊤ : SimpleGraph (Fin 4)).edgeFinset.card +
          6 * 5 + 1 + 8) ≤ 32 := by
      have hm_le : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card ≤ 6 := by decide
      rw [naiveSquareMMCallee_widthCoeff]
      calc max 2 2 * Nat.clog 2 _ ≤ 2 * Nat.clog 2 (4 * 16 + 60 + 12 + 30 + 1 + 8) := by
            exact Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (by omega))
        _ ≤ 32 := by decide
    refine theorem_sparse_wordRAM naiveSquareMMCallee naiveSquareMMCallee_isMMMonotone
      (n := 4) (m := G1.edgeFinset.card) (Δ := 1) (W := 5) (w := 32)
      (by decide) (by decide) G1 rfl wt1 ?_ hw
    intro v; fin_cases v <;> decide
  · rintro ⟨a, b, c, hab, hbc, hac, _⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · have hw : max 2 naiveSquareMMCallee.widthCoeff *
        Nat.clog 2 (4 * (4 * 4) + 15 * 4 +
          2 * (SimpleGraph.fromRel (fun a b : Fin 4 =>
            (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val)).edgeFinset.card +
          6 * 1 + 2 + 8) ≤ 32 := by
      have hm_le : (SimpleGraph.fromRel (fun a b : Fin 4 =>
          (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val)).edgeFinset.card ≤ 6 := by decide
      rw [naiveSquareMMCallee_widthCoeff]
      calc max 2 2 * Nat.clog 2 _ ≤ 2 * Nat.clog 2 (4 * 16 + 60 + 12 + 6 + 2 + 8) := by
            exact Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (by omega))
        _ ≤ 32 := by decide
    refine theorem_sparse_wordRAM naiveSquareMMCallee naiveSquareMMCallee_isMMMonotone
      (n := 4) (m := G2.edgeFinset.card) (Δ := 2) (W := 1) (w := 32)
      (by decide) (by decide) G2 rfl wt2 ?_ hw
    intro v; fin_cases v <;> decide

end Papers.arxiv_2605_08588
