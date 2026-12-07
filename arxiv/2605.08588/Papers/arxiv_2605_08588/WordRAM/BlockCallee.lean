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
public import Papers.arxiv_2605_08588.WordRAM.TriBlockExec

import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.Linarith

/-!
# Unified Word-RAM Filtered-Block Callee Interface (`BlockCallee`)

Provides the uniform 13-register Word-RAM block-detection interface `FilteredBlockCallee r`
shared by both:

* `OneBlock.toFilteredBlockCallee`: adapts any square Boolean matrix-multiplication callee
  `mm : SquareMMCallee r` (`time s = mm.time s + 100 * (s * s)`) for **Theorem 1** (`thm:exact`)
  and **Corollary (`Min-NWT`)**.
* `TriBlock.toFilteredBlockCallee`: adapts any unweighted triangle-detection callee
  `tri : TriCallee r` (`time s = 125 * (Finset.Icc 1 s).sup tri.time + 18000 * (s * s)`) for the
  Section 4 `O(Tri(n))` reduction (`main.tex:484-493`) with zero monotonicity hypothesis inside the
  executable code.
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

/-- Protocol register `k : Fin 15` inside a `FilteredBlockCallee r`:
`0 = n`, `1 = adjBase`, `2 = wtBase`, `3 = wVal`, `4 = target`, `5 = s`, `6 = xBase`,
`7 = yBase`, `8 = bLen`, `9 = zBase`, `10 = cLen`, `11 = matBase`, `12 = out`,
`13 = witX`, `14 = witZ`. -/
abbrev blkArg {r : ℕ} (k : Fin 15) : Fin (r + 15) :=
  ⟨k.val, by omega⟩

theorem blkArg_val {r : ℕ} (k : Fin 15) : (blkArg (r := r) k).val = k.val := rfl

/-- A certified finite Word-RAM subroutine detecting a weight-filtered triangle `(X i, Y j, Z k)`
with `wVal + wt' (Y j) + wt' (Z k) = S` on a single `s × bLen × cLen` block (`1 ≤ s`,
`bLen ≤ s`, `cLen ≤ s`), preserving all memory strictly below `matBase` and all 12 input protocol
registers `blkArg 0 .. blkArg 11` (and recording valid witness endpoints `blkArg 13, blkArg 14` on
`0 → 1` detection whenever `providesWitness = true`). -/
structure FilteredBlockCallee (r : ℕ) where
  /-- Fixed Word-RAM code block (protocol registers `0..14` and `r` scratch registers). -/
  code : Code .standard (r + 15)
  /-- Charged instruction bound as a function of block side `s`. -/
  time : ℕ → ℕ
  /-- Logarithmic word-width multiplier. -/
  widthCoeff : ℕ
  /-- Positivity of `widthCoeff`. -/
  coeff_pos : 0 < widthCoeff
  /-- Whether the callee records witness endpoints `(witX, witZ)` on `0 → 1` detection. -/
  providesWitness : Bool
  /-- Certified block execution preserving caller memory `< matBase` and protocol registers. -/
  exec : ∀ (w n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase maxW : ℕ)
    (x : Data (r + 15)) (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (X : Fin s → Fin n) (Y : Fin bLen → Fin n) (Z : Fin cLen → Fin n),
    0 < s → bLen ≤ s → cLen ≤ s →
    adjBase + n * n ≤ matBase → wtBase + n ≤ matBase →
    xBase + s ≤ matBase → yBase + bLen ≤ matBase → zBase + cLen ≤ matBase →
    (∀ v, wt' v ≤ maxW) → wVal ≤ maxW →
    (providesWitness = true → ∀ i : Fin s, wt' (X i) = wVal) →
    Fits w (matBase + 3 * (s * s) + s + 2) → Fits w (3 * maxW + 1) →
    widthCoeff * Nat.clog 2 (matBase + 3 * (s * s) + s + 2) ≤ w →
    x.regs (blkArg 0) = n → x.regs (blkArg 1) = adjBase → x.regs (blkArg 2) = wtBase →
    x.regs (blkArg 3) = wVal → x.regs (blkArg 4) = S → x.regs (blkArg 5) = s →
    x.regs (blkArg 6) = xBase → x.regs (blkArg 7) = yBase → x.regs (blkArg 8) = bLen →
    x.regs (blkArg 9) = zBase → x.regs (blkArg 10) = cLen → x.regs (blkArg 11) = matBase →
    x.regs (blkArg 12) ≤ 1 →
    (∀ a b : Fin n, x.mem (adjBase + a.val * n + b.val) =
      let _ := Classical.decRel G.Adj; if G.Adj a b then 1 else 0) →
    (∀ v : Fin n, x.mem (wtBase + v.val) = wt' v) →
    (∀ i : Fin s, x.mem (xBase + i.val) = (X i).val) →
    (∀ j : Fin bLen, x.mem (yBase + j.val) = (Y j).val) →
    (∀ k : Fin cLen, x.mem (zBase + k.val) = (Z k).val) →
    ∃ y : Data (r + 15),
      ExecWithin w code x y (time s) ∧
      y.regs (blkArg 0) = n ∧ y.regs (blkArg 1) = adjBase ∧ y.regs (blkArg 2) = wtBase ∧
      y.regs (blkArg 3) = wVal ∧ y.regs (blkArg 4) = S ∧ y.regs (blkArg 5) = s ∧
      y.regs (blkArg 6) = xBase ∧ y.regs (blkArg 7) = yBase ∧ y.regs (blkArg 8) = bLen ∧
      y.regs (blkArg 9) = zBase ∧ y.regs (blkArg 10) = cLen ∧ y.regs (blkArg 11) = matBase ∧
      y.regs (blkArg 12) ≤ 1 ∧
      (y.regs (blkArg 12) = 1 ↔ x.regs (blkArg 12) = 1 ∨
        ∃ (i : Fin s) (j : Fin bLen) (k : Fin cLen),
          G.Adj (X i) (Y j) ∧ G.Adj (Y j) (Z k) ∧ G.Adj (X i) (Z k) ∧
          wVal + wt' (Y j) + wt' (Z k) = S) ∧
      (providesWitness = true → y.regs (blkArg 12) = 1 →
        (x.regs (blkArg 12) = 1 ∧ y.regs (blkArg 13) = x.regs (blkArg 13) ∧
          y.regs (blkArg 14) = x.regs (blkArg 14)) ∨
        IsValidTargetXZ G wt' S (y.regs (blkArg 13)) (y.regs (blkArg 14))) ∧
      ∀ a < matBase, y.mem a = x.mem a

/-- Adapts any `SquareMMCallee r` via `OneBlock.code mm` into a `FilteredBlockCallee (r + 16)`. -/
def OneBlock.toFilteredBlockCallee {r : ℕ} (mm : SquareMMCallee r) :
    FilteredBlockCallee (r + 16) where
  code := (OneBlock.code mm).rename (Fin.cast (by rw [OneBlock.baseRegs_eq]; omega))
  time s := mm.time s + 100 * (s * s)
  widthCoeff := mm.widthCoeff
  coeff_pos := mm.coeff_pos
  providesWitness := true
  exec w n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase maxW
      x G wt' X Y Z hs hb hc hadj hwt hx hy hz hwtLe hwLe hwX hfitM hfitW hwMM
      hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hmAdj hmWt hmX hmY hmZ := by
    let f : Fin (OneBlock.baseRegs + (r + 5)) → Fin ((r + 16) + 15) :=
      Fin.cast (by rw [OneBlock.baseRegs_eq]; omega)
    have hf : Function.Injective f := fun _ _ h => Fin.ext (by simpa [f] using congrArg Fin.val h)
    obtain ⟨y, ey, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hle, hiff, hwit, hmem⟩, _⟩ :=
      ExecWithin.rename_post hf
        (OneBlock.exec mm (x.comap f) G wt' X Y Z hs hb hc hadj hwt hx hy hz hwtLe hwLe
          (hwX rfl) hfitM hfitW hwMM hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12
          hmAdj hmWt hmX hmY hmZ)
    exact ⟨y, ey, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hle, hiff,
      fun _ => hwit, hmem⟩

theorem OneBlock.toFilteredBlockCallee_time {r : ℕ} (mm : SquareMMCallee r) (s : ℕ) :
    (OneBlock.toFilteredBlockCallee mm).time s = mm.time s + 100 * (s * s) := by rfl

theorem OneBlock.toFilteredBlockCallee_widthCoeff {r : ℕ} (mm : SquareMMCallee r) :
    (OneBlock.toFilteredBlockCallee mm).widthCoeff = mm.widthCoeff := by rfl

theorem OneBlock.toFilteredBlockCallee_providesWitness {r : ℕ} (mm : SquareMMCallee r) :
    (OneBlock.toFilteredBlockCallee mm).providesWitness = true := by rfl

/-- Adapts any `TriCallee r` via `TriBlock.code tri` into a `FilteredBlockCallee (r + 28)` without
requiring any monotonicity hypothesis on `tri.time`. -/
def TriBlock.toFilteredBlockCallee {r : ℕ} (tri : TriCallee r) :
    FilteredBlockCallee (r + 28) where
  code := (TriBlock.code tri).rename
    (Fin.cast (by rw [TriBlock.totalRegs_eq, TriBlock.callerRegs_eq]; omega))
  time s := 125 * (Finset.Icc 1 s).sup tri.time + 18000 * (s * s)
  widthCoeff := tri.widthCoeff
  coeff_pos := tri.coeff_pos
  providesWitness := false
  exec w n adjBase wtBase wVal S s xBase yBase bLen zBase cLen matBase maxW
      x G wt' X Y Z hs hb hc hadj hwt hx hy hz hwtLe hwLe _ hfitM hfitW hwTri
      hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hmAdj hmWt hmX hmY hmZ := by
    let f : Fin (TriBlock.totalRegs r) → Fin ((r + 28) + 15) :=
      Fin.cast (by rw [TriBlock.totalRegs_eq, TriBlock.callerRegs_eq]; omega)
    have hf : Function.Injective f := fun _ _ h => Fin.ext (by simpa [f] using congrArg Fin.val h)
    obtain ⟨y, ey, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hle, hiff, hmem⟩, _⟩ :=
      ExecWithin.rename_post hf
        (TriBlock.exec tri (x.comap f) G wt' X Y Z hs hb hc hadj hwt hx hy hz hwtLe hwLe
          hfitM hfitW hwTri hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12
          hmAdj hmWt hmX hmY hmZ)
    exact ⟨y, ey, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hle, hiff,
      fun h => Bool.noConfusion h, hmem⟩

theorem TriBlock.toFilteredBlockCallee_time {r : ℕ} (tri : TriCallee r) (s : ℕ) :
    (TriBlock.toFilteredBlockCallee tri).time s =
      125 * (Finset.Icc 1 s).sup tri.time + 18000 * (s * s) := by rfl

theorem TriBlock.toFilteredBlockCallee_widthCoeff {r : ℕ} (tri : TriCallee r) :
    (TriBlock.toFilteredBlockCallee tri).widthCoeff = tri.widthCoeff := by rfl

/-- Under Assumption 2 (`IsMMMonotone f`), `f` is nondecreasing on `[1, ∞)` and hence its supremum
over `Finset.Icc 1 s` equals `f s`. -/
theorem sup_Icc_eq_of_isMMMonotone {f : ℕ → ℕ} (hf : IsMMMonotone f) {s : ℕ} (hs : 1 ≤ s) :
    (Finset.Icc 1 s).sup f = f s := by
  refine le_antisymm (Finset.sup_le fun m hm => ?_)
    (Finset.le_sup (f := f) (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩))
  obtain ⟨hm1, hms⟩ := Finset.mem_Icc.mp hm
  exact hf.mono hm1 hms

end Papers.arxiv_2605_08588
