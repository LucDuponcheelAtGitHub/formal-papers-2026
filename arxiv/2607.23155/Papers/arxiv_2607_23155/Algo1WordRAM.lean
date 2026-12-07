module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasine Babu, Pratik Ghosal, Cipriyano
   Simoes, "Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155,
   https://arxiv.org/abs/2607.23155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.CountingLoop
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2607_23155.GeneralBounds

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Implementation of Algorithm 1 (Section 4)

This module formalizes a concrete standard word-RAM program (`Cslib.WordRAM`) realizing
**Algorithm 1** (`algo:evchalin11`, **Theorem `thm:bound1`**, **Theorem `thm:improvedboundalgo1`**,
and the degree-`≥ 4` Corollary at `main.tex:697-701`) of Babu–Ghosal–Simoes (`arXiv:2607.23155`).

Given the Halin decomposition sizes `[n, l]` (vertices `0..l-1` ordered around the anticlockwise
outer cycle `C`, vertices `l..n-1` internal to `T`), `algo1Program` writes the length-prefixed
output `[k] ++ C₁_bits ++ C₂_bits` in at most `24 * n + 26` standard word-RAM instructions
(`algo1_computesListInTime`), decoding 1:1 to `H.algo1C1`, `H.algo1C2`, and `H.algo1Size`
(`algo1_wordRAM_correct`, `algo1_improved_wordRAM_correct`).
-/

public section

namespace Papers.arxiv_2607_23155

open Cslib.WordRAM SimpleGraph

section Algo1WordRAM

/-- Input encoding for Algorithm 1 given a Halin graph decomposition `(T, C)` with `n = |V|`
vertices (`0..l-1` on the anticlockwise cycle `C`, `l..n-1` internal): `[n, l]`. -/
def algo1Encode {V : Type*} [Fintype V] (H : HalinGraph V) : List ℕ :=
  [Fintype.card V, H.cycleLen]

/-- Indicator bit for `C₁` at vertex index `i < n` (`0..l-1` cycle, `l..n-1` internal). -/
def algo1C1Bit (l i : ℕ) : ℕ :=
  if i < l then 1 - i % 2 else 1

/-- Indicator bit for `C₂` at vertex index `i < n` (`0..l-1` cycle, `l..n-1` internal). -/
def algo1C2Bit (l i : ℕ) : ℕ :=
  if i < l then (if i = 0 then l % 2 else i % 2) else 1

/-- Expected output list `[k] ++ C₁_bits ++ C₂_bits` (length `1 + 2 * n`) of Algorithm 1. -/
def algo1ExpectedOutput (n l : ℕ) : List ℕ :=
  ((l + 1) / 2 + (n - l)) ::
    ((List.range n).map (algo1C1Bit l) ++ (List.range n).map (algo1C2Bit l))

/-- The output of Algorithm 1 has length `2 * n + 1`. -/
theorem length_algo1ExpectedOutput (n l : ℕ) :
    (algo1ExpectedOutput n l).length = 2 * n + 1 := by
  simp only [algo1ExpectedOutput, List.length_cons, List.length_append, List.length_map,
    List.length_range]
  omega

/- Register layout (`Fin 12`):
   `0 = n`, `1 = l`, `2 = 1`, `3 = 2`, `4 = out (4)`, `5 = i`,
   `6 = base1 (6)`, `7 = base2 (6 + n)`, `8 = addr`, `9 = val`, `10 = tmp`, `11 = 0`. -/

private def algo1Setup : Code .standard 12 :=
  .seq (.op (.const 2 1)) <|
  .seq (.op (.const 3 2)) <|
  .seq (.op (.const 4 4)) <|
  .seq (.op (.load 0 2)) <|
  .seq (.op (.load 1 3)) <|
  .seq (.op (.bin .add 10 0 0)) <|
  .seq (.op (.bin .add 10 10 2)) <|
  .seq (.op (.store 4 10)) <|
  .seq (.op (.bin .add 9 1 2)) <|
  .seq (.op (.bin .div 9 9 3)) <|
  .seq (.op (.bin .sub 10 0 1)) <|
  .seq (.op (.bin .add 9 9 10)) <|
  .seq (.op (.const 8 5)) <|
  .seq (.op (.store 8 9)) <|
  .seq (.op (.const 6 6)) <|
  .seq (.op (.bin .add 7 6 0)) <|
  (.op (.const 5 0))

private def algo1Loop1 : Code .standard 12 :=
  .loop (.lt 5 0) (
    .seq (.branch (.lt 5 1)
      (.seq (.op (.bin .mod 10 5 3)) (.op (.bin .sub 9 2 10)))
      (.op (.const 9 1))) <|
    .seq (.op (.bin .add 8 6 5)) <|
    .seq (.op (.store 8 9)) <|
    (.op (.bin .add 5 5 2))
  )

private def algo1Loop2 : Code .standard 12 :=
  .loop (.lt 5 0) (
    .seq (.branch (.lt 5 1)
      (.branch (.eq 5 11)
        (.op (.bin .mod 9 1 3))
        (.op (.bin .mod 9 5 3)))
      (.op (.const 9 1))) <|
    .seq (.op (.bin .add 8 7 5)) <|
    .seq (.op (.store 8 9)) <|
    (.op (.bin .add 5 5 2))
  )

/-- Structured standard word-RAM program implementing Algorithm 1 (`algo:evchalin11`):
reads `n = mem 1`, `l = mem 2`, writes `[k] ++ C₁_bits ++ C₂_bits` as a length-prefixed array at
address `4`, and returns register `4`. -/
def algo1Code : Code .standard 12 :=
  .seq algo1Setup (.seq algo1Loop1 (.seq (.op (.const 5 0)) algo1Loop2))

/-- Compiled flat standard word-RAM program for Algorithm 1. -/
def algo1Program : Program .standard 12 :=
  algo1Code.program 4

private lemma algo1Code_exec {w n l : ℕ} (hl : l ≤ n) (hfit : Fits w (2 * n + 6)) :
    ∃ y, ExecWithin w algo1Code (.init [n, l]) y (24 * n + 25) ∧
      outputList y.mem (y.regs 4) = algo1ExpectedOutput n l ∧
      Fits w (y.regs 4 + (algo1ExpectedOutput n l).length) := by
  have f0 : Fits w 0 := fits_zero w
  have f1 : Fits w 1 := Fits.of_le hfit (by omega)
  have f2 : Fits w 2 := Fits.of_le hfit (by omega)
  have f4 : Fits w 4 := Fits.of_le hfit (by omega)
  have f5 : Fits w 5 := Fits.of_le hfit (by omega)
  have f6 : Fits w 6 := Fits.of_le hfit (by omega)
  have h2n1 : Fits w (2 * n + 1) := Fits.of_le hfit (by omega)
  have h2n : Fits w (n + n) := Fits.of_le hfit (by omega)
  have hl1 : Fits w (l + 1) := Fits.of_le hfit (by omega)
  have hdiv : Fits w ((l + 1) / 2) := Fits.of_le hfit (by omega)
  have hsub : Fits w (n - l) := Fits.of_le hfit (by omega)
  have hk : Fits w ((l + 1) / 2 + (n - l)) := Fits.of_le hfit (by omega)
  have h6n : Fits w (6 + n) := Fits.of_le hfit (by omega)
  let x0 : Data 12 := .init [n, l]
  have h_setup : ∃ x1, ExecWithin w algo1Setup x0 x1 17 ∧
      x1.regs 0 = n ∧ x1.regs 1 = l ∧ x1.regs 2 = 1 ∧ x1.regs 3 = 2 ∧
      x1.regs 4 = 4 ∧ x1.regs 6 = 6 ∧ x1.regs 7 = 6 + n ∧
      x1.regs 5 = 0 ∧ x1.regs 11 = 0 ∧
      x1.mem 4 = 2 * n + 1 ∧ x1.mem 5 = (l + 1) / 2 + (n - l) := by
    let s1 := x0.set 2 1
    let s2 := s1.set 3 2
    let s3 := s2.set 4 4
    let s4 := s3.set 0 n
    let s5 := s4.set 1 l
    let s6 := s5.set 10 (n + n)
    let s7 := s6.set 10 (n + n + 1)
    let s8 := s7.write 4 (n + n + 1)
    let s9 := s8.set 9 (l + 1)
    let s10 := s9.set 9 ((l + 1) / 2)
    let s11 := s10.set 10 (n - l)
    let s12 := s11.set 9 ((l + 1) / 2 + (n - l))
    let s13 := s12.set 8 5
    let s14 := s13.write 5 ((l + 1) / 2 + (n - l))
    let s15 := s14.set 6 6
    let s16 := s15.set 7 (6 + n)
    let s17 := s16.set 5 0
    have e1 : ExecWithin (B := .standard) w (.op (.const 2 1)) x0 s1 1 := ExecWithin.const f1
    have e2 : ExecWithin (B := .standard) w (.op (.const 3 2)) s1 s2 1 := ExecWithin.const f2
    have e3 : ExecWithin (B := .standard) w (.op (.const 4 4)) s2 s3 1 := ExecWithin.const f4
    have e4 : ExecWithin (B := .standard) w (.op (.load 0 2)) s3 s4 1 := by
      have h := ExecWithin.load (B := .standard) (w := w) (x := s3) (d := 0) (a := 2)
      simpa [s3, s2, s1, x0, Data.init, s4] using h
    have e5 : ExecWithin (B := .standard) w (.op (.load 1 3)) s4 s5 1 := by
      have h := ExecWithin.load (B := .standard) (w := w) (x := s4) (d := 1) (a := 3)
      simpa [s4, s3, s2, s1, x0, Data.init, s5] using h
    have e6 : ExecWithin w (.op (.bin .add 10 0 0)) s5 s6 1 := by
      have h := ExecWithin.bin (w := w) (x := s5) (f := .add) (d := 10) (i := 0) (j := 0)
        (by simpa [s5, s4] using h2n)
      simpa [s5, s4, s6] using h
    have e7 : ExecWithin w (.op (.bin .add 10 10 2)) s6 s7 1 := by
      have h := ExecWithin.bin (w := w) (x := s6) (f := .add) (d := 10) (i := 10) (j := 2)
        (by simpa [s6, s5, s4, s3, s2, s1, two_mul] using h2n1)
      simpa [s6, s5, s4, s3, s2, s1, s7] using h
    have e8 : ExecWithin (B := .standard) w (.op (.store 4 10)) s7 s8 1 := by
      have h := ExecWithin.store (B := .standard) (w := w) (x := s7) (a := 4) (s := 10)
      simpa [s7, s6, s5, s4, s3, s8] using h
    have e9 : ExecWithin w (.op (.bin .add 9 1 2)) s8 s9 1 := by
      have h := ExecWithin.bin (w := w) (x := s8) (f := .add) (d := 9) (i := 1) (j := 2)
        (by simpa [s8, s7, s6, s5, s4, s3, s2, s1] using hl1)
      simpa [s8, s7, s6, s5, s4, s3, s2, s1, s9] using h
    have e10 : ExecWithin w (.op (.bin .div 9 9 3)) s9 s10 1 := by
      have h := ExecWithin.bin (w := w) (x := s9) (f := .div) (d := 9) (i := 9) (j := 3)
        (by simpa [s9, s8, s7, s6, s5, s4, s3, s2] using hdiv)
      simpa [s9, s8, s7, s6, s5, s4, s3, s2, s10] using h
    have e11 : ExecWithin w (.op (.bin .sub 10 0 1)) s10 s11 1 := by
      have h := ExecWithin.bin (w := w) (x := s10) (f := .sub) (d := 10) (i := 0) (j := 1)
        (by simpa [s10, s9, s8, s7, s6, s5, s4] using hsub)
      simpa [s10, s9, s8, s7, s6, s5, s4, s11] using h
    have e12 : ExecWithin w (.op (.bin .add 9 9 10)) s11 s12 1 := by
      have h := ExecWithin.bin (w := w) (x := s11) (f := .add) (d := 9) (i := 9) (j := 10)
        (by simpa [s11, s10] using hk)
      simpa [s11, s10, s12] using h
    have e13 : ExecWithin (B := .standard) w (.op (.const 8 5)) s12 s13 1 := ExecWithin.const f5
    have e14 : ExecWithin (B := .standard) w (.op (.store 8 9)) s13 s14 1 := by
      have h := ExecWithin.store (B := .standard) (w := w) (x := s13) (a := 8) (s := 9)
      simpa [s13, s12, s14] using h
    have e15 : ExecWithin (B := .standard) w (.op (.const 6 6)) s14 s15 1 := ExecWithin.const f6
    have e16 : ExecWithin w (.op (.bin .add 7 6 0)) s15 s16 1 := by
      have h := ExecWithin.bin (w := w) (x := s15) (f := .add) (d := 7) (i := 6) (j := 0)
        (by simpa [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4] using h6n)
      simpa [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s16] using h
    have e17 : ExecWithin (B := .standard) w (.op (.const 5 0)) s16 s17 1 := ExecWithin.const f0
    refine ⟨s17,
      (e1.seq <| e2.seq <| e3.seq <| e4.seq <| e5.seq <| e6.seq <| e7.seq <| e8.seq <| e9.seq <|
       e10.seq <| e11.seq <| e12.seq <| e13.seq <| e14.seq <| e15.seq <| e16.seq e17).mono
        (by omega), ?_⟩
    refine ⟨by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4],
      by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5],
      by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1],
      by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2],
      by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3],
      by simp [s17, s16, s15],
      by simp [s17, s16],
      by simp [s17],
      by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, x0],
      by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, two_mul],
      by simp [s17, s16, s15, s14]⟩
  obtain ⟨x1, hx1_exec, hN1, hL1, hOne1, hTwo1, hOut1, hB11, hB21, hI1, hZ1, hm41, hm51⟩ := h_setup
  let P1 (j : ℕ) (y : Data 12) : Prop :=
    y.regs 0 = n ∧ y.regs 1 = l ∧ y.regs 2 = 1 ∧ y.regs 3 = 2 ∧
    y.regs 4 = 4 ∧ y.regs 6 = 6 ∧ y.regs 7 = 6 + n ∧ y.regs 11 = 0 ∧
    (∀ i < j, y.mem (6 + i) = algo1C1Bit l i) ∧
    (∀ a, ¬ (6 ≤ a ∧ a < 6 + j) → y.mem a = x1.mem a)
  obtain ⟨x2, hx2_loop, hP1_end, _⟩ := ExecWithin.loop_count (B := .standard) (w := w) (N := n)
    (T := 7) (index := 5) (limit := 0) P1 (fun _ hy ↦ hy.1) (by
      intro y hy hlt_j
      rcases hy with ⟨rN, rL, rOne, rTwo, rOut, rB1, rB2, rZ, hpre, hout⟩
      set j := y.regs 5
      have hbranch : ∃ y1, ExecWithin w
          (.branch (.lt 5 1)
            (.seq (.op (.bin .mod 10 5 3)) (.op (.bin .sub 9 2 10)))
            (.op (.const 9 1))) y y1 4 ∧
          y1.regs 0 = n ∧ y1.regs 1 = l ∧ y1.regs 2 = 1 ∧ y1.regs 3 = 2 ∧
          y1.regs 4 = 4 ∧ y1.regs 6 = 6 ∧ y1.regs 7 = 6 + n ∧
          y1.regs 11 = 0 ∧ y1.regs 5 = j ∧ y1.regs 9 = algo1C1Bit l j ∧
          y1.mem = y.mem := by
        by_cases hjl : j < l
        · have hc : (Cond.lt (r := 12) 5 1).Holds y := by simpa [j, rL] using hjl
          let yA := y.set 10 (j % 2)
          let yB := yA.set 9 (1 - j % 2)
          have ea : ExecWithin w (.op (.bin .mod 10 5 3)) y yA 1 := by
            have h := ExecWithin.bin (w := w) (x := y) (f := .mod) (d := 10) (i := 5) (j := 3)
              (by simpa [j, rTwo] using Fits.of_le f2 (by omega))
            simpa [j, rTwo, yA] using h
          have eb : ExecWithin w (.op (.bin .sub 9 2 10)) yA yB 1 := by
            have h := ExecWithin.bin (w := w) (x := yA) (f := .sub) (d := 9) (i := 2) (j := 10)
              (by simpa [yA, rOne] using Fits.of_le f1 (by omega))
            simpa [yA, rOne, yB] using h
          refine ⟨yB, (ExecWithin.branch_pos hc (ea.seq eb)).mono (by omega),
            by simp [yB, yA, rN], by simp [yB, yA, rL], by simp [yB, yA, rOne],
            by simp [yB, yA, rTwo], by simp [yB, yA, rOut], by simp [yB, yA, rB1],
            by simp [yB, yA, rB2], by simp [yB, yA, rZ], by simp [yB, yA, j],
            by simp [yB, algo1C1Bit, hjl], by simp [yB, yA]⟩
        · have hc : ¬ (Cond.lt (r := 12) 5 1).Holds y := by simpa [j, rL] using hjl
          let yB := y.set 9 1
          refine ⟨yB, (ExecWithin.branch_neg hc (ExecWithin.const (B := .standard) f1)).mono
              (by omega),
            by simp [yB, rN], by simp [yB, rL], by simp [yB, rOne], by simp [yB, rTwo],
            by simp [yB, rOut], by simp [yB, rB1], by simp [yB, rB2], by simp [yB, rZ],
            by simp [yB, j], by simp [yB, algo1C1Bit, hjl], by simp [yB]⟩
      obtain ⟨y1, hy1_ex, rN1, rL1, rOne1, rTwo1, rOut1, rB11, rB21, rZ1, rI1, rV1, hm1⟩ := hbranch
      let y2 := y1.set 8 (6 + j)
      let y3 := y2.write (6 + j) (algo1C1Bit l j)
      let y4 := y3.set 5 (j + 1)
      have e_add : ExecWithin w (.op (.bin .add 8 6 5)) y1 y2 1 := by
        have h := ExecWithin.bin (w := w) (x := y1) (f := .add) (d := 8) (i := 6) (j := 5)
          (by simpa [rB11, rI1] using Fits.of_le hfit (by omega))
        simpa [rB11, rI1, y2] using h
      have e_st : ExecWithin (B := .standard) w (.op (.store 8 9)) y2 y3 1 := by
        have h := ExecWithin.store (B := .standard) (w := w) (x := y2) (a := 8) (s := 9)
        simpa [y2, rV1, y3] using h
      have e_inc : ExecWithin w (.op (.bin .add 5 5 2)) y3 y4 1 := by
        have h := ExecWithin.bin (w := w) (x := y3) (f := .add) (d := 5) (i := 5) (j := 2)
          (by simpa [y3, y2, rI1, rOne1] using Fits.of_le hfit (by omega))
        simpa [y3, y2, rI1, rOne1, y4] using h
      have hstep := prefix_write_step (m₀ := x1.mem) (m := y.mem) (z := y4.mem) (d := 6) (j := j)
        (e := algo1C1Bit l) hpre hout (by simp [y4, y3, y2, hm1])
      refine ⟨y4, (hy1_ex.seq <| e_add.seq <| e_st.seq e_inc).mono (by omega),
        ⟨by simp [y4, y3, y2, rN1], by simp [y4, y3, y2, rL1], by simp [y4, y3, y2, rOne1],
         by simp [y4, y3, y2, rTwo1], by simp [y4, y3, y2, rOut1], by simp [y4, y3, y2, rB11],
         by simp [y4, y3, y2, rB21], by simp [y4, y3, y2, rZ1], hstep.1, hstep.2⟩,
        by simp [y4]⟩)
    (by omega)
    ⟨hN1, hL1, hOne1, hTwo1, hOut1, hB11, hB21, hZ1, fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
  let x2' := x2.set 5 0
  have hx2'_exec : ExecWithin (B := .standard) w (.op (.const 5 0)) x2 x2' 1 := ExecWithin.const f0
  rcases hP1_end with ⟨hN2, hL2, hOne2, hTwo2, hOut2, hB12, hB22, hZ2, hc1_mem, hframe1⟩
  let P2 (j : ℕ) (y : Data 12) : Prop :=
    y.regs 0 = n ∧ y.regs 1 = l ∧ y.regs 2 = 1 ∧ y.regs 3 = 2 ∧
    y.regs 4 = 4 ∧ y.regs 6 = 6 ∧ y.regs 7 = 6 + n ∧ y.regs 11 = 0 ∧
    (∀ i < j, y.mem (6 + n + i) = algo1C2Bit l i) ∧
    (∀ a, ¬ (6 + n ≤ a ∧ a < 6 + n + j) → y.mem a = x2.mem a)
  obtain ⟨x3, hx3_loop, hP2_end, _⟩ := ExecWithin.loop_count (B := .standard) (w := w) (N := n)
    (T := 8) (index := 5) (limit := 0) (x := x2') P2 (fun _ hy ↦ hy.1) (by
      intro y hy hlt_j
      rcases hy with ⟨rN, rL, rOne, rTwo, rOut, rB1, rB2, rZ, hpre, hout⟩
      set j := y.regs 5
      have hbranch : ∃ y1, ExecWithin w
          (.branch (.lt 5 1)
            (.branch (.eq 5 11)
              (.op (.bin .mod 9 1 3))
              (.op (.bin .mod 9 5 3)))
            (.op (.const 9 1))) y y1 5 ∧
          y1.regs 0 = n ∧ y1.regs 1 = l ∧ y1.regs 2 = 1 ∧ y1.regs 3 = 2 ∧
          y1.regs 4 = 4 ∧ y1.regs 6 = 6 ∧ y1.regs 7 = 6 + n ∧
          y1.regs 11 = 0 ∧ y1.regs 5 = j ∧ y1.regs 9 = algo1C2Bit l j ∧
          y1.mem = y.mem := by
        by_cases hjl : j < l
        · have hc1 : (Cond.lt (r := 12) 5 1).Holds y := by simpa [j, rL] using hjl
          by_cases hj0 : j = 0
          · have hc2 : (Cond.eq (r := 12) 5 11).Holds y := by simpa [j, rZ] using hj0
            let yB := y.set 9 (l % 2)
            have eb : ExecWithin w (.op (.bin .mod 9 1 3)) y yB 1 := by
              have h := ExecWithin.bin (w := w) (x := y) (f := .mod) (d := 9) (i := 1) (j := 3)
                (by simpa [rL, rTwo] using Fits.of_le f2 (by omega))
              simpa [rL, rTwo, yB] using h
            have hl0 : 0 < l := by omega
            refine ⟨yB,
              (ExecWithin.branch_pos hc1 (ExecWithin.branch_pos hc2 eb)).mono (by omega),
              by simp [yB, rN], by simp [yB, rL], by simp [yB, rOne], by simp [yB, rTwo],
              by simp [yB, rOut], by simp [yB, rB1], by simp [yB, rB2], by simp [yB, rZ],
              by simp [yB, j], by simp [yB, algo1C2Bit, hj0, hl0], by simp [yB]⟩
          · have hc2 : ¬ (Cond.eq (r := 12) 5 11).Holds y := by simpa [j, rZ] using hj0
            let yB := y.set 9 (j % 2)
            have eb : ExecWithin w (.op (.bin .mod 9 5 3)) y yB 1 := by
              have h := ExecWithin.bin (w := w) (x := y) (f := .mod) (d := 9) (i := 5) (j := 3)
                (by simpa [j, rTwo] using Fits.of_le f2 (by omega))
              simpa [j, rTwo, yB] using h
            refine ⟨yB,
              (ExecWithin.branch_pos hc1 (ExecWithin.branch_neg hc2 eb)).mono (by omega),
              by simp [yB, rN], by simp [yB, rL], by simp [yB, rOne], by simp [yB, rTwo],
              by simp [yB, rOut], by simp [yB, rB1], by simp [yB, rB2], by simp [yB, rZ],
              by simp [yB, j], by simp [yB, algo1C2Bit, hjl, hj0], by simp [yB]⟩
        · have hc1 : ¬ (Cond.lt (r := 12) 5 1).Holds y := by simpa [j, rL] using hjl
          let yB := y.set 9 1
          refine ⟨yB, (ExecWithin.branch_neg hc1 (ExecWithin.const (B := .standard) f1)).mono
              (by omega),
            by simp [yB, rN], by simp [yB, rL], by simp [yB, rOne], by simp [yB, rTwo],
            by simp [yB, rOut], by simp [yB, rB1], by simp [yB, rB2], by simp [yB, rZ],
            by simp [yB, j], by simp [yB, algo1C2Bit, hjl], by simp [yB]⟩
      obtain ⟨y1, hy1_ex, rN1, rL1, rOne1, rTwo1, rOut1, rB11, rB21, rZ1, rI1, rV1, hm1⟩ := hbranch
      let y2 := y1.set 8 (6 + n + j)
      let y3 := y2.write (6 + n + j) (algo1C2Bit l j)
      let y4 := y3.set 5 (j + 1)
      have e_add : ExecWithin w (.op (.bin .add 8 7 5)) y1 y2 1 := by
        have h := ExecWithin.bin (w := w) (x := y1) (f := .add) (d := 8) (i := 7) (j := 5)
          (by simpa [rB21, rI1] using Fits.of_le hfit (by omega))
        simpa [rB21, rI1, y2] using h
      have e_st : ExecWithin (B := .standard) w (.op (.store 8 9)) y2 y3 1 := by
        have h := ExecWithin.store (B := .standard) (w := w) (x := y2) (a := 8) (s := 9)
        simpa [y2, rV1, y3] using h
      have e_inc : ExecWithin w (.op (.bin .add 5 5 2)) y3 y4 1 := by
        have h := ExecWithin.bin (w := w) (x := y3) (f := .add) (d := 5) (i := 5) (j := 2)
          (by simpa [y3, y2, rI1, rOne1] using Fits.of_le hfit (by omega))
        simpa [y3, y2, rI1, rOne1, y4] using h
      have hstep := prefix_write_step (m₀ := x2.mem) (m := y.mem) (z := y4.mem) (d := 6 + n)
        (j := j) (e := algo1C2Bit l) hpre hout (by simp [y4, y3, y2, hm1])
      refine ⟨y4, (hy1_ex.seq <| e_add.seq <| e_st.seq e_inc).mono (by omega),
        ⟨by simp [y4, y3, y2, rN1], by simp [y4, y3, y2, rL1], by simp [y4, y3, y2, rOne1],
         by simp [y4, y3, y2, rTwo1], by simp [y4, y3, y2, rOut1], by simp [y4, y3, y2, rB11],
         by simp [y4, y3, y2, rB21], by simp [y4, y3, y2, rZ1], hstep.1, hstep.2⟩,
        by simp [y4]⟩)
    (by simp [x2'])
    ⟨by simp [x2', hN2], by simp [x2', hL2], by simp [x2', hOne2], by simp [x2', hTwo2],
     by simp [x2', hOut2], by simp [x2', hB12], by simp [x2', hB22], by simp [x2', hZ2],
     fun _ h ↦ by simp [x2'] at h, fun _ _ ↦ rfl⟩
  rcases hP2_end with ⟨_, _, _, _, hOut3, _, _, _, hc2_mem, hframe2⟩
  have h_exec : ExecWithin w algo1Code x0 x3 (24 * n + 25) :=
    (hx1_exec.seq (hx2_loop.seq (hx2'_exec.seq hx3_loop))).mono (by simp [x2', hI1]; omega)
  have h_out : outputList x3.mem (x3.regs 4) = algo1ExpectedOutput n l := by
    rw [hOut3, outputList_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [hframe2 4 (by omega), hframe1 4 (by omega), hm41, length_algo1ExpectedOutput]
    · intro ⟨idx, hidx⟩
      simp only [length_algo1ExpectedOutput] at hidx
      by_cases h0 : idx = 0
      · subst h0
        change x3.mem 5 = (algo1ExpectedOutput n l)[0]
        rw [hframe2 5 (by omega), hframe1 5 (by omega), hm51]
        rfl
      · by_cases h1 : idx ≤ n
        · have hlt : idx - 1 < n := by omega
          have heq_addr : 4 + 1 + idx = 6 + (idx - 1) := by omega
          change x3.mem (4 + 1 + idx) = (algo1ExpectedOutput n l)[idx]
          rw [heq_addr, hframe2 (6 + (idx - 1)) (by omega), hc1_mem (idx - 1) hlt]
          cases idx with
          | zero => exact absurd rfl h0
          | succ m =>
            simp only [algo1ExpectedOutput, List.getElem_cons_succ]
            rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_range]
            rfl
        · have hlt : idx - 1 - n < n := by omega
          have heq_addr : 4 + 1 + idx = 6 + n + (idx - 1 - n) := by omega
          change x3.mem (4 + 1 + idx) = (algo1ExpectedOutput n l)[idx]
          rw [heq_addr, hc2_mem (idx - 1 - n) hlt]
          cases idx with
          | zero => exact absurd rfl h0
          | succ m =>
            simp only [algo1ExpectedOutput, List.getElem_cons_succ]
            rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
            simp only [List.length_map, List.length_range]
            rfl
  exact ⟨x3, h_exec, h_out, by
    rw [hOut3, length_algo1ExpectedOutput]; exact Fits.of_le hfit (by omega)⟩

/-- **Linear-time Word-RAM certification of Algorithm 1 (`thm:bound1`, `thm:improvedboundalgo1`,
Corollary at `main.tex:697-701`)**: `algo1Program` computes `[k] ++ C₁_bits ++ C₂_bits` in at most
`24 * |V| + 26` standard word-RAM instructions for every Halin graph `H` at every word width `w`
with `2 * |V| + 6 < 2 ^ w`. -/
theorem algo1_computesListInTime (V : Type*) [Fintype V] :
    algo1Program.ComputesListInTime
      (fun _ (H : HalinGraph V) ↦ algo1Encode H)
      (fun _ _ ↦ 24 * Fintype.card V + 26)
      (fun _ w ↦ Fits w (2 * Fintype.card V + 6))
      (fun H ↦ algo1ExpectedOutput (Fintype.card V) H.cycleLen) := by
  exact Code.computesListInTime_program algo1Code 4 fun H w hw _ ↦
    algo1Code_exec (by have := H.card_internalFinset_add_cycleLen; omega) hw

/-- Exact correspondence between the Word-RAM output `algo1ExpectedOutput` of `algo1Program` and
the mathematical Algorithm 1 eternal vertex cover class `algo1Class H = {algo1C1 H, algo1C2 H}`
and its size `algo1Size H` (**Theorem `thm:bound1`**). -/
theorem algo1_wordRAM_correct {V : Type*} [Fintype V] (H : HalinGraph V) :
    ((H.cycleLen + 1) / 2 + (Fintype.card V - H.cycleLen) = algo1Size H) ∧
    (∀ i : ℕ, (hi : i < H.cycleLen) →
      (algo1C1Bit H.cycleLen i = 1 ↔ H.cycle (i : ZMod H.cycleLen) ∈ algo1C1 H) ∧
      (algo1C2Bit H.cycleLen i = 1 ↔ H.cycle (i : ZMod H.cycleLen) ∈ algo1C2 H)) ∧
    (∀ i : ℕ, H.cycleLen ≤ i → algo1C1Bit H.cycleLen i = 1 ∧ algo1C2Bit H.cycleLen i = 1) ∧
    IsEternalVertexCoverClassOfSize H.graph (algo1Size H) (algo1Class H) ∧
    2 * algo1Size H ≤ 3 * mvc H.graph ∧
    algo1Size H ≤ (3 * Fintype.card V + 3) / 4 := by
  classical
  have _ : NeZero H.cycleLen := ⟨H.cycleLen_ne_zero⟩
  have hl3 := H.three_le_cycleLen
  have hcard := H.card_internalFinset_add_cycleLen
  have hsz : (H.cycleLen + 1) / 2 + (Fintype.card V - H.cycleLen) = algo1Size H := by
    let Q1 : Finset V :=
      (Finset.univ.filter fun i : ZMod H.cycleLen ↦ i.val % 2 = 0).image H.cycle
    have hdisj : Disjoint H.internalFinset Q1 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv2 with ⟨i, _, rfl⟩
      exact not_isTreeInternal_of_isTreeLeaf (H.isTreeLeaf_cycle i)
        ((H.mem_internalFinset_iff _).mp hv1)
    have hunion : ((H.internalFinset ∪ Q1 : Finset V) : Set V) = algo1C1 H := by
      ext v
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, H.mem_internalFinset_iff, Q1,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hi | ⟨i, hev, rfl⟩)
        · exact mem_algo1C1_of_internal H hi
        · exact (cycle_mem_algo1C1_iff H i).mpr hev
      · intro hv
        rcases H.isTreeLeaf_or_isTreeInternal v with hl | hi
        · obtain ⟨i, rfl⟩ := (H.isTreeLeaf_iff_mem_range v).mp hl
          exact Or.inr ⟨i, (cycle_mem_algo1C1_iff H i).mp hv, rfl⟩
        · exact Or.inl hi
    have hQ1_card : Q1.card = (H.cycleLen + 1) / 2 := by
      rw [Finset.card_image_of_injective _ H.cycle_injective]
      have hbij : (Finset.univ.filter fun i : ZMod H.cycleLen ↦ i.val % 2 = 0).card =
          (Finset.range H.cycleLen |>.filter fun k ↦ k % 2 = 0).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt i), hi⟩
        · intro a _ b _ h; exact ZMod.val_injective _ h
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          refine ⟨(k : ZMod H.cycleLen), ?_, ZMod.val_natCast_of_lt hk.1⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hk.1]
          exact hk.2
      rw [hbij]
      clear hbij Q1 hdisj hunion
      generalize H.cycleLen = m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp)]; omega
        · omega
    have henc := algo1C1_encard H
    rw [← hunion, Set.encard_coe_eq_coe_finsetCard, Finset.card_union_of_disjoint hdisj,
      hQ1_card] at henc
    have hnat : H.internalFinset.card + (H.cycleLen + 1) / 2 = algo1Size H :=
      Nat.cast_injective henc
    omega
  refine ⟨hsz, ?_, ?_, algo1_isEternalVertexCoverClass H, ?_, algo1Size_le_three_quarters_ceil H⟩
  · intro i hi
    have hval : (i : ZMod H.cycleLen).val = i := ZMod.val_natCast_of_lt hi
    constructor
    · rw [cycle_mem_algo1C1_iff, hval]
      unfold algo1C1Bit
      simp only [hi, ↓reduceIte]
      omega
    · have h2 : H.cycle (i : ZMod H.cycleLen) ∈ algo1C2 H ↔
          H.cycle ((i : ZMod H.cycleLen) - 1) ∈ algo1C1 H := by
        have h := cycle_mem_algo1C2_iff H ((i : ZMod H.cycleLen) - 1)
        rwa [sub_add_cancel] at h
      rw [h2, cycle_mem_algo1C1_iff]
      unfold algo1C2Bit
      simp only [hi, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte, Nat.cast_zero, zero_sub]
        have hneg1 : (-1 : ZMod H.cycleLen).val = H.cycleLen - 1 := by
          have _ : Fact (1 < H.cycleLen) := ⟨by omega⟩
          rw [ZMod.neg_val]
          have h1ne : (1 : ZMod H.cycleLen) ≠ 0 := one_ne_zero
          simp only [h1ne, ↓reduceIte, ZMod.val_one]
        rw [hneg1]; omega
      · simp only [hi0, ↓reduceIte]
        have hsub : ((i : ZMod H.cycleLen) - 1).val = i - 1 := by
          have heq : (i : ZMod H.cycleLen) - 1 = ((i - 1 : ℕ) : ZMod H.cycleLen) := by
            cases i with
            | zero => exact absurd rfl hi0
            | succ m => push_cast; ring
          rw [heq, ZMod.val_natCast_of_lt (by omega)]
        rw [hsub]; omega
  · intro i hi
    have hnot : ¬ i < H.cycleLen := by omega
    simp [algo1C1Bit, algo1C2Bit, hnot]
  · have h34 := four_mul_algo1Size_le_three_mul_card H
    have hmvc := H.card_add_one_le_two_mul_mvc
    omega

/-- Under the hypotheses of **Theorem `thm:improvedboundalgo1`** (or the degree-`≥ 4` corollary at
`main.tex:697-701`), the same linear-time word-RAM program `algo1Program` outputs an eternal vertex
cover class of size at most `(4/3) * mvc H.graph`. -/
theorem algo1_improved_wordRAM_correct {V : Type*} [Fintype V] (H : HalinGraph V)
    [DecidableRel H.tree.Adj]
    (hcond : 9 * Fintype.card V ≤ 16 * mvc H.graph ∨
             2 * Fintype.card V ≤ 3 * H.cycleLen ∨
             ∀ v : V, IsTreeInternal H.tree v → 4 ≤ H.tree.degree v) :
    3 * algo1Size H ≤ 4 * mvc H.graph ∧
    IsEternalVertexCoverClassOfSize H.graph (algo1Size H) (algo1Class H) := by
  refine ⟨?_, algo1_isEternalVertexCoverClass H⟩
  rcases hcond with h1 | h2 | h3
  · exact (algo1_four_thirds_of_high_mvc_or_many_leaves H (Or.inl h1)).1
  · exact (algo1_four_thirds_of_high_mvc_or_many_leaves H (Or.inr h2)).1
  · exact (algo1_four_thirds_of_internal_deg_ge_four H h3).1

end Algo1WordRAM

end Papers.arxiv_2607_23155
