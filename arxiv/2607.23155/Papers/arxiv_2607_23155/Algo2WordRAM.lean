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

/-!
# Linear-Time Word-RAM Implementation of Repaired Algorithm 2 (Section 5)

This module formalizes a concrete standard word-RAM program (`Cslib.WordRAM`) realizing the
repaired **Algorithm 2** (`algo:main`, **Theorem `thm:main_caterpillar_bound`**) of
Babu–Ghosal–Simoes (`arXiv:2607.23155`) for non-wheel caterpillar Halin graphs.

Given the spine/cycle sizes `[s, l]`, the vertex-cover indicators on `P(T)` and `C`, and the spine
parent index of every cycle leaf (`Algo2Instance.encode`), `algo2Program` computes leaf degrees and
occupied-leaf flags in one pass over `C`, constructs `[|C₁|] ++ P₁ ++ Q₁ ++ P₂ ++ Q₂` in linear
passes, and halts within `36 * s + 34 * l + 51` standard word-RAM instructions
(`algo2_computesListInTime`).
-/

public section

namespace Papers.arxiv_2607_23155

open Cslib.WordRAM

section Algo2WordRAM

/-- Bundled finite instance for the Word-RAM implementation of repaired Algorithm 2:
spine size `s ≥ 2`, cycle size `l ≥ 3`, `{0,1}` indicators `inSpine : Fin s → ℕ` and
`inCycle : Fin l → ℕ`, and parent pointers `parent : Fin l → Fin s`. -/
structure Algo2Instance where
  /-- Number of spine vertices `s = |P(T)|`. -/
  s : ℕ
  /-- Number of cycle vertices `l = |V(C)|`. -/
  l : ℕ
  /-- Non-wheel spine length `s ≥ 2`. -/
  two_le_s : 2 ≤ s
  /-- Outer cycle length `l ≥ 3`. -/
  three_le_l : 3 ≤ l
  /-- `0/1` indicator of `sp.vert i ∈ S`. -/
  inSpine : Fin s → ℕ
  /-- `0/1` indicator of `H.cycle t ∈ S`. -/
  inCycle : Fin l → ℕ
  /-- Each `inSpine i` is `0` or `1`. -/
  inSpine_bit : ∀ i, inSpine i = 0 ∨ inSpine i = 1
  /-- Each `inCycle t` is `0` or `1`. -/
  inCycle_bit : ∀ t, inCycle t = 0 ∨ inCycle t = 1
  /-- Unique spine parent of cycle leaf `t`. -/
  parent : Fin l → Fin s

/-- Flat Word-RAM input encoding `[s, l] ++ inSpine ++ inCycle ++ parent`
(length `2 + s + 2 * l`). -/
def Algo2Instance.encode (I : Algo2Instance) : List ℕ :=
  [I.s, I.l] ++
    (List.ofFn I.inSpine ++ List.ofFn I.inCycle ++ List.ofFn (fun t ↦ (I.parent t).val))

/-- Length of `I.encode`. -/
theorem Algo2Instance.length_encode (I : Algo2Instance) :
    I.encode.length = 2 + I.s + 2 * I.l := by
  simp only [Algo2Instance.encode, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn]
  omega

/-- Number of cycle leaves whose spine parent is `p`. -/
@[expose] def Algo2Instance.leafDeg (I : Algo2Instance) (p : ℕ) : ℕ :=
  ((List.range I.l).filter
    (fun t ↦ if ht : t < I.l then (I.parent ⟨t, ht⟩).val = p else false)).length

/-- Indicator (`0/1`) whether spine vertex `p` has a cycle leaf with `inCycle t = 1`. -/
@[expose] def Algo2Instance.hasCycInS (I : Algo2Instance) (p : ℕ) : ℕ :=
  if ∃ (t : Fin I.l), (I.parent t).val = p ∧ I.inCycle t = 1 then 1 else 0

/-- Output bit `P₁[i]` computed by repaired Algorithm 2. -/
@[expose] def Algo2Instance.p1Bit (I : Algo2Instance) (i : ℕ) : ℕ :=
  if hi : i < I.s then
    if i + 1 < I.s then
      if I.inSpine ⟨i, hi⟩ = 1 ∨ I.hasCycInS (i + 1) = 1 ∨ (0 < i ∧ 2 ≤ I.leafDeg i) then 1 else 0
    else 1
  else 0

/-- Output bit `Q₁[t]` computed by repaired Algorithm 2. -/
@[expose] def Algo2Instance.q1Bit (I : Algo2Instance) (t : ℕ) : ℕ :=
  if ht : t < I.l then I.inCycle ⟨t, ht⟩ else 0

/-- Output bit `P₂[i]` computed by repaired Algorithm 2. -/
@[expose] def Algo2Instance.p2Bit (I : Algo2Instance) (i : ℕ) : ℕ :=
  if i = 0 then 1 else I.p1Bit (i - 1)

/-- Output bit `Q₂[t]` computed by repaired Algorithm 2. -/
@[expose] def Algo2Instance.q2Bit (I : Algo2Instance) (t : ℕ) : ℕ :=
  if t = 0 then I.q1Bit (I.l - 1) else I.q1Bit (t - 1)

/-- Total configuration size `|C₁| = ∑ P₁ + ∑ Q₁`. -/
@[expose] def Algo2Instance.c1Count (I : Algo2Instance) : ℕ :=
  ((List.range I.s).map I.p1Bit).sum + ((List.range I.l).map I.q1Bit).sum

theorem Algo2Instance.hasCycInS_eq_one_iff (I : Algo2Instance) (p : ℕ) :
    I.hasCycInS p = 1 ↔ ∃ (t : Fin I.l), (I.parent t).val = p ∧ I.inCycle t = 1 := by
  unfold Algo2Instance.hasCycInS; simp

theorem Algo2Instance.p1Bit_eq_zero_or_one (I : Algo2Instance) (i : ℕ) :
    I.p1Bit i = 0 ∨ I.p1Bit i = 1 := by
  unfold Algo2Instance.p1Bit; split_ifs <;> simp

theorem Algo2Instance.p1Bit_eq_one_iff_of_lt (I : Algo2Instance) {i : ℕ} (hi : i < I.s)
    (hlt : i + 1 < I.s) :
    I.p1Bit i = 1 ↔
      I.inSpine ⟨i, hi⟩ = 1 ∨ I.hasCycInS (i + 1) = 1 ∨ (0 < i ∧ 2 ≤ I.leafDeg i) := by
  unfold Algo2Instance.p1Bit
  simp only [hi, ↓reduceDIte, hlt, ↓reduceIte, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

theorem Algo2Instance.p1Bit_eq_one_of_last (I : Algo2Instance) {i : ℕ} (hi : i < I.s)
    (hlast : ¬ i + 1 < I.s) : I.p1Bit i = 1 := by
  unfold Algo2Instance.p1Bit; simp [hi, hlast]

theorem Algo2Instance.q1Bit_of_lt (I : Algo2Instance) {t : ℕ} (ht : t < I.l) :
    I.q1Bit t = I.inCycle ⟨t, ht⟩ := by
  unfold Algo2Instance.q1Bit; simp [ht]

theorem Algo2Instance.p2Bit_zero (I : Algo2Instance) : I.p2Bit 0 = 1 := rfl

theorem Algo2Instance.p2Bit_of_ne_zero (I : Algo2Instance) {i : ℕ} (hi : i ≠ 0) :
    I.p2Bit i = I.p1Bit (i - 1) := by
  unfold Algo2Instance.p2Bit; simp [hi]

theorem Algo2Instance.q2Bit_zero (I : Algo2Instance) : I.q2Bit 0 = I.q1Bit (I.l - 1) := rfl

theorem Algo2Instance.q2Bit_of_ne_zero (I : Algo2Instance) {t : ℕ} (ht : t ≠ 0) :
    I.q2Bit t = I.q1Bit (t - 1) := by
  unfold Algo2Instance.q2Bit; simp [ht]

private lemma sum_map_range_eq_length_filter {n : ℕ} {f : ℕ → ℕ}
    (hbit : ∀ i < n, f i = 0 ∨ f i = 1) :
    ((List.range n).map f).sum = ((List.range n).filter (fun i ↦ f i = 1)).length := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.filter_append, List.length_append,
      ih (fun i hi ↦ hbit i (by omega))]
    rcases hbit m (Nat.lt_succ_self m) with h | h <;> simp [h]

theorem Algo2Instance.c1Count_eq_length_filter (I : Algo2Instance) :
    I.c1Count =
      ((List.range I.s).filter (fun i ↦ I.p1Bit i = 1)).length +
      ((List.range I.l).filter (fun t ↦ I.q1Bit t = 1)).length := by
  rw [Algo2Instance.c1Count,
    sum_map_range_eq_length_filter (fun i _ ↦ I.p1Bit_eq_zero_or_one i),
    sum_map_range_eq_length_filter (fun t ht ↦ by rw [I.q1Bit_of_lt ht]; exact I.inCycle_bit _)]

/-- Expected output list `[|C₁|] ++ P₁ ++ Q₁ ++ P₂ ++ Q₂` (length `2 * (s + l) + 1`). -/
def Algo2Instance.expectedOutput (I : Algo2Instance) : List ℕ :=
  I.c1Count ::
    ((List.range I.s).map I.p1Bit ++ (List.range I.l).map I.q1Bit ++
     (List.range I.s).map I.p2Bit ++ (List.range I.l).map I.q2Bit)

/-- Length of `I.expectedOutput`. -/
theorem Algo2Instance.length_expectedOutput (I : Algo2Instance) :
    I.expectedOutput.length = 2 * (I.s + I.l) + 1 := by
  simp only [Algo2Instance.expectedOutput, List.length_cons, List.length_append, List.length_map,
    List.length_range]
  omega

/- Register layout (`Fin 16`):
   `0 = s`, `1 = l`, `2 = 1`, `3 = 2`, `4 = 0`, `5 = i`, `6 = k`, `7 = out`,
   `8 = b1`, `9 = b2`, `10 = b3`, `11 = b4`, `12 = addr`, `13 = val`, `14 = tmp`, `15 = tmp2`. -/

private def algo2Setup1 : Code .standard 16 :=
  .seq (.op (.const 2 1)) <| .seq (.op (.const 3 2)) <|
  .seq (.op (.load 0 2)) <| .seq (.op (.load 1 3)) <|
  .seq (.op (.const 12 3)) <| .seq (.op (.bin .add 8 12 0)) <|
  .seq (.op (.bin .add 9 8 1)) <| .seq (.op (.bin .add 10 9 1)) <|
  .seq (.op (.bin .add 11 10 0)) <| .seq (.op (.bin .add 7 11 0)) <|
  (.op (.const 5 0))

private def algo2Loop1Prefix : Code .standard 16 :=
  .seq (.op (.bin .add 12 9 5)) <| .seq (.op (.load 14 12)) <|
  .seq (.op (.bin .add 12 11 14)) <| .seq (.op (.load 13 12)) <|
  .seq (.op (.bin .add 13 13 2)) <| .seq (.op (.store 12 13)) <|
  .seq (.op (.bin .add 12 8 5)) (.op (.load 13 12))

private def algo2Loop1Branch : Code .standard 16 :=
  .branch (.lt 4 13)
    (.seq (.op (.bin .add 12 10 14)) (.op (.store 12 2)))
    (.op (.copy 14 14))

private def algo2Loop1 : Code .standard 16 :=
  .loop (.lt 5 1) (.seq algo2Loop1Prefix (.seq algo2Loop1Branch (.op (.bin .add 5 5 2))))

private def algo2Setup2 : Code .standard 16 :=
  .seq (.op (.const 8 3)) <| .seq (.op (.bin .add 9 10 4)) <|
  .seq (.op (.bin .add 10 11 4)) <| .seq (.op (.bin .add 11 7 3)) <|
  .seq (.op (.const 6 0)) <| (.op (.const 5 0))

private def algo2Loop2 : Code .standard 16 :=
  .loop (.lt 5 0) (
    .seq (.op (.bin .add 14 5 2)) <|
    .seq (.branch (.lt 14 0)
      (.seq (.op (.bin .add 12 8 5)) <| .seq (.op (.load 13 12)) <|
       .seq (.op (.bin .add 12 9 14)) <| .seq (.op (.load 15 12)) <|
       .seq (.op (.bin .or 13 13 15)) <|
       (.branch (.lt 4 5)
         (.seq (.op (.bin .add 12 10 5)) <| .seq (.op (.load 15 12)) <|
          (.branch (.lt 15 3) (.op (.copy 13 13)) (.op (.const 13 1))))
         (.op (.copy 13 13))))
      (.op (.const 13 1))) <|
    .seq (.op (.bin .add 12 11 5)) <| .seq (.op (.store 12 13)) <|
    .seq (.op (.bin .add 6 6 13)) <| (.op (.bin .add 5 5 2)))

private def algo2Setup3 : Code .standard 16 :=
  .seq (.op (.bin .add 8 8 0)) <| .seq (.op (.bin .add 9 11 0)) <| (.op (.const 5 0))

private def algo2Loop3 : Code .standard 16 :=
  .loop (.lt 5 1) (
    .seq (.op (.bin .add 12 8 5)) <| .seq (.op (.load 13 12)) <|
    .seq (.op (.bin .add 12 9 5)) <| .seq (.op (.store 12 13)) <|
    .seq (.op (.bin .add 6 6 13)) <| (.op (.bin .add 5 5 2)))

private def algo2Setup4 : Code .standard 16 :=
  .seq (.op (.bin .add 10 9 1)) <| (.op (.const 5 0))

private def algo2Loop4 : Code .standard 16 :=
  .loop (.lt 5 0) (
    .seq (.branch (.eq 5 4)
      (.op (.const 13 1))
      (.seq (.op (.bin .sub 14 5 2)) <| .seq (.op (.bin .add 12 11 14)) <| (.op (.load 13 12)))) <|
    .seq (.op (.bin .add 12 10 5)) <| .seq (.op (.store 12 13)) <| (.op (.bin .add 5 5 2)))

private def algo2Setup5 : Code .standard 16 :=
  .seq (.op (.bin .add 11 10 0)) <| (.op (.const 5 0))

private def algo2Loop5 : Code .standard 16 :=
  .loop (.lt 5 1) (
    .seq (.branch (.eq 5 4) (.op (.bin .sub 14 1 2)) (.op (.bin .sub 14 5 2))) <|
    .seq (.op (.bin .add 12 8 14)) <| .seq (.op (.load 13 12)) <|
    .seq (.op (.bin .add 12 11 5)) <| .seq (.op (.store 12 13)) <| (.op (.bin .add 5 5 2)))

private def algo2Finish : Code .standard 16 :=
  .seq (.op (.bin .add 12 7 2)) <| .seq (.op (.store 12 6)) <|
  .seq (.op (.bin .add 14 0 1)) <| .seq (.op (.bin .add 14 14 14)) <|
  .seq (.op (.bin .add 14 14 2)) <| (.op (.store 7 14))

private def algo2Part1 : Code .standard 16 :=
  .seq algo2Setup1 <| .seq algo2Loop1 <| .seq algo2Setup2 algo2Loop2

private def algo2Part2 : Code .standard 16 :=
  .seq algo2Setup3 <| .seq algo2Loop3 <| .seq algo2Setup4 <| .seq algo2Loop4 <|
  .seq algo2Setup5 <| .seq algo2Loop5 algo2Finish

/-- Structured standard word-RAM program implementing repaired Algorithm 2 (`algo:main`):
computes `[|C₁|] ++ P₁ ++ Q₁ ++ P₂ ++ Q₂` in linear time and returns register `7`. -/
def algo2Code : Code .standard 16 :=
  .seq algo2Part1 algo2Part2

/-- Compiled flat standard word-RAM program for repaired Algorithm 2. -/
def algo2Program : Program .standard 16 :=
  algo2Code.program 7

/-! ### Clean single-step Word-RAM execution helpers -/

private lemma execAdd {w r : ℕ} {x : Data r} {d i j : Fin r} {vi vj : ℕ}
    (hi : x.regs i = vi) (hj : x.regs j = vj) (hf : Fits w (vi + vj)) :
    ExecWithin w (.op (.bin .add d i j)) x (x.set d (vi + vj)) 1 := by
  have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := d) (i := i) (j := j)
    (by rw [hi, hj]; exact hf)
  rwa [hi, hj] at h

private lemma execSub {w r : ℕ} {x : Data r} {d i j : Fin r} {vi vj : ℕ}
    (hi : x.regs i = vi) (hj : x.regs j = vj) (hf : Fits w (vi - vj)) :
    ExecWithin w (.op (.bin .sub d i j)) x (x.set d (vi - vj)) 1 := by
  have h := ExecWithin.bin (w := w) (x := x) (f := .sub) (d := d) (i := i) (j := j)
    (by rw [hi, hj]; exact hf)
  rwa [hi, hj] at h

private lemma execOr {w r : ℕ} {x : Data r} {d i j : Fin r} {vi vj : ℕ}
    (hi : x.regs i = vi) (hj : x.regs j = vj) (hf : Fits w (vi ||| vj)) :
    ExecWithin w (.op (.bin .or d i j)) x (x.set d (vi ||| vj)) 1 := by
  have h := ExecWithin.bin (w := w) (x := x) (f := .or) (d := d) (i := i) (j := j)
    (by rw [hi, hj]; exact hf)
  rwa [hi, hj] at h

private lemma execLoad {w r : ℕ} {x : Data r} {d a : Fin r} {val : ℕ}
    (addr : ℕ) (ha : x.regs a = addr) (hm : x.mem addr = val) :
    ExecWithin (B := .standard) w (.op (.load d a)) x (x.set d val) 1 := by
  have h := ExecWithin.load (B := .standard) (w := w) (x := x) (d := d) (a := a)
  rwa [ha, hm] at h

private lemma execStore {w r : ℕ} {x : Data r} {a s : Fin r} {addr val : ℕ}
    (ha : x.regs a = addr) (hs : x.regs s = val) :
    ExecWithin (B := .standard) w (.op (.store a s)) x (x.write addr val) 1 := by
  have h := ExecWithin.store (B := .standard) (w := w) (x := x) (a := a) (s := s)
  rwa [ha, hs] at h

private lemma execCopy {w r : ℕ} {x : Data r} {d s : Fin r} {val : ℕ}
    (hs : x.regs s = val) :
    ExecWithin (B := .standard) w (.op (.copy d s)) x (x.set d val) 1 := by
  have h := ExecWithin.copy (B := .standard) (w := w) (x := x) (d := d) (s := s)
  rwa [hs] at h

/-! ### Input memory decoding lemmas -/

private lemma encode_mem_spine (I : Algo2Instance) (i : Fin I.s) :
    (Data.init I.encode : Data 16).mem (3 + i.val) = I.inSpine i := by
  have heq : 3 + i.val = (2 + i.val) + 1 := by omega
  rw [heq, Data.init_mem_succ, List.getD_eq_getElem?_getD]
  have hlt : 2 + i.val < I.encode.length := by rw [I.length_encode]; omega
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [Algo2Instance.encode]
  rw [List.getElem_append_right (by simp),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp)]
  simp

private lemma encode_mem_cycle (I : Algo2Instance) (t : Fin I.l) :
    (Data.init I.encode : Data 16).mem (3 + I.s + t.val) = I.inCycle t := by
  have heq : 3 + I.s + t.val = (2 + I.s + t.val) + 1 := by omega
  rw [heq, Data.init_mem_succ, List.getD_eq_getElem?_getD]
  have hlt : 2 + I.s + t.val < I.encode.length := by rw [I.length_encode]; omega
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [Algo2Instance.encode]
  rw [List.getElem_append_right (by simp; omega),
    List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  have hsub : 2 + I.s + t.val - 2 - I.s = t.val := by omega
  simp [hsub]

private lemma encode_mem_parent (I : Algo2Instance) (t : Fin I.l) :
    (Data.init I.encode : Data 16).mem (3 + I.s + I.l + t.val) = (I.parent t).val := by
  have heq : 3 + I.s + I.l + t.val = (2 + I.s + I.l + t.val) + 1 := by omega
  rw [heq, Data.init_mem_succ, List.getD_eq_getElem?_getD]
  have hlt : 2 + I.s + I.l + t.val < I.encode.length := by rw [I.length_encode]; omega
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [Algo2Instance.encode]
  rw [List.getElem_append_right (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  have hsub : 2 + I.s + I.l + t.val - 2 - (I.s + I.l) = t.val := by omega
  simp [hsub]

private lemma encode_mem_zero_beyond (I : Algo2Instance) {a : ℕ} (ha : 3 + I.s + 2 * I.l ≤ a) :
    (Data.init I.encode : Data 16).mem a = 0 := by
  cases a with
  | zero => omega
  | succ m =>
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hge : I.encode.length ≤ m := by rw [I.length_encode]; omega
    rw [List.getElem?_eq_none hge, Option.getD_none]

private lemma bit_or_eq {a b : ℕ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a ||| b) = if a = 1 ∨ b = 1 then 1 else 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

/-! ### Modular phase execution lemmas for `algo2Code` -/

private def degPre (I : Algo2Instance) (j p : ℕ) : ℕ :=
  ((List.range j).filter
    (fun t ↦ if ht : t < I.l then (I.parent ⟨t, ht⟩).val = p else false)).length

private def hasPre (I : Algo2Instance) (j p : ℕ) : ℕ :=
  if ∃ (t : Fin I.l), t.val < j ∧ (I.parent t).val = p ∧ I.inCycle t = 1 then 1 else 0

private lemma algo2Phase1_branch {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (j : ℕ) (hlt_j : j < I.l) (y8 : Data 16)
    (hregs : y8.regs 0 = I.s ∧ y8.regs 1 = I.l ∧ y8.regs 2 = 1 ∧ y8.regs 3 = 2 ∧ y8.regs 4 = 0 ∧
      y8.regs 8 = 3 + I.s ∧ y8.regs 9 = 3 + I.s + I.l ∧ y8.regs 10 = 3 + I.s + 2 * I.l ∧
      y8.regs 11 = 3 + 2 * I.s + 2 * I.l ∧ y8.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
      y8.regs 5 = j ∧ y8.regs 14 = (I.parent ⟨j, hlt_j⟩).val ∧
      y8.regs 13 = I.inCycle ⟨j, hlt_j⟩)
    (hdeg : ∀ q < I.s, y8.mem (3 + 2 * I.s + 2 * I.l + q) = degPre I (j + 1) q)
    (hhas : ∀ q < I.s, y8.mem (3 + I.s + 2 * I.l + q) = hasPre I j q)
    (hfr : ∀ a, ¬ (3 + I.s + 2 * I.l ≤ a ∧ a < 3 + 3 * I.s + 2 * I.l) →
      y8.mem a = (Data.init I.encode : Data 16).mem a) :
    ∃ y9, ExecWithin w algo2Loop1Branch y8 y9 3 ∧
      y9.regs 0 = I.s ∧ y9.regs 1 = I.l ∧ y9.regs 2 = 1 ∧ y9.regs 3 = 2 ∧ y9.regs 4 = 0 ∧
      y9.regs 8 = 3 + I.s ∧ y9.regs 9 = 3 + I.s + I.l ∧ y9.regs 10 = 3 + I.s + 2 * I.l ∧
      y9.regs 11 = 3 + 2 * I.s + 2 * I.l ∧ y9.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
      y9.regs 5 = j ∧
      (∀ q < I.s, y9.mem (3 + 2 * I.s + 2 * I.l + q) = degPre I (j + 1) q) ∧
      (∀ q < I.s, y9.mem (3 + I.s + 2 * I.l + q) = hasPre I (j + 1) q) ∧
      (∀ a, ¬ (3 + I.s + 2 * I.l ≤ a ∧ a < 3 + 3 * I.s + 2 * I.l) →
        y9.mem a = (Data.init I.encode : Data 16).mem a) := by
  have fitOf : ∀ v, v ≤ 5 * (I.s + I.l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  rcases hregs with ⟨rS, rL, rOne, rTwo, rZ, rB1, rB2, rB3, rB4, rOut, rI, rP, rC⟩
  let p : ℕ := (I.parent ⟨j, hlt_j⟩).val
  have hp_lt : p < I.s := (I.parent ⟨j, hlt_j⟩).isLt
  rcases I.inCycle_bit ⟨j, hlt_j⟩ with h0 | h1
  · have hc : ¬ (Cond.lt (r := 16) 4 13).Holds y8 := by simp [Cond.Holds, rZ, rC, h0]
    let y9 := y8.set 14 p
    have ec : ExecWithin (B := .standard) w (.op (.copy 14 14)) y8 y9 1 := execCopy rP
    refine ⟨y9, (ExecWithin.branch_neg hc ec).mono (by omega),
      by simp [y9, rS], by simp [y9, rL], by simp [y9, rOne], by simp [y9, rTwo], by simp [y9, rZ],
      by simp [y9, rB1], by simp [y9, rB2], by simp [y9, rB3], by simp [y9, rB4],
      by simp [y9, rOut], by simp [y9, rI],
      fun q hq ↦ by simpa [y9] using hdeg q hq,
      fun q hq ↦ ?_,
      fun a ha ↦ by simpa [y9] using hfr a ha⟩
    simp only [y9, Data.set_mem, hhas q hq, hasPre]
    congr 1; apply propext; constructor
    · rintro ⟨t, ht, hp', hc'⟩; exact ⟨t, by omega, hp', hc'⟩
    · rintro ⟨t, ht, hp', hc'⟩
      have hne : t.val ≠ j := fun heq ↦ by
        have hteq : t = ⟨j, hlt_j⟩ := Fin.ext heq; rw [hteq, h0] at hc'; cases hc'
      exact ⟨t, by omega, hp', hc'⟩
  · have hc : (Cond.lt (r := 16) 4 13).Holds y8 := by simp [Cond.Holds, rZ, rC, h1]
    let y8a := y8.set 12 (3 + I.s + 2 * I.l + p)
    let y9 := y8a.write (3 + I.s + 2 * I.l + p) 1
    have ea : ExecWithin w (.op (.bin .add 12 10 14)) y8 y8a 1 :=
      execAdd rB3 rP (fitOf _ (by omega))
    have eb : ExecWithin (B := .standard) w (.op (.store 12 2)) y8a y9 1 :=
      execStore (by simp [y8a]) (by simp [y8a, rOne])
    refine ⟨y9, (ExecWithin.branch_pos hc (ea.seq eb)).mono (by omega),
      by simp [y9, y8a, rS], by simp [y9, y8a, rL], by simp [y9, y8a, rOne],
      by simp [y9, y8a, rTwo], by simp [y9, y8a, rZ], by simp [y9, y8a, rB1],
      by simp [y9, y8a, rB2], by simp [y9, y8a, rB3], by simp [y9, y8a, rB4],
      by simp [y9, y8a, rOut], by simp [y9, y8a, rI],
      fun q hq ↦ by
        simp only [y9, Data.write_mem, y8a, Data.set_mem]
        rw [Function.update_of_ne (by omega)]; exact hdeg q hq,
      fun q hq ↦ ?_,
      fun a ha ↦ by
        simp only [y9, y8a, Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega), hfr a ha]⟩
    simp only [y9, Data.write_mem, y8a, Data.set_mem]
    by_cases hqp : q = p
    · subst hqp; rw [Function.update_self]
      have hex : ∃ t : Fin I.l, t.val < j + 1 ∧ (I.parent t).val = p ∧ I.inCycle t = 1 :=
        ⟨⟨j, hlt_j⟩, Nat.lt_succ_self j, rfl, h1⟩
      simp only [hasPre, hex, ↓reduceIte]
    · rw [Function.update_of_ne (by omega), hhas q hq]
      dsimp only [hasPre]
      congr 1; apply propext; constructor
      · rintro ⟨t, ht, hp', hc'⟩; exact ⟨t, by omega, hp', hc'⟩
      · rintro ⟨t, ht, hp', hc'⟩
        have hne : t.val ≠ j := fun heq ↦ by
          have hteq : t = ⟨j, hlt_j⟩ := Fin.ext heq; exact hqp (hp'.symm.trans (by rw [hteq]))
        exact ⟨t, by omega, hp', hc'⟩

private lemma algo2Phase1_prefix {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (j : ℕ) (hlt_j : j < I.l) (y : Data 16)
    (hregs : y.regs 0 = I.s ∧ y.regs 1 = I.l ∧ y.regs 2 = 1 ∧ y.regs 3 = 2 ∧ y.regs 4 = 0 ∧
      y.regs 8 = 3 + I.s ∧ y.regs 9 = 3 + I.s + I.l ∧ y.regs 10 = 3 + I.s + 2 * I.l ∧
      y.regs 11 = 3 + 2 * I.s + 2 * I.l ∧ y.regs 7 = 3 + 3 * I.s + 2 * I.l ∧ y.regs 5 = j)
    (hdeg : ∀ q < I.s, y.mem (3 + 2 * I.s + 2 * I.l + q) = degPre I j q)
    (hhas : ∀ q < I.s, y.mem (3 + I.s + 2 * I.l + q) = hasPre I j q)
    (hfr : ∀ a, ¬ (3 + I.s + 2 * I.l ≤ a ∧ a < 3 + 3 * I.s + 2 * I.l) →
      y.mem a = (Data.init I.encode : Data 16).mem a) :
    ∃ y8, ExecWithin w algo2Loop1Prefix y y8 8 ∧
      (y8.regs 0 = I.s ∧ y8.regs 1 = I.l ∧ y8.regs 2 = 1 ∧ y8.regs 3 = 2 ∧ y8.regs 4 = 0 ∧
       y8.regs 8 = 3 + I.s ∧ y8.regs 9 = 3 + I.s + I.l ∧ y8.regs 10 = 3 + I.s + 2 * I.l ∧
       y8.regs 11 = 3 + 2 * I.s + 2 * I.l ∧ y8.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
       y8.regs 5 = j ∧ y8.regs 14 = (I.parent ⟨j, hlt_j⟩).val ∧
       y8.regs 13 = I.inCycle ⟨j, hlt_j⟩) ∧
      (∀ q < I.s, y8.mem (3 + 2 * I.s + 2 * I.l + q) = degPre I (j + 1) q) ∧
      (∀ q < I.s, y8.mem (3 + I.s + 2 * I.l + q) = hasPre I j q) ∧
      (∀ a, ¬ (3 + I.s + 2 * I.l ≤ a ∧ a < 3 + 3 * I.s + 2 * I.l) →
        y8.mem a = (Data.init I.encode : Data 16).mem a) := by
  have fitOf : ∀ v, v ≤ 5 * (I.s + I.l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  rcases hregs with ⟨rS, rL, rOne, rTwo, rZ, rB1, rB2, rB3, rB4, rOut, rI⟩
  let bCyc := 3 + I.s; let bPar := 3 + I.s + I.l
  let bHas := 3 + I.s + 2 * I.l; let bDeg := 3 + 2 * I.s + 2 * I.l
  let jt : Fin I.l := ⟨j, hlt_j⟩
  let p : ℕ := (I.parent jt).val
  have hp_lt : p < I.s := (I.parent jt).isLt
  have hm_par : y.mem (bPar + j) = p := by
    rw [hfr (bPar + j) (by omega)]; exact encode_mem_parent I jt
  have hm_cyc : y.mem (bCyc + j) = I.inCycle jt := by
    rw [hfr (bCyc + j) (by omega)]; exact encode_mem_cycle I jt
  have hdle : degPre I j p ≤ j := (List.length_filter_le _ _).trans (by simp)
  let y1 := y.set 12 (bPar + j); let y2 := y1.set 14 p
  let y3 := y2.set 12 (bDeg + p); let y4 := y3.set 13 (degPre I j p)
  let y5 := y4.set 13 (degPre I j p + 1); let y6 := y5.write (bDeg + p) (degPre I j p + 1)
  let y7 := y6.set 12 (bCyc + j); let y8 := y7.set 13 (I.inCycle jt)
  have e1 : ExecWithin w (.op (.bin .add 12 9 5)) y y1 1 :=
    execAdd rB2 rI (fitOf _ (by omega))
  have e2 : ExecWithin (B := .standard) w (.op (.load 14 12)) y1 y2 1 :=
    execLoad (bPar + j) (by simp [y1]) (by simpa [y1] using hm_par)
  have e3 : ExecWithin w (.op (.bin .add 12 11 14)) y2 y3 1 :=
    execAdd (by simp [y2, y1, rB4, bDeg]) (by simp [y2]) (fitOf _ (by omega))
  have e4 : ExecWithin (B := .standard) w (.op (.load 13 12)) y3 y4 1 :=
    execLoad (bDeg + p) (by simp [y3]) (by simpa [y3, y2, y1] using hdeg p hp_lt)
  have e5 : ExecWithin w (.op (.bin .add 13 13 2)) y4 y5 1 :=
    execAdd (by simp [y4]) (by simp [y4, y3, y2, y1, rOne]) (fitOf _ (by omega))
  have e6 : ExecWithin (B := .standard) w (.op (.store 12 13)) y5 y6 1 :=
    execStore (by simp [y5, y4, y3]) (by simp [y5])
  have e7 : ExecWithin w (.op (.bin .add 12 8 5)) y6 y7 1 :=
    execAdd (by simp [y6, y5, y4, y3, y2, y1, rB1, bCyc]) (by simp [y6, y5, y4, y3, y2, y1, rI])
      (fitOf _ (by omega))
  have hm_cyc6 : y7.mem (bCyc + j) = I.inCycle jt := by
    simp only [y7, y6, y5, y4, y3, y2, y1, Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), hm_cyc]
  have e8 : ExecWithin (B := .standard) w (.op (.load 13 12)) y7 y8 1 :=
    execLoad (bCyc + j) (by simp [y7]) hm_cyc6
  have hy8_regs : ∀ k : Fin 16, k ≠ 12 → k ≠ 13 → k ≠ 14 → y8.regs k = y.regs k := fun k h1 h2 h3 ↦
    by simp [y8, y7, y6, y5, y4, y3, y2, y1, h1, h2, h3]
  refine ⟨y8,
    (e1.seq <| e2.seq <| e3.seq <| e4.seq <| e5.seq <| e6.seq <| e7.seq e8).mono (by omega),
    ⟨by rw [hy8_regs 0 (by decide) (by decide) (by decide), rS],
     by rw [hy8_regs 1 (by decide) (by decide) (by decide), rL],
     by rw [hy8_regs 2 (by decide) (by decide) (by decide), rOne],
     by rw [hy8_regs 3 (by decide) (by decide) (by decide), rTwo],
     by rw [hy8_regs 4 (by decide) (by decide) (by decide), rZ],
     by rw [hy8_regs 8 (by decide) (by decide) (by decide), rB1],
     by rw [hy8_regs 9 (by decide) (by decide) (by decide), rB2],
     by rw [hy8_regs 10 (by decide) (by decide) (by decide), rB3],
     by rw [hy8_regs 11 (by decide) (by decide) (by decide), rB4],
     by rw [hy8_regs 7 (by decide) (by decide) (by decide), rOut],
     by rw [hy8_regs 5 (by decide) (by decide) (by decide), rI],
     by simp [y8, y7, y6, y5, y4, y3, y2, p, jt],
     by simp [y8, jt]⟩,
    fun q hq ↦ ?_,
    fun q hq ↦ by
      simp only [y8, y7, y6, y5, y4, y3, y2, y1, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), hhas q hq],
    fun a ha ↦ by
      simp only [y8, y7, y6, y5, y4, y3, y2, y1, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), hfr a ha]⟩
  simp only [y8, y7, y6, y5, y4, y3, y2, y1, Data.set_mem, Data.write_mem]
  simp only [degPre, List.range_succ, List.filter_append, List.length_append,
    List.filter_cons, List.filter_nil, hlt_j, ↓reduceDIte]
  by_cases hqp : q = p
  · subst hqp; rw [Function.update_self]; simp [p, jt]
  · rw [Function.update_of_ne (by omega), hdeg q hq]
    have hne : (I.parent ⟨j, hlt_j⟩).val ≠ q := Ne.symm hqp
    simp [degPre, hne]

private lemma degPre_zero (I : Algo2Instance) (p : ℕ) : degPre I 0 p = 0 := rfl

private lemma degPre_eq_leafDeg (I : Algo2Instance) (p : ℕ) : degPre I I.l p = I.leafDeg p := rfl

private lemma hasPre_zero (I : Algo2Instance) (p : ℕ) : hasPre I 0 p = 0 := by
  unfold hasPre
  exact ite_eq_right_iff.mpr fun ⟨t, ht, _⟩ ↦ absurd ht (Nat.not_lt_zero t.val)

private lemma hasPre_eq_hasCycInS (I : Algo2Instance) (p : ℕ) :
    hasPre I I.l p = I.hasCycInS p := by
  unfold hasPre Algo2Instance.hasCycInS
  by_cases h : ∃ t : Fin I.l, (I.parent t).val = p ∧ I.inCycle t = 1
  · have h1 : ∃ t : Fin I.l, t.val < I.l ∧ (I.parent t).val = p ∧ I.inCycle t = 1 :=
      let ⟨t, hp', hc'⟩ := h; ⟨t, t.isLt, hp', hc'⟩
    simp only [h1, h, ↓reduceIte]
  · have h1 : ¬ ∃ t : Fin I.l, t.val < I.l ∧ (I.parent t).val = p ∧ I.inCycle t = 1 :=
      fun ⟨t, _, hp', hc'⟩ ↦ h ⟨t, hp', hc'⟩
    simp only [h1, h, ↓reduceIte]

private lemma algo2Phase1_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x1 : Data 16)
    (hregs : x1.regs 0 = I.s ∧ x1.regs 1 = I.l ∧ x1.regs 2 = 1 ∧ x1.regs 3 = 2 ∧
      x1.regs 4 = 0 ∧ x1.regs 8 = 3 + I.s ∧ x1.regs 9 = 3 + I.s + I.l ∧
      x1.regs 10 = 3 + I.s + 2 * I.l ∧ x1.regs 11 = 3 + 2 * I.s + 2 * I.l ∧
      x1.regs 7 = 3 + 3 * I.s + 2 * I.l ∧ x1.regs 5 = 0)
    (hmem : x1.mem = (Data.init I.encode : Data 16).mem) :
    ∃ x2, ExecWithin w algo2Loop1 x1 x2 (I.l * 14 + 2) ∧
      x2.regs 0 = I.s ∧ x2.regs 1 = I.l ∧ x2.regs 2 = 1 ∧ x2.regs 3 = 2 ∧ x2.regs 4 = 0 ∧
      x2.regs 10 = 3 + I.s + 2 * I.l ∧ x2.regs 11 = 3 + 2 * I.s + 2 * I.l ∧
      x2.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
      (∀ p < I.s, x2.mem (3 + 2 * I.s + 2 * I.l + p) = I.leafDeg p) ∧
      (∀ p < I.s, x2.mem (3 + I.s + 2 * I.l + p) = I.hasCycInS p) ∧
      (∀ a, ¬ (3 + I.s + 2 * I.l ≤ a ∧ a < 3 + 3 * I.s + 2 * I.l) →
        x2.mem a = (Data.init I.encode : Data 16).mem a) := by
  rcases hregs with ⟨rS0, rL0, rOne0, rTwo0, rZ0, rB10, rB20, rB30, rB40, rOut0, rI0⟩
  have fitOf : ∀ v, v ≤ 5 * (I.s + I.l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  let Q1 (j : ℕ) (y : Data 16) : Prop :=
    y.regs 0 = I.s ∧ y.regs 1 = I.l ∧ y.regs 2 = 1 ∧ y.regs 3 = 2 ∧ y.regs 4 = 0 ∧
    y.regs 8 = 3 + I.s ∧ y.regs 9 = 3 + I.s + I.l ∧ y.regs 10 = 3 + I.s + 2 * I.l ∧
    y.regs 11 = 3 + 2 * I.s + 2 * I.l ∧ y.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
    (∀ p < I.s, y.mem (3 + 2 * I.s + 2 * I.l + p) = degPre I j p) ∧
    (∀ p < I.s, y.mem (3 + I.s + 2 * I.l + p) = hasPre I j p) ∧
    (∀ a, ¬ (3 + I.s + 2 * I.l ≤ a ∧ a < 3 + 3 * I.s + 2 * I.l) →
      y.mem a = (Data.init I.encode : Data 16).mem a)
  obtain ⟨x2, hx2, hQ1, _⟩ := ExecWithin.loop_count (B := .standard) (w := w) (N := I.l) (T := 12)
    (index := 5) (limit := 1) (x := x1) Q1 (fun _ hy ↦ hy.2.1) (by
      intro y hy hlt_j
      rcases hy with ⟨rS, rL, rOne, rTwo, rZ, rB1, rB2, rB3, rB4, rOut, hdeg, hhas, hfr⟩
      set j := y.regs 5
      obtain ⟨y8, hy8, hregs8, hd8, hh8, hf8⟩ := algo2Phase1_prefix I hfit j hlt_j y
        ⟨rS, rL, rOne, rTwo, rZ, rB1, rB2, rB3, rB4, rOut, rfl⟩ hdeg hhas hfr
      obtain ⟨y9, hy9, rS9, rL9, rOne9, rTwo9, rZ9, rB19, rB29, rB39, rB49, rOut9, rI9,
        hd9, hh9, hf9⟩ := algo2Phase1_branch I hfit j hlt_j y8 hregs8 hd8 hh8 hf8
      let y10 := y9.set 5 (j + 1)
      have e10 : ExecWithin w (.op (.bin .add 5 5 2)) y9 y10 1 :=
        execAdd rI9 rOne9 (fitOf _ (by clear * - hlt_j; omega))
      have h12 : 8 + (3 + 1) ≤ 12 := le_rfl
      have hy10 : ∀ k : Fin 16, k ≠ 5 → y10.regs k = y9.regs k := fun k hk ↦ by
        simp only [y10, Data.set_regs, Function.update_of_ne hk]
      refine ⟨y10, (hy8.seq (hy9.seq e10)).mono h12,
        ⟨(hy10 0 (by decide)).trans rS9, (hy10 1 (by decide)).trans rL9,
         (hy10 2 (by decide)).trans rOne9, (hy10 3 (by decide)).trans rTwo9,
         (hy10 4 (by decide)).trans rZ9, (hy10 8 (by decide)).trans rB19,
         (hy10 9 (by decide)).trans rB29, (hy10 10 (by decide)).trans rB39,
         (hy10 11 (by decide)).trans rB49, (hy10 7 (by decide)).trans rOut9,
         fun q hq ↦ by rw [Data.set_mem]; exact hd9 q hq,
         fun q hq ↦ by rw [Data.set_mem]; exact hh9 q hq,
         fun a ha ↦ by rw [Data.set_mem]; exact hf9 a ha⟩,
        by simp only [y10, Data.set_regs, Function.update_self]⟩)
    (by rw [rI0]; exact Nat.zero_le _)
    ⟨rS0, rL0, rOne0, rTwo0, rZ0, rB10, rB20, rB30, rB40, rOut0,
     fun p _ ↦ by
       rw [hmem, encode_mem_zero_beyond I (by clear * -; omega), rI0, degPre_zero],
     fun p _ ↦ by
       rw [hmem, encode_mem_zero_beyond I (by clear * -; omega), rI0, hasPre_zero],
     fun a _ ↦ by rw [hmem]⟩
  rcases hQ1 with ⟨rS2, rL2, rOne2, rTwo2, rZ2, _, _, rB32, rB42, rOut2, hd, hh, hfr⟩
  have hsteps : (I.l - x1.regs 5) * (12 + 2) + 2 ≤ I.l * 14 + 2 := by rw [rI0]; clear * -; omega
  exact ⟨x2, hx2.mono hsteps,
    rS2, rL2, rOne2, rTwo2, rZ2, rB32, rB42, rOut2,
    fun p hp ↦ (hd p hp).trans (degPre_eq_leafDeg I p),
    fun p hp ↦ (hh p hp).trans (hasPre_eq_hasCycInS I p),
    hfr⟩

private lemma algo2Phase2_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x2s : Data 16)
    (hregs : x2s.regs 0 = I.s ∧ x2s.regs 1 = I.l ∧ x2s.regs 2 = 1 ∧ x2s.regs 3 = 2 ∧
      x2s.regs 4 = 0 ∧ x2s.regs 8 = 3 ∧ x2s.regs 9 = 3 + I.s + 2 * I.l ∧
      x2s.regs 10 = 3 + 2 * I.s + 2 * I.l ∧ x2s.regs 11 = 5 + 3 * I.s + 2 * I.l ∧
      x2s.regs 7 = 3 + 3 * I.s + 2 * I.l ∧ x2s.regs 6 = 0 ∧ x2s.regs 5 = 0)
    (hsp : ∀ i : Fin I.s, x2s.mem (3 + i.val) = I.inSpine i)
    (hhas : ∀ p < I.s, x2s.mem (3 + I.s + 2 * I.l + p) = I.hasCycInS p)
    (hdeg : ∀ p < I.s, x2s.mem (3 + 2 * I.s + 2 * I.l + p) = I.leafDeg p) :
    ∃ x3, ExecWithin w algo2Loop2 x2s x3 (I.s * 20 + 2) ∧
      x3.regs 0 = I.s ∧ x3.regs 1 = I.l ∧ x3.regs 2 = 1 ∧ x3.regs 3 = 2 ∧ x3.regs 4 = 0 ∧
      x3.regs 8 = 3 ∧ x3.regs 11 = 5 + 3 * I.s + 2 * I.l ∧
      x3.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
      x3.regs 6 = ((List.range I.s).map I.p1Bit).sum ∧
      (∀ i < I.s, x3.mem (5 + 3 * I.s + 2 * I.l + i) = I.p1Bit i) ∧
      (∀ a, ¬ (5 + 3 * I.s + 2 * I.l ≤ a ∧ a < 5 + 4 * I.s + 2 * I.l) →
        x3.mem a = x2s.mem a) := by
  have fitOf : ∀ v, v ≤ 5 * (I.s + I.l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  let bHas := 3 + I.s + 2 * I.l; let bDeg := 3 + 2 * I.s + 2 * I.l
  let outA := 3 + 3 * I.s + 2 * I.l; let bP1 := 5 + 3 * I.s + 2 * I.l
  have hp1_le : ∀ j, ((List.range j).map I.p1Bit).sum ≤ j := by
    intro j; induction j with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      have h1 : I.p1Bit m ≤ 1 := by unfold Algo2Instance.p1Bit; split_ifs <;> omega
      omega
  let Q2 (j : ℕ) (y : Data 16) : Prop :=
    y.regs 0 = I.s ∧ y.regs 1 = I.l ∧ y.regs 2 = 1 ∧ y.regs 3 = 2 ∧ y.regs 4 = 0 ∧
    y.regs 8 = 3 ∧ y.regs 9 = bHas ∧ y.regs 10 = bDeg ∧ y.regs 11 = bP1 ∧ y.regs 7 = outA ∧
    y.regs 6 = ((List.range j).map I.p1Bit).sum ∧
    (∀ i < j, y.mem (bP1 + i) = I.p1Bit i) ∧
    (∀ a, ¬ (bP1 ≤ a ∧ a < bP1 + j) → y.mem a = x2s.mem a)
  obtain ⟨x3, hx3, hQ2, _⟩ := ExecWithin.loop_count (B := .standard) (w := w) (N := I.s) (T := 18)
    (index := 5) (limit := 0) (x := x2s) Q2 (fun _ hy ↦ hy.1) (by
      intro y hy hlt_j
      rcases hy with ⟨rS, rL, rOne, rTwo, rZ, rB1, rB2, rB3, rB4, rOut, rK, hpre, hfr⟩
      set j := y.regs 5
      let y1 := y.set 14 (j + 1)
      have e1 : ExecWithin w (.op (.bin .add 14 5 2)) y y1 1 :=
        execAdd rfl rOne (fitOf _ (by omega))
      have hbr : ∃ y2, ExecWithin w
          (.branch (.lt 14 0)
            (.seq (.op (.bin .add 12 8 5)) <| .seq (.op (.load 13 12)) <|
             .seq (.op (.bin .add 12 9 14)) <| .seq (.op (.load 15 12)) <|
             .seq (.op (.bin .or 13 13 15)) <|
             (.branch (.lt 4 5)
               (.seq (.op (.bin .add 12 10 5)) <| .seq (.op (.load 15 12)) <|
                (.branch (.lt 15 3) (.op (.copy 13 13)) (.op (.const 13 1))))
               (.op (.copy 13 13))))
            (.op (.const 13 1))) y1 y2 13 ∧
          y2.regs 0 = I.s ∧ y2.regs 1 = I.l ∧ y2.regs 2 = 1 ∧ y2.regs 3 = 2 ∧ y2.regs 4 = 0 ∧
          y2.regs 8 = 3 ∧ y2.regs 9 = bHas ∧ y2.regs 10 = bDeg ∧ y2.regs 11 = bP1 ∧
          y2.regs 7 = outA ∧ y2.regs 6 = y.regs 6 ∧ y2.regs 5 = j ∧
          y2.regs 13 = I.p1Bit j ∧ y2.mem = y.mem := by
        by_cases hlt1 : j + 1 < I.s
        · have hc1 : (Cond.lt (r := 16) 14 0).Holds y1 := by simpa [y1, rS] using hlt1
          have hm_sp : y.mem (3 + j) = I.inSpine ⟨j, hlt_j⟩ := by
            rw [hfr (3 + j) (by omega)]; exact hsp ⟨j, hlt_j⟩
          have hm_hs : y.mem (bHas + (j + 1)) = I.hasCycInS (j + 1) := by
            rw [hfr (bHas + (j + 1)) (by omega)]; exact hhas (j + 1) hlt1
          have hbit_hs : I.hasCycInS (j + 1) = 0 ∨ I.hasCycInS (j + 1) = 1 := by
            unfold Algo2Instance.hasCycInS; split_ifs <;> simp
          let v0 := I.inSpine ⟨j, hlt_j⟩ ||| I.hasCycInS (j + 1)
          have hv0_eq : v0 = if I.inSpine ⟨j, hlt_j⟩ = 1 ∨ I.hasCycInS (j + 1) = 1 then 1 else 0 :=
            bit_or_eq (I.inSpine_bit ⟨j, hlt_j⟩) hbit_hs
          let z1 := y1.set 12 (3 + j)
          let z2 := z1.set 13 (I.inSpine ⟨j, hlt_j⟩)
          let z3 := z2.set 12 (bHas + (j + 1))
          let z4 := z3.set 15 (I.hasCycInS (j + 1))
          let z5 := z4.set 13 v0
          have ez1 : ExecWithin w (.op (.bin .add 12 8 5)) y1 z1 1 :=
            execAdd (by simp [y1, rB1]) (by simp [y1, j]) (fitOf _ (by omega))
          have ez2 : ExecWithin (B := .standard) w (.op (.load 13 12)) z1 z2 1 :=
            execLoad (3 + j) (by simp [z1]) (by simpa [z1, y1] using hm_sp)
          have ez3 : ExecWithin w (.op (.bin .add 12 9 14)) z2 z3 1 :=
            execAdd (by simp [z2, z1, y1, rB2]) (by simp [z2, z1, y1]) (fitOf _ (by omega))
          have ez4 : ExecWithin (B := .standard) w (.op (.load 15 12)) z3 z4 1 :=
            execLoad (bHas + (j + 1)) (by simp [z3]) (by simpa [z3, z2, z1, y1] using hm_hs)
          have hv0_le : v0 ≤ 1 := by rw [hv0_eq]; split_ifs <;> omega
          have ez5 : ExecWithin w (.op (.bin .or 13 13 15)) z4 z5 1 :=
            execOr (by simp [z4, z3, z2]) (by simp [z4]) (fitOf _ (by omega))
          have hz5_ne : ∀ k : Fin 16, k ≠ 12 → k ≠ 13 → k ≠ 14 → k ≠ 15 → z5.regs k = y.regs k :=
            fun k h1 h2 h3 h4 ↦ by simp [z5, z4, z3, z2, z1, y1, h1, h2, h3, h4]
          have hpack : ∀ zf : Data 16,
              (∀ k : Fin 16, k ≠ 12 → k ≠ 13 → k ≠ 14 → k ≠ 15 → zf.regs k = y.regs k) →
              zf.regs 13 = I.p1Bit j → zf.mem = y.mem →
              zf.regs 0 = I.s ∧ zf.regs 1 = I.l ∧ zf.regs 2 = 1 ∧ zf.regs 3 = 2 ∧
              zf.regs 4 = 0 ∧ zf.regs 8 = 3 ∧ zf.regs 9 = bHas ∧ zf.regs 10 = bDeg ∧
              zf.regs 11 = bP1 ∧ zf.regs 7 = outA ∧ zf.regs 6 = y.regs 6 ∧ zf.regs 5 = j ∧
              zf.regs 13 = I.p1Bit j ∧ zf.mem = y.mem := fun zf hne h13 hm ↦
            ⟨(hne 0 (by decide) (by decide) (by decide) (by decide)).trans rS,
             (hne 1 (by decide) (by decide) (by decide) (by decide)).trans rL,
             (hne 2 (by decide) (by decide) (by decide) (by decide)).trans rOne,
             (hne 3 (by decide) (by decide) (by decide) (by decide)).trans rTwo,
             (hne 4 (by decide) (by decide) (by decide) (by decide)).trans rZ,
             (hne 8 (by decide) (by decide) (by decide) (by decide)).trans rB1,
             (hne 9 (by decide) (by decide) (by decide) (by decide)).trans rB2,
             (hne 10 (by decide) (by decide) (by decide) (by decide)).trans rB3,
             (hne 11 (by decide) (by decide) (by decide) (by decide)).trans rB4,
             (hne 7 (by decide) (by decide) (by decide) (by decide)).trans rOut,
             hne 6 (by decide) (by decide) (by decide) (by decide),
             hne 5 (by decide) (by decide) (by decide) (by decide), h13, hm⟩
          have hinner : ∃ zf, ExecWithin w
              (.branch (.lt 4 5)
                (.seq (.op (.bin .add 12 10 5)) <| .seq (.op (.load 15 12)) <|
                 (.branch (.lt 15 3) (.op (.copy 13 13)) (.op (.const 13 1))))
                (.op (.copy 13 13))) z5 zf 7 ∧
              zf.regs 0 = I.s ∧ zf.regs 1 = I.l ∧ zf.regs 2 = 1 ∧ zf.regs 3 = 2 ∧
              zf.regs 4 = 0 ∧ zf.regs 8 = 3 ∧ zf.regs 9 = bHas ∧ zf.regs 10 = bDeg ∧
              zf.regs 11 = bP1 ∧ zf.regs 7 = outA ∧ zf.regs 6 = y.regs 6 ∧ zf.regs 5 = j ∧
              zf.regs 13 = I.p1Bit j ∧ zf.mem = y.mem := by
            by_cases hj0 : 0 < j
            · have hc2 : (Cond.lt (r := 16) 4 5).Holds z5 := by
                simp [z5, z4, z3, z2, z1, y1, rZ, j, hj0]
              have hm_dg : y.mem (bDeg + j) = I.leafDeg j := by
                rw [hfr (bDeg + j) (by omega)]; exact hdeg j hlt_j
              let z6 := z5.set 12 (bDeg + j); let z7 := z6.set 15 (I.leafDeg j)
              have ez6 : ExecWithin w (.op (.bin .add 12 10 5)) z5 z6 1 :=
                execAdd (by simp [z5, z4, z3, z2, z1, y1, rB3])
                  (by simp [z5, z4, z3, z2, z1, y1, j]) (fitOf _ (by omega))
              have ez7 : ExecWithin (B := .standard) w (.op (.load 15 12)) z6 z7 1 :=
                execLoad (bDeg + j) (by simp [z6])
                  (by simpa [z6, z5, z4, z3, z2, z1, y1] using hm_dg)
              by_cases hdg2 : I.leafDeg j < 2
              · have hc3 : (Cond.lt (r := 16) 15 3).Holds z7 := by
                  simp [z7, z6, z5, z4, z3, z2, z1, y1, rTwo, hdg2]
                let zf := z7.set 13 v0
                have ez8 : ExecWithin (B := .standard) w (.op (.copy 13 13)) z7 zf 1 :=
                  execCopy (by simp [z7, z6, z5])
                have hval_eq : v0 = I.p1Bit j := by
                  rw [hv0_eq]; unfold Algo2Instance.p1Bit
                  simp only [hlt_j, ↓reduceDIte, hlt1, ↓reduceIte]
                  have hnot2 : ¬ (0 < j ∧ 2 ≤ I.leafDeg j) := by omega
                  simp [hnot2]
                exact ⟨zf, (ExecWithin.branch_pos hc2
                  (ez6.seq <| ez7.seq (ExecWithin.branch_pos hc3 ez8))).mono (by omega),
                  hpack zf (fun k h1 h2 h3 h4 ↦ by
                      simp [zf, z7, z6, h1, h2, h4, hz5_ne k h1 h2 h3 h4])
                    (by simp [zf, hval_eq]) (by simp [zf, z7, z6, z5, z4, z3, z2, z1, y1])⟩
              · have hc3 : ¬ (Cond.lt (r := 16) 15 3).Holds z7 := by
                  simp [z7, z6, z5, z4, z3, z2, z1, y1, rTwo, hdg2]
                let zf := z7.set 13 1
                have ez8 : ExecWithin (B := .standard) w (.op (.const 13 1)) z7 zf 1 :=
                  ExecWithin.const (fitOf 1 (by omega))
                have hval_eq : 1 = I.p1Bit j := by
                  unfold Algo2Instance.p1Bit; simp only [hlt_j, ↓reduceDIte, hlt1, ↓reduceIte]
                  have h2 : 0 < j ∧ 2 ≤ I.leafDeg j := by omega
                  simp [h2]
                exact ⟨zf, (ExecWithin.branch_pos hc2
                  (ez6.seq <| ez7.seq (ExecWithin.branch_neg hc3 ez8))).mono (by omega),
                  hpack zf (fun k h1 h2 h3 h4 ↦ by
                      simp [zf, z7, z6, h1, h2, h4, hz5_ne k h1 h2 h3 h4])
                    (by simp [zf, hval_eq]) (by simp [zf, z7, z6, z5, z4, z3, z2, z1, y1])⟩
            · have hc2 : ¬ (Cond.lt (r := 16) 4 5).Holds z5 := by
                simp [z5, z4, z3, z2, z1, y1, rZ, j, hj0]
              let zf := z5.set 13 v0
              have ez6 : ExecWithin (B := .standard) w (.op (.copy 13 13)) z5 zf 1 :=
                execCopy (by simp [z5])
              have hval_eq : v0 = I.p1Bit j := by
                rw [hv0_eq]; unfold Algo2Instance.p1Bit
                simp only [hlt_j, ↓reduceDIte, hlt1, ↓reduceIte]
                have hnot2 : ¬ (0 < j ∧ 2 ≤ I.leafDeg j) := by omega
                simp [hnot2]
              exact ⟨zf, (ExecWithin.branch_neg hc2 ez6).mono (by omega),
                hpack zf (fun k h1 h2 h3 h4 ↦ by simp [zf, h2, hz5_ne k h1 h2 h3 h4])
                  (by simp [zf, hval_eq]) (by simp [zf, z5, z4, z3, z2, z1, y1])⟩
          obtain ⟨zf, hzf, rest⟩ := hinner
          exact ⟨zf, (ExecWithin.branch_pos hc1
            (ez1.seq <| ez2.seq <| ez3.seq <| ez4.seq <| ez5.seq hzf)).mono (by omega), rest⟩
        · have hc1 : ¬ (Cond.lt (r := 16) 14 0).Holds y1 := by simpa [y1, rS] using hlt1
          let zf := y1.set 13 1
          have hval_eq : 1 = I.p1Bit j := by unfold Algo2Instance.p1Bit; simp [hlt_j, hlt1]
          have ec1 : ExecWithin (B := .standard) w (.op (.const 13 1)) y1 zf 1 :=
            ExecWithin.const (fitOf 1 (by omega))
          refine ⟨zf, (ExecWithin.branch_neg hc1 ec1).mono (by omega),
            by simp [zf, y1, rS], by simp [zf, y1, rL], by simp [zf, y1, rOne],
            by simp [zf, y1, rTwo], by simp [zf, y1, rZ], by simp [zf, y1, rB1],
            by simp [zf, y1, rB2], by simp [zf, y1, rB3], by simp [zf, y1, rB4],
            by simp [zf, y1, rOut], by simp [zf, y1], by simp [zf, y1, j],
            by simp [zf, hval_eq], by simp [zf, y1]⟩
      obtain ⟨y2, hy2, rS2', rL2', rOne2', rTwo2', rZ2', rB12', rB22', rB32', rB42', rOut2',
        rK2', rI2', rV2', hm2'⟩ := hbr
      let y3 := y2.set 12 (bP1 + j)
      let y4 := y3.write (bP1 + j) (I.p1Bit j)
      let y5 := y4.set 6 (y.regs 6 + I.p1Bit j)
      let y6 := y5.set 5 (j + 1)
      have e_addr : ExecWithin w (.op (.bin .add 12 11 5)) y2 y3 1 :=
        execAdd rB42' rI2' (fitOf _ (by omega))
      have e_st : ExecWithin (B := .standard) w (.op (.store 12 13)) y3 y4 1 :=
        execStore (by simp [y3]) (by simp [y3, rV2'])
      have hp1_j : I.p1Bit j ≤ 1 := by unfold Algo2Instance.p1Bit; split_ifs <;> omega
      have hK_le : y.regs 6 ≤ j := by rw [rK]; exact hp1_le j
      have e_k : ExecWithin w (.op (.bin .add 6 6 13)) y4 y5 1 :=
        execAdd (by simp [y4, y3, rK2']) (by simp [y4, y3, rV2']) (fitOf _ (by omega))
      have e_i : ExecWithin w (.op (.bin .add 5 5 2)) y5 y6 1 :=
        execAdd (by simp [y5, y4, y3, rI2']) (by simp [y5, y4, y3, rOne2']) (fitOf _ (by omega))
      have hstep := prefix_write_step (m₀ := x2s.mem) (m := y.mem) (z := y6.mem) (d := bP1)
        (j := j) (e := I.p1Bit) hpre hfr (by simp [y6, y5, y4, y3, hm2'])
      have hsum : y.regs 6 + I.p1Bit j = ((List.range (j + 1)).map I.p1Bit).sum := by
        rw [rK, List.range_succ, List.map_append, List.sum_append]; simp
      refine ⟨y6, (e1.seq <| hy2.seq <| e_addr.seq <| e_st.seq <| e_k.seq e_i).mono (by omega),
        ⟨by simp [y6, y5, y4, y3, rS2'], by simp [y6, y5, y4, y3, rL2'],
         by simp [y6, y5, y4, y3, rOne2'], by simp [y6, y5, y4, y3, rTwo2'],
         by simp [y6, y5, y4, y3, rZ2'], by simp [y6, y5, y4, y3, rB12'],
         by simp [y6, y5, y4, y3, rB22'], by simp [y6, y5, y4, y3, rB32'],
         by simp [y6, y5, y4, y3, rB42'], by simp [y6, y5, y4, y3, rOut2'],
         by simpa [y6, y5] using hsum, hstep.1, hstep.2⟩,
        by simp [y6]⟩)
    (by omega)
    ⟨hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1, hregs.2.2.2.2.2.1,
     hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.1,
     hregs.2.2.2.2.2.2.2.2.2.1,
     by simp [hregs.2.2.2.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2.2.2],
     fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
  rcases hQ2 with ⟨rS3, rL3, rOne3, rTwo3, rZ3, rB13, _, _, rB43, rOut3, rK3, hp1, hfr⟩
  exact ⟨x3, hx3.mono (by rw [hregs.2.2.2.2.2.2.2.2.2.2.2]; omega),
    rS3, rL3, rOne3, rTwo3, rZ3, rB13, rB43, rOut3, rK3, hp1,
    fun a ha ↦ hfr a (by omega)⟩

private lemma algo2Phase3_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x3s : Data 16)
    (hregs : x3s.regs 0 = I.s ∧ x3s.regs 1 = I.l ∧ x3s.regs 2 = 1 ∧ x3s.regs 4 = 0 ∧
      x3s.regs 8 = 3 + I.s ∧ x3s.regs 9 = 5 + 4 * I.s + 2 * I.l ∧
      x3s.regs 11 = 5 + 3 * I.s + 2 * I.l ∧ x3s.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
      x3s.regs 6 = ((List.range I.s).map I.p1Bit).sum ∧ x3s.regs 5 = 0)
    (hcyc : ∀ t : Fin I.l, x3s.mem (3 + I.s + t.val) = I.inCycle t) :
    ∃ x4, ExecWithin w algo2Loop3 x3s x4 (I.l * 8 + 2) ∧
      x4.regs 0 = I.s ∧ x4.regs 1 = I.l ∧ x4.regs 2 = 1 ∧ x4.regs 4 = 0 ∧
      x4.regs 8 = 3 + I.s ∧ x4.regs 9 = 5 + 4 * I.s + 2 * I.l ∧
      x4.regs 11 = 5 + 3 * I.s + 2 * I.l ∧ x4.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
      x4.regs 6 = I.c1Count ∧
      (∀ t < I.l, x4.mem (5 + 4 * I.s + 2 * I.l + t) = I.q1Bit t) ∧
      (∀ a, ¬ (5 + 4 * I.s + 2 * I.l ≤ a ∧ a < 5 + 4 * I.s + 3 * I.l) →
        x4.mem a = x3s.mem a) := by
  have fitOf : ∀ v, v ≤ 5 * (I.s + I.l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  let bCyc := 3 + I.s; let bP1 := 5 + 3 * I.s + 2 * I.l
  let bQ1 := 5 + 4 * I.s + 2 * I.l; let outA := 3 + 3 * I.s + 2 * I.l
  have hp1_le : ((List.range I.s).map I.p1Bit).sum ≤ I.s := by
    have : ∀ n, ((List.range n).map I.p1Bit).sum ≤ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ih =>
        simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have : I.p1Bit m ≤ 1 := by unfold Algo2Instance.p1Bit; split_ifs <;> omega
        omega
    exact this I.s
  have hq1_le : ∀ j, ((List.range j).map I.q1Bit).sum ≤ j := by
    intro j; induction j with
    | zero => simp
    | succ m ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      have : I.q1Bit m ≤ 1 := by
        unfold Algo2Instance.q1Bit; split_ifs with hm
        · rcases I.inCycle_bit ⟨m, hm⟩ with h | h <;> omega
        · omega
      omega
  let Q3 (j : ℕ) (y : Data 16) : Prop :=
    y.regs 0 = I.s ∧ y.regs 1 = I.l ∧ y.regs 2 = 1 ∧ y.regs 4 = 0 ∧
    y.regs 8 = bCyc ∧ y.regs 9 = bQ1 ∧ y.regs 11 = bP1 ∧ y.regs 7 = outA ∧
    y.regs 6 = ((List.range I.s).map I.p1Bit).sum + ((List.range j).map I.q1Bit).sum ∧
    (∀ t < j, y.mem (bQ1 + t) = I.q1Bit t) ∧
    (∀ a, ¬ (bQ1 ≤ a ∧ a < bQ1 + j) → y.mem a = x3s.mem a)
  obtain ⟨x4, hx4, hQ3, _⟩ := ExecWithin.loop_count (B := .standard) (w := w) (N := I.l) (T := 6)
    (index := 5) (limit := 1) (x := x3s) Q3 (fun _ hy ↦ hy.2.1) (by
      intro y hy hlt_j
      rcases hy with ⟨rS, rL, rOne, rZ, rB1, rB2, rB4, rOut, rK, hpre, hfr⟩
      set j := y.regs 5
      have hm_c : y.mem (bCyc + j) = I.q1Bit j := by
        rw [hfr (bCyc + j) (by omega)]; simpa [Algo2Instance.q1Bit, hlt_j] using hcyc ⟨j, hlt_j⟩
      have hq1_j : I.q1Bit j ≤ 1 := by
        unfold Algo2Instance.q1Bit; simp only [hlt_j, ↓reduceDIte]
        rcases I.inCycle_bit ⟨j, hlt_j⟩ with h | h <;> omega
      have hK_le : y.regs 6 ≤ I.s + j := by rw [rK]; have := hq1_le j; omega
      let y1 := y.set 12 (bCyc + j)
      let y2 := y1.set 13 (I.q1Bit j)
      let y3 := y2.set 12 (bQ1 + j)
      let y4 := y3.write (bQ1 + j) (I.q1Bit j)
      let y5 := y4.set 6 (y.regs 6 + I.q1Bit j)
      let y6 := y5.set 5 (j + 1)
      have e1 : ExecWithin w (.op (.bin .add 12 8 5)) y y1 1 :=
        execAdd rB1 rfl (fitOf _ (by omega))
      have e2 : ExecWithin (B := .standard) w (.op (.load 13 12)) y1 y2 1 :=
        execLoad (bCyc + j) (by simp [y1]) (by simpa [y1] using hm_c)
      have e3 : ExecWithin w (.op (.bin .add 12 9 5)) y2 y3 1 :=
        execAdd (by simp [y2, y1, rB2]) (by simp [y2, y1, j]) (fitOf _ (by omega))
      have e4 : ExecWithin (B := .standard) w (.op (.store 12 13)) y3 y4 1 :=
        execStore (by simp [y3]) (by simp [y3, y2])
      have e5 : ExecWithin w (.op (.bin .add 6 6 13)) y4 y5 1 :=
        execAdd (by simp [y4, y3, y2, y1]) (by simp [y4, y3, y2]) (fitOf _ (by omega))
      have e6 : ExecWithin w (.op (.bin .add 5 5 2)) y5 y6 1 :=
        execAdd (by simp [y5, y4, y3, y2, y1, j]) (by simp [y5, y4, y3, y2, y1, rOne])
          (fitOf _ (by omega))
      have hstep := prefix_write_step (m₀ := x3s.mem) (m := y.mem) (z := y6.mem) (d := bQ1)
        (j := j) (e := I.q1Bit) hpre hfr (by simp [y6, y5, y4, y3, y2, y1])
      have hsum : y.regs 6 + I.q1Bit j =
          ((List.range I.s).map I.p1Bit).sum + ((List.range (j + 1)).map I.q1Bit).sum := by
        rw [rK, List.range_succ, List.map_append, List.sum_append]; simp; omega
      refine ⟨y6, (e1.seq <| e2.seq <| e3.seq <| e4.seq <| e5.seq e6).mono (by omega),
        ⟨by simp [y6, y5, y4, y3, y2, y1, rS], by simp [y6, y5, y4, y3, y2, y1, rL],
         by simp [y6, y5, y4, y3, y2, y1, rOne], by simp [y6, y5, y4, y3, y2, y1, rZ],
         by simp [y6, y5, y4, y3, y2, y1, rB1], by simp [y6, y5, y4, y3, y2, y1, rB2],
         by simp [y6, y5, y4, y3, y2, y1, rB4], by simp [y6, y5, y4, y3, y2, y1, rOut],
         by simpa [y6, y5] using hsum, hstep.1, hstep.2⟩,
        by simp [y6]⟩)
    (by omega)
    ⟨hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1, hregs.2.2.2.2.2.1,
     hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1,
     by simp [hregs.2.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.2],
     fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
  rcases hQ3 with ⟨rS4, rL4, rOne4, rZ4, rB14, rB24, rB44, rOut4, rK4, hq1, hfr⟩
  exact ⟨x4, hx4.mono (by rw [hregs.2.2.2.2.2.2.2.2.2]; omega),
    rS4, rL4, rOne4, rZ4, rB14, rB24, rB44, rOut4, rK4, hq1, fun a ha ↦ hfr a (by omega)⟩

private lemma algo2Phase4_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x4s : Data 16)
    (hregs : x4s.regs 0 = I.s ∧ x4s.regs 1 = I.l ∧ x4s.regs 2 = 1 ∧ x4s.regs 4 = 0 ∧
      x4s.regs 8 = 3 + I.s ∧ x4s.regs 10 = 5 + 4 * I.s + 3 * I.l ∧
      x4s.regs 11 = 5 + 3 * I.s + 2 * I.l ∧ x4s.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
      x4s.regs 6 = I.c1Count ∧ x4s.regs 5 = 0)
    (hp1 : ∀ i < I.s, x4s.mem (5 + 3 * I.s + 2 * I.l + i) = I.p1Bit i) :
    ∃ x5, ExecWithin w algo2Loop4 x4s x5 (I.s * 10 + 2) ∧
      x5.regs 0 = I.s ∧ x5.regs 1 = I.l ∧ x5.regs 2 = 1 ∧ x5.regs 4 = 0 ∧
      x5.regs 8 = 3 + I.s ∧ x5.regs 10 = 5 + 4 * I.s + 3 * I.l ∧
      x5.regs 7 = 3 + 3 * I.s + 2 * I.l ∧ x5.regs 6 = I.c1Count ∧
      (∀ i < I.s, x5.mem (5 + 4 * I.s + 3 * I.l + i) = I.p2Bit i) ∧
      (∀ a, ¬ (5 + 4 * I.s + 3 * I.l ≤ a ∧ a < 5 + 5 * I.s + 3 * I.l) →
        x5.mem a = x4s.mem a) := by
  have fitOf : ∀ v, v ≤ 5 * (I.s + I.l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  let bCyc := 3 + I.s; let bP1 := 5 + 3 * I.s + 2 * I.l
  let bP2 := 5 + 4 * I.s + 3 * I.l; let outA := 3 + 3 * I.s + 2 * I.l
  let Q4 (j : ℕ) (y : Data 16) : Prop :=
    y.regs 0 = I.s ∧ y.regs 1 = I.l ∧ y.regs 2 = 1 ∧ y.regs 4 = 0 ∧
    y.regs 8 = bCyc ∧ y.regs 10 = bP2 ∧ y.regs 11 = bP1 ∧ y.regs 7 = outA ∧
    y.regs 6 = I.c1Count ∧
    (∀ i < j, y.mem (bP2 + i) = I.p2Bit i) ∧
    (∀ a, ¬ (bP2 ≤ a ∧ a < bP2 + j) → y.mem a = x4s.mem a)
  obtain ⟨x5, hx5, hQ4, _⟩ := ExecWithin.loop_count (B := .standard) (w := w) (N := I.s) (T := 8)
    (index := 5) (limit := 0) (x := x4s) Q4 (fun _ hy ↦ hy.1) (by
      intro y hy hlt_j
      rcases hy with ⟨rS, rL, rOne, rZ, rB1, rB3, rB4, rOut, rK, hpre, hfr⟩
      set j := y.regs 5
      have hbr : ∃ y1, ExecWithin w
          (.branch (.eq 5 4) (.op (.const 13 1))
            (.seq (.op (.bin .sub 14 5 2)) <| .seq (.op (.bin .add 12 11 14)) <|
             (.op (.load 13 12)))) y y1 5 ∧
          y1.regs 0 = I.s ∧ y1.regs 1 = I.l ∧ y1.regs 2 = 1 ∧ y1.regs 4 = 0 ∧
          y1.regs 8 = bCyc ∧ y1.regs 10 = bP2 ∧ y1.regs 11 = bP1 ∧ y1.regs 7 = outA ∧
          y1.regs 6 = I.c1Count ∧ y1.regs 5 = j ∧ y1.regs 13 = I.p2Bit j ∧ y1.mem = y.mem := by
        by_cases hj0 : j = 0
        · have hc : (Cond.eq (r := 16) 5 4).Holds y := by simpa [j, rZ] using hj0
          let y1 := y.set 13 1
          refine ⟨y1, (ExecWithin.branch_pos hc
              (ExecWithin.const (B := .standard) (fitOf 1 (by omega)))).mono (by omega),
            by simp [y1, rS], by simp [y1, rL], by simp [y1, rOne], by simp [y1, rZ],
            by simp [y1, rB1], by simp [y1, rB3], by simp [y1, rB4], by simp [y1, rOut],
            by simp [y1, rK], by simp [y1, j], by simp [y1, Algo2Instance.p2Bit, hj0],
            by simp [y1]⟩
        · have hc : ¬ (Cond.eq (r := 16) 5 4).Holds y := by simpa [j, rZ] using hj0
          have hm_p : y.mem (bP1 + (j - 1)) = I.p1Bit (j - 1) := by
            rw [hfr (bP1 + (j - 1)) (by omega)]; exact hp1 (j - 1) (by omega)
          let z1 := y.set 14 (j - 1)
          let z2 := z1.set 12 (bP1 + (j - 1))
          let z3 := z2.set 13 (I.p1Bit (j - 1))
          have e1 : ExecWithin w (.op (.bin .sub 14 5 2)) y z1 1 :=
            execSub rfl rOne (fitOf _ (by omega))
          have e2 : ExecWithin w (.op (.bin .add 12 11 14)) z1 z2 1 :=
            execAdd (by simp [z1, rB4]) (by simp [z1]) (fitOf _ (by omega))
          have e3 : ExecWithin (B := .standard) w (.op (.load 13 12)) z2 z3 1 :=
            execLoad (bP1 + (j - 1)) (by simp [z2]) (by simpa [z2, z1] using hm_p)
          refine ⟨z3, (ExecWithin.branch_neg hc (e1.seq <| e2.seq e3)).mono (by omega),
            by simp [z3, z2, z1, rS], by simp [z3, z2, z1, rL], by simp [z3, z2, z1, rOne],
            by simp [z3, z2, z1, rZ], by simp [z3, z2, z1, rB1], by simp [z3, z2, z1, rB3],
            by simp [z3, z2, z1, rB4], by simp [z3, z2, z1, rOut], by simp [z3, z2, z1, rK],
            by simp [z3, z2, z1, j], by simp [z3, Algo2Instance.p2Bit, hj0],
            by simp [z3, z2, z1]⟩
      obtain ⟨y1, hy1, rS1', rL1', rOne1', rZ1', rB11', rB31', rB41', rOut1', rK1', rI1',
        rV1', hm1'⟩ := hbr
      let y2 := y1.set 12 (bP2 + j)
      let y3 := y2.write (bP2 + j) (I.p2Bit j)
      let y4 := y3.set 5 (j + 1)
      have ea : ExecWithin w (.op (.bin .add 12 10 5)) y1 y2 1 :=
        execAdd rB31' rI1' (fitOf _ (by omega))
      have eb : ExecWithin (B := .standard) w (.op (.store 12 13)) y2 y3 1 :=
        execStore (by simp [y2]) (by simp [y2, rV1'])
      have ec : ExecWithin w (.op (.bin .add 5 5 2)) y3 y4 1 :=
        execAdd (by simp [y3, y2, rI1']) (by simp [y3, y2, rOne1']) (fitOf _ (by omega))
      have hstep := prefix_write_step (m₀ := x4s.mem) (m := y.mem) (z := y4.mem) (d := bP2)
        (j := j) (e := I.p2Bit) hpre hfr (by simp [y4, y3, y2, hm1'])
      refine ⟨y4, (hy1.seq <| ea.seq <| eb.seq ec).mono (by omega),
        ⟨by simp [y4, y3, y2, rS1'], by simp [y4, y3, y2, rL1'], by simp [y4, y3, y2, rOne1'],
         by simp [y4, y3, y2, rZ1'], by simp [y4, y3, y2, rB11'], by simp [y4, y3, y2, rB31'],
         by simp [y4, y3, y2, rB41'], by simp [y4, y3, y2, rOut1'], by simp [y4, y3, y2, rK1'],
         hstep.1, hstep.2⟩,
        by simp [y4]⟩)
    (by omega)
    ⟨hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1, hregs.2.2.2.2.2.1,
     hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.2.1,
     fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
  rcases hQ4 with ⟨rS5, rL5, rOne5, rZ5, rB15, rB35, _, rOut5, rK5, hp2, hfr⟩
  exact ⟨x5, hx5.mono (by rw [hregs.2.2.2.2.2.2.2.2.2]; omega),
    rS5, rL5, rOne5, rZ5, rB15, rB35, rOut5, rK5, hp2, fun a ha ↦ hfr a (by omega)⟩

private lemma algo2Phase5_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x5s : Data 16)
    (hregs : x5s.regs 0 = I.s ∧ x5s.regs 1 = I.l ∧ x5s.regs 2 = 1 ∧ x5s.regs 4 = 0 ∧
      x5s.regs 8 = 3 + I.s ∧ x5s.regs 11 = 5 + 5 * I.s + 3 * I.l ∧
      x5s.regs 7 = 3 + 3 * I.s + 2 * I.l ∧ x5s.regs 6 = I.c1Count ∧ x5s.regs 5 = 0)
    (hcyc : ∀ t : Fin I.l, x5s.mem (3 + I.s + t.val) = I.inCycle t) :
    ∃ x6, ExecWithin w algo2Loop5 x5s x6 (I.l * 10 + 2) ∧
      x6.regs 0 = I.s ∧ x6.regs 1 = I.l ∧ x6.regs 2 = 1 ∧
      x6.regs 7 = 3 + 3 * I.s + 2 * I.l ∧ x6.regs 6 = I.c1Count ∧
      (∀ t < I.l, x6.mem (5 + 5 * I.s + 3 * I.l + t) = I.q2Bit t) ∧
      (∀ a, ¬ (5 + 5 * I.s + 3 * I.l ≤ a ∧ a < 5 + 5 * I.s + 4 * I.l) →
        x6.mem a = x5s.mem a) := by
  have fitOf : ∀ v, v ≤ 5 * (I.s + I.l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  have hl3 : 3 ≤ I.l := I.three_le_l
  let bCyc := 3 + I.s; let bQ2 := 5 + 5 * I.s + 3 * I.l; let outA := 3 + 3 * I.s + 2 * I.l
  let Q5 (j : ℕ) (y : Data 16) : Prop :=
    y.regs 0 = I.s ∧ y.regs 1 = I.l ∧ y.regs 2 = 1 ∧ y.regs 4 = 0 ∧
    y.regs 8 = bCyc ∧ y.regs 11 = bQ2 ∧ y.regs 7 = outA ∧ y.regs 6 = I.c1Count ∧
    (∀ t < j, y.mem (bQ2 + t) = I.q2Bit t) ∧
    (∀ a, ¬ (bQ2 ≤ a ∧ a < bQ2 + j) → y.mem a = x5s.mem a)
  obtain ⟨x6, hx6, hQ5, _⟩ := ExecWithin.loop_count (B := .standard) (w := w) (N := I.l) (T := 8)
    (index := 5) (limit := 1) (x := x5s) Q5 (fun _ hy ↦ hy.2.1) (by
      intro y hy hlt_j
      rcases hy with ⟨rS, rL, rOne, rZ, rB1, rB4, rOut, rK, hpre, hfr⟩
      set j := y.regs 5
      let prev := if j = 0 then I.l - 1 else j - 1
      have hprev_lt : prev < I.l := by dsimp [prev]; split_ifs <;> omega
      have hbr : ∃ y1, ExecWithin w
          (.branch (.eq 5 4) (.op (.bin .sub 14 1 2)) (.op (.bin .sub 14 5 2))) y y1 3 ∧
          y1.regs 0 = I.s ∧ y1.regs 1 = I.l ∧ y1.regs 2 = 1 ∧ y1.regs 4 = 0 ∧
          y1.regs 8 = bCyc ∧ y1.regs 11 = bQ2 ∧ y1.regs 7 = outA ∧ y1.regs 6 = I.c1Count ∧
          y1.regs 5 = j ∧ y1.regs 14 = prev ∧ y1.mem = y.mem := by
        by_cases hj0 : j = 0
        · have hc : (Cond.eq (r := 16) 5 4).Holds y := by simpa [j, rZ] using hj0
          let y1 := y.set 14 (I.l - 1)
          have e1 : ExecWithin w (.op (.bin .sub 14 1 2)) y y1 1 :=
            execSub rL rOne (fitOf _ (by omega))
          refine ⟨y1, (ExecWithin.branch_pos hc e1).mono (by omega),
            by simp [y1, rS], by simp [y1, rL], by simp [y1, rOne], by simp [y1, rZ],
            by simp [y1, rB1], by simp [y1, rB4], by simp [y1, rOut], by simp [y1, rK],
            by simp [y1, j], by simp [y1, prev, hj0], by simp [y1]⟩
        · have hc : ¬ (Cond.eq (r := 16) 5 4).Holds y := by simpa [j, rZ] using hj0
          let y1 := y.set 14 (j - 1)
          have e1 : ExecWithin w (.op (.bin .sub 14 5 2)) y y1 1 :=
            execSub rfl rOne (fitOf _ (by omega))
          refine ⟨y1, (ExecWithin.branch_neg hc e1).mono (by omega),
            by simp [y1, rS], by simp [y1, rL], by simp [y1, rOne], by simp [y1, rZ],
            by simp [y1, rB1], by simp [y1, rB4], by simp [y1, rOut], by simp [y1, rK],
            by simp [y1, j], by simp [y1, prev, hj0], by simp [y1]⟩
      obtain ⟨y1, hy1, rS1', rL1', rOne1', rZ1', rB11', rB41', rOut1', rK1', rI1',
        rT1', hm1'⟩ := hbr
      have hm_prev : y.mem (bCyc + prev) = I.q2Bit j := by
        rw [hfr (bCyc + prev) (by omega), hcyc ⟨prev, hprev_lt⟩]
        unfold Algo2Instance.q2Bit Algo2Instance.q1Bit
        by_cases hj0 : j = 0
        · have hlt_l1 : I.l - 1 < I.l := by omega
          simp [prev, hj0, hlt_l1]
        · have hlt_j1 : j - 1 < I.l := by omega
          simp [prev, hj0, hlt_j1]
      let y2 := y1.set 12 (bCyc + prev)
      let y3 := y2.set 13 (I.q2Bit j)
      let y4 := y3.set 12 (bQ2 + j)
      let y5 := y4.write (bQ2 + j) (I.q2Bit j)
      let y6 := y5.set 5 (j + 1)
      have e2 : ExecWithin w (.op (.bin .add 12 8 14)) y1 y2 1 :=
        execAdd rB11' rT1' (fitOf _ (by omega))
      have e3 : ExecWithin (B := .standard) w (.op (.load 13 12)) y2 y3 1 :=
        execLoad (bCyc + prev) (by simp [y2]) (by simpa [y2, hm1'] using hm_prev)
      have e4 : ExecWithin w (.op (.bin .add 12 11 5)) y3 y4 1 :=
        execAdd (by simp [y3, y2, rB41']) (by simp [y3, y2, rI1']) (fitOf _ (by omega))
      have e5 : ExecWithin (B := .standard) w (.op (.store 12 13)) y4 y5 1 :=
        execStore (by simp [y4]) (by simp [y4, y3])
      have e6 : ExecWithin w (.op (.bin .add 5 5 2)) y5 y6 1 :=
        execAdd (by simp [y5, y4, y3, y2, rI1']) (by simp [y5, y4, y3, y2, rOne1'])
          (fitOf _ (by omega))
      have hstep := prefix_write_step (m₀ := x5s.mem) (m := y.mem) (z := y6.mem) (d := bQ2)
        (j := j) (e := I.q2Bit) hpre hfr (by simp [y6, y5, y4, y3, y2, hm1'])
      refine ⟨y6, (hy1.seq <| e2.seq <| e3.seq <| e4.seq <| e5.seq e6).mono (by omega),
        ⟨by simp [y6, y5, y4, y3, y2, rS1'], by simp [y6, y5, y4, y3, y2, rL1'],
         by simp [y6, y5, y4, y3, y2, rOne1'], by simp [y6, y5, y4, y3, y2, rZ1'],
         by simp [y6, y5, y4, y3, y2, rB11'], by simp [y6, y5, y4, y3, y2, rB41'],
         by simp [y6, y5, y4, y3, y2, rOut1'], by simp [y6, y5, y4, y3, y2, rK1'],
         hstep.1, hstep.2⟩,
        by simp [y6]⟩)
    (by omega)
    ⟨hregs.1, hregs.2.1, hregs.2.2.1, hregs.2.2.2.1, hregs.2.2.2.2.1, hregs.2.2.2.2.2.1,
     hregs.2.2.2.2.2.2.1, hregs.2.2.2.2.2.2.2.1, fun _ h ↦ by omega, fun _ _ ↦ rfl⟩
  rcases hQ5 with ⟨rS6, rL6, rOne6, _, _, _, rOut6, rK6, hq2, hfr⟩
  exact ⟨x6, hx6.mono (by rw [hregs.2.2.2.2.2.2.2.2]; omega),
    rS6, rL6, rOne6, rOut6, rK6, hq2, fun a ha ↦ hfr a (by omega)⟩

private lemma algo2_outputList_eq (I : Algo2Instance) (mem : ℕ → ℕ)
    (hlen : mem (3 + 3 * I.s + 2 * I.l) = 2 * (I.s + I.l) + 1)
    (hc1 : mem (4 + 3 * I.s + 2 * I.l) = I.c1Count)
    (hp1 : ∀ i < I.s, mem (5 + 3 * I.s + 2 * I.l + i) = I.p1Bit i)
    (hq1 : ∀ t < I.l, mem (5 + 4 * I.s + 2 * I.l + t) = I.q1Bit t)
    (hp2 : ∀ i < I.s, mem (5 + 4 * I.s + 3 * I.l + i) = I.p2Bit i)
    (hq2 : ∀ t < I.l, mem (5 + 5 * I.s + 3 * I.l + t) = I.q2Bit t) :
    outputList mem (3 + 3 * I.s + 2 * I.l) = I.expectedOutput := by
  have hL1 : ((List.range I.s).map I.p1Bit).length = I.s := by simp
  have hL2 : ((List.range I.l).map I.q1Bit).length = I.l := by simp
  have hL3 : ((List.range I.s).map I.p2Bit).length = I.s := by simp
  rw [outputList_eq_iff]
  refine ⟨by rw [hlen, I.length_expectedOutput], ?_⟩
  intro ⟨idx, hidx⟩
  simp only [I.length_expectedOutput] at hidx
  change mem (3 + 3 * I.s + 2 * I.l + 1 + idx) = I.expectedOutput[idx]
  cases idx with
  | zero =>
    have ha : 3 + 3 * I.s + 2 * I.l + 1 + 0 = 4 + 3 * I.s + 2 * I.l := by omega
    rw [ha, hc1]; rfl
  | succ m =>
    simp only [Algo2Instance.expectedOutput, List.getElem_cons_succ]
    by_cases h1 : m < I.s
    · have ha : 3 + 3 * I.s + 2 * I.l + 1 + (m + 1) = 5 + 3 * I.s + 2 * I.l + m := by omega
      rw [ha, hp1 m h1]
      rw [List.getElem_append_left (by simp only [List.length_append, hL1, hL2, hL3]; omega),
        List.getElem_append_left (by simp only [List.length_append, hL1, hL2]; omega),
        List.getElem_append_left (by rw [hL1]; exact h1)]
      simp
    · by_cases h2 : m < I.s + I.l
      · have ha : 3 + 3 * I.s + 2 * I.l + 1 + (m + 1) = 5 + 4 * I.s + 2 * I.l + (m - I.s) := by
          omega
        rw [ha, hq1 (m - I.s) (by omega)]
        rw [List.getElem_append_left (by simp only [List.length_append, hL1, hL2, hL3]; omega),
          List.getElem_append_left (by simp only [List.length_append, hL1, hL2]; omega),
          List.getElem_append_right (by rw [hL1]; omega)]
        simp [hL1]
      · by_cases h3 : m < 2 * I.s + I.l
        · have ha : 3 + 3 * I.s + 2 * I.l + 1 + (m + 1) =
              5 + 4 * I.s + 3 * I.l + (m - (I.s + I.l)) := by omega
          rw [ha, hp2 (m - (I.s + I.l)) (by omega)]
          rw [List.getElem_append_left (by simp only [List.length_append, hL1, hL2, hL3]; omega),
            List.getElem_append_right (by simp only [List.length_append, hL1, hL2]; omega)]
          simp [hL1, hL2]
        · have ha : 3 + 3 * I.s + 2 * I.l + 1 + (m + 1) =
              5 + 5 * I.s + 3 * I.l + (m - (2 * I.s + I.l)) := by omega
          rw [ha, hq2 (m - (2 * I.s + I.l)) (by omega)]
          rw [List.getElem_append_right (by simp only [List.length_append, hL1, hL2, hL3]; omega)]
          simp only [List.getElem_map, List.getElem_range, List.length_append, hL1, hL2, hL3]
          congr 1; omega

private lemma algo2Setup1_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) :
    ∃ x1 : Data 16, ExecWithin w algo2Setup1 (.init I.encode) x1 11 ∧
      (x1.regs 0 = I.s ∧ x1.regs 1 = I.l ∧ x1.regs 2 = 1 ∧ x1.regs 3 = 2 ∧
       x1.regs 4 = 0 ∧ x1.regs 8 = 3 + I.s ∧ x1.regs 9 = 3 + I.s + I.l ∧
       x1.regs 10 = 3 + I.s + 2 * I.l ∧ x1.regs 11 = 3 + 2 * I.s + 2 * I.l ∧
       x1.regs 7 = 3 + 3 * I.s + 2 * I.l ∧ x1.regs 5 = 0) ∧
      x1.mem = (Data.init I.encode : Data 16).mem := by
  let s := I.s; let l := I.l
  have fitOf : ∀ v, v ≤ 5 * (s + l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  let x0 : Data 16 := .init I.encode
  have hm1 : x0.mem 1 = s := by simp [x0, Data.init, Algo2Instance.encode, s]
  have hm2 : x0.mem 2 = l := by simp [x0, Data.init, Algo2Instance.encode, l]
  let u1 := x0.set 2 1; let u2 := u1.set 3 2; let u3 := u2.set 0 s; let u4 := u3.set 1 l
  let u5 := u4.set 12 3; let u6 := u5.set 8 (3 + s); let u7 := u6.set 9 (3 + s + l)
  let u8 := u7.set 10 (3 + s + l + l); let u9 := u8.set 11 (3 + s + l + l + s)
  let u10 := u9.set 7 (3 + s + l + l + s + s); let x1 := u10.set 5 0
  have hu1 : ExecWithin (B := .standard) w (.op (.const 2 1)) x0 u1 1 :=
    ExecWithin.const (fitOf 1 (by omega))
  have hu2 : ExecWithin (B := .standard) w (.op (.const 3 2)) u1 u2 1 :=
    ExecWithin.const (fitOf 2 (by omega))
  have hu3 : ExecWithin (B := .standard) w (.op (.load 0 2)) u2 u3 1 :=
    execLoad 1 (by simp [u2, u1]) (by simpa [u2, u1] using hm1)
  have hu4 : ExecWithin (B := .standard) w (.op (.load 1 3)) u3 u4 1 :=
    execLoad 2 (by simp [u3, u2]) (by simpa [u3, u2, u1] using hm2)
  have hu5 : ExecWithin (B := .standard) w (.op (.const 12 3)) u4 u5 1 :=
    ExecWithin.const (fitOf 3 (by omega))
  have hu6 : ExecWithin w (.op (.bin .add 8 12 0)) u5 u6 1 :=
    execAdd (by simp [u5]) (by simp [u5, u4, u3]) (fitOf _ (by omega))
  have hu7 : ExecWithin w (.op (.bin .add 9 8 1)) u6 u7 1 :=
    execAdd (by simp [u6]) (by simp [u6, u5, u4]) (fitOf _ (by omega))
  have hu8 : ExecWithin w (.op (.bin .add 10 9 1)) u7 u8 1 :=
    execAdd (by simp [u7]) (by simp [u7, u6, u5, u4]) (fitOf _ (by omega))
  have hu9 : ExecWithin w (.op (.bin .add 11 10 0)) u8 u9 1 :=
    execAdd (by simp [u8]) (by simp [u8, u7, u6, u5, u4, u3]) (fitOf _ (by omega))
  have hu10 : ExecWithin w (.op (.bin .add 7 11 0)) u9 u10 1 :=
    execAdd (by simp [u9]) (by simp [u9, u8, u7, u6, u5, u4, u3]) (fitOf _ (by omega))
  have hu11 : ExecWithin (B := .standard) w (.op (.const 5 0)) u10 x1 1 :=
    ExecWithin.const (fits_zero w)
  refine ⟨x1,
    (hu1.seq <| hu2.seq <| hu3.seq <| hu4.seq <| hu5.seq <| hu6.seq <| hu7.seq <| hu8.seq <|
     hu9.seq <| hu10.seq hu11).mono (by omega),
    ⟨by simp [x1, u10, u9, u8, u7, u6, u5, u4, u3, s],
     by simp [x1, u10, u9, u8, u7, u6, u5, u4, l],
     by simp [x1, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1],
     by simp [x1, u10, u9, u8, u7, u6, u5, u4, u3, u2],
     by simp [x1, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, x0],
     by simp [x1, u10, u9, u8, u7, u6, s],
     by simp [x1, u10, u9, u8, u7, s, l],
     by simp [x1, u10, u9, u8, s, l]; omega,
     by simp [x1, u10, u9, s, l]; omega,
     by simp [x1, u10, s, l]; omega,
     by simp [x1]⟩,
    by simp [x1, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, x0]⟩

private lemma algo2Setup2_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x2 : Data 16)
    (rS2 : x2.regs 0 = I.s) (rL2 : x2.regs 1 = I.l) (rOne2 : x2.regs 2 = 1)
    (rTwo2 : x2.regs 3 = 2) (rZ2 : x2.regs 4 = 0)
    (rB32 : x2.regs 10 = 3 + I.s + 2 * I.l) (rB42 : x2.regs 11 = 3 + 2 * I.s + 2 * I.l)
    (rOut2 : x2.regs 7 = 3 + 3 * I.s + 2 * I.l) :
    ∃ x2s : Data 16, ExecWithin w algo2Setup2 x2 x2s 6 ∧
      (x2s.regs 0 = I.s ∧ x2s.regs 1 = I.l ∧ x2s.regs 2 = 1 ∧ x2s.regs 3 = 2 ∧
       x2s.regs 4 = 0 ∧ x2s.regs 8 = 3 ∧ x2s.regs 9 = 3 + I.s + 2 * I.l ∧
       x2s.regs 10 = 3 + 2 * I.s + 2 * I.l ∧ x2s.regs 11 = 5 + 3 * I.s + 2 * I.l ∧
       x2s.regs 7 = 3 + 3 * I.s + 2 * I.l ∧ x2s.regs 6 = 0 ∧ x2s.regs 5 = 0) ∧
      x2s.mem = x2.mem := by
  let s := I.s; let l := I.l
  have fitOf : ∀ v, v ≤ 5 * (s + l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  let v1 := x2.set 8 3; let v2 := v1.set 9 (3 + s + 2 * l + 0)
  let v3 := v2.set 10 (3 + 2 * s + 2 * l + 0); let v4 := v3.set 11 (3 + 3 * s + 2 * l + 2)
  let v5 := v4.set 6 0; let x2s := v5.set 5 0
  have hv1 : ExecWithin (B := .standard) w (.op (.const 8 3)) x2 v1 1 :=
    ExecWithin.const (fitOf 3 (by omega))
  have hv2 : ExecWithin w (.op (.bin .add 9 10 4)) v1 v2 1 :=
    execAdd (by simp [v1, rB32, s, l]) (by simp [v1, rZ2]) (fitOf _ (by omega))
  have hv3 : ExecWithin w (.op (.bin .add 10 11 4)) v2 v3 1 :=
    execAdd (by simp [v2, v1, rB42, s, l]) (by simp [v2, v1, rZ2]) (fitOf _ (by omega))
  have hv4 : ExecWithin w (.op (.bin .add 11 7 3)) v3 v4 1 :=
    execAdd (by simp [v3, v2, v1, rOut2, s, l]) (by simp [v3, v2, v1, rTwo2]) (fitOf _ (by omega))
  have hv5 : ExecWithin (B := .standard) w (.op (.const 6 0)) v4 v5 1 :=
    ExecWithin.const (fits_zero w)
  have hv6 : ExecWithin (B := .standard) w (.op (.const 5 0)) v5 x2s 1 :=
    ExecWithin.const (fits_zero w)
  refine ⟨x2s, (hv1.seq <| hv2.seq <| hv3.seq <| hv4.seq <| hv5.seq hv6).mono (by omega),
    ⟨by simp [x2s, v5, v4, v3, v2, v1, rS2], by simp [x2s, v5, v4, v3, v2, v1, rL2],
     by simp [x2s, v5, v4, v3, v2, v1, rOne2], by simp [x2s, v5, v4, v3, v2, v1, rTwo2],
     by simp [x2s, v5, v4, v3, v2, v1, rZ2], by simp [x2s, v5, v4, v3, v2, v1],
     by simp [x2s, v5, v4, v3, v2, s, l], by simp [x2s, v5, v4, v3, s, l],
     by simp [x2s, v5, v4, s, l]; omega, by simp [x2s, v5, v4, v3, v2, v1, rOut2],
     by simp [x2s, v5], by simp [x2s]⟩,
    by simp [x2s, v5, v4, v3, v2, v1]⟩

private lemma algo2Finish_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x6 : Data 16)
    (rS6 : x6.regs 0 = I.s) (rL6 : x6.regs 1 = I.l) (rOne6 : x6.regs 2 = 1)
    (rOut6 : x6.regs 7 = 3 + 3 * I.s + 2 * I.l) (rK6 : x6.regs 6 = I.c1Count) :
    ∃ f6 : Data 16, ExecWithin w algo2Finish x6 f6 6 ∧
      f6.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
      f6.mem (3 + 3 * I.s + 2 * I.l) = 2 * (I.s + I.l) + 1 ∧
      f6.mem (4 + 3 * I.s + 2 * I.l) = I.c1Count ∧
      (∀ a, 5 + 3 * I.s + 2 * I.l ≤ a → f6.mem a = x6.mem a) := by
  let s := I.s; let l := I.l; let outA := 3 + 3 * s + 2 * l
  have fitOf : ∀ v, v ≤ 5 * (s + l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  let f1 := x6.set 12 (outA + 1); let f2 := f1.write (outA + 1) I.c1Count
  let f3 := f2.set 14 (s + l); let f4 := f3.set 14 ((s + l) + (s + l))
  let f5 := f4.set 14 ((s + l) + (s + l) + 1); let f6 := f5.write outA ((s + l) + (s + l) + 1)
  have hf1 : ExecWithin w (.op (.bin .add 12 7 2)) x6 f1 1 :=
    execAdd rOut6 rOne6 (fitOf _ (by omega))
  have hf2 : ExecWithin (B := .standard) w (.op (.store 12 6)) f1 f2 1 :=
    execStore (by simp [f1]) (by simp [f1, rK6])
  have hf3 : ExecWithin w (.op (.bin .add 14 0 1)) f2 f3 1 :=
    execAdd (by simp [f2, f1, rS6, s]) (by simp [f2, f1, rL6, l]) (fitOf _ (by omega))
  have hf4 : ExecWithin w (.op (.bin .add 14 14 14)) f3 f4 1 :=
    execAdd (by simp [f3]) (by simp [f3]) (fitOf _ (by omega))
  have hf5 : ExecWithin w (.op (.bin .add 14 14 2)) f4 f5 1 :=
    execAdd (by simp [f4]) (by simp [f4, f3, f2, f1, rOne6]) (fitOf _ (by omega))
  have hf6 : ExecWithin (B := .standard) w (.op (.store 7 14)) f5 f6 1 :=
    execStore (by simp [f5, f4, f3, f2, f1, rOut6, outA, s, l]) (by simp [f5])
  refine ⟨f6, (hf1.seq <| hf2.seq <| hf3.seq <| hf4.seq <| hf5.seq hf6).mono (by omega),
    by simp [f6, f5, f4, f3, f2, f1, rOut6, outA, s, l],
    by simp only [f6, Data.write_mem, outA, s, l, Function.update_self]; omega,
    ?_, fun a ha ↦ ?_⟩
  · have ha : 4 + 3 * s + 2 * l = outA + 1 := by omega
    rw [ha]; simp only [f6, f5, f4, f3, f2, f1, Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_self]
  · simp only [f6, f5, f4, f3, f2, f1, Data.write_mem, Data.set_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private lemma algo2Setup3_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x3 : Data 16)
    (rS3 : x3.regs 0 = I.s) (rL3 : x3.regs 1 = I.l) (rOne3 : x3.regs 2 = 1)
    (rZ3 : x3.regs 4 = 0) (rB13 : x3.regs 8 = 3)
    (rB43 : x3.regs 11 = 5 + 3 * I.s + 2 * I.l) (rOut3 : x3.regs 7 = 3 + 3 * I.s + 2 * I.l)
    (rK3 : x3.regs 6 = ((List.range I.s).map I.p1Bit).sum) :
    ∃ x3s : Data 16, ExecWithin w algo2Setup3 x3 x3s 3 ∧
      (x3s.regs 0 = I.s ∧ x3s.regs 1 = I.l ∧ x3s.regs 2 = 1 ∧ x3s.regs 4 = 0 ∧
       x3s.regs 8 = 3 + I.s ∧ x3s.regs 9 = 5 + 4 * I.s + 2 * I.l ∧
       x3s.regs 11 = 5 + 3 * I.s + 2 * I.l ∧ x3s.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
       x3s.regs 6 = ((List.range I.s).map I.p1Bit).sum ∧ x3s.regs 5 = 0) ∧
      x3s.mem = x3.mem := by
  let s := I.s; let l := I.l
  have fitOf : ∀ v, v ≤ 5 * (s + l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  let w1 := x3.set 8 (3 + s); let w2 := w1.set 9 (5 + 3 * s + 2 * l + s); let x3s := w2.set 5 0
  have hw1 : ExecWithin w (.op (.bin .add 8 8 0)) x3 w1 1 := execAdd rB13 rS3 (fitOf _ (by omega))
  have hw2 : ExecWithin w (.op (.bin .add 9 11 0)) w1 w2 1 :=
    execAdd (by simp [w1, rB43, s, l]) (by simp [w1, rS3, s]) (fitOf _ (by omega))
  have hw3 : ExecWithin (B := .standard) w (.op (.const 5 0)) w2 x3s 1 :=
    ExecWithin.const (fits_zero w)
  refine ⟨x3s, (hw1.seq <| hw2.seq hw3).mono (by omega),
    ⟨by simp [x3s, w2, w1, rS3], by simp [x3s, w2, w1, rL3], by simp [x3s, w2, w1, rOne3],
     by simp [x3s, w2, w1, rZ3], by simp [x3s, w2, w1, s], by simp [x3s, w2, s, l]; omega,
     by simp [x3s, w2, w1, rB43], by simp [x3s, w2, w1, rOut3], by simp [x3s, w2, w1, rK3],
     by simp [x3s]⟩,
    by simp [x3s, w2, w1]⟩

private lemma algo2Setup4_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x4 : Data 16)
    (rS4 : x4.regs 0 = I.s) (rL4 : x4.regs 1 = I.l) (rOne4 : x4.regs 2 = 1)
    (rZ4 : x4.regs 4 = 0) (rB14 : x4.regs 8 = 3 + I.s)
    (rB24 : x4.regs 9 = 5 + 4 * I.s + 2 * I.l) (rB44 : x4.regs 11 = 5 + 3 * I.s + 2 * I.l)
    (rOut4 : x4.regs 7 = 3 + 3 * I.s + 2 * I.l) (rK4 : x4.regs 6 = I.c1Count) :
    ∃ x4s : Data 16, ExecWithin w algo2Setup4 x4 x4s 2 ∧
      (x4s.regs 0 = I.s ∧ x4s.regs 1 = I.l ∧ x4s.regs 2 = 1 ∧ x4s.regs 4 = 0 ∧
       x4s.regs 8 = 3 + I.s ∧ x4s.regs 10 = 5 + 4 * I.s + 3 * I.l ∧
       x4s.regs 11 = 5 + 3 * I.s + 2 * I.l ∧ x4s.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
       x4s.regs 6 = I.c1Count ∧ x4s.regs 5 = 0) ∧
      x4s.mem = x4.mem := by
  let s := I.s; let l := I.l
  have fitOf : ∀ v, v ≤ 5 * (s + l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  let q1 := x4.set 10 (5 + 4 * s + 2 * l + l); let x4s := q1.set 5 0
  have hq1_e : ExecWithin w (.op (.bin .add 10 9 1)) x4 q1 1 :=
    execAdd rB24 rL4 (fitOf _ (by omega))
  have hq2_e : ExecWithin (B := .standard) w (.op (.const 5 0)) q1 x4s 1 :=
    ExecWithin.const (fits_zero w)
  refine ⟨x4s, (hq1_e.seq hq2_e).mono (by omega),
    ⟨by simp [x4s, q1, rS4], by simp [x4s, q1, rL4], by simp [x4s, q1, rOne4],
     by simp [x4s, q1, rZ4], by simp [x4s, q1, rB14], by simp [x4s, q1, s, l]; omega,
     by simp [x4s, q1, rB44], by simp [x4s, q1, rOut4], by simp [x4s, q1, rK4], by simp [x4s]⟩,
    by simp [x4s, q1]⟩

private lemma algo2Setup5_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x5 : Data 16)
    (rS5 : x5.regs 0 = I.s) (rL5 : x5.regs 1 = I.l) (rOne5 : x5.regs 2 = 1)
    (rZ5 : x5.regs 4 = 0) (rB15 : x5.regs 8 = 3 + I.s)
    (rB35 : x5.regs 10 = 5 + 4 * I.s + 3 * I.l)
    (rOut5 : x5.regs 7 = 3 + 3 * I.s + 2 * I.l) (rK5 : x5.regs 6 = I.c1Count) :
    ∃ x5s : Data 16, ExecWithin w algo2Setup5 x5 x5s 2 ∧
      (x5s.regs 0 = I.s ∧ x5s.regs 1 = I.l ∧ x5s.regs 2 = 1 ∧ x5s.regs 4 = 0 ∧
       x5s.regs 8 = 3 + I.s ∧ x5s.regs 11 = 5 + 5 * I.s + 3 * I.l ∧
       x5s.regs 7 = 3 + 3 * I.s + 2 * I.l ∧ x5s.regs 6 = I.c1Count ∧ x5s.regs 5 = 0) ∧
      x5s.mem = x5.mem := by
  let s := I.s; let l := I.l
  have fitOf : ∀ v, v ≤ 5 * (s + l) + 6 → Fits w v := fun v hv ↦ Fits.of_le hfit hv
  let p1 := x5.set 11 (5 + 4 * s + 3 * l + s); let x5s := p1.set 5 0
  have hp1_e : ExecWithin w (.op (.bin .add 11 10 0)) x5 p1 1 :=
    execAdd rB35 rS5 (fitOf _ (by omega))
  have hp2_e : ExecWithin (B := .standard) w (.op (.const 5 0)) p1 x5s 1 :=
    ExecWithin.const (fits_zero w)
  refine ⟨x5s, (hp1_e.seq hp2_e).mono (by omega),
    ⟨by simp [x5s, p1, rS5], by simp [x5s, p1, rL5], by simp [x5s, p1, rOne5],
     by simp [x5s, p1, rZ5], by simp [x5s, p1, rB15], by simp [x5s, p1, s, l]; omega,
     by simp [x5s, p1, rOut5], by simp [x5s, p1, rK5], by simp [x5s]⟩,
    by simp [x5s, p1]⟩

private lemma not_in_range_of_lt {a lo hi : ℕ} (h : a < lo) : ¬ (lo ≤ a ∧ a < hi) := by omega

private lemma algo2Part1_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) :
    ∃ x3, ExecWithin w algo2Part1 (.init I.encode) x3 (20 * I.s + 14 * I.l + 21) ∧
      x3.regs 0 = I.s ∧ x3.regs 1 = I.l ∧ x3.regs 2 = 1 ∧ x3.regs 4 = 0 ∧
      x3.regs 8 = 3 ∧ x3.regs 11 = 5 + 3 * I.s + 2 * I.l ∧
      x3.regs 7 = 3 + 3 * I.s + 2 * I.l ∧
      x3.regs 6 = ((List.range I.s).map I.p1Bit).sum ∧
      (∀ i < I.s, x3.mem (5 + 3 * I.s + 2 * I.l + i) = I.p1Bit i) ∧
      (∀ t : Fin I.l, x3.mem (3 + I.s + t.val) = I.inCycle t) := by
  obtain ⟨x1, hx1, hregs1, hmem1⟩ := algo2Setup1_exec I hfit
  obtain ⟨x2, hx2, rS2, rL2, rOne2, rTwo2, rZ2, rB32, rB42, rOut2, hdeg, hhas, hfr2⟩ :=
    algo2Phase1_exec I hfit x1 hregs1 hmem1
  obtain ⟨x2s, hx2s, hregs2, hm2s⟩ :=
    algo2Setup2_exec I hfit x2 rS2 rL2 rOne2 rTwo2 rZ2 rB32 rB42 rOut2
  have hsp2 : ∀ i : Fin I.s, x2s.mem (3 + i.val) = I.inSpine i := fun i ↦ by
    rw [hm2s, hfr2 _ (not_in_range_of_lt (by have := i.isLt; omega))]; exact encode_mem_spine I i
  obtain ⟨x3, hx3, rS3, rL3, rOne3, _, rZ3, rB13, rB43, rOut3, rK3, hp1, hfr3⟩ :=
    algo2Phase2_exec I hfit x2s hregs2 hsp2
      (fun p hp ↦ by rw [hm2s]; exact hhas p hp)
      (fun p hp ↦ by rw [hm2s]; exact hdeg p hp)
  have hcyc3 : ∀ t : Fin I.l, x3.mem (3 + I.s + t.val) = I.inCycle t := fun t ↦ by
    have ht := t.isLt
    rw [hfr3 _ (not_in_range_of_lt (by omega)), hm2s, hfr2 _ (not_in_range_of_lt (by omega))]
    exact encode_mem_cycle I t
  exact ⟨x3, (hx1.seq <| hx2.seq <| hx2s.seq hx3).mono (by omega),
    rS3, rL3, rOne3, rZ3, rB13, rB43, rOut3, rK3, hp1, hcyc3⟩

private lemma algo2Part2_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) (x3 : Data 16)
    (rS3 : x3.regs 0 = I.s) (rL3 : x3.regs 1 = I.l) (rOne3 : x3.regs 2 = 1)
    (rZ3 : x3.regs 4 = 0) (rB13 : x3.regs 8 = 3)
    (rB43 : x3.regs 11 = 5 + 3 * I.s + 2 * I.l) (rOut3 : x3.regs 7 = 3 + 3 * I.s + 2 * I.l)
    (rK3 : x3.regs 6 = ((List.range I.s).map I.p1Bit).sum)
    (hp1 : ∀ i < I.s, x3.mem (5 + 3 * I.s + 2 * I.l + i) = I.p1Bit i)
    (hcyc : ∀ t : Fin I.l, x3.mem (3 + I.s + t.val) = I.inCycle t) :
    ∃ f6, ExecWithin w algo2Part2 x3 f6 (16 * I.s + 20 * I.l + 29) ∧
      outputList f6.mem (f6.regs 7) = I.expectedOutput ∧
      f6.regs 7 = 3 + 3 * I.s + 2 * I.l := by
  obtain ⟨x3s, hx3s, hregs3, hm3s⟩ :=
    algo2Setup3_exec I hfit x3 rS3 rL3 rOne3 rZ3 rB13 rB43 rOut3 rK3
  have hcyc3 : ∀ t : Fin I.l, x3s.mem (3 + I.s + t.val) = I.inCycle t := fun t ↦ by
    rw [hm3s]; exact hcyc t
  obtain ⟨x4, hx4, rS4, rL4, rOne4, rZ4, rB14, rB24, rB44, rOut4, rK4, hq1, hfr4⟩ :=
    algo2Phase3_exec I hfit x3s hregs3 hcyc3
  obtain ⟨x4s, hx4s, hregs4, hm4s⟩ :=
    algo2Setup4_exec I hfit x4 rS4 rL4 rOne4 rZ4 rB14 rB24 rB44 rOut4 rK4
  have hp1_4 : ∀ i < I.s, x4s.mem (5 + 3 * I.s + 2 * I.l + i) = I.p1Bit i := fun i hi ↦ by
    rw [hm4s, hfr4 _ (not_in_range_of_lt (by clear * - hi; omega)), hm3s]; exact hp1 i hi
  obtain ⟨x5, hx5, rS5, rL5, rOne5, rZ5, rB15, rB35, rOut5, rK5, hp2, hfr5⟩ :=
    algo2Phase4_exec I hfit x4s hregs4 hp1_4
  obtain ⟨x5s, hx5s, hregs5, hm5s⟩ :=
    algo2Setup5_exec I hfit x5 rS5 rL5 rOne5 rZ5 rB15 rB35 rOut5 rK5
  have hcyc5 : ∀ t : Fin I.l, x5s.mem (3 + I.s + t.val) = I.inCycle t := fun t ↦ by
    have ht := t.isLt
    rw [hm5s, hfr5 _ (not_in_range_of_lt (by clear * - ht; omega)), hm4s,
      hfr4 _ (not_in_range_of_lt (by clear * - ht; omega))]
    exact hcyc3 t
  obtain ⟨x6, hx6, rS6, rL6, rOne6, rOut6, rK6, hq2, hfr6⟩ :=
    algo2Phase5_exec I hfit x5s hregs5 hcyc5
  obtain ⟨f6, hFin, hOut_reg, hf6_len, hf6_c1, hf6_gt⟩ :=
    algo2Finish_exec I hfit x6 rS6 rL6 rOne6 rOut6 rK6
  have hstep : 3 + (I.l * 8 + 2 + (2 + (I.s * 10 + 2 + (2 + (I.l * 10 + 2 + 6))))) ≤
      16 * I.s + 20 * I.l + 29 := by clear * -; omega
  have hExec : ExecWithin w algo2Part2 x3 f6 (16 * I.s + 20 * I.l + 29) :=
    (hx3s.seq <| hx4.seq <| hx4s.seq <| hx5.seq <| hx5s.seq <| hx6.seq hFin).mono hstep
  have hOut_list : outputList f6.mem (f6.regs 7) = I.expectedOutput := by
    rw [hOut_reg]
    refine algo2_outputList_eq I f6.mem hf6_len hf6_c1 ?_ ?_ ?_ ?_
    · intro i hi
      rw [hf6_gt _ (Nat.le_add_right _ _), hfr6 _ (not_in_range_of_lt (by clear * - hi; omega)),
        hm5s, hfr5 _ (not_in_range_of_lt (by clear * - hi; omega)), hp1_4 i hi]
    · intro t ht
      rw [hf6_gt _ (by clear * -; omega), hfr6 _ (not_in_range_of_lt (by clear * - ht; omega)),
        hm5s, hfr5 _ (not_in_range_of_lt (by clear * - ht; omega)), hm4s, hq1 t ht]
    · intro i hi
      rw [hf6_gt _ (by clear * -; omega), hfr6 _ (not_in_range_of_lt (by clear * - hi; omega)),
        hm5s, hp2 i hi]
    · intro t ht
      rw [hf6_gt _ (by clear * -; omega), hq2 t ht]
  exact ⟨f6, hExec, hOut_list, hOut_reg⟩

private lemma algo2Code_exec {w : ℕ} (I : Algo2Instance)
    (hfit : Fits w (5 * (I.s + I.l) + 6)) :
    ∃ y, ExecWithin w algo2Code (.init I.encode) y (36 * I.s + 34 * I.l + 50) ∧
      outputList y.mem (y.regs 7) = I.expectedOutput ∧
      Fits w (y.regs 7 + I.expectedOutput.length) := by
  obtain ⟨x3, hx3, rS3, rL3, rOne3, rZ3, rB13, rB43, rOut3, rK3, hp1, hcyc⟩ :=
    algo2Part1_exec I hfit
  obtain ⟨f6, hf6, hOut_list, hOut_reg⟩ :=
    algo2Part2_exec I hfit x3 rS3 rL3 rOne3 rZ3 rB13 rB43 rOut3 rK3 hp1 hcyc
  exact ⟨f6, (hx3.seq hf6).mono (by omega), hOut_list,
    by rw [hOut_reg, I.length_expectedOutput]; exact Fits.of_le hfit (by omega)⟩

/-- **Linear-time Word-RAM certification of repaired Algorithm 2 (`thm:main_caterpillar_bound`)**:
`algo2Program` computes `[|C₁|] ++ P₁ ++ Q₁ ++ P₂ ++ Q₂` in at most `36 * I.s + 34 * I.l + 51`
standard word-RAM instructions at every word width `w` with `5 * (I.s + I.l) + 6 < 2 ^ w`. -/
theorem algo2_computesListInTime :
    algo2Program.ComputesListInTime
      (fun _ (I : Algo2Instance) ↦ I.encode)
      (fun I _ ↦ 36 * I.s + 34 * I.l + 51)
      (fun I w ↦ Fits w (5 * (I.s + I.l) + 6))
      (fun I ↦ I.expectedOutput) :=
  Code.computesListInTime_program algo2Code 7 fun I _ hw _ ↦ algo2Code_exec I hw

end Algo2WordRAM

end Papers.arxiv_2607_23155
