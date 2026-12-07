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

public import Papers.arxiv_2605_08588.Defs
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.WordRAM.Width

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified Word-RAM Matrix-Multiplication and Triangle-Detection Callees

Following the concrete finite callee convention of `Cslib.Algorithms.WordRAM.ThreeSum.Host.Callee`,
we package black-box Word-RAM subroutines for square 0-1 matrix multiplication (`SquareMMCallee`,
`SquareIntMMCallee`), rectangular 0-1 matrix multiplication (`RectMMCallee`), and unweighted
triangle detection (`TriCallee`) as concrete finite `Code .standard` programs with explicit
charged instruction bounds, logarithmic width guarantees, and caller-prefix memory preservation.

We also prove:
* `wordRAM_exec_steps_pos`: every Word-RAM execution takes at least `1` instruction, yielding
  `1 ≤ mm.time 1` and (under Assumption 2 `IsMMMonotone`) `n^2 ≤ mm.time n` automatically with
  no extra hypothesis.
* `naiveSquareIntMMCallee`, `naiveSquareMMCallee`, and `naiveTriCallee`: concrete, verified
  `O(s^3)` Word-RAM programs inhabiting every callee interface (unconditional non-vacuity
  witnesses satisfying `IsMMMonotone`).
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib.WordRAM

/-! ### Basic Execution Positivity and Width Helpers -/

/-- Every `WordRAM.Exec` run executes at least one instruction. -/
theorem wordRAM_exec_steps_pos {B : Basis} {r w t : ℕ} {c : Code B r} {x y : Data r}
    (h : Exec w c x y t) : 1 ≤ t := by
  induction h with
  | op _ => exact le_rfl
  | seq _ _ _ _ => omega
  | branch_pos _ _ _ => omega
  | branch_neg _ _ _ => omega
  | loop_exit _ => omega
  | loop_iter _ _ _ _ _ => omega

/-- Every `WordRAM.ExecWithin` run has positive time allowance. -/
theorem wordRAM_execWithin_budget_pos {B : Basis} {r w T : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecWithin w c x y T) : 1 ≤ T := by
  obtain ⟨t, ht, he⟩ := h
  exact (wordRAM_exec_steps_pos he).trans ht

/-- Associativity transport for `ExecWithin` on sequenced `Code` blocks. -/
theorem execWithin_seq_assoc {B : Basis} {r w T : ℕ} {c₁ c₂ c₃ : Code B r} {x z : Data r}
    (h : ExecWithin w (.seq (.seq c₁ c₂) c₃) x z T) :
    ExecWithin w (.seq c₁ (.seq c₂ c₃)) x z T := by
  obtain ⟨t, ht, h⟩ := h
  cases h with
  | seq h12 h3 =>
    cases h12 with
    | seq h1 h2 => exact ⟨_, by omega, .seq h1 (.seq h2 h3)⟩

/-- From `2 * Nat.clog 2 m ≤ w`, any value `< m * m` fits in `w` bits. -/
theorem fits_of_two_mul_clog_le {w m v : ℕ}
    (hw : 2 * Nat.clog 2 m ≤ w) (hv : v < m * m) : Fits w v := by
  have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog Nat.one_lt_two m
  have h2 : m * m ≤ 2 ^ (2 * Nat.clog 2 m) := by
    rw [Nat.mul_comm 2, pow_mul, pow_two]
    exact Nat.mul_le_mul h1 h1
  have h3 : 2 ^ (2 * Nat.clog 2 m) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  exact fits_iff.mpr (hv.trans_le (h2.trans h3))

/-- Witness pair `(xVal, zVal)` represents vertices `x, z : Fin n` connected by `G.Adj x z`
that can be completed by some middle vertex `y : Fin n` to a target-`S` triangle `(x, y, z)` in
`(G, wt')`. -/
@[expose] def IsValidTargetXZ {n : ℕ} (G : SimpleGraph (Fin n)) (wt' : Fin n → ℕ)
    (S xVal zVal : ℕ) : Prop :=
  ∃ (x z : Fin n), xVal = x.val ∧ zVal = z.val ∧ G.Adj x z ∧
    ∃ y : Fin n, G.Adj x y ∧ G.Adj y z ∧ wt' x + wt' y + wt' z = S

/-! ### Square Matrix-Multiplication Callees -/

/-- Protocol register `k : Fin 5` inside a `SquareMMCallee r`'s register file `Fin (r + 5)`:
`0 = side`, `1 = baseA`, `2 = baseB`, `3 = baseC`, `4 = free`. -/
abbrev mmArg {r : ℕ} (k : Fin 5) : Fin (r + 5) :=
  ⟨k.val, by omega⟩

theorem mmArg_val {r : ℕ} (k : Fin 5) : (mmArg (r := r) k).val = k.val := rfl

/-- A certified finite Word-RAM subroutine multiplying two `s × s` 0-1 matrices `A, B` into `C`
with Boolean/support semantics (`C[i, k] ≠ 0 ↔ ∃ j, A[i, j] = 1 ∧ B[j, k] = 1`).
Caller memory strictly below `baseA` is preserved verbatim. -/
structure SquareMMCallee (r : ℕ) where
  /-- Fixed Word-RAM code block (with protocol registers `0..4` and `r` scratch registers). -/
  code : Code .standard (r + 5)
  /-- Charged instruction bound `MM(s)` depending only on the matrix side `s`. -/
  time : ℕ → ℕ
  /-- Logarithmic word-width multiplier. -/
  widthCoeff : ℕ
  /-- Positivity of `widthCoeff`. -/
  coeff_pos : 0 < widthCoeff
  /-- Width-blindness: wider words do not alter execution. -/
  not_readsWidth : ¬code.ReadsWidth
  /-- Deterministic (`rand`-free) execution. -/
  isRandFree : code.IsRandFree
  /-- Certified execution, support-exact product at `[baseC, baseC + s*s)`, and caller-prefix
  preservation for all addresses `< baseA`. -/
  exec : ∀ (w s baseA baseB baseC free : ℕ) (x : Data (r + 5))
    (A B : Fin s → Fin s → ℕ),
    0 < s →
    baseA + s * s ≤ baseB → baseB + s * s ≤ baseC → baseC + s * s ≤ free →
    widthCoeff * Nat.clog 2 (free + s + 2) ≤ w →
    x.regs (mmArg 0) = s →
    x.regs (mmArg 1) = baseA →
    x.regs (mmArg 2) = baseB →
    x.regs (mmArg 3) = baseC →
    x.regs (mmArg 4) = free →
    (∀ i j, A i j ≤ 1) →
    (∀ i j, B i j ≤ 1) →
    (∀ i j, x.mem (baseA + i.val * s + j.val) = A i j) →
    (∀ i j, x.mem (baseB + i.val * s + j.val) = B i j) →
    ∃ y : Data (r + 5),
      ExecWithin w code x y (time s) ∧
      (∀ i k : Fin s,
        y.mem (baseC + i.val * s + k.val) ≠ 0 ↔ ∃ j : Fin s, A i j = 1 ∧ B j k = 1) ∧
      ∀ a < baseA, y.mem a = x.mem a

/-- Every `SquareMMCallee` automatically satisfies `1 ≤ mm.time s` for every `s ≥ 1`. -/
theorem SquareMMCallee.one_le_time {r : ℕ} (mm : SquareMMCallee r) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ mm.time s := by
  let w := mm.widthCoeff * Nat.clog 2 (3 * (s * s) + s + 2)
  let regs : Fin (r + 5) → ℕ := fun i =>
    if i = mmArg 0 then s
    else if i = mmArg 1 then 0
    else if i = mmArg 2 then s * s
    else if i = mmArg 3 then 2 * (s * s)
    else if i = mmArg 4 then 3 * (s * s)
    else 0
  let x : Data (r + 5) := ⟨regs, fun _ => 0⟩
  have hregs0 : x.regs (mmArg 0) = s := by simp [x, regs]
  have hregs1 : x.regs (mmArg 1) = 0 := by
    have h10 : mmArg (r := r) 1 ≠ mmArg 0 := fun h => absurd (congrArg Fin.val h) (by simp)
    simp [x, regs, h10]
  have hregs2 : x.regs (mmArg 2) = s * s := by
    have h20 : mmArg (r := r) 2 ≠ mmArg 0 := fun h => absurd (congrArg Fin.val h) (by simp)
    have h21 : mmArg (r := r) 2 ≠ mmArg 1 := fun h => absurd (congrArg Fin.val h) (by simp)
    simp [x, regs, h20, h21]
  have hregs3 : x.regs (mmArg 3) = 2 * (s * s) := by
    have h30 : mmArg (r := r) 3 ≠ mmArg 0 := fun h => absurd (congrArg Fin.val h) (by simp)
    have h31 : mmArg (r := r) 3 ≠ mmArg 1 := fun h => absurd (congrArg Fin.val h) (by simp)
    have h32 : mmArg (r := r) 3 ≠ mmArg 2 := fun h => absurd (congrArg Fin.val h) (by simp)
    simp [x, regs, h30, h31, h32]
  have hregs4 : x.regs (mmArg 4) = 3 * (s * s) := by
    have h40 : mmArg (r := r) 4 ≠ mmArg 0 :=
      fun h => absurd (congrArg Fin.val h) (by simp)
    have h41 : mmArg (r := r) 4 ≠ mmArg 1 :=
      fun h => absurd (congrArg Fin.val h) (by simp)
    have h42 : mmArg (r := r) 4 ≠ mmArg 2 :=
      fun h => absurd (congrArg Fin.val h) (by simp)
    have h43 : mmArg (r := r) 4 ≠ mmArg 3 :=
      fun h => absurd (congrArg Fin.val h) (by simp)
    simp [x, regs, h40, h41, h42, h43]
  obtain ⟨y, hy, _, _⟩ := mm.exec w s 0 (s * s) (2 * (s * s)) (3 * (s * s)) x
    (fun _ _ => 0) (fun _ _ => 0) hs (by omega) (by omega) (by omega) le_rfl
    hregs0 hregs1 hregs2 hregs3 hregs4
    (fun _ _ => Nat.zero_le 1) (fun _ _ => Nat.zero_le 1)
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact wordRAM_execWithin_budget_pos hy

/-- Under Assumption 2 (`IsMMMonotone mm.time`), any `SquareMMCallee` automatically satisfies
`n^2 ≤ mm.time n` for every `n ≥ 1`. -/
theorem SquareMMCallee.sq_le_time {r : ℕ} (mm : SquareMMCallee r)
    (hMM : IsMMMonotone mm.time) {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 ≤ mm.time n :=
  hMM.sq_le (mm.one_le_time le_rfl) hn

/-- A certified finite Word-RAM subroutine computing the exact integer product
`∑ j, A[i,j] * B[j,k]` of two `s × s` 0-1 matrices `A, B`. Used for both detection
(via `toSquareMMCallee`) and counting (Section 4). -/
structure SquareIntMMCallee (r : ℕ) where
  /-- Fixed Word-RAM code block (protocol registers `0..4` and `r` scratch registers). -/
  code : Code .standard (r + 5)
  /-- Charged instruction bound `MM(s)` depending only on the matrix side `s`. -/
  time : ℕ → ℕ
  /-- Logarithmic word-width multiplier. -/
  widthCoeff : ℕ
  /-- Positivity of `widthCoeff`. -/
  coeff_pos : 0 < widthCoeff
  /-- Width-blindness. -/
  not_readsWidth : ¬code.ReadsWidth
  /-- Deterministic (`rand`-free) execution. -/
  isRandFree : code.IsRandFree
  /-- Certified execution producing exact entrywise integer product at `[baseC, baseC + s*s)`. -/
  exec : ∀ (w s baseA baseB baseC free : ℕ) (x : Data (r + 5))
    (A B : Fin s → Fin s → ℕ),
    0 < s →
    baseA + s * s ≤ baseB → baseB + s * s ≤ baseC → baseC + s * s ≤ free →
    widthCoeff * Nat.clog 2 (free + s + 2) ≤ w →
    x.regs (mmArg 0) = s →
    x.regs (mmArg 1) = baseA →
    x.regs (mmArg 2) = baseB →
    x.regs (mmArg 3) = baseC →
    x.regs (mmArg 4) = free →
    (∀ i j, A i j ≤ 1) →
    (∀ i j, B i j ≤ 1) →
    (∀ i j, x.mem (baseA + i.val * s + j.val) = A i j) →
    (∀ i j, x.mem (baseB + i.val * s + j.val) = B i j) →
    ∃ y : Data (r + 5),
      ExecWithin w code x y (time s) ∧
      (∀ i k : Fin s, y.mem (baseC + i.val * s + k.val) = ∑ j : Fin s, A i j * B j k) ∧
      ∀ a < baseA, y.mem a = x.mem a

/-- Every exact 0-1 integer matrix multiplication callee directly serves as a Boolean-support
`SquareMMCallee` with identical code and identical runtime. -/
def SquareIntMMCallee.toSquareMMCallee {r : ℕ} (mm : SquareIntMMCallee r) :
    SquareMMCallee r where
  code := mm.code
  time := mm.time
  widthCoeff := mm.widthCoeff
  coeff_pos := mm.coeff_pos
  not_readsWidth := mm.not_readsWidth
  isRandFree := mm.isRandFree
  exec w s baseA baseB baseC free x A B hs hAB hBC hCF hw hr0 hr1 hr2 hr3 hr4 hA hB hmA hmB := by
    obtain ⟨y, hy, hprod, hframe⟩ :=
      mm.exec w s baseA baseB baseC free x A B hs hAB hBC hCF hw hr0 hr1 hr2 hr3 hr4 hA hB hmA hmB
    refine ⟨y, hy, fun i k => ?_, hframe⟩
    rw [hprod i k]
    constructor
    · intro hne
      obtain ⟨j, -, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨hA0, hB0⟩ := mul_ne_zero_iff.mp hjne
      have hAi : A i j ≤ 1 := hA i j
      have hBk : B j k ≤ 1 := hB j k
      exact ⟨j, by omega, by omega⟩
    · rintro ⟨j, hAi, hBk⟩
      have hpos : 0 < ∑ j' : Fin s, A i j' * B j' k :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ j, by rw [hAi, hBk]; decide⟩
      exact hpos.ne'

/-! ### Rectangular Matrix-Multiplication Callee (Lemma 1 Direct Interface) -/

/-- Protocol register `k : Fin 7` inside a `RectMMCallee r`:
`0 = a`, `1 = b`, `2 = c`, `3 = baseA`, `4 = baseB`, `5 = baseC`, `6 = free`. -/
abbrev rectMMArg {r : ℕ} (k : Fin 7) : Fin (r + 7) :=
  ⟨k.val, by omega⟩

/-- A certified finite Word-RAM subroutine multiplying an `a × b` 0-1 matrix `A` by a `b × c` 0-1
matrix `B` into an `a × c` matrix `C` in time `MM(a, b, c)` (`main.tex:379, 405-412`). -/
structure RectMMCallee (r : ℕ) where
  /-- Fixed Word-RAM code block (protocol registers `0..6` and `r` scratch registers). -/
  code : Code .standard (r + 7)
  /-- Charged instruction bound `MM(a, b, c)`. -/
  time : ℕ → ℕ → ℕ → ℕ
  /-- Logarithmic word-width multiplier. -/
  widthCoeff : ℕ
  /-- Positivity of `widthCoeff`. -/
  coeff_pos : 0 < widthCoeff
  /-- Width-blindness. -/
  not_readsWidth : ¬code.ReadsWidth
  /-- Deterministic execution. -/
  isRandFree : code.IsRandFree
  /-- Certified rectangular matrix multiplication execution. -/
  exec : ∀ (w a b c baseA baseB baseC free : ℕ) (x : Data (r + 7))
    (A : Fin a → Fin b → ℕ) (B : Fin b → Fin c → ℕ),
    0 < a → 0 < b → 0 < c →
    baseA + a * b ≤ baseB → baseB + b * c ≤ baseC → baseC + a * c ≤ free →
    widthCoeff * Nat.clog 2 (free + a + b + c + 2) ≤ w →
    x.regs (rectMMArg 0) = a →
    x.regs (rectMMArg 1) = b →
    x.regs (rectMMArg 2) = c →
    x.regs (rectMMArg 3) = baseA →
    x.regs (rectMMArg 4) = baseB →
    x.regs (rectMMArg 5) = baseC →
    x.regs (rectMMArg 6) = free →
    (∀ i j, A i j ≤ 1) →
    (∀ j k, B j k ≤ 1) →
    (∀ i j, x.mem (baseA + i.val * b + j.val) = A i j) →
    (∀ j k, x.mem (baseB + j.val * c + k.val) = B j k) →
    ∃ y : Data (r + 7),
      ExecWithin w code x y (time a b c) ∧
      (∀ (i : Fin a) (k : Fin c),
        y.mem (baseC + i.val * c + k.val) ≠ 0 ↔ ∃ j : Fin b, A i j = 1 ∧ B j k = 1) ∧
      ∀ addr < baseA, y.mem addr = x.mem addr

/-! ### Unweighted Triangle Detection Callee (Section 4, `Tri(n)`) -/

/-- Protocol register `k : Fin 4` inside a `TriCallee r`:
`0 = m`, `1 = baseAdj`, `2 = free`, `3 = out`. -/
abbrev triArg {r : ℕ} (k : Fin 4) : Fin (r + 4) :=
  ⟨k.val, by omega⟩

theorem triArg_val {r : ℕ} (k : Fin 4) : (triArg (r := r) k).val = k.val := rfl

/-- A certified finite Word-RAM subroutine detecting an unweighted triangle in an `m`-vertex simple
graph stored as an `m × m` 0-1 adjacency matrix at `[baseAdj, baseAdj + m * m)` in time `Tri(m)`
(Section 4, "Reduction to Unweighted Triangle Detection", `main.tex:484-493`). -/
structure TriCallee (r : ℕ) where
  /-- Fixed Word-RAM code block (protocol registers `0..3` and `r` scratch registers). -/
  code : Code .standard (r + 4)
  /-- Charged instruction bound `Tri(m)` depending only on the number of vertices `m`. -/
  time : ℕ → ℕ
  /-- Logarithmic word-width multiplier. -/
  widthCoeff : ℕ
  /-- Positivity of `widthCoeff`. -/
  coeff_pos : 0 < widthCoeff
  /-- Width-blindness. -/
  not_readsWidth : ¬code.ReadsWidth
  /-- Deterministic execution. -/
  isRandFree : code.IsRandFree
  /-- Certified unweighted triangle detection preserving memory `< baseAdj`. -/
  exec : ∀ (w m baseAdj free : ℕ) (x : Data (r + 4)) (G : SimpleGraph (Fin m)),
    0 < m →
    baseAdj + m * m ≤ free →
    widthCoeff * Nat.clog 2 (free + m + 2) ≤ w →
    x.regs (triArg 0) = m →
    x.regs (triArg 1) = baseAdj →
    x.regs (triArg 2) = free →
    (∀ u v : Fin m, x.mem (baseAdj + u.val * m + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0) →
    ∃ y : Data (r + 4),
      ExecWithin w code x y (time m) ∧
      y.regs (triArg 3) ≤ 1 ∧
      (y.regs (triArg 3) = 1 ↔ HasTriangle G) ∧
      ∀ a < baseAdj, y.mem a = x.mem a

/-- Every `TriCallee` automatically satisfies `1 ≤ tri.time m` for every `m ≥ 1`. -/
theorem TriCallee.one_le_time {r : ℕ} (tri : TriCallee r) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ tri.time m := by
  let w := tri.widthCoeff * Nat.clog 2 (m * m + m + 2)
  let regs : Fin (r + 4) → ℕ := fun i =>
    if i = triArg 0 then m
    else if i = triArg 1 then 0
    else if i = triArg 2 then m * m
    else 0
  let x : Data (r + 4) := ⟨regs, fun _ => 0⟩
  have hregs0 : x.regs (triArg 0) = m := by simp [x, regs]
  have hregs1 : x.regs (triArg 1) = 0 := by
    have h10 : triArg (r := r) 1 ≠ triArg 0 := fun h => absurd (congrArg Fin.val h) (by simp)
    simp [x, regs, h10]
  have hregs2 : x.regs (triArg 2) = m * m := by
    have h20 : triArg (r := r) 2 ≠ triArg 0 := fun h => absurd (congrArg Fin.val h) (by simp)
    have h21 : triArg (r := r) 2 ≠ triArg 1 := fun h => absurd (congrArg Fin.val h) (by simp)
    simp [x, regs, h20, h21]
  obtain ⟨y, hy, _, _, _⟩ := tri.exec w m 0 (m * m) x (⊥ : SimpleGraph (Fin m))
    hm (by omega) le_rfl hregs0 hregs1 hregs2 (fun _ _ => by simp [x])
  exact wordRAM_execWithin_budget_pos hy

/-- Under `IsMMMonotone tri.time`, any `TriCallee` automatically satisfies `n^2 ≤ tri.time n` for
all `n ≥ 1`. -/
theorem TriCallee.sq_le_time {r : ℕ} (tri : TriCallee r)
    (hTri : IsMMMonotone tri.time) {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 ≤ tri.time n :=
  hTri.sq_le (tri.one_le_time le_rfl) hn

/-! ### Concrete Verified Witness 1: Naive `O(s^3)` Word-RAM `SquareIntMMCallee` -/

namespace NaiveSquareMM

private abbrev rS : Fin 15 := mmArg (r := 10) 0
private abbrev rA : Fin 15 := mmArg (r := 10) 1
private abbrev rB : Fin 15 := mmArg (r := 10) 2
private abbrev rC : Fin 15 := mmArg (r := 10) 3
private abbrev rFree : Fin 15 := mmArg (r := 10) 4
private abbrev rOne : Fin 15 := 5
private abbrev rI : Fin 15 := 6
private abbrev rK : Fin 15 := 7
private abbrev rJ : Fin 15 := 8
private abbrev rAcc : Fin 15 := 9
private abbrev rRowA : Fin 15 := 10
private abbrev rRowC : Fin 15 := 11
private abbrev rAddr : Fin 15 := 12
private abbrev rVA : Fin 15 := 13
private abbrev rVB : Fin 15 := 14

private def innerBody : Code .standard 15 := ram[
  rAddr ← rRowA + rJ;
  rVA ← *rAddr;
  rAddr ← rJ * rS;
  rAddr ← rAddr + rK;
  rAddr ← rB + rAddr;
  rVB ← *rAddr;
  rVA ← rVA * rVB;
  rAcc ← rAcc + rVA;
  rJ ← rJ + rOne ]

private def initIn : Code .standard 15 := ram[
  rAcc ← #0;
  rJ ← #0 ]

private def finMid : Code .standard 15 := ram[
  rAddr ← rRowC + rK;
  *rAddr ← rAcc;
  rK ← rK + rOne ]

private def midBody : Code .standard 15 := ram[
  ⟪initIn⟫;
  while rJ < rS do [ ⟪innerBody⟫ ];
  ⟪finMid⟫ ]

private def outerBody : Code .standard 15 := ram[
  rK ← #0;
  while rK < rS do [ ⟪midBody⟫ ];
  rRowA ← rRowA + rS;
  rRowC ← rRowC + rS;
  rI ← rI + rOne ]

private def setup : Code .standard 15 := ram[
  rOne ← #1;
  rI ← #0;
  rRowA ← rA;
  rRowC ← rC ]

/-- Concrete 15-register Word-RAM program multiplying two `s × s` 0-1 matrices by the textbook
triple loop. -/
def code : Code .standard 15 := ram[
  ⟪setup⟫;
  while rI < rS do [ ⟪outerBody⟫ ] ]

/-- Explicit cubic instruction bound for `NaiveSquareMM.code` satisfying `IsMMMonotone`. -/
@[expose] def timeBound (s : ℕ) : ℕ :=
  35 * s ^ 3

theorem timeBound_isMMMonotone : IsMMMonotone timeBound := by
  rw [isMMMonotone_iff_nat]
  intro a b _ hab
  unfold timeBound
  calc 35 * a ^ 3 * b ^ 2 = 35 * a * (a * b) ^ 2 := by ring
    _ ≤ 35 * b * (a * b) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 35 hab)
    _ = 35 * b ^ 3 * a ^ 2 := by ring

private theorem timeBound_ge (s : ℕ) (hs : 1 ≤ s) :
    4 + (s * (s * (s * 11 + 10) + 6 + 2) + 2) ≤ timeBound s := by
  unfold timeBound
  have hs2 : s ≤ s ^ 2 := by nlinarith
  have hs3 : s ^ 2 ≤ s ^ 3 := by nlinarith
  have hpow : s * (s * (s * 11 + 10) + 8) = 11 * s ^ 3 + 10 * s ^ 2 + 8 * s := by ring
  nlinarith

private theorem code_not_readsWidth : ¬code.ReadsWidth := by
  decide

private theorem code_isRandFree : code.IsRandFree := by
  simp [code, setup, outerBody, midBody, initIn, finMid, innerBody, Code.IsRandFree]

private def partialDot {s : ℕ} (A B : Fin s → Fin s → ℕ) (i k : Fin s) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin s => u.val < j).sum fun u => A i u * B u k

private theorem partialDot_zero {s : ℕ} (A B : Fin s → Fin s → ℕ) (i k : Fin s) :
    partialDot A B i k 0 = 0 := by
  simp [partialDot]

private theorem partialDot_succ {s : ℕ} (A B : Fin s → Fin s → ℕ) (i k : Fin s)
    {j : ℕ} (hj : j < s) :
    partialDot A B i k (j + 1) = partialDot A B i k j + A i ⟨j, hj⟩ * B ⟨j, hj⟩ k := by
  unfold partialDot
  have hset : (Finset.univ.filter fun u : Fin s => u.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun u : Fin s => u.val < j) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), Nat.add_comm]

private theorem partialDot_full {s : ℕ} (A B : Fin s → Fin s → ℕ) (i k : Fin s) :
    partialDot A B i k s = ∑ u : Fin s, A i u * B u k := by
  unfold partialDot
  congr 1
  ext u
  simp

private theorem partialDot_le {s : ℕ} (A B : Fin s → Fin s → ℕ)
    (hA : ∀ i j, A i j ≤ 1) (hB : ∀ i j, B i j ≤ 1) (i k : Fin s) (j : ℕ) :
    partialDot A B i k j ≤ s := by
  unfold partialDot
  calc (Finset.univ.filter fun u : Fin s => u.val < j).sum (fun u => A i u * B u k)
    _ ≤ (Finset.univ.filter fun u : Fin s => u.val < j).sum (fun _ => 1) :=
        Finset.sum_le_sum fun u _ => Nat.mul_le_mul (hA i u) (hB u k)
    _ = (Finset.univ.filter fun u : Fin s => u.val < j).card := by simp
    _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
    _ = s := Fintype.card_fin s

private theorem exec_midBody {w s baseA baseB baseC free : ℕ}
    (x m : Data 15) (A B : Fin s → Fin s → ℕ)
    (iVal kVal : ℕ) (hi_lt : iVal < s) (hk_lt : kVal < s)
    (hAB : baseA + s * s ≤ baseB) (hBC : baseB + s * s ≤ baseC) (hCF : baseC + s * s ≤ free)
    (hfit_bound : Fits w (free + s + 2)) (hfit_ss : Fits w (s * s)) (hfit_1 : Fits w 1)
    (hA : ∀ i j, A i j ≤ 1) (hB : ∀ i j, B i j ≤ 1)
    (hmA : ∀ i j, x.mem (baseA + i.val * s + j.val) = A i j)
    (hmB : ∀ i j, x.mem (baseB + i.val * s + j.val) = B i j)
    (hmS : m.regs rS = s) (hmA' : m.regs rA = baseA) (hmB' : m.regs rB = baseB)
    (hmC : m.regs rC = baseC) (hm1 : m.regs rOne = 1) (hmI : m.regs rI = iVal)
    (hmK : m.regs rK = kVal) (hmRA : m.regs rRowA = baseA + iVal * s)
    (hmRC : m.regs rRowC = baseC + iVal * s)
    (hmMem : ∀ a < baseC, m.mem a = x.mem a)
    (hmPrev : ∀ (i' k' : Fin s), i'.val < iVal →
      m.mem (baseC + i'.val * s + k'.val) = ∑ j : Fin s, A i' j * B j k')
    (hmCur : ∀ (k' : Fin s), k'.val < kVal →
      m.mem (baseC + iVal * s + k'.val) = ∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j k') :
    ∃ m', ExecWithin w midBody m m' (s * 11 + 8) ∧
      m'.regs rS = s ∧ m'.regs rA = baseA ∧ m'.regs rB = baseB ∧ m'.regs rC = baseC ∧
      m'.regs rOne = 1 ∧ m'.regs rI = iVal ∧
      m'.regs rRowA = baseA + iVal * s ∧ m'.regs rRowC = baseC + iVal * s ∧
      (∀ a < baseC, m'.mem a = x.mem a) ∧
      (∀ (i' k' : Fin s), i'.val < iVal →
        m'.mem (baseC + i'.val * s + k'.val) = ∑ j : Fin s, A i' j * B j k') ∧
      (∀ (k' : Fin s), k'.val < kVal + 1 →
        m'.mem (baseC + iVal * s + k'.val) = ∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j k') ∧
      m'.regs rK = kVal + 1 := by
  let iFin : Fin s := ⟨iVal, hi_lt⟩
  let kFin : Fin s := ⟨kVal, hk_lt⟩
  have hi1s : iVal * s + s ≤ s * s := by
    have h1 : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
    rw [Nat.add_mul, Nat.one_mul] at h1
    exact h1
  let InInv (j : ℕ) (p : Data 15) : Prop :=
    p.regs rS = s ∧ p.regs rA = baseA ∧ p.regs rB = baseB ∧ p.regs rC = baseC ∧
    p.regs rOne = 1 ∧ p.regs rI = iVal ∧ p.regs rK = kVal ∧
    p.regs rRowA = baseA + iVal * s ∧ p.regs rRowC = baseC + iVal * s ∧
    p.regs rAcc = partialDot A B iFin kFin j ∧
    p.mem = m.mem
  have hin_step : ∀ p, InInv (p.regs rJ) p → p.regs rJ < s →
      ∃ p', ExecWithin w innerBody p p' 9 ∧
        InInv (p.regs rJ + 1) p' ∧ p'.regs rJ = p.regs rJ + 1 := by
    intro p ⟨hpS, hpA, hpB, hpC, hp1, hpI, hpK, hpRA, hpRC, hpAcc, hpMem⟩ hj_lt
    set jVal := p.regs rJ
    have hpJ : p.regs rJ = jVal := rfl
    let jFin : Fin s := ⟨jVal, hj_lt⟩
    have hj1s : jVal * s + s ≤ s * s := by
      have h1 : (jVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hj_lt
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    have hreadA : p.mem (baseA + iVal * s + jVal) = A iFin jFin := by
      rw [hpMem, hmMem _ (by omega)]
      exact hmA iFin jFin
    have hreadB : p.mem (baseB + (jVal * s + kVal)) = B jFin kFin := by
      rw [hpMem, hmMem _ (by omega), ← Nat.add_assoc]
      exact hmB jFin kFin
    have hfA : Fits w (baseA + iVal * s + jVal) := hfit_bound.of_le (by omega)
    have hfJS : Fits w (jVal * s) := hfit_ss.of_le (Nat.mul_le_mul_right s hj_lt.le)
    have hfJSK : Fits w (jVal * s + kVal) := hfit_bound.of_le (by omega)
    have hfB : Fits w (baseB + (jVal * s + kVal)) := hfit_bound.of_le (by omega)
    have hAB_le : A iFin jFin * B jFin kFin ≤ 1 := Nat.mul_le_mul (hA _ _) (hB _ _)
    have hfProd : Fits w (A iFin jFin * B jFin kFin) := hfit_1.of_le hAB_le
    have hdot_le : partialDot A B iFin kFin (jVal + 1) ≤ s :=
      partialDot_le A B hA hB iFin kFin (jVal + 1)
    have hfAcc : Fits w (partialDot A B iFin kFin jVal + A iFin jFin * B jFin kFin) := by
      rw [← partialDot_succ A B iFin kFin hj_lt]
      exact hfit_bound.of_le (by omega)
    have hfJ1 : Fits w (jVal + 1) := hfit_bound.of_le (by omega)
    refine WP.exists_execWithin ?_
    unfold innerBody
    wram_exec [hpS, hpB, hp1, hpRA, hpK, hpJ, hpAcc, hreadA, hreadB,
      hfA, hfJS, hfJSK, hfB, hfProd, hfAcc, hfJ1]
    refine ⟨⟨by wram_simp [hpS], by wram_simp [hpA], by wram_simp [hpB], by wram_simp [hpC],
      by wram_simp [hp1], by wram_simp [hpI], by wram_simp [hpK],
      by wram_simp [hpRA], by wram_simp [hpRC], ?_, hpMem⟩, by wram_simp⟩
    wram_simp [partialDot_succ A B iFin kFin hj_lt]
    rfl
  have hinit_in : ∃ p0, ExecWithin w initIn m p0 2 ∧ InInv 0 p0 ∧ p0.regs rJ = 0 := by
    refine WP.exists_execWithin ?_
    unfold initIn
    wram_exec [hmS, hmA', hmB', hmC, hm1, hmI, hmRA, hmRC]
    exact ⟨⟨by wram_simp [hmS], by wram_simp [hmA'], by wram_simp [hmB'], by wram_simp [hmC],
      by wram_simp [hm1], by wram_simp [hmI], by wram_simp [hmK],
      by wram_simp [hmRA], by wram_simp [hmRC],
      by wram_simp [partialDot_zero], rfl⟩, by wram_simp⟩
  obtain ⟨p0, ep0, hp0, hp0J⟩ := hinit_in
  obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count InInv (fun _ h => h.1) hin_step
    (by omega) (hp0J ▸ hp0)
  obtain ⟨h1S, h1A, h1B, h1C, h11, h1I, h1K, h1RA, h1RC, h1Acc, h1Mem⟩ := hp1
  have hfAddrC : Fits w (baseC + iVal * s + kVal) := hfit_bound.of_le (by omega)
  have hfK1 : Fits w (kVal + 1) := hfit_bound.of_le (by omega)
  have hfin_mid : ∃ m', ExecWithin w finMid p1 m' 3 ∧
      m'.regs rS = s ∧ m'.regs rA = baseA ∧ m'.regs rB = baseB ∧ m'.regs rC = baseC ∧
      m'.regs rOne = 1 ∧ m'.regs rI = iVal ∧
      m'.regs rRowA = baseA + iVal * s ∧ m'.regs rRowC = baseC + iVal * s ∧
      (∀ a < baseC, m'.mem a = x.mem a) ∧
      (∀ (i' k' : Fin s), i'.val < iVal →
        m'.mem (baseC + i'.val * s + k'.val) = ∑ j : Fin s, A i' j * B j k') ∧
      (∀ (k' : Fin s), k'.val < kVal + 1 →
        m'.mem (baseC + iVal * s + k'.val) = ∑ j : Fin s, A iFin j * B j k') ∧
      m'.regs rK = kVal + 1 := by
    refine WP.exists_execWithin ?_
    unfold finMid
    wram_exec [h1RC, h1K, h1Acc, h11, hfAddrC, hfK1]
    refine ⟨by wram_simp [h1S], by wram_simp [h1A], by wram_simp [h1B], by wram_simp [h1C],
      by wram_simp [h11], by wram_simp [h1I], by wram_simp [h1RA], by wram_simp [h1RC],
      ?_, ?_, ?_, by wram_simp⟩
    · intro a ha
      wram_simp [Data.write_mem, Function.update_of_ne (by omega : a ≠ baseC + iVal * s + kVal),
        h1Mem]
      exact hmMem a ha
    · intro i' k' hi'
      have hne : baseC + i'.val * s + k'.val ≠ baseC + iVal * s + kVal := by
        have hle1 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
        rw [Nat.add_mul, Nat.one_mul] at hle1
        omega
      wram_simp [Data.write_mem, Function.update_of_ne hne, h1Mem]
      exact hmPrev i' k' hi'
    · intro k' hk'
      by_cases hkeq : k'.val = kVal
      · have hkfin : k' = kFin := Fin.ext hkeq
        subst hkfin
        wram_simp [Data.write_mem, kFin, Function.update_self, partialDot_full]
      · wram_simp [Data.write_mem,
          Function.update_of_ne (by omega : baseC + iVal * s + k'.val ≠ baseC + iVal * s + kVal),
          h1Mem]
        exact hmCur k' (by omega)
  obtain ⟨m', em', hm'⟩ := hfin_mid
  unfold midBody
  exact ⟨m', (ep0.seq (ep1.seq em')).mono (by rw [hp0J]; simp only [Nat.sub_zero]; omega), hm'⟩

private theorem exec_naive {w s baseA baseB baseC free : ℕ} (x : Data 15)
    (A B : Fin s → Fin s → ℕ)
    (hs : 0 < s)
    (hAB : baseA + s * s ≤ baseB) (hBC : baseB + s * s ≤ baseC) (hCF : baseC + s * s ≤ free)
    (hw : 2 * Nat.clog 2 (free + s + 2) ≤ w)
    (hrS : x.regs rS = s) (hrA : x.regs rA = baseA) (hrB : x.regs rB = baseB)
    (hrC : x.regs rC = baseC)
    (hA : ∀ i j, A i j ≤ 1) (hB : ∀ i j, B i j ≤ 1)
    (hmA : ∀ i j, x.mem (baseA + i.val * s + j.val) = A i j)
    (hmB : ∀ i j, x.mem (baseB + i.val * s + j.val) = B i j) :
    ∃ y : Data 15,
      ExecWithin w code x y (timeBound s) ∧
      (∀ i k : Fin s, y.mem (baseC + i.val * s + k.val) = ∑ j : Fin s, A i j * B j k) ∧
      ∀ a < baseA, y.mem a = x.mem a := by
  have hfit_bound : Fits w (free + s + 2) :=
    fits_of_two_mul_clog_le hw (by nlinarith)
  have hfit_ss : Fits w (s * s) := hfit_bound.of_le (by omega)
  have hfit_1 : Fits w 1 := hfit_bound.of_le (by omega)
  let OuterInv (i : ℕ) (u : Data 15) : Prop :=
    u.regs rS = s ∧ u.regs rA = baseA ∧ u.regs rB = baseB ∧ u.regs rC = baseC ∧
    u.regs rOne = 1 ∧ u.regs rRowA = baseA + i * s ∧ u.regs rRowC = baseC + i * s ∧
    (∀ a < baseC, u.mem a = x.mem a) ∧
    (∀ (i' : Fin s) (k' : Fin s), i'.val < i →
      u.mem (baseC + i'.val * s + k'.val) = ∑ j : Fin s, A i' j * B j k')
  have houter_step : ∀ u, OuterInv (u.regs rI) u → u.regs rI < s →
      ∃ v, ExecWithin w outerBody u v (s * (s * 11 + 10) + 6) ∧
        OuterInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨huS, huA, huB, huC, hu1, huRA, huRC, huMem, huDone⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    have hi1s : iVal * s + s ≤ s * s := by
      have h1 : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    have hfRA' : Fits w (baseA + iVal * s + s) := hfit_bound.of_le (by omega)
    have hfRC' : Fits w (baseC + iVal * s + s) := hfit_bound.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_bound.of_le (by omega)
    let iFin : Fin s := ⟨iVal, hi_lt⟩
    let MidInv (k : ℕ) (m : Data 15) : Prop :=
      m.regs rS = s ∧ m.regs rA = baseA ∧ m.regs rB = baseB ∧ m.regs rC = baseC ∧
      m.regs rOne = 1 ∧ m.regs rI = iVal ∧
      m.regs rRowA = baseA + iVal * s ∧ m.regs rRowC = baseC + iVal * s ∧
      (∀ a < baseC, m.mem a = x.mem a) ∧
      (∀ (i' : Fin s) (k' : Fin s), i'.val < iVal →
        m.mem (baseC + i'.val * s + k'.val) = ∑ j : Fin s, A i' j * B j k') ∧
      (∀ (k' : Fin s), k'.val < k →
        m.mem (baseC + iVal * s + k'.val) = ∑ j : Fin s, A iFin j * B j k')
    have hmid_step : ∀ m, MidInv (m.regs rK) m → m.regs rK < s →
        ∃ m', ExecWithin w midBody m m' (s * 11 + 8) ∧
          MidInv (m.regs rK + 1) m' ∧ m'.regs rK = m.regs rK + 1 := by
      intro m ⟨hmS, hmA', hmB', hmC, hm1, hmI, hmRA, hmRC, hmMem, hmPrev, hmCur⟩ hk_lt
      obtain ⟨m', em', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
        exec_midBody x m A B iVal (m.regs rK) hi_lt hk_lt hAB hBC hCF hfit_bound hfit_ss hfit_1
          hA hB hmA hmB hmS hmA' hmB' hmC hm1 hmI rfl hmRA hmRC hmMem hmPrev hmCur
      exact ⟨m', em', ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, h12⟩
    have hinit_mid : ∃ m0, ExecWithin w (ram[ rK ← #0 ] : Code .standard 15) u m0 1 ∧
        MidInv 0 m0 ∧ m0.regs rK = 0 := by
      refine WP.exists_execWithin ?_
      wram_exec [huS, huA, huB, huC, hu1, huRA, huRC]
      exact ⟨⟨by wram_simp [huS], by wram_simp [huA], by wram_simp [huB], by wram_simp [huC],
        by wram_simp [hu1], by wram_simp [huI], by wram_simp [huRA], by wram_simp [huRC],
        huMem, huDone, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩, by wram_simp⟩
    obtain ⟨m0, em0, hm0, hm0K⟩ := hinit_mid
    obtain ⟨m1, em1, hm1, _⟩ := ExecWithin.loop_count MidInv (fun _ h => h.1) hmid_step
      (by omega) (hm0K ▸ hm0)
    obtain ⟨h1S, h1A, h1B, h1C, h11, h1I, h1RA, h1RC, h1Mem, h1Prev, h1Cur⟩ := hm1
    have hfin_outer : ∃ v, ExecWithin w
        (ram[ rRowA ← rRowA + rS; rRowC ← rRowC + rS; rI ← rI + rOne ] : Code .standard 15) m1 v 3 ∧
        OuterInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [h1RA, h1RC, h1S, h1I, h11, hfRA', hfRC', hfI1]
      refine ⟨⟨by wram_simp [h1S], by wram_simp [h1A], by wram_simp [h1B], by wram_simp [h1C],
        by wram_simp [h11], ?_, ?_, h1Mem, ?_⟩, by wram_simp⟩
      · wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      · wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      · intro i' k' hi'
        by_cases hieq : i'.val = iVal
        · have hifin : i' = iFin := Fin.ext hieq
          subst hifin
          exact h1Cur k' k'.isLt
        · exact h1Prev i' k' (by omega)
    obtain ⟨v, ev, hv, hvI⟩ := hfin_outer
    unfold outerBody
    refine ⟨v, (em0.seq (em1.seq ev)).mono ?_, hv, hvI⟩
    rw [hm0K]
    simp only [Nat.sub_zero]
    have h10 : s * 11 + 8 + 2 = s * 11 + 10 := by omega
    rw [h10]
    omega
  have hsetup : ∃ u0, ExecWithin w setup x u0 4 ∧
      OuterInv 0 u0 ∧ u0.regs rI = 0 := by
    refine WP.exists_execWithin ?_
    unfold setup
    wram_exec [hrS, hrA, hrB, hrC, hfit_1]
    exact ⟨⟨by wram_simp [hrS], by wram_simp [hrA], by wram_simp [hrB], by wram_simp [hrC],
      by wram_simp, by wram_simp [hrA, Nat.zero_mul, Nat.add_zero],
      by wram_simp [hrC, Nat.zero_mul, Nat.add_zero], fun _ _ => rfl,
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩, by wram_simp⟩
  obtain ⟨u0, eu0, hu0, hu0I⟩ := hsetup
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count OuterInv (fun _ h => h.1) houter_step
    (by omega) (hu0I ▸ hu0)
  obtain ⟨_, _, _, _, _, _, _, hyMem, hyDone⟩ := hy
  unfold code
  refine ⟨y, (eu0.seq ey).mono (by rw [hu0I]; simp only [Nat.sub_zero]; exact timeBound_ge s hs),
    fun i k => hyDone i k i.isLt, fun a ha => hyMem a (by omega)⟩

end NaiveSquareMM

/-- Concrete verified `O(s^3)` `SquareIntMMCallee` witness (proves `SquareIntMMCallee` and
`SquareMMCallee` are unconditionally inhabited on real Word-RAM code). -/
def naiveSquareIntMMCallee : SquareIntMMCallee 10 where
  code := NaiveSquareMM.code
  time := NaiveSquareMM.timeBound
  widthCoeff := 2
  coeff_pos := by decide
  not_readsWidth := NaiveSquareMM.code_not_readsWidth
  isRandFree := NaiveSquareMM.code_isRandFree
  exec _ _ _ _ _ _ x A B hs hAB hBC hCF hw hr0 hr1 hr2 hr3 _ hA hB hmA hmB :=
    NaiveSquareMM.exec_naive x A B hs hAB hBC hCF hw hr0 hr1 hr2 hr3 hA hB hmA hmB

theorem SquareIntMMCallee.one_le_time {r : ℕ} (mm : SquareIntMMCallee r) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ mm.time s :=
  mm.toSquareMMCallee.one_le_time hs

theorem SquareIntMMCallee.sq_le_time {r : ℕ} (mm : SquareIntMMCallee r)
    (hMM : IsMMMonotone mm.time) {n : ℕ} (hn : 1 ≤ n) : n ^ 2 ≤ mm.time n :=
  mm.toSquareMMCallee.sq_le_time hMM hn

/-- Concrete verified `O(s^3)` `SquareMMCallee` witness satisfying Assumption 2 (`IsMMMonotone`). -/
def naiveSquareMMCallee : SquareMMCallee 10 :=
  naiveSquareIntMMCallee.toSquareMMCallee

theorem naiveSquareIntMMCallee_isMMMonotone : IsMMMonotone naiveSquareIntMMCallee.time := by
  exact NaiveSquareMM.timeBound_isMMMonotone

theorem naiveSquareIntMMCallee_widthCoeff : naiveSquareIntMMCallee.widthCoeff = 2 := by rfl

theorem naiveSquareMMCallee_isMMMonotone : IsMMMonotone naiveSquareMMCallee.time := by
  exact NaiveSquareMM.timeBound_isMMMonotone

theorem naiveSquareMMCallee_widthCoeff : naiveSquareMMCallee.widthCoeff = 2 := by rfl

/-! ### Concrete Verified Witness 2: Naive `O(m^3)` Word-RAM `TriCallee` -/

namespace NaiveTri

private abbrev rM : Fin 12 := triArg (r := 8) 0
private abbrev rAdj : Fin 12 := triArg (r := 8) 1
private abbrev rFree : Fin 12 := triArg (r := 8) 2
private abbrev rOut : Fin 12 := triArg (r := 8) 3
private abbrev rOne : Fin 12 := 4
private abbrev rZero : Fin 12 := 5
private abbrev rI : Fin 12 := 6
private abbrev rJ : Fin 12 := 7
private abbrev rK : Fin 12 := 8
private abbrev rRowI : Fin 12 := 9
private abbrev rAddr : Fin 12 := 10
private abbrev rVal : Fin 12 := 11

private def kBody : Code .standard 12 := ram[
  rAddr ← rRowI + rK;
  rVal ← *rAddr;
  if rZero < rVal then [
    rAddr ← rJ * rM;
    rAddr ← rAddr + rK;
    rAddr ← rAdj + rAddr;
    rVal ← *rAddr;
    if rZero < rVal then [
      rOut ← rOne
    ] else [
      rAddr ← rAddr
    ]
  ] else [
    rAddr ← rAddr
  ];
  rK ← rK + rOne ]

private def stepIJ : Code .standard 12 := ram[
  rAddr ← rRowI + rJ;
  rVal ← *rAddr ]

private def jBody : Code .standard 12 := ram[
  ⟪stepIJ⟫;
  if rZero < rVal then [
    rK ← #0;
    while rK < rM do [ ⟪kBody⟫ ]
  ] else [
    rAddr ← rAddr
  ];
  rJ ← rJ + rOne ]

private def iBody : Code .standard 12 := ram[
  rJ ← #0;
  while rJ < rM do [ ⟪jBody⟫ ];
  rRowI ← rRowI + rM;
  rI ← rI + rOne ]

private def setup : Code .standard 12 := ram[
  rZero ← #0;
  rOne ← #1;
  rOut ← #0;
  rI ← #0;
  rRowI ← rAdj ]

/-- Concrete 12-register Word-RAM program detecting an unweighted triangle by the textbook
triple loop. -/
def code : Code .standard 12 := ram[
  ⟪setup⟫;
  while rI < rM do [ ⟪iBody⟫ ] ]

/-- Explicit cubic instruction bound for `NaiveTri.code` satisfying `IsMMMonotone`. -/
@[expose] def timeBound (m : ℕ) : ℕ :=
  40 * m ^ 3

theorem timeBound_isMMMonotone : IsMMMonotone timeBound := by
  rw [isMMMonotone_iff_nat]
  intro a b _ hab
  unfold timeBound
  calc 40 * a ^ 3 * b ^ 2 = 40 * a * (a * b) ^ 2 := by ring
    _ ≤ 40 * b * (a * b) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hab)
    _ = 40 * b ^ 3 * a ^ 2 := by ring

private theorem timeBound_ge (m : ℕ) (hm : 1 ≤ m) :
    5 + (m * (m * (m * 15 + 10) + 5 + 2) + 2) ≤ timeBound m := by
  unfold timeBound
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hm3 : m ^ 2 ≤ m ^ 3 := by nlinarith
  have hpow : m * (m * (m * 15 + 10) + 7) = 15 * m ^ 3 + 10 * m ^ 2 + 7 * m := by ring
  nlinarith

private theorem code_not_readsWidth : ¬code.ReadsWidth := by
  decide

private theorem code_isRandFree : code.IsRandFree := by
  simp [code, setup, iBody, jBody, stepIJ, kBody, Code.IsRandFree]

private theorem exec_naive {w m baseAdj free : ℕ} (x : Data 12) (G : SimpleGraph (Fin m))
    (hm : 0 < m)
    (hfree : baseAdj + m * m ≤ free)
    (hw : 2 * Nat.clog 2 (free + m + 2) ≤ w)
    (hrM : x.regs rM = m) (hrAdj : x.regs rAdj = baseAdj)
    (hAdj : ∀ u v : Fin m, x.mem (baseAdj + u.val * m + v.val) =
      let _ := Classical.decRel G.Adj; if G.Adj u v then 1 else 0) :
    ∃ y : Data 12,
      ExecWithin w code x y (timeBound m) ∧
      y.regs rOut ≤ 1 ∧
      (y.regs rOut = 1 ↔ HasTriangle G) ∧
      ∀ a < baseAdj, y.mem a = x.mem a := by
  classical
  have hfit_bound : Fits w (free + m + 2) := fits_of_two_mul_clog_le hw (by nlinarith)
  have hfit_mm : Fits w (m * m) := hfit_bound.of_le (by omega)
  have hfit_1 : Fits w 1 := hfit_bound.of_le (by omega)
  let hasTriBefore (iLim : ℕ) : Prop :=
    ∃ (u v z : Fin m), u.val < iLim ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  let hasTriAt (u : Fin m) (jLim : ℕ) : Prop :=
    ∃ (v z : Fin m), v.val < jLim ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  let hasTriPair (u v : Fin m) (kLim : ℕ) : Prop :=
    ∃ (z : Fin m), z.val < kLim ∧ G.Adj u v ∧ G.Adj v z ∧ G.Adj u z
  let IInv (i : ℕ) (u : Data 12) : Prop :=
    u.regs rM = m ∧ u.regs rAdj = baseAdj ∧ u.regs rZero = 0 ∧ u.regs rOne = 1 ∧
    u.regs rRowI = baseAdj + i * m ∧ u.mem = x.mem ∧
    u.regs rOut ≤ 1 ∧ (u.regs rOut = 1 ↔ hasTriBefore i)
  have hi_step : ∀ u, IInv (u.regs rI) u → u.regs rI < m →
      ∃ v, ExecWithin w iBody u v (m * (m * 15 + 10) + 5) ∧
        IInv (u.regs rI + 1) v ∧ v.regs rI = u.regs rI + 1 := by
    intro u ⟨huM, huAdj, hu0, hu1, huRI, huMem, huOutLe, huOutIff⟩ hi_lt
    set iVal := u.regs rI
    have huI : u.regs rI = iVal := rfl
    let iFin : Fin m := ⟨iVal, hi_lt⟩
    let JInv (j : ℕ) (s : Data 12) : Prop :=
      s.regs rM = m ∧ s.regs rAdj = baseAdj ∧ s.regs rZero = 0 ∧ s.regs rOne = 1 ∧
      s.regs rI = iVal ∧ s.regs rRowI = baseAdj + iVal * m ∧ s.mem = x.mem ∧
      s.regs rOut ≤ 1 ∧ (s.regs rOut = 1 ↔ hasTriBefore iVal ∨ hasTriAt iFin j)
    have hj_step : ∀ s, JInv (s.regs rJ) s → s.regs rJ < m →
        ∃ s', ExecWithin w jBody s s' (m * 15 + 8) ∧
          JInv (s.regs rJ + 1) s' ∧ s'.regs rJ = s.regs rJ + 1 := by
      intro s ⟨hsM, hsAdj, hs0, hs1, hsI, hsRI, hsMem, hsOutLe, hsOutIff⟩ hj_lt
      set jVal := s.regs rJ
      have hsJ : s.regs rJ = jVal := rfl
      let jFin : Fin m := ⟨jVal, hj_lt⟩
      have hlt_IJ : baseAdj + iVal * m + jVal < free := by
        have h1 : (iVal + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi_lt
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hfIJ : Fits w (baseAdj + iVal * m + jVal) := hfit_bound.of_le (by omega)
      have hfJ1 : Fits w (jVal + 1) := hfit_bound.of_le (by omega)
      have hreadIJ : s.mem (baseAdj + iVal * m + jVal) = if G.Adj iFin jFin then 1 else 0 := by
        rw [hsMem]; exact hAdj iFin jFin
      by_cases hadjIJ : G.Adj iFin jFin
      · have hreadIJ1 : s.mem (baseAdj + iVal * m + jVal) = 1 := by
          simp only [hreadIJ, hadjIJ, ↓reduceIte]
        let KInv (k : ℕ) (p : Data 12) : Prop :=
          p.regs rM = m ∧ p.regs rAdj = baseAdj ∧ p.regs rZero = 0 ∧ p.regs rOne = 1 ∧
          p.regs rI = iVal ∧ p.regs rJ = jVal ∧ p.regs rRowI = baseAdj + iVal * m ∧
          p.mem = x.mem ∧ p.regs rOut ≤ 1 ∧
          (p.regs rOut = 1 ↔ hasTriBefore iVal ∨ hasTriAt iFin jVal ∨ hasTriPair iFin jFin k)
        have hk_step : ∀ p, KInv (p.regs rK) p → p.regs rK < m →
            ∃ p', ExecWithin w kBody p p' 13 ∧
              KInv (p.regs rK + 1) p' ∧ p'.regs rK = p.regs rK + 1 := by
          intro p ⟨hpM, hpAdj, hp0, hp1, hpI, hpJ, hpRI, hpMem, hpOutLe, hpOutIff⟩ hk_lt
          set kVal := p.regs rK
          have hpK : p.regs rK = kVal := rfl
          let kFin : Fin m := ⟨kVal, hk_lt⟩
          have hlt_IK : baseAdj + iVal * m + kVal < free := by
            have h1 : (iVal + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi_lt
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          have hlt_JK : baseAdj + (jVal * m + kVal) < free := by
            have h1 : (jVal + 1) * m ≤ m * m := Nat.mul_le_mul_right m hj_lt
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          have hfIK : Fits w (baseAdj + iVal * m + kVal) := hfit_bound.of_le (by omega)
          have hfJM : Fits w (jVal * m) := hfit_mm.of_le (Nat.mul_le_mul_right m hj_lt.le)
          have hfJMK : Fits w (jVal * m + kVal) := hfit_bound.of_le (by omega)
          have hfJK : Fits w (baseAdj + (jVal * m + kVal)) := hfit_bound.of_le (by omega)
          have hfK1 : Fits w (kVal + 1) := hfit_bound.of_le (by omega)
          have hreadIK : p.mem (baseAdj + iVal * m + kVal) = if G.Adj iFin kFin then 1 else 0 := by
            rw [hpMem]; exact hAdj iFin kFin
          have hreadJK : p.mem (baseAdj + (jVal * m + kVal)) =
              if G.Adj jFin kFin then 1 else 0 := by
            rw [hpMem, ← Nat.add_assoc]; exact hAdj jFin kFin
          refine WP.exists_execWithin ?_
          unfold kBody
          by_cases hadjIK : G.Adj iFin kFin
          · have hIK1 : p.mem (baseAdj + iVal * m + kVal) = 1 := by
              simp only [hreadIK, hadjIK, ↓reduceIte]
            by_cases hadjJK : G.Adj jFin kFin
            · have hJK1 : p.mem (baseAdj + (jVal * m + kVal)) = 1 := by
                simp only [hreadJK, hadjJK, ↓reduceIte]
              wram_exec [hpM, hpAdj, hp0, hp1, hpI, hpJ, hpK, hpRI, hIK1, hJK1,
                hfIK, hfJM, hfJMK, hfJK, hfK1]
              refine ⟨⟨by wram_simp [hpM], by wram_simp [hpAdj], by wram_simp [hp0],
                by wram_simp [hp1], by wram_simp [hpI], by wram_simp [hpJ], by wram_simp [hpRI],
                hpMem, by wram_simp, ?_⟩, by wram_simp⟩
              wram_simp
              exact iff_of_true trivial
                (Or.inr (Or.inr ⟨kFin, by simp [kFin], hadjIJ, hadjJK, hadjIK⟩))
            · have hJK0 : p.mem (baseAdj + (jVal * m + kVal)) = 0 := by
                simp only [hreadJK, hadjJK, ↓reduceIte]
              wram_exec [hpM, hpAdj, hp0, hp1, hpI, hpJ, hpK, hpRI, hIK1, hJK0,
                hfIK, hfJM, hfJMK, hfJK, hfK1]
              refine ⟨⟨by wram_simp [hpM], by wram_simp [hpAdj], by wram_simp [hp0],
                by wram_simp [hp1], by wram_simp [hpI], by wram_simp [hpJ], by wram_simp [hpRI],
                hpMem, by wram_simp [hpOutLe], ?_⟩, by wram_simp⟩
              wram_simp [hpOutIff]
              constructor
              · rintro (h | h | ⟨z, hz, h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨z, by omega, h1, h2, h3⟩)
              · rintro (h | h | ⟨z, hz, h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · by_cases hzeq : z.val = kVal
                  · have hzfin : z = kFin := Fin.ext hzeq
                    subst hzfin
                    exact absurd h2 hadjJK
                  · exact Or.inr (Or.inr ⟨z, by omega, h1, h2, h3⟩)
          · have hIK0 : p.mem (baseAdj + iVal * m + kVal) = 0 := by
              simp only [hreadIK, hadjIK, ↓reduceIte]
            wram_exec [hpM, hpAdj, hp0, hp1, hpI, hpJ, hpK, hpRI, hIK0, hfIK, hfK1]
            refine ⟨⟨by wram_simp [hpM], by wram_simp [hpAdj], by wram_simp [hp0],
              by wram_simp [hp1], by wram_simp [hpI], by wram_simp [hpJ], by wram_simp [hpRI],
              hpMem, by wram_simp [hpOutLe], ?_⟩, by wram_simp⟩
            wram_simp [hpOutIff]
            constructor
            · rintro (h | h | ⟨z, hz, h1, h2, h3⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨z, by omega, h1, h2, h3⟩)
            · rintro (h | h | ⟨z, hz, h1, h2, h3⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · by_cases hzeq : z.val = kVal
                · have hzfin : z = kFin := Fin.ext hzeq
                  subst hzfin
                  exact absurd h3 hadjIK
                · exact Or.inr (Or.inr ⟨z, by omega, h1, h2, h3⟩)
        have hstep_pos : ∃ s1, ExecWithin w stepIJ s s1 2 ∧
            s1.regs rVal = 1 ∧ s1.regs rZero = 0 ∧ s1.regs rM = m ∧ s1.regs rAdj = baseAdj ∧
            s1.regs rOne = 1 ∧ s1.regs rI = iVal ∧ s1.regs rJ = jVal ∧
            s1.regs rRowI = baseAdj + iVal * m ∧ s1.mem = x.mem ∧
            s1.regs rOut = s.regs rOut := by
          refine WP.exists_execWithin ?_
          unfold stepIJ
          wram_exec [hsRI, hsJ, hreadIJ1, hfIJ]
          exact ⟨by wram_simp, by wram_simp [hs0], by wram_simp [hsM], by wram_simp [hsAdj],
            by wram_simp [hs1], by wram_simp [hsI], by wram_simp [hsJ],
            by wram_simp [hsRI], hsMem, by wram_simp⟩
        obtain ⟨s1, es1, h1V, h10, h1M, h1Adj, h11, h1I, h1J, h1RI, h1Mem, h1Out⟩ := hstep_pos
        have hk0 : ∃ p0, ExecWithin w (ram[ rK ← #0 ] : Code .standard 12) s1 p0 1 ∧
            KInv 0 p0 ∧ p0.regs rK = 0 := by
          refine WP.exists_execWithin ?_
          wram_exec [h1M, h1Adj, h10, h11, h1I, h1J, h1RI]
          refine ⟨⟨by wram_simp [h1M], by wram_simp [h1Adj], by wram_simp [h10],
            by wram_simp [h11], by wram_simp [h1I], by wram_simp [h1J], by wram_simp [h1RI],
            h1Mem, by wram_simp [h1Out, hsOutLe], ?_⟩, by wram_simp⟩
          wram_simp [h1Out, hsOutIff, hasTriPair]
          simp
        obtain ⟨p0, ep0, hp0, hp0K⟩ := hk0
        obtain ⟨p1, ep1, hp1, _⟩ := ExecWithin.loop_count KInv (fun _ h => h.1) hk_step
          (by omega) (hp0K ▸ hp0)
        obtain ⟨qM, qAdj, q0, q1, qI, qJ, qRI, qMem, qOutLe, qOutIff⟩ := hp1
        have hcond : (Cond.lt rZero rVal).Holds s1 := by simp [Cond.holds_lt, h10, h1V]
        have hbr : ExecWithin w
            (ram[ if rZero < rVal then [ rK ← #0; while rK < rM do [ ⟪kBody⟫ ] ]
                  else [ rAddr ← rAddr ] ] : Code .standard 12)
            s1 p1 (m * 15 + 4) :=
          (ExecWithin.branch_pos hcond (ep0.seq ep1)).mono
            (by rw [hp0K]; simp only [Nat.sub_zero]; omega)
        have hinc : ∃ s', ExecWithin w (ram[ rJ ← rJ + rOne ] : Code .standard 12) p1 s' 1 ∧
            JInv (jVal + 1) s' ∧ s'.regs rJ = jVal + 1 := by
          refine WP.exists_execWithin ?_
          wram_exec [qJ, q1, hfJ1]
          refine ⟨⟨by wram_simp [qM], by wram_simp [qAdj], by wram_simp [q0], by wram_simp [q1],
            by wram_simp [qI], by wram_simp [qRI], qMem, by wram_simp [qOutLe], ?_⟩, by wram_simp⟩
          wram_simp [qOutIff]
          constructor
          · rintro (h | ⟨v, z, hv, h1, h2, h3⟩ | ⟨z, _, h1, h2, h3⟩)
            · exact Or.inl h
            · exact Or.inr ⟨v, z, by omega, h1, h2, h3⟩
            · exact Or.inr ⟨jFin, z, by simp [jFin], h1, h2, h3⟩
          · rintro (h | ⟨v, z, hv, h1, h2, h3⟩)
            · exact Or.inl h
            · by_cases hveq : v.val = jVal
              · have hvfin : v = jFin := Fin.ext hveq
                subst hvfin
                exact Or.inr (Or.inr ⟨z, z.isLt, h1, h2, h3⟩)
              · exact Or.inr (Or.inl ⟨v, z, by omega, h1, h2, h3⟩)
        obtain ⟨s', es', hs', hs'J⟩ := hinc
        unfold jBody
        refine ⟨s', (es1.seq (hbr.seq es')).mono (by omega), hs', hs'J⟩
      · have hreadIJ0 : s.mem (baseAdj + iVal * m + jVal) = 0 := by
          simp only [hreadIJ, hadjIJ, ↓reduceIte]
        refine WP.exists_execWithin ?_
        unfold jBody stepIJ
        wram_exec [hsRI, hsJ, hs0, hs1, hreadIJ0, hfIJ, hfJ1]
        refine ⟨⟨by wram_simp [hsM], by wram_simp [hsAdj], by wram_simp [hs0],
          by wram_simp [hs1], by wram_simp [hsI], by wram_simp [hsRI], hsMem,
          by wram_simp [hsOutLe], ?_⟩, by wram_simp⟩
        wram_simp [hsOutIff]
        constructor
        · rintro (h | ⟨v, z, hv, h1, h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨v, z, by omega, h1, h2, h3⟩
        · rintro (h | ⟨v, z, hv, h1, h2, h3⟩)
          · exact Or.inl h
          · by_cases hveq : v.val = jVal
            · have hvfin : v = jFin := Fin.ext hveq
              subst hvfin
              exact absurd h1 hadjIJ
            · exact Or.inr ⟨v, z, by omega, h1, h2, h3⟩
    have hj0 : ∃ s0, ExecWithin w (ram[ rJ ← #0 ] : Code .standard 12) u s0 1 ∧
        JInv 0 s0 ∧ s0.regs rJ = 0 := by
      refine WP.exists_execWithin ?_
      wram_exec [huM, huAdj, hu0, hu1, huRI]
      refine ⟨⟨by wram_simp [huM], by wram_simp [huAdj], by wram_simp [hu0], by wram_simp [hu1],
        by wram_simp [huI], by wram_simp [huRI], huMem, by wram_simp [huOutLe], ?_⟩, by wram_simp⟩
      wram_simp [huOutIff, hasTriAt]
      simp
    obtain ⟨s0, es0, hs0, hs0J⟩ := hj0
    obtain ⟨s1, es1, hs1, _⟩ := ExecWithin.loop_count JInv (fun _ h => h.1) hj_step
      (by omega) (hs0J ▸ hs0)
    obtain ⟨h1M, h1Adj, h10, h11, h1I, h1RI, h1Mem, h1OutLe, h1OutIff⟩ := hs1
    have hfRI' : Fits w (baseAdj + iVal * m + m) := by
      have h1 : (iVal + 1) * m ≤ m * m := Nat.mul_le_mul_right m hi_lt
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact hfit_bound.of_le (by omega)
    have hfI1 : Fits w (iVal + 1) := hfit_bound.of_le (by omega)
    have hfin_i : ∃ v, ExecWithin w
        (ram[ rRowI ← rRowI + rM; rI ← rI + rOne ] : Code .standard 12) s1 v 2 ∧
        IInv (iVal + 1) v ∧ v.regs rI = iVal + 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [h1RI, h1M, h1I, h11, hfRI', hfI1]
      refine ⟨⟨by wram_simp [h1M], by wram_simp [h1Adj], by wram_simp [h10], by wram_simp [h11],
        ?_, h1Mem, by wram_simp [h1OutLe], ?_⟩, by wram_simp⟩
      · wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      · wram_simp [h1OutIff]
        constructor
        · rintro (⟨a, b, c, ha, h1, h2, h3⟩ | ⟨b, c, _, h1, h2, h3⟩)
          · exact ⟨a, b, c, by omega, h1, h2, h3⟩
          · exact ⟨iFin, b, c, by simp [iFin], h1, h2, h3⟩
        · rintro ⟨a, b, c, ha, h1, h2, h3⟩
          by_cases haeq : a.val = iVal
          · have hafin : a = iFin := Fin.ext haeq
            subst hafin
            exact Or.inr ⟨b, c, b.isLt, h1, h2, h3⟩
          · exact Or.inl ⟨a, b, c, by omega, h1, h2, h3⟩
    obtain ⟨v, ev, hv, hvI⟩ := hfin_i
    unfold iBody
    refine ⟨v, (es0.seq (es1.seq ev)).mono ?_, hv, hvI⟩
    rw [hs0J]
    simp only [Nat.sub_zero]
    have h10 : m * 15 + 8 + 2 = m * 15 + 10 := by omega
    rw [h10]
    omega
  have hsetup : ∃ u0, ExecWithin w setup x u0 5 ∧
      IInv 0 u0 ∧ u0.regs rI = 0 := by
    refine WP.exists_execWithin ?_
    unfold setup
    wram_exec [hrM, hrAdj, hfit_1]
    exact ⟨⟨by wram_simp [hrM], by wram_simp [hrAdj], by wram_simp, by wram_simp,
      by wram_simp [hrAdj, Nat.zero_mul, Nat.add_zero], rfl, by wram_simp,
      by wram_simp [hasTriBefore]; simp⟩, by wram_simp⟩
  obtain ⟨u0, eu0, hu0, hu0I⟩ := hsetup
  obtain ⟨y, ey, hy, _⟩ := ExecWithin.loop_count IInv (fun _ h => h.1) hi_step
    (by omega) (hu0I ▸ hu0)
  obtain ⟨_, _, _, _, _, hyMem, hyOutLe, hyOutIff⟩ := hy
  have htri_iff : hasTriBefore m ↔ HasTriangle G := by
    constructor
    · rintro ⟨u, v, z, _, h1, h2, h3⟩; exact ⟨u, v, z, h1, h2, h3⟩
    · rintro ⟨u, v, z, h1, h2, h3⟩; exact ⟨u, v, z, u.isLt, h1, h2, h3⟩
  unfold code
  refine ⟨y, (eu0.seq ey).mono (by rw [hu0I]; simp only [Nat.sub_zero]; exact timeBound_ge m hm),
    hyOutLe, hyOutIff.trans htri_iff, fun a _ => by rw [hyMem]⟩

end NaiveTri

/-- Concrete verified `O(m^3)` `TriCallee` witness satisfying `IsMMMonotone`. -/
def naiveTriCallee : TriCallee 8 where
  code := NaiveTri.code
  time := NaiveTri.timeBound
  widthCoeff := 2
  coeff_pos := by decide
  not_readsWidth := NaiveTri.code_not_readsWidth
  isRandFree := NaiveTri.code_isRandFree
  exec _ _ _ _ x G hm hfree hw hr0 hr1 _ hAdj :=
    NaiveTri.exec_naive x G hm hfree hw hr0 hr1 hAdj

theorem naiveTriCallee_isMMMonotone : IsMMMonotone naiveTriCallee.time := by
  exact NaiveTri.timeBound_isMMMonotone

theorem naiveTriCallee_widthCoeff : naiveTriCallee.widthCoeff = 2 := by rfl

end Papers.arxiv_2605_08588
