module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.BinaryNat

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Integer Division, Bit-Buffer Primitives, and Array Combinators

Reusable polynomial-time primitives supporting `SchedulingPTAS.lean`: unary-to-binary conversion,
bounded polynomial table lookups, fixed-width bit-buffer packing/slicing (`padBits`, `sliceBits`,
`padList`), restoring binary integer division (`computableInPolyTime_div_binary`), binary list
maximum (`maxList_poly`), mixed-radix vector packing (`packVec`, `unpackAt`), and binary
minimum-load selection (`minLoadListAux`, `minLoadBitsAux`), all under standard Lean axioms.

## Main declarations

- **Binary division & list max**: `computableInPolyTime_div_binary`, `maxList_poly`.
- **Bit buffers & array combinators**: `ptasCountLtBin`, `padBits`, `sliceBits`, `padList`,
  `pow_const_poly`, `pow_lt_const_poly`, `bounded_2d_poly`, `find?_range_const_poly`.
- **Mixed-radix packing & min-load search**: `packVec`, `unpackAt`, `minLoadListAux`,
  `minLoadBitsAux`, `minLoadBitsAux_poly`.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): supporting polynomial-time
  primitives for Proposition 2.6 (`prop:ptas`, L239–257).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Computability

/-! ### Section 1: Polynomial-Time Combinators, Bounded Tables, and Bit Buffers -/

section BitBuffers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pnat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := pconst n
private lemma pbin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (n : ℕ) :
    ComputableInPolyTime ea encodeBinaryNat (fun _ ↦ n) := pconst n
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma paddB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_binary
private lemma psubB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_binary
private lemma pmulB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_binary
private lemma pleB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binary
private lemma pltB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_binary
private lemma peqB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ}
    {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pappend {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma reencode_target {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma encBinPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma natOfBitsPoly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

private lemma encodeBinaryNat_eq_cons_loc (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private lemma encodeBinaryNat_length_le_self (k : ℕ) : (encodeBinaryNat k).length ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [encodeBinaryNat_eq_cons_loc k hk0, List.length_cons]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (k / 2) (by omega)) (by omega))

private lemma encodeBinaryNat_length_le_of_lt_loc :
    ∀ {k n : ℕ}, n < 2 ^ k → (encodeBinaryNat n).length ≤ k
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this; simp [encodeBinaryNat_zero]
  | _ + 1, 0, _ => by simp [encodeBinaryNat_zero]
  | k + 1, n + 1, h => by
    rw [encodeBinaryNat_eq_cons_loc (n + 1) (Nat.succ_ne_zero n), List.length_cons]
    exact Nat.succ_le_succ (encodeBinaryNat_length_le_of_lt_loc (by rw [pow_succ'] at h; omega))

/-- Unary-to-binary natural number conversion is computable in polynomial time. -/
theorem unaryToBinaryNat_poly : ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let eid := (id : List Bool → List Bool)
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (natOfBits p.2 + 1)
  have hstepP : ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) eid)
      eid step := (paddB (psnd.comp natOfBitsPoly) (pbin 1)).comp encBinPoly
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [iterUnary_succ, ih]; simp [step, natOfBits_encodeBinaryNat]
  refine reencode_target ((computableInPolyTime_id unaryUnit).iterate_unary
    (pconst (eb := eid) []) hstepP Polynomial.X fun n j hj ↦ ?_) fun n ↦ (hinv n n).symm
  rw [hinv n j, Polynomial.eval_X, length_unaryUnit]
  exact (encodeBinaryNat_length_le_self j).trans (by simpa using hj)

private lemma ptoBin {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) : ComputableInPolyTime ea encodeBinaryNat f :=
  hf.comp unaryToBinaryNat_poly

/-- Unary count `min target bound` computed by counting `i < bound` satisfying `i < target`. -/
def ptasCountLtBin (bound target : ℕ) : ℕ :=
  ((List.range bound).filter fun i ↦ decide (i < target)).length

lemma ptasCountLtBin_def (bound target : ℕ) :
    ptasCountLtBin bound target =
      ((List.range bound).filter fun i ↦ decide (i < target)).length := by
  rfl

lemma ptasCountLtBin_eq_min (bound target : ℕ) :
    ptasCountLtBin bound target = min target bound := by
  rw [ptasCountLtBin_def]
  induction bound with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hbt : b < target <;> simp [hbt] <;> omega

lemma ptasCountLtBin_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fb ft : α → ℕ} (hb : ComputableInPolyTime ea unaryUnit fb)
    (ht : ComputableInPolyTime ea encodeBinaryNat ft) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ ptasCountLtBin (fb x) (ft x)) :=
  hb.count_lt (pltB (ptoBin psnd) (pfst.comp ht))

/-- Constant exponentiation `n ↦ n ^ k` in unary is computable in polynomial time. -/
theorem pow_const_poly : ∀ k : ℕ, ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ n ^ k)
  | 0 => (pnat 1).of_eq fun _ ↦ by simp
  | k + 1 => (pmul (pow_const_poly k) (computableInPolyTime_id unaryUnit)).of_eq fun _ ↦ by
      simp [pow_succ, id_eq]

/-- Bounded exponentiation `(a, t) ↦ if t < B then a ^ t else 0` in unary is poly-time. -/
theorem pow_lt_const_poly : ∀ B : ℕ,
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ if p.2 < B then p.1 ^ p.2 else 0)
  | 0 => (pnat 0).of_eq fun _ ↦ by simp
  | B + 1 => by
    refine (ComputableInPolyTime.ite (peq psnd (pnat B))
      (pfst.comp (pow_const_poly B)) (pow_lt_const_poly B)).of_eq fun ⟨a, t⟩ ↦ ?_
    by_cases h : t = B
    · subst h; simp
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : t < B <;> simp [hlt, show t < B + 1 ↔ t < B by omega]

private lemma bounded_1d_poly (N : ℕ) (f : ℕ → ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ if n < N then f n else 0) := by
  induction N generalizing f with
  | zero => exact (pnat 0).of_eq fun _ ↦ by simp
  | succ N ih =>
    refine (ComputableInPolyTime.ite (peq (computableInPolyTime_id unaryUnit) (pnat N))
      (pnat (f N)) (ih f)).of_eq fun n ↦ ?_
    by_cases hn : n = N
    · subst hn; simp
    · simp only [id_eq, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : n < N <;> simp [hlt, show n < N + 1 ↔ n < N by omega]

/-- Any bounded 2D table lookup `(i, j) ↦ if i < A ∧ j < B then f i j else 0` is poly-time. -/
theorem bounded_2d_poly (A B : ℕ) (f : ℕ → ℕ → ℕ) :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p ↦ if p.1 < A ∧ p.2 < B then f p.1 p.2 else 0) := by
  induction A with
  | zero => exact (pnat 0).of_eq fun _ ↦ by simp
  | succ A ih =>
    refine (ComputableInPolyTime.ite (peq pfst (pnat A))
      (psnd.comp (bounded_1d_poly B (f A))) ih).of_eq fun p ↦ ?_
    by_cases hp1 : p.1 = A
    · simp [hp1]
    · simp only [hp1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : p.1 < A <;> simp [hlt, show p.1 < A + 1 ↔ p.1 < A by omega]

/-- Searching a constant prefix `List.range N` for the first index satisfying `P` is poly-time. -/
theorem find?_range_const_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {P : α × ℕ → Bool} :
    ∀ N : ℕ, ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P →
      ComputableInPolyTime ea unaryUnit
        (fun x ↦ ((List.range N).find? (fun i ↦ P (x, i))).getD 0)
  | 0, _ => (pnat 0).of_eq fun _ ↦ rfl
  | N + 1, hP => by
    have ih := find?_range_const_poly N hP
    have hAny := (pnat N).exists_lt hP
    have hLast := ((computableInPolyTime_id ea).prodMk (pnat N)).comp hP
    refine (ComputableInPolyTime.ite hAny ih
      (ComputableInPolyTime.ite hLast (pnat N) (pnat 0))).of_eq fun x ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [List.range_succ, List.find?_append]
    cases hfind : (List.range N).find? (fun i ↦ P (x, i)) with
    | none =>
      have hfalse : (List.range N).any (fun i ↦ P (x, i)) = false := by
        rw [Bool.eq_false_iff]; intro hany
        obtain ⟨i, hi, hpi⟩ := List.any_eq_true.mp hany
        exact (List.find?_eq_none.mp hfind i hi) hpi
      rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte, Option.none_or]
      by_cases hPN : P (x, N) = true <;> simp [List.find?, hPN]
    | some c =>
      have hc : P (x, c) = true := List.find?_some (p := fun i ↦ P (x, i)) hfind
      have hmem : c ∈ List.range N := List.mem_of_find?_eq_some hfind
      have htrue : (List.range N).any (fun i ↦ P (x, i)) = true :=
        List.any_eq_true.mpr ⟨c, hmem, hc⟩
      rw [htrue]; simp

/-- Fixed-width `w`-bit LSB-first encoding of `n : ℕ`, zero-padded with `false`. -/
def padBits (w n : ℕ) : List Bool :=
  (List.range w).map fun i ↦ (encodeBinaryNat n).getD i false

lemma padBits_def (w n : ℕ) :
    padBits w n = (List.range w).map fun i ↦ (encodeBinaryNat n).getD i false := by
  rfl

@[simp]
lemma padBits_length (w n : ℕ) : (padBits w n).length = w := by
  simp [padBits_def]

lemma padBits_poly :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBinaryNat) id (fun p ↦ padBits p.1 p.2) :=
  pfst.build_bool_list (pgetD ((pfst.comp psnd).comp encBinPoly) psnd)

lemma natOfBits_padBits_eq {w n : ℕ} (h : n < 2 ^ w) : natOfBits (padBits w n) = n := by
  have hlen := encodeBinaryNat_length_le_of_lt_loc h
  have heq : padBits w n =
      encodeBinaryNat n ++ List.replicate (w - (encodeBinaryNat n).length) false := by
    refine List.ext_getElem (by simp [padBits_def, hlen]) fun j hj _ ↦ ?_
    simp only [padBits_def, List.length_map, List.length_range] at hj
    simp only [padBits_def, List.getElem_map, List.getElem_range]
    by_cases hjl : j < (encodeBinaryNat n).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl,
        List.getElem_append_left hjl]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
        List.getElem_append_right (by omega)]; simp
  rw [heq, natOfBits_append, natOfBits_replicate_false, mul_zero, add_zero,
    natOfBits_encodeBinaryNat]

/-- Slice `len` bits starting at offset `off` from Boolean list `L`, zero-padded if short. -/
def sliceBits (L : List Bool) (off len : ℕ) : List Bool :=
  (List.range len).map fun i ↦ L.getD (off + i) false

lemma sliceBits_def (L : List Bool) (off len : ℕ) :
    sliceBits L off len = (List.range len).map fun i ↦ L.getD (off + i) false := by
  rfl

@[simp]
lemma sliceBits_length (L : List Bool) (off len : ℕ) : (sliceBits L off len).length = len := by
  simp [sliceBits_def]

lemma sliceBits_append_left (A B : List Bool) (m : ℕ) (hA : A.length = m) :
    sliceBits (A ++ B) 0 m = A := by
  refine List.ext_getElem (by simp [hA]) fun i hi _ ↦ ?_
  simp only [sliceBits_length] at hi
  simp only [sliceBits_def, List.getElem_map, List.getElem_range, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < A.length),
    List.getElem?_eq_getElem (by omega : i < A.length), Option.getD_some]

lemma sliceBits_append_right (A B : List Bool) (m n : ℕ)
    (hA : A.length = m) (hB : B.length = n) : sliceBits (A ++ B) m n = B := by
  refine List.ext_getElem (by simp [hB]) fun i hi _ ↦ ?_
  simp only [sliceBits_length] at hi
  simp only [sliceBits_def, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : A.length ≤ m + i), hA,
    show m + i - m = i by omega, List.getElem?_eq_getElem (by omega : i < B.length),
    Option.getD_some]

lemma sliceBits_append_right_gen (A B : List Bool) (off len : ℕ) (hoff : A.length ≤ off) :
    sliceBits (A ++ B) off len = sliceBits B (off - A.length) len := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [sliceBits_length] at hi
  simp only [sliceBits_def, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : A.length ≤ off + i),
    show off + i - A.length = (off - A.length) + i by omega]

lemma sliceBits_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List Bool} {foff flen : α → ℕ}
    (hfL : ComputableInPolyTime ea id fL) (hfoff : ComputableInPolyTime ea unaryUnit foff)
    (hflen : ComputableInPolyTime ea unaryUnit flen) :
    ComputableInPolyTime ea id (fun x ↦ sliceBits (fL x) (foff x) (flen x)) :=
  hflen.build_bool_list (pgetD (pfst.comp hfL) (padd (pfst.comp hfoff) psnd))

/-- Fixed-width `w`-bit encoding of a natural-number list `L`. -/
def padList (w : ℕ) (L : List ℕ) : List Bool := L.flatMap (padBits w)

lemma padList_def (w : ℕ) (L : List ℕ) : padList w L = L.flatMap (padBits w) := by rfl

@[simp]
lemma padList_nil (w : ℕ) : padList w [] = [] := by rfl

@[simp]
lemma padList_cons (w a : ℕ) (L : List ℕ) : padList w (a :: L) = padBits w a ++ padList w L := by
  simp [padList_def]

@[simp]
lemma padList_length (w : ℕ) (L : List ℕ) : (padList w L).length = L.length * w := by
  induction L with
  | nil => simp
  | cons a L ih => rw [padList_cons, List.length_append, padBits_length, ih,
      List.length_cons, Nat.succ_mul]; omega

lemma sliceBits_padList (w : ℕ) (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    sliceBits (padList w L) (i * w) w = padBits w (L.getD i 0) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero => simpa using sliceBits_append_left (padBits w a) (padList w L) w (padBits_length w a)
    | succ i =>
      rw [padList_cons, sliceBits_append_right_gen _ _ _ _ (by rw [padBits_length, Nat.succ_mul]
                                                               omega),
        padBits_length, show (i + 1) * w - w = i * w by rw [Nat.succ_mul]; omega]
      exact ih i (by simpa using hi)

lemma range_succ_cons : ∀ k, List.range (k + 1) = 0 :: (List.range k).map (· + 1)
  | 0 => rfl
  | k + 1 => by
    conv_lhs => rw [List.range_succ, range_succ_cons k]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

lemma padList_eq_range_flatMap (w : ℕ) (L : List ℕ) :
    padList w L = (List.range L.length).flatMap (fun i ↦ padBits w (L.getD i 0)) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [padList_cons, List.length_cons, range_succ_cons, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih]

lemma decode_append_padList_right (pref : List Bool) (L : List ℕ) (m w : ℕ)
    (hm : pref.length = m) (hb : ∀ i < L.length, L.getD i 0 < 2 ^ w) :
    (List.range L.length).map (fun i ↦
      natOfBits (sliceBits (pref ++ padList w L) (m + i * w) w)) = L := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  rw [sliceBits_append_right_gen _ _ _ _ (by rw [hm]; omega), hm,
    show m + i * w - m = i * w by omega, sliceBits_padList w L i hi,
    natOfBits_padBits_eq (hb i hi), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

end BitBuffers

/-! ### Section 2: Binary Integer Division and Binary List Helpers -/

section BinaryDivAndMax

private lemma encodeBinaryNat_getD_eq (a i : ℕ) :
    (encodeBinaryNat a).getD i false = decide ((a / 2 ^ i) % 2 = 1) := by
  induction i generalizing a with
  | zero => rcases eq_or_ne a 0 with rfl | ha0 <;> simp [encodeBinaryNat_eq_cons_loc, *]
  | succ i ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · rw [encodeBinaryNat_eq_cons_loc a ha0, List.getD_cons_succ, ih (a / 2),
        Nat.div_div_eq_div_mul, pow_succ']

private def divQR (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let qr := divQR a b k
    let r' := 2 * qr.2 + if (encodeBinaryNat a).getD ((encodeBinaryNat a).length - 1 - k) false
      then 1 else 0
    if b ≤ r' then (2 * qr.1 + 1, r' - b) else (2 * qr.1, r')

private lemma divQR_lt_pow (a b k : ℕ) : (divQR a b k).1 < 2 ^ k ∧ (divQR a b k).2 < 2 ^ k := by
  induction k with | zero => simp [divQR] | succ k ih =>
    rcases ih with ⟨hq, hr⟩; simp only [divQR]
    set bit := (encodeBinaryNat a).getD ((encodeBinaryNat a).length - 1 - k) false
    set r' := 2 * (divQR a b k).2 + if bit then 1 else 0
    have hbit : (if bit then 1 else 0) ≤ 1 := by cases bit <;> decide
    have hr' : r' < 2 ^ (k + 1) := by rw [pow_succ']; dsimp only [r']; omega
    split_ifs <;> exact ⟨by rw [pow_succ']; omega, by omega⟩

private lemma divQR_spec (a b : ℕ) (hb : 0 < b) : ∀ k ≤ (encodeBinaryNat a).length,
    a / 2 ^ ((encodeBinaryNat a).length - k) = (divQR a b k).1 * b + (divQR a b k).2 ∧
      (divQR a b k).2 < b := by
  intro k hk; induction k with
  | zero =>
    have ha_lt : a < 2 ^ (encodeBinaryNat a).length := by
      simpa using natOfBits_lt_two_pow (encodeBinaryNat a)
    simp only [divQR, Nat.sub_zero, zero_mul, add_zero]
    rw [Nat.div_eq_of_lt ha_lt]; exact ⟨rfl, hb⟩
  | succ k ih =>
    obtain ⟨heq, hrb⟩ := ih (by omega)
    set m := (encodeBinaryNat a).length; set idx := m - 1 - k
    have hpref : a / 2 ^ idx = 2 * (a / 2 ^ (idx + 1)) +
        if (encodeBinaryNat a).getD idx false then 1 else 0 := by
      have hdiv2 : (a / 2 ^ idx) / 2 = a / 2 ^ (idx + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      have hmod2 : (a / 2 ^ idx) % 2 = if (encodeBinaryNat a).getD idx false then 1 else 0 := by
        rw [encodeBinaryNat_getD_eq]
        rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ idx) with h | h <;> simp [h]
      have := Nat.div_add_mod (a / 2 ^ idx) 2; omega
    rw [show m - (k + 1) = idx by omega, hpref, show idx + 1 = m - k by omega, heq]
    simp only [divQR]
    set bit := (encodeBinaryNat a).getD idx false
    set r' := 2 * (divQR a b k).2 + if bit then 1 else 0
    have hbit : (if bit then 1 else 0) ≤ 1 := by cases bit <;> decide
    by_cases hle : b ≤ r'
    · simp only [hle, ↓reduceIte]; refine ⟨?_, by omega⟩
      have hsub : b + (r' - b) = r' := by omega
      dsimp only [r'] at hsub ⊢; linarith
    · simp only [hle, ↓reduceIte]; refine ⟨?_, by omega⟩; dsimp only [r']; ring

private def divInit (p : ℕ × ℕ) : List Bool :=
  List.replicate (2 * (encodeBinaryNat p.1).length) false

private def divStep (q : ((ℕ × ℕ) × ℕ) × List Bool) : List Bool :=
  let m := (encodeBinaryNat q.1.1.1).length
  let q_cur := natOfBits (sliceBits q.2 0 m); let r_cur := natOfBits (sliceBits q.2 m m)
  let r' := 2 * r_cur + if (encodeBinaryNat q.1.1.1).getD (m - 1 - q.1.2) false then 1 else 0
  padBits m (if q.1.1.2 ≤ r' then 2 * q_cur + 1 else 2 * q_cur) ++
    padBits m (if q.1.1.2 ≤ r' then r' - q.1.1.2 else r')

private lemma divStep_inv (a b k : ℕ) (hk : k ≤ (encodeBinaryNat a).length) :
    iterUnary divStep divInit (a, b) k =
      padBits (encodeBinaryNat a).length (divQR a b k).1 ++
        padBits (encodeBinaryNat a).length (divQR a b k).2 := by
  set m := (encodeBinaryNat a).length
  induction k with
  | zero =>
    rw [iterUnary_zero]
    have hrep : padBits m 0 = List.replicate m false :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp [padBits_def]
    simp only [divInit, divQR, hrep]; rw [show 2 * m = m + m by omega, List.replicate_add]
  | succ k ih =>
    rw [iterUnary_succ, ih (by omega)]
    have hlt := divQR_lt_pow a b k
    have hpow : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have hA : (padBits m (divQR a b k).1).length = m := padBits_length m _
    have hB : (padBits m (divQR a b k).2).length = m := padBits_length m _
    simp only [divStep]
    rw [sliceBits_append_left _ _ m hA, sliceBits_append_right _ _ m m hA hB,
      natOfBits_padBits_eq (hlt.1.trans_le hpow), natOfBits_padBits_eq (hlt.2.trans_le hpow)]
    simp only [divQR]; split_ifs <;> rfl

/-- Restoring binary long division `(a, b) ↦ a / b` under `encodeBinaryNat` (with `a / 0 = 0`)
is computable in polynomial time. -/
theorem computableInPolyTime_div_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 / p.2) := by
  let eid := (id : List Bool → List Bool)
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let encS := encodeProdList (encodeProdList enc unaryUnit) eid
  have hm0 : ComputableInPolyTime enc unaryUnit (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1).length) :=
    pfst.comp computableInPolyTime_natBitLength_binary
  have hinit : ComputableInPolyTime enc eid divInit :=
    ((pmul (pnat 2) hm0).prodMk (pconst false)).comp computableInPolyTime_list_replicate
      |>.of_eq fun _ ↦ rfl
  have hm : ComputableInPolyTime encS unaryUnit
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.1).length) :=
    (pfst.comp pfst).comp hm0
  have hqc := (sliceBits_poly psnd (pnat 0) hm).comp natOfBitsPoly
  have hrc := (sliceBits_poly psnd hm hm).comp natOfBitsPoly
  have hbit := pgetD ((pfst.comp (pfst.comp pfst)).comp encBinPoly)
    (psub (psub hm (pnat 1)) (pfst.comp psnd))
  have hr' := paddB (pmulB (pbin 2) hrc) (ComputableInPolyTime.ite hbit (pbin 1) (pbin 0))
  have hb : ComputableInPolyTime encS encodeBinaryNat
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hcond := pleB hb hr'
  have hq' := ComputableInPolyTime.ite hcond (paddB (pmulB (pbin 2) hqc) (pbin 1))
    (pmulB (pbin 2) hqc)
  have hr'' := ComputableInPolyTime.ite hcond (psubB hr' hb) hr'
  have hstep : ComputableInPolyTime encS eid divStep :=
    (pappend ((hm.prodMk hq').comp padBits_poly) ((hm.prodMk hr'').comp padBits_poly)).of_eq
      fun q ↦ by simp only [divStep, Function.comp_apply, decide_eq_true_eq]
  have hiter : ComputableInPolyTime enc eid
      (fun p ↦ iterUnary divStep divInit p (encodeBinaryNat p.1).length) :=
    hm0.iterate_unary hinit hstep (Polynomial.C 2 * Polynomial.X) fun ⟨a, b⟩ j hj ↦ by
      rw [divStep_inv a b j hj, List.length_append, padBits_length, padBits_length]
      simp only [enc, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        length_encodeProdList]; omega
  have hpos := (sliceBits_poly hiter (pnat 0) hm0).comp natOfBitsPoly
  refine (ComputableInPolyTime.ite (peqB psnd (pbin 0)) (pbin 0) hpos).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbp := Nat.pos_of_ne_zero hb0
    simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
    set m := (encodeBinaryNat a).length
    rw [divStep_inv a b m le_rfl, sliceBits_append_left _ _ m (padBits_length m _),
      natOfBits_padBits_eq (divQR_lt_pow a b m).1]
    obtain ⟨heq, hrb⟩ := divQR_spec a b hbp m le_rfl
    have heq' : a = (divQR a b m).1 * b + (divQR a b m).2 := by simpa [m] using heq
    calc (divQR a b m).1 = (divQR a b m).2 / b + (divQR a b m).1 := by
          rw [Nat.div_eq_of_lt hrb, zero_add]
      _ = ((divQR a b m).2 + b * (divQR a b m).1) / b := (Nat.add_mul_div_left _ _ hbp).symm
      _ = a / b := by rw [mul_comm b, add_comm, ← heq']

private lemma maxList_step_inv (gs : List ℕ) (k : ℕ) (hk : k ≤ gs.length) :
    let step : (List ℕ × ℕ) × List Bool → List Bool := fun q ↦
      let v := q.1.1.getD q.1.2 0; let cur := natOfBits q.2
      encodeBinaryNat (if cur < v then v else cur)
    iterUnary step (fun _ ↦ []) gs k = encodeBinaryNat ((gs.take k).foldr max 0) := by
  intro step; induction k with
  | zero => simp
  | succ k ih =>
    rw [iterUnary_succ, ih (by omega)]; dsimp only [step]
    rw [natOfBits_encodeBinaryNat, List.take_add_one,
      List.getElem?_eq_getElem (by omega : k < gs.length), Option.toList_some]
    have hget : gs.getD k 0 = gs[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < gs.length),
        Option.getD_some]
    have hfold : ∀ (L : List ℕ) (x : ℕ), (L ++ [x]).foldr max 0 = max (L.foldr max 0) x := by
      intro L x; induction L with | nil => simp | cons a L ihL => simp [ihL, max_assoc]
    rw [hget, hfold]
    by_cases hlt : (gs.take k).foldr max 0 < gs[k]
    · simp [hlt, max_eq_right hlt.le]
    · simp [hlt, max_eq_left (Nat.le_of_not_lt hlt)]

private lemma foldr_max_le_sum (L : List ℕ) : L.foldr max 0 ≤ L.sum := by
  induction L with | nil => simp | cons _ _ ih => simp only [List.foldr_cons, List.sum_cons]; omega

private lemma sum_lt_two_pow_half_len_loc (ds : List ℕ) :
    ds.sum < 2 ^ ((encodeBinaryNatList ds).length / 2) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp [ih]; omega
  have hev : ∀ l : List ℕ, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with | nil => simp | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hlen : (encodeBinaryNatList (d :: ds)).length / 2 =
        (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
      have := hev ds; rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]
      simp; omega
    rw [hlen, List.sum_cons]
    have hd : d < 2 ^ (encodeBinaryNat d).length := by
      simpa using natOfBits_lt_two_pow (encodeBinaryNat d)
    set m := (encodeBinaryNat d).length; set B := (encodeBinaryNatList ds).length / 2
    have h1 : 2 ^ m ≤ 2 ^ max m B := Nat.pow_le_pow_right (by decide) (le_max_left m B)
    have h2 : 2 ^ B ≤ 2 ^ max m B := Nat.pow_le_pow_right (by decide) (le_max_right m B)
    have h3 : 2 ^ (max m B + 1) ≤ 2 ^ (m + 1 + B) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ'] at h3; omega

/-- Computing `List.foldr max 0` on `encodeBinaryNatList` is computable in polynomial time. -/
theorem maxList_poly :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun gs ↦ gs.foldr max 0) := by
  let eid := (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) eid
  let step : (List ℕ × ℕ) × List Bool → List Bool := fun q ↦
    let v := q.1.1.getD q.1.2 0; let cur := natOfBits q.2
    encodeBinaryNat (if cur < v then v else cur)
  have hv : ComputableInPolyTime encS encodeBinaryNat
      (fun q : (List ℕ × ℕ) × List Bool ↦ q.1.1.getD q.1.2 0) :=
    pfst.comp computableInPolyTime_getD_binaryNatList
  have hcur : ComputableInPolyTime encS encodeBinaryNat
      (fun q : (List ℕ × ℕ) × List Bool ↦ natOfBits q.2) := psnd.comp natOfBitsPoly
  have hstep : ComputableInPolyTime encS eid step :=
    ((ComputableInPolyTime.ite (pltB hcur hv) hv hcur).comp encBinPoly).of_eq fun q ↦ by
      simp only [step, Function.comp_apply, decide_eq_true_eq]
  have hiter := computableInPolyTime_length_binaryNatList.iterate_unary (pconst []) hstep
    Polynomial.X fun gs j hj ↦ by
      rw [maxList_step_inv gs j hj, Polynomial.eval_X]
      have hsum_take : (gs.take j).foldr max 0 ≤ gs.sum := by
        refine (foldr_max_le_sum (gs.take j)).trans ?_
        have hgs : (gs.take j ++ gs.drop j).sum = gs.sum := by rw [List.take_append_drop]
        rw [List.sum_append] at hgs; omega
      exact encodeBinaryNat_length_le_of_lt_loc (hsum_take.trans_lt
        ((sum_lt_two_pow_half_len_loc gs).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ 2))))
  refine (hiter.comp natOfBitsPoly).of_eq fun gs ↦ ?_
  dsimp only [Function.comp_apply]
  rw [maxList_step_inv gs gs.length le_rfl, List.take_length, natOfBits_encodeBinaryNat]

lemma nat_lt_two_pow_self : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by have := nat_lt_two_pow_self n; rw [pow_succ']; omega

lemma sum_double_lt_two_pow_len (gs : List ℕ) :
    2 * gs.sum < 2 ^ (encodeBinaryNatList gs).length := by
  have h2 := sum_lt_two_pow_half_len_loc gs
  cases gs with
  | nil => simp
  | cons g gs' =>
    have hlen : 2 ≤ (encodeBinaryNatList (g :: gs')).length := by
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append]; simp; omega
    have hpow : 2 * 2 ^ ((encodeBinaryNatList (g :: gs')).length / 2) ≤
        2 ^ (encodeBinaryNatList (g :: gs')).length := by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

lemma list_length_le_encodeBinaryNatList (gs : List ℕ) :
    gs.length ≤ (encodeBinaryNatList gs).length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [encodeBinaryNatList_cons, List.length_cons, List.length_append, List.length_append]
    simp; omega

private lemma getD_eq_getElem {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

lemma getD_set_eq (L : List ℕ) (k v i : ℕ) (hk : k < L.length) :
    (L.set k v).getD i 0 = if k = i then v else L.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases hki : k = i
  · subst hki; simp [hk]
  · simp [hki]

lemma list_sum_eq_fin_sum : ∀ gs : List ℕ, gs.sum = ∑ i : Fin gs.length, gs[i.1]
  | [] => by simp
  | g :: gs => by
    rw [List.sum_cons]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, list_sum_eq_fin_sum gs]
    rfl

lemma foldr_max_ge : ∀ (L : List ℕ) (i : ℕ) (hi : i < L.length), L[i] ≤ L.foldr max 0
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp
  | _ :: L, i + 1, hi => (foldr_max_ge L i (by simpa using hi)).trans (le_max_right _ _)

lemma foldr_max_le : ∀ (L : List ℕ) {M : ℕ},
    (∀ i (hi : i < L.length), L[i] ≤ M) → L.foldr max 0 ≤ M
  | [], _, _ => Nat.zero_le _
  | _ :: L, M, h =>
    max_le (h 0 (by simp)) (foldr_max_le L fun i hi ↦ h (i + 1) (by simpa using hi))

lemma sum_fin_eq_list_range_map : ∀ (n : ℕ) (f : ℕ → ℕ),
    ∑ i : Fin n, f i.1 = ((List.range n).map f).sum
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp [sum_fin_eq_list_range_map n f]

lemma sum_range_eq_map_sum : ∀ (n : ℕ) (f : ℕ → ℕ),
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum
  | 0, _ => by simp
  | n + 1, f => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sum_range_eq_map_sum n f]

lemma length_filter_antitone (P : ℕ → Bool)
    (hanti : ∀ a b, a ≤ b → P b = true → P a = true) :
    ∀ n, let k := ((List.range n).filter P).length
      (∀ i < k, P i = true) ∧ (k < n → P k = false)
  | 0 => ⟨fun _ hi ↦ by simp at hi, fun h ↦ by simp at h⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := length_filter_antitone P hanti n
    set k' := ((List.range n).filter P).length
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hPn : P n = true
    · have hk'_eq : k' = n := by
        by_contra hne
        have hlt : k' < n := (List.length_filter_le _ _ |>.trans_eq List.length_range).lt_of_ne hne
        exact Bool.false_ne_true ((ih2 hlt).symm.trans (hanti k' n hlt.le hPn))
      simp only [List.filter_cons, hPn, ↓reduceIte, List.filter_nil, List.length_singleton]
      refine ⟨fun i hi ↦ ?_, fun hlt ↦ by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : i < k' + 1) with hi' | rfl
      · exact ih1 i hi'
      · rw [hk'_eq]; exact hPn
    · simp only [List.filter_cons, hPn, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.length_nil, add_zero]
      refine ⟨ih1, fun hk' ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hlt | heq
      · exact ih2 hlt
      · rw [heq]; exact Bool.eq_false_iff.mpr hPn

lemma filter_range_lt_of_mem {P : ℕ → Bool} :
    ∀ a b, a < b → P a = true → ((List.range a).filter P).length < ((List.range b).filter P).length
  | _, 0, hab, _ => by omega
  | a, b + 1, hab, hPa => by
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact (filter_range_lt_of_mem a b hlt hPa).trans_le (Nat.le_add_right _ _)
    · simp [hPa]

end BinaryDivAndMax

/-! ### Section 3: Mixed-Radix Vector Packing and Binary Minimum-Load Search -/

section PackedVectorsAndMinLoad

/-- Mixed-radix base-`base` encoding of the first `k` coordinates of `vec : ℕ → ℕ`. -/
def packVec (base : ℕ) (vec : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => packVec base vec k + vec k * base ^ k

@[simp]
lemma packVec_zero_idx (base : ℕ) (vec : ℕ → ℕ) : packVec base vec 0 = 0 := by rfl

@[simp]
lemma packVec_succ (base : ℕ) (vec : ℕ → ℕ) (k : ℕ) :
    packVec base vec (k + 1) = packVec base vec k + vec k * base ^ k := by
  rfl

/-- Extract coordinate `t` from a mixed-radix base-`base` packed index `idx`. -/
def unpackAt (base idx t : ℕ) : ℕ := (idx / base ^ t) % base

lemma unpackAt_def (base idx t : ℕ) : unpackAt base idx t = (idx / base ^ t) % base := by rfl

lemma packVec_congr {base : ℕ} {u v : ℕ → ℕ} {k : ℕ} (h : ∀ t < k, u t = v t) :
    packVec base u k = packVec base v k := by
  induction k with | zero => rfl | succ k ih =>
    simp only [packVec_succ]; rw [ih (fun t ht ↦ h t (by omega)), h k (Nat.lt_succ_self k)]

lemma packVec_lt {base : ℕ} (hb : 1 ≤ base) (vec : ℕ → ℕ) :
    ∀ k, (∀ t < k, vec t < base) → packVec base vec k < base ^ k
  | 0, _ => by simp
  | k + 1, h => by
    have ih := packVec_lt hb vec k (fun t ht ↦ h t (by omega))
    have hmul : vec k * base ^ k ≤ (base - 1) * base ^ k :=
      Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (h k (Nat.lt_succ_self k)))
    have hpow : (base - 1) * base ^ k + base ^ k = base ^ (k + 1) := by
      cases base with | zero => omega | succ b => rw [pow_succ]; simp; ring
    simp only [packVec_succ]; omega

lemma unpackAt_packVec {base : ℕ} (hb : 1 ≤ base) (vec : ℕ → ℕ) :
    ∀ k, (∀ t < k, vec t < base) → ∀ t < k, unpackAt base (packVec base vec k) t = vec t
  | 0, _, t, ht => by omega
  | k + 1, h, t, ht => by
    have hP := packVec_lt hb vec k (fun i hi ↦ h i (by omega))
    have hk := h k (Nat.lt_succ_self k)
    simp only [unpackAt_def, packVec_succ]
    by_cases htk : t = k
    · subst htk; rw [add_comm, mul_comm (vec t), Nat.mul_add_div (pow_pos hb t),
        Nat.div_eq_of_lt hP, add_zero, Nat.mod_eq_of_lt hk]
    · have htk_lt : t < k := by omega
      have hpow_k : base ^ k = base ^ t * base * base ^ (k - 1 - t) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [hpow_k, show vec k * (base ^ t * base * base ^ (k - 1 - t)) =
          base ^ t * (vec k * base * base ^ (k - 1 - t)) by ring,
        Nat.add_mul_div_left _ _ (pow_pos hb t),
        show vec k * base * base ^ (k - 1 - t) = base * (vec k * base ^ (k - 1 - t)) by ring,
        Nat.add_mul_mod_self_left]
      exact unpackAt_packVec hb vec k (fun i hi ↦ h i (by omega)) t htk_lt

lemma packVec_sub {base : ℕ} (u w : ℕ → ℕ) :
    ∀ k, (∀ t < k, u t ≤ w t) → packVec base u k ≤ packVec base w k ∧
        packVec base (fun t ↦ w t - u t) k = packVec base w k - packVec base u k
  | 0, _ => by simp
  | k + 1, h => by
    obtain ⟨hle, heq⟩ := @packVec_sub base u w k (fun t ht ↦ h t (by omega))
    have hmul : u k * base ^ k ≤ w k * base ^ k := Nat.mul_le_mul_right _ (h k (Nat.lt_succ_self k))
    simp only [packVec_succ, Nat.sub_mul]; omega

lemma packVec_zero (base : ℕ) : ∀ k, packVec base (fun _ ↦ 0) k = 0
  | 0 => rfl
  | k + 1 => by simp [packVec_zero base k]

lemma packVec_eq_zero_iff {base : ℕ} (hb : 1 ≤ base) (vec : ℕ → ℕ) (k : ℕ)
    (hv : ∀ t < k, vec t < base) : packVec base vec k = 0 ↔ ∀ t < k, vec t = 0 := by
  constructor
  · intro hp t ht; have := unpackAt_packVec hb vec k hv t ht; rw [hp] at this
    simpa [unpackAt_def, Nat.zero_div] using this.symm
  · intro h0; rw [packVec_congr h0, packVec_zero]

lemma packVec_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fbase : α → ℕ} {fv : α × ℕ → ℕ}
    (hbase : ComputableInPolyTime ea unaryUnit fbase)
    (hv : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit fv) :
    ∀ k, ComputableInPolyTime ea unaryUnit (fun x ↦ packVec (fbase x) (fun t ↦ fv (x, t)) k)
  | 0 => (pnat 0).of_eq fun _ ↦ by simp
  | k + 1 =>
    have ih := packVec_poly hbase hv k
    have hk := ((computableInPolyTime_id ea).prodMk (pnat k)).comp hv
    (padd ih (pmul hk (hbase.comp (pow_const_poly k)))).of_eq fun _ ↦ by simp

/-- Index `< k` with minimum entry in `loads : List ℕ` (`0` when `k = 0`). -/
def minLoadListAux (loads : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let best := minLoadListAux loads k
    if loads.getD k 0 < loads.getD best 0 then k else best

@[simp]
lemma minLoadListAux_zero (loads : List ℕ) : minLoadListAux loads 0 = 0 := by rfl

lemma minLoadListAux_succ (loads : List ℕ) (k : ℕ) :
    minLoadListAux loads (k + 1) =
      if loads.getD k 0 < loads.getD (minLoadListAux loads k) 0 then k
      else minLoadListAux loads k := by
  rfl

lemma minLoadListAux_le (loads : List ℕ) : ∀ k, minLoadListAux loads k ≤ k
  | 0 => le_rfl
  | k + 1 => by
    have := minLoadListAux_le loads k
    rw [minLoadListAux_succ]; split_ifs <;> omega

lemma minLoadListAux_succ_le (loads : List ℕ) : ∀ k, minLoadListAux loads (k + 1) ≤ k
  | 0 => by simp [minLoadListAux_succ]
  | k + 1 => by
    have := minLoadListAux_succ_le loads k
    rw [minLoadListAux_succ]; split_ifs <;> omega

lemma minLoadListAux_lt (loads : List ℕ) (k : ℕ) (hk : 1 ≤ k) : minLoadListAux loads k < k := by
  cases k with
  | zero => omega
  | succ k' => exact Nat.lt_succ_of_le (minLoadListAux_succ_le loads k')

lemma minLoadListAux_min (loads : List ℕ) :
    ∀ k, 1 ≤ k → ∀ j < k, loads.getD (minLoadListAux loads k) 0 ≤ loads.getD j 0
  | 0, hk, _, _ => by omega
  | k + 1, _, j, hj => by
    cases k with
    | zero =>
      have : j = 0 := by omega
      subst this
      simp [minLoadListAux_succ]
    | succ k' =>
      have ih := minLoadListAux_min loads (k' + 1) (by omega)
      rw [minLoadListAux_succ]; split_ifs with hlt
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hlt.le.trans (ih j hj')
        · exact le_rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact ih j hj'
        · exact Nat.le_of_not_lt hlt

/-- Bit-packed version of `minLoadListAux` reading width-`B_load` chunks from `loadsBits`. -/
def minLoadBitsAux (B_load m : ℕ) (loadsBits : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let best := minLoadBitsAux B_load m loadsBits k
    if natOfBits (sliceBits loadsBits (k * B_load) B_load) <
        natOfBits (sliceBits loadsBits (best * B_load) B_load) then k else best

@[simp]
lemma minLoadBitsAux_zero (B_load m : ℕ) (loadsBits : List Bool) :
    minLoadBitsAux B_load m loadsBits 0 = 0 := by rfl

lemma minLoadBitsAux_succ (B_load m : ℕ) (loadsBits : List Bool) (k : ℕ) :
    minLoadBitsAux B_load m loadsBits (k + 1) =
      let best := minLoadBitsAux B_load m loadsBits k
      if natOfBits (sliceBits loadsBits (k * B_load) B_load) <
          natOfBits (sliceBits loadsBits (best * B_load) B_load) then k else best := by
  rfl

lemma minLoadBitsAux_lt {B_load m : ℕ} (hm : 1 ≤ m) (loadsBits : List Bool) :
    ∀ k ≤ m, minLoadBitsAux B_load m loadsBits k < m
  | 0, _ => hm
  | k + 1, hk => by
    have ih := minLoadBitsAux_lt (B_load := B_load) hm loadsBits k (by omega)
    rw [minLoadBitsAux_succ]; dsimp only; split_ifs <;> omega

lemma minLoadBitsAux_eq {B_load m : ℕ} (loads : List ℕ) (hlen : loads.length ≤ m)
    (hb : ∀ j < loads.length, loads.getD j 0 < 2 ^ B_load) :
    ∀ k ≤ loads.length,
      minLoadBitsAux B_load m (padList B_load loads) k = minLoadListAux loads k
  | 0, _ => rfl
  | k + 1, hk => by
    have hbest_lt : minLoadListAux loads k < loads.length := by
      cases k with
      | zero => simp; omega
      | succ k' => exact (minLoadListAux_lt loads (k' + 1) (by omega)).trans (by omega)
    have ih := minLoadBitsAux_eq loads hlen hb k (by omega)
    rw [minLoadBitsAux_succ, minLoadListAux_succ]; dsimp only; rw [ih]
    rw [sliceBits_padList B_load loads k (by omega),
      sliceBits_padList B_load loads (minLoadListAux loads k) hbest_lt,
      natOfBits_padBits_eq (hb k (by omega)), natOfBits_padBits_eq (hb _ hbest_lt)]

/-- Bit-packed minimum-load index search `minLoadBitsAux` is computable in polynomial time. -/
theorem minLoadBitsAux_poly :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (encodeProdList unaryUnit id))
      unaryUnit (fun x ↦ if x.1.1 ≤ x.2.1 ∧ 1 ≤ x.2.1 then
        minLoadBitsAux x.1.2 x.2.1 x.2.2 x.1.1 else 0) := by
  let eid := (id : List Bool → List Bool)
  let encX := encodeProdList (encodeProdList unaryUnit unaryUnit) (encodeProdList unaryUnit eid)
  let encS := encodeProdList (encodeProdList encX unaryUnit) eid
  let init : ((ℕ × ℕ) × (ℕ × List Bool)) → List Bool := fun x ↦ padBits x.2.1 0
  let step : ((((ℕ × ℕ) × (ℕ × List Bool)) × ℕ) × List Bool) → List Bool := fun q ↦
    let B_load := q.1.1.1.2; let m := q.1.1.2.1; let loadsBits := q.1.1.2.2; let k := q.1.2
    let best := ptasCountLtBin m (natOfBits (sliceBits q.2 0 m))
    let vk := natOfBits (sliceBits loadsBits (k * B_load) B_load)
    let vb := natOfBits (sliceBits loadsBits (best * B_load) B_load)
    padBits m (if vk < vb then k else best)
  have hm0 : ComputableInPolyTime encX unaryUnit (fun x ↦ x.2.1) := psnd.comp pfst
  have hmS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.2.1) :=
    pfst.comp (pfst.comp (psnd.comp pfst))
  have hBL : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hlS : ComputableInPolyTime encS eid (fun q ↦ q.1.1.2.2) :=
    pfst.comp (pfst.comp (psnd.comp psnd))
  have hbest := ptasCountLtBin_poly hmS ((sliceBits_poly psnd (pnat 0) hmS).comp natOfBitsPoly)
  have hvk := (sliceBits_poly hlS (pmul (pfst.comp psnd) hBL) hBL).comp natOfBitsPoly
  have hvb := (sliceBits_poly hlS (pmul hbest hBL) hBL).comp natOfBitsPoly
  have hstep : ComputableInPolyTime encS eid step :=
    (hmS.prodMk (ComputableInPolyTime.ite (pltB hvk hvb)
      (ptoBin (pfst.comp psnd)) (ptoBin hbest))).comp padBits_poly |>.of_eq fun q ↦ by
        simp only [step, Function.comp_apply, decide_eq_true_eq]
  have hlen : ∀ x j, (iterUnary step init x j).length = x.2.1 := fun x j ↦ by
    cases j with | zero => simp [init] | succ j => rw [iterUnary_succ]; simp [step]
  have hinit0 : ComputableInPolyTime encX eid init :=
    ((hm0.prodMk (pbin 0)).comp padBits_poly).of_eq fun _ ↦ rfl
  have hiter := (pfst.comp pfst).iterate_unary hinit0 hstep
    Polynomial.X fun x j _ ↦ by
      rw [hlen x j, Polynomial.eval_X]
      simp only [length_encodeProdList, length_unaryUnit]; omega
  have hinv : ∀ K B_load m loadsBits k, 1 ≤ m → k ≤ m →
      iterUnary step init ((K, B_load), (m, loadsBits)) k =
        padBits m (minLoadBitsAux B_load m loadsBits k) := fun K B_load m loadsBits k hm hk ↦ by
    induction k with
    | zero => rw [iterUnary_zero]; rfl
    | succ k ih =>
      have hk' := minLoadBitsAux_lt (B_load := B_load) hm loadsBits k (by omega)
      have hpow : minLoadBitsAux B_load m loadsBits k < 2 ^ m := hk'.trans (nat_lt_two_pow_self m)
      rw [iterUnary_succ, ih (by omega)]; dsimp only [step]
      have hslice : sliceBits (padBits m (minLoadBitsAux B_load m loadsBits k)) 0 m =
          padBits m (minLoadBitsAux B_load m loadsBits k) := by
        simpa using sliceBits_append_left (padBits m (minLoadBitsAux B_load m loadsBits k)) [] m
          (padBits_length m _)
      rw [hslice, natOfBits_padBits_eq hpow, ptasCountLtBin_eq_min, min_eq_left hk'.le]
      rw [minLoadBitsAux_succ]
  have hfin := ptasCountLtBin_poly hm0 ((sliceBits_poly hiter (pnat 0) hm0).comp natOfBitsPoly)
  have hcond := (ple (pfst.comp pfst) hm0).and (ple (pnat 1) hm0)
  refine (ComputableInPolyTime.ite hcond hfin (pnat 0)).of_eq fun ⟨⟨K, B_load⟩, ⟨m, loadsBits⟩⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases h1 : K ≤ m <;> by_cases h2 : 1 ≤ m
  · simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte]
    rw [hinv K B_load m loadsBits K h2 h1]
    have hlt := minLoadBitsAux_lt (B_load := B_load) h2 loadsBits K h1
    have hpow := hlt.trans (nat_lt_two_pow_self m)
    have hslice : sliceBits (padBits m (minLoadBitsAux B_load m loadsBits K)) 0 m =
        padBits m (minLoadBitsAux B_load m loadsBits K) := by
      simpa using sliceBits_append_left (padBits m (minLoadBitsAux B_load m loadsBits K)) [] m
        (padBits_length m _)
    rw [hslice, natOfBits_padBits_eq hpow, ptasCountLtBin_eq_min, min_eq_left hlt.le]; simp
  · simp [h2]
  · simp [h1]
  · simp [h1]

end PackedVectorsAndMinLoad

end Papers.arxiv_2609_21523
