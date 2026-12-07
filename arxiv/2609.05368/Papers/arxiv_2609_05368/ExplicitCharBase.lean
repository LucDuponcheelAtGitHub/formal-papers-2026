module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Stamoulis, "Integrality Gap Bounds
   for the Goemans-Linial SDP on Finite Abelian Cayley Graphs", arXiv:2609.05368,
   https://arxiv.org/abs/2609.05368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# Mixed-Radix Enumeration and Integer Product-Character Arithmetic

Computable mixed-radix decoding/encoding, integer-weighted dot-product testing for product
characters, and finite-range `argmin` over natural-number costs supporting the explicit kernel
algorithm of Corollary 5.8 (`arXiv:2609.05368v1`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_05368

/-- Mixed-radix decoding of `idx : ℕ` into coordinate residues modulo `moduli`. -/
@[expose] def mixedRadixDecode : List ℕ → ℕ → List ℕ
  | [], _ => []
  | m :: ms, idx => (idx % m) :: mixedRadixDecode ms (idx / m)

/-- Mixed-radix decoding of the empty moduli list is `[]`. -/
@[simp, grind =]
theorem mixedRadixDecode_nil (idx : ℕ) : mixedRadixDecode [] idx = [] := rfl

/-- Mixed-radix decoding step on `m :: ms`. -/
@[simp, grind =]
theorem mixedRadixDecode_cons (m : ℕ) (ms : List ℕ) (idx : ℕ) :
    mixedRadixDecode (m :: ms) idx = (idx % m) :: mixedRadixDecode ms (idx / m) := rfl

/-- Mixed-radix encoding of a coordinate list `ds` modulo `moduli`. -/
@[expose] def mixedRadixEncode : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | m :: ms, d :: ds => d + m * mixedRadixEncode ms ds

/-- Length of `mixedRadixDecode moduli idx` equals `moduli.length`. -/
@[simp, grind =]
theorem length_mixedRadixDecode (moduli : List ℕ) (idx : ℕ) :
    (mixedRadixDecode moduli idx).length = moduli.length := by
  induction moduli generalizing idx with
  | nil => rfl
  | cons m ms ih => simp [mixedRadixDecode, ih]

/-- `mixedRadixDecode moduli 0` is the all-zeros list of length `moduli.length`. -/
@[simp, grind =]
theorem mixedRadixDecode_zero (moduli : List ℕ) :
    mixedRadixDecode moduli 0 = List.replicate moduli.length 0 := by
  induction moduli with
  | nil => rfl
  | cons m ms ih => simp [mixedRadixDecode, ih, List.replicate_succ]

/-- Every coordinate produced by `mixedRadixDecode` is strictly below its positive modulus. -/
theorem getD_mixedRadixDecode_lt (moduli : List ℕ) (idx j : ℕ)
    (hpos : ∀ m ∈ moduli, 0 < m) (hj : j < moduli.length) :
    (mixedRadixDecode moduli idx).getD j 0 < moduli.getD j 0 := by
  induction moduli generalizing idx j with
  | nil => simp at hj
  | cons m ms ih =>
    cases j with
    | zero =>
      simp only [mixedRadixDecode, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some]
      exact Nat.mod_lt idx (hpos m List.mem_cons_self)
    | succ j' =>
      simp only [mixedRadixDecode, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      exact ih (idx / m) j' (fun x hx ↦ hpos x (List.mem_cons_of_mem m hx)) (by simpa using hj)

/-- `mixedRadixEncode` stays strictly below `moduli.prod` on valid coordinate lists. -/
theorem mixedRadixEncode_lt_prod (moduli a : List ℕ) (hpos : ∀ m ∈ moduli, 0 < m)
    (hlen : a.length = moduli.length)
    (hlt : ∀ j < moduli.length, a.getD j 0 < moduli.getD j 0) :
    mixedRadixEncode moduli a < moduli.prod := by
  induction moduli generalizing a with
  | nil => simp [mixedRadixEncode]
  | cons m ms ih =>
    cases a with
    | nil => simp at hlen
    | cons d ds =>
      have hm : 0 < m := hpos m List.mem_cons_self
      have hd : d < m := by simpa using hlt 0 (by simp)
      have ih' := ih ds (fun x hx ↦ hpos x (List.mem_cons_of_mem m hx))
        (by simpa using hlen) (fun j hj ↦ by simpa using hlt (j + 1) (by simpa using hj))
      simp only [mixedRadixEncode, List.prod_cons]
      have hmul : d + m * mixedRadixEncode ms ds < m * (mixedRadixEncode ms ds + 1) := by
        nlinarith
      exact lt_of_lt_of_le hmul (Nat.mul_le_mul_left m ih')

/-- `mixedRadixDecode` is a left inverse to `mixedRadixEncode` on valid coordinate lists. -/
theorem mixedRadixDecode_mixedRadixEncode (moduli a : List ℕ)
    (hlen : a.length = moduli.length)
    (hlt : ∀ j < moduli.length, a.getD j 0 < moduli.getD j 0) :
    mixedRadixDecode moduli (mixedRadixEncode moduli a) = a := by
  induction moduli generalizing a with
  | nil => cases a <;> simp_all [mixedRadixDecode]
  | cons m ms ih =>
    cases a with
    | nil => simp at hlen
    | cons d ds =>
      have hd : d < m := by simpa using hlt 0 (by simp)
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le d) hd
      have ih' := ih ds (by simpa using hlen)
        (fun j hj ↦ by simpa using hlt (j + 1) (by simpa using hj))
      simp only [mixedRadixDecode, mixedRadixEncode, List.cons.injEq]
      constructor
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
      · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hd, zero_add, ih']

/-- `mixedRadixEncode` is a left inverse to `mixedRadixDecode` for `idx < moduli.prod`. -/
theorem mixedRadixEncode_mixedRadixDecode (moduli : List ℕ) (idx : ℕ)
    (hpos : ∀ m ∈ moduli, 0 < m) (hidx : idx < moduli.prod) :
    mixedRadixEncode moduli (mixedRadixDecode moduli idx) = idx := by
  induction moduli generalizing idx with
  | nil => simp_all [mixedRadixEncode]
  | cons m ms ih =>
    have hm : 0 < m := hpos m List.mem_cons_self
    have hdiv : idx / m < ms.prod := by
      rw [List.prod_cons] at hidx
      exact Nat.div_lt_of_lt_mul (mul_comm m ms.prod ▸ hidx)
    simp only [mixedRadixDecode, mixedRadixEncode]
    rw [ih (idx / m) (fun x hx ↦ hpos x (List.mem_cons_of_mem m hx)) hdiv,
      mul_comm m (idx / m), Nat.mod_add_div']

/-- Integer-weighted dot product `∑ j, a_j * x_j * (N / m_j)` testing product characters. -/
@[expose] def prodCharDot (N : ℕ) (moduli a x : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range moduli.length,
    a.getD j 0 * x.getD j 0 * (N / moduli.getD j 0)

/-- Definitional unfolding of `prodCharDot`. -/
theorem prodCharDot_def (N : ℕ) (moduli a x : List ℕ) :
    prodCharDot N moduli a x =
      ∑ j ∈ Finset.range moduli.length,
        a.getD j 0 * x.getD j 0 * (N / moduli.getD j 0) := rfl

/-- Computable Boolean test for `prodAddChar a x = 1` via `prodCharDot N moduli a x % N = 0`. -/
@[expose] def prodCharEqOneBool (N : ℕ) (moduli a x : List ℕ) : Bool :=
  decide (prodCharDot N moduli a x % N = 0)

/-- Definitional unfolding of `prodCharEqOneBool`. -/
theorem prodCharEqOneBool_def (N : ℕ) (moduli a x : List ℕ) :
    prodCharEqOneBool N moduli a x = decide (prodCharDot N moduli a x % N = 0) := rfl

/-- Computable argmin over `start, start + 1, ..., start + len - 1` minimizing `cost : ℕ → ℕ`. -/
@[expose] def argminRange (cost : ℕ → ℕ) (start len : ℕ) : ℕ :=
  (List.range len).foldl (fun best i ↦
    let cand := start + i
    if cost cand < cost best then cand else best) start

/-- Correctness specification for `argminRange`: bounds and minimality over
`[start, start + len)`. -/
theorem argminRange_spec (cost : ℕ → ℕ) (start len : ℕ) :
    start ≤ argminRange cost start len ∧
      (0 < len → argminRange cost start len < start + len) ∧
      ∀ j, start ≤ j → j < start + len → cost (argminRange cost start len) ≤ cost j := by
  have hgen : ∀ l : ℕ, 0 < l →
      let r := (List.range l).foldl (fun best i ↦
        let cand := start + i
        if cost cand < cost best then cand else best) start
      start ≤ r ∧ r < start + l ∧ ∀ j, start ≤ j → j < start + l → cost r ≤ cost j := by
    intro l hl
    induction l with
    | zero => omega
    | succ l ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases l with
      | zero =>
        simp only [List.range_zero, List.foldl_nil, add_zero, lt_self_iff_false, ↓reduceIte]
        refine ⟨le_rfl, Nat.lt_succ_self start, fun j hj1 hj2 ↦ ?_⟩
        have : j = start := by omega
        subst this; exact le_rfl
      | succ l' =>
        obtain ⟨r1, r2, r3⟩ := ih (Nat.zero_lt_succ l')
        set prev := (List.range (l' + 1)).foldl (fun best i ↦
          let cand := start + i
          if cost cand < cost best then cand else best) start
        dsimp only
        split_ifs with hlt
        · refine ⟨by omega, by omega, fun j hj1 hj2 ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hjlt | rfl
          · exact le_trans hlt.le (r3 j hj1 hjlt)
          · exact le_rfl
        · refine ⟨r1, by omega, fun j hj1 hj2 ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hjlt | rfl
          · exact r3 j hj1 hjlt
          · exact Nat.not_lt.mp hlt
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · exact ⟨le_rfl, fun h ↦ by omega, fun j hj1 hj2 ↦ by omega⟩
  · obtain ⟨h1, h2, h3⟩ := hgen len hpos
    exact ⟨h1, fun _ ↦ h2, h3⟩

end Papers.arxiv_2609_05368
