module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, Roxana Smarandache, David G.
   M. Mitchell, "Quantum LDPC Codes from Polynomial Minors", arXiv:2610.19459 (v1),
   https://arxiv.org/abs/2610.19459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19459.CSSMinors
public import Papers.arxiv_2610_19459.ResidueAndMultiplier

import Mathlib.Algebra.Field.ZMod

/-!
# Bitmask Polynomial Arithmetic and Circulant Verification Helpers

This module provides computable bitmask representations (`bpoly`, `bmul`, `bpopCount`, `bremModN`,
`btranspose`, `bword3`) and algebraic verification lemmas over `(ZMod 2)[X]` and `PolyQuotRing N`
for concrete polynomial minor codes (`shiftedTwoByThreeHX`, `shiftedTwoByThreeHZ`) in Nourozi,
Smarandache, and Mitchell, *Quantum LDPC Codes from Polynomial Minors* (`arXiv:2610.19459v1`).

## Main declarations

* `Papers.arxiv_2610_19459.shiftedTwoByThreeHX` &
  `Papers.arxiv_2610_19459.shiftedTwoByThreeHZ`: concrete shifted `2 × 3` polynomial
  parity-check matrices over `PolyQuotRing N` (Eqs. (10)–(11)).
* `Papers.arxiv_2610_19459.bpoly`, `Papers.arxiv_2610_19459.bmul`,
  `Papers.arxiv_2610_19459.bpopCount`, `Papers.arxiv_2610_19459.bremModN`, &
  `Papers.arxiv_2610_19459.btranspose`: bitmask encoding of binary polynomials, carryless
  multiplication, Hamming weight, cyclic remainder modulo `X^N + 1`, and polynomial transposition.
* `Papers.arxiv_2610_19459.gcd2_eq_bpoly`, `Papers.arxiv_2610_19459.gcd3_eq_bpoly`, &
  `Papers.arxiv_2610_19459.gcd4_eq_bpoly`: Bézout-certificate verification of greatest common
  divisors in `(ZMod 2)[X]`.
* `Papers.arxiv_2610_19459.bword3`, `Papers.arxiv_2610_19459.mem_checkedBy_oneRow_iff`,
  `Papers.arxiv_2610_19459.mem_checkedBy_twoRow_iff`, &
  `Papers.arxiv_2610_19459.notMem_checkedBy_weight_two_of_cyclic_distinct`: three-block
  circulant kernel, row-space, and minimum-distance helper lemmas.

## Source correspondence

* `Minors-Code-latest.tex` (`arXiv:2610.19459v1`), Sections II,
  III, and IV: Eqs. (10)–(11).
-/

public section

open Polynomial Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2610_19459

/-! ### 1. Shifted `2 × 3` polynomial parity-check matrices -/

/-- The `2 × 3` shifted polynomial parity-check matrix `H_X` (Eq. (10)) over `R_N`:
`[[aᵀ, bᵀ, cᵀ], [(X^t c)ᵀ, aᵀ, bᵀ]]`. -/
@[expose] noncomputable def shiftedTwoByThreeHX (N : ℕ) (t : ℕ)
    (a b c : (ZMod 2)[X]) : Matrix (Fin 2) (Fin 3) (PolyQuotRing N) :=
  !![polyTranspose N (polyQuotMk N a),
     polyTranspose N (polyQuotMk N b),
     polyTranspose N (polyQuotMk N c);
     polyTranspose N (polyQuotMk N (X ^ t * c)),
     polyTranspose N (polyQuotMk N a),
     polyTranspose N (polyQuotMk N b)]

/-- The `1 × 3` shifted minor parity-check matrix `H_Z` (Eq. (11)) scaled by `q` over
`R_N`: `[q Δ₁, q Δ₂, q Δ₃]`. -/
@[expose] noncomputable def shiftedTwoByThreeHZ (N : ℕ) (t : ℕ)
    (q a b c : (ZMod 2)[X]) : Matrix (Fin 1) (Fin 3) (PolyQuotRing N) :=
  Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦
    polyQuotMk N q *
      polyQuotMk N (match j with
        | 0 => shiftMinor1 a b c
        | 1 => shiftMinor2 t a b c
        | 2 => shiftMinor3 t a b c)

/-- Entrywise evaluation of `shiftedTwoByThreeHX`. -/
@[simp]
theorem shiftedTwoByThreeHX_apply (N : ℕ) (t : ℕ)
    (a b c : (ZMod 2)[X]) (i : Fin 2) (j : Fin 3) :
    shiftedTwoByThreeHX N t a b c i j =
      if i = 0 then
        if j = 0 then polyTranspose N (polyQuotMk N a)
        else if j = 1 then polyTranspose N (polyQuotMk N b)
        else polyTranspose N (polyQuotMk N c)
      else
        if j = 0 then polyTranspose N (polyQuotMk N (X ^ t * c))
        else if j = 1 then polyTranspose N (polyQuotMk N a)
        else polyTranspose N (polyQuotMk N b) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise evaluation of `shiftedTwoByThreeHZ`. -/
@[simp]
theorem shiftedTwoByThreeHZ_apply (N : ℕ) (t : ℕ)
    (q a b c : (ZMod 2)[X]) (i : Fin 1) (j : Fin 3) :
    shiftedTwoByThreeHZ N t q a b c i j =
      polyQuotMk N q *
        polyQuotMk N (match j with
          | 0 => shiftMinor1 a b c
          | 1 => shiftMinor2 t a b c
          | 2 => shiftMinor3 t a b c) := rfl

/-! ### 2. Bitmask polynomial encoding and arithmetic -/

/-- Decode a natural-number bitmask `m` into the polynomial `∑ i, (m.testBit i) X^i` over
`ZMod 2`. -/
noncomputable def bpoly : ℕ → (ZMod 2)[X]
  | 0 => 0
  | n + 1 => (if (n + 1) % 2 = 1 then 1 else 0) + X * bpoly ((n + 1) / 2)

/-- `bpoly 0 = 0`. -/
theorem bpoly_zero : bpoly 0 = 0 := by simp [bpoly]

/-- One-step binary recurrence for `bpoly m` when `m ≠ 0`. -/
theorem bpoly_step {m : ℕ} (hm : m ≠ 0) :
    bpoly m = (if m % 2 = 1 then 1 else 0) + X * bpoly (m / 2) := by
  cases m with
  | zero => exact absurd rfl hm
  | succ n => simp only [bpoly]

/-- Coefficient `i` of `bpoly m` is `1` iff bit `i` of `m` is `true`. -/
theorem bpoly_coeff (m i : ℕ) : (bpoly m).coeff i = if m.testBit i then 1 else 0 := by
  induction i generalizing m with
  | zero =>
    cases m with
    | zero => simp [bpoly_zero]
    | succ n =>
      rw [bpoly_step (Nat.succ_ne_zero n), Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
        add_zero, Nat.testBit_zero]
      by_cases hmod : (n + 1) % 2 = 1 <;> simp [hmod]
  | succ k ih =>
    cases m with
    | zero => simp [bpoly_zero]
    | succ n =>
      rw [bpoly_step (Nat.succ_ne_zero n), Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Nat.testBit_succ, ih]
      by_cases hmod : (n + 1) % 2 = 1 <;> simp [hmod, Polynomial.coeff_one]

/-- `bpoly` is injective on natural numbers. -/
theorem bpoly_eq_iff (m₁ m₂ : ℕ) : bpoly m₁ = bpoly m₂ ↔ m₁ = m₂ := by
  refine ⟨fun h ↦ Nat.eq_of_testBit_eq fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff i) h
  simp only [bpoly_coeff] at hc
  by_cases h1 : m₁.testBit i <;> by_cases h2 : m₂.testBit i <;> simp_all

/-- `bpoly m = 0` iff `m = 0`. -/
theorem bpoly_eq_zero_iff (m : ℕ) : bpoly m = 0 ↔ m = 0 := by
  rw [← bpoly_zero]
  exact bpoly_eq_iff m 0

/-- Bitwise XOR corresponds to addition in `(ZMod 2)[X]`. -/
theorem bpoly_xor (m₁ m₂ : ℕ) : bpoly (m₁ ^^^ m₂) = bpoly m₁ + bpoly m₂ := by
  ext i
  simp only [bpoly_coeff, Polynomial.coeff_add, Nat.testBit_xor]
  rcases m₁.testBit i with _ | _ <;> rcases m₂.testBit i with _ | _ <;> decide

/-- Left shift by `k` bits corresponds to multiplication by `X ^ k`. -/
theorem bpoly_shiftLeft (m k : ℕ) : bpoly (m <<< k) = X ^ k * bpoly m := by
  ext i
  simp only [bpoly_coeff, Nat.testBit_shiftLeft, Polynomial.coeff_X_pow_mul']
  by_cases hki : k ≤ i <;> simp [hki]

/-- `bpoly 1 = 1`. -/
theorem bpoly_one : bpoly 1 = 1 := by
  rw [bpoly_step (by decide)]
  simp [bpoly_zero]

/-- `bpoly (1 <<< k) = X ^ k`. -/
theorem bpoly_one_shiftLeft (k : ℕ) : bpoly (1 <<< k) = (X : (ZMod 2)[X]) ^ k := by
  rw [bpoly_shiftLeft, bpoly_one, mul_one]

/-- `k`-step bounded carryless multiplication of bitmasks over `𝔽₂`. -/
@[expose] def bmulAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b => (if a % 2 = 1 then b else 0) ^^^ (bmulAux k (a / 2) b <<< 1)

/-- Carryless multiplication of binary polynomial bitmasks over `𝔽₂`. -/
@[expose] def bmul (a b : ℕ) : ℕ := bmulAux (a.log2 + 1) a b

private lemma bmulAux_zero_left : ∀ (k b : ℕ), bmulAux k 0 b = 0
  | 0, _ => rfl
  | k + 1, b => by simp [bmulAux, bmulAux_zero_left k b]

private lemma bpoly_mulAux : ∀ (k a b : ℕ), a < 2 ^ k →
    bpoly (bmulAux k a b) = bpoly a * bpoly b
  | 0, a, b, ha => by
    have ha0 : a = 0 := by omega
    subst ha0
    simp [bmulAux, bpoly_zero]
  | k + 1, a, b, ha => by
    by_cases ha0 : a = 0
    · subst ha0
      simp [bmulAux, bmulAux_zero_left, bpoly_zero]
    · have ha2 : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
      rw [bmulAux, bpoly_xor, bpoly_shiftLeft, pow_one, bpoly_mulAux k (a / 2) b ha2,
        bpoly_step ha0]
      by_cases hmod : a % 2 = 1
      · simp only [hmod, ↓reduceIte]; ring
      · simp only [hmod, ↓reduceIte, bpoly_zero, zero_add]; ring

private lemma lt_two_pow_log2_succ (m : ℕ) : m < 2 ^ (m.log2 + 1) := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.log2_def]
    split_ifs with h2
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have ih' := ih (n / 2) hlt
      rw [pow_succ']
      omega
    · rw [zero_add, pow_one]
      omega

private lemma two_pow_log2_le {m : ℕ} (hm : m ≠ 0) : 2 ^ m.log2 ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.log2_def]
    split_ifs with h2
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have hne : n / 2 ≠ 0 := by omega
      have ih' := ih (n / 2) hlt hne
      rw [pow_succ']
      omega
    · rw [pow_zero]
      omega

private lemma testBit_eq_false_of_lt {m i : ℕ} (h : m < 2 ^ i) : m.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, Nat.div_eq_of_lt h]
  omega

/-- Carryless bitmask multiplication `bmul a b` represents polynomial multiplication
`bpoly a * bpoly b`. -/
theorem bpoly_mul (a b : ℕ) : bpoly (bmul a b) = bpoly a * bpoly b :=
  bpoly_mulAux (a.log2 + 1) a b (lt_two_pow_log2_succ a)

private lemma testBit_log2_self {m : ℕ} (hm : m ≠ 0) : m.testBit m.log2 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have hle : 2 ^ m.log2 ≤ m := two_pow_log2_le hm
  have hlt : m < 2 ^ (m.log2 + 1) := lt_two_pow_log2_succ m
  have hlt2 : m < 2 * 2 ^ m.log2 := by rw [mul_comm, ← pow_succ]; exact hlt
  have hdiv1 : 1 ≤ m / 2 ^ m.log2 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
  have hdiv2 : m / 2 ^ m.log2 < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hlt2
  omega

/-- For nonzero `m`, the polynomial degree `(bpoly m).natDegree` equals `m.log2`. -/
theorem natDegree_bpoly {m : ℕ} (hm : m ≠ 0) : (bpoly m).natDegree = m.log2 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have hlt : m < 2 ^ i := lt_of_lt_of_le (lt_two_pow_log2_succ m)
      (Nat.pow_le_pow_right (by decide) hi)
    rw [bpoly_coeff, testBit_eq_false_of_lt hlt]
    rfl
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [bpoly_coeff, testBit_log2_self hm]
    decide

/-- If `0 < N` and `m < 2 ^ N`, then `(bpoly m).natDegree < N`. -/
theorem natDegree_bpoly_lt_of_lt {N m : ℕ} (hN : 0 < N) (hm : m < 2 ^ N) :
    (bpoly m).natDegree < N := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [bpoly_zero, hN]
  · rw [natDegree_bpoly hm0]
    by_contra hge
    have hle : 2 ^ N ≤ m := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (two_pow_log2_le hm0)
    omega

/-! ### 3. Bitmask reduction modulo `X^N + 1`, transposition, and Hamming weight -/

/-- Single bit-reduction step replacing `X^{k + N}` by `X^k` when bit `k + N` is set. -/
@[expose] def bremBit (N acc k : ℕ) : ℕ :=
  if acc.testBit (k + N) then acc ^^^ (1 <<< (k + N)) ^^^ (1 <<< k) else acc

/-- Definitional unfolding of `bremBit`. -/
theorem bremBit_def (N acc k : ℕ) :
    bremBit N acc k =
      if acc.testBit (k + N) then acc ^^^ (1 <<< (k + N)) ^^^ (1 <<< k) else acc := rfl

/-- Iterative bit-reduction from bit `k + N` down to bit `N`. -/
@[expose] def bremAux (N : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => bremBit N acc 0
  | k + 1, acc => bremAux N k (bremBit N acc (k + 1))

/-- Reduce a bitmask `m` modulo `X^N + 1` in `PolyQuotRing N`. -/
@[expose] def bremModN (N m : ℕ) : ℕ := bremAux N N m

private lemma polyQuotMk_bremBit (N acc k : ℕ) :
    polyQuotMk N (bpoly (bremBit N acc k)) = polyQuotMk N (bpoly acc) := by
  unfold bremBit
  split_ifs with hbit
  · rw [bpoly_xor, bpoly_xor, bpoly_one_shiftLeft, bpoly_one_shiftLeft, map_add, map_add]
    have hmod : polyQuotMk N (X ^ (k + N) + X ^ k) = 0 := by
      rw [← map_zero (polyQuotMk N), polyQuotMk_eq_iff, sub_zero]
      refine ⟨X ^ k, ?_⟩
      rw [polyModulus_def, pow_add]; ring
    rw [add_assoc (polyQuotMk N (bpoly acc)), ← map_add, hmod, add_zero]
  · rfl

private lemma polyQuotMk_bremAux (N : ℕ) :
    ∀ k acc : ℕ, polyQuotMk N (bpoly (bremAux N k acc)) = polyQuotMk N (bpoly acc)
  | 0, acc => polyQuotMk_bremBit N acc 0
  | k + 1, acc => by rw [bremAux, polyQuotMk_bremAux N k, polyQuotMk_bremBit]

/-- `bremModN N m` represents the same residue class in `PolyQuotRing N` as `m`. -/
theorem polyQuotMk_bremModN (N m : ℕ) :
    polyQuotMk N (bpoly (bremModN N m)) = polyQuotMk N (bpoly m) := polyQuotMk_bremAux N N m

/-- For `m < 2 ^ N`, `polyRep N (polyQuotMk N (bpoly m)) = bpoly m`. -/
theorem polyRep_mk_bpoly {N m : ℕ} [NeZero N] (hm : m < 2 ^ N) :
    polyRep N (polyQuotMk N (bpoly m)) = bpoly m :=
  polyRep_mk_of_natDegree_lt (natDegree_bpoly_lt_of_lt (NeZero.pos N) hm)

private lemma coeff_finset_sum_zmod2 {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

private lemma bpoly_eq_sum_range {N m : ℕ} (hm : m < 2 ^ N) :
    bpoly m = ∑ i ∈ Finset.range N, if m.testBit i then (X : (ZMod 2)[X]) ^ i else 0 := by
  ext d
  rw [bpoly_coeff, coeff_finset_sum_zmod2]
  by_cases hdN : d < N
  · rw [Finset.sum_eq_single d]
    · by_cases hbit : m.testBit d <;> simp [hbit]
    · intro i _ hid
      by_cases hbit : m.testBit i
      · simp only [hbit, ↓reduceIte, Polynomial.coeff_X_pow, Ne.symm hid]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte, Polynomial.coeff_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr hdN) hmem
  · have hfalse : m.testBit d = false :=
      testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    by_cases hbit : m.testBit i
    · simp only [hbit, ↓reduceIte, Polynomial.coeff_X_pow]
      split_ifs with hdi
      · omega
      · rfl
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte, Polynomial.coeff_zero]

/-- Single bit transposition step mapping bit `i` to bit `(N - i) % N`. -/
@[expose] def btransposeStep (N m acc i : ℕ) : ℕ :=
  if m.testBit i then acc ^^^ (1 <<< ((N - i) % N)) else acc

/-- Definitional unfolding of `btransposeStep`. -/
theorem btransposeStep_def (N m acc i : ℕ) :
    btransposeStep N m acc i =
      if m.testBit i then acc ^^^ (1 <<< ((N - i) % N)) else acc := rfl

/-- Bitmask representation of polynomial transposition `aᵀ(x) = a(x⁻¹) mod (X^N + 1)`. -/
@[expose] def btranspose (N m : ℕ) : ℕ := (List.range N).foldl (btransposeStep N m) 0

private lemma polyQuotMk_foldl_btransposeStep (N m init : ℕ) (L : List ℕ) :
    polyQuotMk N (bpoly (L.foldl (btransposeStep N m) init)) =
      polyQuotMk N (bpoly init) +
        (L.map fun i ↦ if m.testBit i then polyQuotMk N (X ^ ((N - i) % N)) else 0).sum := by
  induction L generalizing init with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    unfold btransposeStep
    split_ifs with hbit
    · rw [bpoly_xor, bpoly_one_shiftLeft, map_add]; ring
    · simp

private lemma sum_list_range_eq_finset {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, ih, Finset.sum_range_succ]

/-- `polyTranspose N` on `polyQuotMk N (bpoly m)` (`m < 2 ^ N`) equals
`polyQuotMk N (bpoly (btranspose N m))`. -/
theorem polyTranspose_mk_bpoly {N m : ℕ} [NeZero N] (hm : m < 2 ^ N) :
    polyTranspose N (polyQuotMk N (bpoly m)) = polyQuotMk N (bpoly (btranspose N m)) := by
  rw [btranspose, polyQuotMk_foldl_btransposeStep, bpoly_zero, map_zero, zero_add,
    bpoly_eq_sum_range hm, map_sum, map_sum, sum_list_range_eq_finset]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i < N := Finset.mem_range.mp hi
  split_ifs with hbit
  · rw [polyTranspose_X_pow, polyQuotMk_X_pow_mod]
    congr 2
    by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [Nat.mod_eq_of_lt (by omega : N - i < N)]
      cases N with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ k =>
        cases i with
        | zero => contradiction
        | succ s =>
          have heq : (k + 1 - 1) * (s + 1) = (k + 1) * s + (k + 1 - (s + 1)) := by
            simp only [Nat.add_sub_cancel]; ring_nf; omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k + 1 - (s + 1) < k + 1)]
  · simp

/-- Bit population count (Hamming weight) of a natural number bitmask. -/
@[expose] def bpopCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + bpopCount ((n + 1) / 2)

private lemma bpopCount_zero : bpopCount 0 = 0 := by simp [bpopCount]

private lemma bpopCount_succ (m : ℕ) :
    bpopCount (m + 1) = (m + 1) % 2 + bpopCount ((m + 1) / 2) := by
  simp only [bpopCount]

private lemma card_filter_testBit_eq_bpopCount :
    ∀ (N m : ℕ), m < 2 ^ N →
      (Finset.univ.filter fun i : Fin N ↦ m.testBit (i : ℕ) = true).card = bpopCount m
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp [bpopCount_zero]
  | k + 1, m, hm => by
    have hsplit : (Finset.univ.filter fun i : Fin (k + 1) ↦ m.testBit (i : ℕ) = true).card =
        (if m.testBit 0 = true then 1 else 0) +
          (Finset.univ.filter fun i : Fin k ↦ (m / 2).testBit (i : ℕ) = true).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
      rfl
    have hm2 : m / 2 < 2 ^ k := by rw [pow_succ'] at hm; omega
    rw [hsplit, card_filter_testBit_eq_bpopCount k (m / 2) hm2]
    cases m with
    | zero => simp [bpopCount_zero]
    | succ n =>
      rw [bpopCount_succ, Nat.testBit_zero]
      by_cases hmod : (n + 1) % 2 = 1
      · simp [hmod]
      · have hmod0 : (n + 1) % 2 = 0 := by omega
        simp [hmod0]

/-- Hamming weight of `TauCeti.polyToCodeword N (bpoly m)` equals `bpopCount m` for `m < 2 ^ N`. -/
theorem hammingNorm_polyToCodeword_bpoly {N m : ℕ} (hm : m < 2 ^ N) :
    hammingNorm (TauCeti.polyToCodeword N (bpoly m)) = bpopCount m := by
  rw [hammingNorm]
  have hfilter : (Finset.univ.filter fun i : Fin N ↦ TauCeti.polyToCodeword N (bpoly m) i ≠ 0) =
      (Finset.univ.filter fun i : Fin N ↦ m.testBit (i : ℕ) = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TauCeti.polyToCodeword_apply,
      bpoly_coeff]
    by_cases hb : m.testBit (i : ℕ) <;> simp [hb]
  rw [hfilter, card_filter_testBit_eq_bpopCount N m hm]

/-! ### 4. Bézout-certificate GCD lemmas over `(ZMod 2)[X]` -/

/-- Verify `gcd(bpoly a, bpoly b) = bpoly g` from quotient and Bézout bitmasks. -/
theorem gcd2_eq_bpoly {a b g qa qb ua ub : ℕ}
    (hqa : bmul g qa = a) (hqb : bmul g qb = b) (hbez : bmul ua a ^^^ bmul ub b = g) :
    EuclideanDomain.gcd (bpoly a) (bpoly b) = bpoly g := by
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · have hbez' : bpoly ua * bpoly a + bpoly ub * bpoly b = bpoly g := by
      rw [← bpoly_mul, ← bpoly_mul, ← bpoly_xor, hbez]
    rw [← hbez']
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
  · exact EuclideanDomain.dvd_gcd
      ⟨bpoly qa, by rw [← bpoly_mul, hqa]⟩ ⟨bpoly qb, by rw [← bpoly_mul, hqb]⟩

/-- Verify `gcd(bpoly a, gcd(bpoly b, bpoly c)) = bpoly g` from quotient and Bézout bitmasks. -/
theorem gcd3_eq_bpoly {a b c g qa qb qc ua ub uc : ℕ}
    (hqa : bmul g qa = a) (hqb : bmul g qb = b) (hqc : bmul g qc = c)
    (hbez : bmul ua a ^^^ bmul ub b ^^^ bmul uc c = g) :
    EuclideanDomain.gcd (bpoly a) (EuclideanDomain.gcd (bpoly b) (bpoly c)) = bpoly g := by
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · have hbez' : bpoly ua * bpoly a + bpoly ub * bpoly b + bpoly uc * bpoly c = bpoly g := by
      rw [← bpoly_mul, ← bpoly_mul, ← bpoly_mul, ← bpoly_xor, ← bpoly_xor, hbez]
    rw [← hbez']
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right
        (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)) _))
      (dvd_mul_of_dvd_right
        (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)) _)
  · exact EuclideanDomain.dvd_gcd ⟨bpoly qa, by rw [← bpoly_mul, hqa]⟩
      (EuclideanDomain.dvd_gcd ⟨bpoly qb, by rw [← bpoly_mul, hqb]⟩
        ⟨bpoly qc, by rw [← bpoly_mul, hqc]⟩)

/-- Verify `gcd(bpoly a, gcd(bpoly b, gcd(bpoly c, bpoly m))) = bpoly g` from bitmasks. -/
theorem gcd4_eq_bpoly {a b c m g qa qb qc qm ua ub uc um : ℕ}
    (hqa : bmul g qa = a) (hqb : bmul g qb = b) (hqc : bmul g qc = c) (hqm : bmul g qm = m)
    (hbez : bmul ua a ^^^ bmul ub b ^^^ bmul uc c ^^^ bmul um m = g) :
    EuclideanDomain.gcd (bpoly a)
      (EuclideanDomain.gcd (bpoly b) (EuclideanDomain.gcd (bpoly c) (bpoly m))) = bpoly g := by
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · have hbez' : bpoly ua * bpoly a + bpoly ub * bpoly b + bpoly uc * bpoly c +
        bpoly um * bpoly m = bpoly g := by
      rw [← bpoly_mul, ← bpoly_mul, ← bpoly_mul, ← bpoly_mul,
        ← bpoly_xor, ← bpoly_xor, ← bpoly_xor, hbez]
    rw [← hbez']
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right
        (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)) _))
      (dvd_mul_of_dvd_right (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
        (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))) _))
      (dvd_mul_of_dvd_right (dvd_trans (EuclideanDomain.gcd_dvd_right _ _)
        (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))) _)
  · exact EuclideanDomain.dvd_gcd ⟨bpoly qa, by rw [← bpoly_mul, hqa]⟩
      (EuclideanDomain.dvd_gcd ⟨bpoly qb, by rw [← bpoly_mul, hqb]⟩
        (EuclideanDomain.dvd_gcd ⟨bpoly qc, by rw [← bpoly_mul, hqc]⟩
          ⟨bpoly qm, by rw [← bpoly_mul, hqm]⟩))

/-- Reducing the first argument modulo `M` preserves `gcd · M`. -/
theorem gcd_modByMonic_right (p M : (ZMod 2)[X]) :
    EuclideanDomain.gcd (p %ₘ M) M = EuclideanDomain.gcd p M := by
  have hdiv : p = p %ₘ M + M * (p /ₘ M) := (Polynomial.modByMonic_add_div p M).symm
  refine eq_of_dvd_of_dvd_zmod2 ?_ ?_
  · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
    conv_rhs => rw [hdiv]
    exact dvd_add (EuclideanDomain.gcd_dvd_left (p %ₘ M) M)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right (p %ₘ M) M) _)
  · refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
    have hsub : p %ₘ M = p - M * (p /ₘ M) := eq_sub_of_add_eq (Polynomial.modByMonic_add_div p M)
    rw [hsub]
    exact dvd_sub (EuclideanDomain.gcd_dvd_left p M)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right p M) _)

/-- `bpoly ((1 <<< N) ^^^ 1) = polyModulus N`. -/
theorem bpoly_polyModulus (N : ℕ) : bpoly ((1 <<< N) ^^^ 1) = polyModulus N := by
  rw [bpoly_xor, bpoly_one_shiftLeft, bpoly_one, polyModulus_def]

/-! ### 5. Three-block binary vectors and circulant check/row-space lemmas -/

/-- Three-block binary vector of length `3 N` encoded by three `N`-bit masks `(w0, w1, w2)`. -/
noncomputable def bword3 (N : ℕ) [NeZero N] (w0 w1 w2 : ℕ) : Fin 3 × Fin N → ZMod 2 :=
  fun ⟨j, c⟩ ↦ polyQuotEquivCodeword N (polyQuotMk N (bpoly (match j with
    | 0 => w0 | 1 => w1 | 2 => w2))) c

/-- Extracting block `j` of `bword3 N w0 w1 w2` in `PolyQuotRing N`. -/
theorem bword3_poly (N : ℕ) [NeZero N] (w0 w1 w2 : ℕ) (j : Fin 3) :
    (polyQuotEquivCodeword N).symm (fun c ↦ bword3 N w0 w1 w2 (j, c)) =
      polyQuotMk N (bpoly (match j with | 0 => w0 | 1 => w1 | 2 => w2)) :=
  (polyQuotEquivCodeword N).symm_apply_apply _

/-- The all-ones vector of length `3 N` equals `bword3 N ones ones ones` when
`ones = 2 ^ N - 1`. -/
theorem bword3_allOnes (N : ℕ) [NeZero N] {ones : ℕ} (hones : ones = 2 ^ N - 1) :
    (fun _ : Fin 3 × Fin N ↦ (1 : ZMod 2)) = bword3 N ones ones ones := by
  have hlt : ones < 2 ^ N := by rw [hones]; exact Nat.sub_lt (Nat.two_pow_pos N) (by decide)
  ext ⟨j, c⟩
  have htb : ones.testBit (c : ℕ) = true := by
    rw [hones, Nat.testBit_two_pow_sub_one]; exact decide_eq_true c.2
  fin_cases j <;>
    · change (1 : ZMod 2) = (polyRep N (polyQuotMk N (bpoly ones))).coeff (c : ℕ)
      rw [polyRep_mk_bpoly hlt, bpoly_coeff, htb]; rfl

private lemma hammingNorm_prod_fin3 (N : ℕ) (f : Fin 3 × Fin N → ZMod 2) :
    hammingNorm f = hammingNorm (fun c ↦ f (0, c)) + hammingNorm (fun c ↦ f (1, c)) +
      hammingNorm (fun c ↦ f (2, c)) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]

/-- Hamming weight of `bword3 N w0 w1 w2` is `bpopCount w0 + bpopCount w1 + bpopCount w2`. -/
theorem hammingNorm_bword3 {N w0 w1 w2 : ℕ} [NeZero N]
    (hw0 : w0 < 2 ^ N) (hw1 : w1 < 2 ^ N) (hw2 : w2 < 2 ^ N) :
    hammingNorm (bword3 N w0 w1 w2) = bpopCount w0 + bpopCount w1 + bpopCount w2 := by
  rw [hammingNorm_prod_fin3]
  have hb : ∀ w : ℕ, w < 2 ^ N →
      hammingNorm (fun c : Fin N ↦ polyQuotEquivCodeword N (polyQuotMk N (bpoly w)) c) =
        bpopCount w := by
    intro w hw
    have heq : (fun c : Fin N ↦ polyQuotEquivCodeword N (polyQuotMk N (bpoly w)) c) =
        TauCeti.polyToCodeword N (bpoly w) := by
      ext c
      change TauCeti.polyToCodeword N (polyRep N (polyQuotMk N (bpoly w))) c = _
      rw [polyRep_mk_bpoly hw]
    rw [heq, hammingNorm_polyToCodeword_bpoly hw]
  simp only [bword3]
  rw [hb w0 hw0, hb w1 hw1, hb w2 hw2]

/-- Binary dot product of `bword3 N u0 u1 u2` and `bword3 N w0 w1 w2` via bitwise AND. -/
theorem dotProduct_bword3 {N u0 u1 u2 w0 w1 w2 : ℕ} [NeZero N]
    (hu0 : u0 < 2 ^ N) (hu1 : u1 < 2 ^ N) (hu2 : u2 < 2 ^ N)
    (hw0 : w0 < 2 ^ N) (hw1 : w1 < 2 ^ N) (hw2 : w2 < 2 ^ N) :
    dotProduct (bword3 N u0 u1 u2) (bword3 N w0 w1 w2) =
      (((bpopCount (u0 &&& w0) + bpopCount (u1 &&& w1) + bpopCount (u2 &&& w2) : ℕ) : ZMod 2)) := by
  have hblock : ∀ u w : ℕ, u < 2 ^ N → w < 2 ^ N →
      (∑ c : Fin N, polyQuotEquivCodeword N (polyQuotMk N (bpoly u)) c *
        polyQuotEquivCodeword N (polyQuotMk N (bpoly w)) c) =
        (((bpopCount (u &&& w) : ℕ) : ZMod 2)) := by
    intro u w hu hw
    have huw : (u &&& w) < 2 ^ N := lt_of_le_of_lt Nat.and_le_left hu
    rw [← card_filter_testBit_eq_bpopCount N (u &&& w) huw, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change (polyRep N (polyQuotMk N (bpoly u))).coeff (c : ℕ) *
      (polyRep N (polyQuotMk N (bpoly w))).coeff (c : ℕ) = _
    rw [polyRep_mk_bpoly hu, polyRep_mk_bpoly hw, bpoly_coeff, bpoly_coeff, Nat.testBit_and]
    by_cases h1 : u.testBit (c : ℕ) <;> by_cases h2 : w.testBit (c : ℕ) <;> simp [h1, h2]
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [bword3, Nat.cast_add]
  rw [hblock u0 w0 hu0 hw0, hblock u1 w1 hu1 hw1, hblock u2 w2 hu2 hw2]

private lemma polyCirculant_mulVec_eq (N : ℕ) [NeZero N] (a : PolyQuotRing N)
    (v : Fin N → ZMod 2) :
    polyCirculant N a *ᵥ v =
      polyQuotEquivCodeword N ((polyQuotEquivCodeword N).symm v * polyTranspose N a) := by
  let r := (polyQuotEquivCodeword N).symm v
  have hv : v = polyQuotEquivCodeword N r := ((polyQuotEquivCodeword N).apply_symm_apply v).symm
  ext c
  rw [hv, Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply]
  have h1 : (∑ k : Fin N, polyCirculant N a c k * polyQuotEquivCodeword N r k) =
      (polyCirculant N r * polyCirculant N (polyTranspose N a)) 0 c := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h0k := congrFun (polyCirculant_row_zero N r) k
    rw [Matrix.row_apply] at h0k
    rw [h0k, polyCirculant_polyTranspose, Matrix.transpose_apply, mul_comm]
    rfl
  rw [h1, ← polyCirculantHom_apply, ← polyCirculantHom_apply, ← map_mul, polyCirculantHom_apply]
  have h0c := congrFun (polyCirculant_row_zero N (r * polyTranspose N a)) c
  rw [Matrix.row_apply] at h0c
  exact h0c.trans (congrArg (fun x ↦ polyQuotEquivCodeword N (x * polyTranspose N a) c)
    ((polyQuotEquivCodeword N).symm_apply_apply r).symm)

/-- Kernel membership criterion for a `1 × 3` polynomial matrix `[z0, z1, z2]` over `R_N`. -/
theorem mem_checkedBy_oneRow_iff (N : ℕ) [NeZero N] (z0 z1 z2 : PolyQuotRing N)
    (u : Fin 3 × Fin N → ZMod 2) :
    u ∈ (blockCirculant N (Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦
      match j with | 0 => z0 | 1 => z1 | 2 => z2)).checkedBy ↔
      (polyQuotEquivCodeword N).symm (fun c ↦ u (0, c)) * polyTranspose N z0 +
        (polyQuotEquivCodeword N).symm (fun c ↦ u (1, c)) * polyTranspose N z1 +
        (polyQuotEquivCodeword N).symm (fun c ↦ u (2, c)) * polyTranspose N z2 = 0 := by
  rw [Matrix.mem_checkedBy_iff]
  constructor
  · intro h
    apply (polyQuotEquivCodeword N).injective
    rw [map_add, map_add, map_zero]
    ext r
    have hr := congrFun h (0, r)
    rw [Matrix.mulVec_apply, dotProduct, Pi.zero_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three] at hr
    simp only [Matrix.row_apply, blockCirculant_apply, Matrix.of_apply] at hr
    rw [← polyCirculant_mulVec_eq, ← polyCirculant_mulVec_eq, ← polyCirculant_mulVec_eq]
    exact hr
  · intro h
    ext ⟨_, r⟩
    rw [Matrix.mulVec_apply, dotProduct, Pi.zero_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Matrix.row_apply, blockCirculant_apply, Matrix.of_apply]
    have h0 := congrFun (congrArg (polyQuotEquivCodeword N) h) r
    rw [map_add, map_add, map_zero, Pi.add_apply, Pi.add_apply, Pi.zero_apply,
      ← polyCirculant_mulVec_eq, ← polyCirculant_mulVec_eq, ← polyCirculant_mulVec_eq] at h0
    exact h0

/-- Kernel membership criterion for a `2 × 3` polynomial matrix `H` over `R_N`. -/
theorem mem_checkedBy_twoRow_iff (N : ℕ) [NeZero N]
    (H : Matrix (Fin 2) (Fin 3) (PolyQuotRing N)) (u : Fin 3 × Fin N → ZMod 2) :
    u ∈ (blockCirculant N H).checkedBy ↔
      ((polyQuotEquivCodeword N).symm (fun c ↦ u (0, c)) * polyTranspose N (H 0 0) +
       (polyQuotEquivCodeword N).symm (fun c ↦ u (1, c)) * polyTranspose N (H 0 1) +
       (polyQuotEquivCodeword N).symm (fun c ↦ u (2, c)) * polyTranspose N (H 0 2) = 0) ∧
      ((polyQuotEquivCodeword N).symm (fun c ↦ u (0, c)) * polyTranspose N (H 1 0) +
       (polyQuotEquivCodeword N).symm (fun c ↦ u (1, c)) * polyTranspose N (H 1 1) +
       (polyQuotEquivCodeword N).symm (fun c ↦ u (2, c)) * polyTranspose N (H 1 2) = 0) := by
  rw [Matrix.mem_checkedBy_iff]
  have hrow : ∀ i : Fin 2,
      (∀ r : Fin N, ((blockCirculant N H) *ᵥ u) (i, r) = 0) ↔
        (polyQuotEquivCodeword N).symm (fun c ↦ u (0, c)) * polyTranspose N (H i 0) +
        (polyQuotEquivCodeword N).symm (fun c ↦ u (1, c)) * polyTranspose N (H i 1) +
        (polyQuotEquivCodeword N).symm (fun c ↦ u (2, c)) * polyTranspose N (H i 2) = 0 := by
    intro i
    constructor
    · intro hi
      apply (polyQuotEquivCodeword N).injective
      rw [map_add, map_add, map_zero]
      ext r
      have hr := hi r
      rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three] at hr
      simp only [Matrix.row_apply, blockCirculant_apply] at hr
      rw [← polyCirculant_mulVec_eq, ← polyCirculant_mulVec_eq, ← polyCirculant_mulVec_eq]
      exact hr
    · intro hi r
      rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
      simp only [Matrix.row_apply, blockCirculant_apply]
      have h0 := congrFun (congrArg (polyQuotEquivCodeword N) hi) r
      rw [map_add, map_add, map_zero, Pi.add_apply, Pi.add_apply, Pi.zero_apply,
        ← polyCirculant_mulVec_eq, ← polyCirculant_mulVec_eq, ← polyCirculant_mulVec_eq] at h0
      exact h0
  constructor
  · intro h; exact ⟨(hrow 0).mp fun r ↦ congrFun h (0, r), (hrow 1).mp fun r ↦ congrFun h (1, r)⟩
  · rintro ⟨h0, h1⟩; ext ⟨i, r⟩; fin_cases i
    · exact (hrow 0).mpr h0 r
    · exact (hrow 1).mpr h1 r

/-- Sufficient condition for `u` to lie in the row space of a `1 × 3` polynomial matrix. -/
theorem mem_generatedBy_oneRow_of_mul (N : ℕ) [NeZero N] (z0 z1 z2 : PolyQuotRing N)
    (u : Fin 3 × Fin N → ZMod 2) (r : PolyQuotRing N)
    (h0 : (polyQuotEquivCodeword N).symm (fun c ↦ u (0, c)) = r * z0)
    (h1 : (polyQuotEquivCodeword N).symm (fun c ↦ u (1, c)) = r * z1)
    (h2 : (polyQuotEquivCodeword N).symm (fun c ↦ u (2, c)) = r * z2) :
    u ∈ (blockCirculant N (Matrix.of fun (_ : Fin 1) (j : Fin 3) ↦
      match j with | 0 => z0 | 1 => z1 | 2 => z2)).generatedBy := by
  rw [Matrix.mem_generatedBy_iff]
  refine ⟨fun ⟨_, c⟩ ↦ polyQuotEquivCodeword N r c, ?_⟩
  ext ⟨j, c⟩
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  simp only [blockCirculant_apply, Matrix.of_apply]
  have htr : ∀ z : PolyQuotRing N,
      (∑ k : Fin N, polyQuotEquivCodeword N r k * polyCirculant N z k c) =
        polyQuotEquivCodeword N (r * z) c := by
    intro z
    have h1' : (∑ k : Fin N, polyQuotEquivCodeword N r k * polyCirculant N z k c) =
        (polyCirculant N (polyTranspose N z) *ᵥ polyQuotEquivCodeword N r) c := by
      rw [Matrix.mulVec_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.row_apply]
      rw [polyCirculant_polyTranspose, Matrix.transpose_apply, mul_comm]
    rw [h1', polyCirculant_mulVec_eq, LinearEquiv.symm_apply_apply, polyTranspose_involutive]
  fin_cases j
  · change (∑ k : Fin N, polyQuotEquivCodeword N r k * polyCirculant N z0 k c) = u (0, c)
    rw [htr, ← h0, LinearEquiv.apply_symm_apply]
  · change (∑ k : Fin N, polyQuotEquivCodeword N r k * polyCirculant N z1 k c) = u (1, c)
    rw [htr, ← h1, LinearEquiv.apply_symm_apply]
  · change (∑ k : Fin N, polyQuotEquivCodeword N r k * polyCirculant N z2 k c) = u (2, c)
    rw [htr, ← h2, LinearEquiv.apply_symm_apply]

/-- Non-membership in `M.generatedBy` witnessed by a dual vector `w ∈ M.checkedBy` with
`dotProduct u w = 1`. -/
theorem notMem_generatedBy_of_dual {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (M : Matrix ρ ι (ZMod 2)) {u w : ι → ZMod 2}
    (hw : w ∈ M.checkedBy) (hdot : dotProduct u w = 1) :
    u ∉ M.generatedBy := by
  intro hu
  obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp hu
  have h1 : dotProduct (v ᵥ* M) w = dotProduct v (M *ᵥ w) :=
    (Matrix.dotProduct_mulVec v M w).symm
  rw [Matrix.mem_checkedBy_iff.mp hw, dotProduct_zero] at h1
  rw [h1] at hdot
  exact zero_ne_one hdot

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases x with ⟨val, isLt⟩
  interval_cases val
  · exact absurd rfl hx
  · rfl

/-- If the all-ones vector lies in `M.generatedBy`, every vector in `M.checkedBy` has even
Hamming weight. -/
theorem even_hammingNorm_of_allOnes_mem_generatedBy {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (M : Matrix ρ ι (ZMod 2)) (hall : (fun _ : ι ↦ (1 : ZMod 2)) ∈ M.generatedBy)
    {u : ι → ZMod 2} (hu : u ∈ M.checkedBy) :
    Even (hammingNorm u) := by
  obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp hall
  have h1 : dotProduct (fun _ : ι ↦ (1 : ZMod 2)) u = 0 := by
    rw [← hv, ← Matrix.dotProduct_mulVec, Matrix.mem_checkedBy_iff.mp hu, dotProduct_zero]
  have h2 : dotProduct (fun _ : ι ↦ (1 : ZMod 2)) u = (hammingNorm u : ZMod 2) := by
    rw [dotProduct, hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hui : u i = 0
    · simp [hui]
    · simp [zmod2_eq_one_of_ne_zero hui]
  rw [h2] at h1
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp h1)

/-- If all `3 N` columns of a `1 × 3` circulant block matrix are pairwise distinct across cyclic
shifts, then `ker H_Z` contains no vector of Hamming weight `2`. -/
theorem notMem_checkedBy_weight_two_of_cyclic_distinct (N : ℕ) [NeZero N]
    (HZ : Matrix (Fin 1) (Fin 3) (PolyQuotRing N)) (d : Fin 3 → ℕ)
    (hd : ∀ j, d j < 2 ^ N) (hHZ : ∀ j, HZ 0 j = polyQuotMk N (bpoly (d j)))
    (hdist : ∀ j₁ j₂ : Fin 3, ∀ k : Fin N,
      ((List.finRange N).all fun s ↦
        (d j₁).testBit ((s - k : Fin N) : ℕ) == (d j₂).testBit (s : ℕ)) = true →
      j₁ = j₂ ∧ k = 0) :
    ∀ u ∈ (blockCirculant N HZ).checkedBy, hammingNorm u ≠ 2 := by
  intro u hu hwt2
  obtain ⟨x, y, hxy, hsupp⟩ := Finset.card_eq_two.mp hwt2
  have hcol_eq : ∀ r : Fin N,
      blockCirculant N HZ (0, r) x = blockCirculant N HZ (0, r) y := by
    intro r
    have h0 := congrFun (Matrix.mem_checkedBy_iff.mp hu) (0, r)
    rw [Matrix.mulVec_apply, dotProduct, Pi.zero_apply] at h0
    simp only [Matrix.row_apply] at h0
    have hsum : (∑ z : Fin 3 × Fin N, blockCirculant N HZ (0, r) z * u z) =
        ∑ z ∈ ({x, y} : Finset (Fin 3 × Fin N)), blockCirculant N HZ (0, r) z * u z := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_).symm
      have huz : u z = 0 := by
        by_contra hne; exact hz (hsupp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)
      rw [huz, mul_zero]
    rw [hsum, Finset.sum_pair hxy] at h0
    have hx_mem : x ∈ Finset.univ.filter fun i ↦ u i ≠ 0 := by
      rw [hsupp]; exact Finset.mem_insert_self x {y}
    have hy_mem : y ∈ Finset.univ.filter fun i ↦ u i ≠ 0 := by
      rw [hsupp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hux : u x = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hx_mem).2
    have huy : u y = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hy_mem).2
    rw [hux, huy, mul_one, mul_one] at h0
    exact CharTwo.add_eq_zero.mp h0
  rcases x with ⟨j₁, c₁⟩; rcases y with ⟨j₂, c₂⟩
  have hbits : ∀ s : Fin N,
      (d j₁).testBit ((s - (c₂ - c₁) : Fin N) : ℕ) = (d j₂).testBit (s : ℕ) := by
    intro s
    have hr := hcol_eq (c₂ - s)
    simp only [blockCirculant_apply, polyCirculant_apply, hHZ, polyRep_mk_bpoly (hd _),
      bpoly_coeff] at hr
    have hs1 : c₁ - (c₂ - s) = s - (c₂ - c₁) := by abel
    have hs2 : c₂ - (c₂ - s) = s := sub_sub_cancel c₂ s
    rw [hs1, hs2] at hr
    cases hb1 : (d j₁).testBit ((s - (c₂ - c₁) : Fin N) : ℕ) <;>
      cases hb2 : (d j₂).testBit (s : ℕ) <;> simp [hb1, hb2] at hr ⊢
  have hall : ((List.finRange N).all fun s ↦
      (d j₁).testBit ((s - (c₂ - c₁) : Fin N) : ℕ) == (d j₂).testBit (s : ℕ)) = true :=
    List.all_eq_true.mpr fun s _ ↦ beq_iff_eq.mpr (hbits s)
  obtain ⟨hj, hk⟩ := hdist j₁ j₂ (c₂ - c₁) hall
  subst hj
  have hc : c₁ = c₂ := (sub_eq_zero.mp hk).symm
  subst hc
  exact hxy rfl

/-! ### 6. Small-matrix determinant and order-embedding helpers -/

/-- `1 × 1` minor determinant of `M` at `(r, c)` equals `M r c`. -/
theorem minorDet_singleton {m n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin n) R) (r : Fin m) (c : Fin n)
    (hI : ({r} : Finset (Fin m)).card = 1) (hK : ({c} : Finset (Fin n)).card = 1) :
    minorDet M ({r} : Finset (Fin m)) ({c} : Finset (Fin n)) hI hK = M r c := by
  change (M.submatrix (({r} : Finset (Fin m)).orderEmbOfFin hI)
    (({c} : Finset (Fin n)).orderEmbOfFin hK)).det = M r c
  rw [Matrix.det_fin_one]
  have hr : ({r} : Finset (Fin m)).orderEmbOfFin hI 0 = r :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({r} : Finset (Fin m)) hI 0)
  have hc : ({c} : Finset (Fin n)).orderEmbOfFin hK 0 = c :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({c} : Finset (Fin n)) hK 0)
  simp only [Matrix.submatrix_apply, hr, hc]

/-- Determinant of a `2 × 2` matrix over `(ZMod 2)[X]` is `a * d + b * c`. -/
theorem det2_zmod2 (a b c d : (ZMod 2)[X]) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (ZMod 2)[X]).det = a * d + b * c := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_eq_add_neg, CharTwo.neg_eq]

/-- Order embedding of `{a, b}` with `a < b` maps `0 ↦ a` and `1 ↦ b`. -/
theorem orderEmb_pair_eq {n : ℕ} {a b : Fin n} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin n)).card = 2) :
    ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 0 = a ∧
      ({a, b} : Finset (Fin n)).orderEmbOfFin hcard 1 = b := by
  have hm0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 0
  have hm1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin n)) hcard 1
  have hlt :=
    (({a, b} : Finset (Fin n)).orderEmbOfFin hcard).strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> rw [h0, h1] at hlt
  · exact absurd hlt (lt_irrefl a)
  · exact ⟨h0, h1⟩
  · exact absurd (lt_trans hab hlt) (lt_irrefl a)
  · exact absurd hlt (lt_irrefl b)

end Papers.arxiv_2610_19459
