module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William F. Klostermeyer, "Prime Nullspace
   Matrices and Even Dominating Sets", arXiv:2610.31475v3, https://arxiv.org/abs/2610.31475v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LightsOut.GridSpectrum
public import PaperLib.NumberTheory.FibonacciPolynomial.CharTwo
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring

/-!
# Verified Bit-Packed $\mathbb{F}_2[X]$ Arithmetic and Coprimality Certificates

Kernel-computable arithmetic over $\mathbb{F}_2[X] = (\mathrm{ZMod}\ 2)[X]$ via binary
polynomial bit-packing `ofNatF2 : ℕ → (ZMod 2)[X]`, together with formal soundness proofs linking
bit-level decision procedures directly to `Combinatorics.LightsOut.ExistsNullspaceMatrix`.

## Main declarations

* `Papers.arxiv_2610_31475.ofNatF2`: binary polynomial interpretation of natural numbers over
  `ZMod 2`.
* `Papers.arxiv_2610_31475.testFastCoprime`,
  `Papers.arxiv_2610_31475.not_existsNullspaceMatrix_sq_of_testFastCoprime`: fast
  divide-and-conquer binary-Stein coprimality verifier for `F_n(X)` and `F_n(X + 1)`.
* `Papers.arxiv_2610_31475.testPairCoprime`,
  `Papers.arxiv_2610_31475.not_existsNullspaceMatrix_of_testPairCoprime`: rectangular coprimality
  verifier for `F_r(X)` and `F_c(X + 1)`.
* `Papers.arxiv_2610_31475.testFibDiv`,
  `Papers.arxiv_2610_31475.existsNullspaceMatrix_of_testFibDiv`: modular Fibonacci polynomial
  divisibility witness verifier yielding `ExistsNullspaceMatrix (r - 1) (c - 1)`.
* `Papers.arxiv_2610_31475.checkRangeNonDiv`,
  `Papers.arxiv_2610_31475.not_existsNullspaceMatrix_of_checkRangeNonDiv`: binary-split range
  exhaustion helper verifying nonexistence outside the small nullspace-prime list.

## Source correspondence

* `prime2.tex` (`arXiv:2610.31475v3`, Sections 2–3): exact finite verification engine
  supporting the concrete non-existence and existence claims for Section 2 and Section 3 Updates
  below `10,000`.

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped Polynomial

namespace Papers.arxiv_2610_31475

section FastF2Arithmetic

private lemma zmod2_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  simpa only [map_ofNat, Nat.cast_ofNat, map_zero] using
    congrArg Polynomial.C (CharP.cast_eq_zero (ZMod 2) 2)

private lemma zmod2_add_self (x : (ZMod 2)[X]) : x + x = 0 := by
  rw [← two_mul, zmod2_two_eq_zero, zero_mul]

private lemma zmod2_add_sq (a b : (ZMod 2)[X]) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc
    (a + b) ^ 2 = a ^ 2 + (2 : (ZMod 2)[X]) * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [zmod2_two_eq_zero, zero_mul, add_zero]

/-- Interpretation of a natural number as a polynomial over `ZMod 2` via its binary expansion. -/
@[nolint defsWithUnderscore]
noncomputable def ofNatF2 (n : ℕ) : (ZMod 2)[X] :=
  Nat.binaryRec 0 (fun b _ p ↦ (if b then 1 else 0) + Polynomial.X * p) n

/-- `ofNatF2 0 = 0`. -/
lemma ofNatF2_zero : ofNatF2 0 = 0 := by
  simp [ofNatF2, Nat.binaryRec_zero]

/-- Binary step recurrence for `ofNatF2`. -/
lemma ofNatF2_bit (b : Bool) (n : ℕ) :
    ofNatF2 (Nat.bit b n) = (if b then 1 else 0) + Polynomial.X * ofNatF2 n := by
  by_cases h : b = false ∧ n = 0
  · rcases h with ⟨rfl, rfl⟩
    simp [Nat.bit, ofNatF2_zero]
  · simp only [ofNatF2]
    rw [Nat.binaryRec_eq _ _ (Or.inr fun _ ↦ by cases b <;> simp_all)]

/-- Multiplication by `2` shifts `ofNatF2` by `X`. -/
lemma ofNatF2_two_mul (n : ℕ) : ofNatF2 (2 * n) = Polynomial.X * ofNatF2 n := by
  simpa [Nat.bit, Nat.mul_comm] using ofNatF2_bit false n

/-- Multiplication by `2` shifts `ofNatF2` by `X`. -/
lemma ofNatF2_two_mul_add_one (n : ℕ) :
    ofNatF2 (2 * n + 1) = 1 + Polynomial.X * ofNatF2 n := by
  simpa [Nat.bit, Nat.mul_comm] using ofNatF2_bit true n

/-- `ofNatF2 1 = 1`. -/
lemma ofNatF2_one : ofNatF2 1 = 1 := by
  simpa [ofNatF2_zero] using ofNatF2_two_mul_add_one 0

/-- `ofNatF2 2 = X`. -/
lemma ofNatF2_two : ofNatF2 2 = Polynomial.X := by
  simpa [ofNatF2_one] using ofNatF2_two_mul 1

/-- `ofNatF2 3 = 1 + X`. -/
lemma ofNatF2_three : ofNatF2 3 = 1 + Polynomial.X := by
  simpa [ofNatF2_one] using ofNatF2_two_mul_add_one 1

private lemma ofNatF2_div_add_mod (a : ℕ) :
    ofNatF2 a = (if a % 2 = 1 then 1 else 0) + Polynomial.X * ofNatF2 (a / 2) := by
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · have hm : (2 * k) % 2 = 0 := by omega
    have hd : (2 * k) / 2 = k := by omega
    rw [ofNatF2_two_mul, hm, hd]
    simp
  · have hm : (2 * k + 1) % 2 = 1 := by omega
    have hd : (2 * k + 1) / 2 = k := by omega
    rw [ofNatF2_two_mul_add_one, hm, hd]
    simp

/-- Bitwise exclusive-or corresponds to addition in `(ZMod 2)[X]`. -/
lemma ofNatF2_xor (a b : ℕ) : ofNatF2 (a ^^^ b) = ofNatF2 a + ofNatF2 b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [ofNatF2_zero]
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [ofNatF2_zero]
      · rw [ofNatF2_div_add_mod (a ^^^ b), ofNatF2_div_add_mod a, ofNatF2_div_add_mod b,
          Nat.xor_div_two, ih (a / 2) (Nat.div_lt_self ha (by decide)) (b / 2)]
        have hmod : (a ^^^ b) % 2 = 1 ↔ ¬ (a % 2 = 1 ↔ b % 2 = 1) :=
          Nat.xor_mod_two_eq_one
        by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1
        · have hab0 : ¬ ((a ^^^ b) % 2 = 1) := by rw [hmod]; simp [ha1, hb1]
          simp only [ha1, hb1, hab0, ↓reduceIte, mul_add]
          calc
            0 + (Polynomial.X * ofNatF2 (a / 2) + Polynomial.X * ofNatF2 (b / 2))
              = (1 + 1) + (Polynomial.X * ofNatF2 (a / 2) + Polynomial.X * ofNatF2 (b / 2)) := by
                  rw [zmod2_add_self]
            _ = (1 + Polynomial.X * ofNatF2 (a / 2)) + (1 + Polynomial.X * ofNatF2 (b / 2)) := by
                  ring
        · have hab1 : (a ^^^ b) % 2 = 1 := by rw [hmod]; simp [ha1, hb1]
          simp only [ha1, hb1, hab1, ↓reduceIte, mul_add]
          ring
        · have hab1 : (a ^^^ b) % 2 = 1 := by rw [hmod]; simp [ha1, hb1]
          simp only [ha1, hb1, hab1, ↓reduceIte, mul_add]
          ring
        · have hab0 : ¬ ((a ^^^ b) % 2 = 1) := by rw [hmod]; simp [ha1, hb1]
          simp only [ha1, hb1, hab0, ↓reduceIte, mul_add]
          ring

private lemma ofNatF2_add_pow2_mul (m lo hi : ℕ) (hlo : lo < 2 ^ m) :
    ofNatF2 (lo + 2 ^ m * hi) = ofNatF2 lo + Polynomial.X ^ m * ofNatF2 hi := by
  induction m generalizing lo hi with
  | zero =>
    have hl0 : lo = 0 := by omega
    subst hl0
    simp [ofNatF2_zero]
  | succ m ih =>
    rcases Nat.even_or_odd' lo with ⟨lo', hlo_eq | hlo_eq⟩
    · have hl_lt : lo' < 2 ^ m := by
        rw [pow_succ'] at hlo
        omega
      have heq : lo + 2 ^ (m + 1) * hi = 2 * (lo' + 2 ^ m * hi) := by
        rw [hlo_eq, pow_succ']
        ring
      rw [heq, ofNatF2_two_mul, ih lo' hi hl_lt, hlo_eq, ofNatF2_two_mul, pow_succ']
      ring
    · have hl_lt : lo' < 2 ^ m := by
        rw [pow_succ'] at hlo
        omega
      have heq : lo + 2 ^ (m + 1) * hi = 2 * (lo' + 2 ^ m * hi) + 1 := by
        rw [hlo_eq, pow_succ']
        ring
      rw [heq, ofNatF2_two_mul_add_one, ih lo' hi hl_lt, hlo_eq, ofNatF2_two_mul_add_one,
        pow_succ']
      ring

private lemma ofNatF2_pow2_split (a m : ℕ) :
    ofNatF2 a = ofNatF2 (a % 2 ^ m) + Polynomial.X ^ m * ofNatF2 (a / 2 ^ m) := by
  have hlt : a % 2 ^ m < 2 ^ m := Nat.mod_lt a (by positivity)
  have heq : a % 2 ^ m + 2 ^ m * (a / 2 ^ m) = a := by
    rw [add_comm, Nat.div_add_mod]
  conv_lhs => rw [← heq]
  exact ofNatF2_add_pow2_mul m (a % 2 ^ m) (a / 2 ^ m) hlt

private lemma ofNatF2_pow2_mul (a m : ℕ) :
    ofNatF2 (a * 2 ^ m) = Polynomial.X ^ m * ofNatF2 a := by
  have h := ofNatF2_add_pow2_mul m 0 a (by positivity)
  simpa [ofNatF2_zero, mul_comm] using h

/-- `ofNatF2 a = 0` if and only if `a = 0`. -/
lemma ofNatF2_eq_zero_iff (a : ℕ) : ofNatF2 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    induction a using Nat.strongRecOn with
    | ind a ih =>
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rfl
      · rw [ofNatF2_div_add_mod] at h
        have h0 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 0) h
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero,
          Polynomial.coeff_zero] at h0
        have ha0 : a % 2 = 0 := by
          by_cases ha1 : a % 2 = 1
          · simp [ha1] at h0
          · omega
        have ha_ne1 : ¬ a % 2 = 1 := by omega
        rw [ite_eq_right (fun hc ↦ absurd hc ha_ne1), zero_add] at h
        have hmul : ofNatF2 (a / 2) = 0 := by
          by_contra hnz
          have := mul_ne_zero Polynomial.X_ne_zero hnz
          exact this (by simpa using h)
        have hd0 : a / 2 = 0 := ih (a / 2) (Nat.div_lt_self ha (by decide)) hmul
        omega
  · rintro rfl
    exact ofNatF2_zero

private lemma natDegree_ofNatF2_lt {a m : ℕ} (ha : a < 2 ^ m) :
    (ofNatF2 a).natDegree < m ∨ a = 0 := by
  induction m generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    exact Or.inr ha0
  | succ m ih =>
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exact Or.inr rfl
    · left
      rw [ofNatF2_div_add_mod a]
      have hd_lt : a / 2 < 2 ^ m := by
        rw [pow_succ'] at ha
        omega
      rcases ih hd_lt with hdeg | hd0
      · by_cases hdzero : ofNatF2 (a / 2) = 0
        · rw [hdzero, mul_zero, add_zero]
          split_ifs <;> simp
        · have hdegX : (Polynomial.X * ofNatF2 (a / 2)).natDegree =
              (ofNatF2 (a / 2)).natDegree + 1 := by
            rw [Polynomial.natDegree_X_mul hdzero]
          have hc_deg : ((if a % 2 = 1 then (1 : (ZMod 2)[X]) else 0)).natDegree = 0 := by
            split_ifs <;> simp
          have hle := Polynomial.natDegree_add_le
            (if a % 2 = 1 then (1 : (ZMod 2)[X]) else 0)
            (Polynomial.X * ofNatF2 (a / 2))
          rw [hc_deg, hdegX] at hle
          omega
      · rw [hd0, ofNatF2_zero, mul_zero, add_zero]
        split_ifs <;> simp

lemma lt_two_pow_of_natDegree_lt {a m : ℕ} (hm : 1 ≤ m)
    (hdeg : (ofNatF2 a).natDegree < m) : a < 2 ^ m := by
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · positivity
    · rcases m with _ | m'
      · have h0 : (ofNatF2 a).natDegree = 0 := by omega
        have ha1 : a / 2 = 0 := by
          by_contra hnz
          have hof : ofNatF2 (a / 2) ≠ 0 := by
            intro hz
            exact hnz ((ofNatF2_eq_zero_iff (a / 2)).mp hz)
          rw [ofNatF2_div_add_mod a] at h0
          have h1 : (Polynomial.X * ofNatF2 (a / 2)).natDegree =
              (ofNatF2 (a / 2)).natDegree + 1 := Polynomial.natDegree_X_mul hof
          have hdeg_eq : ((if a % 2 = 1 then (1 : (ZMod 2)[X]) else 0) +
              Polynomial.X * ofNatF2 (a / 2)).natDegree =
              (Polynomial.X * ofNatF2 (a / 2)).natDegree := by
            refine Polynomial.natDegree_add_eq_right_of_natDegree_lt ?_
            rw [h1]
            split_ifs <;> simp
          rw [hdeg_eq, h1] at h0
          omega
        omega
      · have hd_deg : (ofNatF2 (a / 2)).natDegree < m' + 1 := by
          by_cases hdz : ofNatF2 (a / 2) = 0
          · rw [hdz, Polynomial.natDegree_zero]
            omega
          · have h1 : (Polynomial.X * ofNatF2 (a / 2)).natDegree =
                (ofNatF2 (a / 2)).natDegree + 1 := Polynomial.natDegree_X_mul hdz
            have hdeg_eq : (ofNatF2 a).natDegree = (ofNatF2 (a / 2)).natDegree + 1 := by
              rw [ofNatF2_div_add_mod a, Polynomial.natDegree_add_eq_right_of_natDegree_lt, h1]
              rw [h1]
              split_ifs <;> simp
            omega
        have hd_lt := ih (by omega) hd_deg
        rw [pow_succ']
        omega

/-- Double-exponential block size `2 ^ (2 ^ d)` for divide-and-conquer `(ZMod 2)[X]` operations. -/
@[expose, nolint defsWithUnderscore] def pow2pow' : ℕ → ℕ
  | 0 => 2
  | d + 1 => let p := pow2pow' d; p * p

lemma pow2pow'_eq (d : ℕ) : pow2pow' d = 2 ^ (2 ^ d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow2pow', ih, ← pow_add, ← two_mul, ← pow_succ']

/-- Strict natural-number forcing helper avoiding lazy WHNF thunk accumulation. -/
@[expose, inline, nolint defsWithUnderscore] def forceNat {α : Type*} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

lemma forceNat_eq {α : Type*} (x : ℕ) (k : ℕ → α) : forceNat x k = k x := by
  cases x <;> rfl

/-- Packed 4-bit squaring helper in `(ZMod 2)[X]`. -/
@[expose, inline, nolint defsWithUnderscore] def sq4 (a : ℕ) : ℕ :=
  a % 2 + 4 * ((a / 2) % 2) + 16 * ((a / 4) % 2) + 64 * ((a / 8) % 2)

/-- Bit-packed squaring of polynomials of degree `< 2 ^ d` over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore] def sqF2 (d a : ℕ) : ℕ :=
  match d with
  | 0 => a % 2
  | 1 => a % 2 + 4 * ((a / 2) % 2)
  | 2 => sq4 a
  | d' + 3 =>
    let dsub := d' + 2
    match Nat.ble a 1 with
    | true => a
    | false =>
      let P := pow2pow' dsub
      let P2 := pow2pow' (dsub + 1)
      forceNat (sqF2 dsub (a % P)) fun s0 ↦
      forceNat (sqF2 dsub (a / P)) fun s1 ↦
      s0 + s1 * P2

private lemma sq4_lt (a : ℕ) : sq4 a < 256 := by
  simp only [sq4]
  omega

private lemma sqF2_lt (d a : ℕ) : sqF2 d a < pow2pow' (d + 1) := by
  induction d generalizing a with
  | zero =>
    rw [pow2pow'_eq, show 2 ^ (2 ^ (0 + 1)) = 4 from rfl, sqF2]
    omega
  | succ d ih =>
    rcases d with _ | _ | d'
    · rw [pow2pow'_eq, show 2 ^ (2 ^ (1 + 1)) = 16 from rfl, sqF2]
      omega
    · rw [pow2pow'_eq, show 2 ^ (2 ^ (2 + 1)) = 256 from rfl]
      exact sq4_lt a
    · simp only [sqF2]
      cases hble : Nat.ble a 1 with
      | true =>
        have ha1 : a ≤ 1 := Nat.ble_eq.mp hble
        change a < pow2pow' (d' + 3 + 1)
        rw [pow2pow'_eq]
        have h4 : 4 ≤ 2 ^ (2 ^ (d' + 4)) := by
          have : 2 ≤ 2 ^ (d' + 4) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ d' + 4)
            omega
          calc
            4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ (2 ^ (d' + 4)) := Nat.pow_le_pow_right (by decide) this
        change a < 2 ^ 2 ^ (d' + 4)
        omega
      | false =>
        simp only [forceNat_eq]
        set dsub := d' + 2
        have ih0 : sqF2 dsub (a % pow2pow' dsub) < pow2pow' (dsub + 1) := ih _
        have ih1 : sqF2 dsub (a / pow2pow' dsub) < pow2pow' (dsub + 1) := ih _
        have hP3 : pow2pow' (dsub + 1 + 1) = pow2pow' (dsub + 1) * pow2pow' (dsub + 1) := by
          rw [pow2pow']
        change sqF2 dsub (a % pow2pow' dsub) +
            sqF2 dsub (a / pow2pow' dsub) * pow2pow' (dsub + 1) < pow2pow' (d' + 3 + 1)
        rw [show d' + 3 + 1 = dsub + 1 + 1 from by omega, hP3]
        nlinarith

private lemma ofNatF2_sq_small4 (r : ℕ) (hr : r < 4) :
    ofNatF2 (r % 2 + 4 * ((r / 2) % 2)) = ofNatF2 r ^ 2 := by
  interval_cases r
  · simp [ofNatF2_zero]
  · simp [ofNatF2_one]
  · rw [show (2 % 2 + 4 * ((2 / 2) % 2) : ℕ) = 2 * 2 from rfl,
      ofNatF2_two_mul, ofNatF2_two, pow_two]
  · rw [show (3 % 2 + 4 * ((3 / 2) % 2) : ℕ) = 2 * 2 + 1 from rfl,
      ofNatF2_two_mul_add_one, ofNatF2_two, ofNatF2_three]
    calc
      1 + Polynomial.X * Polynomial.X = (1 + Polynomial.X) ^ 2 - 2 * Polynomial.X := by ring
      _ = (1 + Polynomial.X) ^ 2 := by rw [zmod2_two_eq_zero, zero_mul, sub_zero]

private lemma ofNatF2_sq_small16 (r : ℕ) (hr : r < 16) :
    ofNatF2 (sq4 r) = ofNatF2 r ^ 2 := by
  have h1 : sq4 r = (r % 2 + 4 * ((r / 2) % 2)) +
      16 * ((r / 4) % 2 + 4 * ((r / 8) % 2)) := by
    simp only [sq4]
    ring
  rw [h1, show (16 : ℕ) = 2 ^ 4 from rfl,
    ofNatF2_add_pow2_mul 4 _ _ (by omega : r % 2 + 4 * ((r / 2) % 2) < 2 ^ 4)]
  have hlo : r % 2 + 4 * ((r / 2) % 2) = (r % 4) % 2 + 4 * (((r % 4) / 2) % 2) := by omega
  have hhi : (r / 4) % 2 + 4 * ((r / 8) % 2) = (r / 4) % 2 + 4 * (((r / 4) / 2) % 2) := by omega
  rw [hlo, hhi, ofNatF2_sq_small4 (r % 4) (Nat.mod_lt _ (by decide)),
    ofNatF2_sq_small4 (r / 4) (by omega)]
  have hsplit : ofNatF2 r = ofNatF2 (r % 4) + Polynomial.X ^ 2 * ofNatF2 (r / 4) := by
    simpa [show (2 ^ 2 : ℕ) = 4 from rfl] using ofNatF2_pow2_split r 2
  rw [hsplit, zmod2_add_sq, mul_pow, ← pow_mul]

private lemma ofNatF2_sqF2 (d a : ℕ) (ha : a < pow2pow' d) :
    ofNatF2 (sqF2 d a) = ofNatF2 a ^ 2 := by
  induction d generalizing a with
  | zero =>
    rw [pow2pow'_eq, pow_zero, pow_one] at ha
    rw [sqF2, Nat.mod_eq_of_lt ha]
    interval_cases a <;> simp [ofNatF2_zero, ofNatF2_one]
  | succ d ih =>
    rcases d with _ | _ | d'
    · rw [pow2pow'_eq, pow_one] at ha
      exact ofNatF2_sq_small4 a ha
    · rw [pow2pow'_eq, show 2 ^ (2 ^ 2) = 16 from rfl] at ha
      exact ofNatF2_sq_small16 a ha
    · simp only [sqF2]
      cases hble : Nat.ble a 1 with
      | true =>
        have ha1 : a ≤ 1 := Nat.ble_eq.mp hble
        interval_cases a <;> simp [ofNatF2_zero, ofNatF2_one]
      | false =>
        simp only [forceNat_eq]
        set dsub := d' + 2
        have hP : pow2pow' dsub = 2 ^ (2 ^ dsub) := pow2pow'_eq dsub
        have hP2 : pow2pow' (dsub + 1) = 2 ^ (2 ^ (dsub + 1)) := pow2pow'_eq (dsub + 1)
        have hP_pos : 0 < pow2pow' dsub := by rw [hP]; positivity
        have ha_mod : a % pow2pow' dsub < pow2pow' dsub := Nat.mod_lt a hP_pos
        have ha_div : a / pow2pow' dsub < pow2pow' dsub := by
          have hmul : pow2pow' (dsub + 1) = pow2pow' dsub * pow2pow' dsub := by rw [pow2pow']
          exact Nat.div_lt_of_lt_mul (hmul ▸ ha)
        have hs0_lt : sqF2 dsub (a % pow2pow' dsub) < pow2pow' (dsub + 1) := sqF2_lt _ _
        rw [mul_comm (sqF2 dsub (a / pow2pow' dsub)) (pow2pow' (dsub + 1)), hP2,
          ofNatF2_add_pow2_mul (2 ^ (dsub + 1)) _ _ (hP2 ▸ hs0_lt)]
        rw [ih _ ha_mod, ih _ ha_div]
        have ha_split : ofNatF2 a =
            ofNatF2 (a % pow2pow' dsub) +
              Polynomial.X ^ (2 ^ dsub) * ofNatF2 (a / pow2pow' dsub) := by
          rw [hP]
          exact ofNatF2_pow2_split a (2 ^ dsub)
        rw [ha_split, zmod2_add_sq, mul_pow, ← pow_mul, ← pow_succ]

/-- Packed 4-bit `X ↦ X + 1` transform over `ZMod 2`. -/
@[expose, inline, nolint defsWithUnderscore] def shift4 (a : ℕ) : ℕ :=
  let b0 := a % 2
  let b1 := (a / 2) % 2
  let b2 := (a / 4) % 2
  let b3 := (a / 8) % 2
  let c0 := b0 ^^^ b1 ^^^ b2 ^^^ b3
  let c1 := b1 ^^^ b3
  let c2 := b2 ^^^ b3
  c0 + 2 * c1 + 4 * c2 + 8 * b3

/-- Bit-packed composition with `X + 1` for polynomials of degree `< 2 ^ d` over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore] def shift1F2 (d a : ℕ) : ℕ :=
  match d with
  | 0 => a % 2
  | 1 => ((a % 2) ^^^ ((a / 2) % 2)) + 2 * ((a / 2) % 2)
  | 2 => shift4 a
  | d' + 3 =>
    let dsub := d' + 2
    match Nat.ble a 1 with
    | true => a
    | false =>
      let P := pow2pow' dsub
      forceNat (shift1F2 dsub (a % P)) fun s0 ↦
      forceNat (shift1F2 dsub (a / P)) fun s1 ↦
      s0 ^^^ s1 ^^^ (s1 * P)

private lemma X_add_one_pow_two_pow (k : ℕ) :
    ((Polynomial.X + 1 : (ZMod 2)[X]) ^ (2 ^ k)) = Polynomial.X ^ (2 ^ k) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_mul', ih, zmod2_add_sq, one_pow, ← pow_mul', ← pow_succ']

private lemma ofNatF2_shift1_small4 (r : ℕ) (hr : r < 4) :
    ofNatF2 (((r % 2) ^^^ ((r / 2) % 2)) + 2 * ((r / 2) % 2)) =
      (ofNatF2 r).comp (Polynomial.X + 1) := by
  interval_cases r
  · simp [ofNatF2_zero]
  · simp [ofNatF2_one]
  · rw [show ((2 % 2 ^^^ 2 / 2 % 2) + 2 * (2 / 2 % 2) : ℕ) = 3 from rfl,
      ofNatF2_three, ofNatF2_two, Polynomial.X_comp]
    ring
  · rw [show ((3 % 2 ^^^ 3 / 2 % 2) + 2 * (3 / 2 % 2) : ℕ) = 2 from rfl,
      ofNatF2_two, ofNatF2_three, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
    calc
      Polynomial.X = Polynomial.X + (1 + 1) := by rw [zmod2_add_self, add_zero]
      _ = 1 + (Polynomial.X + 1) := by ring

private lemma ofNatF2_shift4 (r : ℕ) (hr : r < 16) :
    ofNatF2 (shift4 r) = (ofNatF2 r).comp (Polynomial.X + 1) := by
  have hs : shift4 r =
      (((r % 4) % 2 ^^^ ((r % 4) / 2) % 2) + 2 * (((r % 4) / 2) % 2)) ^^^
        (((r / 4) % 2 ^^^ ((r / 4) / 2) % 2) + 2 * (((r / 4) / 2) % 2)) ^^^
        ((((r / 4) % 2 ^^^ ((r / 4) / 2) % 2) + 2 * (((r / 4) / 2) % 2)) * 4) := by
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one (r / 2) with h1' | h1' <;>
    rcases Nat.mod_two_eq_zero_or_one (r / 4) with h2 | h2 <;>
    rcases Nat.mod_two_eq_zero_or_one (r / 8) with h3 | h3
    all_goals
      simp only [shift4]
      have hm0 : (r % 4) % 2 = r % 2 := by omega
      have hm1 : ((r % 4) / 2) % 2 = (r / 2) % 2 := by omega
      have hm3 : ((r / 4) / 2) % 2 = (r / 8) % 2 := by omega
      rw [hm0, hm1, hm3, h0, h1', h2, h3]
      decide
  rw [hs, ofNatF2_xor, ofNatF2_xor, show (4 : ℕ) = 2 ^ 2 from rfl, ofNatF2_pow2_mul]
  rw [show (2 ^ 2 : ℕ) = 4 from rfl,
    ofNatF2_shift1_small4 (r % 4) (Nat.mod_lt _ (by decide)),
    ofNatF2_shift1_small4 (r / 4) (by omega)]
  have hsplit : ofNatF2 r = ofNatF2 (r % 4) + Polynomial.X ^ 2 * ofNatF2 (r / 4) := by
    simpa [show (2 ^ 2 : ℕ) = 4 from rfl] using ofNatF2_pow2_split r 2
  rw [hsplit, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hsq := X_add_one_pow_two_pow 1
  rw [pow_one] at hsq
  rw [hsq]
  ring

lemma ofNatF2_shift1F2 (d a : ℕ) (ha : a < pow2pow' d) :
    ofNatF2 (shift1F2 d a) = (ofNatF2 a).comp (Polynomial.X + 1) := by
  induction d generalizing a with
  | zero =>
    rw [pow2pow'_eq, pow_zero, pow_one] at ha
    rw [shift1F2, Nat.mod_eq_of_lt ha]
    interval_cases a <;> simp [ofNatF2_zero, ofNatF2_one]
  | succ d ih =>
    rcases d with _ | _ | d'
    · rw [pow2pow'_eq, show 2 ^ (2 ^ 1) = 4 from rfl] at ha
      exact ofNatF2_shift1_small4 a ha
    · rw [pow2pow'_eq, show 2 ^ (2 ^ 2) = 16 from rfl] at ha
      exact ofNatF2_shift4 a ha
    · simp only [shift1F2]
      cases hble : Nat.ble a 1 with
      | true =>
        have ha1 : a ≤ 1 := Nat.ble_eq.mp hble
        interval_cases a <;> simp [ofNatF2_zero, ofNatF2_one]
      | false =>
        simp only [forceNat_eq]
        set dsub := d' + 2
        have hP : pow2pow' dsub = 2 ^ (2 ^ dsub) := pow2pow'_eq dsub
        have hP_pos : 0 < pow2pow' dsub := by rw [hP]; positivity
        have ha_mod : a % pow2pow' dsub < pow2pow' dsub := Nat.mod_lt a hP_pos
        have ha_div : a / pow2pow' dsub < pow2pow' dsub := by
          have hmul : pow2pow' (dsub + 1) = pow2pow' dsub * pow2pow' dsub := by rw [pow2pow']
          exact Nat.div_lt_of_lt_mul (hmul ▸ ha)
        change ofNatF2 (shift1F2 dsub (a % pow2pow' dsub) ^^^
            shift1F2 dsub (a / pow2pow' dsub) ^^^
            shift1F2 dsub (a / pow2pow' dsub) * pow2pow' dsub) =
          (ofNatF2 a).comp (Polynomial.X + 1)
        have ih_mod := ih (a % pow2pow' dsub) ha_mod
        have ih_div := ih (a / pow2pow' dsub) ha_div
        rw [ofNatF2_xor, ofNatF2_xor, hP, ofNatF2_pow2_mul]
        rw [← hP, ih_mod, ih_div]
        have ha_split : ofNatF2 a =
            ofNatF2 (a % pow2pow' dsub) +
              Polynomial.X ^ (2 ^ dsub) * ofNatF2 (a / pow2pow' dsub) := by
          rw [hP]
          exact ofNatF2_pow2_split a (2 ^ dsub)
        rw [ha_split, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.X_comp, X_add_one_pow_two_pow dsub]
        ring

lemma natDegree_fibonacciPoly_le (n : ℕ) :
    (Polynomial.fibonacciPoly (ZMod 2) n).natDegree < n ∨ n = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact Or.inr rfl
  | one =>
    left
    simp
  | more n ih0 ih1 =>
    left
    rw [Polynomial.fibonacciPoly_add_two]
    have h1 : (Polynomial.fibonacciPoly (ZMod 2) (n + 1)).natDegree < n + 1 := by
      rcases ih1 with h | h <;> omega
    have hX : (Polynomial.X * Polynomial.fibonacciPoly (ZMod 2) (n + 1)).natDegree ≤ n + 1 := by
      by_cases hz : Polynomial.fibonacciPoly (ZMod 2) (n + 1) = 0
      · simp [hz]
      · rw [Polynomial.natDegree_X_mul hz]
        omega
    have h0 : (Polynomial.fibonacciPoly (ZMod 2) n).natDegree ≤ n + 1 := by
      rcases ih0 with h | rfl
      · omega
      · simp
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)

/-- Bit-packed fast doubling computation of `(F_n(X), F_{n + 1}(X))` over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore] def fibF2 (d fuel n : ℕ) : ℕ × ℕ :=
  match fuel with
  | 0 => (0, 1)
  | f + 1 =>
    match Nat.beq n 0 with
    | true => (0, 1)
    | false =>
      let (a, b) := fibF2 d f (n / 2)
      forceNat (sqF2 d a) fun aa ↦
      forceNat (sqF2 d b) fun bb ↦
      let f2k := 2 * aa
      let f2k1 := aa ^^^ bb
      match Nat.beq (n % 2) 0 with
      | true => (f2k, f2k1)
      | false => (f2k1, (2 * f2k1) ^^^ f2k)

lemma ofNatF2_fibF2 (d fuel n : ℕ) (hf : n < 2 ^ fuel) (hd : n + 1 ≤ 2 ^ d) :
    ofNatF2 (fibF2 d fuel n).1 = Polynomial.fibonacciPoly (ZMod 2) n ∧
      ofNatF2 (fibF2 d fuel n).2 = Polynomial.fibonacciPoly (ZMod 2) (n + 1) := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp [fibF2, ofNatF2_zero, ofNatF2_one]
  | succ f ih =>
    cases h0 : Nat.beq n 0 with
    | true =>
      have hn0 : n = 0 := Nat.beq_eq.mp h0
      subst hn0
      simp [fibF2, ofNatF2_zero, ofNatF2_one]
    | false =>
      have hn_pos : 0 < n := by
        by_contra h
        have hn0 : n = 0 := by omega
        simp [hn0] at h0
      have hdiv_f : n / 2 < 2 ^ f := by
        rw [pow_succ'] at hf
        omega
      have hdiv_d : n / 2 + 1 ≤ 2 ^ d := by omega
      obtain ⟨ih1, ih2⟩ := ih (n / 2) hdiv_f hdiv_d
      set p := fibF2 d f (n / 2)
      have ha_lt : p.1 < pow2pow' d := by
        rw [pow2pow'_eq]
        rcases Nat.eq_zero_or_pos (n / 2) with hq | hq
        · have hz : ofNatF2 p.1 = 0 := by simpa [hq] using ih1
          have hp0 : p.1 = 0 := (ofNatF2_eq_zero_iff p.1).mp hz
          rw [hp0]
          positivity
        · have hdeg : (ofNatF2 p.1).natDegree < 2 ^ d := by
            rw [ih1]
            rcases natDegree_fibonacciPoly_le (n / 2) with h | h
            · exact lt_of_lt_of_le h (by omega)
            · omega
          exact lt_two_pow_of_natDegree_lt Nat.one_le_two_pow hdeg
      have hb_lt : p.2 < pow2pow' d := by
        rw [pow2pow'_eq]
        have hdeg : (ofNatF2 p.2).natDegree < 2 ^ d := by
          rw [ih2]
          rcases natDegree_fibonacciPoly_le (n / 2 + 1) with h | h
          · exact lt_of_lt_of_le h hdiv_d
          · omega
        exact lt_two_pow_of_natDegree_lt Nat.one_le_two_pow hdeg
      have hsq1 : ofNatF2 (sqF2 d p.1) = Polynomial.fibonacciPoly (ZMod 2) (n / 2) ^ 2 := by
        rw [ofNatF2_sqF2 d p.1 ha_lt, ih1]
      have hsq2 : ofNatF2 (sqF2 d p.2) = Polynomial.fibonacciPoly (ZMod 2) (n / 2 + 1) ^ 2 := by
        rw [ofNatF2_sqF2 d p.2 hb_lt, ih2]
      have hF2k : ofNatF2 (2 * sqF2 d p.1) =
          Polynomial.fibonacciPoly (ZMod 2) (2 * (n / 2)) := by
        rw [ofNatF2_two_mul, hsq1, Polynomial.fibonacciPoly_two_mul_charTwo]
      have hF2k1 : ofNatF2 (sqF2 d p.1 ^^^ sqF2 d p.2) =
          Polynomial.fibonacciPoly (ZMod 2) (2 * (n / 2) + 1) := by
        rw [ofNatF2_xor, hsq1, hsq2, Polynomial.fibonacciPoly_two_mul_add_one]
      simp only [fibF2, h0, forceNat_eq]
      cases hm : Nat.beq (n % 2) 0 with
      | true =>
        have hm0 : n % 2 = 0 := Nat.beq_eq.mp hm
        have hn_eq : 2 * (n / 2) = n := by omega
        rw [hn_eq] at hF2k hF2k1
        exact ⟨hF2k, hF2k1⟩
      | false =>
        have hm1 : n % 2 = 1 := by
          have : n % 2 ≠ 0 := fun hz ↦ by simp [hz] at hm
          omega
        have hn_eq : 2 * (n / 2) + 1 = n := by omega
        rw [hn_eq] at hF2k1
        refine ⟨hF2k1, ?_⟩
        rw [ofNatF2_xor, ofNatF2_two_mul, hF2k1, hF2k]
        simpa only [hn_eq] using
          (Polynomial.fibonacciPoly_add_two (ZMod 2) (2 * (n / 2))).symm.trans
            (by rw [show 2 * (n / 2) + 2 = n + 1 from by omega])

/-- Partial trailing-zero power-of-`2` stripping helper for binary GCD over `ZMod 2`. -/
@[expose, inline, nolint defsWithUnderscore] def stripTZ (x : ℕ) : ℕ :=
  let x := match Nat.beq (x % 256) 0 with | true => x / 256 | false => x
  let x := match Nat.beq (x % 16) 0 with | true => x / 16 | false => x
  let x := match Nat.beq (x % 4) 0 with | true => x / 4 | false => x
  match Nat.beq (x % 2) 0 with | true => x / 2 | false => x

private lemma stripStep_pow2_mul (m x : ℕ) :
    ∃ k : ℕ, x = (match Nat.beq (x % 2 ^ m) 0 with | true => x / 2 ^ m | false => x) * 2 ^ k := by
  cases h : Nat.beq (x % 2 ^ m) 0 with
  | true =>
    have hm : x % 2 ^ m = 0 := Nat.beq_eq.mp h
    refine ⟨m, ?_⟩
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm
  | false =>
    exact ⟨0, by simp⟩

private lemma stripTZ_pow2_mul (x : ℕ) :
    ∃ k : ℕ, x = stripTZ x * 2 ^ k := by
  obtain ⟨k1, h1⟩ := stripStep_pow2_mul 8 x
  set x1 := match Nat.beq (x % 256) 0 with | true => x / 256 | false => x
  have hx1 : x = x1 * 2 ^ k1 := by simpa [show (2 ^ 8 : ℕ) = 256 from rfl, x1] using h1
  obtain ⟨k2, h2⟩ := stripStep_pow2_mul 4 x1
  set x2 := match Nat.beq (x1 % 16) 0 with | true => x1 / 16 | false => x1
  have hx2 : x1 = x2 * 2 ^ k2 := by simpa [show (2 ^ 4 : ℕ) = 16 from rfl, x2] using h2
  obtain ⟨k3, h3⟩ := stripStep_pow2_mul 2 x2
  set x3 := match Nat.beq (x2 % 4) 0 with | true => x2 / 4 | false => x2
  have hx3 : x2 = x3 * 2 ^ k3 := by simpa [show (2 ^ 2 : ℕ) = 4 from rfl, x3] using h3
  obtain ⟨k4, h4⟩ := stripStep_pow2_mul 1 x3
  set x4 := match Nat.beq (x3 % 2) 0 with | true => x3 / 2 | false => x3
  have hx4 : x3 = x4 * 2 ^ k4 := by simpa [show (2 ^ 1 : ℕ) = 2 from rfl, x4] using h4
  refine ⟨k4 + k3 + k2 + k1, ?_⟩
  change x = x4 * 2 ^ (k4 + k3 + k2 + k1)
  rw [hx1, hx2, hx3, hx4]
  simp only [pow_add]
  ring

private lemma isCoprime_X_of_mod_two_eq_one {b : ℕ} (hb : b % 2 = 1) :
    IsCoprime (Polynomial.X : (ZMod 2)[X]) (ofNatF2 b) := by
  refine ⟨-(ofNatF2 (b / 2)), 1, ?_⟩
  rw [ofNatF2_div_add_mod b, hb]
  simp only [↓reduceIte, one_mul]
  ring

private lemma isCoprime_of_isCoprime_stripTZ_left {a b : ℕ} (hb : b % 2 = 1)
    (h : IsCoprime (ofNatF2 (stripTZ a)) (ofNatF2 b)) :
    IsCoprime (ofNatF2 a) (ofNatF2 b) := by
  obtain ⟨k, hk⟩ := stripTZ_pow2_mul a
  rw [hk, ofNatF2_pow2_mul]
  exact ((isCoprime_X_of_mod_two_eq_one hb).pow_left).mul_left h

private lemma isCoprime_ofNatF2_xor_left_iff {a b : ℕ} :
    IsCoprime (ofNatF2 a) (ofNatF2 (a ^^^ b)) ↔ IsCoprime (ofNatF2 a) (ofNatF2 b) := by
  rw [ofNatF2_xor]
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨u + v, v, ?_⟩
    linear_combination huv
  · rintro ⟨u, v, huv⟩
    refine ⟨u - v, v, ?_⟩
    linear_combination huv

private lemma isCoprime_ofNatF2_xor_right_iff {a b : ℕ} :
    IsCoprime (ofNatF2 (a ^^^ b)) (ofNatF2 b) ↔ IsCoprime (ofNatF2 a) (ofNatF2 b) := by
  rw [Nat.xor_comm a b]
  exact ⟨fun h ↦ (isCoprime_ofNatF2_xor_left_iff.mp h.symm).symm,
    fun h ↦ (isCoprime_ofNatF2_xor_left_iff.mpr h.symm).symm⟩

/-- Termination guard for binary GCD over `ZMod 2`. -/
@[expose, inline, nolint defsWithUnderscore] def doneAB (a b : ℕ) : Bool :=
  Nat.ble a 1 || Nat.ble b 1 || (Nat.beq (a % 2) 0 && Nat.beq (b % 2) 0)

/-- Single binary Stein reduction step for bit-packed `(ZMod 2)[X]` polynomials. -/
@[expose, inline, nolint defsWithUnderscore] def stein1 (a b : ℕ) : ℕ × ℕ :=
  match doneAB a b with
  | true => (a, b)
  | false =>
    match Nat.beq (a % 2) 0 with
    | true => (stripTZ a, b)
    | false =>
      match Nat.beq (b % 2) 0 with
      | true => (a, stripTZ b)
      | false =>
        let c := stripTZ (a ^^^ b)
        match Nat.ble a b with
        | true => (a, c)
        | false => (c, b)

private lemma isCoprime_of_stein1 {a b : ℕ}
    (h : IsCoprime (ofNatF2 (stein1 a b).1) (ofNatF2 (stein1 a b).2)) :
    IsCoprime (ofNatF2 a) (ofNatF2 b) := by
  simp only [stein1] at h
  cases hd : doneAB a b with
  | true =>
    simpa [hd] using h
  | false =>
    simp only [hd] at h
    have hnot_even : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
      rintro ⟨ha0, hb0⟩
      simp [doneAB, ha0, hb0] at hd
    cases ha : Nat.beq (a % 2) 0 with
    | true =>
      have ha0 : a % 2 = 0 := Nat.beq_eq.mp ha
      have hb1 : b % 2 = 1 := by
        have : b % 2 ≠ 0 := fun hb0 ↦ hnot_even ⟨ha0, hb0⟩
        omega
      simp only [ha] at h
      exact isCoprime_of_isCoprime_stripTZ_left hb1 h
    | false =>
      have ha1 : a % 2 = 1 := by
        have : a % 2 ≠ 0 := fun hz ↦ by simp [hz] at ha
        omega
      cases hb : Nat.beq (b % 2) 0 with
      | true =>
        simp only [ha, hb] at h
        exact (isCoprime_of_isCoprime_stripTZ_left ha1 h.symm).symm
      | false =>
        have hb1 : b % 2 = 1 := by
          have : b % 2 ≠ 0 := fun hz ↦ by simp [hz] at hb
          omega
        simp only [ha, hb] at h
        cases hle : Nat.ble a b with
        | true =>
          simp only [hle] at h
          have h1 : IsCoprime (ofNatF2 (stripTZ (a ^^^ b))) (ofNatF2 a) := h.symm
          have h2 : IsCoprime (ofNatF2 (a ^^^ b)) (ofNatF2 a) :=
            isCoprime_of_isCoprime_stripTZ_left ha1 h1
          exact isCoprime_ofNatF2_xor_left_iff.mp h2.symm
        | false =>
          simp only [hle] at h
          have h1 : IsCoprime (ofNatF2 (a ^^^ b)) (ofNatF2 b) :=
            isCoprime_of_isCoprime_stripTZ_left hb1 h
          exact isCoprime_ofNatF2_xor_right_iff.mp h1

/-- Eight unrolled binary Stein steps for bit-packed `(ZMod 2)[X]` polynomials. -/
@[expose, inline, nolint defsWithUnderscore] def stein8 (a b : ℕ) : ℕ × ℕ :=
  let (a, b) := stein1 a b
  let (a, b) := stein1 a b
  let (a, b) := stein1 a b
  let (a, b) := stein1 a b
  let (a, b) := stein1 a b
  let (a, b) := stein1 a b
  let (a, b) := stein1 a b
  stein1 a b

private lemma isCoprime_of_stein8 {a b : ℕ}
    (h : IsCoprime (ofNatF2 (stein8 a b).1) (ofNatF2 (stein8 a b).2)) :
    IsCoprime (ofNatF2 a) (ofNatF2 b) := by
  simp only [stein8] at h
  exact isCoprime_of_stein1 <| isCoprime_of_stein1 <| isCoprime_of_stein1 <|
    isCoprime_of_stein1 <| isCoprime_of_stein1 <| isCoprime_of_stein1 <|
    isCoprime_of_stein1 <| isCoprime_of_stein1 h

/-- Divide-and-conquer binary Stein GCD reduction driver over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore] def coprimeFast (d a b : ℕ) : ℕ × ℕ :=
  match d with
  | 0 => stein8 a b
  | d' + 1 =>
    match doneAB a b with
    | true => (a, b)
    | false =>
      match coprimeFast d' a b with
      | (a1, b1) =>
        forceNat a1 fun a1' ↦
        forceNat b1 fun b1' ↦
        match doneAB a1' b1' with
        | true => (a1', b1')
        | false => coprimeFast d' a1' b1'

private lemma isCoprime_of_coprimeFast (d a b : ℕ)
    (h : IsCoprime (ofNatF2 (coprimeFast d a b).1) (ofNatF2 (coprimeFast d a b).2)) :
    IsCoprime (ofNatF2 a) (ofNatF2 b) := by
  induction d generalizing a b with
  | zero =>
    exact isCoprime_of_stein8 h
  | succ d' ih =>
    simp only [coprimeFast] at h
    cases hd : doneAB a b with
    | true => simpa [hd] using h
    | false =>
      simp only [hd, forceNat_eq] at h
      cases hd1 : doneAB (coprimeFast d' a b).1 (coprimeFast d' a b).2 with
      | true =>
        simp only [hd1] at h
        exact ih a b h
      | false =>
        simp only [hd1] at h
        exact ih a b (ih _ _ h)

/-- Boolean coprimality check between bit-packed polynomials `a, b` over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore] def isCoprimeNat (n a b : ℕ) : Bool :=
  let d := Nat.log2 (n / 4 + 2) + 1
  let (a', b') := coprimeFast d a b
  (Nat.beq a' 1 && !Nat.beq b' 0) || (Nat.beq b' 1 && !Nat.beq a' 0)

/-- Soundness of `isCoprimeNat`: truth implies coprimality of `ofNatF2 a` and `ofNatF2 b`. -/
lemma isCoprime_of_isCoprimeNat (n a b : ℕ) (h : isCoprimeNat n a b = true) :
    IsCoprime (ofNatF2 a) (ofNatF2 b) := by
  simp only [isCoprimeNat, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  apply isCoprime_of_coprimeFast (Nat.log2 (n / 4 + 2) + 1) a b
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1, ofNatF2_one]
    exact isCoprime_one_left
  · rw [h1, ofNatF2_one]
    exact isCoprime_one_right

/-- Boolean verifier checking coprimality of `F_r(X)` and `F_c(X + 1)` over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore] def testPairCoprime (r c : ℕ) : Bool :=
  let m := max r c
  let d := Nat.log2 (m + 2) + 1
  let f := (fibF2 d 16 r).1
  let g := shift1F2 d (fibF2 d 16 c).1
  isCoprimeNat m f g

/-- Soundness of `testPairCoprime`: truth rules out `(r - 1) × (c - 1)` nullspace matrices. -/
lemma not_existsNullspaceMatrix_of_testPairCoprime {r c : ℕ} (hr1 : 1 ≤ r) (hc1 : 1 ≤ c)
    (hr2 : r < 65536) (hc2 : c < 65536) (ht : testPairCoprime r c = true) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (r - 1) (c - 1) := by
  rcases eq_or_lt_of_le hr1 with rfl | hr_gt
  · simpa using Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_left (c - 1)
  · rcases eq_or_lt_of_le hc1 with rfl | hc_gt
    · simpa using Combinatorics.LightsOut.not_existsNullspaceMatrix_zero_right (r - 1)
    · set m := max r c
      set d := Nat.log2 (m + 2) + 1
      have hlog : m + 2 < 2 ^ d := by
        simpa [d, Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
      have hdr : r + 1 ≤ 2 ^ d := by omega
      have hdc : c + 1 ≤ 2 ^ d := by omega
      obtain ⟨hf_eq, _⟩ := ofNatF2_fibF2 d 16 r (by omega) hdr
      obtain ⟨hc_eq, _⟩ := ofNatF2_fibF2 d 16 c (by omega) hdc
      have hc_lt : (fibF2 d 16 c).1 < pow2pow' d := by
        rw [pow2pow'_eq]
        have hdeg : (ofNatF2 (fibF2 d 16 c).1).natDegree < 2 ^ d := by
          rw [hc_eq]
          rcases natDegree_fibonacciPoly_le c with h | rfl
          · exact lt_of_lt_of_le h (by omega)
          · omega
        exact lt_two_pow_of_natDegree_lt Nat.one_le_two_pow hdeg
      have hg_eq : ofNatF2 (shift1F2 d (fibF2 d 16 c).1) =
          (Polynomial.fibonacciPoly (ZMod 2) c).comp (Polynomial.X + 1) := by
        rw [ofNatF2_shift1F2 d _ hc_lt, hc_eq]
      have hcop := isCoprime_of_isCoprimeNat m _ _ ht
      set P : (ZMod 2)[X] := Polynomial.fibonacciPoly (ZMod 2) r
      set Q : (ZMod 2)[X] := (Polynomial.fibonacciPoly (ZMod 2) c).comp (Polynomial.X + 1)
      change IsCoprime (ofNatF2 (fibF2 d 16 r).1) (ofNatF2 (shift1F2 d (fibF2 d 16 c).1)) at hcop
      rw [hf_eq, hg_eq] at hcop
      change IsCoprime P Q at hcop
      have hm1 : 1 ≤ r - 1 := by omega
      have hn1 : 1 ≤ c - 1 := by omega
      have hrs : (r - 1) + 1 = r := by omega
      have hcs : (c - 1) + 1 = c := by omega
      rw [Combinatorics.LightsOut.existsNullspaceMatrix_iff_not_isUnit_gcd hm1 hn1, hrs, hcs,
        not_not]
      obtain ⟨u, v, huv⟩ := hcop
      refine isUnit_of_dvd_one ?_
      have hdvd : EuclideanDomain.gcd P Q ∣ u * P + v * Q :=
        dvd_add
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left P Q) u)
          (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right P Q) v)
      rwa [huv] at hdvd

/-- Boolean verifier checking coprimality of `F_n(X)` and `F_n(X + 1)` over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore] def testFastCoprime (n : ℕ) : Bool :=
  let d := Nat.log2 (n + 2) + 1
  let f := (fibF2 d 16 n).1
  let g := shift1F2 d f
  isCoprimeNat n f g

/-- Soundness of `testFastCoprime`: truth rules out `(n - 1) × (n - 1)` nullspace matrices. -/
lemma not_existsNullspaceMatrix_sq_of_testFastCoprime {n : ℕ} (hn1 : 1 ≤ n)
    (hn2 : n < 65536) (ht : testFastCoprime n = true) :
    ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  have hpair : testPairCoprime n n = true := by
    simpa [testPairCoprime, testFastCoprime, max_self] using ht
  exact not_existsNullspaceMatrix_of_testPairCoprime hn1 hn1 hn2 hn2 hpair

end FastF2Arithmetic

section ModF2Witnesses

/-- Bounded polynomial reduction loop modulo bit-packed polynomial `p` over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore] def modF2Loop (p dp fuel a : ℕ) : ℕ :=
  match fuel with
  | 0 => a
  | f + 1 =>
    match Nat.ble a 0 with
    | true => 0
    | false =>
      let da := Nat.log2 a
      match Nat.ble dp da with
      | false => a
      | true => modF2Loop p dp f (a ^^^ (p * 2 ^ (da - dp)))

private lemma dvd_add_modF2Loop (p dp fuel a : ℕ) :
    ofNatF2 p ∣ ofNatF2 a + ofNatF2 (modF2Loop p dp fuel a) := by
  induction fuel generalizing a with
  | zero =>
    rw [modF2Loop, zmod2_add_self]
    exact dvd_zero _
  | succ f ih =>
    simp only [modF2Loop]
    cases ha0 : Nat.ble a 0 with
    | true =>
      have haz : a = 0 := Nat.eq_zero_of_le_zero (Nat.ble_eq.mp ha0)
      subst haz
      simp [ofNatF2_zero]
    | false =>
      cases hle : Nat.ble dp (Nat.log2 a) with
      | false =>
        rw [zmod2_add_self]
        exact dvd_zero _
      | true =>
        have hrec := ih (a ^^^ (p * 2 ^ (Nat.log2 a - dp)))
        rw [ofNatF2_xor, ofNatF2_pow2_mul] at hrec
        have hstep : ofNatF2 a + ofNatF2 (modF2Loop p dp f (a ^^^ p * 2 ^ (Nat.log2 a - dp))) =
            (ofNatF2 a + Polynomial.X ^ (Nat.log2 a - dp) * ofNatF2 p +
              ofNatF2 (modF2Loop p dp f (a ^^^ p * 2 ^ (Nat.log2 a - dp)))) +
              Polynomial.X ^ (Nat.log2 a - dp) * ofNatF2 p := by
          calc
            ofNatF2 a + ofNatF2 (modF2Loop p dp f (a ^^^ p * 2 ^ (Nat.log2 a - dp)))
              = ofNatF2 a + ofNatF2 (modF2Loop p dp f (a ^^^ p * 2 ^ (Nat.log2 a - dp))) +
                  (Polynomial.X ^ (Nat.log2 a - dp) * ofNatF2 p +
                    Polynomial.X ^ (Nat.log2 a - dp) * ofNatF2 p) := by
                  rw [zmod2_add_self, add_zero]
            _ = _ := by ring
        rw [hstep]
        exact dvd_add hrec ⟨Polynomial.X ^ (Nat.log2 a - dp), mul_comm _ _⟩

/-- Modular fast-doubling evaluator for `(F_n(X), F_{n+1}(X)) mod p` over `ZMod 2`. -/
@[expose, nolint defsWithUnderscore] def fibModNat (p dp fuel n : ℕ) : ℕ × ℕ × Bool :=
  match fuel with
  | 0 => (0, 1, false)
  | f + 1 =>
    match Nat.beq n 0 with
    | true => (0, 1, true)
    | false =>
      match fibModNat p dp f (n / 2) with
      | (a, b, ok) =>
        match ok with
        | false => (0, 1, false)
        | true =>
          match Nat.ble a 65535 && Nat.ble b 65535 with
          | false => (0, 1, false)
          | true =>
            forceNat (sqF2 4 a) fun aa ↦
            forceNat (sqF2 4 b) fun bb ↦
            let f2k := modF2Loop p dp 20 (2 * aa)
            let f2k1 := modF2Loop p dp 20 (aa ^^^ bb)
            match Nat.beq (n % 2) 0 with
            | true => (f2k, f2k1, true)
            | false => (f2k1, modF2Loop p dp 20 ((2 * f2k1) ^^^ f2k), true)

private lemma dvd_fibonacciPoly_add_fibModNat (p dp fuel n : ℕ)
    (hok : (fibModNat p dp fuel n).2.2 = true) :
    ofNatF2 p ∣ Polynomial.fibonacciPoly (ZMod 2) n +
        ofNatF2 (fibModNat p dp fuel n).1 ∧
      ofNatF2 p ∣ Polynomial.fibonacciPoly (ZMod 2) (n + 1) +
        ofNatF2 (fibModNat p dp fuel n).2.1 := by
  induction fuel generalizing n with
  | zero =>
    simp [fibModNat] at hok
  | succ f ih =>
    simp only [fibModNat] at hok ⊢
    cases h0 : Nat.beq n 0 with
    | true =>
      have hn0 : n = 0 := Nat.beq_eq.mp h0
      subst hn0
      simp [ofNatF2_zero, ofNatF2_one, zmod2_add_self]
    | false =>
      simp only [h0] at hok ⊢
      let a := (fibModNat p dp f (n / 2)).1
      let b := (fibModNat p dp f (n / 2)).2.1
      cases hsub_ok : (fibModNat p dp f (n / 2)).2.2 with
      | false =>
        simp [hsub_ok] at hok
      | true =>
        dsimp only at hok ⊢
        cases hbd : Nat.ble a 65535 && Nat.ble b 65535 with
        | false =>
          have hbdf : (Nat.ble (fibModNat p dp f (n / 2)).1 65535 &&
              Nat.ble (fibModNat p dp f (n / 2)).2.1 65535) = false := hbd
          simp [hsub_ok, hbdf] at hok
        | true =>
          have hbdt : (Nat.ble (fibModNat p dp f (n / 2)).1 65535 &&
              Nat.ble (fibModNat p dp f (n / 2)).2.1 65535) = true := hbd
          obtain ⟨ih1, ih2⟩ := ih (n / 2) hsub_ok
          have ha_lt : a < pow2pow' 4 := by
            have h := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hbd).1
            rw [pow2pow'_eq]
            omega
          have hb_lt : b < pow2pow' 4 := by
            have h := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hbd).2
            rw [pow2pow'_eq]
            omega
          simp only [forceNat_eq]
          have hsq_a : ofNatF2 (sqF2 4 a) = ofNatF2 a ^ 2 := ofNatF2_sqF2 4 a ha_lt
          have hsq_b : ofNatF2 (sqF2 4 b) = ofNatF2 b ^ 2 := ofNatF2_sqF2 4 b hb_lt
          have hdvd_sqa : ofNatF2 p ∣
              Polynomial.fibonacciPoly (ZMod 2) (n / 2) ^ 2 + ofNatF2 (sqF2 4 a) := by
            rw [hsq_a, ← zmod2_add_sq]
            exact dvd_pow ih1 (by decide)
          have hdvd_sqb : ofNatF2 p ∣
              Polynomial.fibonacciPoly (ZMod 2) (n / 2 + 1) ^ 2 + ofNatF2 (sqF2 4 b) := by
            rw [hsq_b, ← zmod2_add_sq]
            exact dvd_pow ih2 (by decide)
          have hdvd_f2k : ofNatF2 p ∣
              Polynomial.fibonacciPoly (ZMod 2) (2 * (n / 2)) +
                ofNatF2 (modF2Loop p dp 20 (2 * sqF2 4 a)) := by
            rw [Polynomial.fibonacciPoly_two_mul_charTwo]
            have h1 := dvd_mul_of_dvd_right hdvd_sqa Polynomial.X
            have h2 := dvd_add_modF2Loop p dp 20 (2 * sqF2 4 a)
            rw [ofNatF2_two_mul] at h2
            have heq : Polynomial.X * Polynomial.fibonacciPoly (ZMod 2) (n / 2) ^ 2 +
                ofNatF2 (modF2Loop p dp 20 (2 * sqF2 4 a)) =
                Polynomial.X * (Polynomial.fibonacciPoly (ZMod 2) (n / 2) ^ 2 +
                  ofNatF2 (sqF2 4 a)) +
                (Polynomial.X * ofNatF2 (sqF2 4 a) +
                  ofNatF2 (modF2Loop p dp 20 (2 * sqF2 4 a))) := by
              calc
                _ = Polynomial.X * Polynomial.fibonacciPoly (ZMod 2) (n / 2) ^ 2 +
                      (Polynomial.X * ofNatF2 (sqF2 4 a) +
                        Polynomial.X * ofNatF2 (sqF2 4 a)) +
                      ofNatF2 (modF2Loop p dp 20 (2 * sqF2 4 a)) := by
                    rw [zmod2_add_self, add_zero]
                _ = _ := by ring
            rw [heq]
            exact dvd_add h1 h2
          have hdvd_f2k1 : ofNatF2 p ∣
              Polynomial.fibonacciPoly (ZMod 2) (2 * (n / 2) + 1) +
                ofNatF2 (modF2Loop p dp 20 (sqF2 4 a ^^^ sqF2 4 b)) := by
            rw [Polynomial.fibonacciPoly_two_mul_add_one]
            have h1 := dvd_add hdvd_sqa hdvd_sqb
            have h2 := dvd_add_modF2Loop p dp 20 (sqF2 4 a ^^^ sqF2 4 b)
            rw [ofNatF2_xor] at h2
            have heq : Polynomial.fibonacciPoly (ZMod 2) (n / 2) ^ 2 +
                Polynomial.fibonacciPoly (ZMod 2) (n / 2 + 1) ^ 2 +
                ofNatF2 (modF2Loop p dp 20 (sqF2 4 a ^^^ sqF2 4 b)) =
                ((Polynomial.fibonacciPoly (ZMod 2) (n / 2) ^ 2 + ofNatF2 (sqF2 4 a)) +
                  (Polynomial.fibonacciPoly (ZMod 2) (n / 2 + 1) ^ 2 + ofNatF2 (sqF2 4 b))) +
                (ofNatF2 (sqF2 4 a) + ofNatF2 (sqF2 4 b) +
                  ofNatF2 (modF2Loop p dp 20 (sqF2 4 a ^^^ sqF2 4 b))) := by
              calc
                _ = (Polynomial.fibonacciPoly (ZMod 2) (n / 2) ^ 2 +
                      Polynomial.fibonacciPoly (ZMod 2) (n / 2 + 1) ^ 2) +
                      ((ofNatF2 (sqF2 4 a) + ofNatF2 (sqF2 4 a)) +
                        (ofNatF2 (sqF2 4 b) + ofNatF2 (sqF2 4 b))) +
                      ofNatF2 (modF2Loop p dp 20 (sqF2 4 a ^^^ sqF2 4 b)) := by
                    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
                _ = _ := by ring
            rw [heq]
            exact dvd_add h1 h2
          cases hm : Nat.beq (n % 2) 0 with
          | true =>
            have hm0 : n % 2 = 0 := Nat.beq_eq.mp hm
            have hn_eq : 2 * (n / 2) = n := by omega
            rw [hn_eq] at hdvd_f2k hdvd_f2k1
            exact ⟨hdvd_f2k, hdvd_f2k1⟩
          | false =>
            have hm1 : n % 2 = 1 := by
              have : n % 2 ≠ 0 := fun hz ↦ by simp [hz] at hm
              omega
            have hn_eq : 2 * (n / 2) + 1 = n := by omega
            rw [hn_eq] at hdvd_f2k1
            refine ⟨hdvd_f2k1, ?_⟩
            set u := modF2Loop p dp 20 (2 * sqF2 4 a)
            set v := modF2Loop p dp 20 (sqF2 4 a ^^^ sqF2 4 b)
            have hrec_step : Polynomial.fibonacciPoly (ZMod 2) (n + 1) =
                Polynomial.X * Polynomial.fibonacciPoly (ZMod 2) n +
                  Polynomial.fibonacciPoly (ZMod 2) (2 * (n / 2)) := by
              rw [show n + 1 = 2 * (n / 2) + 2 from by omega, Polynomial.fibonacciPoly_add_two,
                hn_eq]
            rw [hrec_step]
            have h1 := dvd_add (dvd_mul_of_dvd_right hdvd_f2k1 Polynomial.X) hdvd_f2k
            have h2 := dvd_add_modF2Loop p dp 20 ((2 * v) ^^^ u)
            rw [ofNatF2_xor, ofNatF2_two_mul] at h2
            have heq : Polynomial.X * Polynomial.fibonacciPoly (ZMod 2) n +
                Polynomial.fibonacciPoly (ZMod 2) (2 * (n / 2)) +
                ofNatF2 (modF2Loop p dp 20 ((2 * v) ^^^ u)) =
                (Polynomial.X * (Polynomial.fibonacciPoly (ZMod 2) n + ofNatF2 v) +
                  (Polynomial.fibonacciPoly (ZMod 2) (2 * (n / 2)) + ofNatF2 u)) +
                (Polynomial.X * ofNatF2 v + ofNatF2 u +
                  ofNatF2 (modF2Loop p dp 20 ((2 * v) ^^^ u))) := by
              calc
                _ = (Polynomial.X * Polynomial.fibonacciPoly (ZMod 2) n +
                      Polynomial.fibonacciPoly (ZMod 2) (2 * (n / 2))) +
                      ((Polynomial.X * ofNatF2 v + Polynomial.X * ofNatF2 v) +
                        (ofNatF2 u + ofNatF2 u)) +
                      ofNatF2 (modF2Loop p dp 20 ((2 * v) ^^^ u)) := by
                    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
                _ = _ := by ring
            rw [heq]
            exact dvd_add h1 h2

/-- Verifier checking that `ofNatF2 p` divides both `F_r(X)` and `F_c(X + 1)` in `(ZMod 2)[X]`. -/
@[expose, nolint defsWithUnderscore] def testFibDiv (p r c : ℕ) : Bool :=
  let dp := Nat.log2 p
  let p' := shift1F2 4 p
  let dp' := Nat.log2 p'
  let (a, _, ok1) := fibModNat p dp 15 r
  let (b, _, ok2) := fibModNat p' dp' 15 c
  (1 < p) && (p < 65536) && ok1 && ok2 && Nat.beq a 0 && Nat.beq b 0

/-- Soundness of `testFibDiv`: exhibits an `(r - 1) × (c - 1)` nullspace matrix whenever
`r, c ≥ 2`. -/
lemma existsNullspaceMatrix_of_testFibDiv {p r c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (ht : testFibDiv p r c = true) :
    Combinatorics.LightsOut.ExistsNullspaceMatrix (r - 1) (c - 1) := by
  simp only [testFibDiv] at ht
  rcases h1 : fibModNat p (Nat.log2 p) 15 r with ⟨a, _, ok1⟩
  rcases h2 : fibModNat (shift1F2 4 p) (Nat.log2 (shift1F2 4 p)) 15 c with ⟨b, _, ok2⟩
  rw [h1, h2] at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at ht
  rcases ht with ⟨⟨⟨⟨⟨hp1, hp_lt⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have ha_dvd : ofNatF2 p ∣ Polynomial.fibonacciPoly (ZMod 2) r := by
    have h := (dvd_fibonacciPoly_add_fibModNat p (Nat.log2 p) 15 r (by simp [h1])).1
    rw [h1] at h
    simpa [ofNatF2_zero] using h
  have hp_lt4 : p < pow2pow' 4 := by
    rw [pow2pow'_eq]
    exact hp_lt
  have hp'_eq : ofNatF2 (shift1F2 4 p) = (ofNatF2 p).comp (Polynomial.X + 1) :=
    ofNatF2_shift1F2 4 p hp_lt4
  have hb_dvd' : (ofNatF2 p).comp (Polynomial.X + 1) ∣ Polynomial.fibonacciPoly (ZMod 2) c := by
    have h := (dvd_fibonacciPoly_add_fibModNat (shift1F2 4 p) (Nat.log2 (shift1F2 4 p)) 15 c
      (by simp [h2])).1
    rw [h2] at h
    simpa [hp'_eq, ofNatF2_zero] using h
  have hb_dvd : ofNatF2 p ∣ (Polynomial.fibonacciPoly (ZMod 2) c).comp (Polynomial.X + 1) := by
    obtain ⟨q, hq⟩ := hb_dvd'
    have hcomp := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (Polynomial.X + 1)) hq
    rw [Polynomial.mul_comp, Polynomial.comp_X_add_one_involutive] at hcomp
    exact ⟨q.comp (Polynomial.X + 1), hcomp⟩
  have hrm : 1 ≤ r - 1 := by omega
  have hcm : 1 ≤ c - 1 := by omega
  have hrs : (r - 1) + 1 = r := by omega
  have hcs : (c - 1) + 1 = c := by omega
  rw [Combinatorics.LightsOut.existsNullspaceMatrix_iff_not_isUnit_gcd hrm hcm, hrs, hcs]
  intro hunit
  have hpgcd : ofNatF2 p ∣
      EuclideanDomain.gcd (Polynomial.fibonacciPoly (ZMod 2) r)
        ((Polynomial.fibonacciPoly (ZMod 2) c).comp (Polynomial.X + 1)) :=
    EuclideanDomain.dvd_gcd ha_dvd hb_dvd
  have hp_unit : IsUnit (ofNatF2 p) := isUnit_of_dvd_unit hpgcd hunit
  have hdeg1 : 1 ≤ (ofNatF2 p).natDegree := by
    have hnz : ofNatF2 (p / 2) ≠ 0 := by
      intro hz
      have := (ofNatF2_eq_zero_iff (p / 2)).mp hz
      omega
    rw [ofNatF2_div_add_mod p]
    have h1 : (Polynomial.X * ofNatF2 (p / 2)).natDegree =
        (ofNatF2 (p / 2)).natDegree + 1 := Polynomial.natDegree_X_mul hnz
    have hdeg_eq : ((if p % 2 = 1 then (1 : (ZMod 2)[X]) else 0) +
        Polynomial.X * ofNatF2 (p / 2)).natDegree =
        (Polynomial.X * ofNatF2 (p / 2)).natDegree := by
      refine Polynomial.natDegree_add_eq_right_of_natDegree_lt ?_
      rw [h1]
      split_ifs <;> simp
    rw [hdeg_eq, h1]
    omega
  have hdeg0 : (ofNatF2 p).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hp_unit
  omega

end ModF2Witnesses

section BatchVerification

/-- List of nullspace-primes strictly below `1000`. -/
@[expose, nolint defsWithUnderscore] def smallNullspacePrimes : List ℕ :=
  [5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683]

/-- Definitional unfolding of `smallNullspacePrimes`. -/
lemma smallNullspacePrimes_def :
    smallNullspacePrimes = [5, 6, 17, 31, 33, 63, 127, 129, 171, 257, 511, 683] :=
  rfl

/-- Membership characterization for `smallNullspacePrimes`. -/
@[simp, grind =]
lemma mem_smallNullspacePrimes_iff (p : ℕ) :
    p ∈ smallNullspacePrimes ↔
      p = 5 ∨ p = 6 ∨ p = 17 ∨ p = 31 ∨ p = 33 ∨ p = 63 ∨
        p = 127 ∨ p = 129 ∨ p = 171 ∨ p = 257 ∨ p = 511 ∨ p = 683 := by
  simp [smallNullspacePrimes]

/-- Binary-split range verifier checking that every `n` in `[lo, lo + 2 ^ d)` with `n < hi` is
either divisible by some element of `smallNullspacePrimes` or passes `testFastCoprime n`. -/
@[expose, nolint defsWithUnderscore] def checkRangeNonDiv (lo hi d : ℕ) : Bool :=
  match d with
  | 0 =>
    if smallNullspacePrimes.any (fun p ↦ Nat.beq (lo % p) 0) then true
    else testFastCoprime lo
  | d' + 1 =>
    let mid := lo + 2 ^ d'
    if Nat.ble hi mid then checkRangeNonDiv lo hi d'
    else checkRangeNonDiv lo mid d' && checkRangeNonDiv mid hi d'

/-- Soundness of `checkRangeNonDiv`: if `hi ≤ lo + 2 ^ d`, `1 ≤ lo`, `hi ≤ 65536`, and
`checkRangeNonDiv lo hi d = true`, then no `n ∈ [lo, hi)` not divisible by any element of
`smallNullspacePrimes` admits an `(n - 1) × (n - 1)` nullspace matrix. -/
theorem not_existsNullspaceMatrix_of_checkRangeNonDiv {lo hi d : ℕ}
    (hlo : 1 ≤ lo) (hhi : hi ≤ 65536) (hspan : hi ≤ lo + 2 ^ d)
    (hcheck : checkRangeNonDiv lo hi d = true) :
    ∀ n : ℕ, lo ≤ n → n < hi → (∀ p ∈ smallNullspacePrimes, ¬ p ∣ n) →
      ¬ Combinatorics.LightsOut.ExistsNullspaceMatrix (n - 1) (n - 1) := by
  induction d generalizing lo hi with
  | zero =>
    intro n hn_lo hn_hi hndvd
    have hlo_eq : n = lo := by omega
    subst hlo_eq
    simp only [checkRangeNonDiv] at hcheck
    cases hany : smallNullspacePrimes.any (fun p ↦ Nat.beq (n % p) 0) with
    | true =>
      obtain ⟨p, hp_mem, hp_mod⟩ := List.any_eq_true.mp hany
      exact absurd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hp_mod)) (hndvd p hp_mem)
    | false =>
      simp only [hany] at hcheck
      exact not_existsNullspaceMatrix_sq_of_testFastCoprime hlo (by omega) hcheck
  | succ d' ih =>
    intro n hn_lo hn_hi hndvd
    simp only [checkRangeNonDiv] at hcheck
    cases hle : Nat.ble hi (lo + 2 ^ d') with
    | true =>
      rw [hle] at hcheck
      simp only [↓reduceIte] at hcheck
      exact ih hlo hhi (Nat.ble_eq.mp hle) hcheck n hn_lo hn_hi hndvd
    | false =>
      have hgt : lo + 2 ^ d' < hi := by
        by_contra hcon
        have : Nat.ble hi (lo + 2 ^ d') = true := Nat.ble_eq.mpr (by omega)
        simp [this] at hle
      rw [ite_eq_right (fun hc ↦ Bool.noConfusion (hc ▸ hle))] at hcheck
      rw [Bool.and_eq_true] at hcheck
      have hpow_step : lo + 2 ^ (d' + 1) = (lo + 2 ^ d') + 2 ^ d' := by
        rw [pow_succ']
        ring
      rcases lt_or_ge n (lo + 2 ^ d') with hleft | hright
      · exact ih hlo (by omega) le_rfl hcheck.1 n hn_lo hleft hndvd
      · exact ih (by omega) hhi (by omega) hcheck.2 n hright hn_hi hndvd

end BatchVerification

end Papers.arxiv_2610_31475
