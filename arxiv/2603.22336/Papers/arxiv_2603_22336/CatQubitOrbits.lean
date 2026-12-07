module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento Rosales, Egor Maximenko,
   Dionisio Manuel Tun Molina, Juan Carlos Jimenez Cervantes, Jose Alberto Guzman Vega, Rodrigo
   Leon Morales, "Geometric Classification of Biased Quantum Capacity via Harmonic Translation",
   arXiv:2603.22336 (v1), https://arxiv.org/abs/2603.22336. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Orbit-Symmetry and Clique-Cover Certificate for `α(G_corr) ≤ 9` at `n = 8`

Self-contained bit-tree and branch-and-clique-cover certificate verification proving that every
independent set in the `n = 8` correlated phase-noise Cayley graph `G_corr` has cardinality at most
`9` (upper bound of Lemma 8.5(iv) of `arXiv:2603.22336v1`).

## Main declarations
* `corrDiffMask`, `corrDiffMask_def`
* `card_le_nine_of_indep_corrDiffMask`

## Source correspondence
* `main_quantum.tex` (`arXiv:2603.22336v1`, Section 8,
  Lemma 8.5): orbit-reduction and branch-and-bound upper bound `α(G_corr) ≤ 9`.
-/

public section

namespace Papers.arxiv_2603_22336

/-- Packed 256-bit indicator mask of `D_corr = Ω_corr - Ω_corr` at `n = 8`. -/
def corrDiffMask : ℕ :=
  0x000100030101115f00030003030333ff0101115f0101115f115f115f5f5ffffe

theorem corrDiffMask_def :
    corrDiffMask = 0x000100030101115f00030003030333ff0101115f0101115f115f115f5f5ffffe := by
  unfold corrDiffMask; rfl

private def xorFin256 (a b : Fin 256) : Fin 256 :=
  ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 8) a.2 b.2⟩

@[simp]
private lemma xorFin256_val (a b : Fin 256) : (xorFin256 a b).1 = a.1 ^^^ b.1 := rfl

private lemma nat_eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi := congrArg (fun n : ℕ ↦ n.testBit i) h
  rw [Nat.testBit_xor, Nat.zero_testBit] at hi
  cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp [h1, h2] at hi ⊢

private def rot8 (c k : ℕ) : ℕ := ((k * (2 ^ c)) % 256) + (k / (2 ^ (8 - c)))

private lemma rot8_lt_256 (c : Fin 8) (k : Fin 256) : rot8 c.1 k.1 < 256 := by
  have hc : c.1 < 8 := c.2
  have hk : k.1 < 256 := k.2
  have hp : 2 ^ c.1 * 2 ^ (8 - c.1) = 256 := by rw [← pow_add]; simp [Nat.add_sub_of_le hc.le]
  have h1 : k.1 / 2 ^ (8 - c.1) < 2 ^ c.1 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have h2 : (k.1 * 2 ^ c.1) % 256 = (k.1 % 2 ^ (8 - c.1)) * 2 ^ c.1 :=
    calc (k.1 * 2 ^ c.1) % 256
        = (k.1 * 2 ^ c.1) % (2 ^ (8 - c.1) * 2 ^ c.1) :=
          congrArg ((k.1 * 2 ^ c.1) % ·) (by rw [← hp, Nat.mul_comm])
      _ = (k.1 % 2 ^ (8 - c.1)) * 2 ^ c.1 := Nat.mul_mod_mul_right _ _ _
  have h3 : k.1 % 2 ^ (8 - c.1) ≤ 2 ^ (8 - c.1) - 1 := by
    have := Nat.mod_lt k.1 (by positivity : 0 < 2 ^ (8 - c.1)); omega
  have h4 : (k.1 * 2 ^ c.1) % 256 ≤ 256 - 2 ^ c.1 := by
    rw [h2]
    calc (k.1 % 2 ^ (8 - c.1)) * 2 ^ c.1 ≤ (2 ^ (8 - c.1) - 1) * 2 ^ c.1 :=
          Nat.mul_le_mul_right _ h3
      _ = 256 - 2 ^ c.1 := by rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, hp]
  have h5 : 2 ^ c.1 ≤ 256 := Nat.pow_le_pow_right (by decide) hc.le
  calc rot8 c.1 k.1 = (k.1 * 2 ^ c.1) % 256 + k.1 / 2 ^ (8 - c.1) := rfl
    _ < (256 - 2 ^ c.1) + 2 ^ c.1 := Nat.add_lt_add_of_le_of_lt h4 h1
    _ = 256 := Nat.sub_add_cancel h5

private def rotFin256 (c : Fin 8) (m : Fin 256) : Fin 256 := ⟨rot8 c.1 m.1, rot8_lt_256 c m⟩

private def bitAt (m b : ℕ) : Bool := ((m / (2 ^ b)) &&& 1) == 1

private lemma bitAt_eq_testBit (m b : ℕ) : bitAt m b = m.testBit b := by
  unfold bitAt Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ b) with h | h <;> simp [h]

private def allPow : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, f => f base
  | d + 1, base, f => allPow d base f && allPow d (base + 2 ^ d) f

private lemma allPow_iff (d : ℕ) :
    ∀ (base : ℕ) {f : ℕ → Bool}, allPow d base f = true ↔ ∀ i < 2 ^ d, f (base + i) = true := by
  induction d with
  | zero =>
    intro base f; simp only [allPow, pow_zero]
    refine ⟨fun h i hi ↦ ?_, fun h ↦ by simpa using h 0 zero_lt_one⟩
    obtain rfl : i = 0 := by omega
    rwa [Nat.add_zero]
  | succ d ih =>
    intro base f; simp only [allPow, Bool.and_eq_true, ih, pow_succ']
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ h i (by omega), fun i hi ↦ ?_⟩⟩
    · by_cases hlt : i < 2 ^ d
      · exact h1 i hlt
      · have h2' := h2 (i - 2 ^ d) (by omega)
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)] at h2'
    · simpa [Nat.add_assoc] using h (2 ^ d + i) (by omega)

private lemma allPow8_iff {f : ℕ → Bool} : allPow 8 0 f = true ↔ ∀ i < 256, f i = true := by
  simpa using allPow_iff 8 0 (f := f)

private lemma rotFin256_props (c : Fin 8) :
    rotFin256 c 0 = 0 ∧ Function.Injective (rotFin256 c) ∧
    (∀ a b : Fin 256, (rotFin256 c a).1 ^^^ (rotFin256 c b).1 = (rotFin256 c (xorFin256 a b)).1) ∧
    (∀ m : Fin 256, corrDiffMask.testBit (rotFin256 c m).1 = corrDiffMask.testBit m.1) := by
  rcases c with ⟨cn, hc⟩
  have hinv : allPow 8 0 (fun k ↦ rot8 ((8 - cn) % 8) (rot8 cn k) == k) = true := by
    interval_cases cn <;> decide
  have hbit : ∀ i : ℕ, i < 8 → allPow 8 0 (fun k ↦
      bitAt (rot8 cn k) i == bitAt k ((8 + i - cn) % 8)) = true := by
    intro i hi; interval_cases cn <;> interval_cases i <;> decide
  have hdm : allPow 8 0 (fun k ↦ bitAt corrDiffMask (rot8 cn k) == bitAt corrDiffMask k) =
      true := by
    interval_cases cn <;> decide
  have h0 : rotFin256 ⟨cn, hc⟩ 0 = 0 := by
    apply Fin.ext; change rot8 cn 0 = 0; interval_cases cn <;> decide
  refine ⟨h0, fun a b hab ↦ ?_, fun a b ↦ ?_, fun m ↦ ?_⟩
  · have ha := beq_iff_eq.mp ((allPow8_iff.mp hinv) a.1 a.2)
    have hb := beq_iff_eq.mp ((allPow8_iff.mp hinv) b.1 b.2)
    exact Fin.ext (ha.symm.trans ((congrArg (rot8 ((8 - cn) % 8) ∘ Fin.val) hab).trans hb))
  · apply Nat.eq_of_testBit_eq; intro i
    by_cases hi8 : i < 8
    · have h1 := beq_iff_eq.mp ((allPow8_iff.mp (hbit i hi8)) a.1 a.2)
      have h2 := beq_iff_eq.mp ((allPow8_iff.mp (hbit i hi8)) b.1 b.2)
      have h3 := beq_iff_eq.mp ((allPow8_iff.mp (hbit i hi8))
        (xorFin256 a b).1 (xorFin256 a b).2)
      rw [Nat.testBit_xor, ← bitAt_eq_testBit, ← bitAt_eq_testBit, ← bitAt_eq_testBit]
      change Bool.xor (bitAt (rot8 cn a.1) i) (bitAt (rot8 cn b.1) i) =
        bitAt (rot8 cn (xorFin256 a b).1) i
      rw [h1, h2, h3, bitAt_eq_testBit, bitAt_eq_testBit, bitAt_eq_testBit, xorFin256_val]
      exact (Nat.testBit_xor _ _ _).symm
    · have hge : ∀ k : Fin 256, (rot8 cn k.1).testBit i = false := fun k ↦
        Nat.testBit_lt_two_pow ((rot8_lt_256 ⟨cn, hc⟩ k).trans_le (show 256 ≤ 2 ^ i from
          (by decide : 256 = 2 ^ 8) ▸ Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ i)))
      have h1 : (rotFin256 ⟨cn, hc⟩ a).1.testBit i = false := hge a
      have h2 : (rotFin256 ⟨cn, hc⟩ b).1.testBit i = false := hge b
      have h3 : (rotFin256 ⟨cn, hc⟩ (xorFin256 a b)).1.testBit i = false := hge (xorFin256 a b)
      rw [Nat.testBit_xor, h1, h2, h3]; rfl
  · rw [← bitAt_eq_testBit, ← bitAt_eq_testBit]
    exact beq_iff_eq.mp ((allPow8_iff.mp hdm) m.1 m.2)

private inductive BSet where
  | emp : BSet
  | ful : BSet
  | node : BSet → BSet → BSet

private def mkNode : BSet → BSet → BSet
  | .emp, .emp => .emp
  | .ful, .ful => .ful
  | l, r => .node l r

private def BSet.ofNat : ℕ → ℕ → ℕ → BSet
  | 0, base, m => match (m / 2 ^ base) % 2 with | 1 => .ful | _ => .emp
  | d + 1, base, m => mkNode (BSet.ofNat d base m) (BSet.ofNat d (base + 2 ^ d) m)

private def halfOf : ℕ → ℕ
  | 8 => 128 | 7 => 64 | 6 => 32 | 5 => 16 | 4 => 8 | 3 => 4 | 2 => 2 | _ => 1

private lemma halfOf_succ (d : ℕ) (hd : d < 8) : halfOf (d + 1) = 2 ^ d := by
  interval_cases d <;> rfl

private def BSet.mem : BSet → ℕ → ℕ → Bool
  | .emp, _, _ => false
  | .ful, _, _ => true
  | .node _ _, 0, _ => true
  | .node l r, d + 1, v =>
    let h := halfOf (d + 1)
    match Nat.blt v h with
    | true => l.mem d v
    | false => r.mem d (v - h)

private def BSet.memXor : BSet → ℕ → ℕ → ℕ → Bool
  | .emp, _, _, _ => false
  | .ful, _, _, _ => true
  | .node _ _, 0, _, _ => true
  | .node l r, d + 1, u, v =>
    let h := halfOf (d + 1)
    match Nat.blt u h, Nat.blt v h with
    | true, true => l.memXor d u v
    | true, false => r.memXor d u (v - h)
    | false, true => r.memXor d (u - h) v
    | false, false => l.memXor d (u - h) (v - h)

private def BSet.ins : BSet → ℕ → ℕ → BSet
  | .ful, _, _ => .ful
  | .emp, 0, _ => .ful
  | .node _ _, 0, _ => .ful
  | .emp, d + 1, v =>
    let h := halfOf (d + 1)
    match Nat.blt v h with
    | true => mkNode (BSet.ins .emp d v) .emp
    | false => mkNode .emp (BSet.ins .emp d (v - h))
  | .node l r, d + 1, v =>
    let h := halfOf (d + 1)
    match Nat.blt v h with
    | true => mkNode (BSet.ins l d v) r
    | false => mkNode l (BSet.ins r d (v - h))

private def BSet.Valid : ℕ → BSet → Prop
  | _, .emp => True
  | _, .ful => True
  | 0, .node _ _ => False
  | d + 1, .node l r => l.Valid d ∧ r.Valid d

private lemma valid_mkNode {d : ℕ} {l r : BSet} (hl : l.Valid d) (hr : r.Valid d) :
    (mkNode l r).Valid (d + 1) := by
  cases l <;> cases r <;> simp [mkNode, BSet.Valid, hl, hr]

private lemma mem_mkNode {d v : ℕ} (hd : d < 8) {l r : BSet} :
    (mkNode l r).mem (d + 1) v =
      match Nat.blt v (2 ^ d) with | true => l.mem d v | false => r.mem d (v - 2 ^ d) := by
  have hh := halfOf_succ d hd
  cases l <;> cases r <;> cases hblt : Nat.blt v (2 ^ d) <;>
    simp [mkNode, BSet.mem, hh, hblt]

private lemma ofNat_spec (d base m : ℕ) (hd : d ≤ 8) :
    (BSet.ofNat d base m).Valid d ∧
    ∀ v < 2 ^ d, (BSet.ofNat d base m).mem d v = m.testBit (base + v) := by
  induction d generalizing base with
  | zero =>
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ base) with h | h <;>
        simp [BSet.ofNat, BSet.Valid, h]
    · obtain rfl : v = 0 := by omega
      rw [Nat.add_zero, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ base) with h | h <;>
        simp [BSet.ofNat, BSet.mem, h]
  | succ d ih =>
    have hd_lt : d < 8 := by omega
    obtain ⟨hvl, hml⟩ := ih base (by omega)
    obtain ⟨hvr, hmr⟩ := ih (base + 2 ^ d) (by omega)
    refine ⟨valid_mkNode hvl hvr, fun v hv ↦ ?_⟩
    rw [BSet.ofNat, mem_mkNode hd_lt]
    cases hblt : Nat.blt v (2 ^ d)
    · have hge : 2 ^ d ≤ v := by
        by_contra hlt; exact Bool.false_ne_true (hblt.symm.trans (Nat.blt_eq.mpr (by omega)))
      have hlt2 : v - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hv; omega
      rw [hmr _ hlt2, Nat.add_assoc, Nat.add_sub_of_le hge]
    · exact hml v (Nat.blt_eq.mp hblt)

private lemma two_pow_add_eq_xor {d x : ℕ} (hx : x < 2 ^ d) : 2 ^ d + x = 2 ^ d ^^^ x := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : j < d
  · have hneq : d ≠ j := by omega
    simp only [decide_eq_false hneq, Bool.false_xor]
    have heven : (2 ^ (d - j)) % 2 = 0 := by
      have h1 : 1 ≤ d - j := by omega
      rw [show d - j = (d - j - 1) + 1 by omega, pow_succ]; omega
    have hpow : 2 ^ d = 2 ^ j * 2 ^ (d - j) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    simp_rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
    rw [hpow, Nat.mul_add_div (by positivity), Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
  · by_cases hjd : j = d
    · subst hjd
      have hx0 : x.testBit j = false := Nat.testBit_lt_two_pow hx
      have hdiv : (2 ^ j + x) / 2 ^ j = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hx]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
        at hx0 ⊢
      have hxmod : x / 2 ^ j % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp_all
      simp [hdiv, hxmod]
    · have hgt : d < j := by omega
      have hlt1 : x < 2 ^ j := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt2 : 2 ^ d + x < 2 ^ j := by
        have hp : 2 ^ (d + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ'] at hp; omega
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, decide_eq_false (by omega)]; rfl

private lemma memXor_eq {d : ℕ} (hd : d ≤ 8) :
    ∀ {s : BSet}, s.Valid d → ∀ u v, u < 2 ^ d → v < 2 ^ d →
      s.memXor d u v = s.mem d (u ^^^ v) := by
  induction d with
  | zero =>
    intro s hs u v hu hv
    obtain rfl : u = 0 := by omega
    obtain rfl : v = 0 := by omega
    cases s with
    | emp => rfl
    | ful => rfl
    | node _ _ => exact False.elim hs
  | succ d ih =>
    intro s hs u v hu hv
    have hd_lt : d < 8 := by omega
    have hh := halfOf_succ d hd_lt
    cases s with
    | emp => rfl
    | ful => rfl
    | node l r =>
      obtain ⟨hl, hr⟩ := hs
      rw [BSet.memXor, BSet.mem, hh]
      cases hbu : Nat.blt u (2 ^ d) <;> cases hbv : Nat.blt v (2 ^ d)
      · have hu_ge : 2 ^ d ≤ u := by
          by_contra hlt; exact Bool.false_ne_true (hbu.symm.trans (Nat.blt_eq.mpr (by omega)))
        have hv_ge : 2 ^ d ≤ v := by
          by_contra hlt; exact Bool.false_ne_true (hbv.symm.trans (Nat.blt_eq.mpr (by omega)))
        have hu' : u - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hu; omega
        have hv' : v - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hv; omega
        have hux : u = 2 ^ d ^^^ (u - 2 ^ d) := by
          rw [← two_pow_add_eq_xor hu', Nat.add_sub_of_le hu_ge]
        have hvx : v = 2 ^ d ^^^ (v - 2 ^ d) := by
          rw [← two_pow_add_eq_xor hv', Nat.add_sub_of_le hv_ge]
        have hxor_eq : u ^^^ v = (u - 2 ^ d) ^^^ (v - 2 ^ d) := by
          conv_lhs => lhs; rw [hux]
          conv_lhs => rhs; rw [hvx]
          calc (2 ^ d ^^^ (u - 2 ^ d)) ^^^ (2 ^ d ^^^ (v - 2 ^ d))
              = (2 ^ d ^^^ 2 ^ d) ^^^ ((u - 2 ^ d) ^^^ (v - 2 ^ d)) := by ac_rfl
            _ = (u - 2 ^ d) ^^^ (v - 2 ^ d) := by rw [Nat.xor_self, Nat.zero_xor]
        have hlt_xor : u ^^^ v < 2 ^ d := by
          rw [hxor_eq]; exact Nat.xor_lt_two_pow hu' hv'
        rw [Nat.blt_eq.mpr hlt_xor, ih (by omega) hl _ _ hu' hv', hxor_eq]
      · have hu_ge : 2 ^ d ≤ u := by
          by_contra hlt; exact Bool.false_ne_true (hbu.symm.trans (Nat.blt_eq.mpr (by omega)))
        have hu' : u - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hu; omega
        have hv' : v < 2 ^ d := Nat.blt_eq.mp hbv
        have hux : u = 2 ^ d ^^^ (u - 2 ^ d) := by
          rw [← two_pow_add_eq_xor hu', Nat.add_sub_of_le hu_ge]
        have hlt' : (u - 2 ^ d) ^^^ v < 2 ^ d := Nat.xor_lt_two_pow hu' hv'
        have hxor_eq : u ^^^ v = 2 ^ d + ((u - 2 ^ d) ^^^ v) := by
          calc u ^^^ v = (2 ^ d ^^^ (u - 2 ^ d)) ^^^ v := by conv_lhs => lhs; rw [hux]
            _ = 2 ^ d ^^^ ((u - 2 ^ d) ^^^ v) := by rw [Nat.xor_assoc]
            _ = 2 ^ d + ((u - 2 ^ d) ^^^ v) := (two_pow_add_eq_xor hlt').symm
        have hnlt : Nat.blt (u ^^^ v) (2 ^ d) = false := by
          by_contra hlt; have := Nat.blt_eq.mp (Bool.eq_true_of_not_eq_false hlt); omega
        rw [hnlt, ih (by omega) hr _ _ hu' hv', hxor_eq, Nat.add_sub_cancel_left]
      · have hv_ge : 2 ^ d ≤ v := by
          by_contra hlt; exact Bool.false_ne_true (hbv.symm.trans (Nat.blt_eq.mpr (by omega)))
        have hu' : u < 2 ^ d := Nat.blt_eq.mp hbu
        have hv' : v - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hv; omega
        have hvx : v = 2 ^ d ^^^ (v - 2 ^ d) := by
          rw [← two_pow_add_eq_xor hv', Nat.add_sub_of_le hv_ge]
        have hlt' : u ^^^ (v - 2 ^ d) < 2 ^ d := Nat.xor_lt_two_pow hu' hv'
        have hxor_eq : u ^^^ v = 2 ^ d + (u ^^^ (v - 2 ^ d)) := by
          calc u ^^^ v = u ^^^ (2 ^ d ^^^ (v - 2 ^ d)) := by conv_lhs => rhs; rw [hvx]
            _ = 2 ^ d ^^^ (u ^^^ (v - 2 ^ d)) := by ac_rfl
            _ = 2 ^ d + (u ^^^ (v - 2 ^ d)) := (two_pow_add_eq_xor hlt').symm
        have hnlt : Nat.blt (u ^^^ v) (2 ^ d) = false := by
          by_contra hlt; have := Nat.blt_eq.mp (Bool.eq_true_of_not_eq_false hlt); omega
        rw [hnlt, ih (by omega) hr _ _ hu' hv', hxor_eq, Nat.add_sub_cancel_left]
      · have hu' : u < 2 ^ d := Nat.blt_eq.mp hbu
        have hv' : v < 2 ^ d := Nat.blt_eq.mp hbv
        have hlt_xor : u ^^^ v < 2 ^ d := Nat.xor_lt_two_pow hu' hv'
        rw [Nat.blt_eq.mpr hlt_xor, ih (by omega) hl u v hu' hv']

private lemma valid_emp (d : ℕ) : BSet.Valid d .emp := by cases d <;> trivial

private lemma valid_ful (d : ℕ) : BSet.Valid d .ful := by cases d <;> trivial

private lemma ins_spec {d : ℕ} (hd : d ≤ 8) :
    ∀ {s : BSet}, s.Valid d → ∀ v < 2 ^ d,
      (s.ins d v).Valid d ∧
      ∀ u < 2 ^ d, (s.ins d v).mem d u = (s.mem d u || decide (u = v)) := by
  induction d with
  | zero =>
    intro s hs v hv
    obtain rfl : v = 0 := by omega
    cases s with
    | emp =>
      exact ⟨by simp [BSet.ins, BSet.Valid], fun u hu ↦ by
        obtain rfl : u = 0 := by omega
        rfl⟩
    | ful =>
      exact ⟨by simp [BSet.ins, BSet.Valid], fun u hu ↦ by
        obtain rfl : u = 0 := by omega
        rfl⟩
    | node _ _ => exact False.elim hs
  | succ d ih =>
    intro s hs v hv
    have hd_lt : d < 8 := by omega
    have hh := halfOf_succ d hd_lt
    cases s with
    | ful =>
      refine ⟨valid_ful (d + 1), fun u _ ↦ ?_⟩
      simp [BSet.ins, BSet.mem]
    | emp =>
      dsimp only [BSet.ins]; rw [hh]
      cases hbv : Nat.blt v (2 ^ d)
      · have hv_ge : 2 ^ d ≤ v := by
          by_contra hlt; exact Bool.false_ne_true (hbv.symm.trans (Nat.blt_eq.mpr (by omega)))
        have hv' : v - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hv; omega
        obtain ⟨hvr, hmr⟩ := ih (by omega) (valid_emp d) (v - 2 ^ d) hv'
        refine ⟨valid_mkNode (valid_emp d) hvr, fun u hu ↦ ?_⟩
        rw [mem_mkNode hd_lt]; cases hbu : Nat.blt u (2 ^ d)
        · have hu_ge : 2 ^ d ≤ u := by
            by_contra hlt; exact Bool.false_ne_true (hbu.symm.trans (Nat.blt_eq.mpr (by omega)))
          have hu' : u - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hu; omega
          dsimp only
          rw [hmr _ hu', BSet.mem, BSet.mem, Bool.false_or, Bool.false_or, decide_eq_decide]
          omega
        · have hu_lt : u < 2 ^ d := Nat.blt_eq.mp hbu
          dsimp only; simp [BSet.mem, show u ≠ v by omega]
      · have hv_lt : v < 2 ^ d := Nat.blt_eq.mp hbv
        obtain ⟨hvl, hml⟩ := ih (by omega) (valid_emp d) v hv_lt
        refine ⟨valid_mkNode hvl (valid_emp d), fun u hu ↦ ?_⟩
        rw [mem_mkNode hd_lt]; cases hbu : Nat.blt u (2 ^ d)
        · have hu_ge : 2 ^ d ≤ u := by
            by_contra hlt; exact Bool.false_ne_true (hbu.symm.trans (Nat.blt_eq.mpr (by omega)))
          dsimp only; simp [BSet.mem, show u ≠ v by omega]
        · have hu_lt : u < 2 ^ d := Nat.blt_eq.mp hbu
          dsimp only; rw [hml u hu_lt]; simp [BSet.mem]
    | node l r =>
      obtain ⟨hl, hr⟩ := hs
      dsimp only [BSet.ins]; rw [hh]
      cases hbv : Nat.blt v (2 ^ d)
      · have hv_ge : 2 ^ d ≤ v := by
          by_contra hlt; exact Bool.false_ne_true (hbv.symm.trans (Nat.blt_eq.mpr (by omega)))
        have hv' : v - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hv; omega
        obtain ⟨hvr, hmr⟩ := ih (by omega) hr (v - 2 ^ d) hv'
        refine ⟨valid_mkNode hl hvr, fun u hu ↦ ?_⟩
        rw [mem_mkNode hd_lt, BSet.mem, hh]; cases hbu : Nat.blt u (2 ^ d)
        · have hu_ge : 2 ^ d ≤ u := by
            by_contra hlt; exact Bool.false_ne_true (hbu.symm.trans (Nat.blt_eq.mpr (by omega)))
          have hu' : u - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hu; omega
          dsimp only
          rw [hmr _ hu', show decide (u - 2 ^ d = v - 2 ^ d) = decide (u = v) from
            decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩]
        · have hu_lt : u < 2 ^ d := Nat.blt_eq.mp hbu
          dsimp only; simp [show u ≠ v by omega]
      · have hv_lt : v < 2 ^ d := Nat.blt_eq.mp hbv
        obtain ⟨hvl, hml⟩ := ih (by omega) hl v hv_lt
        refine ⟨valid_mkNode hvl hr, fun u hu ↦ ?_⟩
        rw [mem_mkNode hd_lt, BSet.mem, hh]; cases hbu : Nat.blt u (2 ^ d)
        · have hu_ge : 2 ^ d ≤ u := by
            by_contra hlt; exact Bool.false_ne_true (hbu.symm.trans (Nat.blt_eq.mpr (by omega)))
          dsimp only; simp [show u ≠ v by omega]
        · have hu_lt : u < 2 ^ d := Nat.blt_eq.mp hbu
          dsimp only; rw [hml u hu_lt]

private def stepBSet (dm : BSet) (r : ℕ) : BSet :=
  let dm := dm.ins 8 (rot8 0 r)
  let dm := dm.ins 8 (rot8 1 r)
  let dm := dm.ins 8 (rot8 2 r)
  let dm := dm.ins 8 (rot8 3 r)
  let dm := dm.ins 8 (rot8 4 r)
  let dm := dm.ins 8 (rot8 5 r)
  let dm := dm.ins 8 (rot8 6 r)
  dm.ins 8 (rot8 7 r)

private def stepList (dm : BSet) : List ℕ → BSet
  | [] => dm
  | r :: rs => stepList (stepBSet dm r) rs

private def orbMem (r u : ℕ) : Bool :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ).any (fun c ↦ Nat.beq (rot8 c r) u)

private lemma nat_beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])

private lemma stepBSet_spec {dm : BSet} (hdm : dm.Valid 8) (r : Fin 256) :
    (stepBSet dm r.1).Valid 8 ∧
    ∀ u : Fin 256, (stepBSet dm r.1).mem 8 u.1 = (dm.mem 8 u.1 || orbMem r.1 u.1) := by
  have hr : ∀ c : Fin 8, rot8 c.1 r.1 < 2 ^ 8 := fun c ↦ rot8_lt_256 c r
  obtain ⟨hv0, hm0⟩ := ins_spec (d := 8) le_rfl hdm (rot8 0 r.1) (hr 0)
  obtain ⟨hv1, hm1⟩ := ins_spec (d := 8) le_rfl hv0 (rot8 1 r.1) (hr 1)
  obtain ⟨hv2, hm2⟩ := ins_spec (d := 8) le_rfl hv1 (rot8 2 r.1) (hr 2)
  obtain ⟨hv3, hm3⟩ := ins_spec (d := 8) le_rfl hv2 (rot8 3 r.1) (hr 3)
  obtain ⟨hv4, hm4⟩ := ins_spec (d := 8) le_rfl hv3 (rot8 4 r.1) (hr 4)
  obtain ⟨hv5, hm5⟩ := ins_spec (d := 8) le_rfl hv4 (rot8 5 r.1) (hr 5)
  obtain ⟨hv6, hm6⟩ := ins_spec (d := 8) le_rfl hv5 (rot8 6 r.1) (hr 6)
  obtain ⟨hv7, hm7⟩ := ins_spec (d := 8) le_rfl hv6 (rot8 7 r.1) (hr 7)
  refine ⟨hv7, fun u ↦ ?_⟩
  have hu : u.1 < 2 ^ 8 := u.2
  rw [stepBSet]
  rw [hm7 u.1 hu, hm6 u.1 hu, hm5 u.1 hu, hm4 u.1 hu, hm3 u.1 hu, hm2 u.1 hu, hm1 u.1 hu,
    hm0 u.1 hu]
  simp only [orbMem, List.any_cons, List.any_nil, Bool.or_false, nat_beq_eq_decide,
    eq_comm (b := u.1)]
  cases dm.mem 8 u.1 <;> simp [Bool.or_assoc]

private def placeVertex (dm : BSet) (u : ℕ) : ℕ → List (List ℕ) → Option (List (List ℕ))
  | _, [] => none
  | 0, cl :: rest =>
    if cl.all (fun w ↦ dm.memXor 8 w u) then some ((u :: cl) :: rest) else none
  | c + 1, cl :: rest =>
    match placeVertex dm u c rest with
    | some rest' => some (cl :: rest')
    | none => none

private def checkCoverAux (dm : BSet) : List ℕ → List ℕ → List (List ℕ) → Bool
  | [], _, _ => true
  | _ :: _, [], _ => false
  | u :: us, c :: cs, buckets =>
    match placeVertex dm u c buckets with
    | some buckets' => checkCoverAux dm us cs buckets'
    | none => false

private inductive IndepCert where
  | cover : List ℕ → IndepCert
  | branch : ℕ → IndepCert → IndepCert → IndepCert

private def takeN : ℕ → List ℕ → (List ℕ × List ℕ)
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | n + 1, x :: xs => let (a, b) := takeN n xs; (x :: a, b)

private def decCert : ℕ → List ℕ → (IndepCert × List ℕ)
  | 0, rest => (.cover [], rest)
  | fuel + 1, 0 :: v :: rest =>
    let (s, rest1) := decCert fuel rest
    let (t, rest2) := decCert fuel rest1
    (.branch v s t, rest2)
  | _ + 1, 1 :: m :: rest =>
    let (cols, rest1) := takeN m rest
    (.cover cols, rest1)
  | _ + 1, _ => (.cover [], [])

private def verifyCert (dm : BSet) (k : ℕ) (cand : List ℕ) : IndepCert → Bool
  | .cover cols =>
    match k with
    | 0 => false
    | k' + 1 => checkCoverAux dm cand cols (List.replicate k' [])
  | .branch v skip take =>
    match k with
    | 0 => false
    | k' + 1 =>
      let sSkip := cand.filter (fun u ↦ !(Nat.beq u v))
      let sTake := sSkip.filter (fun u ↦ !dm.memXor 8 v u)
      verifyCert dm (k' + 1) sSkip skip && verifyCert dm k' sTake take

private def checkProgs (dm : BSet) : List (ℕ × List ℕ) → Bool
  | [] => true
  | (r, prog) :: rest =>
    let cand := (List.range 256).filter fun u ↦
      !(Nat.beq u 0) && !(Nat.beq u r) && !dm.mem 8 u && !dm.memXor 8 r u
    verifyCert dm 8 cand (decCert 20 prog).1 && checkProgs (stepBSet dm r) rest

private def IsPredIndep (pred : Fin 256 → Bool) (T : Finset (Fin 256)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → pred (xorFin256 a b) = false

private def BucketClique (pred : Fin 256 → Bool) (cl : List ℕ) : Prop :=
  ∀ a ∈ cl, ∃ ha : a < 256, ∀ b ∈ cl, a ≠ b → ∀ hb : b < 256,
    pred (xorFin256 ⟨a, ha⟩ ⟨b, hb⟩) = true

private lemma placeVertex_spec {pred : Fin 256 → Bool} {bdm : BSet} (hv : bdm.Valid 8)
    (hm : ∀ x : Fin 256, bdm.mem 8 x.1 = pred x)
    (hsym : ∀ a b : Fin 256, pred (xorFin256 a b) = pred (xorFin256 b a))
    {u c : ℕ} (hu : u < 256) {buckets buckets' : List (List ℕ)}
    (hb : ∀ cl ∈ buckets, BucketClique pred cl)
    (hp : placeVertex bdm u c buckets = some buckets') :
    buckets'.length = buckets.length ∧
    (∀ cl ∈ buckets', BucketClique pred cl) ∧
    (∃ cl ∈ buckets', u ∈ cl) ∧
    (∀ x, (∃ cl ∈ buckets, x ∈ cl) → ∃ cl ∈ buckets', x ∈ cl) := by
  induction c generalizing buckets buckets' with
  | zero =>
    cases buckets with
    | nil => simp [placeVertex] at hp
    | cons cl rest =>
      simp only [placeVertex] at hp
      split at hp
      · rename_i hall
        obtain rfl : (u :: cl) :: rest = buckets' := Option.some.inj hp
        have hcl0 : BucketClique pred cl := hb cl List.mem_cons_self
        have hcl' : BucketClique pred (u :: cl) := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hacl
          · refine ⟨hu, fun b hb' hab hb256 ↦ ?_⟩
            rcases List.mem_cons.mp hb' with rfl | hbcl
            · exact absurd rfl hab
            · have hmx := (List.all_eq_true.mp hall) b hbcl
              rw [memXor_eq le_rfl hv _ _ hb256 hu,
                hm ⟨b ^^^ a, Nat.xor_lt_two_pow (n := 8) hb256 hu⟩] at hmx
              rw [hsym]; exact hmx
          · obtain ⟨ha256, hcl_a⟩ := hcl0 a hacl
            refine ⟨ha256, fun b hb' hab hb256 ↦ ?_⟩
            rcases List.mem_cons.mp hb' with rfl | hbcl
            · have hmx := (List.all_eq_true.mp hall) a hacl
              rw [memXor_eq le_rfl hv _ _ ha256 hb256,
                hm ⟨a ^^^ b, Nat.xor_lt_two_pow (n := 8) ha256 hb256⟩] at hmx
              exact hmx
            · exact hcl_a b hbcl hab hb256
        refine ⟨rfl, fun cl' hcl_mem ↦ ?_, ⟨u :: cl, List.mem_cons_self, List.mem_cons_self⟩,
          fun x ⟨cl', hcl_mem, hx⟩ ↦ ?_⟩
        · rcases List.mem_cons.mp hcl_mem with rfl | hrest
          · exact hcl'
          · exact hb cl' (List.mem_cons_of_mem _ hrest)
        · rcases List.mem_cons.mp hcl_mem with hcl_eq | hrest
          · exact ⟨u :: cl, List.mem_cons_self, List.mem_cons_of_mem _ (hcl_eq ▸ hx)⟩
          · exact ⟨cl', List.mem_cons_of_mem _ hrest, hx⟩
      · cases hp
  | succ c ih =>
    cases buckets with
    | nil => simp [placeVertex] at hp
    | cons cl rest =>
      simp only [placeVertex] at hp
      cases hsub : placeVertex bdm u c rest with
      | none => simp [hsub] at hp
      | some rest' =>
        simp only [hsub, Option.some.injEq] at hp
        obtain rfl : cl :: rest' = buckets' := hp
        obtain ⟨hlen, hcl_r, hu_r, hex_r⟩ :=
          ih (fun cl' hcl' ↦ hb cl' (List.mem_cons_of_mem _ hcl')) hsub
        refine ⟨by simp [hlen], fun cl' hcl' ↦ ?_, ?_, fun x ⟨cl', hcl', hx⟩ ↦ ?_⟩
        · rcases List.mem_cons.mp hcl' with hcl_eq | hrest
          · exact hcl_eq ▸ hb cl List.mem_cons_self
          · exact hcl_r cl' hrest
        · obtain ⟨cl', hcl', hu'⟩ := hu_r
          exact ⟨cl', List.mem_cons_of_mem _ hcl', hu'⟩
        · rcases List.mem_cons.mp hcl' with hcl_eq | hrest
          · exact ⟨cl, List.mem_cons_self, hcl_eq ▸ hx⟩
          · obtain ⟨cl'', hcl'', hx''⟩ := hex_r x ⟨cl', hrest, hx⟩
            exact ⟨cl'', List.mem_cons_of_mem _ hcl'', hx''⟩

private lemma checkCoverAux_spec {pred : Fin 256 → Bool} {bdm : BSet} (hv : bdm.Valid 8)
    (hm : ∀ x : Fin 256, bdm.mem 8 x.1 = pred x)
    (hsym : ∀ a b : Fin 256, pred (xorFin256 a b) = pred (xorFin256 b a))
    {us cs : List ℕ} {buckets : List (List ℕ)}
    (hus : ∀ u ∈ us, u < 256) (hb : ∀ cl ∈ buckets, BucketClique pred cl)
    (hchk : checkCoverAux bdm us cs buckets = true) :
    ∃ buckets' : List (List ℕ), buckets'.length = buckets.length ∧
      (∀ cl ∈ buckets', BucketClique pred cl) ∧
      (∀ x, (x ∈ us ∨ ∃ cl ∈ buckets, x ∈ cl) → ∃ cl ∈ buckets', x ∈ cl) := by
  induction us generalizing cs buckets with
  | nil =>
    exact ⟨buckets, rfl, hb, fun x hx ↦ Or.elim hx (fun h ↦ by simp at h) fun h ↦ h⟩
  | cons u us' ih =>
    cases cs with
    | nil => simp [checkCoverAux] at hchk
    | cons c cs' =>
      simp only [checkCoverAux] at hchk
      cases hp : placeVertex bdm u c buckets with
      | none => simp [hp] at hchk
      | some b1 =>
        simp only [hp] at hchk
        obtain ⟨hlen1, hb1, hu1, hex1⟩ :=
          placeVertex_spec hv hm hsym (hus u List.mem_cons_self) hb hp
        obtain ⟨buckets', hlen', hb', hex'⟩ :=
          ih (fun w hw ↦ hus w (List.mem_cons_of_mem _ hw)) hb1 hchk
        refine ⟨buckets', hlen'.trans hlen1, hb', fun x hx ↦ hex' x ?_⟩
        rcases hx with hx | hxb
        · rcases List.mem_cons.mp hx with rfl | hxus
          · exact Or.inr hu1
          · exact Or.inl hxus
        · exact Or.inr (hex1 x hxb)

private lemma verifyCert_spec {pred : Fin 256 → Bool} {bdm : BSet} (hv : bdm.Valid 8)
    (hm : ∀ x : Fin 256, bdm.mem 8 x.1 = pred x)
    (hsym : ∀ a b : Fin 256, pred (xorFin256 a b) = pred (xorFin256 b a)) :
    ∀ (cert : IndepCert) (k : ℕ) (cand : List ℕ) {T : Finset (Fin 256)},
      (∀ u ∈ cand, u < 256) →
      verifyCert bdm k cand cert = true →
      IsPredIndep pred T →
      (∀ x ∈ T, x.1 ∈ cand) →
      T.card < k := by
  intro cert; induction cert with
  | cover cols =>
    intro k cand T hcand hchk hT hsub
    cases k with
    | zero => simp [verifyCert] at hchk
    | succ k' =>
      simp only [verifyCert] at hchk
      have hb0 : ∀ cl ∈ List.replicate k' ([] : List ℕ), BucketClique pred cl := by
        intro cl hcl; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hcl; intro a ha; simp at ha
      obtain ⟨buckets', hlen, hb', hcov⟩ :=
        checkCoverAux_spec hv hm hsym hcand hb0 hchk
      rw [List.length_replicate] at hlen
      have hex_idx : ∀ x ∈ T, ∃ i : Fin k', x.1 ∈ buckets'[i.1]'(hlen ▸ i.2) := fun x hx ↦ by
        obtain ⟨cl, hcl, hxin⟩ := hcov x.1 (Or.inl (hsub x hx))
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcl
        exact ⟨⟨i, hlen ▸ hi⟩, hxin⟩
      choose f hf using hex_idx
      let g : Fin 256 → ℕ := fun x ↦ if hx : x ∈ T then (f x hx).1 else 0
      have hinj : Set.InjOn g (T : Set (Fin 256)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe] at ha hb
        simp only [g, ha, hb, ↓reduceDIte] at hab
        by_contra hne
        have hcl : BucketClique pred (buckets'[(f a ha).1]'(hlen ▸ (f a ha).2)) :=
          hb' _ (List.getElem_mem _)
        obtain ⟨ha256, hcl_a⟩ := hcl a.1 (hf a ha)
        have hget : buckets'[(f b hb).1]'(hlen ▸ (f b hb).2) =
            buckets'[(f a ha).1]'(hlen ▸ (f a ha).2) := by
          congr 1; exact hab.symm
        have hmem_b : b.1 ∈ buckets'[(f a ha).1]'(hlen ▸ (f a ha).2) := hget ▸ hf b hb
        have htrue := hcl_a b.1 hmem_b (Fin.val_ne_of_ne hne) b.2
        have hfalse := hT a ha b hb hne
        have hpeq : pred (xorFin256 ⟨a.1, ha256⟩ ⟨b.1, b.2⟩) = pred (xorFin256 a b) := rfl
        rw [hpeq, hfalse] at htrue
        exact Bool.false_ne_true htrue
      have hcard : T.card ≤ (Finset.range k').card :=
        Finset.card_le_card_of_injOn g (fun x hx ↦ Finset.mem_range.mpr (by
          dsimp only [g]
          split_ifs with hx'
          · exact (f x hx').2
          · exact absurd hx hx')) hinj
      rw [Finset.card_range] at hcard
      exact Nat.lt_succ_of_le hcard
  | branch v skip take ih_skip ih_take =>
    intro k cand T hcand hchk hT hsub
    cases k with
    | zero => simp [verifyCert] at hchk
    | succ k' =>
      simp only [verifyCert, Bool.and_eq_true] at hchk
      by_cases hvT : ∃ x₀ ∈ T, x₀.1 = v
      · rcases hvT with ⟨x₀, hx₀, rfl⟩
        let T' := T.erase x₀
        have hsub' : ∀ y ∈ T', y.1 ∈ (cand.filter (fun u ↦ !(Nat.beq u x₀.1))).filter
            (fun u ↦ !bdm.memXor 8 x₀.1 u) := fun y hy ↦ by
          obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hy
          rw [List.mem_filter, List.mem_filter]
          refine ⟨⟨hsub y hyT, by simp [nat_beq_eq_decide, Fin.val_ne_of_ne hyx]⟩, ?_⟩
          rw [Bool.not_eq_true', memXor_eq le_rfl hv x₀.1 y.1 x₀.2 y.2,
            ← xorFin256_val x₀ y, hm (xorFin256 x₀ y)]
          exact hT x₀ hx₀ y hyT hyx.symm
        have hlt := ih_take k' _ (fun u hu ↦ hcand u
          (List.mem_filter.mp (List.mem_filter.mp hu).1).1) hchk.2
          (fun a ha b hb ↦ hT a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)) hsub'
        rw [← Finset.card_erase_add_one hx₀]
        omega
      · push Not at hvT
        have hsub' : ∀ y ∈ T, y.1 ∈ cand.filter (fun u ↦ !(Nat.beq u v)) := fun y hy ↦
          List.mem_filter.mpr ⟨hsub y hy, by simp [nat_beq_eq_decide, hvT y hy]⟩
        exact ih_skip (k' + 1) _ (fun u hu ↦ hcand u (List.mem_filter.mp hu).1) hchk.1 hT hsub'

private def corrOrbitReps : List ℕ :=
  [255, 127, 85, 91, 111, 21, 31, 43, 47, 55, 87, 37, 59, 61, 63, 95, 23, 45, 53, 119, 39, 29]

private lemma rotFin256_add (c d : Fin 8) (m : Fin 256) :
    rotFin256 c (rotFin256 d m) = rotFin256 (c + d) m := by
  have h1 : ∀ a : ℕ, a < 8 →
      allPow 8 0 (fun k ↦ rot8 1 (rot8 a k) == rot8 ((1 + a) % 8) k) = true := by
    intro a ha; interval_cases a <;> decide
  have hstep : ∀ a : ℕ, a < 8 → ∀ k : ℕ, k < 256 →
      rot8 1 (rot8 a k) = rot8 ((1 + a) % 8) k := fun a ha k hk ↦
    beq_iff_eq.mp ((allPow8_iff.mp (h1 a ha)) k hk)
  have h0 : ∀ k : ℕ, k < 256 → rot8 0 k = k := fun k hk ↦
    beq_iff_eq.mp ((allPow8_iff.mp (by decide : allPow 8 0 (fun k ↦
      rot8 0 k == k) = true)) k hk)
  have hlt : ∀ a : ℕ, a < 8 → ∀ k : ℕ, k < 256 → rot8 a k < 256 := fun a ha k hk ↦
    rot8_lt_256 ⟨a, ha⟩ ⟨k, hk⟩
  have hadd : ∀ (a : ℕ), a < 8 → ∀ (b : ℕ), b < 8 → ∀ (k : ℕ), k < 256 →
      rot8 a (rot8 b k) = rot8 ((a + b) % 8) k := by
    intro a ha
    induction a with
    | zero =>
      intro b hb k hk
      rw [h0 _ (hlt b hb k hk), Nat.zero_add, Nat.mod_eq_of_lt hb]
    | succ a ih =>
      intro b hb k hk
      have ha8 : a < 8 := by omega
      have h1a : (1 + a) % 8 = a + 1 := by rw [Nat.add_comm 1 a, Nat.mod_eq_of_lt ha]
      have hmod : (1 + (a + b) % 8) % 8 = (a + 1 + b) % 8 := by
        rw [Nat.add_mod 1 ((a + b) % 8) 8, Nat.mod_mod, ← Nat.add_mod 1 (a + b) 8]
        congr 1; omega
      calc rot8 (a + 1) (rot8 b k)
          = rot8 ((1 + a) % 8) (rot8 b k) := by rw [h1a]
        _ = rot8 1 (rot8 a (rot8 b k)) := (hstep a ha8 (rot8 b k) (hlt b hb k hk)).symm
        _ = rot8 1 (rot8 ((a + b) % 8) k) := by rw [ih ha8 b hb k hk]
        _ = rot8 ((1 + (a + b) % 8) % 8) k :=
            hstep ((a + b) % 8) (Nat.mod_lt _ (by decide)) k hk
        _ = rot8 ((a + 1 + b) % 8) k := by rw [hmod]
  exact Fin.ext (hadd c.1 c.2 d.1 d.2 m.1 m.2)

private lemma orbMem_props {r : Fin 256} (hr : r.1 ∈ corrOrbitReps) :
    r ≠ 0 ∧ orbMem r.1 0 = false ∧
    (∀ (c : Fin 8) (m : Fin 256), orbMem r.1 (rotFin256 c m).1 = orbMem r.1 m.1) ∧
    (∀ m : Fin 256, orbMem r.1 m.1 = true → ∃ c : Fin 8, rotFin256 c m = r) := by
  have hall : corrOrbitReps.all (fun x ↦ (x != 0) && !orbMem x 0) = true := by decide
  have h := (List.all_eq_true.mp hall) r.1 hr
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  have hlt8 : ∀ k ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ), k < 8 := by decide
  have h0 : ∀ x : Fin 256, rotFin256 0 x = x := fun x ↦
    Fin.ext (beq_iff_eq.mp ((allPow8_iff.mp (by decide : allPow 8 0 (fun k ↦
      rot8 0 k == k) = true)) x.1 x.2))
  have horb_iff : ∀ m : Fin 256, orbMem r.1 m.1 = true ↔ ∃ d : Fin 8, rotFin256 d r = m := by
    intro m; simp only [orbMem, List.any_eq_true, Nat.beq_eq]
    constructor
    · rintro ⟨d, hd_mem, hdr⟩
      exact ⟨⟨d, hlt8 d hd_mem⟩, Fin.ext hdr⟩
    · rintro ⟨⟨d, hd⟩, rfl⟩
      refine ⟨d, ?_, rfl⟩
      interval_cases d <;> decide
  have hinv8 : ∀ a : Fin 8,
      (⟨(8 - a.1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) + a = 0 := fun ⟨an, ha⟩ ↦ by
    apply Fin.ext; change ((8 - an) % 8 + an) % 8 = 0; interval_cases an <;> decide
  refine ⟨Fin.ne_of_val_ne h.1, h.2, fun c m ↦ ?_, fun m hm ↦ ?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [horb_iff, horb_iff]
    constructor
    · rintro ⟨d, hd⟩
      let nc : Fin 8 := ⟨(8 - c.1) % 8, Nat.mod_lt _ (by decide)⟩
      refine ⟨nc + d, ?_⟩
      calc rotFin256 (nc + d) r
          = rotFin256 nc (rotFin256 d r) := (rotFin256_add nc d r).symm
        _ = rotFin256 nc (rotFin256 c m) := by rw [hd]
        _ = rotFin256 (nc + c) m := rotFin256_add nc c m
        _ = rotFin256 0 m := by rw [hinv8 c]
        _ = m := h0 m
    · rintro ⟨d, rfl⟩
      exact ⟨c + d, (rotFin256_add c d r).symm⟩
  · obtain ⟨d, rfl⟩ := (horb_iff m).mp hm
    let nd : Fin 8 := ⟨(8 - d.1) % 8, Nat.mod_lt _ (by decide)⟩
    refine ⟨nd, ?_⟩
    rw [rotFin256_add, hinv8 d, h0]

private def dm0 : BSet := BSet.ofNat 8 0 corrDiffMask

private def prog0 : List ℕ :=
  [0, 165, 0, 210, 0, 105, 0, 163, 0, 113, 0, 197, 0, 226, 0, 232, 0,
   209, 1, 65, 0, 2, 3, 3, 3, 1, 1, 3, 3, 0, 4, 0, 5, 5, 4, 5, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 4, 4,
   0, 0, 1, 5, 3, 6, 0, 1, 5, 2, 2, 2, 0, 2, 1, 1, 6, 1, 1, 1, 1, 1, 1, 3, 1, 1, 6, 6, 2, 6, 1, 1,
   0, 0, 2, 4, 1, 0, 142, 0, 150, 1, 39, 1, 1, 0, 0, 1, 1, 1, 5, 4, 2, 2, 2, 1, 5, 2, 4, 0, 2, 1,
   3, 4, 0, 2, 3, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 3, 3, 3, 0, 0, 1, 27, 0, 0, 1, 0, 0, 0, 0, 3, 2, 2,
   1, 1, 0, 3, 2, 1, 1, 0, 2, 2, 1, 4, 1, 0, 0, 4, 1, 1, 21, 0, 0, 1, 1, 0, 0, 2, 0, 3, 1, 2, 2, 0,
   1, 1, 0, 3, 3, 4, 1, 4, 0, 71, 0, 116, 0, 75, 1, 38, 0, 1, 5, 3, 3, 0, 2, 0, 2, 0, 0, 2, 0, 0,
   0, 0, 0, 2, 2, 2, 0, 0, 1, 1, 0, 1, 1, 4, 1, 3, 4, 3, 3, 1, 4, 5, 0, 1, 1, 26, 1, 0, 3, 3, 1, 2,
   1, 0, 4, 1, 0, 0, 0, 0, 0, 2, 0, 3, 2, 1, 1, 0, 2, 4, 1, 0, 1, 21, 0, 0, 0, 1, 1, 4, 0, 2, 2, 1,
   1, 0, 2, 3, 1, 3, 3, 0, 1, 2, 2, 1, 21, 0, 2, 2, 2, 1, 3, 3, 3, 0, 0, 0, 1, 1, 2, 1, 0, 0, 1, 1,
   4, 0, 0, 92, 0, 90, 1, 39, 0, 5, 1, 1, 1, 1, 1, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1,
   3, 0, 2, 3, 0, 5, 4, 4, 4, 1, 1, 3, 3, 3, 3, 0, 0, 182, 1, 26, 1, 3, 0, 0, 0, 0, 0, 0, 4, 3, 0,
   0, 1, 1, 2, 1, 1, 2, 2, 2, 0, 0, 1, 1, 2, 1, 1, 13, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 1, 1, 1,
   21, 0, 2, 0, 1, 1, 0, 0, 3, 3, 0, 3, 2, 2, 1, 1, 1, 1, 0, 0, 2, 4, 0, 139, 0, 184, 0, 180, 1,
   39, 2, 3, 0, 0, 3, 4, 1, 1, 3, 5, 1, 5, 1, 5, 1, 1, 1, 0, 3, 3, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0,
   0, 0, 2, 0, 1, 4, 4, 0, 1, 27, 2, 1, 1, 1, 1, 0, 0, 3, 2, 0, 2, 0, 2, 0, 0, 0, 0, 3, 3, 4, 4, 0,
   1, 0, 4, 1, 1, 1, 21, 2, 0, 0, 3, 3, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 3, 2, 2, 4, 0, 1, 21, 0,
   1, 1, 1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 2, 1, 1, 2, 4, 0, 2, 2, 0, 184, 0, 226, 0, 213, 0, 197, 1,
   38, 3, 0, 0, 3, 4, 2, 2, 5, 1, 1, 2, 2, 2, 0, 5, 4, 1, 1, 1, 1, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 3,
   4, 0, 0, 1, 1, 2, 0, 0, 180, 1, 27, 0, 0, 3, 3, 1, 1, 4, 1, 1, 1, 0, 4, 2, 2, 2, 2, 0, 0, 0, 0,
   0, 0, 0, 2, 0, 1, 0, 1, 16, 0, 0, 2, 0, 0, 1, 2, 1, 1, 0, 0, 2, 0, 0, 1, 0, 0, 164, 1, 24, 0, 0,
   3, 3, 1, 1, 4, 1, 1, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 0, 0, 2, 0, 0, 1, 1, 1,
   0, 0, 2, 0, 0, 0, 1, 22, 0, 0, 0, 1, 3, 1, 1, 1, 1, 1, 3, 2, 2, 2, 0, 3, 0, 0, 2, 2, 4, 2, 1,
   22, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 3, 2, 2, 2, 0, 3, 1, 3, 2, 4, 1, 0, 113, 0, 209, 0, 180, 1,
   40, 0, 2, 3, 3, 3, 0, 0, 5, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 5, 0, 1, 3, 5, 0, 4, 2, 2, 2,
   2, 2, 1, 0, 0, 2, 4, 4, 4, 1, 27, 4, 3, 3, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 3, 2,
   2, 1, 2, 1, 2, 2, 0, 232, 1, 22, 0, 0, 0, 0, 3, 1, 1, 0, 1, 1, 1, 0, 3, 3, 2, 2, 2, 2, 2, 4, 2,
   1, 1, 16, 3, 1, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 2, 2, 1, 1, 1, 21, 3, 0, 0, 1, 1, 0, 0, 4, 2, 2,
   1, 1, 2, 3, 2, 0, 1, 1, 1, 0, 0, 0, 71, 0, 139, 1, 40, 0, 0, 4, 5, 2, 3, 3, 0, 0, 0, 0, 4, 2, 1,
   1, 1, 2, 0, 1, 1, 1, 5, 2, 1, 2, 1, 1, 2, 2, 1, 2, 1, 4, 3, 0, 0, 0, 0, 3, 3, 0, 181, 1, 28, 0,
   0, 3, 3, 0, 2, 0, 0, 0, 4, 0, 0, 1, 1, 1, 1, 3, 1, 1, 1, 1, 4, 2, 0, 0, 2, 2, 2, 1, 10, 2, 2, 1,
   0, 0, 0, 0, 1, 0, 1, 0, 184, 1, 28, 1, 4, 2, 1, 2, 3, 0, 0, 0, 1, 1, 0, 0, 0, 2, 1, 4, 0, 0, 1,
   1, 0, 0, 3, 1, 3, 3, 2, 1, 10, 0, 0, 2, 1, 1, 0, 1, 0, 0, 2, 0, 105, 0, 92, 0, 142, 1, 39, 0, 5,
   0, 0, 1, 1, 1, 0, 1, 0, 4, 0, 3, 3, 0, 3, 0, 0, 1, 3, 0, 3, 5, 0, 4, 2, 2, 2, 2, 1, 1, 1, 1, 2,
   1, 2, 4, 2, 1, 1, 27, 0, 0, 0, 1, 1, 1, 0, 0, 3, 0, 4, 1, 4, 0, 0, 1, 1, 0, 4, 2, 0, 3, 2, 1, 3,
   2, 2, 0, 139, 1, 27, 1, 4, 1, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 1, 4, 1, 3, 3, 3, 0, 0, 0, 0, 0, 1,
   3, 2, 1, 14, 0, 1, 0, 0, 0, 2, 0, 0, 1, 1, 0, 2, 2, 3, 1, 20, 0, 3, 3, 1, 0, 2, 4, 4, 0, 2, 1,
   0, 2, 0, 1, 1, 1, 0, 2, 0, 0, 116, 0, 184, 1, 41, 4, 4, 0, 0, 5, 0, 1, 3, 0, 3, 1, 1, 2, 1, 1,
   1, 1, 1, 3, 1, 1, 1, 0, 3, 4, 0, 0, 5, 2, 0, 2, 0, 0, 2, 2, 2, 2, 2, 2, 5, 0, 1, 30, 3, 3, 2, 0,
   2, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 2, 0, 3, 4, 0, 3, 4, 4, 2, 2, 0, 29, 1, 29, 0,
   0, 3, 0, 1, 0, 1, 1, 1, 1, 1, 4, 1, 1, 4, 0, 0, 3, 2, 0, 0, 0, 2, 2, 2, 2, 2, 3, 0, 0, 232, 1,
   19, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 2, 2, 0, 0, 3, 2, 0, 2, 0, 1, 9, 2, 0, 0, 0, 0, 1, 1, 0, 1]

private def prog1 : List ℕ :=
  [0, 165, 0, 212, 0, 210, 0, 220, 0, 157, 0, 201, 0, 142, 0, 182, 0,
   241, 0, 184, 0, 199, 0, 69, 0, 81, 1, 67, 1, 4, 4, 0, 0, 4, 4, 4, 5, 5, 5, 1, 1, 5, 5, 0, 0, 2,
   3, 2, 3, 1, 3, 3, 0, 2, 3, 0, 2, 3, 0, 0, 0, 0, 0, 0, 4, 0, 0, 3, 1, 0, 1, 0, 2, 1, 1, 1, 1, 1,
   1, 1, 5, 2, 1, 6, 2, 6, 1, 6, 6, 0, 2, 6, 4, 3, 1, 0, 232, 0, 218, 0, 228, 1, 43, 4, 0, 0, 1, 5,
   5, 0, 0, 2, 3, 3, 0, 2, 3, 0, 2, 3, 0, 0, 0, 0, 0, 0, 1, 0, 3, 4, 0, 4, 0, 2, 1, 2, 5, 2, 1, 1,
   0, 1, 1, 1, 3, 1, 1, 23, 0, 0, 1, 4, 0, 0, 0, 0, 3, 0, 2, 2, 1, 0, 0, 1, 3, 1, 0, 0, 2, 1, 2, 1,
   23, 0, 1, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 1, 4, 1, 3, 2, 1, 1, 2, 1, 1, 19, 0, 0, 2, 1, 1,
   1, 2, 4, 1, 2, 1, 0, 1, 0, 0, 2, 3, 3, 0, 0, 139, 0, 173, 0, 180, 1, 43, 0, 0, 4, 4, 5, 1, 0, 0,
   2, 2, 2, 2, 2, 0, 1, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 5, 1, 1, 1, 1, 3, 3, 3, 3, 0,
   1, 3, 3, 1, 28, 0, 0, 3, 1, 1, 1, 0, 0, 2, 1, 2, 2, 0, 0, 0, 0, 3, 2, 4, 1, 1, 3, 2, 0, 0, 0, 0,
   3, 1, 23, 0, 1, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 3, 1, 1, 1, 1, 0, 1, 0, 3, 4, 0, 1, 19, 2, 0, 0,
   1, 0, 4, 1, 1, 1, 2, 1, 1, 3, 0, 0, 3, 0, 2, 2, 0, 58, 0, 147, 1, 40, 1, 1, 3, 0, 0, 3, 3, 1, 5,
   5, 5, 1, 2, 0, 0, 2, 1, 1, 2, 0, 2, 2, 0, 0, 0, 0, 0, 3, 0, 0, 1, 1, 0, 2, 4, 4, 4, 0, 4, 3, 0,
   237, 1, 24, 1, 0, 0, 0, 1, 0, 1, 3, 3, 0, 0, 0, 0, 0, 1, 0, 1, 4, 2, 2, 0, 2, 0, 2, 1, 8, 0, 1,
   0, 2, 0, 1, 0, 0, 1, 23, 0, 2, 1, 3, 0, 0, 3, 3, 0, 0, 0, 1, 1, 2, 1, 1, 1, 0, 0, 4, 2, 1, 2, 0,
   199, 0, 69, 1, 40, 0, 4, 1, 1, 4, 4, 1, 3, 3, 0, 0, 3, 3, 1, 3, 5, 0, 5, 5, 4, 0, 1, 1, 0, 0, 0,
   0, 0, 0, 0, 2, 2, 2, 0, 2, 1, 1, 2, 2, 0, 0, 226, 1, 23, 0, 0, 2, 1, 3, 0, 3, 1, 3, 4, 2, 0, 0,
   1, 1, 3, 1, 1, 0, 0, 0, 2, 2, 1, 8, 1, 2, 0, 0, 0, 1, 1, 0, 1, 22, 2, 0, 0, 0, 0, 0, 2, 3, 2, 2,
   3, 1, 3, 4, 2, 3, 0, 1, 1, 1, 1, 1, 0, 46, 0, 203, 1, 40, 1, 5, 0, 0, 3, 2, 5, 2, 2, 1, 1, 1, 2,
   0, 0, 4, 1, 1, 0, 4, 3, 0, 4, 3, 0, 0, 0, 0, 0, 3, 0, 3, 4, 0, 0, 1, 2, 2, 5, 3, 0, 236, 1, 22,
   1, 0, 3, 4, 3, 1, 1, 1, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0, 2, 2, 1, 0, 1, 14, 0, 2, 1, 2, 0, 0, 0, 0,
   1, 1, 3, 1, 1, 0, 1, 23, 1, 3, 2, 1, 1, 0, 0, 4, 1, 0, 0, 0, 0, 3, 1, 4, 0, 2, 2, 1, 0, 2, 3, 0,
   199, 0, 241, 0, 156, 1, 39, 1, 3, 3, 0, 0, 3, 3, 4, 4, 4, 1, 1, 4, 0, 0, 2, 2, 2, 0, 0, 1, 0, 0,
   1, 1, 1, 1, 2, 1, 5, 2, 5, 1, 0, 0, 0, 0, 5, 5, 0, 237, 0, 226, 1, 28, 3, 2, 0, 0, 2, 2, 2, 4,
   1, 0, 0, 3, 0, 0, 1, 0, 0, 1, 1, 1, 1, 4, 3, 1, 0, 0, 0, 0, 1, 15, 1, 2, 0, 1, 0, 2, 1, 0, 3, 0,
   1, 0, 3, 2, 0, 1, 9, 0, 1, 0, 1, 0, 1, 2, 0, 2, 1, 22, 1, 1, 0, 0, 1, 1, 0, 2, 2, 1, 2, 0, 0, 3,
   4, 3, 0, 0, 0, 3, 4, 4, 1, 22, 2, 2, 0, 0, 0, 2, 1, 1, 1, 1, 1, 0, 3, 3, 3, 0, 4, 0, 0, 0, 4, 4,
   0, 199, 0, 241, 0, 81, 1, 39, 0, 3, 1, 1, 1, 3, 3, 4, 3, 4, 0, 0, 4, 1, 2, 2, 2, 3, 1, 1, 5, 0,
   0, 2, 0, 0, 0, 0, 0, 4, 2, 0, 2, 5, 0, 1, 1, 5, 0, 0, 227, 1, 23, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0,
   0, 3, 1, 1, 0, 2, 2, 3, 1, 0, 0, 3, 3, 1, 9, 1, 0, 1, 0, 0, 2, 0, 1, 2, 1, 21, 2, 2, 0, 0, 2, 0,
   2, 1, 3, 2, 1, 1, 0, 0, 3, 0, 3, 1, 1, 1, 3, 1, 21, 0, 0, 1, 1, 1, 0, 0, 2, 3, 2, 3, 0, 2, 1, 4,
   4, 1, 0, 0, 2, 1, 0, 142, 0, 226, 0, 184, 0, 228, 0, 236, 1, 37, 0, 2, 1, 1, 2, 3, 2, 3, 5, 0,
   2, 3, 5, 1, 0, 4, 0, 0, 0, 0, 1, 4, 0, 1, 4, 0, 1, 1, 1, 1, 0, 2, 3, 1, 5, 4, 0, 1, 25, 2, 2, 1,
   2, 1, 3, 3, 2, 0, 3, 0, 4, 0, 0, 0, 0, 4, 1, 1, 0, 1, 2, 0, 1, 0, 0, 82, 0, 90, 1, 22, 1, 0, 0,
   2, 2, 2, 0, 1, 0, 1, 3, 1, 1, 1, 0, 3, 3, 4, 0, 4, 4, 0, 1, 13, 0, 1, 1, 1, 1, 0, 0, 0, 2, 2, 2,
   0, 3, 1, 13, 0, 1, 0, 1, 0, 2, 2, 2, 1, 1, 0, 3, 3, 1, 21, 0, 1, 1, 1, 1, 1, 2, 0, 0, 0, 2, 2,
   4, 4, 0, 0, 0, 0, 3, 3, 3, 1, 21, 0, 1, 1, 1, 1, 0, 0, 3, 3, 2, 0, 0, 0, 0, 2, 2, 1, 0, 0, 4, 4,
   1, 21, 0, 0, 1, 1, 0, 0, 1, 3, 2, 0, 3, 3, 4, 1, 1, 2, 0, 0, 4, 2, 2, 0, 41, 1, 41, 2, 0, 2, 2,
   3, 0, 5, 1, 1, 1, 1, 0, 0, 0, 2, 3, 2, 2, 0, 0, 3, 3, 3, 0, 5, 5, 0, 5, 1, 1, 1, 0, 0, 4, 4, 4,
   4, 0, 4, 4, 3, 1, 23, 0, 1, 1, 1, 0, 0, 2, 3, 0, 3, 3, 3, 2, 0, 2, 1, 1, 0, 0, 2, 4, 4, 4, 0,
   74, 0, 241, 0, 201, 1, 40, 2, 2, 4, 0, 0, 2, 4, 2, 3, 3, 1, 0, 0, 0, 1, 1, 5, 1, 1, 1, 5, 3, 5,
   1, 0, 0, 0, 0, 4, 4, 3, 2, 1, 0, 3, 5, 2, 0, 0, 2, 1, 27, 2, 2, 1, 3, 2, 3, 2, 1, 1, 0, 1, 0, 0,
   4, 0, 0, 0, 4, 1, 3, 0, 3, 1, 2, 0, 1, 4, 1, 25, 3, 3, 0, 0, 3, 0, 1, 1, 1, 1, 2, 2, 4, 4, 2, 0,
   0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 155, 1, 23, 1, 0, 4, 3, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 4, 3, 3, 2,
   2, 2, 2, 2, 1, 1, 14, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 0, 2, 2, 0, 1, 38, 1, 1, 0, 0, 0, 0, 1, 3,
   1, 0, 3, 4, 1, 4, 3, 4, 4, 3, 1, 5, 0, 0, 0, 0, 2, 0, 1, 3, 1, 5, 2, 1, 0, 2, 2, 2, 2, 2, 1, 34,
   2, 2, 0, 2, 2, 3, 3, 3, 0, 0, 1, 5, 1, 0, 1, 5, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1, 1, 4, 0, 1,
   2, 4, 1, 39, 0, 0, 3, 0, 0, 1, 1, 1, 1, 0, 0, 0, 3, 1, 0, 2, 4, 5, 4, 0, 0, 2, 1, 1, 1, 1, 1, 2,
   2, 2, 2, 4, 3, 3, 0, 2, 3, 5, 4]

private def prog2 : List ℕ :=
  [0, 175, 0, 190, 0, 235, 0, 58, 0, 237, 0, 231, 0, 164, 0, 199, 0,
   39, 1, 65, 6, 5, 1, 3, 3, 1, 2, 2, 4, 4, 1, 4, 3, 4, 4, 1, 4, 2, 1, 2, 3, 6, 6, 1, 6, 2, 3, 1,
   2, 3, 3, 3, 3, 2, 1, 2, 3, 2, 5, 1, 2, 2, 5, 0, 1, 0, 3, 0, 1, 0, 0, 1, 0, 0, 5, 0, 0, 5, 0, 1,
   0, 0, 5, 0, 0, 0, 123, 1, 45, 2, 2, 2, 2, 2, 2, 2, 1, 3, 1, 5, 3, 1, 3, 3, 1, 1, 3, 1, 5, 1, 3,
   1, 1, 3, 1, 4, 0, 4, 0, 4, 4, 0, 0, 0, 4, 0, 0, 5, 0, 5, 0, 4, 0, 0, 1, 21, 0, 0, 0, 1, 1, 1, 1,
   2, 0, 0, 3, 3, 2, 0, 0, 1, 2, 2, 0, 0, 2, 1, 43, 3, 3, 3, 3, 0, 1, 1, 2, 2, 2, 2, 4, 0, 0, 5, 1,
   1, 4, 0, 0, 5, 1, 3, 3, 3, 1, 4, 1, 0, 0, 1, 1, 0, 2, 2, 2, 2, 2, 4, 0, 0, 0, 5, 1, 42, 3, 0, 1,
   3, 0, 1, 3, 5, 5, 0, 1, 3, 5, 2, 1, 0, 1, 3, 2, 0, 1, 3, 0, 4, 0, 4, 2, 0, 1, 3, 2, 1, 0, 4, 1,
   4, 2, 0, 1, 2, 2, 2, 1, 35, 5, 2, 2, 0, 1, 3, 4, 0, 0, 5, 1, 4, 0, 0, 5, 1, 2, 2, 2, 1, 4, 1, 0,
   0, 0, 1, 1, 3, 3, 3, 0, 1, 4, 0, 0, 1, 33, 3, 2, 0, 1, 1, 5, 4, 0, 0, 1, 0, 0, 3, 1, 3, 2, 2, 1,
   2, 1, 4, 1, 2, 0, 0, 0, 1, 2, 5, 0, 4, 0, 0, 1, 33, 2, 3, 0, 1, 0, 0, 0, 0, 2, 2, 2, 2, 3, 3, 3,
   4, 0, 0, 4, 1, 0, 0, 2, 1, 3, 1, 1, 1, 0, 0, 0, 4, 1, 1, 27, 1, 2, 2, 0, 0, 3, 0, 0, 1, 1, 1, 0,
   1, 3, 0, 3, 0, 0, 2, 0, 4, 0, 0, 5, 0, 2, 3, 1, 28, 1, 0, 2, 0, 0, 3, 3, 0, 4, 3, 1, 2, 1, 2, 0,
   2, 0, 3, 0, 0, 0, 0, 0, 5, 0, 1, 0, 1, 1, 28, 0, 4, 1, 1, 1, 0, 0, 1, 1, 2, 0, 2, 3, 0, 0, 3, 3,
   0, 5, 3, 2, 0, 2, 0, 0, 0, 0, 0]

private def prog3 : List ℕ :=
  [0, 212, 0, 169, 0, 113, 0, 209, 0, 148, 0, 248, 0, 150, 0, 252, 0,
   205, 0, 146, 0, 201, 0, 156, 1, 62, 5, 5, 5, 5, 2, 5, 0, 0, 1, 3, 6, 5, 0, 6, 1, 1, 6, 6, 6, 2,
   0, 4, 1, 0, 0, 4, 4, 0, 0, 0, 0, 3, 3, 1, 0, 3, 3, 3, 3, 3, 0, 1, 4, 0, 4, 1, 2, 4, 1, 2, 4, 2,
   2, 2, 1, 0, 2, 1, 1, 1, 1, 1, 0, 238, 0, 41, 1, 41, 1, 1, 1, 1, 1, 0, 2, 4, 3, 3, 2, 0, 0, 2, 2,
   1, 1, 1, 2, 5, 0, 2, 5, 5, 0, 4, 4, 4, 0, 3, 0, 3, 3, 3, 3, 0, 2, 0, 0, 0, 0, 1, 27, 0, 4, 3, 0,
   1, 1, 0, 0, 3, 2, 2, 0, 4, 1, 0, 1, 2, 2, 3, 2, 1, 3, 3, 2, 0, 1, 1, 0, 199, 1, 19, 1, 1, 3, 0,
   1, 4, 0, 0, 1, 1, 2, 2, 0, 2, 2, 0, 0, 0, 0, 1, 12, 0, 1, 0, 0, 2, 2, 0, 2, 3, 0, 1, 1, 0, 231,
   0, 124, 1, 38, 1, 2, 2, 2, 5, 0, 2, 1, 1, 0, 4, 1, 1, 0, 0, 1, 0, 2, 2, 2, 0, 3, 3, 1, 3, 3, 3,
   3, 0, 4, 4, 0, 5, 0, 4, 4, 1, 0, 0, 149, 1, 24, 4, 0, 0, 0, 4, 0, 0, 2, 1, 1, 0, 0, 1, 2, 2, 2,
   2, 3, 3, 1, 1, 3, 2, 1, 1, 12, 1, 1, 0, 1, 0, 0, 2, 0, 3, 0, 0, 2, 1, 21, 1, 2, 3, 3, 1, 2, 1,
   1, 4, 0, 1, 0, 0, 0, 2, 1, 0, 0, 4, 0, 2, 0, 183, 0, 249, 0, 206, 0, 232, 1, 37, 0, 2, 4, 2, 2,
   1, 0, 2, 5, 1, 3, 0, 5, 3, 3, 1, 2, 4, 0, 1, 0, 3, 4, 3, 0, 0, 4, 1, 0, 1, 0, 2, 1, 1, 1, 1, 0,
   0, 207, 1, 21, 0, 3, 3, 0, 1, 2, 4, 0, 2, 2, 2, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 12, 1, 1, 0, 1,
   0, 0, 0, 2, 0, 3, 2, 0, 1, 19, 0, 0, 3, 3, 1, 1, 1, 1, 0, 2, 2, 2, 2, 2, 0, 0, 0, 3, 1, 1, 19,
   1, 1, 1, 0, 0, 0, 0, 0, 3, 0, 1, 2, 2, 0, 2, 0, 1, 2, 0, 1, 19, 1, 2, 0, 3, 0, 2, 3, 0, 1, 4, 3,
   1, 1, 1, 0, 0, 0, 0, 2, 0, 185, 0, 41, 1, 36, 1, 1, 1, 0, 1, 2, 0, 4, 0, 2, 2, 0, 0, 3, 5, 3, 3,
   1, 1, 1, 3, 5, 0, 2, 3, 3, 0, 4, 4, 0, 4, 4, 5, 2, 2, 0, 0, 226, 0, 231, 1, 23, 0, 0, 1, 1, 0,
   0, 2, 2, 4, 2, 2, 3, 3, 3, 0, 1, 4, 0, 3, 0, 2, 1, 1, 1, 13, 1, 2, 2, 0, 0, 3, 0, 0, 1, 0, 1, 0,
   0, 1, 12, 0, 1, 1, 1, 0, 3, 0, 2, 2, 0, 0, 0, 1, 22, 2, 2, 2, 2, 2, 0, 0, 1, 1, 1, 3, 3, 3, 0,
   0, 0, 0, 0, 1, 1, 4, 1, 0, 227, 0, 233, 0, 197, 1, 34, 2, 2, 2, 2, 0, 2, 0, 0, 1, 3, 3, 3, 3, 4,
   4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 4, 1, 1, 1, 1, 1, 5, 5, 1, 0, 185, 1, 21, 2, 2, 2, 0, 0, 1, 0,
   1, 3, 4, 0, 1, 4, 0, 0, 0, 0, 3, 1, 0, 3, 1, 10, 0, 0, 0, 0, 1, 1, 1, 2, 2, 0, 0, 199, 1, 19, 2,
   0, 0, 1, 3, 3, 1, 4, 2, 2, 0, 0, 0, 0, 1, 3, 1, 1, 1, 1, 12, 1, 0, 1, 2, 0, 1, 0, 0, 2, 2, 1, 0,
   1, 20, 3, 0, 0, 0, 0, 1, 2, 1, 2, 4, 3, 3, 0, 0, 0, 1, 1, 1, 2, 2, 0, 232, 0, 179, 0, 205, 0,
   226, 1, 34, 0, 1, 0, 1, 1, 0, 3, 0, 1, 5, 5, 0, 3, 3, 2, 1, 0, 1, 3, 4, 3, 0, 2, 2, 4, 2, 2, 0,
   2, 1, 0, 2, 4, 3, 1, 20, 0, 0, 4, 0, 2, 1, 0, 1, 1, 4, 0, 2, 1, 2, 1, 0, 3, 3, 2, 3, 1, 20, 0,
   0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 0, 0, 1, 1, 1, 3, 3, 3, 3, 1, 21, 2, 2, 2, 2, 0, 3, 0, 0, 3, 1, 1,
   1, 1, 1, 4, 0, 3, 0, 0, 4, 0, 1, 20, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 4, 3, 3, 3, 3,
   0, 205, 0, 150, 0, 118, 1, 35, 4, 0, 4, 5, 4, 1, 1, 0, 1, 0, 1, 2, 5, 1, 1, 2, 0, 2, 3, 3, 1, 1,
   2, 2, 0, 2, 3, 0, 0, 3, 1, 0, 0, 3, 0, 1, 21, 0, 2, 2, 2, 1, 3, 1, 1, 3, 0, 3, 0, 0, 1, 4, 0, 0,
   1, 4, 0, 1, 1, 19, 0, 1, 0, 1, 1, 0, 0, 1, 3, 2, 1, 3, 0, 2, 2, 2, 0, 2, 0, 1, 19, 0, 4, 0, 0,
   0, 3, 1, 1, 1, 2, 2, 2, 0, 0, 0, 3, 2, 3, 1, 0, 249, 0, 243, 1, 36, 3, 3, 3, 3, 0, 0, 2, 1, 0,
   2, 2, 2, 2, 4, 0, 0, 0, 4, 4, 4, 2, 5, 5, 5, 5, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 21, 2, 1, 0,
   0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 3, 3, 1, 4, 4, 2, 0, 1, 20, 2, 0, 0, 0, 0, 0, 2, 0, 1, 3, 2, 1,
   0, 0, 1, 1, 3, 4, 3, 0, 0, 184, 0, 232, 1, 37, 2, 2, 2, 2, 2, 3, 2, 3, 1, 1, 3, 3, 3, 0, 0, 4,
   1, 0, 4, 0, 0, 5, 5, 5, 4, 4, 0, 4, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 150, 1, 23, 2, 2, 4, 3, 4, 1,
   1, 1, 1, 1, 1, 0, 3, 0, 0, 2, 2, 2, 0, 0, 3, 0, 0, 1, 12, 0, 0, 0, 1, 1, 0, 1, 1, 2, 0, 2, 3, 1,
   18, 1, 1, 3, 3, 1, 2, 2, 2, 0, 4, 1, 0, 0, 0, 1, 0, 0, 2, 0, 163, 0, 226, 1, 36, 1, 2, 0, 0, 0,
   0, 4, 3, 0, 5, 4, 5, 2, 5, 2, 2, 0, 0, 0, 2, 4, 4, 2, 1, 3, 3, 3, 3, 1, 1, 1, 1, 1, 0, 1, 0, 0,
   184, 1, 23, 2, 0, 2, 0, 0, 4, 3, 3, 3, 3, 0, 2, 2, 0, 0, 2, 0, 1, 1, 1, 1, 1, 1, 1, 15, 1, 1, 1,
   1, 3, 2, 2, 2, 0, 3, 0, 0, 0, 0, 0, 1, 17, 1, 0, 3, 0, 4, 3, 1, 0, 1, 0, 2, 2, 2, 0, 1, 2, 0, 1,
   35, 1, 4, 1, 0, 5, 0, 3, 1, 1, 2, 0, 0, 3, 1, 5, 2, 0, 0, 2, 0, 4, 0, 1, 3, 4, 0, 4, 2, 0, 3, 3,
   1, 1, 0, 2, 0, 189, 1, 33, 4, 4, 4, 0, 0, 0, 0, 3, 3, 3, 3, 5, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0,
   1, 1, 0, 5, 2, 2, 2, 0, 2, 2, 1, 14, 1, 0, 0, 0, 1, 0, 2, 1, 2, 2, 1, 2, 0, 3]

private def prog4 : List ℕ :=
  [0, 69, 0, 154, 0, 179, 0, 245, 0, 243, 0, 220, 0, 53, 0, 114, 0,
   29, 0, 244, 1, 58, 0, 4, 6, 1, 1, 3, 1, 5, 0, 2, 0, 0, 6, 1, 2, 5, 2, 0, 2, 0, 6, 6, 3, 2, 2, 4,
   4, 4, 4, 2, 4, 1, 1, 1, 1, 3, 1, 5, 5, 5, 5, 3, 0, 2, 0, 0, 0, 0, 5, 3, 4, 3, 3, 2, 1, 3, 1, 3,
   1, 33, 3, 0, 1, 1, 1, 1, 0, 5, 0, 5, 0, 0, 0, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 2, 0, 0, 2, 2,
   2, 2, 2, 0, 165, 1, 33, 0, 0, 1, 1, 1, 0, 0, 0, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 2, 4, 0, 1, 3,
   1, 1, 5, 4, 4, 5, 5, 4, 0, 1, 18, 0, 1, 1, 0, 3, 0, 3, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 252,
   1, 33, 0, 1, 1, 1, 1, 1, 3, 3, 0, 4, 4, 2, 4, 4, 5, 5, 2, 2, 1, 1, 3, 3, 3, 0, 0, 0, 0, 2, 0, 5,
   0, 2, 2, 1, 18, 1, 1, 4, 0, 0, 0, 1, 3, 0, 1, 3, 0, 2, 0, 2, 1, 2, 2, 0, 252, 1, 32, 3, 3, 3, 3,
   3, 2, 2, 0, 2, 2, 4, 2, 0, 0, 5, 4, 0, 2, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 4, 0, 4, 0, 1, 18, 0, 3,
   3, 1, 0, 2, 1, 2, 2, 1, 1, 4, 4, 0, 0, 0, 0, 0, 0, 168, 0, 74, 1, 29, 1, 1, 0, 1, 3, 2, 0, 0, 4,
   0, 0, 2, 2, 5, 1, 4, 4, 2, 5, 1, 4, 0, 2, 3, 2, 1, 3, 0, 3, 0, 166, 1, 16, 4, 1, 1, 1, 1, 0, 0,
   2, 2, 0, 0, 2, 3, 3, 0, 3, 1, 9, 2, 0, 0, 1, 3, 0, 1, 1, 0, 1, 15, 0, 1, 3, 2, 4, 2, 2, 0, 0, 0,
   0, 1, 1, 2, 1, 0, 205, 1, 30, 1, 1, 2, 4, 0, 4, 2, 1, 3, 3, 2, 2, 3, 0, 1, 5, 0, 5, 0, 0, 0, 0,
   0, 0, 4, 2, 3, 0, 1, 5, 1, 16, 1, 1, 1, 2, 2, 1, 3, 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 220, 1, 25, 2,
   0, 0, 3, 1, 3, 1, 0, 5, 2, 2, 4, 4, 3, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 13, 0, 0, 2, 2, 0, 1,
   1, 3, 3, 1, 0, 0, 1, 0, 205, 0, 199, 1, 30, 0, 1, 3, 4, 1, 2, 1, 0, 5, 2, 2, 2, 0, 0, 1, 5, 0,
   3, 4, 2, 0, 1, 1, 3, 3, 0, 4, 4, 2, 1, 1, 15, 1, 3, 1, 1, 4, 0, 2, 0, 0, 1, 0, 2, 2, 0, 2, 1,
   14, 1, 2, 3, 3, 0, 2, 0, 0, 0, 1, 1, 4, 2, 0, 1, 27, 0, 1, 3, 1, 3, 4, 0, 2, 1, 1, 5, 1, 1, 2,
   3, 5, 0, 0, 0, 0, 0, 0, 0, 4, 2, 2, 0, 0, 189, 0, 241, 0, 42, 0, 166, 1, 30, 1, 1, 1, 0, 2, 3,
   1, 2, 5, 2, 5, 2, 2, 2, 3, 3, 0, 3, 1, 4, 0, 0, 0, 0, 0, 0, 4, 1, 4, 4, 0, 252, 1, 18, 1, 1, 0,
   2, 3, 1, 4, 2, 2, 0, 0, 0, 0, 0, 0, 3, 1, 1, 1, 13, 1, 1, 0, 1, 3, 2, 2, 0, 0, 0, 0, 0, 0, 1,
   10, 0, 0, 0, 1, 1, 2, 2, 2, 1, 3, 1, 19, 0, 0, 3, 2, 0, 0, 0, 3, 4, 0, 1, 1, 1, 1, 4, 1, 2, 0,
   2, 1, 16, 0, 0, 1, 0, 0, 2, 2, 1, 3, 0, 0, 1, 4, 2, 1, 3]

private def prog5 : List ℕ :=
  [0, 42, 0, 95, 0, 79, 0, 228, 0, 75, 0, 249, 0, 230, 1, 51, 1, 0,
   0, 1, 1, 0, 0, 2, 3, 4, 4, 4, 5, 4, 2, 3, 4, 5, 1, 1, 0, 0, 1, 1, 0, 0, 2, 2, 3, 1, 5, 0, 0, 3,
   6, 3, 1, 1, 2, 0, 2, 3, 4, 5, 2, 3, 5, 6, 6, 6, 5, 0, 220, 1, 30, 0, 1, 0, 0, 4, 2, 3, 3, 3, 3,
   3, 2, 5, 4, 1, 0, 0, 1, 1, 0, 1, 1, 2, 2, 0, 0, 4, 2, 5, 5, 0, 201, 1, 18, 4, 1, 1, 1, 2, 2, 2,
   3, 0, 0, 0, 0, 0, 1, 0, 0, 3, 3, 1, 8, 2, 0, 0, 1, 1, 0, 0, 1, 0, 178, 1, 29, 3, 0, 0, 2, 1, 1,
   1, 4, 1, 2, 1, 3, 3, 0, 0, 0, 2, 2, 3, 0, 0, 4, 2, 0, 2, 1, 4, 5, 5, 1, 15, 1, 0, 0, 2, 2, 2, 3,
   0, 1, 0, 1, 0, 2, 3, 1, 1, 30, 0, 1, 0, 0, 2, 0, 1, 2, 0, 3, 0, 0, 2, 3, 2, 0, 4, 1, 1, 3, 1, 0,
   2, 4, 4, 4, 3, 1, 5, 3, 1, 28, 0, 1, 1, 2, 2, 4, 4, 2, 2, 3, 0, 1, 0, 1, 0, 0, 0, 1, 0, 3, 5, 0,
   4, 1, 5, 3, 3, 5, 0, 233, 1, 29, 0, 0, 0, 1, 1, 3, 1, 1, 4, 1, 2, 2, 3, 4, 1, 0, 0, 0, 0, 0, 3,
   5, 2, 2, 2, 5, 3, 4, 5, 0, 166, 1, 18, 0, 0, 0, 1, 1, 3, 1, 4, 1, 2, 1, 0, 0, 0, 0, 3, 2, 2, 1,
   11, 0, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 1, 28, 0, 1, 0, 0, 4, 0, 0, 1, 0, 1, 2, 0, 1, 1, 2, 2, 0,
   2, 2, 5, 3, 3, 3, 3, 4, 4, 5, 3, 1, 19, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 2, 1, 1, 4, 2, 5, 3, 3, 3]

private def prog6 : List ℕ :=
  [0, 179, 0, 180, 1, 52, 0, 1, 4, 4, 5, 5, 0, 2, 2, 2, 3, 3, 3, 1,
   4, 5, 0, 0, 0, 0, 0, 6, 6, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 2, 0, 0, 0, 2, 2, 2, 2, 3, 3,
   3, 3, 1, 1, 1, 3, 1, 24, 1, 2, 3, 3, 2, 2, 2, 1, 0, 0, 0, 1, 4, 4, 3, 0, 5, 0, 1, 0, 4, 0, 1, 1,
   1, 23, 4, 3, 1, 1, 1, 1, 1, 2, 2, 0, 0, 3, 0, 2, 4, 0, 0, 0, 2, 0, 3, 5, 0]

private def prog7 : List ℕ :=
  [0, 89, 0, 165, 0, 215, 1, 45, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 6, 1,
   1, 1, 1, 1, 1, 5, 5, 6, 5, 5, 5, 4, 4, 4, 4, 4, 2, 2, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 3, 3, 2, 3,
   4, 1, 15, 4, 0, 0, 1, 0, 0, 2, 3, 1, 2, 2, 1, 3, 1, 0, 1, 24, 2, 2, 3, 2, 0, 0, 0, 0, 0, 0, 4,
   1, 3, 4, 2, 5, 1, 2, 1, 1, 1, 5, 1, 3, 0, 226, 1, 22, 1, 0, 2, 2, 2, 1, 0, 4, 2, 3, 5, 0, 3, 1,
   1, 1, 0, 4, 3, 0, 0, 5, 1, 13, 0, 1, 1, 1, 3, 1, 2, 2, 2, 4, 0, 0, 0]

private def prog8 : List ℕ :=
  [0, 117, 1, 39, 0, 6, 1, 1, 1, 0, 0, 0, 1, 2, 2, 3, 3, 3, 2, 1, 3,
   0, 3, 2, 2, 2, 3, 4, 4, 4, 4, 0, 4, 1, 1, 5, 5, 5, 5, 0, 0, 5, 1, 1, 19, 5, 1, 1, 0, 0, 0, 1, 1,
   4, 0, 4, 2, 2, 2, 0, 1, 3, 3, 3]

private def prog9 : List ℕ :=
  [0, 220, 1, 35, 4, 1, 4, 3, 1, 1, 3, 2, 2, 4, 4, 5, 5, 2, 3, 5, 3,
   6, 3, 6, 0, 2, 0, 0, 0, 0, 0, 1, 5, 2, 1, 1, 2, 0, 1, 1, 10, 0, 1, 0, 0, 2, 3, 2, 4, 0, 1]

private def prog10 : List ℕ :=
  [1, 30, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 4, 0, 4, 2, 4, 4,
   2, 3, 3, 3, 5, 3, 5, 1, 5, 3, 5]

private def prog11 : List ℕ :=
  [1, 22, 0, 1, 0, 0, 1, 1, 0, 1, 4, 3, 4, 5, 2, 5, 3, 4, 3, 3, 5,
   2, 2, 2]

private def prog12 : List ℕ :=
  [0, 232, 1, 23, 0, 0, 0, 1, 1, 1, 4, 3, 3, 2, 2, 5, 0, 3, 5, 6, 3,
   4, 5, 4, 2, 2, 1, 1, 15, 0, 0, 0, 1, 1, 5, 3, 2, 2, 2, 3, 4, 4, 3, 1]

private def prog13 : List ℕ :=
  [1, 14, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 6, 6, 5]

private def prog14 : List ℕ :=
  [1, 24, 2, 2, 2, 3, 3, 3, 4, 5, 4, 5, 6, 6, 4, 5, 0, 0, 0, 0, 0,
   1, 1, 1, 1, 1]

private def prog15 : List ℕ :=
  [1, 20, 0, 4, 0, 1, 3, 1, 1, 3, 3, 5, 0, 0, 4, 2, 2, 2, 6, 5, 1,
   2]

private def prog16 : List ℕ :=
  [1, 14, 0, 0, 1, 1, 0, 0, 1, 1, 2, 3, 2, 3, 1, 0]

private def prog17 : List ℕ :=
  [1, 10, 0, 1, 1, 0, 2, 1, 3, 0, 4, 5]

private def prog18 : List ℕ :=
  [1, 12, 0, 1, 1, 2, 0, 3, 3, 2, 4, 4, 5, 5]

private def prog19 : List ℕ :=
  [1, 4, 0, 1, 2, 3]

private def prog20 : List ℕ :=
  [1, 2, 0, 1]

private def prog21 : List ℕ :=
  [1, 0]

private lemma chk_0 : checkProgs dm0 [(255, prog0)] = true := by decide
private lemma chk_1 : checkProgs (stepList dm0 [255]) [(127, prog1)] = true := by decide
private lemma chk_2 :
    checkProgs (stepList dm0 [255, 127]) [(85, prog2), (91, prog3)] = true := by decide
private lemma chk_3 :
    checkProgs (stepList dm0 [255, 127, 85, 91]) [(111, prog4), (21, prog5)] = true := by decide
private lemma chk_4 :
    checkProgs (stepList dm0 [255, 127, 85, 91, 111, 21])
      [(31, prog6), (43, prog7), (47, prog8), (55, prog9), (87, prog10), (37, prog11),
       (59, prog12), (61, prog13), (63, prog14), (95, prog15), (23, prog16), (45, prog17),
       (53, prog18), (119, prog19), (39, prog20), (29, prog21)] = true := by decide

private def allPairs : List (ℕ × List ℕ) :=
  [(255, prog0), (127, prog1), (85, prog2), (91, prog3), (111, prog4), (21, prog5),
   (31, prog6), (43, prog7), (47, prog8), (55, prog9), (87, prog10), (37, prog11),
   (59, prog12), (61, prog13), (63, prog14), (95, prog15), (23, prog16), (45, prog17),
   (53, prog18), (119, prog19), (39, prog20), (29, prog21)]

private lemma checkProgs_append (dm : BSet) (xs ys : List (ℕ × List ℕ)) :
    checkProgs dm (xs ++ ys) =
      (checkProgs dm xs && checkProgs (stepList dm (xs.map Prod.fst)) ys) := by
  induction xs generalizing dm with
  | nil => simp [checkProgs, stepList]
  | cons p ps ih =>
    rcases p with ⟨r, prog⟩
    simp only [List.cons_append, checkProgs, List.map_cons, stepList, Bool.and_assoc, ih]

private lemma checkProgs_all :
    checkProgs dm0 allPairs = true ∧
    allPow 8 0 (fun u ↦ (u == 0) || (stepList dm0 corrOrbitReps).mem 8 u) = true := by
  refine ⟨?_, by decide⟩
  have hsplit : allPairs = [(255, prog0)] ++ ([(127, prog1)] ++
      ([(85, prog2), (91, prog3)] ++ ([(111, prog4), (21, prog5)] ++
      [(31, prog6), (43, prog7), (47, prog8), (55, prog9), (87, prog10), (37, prog11),
       (59, prog12), (61, prog13), (63, prog14), (95, prog15), (23, prog16), (45, prog17),
       (53, prog18), (119, prog19), (39, prog20), (29, prog21)]))) := rfl
  have hs2 : stepList (stepList dm0 [255]) [127] = stepList dm0 [255, 127] := rfl
  have hs3 : stepList (stepList dm0 [255, 127]) [85, 91] = stepList dm0 [255, 127, 85, 91] := rfl
  have hs4 : stepList (stepList dm0 [255, 127, 85, 91]) [111, 21] =
      stepList dm0 [255, 127, 85, 91, 111, 21] := rfl
  rw [hsplit, checkProgs_append, chk_0, Bool.true_and,
    checkProgs_append, List.map_cons, List.map_nil, chk_1, Bool.true_and,
    checkProgs_append, List.map_cons, List.map_nil, hs2, chk_2, Bool.true_and,
    checkProgs_append, List.map_cons, List.map_cons, List.map_nil, hs3, chk_3, Bool.true_and,
    List.map_cons, List.map_cons, List.map_nil, hs4]
  exact chk_4

private lemma no_ten_indep_of_checkProgs :
    ∀ (pairs : List (ℕ × List ℕ)) (bdm : BSet) (pred : Fin 256 → Bool) (S : Finset (Fin 256)),
      (∀ p ∈ pairs, p.1 < 256 ∧ p.1 ∈ corrOrbitReps) →
      bdm.Valid 8 → (∀ x : Fin 256, bdm.mem 8 x.1 = pred x) →
      pred 0 = false →
      (∀ a b : Fin 256, pred (xorFin256 a b) = pred (xorFin256 b a)) →
      (∀ (c : Fin 8) (m : Fin 256), pred (rotFin256 c m) = pred m) →
      checkProgs bdm pairs = true →
      (∀ u : Fin 256, u ≠ 0 → (stepList bdm (pairs.map Prod.fst)).mem 8 u.1 = true) →
      IsPredIndep pred S → S.card ≤ 9 := by
  intro pairs; induction pairs with
  | nil =>
    intro bdm pred S _ hv hm _ _ _ _ hfin hS
    refine (Finset.card_le_one.mpr fun a ha b hb ↦ ?_).trans (by decide)
    by_contra hab
    have h0 : xorFin256 a b ≠ 0 := fun h ↦
      hab (Fin.ext (nat_eq_of_xor_eq_zero (congrArg Fin.val h)))
    have htrue := hfin (xorFin256 a b) h0
    rw [List.map_nil, stepList, hm] at htrue
    rw [hS a ha b hb hab] at htrue
    exact Bool.false_ne_true htrue
  | cons p ps ih =>
    rcases p with ⟨rn, prog⟩
    intro bdm pred S hps hv hm h0 hsym hrot hchk hfin hS
    obtain ⟨hr256, hr_mem⟩ := hps (rn, prog) List.mem_cons_self
    let r : Fin 256 := ⟨rn, hr256⟩
    simp only [checkProgs, Bool.and_eq_true] at hchk
    obtain ⟨hr_ne0, horb0, horb_rot, horb_trans⟩ := orbMem_props (r := r) hr_mem
    by_cases hpair : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ orbMem rn (a.1 ^^^ b.1) = true
    · rcases hpair with ⟨a, ha, b, hb, _, horb_ab⟩
      obtain ⟨c, hc⟩ := horb_trans (xorFin256 a b) horb_ab
      obtain ⟨hrot0, hrot_inj, hrot_xor, _⟩ := rotFin256_props c
      let φ : Fin 256 ↪ Fin 256 := ⟨fun x ↦ rotFin256 c (xorFin256 x a), fun x y hxy ↦ by
        have heq : x.1 ^^^ a.1 = y.1 ^^^ a.1 := by simpa using congrArg Fin.val (hrot_inj hxy)
        exact Fin.ext (by
          calc x.1 = (x.1 ^^^ a.1) ^^^ a.1 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            _ = y.1 := by rw [heq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])⟩
      let S' : Finset (Fin 256) := S.map φ
      have h0_mem : (0 : Fin 256) ∈ S' := Finset.mem_map.mpr ⟨a, ha, by
        change rotFin256 c (xorFin256 a a) = 0
        rw [show xorFin256 a a = 0 from Fin.ext (by simp [Nat.xor_self]), hrot0]⟩
      have hr_mem_S : r ∈ S' := Finset.mem_map.mpr ⟨b, hb, by
        change rotFin256 c (xorFin256 b a) = r
        rw [show xorFin256 b a = xorFin256 a b from Fin.ext (by simp [Nat.xor_comm]), hc]⟩
      have hS'_indep : IsPredIndep pred S' := fun u hu v hv huv ↦ by
        rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
        rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
        change pred (xorFin256 (rotFin256 c (xorFin256 x a)) (rotFin256 c (xorFin256 y a))) = false
        have hxeq : xorFin256 (rotFin256 c (xorFin256 x a)) (rotFin256 c (xorFin256 y a)) =
            rotFin256 c (xorFin256 x y) := by
          apply Fin.ext
          rw [xorFin256_val, hrot_xor]
          refine congrArg (fun z ↦ (rotFin256 c z).1) (Fin.ext ?_)
          simp only [xorFin256_val]
          calc (x.1 ^^^ a.1) ^^^ (y.1 ^^^ a.1) = (x.1 ^^^ y.1) ^^^ (a.1 ^^^ a.1) := by ac_rfl
            _ = x.1 ^^^ y.1 := by rw [Nat.xor_self, Nat.xor_zero]
        rw [hxeq, hrot]; exact hS x hx y hy fun h ↦ huv (congrArg _ h)
      let T : Finset (Fin 256) := (S'.erase 0).erase r
      have hlt8 := verifyCert_spec hv hm hsym (decCert 20 prog).1 8 _
        (fun u hu ↦ List.mem_range.mp (List.mem_filter.mp hu).1) hchk.1
        (fun u hu v hv' ↦ hS'_indep u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
          v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv')))
        (fun u hu ↦ by
          obtain ⟨hur, hu0S⟩ := Finset.mem_erase.mp hu
          obtain ⟨hu0, huS'⟩ := Finset.mem_erase.mp hu0S
          rw [List.mem_filter]
          refine ⟨List.mem_range.mpr u.2, ?_⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true', nat_beq_eq_decide,
            decide_eq_false_iff_not]
          refine ⟨⟨⟨fun h ↦ hu0 (Fin.ext (show u.1 = (0 : Fin 256).1 from h)),
            fun h ↦ hur (Fin.ext (show u.1 = r.1 from h))⟩, ?_⟩, ?_⟩
          · rw [hm u]
            have h := hS'_indep u huS' 0 h0_mem hu0
            rwa [show xorFin256 u 0 = u from Fin.ext (Nat.xor_zero u.1)] at h
          · rw [memXor_eq le_rfl hv rn u.1 hr256 u.2,
              ← xorFin256_val r u, hm (xorFin256 r u)]
            have h := hS'_indep u huS' r hr_mem_S hur
            rwa [hsym] at h)
      have h2S : 2 ≤ S.card := by
        rw [← Finset.card_map φ]
        exact Finset.one_lt_card.mpr ⟨0, h0_mem, r, hr_mem_S, hr_ne0.symm⟩
      have hcardT : T.card = S.card - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr_ne0, hr_mem_S⟩),
          Finset.card_erase_of_mem h0_mem, Finset.card_map]; omega
      rw [hcardT] at hlt8
      omega
    · push Not at hpair
      obtain ⟨hv', hm'⟩ := stepBSet_spec hv r
      let pred' : Fin 256 → Bool := fun x ↦ pred x || orbMem rn x.1
      have hm'' : ∀ x : Fin 256, (stepBSet bdm rn).mem 8 x.1 = pred' x := fun x ↦ by
        rw [hm' x, hm x]
      have hsym' : ∀ a b : Fin 256, pred' (xorFin256 a b) = pred' (xorFin256 b a) := fun a b ↦ by
        have hxb : xorFin256 a b = xorFin256 b a := Fin.ext (Nat.xor_comm a.1 b.1)
        rw [hxb]
      refine ih (stepBSet bdm rn) pred' S (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) hv' hm''
        (by simpa [pred', h0] using horb0) hsym'
        (fun c m ↦ by dsimp only [pred']; rw [hrot c m, horb_rot c m]) hchk.2 hfin
        (fun a ha b hb hab ↦ by
          simp only [pred', Bool.or_eq_false_iff]
          exact ⟨hS a ha b hb hab, Bool.eq_false_iff.mpr (hpair a ha b hb hab)⟩)

/-- Independent sets in the `n = 8` correlated phase-noise difference mask have cardinality `≤ 9`
(upper bound of Lemma 8.5(iv)). -/
theorem card_le_nine_of_indep_corrDiffMask (S : Finset (Fin 256))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → corrDiffMask.testBit (a.1 ^^^ b.1) = false) :
    S.card ≤ 9 := by
  obtain ⟨hv0, hm0⟩ := ofNat_spec 8 0 corrDiffMask le_rfl
  have hpairs : ∀ p ∈ allPairs, p.1 < 256 ∧ p.1 ∈ corrOrbitReps := by
    have : allPairs.all (fun p ↦ (p.1 < 256) && corrOrbitReps.contains p.1) = true := by decide
    intro p hp; have h := (List.all_eq_true.mp this) p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h; exact h
  have hmap : allPairs.map Prod.fst = corrOrbitReps := by decide
  refine no_ten_indep_of_checkProgs allPairs dm0 (fun x ↦ corrDiffMask.testBit x.1) S
    hpairs hv0 (fun x ↦ by unfold dm0; simpa using hm0 x.1 x.2) (by decide)
    (fun a b ↦ by simp [xorFin256, Nat.xor_comm])
    (fun c m ↦ (rotFin256_props c).2.2.2 m) checkProgs_all.1
    (fun u hu ↦ by
      rw [hmap]
      have hall := (allPow8_iff.mp checkProgs_all.2) u.1 u.2
      rw [Bool.or_eq_true, beq_iff_eq] at hall
      exact hall.resolve_left (Fin.val_ne_of_ne hu))
    hS

end Papers.arxiv_2603_22336
