module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityTwDPCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Digit Masks and Length-Capped Table Operations for Theorem 15 (`arXiv:2604.15274`)

This module builds the linear-in-table-size streaming bitvector operations on top of
`TractabilityTwDPCore`: bitwise negation `bvNot`, projection-polynomial composition
`computableInO_comp_poly`, length clamping `bvClamp`, periodic masks `digitMask` and `ltMask`,
and length-capped `bvSliceSafe`, `bvForgetSafe`, and `bvMoveToEndSafe` under standard Lean
axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».bvNot`, `bvClamp`, `digitMask`, `ltMask`: periodic mask primitives.
* `Papers.«arxiv-2604.15274».bvSliceSafe`, `bvForgetSafe`, `bvMoveToEndSafe`: length-capped table
  operations matching `bvSliceAt`, `bvForgetAt`, `bvMoveToEndAt` on valid `k ^ len` tables.

## Main results

* `Papers.«arxiv-2604.15274».digitMask_getElem`, `ltMask_getElem`: exact base-`k` digit specs.
* `Papers.«arxiv-2604.15274».computableInO_digitMask`, `computableInO_ltMask`: linear-in-`k ^ len`
  `ComputableInO` certificates.
* `Papers.«arxiv-2604.15274».computableInO_bvForgetSafe`, `computableInO_bvMoveToEndSafe`:
  linear-in-table-size `ComputableInO` bounds for forget and coordinate rotation.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM

/-! ### 1. Bitwise Negation, Projection-Poly Composition, and `bvClamp` -/

private def bvNotTr : ZipTransducer Unit where
  q₀ := ()
  step _
    | (some a, _) => ((), [!a])
    | (none, _) => ((), [])
  final _ := []
  length_step_le _ x := by rcases x with ⟨_ | _, _⟩ <;> simp
  length_final_le _ := by simp

/-- Bitwise negation of a bitvector. -/
def bvNot (u : List Bool) : List Bool := bvNotTr.run () u []

theorem bvNot_nil : bvNot [] = [] := by
  unfold bvNot; rw [ZipTransducer.run_nil_nil]; rfl

theorem bvNot_cons (a : Bool) (u : List Bool) : bvNot (a :: u) = (!a) :: bvNot u := by
  unfold bvNot; rw [ZipTransducer.run_cons_nil]; rfl

theorem bvNot_length (u : List Bool) : (bvNot u).length = u.length := by
  induction u with
  | nil => simp [bvNot_nil]
  | cons a u ih => simp [bvNot_cons, ih]

theorem bvNot_getElem {u : List Bool} {i : ℕ} (hi : i < u.length) :
    (bvNot u)[i]'(bvNot_length u ▸ hi) = !u[i] := by
  induction u generalizing i with
  | nil => simp at hi
  | cons a u ih =>
    cases i with
    | zero => simp [bvNot_cons]
    | succ i =>
      simp only [bvNot_cons, List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hi)

theorem computableInO_bvNot :
    ComputableInO bvNot encBits encBits List.length List.length := by
  have htr := (bvNotTr.computableInDegree (enc₁ := encBits) (enc₂ := encBits) (encOut := encBits)
    (f := fun p : List Bool × List Bool ↦ bvNotTr.run () p.1 p.2) fun _ ↦ rfl).inO_one
  have hpair : ComputableInO (fun u : List Bool ↦ (u, ([] : List Bool))) encBits
      (encPair encBits encBits) List.length List.length := by
    have h1 := ComputableInO.of_eq (f := id) (encIn := encBits) (encMid := encBits) fun _ ↦ rfl
    have h2 := ComputableInO.const (encIn := encBits) (encMid := encBits) ([] : List Bool)
    exact (h1.prod h2).mono 2 (fun _ ↦ by simp only [encBits_apply]; omega)
      (fun _ ↦ by simp only [encBits_apply]; omega)
  exact (htr.comp_linear hpair).of_enc_eq fun _ ↦ rfl

/-- Composing a `ComputableInPolyTime` function `g` with a `ComputableInO` projection `f` keeps
the bound linear in `Tf`/`Sf` and polynomial ONLY in the projected length `|encB (f a)|`. -/
theorem computableInO_comp_poly {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → β} {g : β → γ} {Tf Sf : α → ℕ}
    (hg : ComputableInPolyTime g encB encC) (hf : ComputableInO f encA encB Tf Sf) :
    ∃ D : ℕ, ComputableInO (fun a ↦ g (f a)) encA encC
      (fun a ↦ Tf a + ((encB (f a)).length + 1) ^ D)
      (fun a ↦ Sf a + ((encB (f a)).length + 1) ^ D) := by
  obtain ⟨Tg, Sg, hTg, hSg, hgO⟩ := hg.exists_computableInO
  obtain ⟨c1, d1, h1⟩ := hTg.exists_le
  obtain ⟨c2, d2, h2⟩ := hSg.exists_le
  set D := max d1 d2 + 1
  refine ⟨D, (hgO.comp hf).mono (c1 + c2 + 2) (fun a ↦ ?_) (fun a ↦ ?_)⟩
  · have hA := (h1 (f a)).trans (Nat.mul_le_mul_left c1
      (Nat.pow_le_pow_right (Nat.add_pos_right _ Nat.zero_lt_one) (by omega : d1 ≤ D)))
    have hT : Tf a ≤ (c1 + c2 + 2) * Tf a := Nat.le_mul_of_pos_left _ (by omega)
    have hP : c1 * ((encB (f a)).length + 1) ^ D ≤
        (c1 + c2 + 2) * ((encB (f a)).length + 1) ^ D := Nat.mul_le_mul_right _ (by omega)
    calc Tf a + Tg (f a)
        ≤ (c1 + c2 + 2) * Tf a + (c1 + c2 + 2) * ((encB (f a)).length + 1) ^ D := by omega
      _ ≤ (c1 + c2 + 2) * (Tf a + ((encB (f a)).length + 1) ^ D + 1) := by
          rw [Nat.mul_add, Nat.mul_add]; omega
  · have hA := (h2 (f a)).trans (Nat.mul_le_mul_left c2
      (Nat.pow_le_pow_right (Nat.add_pos_right _ Nat.zero_lt_one) (by omega : d2 ≤ D)))
    have hS : Sf a ≤ (c1 + c2 + 2) * Sf a := Nat.le_mul_of_pos_left _ (by omega)
    have hP : c2 * ((encB (f a)).length + 1) ^ D ≤
        (c1 + c2 + 2) * ((encB (f a)).length + 1) ^ D := Nat.mul_le_mul_right _ (by omega)
    calc Sf a + Sg (f a)
        ≤ (c1 + c2 + 2) * Sf a + (c1 + c2 + 2) * ((encB (f a)).length + 1) ^ D := by omega
      _ ≤ (c1 + c2 + 2) * (Sf a + ((encB (f a)).length + 1) ^ D + 1) := by
          rw [Nat.mul_add, Nat.mul_add]; omega

/-- Polynomial-time binary power `k ^ e` from unary `(k, e)`. -/
@[fun_prop]
theorem computableInPolyTime_natPowUnaryPair :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 ^ p.2) (encPair encUnary encUnary) encNat :=
  computableInPolyTime_natPowUnary.comp
    ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary)).prod
      (ComputableInPolyTime.snd encUnary encUnary))

/-- Polynomial-time binary multiplication `a * b` from binary `(a, b)`. -/
@[fun_prop]
theorem computableInPolyTime_natMulBin :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 * p.2) (encPair encNat encNat) encNat :=
  ComputableInO.natMul.computableInPolyTime
    (PolyBounded.of_forall_le 1 3 fun _ ↦ by simp)
    (PolyBounded.of_forall_le 1 1 fun _ ↦ by simp)

/-- Compositional linear-in-output `ComputableInO` rule for `bvRepeat (u a) (m (par a))`, where
`m` is polynomial-time on a small projected parameter `par a`. -/
theorem computableInO_bvRepeat_proj {α π : Type} {encIn : α ↪ List Bool} {encP : π ↪ List Bool}
    {par : α → π} {u : α → List Bool} {m : π → ℕ} {Tp Sp Tu Su : α → ℕ}
    (hpar : ComputableInO par encIn encP Tp Sp)
    (hu : ComputableInO u encIn encBits Tu Su)
    (hm : ComputableInPolyTime m encP encNat) :
    ∃ D : ℕ, ComputableInO (fun a ↦ bvRepeat (u a) (m (par a))) encIn encBits
      (fun a ↦ (m (par a) * (u a).length + (u a).length + Tu a + Tp a + 1) *
        ((encP (par a)).length + 1) ^ D)
      (fun a ↦ (m (par a) * (u a).length + (u a).length + Su a + Sp a + 1) *
        ((encP (par a)).length + 1) ^ D) := by
  obtain ⟨dr, hrep⟩ := computableInO_bvRepeat
  obtain ⟨Dm, hmO⟩ := computableInO_comp_poly hm hpar
  obtain ⟨cl, dl, hcl⟩ := hm.polyBounded_length.exists_le
  have hcomp := hrep.comp (hu.prod hmO)
  set D := max Dm (dl * dr) + 1
  refine ⟨D, hcomp.mono ((cl + 1) ^ dr + 4) (fun a ↦ ?_) (fun a ↦ ?_)⟩
  all_goals
    set L := (encP (par a)).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hpow_m : ((encNat (m (par a))).length + 1) ^ dr ≤ (cl + 1) ^ dr * L ^ D := by
      have hlen_m : (encNat (m (par a))).length + 1 ≤ (cl + 1) * L ^ dl := by
        have h := hcl (par a)
        change (encNat (m (par a))).length ≤ cl * L ^ dl at h
        have hLdl : 1 ≤ L ^ dl := Nat.one_le_pow _ _ hL1
        nlinarith
      calc ((encNat (m (par a))).length + 1) ^ dr
          ≤ ((cl + 1) * L ^ dl) ^ dr := Nat.pow_le_pow_left hlen_m dr
        _ = (cl + 1) ^ dr * L ^ (dl * dr) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ (cl + 1) ^ dr * L ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega))
    have hLDm : L ^ Dm ≤ L ^ D := Nat.pow_le_pow_right hL1 (by omega)
    have hL_pos : 1 ≤ L ^ D := Nat.one_le_pow _ _ hL1
    dsimp only
  · set M := m (par a) * (u a).length + (u a).length + Tu a + Tp a + 1
    have h1 : (m (par a) * (u a).length + (u a).length + 1) *
        ((encNat (m (par a))).length + 1) ^ dr ≤ (cl + 1) ^ dr * (M * L ^ D) := by
      calc (m (par a) * (u a).length + (u a).length + 1) *
            ((encNat (m (par a))).length + 1) ^ dr
          ≤ M * ((cl + 1) ^ dr * L ^ D) := Nat.mul_le_mul (by dsimp only [M]; omega) hpow_m
        _ = (cl + 1) ^ dr * (M * L ^ D) := by ring
    have h2 : Tu a + Tp a ≤ M * L ^ D :=
      (by dsimp only [M]; omega : Tu a + Tp a ≤ M).trans (Nat.le_mul_of_pos_right _ hL_pos)
    have h3 : L ^ Dm ≤ M * L ^ D := hLDm.trans (Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega))
    calc Tu a + (Tp a + L ^ Dm) + (m (par a) * (u a).length + (u a).length + 1) *
            ((encNat (m (par a))).length + 1) ^ dr
        ≤ M * L ^ D + M * L ^ D + (cl + 1) ^ dr * (M * L ^ D) := by omega
      _ = ((cl + 1) ^ dr + 2) * (M * L ^ D) := by ring
      _ ≤ ((cl + 1) ^ dr + 4) * (M * L ^ D + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)
  · set M := m (par a) * (u a).length + (u a).length + Su a + Sp a + 1
    have h1 : (m (par a) * (u a).length + (u a).length + 1) *
        ((encNat (m (par a))).length + 1) ^ dr ≤ (cl + 1) ^ dr * (M * L ^ D) := by
      calc (m (par a) * (u a).length + (u a).length + 1) *
            ((encNat (m (par a))).length + 1) ^ dr
          ≤ M * ((cl + 1) ^ dr * L ^ D) := Nat.mul_le_mul (by dsimp only [M]; omega) hpow_m
        _ = (cl + 1) ^ dr * (M * L ^ D) := by ring
    have h2 : Su a + Sp a ≤ M * L ^ D :=
      (by dsimp only [M]; omega : Su a + Sp a ≤ M).trans (Nat.le_mul_of_pos_right _ hL_pos)
    have h3 : L ^ Dm ≤ M * L ^ D := hLDm.trans (Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega))
    calc Su a + (Sp a + L ^ Dm) + (m (par a) * (u a).length + (u a).length + 1) *
            ((encNat (m (par a))).length + 1) ^ dr
        ≤ M * L ^ D + M * L ^ D + (cl + 1) ^ dr * (M * L ^ D) := by omega
      _ = ((cl + 1) ^ dr + 2) * (M * L ^ D) := by ring
      _ ≤ ((cl + 1) ^ dr + 4) * (M * L ^ D + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ _)

/-- Clamps a bitvector `u` to length at most `L` by ANDing with `L` copies of `true`
(identity whenever `u.length ≤ L`). -/
@[expose]
def bvClamp (u : List Bool) (L : ℕ) : List Bool :=
  bvAnd u (bvRepeat [true] L)

theorem bvClamp_length (u : List Bool) (L : ℕ) : (bvClamp u L).length = min u.length L := by
  unfold bvClamp
  rw [bvAnd_length, bvRepeat_length, List.length_singleton, mul_one]

theorem bvClamp_length_le (u : List Bool) (L : ℕ) : (bvClamp u L).length ≤ L := by
  rw [bvClamp_length]; exact min_le_right _ _

theorem bvClamp_eq_self {u : List Bool} {L : ℕ} (h : u.length ≤ L) : bvClamp u L = u := by
  refine List.ext_getElem (by rw [bvClamp_length, Nat.min_eq_left h]) fun i hi1 hi2 ↦ ?_
  have hget := bvAnd_getElem (u := u) (v := bvRepeat [true] L) (i := i) hi1
  unfold bvClamp
  rw [hget, bvRepeat_getElem]
  simp

/-! ### 2. Periodic Digit and Comparison Masks (`digitMask`, `ltMask`) -/

/-- Bitmask of length `k ^ len` whose `idx`-th bit is `true` iff `baseKDigit k p idx = r`
(guarded by `p < len ∧ r < k`; returns `[]` otherwise). -/
def digitMask (k len p r : ℕ) : List Bool :=
  if p < len ∧ r < k then
    let block := k ^ p
    let reps := k ^ (len - 1 - p)
    let onePeriod :=
      bvRepeat [false] (r * block) ++ bvRepeat [true] block ++
        bvRepeat [false] ((k - 1 - r) * block)
    bvRepeat onePeriod reps
  else []

/-- Bitmask of length `k ^ len` whose `idx`-th bit is `true` iff `baseKDigit k p idx < r`
(guarded by `p < len ∧ r ≤ k`; returns `[]` otherwise). -/
def ltMask (k len p r : ℕ) : List Bool :=
  if p < len ∧ r ≤ k then
    let block := k ^ p
    let reps := k ^ (len - 1 - p)
    let onePeriod := bvRepeat [true] (r * block) ++ bvRepeat [false] ((k - r) * block)
    bvRepeat onePeriod reps
  else []

theorem digitMask_length {k len p r : ℕ} (hp : p < len) (hr : r < k) :
    (digitMask k len p r).length = k ^ len := by
  unfold digitMask
  simp only [hp, hr, and_self, ↓reduceIte, bvRepeat_length, List.length_append,
    List.length_singleton, mul_one]
  have h1 : r * k ^ p + k ^ p + (k - 1 - r) * k ^ p = k * k ^ p := by
    have : r + 1 + (k - 1 - r) = k := by omega
    calc r * k ^ p + k ^ p + (k - 1 - r) * k ^ p
        = (r + 1 + (k - 1 - r)) * k ^ p := by ring
      _ = k * k ^ p := by rw [this]
  rw [h1, ← pow_succ', ← pow_add]
  congr 1; omega

theorem digitMask_length_le (k len p r : ℕ) : (digitMask k len p r).length ≤ k ^ len := by
  by_cases h : p < len ∧ r < k
  · exact (digitMask_length h.1 h.2).le
  · unfold digitMask; simp [h]

theorem digitMask_getElem {k len p r : ℕ} (hp : p < len) (hr : r < k) {idx : ℕ}
    (hidx : idx < k ^ len) :
    (digitMask k len p r)[idx]'(digitMask_length hp hr ▸ hidx) =
      decide (baseKDigit k p idx = r) := by
  have hk : 0 < k := by omega
  have hkp : 0 < k ^ p := Nat.pow_pos hk
  set block := k ^ p
  set onePeriod :=
    bvRepeat [false] (r * block) ++ bvRepeat [true] block ++ bvRepeat [false] ((k - 1 - r) * block)
  have hP_len : onePeriod.length = k * block := by
    simp only [onePeriod, List.length_append, bvRepeat_length, List.length_singleton, mul_one]
    have hsum : r + 1 + (k - 1 - r) = k := by omega
    calc r * block + block + (k - 1 - r) * block = (r + 1 + (k - 1 - r)) * block := by ring
      _ = k * block := by rw [hsum]
  have hdef : digitMask k len p r = bvRepeat onePeriod (k ^ (len - 1 - p)) := by
    unfold digitMask; simp only [hp, hr, and_self, ↓reduceIte]; rfl
  have hget := bvRepeat_getElem (u := onePeriod) (m := k ^ (len - 1 - p)) (i := idx)
    (by rw [← hdef, digitMask_length hp hr]; exact hidx)
  set rem := idx % onePeriod.length
  have hrem_eq : rem = idx % (k * block) := by dsimp only [rem]; rw [hP_len]
  have hdigit : rem / block = baseKDigit k p idx := by
    rw [hrem_eq, baseKDigit_eq]; exact Nat.mod_mul_left_div_self idx (k ^ p) k
  have hrem_bounds : baseKDigit k p idx * block ≤ rem ∧ rem < (baseKDigit k p idx + 1) * block := by
    rw [← hdigit]
    have hdm := Nat.div_add_mod rem block
    rw [mul_comm] at hdm
    have hml := Nat.mod_lt rem hkp
    exact ⟨by omega, by rw [Nat.add_mul, one_mul]; omega⟩
  have heq_idx : (digitMask k len p r)[idx]'(digitMask_length hp hr ▸ hidx) =
      onePeriod[rem]'(Nat.mod_lt idx (by rw [hP_len]; exact Nat.mul_pos hk hkp)) := by
    simp only [hdef]; exact hget
  rw [heq_idx]
  have hlen1 : (bvRepeat [false] (r * block)).length = r * block := by simp [bvRepeat_length]
  have hlen2 : (bvRepeat [true] block).length = block := by simp [bvRepeat_length]
  have hlen12 : (bvRepeat [false] (r * block) ++ bvRepeat [true] block).length =
      (r + 1) * block := by
    rw [List.length_append, hlen1, hlen2]; ring
  rcases lt_trichotomy (baseKDigit k p idx) r with hlt | heq | hgt
  · have hrem_lt : rem < r * block := by
      have : (baseKDigit k p idx + 1) * block ≤ r * block := Nat.mul_le_mul_right _ hlt
      omega
    have h1 : onePeriod[rem]'(Nat.mod_lt idx (by rw [hP_len]; exact Nat.mul_pos hk hkp)) =
        (bvRepeat [false] (r * block))[rem]'(by rw [hlen1]; exact hrem_lt) := by
      simp only [onePeriod]
      rw [List.getElem_append_left (by rw [hlen12]; nlinarith),
        List.getElem_append_left (by rw [hlen1]; exact hrem_lt)]
    rw [h1, bvRepeat_getElem]
    simp only [List.length_singleton, Nat.mod_one, List.getElem_singleton]
    exact (decide_eq_false (Nat.ne_of_lt hlt)).symm
  · have hrem_ge : r * block ≤ rem := by rw [← heq]; exact hrem_bounds.1
    have hrem_lt : rem < (r + 1) * block := by rw [← heq]; exact hrem_bounds.2
    have h1 : onePeriod[rem]'(Nat.mod_lt idx (by rw [hP_len]; exact Nat.mul_pos hk hkp)) =
        (bvRepeat [true] block)[rem - r * block]'(by
          rw [hlen2]
          have : (r + 1) * block = r * block + block := by ring
          omega) := by
      simp only [onePeriod]
      rw [List.getElem_append_left (by rw [hlen12]; exact hrem_lt),
        List.getElem_append_right (by rw [hlen1]; exact hrem_ge)]
      simp only [hlen1]
    rw [h1, bvRepeat_getElem]
    simp only [List.length_singleton, Nat.mod_one, List.getElem_singleton]
    exact (decide_eq_true heq).symm
  · have hrem_ge : (r + 1) * block ≤ rem := by
      have : (r + 1) * block ≤ baseKDigit k p idx * block := Nat.mul_le_mul_right _ hgt
      omega
    have h1 : onePeriod[rem]'(Nat.mod_lt idx (by rw [hP_len]; exact Nat.mul_pos hk hkp)) =
        (bvRepeat [false] ((k - 1 - r) * block))[rem - (r + 1) * block]'(by
          rw [bvRepeat_length, List.length_singleton, mul_one]
          have hrem_lt : rem < k * block := by
            rw [hrem_eq]; exact Nat.mod_lt _ (Nat.mul_pos hk hkp)
          have hsum : (r + 1) * block + (k - 1 - r) * block = k * block := by
            have : r + 1 + (k - 1 - r) = k := by omega
            calc (r + 1) * block + (k - 1 - r) * block
                = (r + 1 + (k - 1 - r)) * block := by ring
              _ = k * block := by rw [this]
          omega) := by
      simp only [onePeriod]
      rw [List.getElem_append_right (by rw [hlen12]; exact hrem_ge)]
      simp only [hlen12]
    rw [h1, bvRepeat_getElem]
    simp only [List.length_singleton, Nat.mod_one, List.getElem_singleton]
    exact (decide_eq_false (Nat.ne_of_gt hgt)).symm

theorem ltMask_length {k len p r : ℕ} (hp : p < len) (hr : r ≤ k) :
    (ltMask k len p r).length = k ^ len := by
  unfold ltMask
  simp only [hp, hr, and_self, ↓reduceIte, bvRepeat_length, List.length_append,
    List.length_singleton, mul_one]
  have h1 : r * k ^ p + (k - r) * k ^ p = k * k ^ p := by
    have : r + (k - r) = k := by omega
    calc r * k ^ p + (k - r) * k ^ p = (r + (k - r)) * k ^ p := by ring
      _ = k * k ^ p := by rw [this]
  rw [h1, ← pow_succ', ← pow_add]
  congr 1; omega

theorem ltMask_length_le (k len p r : ℕ) : (ltMask k len p r).length ≤ k ^ len := by
  by_cases h : p < len ∧ r ≤ k
  · exact (ltMask_length h.1 h.2).le
  · unfold ltMask; simp [h]

theorem ltMask_getElem {k len p r : ℕ} (hp : p < len) (hr : r ≤ k) {idx : ℕ}
    (hidx : idx < k ^ len) :
    (ltMask k len p r)[idx]'(ltMask_length hp hr ▸ hidx) =
      decide (baseKDigit k p idx < r) := by
  have hk : 0 < k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    subst hk0; rw [zero_pow (by omega)] at hidx; omega
  have hkp : 0 < k ^ p := Nat.pow_pos hk
  set block := k ^ p
  set onePeriod := bvRepeat [true] (r * block) ++ bvRepeat [false] ((k - r) * block)
  have hP_len : onePeriod.length = k * block := by
    simp only [onePeriod, List.length_append, bvRepeat_length, List.length_singleton, mul_one]
    have hsum : r + (k - r) = k := by omega
    calc r * block + (k - r) * block = (r + (k - r)) * block := by ring
      _ = k * block := by rw [hsum]
  have hdef : ltMask k len p r = bvRepeat onePeriod (k ^ (len - 1 - p)) := by
    unfold ltMask; simp only [hp, hr, and_self, ↓reduceIte]; rfl
  have hget := bvRepeat_getElem (u := onePeriod) (m := k ^ (len - 1 - p)) (i := idx)
    (by rw [← hdef, ltMask_length hp hr]; exact hidx)
  set rem := idx % onePeriod.length
  have hrem_eq : rem = idx % (k * block) := by dsimp only [rem]; rw [hP_len]
  have hdigit : rem / block = baseKDigit k p idx := by
    rw [hrem_eq, baseKDigit_eq]; exact Nat.mod_mul_left_div_self idx (k ^ p) k
  have hrem_bounds : baseKDigit k p idx * block ≤ rem ∧ rem < (baseKDigit k p idx + 1) * block := by
    rw [← hdigit]
    have hdm := Nat.div_add_mod rem block
    rw [mul_comm] at hdm
    have hml := Nat.mod_lt rem hkp
    exact ⟨by omega, by rw [Nat.add_mul, one_mul]; omega⟩
  have heq_idx : (ltMask k len p r)[idx]'(ltMask_length hp hr ▸ hidx) =
      onePeriod[rem]'(Nat.mod_lt idx (by rw [hP_len]; exact Nat.mul_pos hk hkp)) := by
    simp only [hdef]; exact hget
  rw [heq_idx]
  have hlen1 : (bvRepeat [true] (r * block)).length = r * block := by simp [bvRepeat_length]
  by_cases hlt : baseKDigit k p idx < r
  · have hrem_lt : rem < r * block := by
      have : (baseKDigit k p idx + 1) * block ≤ r * block := Nat.mul_le_mul_right _ hlt
      omega
    have h1 : onePeriod[rem]'(Nat.mod_lt idx (by rw [hP_len]; exact Nat.mul_pos hk hkp)) =
        (bvRepeat [true] (r * block))[rem]'(by rw [hlen1]; exact hrem_lt) := by
      simp only [onePeriod]; rw [List.getElem_append_left (by rw [hlen1]; exact hrem_lt)]
    rw [h1, bvRepeat_getElem]
    simp only [List.length_singleton, Nat.mod_one, List.getElem_singleton]
    exact (decide_eq_true hlt).symm
  · have hrem_ge : r * block ≤ rem := by
      have : r * block ≤ baseKDigit k p idx * block := Nat.mul_le_mul_right _ (by omega)
      omega
    have h1 : onePeriod[rem]'(Nat.mod_lt idx (by rw [hP_len]; exact Nat.mul_pos hk hkp)) =
        (bvRepeat [false] ((k - r) * block))[rem - r * block]'(by
          rw [bvRepeat_length, List.length_singleton, mul_one]
          have hrem_lt : rem < k * block := by
            rw [hrem_eq]; exact Nat.mod_lt _ (Nat.mul_pos hk hkp)
          have hsum : r * block + (k - r) * block = k * block := by
            have : r + (k - r) = k := by omega
            calc r * block + (k - r) * block = (r + (k - r)) * block := by ring
              _ = k * block := by rw [this]
          omega) := by
      simp only [onePeriod]
      rw [List.getElem_append_right (by rw [hlen1]; exact hrem_ge)]
      simp only [hlen1]
    rw [h1, bvRepeat_getElem]
    simp only [List.length_singleton, Nat.mod_one, List.getElem_singleton]
    exact (decide_eq_false hlt).symm

/-- Linear-in-`k ^ len` `ComputableInO` certificate for `digitMask`. -/
theorem computableInO_digitMask :
    ∃ D : ℕ, ComputableInO
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ digitMask q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBits
      (fun q ↦ (q.1.1.1 ^ q.1.1.2 + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + q.2 + 1) ^ D)
      (fun q ↦ (q.1.1.1 ^ q.1.1.2 + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + q.2 + 1) ^ D) := by
  let encQ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let Q := ((ℕ × ℕ) × ℕ) × ℕ
  have hcond_poly : ComputableInPolyTime (fun q : Q ↦ decide (q.1.2 < q.1.1.2 ∧ q.2 < q.1.1.1))
      encQ encBool := by
    have h1 : ComputableInPolyTime (fun q : Q ↦ decide (q.1.2 < q.1.1.2)) encQ encBool :=
      ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
    have h2 : ComputableInPolyTime (fun q : Q ↦ decide (q.2 < q.1.1.1)) encQ encBool :=
      ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
    exact (ComputableInPolyTime.bool_and' h1 h2).of_enc_eq fun q ↦ by simp
  have hblk_poly : ComputableInPolyTime (fun q : Q ↦ q.1.1.1 ^ q.1.2) encQ encNat := by fun_prop
  have hreps_poly : ComputableInPolyTime (fun q : Q ↦ q.1.1.1 ^ (q.1.1.2 - 1 - q.1.2))
      encQ encNat := by fun_prop
  have hrblk_poly : ComputableInPolyTime (fun q : Q ↦ q.2 * q.1.1.1 ^ q.1.2) encQ encNat :=
    computableInPolyTime_natMulBin.comp
      ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod hblk_poly)
  have htail_poly : ComputableInPolyTime (fun q : Q ↦ (q.1.1.1 - 1 - q.2) * q.1.1.1 ^ q.1.2)
      encQ encNat :=
    computableInPolyTime_natMulBin.comp
      ((ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod hblk_poly)
  let m1 : Q → ℕ := fun q ↦
    if decide (q.1.2 < q.1.1.2 ∧ q.2 < q.1.1.1) then q.2 * q.1.1.1 ^ q.1.2 else 0
  let m2 : Q → ℕ := fun q ↦
    if decide (q.1.2 < q.1.1.2 ∧ q.2 < q.1.1.1) then q.1.1.1 ^ q.1.2 else 0
  let m3 : Q → ℕ := fun q ↦
    if decide (q.1.2 < q.1.1.2 ∧ q.2 < q.1.1.1) then (q.1.1.1 - 1 - q.2) * q.1.1.1 ^ q.1.2 else 0
  let mr : Q → ℕ := fun q ↦
    if decide (q.1.2 < q.1.1.2 ∧ q.2 < q.1.1.1) then q.1.1.1 ^ (q.1.1.2 - 1 - q.1.2) else 0
  have hid : ComputableInO (id : Q → Q) encQ encQ
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) :=
    ComputableInO.of_eq (f := id) fun _ ↦ rfl
  have hm1 : ComputableInPolyTime m1 encQ encNat :=
    ComputableInPolyTime.ite' hcond_poly hrblk_poly (ComputableInPolyTime.const 0)
  have hm2 : ComputableInPolyTime m2 encQ encNat :=
    ComputableInPolyTime.ite' hcond_poly hblk_poly (ComputableInPolyTime.const 0)
  have hm3 : ComputableInPolyTime m3 encQ encNat :=
    ComputableInPolyTime.ite' hcond_poly htail_poly (ComputableInPolyTime.const 0)
  have hmr : ComputableInPolyTime mr encQ encNat :=
    ComputableInPolyTime.ite' hcond_poly hreps_poly (ComputableInPolyTime.const 0)
  obtain ⟨D1, hp1⟩ := computableInO_bvRepeat_proj hid
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [false]) hm1
  obtain ⟨D2, hp2⟩ := computableInO_bvRepeat_proj hid
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [true]) hm2
  obtain ⟨D3, hp3⟩ := computableInO_bvRepeat_proj hid
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [false]) hm3
  have hper := ComputableInO.bitsAppend' (ComputableInO.bitsAppend' hp1 hp2) hp3
  obtain ⟨D4, hall⟩ := computableInO_bvRepeat_proj hid hper hmr
  have heq : ∀ q : Q,
      bvRepeat (bvRepeat [false] (m1 q) ++ bvRepeat [true] (m2 q) ++ bvRepeat [false] (m3 q))
        (mr q) = digitMask q.1.1.1 q.1.1.2 q.1.2 q.2 := by
    rintro ⟨⟨⟨k, len⟩, p⟩, r⟩
    unfold digitMask
    by_cases h : p < len ∧ r < k
    · dsimp only [m1, m2, m3, mr]
      rw [decide_eq_true h]
      simp only [h.1, h.2, and_self, ↓reduceIte]
    · dsimp only [m1, m2, m3, mr]
      rw [decide_eq_false h]
      simp only [h, Bool.false_eq_true, ↓reduceIte, bvRepeat_zero]
  set D := D1 + D2 + D3 + D4 + 5
  have hts : ∀ q : Q,
      (mr (id q) * (bvRepeat [false] (m1 (id q)) ++ bvRepeat [true] (m2 (id q)) ++
          bvRepeat [false] (m3 (id q))).length +
        (bvRepeat [false] (m1 (id q)) ++ bvRepeat [true] (m2 (id q)) ++
          bvRepeat [false] (m3 (id q))).length +
        ((m1 (id q) * [false].length + [false].length + (encQ q).length + (encQ q).length + 1) *
            ((encQ (id q)).length + 1) ^ D1 +
         (m2 (id q) * [true].length + [true].length + (encQ q).length + (encQ q).length + 1) *
            ((encQ (id q)).length + 1) ^ D2 +
         (m3 (id q) * [false].length + [false].length + (encQ q).length + (encQ q).length + 1) *
            ((encQ (id q)).length + 1) ^ D3) +
        (encQ q).length + 1) * ((encQ (id q)).length + 1) ^ D4 ≤
      64 * 16 ^ D * ((q.1.1.1 ^ q.1.1.2 + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + q.2 + 1) ^ D + 1) := by
    rintro ⟨⟨⟨k, len⟩, p⟩, r⟩
    set q : Q := (((k, len), p), r)
    set S := k + len + p + r + 1
    have hL_le : (encQ q).length + 1 ≤ 16 * S := by
      simp only [encQ, q, length_encPair, encUnary_apply, List.length_replicate, S]
      omega
    have hLpow : ∀ e ≤ D, ((encQ q).length + 1) ^ e ≤ 16 ^ D * S ^ D := fun e he ↦ by
      calc ((encQ q).length + 1) ^ e
          ≤ (16 * S) ^ e := Nat.pow_le_pow_left hL_le e
        _ = 16 ^ e * S ^ e := Nat.mul_pow _ _ _
        _ ≤ 16 ^ D * S ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
            (Nat.pow_le_pow_right (by dsimp only [S]; omega) he)
    have hbound : m1 q ≤ k ^ len ∧ m2 q ≤ k ^ len ∧ m3 q ≤ k ^ len ∧
        mr q * (m1 q + m2 q + m3 q) ≤ k ^ len := by
      by_cases h : p < len ∧ r < k
      · have h1m : m1 q = r * k ^ p := by dsimp only [m1, q]; rw [decide_eq_true h]; rfl
        have h2m : m2 q = k ^ p := by dsimp only [m2, q]; rw [decide_eq_true h]; rfl
        have h3m : m3 q = (k - 1 - r) * k ^ p := by dsimp only [m3, q]; rw [decide_eq_true h]; rfl
        have hrm : mr q = k ^ (len - 1 - p) := by dsimp only [mr, q]; rw [decide_eq_true h]; rfl
        rw [h1m, h2m, h3m, hrm]
        have hsum : r * k ^ p + k ^ p + (k - 1 - r) * k ^ p = k * k ^ p := by
          have : r + 1 + (k - 1 - r) = k := by omega
          calc r * k ^ p + k ^ p + (k - 1 - r) * k ^ p = (r + 1 + (k - 1 - r)) * k ^ p := by ring
            _ = k * k ^ p := by rw [this]
        have htot : k ^ (len - 1 - p) * (k * k ^ p) = k ^ len := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hkle : k * k ^ p ≤ k ^ len := by
          rw [← htot]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
        rw [← hsum] at hkle
        refine ⟨by omega, by omega, by omega, by rw [hsum, htot]⟩
      · have h1m : m1 q = 0 := by dsimp only [m1, q]; rw [decide_eq_false h]; rfl
        have h2m : m2 q = 0 := by dsimp only [m2, q]; rw [decide_eq_false h]; rfl
        have h3m : m3 q = 0 := by dsimp only [m3, q]; rw [decide_eq_false h]; rfl
        have hrm : mr q = 0 := by dsimp only [mr, q]; rw [decide_eq_false h]; rfl
        rw [h1m, h2m, h3m, hrm]; omega
    obtain ⟨hm1_le, hm2_le, hm3_le, hmr_le⟩ := hbound
    simp only [List.length_append, bvRepeat_length, List.length_singleton, mul_one, id]
    set L := (encQ q).length + 1
    set K := (k ^ len + 1) * (16 ^ D * S ^ D)
    have hL_ge : (encQ q).length ≤ L := Nat.le_succ _
    have h1_K : ∀ e ≤ D, L ^ e ≤ 16 ^ D * S ^ D := hLpow
    have hterm : ∀ (m e : ℕ), m ≤ k ^ len → e + D4 + 1 ≤ D →
        (m + 1 + (encQ q).length + (encQ q).length + 1) * L ^ e * L ^ D4 ≤ 5 * K := by
      intro m e hm he
      have h1 : (m + 1 + (encQ q).length + (encQ q).length + 1) ≤ 3 * (k ^ len + 1) + 2 * L := by
        omega
      have h2 : L ^ e * L ^ D4 ≤ 16 ^ D * S ^ D := by
        rw [← pow_add]; exact h1_K (e + D4) (by omega)
      have h3 : L * (L ^ e * L ^ D4) ≤ 16 ^ D * S ^ D := by
        rw [← pow_add, ← pow_succ']; exact h1_K (e + D4 + 1) he
      calc (m + 1 + (encQ q).length + (encQ q).length + 1) * L ^ e * L ^ D4
          = (m + 1 + (encQ q).length + (encQ q).length + 1) * (L ^ e * L ^ D4) := mul_assoc _ _ _
        _ ≤ (3 * (k ^ len + 1) + 2 * L) * (L ^ e * L ^ D4) := Nat.mul_le_mul_right _ h1
        _ = 3 * ((k ^ len + 1) * (L ^ e * L ^ D4)) + 2 * (L * (L ^ e * L ^ D4)) := by ring
        _ ≤ 3 * K + 2 * K := by
            have ha : (k ^ len + 1) * (L ^ e * L ^ D4) ≤ K := Nat.mul_le_mul_left (k ^ len + 1) h2
            have hb : L * (L ^ e * L ^ D4) ≤ K :=
              h3.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
            omega
        _ = 5 * K := by omega
    have hA : (mr q * (m1 q + m2 q + m3 q) + (m1 q + m2 q + m3 q) + (encQ q).length + 1) * L ^ D4 ≤
        5 * K := by
      have h1 : mr q * (m1 q + m2 q + m3 q) + (m1 q + m2 q + m3 q) + (encQ q).length + 1 ≤
          4 * (k ^ len + 1) + L := by omega
      have h2 : L ^ D4 ≤ 16 ^ D * S ^ D := h1_K D4 (by omega)
      have h3 : L * L ^ D4 ≤ 16 ^ D * S ^ D := by rw [← pow_succ']; exact h1_K (D4 + 1) (by omega)
      calc _ ≤ (4 * (k ^ len + 1) + L) * L ^ D4 := Nat.mul_le_mul_right _ h1
        _ = 4 * ((k ^ len + 1) * L ^ D4) + L * L ^ D4 := by ring
        _ ≤ 4 * K + K := by
            have ha : (k ^ len + 1) * L ^ D4 ≤ K := Nat.mul_le_mul_left (k ^ len + 1) h2
            have hb : L * L ^ D4 ≤ K := h3.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
            omega
        _ = 5 * K := by omega
    have hC1 := hterm (m1 q) D1 hm1_le (by omega)
    have hC2 := hterm (m2 q) D2 hm2_le (by omega)
    have hC3 := hterm (m3 q) D3 hm3_le (by omega)
    have hRHS : 20 * K ≤ 64 * 16 ^ D * ((k ^ len + 1) * S ^ D + 1) := by
      have : 20 * K = 20 * 16 ^ D * ((k ^ len + 1) * S ^ D) := by dsimp only [K]; ring
      rw [this]
      calc 20 * 16 ^ D * ((k ^ len + 1) * S ^ D)
          ≤ 64 * 16 ^ D * ((k ^ len + 1) * S ^ D) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ ≤ 64 * 16 ^ D * ((k ^ len + 1) * S ^ D + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    change _ ≤ 64 * 16 ^ D * ((k ^ len + 1) * S ^ D + 1)
    have hsplit : (mr q * (m1 q + m2 q + m3 q) + (m1 q + m2 q + m3 q) +
          ((m1 q + 1 + (encQ q).length + (encQ q).length + 1) * L ^ D1 +
           (m2 q + 1 + (encQ q).length + (encQ q).length + 1) * L ^ D2 +
           (m3 q + 1 + (encQ q).length + (encQ q).length + 1) * L ^ D3) +
          (encQ q).length + 1) * L ^ D4 =
        (mr q * (m1 q + m2 q + m3 q) + (m1 q + m2 q + m3 q) + (encQ q).length + 1) * L ^ D4 +
        (m1 q + 1 + (encQ q).length + (encQ q).length + 1) * L ^ D1 * L ^ D4 +
        (m2 q + 1 + (encQ q).length + (encQ q).length + 1) * L ^ D2 * L ^ D4 +
        (m3 q + 1 + (encQ q).length + (encQ q).length + 1) * L ^ D3 * L ^ D4 := by
      simp only [Nat.add_mul]; omega
    rw [hsplit]; omega
  exact ⟨D, (hall.of_enc_eq fun q ↦ by simp only [id]; rw [heq q]).mono (64 * 16 ^ D) hts hts⟩

/-- Linear-in-`k ^ len` `ComputableInO` certificate for `ltMask`. -/
theorem computableInO_ltMask :
    ∃ D : ℕ, ComputableInO
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ ltMask q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBits
      (fun q ↦ (q.1.1.1 ^ q.1.1.2 + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + q.2 + 1) ^ D)
      (fun q ↦ (q.1.1.1 ^ q.1.1.2 + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + q.2 + 1) ^ D) := by
  let encQ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  let Q := ((ℕ × ℕ) × ℕ) × ℕ
  have hcond_poly : ComputableInPolyTime (fun q : Q ↦ decide (q.1.2 < q.1.1.2 ∧ q.2 ≤ q.1.1.1))
      encQ encBool := by
    have h1 : ComputableInPolyTime (fun q : Q ↦ decide (q.1.2 < q.1.1.2)) encQ encBool :=
      ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
    have h2 : ComputableInPolyTime (fun q : Q ↦ decide (q.2 ≤ q.1.1.1)) encQ encBool :=
      ComputableInPolyTime.unary_le' (by fun_prop) (by fun_prop)
    exact (ComputableInPolyTime.bool_and' h1 h2).of_enc_eq fun q ↦ by simp
  have hblk_poly : ComputableInPolyTime (fun q : Q ↦ q.1.1.1 ^ q.1.2) encQ encNat := by fun_prop
  have hreps_poly : ComputableInPolyTime (fun q : Q ↦ q.1.1.1 ^ (q.1.1.2 - 1 - q.1.2))
      encQ encNat := by fun_prop
  have hrblk_poly : ComputableInPolyTime (fun q : Q ↦ q.2 * q.1.1.1 ^ q.1.2) encQ encNat :=
    computableInPolyTime_natMulBin.comp
      ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod hblk_poly)
  have htail_poly : ComputableInPolyTime (fun q : Q ↦ (q.1.1.1 - q.2) * q.1.1.1 ^ q.1.2)
      encQ encNat :=
    computableInPolyTime_natMulBin.comp
      ((ComputableInPolyTime.unary_to_binary.comp (by fun_prop)).prod hblk_poly)
  let m1 : Q → ℕ := fun q ↦
    if decide (q.1.2 < q.1.1.2 ∧ q.2 ≤ q.1.1.1) then q.2 * q.1.1.1 ^ q.1.2 else 0
  let m2 : Q → ℕ := fun q ↦
    if decide (q.1.2 < q.1.1.2 ∧ q.2 ≤ q.1.1.1) then (q.1.1.1 - q.2) * q.1.1.1 ^ q.1.2 else 0
  let mr : Q → ℕ := fun q ↦
    if decide (q.1.2 < q.1.1.2 ∧ q.2 ≤ q.1.1.1) then q.1.1.1 ^ (q.1.1.2 - 1 - q.1.2) else 0
  have hid : ComputableInO (id : Q → Q) encQ encQ
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) :=
    ComputableInO.of_eq (f := id) fun _ ↦ rfl
  have hm1 : ComputableInPolyTime m1 encQ encNat :=
    ComputableInPolyTime.ite' hcond_poly hrblk_poly (ComputableInPolyTime.const 0)
  have hm2 : ComputableInPolyTime m2 encQ encNat :=
    ComputableInPolyTime.ite' hcond_poly htail_poly (ComputableInPolyTime.const 0)
  have hmr : ComputableInPolyTime mr encQ encNat :=
    ComputableInPolyTime.ite' hcond_poly hreps_poly (ComputableInPolyTime.const 0)
  obtain ⟨D1, hp1⟩ := computableInO_bvRepeat_proj hid
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [true]) hm1
  obtain ⟨D2, hp2⟩ := computableInO_bvRepeat_proj hid
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [false]) hm2
  have hper := ComputableInO.bitsAppend' hp1 hp2
  obtain ⟨D3, hall⟩ := computableInO_bvRepeat_proj hid hper hmr
  have heq : ∀ q : Q,
      bvRepeat (bvRepeat [true] (m1 q) ++ bvRepeat [false] (m2 q)) (mr q) =
        ltMask q.1.1.1 q.1.1.2 q.1.2 q.2 := by
    rintro ⟨⟨⟨k, len⟩, p⟩, r⟩
    unfold ltMask
    by_cases h : p < len ∧ r ≤ k
    · dsimp only [m1, m2, mr]
      rw [decide_eq_true h]
      simp only [h.1, h.2, and_self, ↓reduceIte]
    · dsimp only [m1, m2, mr]
      rw [decide_eq_false h]
      simp only [h, Bool.false_eq_true, ↓reduceIte, bvRepeat_zero]
  set D := D1 + D2 + D3 + 5
  have hts : ∀ q : Q,
      (mr (id q) * (bvRepeat [true] (m1 (id q)) ++ bvRepeat [false] (m2 (id q))).length +
        (bvRepeat [true] (m1 (id q)) ++ bvRepeat [false] (m2 (id q))).length +
        ((m1 (id q) * [true].length + [true].length + (encQ q).length + (encQ q).length + 1) *
            ((encQ (id q)).length + 1) ^ D1 +
         (m2 (id q) * [false].length + [false].length + (encQ q).length + (encQ q).length + 1) *
            ((encQ (id q)).length + 1) ^ D2) +
        (encQ q).length + 1) * ((encQ (id q)).length + 1) ^ D3 ≤
      64 * 16 ^ D * ((q.1.1.1 ^ q.1.1.2 + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + q.2 + 1) ^ D + 1) := by
    rintro ⟨⟨⟨k, len⟩, p⟩, r⟩
    set q : Q := (((k, len), p), r)
    set S := k + len + p + r + 1
    have hL_le : (encQ q).length + 1 ≤ 16 * S := by
      simp only [encQ, q, length_encPair, encUnary_apply, List.length_replicate, S]
      omega
    have hLpow : ∀ e ≤ D, ((encQ q).length + 1) ^ e ≤ 16 ^ D * S ^ D := fun e he ↦ by
      calc ((encQ q).length + 1) ^ e
          ≤ (16 * S) ^ e := Nat.pow_le_pow_left hL_le e
        _ = 16 ^ e * S ^ e := Nat.mul_pow _ _ _
        _ ≤ 16 ^ D * S ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
            (Nat.pow_le_pow_right (by dsimp only [S]; omega) he)
    have hbound : m1 q ≤ k ^ len ∧ m2 q ≤ k ^ len ∧ mr q * (m1 q + m2 q) ≤ k ^ len := by
      by_cases h : p < len ∧ r ≤ k
      · have h1m : m1 q = r * k ^ p := by dsimp only [m1, q]; rw [decide_eq_true h]; rfl
        have h2m : m2 q = (k - r) * k ^ p := by dsimp only [m2, q]; rw [decide_eq_true h]; rfl
        have hrm : mr q = k ^ (len - 1 - p) := by dsimp only [mr, q]; rw [decide_eq_true h]; rfl
        rw [h1m, h2m, hrm]
        by_cases hk0 : k = 0
        · subst hk0; have hr0 : r = 0 := by omega
          subst hr0; simp
        · have hsum : r * k ^ p + (k - r) * k ^ p = k * k ^ p := by
            have : r + (k - r) = k := by omega
            calc r * k ^ p + (k - r) * k ^ p = (r + (k - r)) * k ^ p := by ring
              _ = k * k ^ p := by rw [this]
          have htot : k ^ (len - 1 - p) * (k * k ^ p) = k ^ len := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          have hkle : k * k ^ p ≤ k ^ len := by
            rw [← htot]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
          rw [← hsum] at hkle
          exact ⟨by omega, by omega, by rw [hsum, htot]⟩
      · have h1m : m1 q = 0 := by dsimp only [m1, q]; rw [decide_eq_false h]; rfl
        have h2m : m2 q = 0 := by dsimp only [m2, q]; rw [decide_eq_false h]; rfl
        have hrm : mr q = 0 := by dsimp only [mr, q]; rw [decide_eq_false h]; rfl
        rw [h1m, h2m, hrm]; omega
    obtain ⟨hm1_le, hm2_le, hmr_le⟩ := hbound
    simp only [List.length_append, bvRepeat_length, List.length_singleton, mul_one, id]
    set L := (encQ q).length + 1
    have hL_ge : (encQ q).length ≤ L := Nat.le_succ _
    have hpow_d3 : L ^ D3 ≤ 16 ^ D * S ^ D := hLpow D3 (by omega)
    have hpow_d31 : L * L ^ D3 ≤ 16 ^ D * S ^ D := by
      rw [← pow_succ']; exact hLpow (D3 + 1) (by omega)
    have hpow_13 : L ^ D1 * L ^ D3 ≤ 16 ^ D * S ^ D := by
      rw [← pow_add]; exact hLpow (D1 + D3) (by omega)
    have hpow_131 : L * (L ^ D1 * L ^ D3) ≤ 16 ^ D * S ^ D := by
      rw [← pow_add, ← pow_succ']; exact hLpow (D1 + D3 + 1) (by omega)
    have hpow_23 : L ^ D2 * L ^ D3 ≤ 16 ^ D * S ^ D := by
      rw [← pow_add]; exact hLpow (D2 + D3) (by omega)
    have hpow_231 : L * (L ^ D2 * L ^ D3) ≤ 16 ^ D * S ^ D := by
      rw [← pow_add, ← pow_succ']; exact hLpow (D2 + D3 + 1) (by omega)
    have hring :
        (mr q * (m1 q + m2 q) + (m1 q + m2 q) +
          ((m1 q + 1 + (encQ q).length + (encQ q).length + 1) * L ^ D1 +
           (m2 q + 1 + (encQ q).length + (encQ q).length + 1) * L ^ D2) +
          (encQ q).length + 1) * L ^ D3 =
        (mr q * (m1 q + m2 q) + (m1 q + m2 q) + 1) * L ^ D3 +
        (encQ q).length * L ^ D3 +
        (m1 q + 2) * (L ^ D1 * L ^ D3) + 2 * ((encQ q).length * (L ^ D1 * L ^ D3)) +
        (m2 q + 2) * (L ^ D2 * L ^ D3) + 2 * ((encQ q).length * (L ^ D2 * L ^ D3)) := by ring
    change _ ≤ 64 * 16 ^ D * ((k ^ len + 1) * S ^ D + 1)
    rw [hring]
    have ha : (mr q * (m1 q + m2 q) + (m1 q + m2 q) + 1) * L ^ D3 ≤
        4 * ((k ^ len + 1) * (16 ^ D * S ^ D)) := by
      calc _ ≤ (4 * (k ^ len + 1)) * (16 ^ D * S ^ D) := Nat.mul_le_mul (by omega) hpow_d3
        _ = 4 * ((k ^ len + 1) * (16 ^ D * S ^ D)) := by ring
    have hb : (encQ q).length * L ^ D3 ≤ (k ^ len + 1) * (16 ^ D * S ^ D) :=
      (Nat.mul_le_mul_right _ hL_ge).trans (hpow_d31.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have hc1 : (m1 q + 2) * (L ^ D1 * L ^ D3) ≤ 3 * ((k ^ len + 1) * (16 ^ D * S ^ D)) := by
      calc _ ≤ (3 * (k ^ len + 1)) * (16 ^ D * S ^ D) := Nat.mul_le_mul (by omega) hpow_13
        _ = 3 * ((k ^ len + 1) * (16 ^ D * S ^ D)) := by ring
    have hc2 : (encQ q).length * (L ^ D1 * L ^ D3) ≤ (k ^ len + 1) * (16 ^ D * S ^ D) :=
      (Nat.mul_le_mul_right _ hL_ge).trans (hpow_131.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have hd1 : (m2 q + 2) * (L ^ D2 * L ^ D3) ≤ 3 * ((k ^ len + 1) * (16 ^ D * S ^ D)) := by
      calc _ ≤ (3 * (k ^ len + 1)) * (16 ^ D * S ^ D) := Nat.mul_le_mul (by omega) hpow_23
        _ = 3 * ((k ^ len + 1) * (16 ^ D * S ^ D)) := by ring
    have hd2 : (encQ q).length * (L ^ D2 * L ^ D3) ≤ (k ^ len + 1) * (16 ^ D * S ^ D) :=
      (Nat.mul_le_mul_right _ hL_ge).trans (hpow_231.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have hRHS : 64 * ((k ^ len + 1) * (16 ^ D * S ^ D)) ≤
        64 * 16 ^ D * ((k ^ len + 1) * S ^ D + 1) := by
      have : 64 * ((k ^ len + 1) * (16 ^ D * S ^ D)) = 64 * 16 ^ D * ((k ^ len + 1) * S ^ D) := by
        ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  exact ⟨D, (hall.of_enc_eq fun q ↦ by simp only [id]; rw [heq q]).mono (64 * 16 ^ D) hts hts⟩

/-! ### 3. Guarded & Clamped `bvSliceSafe`, `bvForgetSafe`, `bvMoveToEndSafe` -/

/-- Guarded slice matching `bvSliceAt` whenever `p < len ∧ r < k`. -/
def bvSliceSafe (k len p r : ℕ) (tab : List Bool) : List Bool :=
  bvFilterMask tab (digitMask k len p r)

/-- Guarded, length-capped forget matching `bvForgetAt` on valid `k ^ len`-length tables. -/
def bvForgetSafe (k len p : ℕ) (tab : List Bool) : List Bool :=
  bvClamp ((List.range k).foldl (fun acc r ↦ bvOrPad acc (bvSliceSafe k len p r tab)) [])
    (k ^ (len - 1))

/-- Guarded, length-capped move-to-end matching `bvMoveToEndAt` on valid `k ^ len`-length tables. -/
def bvMoveToEndSafe (k len p : ℕ) (tab : List Bool) : List Bool :=
  bvClamp ((List.range k).foldl (fun acc r ↦ acc ++ bvSliceSafe k len p r tab) []) (k ^ len)

theorem bvSliceSafe_eq {k len p r : ℕ} (hp : p < len) (hr : r < k) (tab : List Bool) :
    bvSliceSafe k len p r tab = bvSliceAt k len p r tab := by
  rw [bvSliceAt_eq]
  unfold bvSliceSafe digitMask
  simp only [hp, hr, and_self, ↓reduceIte]

theorem bvForgetSafe_eq {k len p : ℕ} (hk : 0 < k) (hp : p < len) {tab : List Bool}
    (hlen : tab.length = k ^ len) :
    bvForgetSafe k len p tab = bvForgetAt k len p tab := by
  have hfold : ∀ (l : List ℕ) (acc : List Bool), (∀ r ∈ l, r < k) →
      l.foldl (fun a r ↦ bvOrPad a (bvSliceSafe k len p r tab)) acc =
      l.foldl (fun a r ↦ bvOrPad a (bvSliceAt k len p r tab)) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons r rs ih =>
      intro acc hlt
      simp only [List.foldl_cons, bvSliceSafe_eq hp (hlt r List.mem_cons_self)]
      exact ih _ fun x hx ↦ hlt x (List.mem_cons_of_mem r hx)
  unfold bvForgetSafe
  rw [hfold (List.range k) [] fun _ hr ↦ List.mem_range.mp hr]
  change bvClamp (bvForgetAt k len p tab) (k ^ (len - 1)) = bvForgetAt k len p tab
  exact bvClamp_eq_self (bvForgetAt_length hk hp hlen).le

theorem bvMoveToEndSafe_eq {k len p : ℕ} (hk : 0 < k) (hp : p < len) {tab : List Bool}
    (hlen : tab.length = k ^ len) :
    bvMoveToEndSafe k len p tab = bvMoveToEndAt k len p tab := by
  have hfold : ∀ (l : List ℕ) (acc : List Bool), (∀ r ∈ l, r < k) →
      l.foldl (fun a r ↦ a ++ bvSliceSafe k len p r tab) acc =
      l.foldl (fun a r ↦ a ++ bvSliceAt k len p r tab) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons r rs ih =>
      intro acc hlt
      simp only [List.foldl_cons, bvSliceSafe_eq hp (hlt r List.mem_cons_self)]
      exact ih _ fun x hx ↦ hlt x (List.mem_cons_of_mem r hx)
  unfold bvMoveToEndSafe
  rw [hfold (List.range k) [] fun _ hr ↦ List.mem_range.mp hr]
  change bvClamp (bvMoveToEndAt k len p tab) (k ^ len) = bvMoveToEndAt k len p tab
  exact bvClamp_eq_self (bvMoveToEndAt_length hk hp hlen).le

theorem bvForgetSafe_length_le (k len p : ℕ) (tab : List Bool) :
    (bvForgetSafe k len p tab).length ≤ k ^ (len - 1) :=
  bvClamp_length_le _ _

theorem bvMoveToEndSafe_length_le (k len p : ℕ) (tab : List Bool) :
    (bvMoveToEndSafe k len p tab).length ≤ k ^ len :=
  bvClamp_length_le _ _

theorem bvSliceSafe_length_le (k len p r : ℕ) (tab : List Bool) :
    (bvSliceSafe k len p r tab).length ≤ tab.length :=
  bvFilterMask_length_le tab _

theorem computableInO_bvSliceSafe :
    ∃ D : ℕ, ComputableInO
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool ↦
        bvSliceSafe q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBits) encBits
      (fun q ↦ (q.1.1.1.1 ^ q.1.1.1.2 + q.2.length + 1) *
        (q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ D)
      (fun q ↦ (q.1.1.1.1 ^ q.1.1.1.2 + q.2.length + 1) *
        (q.1.1.1.1 + q.1.1.1.2 + q.1.1.2 + q.1.2 + 1) ^ D) := by
  obtain ⟨Dm, hm⟩ := computableInO_digitMask
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have htab := ComputableInO.snd encP encBits
  have hmask := hm.comp (ComputableInO.fst encP encBits)
  have hfilt := computableInO_bvFilterMask.comp (htab.prod hmask)
  refine ⟨Dm + 2, hfilt.mono 80 (fun q ↦ ?_) (fun q ↦ ?_)⟩
  all_goals
    set k := q.1.1.1.1; set len := q.1.1.1.2; set p := q.1.1.2; set r := q.1.2
    set S := k + len + p + r + 1
    have hL : (encP q.1).length ≤ 16 * S := by
      simp only [encP, length_encPair, encUnary_apply, List.length_replicate, k, len, p, r, S]
      omega
    have hP_len : (encPair encP encBits q).length = 2 * (encP q.1).length + 1 + q.2.length := by
      simp [encBits_apply]
    have hdm : (digitMask k len p r).length ≤ k ^ len := digitMask_length_le k len p r
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hpow : S ^ Dm ≤ S ^ (Dm + 2) := Nat.pow_le_pow_right hS1 (by omega)
    have hS_le : S ≤ S ^ (Dm + 2) := Nat.le_self_pow (by omega) S
    have h1_le : 1 ≤ S ^ (Dm + 2) := Nat.one_le_pow _ _ hS1
    dsimp only [Function.comp_def]
    rw [hP_len]
    have hmul1 : (k ^ len + 1) * S ^ Dm ≤ (k ^ len + q.2.length + 1) * S ^ (Dm + 2) :=
      Nat.mul_le_mul (by omega) hpow
    have hmul2 : q.2.length ≤ (k ^ len + q.2.length + 1) * S ^ (Dm + 2) :=
      (by omega : q.2.length ≤ k ^ len + q.2.length + 1).trans (Nat.le_mul_of_pos_right _ h1_le)
    have hmul3 : k ^ len ≤ (k ^ len + q.2.length + 1) * S ^ (Dm + 2) :=
      (by omega : k ^ len ≤ k ^ len + q.2.length + 1).trans (Nat.le_mul_of_pos_right _ h1_le)
    have hmul4 : S ≤ (k ^ len + q.2.length + 1) * S ^ (Dm + 2) :=
      hS_le.trans (Nat.le_mul_of_pos_left _ (by omega))
    nlinarith

theorem length_encList_range_unary (k : ℕ) :
    (encList encUnary (List.range k)).length ≤ 2 * k * (k + 1) + 4 := by
  have h : ∀ l : List ℕ, (∀ r ∈ l, r ≤ k) →
      (encList encUnary l).length ≤ l.length * (2 * k + 2) := by
    intro l
    induction l with
    | nil => intro _; simp [encList_nil]
    | cons x xs ih =>
      intro hle
      rw [encList_cons, List.length_append, length_frame, encUnary_apply, List.length_replicate,
        List.length_cons]
      have hx := hle x List.mem_cons_self
      have hxs := ih fun y hy ↦ hle y (List.mem_cons_of_mem x hy)
      nlinarith
  have h1 := h (List.range k) fun r hr ↦ Nat.le_of_lt (List.mem_range.mp hr)
  rw [List.length_range] at h1
  nlinarith

theorem computableInO_bvForgetSafe :
    ∃ D : ℕ, ComputableInO
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ bvForgetSafe q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBits) encBits
      (fun q ↦ (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ D)
      (fun q ↦ (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ D) := by
  obtain ⟨Ds, hs⟩ := computableInO_bvSliceSafe
  let encKLP := encPair (encPair encUnary encUnary) encUnary
  let encQ := encPair encKLP encBits
  let Q := ((ℕ × ℕ) × ℕ) × List Bool
  have hprojK : ComputableInO (fun q : Q ↦ q.1.1.1) encQ encUnary
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) :=
    ((ComputableInO.fst encUnary encUnary).comp_linear
      ((ComputableInO.fst (encPair encUnary encUnary) encUnary).comp_linear
        (ComputableInO.fst encKLP encBits)))
  obtain ⟨Dr, hrangeO⟩ := computableInO_comp_poly ComputableInPolyTime.range hprojK
  let encStep := encPair (encPair encQ encBits) encUnary
  let StepIn := (Q × List Bool) × ℕ
  have hacc : ComputableInO (fun s : StepIn ↦ s.1.2) encStep encBits
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.snd encQ encBits).comp_linear (ComputableInO.fst (encPair encQ encBits) encUnary)
  have harg : ComputableInO (fun s : StepIn ↦ ((s.1.1.1, s.2), s.1.1.2))
      encStep (encPair (encPair encKLP encUnary) encBits)
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) := by
    have hp := (ComputableInO.fst encQ encBits).comp_linear
      (ComputableInO.fst (encPair encQ encBits) encUnary)
    have hklp := (ComputableInO.fst encKLP encBits).comp_linear hp
    have htab := (ComputableInO.snd encKLP encBits).comp_linear hp
    have hr := ComputableInO.snd (encPair encQ encBits) encUnary
    exact ((hklp.prod hr).prod htab).mono 4 (fun _ ↦ by dsimp only [encStep]; omega)
      (fun _ ↦ by dsimp only [encStep]; omega)
  have hstep := computableInO_bvOrPad.comp (hacc.prod (hs.comp harg))
  have hfold_len : ∀ (q : Q) (l : List ℕ),
      (l.foldl (fun acc r ↦ bvOrPad acc (bvSliceSafe q.1.1.1 q.1.1.2 q.1.2 r q.2)) []).length ≤
        q.2.length := by
    intro q l
    have hgen : ∀ (acc : List Bool), acc.length ≤ q.2.length →
        (l.foldl (fun a r ↦ bvOrPad a (bvSliceSafe q.1.1.1 q.1.1.2 q.1.2 r q.2)) acc).length ≤
          q.2.length := by
      induction l with
      | nil => intro _ h; exact h
      | cons r rs ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        exact ih _ (by rw [bvOrPad_length]; exact max_le hacc (bvSliceSafe_length_le _ _ _ _ _))
    exact hgen [] (Nat.zero_le _)
  have hstep_bd : ∀ (q : Q) (i : ℕ) (hi : i < (List.range q.1.1.1).length),
      let acc := ((List.range q.1.1.1).take i).foldl
        (fun acc r ↦ bvOrPad acc (bvSliceSafe q.1.1.1 q.1.1.2 q.1.2 r q.2)) []
      let r := (List.range q.1.1.1)[i]
      (encStep ((q, acc), r)).length +
        ((encStep ((q, acc), r)).length +
          (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + r + 1) ^ Ds) +
        (acc.length + (bvSliceSafe q.1.1.1 q.1.1.2 q.1.2 r q.2).length) ≤
        200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) *
          (2 * q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ (Ds + 2) := by
    rintro ⟨⟨⟨k, len⟩, p⟩, tab⟩ i hi
    have hacc_le : (((List.range k).take i).foldl
      (fun acc r ↦ bvOrPad acc (bvSliceSafe k len p r tab)) []).length ≤ tab.length :=
      hfold_len (((k, len), p), tab) _
    generalize ((List.range k).take i).foldl
      (fun acc r ↦ bvOrPad acc (bvSliceSafe k len p r tab)) [] = acc at hacc_le ⊢
    have hr_lt : (List.range k)[i] < k := by
      rw [List.getElem_range]; simpa [List.length_range] using hi
    have hsl_le : (bvSliceSafe k len p (List.range k)[i] tab).length ≤ tab.length :=
      bvSliceSafe_length_le _ _ _ _ _
    set r := (List.range k)[i]
    set S := 2 * k + len + p + 1
    have hLstep : (encStep (((((k, len), p), tab), acc), r)).length ≤ 64 * S + 8 * tab.length := by
      simp only [encStep, encQ, encKLP, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, S]
      omega
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hS_pow : (k + len + p + r + 1) ^ Ds ≤ S ^ (Ds + 2) :=
      (Nat.pow_le_pow_left (by dsimp only [S]; omega) Ds).trans
        (Nat.pow_le_pow_right hS1 (by omega))
    have hS_le : S ≤ S ^ (Ds + 2) := Nat.le_self_pow (by omega) S
    have h1_le : 1 ≤ S ^ (Ds + 2) := Nat.one_le_pow _ _ hS1
    set M := k ^ len + tab.length + 1
    have hA : M * (k + len + p + r + 1) ^ Ds ≤ M * S ^ (Ds + 2) := Nat.mul_le_mul_left M hS_pow
    have hB : S ≤ M * S ^ (Ds + 2) :=
      hS_le.trans (Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega))
    have hC : tab.length ≤ M * S ^ (Ds + 2) :=
      (by dsimp only [M]; omega : tab.length ≤ M).trans (Nat.le_mul_of_pos_right _ h1_le)
    have h200 : 200 * M * S ^ (Ds + 2) = 200 * (M * S ^ (Ds + 2)) := by ring
    change (encStep (((((k, len), p), tab), acc), r)).length +
      ((encStep (((((k, len), p), tab), acc), r)).length + M * (k + len + p + r + 1) ^ Ds) +
      (acc.length + (bvSliceSafe k len p r tab).length) ≤ 200 * M * S ^ (Ds + 2)
    rw [h200]; omega
  have hfold := ComputableInO.foldlWith
    (par := id) (list := fun q : Q ↦ List.range q.1.1.1) (init := fun _ ↦ ([] : List Bool))
    (step := fun q acc r ↦ bvOrPad acc (bvSliceSafe q.1.1.1 q.1.1.2 q.1.2 r q.2))
    (ComputableInO.of_eq (f := id) (encIn := encQ) (encMid := encQ) fun _ ↦ rfl)
    hrangeO
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [])
    hstep
    (R := fun q ↦ 200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) *
      (2 * q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ (Ds + 2))
    (Q := fun q ↦ 200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) *
      (2 * q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ (Ds + 2))
    (B := fun q ↦ q.2.length)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q _ _ ↦ by simp only [encBits_apply]; exact hfold_len q _)
  have hpow_poly : ComputableInPolyTime (fun klp : (ℕ × ℕ) × ℕ ↦ klp.1.1 ^ (klp.1.2 - 1))
      encKLP encNat := by fun_prop
  obtain ⟨Dc, hones⟩ := computableInO_bvRepeat_proj (ComputableInO.fst encKLP encBits)
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [true]) hpow_poly
  have hall := computableInO_bvAnd.comp (hfold.prod hones)
  set D := max (Ds + 4) (max Dr Dc + 3) + 1
  have hts : ∀ q : Q,
      (encQ q).length + ((encQ q).length + ((encUnary q.1.1.1).length + 1) ^ Dr) + (encQ q).length +
          ((List.range q.1.1.1).length + 1) *
            (200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (2 * q.1.1.1 + q.1.1.2 + q.1.2 +
              1) ^ (Ds + 2) +
              q.2.length + (encQ (id q)).length + (encList encUnary (List.range q.1.1.1)).length) +
        (q.1.1.1 ^ (q.1.1.2 - 1) * [true].length + [true].length + (encQ q).length +
          (encPair encKLP encBits q).length + 1) * ((encKLP q.1).length + 1) ^ Dc +
        (((List.range q.1.1.1).foldl
            (fun acc r ↦ bvOrPad acc (bvSliceSafe (id q).1.1.1 (id q).1.1.2 (id q).1.2 r (id q).2))
            []).length +
          (bvRepeat [true] (q.1.1.1 ^ (q.1.1.2 - 1))).length) ≤
      500 * 16 ^ D * ((q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ D +
        1) := by
    rintro ⟨⟨⟨k, len⟩, p⟩, tab⟩
    set q : Q := (((k, len), p), tab)
    have hfold_l : ((List.range k).foldl
        (fun acc r ↦ bvOrPad acc (bvSliceSafe k len p r tab)) []).length ≤ tab.length :=
      hfold_len q _
    dsimp only [id]
    generalize ((List.range k).foldl (fun acc r ↦ bvOrPad acc (bvSliceSafe k len p r tab)) []) =
      fRes at hfold_l ⊢
    set S := k + len + p + 1
    set M := k ^ len + tab.length + 1
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hEncKLP : (encKLP q.1).length + 1 ≤ 16 * S := by
      simp only [encKLP, q, length_encPair, encUnary_apply, List.length_replicate, S]
      omega
    have hEncQ : (encQ q).length ≤ 32 * S + tab.length := by
      have h1 : (encQ q).length ≤ 2 * (encKLP q.1).length + tab.length + 2 := by
        simp only [encQ, length_encPair, encBits_apply]; dsimp only [q]; omega
      omega
    have hRange : (encList encUnary (List.range k)).length ≤ 2 * S ^ 2 + 4 := by
      have h1 := length_encList_range_unary k
      have hk1 : k + 1 ≤ S := by dsimp only [S]; omega
      have h2 : k * (k + 1) ≤ S * S := Nat.mul_le_mul (by omega) hk1
      have h3 : 2 * k * (k + 1) = 2 * (k * (k + 1)) := by ring
      rw [← pow_two] at h2; omega
    have hk_pow_sub : k ^ (len - 1) ≤ k ^ len + 1 := by
      by_cases hk0 : k = 0
      · subst hk0; cases len with
        | zero => simp
        | succ n => cases n <;> simp
      · exact (Nat.pow_le_pow_right (by omega) (Nat.sub_le len 1)).trans (Nat.le_succ _)
    have hLpow : ∀ e ≤ D, ((encKLP q.1).length + 1) ^ e ≤ 16 ^ D * S ^ D := fun e he ↦ by
      calc ((encKLP q.1).length + 1) ^ e
          ≤ (16 * S) ^ e := Nat.pow_le_pow_left hEncKLP e
        _ = 16 ^ e * S ^ e := Nat.mul_pow _ _ _
        _ ≤ 16 ^ D * S ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
            (Nat.pow_le_pow_right hS1 he)
    have h2S : (k + 1) * (2 * k + len + p + 1) ^ (Ds + 2) ≤ 2 ^ (Ds + 2) * S ^ (Ds + 3) := by
      calc (k + 1) * (2 * k + len + p + 1) ^ (Ds + 2)
          ≤ S * (2 * S) ^ (Ds + 2) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
        _ = 2 ^ (Ds + 2) * (S * S ^ (Ds + 2)) := by rw [Nat.mul_pow]; ring
        _ = 2 ^ (Ds + 2) * S ^ (Ds + 3) := by rw [← pow_succ']
    have h2D : 2 ^ (Ds + 2) ≤ 16 ^ D := by
      calc 2 ^ (Ds + 2) ≤ 16 ^ (Ds + 2) := Nat.pow_le_pow_left (by decide) _
        _ ≤ 16 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
    have hSD : ∀ e ≤ D, S ^ e ≤ S ^ D := fun e he ↦ Nat.pow_le_pow_right hS1 he
    have hS1D : 1 ≤ S ^ D := Nat.one_le_pow _ _ hS1
    have hS1_le : S ≤ S ^ D := Nat.le_self_pow (by omega) S
    have hS2_le : S ^ 2 ≤ S ^ D := hSD 2 (by omega)
    have hS3_le : (k + 1) * S ^ 2 ≤ S ^ D := by
      calc (k + 1) * S ^ 2 ≤ S * S ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = S ^ 3 := by ring
        _ ≤ S ^ D := hSD 3 (by omega)
    have hSDs3 : S ^ (Ds + 3) ≤ S ^ D := hSD (Ds + 3) (by omega)
    have hDr : (k + 1) ^ Dr ≤ S ^ D :=
      (Nat.pow_le_pow_left (by omega) Dr).trans (hSD Dr (by omega))
    have hDc : ((encKLP q.1).length + 1) ^ Dc ≤ 16 ^ D * S ^ D := hLpow Dc (by omega)
    have hDc1 : ((encKLP q.1).length + 1) * ((encKLP q.1).length + 1) ^ Dc ≤ 16 ^ D * S ^ D := by
      rw [← pow_succ']; exact hLpow (Dc + 1) (by omega)
    have hrep_l : (bvRepeat [true] (k ^ (len - 1))).length ≤ k ^ len + 1 := by
      rw [bvRepeat_length, List.length_singleton, mul_one]; exact hk_pow_sub
    have h16_pos : 1 ≤ 16 ^ D := Nat.one_le_pow _ _ (by decide)
    have hMS_pos : S ^ D ≤ M * S ^ D := Nat.le_mul_of_pos_left _ hM1
    have h16MS : M * S ^ D ≤ 16 ^ D * (M * S ^ D) := Nat.le_mul_of_pos_left _ h16_pos
    have hM_le_MSD : M ≤ M * S ^ D := Nat.le_mul_of_pos_right _ hS1D
    have hones_le : (k ^ (len - 1) + 1 + (encQ q).length + (encQ q).length + 1) *
        ((encKLP q.1).length + 1) ^ Dc ≤ 72 * (16 ^ D * (M * S ^ D)) := by
      have hlin : (k ^ (len - 1) + 1 + (encQ q).length + (encQ q).length + 1) *
          ((encKLP q.1).length + 1) ^ Dc ≤
          (4 * M + 64 * S) * ((encKLP q.1).length + 1) ^ Dc :=
        Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
      have hA : 4 * M * ((encKLP q.1).length + 1) ^ Dc ≤ 4 * (16 ^ D * (M * S ^ D)) := by
        calc 4 * M * ((encKLP q.1).length + 1) ^ Dc
            ≤ 4 * M * (16 ^ D * S ^ D) := Nat.mul_le_mul_left _ hDc
          _ = 4 * (16 ^ D * (M * S ^ D)) := by ring
      have hB : 64 * S * ((encKLP q.1).length + 1) ^ Dc ≤ 64 * (16 ^ D * (M * S ^ D)) := by
        have hSL : S ≤ (encKLP q.1).length + 1 := by
          simp only [encKLP, q, length_encPair, encUnary_apply, List.length_replicate, S]
          omega
        calc 64 * S * ((encKLP q.1).length + 1) ^ Dc
            ≤ 64 * ((encKLP q.1).length + 1) * ((encKLP q.1).length + 1) ^ Dc :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hSL)
          _ = 64 * (((encKLP q.1).length + 1) * ((encKLP q.1).length + 1) ^ Dc) := by ring
          _ ≤ 64 * (16 ^ D * S ^ D) := Nat.mul_le_mul_left 64 hDc1
          _ ≤ 64 * (16 ^ D * (M * S ^ D)) :=
              Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left _ hMS_pos)
      calc (k ^ (len - 1) + 1 + (encQ q).length + (encQ q).length + 1) *
            ((encKLP q.1).length + 1) ^ Dc
          ≤ (4 * M + 64 * S) * ((encKLP q.1).length + 1) ^ Dc := hlin
        _ = 4 * M * ((encKLP q.1).length + 1) ^ Dc +
            64 * S * ((encKLP q.1).length + 1) ^ Dc := by ring
        _ ≤ 72 * (16 ^ D * (M * S ^ D)) := by omega
    have hprod_main : (k + 1) * (200 * M * (2 * k + len + p + 1) ^ (Ds + 2)) ≤
        200 * (16 ^ D * (M * S ^ D)) := by
      calc (k + 1) * (200 * M * (2 * k + len + p + 1) ^ (Ds + 2))
          = 200 * M * ((k + 1) * (2 * k + len + p + 1) ^ (Ds + 2)) := by ring
        _ ≤ 200 * M * (2 ^ (Ds + 2) * S ^ (Ds + 3)) := Nat.mul_le_mul_left _ h2S
        _ ≤ 200 * M * (16 ^ D * S ^ D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h2D hSDs3)
        _ = 200 * (16 ^ D * (M * S ^ D)) := by ring
    have hprod_rest : (k + 1) * (tab.length + (encQ q).length +
        (encList encUnary (List.range k)).length) ≤ 40 * (M * S ^ D) := by
      have h1 : (k + 1) * (tab.length + (encQ q).length +
          (encList encUnary (List.range k)).length) ≤
          (k + 1) * (2 * M + 32 * S + 2 * S ^ 2 + 4) :=
        Nat.mul_le_mul_left _ (by dsimp only [M]; omega)
      have h2 : (k + 1) * (2 * M) ≤ 2 * (M * S ^ D) := by
        calc (k + 1) * (2 * M) ≤ S * (2 * M) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (M * S) := by ring
          _ ≤ 2 * (M * S ^ D) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left M hS1_le)
      have hSS : (k + 1) * S ≤ S ^ D :=
        (Nat.mul_le_mul_right S (by omega : k + 1 ≤ S)).trans (by rw [← pow_two]; exact hS2_le)
      have hS1' : k + 1 ≤ S ^ D := (by omega : k + 1 ≤ S).trans hS1_le
      have h3 : (k + 1) * (32 * S + 2 * S ^ 2 + 4) ≤ 38 * (M * S ^ D) := by
        have hlin : (k + 1) * (32 * S + 2 * S ^ 2 + 4) =
            32 * ((k + 1) * S) + 2 * ((k + 1) * S ^ 2) + 4 * (k + 1) := by ring
        have hmul : (k + 1) * (32 * S + 2 * S ^ 2 + 4) ≤ 38 * S ^ D := by rw [hlin]; omega
        exact hmul.trans (Nat.mul_le_mul_left 38 hMS_pos)
      have hsp : (k + 1) * (2 * M + 32 * S + 2 * S ^ 2 + 4) =
          (k + 1) * (2 * M) + (k + 1) * (32 * S + 2 * S ^ 2 + 4) := by ring
      omega
    have hRHS : 500 * (16 ^ D * (M * S ^ D)) ≤ 500 * 16 ^ D * (M * S ^ D + 1) := by
      have : 500 * (16 ^ D * (M * S ^ D)) = 500 * 16 ^ D * (M * S ^ D) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hmul_split : (k + 1) * (200 * M * (2 * k + len + p + 1) ^ (Ds + 2) + tab.length +
        (encQ q).length + (encList encUnary (List.range k)).length) =
        (k + 1) * (200 * M * (2 * k + len + p + 1) ^ (Ds + 2)) +
        (k + 1) * (tab.length + (encQ q).length + (encList encUnary (List.range k)).length) := by
      ring
    have hEncQ_eq : (encPair encKLP encBits q).length = (encQ q).length := rfl
    have hRng_len : (List.range k).length = k := List.length_range
    have hU_len : (encUnary k).length = k := by simp [encUnary_apply]
    have hSing_len : ([true] : List Bool).length = 1 := rfl
    have hS_MSD : S ≤ M * S ^ D := hS1_le.trans hMS_pos
    change (encQ q).length + ((encQ q).length + ((encUnary k).length + 1) ^ Dr) + (encQ q).length +
        ((List.range k).length + 1) *
          (200 * M * (2 * k + len + p + 1) ^ (Ds + 2) + tab.length + (encQ q).length +
            (encList encUnary (List.range k)).length) +
        (k ^ (len - 1) * ([true] : List Bool).length + ([true] : List Bool).length +
          (encQ q).length + (encPair encKLP encBits q).length + 1) * ((encKLP q.1).length +
            1) ^ Dc +
        (fRes.length + (bvRepeat [true] (k ^ (len - 1))).length) ≤ 500 * 16 ^ D * (M * S ^ D + 1)
    rw [hEncQ_eq, hRng_len, hU_len, hSing_len, mul_one, hmul_split]
    omega
  refine ⟨D, (hall.of_enc_eq fun _ ↦ rfl).mono (500 * 16 ^ D) (fun q ↦ hts q) (fun q ↦ ?_)⟩
  have h1 := hts q
  have hle : 200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (2 * q.1.1.1 + q.1.1.2 + q.1.2 +
    1) ^ (Ds + 2) +
      q.2.length + (encQ (id q)).length + (encList encUnary (List.range q.1.1.1)).length ≤
      ((List.range q.1.1.1).length + 1) *
        (200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (2 * q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ (Ds +
          2) +
          q.2.length + (encQ (id q)).length + (encList encUnary (List.range q.1.1.1)).length) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  dsimp only [Function.comp_def]
  omega

theorem computableInO_bvMoveToEndSafe :
    ∃ D : ℕ, ComputableInO
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ bvMoveToEndSafe q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBits) encBits
      (fun q ↦ (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ D)
      (fun q ↦ (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ D) := by
  obtain ⟨Ds, hs⟩ := computableInO_bvSliceSafe
  let encKLP := encPair (encPair encUnary encUnary) encUnary
  let encQ := encPair encKLP encBits
  let Q := ((ℕ × ℕ) × ℕ) × List Bool
  have hprojK : ComputableInO (fun q : Q ↦ q.1.1.1) encQ encUnary
      (fun q ↦ (encQ q).length) (fun q ↦ (encQ q).length) :=
    ((ComputableInO.fst encUnary encUnary).comp_linear
      ((ComputableInO.fst (encPair encUnary encUnary) encUnary).comp_linear
        (ComputableInO.fst encKLP encBits)))
  obtain ⟨Dr, hrangeO⟩ := computableInO_comp_poly ComputableInPolyTime.range hprojK
  let encStep := encPair (encPair encQ encBits) encUnary
  let StepIn := (Q × List Bool) × ℕ
  have hacc : ComputableInO (fun s : StepIn ↦ s.1.2) encStep encBits
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) :=
    (ComputableInO.snd encQ encBits).comp_linear (ComputableInO.fst (encPair encQ encBits) encUnary)
  have harg : ComputableInO (fun s : StepIn ↦ ((s.1.1.1, s.2), s.1.1.2))
      encStep (encPair (encPair encKLP encUnary) encBits)
      (fun s ↦ (encStep s).length) (fun s ↦ (encStep s).length) := by
    have hp := (ComputableInO.fst encQ encBits).comp_linear
      (ComputableInO.fst (encPair encQ encBits) encUnary)
    have hklp := (ComputableInO.fst encKLP encBits).comp_linear hp
    have htab := (ComputableInO.snd encKLP encBits).comp_linear hp
    have hr := ComputableInO.snd (encPair encQ encBits) encUnary
    exact ((hklp.prod hr).prod htab).mono 4 (fun _ ↦ by dsimp only [encStep]; omega)
      (fun _ ↦ by dsimp only [encStep]; omega)
  have hstep := ComputableInO.bitsAppend' hacc (hs.comp harg)
  have hfold_len : ∀ (q : Q) (l : List ℕ),
      (l.foldl (fun acc r ↦ acc ++ bvSliceSafe q.1.1.1 q.1.1.2 q.1.2 r q.2) []).length ≤
        l.length * q.2.length := by
    intro q l
    have hgen : ∀ (acc : List Bool),
        (l.foldl (fun a r ↦ a ++ bvSliceSafe q.1.1.1 q.1.1.2 q.1.2 r q.2) acc).length ≤
          acc.length + l.length * q.2.length := by
      induction l with
      | nil => intro _; simp
      | cons r rs ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        have h1 := ih (acc ++ bvSliceSafe q.1.1.1 q.1.1.2 q.1.2 r q.2)
        have h2 := bvSliceSafe_length_le q.1.1.1 q.1.1.2 q.1.2 r q.2
        rw [List.length_append] at h1
        nlinarith
    simpa using hgen []
  have hstep_bd : ∀ (q : Q) (i : ℕ) (hi : i < (List.range q.1.1.1).length),
      let acc := ((List.range q.1.1.1).take i).foldl
        (fun acc r ↦ acc ++ bvSliceSafe q.1.1.1 q.1.1.2 q.1.2 r q.2) []
      let r := (List.range q.1.1.1)[i]
      (encStep ((q, acc), r)).length +
        ((encStep ((q, acc), r)).length +
          (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + r + 1) ^ Ds) ≤
        200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) *
          (2 * q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ (Ds + 3) := by
    rintro ⟨⟨⟨k, len⟩, p⟩, tab⟩ i hi
    have hacc_le : (((List.range k).take i).foldl
      (fun acc r ↦ acc ++ bvSliceSafe k len p r tab) []).length ≤ k * tab.length := by
      have h1 := hfold_len (((k, len), p), tab) ((List.range k).take i)
      have h2 : ((List.range k).take i).length ≤ k := by
        rw [List.length_take, List.length_range]; exact min_le_right _ _
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    generalize ((List.range k).take i).foldl
      (fun acc r ↦ acc ++ bvSliceSafe k len p r tab) [] = acc at hacc_le ⊢
    have hr_lt : (List.range k)[i] < k := by
      rw [List.getElem_range]; simpa [List.length_range] using hi
    set r := (List.range k)[i]
    set S := 2 * k + len + p + 1
    set M := k ^ len + tab.length + 1
    have hLstep : (encStep (((((k, len), p), tab), acc), r)).length ≤
        64 * S + 8 * ((k + 1) * tab.length) := by
      simp only [encStep, encQ, encKLP, length_encPair, encUnary_apply, encBits_apply,
        List.length_replicate, S]
      have : k * tab.length + tab.length = (k + 1) * tab.length := by ring
      omega
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hS_pow : (k + len + p + r + 1) ^ Ds ≤ S ^ (Ds + 3) :=
      (Nat.pow_le_pow_left (by dsimp only [S]; omega) Ds).trans
        (Nat.pow_le_pow_right hS1 (by omega))
    have hS_le : S ≤ S ^ (Ds + 3) := Nat.le_self_pow (by omega) S
    have hA : M * (k + len + p + r + 1) ^ Ds ≤ M * S ^ (Ds + 3) := Nat.mul_le_mul_left M hS_pow
    have hB : S ≤ M * S ^ (Ds + 3) :=
      hS_le.trans (Nat.le_mul_of_pos_left _ (by dsimp only [M]; omega))
    have hC : (k + 1) * tab.length ≤ M * S ^ (Ds + 3) := by
      calc (k + 1) * tab.length
          ≤ S * M := Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [M]; omega)
        _ = M * S := by ring
        _ ≤ M * S ^ (Ds + 3) := Nat.mul_le_mul_left M hS_le
    have h200 : 200 * M * S ^ (Ds + 3) = 200 * (M * S ^ (Ds + 3)) := by ring
    change (encStep (((((k, len), p), tab), acc), r)).length +
      ((encStep (((((k, len), p), tab), acc), r)).length + M * (k + len + p + r + 1) ^ Ds) ≤
      200 * M * S ^ (Ds + 3)
    rw [h200]; omega
  have hfold := ComputableInO.foldlWith
    (par := id) (list := fun q : Q ↦ List.range q.1.1.1) (init := fun _ ↦ ([] : List Bool))
    (step := fun q acc r ↦ acc ++ bvSliceSafe q.1.1.1 q.1.1.2 q.1.2 r q.2)
    (ComputableInO.of_eq (f := id) (encIn := encQ) (encMid := encQ) fun _ ↦ rfl)
    hrangeO
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [])
    hstep
    (R := fun q ↦ 200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) *
      (2 * q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ (Ds + 3))
    (Q := fun q ↦ 200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) *
      (2 * q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ (Ds + 3))
    (B := fun q ↦ q.1.1.1 * q.2.length)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i hi ↦ hstep_bd q i hi)
    (fun q i _ ↦ by
      simp only [encBits_apply]
      have h1 := hfold_len q ((List.range q.1.1.1).take i)
      have h2 : ((List.range q.1.1.1).take i).length ≤ q.1.1.1 := by
        rw [List.length_take, List.length_range]; exact min_le_right _ _
      exact h1.trans (Nat.mul_le_mul_right _ h2))
  have hpow_poly : ComputableInPolyTime (fun klp : (ℕ × ℕ) × ℕ ↦ klp.1.1 ^ klp.1.2)
      encKLP encNat := by fun_prop
  obtain ⟨Dc, hones⟩ := computableInO_bvRepeat_proj (ComputableInO.fst encKLP encBits)
    (ComputableInO.const (encIn := encQ) (encMid := encBits) [true]) hpow_poly
  have hall := computableInO_bvAnd.comp (hfold.prod hones)
  set D := max (Ds + 5) (max Dr Dc + 3) + 1
  have hts : ∀ q : Q,
      (encQ q).length + ((encQ q).length + ((encUnary q.1.1.1).length + 1) ^ Dr) + (encQ q).length +
          ((List.range q.1.1.1).length + 1) *
            (200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (2 * q.1.1.1 + q.1.1.2 + q.1.2 +
              1) ^ (Ds + 3) +
              q.1.1.1 * q.2.length + (encQ (id q)).length +
                (encList encUnary (List.range q.1.1.1)).length) +
        (q.1.1.1 ^ q.1.1.2 * [true].length + [true].length + (encQ q).length +
          (encPair encKLP encBits q).length + 1) * ((encKLP q.1).length + 1) ^ Dc +
        (((List.range q.1.1.1).foldl
            (fun acc r ↦ acc ++ bvSliceSafe (id q).1.1.1 (id q).1.1.2 (id q).1.2 r (id q).2)
              []).length +
          (bvRepeat [true] (q.1.1.1 ^ q.1.1.2)).length) ≤
      500 * 16 ^ D * ((q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ D +
        1) := by
    rintro ⟨⟨⟨k, len⟩, p⟩, tab⟩
    set q : Q := (((k, len), p), tab)
    have hfold_l : ((List.range k).foldl
        (fun acc r ↦ acc ++ bvSliceSafe k len p r tab) []).length ≤ k * tab.length := by
      have := hfold_len q (List.range k); rwa [List.length_range] at this
    dsimp only [id]
    generalize ((List.range k).foldl (fun acc r ↦ acc ++ bvSliceSafe k len p r tab) []) =
      fRes at hfold_l ⊢
    set S := k + len + p + 1
    set M := k ^ len + tab.length + 1
    have hS1 : 1 ≤ S := by dsimp only [S]; omega
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hEncKLP : (encKLP q.1).length + 1 ≤ 16 * S := by
      simp only [encKLP, q, length_encPair, encUnary_apply, List.length_replicate, S]
      omega
    have hEncQ : (encQ q).length ≤ 32 * S + tab.length := by
      have h1 : (encQ q).length ≤ 2 * (encKLP q.1).length + tab.length + 2 := by
        simp only [encQ, length_encPair, encBits_apply]; dsimp only [q]; omega
      omega
    have hRange : (encList encUnary (List.range k)).length ≤ 2 * S ^ 2 + 4 := by
      have h1 := length_encList_range_unary k
      have hk1 : k + 1 ≤ S := by dsimp only [S]; omega
      have h2 : k * (k + 1) ≤ S * S := Nat.mul_le_mul (by omega) hk1
      have h3 : 2 * k * (k + 1) = 2 * (k * (k + 1)) := by ring
      rw [← pow_two] at h2; omega
    have hLpow : ∀ e ≤ D, ((encKLP q.1).length + 1) ^ e ≤ 16 ^ D * S ^ D := fun e he ↦ by
      calc ((encKLP q.1).length + 1) ^ e
          ≤ (16 * S) ^ e := Nat.pow_le_pow_left hEncKLP e
        _ = 16 ^ e * S ^ e := Nat.mul_pow _ _ _
        _ ≤ 16 ^ D * S ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
            (Nat.pow_le_pow_right hS1 he)
    have h2S : (k + 1) * (2 * k + len + p + 1) ^ (Ds + 3) ≤ 2 ^ (Ds + 3) * S ^ (Ds + 4) := by
      calc (k + 1) * (2 * k + len + p + 1) ^ (Ds + 3)
          ≤ S * (2 * S) ^ (Ds + 3) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
        _ = 2 ^ (Ds + 3) * (S * S ^ (Ds + 3)) := by rw [Nat.mul_pow]; ring
        _ = 2 ^ (Ds + 3) * S ^ (Ds + 4) := by rw [← pow_succ']
    have h2D : 2 ^ (Ds + 3) ≤ 16 ^ D := by
      calc 2 ^ (Ds + 3) ≤ 16 ^ (Ds + 3) := Nat.pow_le_pow_left (by decide) _
        _ ≤ 16 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
    have hSD : ∀ e ≤ D, S ^ e ≤ S ^ D := fun e he ↦ Nat.pow_le_pow_right hS1 he
    have hS1D : 1 ≤ S ^ D := Nat.one_le_pow _ _ hS1
    have hS1_le : S ≤ S ^ D := Nat.le_self_pow (by omega) S
    have hS2_le : S ^ 2 ≤ S ^ D := hSD 2 (by omega)
    have hS3_le : (k + 1) * S ^ 2 ≤ S ^ D := by
      calc (k + 1) * S ^ 2 ≤ S * S ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = S ^ 3 := by ring
        _ ≤ S ^ D := hSD 3 (by omega)
    have hSDs4 : S ^ (Ds + 4) ≤ S ^ D := hSD (Ds + 4) (by omega)
    have hDr : (k + 1) ^ Dr ≤ S ^ D :=
      (Nat.pow_le_pow_left (by omega) Dr).trans (hSD Dr (by omega))
    have hDc : ((encKLP q.1).length + 1) ^ Dc ≤ 16 ^ D * S ^ D := hLpow Dc (by omega)
    have hDc1 : ((encKLP q.1).length + 1) * ((encKLP q.1).length + 1) ^ Dc ≤ 16 ^ D * S ^ D := by
      rw [← pow_succ']; exact hLpow (Dc + 1) (by omega)
    have hrep_l : (bvRepeat [true] (k ^ len)).length = k ^ len := by
      rw [bvRepeat_length, List.length_singleton, mul_one]
    have h16_pos : 1 ≤ 16 ^ D := Nat.one_le_pow _ _ (by decide)
    have hMS_pos : S ^ D ≤ M * S ^ D := Nat.le_mul_of_pos_left _ hM1
    have h16MS : M * S ^ D ≤ 16 ^ D * (M * S ^ D) := Nat.le_mul_of_pos_left _ h16_pos
    have hM_le_MSD : M ≤ M * S ^ D := Nat.le_mul_of_pos_right _ hS1D
    have hones_le : (k ^ len + 1 + (encQ q).length + (encQ q).length + 1) *
        ((encKLP q.1).length + 1) ^ Dc ≤ 72 * (16 ^ D * (M * S ^ D)) := by
      have hlin : (k ^ len + 1 + (encQ q).length + (encQ q).length + 1) *
          ((encKLP q.1).length + 1) ^ Dc ≤
          (4 * M + 64 * S) * ((encKLP q.1).length + 1) ^ Dc :=
        Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
      have hA : 4 * M * ((encKLP q.1).length + 1) ^ Dc ≤ 4 * (16 ^ D * (M * S ^ D)) := by
        calc 4 * M * ((encKLP q.1).length + 1) ^ Dc
            ≤ 4 * M * (16 ^ D * S ^ D) := Nat.mul_le_mul_left _ hDc
          _ = 4 * (16 ^ D * (M * S ^ D)) := by ring
      have hB : 64 * S * ((encKLP q.1).length + 1) ^ Dc ≤ 64 * (16 ^ D * (M * S ^ D)) := by
        have hSL : S ≤ (encKLP q.1).length + 1 := by
          simp only [encKLP, q, length_encPair, encUnary_apply, List.length_replicate, S]
          omega
        calc 64 * S * ((encKLP q.1).length + 1) ^ Dc
            ≤ 64 * ((encKLP q.1).length + 1) * ((encKLP q.1).length + 1) ^ Dc :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hSL)
          _ = 64 * (((encKLP q.1).length + 1) * ((encKLP q.1).length + 1) ^ Dc) := by ring
          _ ≤ 64 * (16 ^ D * S ^ D) := Nat.mul_le_mul_left 64 hDc1
          _ ≤ 64 * (16 ^ D * (M * S ^ D)) :=
              Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left _ hMS_pos)
      calc (k ^ len + 1 + (encQ q).length + (encQ q).length + 1) * ((encKLP q.1).length + 1) ^ Dc
          ≤ (4 * M + 64 * S) * ((encKLP q.1).length + 1) ^ Dc := hlin
        _ = 4 * M * ((encKLP q.1).length + 1) ^ Dc +
            64 * S * ((encKLP q.1).length + 1) ^ Dc := by ring
        _ ≤ 72 * (16 ^ D * (M * S ^ D)) := by omega
    have hprod_main : (k + 1) * (200 * M * (2 * k + len + p + 1) ^ (Ds + 3)) ≤
        200 * (16 ^ D * (M * S ^ D)) := by
      calc (k + 1) * (200 * M * (2 * k + len + p + 1) ^ (Ds + 3))
          = 200 * M * ((k + 1) * (2 * k + len + p + 1) ^ (Ds + 3)) := by ring
        _ ≤ 200 * M * (2 ^ (Ds + 3) * S ^ (Ds + 4)) := Nat.mul_le_mul_left _ h2S
        _ ≤ 200 * M * (16 ^ D * S ^ D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h2D hSDs4)
        _ = 200 * (16 ^ D * (M * S ^ D)) := by ring
    have hkq_le : k * tab.length ≤ M * S ^ D := by
      calc k * tab.length ≤ S * M := Nat.mul_le_mul (by omega) (by dsimp only [M]; omega)
        _ = M * S := by ring
        _ ≤ M * S ^ D := Nat.mul_le_mul_left M hS1_le
    have hprod_rest : (k + 1) * (k * tab.length + (encQ q).length +
        (encList encUnary (List.range k)).length) ≤ 42 * (M * S ^ D) := by
      have hk1q : (k + 1) * (k * tab.length) ≤ M * S ^ D := by
        calc (k + 1) * (k * tab.length) ≤ S * (S * M) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by dsimp only [M]; omega))
          _ = M * S ^ 2 := by ring
          _ ≤ M * S ^ D := Nat.mul_le_mul_left M hS2_le
      have h1 : (k + 1) * ((encQ q).length + (encList encUnary (List.range k)).length) ≤
          (k + 1) * (M + 32 * S + 2 * S ^ 2 + 4) :=
        Nat.mul_le_mul_left _ (by dsimp only [M]; omega)
      have h2 : (k + 1) * M ≤ M * S ^ D := by
        calc (k + 1) * M ≤ S * M := Nat.mul_le_mul_right _ (by omega)
          _ = M * S := by ring
          _ ≤ M * S ^ D := Nat.mul_le_mul_left M hS1_le
      have hSS : (k + 1) * S ≤ S ^ D :=
        (Nat.mul_le_mul_right S (by omega : k + 1 ≤ S)).trans (by rw [← pow_two]; exact hS2_le)
      have hS1' : k + 1 ≤ S ^ D := (by omega : k + 1 ≤ S).trans hS1_le
      have h3 : (k + 1) * (32 * S + 2 * S ^ 2 + 4) ≤ 38 * (M * S ^ D) := by
        have hlin : (k + 1) * (32 * S + 2 * S ^ 2 + 4) =
            32 * ((k + 1) * S) + 2 * ((k + 1) * S ^ 2) + 4 * (k + 1) := by ring
        have hmul : (k + 1) * (32 * S + 2 * S ^ 2 + 4) ≤ 38 * S ^ D := by rw [hlin]; omega
        exact hmul.trans (Nat.mul_le_mul_left 38 hMS_pos)
      have hsp1 : (k + 1) * (k * tab.length + (encQ q).length +
          (encList encUnary (List.range k)).length) =
          (k + 1) * (k * tab.length) + (k + 1) * ((encQ q).length +
          (encList encUnary (List.range k)).length) := by ring
      have hsp2 : (k + 1) * (M + 32 * S + 2 * S ^ 2 + 4) =
          (k + 1) * M + (k + 1) * (32 * S + 2 * S ^ 2 + 4) := by ring
      omega
    have hRHS : 500 * (16 ^ D * (M * S ^ D)) ≤ 500 * 16 ^ D * (M * S ^ D + 1) := by
      have : 500 * (16 ^ D * (M * S ^ D)) = 500 * 16 ^ D * (M * S ^ D) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hmul_split : (k + 1) * (200 * M * (2 * k + len + p + 1) ^ (Ds + 3) + k * tab.length +
        (encQ q).length + (encList encUnary (List.range k)).length) =
        (k + 1) * (200 * M * (2 * k + len + p + 1) ^ (Ds + 3)) +
        (k + 1) * (k * tab.length + (encQ q).length +
          (encList encUnary (List.range k)).length) := by
      ring
    have hEncQ_eq : (encPair encKLP encBits q).length = (encQ q).length := rfl
    have hRng_len : (List.range k).length = k := List.length_range
    have hU_len : (encUnary k).length = k := by simp [encUnary_apply]
    have hSing_len : ([true] : List Bool).length = 1 := rfl
    have hS_MSD : S ≤ M * S ^ D := hS1_le.trans hMS_pos
    change (encQ q).length + ((encQ q).length + ((encUnary k).length + 1) ^ Dr) + (encQ q).length +
        ((List.range k).length + 1) *
          (200 * M * (2 * k + len + p + 1) ^ (Ds + 3) + k * tab.length + (encQ q).length +
            (encList encUnary (List.range k)).length) +
        (k ^ len * ([true] : List Bool).length + ([true] : List Bool).length +
          (encQ q).length + (encPair encKLP encBits q).length + 1) * ((encKLP q.1).length +
            1) ^ Dc +
        (fRes.length + (bvRepeat [true] (k ^ len)).length) ≤ 500 * 16 ^ D * (M * S ^ D + 1)
    rw [hEncQ_eq, hRng_len, hU_len, hSing_len, mul_one, hmul_split]
    omega
  refine ⟨D, (hall.of_enc_eq fun _ ↦ rfl).mono (500 * 16 ^ D) (fun q ↦ hts q) (fun q ↦ ?_)⟩
  have h1 := hts q
  have hle : 200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (2 * q.1.1.1 + q.1.1.2 + q.1.2 +
    1) ^ (Ds + 3) +
      q.1.1.1 * q.2.length + (encQ (id q)).length + (encList encUnary (List.range q.1.1.1)).length ≤
      ((List.range q.1.1.1).length + 1) *
        (200 * (q.1.1.1 ^ q.1.1.2 + q.2.length + 1) * (2 * q.1.1.1 + q.1.1.2 + q.1.2 + 1) ^ (Ds +
          3) +
          q.1.1.1 * q.2.length + (encQ (id q)).length +
            (encList encUnary (List.range q.1.1.1)).length) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  dsimp only [Function.comp_def]
  omega

end Papers.arxiv_2604_15274
