module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Rui Li,
   "Recursion and proof theoretical characterizations of small circuit classes with modulo
   counting via discrete differential equations (long version)", arXiv:2605.23805v1,
   https://arxiv.org/abs/2605.23805v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23805.CircuitBasics
public import Papers.arxiv_2605_23805.CircuitClosures
public import Papers.arxiv_2605_23805.Defs
public import Papers.arxiv_2605_23805.ThresholdGadgets
public import Papers.arxiv_2605_23805.UniformCircuits
import CslibFrontier.Logics.FirstOrder.Ordered.Addition
import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.Division
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple
import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized `ℓ-0ODE` Closure of `FTC⁰` (`arXiv:2605.23805`, Remark `remark:ODEzgen`)

This module proves that `FTC⁰` is closed under generalized `ℓ-0ODE` with arbitrary `ℕ`-valued
`g, k` (`ArXiv_ICALP.tex:1951-1968`) via two-level block-sum iterated addition using `MAJ` gates.

## Main results

* `InFTC0.zeroODEGen`, `inFTC0_of_inAlg0ODEGen`: `[ℬ₀; ∘, ℓ-ODE₁, generalized ℓ-0ODE] ⊆ FTC⁰`.
-/

public section

namespace Papers.arxiv_2605_23805

open Cslib Cslib.Circuits.Boolean Cslib.Logic.FO.Ordered FirstOrder FirstOrder.Language

/-! ### Closure of `FTC⁰` under generalized `ℓ-0ODE` (Remark `remark:ODEzgen`) -/

private theorem zeroODEGen_W_bounds (N : ℕ) (hN : 2 ≤ N) :
    let W := len (N - 1) + 1
    2 ≤ W ∧ W ≤ N ∧ N + 1 ≤ 2 ^ W ∧ (∀ j < W, 2 ^ j < N ^ 2) ∧ 2 ^ (2 * W) ≤ N ^ 6 := by
  dsimp only
  have hpos : 0 < len (N - 1) := len_pos_of_ne_zero (by omega)
  have hlt1 : N - 1 < 2 ^ len (N - 1) := lt_two_pow_len (N - 1)
  have hge1 : 2 ^ (len (N - 1) - 1) ≤ N - 1 := by
    have htb := testBit_len_sub_one (by omega : N - 1 ≠ 0)
    by_contra hlt
    rw [Nat.testBit_lt_two_pow (not_le.mp hlt)] at htb; cases htb
  have hWleN : len (N - 1) + 1 ≤ N := by
    rcases (by omega : N = 2 ∨ 3 ≤ N) with rfl | hN3
    · decide
    · have h1 : N - 1 < 2 ^ (N - 1) := Nat.lt_two_pow_self
      have h2 : len (N - 1) ≤ N - 1 := len_le_iff_lt_two_pow.mpr h1
      omega
  have hpow1 : 2 ^ len (N - 1) ≤ 2 * (N - 1) := by
    have : len (N - 1) = (len (N - 1) - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; linarith
  have hN1 : N + 1 ≤ 2 ^ (len (N - 1) + 1) := by rw [Nat.pow_succ]; omega
  have hj : ∀ j < len (N - 1) + 1, 2 ^ j < N ^ 2 := fun j hj => by
    have h1 : 2 ^ j ≤ 2 ^ len (N - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 * (N - 1) < N * N := by have := Nat.mul_le_mul_right N hN; omega
    rw [sq]; omega
  have h2W : 2 ^ (2 * (len (N - 1) + 1)) ≤ N ^ 6 := by
    have h1 : 2 ^ (len (N - 1) + 1) ≤ 4 * (N - 1) := by rw [Nat.pow_succ]; linarith
    have h2 : 2 ^ (2 * (len (N - 1) + 1)) = (2 ^ (len (N - 1) + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm]
    rw [h2]
    have h3 : (2 ^ (len (N - 1) + 1)) ^ 2 ≤ (4 * (N - 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    have h4 : (4 * (N - 1)) ^ 2 ≤ 16 * N ^ 2 :=
      calc (4 * (N - 1)) ^ 2 ≤ (4 * N) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 16 * N ^ 2 := by ring
    have h5 : 16 ≤ N ^ 4 := by
      have := Nat.pow_le_pow_left hN 4; norm_num at this; exact this
    have h6 : 16 * N ^ 2 ≤ N ^ 6 := by
      have : N ^ 6 = N ^ 4 * N ^ 2 := by ring
      rw [this]; exact Nat.mul_le_mul_right _ h5
    omega
  exact ⟨by omega, hWleN, hN1, hj, h2W⟩

private theorem zeroODEGen_highestMax :
    IsFODefinable (r := 1) (fun N _ (v : Fin 1 → Fin N) =>
      (v 0).val + 2 = len (N - 1) + 1) := by
  have hdef : IsFODefinable (r := 1) (fun N _ (v : Fin 1 → Fin N) =>
      ∃ mx : Fin N, mx.val = N - 1 ∧ mx.val.testBit (v 0).val = true ∧
        ∀ b : Fin N, v 0 < b → mx.val.testBit b.val = false) := by
    have h1 := IsFODefinable.isMax (r := 2) 1
    have h2 := IsFODefinable.bit (r := 2) 1 0
    have h3 := ((IsFODefinable.lt (r := 3) 0 2).imp (IsFODefinable.bit (r :=
      3) 1 2).not).forall_fin
    exact (h1.and (h2.and h3)).exists_fin.of_iff fun N _ v => by
      have hs0 : ∀ (mx : Fin N), Fin.snoc (α := fun _ => Fin N) v mx 0 = v 0 := fun mx =>
        Fin.snoc_castSucc (α := fun _ => Fin N) mx v 0
      have hs1 : ∀ (mx : Fin N), Fin.snoc (α := fun _ => Fin N) v mx 1 = mx := fun mx =>
        Fin.snoc_last (α := fun _ => Fin N) mx v
      have hss0 : ∀ (mx b : Fin N),
          Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v mx) b 0 = v 0 :=
        fun mx b => by
          rw [show (0 : Fin 3) = ((0 : Fin 1).castSucc).castSucc from rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hss1 : ∀ (mx b : Fin N),
          Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v mx) b 1 = mx :=
        fun mx b => by
          rw [show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
            Fin.snoc_castSucc, Fin.snoc_last]
      have hss2 : ∀ (mx b : Fin N),
          Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v mx) b 2 = b :=
        fun mx b => Fin.snoc_last (α := fun _ => Fin N) b _
      simp only [hs0, hs1, hss0, hss1, hss2]
      constructor
      · rintro ⟨mx, hmx, hb, hall⟩
        exact ⟨mx, hmx, hb, fun b hlt => Bool.eq_false_iff.mpr (hall b hlt)⟩
      · rintro ⟨mx, hmx, hb, hall⟩
        exact ⟨mx, hmx, hb, fun b hlt htr => by rw [hall b hlt] at htr; cases htr⟩
  refine hdef.of_iff fun N _ v => ?_
  have hN : 2 ≤ N := Fact.out
  have hlt : N - 1 < 2 ^ N := (by omega : N - 1 < N).trans Nat.lt_two_pow_self
  constructor
  · rintro ⟨mx, hmx, hb, hall⟩
    rw [hmx] at hb hall
    have hlen := (isHighestBit_iff hlt (v 0)).mp ⟨hb, hall⟩
    omega
  · intro heq
    have hlen : len (N - 1) = (v 0).val + 1 := by omega
    obtain ⟨hb, hall⟩ := (isHighestBit_iff hlt (v 0)).mpr hlen
    exact ⟨⟨N - 1, by omega⟩, rfl, hb, hall⟩

private theorem zeroODEGen_jPowFO :
    IsFODefinable (r := 3) (fun N _ (v : Fin 3 → Fin N) =>
      (v 0).val < len (N - 1) + 1 ∧
      lexRank (fun i : Fin 2 => v ⟨1 + i.val, by omega⟩) < 2 ^ (v 0).val) := by
  -- In `Fin (N ^ 2)`, `∃ p : Fin (N^2), p = 2 ^ j ∧ lexRank (t0, t1) < p`!
  have hBase : IsFODefinable (r := 2) (fun M _ (a : Fin 2 → Fin M) =>
      ∃ p : Fin M, p.val = 2 ^ (a 0).val ∧ a 1 < p) :=
    ((IsFODefinable.powerOfTwo (r := 3) 2 0).and (IsFODefinable.lt (r :=
      3) 1 2)).exists_fin.of_iff
      (fun _ _ _ => by simp [Fin.snoc])
  have hpb := hBase.pullbackPow (k := 2) (by omega)
  let mapIdx : Fin (2 * 2) → Fin 4 := fun idx =>
    match finProdFinEquiv.symm idx with
    | (0, 0) => 3
    | (0, 1) => 0
    | (1, 0) => 1
    | (1, 1) => 2
  have hpowRel : IsFODefinable (r := 3) (fun N _ (v : Fin 3 → Fin N) =>
      ∃ p : Fin (N ^ 2), p.val = 2 ^ (v 0).val ∧
        lexRank (fun i : Fin 2 => v ⟨1 + i.val, by omega⟩) < p.val) := by
    refine (((IsFODefinable.natEq (r := 4) 0 3).and (hpb.relabel mapIdx)).exists_fin).of_iff
      fun N _ v => ?_
    have hN : 2 ≤ N := Fact.out
    have h0 : ∀ c : Fin N, c.val = 0 →
        lexRank (fun i : Fin 2 => (Fin.snoc v c ∘ mapIdx) (finProdFinEquiv (0, i))) = (v 0).val :=
      fun c hc => by rw [lexRank_apply, Fin.sum_univ_two]; simp [mapIdx, hc, Fin.snoc]
    have h1 : ∀ c : Fin N,
        lexRank (fun i : Fin 2 => (Fin.snoc v c ∘ mapIdx) (finProdFinEquiv (1, i))) =
        lexRank (fun i : Fin 2 => v ⟨1 + i.val, by omega⟩) :=
      fun c => by congr 1; funext i; fin_cases i <;> rfl
    constructor
    · rintro ⟨c, hc, p, hp, hlt⟩
      have hc0 : c.val = 0 := by simpa [Fin.snoc] using hc
      change p.val =
        2 ^ lexRank (fun i : Fin 2 => (Fin.snoc v c ∘ mapIdx) (finProdFinEquiv (0, i))) at hp
      change lexRank (fun i : Fin 2 => (Fin.snoc v c ∘ mapIdx) (finProdFinEquiv (1,
        i))) < p.val at hlt
      rw [h0 c hc0] at hp; rw [h1 c] at hlt
      exact ⟨p, hp, hlt⟩
    · rintro ⟨p, hp, hlt⟩
      refine ⟨⟨0, by omega⟩, by simp [Fin.snoc], p, ?_, ?_⟩
      · change p.val =
        2 ^ lexRank (fun i : Fin 2 => (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (0,
          i)))
        rwa [h0 _ rfl]
      · change lexRank (fun i : Fin 2 => (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (1,
        i))) < p.val
        rwa [h1 _]
  -- `j < W` iff `∃ h : Fin N, h + 2 = W ∧ j < h + 2` (i.e. `j ≤ h ∨ j = h + 1`).
  have hjLtW : IsFODefinable (r := 3) (fun N _ (v : Fin 3 → Fin N) =>
      (v 0).val < len (N - 1) + 1) := by
    have h1 := zeroODEGen_highestMax.relabel (fun _ : Fin 1 => (3 : Fin 4))
    have hle := IsFODefinable.le (r := 4) 0 3
    have hsucc : IsFODefinable (r := 4) (fun _ _ (w : Fin 4 → Fin _) =>
        (w 3).val + 1 = (w 0).val) :=
      ((IsFODefinable.natEq (r := 5) 1 4).and (IsFODefinable.add (r :=
        5) 3 4 0)).exists_fin.of_iff
        fun N _ w => by
          have hN : 2 ≤ N := Fact.out
          have hs0 : ∀ a : Fin N, Fin.snoc (α := fun _ => Fin N) w a 0 = w 0 := fun a =>
            Fin.snoc_castSucc (α := fun _ => Fin N) a w 0
          have hs3 : ∀ a : Fin N, Fin.snoc (α := fun _ => Fin N) w a 3 = w 3 := fun a =>
            Fin.snoc_castSucc (α := fun _ => Fin N) a w 3
          have hs4 : ∀ a : Fin N, Fin.snoc (α := fun _ => Fin N) w a 4 = a := fun a =>
            Fin.snoc_last (α := fun _ => Fin N) a w
          simp only [hs0, hs3, hs4]
          exact ⟨fun ⟨a, ha1, hadd⟩ => by omega, fun h => ⟨⟨1, by omega⟩, rfl, h⟩⟩
    refine ((h1.and (hle.or hsucc)).exists_fin).of_iff fun N _ v => ?_
    have hN : 2 ≤ N := Fact.out
    have hpos : 0 < len (N - 1) := len_pos_of_ne_zero (by omega)
    have hWleN := (zeroODEGen_W_bounds N hN).2.1
    have hs0 : ∀ h : Fin N, Fin.snoc (α := fun _ => Fin N) v h 0 = v 0 := fun h =>
      Fin.snoc_castSucc (α := fun _ => Fin N) h v 0
    have hs3 : ∀ h : Fin N, Fin.snoc (α := fun _ => Fin N) v h 3 = h := fun h =>
      Fin.snoc_last (α := fun _ => Fin N) h v
    simp only [Function.comp_apply, hs0, hs3]
    constructor
    · rintro ⟨h, hh, hle | hsc⟩
      · have : (v 0).val ≤ h.val := hle; omega
      · omega
    · intro hlt
      refine ⟨⟨len (N - 1) - 1, by omega⟩, by dsimp only; omega, ?_⟩
      by_cases hle' : (v 0).val ≤ len (N - 1) - 1
      · left; exact hle'
      · right; dsimp only; omega
  refine (hjLtW.and hpowRel).of_iff fun N _ v => ?_
  have hN : 2 ≤ N := Fact.out
  constructor
  · rintro ⟨hj, p, hp, hlt⟩; exact ⟨hj, hp ▸ hlt⟩
  · rintro ⟨hj, hlt⟩
    have hp_lt : 2 ^ (v 0).val < N ^ 2 := (zeroODEGen_W_bounds N hN).2.2.2.1 (v 0).val hj
    exact ⟨hj, ⟨2 ^ (v 0).val, hp_lt⟩, rfl, hlt⟩
-- (2) `φBitIdx`: on `(q : Fin m, j : Fin 1, pos : Fin m)` (`m + 1 + m` vars):

private theorem zeroODEGen_bitIdxFO (m : ℕ) (hm : 0 < m) :
    IsFODefinable (r := m + 1 + m) (fun N _ v =>
      let q := lexRank (fun i : Fin m => v ⟨i.val, by omega⟩)
      let j := (v ⟨m, by omega⟩).val
      let pos := lexRank (fun i : Fin m => v ⟨m + 1 + i.val, by omega⟩)
      pos = q * (len (N - 1) + 1) + j) := by
  -- In `Fin (N ^ (m + 1))`, `W = h + 2` (using `zeroODEGen_highestMax` for `h : Fin N`), and
  -- `q * W + j = pos`! Note `pos < N ^ m < N ^ (m + 1)` so `q * W + j = pos` never overflows
  -- `N ^ (m + 1)`!
  have hArith' : IsFODefinable (r := 4) (fun M _ (a : Fin 4 → Fin M) =>
      (a 1).val + 2 < M ∧ (a 0).val * ((a 1).val + 2) + (a 2).val = (a 3).val) := by
    have hCore := ((IsFODefinable.natEq (r := 7) 2 4).and
      ((IsFODefinable.add (r := 7) 1 4 5).and
        ((IsFODefinable.mul (r := 7) 0 5 6).and
          (IsFODefinable.add (r := 7) 6 2 3)))).exists_fin.exists_fin.exists_fin
    refine hCore.of_iff fun M _ a => ?_
    have hs : ∀ (c2 wW pr : Fin M),
        let w := Fin.snoc (α := fun _ => Fin M) (Fin.snoc (α := fun _ => Fin M)
          (Fin.snoc (α := fun _ => Fin M) a c2) wW) pr
        w 0 = a 0 ∧ w 1 = a 1 ∧ w 2 = a 2 ∧ w 3 = a 3 ∧ w 4 = c2 ∧ w 5 = wW ∧ w 6 = pr := by
      intro c2 wW pr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Fin.snoc_last _ _⟩
      · rw [show (0 : Fin 7) = (((0 : Fin 4).castSucc).castSucc).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · rw [show (1 : Fin 7) = (((1 : Fin 4).castSucc).castSucc).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · rw [show (2 : Fin 7) = (((2 : Fin 4).castSucc).castSucc).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · rw [show (3 : Fin 7) = (((3 : Fin 4).castSucc).castSucc).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · rw [show (4 : Fin 7) = ((Fin.last 4).castSucc).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      · rw [show (5 : Fin 7) = (Fin.last 5).castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_last]
    constructor
    · rintro ⟨c2, wW, pr, hc2, hwW, hpr, hadd⟩
      obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hs c2 wW pr
      rw [h4] at hc2; rw [h1, h4, h5] at hwW; rw [h0, h5, h6] at hpr; rw [h6, h2, h3] at hadd
      exact ⟨by have := wW.isLt; omega, by rw [← hadd, ← hpr, ← hwW, hc2]⟩
    · rintro ⟨hguard, heq⟩
      have h2 : 2 < M := by omega
      have hpr : (a 0).val * ((a 1).val + 2) < M := by have := (a 3).isLt; omega
      refine ⟨⟨2, h2⟩, ⟨(a 1).val + 2, hguard⟩, ⟨(a 0).val * ((a 1).val + 2), hpr⟩, ?_⟩
      obtain ⟨h0, h1, h2', h3, h4, h5, h6⟩ :=
        hs ⟨2, h2⟩ ⟨(a 1).val + 2, hguard⟩ ⟨(a 0).val * ((a 1).val + 2), hpr⟩
      rw [h0, h1, h2', h3, h4, h5, h6]
      exact ⟨rfl, rfl, rfl, heq⟩
  have hpb := hArith'.pullbackPow (k := m + 1) (by omega)
  -- Extra vars: `R = m + 1 + m`, `R` = `0`, `R + 1` = `h` (`h + 2 = W`).
  let R := m + 1 + m
  let mapIdx : Fin (4 * (m + 1)) → Fin (R + 2) := fun idx =>
    match finProdFinEquiv.symm idx with
    | (0, i) => if hi : i.val = 0 then ⟨R, by omega⟩ else ⟨i.val - 1, by omega⟩
    | (1, i) => if hi : i.val = m then ⟨R + 1, by omega⟩ else ⟨R, by omega⟩
    | (2, i) => if hi : i.val = m then ⟨m, by omega⟩ else ⟨R, by omega⟩
    | (3, i) => if hi : i.val = 0 then ⟨R, by omega⟩ else ⟨m + 1 + (i.val - 1), by omega⟩
  have hz0 := IsFODefinable.natEq (r := R + 2) 0 ⟨R, by omega⟩
  have hhM := zeroODEGen_highestMax.relabel (fun _ : Fin 1 => (⟨R + 1, by omega⟩ : Fin (R + 2)))
  refine ((hz0.and (hhM.and (hpb.relabel mapIdx))).exists_fin.exists_fin).of_iff fun N _ v => ?_
  have hN : 2 ≤ N := Fact.out
  have hWleN := (zeroODEGen_W_bounds N hN).2.1
  have hpos : 0 < len (N - 1) := len_pos_of_ne_zero (by omega)
  have hWlt : len (N - 1) + 1 < N ^ (m + 1) := by
    have h1 : N < N ^ (m + 1) := by
      have : N ^ 1 < N ^ (m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      simpa using this
    omega
  have hvals : ∀ (c0 ch : Fin N), c0.val = 0 →
      let w : Fin (R + 2) → Fin N := Fin.snoc (Fin.snoc v c0) ch
      lexRank (fun i : Fin (m + 1) => (w ∘ mapIdx) (finProdFinEquiv (0, i))) =
        lexRank (fun i : Fin m => v ⟨i.val, by omega⟩) ∧
      lexRank (fun i : Fin (m + 1) => (w ∘ mapIdx) (finProdFinEquiv (1, i))) = ch.val ∧
      lexRank (fun i : Fin (m + 1) => (w ∘ mapIdx) (finProdFinEquiv (2, i))) =
        (v ⟨m, by omega⟩).val ∧
      lexRank (fun i : Fin (m + 1) => (w ∘ mapIdx) (finProdFinEquiv (3, i))) =
        lexRank (fun i : Fin m => v ⟨m + 1 + i.val, by omega⟩) := by
    intro c0 ch hc0
    dsimp only
    have hwR : (Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v c0) ch
        ⟨R, by omega⟩).val = 0 := by
      have : (⟨R, by omega⟩ : Fin (R + 2)) = (Fin.last R).castSucc := by ext; simp
      rw [this, Fin.snoc_castSucc, Fin.snoc_last]; exact hc0
    have hwR1 : (Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v c0) ch
        ⟨R + 1, by omega⟩).val = ch.val := by
      have : (⟨R + 1, by omega⟩ : Fin (R + 2)) = Fin.last (R + 1) := by ext; simp
      rw [this, Fin.snoc_last]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lexRank_apply, lexRank_apply, Fin.sum_univ_succ]
      simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceDIte]
      rw [hwR, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      have hi : (⟨i.val, by omega⟩ : Fin (R + 2)) =
        ((⟨i.val, by omega⟩ : Fin R).castSucc).castSucc := by ext; simp
      rw [hi, Fin.snoc_castSucc, Fin.snoc_castSucc]
      congr 2; simp only [Fin.val_rev, Fin.val_succ]; omega
    · rw [lexRank_apply, Fin.sum_univ_castSucc]
      have hinit : ∑ i : Fin m, ((Fin.snoc (Fin.snoc v c0) ch ∘ mapIdx)
          (finProdFinEquiv (1, i.castSucc))).val * N ^ (i.castSucc : Fin (m + 1)).rev.val = 0 :=
        Finset.sum_eq_zero fun i _ => by
          simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_castSucc,
            dite_eq_right (ne_of_lt i.isLt)]
          rw [hwR, zero_mul]
      rw [hinit, zero_add]
      simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_last, ↓reduceDIte,
        Fin.rev_last, Fin.val_zero, pow_zero, mul_one, hwR1]
    · rw [lexRank_apply, Fin.sum_univ_castSucc]
      have hinit : ∑ i : Fin m, ((Fin.snoc (Fin.snoc v c0) ch ∘ mapIdx)
          (finProdFinEquiv (2, i.castSucc))).val * N ^ (i.castSucc : Fin (m + 1)).rev.val = 0 :=
        Finset.sum_eq_zero fun i _ => by
          simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_castSucc,
            dite_eq_right (ne_of_lt i.isLt)]
          rw [hwR, zero_mul]
      rw [hinit, zero_add]
      simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_last, ↓reduceDIte,
        Fin.rev_last, Fin.val_zero, pow_zero, mul_one]
      have hm' : (⟨m, by omega⟩ : Fin (R + 2)) = ((⟨m, by omega⟩ : Fin R).castSucc).castSucc := by
        ext; simp
      rw [hm', Fin.snoc_castSucc, Fin.snoc_castSucc]
    · rw [lexRank_apply, lexRank_apply, Fin.sum_univ_succ]
      simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceDIte]
      rw [hwR, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      have hi : (⟨m + 1 + i.val, by omega⟩ : Fin (R + 2)) =
          ((⟨m + 1 + i.val, by omega⟩ : Fin R).castSucc).castSucc := by ext; simp
      rw [hi, Fin.snoc_castSucc, Fin.snoc_castSucc]
      congr 2; simp only [Fin.val_rev, Fin.val_succ]; omega
  constructor
  · rintro ⟨c0, ch, hc0, hch, hrel⟩
    have hc0' : c0.val = 0 := by
      have : (⟨R, by omega⟩ : Fin (R + 2)) = (Fin.last R).castSucc := by ext; simp
      simpa [this] using hc0
    have hch' : ch.val + 2 = len (N - 1) + 1 := by
      have : (⟨R + 1, by omega⟩ : Fin (R + 2)) = Fin.last (R + 1) := by ext; simp
      simpa [this] using hch
    obtain ⟨h0, h1, h2, h3⟩ := hvals c0 ch hc0'
    change lexRank _ + 2 < N ^ (m + 1) ∧
      lexRank _ * (lexRank _ + 2) + lexRank _ = lexRank _ at hrel
    rw [h0, h1, h2, h3, hch'] at hrel
    exact hrel.2.symm
  · intro heq
    refine ⟨⟨0, by omega⟩, ⟨len (N - 1) - 1, by omega⟩, by
      have : (⟨R, by omega⟩ : Fin (R + 2)) = (Fin.last R).castSucc := by ext; simp
      simp [this], by
      have : (⟨R + 1, by omega⟩ : Fin (R + 2)) = Fin.last (R + 1) := by ext; simp
      simp [this]; omega, ?_⟩
    obtain ⟨h0, h1, h2, h3⟩ := hvals ⟨0, by omega⟩ ⟨len (N - 1) - 1, by omega⟩ rfl
    change lexRank _ + 2 < N ^ (m + 1) ∧
      lexRank _ * (lexRank _ + 2) + lexRank _ = lexRank _
    rw [h0, h1, h2, h3]
    have hch' : len (N - 1) - 1 + 2 = len (N - 1) + 1 := by omega
    rw [hch']
    exact ⟨hWlt, heq.symm⟩

private theorem zeroODEGen_decompFO (m : ℕ) (hm : 0 < m) (isOdd : Bool) :
    IsFODefinable (r := (m + 1) + m + 6) (fun N _ v =>
      let r := lexRank (fun i : Fin (m + 1) => v ⟨i.val, by omega⟩)
      let q := lexRank (fun i : Fin m => v ⟨(m + 1) + i.val, by omega⟩)
      let B := lexRank (fun i : Fin 6 => v ⟨(m + 1) + m + i.val, by omega⟩)
      let W := len (N - 1) + 1
      q % 2 = (if isOdd then 1 else 0) ∧
        ∃ d < 2 * W, r = q * W + d ∧ B.testBit d = true) := by
  let M_out := m + 1
  let Kb := max (m + 2) 6
  have hKb : 0 < Kb := by omega
  have hBase : IsFODefinable (r := 4) (fun M _ (a : Fin 4 → Fin M) =>
      2 * ((a 3).val + 2) < M ∧
      (a 1).val % 2 = (if isOdd then 1 else 0) ∧
      ∃ d < 2 * ((a 3).val + 2),
        (a 0).val = (a 1).val * ((a 3).val + 2) + d ∧ (a 2).val.testBit d = true) := by
    have hCore : IsFODefinable (r := 10) (fun _ _ w =>
        (w 4).val = 2 ∧
        (w 3).val + (w 4).val = (w 5).val ∧
        (w 5).val + (w 5).val = (w 6).val ∧
        w 7 < w 6 ∧
        (w 1).val * (w 5).val = (w 8).val ∧
        (w 8).val + (w 7).val = (w 0).val ∧
        (w 2).val.testBit (w 7).val = true ∧
        (w 9).val = (w 1).val % 2 ∧
        (w 9).val = (if isOdd then 1 else 0)) := by
      have h1 := IsFODefinable.natEq (r := 10) 2 4
      have h2 := IsFODefinable.add (r := 10) 3 4 5
      have h3 := IsFODefinable.add (r := 10) 5 5 6
      have h4 := IsFODefinable.lt (r := 10) 7 6
      have h5 := IsFODefinable.mul (r := 10) 1 5 8
      have h6 := IsFODefinable.add (r := 10) 8 7 0
      have h7 := IsFODefinable.bit (r := 10) 2 7
      have h8 := IsFODefinable.modNat (r := 10) (d := 2) (by omega) 1 9
      have h9 := IsFODefinable.natEq (r := 10) (if isOdd then 1 else 0) 9
      exact h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and h9)))))))
    refine hCore.exists_fin.exists_fin.exists_fin.exists_fin.exists_fin.exists_fin.of_iff
      fun M _ a => ?_
    have hs : ∀ (w4 w5 w6 w7 w8 w9 : Fin M),
        let v : Fin 10 → Fin M := Fin.snoc (α := fun _ => Fin M)
          (Fin.snoc (α := fun _ => Fin M) (Fin.snoc (α := fun _ => Fin M)
            (Fin.snoc (α := fun _ => Fin M) (Fin.snoc (α := fun _ => Fin M)
              (Fin.snoc (α := fun _ => Fin M) a w4) w5) w6) w7) w8) w9
        v 0 = a 0 ∧ v 1 = a 1 ∧ v 2 = a 2 ∧ v 3 = a 3 ∧ v 4 = w4 ∧ v 5 = w5 ∧
        v 6 = w6 ∧ v 7 = w7 ∧ v 8 = w8 ∧ v 9 = w9 := fun w4 w5 w6 w7 w8 w9 => by
      dsimp only
      have hc : ∀ (k : Fin 4),
          Fin.snoc (α := fun _ => Fin M) (Fin.snoc (α := fun _ => Fin M)
            (Fin.snoc (α := fun _ => Fin M) (Fin.snoc (α := fun _ => Fin M)
              (Fin.snoc (α := fun _ => Fin M) (Fin.snoc (α := fun _ => Fin M) a w4) w5) w6)
              w7) w8) w9
            ((((((k.castSucc).castSucc).castSucc).castSucc).castSucc).castSucc) = a k := fun k =>
        by simp only [Fin.snoc_castSucc]
      refine ⟨hc 0, hc 1, hc 2, hc 3, ?_, ?_, ?_, ?_, ?_,
        Fin.snoc_last (α := fun _ => Fin M) _ _⟩
      · rw [show (4 : Fin 10) =
          (((((Fin.last 4).castSucc).castSucc).castSucc).castSucc).castSucc from rfl]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · rw [show (5 : Fin 10) =
          ((((Fin.last 5).castSucc).castSucc).castSucc).castSucc from rfl]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · rw [show (6 : Fin 10) = (((Fin.last 6).castSucc).castSucc).castSucc from rfl]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · rw [show (7 : Fin 10) = ((Fin.last 7).castSucc).castSucc from rfl]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      · rw [show (8 : Fin 10) = (Fin.last 8).castSucc from rfl]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
    constructor
    · rintro ⟨w4, w5, w6, w7, w8, w9, h4, h5, h6, h7, h8, h0, hbit, hm1, hm2⟩
      obtain ⟨hs0, hs1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hs w4 w5 w6 w7 w8 w9
      rw [s4] at h4; rw [s3, s4, s5] at h5; rw [s5, s6] at h6
      rw [s7, s6] at h7; rw [hs1, s5, s8] at h8; rw [s8, s7, hs0] at h0
      rw [s2, s7] at hbit; rw [s9, hs1] at hm1; rw [s9] at hm2
      refine ⟨by have := w6.isLt; omega, by omega, w7.val, by omega,
        by rw [← h0, ← h8, ← h5, h4], hbit⟩
    · rintro ⟨h2W, hpar, d, hd, hreq, hbit⟩
      have h2lt : 2 < M := by omega
      have hWlt : (a 3).val + 2 < M := by omega
      have hprod : (a 1).val * ((a 3).val + 2) < M := by have := (a 0).isLt; omega
      have hparlt : (if isOdd then 1 else 0) < M := by cases isOdd <;> omega
      refine ⟨⟨2, h2lt⟩, ⟨(a 3).val + 2, hWlt⟩, ⟨2 * ((a 3).val + 2), h2W⟩,
        ⟨d, lt_trans hd h2W⟩, ⟨(a 1).val * ((a 3).val + 2), hprod⟩,
        ⟨if isOdd then 1 else 0, hparlt⟩, ?_⟩
      obtain ⟨hs0, hs1, s2, s3, s4, s5, s6, s7, s8, s9⟩ :=
        hs ⟨2, h2lt⟩ ⟨(a 3).val + 2, hWlt⟩ ⟨2 * ((a 3).val + 2), h2W⟩
          ⟨d, lt_trans hd h2W⟩ ⟨(a 1).val * ((a 3).val + 2), hprod⟩
          ⟨if isOdd then 1 else 0, hparlt⟩
      rw [hs0, hs1, s2, s3, s4, s5, s6, s7, s8, s9]
      refine ⟨rfl, rfl, by dsimp only; omega, hd, rfl, hreq.symm, hbit, hpar.symm, rfl⟩
  have hpb := hBase.pullbackPow (k := Kb) hKb
  let R := M_out + m + 6
  let mapIdx : Fin (4 * Kb) → Fin (R + 2) := fun idx =>
    match finProdFinEquiv.symm idx with
    | (0, i) =>
      if hi : i.val < Kb - M_out then ⟨R, by omega⟩
      else ⟨i.val - (Kb - M_out), by omega⟩
    | (1, i) =>
      if hi : i.val < Kb - m then ⟨R, by omega⟩
      else ⟨M_out + (i.val - (Kb - m)), by omega⟩
    | (2, i) =>
      if hi : i.val < Kb - 6 then ⟨R, by omega⟩
      else ⟨M_out + m + (i.val - (Kb - 6)), by omega⟩
    | (3, i) =>
      if hi : i.val = Kb - 1 then ⟨R + 1, by omega⟩
      else ⟨R, by omega⟩
  have hz0 := IsFODefinable.natEq (r := R + 2) 0 ⟨R, by omega⟩
  have hhM := zeroODEGen_highestMax.relabel (fun _ : Fin 1 => (⟨R + 1, by omega⟩ : Fin (R + 2)))
  refine ((hz0.and (hhM.and (hpb.relabel mapIdx))).exists_fin.exists_fin).of_iff fun N _ v => ?_
  have hN : 2 ≤ N := Fact.out
  have hWleN := (zeroODEGen_W_bounds N hN).2.1
  have hpos : 0 < len (N - 1) := len_pos_of_ne_zero (by omega)
  have h2Wlt : 2 * (len (N - 1) + 1) < N ^ Kb := by
    have h1 : 2 * N < N ^ 6 := by
      have hN6 : 64 ≤ N ^ 6 := by have := Nat.pow_le_pow_left hN 6; norm_num at this; exact this
      have hN2 : N ^ 2 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      have hN3 : 2 * N ≤ N ^ 2 := by nlinarith
      have hN2lt : N ^ 2 < N ^ 6 := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have h2 : N ^ 6 ≤ N ^ Kb := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega
  have hpad_rank : ∀ (d : ℕ) (hd : d ≤ Kb) (f0 : Fin d → Fin N) (c0 : Fin N), c0.val = 0 →
      lexRank (fun i : Fin Kb => if hi : i.val < Kb - d then c0 else f0 ⟨i.val - (Kb -
        d), by omega⟩) =
      lexRank f0 := by
    intro d hd f0 c0 hc0
    rw [lexRank_apply, lexRank_apply]
    have hsplit : ∑ i : Fin Kb,
        (if hi : i.val < Kb - d then c0 else f0 ⟨i.val - (Kb -
          d), by omega⟩).val * N ^ i.rev.val =
        ∑ i : Fin ((Kb - d) + d),
        (if hi : i.val < Kb - d then c0 else f0 ⟨i.val - (Kb - d), by omega⟩).val *
          N ^ (⟨i.val, by omega⟩ : Fin Kb).rev.val :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => by simp)
    rw [hsplit, Fin.sum_univ_add]
    have hfst : ∑ i : Fin (Kb - d),
        (if hi : (Fin.castAdd d i).val < Kb - d then c0
          else f0 ⟨(Fin.castAdd d i).val - (Kb - d), by omega⟩).val *
        N ^ (⟨(Fin.castAdd d i).val, by omega⟩ : Fin Kb).rev.val = 0 :=
      Finset.sum_eq_zero fun i _ => by
        simp only [Fin.val_castAdd, dite_eq_left i.isLt, hc0, zero_mul]
    rw [hfst, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_natAdd, show ¬(Kb - d + i.val < Kb - d) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left]
    congr 2; simp only [Fin.val_rev]; omega
  have hvals : ∀ (c0 ch : Fin N), c0.val = 0 →
      let w : Fin (R + 2) → Fin N := Fin.snoc (Fin.snoc v c0) ch
      lexRank (fun i : Fin Kb => (w ∘ mapIdx) (finProdFinEquiv (0, i))) =
        lexRank (fun i : Fin M_out => v ⟨i.val, by omega⟩) ∧
      lexRank (fun i : Fin Kb => (w ∘ mapIdx) (finProdFinEquiv (1, i))) =
        lexRank (fun i : Fin m => v ⟨M_out + i.val, by omega⟩) ∧
      lexRank (fun i : Fin Kb => (w ∘ mapIdx) (finProdFinEquiv (2, i))) =
        lexRank (fun i : Fin 6 => v ⟨M_out + m + i.val, by omega⟩) ∧
      lexRank (fun i : Fin Kb => (w ∘ mapIdx) (finProdFinEquiv (3, i))) = ch.val := by
    intro c0 ch hc0
    dsimp only
    have hwR : Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v c0) ch
        ⟨R, by omega⟩ = c0 := by
      have : (⟨R, by omega⟩ : Fin (R + 2)) = (Fin.last R).castSucc := by ext; simp
      rw [this, Fin.snoc_castSucc, Fin.snoc_last]
    have hwR1 : Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v c0) ch
        ⟨R + 1, by omega⟩ = ch := by
      have : (⟨R + 1, by omega⟩ : Fin (R + 2)) = Fin.last (R + 1) := by ext; simp
      rw [this, Fin.snoc_last]
    have hwV : ∀ (idx : ℕ) (hidx : idx < R),
        Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v c0) ch
          ⟨idx, by omega⟩ = v ⟨idx, hidx⟩ := fun idx hidx => by
      have : (⟨idx, by omega⟩ : Fin (R + 2)) = ((⟨idx, hidx⟩ : Fin R).castSucc).castSucc := by
        ext; simp
      rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hfn : (fun i : Fin Kb => (Fin.snoc (Fin.snoc v c0) ch ∘ mapIdx) (finProdFinEquiv (0,
      i))) =
          fun i : Fin Kb => if hi : i.val < Kb - M_out then c0
            else v ⟨i.val - (Kb - M_out), by omega⟩ := by
        funext i; simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply]
        split_ifs with hi
        · exact hwR
        · exact hwV _ (by omega)
      rw [hfn]; exact hpad_rank M_out (by omega) (fun i => v ⟨i.val, by omega⟩) c0 hc0
    · have hfn : (fun i : Fin Kb => (Fin.snoc (Fin.snoc v c0) ch ∘ mapIdx) (finProdFinEquiv (1,
      i))) =
          fun i : Fin Kb => if hi : i.val < Kb - m then c0
            else v ⟨M_out + (i.val - (Kb - m)), by omega⟩ := by
        funext i; simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply]
        split_ifs with hi
        · exact hwR
        · exact hwV _ (by omega)
      rw [hfn]; exact hpad_rank m (by omega) (fun i => v ⟨M_out + i.val, by omega⟩) c0 hc0
    · have hfn : (fun i : Fin Kb => (Fin.snoc (Fin.snoc v c0) ch ∘ mapIdx) (finProdFinEquiv (2,
      i))) =
          fun i : Fin Kb => if hi : i.val < Kb - 6 then c0
            else v ⟨M_out + m + (i.val - (Kb - 6)), by omega⟩ := by
        funext i; simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply]
        split_ifs with hi
        · exact hwR
        · exact hwV _ (by omega)
      rw [hfn]; exact hpad_rank 6 (by omega) (fun i => v ⟨M_out + m + i.val, by omega⟩) c0 hc0
    · have hfn : (fun i : Fin Kb => (Fin.snoc (Fin.snoc v c0) ch ∘ mapIdx) (finProdFinEquiv (3,
      i))) =
          fun i : Fin Kb => if hi : i.val < Kb - 1 then c0
            else (fun _ : Fin 1 => ch) ⟨i.val - (Kb - 1), by omega⟩ := by
        funext i; simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply]
        by_cases hlast : i.val = Kb - 1
        · rw [dite_eq_left hlast, dite_eq_right (by omega), hwR1]
        · rw [dite_eq_right hlast, dite_eq_left (by omega), hwR]
      rw [hfn, hpad_rank 1 (by omega) (fun _ => ch) c0 hc0]
      simp [lexRank_apply]
  have hlex : ∀ (g : Fin Kb → Fin N), (lexEquiv g).val = lexRank g := fun _ => rfl
  constructor
  · rintro ⟨c0, ch, hc0, hch, hrel⟩
    have hc0' : c0.val = 0 := by
      have : (⟨R, by omega⟩ : Fin (R + 2)) = (Fin.last R).castSucc := by ext; simp
      simpa [this] using hc0
    have hch' : ch.val + 2 = len (N - 1) + 1 := by
      have : (⟨R + 1, by omega⟩ : Fin (R + 2)) = Fin.last (R + 1) := by ext; simp
      simpa [this] using hch
    obtain ⟨h0, h1, h2, h3⟩ := hvals c0 ch hc0'
    dsimp only at hrel
    simp only [hlex] at hrel
    rw [h0, h1, h2, h3, hch'] at hrel
    exact hrel.2
  · intro h
    refine ⟨⟨0, by omega⟩, ⟨len (N - 1) - 1, by omega⟩, by
      have : (⟨R, by omega⟩ : Fin (R + 2)) = (Fin.last R).castSucc := by ext; simp
      simp [this], by
      have : (⟨R + 1, by omega⟩ : Fin (R + 2)) = Fin.last (R + 1) := by ext; simp
      simp [this]; omega, ?_⟩
    obtain ⟨h0, h1, h2, h3⟩ := hvals ⟨0, by omega⟩ ⟨len (N - 1) - 1, by omega⟩ rfl
    dsimp only
    simp only [hlex]
    rw [h0, h1, h2, h3]
    have hch' : len (N - 1) - 1 + 2 = len (N - 1) + 1 := by omega
    rw [hch']
    exact ⟨h2Wlt, h⟩

private theorem zeroODEGen_ltOut (M_out : ℕ) (hM : 0 < M_out) :
    IsFODefinable (r := M_out + M_out) (fun _ _ v =>
      lexRank (fun i : Fin M_out => v (Fin.natAdd M_out i)) <
        lexRank (fun i : Fin M_out => v (Fin.castAdd M_out i))) := by
  have hpb := (IsFODefinable.lt (r := 2) 1 0).pullbackPow (k := M_out) (by omega)
  let mapIdx : Fin (2 * M_out) → Fin (M_out + M_out) := fun idx =>
    match finProdFinEquiv.symm idx with
    | (0, i) => Fin.castAdd M_out i
    | (1, i) => Fin.natAdd M_out i
  refine (hpb.relabel mapIdx).of_iff fun N _ v => ?_
  simp only [Fin.lt_def, Function.comp_apply, mapIdx, Equiv.symm_apply_apply]; rfl

private theorem zeroODEGen_midOut (M_out : ℕ) (hM : 0 < M_out) :
    IsFODefinable (r := M_out + M_out + M_out) (fun _ _ v =>
      lexRank (fun i : Fin M_out => v (Fin.castAdd M_out (Fin.natAdd M_out i))) <
        lexRank (fun i : Fin M_out => v (Fin.natAdd (M_out + M_out) i)) ∧
      lexRank (fun i : Fin M_out => v (Fin.natAdd (M_out + M_out) i)) <
        lexRank (fun i : Fin M_out => v (Fin.castAdd M_out (Fin.castAdd M_out i)))) := by
  have hpb := ((IsFODefinable.lt (r := 3) 1 2).and (IsFODefinable.lt (r := 3) 2 0)).pullbackPow
    (k := M_out) (by omega)
  let mapIdx : Fin (3 * M_out) → Fin (M_out + M_out + M_out) := fun idx =>
    match finProdFinEquiv.symm idx with
    | (0, i) => Fin.castAdd M_out (Fin.castAdd M_out i)
    | (1, i) => Fin.castAdd M_out (Fin.natAdd M_out i)
    | (2, i) => Fin.natAdd (M_out + M_out) i
  refine (hpb.relabel mapIdx).of_iff fun N _ v => ?_
  simp only [Fin.lt_def, Function.comp_apply, mapIdx, Equiv.symm_apply_apply]; rfl

/-- `FTC⁰` is closed under generalized `ℓ-0ODE` with arbitrary `ℕ`-valued `g, k`
(Remark `remark:ODEzgen`, `ArXiv_ICALP.tex:1951-1968`). -/
theorem InFTC0.zeroODEGen {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFTC0 g) (hk : InFTC0 k) (hf : IsLength0ODEGen f g k) :
    InFTC0 f := by
  obtain ⟨mg, eg, hmg, heg⟩ := hg
  obtain ⟨mk, ek, hmk, hek⟩ := hk
  let m := max mg mk
  have hm : 0 < m := lt_of_lt_of_le hmg (le_max_left _ _)
  let egW : UniformGateExpr .tc0 (p + 1) m := liftTC0 (eg.widen (le_max_left mg mk))
  let ekW : UniformGateExpr .tc0 (p + 1) (m + 1) :=
    (liftTC0 ((ek.widen (le_max_right mg mk)).subst0 (alphaExpr .tc0 p))).relabel
      (Fin.cast (Nat.add_comm 1 m))
  -- Block width `W = len (N - 1) + 1` satisfies `2 ≤ W ≤ N`, `N + 1 ≤ 2^W`, `2^(2W) ≤ N^6`.
  let M_out := m + 1
  -- Build `blockWires : UniformGateExpr .tc0 (p + 1) (m + 5)`!
  -- Coordinates `0..m-1`: `q`, `m`: `c`, `m+1`: `u`, `m+2`: `j`, `m+3..m+4`: `t0, t1`.
  obtain ⟨φjpow, hφjpow⟩ := zeroODEGen_jPowFO
  obtain ⟨φbitIdx, hφbitIdx⟩ := zeroODEGen_bitIdxFO m hm
  obtain ⟨φc0, hφc0⟩ := IsFODefinable.natEq (r := m + 5) 0 ⟨m, by omega⟩
  obtain ⟨φc1, hφc1⟩ := IsFODefinable.natEq (r := m + 5) 1 ⟨m, by omega⟩
  obtain ⟨φu0, hφu0⟩ := IsFODefinable.natEq (r := m + 5) 0 ⟨m + 1, by omega⟩
  obtain ⟨φleX, hφleX⟩ := IsFODefinable.le (r := m + 6) ⟨m + 1, by omega⟩ ⟨m + 5, by omega⟩
  let uLtLenX : UniformGateExpr .tc0 (p + 1) (m + 5) :=
    .or (.and2 (.foConst φleX) (.relabel (fun _ : Fin 1 => Fin.last (m + 5)) (.input 0)))
  let jPowGuard : UniformGateExpr .tc0 (p + 1) (m + 5) :=
    .relabel (fun i : Fin 3 => ⟨m + 2 + i.val, by omega⟩) (.foConst φjpow)
  -- `kBit (q, c, u, j, t0, t1)`: `∃ pos : Fin m → Fin N, lexRank pos = lexRank q * W + j ∧ ekW(u,
  -- pos)`.
  let kBit : UniformGateExpr .tc0 (p + 1) (m + 5) :=
    .orMany m (.and2
      (.relabel (fun i : Fin (m + 1 + m) =>
        if hi : i.val < m then ⟨i.val, by omega⟩
        else if hi2 : i.val = m then ⟨m + 2, by omega⟩
        else ⟨m + 5 + (i.val - (m + 1)), by omega⟩) (.foConst φbitIdx))
      (.relabel (Fin.cases (⟨m + 1, by omega⟩ : Fin (m + 5 + m))
        (fun i : Fin m => ⟨m + 5 + i.val, by omega⟩)) ekW))
  let gBit : UniformGateExpr .tc0 (p + 1) (m + 5) :=
    .orMany m (.and2
      (.relabel (fun i : Fin (m + 1 + m) =>
        if hi : i.val < m then ⟨i.val, by omega⟩
        else if hi2 : i.val = m then ⟨m + 2, by omega⟩
        else ⟨m + 5 + (i.val - (m + 1)), by omega⟩) (.foConst φbitIdx))
      (.relabel (fun i : Fin m => ⟨m + 5 + i.val, by omega⟩) egW))
  let blockWires : UniformGateExpr .tc0 (p + 1) (m + 5) :=
    .and2 jPowGuard
      (.or2
        (.and2 (.foConst φc0) (.and2 uLtLenX kBit))
        (.and2 (.and2 (.foConst φc1) (.foConst φu0)) gBit))
  let blockEq : UniformGateExpr .tc0 (p + 1) (m + 6) := blockWires.weightEqExpr
  obtain ⟨φEven, hφEven⟩ := zeroODEGen_decompFO m hm false
  obtain ⟨φOdd, hφOdd⟩ := zeroODEGen_decompFO m hm true
  let eEven : UniformGateExpr .tc0 (p + 1) M_out :=
    .orMany m (.orMany 6 (.and2 (.relabel (Fin.natAdd M_out) blockEq) (.foConst φEven)))
  let eOdd : UniformGateExpr .tc0 (p + 1) M_out :=
    .orMany m (.orMany 6 (.and2 (.relabel (Fin.natAdd M_out) blockEq) (.foConst φOdd)))
  obtain ⟨φLtO, hφLtO⟩ := zeroODEGen_ltOut M_out (by omega)
  obtain ⟨φMidO, hφMidO⟩ := zeroODEGen_midOut M_out (by omega)
  let carryEO : UniformGateExpr .tc0 (p + 1) M_out :=
    .orMany M_out (.and2 (.foConst φLtO)
      (.and2 (.and2 (.relabel (Fin.natAdd M_out) eEven) (.relabel (Fin.natAdd M_out) eOdd))
        (.andMany M_out (.imp2 (.foConst φMidO)
          (.or2 (.relabel (Fin.natAdd (M_out + M_out)) eEven)
                (.relabel (Fin.natAdd (M_out + M_out)) eOdd))))))
  let e : UniformGateExpr .tc0 (p + 1) M_out :=
    .xor2 (.xor2 eEven eOdd) carryEO
  refine ⟨M_out, e, by omega, fun N _ x hx => ?_⟩
  have hN : 2 ≤ N := Fact.out
  have hx0 : x 0 < 2 ^ N := hx 0
  have hxy : ∀ j : Fin p, x j.succ < 2 ^ N := fun j => hx j.succ
  have hgN := heg N (fun j => x j.succ) hxy
  have hclosed := isLength0ODEGen_closed_form hf (x 0) (fun j => x j.succ)
  have hcons : consArg (x 0) (fun j => x j.succ) = x := by
    funext i; refine Fin.cases rfl (fun j => rfl) i
  rw [hcons] at hclosed
  set W := len (N - 1) + 1
  obtain ⟨hW2, hWleN, hN1le, hjPow, h2Wle⟩ := zeroODEGen_W_bounds N hN
  have hlen : len (x 0) ≤ N := len_le_iff_lt_two_pow.mpr hx0
  have hg_lt : g (fun j => x j.succ) < 2 ^ (N ^ m) :=
    hgN.1.trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have hk_lt : ∀ u : Fin N, k (consArg (alpha u.val) (fun j => x j.succ)) < 2 ^ (N ^ m) :=
    fun u => by
    have hax : ∀ j : Fin (p + 1), consArg (alpha u.val) (fun i => x i.succ) j < 2 ^ N := fun j =>
      Fin.cases (by
        have hlt : alpha u.val < 2 ^ u.val := by
          rw [alpha_eq_pow_sub]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one
        exact hlt.trans_le (Nat.pow_le_pow_right (by omega) u.isLt.le))
        (fun i => hxy i) j
    exact (hek N _ hax).1.trans_le
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  have hfx_lt : f x < 2 ^ (N ^ M_out) := by
    rw [hclosed]
    have hsum : ∑ u ∈ Finset.range (len (x 0)), k (consArg (alpha u) (fun j => x j.succ)) ≤
        len (x 0) * (2 ^ (N ^ m) - 1) := by
      calc _ ≤ ∑ _u ∈ Finset.range (len (x 0)), (2 ^ (N ^ m) - 1) :=
        Finset.sum_le_sum fun u hu => by
              have huN : u < N := lt_of_lt_of_le (Finset.mem_range.mp hu) hlen
              have hku := hk_lt ⟨u, huN⟩; dsimp only at hku; omega
        _ = len (x 0) * (2 ^ (N ^ m) - 1) := by simp
    have htot : g (fun j => x j.succ) + ∑ u ∈ Finset.range (len (x 0)),
        k (consArg (alpha u) (fun j => x j.succ)) < (N + 1) * 2 ^ (N ^ m) := by
      have h1 : len (x 0) * (2 ^ (N ^ m) - 1) ≤ N * 2 ^ (N ^ m) :=
        (Nat.mul_le_mul_right _ hlen).trans (Nat.mul_le_mul_left N (Nat.sub_le _ 1))
      calc _ < 2 ^ (N ^ m) + N * 2 ^ (N ^ m) := by omega
        _ = (N + 1) * 2 ^ (N ^ m) := by ring
    have hN1 : N + 1 ≤ 2 ^ N := by
      have : ∀ n, 2 ≤ n → n + 1 ≤ 2 ^ n := fun n hn => by
        induction n with
        | zero => omega
        | succ n ih =>
          rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
          · decide
          · rw [Nat.pow_succ]; have := ih hn2; omega
      exact this N hN
    have hmul : (N + 1) * 2 ^ (N ^ m) ≤ 2 ^ (N + N ^ m) := by
      rw [pow_add]; exact Nat.mul_le_mul_right _ hN1
    have hexp : N + N ^ m ≤ N ^ M_out := by
      have h1 : N ≤ N ^ m := Nat.le_self_pow hm.ne' N
      have h2 : N ^ M_out = N ^ m * N := by simp [M_out, Nat.pow_succ]
      nlinarith
    exact (htot.trans_le hmul).trans_le (Nat.pow_le_pow_right (by omega) hexp)
  refine ⟨hfx_lt, fun w => ?_⟩
  classical
  -- Define block sums `B q` for `q < N ^ m`, plus `E_N` and `O_N`!
  let B (q : ℕ) : ℕ :=
    (∑ j ∈ Finset.range W, ((g (fun i => x i.succ)).testBit (q * W + j)).toNat * 2 ^ j) +
    ∑ u ∈ Finset.range (len (x 0)),
      ∑ j ∈ Finset.range W, ((k (consArg (alpha u) (fun i => x i.succ))).testBit (q * W +
        j)).toNat * 2 ^ j
  have hB_lt : ∀ q, B q < 2 ^ (2 * W) := fun q => by
    have hgB : ∑ j ∈ Finset.range W, ((g (fun i => x i.succ)).testBit (q * W +
      j)).toNat * 2 ^ j < 2 ^ W :=
      sum_bits_lt_two_pow W (fun j => (g (fun i => x i.succ)).testBit (q * W + j))
    have hkB : ∀ u, ∑ j ∈ Finset.range W,
        ((k (consArg (alpha u) (fun i => x i.succ))).testBit (q * W + j)).toNat * 2 ^ j ≤
          2 ^ W - 1 :=
      fun u => Nat.le_sub_one_of_lt (sum_bits_lt_two_pow W _)
    have hsum : ∑ u ∈ Finset.range (len (x 0)),
        ∑ j ∈ Finset.range W, ((k (consArg (alpha u) (fun i => x i.succ))).testBit (q * W +
          j)).toNat * 2 ^ j ≤
        N * (2 ^ W - 1) := by
      calc _ ≤ ∑ _u ∈ Finset.range (len (x 0)), (2 ^ W - 1) := Finset.sum_le_sum fun u _ => hkB u
        _ = len (x 0) * (2 ^ W - 1) := by simp
        _ ≤ N * (2 ^ W - 1) := Nat.mul_le_mul_right _ hlen
    have h2 : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by rw [two_mul, pow_add]
    rw [h2]
    have h3 : N * (2 ^ W - 1) ≤ N * 2 ^ W := Nat.mul_le_mul_left N (Nat.sub_le _ 1)
    have h4 : (N + 1) * 2 ^ W ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul_right _ hN1le
    calc B q < 2 ^ W + N * 2 ^ W := by dsimp only [B]; omega
      _ = (N + 1) * 2 ^ W := by ring
      _ ≤ 2 ^ W * 2 ^ W := h4
  let E_N := ∑ q ∈ (Finset.range (N ^ m)).filter (fun q => q % 2 = 0), B q * 2 ^ (q * W)
  let O_N := ∑ q ∈ (Finset.range (N ^ m)).filter (fun q => q % 2 = 1), B q * 2 ^ (q * W)
  have hEO_sum : E_N + O_N = f x := by
    rw [← two_pow_mul_split W (N ^ m) B, hclosed]
    have hNmW : N ^ m ≤ N ^ m * W := Nat.le_mul_of_pos_right _ (by omega)
    have hpowNmW : 2 ^ (N ^ m) ≤ 2 ^ (N ^ m * W) := Nat.pow_le_pow_right (by omega) hNmW
    have hgb := sum_range_blocks_eq W (N ^ m) (g (fun j => x j.succ))
      (hg_lt.trans_le hpowNmW)
    have hkb : ∀ u ∈ Finset.range (len (x 0)),
        k (consArg (alpha u) (fun j => x j.succ)) =
        ∑ q ∈ Finset.range (N ^ m),
          (∑ j ∈ Finset.range W,
            ((k (consArg (alpha u) (fun j => x j.succ))).testBit (q * W + j)).toNat * 2 ^ j) *
            2 ^ (q * W) := fun u hu =>
      sum_range_blocks_eq W (N ^ m) _
        ((hk_lt ⟨u, lt_of_lt_of_le (Finset.mem_range.mp hu) hlen⟩).trans_le hpowNmW)
    calc ∑ q ∈ Finset.range (N ^ m), B q * 2 ^ (q * W)
        = (∑ q ∈ Finset.range (N ^ m),
            (∑ j ∈ Finset.range W, ((g (fun i => x i.succ)).testBit (q * W + j)).toNat * 2 ^ j) *
              2 ^ (q * W)) +
          ∑ q ∈ Finset.range (N ^ m),
            (∑ u ∈ Finset.range (len (x 0)),
              ∑ j ∈ Finset.range W,
                ((k (consArg (alpha u) (fun i => x i.succ))).testBit (q * W + j)).toNat * 2 ^ j) *
              2 ^ (q * W) := by
          simp only [B, add_mul, Finset.sum_add_distrib]
      _ = g (fun j => x j.succ) + ∑ u ∈ Finset.range (len (x 0)),
            ∑ q ∈ Finset.range (N ^ m),
              (∑ j ∈ Finset.range W,
                ((k (consArg (alpha u) (fun i => x i.succ))).testBit (q * W + j)).toNat * 2 ^ j) *
                2 ^ (q * W) := by
          rw [← hgb]; congr 1
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = g (fun j => x j.succ) + ∑ u ∈ Finset.range (len (x 0)),
            k (consArg (alpha u) (fun j => x j.succ)) := by
          congr 1; exact Finset.sum_congr rfl fun u hu => (hkb u hu).symm
  -- Bit formulas for `E_N` and `O_N`!
  have hE_bit : ∀ r : ℕ, E_N.testBit r = true ↔
      ∃ q < N ^ m, q % 2 = 0 ∧ ∃ d < 2 * W, r = q * W + d ∧ (B q).testBit d = true := by
    intro r
    let M_e := (N ^ m + 1) / 2
    have hE_eq : E_N = ∑ s ∈ Finset.range M_e, B (2 * s) * 2 ^ (s * (2 * W)) := by
      refine Finset.sum_bij (fun q _ => q / 2) ?_ ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢; omega
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_filter] at hq₁ hq₂; omega
      · intro s hs; rw [Finset.mem_range] at hs
        refine ⟨2 * s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro q hq; simp only [Finset.mem_filter] at hq
        have hq2 : 2 * (q / 2) = q := by omega
        have hmul : q / 2 * (2 * W) = q * W := by
          calc q / 2 * (2 * W) = (2 * (q / 2)) * W := by ring
            _ = q * W := by rw [hq2]
        rw [hq2, hmul]
    rw [hE_eq, testBit_disjoint_blocks W (by omega) (fun s => B (2 * s)) (fun s => hB_lt (2 * s))]
    constructor
    · intro h
      by_cases hlt : r / (2 * W) < M_e
      · rw [ite_eq_left hlt] at h
        refine ⟨2 * (r / (2 * W)), by omega, by omega, r % (2 * W), Nat.mod_lt r (by omega), ?_, h⟩
        have := Nat.div_add_mod r (2 * W); linarith
      · rw [ite_eq_right hlt] at h; cases h
    · rintro ⟨q, hqlt, hqpar, d, hdlt, hr, htb⟩
      have hq2 : 2 * (q / 2) = q := by omega
      have hr' : r = (2 * W) * (q / 2) + d := by
        have : q * W = (2 * W) * (q / 2) := by
          calc q * W = (2 * (q / 2)) * W := by rw [hq2]
            _ = (2 * W) * (q / 2) := by ring
        omega
      have hdiv : r / (2 * W) = q / 2 := by
        rw [hr', Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdlt, add_zero]
      have hrem : r % (2 * W) = d := by
        rw [hr', Nat.mul_add_mod, Nat.mod_eq_of_lt hdlt]
      rw [ite_eq_left (by omega), hdiv, hrem, hq2]
      exact htb
  have hO_bit : ∀ r : ℕ, O_N.testBit r = true ↔
      ∃ q < N ^ m, q % 2 = 1 ∧ ∃ d < 2 * W, r = q * W + d ∧ (B q).testBit d = true := by
    intro r
    let M_o := N ^ m / 2
    have hO_eq : O_N = (∑ s ∈ Finset.range M_o, B (2 * s + 1) * 2 ^ (s * (2 * W))) * 2 ^ W := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun q _ => q / 2) ?_ ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢; omega
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_filter] at hq₁ hq₂; omega
      · intro s hs; rw [Finset.mem_range] at hs
        refine ⟨2 * s +
          1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro q hq; simp only [Finset.mem_filter] at hq
        have hq2 : 2 * (q / 2) + 1 = q := by omega
        have hmul : q / 2 * (2 * W) + W = q * W := by
          calc q / 2 * (2 * W) + W = (2 * (q / 2) + 1) * W := by ring
            _ = q * W := by rw [hq2]
        rw [hq2, mul_assoc, ← pow_add, hmul]
    rw [hO_eq]
    by_cases hrW : r < W
    · have htb0 : ((∑ s ∈ Finset.range M_o, B (2 * s + 1) * 2 ^ (s * (2 * W))) *
          2 ^ W).testBit r = false := by
        have hpow : 2 ^ W = (2 * 2 ^ (W - r - 1)) * 2 ^ r := by
          conv_lhs => rw [show W = (W - r - 1) + 1 + r by omega, pow_add, pow_add, pow_one,
            mul_comm (2 ^ (W - r - 1)) 2]
        rw [Nat.testBit_eq_decide_div_mod_eq, hpow, ← mul_assoc,
          Nat.mul_div_cancel _ (Nat.two_pow_pos r), mul_left_comm, Nat.mul_mod_right]
        rfl
      rw [htb0]
      constructor
      · intro h; cases h
      · rintro ⟨q, _, hqpar, d, _, hr, _⟩
        have hq1 : 1 ≤ q := by omega
        have : W ≤ q * W := Nat.le_mul_of_pos_left W hq1
        omega
    · have hpow : 2 ^ r = 2 ^ W * 2 ^ (r - W) := by
        rw [← pow_add, Nat.add_sub_of_le (not_lt.mp hrW)]
      have htb_shift : ((∑ s ∈ Finset.range M_o, B (2 * s +
        1) * 2 ^ (s * (2 * W))) * 2 ^ W).testBit r =
          (∑ s ∈ Finset.range M_o, B (2 * s + 1) * 2 ^ (s * (2 * W))).testBit (r - W) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
          ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos W)]
      rw [htb_shift, testBit_disjoint_blocks W (by omega) (fun s => B (2 * s + 1))
        (fun s => hB_lt (2 * s + 1))]
      constructor
      · intro h
        by_cases hlt : (r - W) / (2 * W) < M_o
        · rw [ite_eq_left hlt] at h
          refine ⟨2 * ((r - W) / (2 * W)) + 1, by omega, by omega, (r - W) % (2 * W),
            Nat.mod_lt _ (by omega), ?_, h⟩
          have hdm := Nat.div_add_mod (r - W) (2 * W)
          have hW : r = (r - W) + W := by omega
          linarith
        · rw [ite_eq_right hlt] at h; cases h
      · rintro ⟨q, hqlt, hqpar, d, hdlt, hr, htb⟩
        have hq2 : 2 * (q / 2) + 1 = q := by omega
        have hr' : r - W = (2 * W) * (q / 2) + d := by
          have : q * W = (2 * W) * (q / 2) + W := by
            calc q * W = (2 * (q / 2) + 1) * W := by rw [hq2]
              _ = (2 * W) * (q / 2) + W := by ring
          omega
        have hdiv : (r - W) / (2 * W) = q / 2 := by
          rw [hr', Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdlt, add_zero]
        have hrem : (r - W) % (2 * W) = d := by
          rw [hr', Nat.mul_add_mod, Nat.mod_eq_of_lt hdlt]
        rw [ite_eq_left (by omega), hdiv, hrem, hq2]
        exact htb
  -- Evaluate `egW` and `ekW` on `m`-tuples.
  have hegW : ∀ pos : Fin m → Fin N,
      egW.eval N (fun j b => (x j).testBit b.val) pos =
        (g (fun j => x j.succ)).testBit (lexRank pos) := by
    intro pos
    rw [eval_liftTC0, eg.eval_widen (le_max_left mg mk)]
    by_cases hz : ∀ i : Fin (m - mg), (pos ⟨i.val, by omega⟩).val = 0
    · rw [ite_eq_left hz, ← hgN.2]
      congr 1; rw [lexRank_apply, lexRank_apply]
      have hsplit : ∑ i : Fin m, (pos i).val * N ^ i.rev.val =
          ∑ i : Fin ((m - mg) + mg), (pos ⟨i.val, by omega⟩).val *
            N ^ ((⟨i.val, by omega⟩ : Fin m).rev.val) :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => by simp)
      rw [hsplit, Fin.sum_univ_add]
      have hfst : ∑ i : Fin (m - mg), (pos ⟨(Fin.castAdd mg i).val, by omega⟩).val *
          N ^ (⟨(Fin.castAdd mg i).val, by omega⟩ : Fin m).rev.val = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hz i]
      rw [hfst, zero_add]
      refine (Finset.sum_congr rfl fun i _ => ?_).symm
      congr 2; simp only [Fin.val_rev, Fin.val_natAdd]; omega
    · rw [ite_eq_right hz]
      have hge : N ^ mg ≤ lexRank pos := by
        push Not at hz; obtain ⟨i, hi⟩ := hz
        have hterm : (pos ⟨i.val, by omega⟩).val * N ^ (⟨i.val, by omega⟩ : Fin m).rev.val ≤
          lexRank pos := by
          rw [lexRank_apply]
          exact Finset.single_le_sum (f := fun j : Fin m => (pos j).val * N ^ j.rev.val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i.val, by omega⟩ : Fin m))
        have hexp : mg ≤ (⟨i.val, by omega⟩ : Fin m).rev.val := by simp; omega
        have hpow : N ^ mg ≤ N ^ (⟨i.val, by omega⟩ : Fin m).rev.val :=
          Nat.pow_le_pow_right (by omega) hexp
        have h1 : 1 ≤ (pos ⟨i.val, by omega⟩).val := Nat.pos_of_ne_zero hi
        exact hpow.trans ((Nat.le_mul_of_pos_left _ h1).trans hterm)
      exact (Nat.testBit_lt_two_pow (hgN.1.trans_le (Nat.pow_le_pow_right (by omega) hge))).symm
  have hekW : ∀ (u : Fin N) (pos : Fin m → Fin N),
      ekW.eval N (fun j b => (x j).testBit b.val) (Fin.cons u pos) =
        (k (consArg (alpha u.val) (fun j => x j.succ))).testBit (lexRank pos) := by
    intro u pos
    have hcons_app : Fin.cons u pos ∘ Fin.cast (Nat.add_comm 1 m) =
        Fin.append (fun _ : Fin 1 => u) pos := by
      funext i; refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · fin_cases l
        simp only [Function.comp_apply, Fin.append_left]
        have : Fin.cast (Nat.add_comm 1 m) (Fin.castAdd m ⟨0, by omega⟩) = 0 := by ext; simp
        rw [this, Fin.cons_zero]
      · simp only [Function.comp_apply, Fin.append_right]
        have : Fin.cast (Nat.add_comm 1 m) (Fin.natAdd 1 l) = l.succ := by ext; simp
        rw [this, Fin.cons_succ]
    simp only [ekW, UniformGateExpr.eval_relabel]
    rw [hcons_app, eval_liftTC0, UniformGateExpr.eval_subst0]
    have hax : ∀ j : Fin (p + 1), consArg (alpha u.val) (fun i => x i.succ) j < 2 ^ N := fun j =>
      Fin.cases (by
        have hlt : alpha u.val < 2 ^ u.val := by
          rw [alpha_eq_pow_sub]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one
        exact hlt.trans_le (Nat.pow_le_pow_right (by omega) u.isLt.le))
        (fun i => hxy i) j
    have hkN := hek N (consArg (alpha u.val) (fun j => x j.succ)) hax
    have harg : Fin.cons
        (fun b : Fin N => (alphaExpr .tc0 p).eval N (fun j b => (x j.succ).testBit b.val)
          (Fin.snoc (fun _ : Fin 1 => u) b))
        (fun j b => (x j.succ).testBit b.val) =
        fun j b => (consArg (alpha u.val) (fun i => x i.succ) j).testBit b.val := by
      funext j b; refine Fin.cases (eval_alphaExpr _ p N _ u b) (fun _ => rfl) j
    rw [harg, ek.eval_widen (le_max_right mg mk)]
    by_cases hz : ∀ i : Fin (m - mk), (pos ⟨i.val, by omega⟩).val = 0
    · rw [ite_eq_left hz, ← hkN.2]
      congr 1; rw [lexRank_apply, lexRank_apply]
      have hsplit : ∑ i : Fin m, (pos i).val * N ^ i.rev.val =
          ∑ i : Fin ((m - mk) + mk), (pos ⟨i.val, by omega⟩).val *
            N ^ ((⟨i.val, by omega⟩ : Fin m).rev.val) :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ (fun i => by simp)
      rw [hsplit, Fin.sum_univ_add]
      have hfst : ∑ i : Fin (m - mk), (pos ⟨(Fin.castAdd mk i).val, by omega⟩).val *
          N ^ (⟨(Fin.castAdd mk i).val, by omega⟩ : Fin m).rev.val = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hz i]
      rw [hfst, zero_add]
      refine (Finset.sum_congr rfl fun i _ => ?_).symm
      congr 2; simp only [Fin.val_rev, Fin.val_natAdd]; omega
    · rw [ite_eq_right hz]
      have hge : N ^ mk ≤ lexRank pos := by
        push Not at hz; obtain ⟨i, hi⟩ := hz
        have hterm : (pos ⟨i.val, by omega⟩).val * N ^ (⟨i.val, by omega⟩ : Fin m).rev.val ≤
          lexRank pos := by
          rw [lexRank_apply]
          exact Finset.single_le_sum (f := fun j : Fin m => (pos j).val * N ^ j.rev.val)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i.val, by omega⟩ : Fin m))
        have hexp : mk ≤ (⟨i.val, by omega⟩ : Fin m).rev.val := by simp; omega
        have hpow : N ^ mk ≤ N ^ (⟨i.val, by omega⟩ : Fin m).rev.val :=
          Nat.pow_le_pow_right (by omega) hexp
        have h1 : 1 ≤ (pos ⟨i.val, by omega⟩).val := Nat.pos_of_ne_zero hi
        exact hpow.trans ((Nat.le_mul_of_pos_left _ h1).trans hterm)
      exact (Nat.testBit_lt_two_pow (hkN.1.trans_le (Nat.pow_le_pow_right (by omega) hge))).symm
  -- Count `blockWires` weight for any `q : Fin m → Fin N` = `B (lexRank q)`!
  have hBlockCard : ∀ q : Fin m → Fin N,
      (Finset.univ.filter fun z : Fin 5 → Fin N =>
        blockWires.eval N (fun j b => (x j).testBit b.val) (Fin.append q z) = true).card =
      B (lexRank q) := by
    intro q
    let S0 := Finset.univ.filter fun z : Fin 5 → Fin N =>
      (z 0).val = 0 ∧ (z 1).val < len (x 0) ∧ (z 2).val < W ∧
      lexRank (fun i : Fin 2 => z ⟨3 + i.val, by omega⟩) < 2 ^ (z 2).val ∧
      (k (consArg (alpha (z 1).val) (fun i => x i.succ))).testBit (lexRank q * W + (z 2).val) = true
    let S1 := Finset.univ.filter fun z : Fin 5 → Fin N =>
      (z 0).val = 1 ∧ (z 1).val = 0 ∧ (z 2).val < W ∧
      lexRank (fun i : Fin 2 => z ⟨3 + i.val, by omega⟩) < 2 ^ (z 2).val ∧
      (g (fun i => x i.succ)).testBit (lexRank q * W + (z 2).val) = true
    have hfilt : (Finset.univ.filter fun z : Fin 5 → Fin N =>
        blockWires.eval N (fun j b => (x j).testBit b.val) (Fin.append q z) = true) = S0 ∪ S1 := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S1,
        blockWires, jPowGuard, uLtLenX, kBit, gBit, UniformGateExpr.eval_or2,
        UniformGateExpr.eval_and2, UniformGateExpr.eval_or, UniformGateExpr.eval_orMany,
        UniformGateExpr.eval_foConst, UniformGateExpr.eval_relabel, UniformGateExpr.eval_input,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff]
      have hzIdx : ∀ (i : Fin 5), Fin.append q z ⟨m + i.val, by omega⟩ = z i := fun i => by
        have : (⟨m + i.val, by omega⟩ : Fin (m + 5)) = Fin.natAdd m i := by ext; simp
        rw [this, Fin.append_right]
      have hjp : foRealize N φjpow (Fin.append q z ∘ fun i : Fin 3 => ⟨m + 2 + i.val, by omega⟩) ↔
          (z 2).val < W ∧ lexRank (fun i : Fin 2 => z ⟨3 + i.val, by omega⟩) < 2 ^ (z 2).val := by
        rw [hφjpow]; dsimp only
        have h0 : (Fin.append q z ∘ fun i : Fin 3 => ⟨m + 2 + i.val, by omega⟩) 0 = z 2 := hzIdx 2
        have h1 : (fun i : Fin 2 => (Fin.append q z ∘ fun i : Fin 3 => ⟨m + 2 + i.val, by omega⟩)
            ⟨1 + i.val, by omega⟩) = fun i : Fin 2 => z ⟨3 + i.val, by omega⟩ := by
          funext i; simp only [Function.comp_apply]
          convert hzIdx ⟨3 + i.val, by omega⟩ using 2; ext; simp; omega
        rw [h0, h1]
      have hc0' : foRealize N φc0 (Fin.append q z) ↔ (z 0).val = 0 := by
        rw [hφc0]; dsimp only; rw [show Fin.append q z ⟨m, by omega⟩ = z 0 from hzIdx 0]
      have hc1' : foRealize N φc1 (Fin.append q z) ↔ (z 0).val = 1 := by
        rw [hφc1]; dsimp only; rw [show Fin.append q z ⟨m, by omega⟩ = z 0 from hzIdx 0]
      have hu0' : foRealize N φu0 (Fin.append q z) ↔ (z 1).val = 0 := by
        rw [hφu0]; dsimp only; rw [show Fin.append q z ⟨m + 1, by omega⟩ = z 1 from hzIdx 1]
      have hult : (∃ b : Fin N,
          foRealize N φleX (Fin.snoc (α := fun _ => Fin N) (Fin.append q z) b) ∧
            (x 0).testBit ((Fin.snoc (α := fun _ => Fin N) (Fin.append q z) b ∘
              fun _ : Fin 1 => Fin.last (m + 5)) 0).val = true) ↔
          (z 1).val < len (x 0) := by
        simp only [Function.comp_apply, hφleX, Fin.snoc_last]
        have h1 : ∀ b : Fin N, Fin.snoc (α := fun _ => Fin N) (Fin.append q z) b ⟨m + 1, by omega⟩ =
            z 1 := fun b => by
          have : (⟨m + 1, by omega⟩ : Fin (m + 6)) =
            (⟨m + 1, by omega⟩ : Fin (m + 5)).castSucc := by ext; simp
          rw [this, Fin.snoc_castSucc]; exact hzIdx 1
        have h2 : ∀ b : Fin N, Fin.snoc (α := fun _ => Fin N) (Fin.append q z) b ⟨m + 5, by omega⟩ =
            b := fun b => by
          have : (⟨m + 5, by omega⟩ : Fin (m + 6)) = Fin.last (m + 5) := by ext; simp
          rw [this, Fin.snoc_last]
        simp_rw [h1, h2]
        constructor
        · rintro ⟨b, hle, htb⟩
          have hb : b.val < len (x 0) := by
            by_contra hge
            have hlt : x 0 < 2 ^ b.val :=
              (lt_two_pow_len (x 0)).trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hge))
            rw [Nat.testBit_lt_two_pow hlt] at htb; cases htb
          exact lt_of_le_of_lt hle hb
        · intro hlt
          have hne : x 0 ≠ 0 := by intro h0; rw [h0, len_zero] at hlt; omega
          have hmsb : len (x 0) - 1 < N := by
            have := len_le_iff_lt_two_pow.mpr hx0; have := len_pos_of_ne_zero hne; omega
          exact ⟨⟨len (x 0) - 1, hmsb⟩, by change (z 1).val ≤ len (x 0) - 1; omega,
            testBit_len_sub_one hne⟩
      have hbitPos : ∀ pos : Fin m → Fin N,
          foRealize N φbitIdx (Fin.append (Fin.append q z) pos ∘ fun i : Fin (m + 1 + m) =>
            if hi : i.val < m then ⟨i.val, by omega⟩
            else if hi2 : i.val = m then ⟨m + 2, by omega⟩
            else ⟨m + 5 + (i.val - (m + 1)), by omega⟩) ↔
          lexRank pos = lexRank q * W + (z 2).val := fun pos => by
        rw [hφbitIdx]; dsimp only
        have hq' : (fun i : Fin m => (Fin.append (Fin.append q z) pos ∘ fun i : Fin (m + 1 + m) =>
            if hi : i.val < m then ⟨i.val, by omega⟩
            else if hi2 : i.val = m then ⟨m + 2, by omega⟩
            else ⟨m + 5 + (i.val - (m + 1)), by omega⟩) ⟨i.val, by omega⟩) = q := by
          funext i; simp only [Function.comp_apply, dite_eq_left i.isLt]
          have : (⟨i.val, by omega⟩ : Fin (m + 5 + m)) = Fin.castAdd m (Fin.castAdd 5 i) := by
            ext; simp
          rw [this, Fin.append_left, Fin.append_left]
        have hj' : (Fin.append (Fin.append q z) pos ∘ fun i : Fin (m + 1 + m) =>
            if hi : i.val < m then ⟨i.val, by omega⟩
            else if hi2 : i.val = m then ⟨m + 2, by omega⟩
            else ⟨m + 5 + (i.val - (m + 1)), by omega⟩) ⟨m, by omega⟩ = z 2 := by
          simp only [Function.comp_apply, lt_irrefl, ↓reduceDIte]
          have : (⟨m + 2, by omega⟩ : Fin (m + 5 + m)) = Fin.castAdd m (Fin.natAdd m 2) := by
            ext; simp
          rw [this, Fin.append_left, Fin.append_right]
        have hp' : (fun i : Fin m => (Fin.append (Fin.append q z) pos ∘ fun i : Fin (m + 1 + m) =>
            if hi : i.val < m then ⟨i.val, by omega⟩
            else if hi2 : i.val = m then ⟨m + 2, by omega⟩
            else ⟨m + 5 + (i.val - (m + 1)), by omega⟩) ⟨m + 1 + i.val, by omega⟩) = pos := by
          funext i; simp only [Function.comp_apply, show ¬(m + 1 + i.val < m) by omega,
            show m + 1 + i.val ≠ m by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          have : (⟨m + 5 + i.val, by omega⟩ : Fin (m + 5 + m)) = Fin.natAdd (m + 5) i := by
            ext; simp
          rw [this, Fin.append_right]
        rw [hq', hj', hp']
      have hkB : (∃ pos : Fin m → Fin N,
          foRealize N φbitIdx (Fin.append (Fin.append q z) pos ∘ fun i : Fin (m + 1 + m) =>
            if hi : i.val < m then ⟨i.val, by omega⟩
            else if hi2 : i.val = m then ⟨m + 2, by omega⟩
            else ⟨m + 5 + (i.val - (m + 1)), by omega⟩) ∧
          ekW.eval N (fun j b => (x j).testBit b.val)
            (Fin.append (Fin.append q z) pos ∘
              Fin.cases (⟨m + 1, by omega⟩ : Fin (m + 5 + m))
                (fun i : Fin m => ⟨m + 5 + i.val, by omega⟩)) = true) ↔
          (k (consArg (alpha (z 1).val) (fun i => x i.succ))).testBit (lexRank q * W + (z 2).val) =
            true := by
        have hcomp : ∀ pos : Fin m → Fin N,
            Fin.append (Fin.append q z) pos ∘
              Fin.cases (⟨m + 1, by omega⟩ : Fin (m + 5 + m))
                (fun i : Fin m => ⟨m + 5 + i.val, by omega⟩) = Fin.cons (z 1) pos := fun pos => by
          funext i; refine Fin.cases ?_ (fun l => ?_) i
          · simp only [Function.comp_apply, Fin.cases_zero, Fin.cons_zero]
            have : (⟨m + 1, by omega⟩ : Fin (m + 5 + m)) = Fin.castAdd m (Fin.natAdd m 1) := by
              ext; simp
            rw [this, Fin.append_left, Fin.append_right]
          · simp only [Function.comp_apply, Fin.cases_succ, Fin.cons_succ]
            have : (⟨m + 5 + l.val, by omega⟩ : Fin (m + 5 + m)) = Fin.natAdd (m + 5) l := by
              ext; simp
            rw [this, Fin.append_right]
        simp_rw [hbitPos, hcomp, hekW]
        constructor
        · rintro ⟨pos, hpos, htb⟩; rwa [← hpos]
        · intro htb
          have hlt : lexRank q * W + (z 2).val < N ^ m := by
            by_contra hge
            have h1 := (hk_lt (z 1)).trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hge))
            rw [Nat.testBit_lt_two_pow h1] at htb; cases htb
          exact ⟨lexEquiv.symm ⟨lexRank q * W +
            (z 2).val, hlt⟩, by simp [lexRank], by simpa [lexRank] using htb⟩
      have hgB : (∃ pos : Fin m → Fin N,
          foRealize N φbitIdx (Fin.append (Fin.append q z) pos ∘ fun i : Fin (m + 1 + m) =>
            if hi : i.val < m then ⟨i.val, by omega⟩
            else if hi2 : i.val = m then ⟨m + 2, by omega⟩
            else ⟨m + 5 + (i.val - (m + 1)), by omega⟩) ∧
          egW.eval N (fun j b => (x j).testBit b.val)
            (Fin.append (Fin.append q z) pos ∘ fun i : Fin m => ⟨m + 5 + i.val, by omega⟩) = true) ↔
          (g (fun i => x i.succ)).testBit (lexRank q * W + (z 2).val) = true := by
        have hcomp : ∀ pos : Fin m → Fin N,
            (Fin.append (Fin.append q z) pos ∘ fun i : Fin m => ⟨m + 5 + i.val, by omega⟩) = pos :=
              fun pos => by
          funext i; simp only [Function.comp_apply]
          have : (⟨m + 5 + i.val, by omega⟩ : Fin (m + 5 + m)) = Fin.natAdd (m + 5) i := by
            ext; simp
          rw [this, Fin.append_right]
        simp_rw [hbitPos, hcomp, hegW]
        constructor
        · rintro ⟨pos, hpos, htb⟩; rwa [← hpos]
        · intro htb
          have hlt : lexRank q * W + (z 2).val < N ^ m := by
            by_contra hge
            have h1 := hg_lt.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hge))
            rw [Nat.testBit_lt_two_pow h1] at htb; cases htb
          exact ⟨lexEquiv.symm ⟨lexRank q * W +
            (z 2).val, hlt⟩, by simp [lexRank], by simpa [lexRank] using htb⟩
      rw [hjp, hc0', hc1', hu0', hult, hkB, hgB]
      constructor
      · rintro ⟨⟨hjW, hpow⟩, ⟨hc0, hu, hk⟩ | ⟨⟨hc1, hu0⟩, hg⟩⟩
        · exact Or.inl ⟨hc0, hu, hjW, hpow, hk⟩
        · exact Or.inr ⟨hc1, hu0, hjW, hpow, hg⟩
      · rintro (⟨hc0, hu, hjW, hpow, hk⟩ | ⟨hc1, hu0, hjW, hpow, hg⟩)
        · exact ⟨⟨hjW, hpow⟩, Or.inl ⟨hc0, hu, hk⟩⟩
        · exact ⟨⟨hjW, hpow⟩, Or.inr ⟨⟨hc1, hu0⟩, hg⟩⟩
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro z h0 h1
      simp only [S0, S1, Finset.mem_filter] at h0 h1; omega
    have hS0 : S0.card = ∑ u ∈ Finset.range (len (x 0)),
        ∑ j ∈ Finset.range W,
          ((k (consArg (alpha u) (fun i => x i.succ))).testBit (lexRank q * W +
            j)).toNat * 2 ^ j := by
      -- Biject `S0` with `Σ u ∈ range (len (x 0)), Σ j ∈ range W, { t < 2^j | bit = true }`!
      have hcard_sigma :
          (∑ u ∈ Finset.range (len (x 0)), ∑ j ∈ Finset.range W,
            ((k (consArg (alpha u) (fun i => x i.succ))).testBit (lexRank q * W +
              j)).toNat * 2 ^ j) =
          ((Finset.range (len (x 0))).sigma fun u =>
            (Finset.range W).sigma fun j =>
              if (k (consArg (alpha u) (fun i => x i.succ))).testBit (lexRank q * W + j) then
                Finset.range (2 ^ j)
              else ∅).card := by
        simp only [Finset.card_sigma]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_
        cases (k (consArg (alpha u) (fun i => x i.succ))).testBit (lexRank q * W + j) <;> simp
      rw [hcard_sigma]
      refine Finset.card_bij
        (fun z _ => ⟨(z 1).val, ⟨(z 2).val, lexRank (fun i : Fin 2 => z ⟨3 + i.val, by omega⟩)⟩⟩)
        ?_ ?_ ?_
      · intro z hz
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_sigma, Finset.mem_range, hz.2.1, hz.2.2.1, hz.2.2.2.2, ↓reduceIte,
          hz.2.2.2.1, and_self]
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨hu, hj, ht⟩ := heq
        have ht' : (fun i : Fin 2 => z₁ ⟨3 + i.val, by omega⟩) =
            (fun i : Fin 2 => z₂ ⟨3 + i.val, by omega⟩) := lexEquiv.injective (Fin.ext ht)
        funext i; fin_cases i
        · exact Fin.ext (hz₁.1.trans hz₂.1.symm)
        · exact Fin.ext hu
        · exact Fin.ext hj
        · exact congrFun ht' 0
        · exact congrFun ht' 1
      · rintro ⟨u, ⟨j, t⟩⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_range] at hmem
        rcases hmem with ⟨hu, hj, ht⟩
        split_ifs at ht with htb
        · rw [Finset.mem_range] at ht
          have huN : u < N := lt_of_lt_of_le hu hlen
          have hjN : j < N := lt_of_lt_of_le hj hWleN
          have htN2 : t < N ^ 2 := lt_trans ht (hjPow j hj)
          let tv : Fin 2 → Fin N := lexEquiv.symm ⟨t, htN2⟩
          let vec : Fin 5 → Fin N := fun k => match k.val with
            | 0 => ⟨0, by omega⟩ | 1 => ⟨u, huN⟩ | 2 => ⟨j, hjN⟩ | 3 => tv 0 | _ => tv 1
          have htv : (fun i : Fin 2 => vec ⟨3 + i.val, by omega⟩) = tv := by
            funext i; fin_cases i <;> rfl
          have hlr : lexRank tv = t := by simp [tv, lexRank]
          refine ⟨vec, ?_, ?_⟩
          · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, htv, hlr]
            exact ⟨rfl, hu, hj, ht, htb⟩
          · simp only [htv, hlr]; rfl
        · simp at ht
    have hS1 : S1.card = ∑ j ∈ Finset.range W,
        ((g (fun i => x i.succ)).testBit (lexRank q * W + j)).toNat * 2 ^ j := by
      have hcard_sigma :
          (∑ j ∈ Finset.range W,
            ((g (fun i => x i.succ)).testBit (lexRank q * W + j)).toNat * 2 ^ j) =
          ((Finset.range W).sigma fun j =>
            if (g (fun i => x i.succ)).testBit (lexRank q * W + j) then
              Finset.range (2 ^ j)
            else ∅).card := by
        simp only [Finset.card_sigma]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases (g (fun i => x i.succ)).testBit (lexRank q * W + j) <;> simp
      rw [hcard_sigma]
      refine Finset.card_bij
        (fun z _ => ⟨(z 2).val, lexRank (fun i : Fin 2 => z ⟨3 + i.val, by omega⟩)⟩)
        ?_ ?_ ?_
      · intro z hz
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_sigma, Finset.mem_range, hz.2.2.1, hz.2.2.2.2, ↓reduceIte,
          hz.2.2.2.1, and_self]
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨hj, ht⟩ := heq
        have ht' : (fun i : Fin 2 => z₁ ⟨3 + i.val, by omega⟩) =
            (fun i : Fin 2 => z₂ ⟨3 + i.val, by omega⟩) := lexEquiv.injective (Fin.ext ht)
        funext i; fin_cases i
        · exact Fin.ext (hz₁.1.trans hz₂.1.symm)
        · exact Fin.ext (hz₁.2.1.trans hz₂.2.1.symm)
        · exact Fin.ext hj
        · exact congrFun ht' 0
        · exact congrFun ht' 1
      · rintro ⟨j, t⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_range] at hmem
        rcases hmem with ⟨hj, ht⟩
        split_ifs at ht with htb
        · rw [Finset.mem_range] at ht
          have hjN : j < N := lt_of_lt_of_le hj hWleN
          have htN2 : t < N ^ 2 := lt_trans ht (hjPow j hj)
          let tv : Fin 2 → Fin N := lexEquiv.symm ⟨t, htN2⟩
          let vec : Fin 5 → Fin N := fun k => match k.val with
            | 0 => ⟨1, by omega⟩ | 1 => ⟨0, by omega⟩ | 2 => ⟨j, hjN⟩ | 3 => tv 0 | _ => tv 1
          have htv : (fun i : Fin 2 => vec ⟨3 + i.val, by omega⟩) = tv := by
            funext i; fin_cases i <;> rfl
          have hlr : lexRank tv = t := by simp [tv, lexRank]
          refine ⟨vec, ?_, ?_⟩
          · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, htv, hlr]
            exact ⟨rfl, rfl, hj, ht, htb⟩
          · simp only [htv, hlr]; rfl
        · simp at ht
    rw [hfilt, Finset.card_union_of_disjoint hdisj, hS0, hS1, add_comm]
  -- Evaluate `eEven` and `eOdd` on any `w' : Fin M_out → Fin N`!
  have hcomp_eo : ∀ (w' : Fin M_out → Fin N) (q : Fin m → Fin N) (τ : Fin 6 → Fin N),
      Fin.append (Fin.append w' q) τ ∘ Fin.natAdd M_out = Fin.append q τ := fun w' q τ => by
    funext i; refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp only [Function.comp_apply, Fin.append_left]
      have : Fin.natAdd M_out (Fin.castAdd 6 l) = Fin.castAdd 6 (Fin.natAdd M_out l) := by ext; simp
      rw [this, Fin.append_left, Fin.append_right]
    · simp only [Function.comp_apply, Fin.append_right]
      have : Fin.natAdd M_out (Fin.natAdd m l) = Fin.natAdd (M_out + m) l := by ext; simp; omega
      rw [this, Fin.append_right]
  have hw0_eo : ∀ (w' : Fin M_out → Fin N) (q : Fin m → Fin N) (τ : Fin 6 → Fin N),
      (fun i : Fin M_out => Fin.append (Fin.append w' q) τ ⟨i.val, by omega⟩) = w' :=
    fun w' q τ => by
      funext i
      have : (⟨i.val, by omega⟩ : Fin (M_out + m + 6)) = Fin.castAdd 6 (Fin.castAdd m i) := by
        ext; simp
      rw [this, Fin.append_left, Fin.append_left]
  have hq0_eo : ∀ (w' : Fin M_out → Fin N) (q : Fin m → Fin N) (τ : Fin 6 → Fin N),
      (fun i : Fin m => Fin.append (Fin.append w' q) τ ⟨M_out + i.val, by omega⟩) = q :=
    fun w' q τ => by
      funext i
      have : (⟨M_out + i.val, by omega⟩ : Fin (M_out + m + 6)) =
        Fin.castAdd 6 (Fin.natAdd M_out i) := by ext; simp
      rw [this, Fin.append_left, Fin.append_right]
  have hτ0_eo : ∀ (w' : Fin M_out → Fin N) (q : Fin m → Fin N) (τ : Fin 6 → Fin N),
      (fun i : Fin 6 => Fin.append (Fin.append w' q) τ ⟨M_out + m + i.val, by omega⟩) = τ :=
    fun w' q τ => by
      funext i
      have : (⟨M_out + m + i.val, by omega⟩ : Fin (M_out + m + 6)) =
        Fin.natAdd (M_out + m) i := by ext; simp
      rw [this, Fin.append_right]
  have heEven_ev : ∀ w' : Fin M_out → Fin N,
      eEven.eval N (fun j b => (x j).testBit b.val) w' = E_N.testBit (lexRank w') := by
    intro w'
    simp only [eEven, UniformGateExpr.eval_orMany, UniformGateExpr.eval_and2,
      UniformGateExpr.eval_relabel, UniformGateExpr.eval_foConst]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hE_bit]
    constructor
    · rintro ⟨q, hq⟩
      rw [decide_eq_true_iff] at hq
      obtain ⟨τ, hτ⟩ := hq
      simp only [Bool.and_eq_true, decide_eq_true_iff] at hτ
      rw [hcomp_eo, blockWires.eval_weightEqExpr, decide_eq_true_iff, hBlockCard] at hτ
      have hfo := (hφEven N (Fin.append (Fin.append w' q) τ)).mp hτ.2
      dsimp only at hfo
      rw [hw0_eo, hq0_eo, hτ0_eo, ← hτ.1] at hfo
      exact ⟨lexRank q, lexRank_lt q, hfo⟩
    · rintro ⟨qv, hqlt, hqpar, d, hdlt, hr, htb⟩
      let q : Fin m → Fin N := lexEquiv.symm ⟨qv, hqlt⟩
      have hq : lexRank q = qv := by simp [q, lexRank]
      have hBlt6 : B qv < N ^ 6 := lt_of_lt_of_le (hB_lt qv) h2Wle
      let τ : Fin 6 → Fin N := lexEquiv.symm ⟨B qv, hBlt6⟩
      have hτ : lexRank τ = B qv := by simp [τ, lexRank]
      refine ⟨q, ?_⟩
      rw [decide_eq_true_iff]
      refine ⟨τ, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_iff]
      refine ⟨?_, ?_⟩
      · rw [hcomp_eo, blockWires.eval_weightEqExpr, decide_eq_true_iff, hBlockCard, hq, hτ]
      · rw [hφEven]; dsimp only; rw [hw0_eo, hq0_eo, hτ0_eo, hq, hτ]
        exact ⟨hqpar, d, hdlt, hr, htb⟩
  have heOdd_ev : ∀ w' : Fin M_out → Fin N,
      eOdd.eval N (fun j b => (x j).testBit b.val) w' = O_N.testBit (lexRank w') := by
    intro w'
    simp only [eOdd, UniformGateExpr.eval_orMany, UniformGateExpr.eval_and2,
      UniformGateExpr.eval_relabel, UniformGateExpr.eval_foConst]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hO_bit]
    constructor
    · rintro ⟨q, hq⟩
      rw [decide_eq_true_iff] at hq
      obtain ⟨τ, hτ⟩ := hq
      simp only [Bool.and_eq_true, decide_eq_true_iff] at hτ
      rw [hcomp_eo, blockWires.eval_weightEqExpr, decide_eq_true_iff, hBlockCard] at hτ
      have hfo := (hφOdd N (Fin.append (Fin.append w' q) τ)).mp hτ.2
      dsimp only at hfo
      rw [hw0_eo, hq0_eo, hτ0_eo, ← hτ.1] at hfo
      exact ⟨lexRank q, lexRank_lt q, hfo⟩
    · rintro ⟨qv, hqlt, hqpar, d, hdlt, hr, htb⟩
      let q : Fin m → Fin N := lexEquiv.symm ⟨qv, hqlt⟩
      have hq : lexRank q = qv := by simp [q, lexRank]
      have hBlt6 : B qv < N ^ 6 := lt_of_lt_of_le (hB_lt qv) h2Wle
      let τ : Fin 6 → Fin N := lexEquiv.symm ⟨B qv, hBlt6⟩
      have hτ : lexRank τ = B qv := by simp [τ, lexRank]
      refine ⟨q, ?_⟩
      rw [decide_eq_true_iff]
      refine ⟨τ, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_iff]
      refine ⟨?_, ?_⟩
      · rw [hcomp_eo, blockWires.eval_weightEqExpr, decide_eq_true_iff, hBlockCard, hq, hτ]
      · rw [hφOdd]; dsimp only; rw [hw0_eo, hq0_eo, hτ0_eo, hq, hτ]
        exact ⟨hqpar, d, hdlt, hr, htb⟩
  -- Finally evaluate the carry-lookahead addition `e = eEven ^^ eOdd ^^ carryEO`!
  have hcarry : carryEO.eval N (fun j b => (x j).testBit b.val) w =
      decide (2 ^ lexRank w ≤ E_N % 2 ^ lexRank w + O_N % 2 ^ lexRank w) := by
    simp only [carryEO, UniformGateExpr.eval_orMany, UniformGateExpr.eval_and2,
      UniformGateExpr.eval_andMany, UniformGateExpr.eval_imp2, UniformGateExpr.eval_or2,
      UniformGateExpr.eval_foConst, UniformGateExpr.eval_relabel]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, carry_iff_mod]
    simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, ← imp_iff_not_or, hφLtO, hφMidO]
    have happR : ∀ a : Fin M_out → Fin N, Fin.append w a ∘ Fin.natAdd M_out = a := fun a => by
      funext i; exact Fin.append_right w a i
    have happR2 : ∀ (a b : Fin M_out → Fin N),
        Fin.append (Fin.append w a) b ∘ Fin.natAdd (M_out + M_out) = b := fun a b => by
      funext i; exact Fin.append_right _ b i
    have hltW : lexRank w < N ^ M_out := lexRank_lt w
    constructor
    · rintro ⟨jv, hlt, ⟨h1, h2⟩, hall⟩
      rw [happR, heEven_ev] at h1
      rw [happR, heOdd_ev] at h2
      have hjlt : lexRank jv < lexRank w := by
        simp only [Fin.append_left, Fin.append_right] at hlt; exact hlt
      refine ⟨lexRank jv, hjlt, h1, h2, fun k hk1 hk2 => ?_⟩
      let kv : Fin M_out → Fin N := lexEquiv.symm ⟨k, lt_trans hk2 hltW⟩
      have hk := hall kv
      rw [happR2, heEven_ev, heOdd_ev] at hk
      have hkr : lexRank kv = k := by simp [kv, lexRank]
      rw [hkr] at hk
      apply hk
      simp only [Fin.append_left, Fin.append_right, hkr]
      exact ⟨hk1, hk2⟩
    · rintro ⟨j, hjlt, h1, h2, hall⟩
      let jv : Fin M_out → Fin N := lexEquiv.symm ⟨j, lt_trans hjlt hltW⟩
      have hjr : lexRank jv = j := by simp [jv, lexRank]
      refine ⟨jv, ?_, ⟨?_, ?_⟩, fun kv hkv => ?_⟩
      · simp only [Fin.append_left, Fin.append_right, hjr]; exact hjlt
      · rw [happR, heEven_ev, hjr]; exact h1
      · rw [happR, heOdd_ev, hjr]; exact h2
      · rw [happR2, heEven_ev, heOdd_ev]
        simp only [Fin.append_left, Fin.append_right, hjr] at hkv
        exact hall (lexRank kv) hkv.1 hkv.2
  simp only [e, UniformGateExpr.eval_xor2, heEven_ev, heOdd_ev, hcarry, ← hEO_sum]
  exact testBit_add_eq E_N O_N (lexRank w)

/-- `[ℬ₀; ∘, ℓ-ODE₁, generalized ℓ-0ODE] ⊆ FTC⁰` (Remark `remark:ODEzgen`). -/
theorem inFTC0_of_inAlg0ODEGen {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InAlg0ODEGen f) : InFTC0 f := by
  induction hf with
  | basic hb => exact InUniformClass.of_inFAC0 (inFAC0_of_isBasicB0 hb)
  | oracle ho => exact False.elim ho
  | comp _ _ ihg ihh => exact InUniformClass.comp ihg ihh
  | ode1 _ _ hode ihg ihk => exact InUniformClass.ode1 ihg ihk hode
  | extra0ODEGen hS _ _ hode ihg ihk =>
    cases hS
    exact InFTC0.zeroODEGen ihg ihk hode
  | extraNODE hS => cases hS
  | extraNODEStar hS => cases hS
  | extraNODENonStrict hS => cases hS
  | extra0ODE hS => cases hS

end Papers.arxiv_2605_23805
