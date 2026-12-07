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
public import Papers.arxiv_2605_23805.UniformCircuits
import CslibFrontier.Logics.FirstOrder.Ordered.Addition
import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.Division
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple
import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold Circuit Closures (`FAC⁰[n] ⊆ FTC⁰`, `ℓ-0ODE`, Generalized `ℓ-0ODE`)

This module builds exact-weight threshold gadgets over `UniformGateExpr .tc0` using `MAJ` gates,
proves the uniform inclusions `FAC⁰[n] ⊆ FACC⁰ ⊆ FTC⁰`, proves that `FTC⁰` is closed under
`ℓ-0ODE` (Proposition `prop:0ODE`, `ArXiv_ICALP.tex:1850-1860`), and proves that `FTC⁰` is closed
under generalized `ℓ-0ODE` with arbitrary `ℕ`-valued `g, k` (Remark `remark:ODEzgen`,
`ArXiv_ICALP.tex:1951-1968`) via two-level block-sum iterated addition.

## Main definitions

* `UniformGateExpr.weightGeExpr`, `UniformGateExpr.weightEqExpr`: `MAJ`-gate threshold and exact
  Hamming-weight testers for `N ^ K`-wire uniform `TC⁰` expressions.
* `UniformGateExpr.toTC0`: translation of `UniformGateExpr (.ac0Mod n)` to `UniformGateExpr .tc0`.

## Main results

* `InFTC0.of_inFAC0Mod`, `InFTC0.of_inFACC0`: `FAC⁰[n] ⊆ FACC⁰ ⊆ FTC⁰`.
* `InFTC0.zeroODE`, `inFTC0_of_inAlg0ODE`: `FTC⁰` is closed under `ℓ-0ODE` (`prop:0ODE`).
* `InFTC0.zeroODEGen`, `inFTC0_of_inAlg0ODEGen`: `FTC⁰` is closed under generalized `ℓ-0ODE`
  (`remark:ODEzgen`).
-/

public section

namespace Papers.arxiv_2605_23805

open Cslib Cslib.Circuits.Boolean Cslib.Logic.FO.Ordered FirstOrder FirstOrder.Language

/-! ### Exact-weight threshold gadgets over `UniformGateExpr .tc0` -/

/-- `FO(≤, BIT)`-definability of the padding predicate on `(τ : Fin (K + 1) → Fin N,
z : Fin (K + 2) → Fin N)`: `N ^ K ≤ Z ∧ Z + T + δ < N ^ K + (N ^ (K + 2) + 1) / 2` where
`Z = lexRank z`, `T = lexRank τ`, and `δ ∈ {0, 1}`. -/
private theorem padPred_foDefinable (K δ : ℕ) (hδ : δ ≤ 1) :
    IsFODefinable (r := (K + 1) + (K + 2)) (fun N _ v =>
      let T := lexRank (fun i : Fin (K + 1) => v (Fin.castAdd (K + 2) i))
      let Z := lexRank (fun i : Fin (K + 2) => v (Fin.natAdd (K + 1) i))
      N ^ K ≤ Z ∧ T + δ ≤ N ^ K ∧ Z + (T + δ) < N ^ K + (N ^ (K + 2) + 1) / 2) := by
  -- Work inside `Fin (N ^ (K + 2))` via `FullTupleInterpretation (K + 2)`.
  -- Three elements of `Fin (N ^ (K + 2))`: `a 0 = T`, `a 1 = Z`, `a 2 = N ^ K`.
  -- equivalence is unconditional for ALL `M ≥ 2` and `a : Fin 3 → Fin M`!
  have hBase' : IsFODefinable (r := 3) (fun M _ (a : Fin 3 → Fin M) =>
      (a 2).val + (M + 1) / 2 < M ∧
      (a 2).val ≤ (a 1).val ∧ (a 0).val + δ ≤ (a 2).val ∧
        (a 1).val + ((a 0).val + δ) < (a 2).val + (M + 1) / 2) := by
    have hCore : IsFODefinable (r := 10) (fun M _ (w : Fin 10 → Fin M) =>
        (w 3).val = M - 1 ∧
        (w 4).val = (w 3).val / 2 ∧
        (w 5).val = 1 ∧
        (w 4).val + (w 5).val = (w 6).val ∧
        (if δ = 0 then (w 0).val = (w 7).val else (w 0).val + (w 5).val = (w 7).val) ∧
        (w 2).val ≤ (w 1).val ∧
        (w 7).val ≤ (w 2).val ∧
        (w 1).val + (w 7).val = (w 8).val ∧
        (w 2).val + (w 6).val = (w 9).val ∧
        w 8 < w 9) := by
      have h1 := IsFODefinable.isMax (r := 10) 3
      have h2 := IsFODefinable.divNat (r := 10) (d := 2) (by omega) 3 4
      have h3 := IsFODefinable.natEq (r := 10) 1 5
      have h4 := IsFODefinable.add (r := 10) 4 5 6
      have h5 : IsFODefinable (r := 10) (fun _ _ w =>
          if δ = 0 then (w 0).val = (w 7).val else (w 0).val + (w 5).val = (w 7).val) := by
        by_cases h0 : δ = 0
        · simpa [h0] using (IsFODefinable.eq (r := 10) 0 7).of_iff (fun _ _ _ => Fin.ext_iff)
        · simpa [h0] using IsFODefinable.add (r := 10) 0 5 7
      have h6 := (IsFODefinable.le (r := 10) 2 1).of_iff (fun _ _ _ => Iff.rfl)
      have h7 := (IsFODefinable.le (r := 10) 7 2).of_iff (fun _ _ _ => Iff.rfl)
      have h8 := IsFODefinable.add (r := 10) 1 7 8
      have h9 := IsFODefinable.add (r := 10) 2 6 9
      have h10 := IsFODefinable.lt (r := 10) 8 9
      exact (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and (h9.and h10)))))))))
    refine hCore.exists_fin.exists_fin.exists_fin.exists_fin.exists_fin.exists_fin.exists_fin.of_iff
      fun M _ a => ?_
    have hM : 2 ≤ M := Fact.out
    have hsnoc10 : ∀ (a : Fin 3 → Fin M) (w3 w4 w5 w6 w7 w8 w9 : Fin M),
        let v : Fin 10 → Fin M := Fin.snoc (α := fun _ => Fin M)
          (Fin.snoc (α := fun _ => Fin M) (Fin.snoc (α := fun _ => Fin M)
            (Fin.snoc (α := fun _ => Fin M) (Fin.snoc (α := fun _ => Fin M)
              (Fin.snoc (α := fun _ => Fin M) (Fin.snoc (α := fun _ => Fin M) a w3) w4)
              w5) w6) w7) w8) w9
        v 0 = a 0 ∧ v 1 = a 1 ∧ v 2 = a 2 ∧ v 3 = w3 ∧ v 4 = w4 ∧
        v 5 = w5 ∧ v 6 = w6 ∧ v 7 = w7 ∧ v 8 = w8 ∧ v 9 = w9 := by
      intro a w3 w4 w5 w6 w7 w8 w9
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Fin.snoc_last (α := fun _ => Fin M) _ _⟩
      · rw [show (0 : Fin 10) =
          (((((((0 : Fin 3).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc
          from rfl]
        simp only [Fin.snoc_castSucc]
      · rw [show (1 : Fin 10) =
          (((((((1 : Fin 3).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc
          from rfl]
        simp only [Fin.snoc_castSucc]
      · rw [show (2 : Fin 10) =
          (((((((2 : Fin 3).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc
          from rfl]
        simp only [Fin.snoc_castSucc]
      · rw [show (3 : Fin 10) =
          ((((((Fin.last 3).castSucc).castSucc).castSucc).castSucc).castSucc).castSucc from rfl]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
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
    · rintro ⟨w3, w4, w5, w6, w7, w8, w9, h⟩
      obtain ⟨h0, h1, h2, h3', h4', h5', h6', h7', h8', h9'⟩ := hsnoc10 a w3 w4 w5 w6 w7 w8 w9
      rcases h with ⟨h3, h4, h5, h6, h7, hle1, hle2, h8, h9, hlt⟩
      simp only [h0, h3', h4', h5', h6', h7'] at h3 h4 h5 h6 h7
      simp only [h1, h2, h6', h7', h8', h9'] at hle1 hle2 h8 h9 hlt
      have hH : w6.val = (M + 1) / 2 := by omega
      have hT : w7.val = (a 0).val + δ := by
        rcases (by omega : δ = 0 ∨ δ = 1) with rfl | rfl <;> simp_all
      exact ⟨by have := w9.isLt; omega, hle1, by omega, by omega⟩
    · rintro ⟨hrhs_lt, hle1, hle2, hlt⟩
      have hH_lt : (M + 1) / 2 < M := by omega
      let w3 : Fin M := ⟨M - 1, by omega⟩
      let w4 : Fin M := ⟨(M - 1) / 2, by omega⟩
      let w5 : Fin M := ⟨1, by omega⟩
      let w6 : Fin M := ⟨(M + 1) / 2, hH_lt⟩
      let w7 : Fin M := ⟨(a 0).val + δ, lt_of_le_of_lt hle2 (a 2).isLt⟩
      let w8 : Fin M := ⟨(a 1).val + ((a 0).val + δ), lt_trans hlt hrhs_lt⟩
      let w9 : Fin M := ⟨(a 2).val + (M + 1) / 2, hrhs_lt⟩
      refine ⟨w3, w4, w5, w6, w7, w8, w9, ?_⟩
      obtain ⟨h0, h1, h2, h3', h4', h5', h6', h7', h8', h9'⟩ := hsnoc10 a w3 w4 w5 w6 w7 w8 w9
      rw [h0, h1, h2, h3', h4', h5', h6', h7', h8', h9']
      refine ⟨rfl, rfl, rfl, by dsimp only [w4, w5, w6]; omega, ?_, hle1, hle2, rfl, rfl, hlt⟩
      rcases (by omega : δ = 0 ∨ δ = 1) with rfl | rfl <;> simp [w5, w7]
  have hpb := hBase'.pullbackPow (k := K + 2) (by omega)
  -- Extra coordinates: `z0 = 0` (index `R`) and `z1 = 1` (index `R + 1`), where `R = (K+1) +
  -- (K+2)`.
  let R := (K + 1) + (K + 2)
  let mapIdx : Fin (3 * (K + 2)) → Fin (R + 2) := fun idx =>
    match finProdFinEquiv.symm idx with
    | (0, j) =>
      if hj : j.val = 0 then ⟨R, by omega⟩
      else ⟨j.val - 1, by omega⟩
    | (1, j) => ⟨(K + 1) + j.val, by omega⟩
    | (2, j) =>
      if hj : j.val = 1 then ⟨R + 1, by omega⟩
      else ⟨R, by omega⟩
  have h01 := (IsFODefinable.natEq (r := R + 2) 0 ⟨R, by omega⟩).and
    (IsFODefinable.natEq (r := R + 2) 1 ⟨R + 1, by omega⟩)
  refine ((h01.and (hpb.relabel mapIdx)).exists_fin.exists_fin).of_iff fun N _ v => ?_
  have hN : 2 ≤ N := Fact.out
  have hguard : N ^ K + (N ^ (K + 2) + 1) / 2 < N ^ (K + 2) := by
    have hpow : N ^ (K + 2) = N ^ 2 * N ^ K := by rw [pow_add]; ring
    have hN2 : 4 ≤ N ^ 2 := by nlinarith
    have hNK : 1 ≤ N ^ K := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 * N ^ K ≤ N ^ (K + 2) := by rw [hpow]; exact Nat.mul_le_mul_right _ hN2
    omega
  have hvals : ∀ (c0 c1 : Fin N), c0.val = 0 → c1.val = 1 →
      let w : Fin (R + 2) → Fin N := Fin.snoc (Fin.snoc v c0) c1
      lexRank (fun j : Fin (K + 2) => (w ∘ mapIdx) (finProdFinEquiv (0, j))) =
        lexRank (fun i : Fin (K + 1) => v (Fin.castAdd (K + 2) i)) ∧
      lexRank (fun j : Fin (K + 2) => (w ∘ mapIdx) (finProdFinEquiv (1, j))) =
        lexRank (fun i : Fin (K + 2) => v (Fin.natAdd (K + 1) i)) ∧
      lexRank (fun j : Fin (K + 2) => (w ∘ mapIdx) (finProdFinEquiv (2, j))) = N ^ K := by
    intro c0 c1 hc0 hc1
    dsimp only
    have hwR : (Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v c0) c1
        ⟨R, by omega⟩).val = 0 := by
      have : (⟨R, by omega⟩ : Fin (R + 2)) = (Fin.last R).castSucc := by ext; simp
      rw [this, Fin.snoc_castSucc, Fin.snoc_last]; exact hc0
    have hwR1 : (Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v c0) c1
        ⟨R + 1, by omega⟩).val = 1 := by
      have : (⟨R + 1, by omega⟩ : Fin (R + 2)) = Fin.last (R + 1) := by ext; simp
      rw [this, Fin.snoc_last]; exact hc1
    refine ⟨?_, ?_, ?_⟩
    · rw [lexRank_apply, lexRank_apply, Fin.sum_univ_succ]
      simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_zero, ↓reduceDIte]
      rw [hwR, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      have hi : (⟨i.val, by omega⟩ : Fin (R + 2)) =
          ((Fin.castAdd (K + 2) i).castSucc).castSucc := by ext; simp
      rw [hi, Fin.snoc_castSucc, Fin.snoc_castSucc]
      congr 2; simp only [Fin.val_rev, Fin.val_succ]; omega
    · congr 1; funext j
      simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply]
      have hj : (⟨K + 1 + j.val, by omega⟩ : Fin (R + 2)) =
          ((Fin.natAdd (K + 1) j).castSucc).castSucc := by ext; simp
      rw [hj, Fin.snoc_castSucc, Fin.snoc_castSucc]
    · rw [lexRank_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_succ,
        Nat.zero_ne_one, ↓reduceDIte]
      rw [hwR, zero_mul, zero_add, hwR1, one_mul]
      have hrest : ∑ i : Fin K,
          ((Fin.snoc (α := fun _ => Fin N) (Fin.snoc (α := fun _ => Fin N) v c0) c1)
            (if hj : i.val + 1 + 1 = 1 then (⟨R + 1, by omega⟩ : Fin (R + 2))
             else ⟨R, by omega⟩)).val * N ^ ((i.succ).succ : Fin (K + 2)).rev.val = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [dite_eq_right (by omega), hwR, zero_mul]
      rw [hrest, add_zero]
      congr 1
  constructor
  · rintro ⟨c0, c1, ⟨hc0, hc1⟩, hrel⟩
    have hc0' : c0.val = 0 := by
      have : (⟨R, by omega⟩ : Fin (R + 2)) = (Fin.last R).castSucc := by ext; simp
      simpa [this] using hc0
    have hc1' : c1.val = 1 := by
      have : (⟨R + 1, by omega⟩ : Fin (R + 2)) = Fin.last (R + 1) := by ext; simp
      simpa [this] using hc1
    obtain ⟨h0, h1, h2⟩ := hvals c0 c1 hc0' hc1'
    change lexRank _ + (N ^ (K + 2) + 1) / 2 < N ^ (K + 2) ∧
      lexRank _ ≤ lexRank _ ∧ lexRank _ + δ ≤ lexRank _ ∧
      lexRank _ + (lexRank _ + δ) < lexRank _ + (N ^ (K + 2) + 1) / 2 at hrel
    rw [h0, h1, h2] at hrel
    exact hrel.2
  · intro h
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨by
      have : (⟨R, by omega⟩ : Fin (R + 2)) = (Fin.last R).castSucc := by ext; simp
      simp [this], by
      have : (⟨R + 1, by omega⟩ : Fin (R + 2)) = Fin.last (R + 1) := by ext; simp
      simp [this]⟩, ?_⟩
    obtain ⟨h0, h1, h2⟩ := hvals ⟨0, by omega⟩ ⟨1, by omega⟩ rfl rfl
    change lexRank _ + (N ^ (K + 2) + 1) / 2 < N ^ (K + 2) ∧
      lexRank _ ≤ lexRank _ ∧ lexRank _ + δ ≤ lexRank _ ∧
      lexRank _ + (lexRank _ + δ) < lexRank _ + (N ^ (K + 2) + 1) / 2
    rw [h0, h1, h2]
    exact ⟨hguard, h⟩

/-- `MAJ`-gate threshold tester: evaluates to `decide (lexRank τ + δ ≤ W)` where `W` is the
Hamming weight of `wires` over its trailing `K` coordinates (`δ ∈ {0, 1}`). -/
noncomputable def UniformGateExpr.weightGeShiftExpr {p r K : ℕ}
    (wires : UniformGateExpr .tc0 p (r + K)) (δ : ℕ) (hδ : δ ≤ 1) :
    UniformGateExpr .tc0 p (r + (K + 1)) :=
  let φpad := Classical.choose (padPred_foDefinable K δ hδ)
  let φd0 := Classical.choose (IsFODefinable.natEq (r := r + (K + 1) + (K + 2)) 0
    ⟨r + (K + 1), by omega⟩)
  let φd1 := Classical.choose (IsFODefinable.natEq (r := r + (K + 1) + (K + 2)) 0
    ⟨r + (K + 1) + 1, by omega⟩)
  let dataWire : UniformGateExpr .tc0 p (r + (K + 1) + (K + 2)) :=
    .and2 (.and2 (.foConst φd0) (.foConst φd1))
      (.relabel (Fin.addCases
        (fun i : Fin r => ⟨i.val, by omega⟩)
        (fun j : Fin K => ⟨r + (K + 1) + 2 + j.val, by omega⟩)) wires)
  let padWire : UniformGateExpr .tc0 p (r + (K + 1) + (K + 2)) :=
    .relabel (fun i : Fin ((K + 1) + (K + 2)) => ⟨r + i.val, by omega⟩) (.foConst φpad)
  .maj rfl (.or2 dataWire padWire)

/-- Exact evaluation semantics of `UniformGateExpr.weightGeShiftExpr`. -/
theorem UniformGateExpr.eval_weightGeShiftExpr {p r K : ℕ}
    (wires : UniformGateExpr .tc0 p (r + K)) (δ : ℕ) (hδ : δ ≤ 1)
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool)
    (u : Fin r → Fin N) (τ : Fin (K + 1) → Fin N) :
    (wires.weightGeShiftExpr δ hδ).eval N x (Fin.append u τ) =
      decide (lexRank τ + δ ≤
        (Finset.univ.filter fun t : Fin K → Fin N =>
          wires.eval N x (Fin.append u t) = true).card) := by
  classical
  have hN : 2 ≤ N := Fact.out
  set W := (Finset.univ.filter fun t : Fin K → Fin N =>
    wires.eval N x (Fin.append u t) = true).card
  have hW_le : W ≤ N ^ K := by
    calc W ≤ (Finset.univ : Finset (Fin K → Fin N)).card := Finset.card_filter_le _ _
      _ = N ^ K := by simp
  set H := (N ^ (K + 2) + 1) / 2
  have hpow : N ^ (K + 2) = N ^ 2 * N ^ K := by rw [pow_add]; ring
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  have hNK_pos : 1 ≤ N ^ K := Nat.one_le_pow _ _ (by omega)
  have h4NK : 4 * N ^ K ≤ N ^ (K + 2) := by rw [hpow]; exact Nat.mul_le_mul_right _ hN2
  have hNK_lt_H : N ^ K < H := by omega
  have hφpad := Classical.choose_spec (padPred_foDefinable K δ hδ)
  have hφd0 := Classical.choose_spec (IsFODefinable.natEq (r := r + (K + 1) + (K + 2)) 0
    ⟨r + (K + 1), by omega⟩)
  have hφd1 := Classical.choose_spec (IsFODefinable.natEq (r := r + (K + 1) + (K + 2)) 0
    ⟨r + (K + 1) + 1, by omega⟩)
  simp only [weightGeShiftExpr, eval, majority, threshold_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  -- Count `true` wires across `z : Fin (K + 2) → Fin N`.
  let dEval (z : Fin (K + 2) → Fin N) : Bool :=
    (UniformGateExpr.and2
      (.and2 (.foConst (Classical.choose (IsFODefinable.natEq (r := r + (K + 1) + (K + 2)) 0
        ⟨r + (K + 1), by omega⟩)))
        (.foConst (Classical.choose (IsFODefinable.natEq (r := r + (K + 1) + (K + 2)) 0
          ⟨r + (K + 1) + 1, by omega⟩))))
      (.relabel (Fin.addCases (fun i : Fin r => ⟨i.val, by omega⟩)
        (fun j : Fin K => ⟨r + (K + 1) + 2 + j.val, by omega⟩)) wires)).eval
      N x (Fin.append (Fin.append u τ) z)
  let pEval (z : Fin (K + 2) → Fin N) : Bool :=
    (UniformGateExpr.relabel (B := .tc0)
      (fun i : Fin ((K + 1) + (K + 2)) => (⟨r + i.val, by omega⟩ : Fin (r + (K + 1) + (K + 2))))
      (.foConst (Classical.choose (padPred_foDefinable K δ hδ)))).eval
      N x (Fin.append (Fin.append u τ) z)
  have hdEval : ∀ z : Fin (K + 2) → Fin N,
      dEval z = true ↔
        (z 0).val = 0 ∧ (z 1).val = 0 ∧
          wires.eval N x (Fin.append u (fun j : Fin K => z ⟨2 + j.val, by omega⟩)) = true := by
    intro z
    simp only [dEval, eval_and2, eval, Bool.and_eq_true, decide_eq_true_iff, hφd0, hφd1]
    have h0 : Fin.append (Fin.append u τ) z ⟨r + (K + 1), by omega⟩ = z 0 := by
      have : (⟨r + (K + 1), by omega⟩ : Fin (r + (K + 1) + (K + 2))) =
          Fin.natAdd (r + (K + 1)) 0 := by ext; simp
      rw [this, Fin.append_right]
    have h1 : Fin.append (Fin.append u τ) z ⟨r + (K + 1) + 1, by omega⟩ = z 1 := by
      have : (⟨r + (K + 1) + 1, by omega⟩ : Fin (r + (K + 1) + (K + 2))) =
          Fin.natAdd (r + (K + 1)) 1 := by ext; simp
      rw [this, Fin.append_right]
    have hw : Fin.append (Fin.append u τ) z ∘
        Fin.addCases (fun i : Fin r => ⟨i.val, by omega⟩)
          (fun j : Fin K => ⟨r + (K + 1) + 2 + j.val, by omega⟩) =
        Fin.append u (fun j : Fin K => z ⟨2 + j.val, by omega⟩) := by
      funext i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
        have : (⟨l.val, by omega⟩ : Fin (r + (K + 1) + (K + 2))) =
            Fin.castAdd (K + 2) (Fin.castAdd (K + 1) l) := by ext; simp
        rw [this, Fin.append_left, Fin.append_left]
      · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
        have : (⟨r + (K + 1) + 2 + l.val, by omega⟩ : Fin (r + (K + 1) + (K + 2))) =
            Fin.natAdd (r + (K + 1)) ⟨2 + l.val, by omega⟩ := by ext; simp; omega
        rw [this, Fin.append_right]
    rw [h0, h1, hw, and_assoc]
  have hpEval : ∀ z : Fin (K + 2) → Fin N,
      pEval z = true ↔
        N ^ K ≤ lexRank z ∧ lexRank τ + δ ≤ N ^ K ∧ lexRank z + (lexRank τ + δ) < N ^ K + H := by
    intro z
    simp only [pEval, eval, decide_eq_true_iff]
    have hcomp : Fin.append (Fin.append u τ) z ∘
        (fun i : Fin ((K + 1) + (K + 2)) => (⟨r + i.val, by omega⟩ : Fin (r + (K + 1) + (K + 2)))) =
        Fin.append τ z := by
      funext i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [Function.comp_apply, Fin.append_left]
        have : (⟨r + (Fin.castAdd (K + 2) l).val, by omega⟩ : Fin (r + (K + 1) + (K + 2))) =
            Fin.castAdd (K + 2) (Fin.natAdd r l) := by ext; simp
        rw [this, Fin.append_left, Fin.append_right]
      · simp only [Function.comp_apply, Fin.append_right]
        have : (⟨r + (Fin.natAdd (K + 1) l).val, by omega⟩ : Fin (r + (K + 1) + (K + 2))) =
            Fin.natAdd (r + (K + 1)) l := by ext; simp; omega
        rw [this, Fin.append_right]
    rw [hcomp, hφpad]
    have h1 : (fun i : Fin (K + 1) => Fin.append τ z (Fin.castAdd (K + 2) i)) = τ := by
      funext i; exact Fin.append_left τ z i
    have h2 : (fun i : Fin (K + 2) => Fin.append τ z (Fin.natAdd (K + 1) i)) = z := by
      funext i; exact Fin.append_right τ z i
    dsimp only
    rw [h1, h2]
  have hwt : BitString.weight (fun idx : Fin (N ^ (K + 2)) =>
      dEval (lexEquiv.symm idx) || pEval (lexEquiv.symm idx)) =
      (Finset.univ.filter fun z : Fin (K + 2) → Fin N => dEval z = true).card +
      (Finset.univ.filter fun z : Fin (K + 2) → Fin N => pEval z = true).card := by
    have hbij : BitString.weight (fun idx : Fin (N ^ (K + 2)) =>
        dEval (lexEquiv.symm idx) || pEval (lexEquiv.symm idx)) =
        (Finset.univ.filter fun z : Fin (K + 2) →
          Fin N => dEval z = true ∨ pEval z = true).card := by
      simp only [BitString.weight]
      refine Finset.card_bij (fun idx _ => lexEquiv.symm idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at hidx ⊢
        exact hidx
      · intro _ _ _ _ h; exact lexEquiv.symm.injective h
      · intro z hz
        refine ⟨lexEquiv z, ?_, Equiv.symm_apply_apply _ z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
          Equiv.symm_apply_apply] at hz ⊢
        exact hz
    have hdisj : Disjoint
        (Finset.univ.filter fun z : Fin (K + 2) → Fin N => dEval z = true)
        (Finset.univ.filter fun z : Fin (K + 2) → Fin N => pEval z = true) := by
      rw [Finset.disjoint_left]
      intro z hzd hzp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzd hzp
      have hd := (hdEval z).mp hzd
      have hp := (hpEval z).mp hzp
      have hlt : lexRank z < N ^ K := by
        rw [lexRank_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, hd.1,
          show (Fin.succ 0 : Fin (K + 2)) = 1 from rfl, hd.2.1, zero_mul,
          zero_mul, zero_add, zero_add]
        have hsub : ∑ i : Fin K, (z i.succ.succ).val * N ^ (i.succ.succ : Fin (K + 2)).rev.val =
            lexRank (fun i : Fin K => z i.succ.succ) := by
          rw [lexRank_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 2; simp only [Fin.val_rev, Fin.val_succ]; omega
        rw [hsub]; exact lexRank_lt _
      omega
    rw [hbij, ← Finset.card_union_of_disjoint hdisj]
    congr 1; ext z; simp
  have hdata_card : (Finset.univ.filter fun z : Fin (K + 2) →
    Fin N => dEval z = true).card = W := by
    refine Finset.card_bij (fun z _ => fun j : Fin K => z ⟨2 + j.val, by omega⟩) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ((hdEval z).mp hz).2.2
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := (hdEval z₁).mp (Finset.mem_filter.mp hz₁).2
      have h2 := (hdEval z₂).mp (Finset.mem_filter.mp hz₂).2
      funext i
      by_cases hi0 : i.val = 0
      · rw [show i = 0 from Fin.ext hi0]; exact Fin.ext (by rw [h1.1, h2.1])
      · by_cases hi1 : i.val = 1
        · rw [show i = 1 from Fin.ext hi1]; exact Fin.ext (by rw [h1.2.1, h2.2.1])
        · have hj := congrFun heq ⟨i.val - 2, by omega⟩
          have hidx : (⟨2 + (i.val - 2), by omega⟩ : Fin (K + 2)) = i :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at hj
    · intro t ht
      let z : Fin (K + 2) → Fin N := fun i =>
        if h0 : i.val = 0 then ⟨0, by omega⟩
        else if h1 : i.val = 1 then ⟨0, by omega⟩
        else t ⟨i.val - 2, by omega⟩
      have hzt : (fun j : Fin K => z ⟨2 + j.val, by omega⟩) = t := by
        funext j; simp only [z]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; ext; dsimp only; omega
      refine ⟨z, ?_, hzt⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact (hdEval z).mpr ⟨by simp [z], by simp [z], by rwa [hzt]⟩
  have hpad_card : (Finset.univ.filter fun z : Fin (K + 2) → Fin N => pEval z = true).card =
      if lexRank τ + δ ≤ N ^ K then H - (lexRank τ + δ) else 0 := by
    by_cases hT : lexRank τ + δ ≤ N ^ K
    · rw [ite_eq_left hT, ← Finset.card_range (H - (lexRank τ + δ))]
      refine Finset.card_bij (fun z _ => lexRank z - N ^ K) ?_ ?_ ?_
      · intro z hz
        have hp := (hpEval z).mp (Finset.mem_filter.mp hz).2
        rw [Finset.mem_range]; omega
      · intro z₁ hz₁ z₂ hz₂ heq
        have hp₁ := (hpEval z₁).mp (Finset.mem_filter.mp hz₁).2
        have hp₂ := (hpEval z₂).mp (Finset.mem_filter.mp hz₂).2
        exact lexEquiv.injective (Fin.ext (by change lexRank z₁ = lexRank z₂; omega))
      · intro r hr
        rw [Finset.mem_range] at hr
        have hr_lt : N ^ K + r < N ^ (K + 2) := by omega
        let z : Fin (K + 2) → Fin N := lexEquiv.symm ⟨N ^ K + r, hr_lt⟩
        have hrz : lexRank z = N ^ K + r := by simp [z, lexRank]
        refine ⟨z, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hpEval z).mpr ⟨by omega, hT, by omega⟩
    · rw [ite_eq_right hT, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _ hp
      exact hT ((hpEval z).mp hp).2.1
  have hwt' : BitString.weight (fun idx : Fin (N ^ (K + 2)) =>
      (dEval (lexEquiv.symm idx) || pEval (lexEquiv.symm idx))) =
      W + if lexRank τ + δ ≤ N ^ K then H - (lexRank τ + δ) else 0 := by
    rw [hwt, hdata_card, hpad_card]
  change H ≤ BitString.weight (fun idx : Fin (N ^ (K + 2)) =>
      dEval (lexEquiv.symm idx) || pEval (lexEquiv.symm idx)) ↔ lexRank τ + δ ≤ W
  rw [hwt']
  by_cases hT : lexRank τ + δ ≤ N ^ K
  · rw [ite_eq_left hT]; omega
  · rw [ite_eq_right hT]; omega

/-- `MAJ`-gate exact Hamming-weight tester: evaluates to `decide (W = lexRank τ)`. -/
noncomputable def UniformGateExpr.weightEqExpr {p r K : ℕ}
    (wires : UniformGateExpr .tc0 p (r + K)) :
    UniformGateExpr .tc0 p (r + (K + 1)) :=
  .and2 (wires.weightGeShiftExpr 0 (by omega)) (.not (wires.weightGeShiftExpr 1 le_rfl))

/-- Exact evaluation semantics of `UniformGateExpr.weightEqExpr`. -/
theorem UniformGateExpr.eval_weightEqExpr {p r K : ℕ}
    (wires : UniformGateExpr .tc0 p (r + K)) (N : ℕ) [Fact (2 ≤ N)]
    (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) (τ : Fin (K + 1) → Fin N) :
    wires.weightEqExpr.eval N x (Fin.append u τ) =
      decide ((Finset.univ.filter fun t : Fin K → Fin N =>
        wires.eval N x (Fin.append u t) = true).card = lexRank τ) := by
  simp only [weightEqExpr, eval_and2, eval, eval_weightGeShiftExpr, add_zero]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_iff]
  omega

/-! ### Uniform inclusion `FAC⁰[n] ⊆ FACC⁰ ⊆ FTC⁰` -/

/-- Translate any `UniformGateExpr (.ac0Mod n)` into an equivalent `UniformGateExpr .tc0` by
replacing each `MOD_n` gate with `weightEqExpr` + `FO(≤, BIT)` divisibility testing. -/
noncomputable def UniformGateExpr.toTC0 {n p : ℕ} :
    {r : ℕ} → UniformGateExpr (.ac0Mod n) p r → UniformGateExpr .tc0 p r
  | _, .input j => .input j
  | _, .foConst φ => .foConst φ
  | _, .not e => .not e.toTC0
  | _, .or2 e₁ e₂ => .or2 e₁.toTC0 e₂.toTC0
  | _, .and e => .and e.toTC0
  | _, .or e => .or e.toTC0
  | r, .modN (n := n') (k := k) hB e =>
    let eqW : UniformGateExpr .tc0 p (r + (k + 1)) := e.toTC0.weightEqExpr
    let φmod : emptyOrderedLang.Formula (Fin (k + 1)) :=
      if hn0 : n' = 0 then
        ((emptyTupleInterp (k + 1)).onFormula
          ((Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1))).not)
          |>.relabel Prod.snd)
      else
        ((emptyTupleInterp (k + 1)).onFormula
          ((modNatEq FirstOrder.Language.empty n' (Term.var (0 : Fin 1))
            (zero FirstOrder.Language.empty)).not)
          |>.relabel Prod.snd)
    .orMany (k + 1) (.and2 eqW (.relabel (Fin.natAdd r) (.foConst φmod)))
  | _, .maj hB _ => by cases hB
  | _, .relabel f e => .relabel f e.toTC0

/-- Translation `UniformGateExpr.toTC0` preserves evaluation exactly. -/
theorem UniformGateExpr.eval_toTC0 {n p r : ℕ} (e : UniformGateExpr (.ac0Mod n) p r)
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) :
    e.toTC0.eval N x u = e.eval N x u := by
  induction e with
  | input j => rfl
  | foConst φ => rfl
  | not e ih => simp [toTC0, eval, ih]
  | or2 e₁ e₂ ih₁ ih₂ => simp [toTC0, eval, ih₁, ih₂]
  | and e ih =>
    simp only [toTC0, eval]; congr 1
    exact propext (forall_congr' fun a => by rw [ih])
  | or e ih =>
    simp only [toTC0, eval]; congr 1
    exact propext (exists_congr fun a => by rw [ih])
  | @modN n' r k hB e ih =>
    classical
    simp only [toTC0, eval_orMany, eval_and2, eval, eval_weightEqExpr, modGate]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    set W := (Finset.univ.filter fun t : Fin k → Fin N =>
      e.toTC0.eval N x (Fin.append u t) = true).card
    have hW_eq : W = (Finset.univ.filter fun idx : Fin (N ^ k) =>
        e.eval N x (Fin.append u (lexEquiv.symm idx)) = true).card := by
      simp only [W]
      refine Finset.card_bij (fun t _ => lexEquiv t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at ht ⊢
        rwa [← ih]
      · intro _ _ _ _ h; exact lexEquiv.injective h
      · intro idx hidx
        refine ⟨lexEquiv.symm idx, ?_, Equiv.apply_symm_apply _ idx⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
        rwa [ih]
    have hW_lt : W < N ^ (k + 1) := by
      have hN : 2 ≤ N := Fact.out
      have h1 : W ≤ N ^ k := by
        calc W ≤ (Finset.univ : Finset (Fin k → Fin N)).card := Finset.card_filter_le _ _
          _ = N ^ k := by simp
      have h2 : N ^ k < N ^ (k + 1) := by rw [pow_succ]; nlinarith [Nat.one_le_pow k N (by omega)]
      exact lt_of_le_of_lt h1 h2
    have hmodFO : ∀ τ : Fin (k + 1) → Fin N,
        foRealize N
          (if hn0 : n' = 0 then
            ((emptyTupleInterp (k + 1)).onFormula
              ((Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0
                (Term.var (0 : Fin 1))).not)
              |>.relabel Prod.snd)
          else
            ((emptyTupleInterp (k + 1)).onFormula
              ((modNatEq FirstOrder.Language.empty n' (Term.var (0 : Fin 1))
                (zero FirstOrder.Language.empty)).not)
              |>.relabel Prod.snd)) τ ↔ lexRank τ % n' ≠ 0 := by
      intro τ
      by_cases hn0 : n' = 0
      · rw [dite_eq_left hn0, hn0, Nat.mod_zero]
        have h1 : foRealize N (((emptyTupleInterp (k + 1)).onFormula
            ((Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0
              (Term.var (0 : Fin 1))).not)).relabel Prod.snd) τ ↔
            foRealize N ((emptyTupleInterp (k + 1)).onFormula
              ((Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0
                (Term.var (0 : Fin 1))).not))
              (fun p => τ p.2) := by
          let _ := emptyLangStruct (Fin N); simp only [foRealize_iff_realize,
            Formula.realize_relabel]; rfl
        rw [h1, foRealize_pullback (Nat.succ_pos k) _ N (fun _ : Fin 1 => τ)]
        let _ := emptyLangStruct (Fin (N ^ (k + 1)))
        let _ : Fact (2 ≤ N ^ (k + 1)) := ⟨FullTupleInterpretation.two_le_pow (n :=
          N) (Nat.succ_pos k)⟩
        simp [foRealize_iff_realize, realize_natEq, lexRank]
      · rw [dite_eq_right hn0]
        have h1 : foRealize N (((emptyTupleInterp (k + 1)).onFormula
            ((modNatEq FirstOrder.Language.empty n' (Term.var (0 : Fin 1))
              (zero FirstOrder.Language.empty)).not)).relabel Prod.snd) τ ↔
            foRealize N ((emptyTupleInterp (k + 1)).onFormula
              ((modNatEq FirstOrder.Language.empty n' (Term.var (0 : Fin 1))
                (zero FirstOrder.Language.empty)).not))
              (fun p => τ p.2) := by
          let _ := emptyLangStruct (Fin N); simp only [foRealize_iff_realize,
            Formula.realize_relabel]; rfl
        rw [h1, foRealize_pullback (Nat.succ_pos k) _ N (fun _ : Fin 1 => τ)]
        let _ := emptyLangStruct (Fin (N ^ (k + 1)))
        let _ : Fact (2 ≤ N ^ (k + 1)) := ⟨FullTupleInterpretation.two_le_pow (n :=
          N) (Nat.succ_pos k)⟩
        simp [foRealize_iff_realize, realize_modNatEq (Nat.pos_of_ne_zero hn0), eq_comm, lexRank]
    rw [← hW_eq]
    constructor
    · rintro ⟨τ, hτ⟩
      simp only [Bool.and_eq_true, decide_eq_true_iff] at hτ
      have hcomp : Fin.append u τ ∘ Fin.natAdd r = τ := by funext i; exact Fin.append_right u τ i
      rw [hcomp, hmodFO] at hτ
      rw [hτ.1]; exact hτ.2
    · intro hne
      let τ : Fin (k + 1) → Fin N := lexEquiv.symm ⟨W, hW_lt⟩
      refine ⟨τ, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_iff]
      have hcomp : Fin.append u τ ∘ Fin.natAdd r = τ := by funext i; exact Fin.append_right u τ i
      rw [hcomp, hmodFO]
      have hr : lexRank τ = W := by simp [τ, lexRank]
      exact ⟨hr.symm, by rwa [hr]⟩
  | maj hB => cases hB
  | relabel f e ih => exact ih (u ∘ f)

/-- `FAC⁰[n] ⊆ FTC⁰` for every `n : ℕ`. -/
theorem InFTC0.of_inFAC0Mod {n p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFAC0Mod n f) : InFTC0 f := by
  obtain ⟨m, e, hm, he⟩ := hf
  refine ⟨m, e.toTC0, hm, fun N _ x hx => ?_⟩
  obtain ⟨hb, hev⟩ := he N x hx
  exact ⟨hb, fun u => (hev u).trans (e.eval_toTC0 N _ u).symm⟩

/-- `FACC⁰ ⊆ FTC⁰`. -/
theorem InFTC0.of_inFACC0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InFACC0 f) : InFTC0 f := by
  obtain ⟨_, _, h⟩ := hf
  exact InFTC0.of_inFAC0Mod h

/-! ### Closure of `FTC⁰` under `ℓ-0ODE` (Proposition `prop:0ODE`) -/

/-- Shift all input indices of a `TC⁰` gate expression upward by one. -/
def liftTC0 {p : ℕ} : {r : ℕ} → UniformGateExpr .tc0 p r → UniformGateExpr .tc0 (p + 1) r
  | _, .input j => .input j.succ
  | _, .foConst φ => .foConst φ
  | _, .not e => .not (liftTC0 e)
  | _, .or2 e₁ e₂ => .or2 (liftTC0 e₁) (liftTC0 e₂)
  | _, .and e => .and (liftTC0 e)
  | _, .or e => .or (liftTC0 e)
  | _, .modN hB _ => by cases hB
  | _, .maj hB e => .maj hB (liftTC0 e)
  | _, .relabel f e => .relabel f (liftTC0 e)

theorem eval_liftTC0 {p r : ℕ} (e : UniformGateExpr .tc0 p r) (N : ℕ) [Fact (2 ≤ N)]
    (x : Fin (p + 1) → Fin N → Bool) (w : Fin r → Fin N) :
    (liftTC0 e).eval N x w = e.eval N (fun j => x j.succ) w := by
  induction e with
  | input j => rfl
  | foConst φ => rfl
  | not e ih => simp [liftTC0, ih]
  | or2 e₁ e₂ ih₁ ih₂ => simp [liftTC0, ih₁, ih₂]
  | and e ih =>
    simp only [liftTC0, UniformGateExpr.eval_and]; congr 1
    exact propext (forall_congr' fun a => by rw [ih])
  | or e ih =>
    simp only [liftTC0, UniformGateExpr.eval_or]; congr 1
    exact propext (exists_congr fun a => by rw [ih])
  | modN hB => cases hB
  | maj hB e ih =>
    simp only [liftTC0, UniformGateExpr.eval_maj]; congr 1; funext a; exact ih _
  | relabel f e ih => exact ih _

/-- `FTC⁰` is closed under `ℓ-0ODE` (Proposition `prop:0ODE`, `ArXiv_ICALP.tex:1850-1860`). -/
theorem InFTC0.zeroODE {p : ℕ} {f : (Fin (p + 1) → ℕ) → ℕ}
    {g : (Fin p → ℕ) → ℕ} {k : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFTC0 g) (hk : InFTC0 k) (hf : IsLength0ODE f g k) :
    InFTC0 f := by
  obtain ⟨mg, eg, hmg, heg⟩ := hg
  obtain ⟨mk, ek, hmk, hek⟩ := hk
  -- Extract bit 0 of `g y` and `k (alpha u, y)` (both are in `{0, 1}`).
  let gBit0 : UniformGateExpr .tc0 (p + 1) 0 :=
    .orMany mg (.relabel (finCongr (Nat.zero_add mg).symm) (.and2
      (.foConst ((emptyTupleInterp mg).onFormula
        (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1)))
        |>.relabel Prod.snd))
      (liftTC0 eg)))
  let ekAlphaShift : UniformGateExpr .tc0 (p + 1) (1 + mk) :=
    liftTC0 (ek.subst0 (alphaExpr .tc0 p))
  let kBit0 : UniformGateExpr .tc0 (p + 1) 1 :=
    .orMany mk (.and2
      (.relabel (Fin.natAdd 1) (.foConst ((emptyTupleInterp mk).onFormula
        (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1)))
        |>.relabel Prod.snd)))
      ekAlphaShift)
  obtain ⟨φz0, hφz0⟩ := IsFODefinable.natEq (r := 2) 0 0
  obtain ⟨φo0, hφo0⟩ := IsFODefinable.natEq (r := 2) 1 0
  obtain ⟨φz1, hφz1⟩ := IsFODefinable.natEq (r := 2) 0 1
  obtain ⟨φle, hφle⟩ := IsFODefinable.le (r := 3) 1 2
  let uLtLenX : UniformGateExpr .tc0 (p + 1) 2 :=
    .or (.and2 (.foConst φle) (.relabel (fun _ : Fin 1 => (2 : Fin 3)) (.input 0)))
  let wiresBase : UniformGateExpr .tc0 (p + 1) 2 :=
    .or2
      (.and2 (.foConst φz0) (.and2 uLtLenX (.relabel (fun _ : Fin 1 => (1 : Fin 2)) kBit0)))
      (.and2 (.and2 (.foConst φo0) (.foConst φz1)) (.relabel Fin.elim0 gBit0))
  let wires : UniformGateExpr .tc0 (p + 1) (0 + 2) :=
    wiresBase.relabel (finCongr (Nat.zero_add 2).symm)
  -- `bitPred (w, τ)` holds iff `(lexRank τ).testBit (w 0).val = true`.
  have hbitFO : IsFODefinable (r := 1 + 3) (fun N _ (v : Fin 4 → Fin N) =>
      (lexRank (fun i : Fin 3 => v ⟨1 + i.val, by omega⟩)).testBit (v 0).val = true) := by
    have hpb := (IsFODefinable.bit (r := 2) 0 1).pullbackPow (k := 3) (by omega)
    let mapIdx : Fin (2 * 3) → Fin 5 := fun idx =>
      match finProdFinEquiv.symm idx with
      | (0, 0) => 1
      | (0, 1) => 2
      | (0, 2) => 3
      | (1, 0) => 4
      | (1, 1) => 4
      | (1, 2) => 0
    refine (((IsFODefinable.natEq (r := 5) 0 4).and (hpb.relabel mapIdx)).exists_fin).of_iff
      fun N _ v => ?_
    have hN : 2 ≤ N := Fact.out
    have h0 : ∀ c : Fin N,
        lexRank (fun j : Fin 3 => (Fin.snoc v c ∘ mapIdx) (finProdFinEquiv (0, j))) =
        lexRank (fun i : Fin 3 => v ⟨1 + i.val, by omega⟩) := fun c => by
      congr 1; funext j; fin_cases j <;> rfl
    have h1 : ∀ c : Fin N, c.val = 0 →
        lexRank (fun j : Fin 3 => (Fin.snoc v c ∘ mapIdx) (finProdFinEquiv (1, j))) =
        (v 0).val := fun c hc => by
      rw [lexRank_apply, Fin.sum_univ_three]; simp [mapIdx, hc, Fin.snoc]
    constructor
    · rintro ⟨c, hc, htb⟩
      have hc0 : c.val = 0 := by simpa [Fin.snoc] using hc
      change (lexRank (fun j : Fin 3 => (Fin.snoc v c ∘ mapIdx) (finProdFinEquiv (0, j)))).testBit
        (lexRank (fun j : Fin 3 => (Fin.snoc v c ∘ mapIdx) (finProdFinEquiv (1, j)))) = true at htb
      rwa [h0 c, h1 c hc0] at htb
    · intro htb
      refine ⟨⟨0, by omega⟩, by simp [Fin.snoc], ?_⟩
      change (lexRank (fun j : Fin 3 => (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (0,
        j)))).testBit
        (lexRank (fun j : Fin 3 => (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (1, j)))) =
          true
      rwa [h0 _, h1 _ rfl]
  obtain ⟨φbit, hφbit⟩ := hbitFO
  let e : UniformGateExpr .tc0 (p + 1) 1 :=
    .orMany 3 (.and2
      (.relabel (fun i : Fin (0 + 3) => (⟨1 + i.val, by omega⟩ : Fin (1 + 3))) wires.weightEqExpr)
      (.foConst φbit))
  refine ⟨1, e, Nat.zero_lt_one, fun N _ x hx => ?_⟩
  have hN : 2 ≤ N := Fact.out
  have hx0 : x 0 < 2 ^ N := hx 0
  have hxy : ∀ j : Fin p, x j.succ < 2 ^ N := fun j => hx j.succ
  have hgN := heg N (fun j => x j.succ) hxy
  have hclosed := isLength0ODE_closed_form hf (x 0) (fun j => x j.succ)
  have hcons : consArg (x 0) (fun j => x j.succ) = x := by
    funext i; refine Fin.cases rfl (fun j => rfl) i
  rw [hcons] at hclosed
  have hfx_le : f x ≤ N + 1 := by
    rw [hclosed]
    have hg1 : g (fun j => x j.succ) ≤ 1 := hf.1 _
    have hsum : ∑ u ∈ Finset.range (len (x 0)), k (consArg (alpha u) (fun j => x j.succ)) ≤
      len (x 0) :=
      calc _ ≤ ∑ _u ∈ Finset.range (len (x 0)), 1 := Finset.sum_le_sum fun u _ => hf.2.1 _
        _ = len (x 0) := by simp
    have hlen : len (x 0) ≤ N := len_le_iff_lt_two_pow.mpr hx0
    omega
  have hbound : f x < 2 ^ (N ^ 1) := by
    have h1 : N + 1 < 2 ^ N := by
      have h2 : ∀ n, 2 ≤ n → n + 1 < 2 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
          · decide
          · rw [Nat.pow_succ]; have := ih hn2; omega
      exact h2 N hN
    simpa using lt_of_le_of_lt hfx_le h1
  refine ⟨hbound, fun w => ?_⟩
  classical
  -- Evaluate `gBit0` and `kBit0`.
  have hgBit0 : gBit0.eval N (fun j b => (x j).testBit b.val) Fin.elim0 =
      decide (g (fun j => x j.succ) = 1) := by
    simp only [gBit0, UniformGateExpr.eval_orMany]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hgle := hf.1 (fun j => x j.succ)
    constructor
    · rintro ⟨t, ht⟩
      simp only [UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
        UniformGateExpr.eval_relabel, Bool.and_eq_true] at ht
      have hfin : Fin.append (Fin.elim0 : Fin 0 → Fin N) t ∘
          finCongr (Nat.zero_add mg).symm = t := by
        funext i; simp only [Function.comp_apply, finCongr_apply]
        have : Fin.cast (Nat.zero_add mg).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
        rw [this, Fin.append_right]
      rw [hfin] at ht
      have hfo : foRealize N ((emptyTupleInterp mg).onFormula
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1))))
          (fun p => t p.2) := by
        let _ := emptyLangStruct (Fin N)
        simpa [foRealize_iff_realize, Formula.realize_relabel,
          Function.comp_def] using of_decide_eq_true ht.1
      have hr0 : lexRank t = 0 := by
        have h1 := (foRealize_pullback hmg
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1)))
          N (fun _ => t)).mp hfo
        let _ := emptyLangStruct (Fin (N ^ mg))
        let _ : Fact (2 ≤ N ^ mg) := ⟨FullTupleInterpretation.two_le_pow (n := N) hmg⟩
        simpa [foRealize_iff_realize, realize_natEq, lexRank] using h1
      have h2 := ht.2
      rw [eval_liftTC0, ← hgN.2 t, hr0] at h2
      rcases (by omega : g (fun j => x j.succ) = 0 ∨ g (fun j => x j.succ) = 1) with h0 | h1
      · simp [h0] at h2
      · exact h1
    · intro hg1
      refine ⟨tupleZero (n := N) (k := mg), ?_⟩
      have hfin : Fin.append (Fin.elim0 : Fin 0 → Fin N) (tupleZero (n := N) (k := mg)) ∘
          finCongr (Nat.zero_add mg).symm = tupleZero := by
        funext i; simp only [Function.comp_apply, finCongr_apply]
        have : Fin.cast (Nat.zero_add mg).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
        rw [this, Fin.append_right]
      simp only [UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
        UniformGateExpr.eval_relabel, hfin, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [decide_eq_true_iff]
        have h1 : foRealize N ((emptyTupleInterp mg).onFormula
            (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1))))
            (fun p => tupleZero (n := N) (k := mg) p.2) := by
          apply (foRealize_pullback hmg
            (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1)))
            N (fun _ => tupleZero)).mpr
          let _ := emptyLangStruct (Fin (N ^ mg))
          let _ : Fact (2 ≤ N ^ mg) := ⟨FullTupleInterpretation.two_le_pow (n := N) hmg⟩
          simp only [foRealize_iff_realize, realize_natEq]
          exact lexRank_tupleZero
        let _ := emptyLangStruct (Fin N)
        simpa [foRealize_iff_realize, Formula.realize_relabel, Function.comp_def] using h1
      · rw [eval_liftTC0, ← hgN.2, lexRank_tupleZero, hg1]; rfl
  have hkBit0 : ∀ u : Fin N,
      kBit0.eval N (fun j b => (x j).testBit b.val) (fun _ => u) =
        decide (k (consArg (alpha u.val) (fun j => x j.succ)) = 1) := by
    intro u
    simp only [kBit0, UniformGateExpr.eval_orMany]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    have hax : ∀ j : Fin (p + 1), consArg (alpha u.val) (fun i => x i.succ) j < 2 ^ N := fun j =>
      Fin.cases (by
        have hlt : alpha u.val < 2 ^ u.val := by
          rw [alpha_eq_pow_sub]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one
        exact hlt.trans_le (Nat.pow_le_pow_right (by omega) u.isLt.le))
        (fun i => hxy i) j
    have hkN := hek N (consArg (alpha u.val) (fun j => x j.succ)) hax
    have hkle := hf.2.1 (consArg (alpha u.val) (fun j => x j.succ))
    have harg : Fin.cons (fun b : Fin N => (alpha u.val).testBit b.val)
        (fun j b => (x j.succ).testBit b.val) =
        fun j b => (consArg (alpha u.val) (fun i => x i.succ) j).testBit b.val := by
      funext j b; refine Fin.cases rfl (fun _ => rfl) j
    constructor
    · rintro ⟨t, ht⟩
      simp only [UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
        UniformGateExpr.eval_relabel, Bool.and_eq_true] at ht
      have hfo : foRealize N ((emptyTupleInterp mk).onFormula
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1))))
          (fun p => t p.2) := by
        let _ := emptyLangStruct (Fin N)
        simpa [foRealize_iff_realize, Formula.realize_relabel, Function.comp_def,
          Fin.append_right] using
          of_decide_eq_true ht.1
      have hr0 : lexRank t = 0 := by
        have h1 := (foRealize_pullback hmk
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1)))
          N (fun _ => t)).mp hfo
        let _ := emptyLangStruct (Fin (N ^ mk))
        let _ : Fact (2 ≤ N ^ mk) := ⟨FullTupleInterpretation.two_le_pow (n := N) hmk⟩
        simpa [foRealize_iff_realize, realize_natEq, lexRank] using h1
      have hev := ht.2
      rw [eval_liftTC0, UniformGateExpr.eval_subst0] at hev
      have hev' : ek.eval N
          (fun j b => (consArg (alpha u.val) (fun i => x i.succ) j).testBit b.val) t = true := by
        convert hev using 2
        rw [← harg]; congr 1; funext b; exact (eval_alphaExpr _ p N _ u b).symm
      rw [← hkN.2 t, hr0] at hev'
      rcases (by omega : k (consArg (alpha u.val) (fun j => x j.succ)) = 0 ∨
          k (consArg (alpha u.val) (fun j => x j.succ)) = 1) with h0 | h1
      · simp [h0] at hev'
      · exact h1
    · intro hk1
      refine ⟨tupleZero (n := N) (k := mk), ?_⟩
      simp only [UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
        UniformGateExpr.eval_relabel, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · rw [decide_eq_true_iff]
        have h1 : foRealize N ((emptyTupleInterp mk).onFormula
            (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1))))
            (fun p => tupleZero (n := N) (k := mk) p.2) := by
          apply (foRealize_pullback hmk
            (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty 0 (Term.var (0 : Fin 1)))
            N (fun _ => tupleZero)).mpr
          let _ := emptyLangStruct (Fin (N ^ mk))
          let _ : Fact (2 ≤ N ^ mk) := ⟨FullTupleInterpretation.two_le_pow (n := N) hmk⟩
          simp only [foRealize_iff_realize, realize_natEq]
          exact lexRank_tupleZero
        let _ := emptyLangStruct (Fin N)
        simpa [foRealize_iff_realize, Formula.realize_relabel, Function.comp_def,
          Fin.append_right] using h1
      · rw [eval_liftTC0, UniformGateExpr.eval_subst0]
        have h2 := hkN.2 (tupleZero (n := N) (k := mk))
        rw [lexRank_tupleZero, hk1] at h2
        have h2' : ek.eval N (fun j b =>
            (consArg (alpha u.val) (fun j => x j.succ) j).testBit b.val)
            (tupleZero (n := N) (k := mk)) = true := h2.symm
        convert h2' using 2
        rw [← harg]; congr 1; funext b; exact eval_alphaExpr _ p N _ u b
  -- Count `wires` weight = `f x`!
  have hW_eq : (Finset.univ.filter fun t : Fin 2 → Fin N =>
      wires.eval N (fun j b => (x j).testBit b.val) (Fin.append Fin.elim0 t) = true).card =
        f x := by
    let S0 := Finset.univ.filter fun t : Fin 2 → Fin N =>
      (t 0).val = 0 ∧ (t 1).val < len (x 0) ∧ k (consArg (alpha (t 1).val) (fun j => x j.succ)) = 1
    let S1 := Finset.univ.filter fun t : Fin 2 → Fin N =>
      (t 0).val = 1 ∧ (t 1).val = 0 ∧ g (fun j => x j.succ) = 1
    have hfilt : (Finset.univ.filter fun t : Fin 2 → Fin N =>
        wires.eval N (fun j b => (x j).testBit b.val) (Fin.append Fin.elim0 t) = true) =
          S0 ∪ S1 := by
      ext t
      have hfin : Fin.append (Fin.elim0 : Fin 0 → Fin N) t ∘
          finCongr (Nat.zero_add 2).symm = t := by
        funext i; simp only [Function.comp_apply, finCongr_apply]
        have : Fin.cast (Nat.zero_add 2).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
        rw [this, Fin.append_right]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        wires, hfin, wiresBase, uLtLenX, UniformGateExpr.eval_or2, UniformGateExpr.eval_and2,
        UniformGateExpr.eval_or, UniformGateExpr.eval_foConst, UniformGateExpr.eval_relabel,
        UniformGateExpr.eval_input, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff,
        hφz0, hφo0, hφz1, hφle, S0, S1]
      have hsnoc1 : ∀ a : Fin N, Fin.snoc (α := fun _ => Fin N) t a 1 = t 1 := fun a =>
        Fin.snoc_castSucc (α := fun _ => Fin N) a t 1
      have hsnoc2 : ∀ a : Fin N, Fin.snoc (α := fun _ => Fin N) t a 2 = a := fun a =>
        Fin.snoc_last (α := fun _ => Fin N) a t
      simp only [Function.comp_apply, hsnoc1, hsnoc2]
      have hult : (∃ b : Fin N, t 1 ≤ b ∧ (x 0).testBit b.val = true) ↔
          (t 1).val < len (x 0) := by
        constructor
        · rintro ⟨b, hle, htb⟩
          have hb : b.val < len (x 0) := by
            by_contra hge
            have h1 : x 0 < 2 ^ b.val :=
              (lt_two_pow_len (x 0)).trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hge))
            rw [Nat.testBit_lt_two_pow h1] at htb; cases htb
          exact lt_of_le_of_lt hle hb
        · intro hlt
          have hne : x 0 ≠ 0 := by intro h0; rw [h0, len_zero] at hlt; omega
          have hmsb : len (x 0) - 1 < N := by
            have := len_le_iff_lt_two_pow.mpr hx0; have := len_pos_of_ne_zero hne; omega
          exact ⟨⟨len (x 0) - 1, hmsb⟩, Fin.le_iff_val_le_val.mpr (by dsimp only; omega),
            testBit_len_sub_one hne⟩
      have hkg : (kBit0.eval N (fun j b => (x j).testBit b.val) (t ∘ fun _ => 1) = true) ↔
          k (consArg (alpha (t 1).val) (fun j => x j.succ)) = 1 := by
        have hcomp : (t ∘ fun _ : Fin 1 => (1 : Fin 2)) = fun _ => t 1 := rfl
        rw [hcomp, hkBit0 (t 1), decide_eq_true_iff]
      have hgg : (gBit0.eval N (fun j b => (x j).testBit b.val) (t ∘ Fin.elim0) = true) ↔
          g (fun j => x j.succ) = 1 := by
        rw [show t ∘ Fin.elim0 = Fin.elim0 from Subsingleton.elim _ _,
          hgBit0, decide_eq_true_iff]
      rw [hult, hkg, hgg, and_assoc]
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro t h0 h1
      simp only [S0, S1, Finset.mem_filter] at h0 h1; omega
    have hS0 : S0.card = ∑ u ∈ Finset.range (len (x 0)),
        k (consArg (alpha u) (fun j => x j.succ)) := by
      have hsum_card : ∑ u ∈ Finset.range (len (x 0)),
          k (consArg (alpha u) (fun j => x j.succ)) =
          ((Finset.range (len (x 0))).filter fun u =>
            k (consArg (alpha u) (fun j => x j.succ)) = 1).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hle := hf.2.1 (consArg (alpha u) (fun j => x j.succ))
        rcases (by omega : k (consArg (alpha u) (fun j => x j.succ)) = 0 ∨
            k (consArg (alpha u) (fun j => x j.succ)) = 1) with h | h <;> simp [h]
      rw [hsum_card]
      refine Finset.card_bij (fun t _ => (t 1).val) ?_ ?_ ?_
      · intro t ht; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht.2.1, ht.2.2⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        funext i; fin_cases i
        · exact Fin.ext (ht₁.1.trans ht₂.1.symm)
        · exact Fin.ext heq
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        have huN : u < N := lt_of_lt_of_le hu.1 (len_le_iff_lt_two_pow.mpr hx0)
        refine ⟨![⟨0, by omega⟩, ⟨u, huN⟩], ?_, rfl⟩
        simp [S0, hu.1, hu.2]
    have hS1 : S1.card = g (fun j => x j.succ) := by
      have hgle := hf.1 (fun j => x j.succ)
      rcases (by omega : g (fun j => x j.succ) = 0 ∨ g (fun j => x j.succ) = 1) with hg0 | hg1
      · rw [hg0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ h; omega
      · rw [hg1]
        have hsing : S1 = {![⟨1, by omega⟩, ⟨0, by omega⟩]} := by
          ext t; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            hg1, and_true]
          constructor
          · rintro ⟨h0, h1⟩; funext i; fin_cases i
            · exact Fin.ext h0
            · exact Fin.ext h1
          · intro h; subst h; simp
        rw [hsing, Finset.card_singleton]
    rw [hfilt, Finset.card_union_of_disjoint hdisj, hS0, hS1, hclosed, add_comm]
  have hw_rank : lexRank w = (w 0).val := by rw [lexRank_apply, Fin.sum_univ_one]; simp
  simp only [e, UniformGateExpr.eval_orMany, UniformGateExpr.eval_and2,
    UniformGateExpr.eval_relabel, UniformGateExpr.eval_foConst, hw_rank]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  have hfx_lt3 : f x < N ^ 3 := by
    have hN3 : N ^ 3 = N * N * N := by ring
    have : N + 1 < N ^ 3 := by nlinarith
    exact lt_of_le_of_lt hfx_le this
  constructor
  · intro htb
    let τ : Fin 3 → Fin N := lexEquiv.symm ⟨f x, hfx_lt3⟩
    refine ⟨τ, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_iff, hφbit]
    have hcomp : Fin.append w τ ∘ (fun i : Fin (0 + 3) => (⟨1 + i.val, by omega⟩ : Fin (1 + 3))) =
        Fin.append Fin.elim0 τ := by
      funext i; simp only [Function.comp_apply]
      have h1 : (⟨1 + i.val, by omega⟩ : Fin (1 + 3)) = Fin.natAdd 1 ⟨i.val, by omega⟩ := by
        ext; simp
      have h2 : i = Fin.natAdd 0 ⟨i.val, by omega⟩ := by ext; simp
      conv_rhs => rw [h2]
      rw [h1, Fin.append_right, Fin.append_right]
    refine ⟨?_, ?_⟩
    · rw [hcomp, wires.eval_weightEqExpr, decide_eq_true_iff, hW_eq]
      simp [τ, lexRank]
    · have hτ : (fun i : Fin 3 => Fin.append w τ ⟨1 + i.val, by omega⟩) = τ := by
        funext i
        have : (⟨1 + i.val, by omega⟩ : Fin 4) = Fin.natAdd 1 i := by ext; simp
        rw [this, Fin.append_right]
      have hτr : lexRank τ = f x := by simp [τ, lexRank]
      dsimp only
      rw [hτ, hτr]
      have h0 : Fin.append w τ 0 = w 0 := Fin.append_left w τ 0
      rwa [h0]
  · rintro ⟨τ, hτ⟩
    rw [Bool.and_eq_true, decide_eq_true_iff, hφbit] at hτ
    have hcomp : Fin.append w τ ∘ (fun i : Fin (0 + 3) => (⟨1 + i.val, by omega⟩ : Fin (1 + 3))) =
        Fin.append Fin.elim0 τ := by
      funext i; simp only [Function.comp_apply]
      have h1 : (⟨1 + i.val, by omega⟩ : Fin (1 + 3)) = Fin.natAdd 1 ⟨i.val, by omega⟩ := by
        ext; simp
      have h2 : i = Fin.natAdd 0 ⟨i.val, by omega⟩ := by ext; simp
      conv_rhs => rw [h2]
      rw [h1, Fin.append_right, Fin.append_right]
    rw [hcomp, wires.eval_weightEqExpr, decide_eq_true_iff, hW_eq] at hτ
    have hτ' : (fun i : Fin 3 => Fin.append w τ ⟨1 + i.val, by omega⟩) = τ := by
      funext i
      have : (⟨1 + i.val, by omega⟩ : Fin 4) = Fin.natAdd 1 i := by ext; simp
      rw [this, Fin.append_right]
    dsimp only at hτ
    rw [hτ', ← hτ.1] at hτ
    have h0 : Fin.append w τ 0 = w 0 := Fin.append_left w τ 0
    have h2 := hτ.2
    rwa [h0] at h2

/-- `[ℬ₀; ∘, ℓ-ODE₁, ℓ-0ODE] ⊆ FTC⁰` (soundness direction of Theorem `th:TC`). -/
theorem inFTC0_of_inAlg0ODE {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : InAlg0ODE f) : InFTC0 f := by
  induction hf with
  | basic hb => exact InUniformClass.of_inFAC0 (inFAC0_of_isBasicB0 hb)
  | oracle ho => exact False.elim ho
  | comp _ _ ihg ihh => exact InUniformClass.comp ihg ihh
  | ode1 _ _ hode ihg ihk => exact InUniformClass.ode1 ihg ihk hode
  | extra0ODE hS _ _ hode ihg ihk =>
    cases hS
    exact InFTC0.zeroODE ihg ihk hode
  | extraNODE hS => cases hS
  | extraNODEStar hS => cases hS
  | extraNODENonStrict hS => cases hS
  | extra0ODEGen hS => cases hS

/-! ### Block-sum arithmetic helpers for generalized `ℓ-0ODE` -/

theorem two_pow_mul_split (W M : ℕ) (B : ℕ → ℕ) :
    (∑ q ∈ Finset.range M, B q * 2 ^ (q * W)) =
      (∑ q ∈ (Finset.range M).filter (fun q => q % 2 = 0), B q * 2 ^ (q * W)) +
      (∑ q ∈ (Finset.range M).filter (fun q => q % 2 = 1), B q * 2 ^ (q * W)) := by
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun q => q % 2 = 0)
    (fun q => B q * 2 ^ (q * W))
  rw [← hpart]
  congr 1
  refine Finset.sum_congr (by ext q; simp) fun _ _ => rfl

private theorem testBit_add_mul_two_pow_of_lt {a b k r : ℕ} (h : r < k) :
    (a + b * 2 ^ k).testBit r = a.testBit r := by
  have hk : 2 ^ k = 2 ^ r * (2 * 2 ^ (k - r - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hk, ← mul_assoc,
    mul_comm b (2 ^ r), mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r),
    ← mul_assoc, mul_comm b 2, mul_assoc, Nat.add_mul_mod_self_left]

theorem testBit_disjoint_blocks (W : ℕ) (hW : 0 < W) (B : ℕ → ℕ)
    (hB : ∀ q, B q < 2 ^ (2 * W)) (M r : ℕ) :
    (∑ s ∈ Finset.range M, B s * 2 ^ (s * (2 * W))).testBit r =
      if r / (2 * W) < M then (B (r / (2 * W))).testBit (r % (2 * W)) else false := by
  induction M generalizing r with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hlt : ∑ s ∈ Finset.range M, B s * 2 ^ (s * (2 * W)) < 2 ^ (M * (2 * W)) := by
      clear ih r
      induction M with
      | zero => simp
      | succ M ihM =>
        rw [Finset.sum_range_succ, Nat.succ_mul M (2 * W), pow_add]
        have h1 : B M + 1 ≤ 2 ^ (2 * W) := hB M
        have h2 : B M * 2 ^ (M * (2 * W)) + 2 ^ (M * (2 * W)) =
            (B M + 1) * 2 ^ (M * (2 * W)) := by ring
        have h3 : (B M + 1) * 2 ^ (M * (2 * W)) ≤ 2 ^ (2 * W) * 2 ^ (M * (2 * W)) :=
          Nat.mul_le_mul_right _ h1
        rw [mul_comm (2 ^ (2 * W))] at h3
        omega
    by_cases hlow : r < M * (2 * W)
    · have hq : r / (2 * W) < M := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlow
      rw [testBit_add_mul_two_pow_of_lt hlow, ih r,
        ite_eq_left hq, ite_eq_left (Nat.lt_succ_of_lt hq)]
    · have hge : M * (2 * W) ≤ r := not_lt.mp hlow
      have hdiv : (∑ s ∈ Finset.range M, B s * 2 ^ (s * (2 * W)) + B M * 2 ^ (M * (2 * W))) /
          2 ^ (M * (2 * W)) = B M := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, zero_add]
      have hpow : 2 ^ r = 2 ^ (M * (2 * W)) * 2 ^ (r - M * (2 * W)) := by
        rw [← pow_add, Nat.add_sub_of_le hge]
      have htb : (∑ s ∈ Finset.range M, B s * 2 ^ (s * (2 * W)) +
        B M * 2 ^ (M * (2 * W))).testBit r =
          (B M).testBit (r - M * (2 * W)) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
          ← Nat.div_div_eq_div_mul, hdiv]
      rw [htb]
      by_cases hmid : r < (M + 1) * (2 * W)
      · have hq : r / (2 * W) = M := by
          apply Nat.div_eq_of_lt_le <;> nlinarith
        have hrem : r % (2 * W) = r - M * (2 * W) := by
          have := Nat.div_add_mod r (2 * W); rw [hq, mul_comm (2 * W) M] at this; omega
        rw [ite_eq_left (by omega), hq, hrem]
      · have hq : M + 1 ≤ r / (2 * W) := (Nat.le_div_iff_mul_le (by omega)).mpr (not_lt.mp hmid)
        rw [ite_eq_right (by omega)]
        have hge2 : 2 * W ≤ r - M * (2 * W) := by rw [Nat.succ_mul] at hmid; omega
        exact Nat.testBit_lt_two_pow
          ((hB M).trans_le (Nat.pow_le_pow_right (by omega) hge2))

theorem sum_range_blocks_eq (W L : ℕ) (a : ℕ) (ha : a < 2 ^ (L * W)) :
    a = ∑ q ∈ Finset.range L,
      (∑ j ∈ Finset.range W, (a.testBit (q * W + j)).toNat * 2 ^ j) * 2 ^ (q * W) := by
  have hbits : a = ∑ r ∈ Finset.range (L * W), (a.testBit r).toNat * 2 ^ r := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [testBit_sum_bits (L * W) (fun j => a.testBit j) r]
    by_cases hr : r < L * W
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr,
      Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp hr)))]
  refine hbits.trans ?_
  clear ha hbits
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, add_comm j (L * W)]

end Papers.arxiv_2605_23805
