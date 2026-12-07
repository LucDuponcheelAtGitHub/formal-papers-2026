module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trung Kim Nguyen, Tuyen Van Kieu, Khanh
   Van To, "SAT Encodings for Bandwidth Coloring: A Systematic Design Study", arXiv:2602.08423,
   https://arxiv.org/abs/2602.08423. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2602_08423.BaselineEncodings
public import Papers.arxiv_2602_08423.OrderEncodings
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Encoding Size Comparison (Proposition 4.1, Table 3)

This module formalizes Proposition 4.1 (`prop:encoding-size`, Table 3 `table:encoding-size`,
`main.tex:414-439`) of Nguyen, Kieu, and To, *SAT Encodings for Bandwidth Coloring: A Systematic
Design Study* (`arXiv:2602.08423`).

## Main definitions

* `Papers.arxiv_2602_08423.avgEdgeWeight`: the average edge weight `d̄ = (∑_{e ∈ E} d(e)) / |E|`
  (Table 1, `main.tex:134`).

## Main results

* `card_var1G`, `card_var1L`, `card_var2G`, `card_var2L`, `card_varPOP`, `card_varPOPH`,
  `card_varASS`: exact variable counts matching every row of Table 3.
* `length_encodeASS_SB_le_avgWeight`: average-weight clause-count bound for `ASS-S-B`
  (companion to `length_encode*` in `OrderEncodings.lean` and `BaselineEncodings.lean`).
* `proposition_encoding_size_comparison`: combined summary of Proposition 4.1 across all seven
  encodings in Table 3.
-/

public section

namespace Papers.arxiv_2602_08423

open Cslib.Logic.PL

/-! ### Exact Variable Counts (Table 3, `main.tex:420-433`) -/

/-- Exact variable count of `1G`: `(k - 1) * n`. -/
theorem card_var1G (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (Var1G V k) = (k - 1) * Fintype.card V := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- Exact variable count of `1L`: `(k - 1) * n`. -/
theorem card_var1L (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (Var1L V k) = (k - 1) * Fintype.card V := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- Exact variable count of `2G`: `2 * k * n`. -/
theorem card_var2G (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (Var2G V k) = 2 * k * Fintype.card V := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Exact variable count of `2L`: `2 * k * n`. -/
theorem card_var2L (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (Var2L V k) = 2 * k * Fintype.card V := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Exact variable count of `POP-S-B`: `(k - 1) * n`. -/
theorem card_varPOP (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (VarPOP V k) = (k - 1) * Fintype.card V :=
  card_var1G V k

/-- Exact variable count of `POPH-S-B`: `2 * k * n`. -/
theorem card_varPOPH (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (VarPOPH V k) = 2 * k * Fintype.card V :=
  card_var2G V k

/-- Exact variable count of `ASS-S-B`: `k * n`. -/
theorem card_varASS (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (VarASS V k) = k * Fintype.card V := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-! ### Average Edge Weight and Proposition 4.1 (`prop:encoding-size`) -/

/-- Average edge weight `d̄ = (∑_{e ∈ E} d(e)) / |E|` (Table 1, `main.tex:134`). -/
def avgEdgeWeight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) : ℚ :=
  (∑ e ∈ G.edgeFinset, (d e : ℚ)) / G.edgeFinset.card

/-- Clause bound for `ASS-S-B` expressed directly in terms of `m = |E|` and the average edge weight
`d̄` (`main.tex:427`): `n + 2 * k * m * (2 * d̄ - 1)`. -/
theorem length_encodeASS_SB_le_avgWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ)
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v))
    (hE : G.edgeFinset.Nonempty) (k : ℕ) :
    ((encodeASSSB G d k).length : ℚ) ≤
      Fintype.card V + 2 * k * G.edgeFinset.card * (2 * avgEdgeWeight G d - 1) := by
  have hnat := length_encodeASS_SB_le G d hd k
  have hq : ((encodeASSSB G d k).length : ℚ) ≤
      (Fintype.card V : ℚ) + 2 * (k : ℚ) * ∑ e ∈ G.edgeFinset, ((2 * d e - 1 : ℕ) : ℚ) := by
    have hq' : ((encodeASSSB G d k).length : ℚ) ≤
        ((Fintype.card V + 2 * k * ∑ e ∈ G.edgeFinset, (2 * d e - 1) : ℕ) : ℚ) :=
      Nat.cast_le.2 hnat
    push_cast at hq'
    exact hq'
  have hcard : (G.edgeFinset.card : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hE.card_pos.ne'
  have hsum : ∑ e ∈ G.edgeFinset, ((2 * d e - 1 : ℕ) : ℚ) =
      G.edgeFinset.card * (2 * avgEdgeWeight G d - 1) := by
    have hcast : ∀ e ∈ G.edgeFinset, ((2 * d e - 1 : ℕ) : ℚ) = 2 * (d e : ℚ) - 1 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hpos : 1 ≤ d s(u, v) := hd (SimpleGraph.mem_edgeFinset.1 he)
        have hle : 1 ≤ 2 * d s(u, v) := by omega
        rw [Nat.cast_sub hle]
        push_cast
        rfl
    rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_one, avgEdgeWeight]
    field_simp [hcard]
  rw [hsum] at hq
  calc ((encodeASSSB G d k).length : ℚ)
      ≤ Fintype.card V + 2 * k * (G.edgeFinset.card * (2 * avgEdgeWeight G d - 1)) := hq
    _ = Fintype.card V + 2 * k * G.edgeFinset.card * (2 * avgEdgeWeight G d - 1) := by ring

/-- **Proposition 4.1 (`prop:encoding-size`, Table 3, `main.tex:414-439`)**: combined variable-count
equalities and weight-independent / weight-dependent clause-count bounds across all seven encodings
in Table 3 (`POP-S-B`, `POPH-S-B`, `ASS-S-B`, `1G`, `1L`, `2G`, `2L`). -/
theorem proposition_encoding_size_comparison {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ)
    (hd : ∀ ⦃u v : V⦄, G.Adj u v → 1 ≤ d s(u, v))
    (hE : G.edgeFinset.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Var1G V k) = (k - 1) * Fintype.card V ∧
    Fintype.card (Var1L V k) = (k - 1) * Fintype.card V ∧
    Fintype.card (Var2G V k) = 2 * k * Fintype.card V ∧
    Fintype.card (Var2L V k) = 2 * k * Fintype.card V ∧
    Fintype.card (VarPOP V k) = (k - 1) * Fintype.card V ∧
    Fintype.card (VarPOPH V k) = 2 * k * Fintype.card V ∧
    Fintype.card (VarASS V k) = k * Fintype.card V ∧
    (encode1G G d k).length ≤ 2 * k * (Fintype.card V + G.edgeFinset.card) ∧
    (encode1L G d k).length ≤ 2 * k * (Fintype.card V + G.edgeFinset.card) ∧
    (encode2G G d k).length ≤ 4 * k * (Fintype.card V + G.edgeFinset.card) ∧
    (encode2L G d k).length ≤ 4 * k * (Fintype.card V + G.edgeFinset.card) ∧
    (encodePOPSB G d k).length ≤ 2 * k * (Fintype.card V + G.edgeFinset.card) ∧
    (encodePOPHSB G d k).length ≤ 4 * k * (Fintype.card V + G.edgeFinset.card) ∧
    ((encodeASSSB G d k).length : ℚ) ≤
      Fintype.card V + 2 * k * G.edgeFinset.card * (2 * avgEdgeWeight G d - 1) :=
  ⟨card_var1G V k, card_var1L V k, card_var2G V k, card_var2L V k,
   card_varPOP V k, card_varPOPH V k, card_varASS V k,
   length_encode1G_le G d hk, length_encode1L_le G d hk,
   length_encode2G_le G d hk, length_encode2L_le G d hk,
   length_encodePOP_SB_le G d hk, length_encodePOPH_SB_le G d hk,
   length_encodeASS_SB_le_avgWeight G d hd hE k⟩

end Papers.arxiv_2602_08423
