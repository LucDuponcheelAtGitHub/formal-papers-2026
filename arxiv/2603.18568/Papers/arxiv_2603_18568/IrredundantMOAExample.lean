module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, Ferruh
   Özbudak, "Some structural properties of mixed orthogonal arrays and their irredundancy",
   arXiv:2603.18568 (v1), https://arxiv.org/abs/2603.18568. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18568.IrredundantMOA
public import Papers.arxiv_2603_18568.MixedOrthogonalArrayExamples

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Section 6 Worked Examples for Irredundant Mixed Orthogonal Arrays

This module formalizes the concrete Section 6 worked examples of Maryam Bajalan, Peter
Boyvalenkov, and Ferruh Özbudak, *Some structural properties of mixed orthogonal arrays and their
irredundancy* (`arXiv:2603.18568v1`), under standard Lean axioms.

## Main declarations

* `exampleE1_isIrredundantMOA`, `exampleE1_satisfies_extreme_cases`: verification that `exampleE1`
  is an irredundant MOA of strength `2` and satisfies all hypotheses of Theorem 6.6
  (`isIrMOAMDS_iff_minIndex_eq_one_of_half_strength`).
* `exampleSec6BlockSizes`, `exampleSec6CoordEquiv`, `exampleSec6GFin`, `exampleSec6HFin`,
  `exampleSec6G`, `exampleSec6H`, `exampleSec6Code`, `exampleSec6H_mul_transpose_G_eq_zero`,
  `exampleSec6Code_eq_checkedBy_H`, `finrank_exampleSec6Code`, `piMinDist_exampleSec6Code`,
  `piMinDist_exampleSec6Code_euclideanDual`, `exampleSec6_isLinearIrMOA`,
  `natCard_exampleSec6_rho_symm_map`, `exampleSec6_subarrayIndex`: the Section 6 worked example
  (`q = 2`, `\pi = [2]^4[1]^2`, `d_\pi(C) = 4`, `d_\pi(C^\perp) = 3`) yielding an `𝔽_2`-linear
  `IrMOA(16, 6, (2^2)^4 2^2, 2)` with explicit subset indices `λ_{i,j} ∈ {1, 2, 4}`.

## Source correspondence

* Example 6.3 (referencing Example 3.2): `exampleE1_isIrredundantMOA`,
  `exampleE1_satisfies_extreme_cases`.
* Example 6.10: `exampleSec6BlockSizes`, `exampleSec6CoordEquiv`, `exampleSec6GFin`,
  `exampleSec6HFin`, `exampleSec6G`, `exampleSec6H`, `exampleSec6Code`,
  `exampleSec6H_mul_transpose_G_eq_zero`, `exampleSec6Code_eq_checkedBy_H`,
  `finrank_exampleSec6Code`, `piMinDist_exampleSec6Code`,
  `piMinDist_exampleSec6Code_euclideanDual`, `exampleSec6_isLinearIrMOA`,
  `natCard_exampleSec6_rho_symm_map`, `exampleSec6_subarrayIndex`.
-/

public section

namespace Papers.arxiv_2603_18568

open Finset Matrix Submodule TauCeti
open scoped Papers.arxiv_2603_18568

/-! ### Section 6 Example Referencing Example 3.2 -/

/-- **Example 6.3 (referencing Example 3.2)**: the `MOA(8, 5, (2^2, 2, 2, 2, 2), 2)` array
`exampleE1` is an irredundant MOA of strength `2`. -/
theorem exampleE1_isIrredundantMOA : IsIrredundantMOA exampleE1 2 := by
  have hinj : Function.Injective exampleE1 := by
    have htab_inj : ∀ r₁ r₂ : Fin 8, (∀ j : Fin 5, tableE1 r₁ j = tableE1 r₂ j) → r₁ = r₂ := by
      decide
    intro r₁ r₂ h
    refine htab_inj r₁ r₂ fun j ↦ ?_
    have hj := congrFun h j
    change (mixedAlphaEquivFin 4 j).symm (tableE1 r₁ j) =
      (mixedAlphaEquivFin 4 j).symm (tableE1 r₂ j) at hj
    exact (mixedAlphaEquivFin 4 j).symm.injective hj
  rw [isIrredundantMOA_iff_succ_le_minHammingDist hinj (by decide) exampleE1_isMOA (by decide),
    exampleE1_minHammingDist]

/-- Non-vacuity witness for Theorem 6.6
(`isIrMOAMDS_iff_minIndex_eq_one_of_half_strength`): `exampleE1` satisfies all hypotheses with
`s = 5`, `t = 2`, `q = 2`, and `n = ![2, 1, 1, 1, 1]`, yielding the MDS equivalence
`IsMOAMDS exampleE1 ↔ minIndex exampleE1 2 = 1`. -/
theorem exampleE1_satisfies_extreme_cases :
    let n : Fin 5 → ℕ := fun j ↦ if j = 0 then 2 else 1
    IsIrredundantMOA exampleE1 2 ∧
      2 ≤ (2 : ℕ) ∧
      Antitone n ∧
      (∀ j : Fin 5, 1 ≤ n j) ∧
      (∀ j : Fin 5, Fintype.card (mixedAlphabet 4 j) = 2 ^ n j) ∧
      (2 : ℕ) = 5 / 2 ∧
      (5 = 2 * 2 + 1 →
        ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ 2 ≤ j.1), n j =
          ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i.1 < 2), n i) ∧
      (IsMOAMDS exampleE1 ↔ minIndex exampleE1 2 = 1) := by
  intro n
  have hanti : Antitone n := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [n]
  have hpos : ∀ j : Fin 5, 1 ≤ n j := fun j ↦ by
    fin_cases j <;> decide
  have hcard : ∀ j : Fin 5, Fintype.card (mixedAlphabet 4 j) = 2 ^ n j := fun j ↦ by
    rw [Fintype.card_congr (mixedAlphaEquivFin 4 j), Fintype.card_fin]
    fin_cases j <;> decide
  have hodd : 5 = 2 * 2 + 1 →
      ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ 2 ≤ j.1), n j =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i.1 < 2), n i := by
    intro _
    decide
  exact ⟨exampleE1_isIrredundantMOA, le_rfl, hanti, hpos, hcard, rfl, hodd,
    isIrMOAMDS_iff_minIndex_eq_one_of_half_strength exampleE1_isIrredundantMOA le_rfl n
      hanti hpos hcard rfl hodd⟩

/-! ### Concrete Section 6 Worked Example (`q = 2, \pi = [2]^4[1]^2`) -/

/-- Block-size sequence `[2, 2, 2, 2, 1, 1]` corresponding to the partition `\pi = [2]^4[1]^2` of
`n = 10` into `s = 6` blocks in the Section 6 worked example. -/
def exampleSec6BlockSizes : Fin 6 → ℕ := ![2, 2, 2, 2, 1, 1]

/-- Coordinate equivalence identifying `BlockCoord exampleSec6BlockSizes` with `Fin 10`. -/
def exampleSec6CoordEquiv : BlockCoord exampleSec6BlockSizes ≃ Fin 10 where
  toFun p := match p.1.1, p.2.1 with
    | 0, 0 => 0 | 0, _ => 1
    | 1, 0 => 2 | 1, _ => 3
    | 2, 0 => 4 | 2, _ => 5
    | 3, 0 => 6 | 3, _ => 7
    | 4, _ => 8
    | _, _ => 9
  invFun k := match k.1 with
    | 0 => ⟨0, ⟨0, by decide⟩⟩ | 1 => ⟨0, ⟨1, by decide⟩⟩
    | 2 => ⟨1, ⟨0, by decide⟩⟩ | 3 => ⟨1, ⟨1, by decide⟩⟩
    | 4 => ⟨2, ⟨0, by decide⟩⟩ | 5 => ⟨2, ⟨1, by decide⟩⟩
    | 6 => ⟨3, ⟨0, by decide⟩⟩ | 7 => ⟨3, ⟨1, by decide⟩⟩
    | 8 => ⟨4, ⟨0, by decide⟩⟩
    | _ => ⟨5, ⟨0, by decide⟩⟩
  left_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Flat `4 × 10` generator matrix over `Fin 10` for the Section 6 worked example. -/
def exampleSec6GFin : Matrix (Fin 4) (Fin 10) (ZMod 2) :=
  Matrix.of fun r k ↦ match r with
    | 0 => ![0, 0, 1, 1, 0, 1, 0, 1, 1, 1] k
    | 1 => ![0, 1, 0, 0, 0, 1, 1, 1, 1, 0] k
    | 2 => ![1, 0, 0, 1, 0, 1, 1, 0, 0, 0] k
    | 3 => ![0, 0, 0, 1, 1, 1, 1, 1, 0, 1] k

/-- Flat `6 × 10` parity-check matrix over `Fin 10` for the Section 6 worked example. -/
def exampleSec6HFin : Matrix (Fin 6) (Fin 10) (ZMod 2) :=
  Matrix.of fun r k ↦ match r with
    | 0 => ![1, 0, 1, 1, 1, 0, 0, 0, 0, 0] k
    | 1 => ![0, 1, 0, 1, 0, 1, 0, 0, 0, 0] k
    | 2 => ![0, 1, 1, 1, 0, 0, 1, 0, 0, 0] k
    | 3 => ![1, 1, 0, 1, 0, 0, 0, 1, 0, 0] k
    | 4 => ![0, 1, 1, 0, 0, 0, 0, 0, 1, 0] k
    | 5 => ![1, 0, 0, 1, 0, 0, 0, 0, 0, 1] k

/-- The `4 × 10` binary generator matrix `G` from the Section 6 worked example. -/
def exampleSec6G : Matrix (Fin 4) (BlockCoord exampleSec6BlockSizes) (ZMod 2) :=
  Matrix.of fun r p ↦ exampleSec6GFin r (exampleSec6CoordEquiv p)

/-- The `6 × 10` binary parity-check matrix `H` from the Section 6 worked example. -/
def exampleSec6H : Matrix (Fin 6) (BlockCoord exampleSec6BlockSizes) (ZMod 2) :=
  Matrix.of fun r p ↦ exampleSec6HFin r (exampleSec6CoordEquiv p)

/-- The `[10, 4]` binary linear error-block code generated by `exampleSec6G`. -/
def exampleSec6Code : LinearCode (ZMod 2) (BlockCoord exampleSec6BlockSizes) :=
  exampleSec6G.generatedBy

private lemma exampleSec6HFin_mul_transpose_GFin : exampleSec6HFin * exampleSec6GFinᵀ = 0 := by
  decide

/-- Orthogonality relation `H * Gᵀ = 0` for the Section 6 generator and parity-check matrices. -/
theorem exampleSec6H_mul_transpose_G_eq_zero : exampleSec6H * exampleSec6Gᵀ = 0 := by
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, exampleSec6H,
    exampleSec6G, Matrix.of_apply]
  rw [Fintype.sum_equiv exampleSec6CoordEquiv
    (fun p ↦ exampleSec6HFin r₁ (exampleSec6CoordEquiv p) *
      exampleSec6GFin r₂ (exampleSec6CoordEquiv p))
    (fun k ↦ exampleSec6HFin r₁ k * exampleSec6GFin r₂ k) (fun _ ↦ rfl)]
  exact congrFun (congrFun exampleSec6HFin_mul_transpose_GFin r₁) r₂

private lemma linearIndependent_exampleSec6G_row : LinearIndependent (ZMod 2) exampleSec6G.row := by
  rw [Fintype.linearIndependent_iff]
  have hfin : ∀ g : Fin 4 → ZMod 2,
      (∑ r : Fin 4, g r • exampleSec6GFin.row r) = 0 → ∀ i : Fin 4, g i = 0 := by
    decide
  intro g hsum i
  refine hfin g ?_ i
  ext k
  have hk := congrFun hsum (exampleSec6CoordEquiv.symm k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
    exampleSec6G, Matrix.of_apply, exampleSec6CoordEquiv.apply_symm_apply] at hk ⊢
  exact hk

private lemma linearIndependent_exampleSec6H_row : LinearIndependent (ZMod 2) exampleSec6H.row := by
  rw [Fintype.linearIndependent_iff]
  have hfin : ∀ g : Fin 6 → ZMod 2,
      (∑ r : Fin 6, g r • exampleSec6HFin.row r) = 0 → ∀ i : Fin 6, g i = 0 := by
    decide
  intro g hsum i
  refine hfin g ?_ i
  ext k
  have hk := congrFun hsum (exampleSec6CoordEquiv.symm k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
    exampleSec6H, Matrix.of_apply, exampleSec6CoordEquiv.apply_symm_apply] at hk ⊢
  exact hk

/-- The code generated by `exampleSec6G` equals the code checked by `exampleSec6H`. -/
theorem exampleSec6Code_eq_checkedBy_H : exampleSec6Code = exampleSec6H.checkedBy := by
  have hle : exampleSec6Code ≤ exampleSec6H.checkedBy :=
    Matrix.generatedBy_le_checkedBy_iff.mpr exampleSec6H_mul_transpose_G_eq_zero
  have hrankG : exampleSec6G.rank = 4 := by
    rw [Matrix.rank_eq_finrank_span_row,
      finrank_span_eq_card linearIndependent_exampleSec6G_row, Fintype.card_fin]
  have hrankH : exampleSec6H.rank = 6 := by
    rw [Matrix.rank_eq_finrank_span_row,
      finrank_span_eq_card linearIndependent_exampleSec6H_row, Fintype.card_fin]
  have hfin_ge : Module.finrank (ZMod 2) exampleSec6H.checkedBy ≤
      Module.finrank (ZMod 2) exampleSec6Code := by
    rw [Matrix.finrank_checkedBy, exampleSec6Code, Matrix.finrank_generatedBy, hrankG, hrankH,
      card_blockCoord]
    decide
  exact Submodule.eq_of_le_of_finrank_le hle hfin_ge

/-- The Section 6 example code has `𝔽_2`-dimension `4`. -/
theorem finrank_exampleSec6Code : Module.finrank (ZMod 2) exampleSec6Code = 4 := by
  rw [exampleSec6Code, Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_row,
    finrank_span_eq_card linearIndependent_exampleSec6G_row, Fintype.card_fin]

private lemma exampleSec6Code_euclideanDual_eq :
    exampleSec6Code.euclideanDual = exampleSec6H.generatedBy := by
  rw [exampleSec6Code_eq_checkedBy_H, Matrix.checkedBy_eq_euclideanDual_generatedBy,
    Submodule.euclideanDual_euclideanDual]

private def blockWeightFin10 (v : Fin 10 → ZMod 2) : ℕ :=
  (if v 0 ≠ 0 ∨ v 1 ≠ 0 then 1 else 0) +
  (if v 2 ≠ 0 ∨ v 3 ≠ 0 then 1 else 0) +
  (if v 4 ≠ 0 ∨ v 5 ≠ 0 then 1 else 0) +
  (if v 6 ≠ 0 ∨ v 7 ≠ 0 then 1 else 0) +
  (if v 8 ≠ 0 then 1 else 0) +
  (if v 9 ≠ 0 then 1 else 0)

private lemma block_two_ne_zero_iff (u : BlockCoord exampleSec6BlockSizes → ZMod 2)
    (i : Fin 6) (hi : exampleSec6BlockSizes i = 2) :
    ((fun j : Fin (exampleSec6BlockSizes i) ↦ u ⟨i, j⟩) ≠ 0) ↔
      u ⟨i, ⟨0, by omega⟩⟩ ≠ 0 ∨ u ⟨i, ⟨1, by omega⟩⟩ ≠ 0 := by
  let j₀ : Fin (exampleSec6BlockSizes i) := ⟨0, by omega⟩
  let j₁ : Fin (exampleSec6BlockSizes i) := ⟨1, by omega⟩
  rw [ne_eq, funext_iff, not_forall]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hlt : j.1 < 2 := hi ▸ j.2
    have h01 : j.1 = 0 ∨ j.1 = 1 := by omega
    rcases h01 with h0 | h1
    · have hj0 : j = j₀ := Fin.ext h0
      subst hj0
      exact Or.inl hj
    · have hj1 : j = j₁ := Fin.ext h1
      subst hj1
      exact Or.inr hj
  · rcases h with h0 | h1
    · exact ⟨j₀, h0⟩
    · exact ⟨j₁, h1⟩

private lemma block_one_ne_zero_iff (u : BlockCoord exampleSec6BlockSizes → ZMod 2)
    (i : Fin 6) (hi : exampleSec6BlockSizes i = 1) :
    ((fun j : Fin (exampleSec6BlockSizes i) ↦ u ⟨i, j⟩) ≠ 0) ↔
      u ⟨i, ⟨0, by omega⟩⟩ ≠ 0 := by
  let j₀ : Fin (exampleSec6BlockSizes i) := ⟨0, by omega⟩
  rw [ne_eq, funext_iff, not_forall]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ⟨j₀, h⟩⟩
  have hlt : j.1 < 1 := hi ▸ j.2
  have hj0 : j = j₀ := Fin.ext (by omega)
  subst hj0
  exact hj

private lemma piWeight_eq_blockWeightFin10 (u : BlockCoord exampleSec6BlockSizes → ZMod 2) :
    piWeight exampleSec6BlockSizes u = blockWeightFin10 (u ∘ exampleSec6CoordEquiv.symm) := by
  rw [piWeight_eq_card]
  have hfilt :
      (Finset.univ.filter
        (fun i : Fin 6 ↦ (fun j : Fin (exampleSec6BlockSizes i) ↦ u ⟨i, j⟩) ≠ 0)).card =
      ∑ i : Fin 6, if (fun j : Fin (exampleSec6BlockSizes i) ↦ u ⟨i, j⟩) ≠ 0 then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hfilt, Fin.sum_univ_six, blockWeightFin10]
  have hb0 := block_two_ne_zero_iff u 0 rfl
  have hb1 := block_two_ne_zero_iff u 1 rfl
  have hb2 := block_two_ne_zero_iff u 2 rfl
  have hb3 := block_two_ne_zero_iff u 3 rfl
  have hb4 := block_one_ne_zero_iff u 4 rfl
  have hb5 := block_one_ne_zero_iff u 5 rfl
  simp only [hb0, hb1, hb2, hb3, hb4, hb5]
  rfl

/-- The Section 6 example code has minimum `\pi`-distance `d_\pi(C) = 4`. -/
theorem piMinDist_exampleSec6Code : piMinDist exampleSec6BlockSizes exampleSec6Code = 4 := by
  have hne : exampleSec6Code ≠ ⊥ := by
    intro hbot
    have hfin := finrank_exampleSec6Code
    rw [hbot, finrank_bot] at hfin
    omega
  apply le_antisymm
  · have hmem : exampleSec6G.row 2 ∈ exampleSec6Code := Matrix.row_mem_generatedBy exampleSec6G 2
    have hrow_ne : exampleSec6G.row 2 ≠ 0 := by
      intro h0
      have hval : exampleSec6G.row 2 (exampleSec6CoordEquiv.symm 0) = 0 := congrFun h0 _
      simp only [exampleSec6G, Matrix.row_apply, Matrix.of_apply,
        exampleSec6CoordEquiv.apply_symm_apply] at hval
      revert hval
      decide
    have hwt : piWeight exampleSec6BlockSizes (exampleSec6G.row 2) = 4 := by
      rw [piWeight_eq_blockWeightFin10]
      have hrow2 : exampleSec6G.row 2 ∘ exampleSec6CoordEquiv.symm = exampleSec6GFin.row 2 := by
        ext k
        simp [exampleSec6G]
      rw [hrow2]
      decide
    exact (piMinDist_le exampleSec6BlockSizes hmem hrow_ne).trans_eq hwt
  · rw [le_piMinDist_iff exampleSec6BlockSizes hne]
    intro u hu hu0
    rcases Matrix.mem_generatedBy_iff.mp hu with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun h ↦ hu0 (by simp [h])
    rw [piWeight_eq_blockWeightFin10]
    have hcomp : (a ᵥ* exampleSec6G) ∘ exampleSec6CoordEquiv.symm = a ᵥ* exampleSec6GFin := by
      ext k
      simp only [Function.comp_apply, Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
        exampleSec6G, Matrix.of_apply, exampleSec6CoordEquiv.apply_symm_apply]
    rw [hcomp]
    have hcheck : ∀ b : Fin 4 → ZMod 2, b ≠ 0 → 4 ≤ blockWeightFin10 (b ᵥ* exampleSec6GFin) := by
      decide
    exact hcheck a ha0

/-- The Euclidean dual of the Section 6 example code has minimum `\pi`-distance
`d_\pi(C^\perp) = 3`. -/
theorem piMinDist_exampleSec6Code_euclideanDual :
    piMinDist exampleSec6BlockSizes exampleSec6Code.euclideanDual = 3 := by
  have hne : exampleSec6Code.euclideanDual ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_euclideanDual exampleSec6Code
    rw [finrank_exampleSec6Code, hbot, finrank_bot, card_blockCoord] at hsum
    revert hsum
    decide
  apply le_antisymm
  · have hmem : exampleSec6H.row 0 ∈ exampleSec6Code.euclideanDual := by
      rw [exampleSec6Code_euclideanDual_eq]
      exact Matrix.row_mem_generatedBy exampleSec6H 0
    have hrow_ne : exampleSec6H.row 0 ≠ 0 := by
      intro h0
      have hval : exampleSec6H.row 0 (exampleSec6CoordEquiv.symm 0) = 0 := congrFun h0 _
      simp only [exampleSec6H, Matrix.row_apply, Matrix.of_apply,
        exampleSec6CoordEquiv.apply_symm_apply] at hval
      revert hval
      decide
    have hwt : piWeight exampleSec6BlockSizes (exampleSec6H.row 0) = 3 := by
      rw [piWeight_eq_blockWeightFin10]
      have hrow0 : exampleSec6H.row 0 ∘ exampleSec6CoordEquiv.symm = exampleSec6HFin.row 0 := by
        ext k
        simp [exampleSec6H]
      rw [hrow0]
      decide
    exact (piMinDist_le exampleSec6BlockSizes hmem hrow_ne).trans_eq hwt
  · rw [le_piMinDist_iff exampleSec6BlockSizes hne]
    intro u hu hu0
    rw [exampleSec6Code_euclideanDual_eq] at hu
    rcases Matrix.mem_generatedBy_iff.mp hu with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := fun h ↦ hu0 (by simp [h])
    rw [piWeight_eq_blockWeightFin10]
    have hcomp : (a ᵥ* exampleSec6H) ∘ exampleSec6CoordEquiv.symm = a ᵥ* exampleSec6HFin := by
      ext k
      simp only [Function.comp_apply, Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
        exampleSec6H, Matrix.of_apply, exampleSec6CoordEquiv.apply_symm_apply]
    rw [hcomp]
    have hcheck : ∀ b : Fin 6 → ZMod 2, b ≠ 0 → 3 ≤ blockWeightFin10 (b ᵥ* exampleSec6HFin) := by
      decide
    exact hcheck a ha0

/-- **Section 6 Worked Example**: for any family of `𝔽_2`-bases `b` of block extensions `E i` of
degrees `[2, 2, 2, 2, 1, 1]`, the preimage `exampleSec6Code.map (rho b).symm.toLinearMap` is an
`𝔽_2`-linear irredundant mixed orthogonal array of strength `2`. -/
theorem exampleSec6_isLinearIrMOA {E : Fin 6 → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra (ZMod 2) (E i)]
    (b : ∀ i : Fin 6, Module.Basis (Fin (exampleSec6BlockSizes i)) (ZMod 2) (E i)) :
    IsLinearIrMOA (ZMod 2) (exampleSec6Code.map (rho b).symm.toLinearMap) 2 := by
  classical
  have hne : exampleSec6Code ≠ ⊥ := by
    intro hbot
    have hfin := finrank_exampleSec6Code
    rw [hbot, finrank_bot] at hfin
    omega
  have htop : exampleSec6Code ≠ ⊤ := by
    intro htop
    have hfin := finrank_exampleSec6Code
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, card_blockCoord] at hfin
    revert hfin
    decide
  have hiff := isLinearIrMOA_rho_symm_map_iff b hne htop
  rw [piMinDist_exampleSec6Code_euclideanDual, piMinDist_exampleSec6Code] at hiff
  exact hiff.mpr (by decide)

/-- **Section 6 Worked Example (row count)**: the preimage
`exampleSec6Code.map (rho b).symm.toLinearMap` has cardinality `16`. -/
theorem natCard_exampleSec6_rho_symm_map {E : Fin 6 → Type*}
    [∀ i, Field (E i)] [∀ i, Algebra (ZMod 2) (E i)]
    (b : ∀ i : Fin 6, Module.Basis (Fin (exampleSec6BlockSizes i)) (ZMod 2) (E i)) :
    Nat.card (exampleSec6Code.map (rho b).symm.toLinearMap) = 16 := by
  rw [natCard_rho_symm_map b exampleSec6Code, finrank_exampleSec6Code, ZMod.card]
  norm_num

/-- **Section 6 Worked Example (subset indices)**: for any selection of two distinct columns
`cols : Fin 2 ↪ Fin 6`, the subset index `λ_{i, j}` of
`exampleSec6Code.map (rho b).symm.toLinearMap` equals `1` if both columns are in `{0, 1, 2, 3}`,
`4` if both are in `{4, 5}`, and `2` otherwise. -/
theorem exampleSec6_subarrayIndex {E : Fin 6 → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, Algebra (ZMod 2) (E i)]
    (b : ∀ i : Fin 6, Module.Basis (Fin (exampleSec6BlockSizes i)) (ZMod 2) (E i))
    (cols : Fin 2 ↪ Fin 6) :
    @subarrayIndex (exampleSec6Code.map (rho b).symm.toLinearMap) (Fintype.ofFinite _) 6 E _
      (fun c ↦ (c : ∀ i : Fin 6, E i)) 2 cols =
      if (cols 0).1 < 4 ∧ (cols 1).1 < 4 then 1
      else if 4 ≤ (cols 0).1 ∧ 4 ≤ (cols 1).1 then 4
      else 2 := by
  have hcardE : ∀ i : Fin 6, Fintype.card (E i) = 2 ^ exampleSec6BlockSizes i := fun i ↦ by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := E i),
      Module.finrank_eq_card_basis (b i), Fintype.card_fin, ZMod.card]
  let instFinC : Fintype (exampleSec6Code.map (rho b).symm.toLinearMap) := Fintype.ofFinite _
  rw [@subarrayIndex_def _ instFinC _ _ _ _ _ cols,
    ← @Nat.card_eq_fintype_card _ instFinC,
    natCard_exampleSec6_rho_symm_map b, Fin.prod_univ_two, hcardE, hcardE]
  generalize cols 0 = c₀
  generalize cols 1 = c₁
  fin_cases c₀ <;> fin_cases c₁ <;> decide

/-- Concrete non-vacuity witness for the Section 6 worked example (`exampleSec6_isLinearIrMOA`,
`natCard_exampleSec6_rho_symm_map`, `exampleSec6_subarrayIndex`) instantiated over `𝔽_4^4 × 𝔽_2^2`.
-/
theorem exampleSec6_concrete_witness :
    ∃ (E : Fin 6 → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Fintype (E i))
      (_ : ∀ i, Algebra (ZMod 2) (E i))
      (b : ∀ i : Fin 6, Module.Basis (Fin (exampleSec6BlockSizes i)) (ZMod 2) (E i)),
      IsLinearIrMOA (ZMod 2) (exampleSec6Code.map (rho b).symm.toLinearMap) 2 ∧
        Nat.card (exampleSec6Code.map (rho b).symm.toLinearMap) = 16 ∧
        ∀ cols : Fin 2 ↪ Fin 6,
          @subarrayIndex (exampleSec6Code.map (rho b).symm.toLinearMap) (Fintype.ofFinite _) 6 E _
            (fun c ↦ (c : ∀ i : Fin 6, E i)) 2 cols =
            if (cols 0).1 < 4 ∧ (cols 1).1 < 4 then 1
            else if 4 ≤ (cols 0).1 ∧ 4 ≤ (cols 1).1 then 4
            else 2 := by
  have h1_li : LinearIndependent (ZMod 2) ![(1 : ZMod 2)] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha k
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    simpa using ha
  let b1 : Module.Basis (Fin 1) (ZMod 2) (ZMod 2) :=
    basisOfLinearIndependentOfCardEqFinrank (b := ![(1 : ZMod 2)]) h1_li
      (by simp [Module.finrank_self])
  have hex : ∀ i : Fin 6, ∃ (Ki : Type) (_ : Field Ki) (_ : Fintype Ki)
      (_ : Algebra (ZMod 2) Ki),
      Nonempty (Module.Basis (Fin (exampleSec6BlockSizes i)) (ZMod 2) Ki) := by
    intro i
    fin_cases i <;> dsimp only
    · exact ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, inferInstance,
        ⟨gf4SelfDualBasis gf4Alpha gf4Alpha_ne_zero gf4Alpha_ne_one⟩⟩
    · exact ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, inferInstance,
        ⟨gf4SelfDualBasis gf4Alpha gf4Alpha_ne_zero gf4Alpha_ne_one⟩⟩
    · exact ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, inferInstance,
        ⟨gf4SelfDualBasis gf4Alpha gf4Alpha_ne_zero gf4Alpha_ne_one⟩⟩
    · exact ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, inferInstance,
        ⟨gf4SelfDualBasis gf4Alpha gf4Alpha_ne_zero gf4Alpha_ne_one⟩⟩
    · exact ⟨ZMod 2, inferInstance, inferInstance, inferInstance, ⟨b1⟩⟩
    · exact ⟨ZMod 2, inferInstance, inferInstance, inferInstance, ⟨b1⟩⟩
  choose E instF instFin instAlg hb using hex
  let b : ∀ i : Fin 6, Module.Basis (Fin (exampleSec6BlockSizes i)) (ZMod 2) (E i) :=
    fun i ↦ Classical.choice (hb i)
  exact ⟨E, instF, instFin, instAlg, b,
    exampleSec6_isLinearIrMOA b, natCard_exampleSec6_rho_symm_map b,
    exampleSec6_subarrayIndex b⟩

end Papers.arxiv_2603_18568
