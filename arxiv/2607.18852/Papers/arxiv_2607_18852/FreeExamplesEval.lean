module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kowalski, Katarzyna Słomczyńska,
   "A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
   semilattices", arXiv:2607.18852v1, https://arxiv.org/abs/2607.18852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18852.Defs
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.LayerPoset
public import Papers.arxiv_2607_18852.LayerPosetZero
public import Papers.arxiv_2607_18852.FreeHilbertAlgebras
public import Papers.arxiv_2607_18852.FreeBrouwerianAndBounds
public import Papers.arxiv_2607_18852.AppendixAlgorithms
public import Papers.arxiv_2607_18852.FreeExamples

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Free Algebra Pictorial and Enumerative Examples (`arXiv:2607.18852v1`, Section 8)

Formalizes the Section 8 pictorial and enumerative examples (`ex:free-Hi2`, `fig:P2(2)`,
`fig:P3(3)`, `fig:Po3(2)`) from Kowalski and Słomczyńska, *A generic construction of free algebras
in varieties of Hilbert algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical
`Mathlib` and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `ex_free_Hi2_poset_structure`, `ex_free_Hi2`: `|Cm(F_Hi(2))| = 5`,
  `|Cm(F_Br(2))| = 5`, layers `3 + 2`, exact poset edges of `P_1(2) ∪ P_2(2)`,
  `|S(x_0)| = |S(x_1)| = 3`, `|S(x_0) ∩ S(x_1)| = 1`, `|F_Hi(2)| = 14`, and
  `|F_Br(2)| = 18` (`ex:free-Hi2`, `fig:P2(2)`).
- `ex_free_Hi3_poset_layers`, `ex_free_Hi3_S_intersections`, `ex_free_Hi3_card`,
  `ex_free_Br3_card`: `|Cm(F_Hi(3))| = |Cm(F_Br(3))| = 61`, layers `7 + 24 + 30`, `|S(x_i)| = 23`,
  pairwise intersection `3`, triple intersection `1`, `|F_Hi(3)| = 25165802`, and
  `|F_Br(3)| = 623662965552330` (`fig:P3(3)`).
- `ex_free_Ho2_poset_layers`, `ex_free_Ho2`: `|Cm(F_Ho(2))| = |Cm(F_Bo(2))| = 15`, layers
  `4 + 7 + 4`, and explicit upset isomorphism into `Cm(F_Hi(3))` (`fig:Po3(2)`).

## Source correspondence

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`), Section 8: Examples `ex:free-Hi2` (`fig:P2(2)`), `fig:P3(3)`, and
`fig:Po3(2)`.
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

/-! ### 3. Section 8 Examples (`ex:free-Hi2`, `fig:P2(2)`, `fig:P3(3)`, `fig:Po3(2)`) -/

section Section8Examples

private def hi2U0 : AlgPosetHi 2 := ⟨.inr (∅, {{0}}), by decide⟩
private def hi2U1 : AlgPosetHi 2 := ⟨.inl {0}, by decide⟩
private def hi2U2 : AlgPosetHi 2 := ⟨.inr (∅, {{1}}), by decide⟩
private def hi2U3 : AlgPosetHi 2 := ⟨.inl {1}, by decide⟩
private def hi2U4 : AlgPosetHi 2 := ⟨.inl ∅, by decide⟩

/-- **Example `ex:free-Hi2` / Figure `fig:P2(2)` (poset structure)**: `AlgPosetHi 2` has `5`
elements (`3` in layer `1` and `2` in layer `2`), Hasse edges `u₀ < u₁` and `u₂ < u₃` with
isolated maximal element `u₄`, `S(x₀) = {u₀, u₃, u₄}` (`|S(x₀)| = 3`),
`S(x₁) = {u₁, u₂, u₄}` (`|S(x₁)| = 3`), and `S(x₀) ∩ S(x₁) = {u₄}` (`|S(x₀) ∩ S(x₁)| = 1`). -/
theorem ex_free_Hi2_poset_structure :
    Fintype.card (AlgPosetHi 2) = 5 ∧
    (Finset.univ.filter (fun p : AlgPosetHi 2 ↦ p.layer = 1)).card = 3 ∧
    (Finset.univ.filter (fun p : AlgPosetHi 2 ↦ p.layer = 2)).card = 2 ∧
    (algSHiFinset (0 : Fin 2)).card = 3 ∧
    (algSHiFinset (1 : Fin 2)).card = 3 ∧
    (algSHiFinset (0 : Fin 2) ∩ algSHiFinset (1 : Fin 2)).card = 1 ∧
    ∃ u₀ u₁ u₂ u₃ u₄ : AlgPosetHi 2,
      List.Nodup [u₀, u₁, u₂, u₃, u₄] ∧
      (∀ p : AlgPosetHi 2, p = u₀ ∨ p = u₁ ∨ p = u₂ ∨ p = u₃ ∨ p = u₄) ∧
      u₀.layer = 2 ∧ u₀.label = ∅ ∧
      u₂.layer = 2 ∧ u₂.label = ∅ ∧
      u₁.layer = 1 ∧ u₁.label = {0} ∧
      u₃.layer = 1 ∧ u₃.label = {1} ∧
      u₄.layer = 1 ∧ u₄.label = ∅ ∧
      (∀ p q : AlgPosetHi 2, p < q ↔ (p = u₀ ∧ q = u₁) ∨ (p = u₂ ∧ q = u₃)) ∧
      algSHiFinset (0 : Fin 2) = {u₀, u₃, u₄} ∧
      algSHiFinset (1 : Fin 2) = {u₁, u₂, u₄} ∧
      algSHiFinset (0 : Fin 2) ∩ algSHiFinset (1 : Fin 2) = {u₄} := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    hi2U0, hi2U1, hi2U2, hi2U3, hi2U4,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Example `ex:free-Hi2` / Figure `fig:P2(2)` (free algebras)**:
`|Cm(F_Hi(2))| = |Cm(F_Br(2))| = 5` (layers `3 + 2`), `|S(x₀)| = |S(x₁)| = 3`,
`|S(x₀) ∩ S(x₁)| = 1`, `|F_Hi(2)| = 14`, and `|F_Br(2)| = 18`. -/
theorem ex_free_Hi2 :
    let _ : Fintype (CmPoset hilbertLanguage (FreeHi varHi.{w} 2)) :=
      @fintypeCmPoset hilbertLanguage (FreeHi varHi.{w} 2) _
        (finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl 2)
    Nat.card (CmPoset hilbertLanguage (FreeHi varHi.{w} 2)) = 5 ∧
    Nat.card (CmPoset brouwerianLanguage (FreeBr varBr.{w} 2)) = 5 ∧
    Nat.card (Order.depthLayer (CmPoset hilbertLanguage (FreeHi varHi.{w} 2)) 1) = 3 ∧
    Nat.card (Order.depthLayer (CmPoset hilbertLanguage (FreeHi varHi.{w} 2)) 2) = 2 ∧
    Nat.card (cmMapSSet hilbertLanguage hilbertOneTerm
      (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin 2)) (ULift.up (0 : Fin 2)))) = 3 ∧
    Nat.card (cmMapSSet hilbertLanguage hilbertOneTerm
      (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin 2)) (ULift.up (1 : Fin 2)))) = 3 ∧
    Nat.card ((cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin 2)) (ULift.up (0 : Fin 2))) ∩
      cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin 2)) (ULift.up (1 : Fin 2)))) : Set _) = 1 ∧
    Nat.card (FreeHi varHi.{w} 2) = 14 ∧
    Nat.card (FreeBr varBr.{w} 2) = 18 := by
  intro _
  have _ := finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl 2
  have _ := finite_freeAlgebra_br isEquationalVariety_varBr.{w} Set.Subset.rfl 2
  have _ := cmPoset_finite_of_finite brouwerianLanguage (FreeBr varBr.{w} 2)
  let _ := Fintype.ofFinite (CmPoset brouwerianLanguage (FreeBr varBr.{w} 2))
  let _ := Fintype.ofFinite (FreeHi varHi.{w} 2)
  let _ := Fintype.ofFinite (FreeBr varBr.{w} 2)
  obtain ⟨eBr⟩ := algPosetHi_nonempty_orderIso_cmBr.{w} 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (algPosetHiOrderIsoCm.{w} 2).toEquiv]
    decide
  · rw [Nat.card_eq_fintype_card, ← Fintype.card_congr eBr.toEquiv]; decide
  · rw [natCard_depthLayer_cmPoset_freeHi]; decide
  · rw [natCard_depthLayer_cmPoset_freeHi]; decide
  · rw [natCard_cmMapSSet_freeHi.{w}]; decide
  · rw [natCard_cmMapSSet_freeHi.{w}]; decide
  · rw [natCard_cmMapSSet_inter2_freeHi.{w}]; decide
  · rw [Nat.card_eq_fintype_card,
      Fintype.card_congr (freeHiEquivRepFinsets.{w} (n := 2) (by omega)), Fintype.card_coe]
    decide
  · rw [Nat.card_eq_fintype_card, freeBr_card_eq_upsets.{w} (n := 2) (by omega)]; decide

/-- **Example `fig:P3(3)` (poset and layer cardinalities)**:
`|Cm(F_Hi(3))| = |Cm(F_Br(3))| = 61`, with layers `|P_1(3)| = 7`, `|P_2(3)| = 24`,
`|P_3(3)| = 30`, and all higher depth layers empty. -/
theorem ex_free_Hi3_poset_layers :
    let _ : Fintype (CmPoset hilbertLanguage (FreeHi varHi.{w} 3)) :=
      @fintypeCmPoset hilbertLanguage (FreeHi varHi.{w} 3) _
        (finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl 3)
    Nat.card (CmPoset hilbertLanguage (FreeHi varHi.{w} 3)) = 61 ∧
    Nat.card (CmPoset brouwerianLanguage (FreeBr varBr.{w} 3)) = 61 ∧
    Nat.card (Order.depthLayer (CmPoset hilbertLanguage (FreeHi varHi.{w} 3)) 1) = 7 ∧
    Nat.card (Order.depthLayer (CmPoset hilbertLanguage (FreeHi varHi.{w} 3)) 2) = 24 ∧
    Nat.card (Order.depthLayer (CmPoset hilbertLanguage (FreeHi varHi.{w} 3)) 3) = 30 ∧
    (∀ r : ℕ, 3 < r → Order.depthLayer (CmPoset hilbertLanguage (FreeHi varHi.{w} 3)) r = ∅) := by
  intro _
  have _ := finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl 3
  have _ := finite_freeAlgebra_br isEquationalVariety_varBr.{w} Set.Subset.rfl 3
  have _ := cmPoset_finite_of_finite brouwerianLanguage (FreeBr varBr.{w} 3)
  let _ := Fintype.ofFinite (CmPoset brouwerianLanguage (FreeBr varBr.{w} 3))
  obtain ⟨eBr⟩ := algPosetHi_nonempty_orderIso_cmBr.{w} 3
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (algPosetHiOrderIsoCm.{w} 3).toEquiv]
    decide
  · rw [Nat.card_eq_fintype_card, ← Fintype.card_congr eBr.toEquiv]; decide
  · rw [natCard_depthLayer_cmPoset_freeHi]; decide
  · rw [natCard_depthLayer_cmPoset_freeHi]; decide
  · rw [natCard_depthLayer_cmPoset_freeHi]; decide
  · ext μ
    simp only [Order.mem_depthLayer_iff, Set.mem_empty_iff_false, iff_false]
    intro hμr
    let p := (algPosetHiOrderIsoCm.{w} 3).symm μ
    have hμp : μ = algPosetHiOrderIsoCm.{w} 3 p :=
      ((algPosetHiOrderIsoCm.{w} 3).apply_symm_apply μ).symm
    have hd : Order.posetPointDepth μ = p.layer := by rw [hμp, algPosetHiOrderIsoCm_depth]
    have hle : p.layer ≤ 3 := AlgPosetCore.layer_le p
    omega

/-- **Example `fig:P3(3)` (`S(x_i)` cardinalities and intersections)**:
`|S(x_i)| = 23` for each `i : Fin 3`, `|S(x_i) ∩ S(x_j)| = 3` for distinct `i ≠ j`, and
`|S(x_0) ∩ S(x_1) ∩ S(x_2)| = 1`. -/
theorem ex_free_Hi3_S_intersections :
    (∀ i : Fin 3, Nat.card (cmMapSSet hilbertLanguage hilbertOneTerm
      (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin 3)) (ULift.up i))) = 23) ∧
    (∀ i j : Fin 3, i ≠ j → Nat.card ((cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin 3)) (ULift.up i)) ∩
      cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin 3)) (ULift.up j))) : Set _) = 3) ∧
    Nat.card ((cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin 3)) (ULift.up (0 : Fin 3))) ∩
      cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin 3)) (ULift.up (1 : Fin 3))) ∩
      cmMapSSet hilbertLanguage hilbertOneTerm
        (FreeAlgebra.iot varHi.{w} (ULift.{w} (Fin 3)) (ULift.up (2 : Fin 3)))) : Set _) = 1 := by
  have h1 : ∀ i : Fin 3, (algSHiFinset i).card = 23 := by decide
  have h2 : ∀ i j : Fin 3, i ≠ j → (algSHiFinset i ∩ algSHiFinset j).card = 3 := by decide
  have h3 : (algSHiFinset (0 : Fin 3) ∩ algSHiFinset 1 ∩
      algSHiFinset (2 : Fin 3)).card = 1 := by decide
  refine ⟨fun i ↦ (natCard_cmMapSSet_freeHi.{w} 3 i).trans (h1 i),
    fun i j hij ↦ (natCard_cmMapSSet_inter2_freeHi.{w} 3 i j).trans (h2 i j hij),
    (natCard_cmMapSSet_inter3_freeHi.{w} 3 0 1 2).trans h3⟩

private lemma finset_biUnion_fin3 {α : Type*} [DecidableEq α] (f : Fin 3 → Finset α) :
    Finset.univ.biUnion f = f 0 ∪ f 1 ∪ f 2 := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h0 | h1) | h2)
    exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]

private lemma finset_card_union3_inc_exc {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have hdist : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have hinter : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by ext x; simp only [Finset.mem_inter]; tauto
  rw [hdist] at h1
  rw [hinter] at h3
  omega

private lemma finset_powerset_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∩ B).powerset = A.powerset ∩ B.powerset := by
  ext s; simp only [Finset.mem_powerset, Finset.mem_inter, Finset.subset_inter_iff]

/-- **Example `fig:P3(3)` (`|F_Hi(3)| = 25,165,802` by inclusion-exclusion)**:
`|F_Hi(3)| = 3 * 2 ^ 23 - 3 * 2 ^ 3 + 2 = 25165802`. -/
theorem ex_free_Hi3_card : Nat.card (FreeHi varHi.{w} 3) = 25165802 := by
  have _ := finite_freeAlgebra_hi isEquationalVariety_varHi.{w} Set.Subset.rfl 3
  let _ := Fintype.ofFinite (FreeHi varHi.{w} 3)
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (freeHiEquivRepFinsets.{w} (n := 3) (by omega)),
    Fintype.card_coe]
  let S0 := algSHiFinset (0 : Fin 3)
  let S1 := algSHiFinset (1 : Fin 3)
  let S2 := algSHiFinset (2 : Fin 3)
  let P0 := S0.powerset
  let P1 := S1.powerset
  let P2 := S2.powerset
  have hrep : hiRepFinsets 3 = P0 ∪ P1 ∪ P2 :=
    finset_biUnion_fin3 (fun i : Fin 3 ↦ (algSHiFinset i).powerset)
  have hinc := finset_card_union3_inc_exc P0 P1 P2
  have hP0 : P0.card = 2 ^ 23 := by
    rw [Finset.card_powerset]; exact congrArg (2 ^ ·) (by decide : S0.card = 23)
  have hP1 : P1.card = 2 ^ 23 := by
    rw [Finset.card_powerset]; exact congrArg (2 ^ ·) (by decide : S1.card = 23)
  have hP2 : P2.card = 2 ^ 23 := by
    rw [Finset.card_powerset]; exact congrArg (2 ^ ·) (by decide : S2.card = 23)
  have hP01 : (P0 ∩ P1).card = 2 ^ 3 := by
    rw [← finset_powerset_inter, Finset.card_powerset]
    exact congrArg (2 ^ ·) (by decide : (S0 ∩ S1).card = 3)
  have hP02 : (P0 ∩ P2).card = 2 ^ 3 := by
    rw [← finset_powerset_inter, Finset.card_powerset]
    exact congrArg (2 ^ ·) (by decide : (S0 ∩ S2).card = 3)
  have hP12 : (P1 ∩ P2).card = 2 ^ 3 := by
    rw [← finset_powerset_inter, Finset.card_powerset]
    exact congrArg (2 ^ ·) (by decide : (S1 ∩ S2).card = 3)
  have hP012 : (P0 ∩ P1 ∩ P2).card = 2 ^ 1 := by
    rw [← finset_powerset_inter, ← finset_powerset_inter, Finset.card_powerset]
    exact congrArg (2 ^ ·) (by decide : (S0 ∩ S1 ∩ S2).card = 1)
  rw [hrep]
  omega

private def hi3CoreList : List (AlgPosetHi 3) :=
  (algPosetHiList 3).filter (fun p ↦ decide (p.label ≠ ∅))

private def hi3LeafList : List (AlgPosetHi 3) :=
  (algPosetHiList 3).filter (fun p ↦ !decide (p.label ≠ ∅))

private def hi3CoreMasks : List ℕ :=
  hi3CoreList.map (fun x ↦ relMask hi3CoreList (fun y ↦ decide (x ≤ y)))

private def hi3LeafMasks : List ℕ :=
  hi3LeafList.map (fun z ↦ relMask hi3CoreList (fun y ↦ decide (z < y)))

private lemma hi3Masks_eq :
    hi3CoreMasks = [1, 2, 4, 8, 16, 32, 68, 132, 272, 528, 1056, 2080] ∧
    hi3LeafMasks = [0, 1, 4, 5, 16, 17, 20, 21, 2, 6, 32, 34, 36, 38, 8, 24, 40, 48, 56, 68, 69,
      84, 85, 272, 273, 276, 277, 340, 341, 132, 134, 164, 166, 1056, 1058, 1060, 1062, 1188,
      1190, 528, 536, 560, 568, 2080, 2088, 2096, 2104, 2608, 2616] ∧
    hi3CoreList.length = 12 := by
  decide

private lemma hi3UpsetCount_eq :
    countUpsetsMask hi3CoreMasks hi3LeafMasks hi3CoreList.length = 623662965552330 := by
  obtain ⟨hc, hl, hlen⟩ := hi3Masks_eq
  rw [countUpsetsMask_def, hc, hl, hlen]
  decide

/-- **Example `fig:P3(3)` (`|F_Br(3)| = 623,662,965,552,330`)**:
the three-generated free Brouwerian semilattice has `623662965552330` elements. -/
theorem ex_free_Br3_card : Nat.card (FreeBr varBr.{w} 3) = 623662965552330 := by
  have _ := finite_freeAlgebra_br isEquationalVariety_varBr.{w} Set.Subset.rfl 3
  let _ := Fintype.ofFinite (FreeBr varBr.{w} 3)
  rw [Nat.card_eq_fintype_card, freeBr_card_eq_upsets.{w} (n := 3) (by omega)]
  have hcnt := card_upsets_eq_countUpsetsMask (fun p : AlgPosetHi 3 ↦ decide (p.label ≠ ∅))
    (fun p q hp hpq ↦ by
      rw [decide_eq_true_eq] at hp ⊢
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact hp
      · exact label_ne_empty_of_lt hlt)
    (fun p q _ hq hpq ↦ by
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · rfl
      · exfalso
        rw [decide_eq_false_iff_not, not_not] at hq
        exact label_ne_empty_of_lt hlt hq)
    hi3CoreList hi3LeafList
    ((algPosetHiList_nodup 3).filter _)
    (fun p ↦ by simp [hi3CoreList, mem_algPosetHiList 3 p])
    ((algPosetHiList_nodup 3).filter _)
    (fun p ↦ by simp [hi3LeafList, mem_algPosetHiList 3 p])
  exact hcnt.trans hi3UpsetCount_eq

/-- **Example `fig:Po3(2)` (poset and layer cardinalities)**:
`|Cm(F_Ho(2))| = |Cm(F_Bo(2))| = 15`, with layers `|P_1(2)| = 4`, `|P_2(2)| = 7`,
`|P_3(2)| = 4`, and all higher depth layers empty. -/
theorem ex_free_Ho2_poset_layers :
    let _ : Fintype (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2)) :=
      @fintypeCmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2) _
        (finite_freeAlgebra_ho isEquationalVariety_varHo.{w} Set.Subset.rfl 2)
    Nat.card (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2)) = 15 ∧
    Nat.card (CmPoset brouwerianZeroLanguage (FreeBo varBo.{w} 2)) = 15 ∧
    Nat.card (Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2)) 1) = 4 ∧
    Nat.card (Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2)) 2) = 7 ∧
    Nat.card (Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2)) 3) = 4 ∧
    (∀ r : ℕ, 3 < r →
      Order.depthLayer (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2)) r = ∅) := by
  intro _
  have _ := finite_freeAlgebra_ho isEquationalVariety_varHo.{w} Set.Subset.rfl 2
  have _ := finite_freeAlgebra_bo isEquationalVariety_varBo.{w} Set.Subset.rfl 2
  have _ := cmPoset_finite_of_finite brouwerianZeroLanguage (FreeBo varBo.{w} 2)
  let _ := Fintype.ofFinite (CmPoset brouwerianZeroLanguage (FreeBo varBo.{w} 2))
  obtain ⟨eBo⟩ := algPosetHo_nonempty_orderIso_cmBo.{w} 2
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (algPosetHoOrderIsoCm.{w} 2).toEquiv]
    decide
  · rw [Nat.card_eq_fintype_card, ← Fintype.card_congr eBo.toEquiv]; decide
  · rw [natCard_depthLayer_cmPoset_freeHo]; decide
  · rw [natCard_depthLayer_cmPoset_freeHo]; decide
  · rw [natCard_depthLayer_cmPoset_freeHo]; decide
  · ext μ
    simp only [Order.mem_depthLayer_iff, Set.mem_empty_iff_false, iff_false]
    intro hμr
    let p := (algPosetHoOrderIsoCm.{w} 2).symm μ
    have hμp : μ = algPosetHoOrderIsoCm.{w} 2 p :=
      ((algPosetHoOrderIsoCm.{w} 2).apply_symm_apply μ).symm
    have hd : Order.posetPointDepth μ = p.layer := by rw [hμp, algPosetHoOrderIsoCm_depth]
    have hle : p.layer ≤ 3 := AlgPosetCore.layer_le p
    omega

/-- **Example `fig:Po3(2)` (`Cm(F_Ho(2))` as an upset of `Cm(F_Hi(3))`)**:
`|Cm(F_Ho(2))| = |Cm(F_Bo(2))| = 15`, `|S(0)| = 4`, and `Cm(F_Ho(2))` is order-isomorphic to
`Cm(F_Hi(3)) \ ↓{ν | x_2 ∈ freeOneSetHi ν}` (removing `46` elements from `Cm(F_Hi(3))`). -/
theorem ex_free_Ho2 :
    Nat.card (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2)) = 15 ∧
    Nat.card (CmPoset brouwerianZeroLanguage (FreeBo varBo.{w} 2)) = 15 ∧
    Nat.card (cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm
      (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero
        (Fin.elim0 : Fin 0 → FreeHo varHo.{w} 2))) = 4 ∧
    Nat.card (AlgPosetHiRemoved 2) = 15 ∧
    Nonempty (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2) ≃o
      {μ : CmPoset hilbertLanguage (FreeHi varHi.{w} 3) //
        ∀ ν : CmPoset hilbertLanguage (FreeHi varHi.{w} 3),
          μ ≤ ν → Fin.last 2 ∉ freeOneSetHi ν.1}) := by
  let _ : Fintype (CmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2)) :=
    @fintypeCmPoset hilbertZeroLanguage (FreeHo varHo.{w} 2) _
      (finite_freeAlgebra_ho isEquationalVariety_varHo.{w} Set.Subset.rfl 2)
  obtain ⟨hcmHo, hcmBo, hL1, _, _, _⟩ := ex_free_Ho2_poset_layers.{w}
  have hS0 : Nat.card (cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm
      (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero
        (Fin.elim0 : Fin 0 → FreeHo varHo.{w} 2))) = 4 := by
    have hsub : (Fin.elim0 : Fin 0 → FreeHo varHo.{w} 2) = default := Subsingleton.elim _ _
    rw [hsub, cmMapSSet_ho_zero isEquationalVariety_varHo.{w} Set.Subset.rfl 2,
      ← depthLayer_one_eq_isMax, hL1]
  have hRem : Nat.card (AlgPosetHiRemoved 2) = 15 := by
    rw [Nat.card_eq_fintype_card,
      ← Fintype.card_congr (algPosetHo_orderIso_removeDownset 2).toEquiv]
    decide
  exact ⟨hcmHo, hcmBo, hS0, hRem, ⟨cmPoset_freeHo_orderIso_removeDownset.{w} 2⟩⟩

end Section8Examples

end Papers.arxiv_2607_18852
