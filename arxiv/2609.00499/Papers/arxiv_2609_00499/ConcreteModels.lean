module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00499.ColouredCentre
public import Papers.arxiv_2609_00499.ComplexityBounds

/-!
# Concrete Intended-Domain Models and Non-Vacuity Witnesses

Provides concrete intended-domain models inhabiting the hypotheses of the paper's main theorems:

- `PBCG6`: a 6-vertex, 2-coloured `oPBCG_2` structure whose colour class `0` (`{0, 1, 2}`) carries
  a rigid directed path `0 → 1 → 2` with non-abelian local group `Γ_0 ≅ S_3`, and whose colour
  class `1` (`{3, 4, 5}`) carries a directed 3-cycle `3 → 4 → 5 → 3` with cyclic local group
  `Γ_1 ≅ C_3` (`pbcg6_isOPBCG`, `thm_pbcg_nonvacuous`, `ordered_schreier_sims_nonvacuous`).
- `accessible_schreier_sims_nonvacuous`: a concrete `1`-adequate stabilizer step
  `Stab_{S_4}(3) ≤ S_4` on `Fin 4` inhabiting `lem_accessible_schreier_sims`.
-/

public section

namespace Papers.arxiv_2609_00499

open Turing.MultiTapeTM

/-! ### 6-Vertex `oPBCG_2` Model with Non-Abelian Local Group `Γ_0 ≅ S_3` and `Aut ≅ C_3` -/

/-- Six-element vertex carrier `{0, 1, 2, 3, 4, 5}` for the concrete 2-coloured `oPBCG_2` model. -/
abbrev PBCG6 : Type := Fin 6

/-- Transposition `(0 1)` on `PBCG6`. -/
abbrev swap01Perm : Equiv.Perm PBCG6 := Equiv.swap 0 1

/-- 3-cycle `(0 1 2)` on `PBCG6`. -/
abbrev rot012Perm : Equiv.Perm PBCG6 := Equiv.swap 0 1 * Equiv.swap 1 2

/-- 3-cycle `(3 4 5)` on `PBCG6`. -/
abbrev rot345Perm : Equiv.Perm PBCG6 := Equiv.swap 3 4 * Equiv.swap 4 5

/-- Directed edge relation on `PBCG6`: path `0 → 1 → 2` on colour `0` and 3-cycle `3 → 4 → 5 → 3`
on colour `1`. -/
def pbcg6EdgeRel (x y : PBCG6) : Prop :=
  (x.val = 0 ∧ y.val = 1) ∨
  (x.val = 1 ∧ y.val = 2) ∨
  (x.val = 3 ∧ y.val = 4) ∨
  (x.val = 4 ∧ y.val = 5) ∨
  (x.val = 5 ∧ y.val = 3)

/-- Total colour preorder on `PBCG6` partitioning `{0, 1, 2}` (colour `0`) and `{3, 4, 5}`
(colour `1`). -/
def pbcg6PreordRel (x y : PBCG6) : Prop :=
  x.val / 3 ≤ y.val / 3

/-- Local generator relation `Φ` on `PBCG6`, presenting `S_3` on `{0, 1, 2}` and `C_3` on
`{3, 4, 5}`. -/
def pbcg6PhiRel (μ : SortVal PBCG6 .numb) (ν : Tuple PBCG6 (List.replicate 2 .numb))
    (x y : PBCG6) : Prop :=
  if (numbFin μ).val = 0 ∧ numbTupleVal ν = 1 then swap01Perm x = y
  else if (numbFin μ).val = 0 ∧ numbTupleVal ν = 2 then rot012Perm x = y
  else if (numbFin μ).val = 1 ∧ numbTupleVal ν = 1 then rot345Perm x = y
  else False

/-- `pbcgSig 2`-structure on `PBCG6`. -/
instance instTypedStructurePBCG6 : TypedStructure (pbcgSig 2) PBCG6 where
  relSet {w} R := {xs | match R with
    | .edge => pbcg6EdgeRel (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)
    | .preord => pbcg6PreordRel (xs ⟨0, by decide⟩) (xs ⟨1, by decide⟩)
    | .phi =>
      let μ_ν := splitTupleLeft (w₁ := List.replicate 3 .numb) xs
      let xy := splitTupleRight (w₁ := List.replicate 3 .numb) xs
      pbcg6PhiRel (μ_ν ⟨0, by decide⟩) (fun j ↦ μ_ν j.succ)
        (xy ⟨0, by decide⟩) (xy ⟨1, by decide⟩)}

private lemma pbcgEdge_pbcg6 (x y : PBCG6) : pbcgEdge 2 PBCG6 x y ↔ pbcg6EdgeRel x y := Iff.rfl

private lemma pbcgPreord_pbcg6 (x y : PBCG6) :
    pbcgPreord 2 PBCG6 x y ↔ x.val / 3 ≤ y.val / 3 := Iff.rfl

private lemma pbcgPhi_pbcg6 (μ : SortVal PBCG6 .numb)
    (ν : Tuple PBCG6 (List.replicate 2 .numb)) (x y : PBCG6) :
    pbcgPhi 2 PBCG6 μ ν x y ↔ pbcg6PhiRel μ ν x y := by
  rw [pbcgPhi_iff]
  let xs := appendTuple (consTuple μ ν)
    (consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple))
  have hL : splitTupleLeft (w₁ := List.replicate 3 .numb) xs = consTuple μ ν :=
    splitTupleLeft_appendTuple (consTuple μ ν) _
  have hR : splitTupleRight (w₁ := List.replicate 3 .numb) xs =
      consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple) :=
    splitTupleRight_appendTuple (consTuple μ ν) _
  change pbcg6PhiRel
    ((splitTupleLeft (w₁ := List.replicate 3 .numb) xs) ⟨0, by decide⟩)
    (fun j ↦ (splitTupleLeft (w₁ := List.replicate 3 .numb) xs) j.succ)
    ((splitTupleRight (w₁ := List.replicate 3 .numb) xs) ⟨0, by decide⟩)
    ((splitTupleRight (w₁ := List.replicate 3 .numb) xs) ⟨1, by decide⟩) ↔ _
  rw [hL, hR]
  have hν : (fun j : Fin (List.replicate 2 VarSort.numb).length ↦ (consTuple μ ν) j.succ) = ν := by
    ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
  rw [hν]; rfl

private lemma pbcg6_isTotalPreord : IsTotalPreorder (pbcgPreord 2 PBCG6) where
  refl x := by rw [pbcgPreord_pbcg6]
  trans {x y z} h1 h2 := by
    rw [pbcgPreord_pbcg6] at h1 h2 ⊢; exact le_trans h1 h2
  total x y := by
    rw [pbcgPreord_pbcg6, pbcgPreord_pbcg6]
    exact Nat.le_total (x.val / 3) (y.val / 3)

private lemma pbcg6_colourRank_eq (x : PBCG6) :
    colourRank (pbcgPreord 2 PBCG6) x = x.val / 3 ∧
      numColours (pbcgPreord 2 PBCG6) = 2 := by
  have hR := pbcg6_isTotalPreord
  have hm_pos : 0 < numColours (pbcgPreord 2 PBCG6) :=
    (numColours_pos_iff _).mpr ⟨0⟩
  obtain ⟨z₀, hz₀⟩ := exists_colourRank_eq hR hm_pos
  have hc0_le : colourRank (pbcgPreord 2 PBCG6) 0 ≤ colourRank (pbcgPreord 2 PBCG6) z₀ :=
    (colourRank_le_iff hR 0 z₀).mpr (by rw [pbcgPreord_pbcg6]; exact Nat.zero_le _)
  have hc0 : colourRank (pbcgPreord 2 PBCG6) 0 = 0 := by omega
  have hdiv_zero : ∀ y : PBCG6, y.val / 3 = 0 → colourRank (pbcgPreord 2 PBCG6) y = 0 :=
    fun y hy ↦ le_antisymm
      (((colourRank_le_iff hR y 0).mpr (by
        rw [pbcgPreord_pbcg6]; change y.val / 3 ≤ 0; omega)).trans (le_of_eq hc0))
      (Nat.zero_le _)
  have hc3_pos : 1 ≤ colourRank (pbcgPreord 2 PBCG6) 3 := by
    by_contra hlt
    have hle : colourRank (pbcgPreord 2 PBCG6) 3 ≤ colourRank (pbcgPreord 2 PBCG6) 0 := by omega
    have hr := (pbcgPreord_pbcg6 _ _).mp ((colourRank_le_iff hR 3 0).mp hle)
    exact absurd hr (by decide)
  have hdiv_one : ∀ y : PBCG6, y.val / 3 = 1 →
      colourRank (pbcgPreord 2 PBCG6) y = colourRank (pbcgPreord 2 PBCG6) 3 := fun y hy ↦
    le_antisymm
      ((colourRank_le_iff hR y 3).mpr (by rw [pbcgPreord_pbcg6]; change y.val / 3 ≤ 1; omega))
      ((colourRank_le_iff hR 3 y).mpr (by rw [pbcgPreord_pbcg6]; change 1 ≤ y.val / 3; omega))
  have hall_two : ∀ y : PBCG6,
      colourRank (pbcgPreord 2 PBCG6) y = 0 ∨
        colourRank (pbcgPreord 2 PBCG6) y = colourRank (pbcgPreord 2 PBCG6) 3 := fun y ↦ by
    have hy_lt : y.val < 6 := y.isLt
    rcases (show y.val / 3 = 0 ∨ y.val / 3 = 1 by omega) with h0 | h1
    · exact Or.inl (hdiv_zero y h0)
    · exact Or.inr (hdiv_one y h1)
  have hm_ge2 : 2 ≤ numColours (pbcgPreord 2 PBCG6) :=
    Nat.succ_le_of_lt (lt_of_le_of_lt hc3_pos (colourRank_lt_numColours hR 3))
  have hc3_eq1 : colourRank (pbcgPreord 2 PBCG6) 3 = 1 := by
    obtain ⟨w₁, hw₁⟩ := exists_colourRank_eq hR (lt_of_lt_of_le (by decide : 1 < 2) hm_ge2)
    rcases hall_two w₁ with h0 | h1 <;> omega
  have hm_eq2 : numColours (pbcgPreord 2 PBCG6) = 2 := by
    by_contra hne
    have hgt : 2 < numColours (pbcgPreord 2 PBCG6) := by omega
    obtain ⟨w₂, hw₂⟩ := exists_colourRank_eq hR hgt
    rcases hall_two w₂ with h0 | h1 <;> omega
  refine ⟨?_, hm_eq2⟩
  have hx_lt : x.val < 6 := x.isLt
  rcases (show x.val / 3 = 0 ∨ x.val / 3 = 1 by omega) with h0 | h1
  · rw [hdiv_zero x h0, h0]
  · rw [hdiv_one x h1, hc3_eq1, h1]

private lemma mem_colourClass_pbcg6 (i : ℕ) (x : PBCG6) :
    x ∈ colourClass 2 PBCG6 i ↔ x.val / 3 = i := by
  change colourRank (pbcgPreord 2 PBCG6) x = i ↔ _
  rw [(pbcg6_colourRank_eq x).1]

private def localPermOfGlobal (i : Fin (numColours (pbcgPreord 2 PBCG6))) (σ : Equiv.Perm PBCG6)
    (hpres : ∀ x : PBCG6, (σ x).val / 3 = x.val / 3) :
    Equiv.Perm ↥(colourClass 2 PBCG6 i.val) where
  toFun x := ⟨σ x.1, (mem_colourClass_pbcg6 i.val (σ x.1)).mpr
    ((hpres x.1).trans ((mem_colourClass_pbcg6 i.val x.1).mp x.2))⟩
  invFun x := ⟨σ.symm x.1, (mem_colourClass_pbcg6 i.val (σ.symm x.1)).mpr (by
    have h1 := hpres (σ.symm x.1)
    rw [σ.apply_symm_apply] at h1
    exact h1.symm.trans ((mem_colourClass_pbcg6 i.val x.1).mp x.2))⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)

private lemma singleColourPerm_localPermOfGlobal (i : Fin (numColours (pbcgPreord 2 PBCG6)))
    (σ : Equiv.Perm PBCG6)
    (hpres : ∀ x : PBCG6, (σ x).val / 3 = x.val / 3)
    (hfix : ∀ x : PBCG6, x.val / 3 ≠ i.val → σ x = x) :
    singleColourPerm pbcg6_isTotalPreord i (localPermOfGlobal i σ hpres) = σ := by
  apply Equiv.ext; intro x
  by_cases hx : x ∈ colourClass 2 PBCG6 i.val
  · exact singleColourPerm_apply_same pbcg6_isTotalPreord i _ ⟨x, hx⟩
  · rw [singleColourPerm_apply_ne pbcg6_isTotalPreord i _ hx]
    exact (hfix x fun h ↦ hx ((mem_colourClass_pbcg6 i.val x).mpr h)).symm

/-- `PBCG6` belongs to the class `oPBCG_2` (`IsOPBCG 2 PBCG6`). -/
theorem pbcg6_isOPBCG : IsOPBCG 2 PBCG6 := by
  have hm2 : numColours (pbcgPreord 2 PBCG6) = 2 := (pbcg6_colourRank_eq 0).2
  have hpres_swap01 : ∀ x : PBCG6, (swap01Perm x).val / 3 = x.val / 3 := by
    intro x; fin_cases x <;> decide
  have hfix_swap01 : ∀ x : PBCG6, x.val / 3 ≠ 0 → swap01Perm x = x := by
    intro x; fin_cases x <;> decide
  have hpres_rot012 : ∀ x : PBCG6, (rot012Perm x).val / 3 = x.val / 3 := by
    intro x; fin_cases x <;> decide
  have hfix_rot012 : ∀ x : PBCG6, x.val / 3 ≠ 0 → rot012Perm x = x := by
    intro x; fin_cases x <;> decide
  have hpres_rot345 : ∀ x : PBCG6, (rot345Perm x).val / 3 = x.val / 3 := by
    intro x; fin_cases x <;> decide
  have hfix_rot345 : ∀ x : PBCG6, x.val / 3 ≠ 1 → rot345Perm x = x := by
    intro x; fin_cases x <;> decide
  refine
    { isTotalPreord := pbcg6_isTotalPreord
      aut_le_local := fun i π hπ ↦ ?_
      card_local_lt := fun i ↦ ?_
      phi_well_formed := Or.inr fun μ ν ↦ ?_ }
  · have hi_cases : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    rcases hi_cases with hi0 | hi1
    · have h0_mem : (0 : PBCG6) ∈ colourClass 2 PBCG6 i.val :=
        (mem_colourClass_pbcg6 _ _).mpr hi0.symm
      have h1_mem : (1 : PBCG6) ∈ colourClass 2 PBCG6 i.val :=
        (mem_colourClass_pbcg6 _ _).mpr hi0.symm
      have h2_mem : (2 : PBCG6) ∈ colourClass 2 PBCG6 i.val :=
        (mem_colourClass_pbcg6 _ _).mpr hi0.symm
      let a0 : ↥(colourClass 2 PBCG6 i.val) := ⟨0, h0_mem⟩
      let a1 : ↥(colourClass 2 PBCG6 i.val) := ⟨1, h1_mem⟩
      let a2 : ↥(colourClass 2 PBCG6 i.val) := ⟨2, h2_mem⟩
      have he01 : pbcgEdge 2 PBCG6 (π a0).1 (π a1).1 :=
        (hπ.1 a0 a1).mpr ((pbcgEdge_pbcg6 _ _).mpr (Or.inl ⟨rfl, rfl⟩))
      have he12 : pbcgEdge 2 PBCG6 (π a1).1 (π a2).1 :=
        (hπ.1 a1 a2).mpr ((pbcgEdge_pbcg6 _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hd0 : (π a0).1.val / 3 = 0 :=
        ((mem_colourClass_pbcg6 i.val (π a0).1).mp (π a0).2).trans hi0
      have hd1 : (π a1).1.val / 3 = 0 :=
        ((mem_colourClass_pbcg6 i.val (π a1).1).mp (π a1).2).trans hi0
      have hd2 : (π a2).1.val / 3 = 0 :=
        ((mem_colourClass_pbcg6 i.val (π a2).1).mp (π a2).2).trans hi0
      rw [pbcgEdge_pbcg6] at he01
      rw [pbcgEdge_pbcg6] at he12
      dsimp only [pbcg6EdgeRel] at he01 he12
      have hπ0 : (π a0).1.val = 0 := by omega
      have hπ1 : (π a1).1.val = 1 := by omega
      have hπ2 : (π a2).1.val = 2 := by omega
      have hπ_id : π = 1 := by
        apply Equiv.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        have hxd : x.val / 3 = 0 := ((mem_colourClass_pbcg6 i.val x).mp hx).trans hi0
        rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 by omega) with hx0 | hx1 | hx2
        · have hxeq : (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = a0 := Subtype.ext (Fin.ext hx0)
          rw [hxeq]; exact Fin.ext hπ0
        · have hxeq : (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = a1 := Subtype.ext (Fin.ext hx1)
          rw [hxeq]; exact Fin.ext hπ1
        · have hxeq : (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = a2 := Subtype.ext (Fin.ext hx2)
          rw [hxeq]; exact Fin.ext hπ2
      rw [hπ_id]; exact one_mem _
    · let γ₃ := localPermOfGlobal i rot345Perm hpres_rot345
      have hγ₃_mem : γ₃ ∈ localPhiGroup 2 PBCG6 i := by
        refine Subgroup.subset_closure ⟨natToNumbTuple PBCG6 2 1, fun a b ↦ ?_⟩
        rw [pbcgPhi_pbcg6]
        have hval1 : numbTupleVal (natToNumbTuple PBCG6 2 1) = 1 :=
          numbTupleVal_natToNumbTuple (by decide)
        dsimp only [pbcg6PhiRel]
        have hμ1 : (numbFin (mkNumb ⟨i.val, lt_of_lt_of_le i.isLt
            ((numColours_le_card _).trans (Nat.le_succ _))⟩ : SortVal PBCG6 .numb)).val = 1 := hi1
        simp only [hμ1, hval1, one_ne_zero, false_and, ↓reduceIte, true_and]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      have h3_mem : (3 : PBCG6) ∈ colourClass 2 PBCG6 i.val :=
        (mem_colourClass_pbcg6 _ _).mpr hi1.symm
      have h4_mem : (4 : PBCG6) ∈ colourClass 2 PBCG6 i.val :=
        (mem_colourClass_pbcg6 _ _).mpr hi1.symm
      have h5_mem : (5 : PBCG6) ∈ colourClass 2 PBCG6 i.val :=
        (mem_colourClass_pbcg6 _ _).mpr hi1.symm
      let b3 : ↥(colourClass 2 PBCG6 i.val) := ⟨3, h3_mem⟩
      let b4 : ↥(colourClass 2 PBCG6 i.val) := ⟨4, h4_mem⟩
      let b5 : ↥(colourClass 2 PBCG6 i.val) := ⟨5, h5_mem⟩
      have he34 : pbcgEdge 2 PBCG6 (π b3).1 (π b4).1 :=
        (hπ.1 b3 b4).mpr ((pbcgEdge_pbcg6 _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have he45 : pbcgEdge 2 PBCG6 (π b4).1 (π b5).1 :=
        (hπ.1 b4 b5).mpr ((pbcgEdge_pbcg6 _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      rw [pbcgEdge_pbcg6] at he34
      rw [pbcgEdge_pbcg6] at he45
      dsimp only [pbcg6EdgeRel] at he34 he45
      have hd3 : (π b3).1.val / 3 = 1 :=
        ((mem_colourClass_pbcg6 i.val (π b3).1).mp (π b3).2).trans hi1
      have hlt3 : (π b3).1.val < 6 := (π b3).1.isLt
      rcases (show (π b3).1.val = 3 ∨ (π b3).1.val = 4 ∨ (π b3).1.val = 5 by omega) with
        hp3 | hp3 | hp3
      · have hp4 : (π b4).1.val = 4 := by omega
        have hp5 : (π b5).1.val = 5 := by omega
        have hπ_eq : π = 1 := by
          apply Equiv.ext; rintro ⟨x, hx⟩; apply Subtype.ext
          have hxd : x.val / 3 = 1 := ((mem_colourClass_pbcg6 i.val x).mp hx).trans hi1
          have hxl : x.val < 6 := x.isLt
          rcases (show x.val = 3 ∨ x.val = 4 ∨ x.val = 5 by omega) with hx3 | hx4 | hx5
          · rw [show (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = b3 from Subtype.ext (Fin.ext hx3)]
            exact Fin.ext hp3
          · rw [show (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = b4 from Subtype.ext (Fin.ext hx4)]
            exact Fin.ext hp4
          · rw [show (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = b5 from Subtype.ext (Fin.ext hx5)]
            exact Fin.ext hp5
        rw [hπ_eq]; exact one_mem _
      · have hp4 : (π b4).1.val = 5 := by omega
        have hp5 : (π b5).1.val = 3 := by omega
        have hπ_eq : π = γ₃ := by
          apply Equiv.ext; rintro ⟨x, hx⟩; apply Subtype.ext
          have hxd : x.val / 3 = 1 := ((mem_colourClass_pbcg6 i.val x).mp hx).trans hi1
          have hxl : x.val < 6 := x.isLt
          rcases (show x.val = 3 ∨ x.val = 4 ∨ x.val = 5 by omega) with hx3 | hx4 | hx5
          · rw [show (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = b3 from Subtype.ext (Fin.ext hx3)]
            exact Fin.ext (hp3.trans (by decide : 4 = (rot345Perm 3).val))
          · rw [show (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = b4 from Subtype.ext (Fin.ext hx4)]
            exact Fin.ext (hp4.trans (by decide : 5 = (rot345Perm 4).val))
          · rw [show (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = b5 from Subtype.ext (Fin.ext hx5)]
            exact Fin.ext (hp5.trans (by decide : 3 = (rot345Perm 5).val))
        rw [hπ_eq]; exact hγ₃_mem
      · have hp4 : (π b4).1.val = 3 := by omega
        have hp5 : (π b5).1.val = 4 := by omega
        have hπ_eq : π = γ₃ * γ₃ := by
          apply Equiv.ext; rintro ⟨x, hx⟩; apply Subtype.ext
          have hxd : x.val / 3 = 1 := ((mem_colourClass_pbcg6 i.val x).mp hx).trans hi1
          have hxl : x.val < 6 := x.isLt
          rcases (show x.val = 3 ∨ x.val = 4 ∨ x.val = 5 by omega) with hx3 | hx4 | hx5
          · rw [show (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = b3 from Subtype.ext (Fin.ext hx3)]
            exact Fin.ext (hp3.trans (by decide : 5 = (rot345Perm (rot345Perm 3)).val))
          · rw [show (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = b4 from Subtype.ext (Fin.ext hx4)]
            exact Fin.ext (hp4.trans (by decide : 3 = (rot345Perm (rot345Perm 4)).val))
          · rw [show (⟨x, hx⟩ : ↥(colourClass 2 PBCG6 i.val)) = b5 from Subtype.ext (Fin.ext hx5)]
            exact Fin.ext (hp5.trans (by decide : 4 = (rot345Perm (rot345Perm 5)).val))
        rw [hπ_eq]; exact (localPhiGroup 2 PBCG6 i).mul_mem hγ₃_mem hγ₃_mem
  · have hex_equiv : Nonempty (Fin 3 ≃ ↥(colourClass 2 PBCG6 i.val)) := by
      have hi_cases : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
      rcases hi_cases with hi0 | hi1
      · exact ⟨{
          toFun := fun j ↦ ⟨⟨j.val, by omega⟩,
            (mem_colourClass_pbcg6 i.val ⟨j.val, by omega⟩).mpr (by dsimp; omega)⟩
          invFun := fun x ↦ ⟨x.1.val, by
            have hd := ((mem_colourClass_pbcg6 i.val x.1).mp x.2).trans hi0
            omega⟩
          left_inv := fun j ↦ Fin.ext rfl
          right_inv := fun x ↦ Subtype.ext (Fin.ext rfl) }⟩
      · exact ⟨{
          toFun := fun j ↦ ⟨⟨3 + j.val, by omega⟩,
            (mem_colourClass_pbcg6 i.val ⟨3 + j.val, by omega⟩).mpr (by dsimp; omega)⟩
          invFun := fun x ↦ ⟨x.1.val - 3, by
            have hd := ((mem_colourClass_pbcg6 i.val x.1).mp x.2).trans hi1
            have hl : x.1.val < 6 := x.1.isLt
            omega⟩
          left_inv := fun j ↦ Fin.ext (by dsimp; omega)
          right_inv := fun x ↦ Subtype.ext (Fin.ext (by
            have hd := ((mem_colourClass_pbcg6 i.val x.1).mp x.2).trans hi1
            dsimp; omega)) }⟩
    obtain ⟨e⟩ := hex_equiv
    calc Nat.card (localPhiGroup 2 PBCG6 i)
        ≤ Nat.card (Equiv.Perm ↥(colourClass 2 PBCG6 i.val)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.card (Equiv.Perm (Fin 3)) := (Nat.card_congr (Equiv.permCongr e)).symm
      _ = Fintype.card (Equiv.Perm (Fin 3)) := Nat.card_eq_fintype_card
      _ = 6 := by decide
      _ < (Fintype.card PBCG6) ^ 2 := by
          have hc6 : Fintype.card PBCG6 = 6 := Fintype.card_fin 6
          rw [hc6]; decide
  · simp only [pbcgPhi_pbcg6]
    by_cases h01 : (numbFin μ).val = 0 ∧ numbTupleVal ν = 1
    · right
      have hμ : (numbFin μ).val < numColours (pbcgPreord 2 PBCG6) := by omega
      refine ⟨hμ, localPermOfGlobal ⟨(numbFin μ).val, hμ⟩ swap01Perm hpres_swap01, fun s t ↦ ?_⟩
      rw [singleColourPerm_localPermOfGlobal _ swap01Perm hpres_swap01
        (fun x hx ↦ hfix_swap01 x (h01.1 ▸ hx))]
      dsimp only [pbcg6PhiRel]; rw [h01.1, h01.2]; simp only [and_self, ↓reduceIte]
    · by_cases h02 : (numbFin μ).val = 0 ∧ numbTupleVal ν = 2
      · right
        have hμ : (numbFin μ).val < numColours (pbcgPreord 2 PBCG6) := by omega
        refine ⟨hμ, localPermOfGlobal ⟨(numbFin μ).val, hμ⟩ rot012Perm hpres_rot012, fun s t ↦ ?_⟩
        rw [singleColourPerm_localPermOfGlobal _ rot012Perm hpres_rot012
          (fun x hx ↦ hfix_rot012 x (h02.1 ▸ hx))]
        dsimp only [pbcg6PhiRel]; rw [h02.1, h02.2]
        simp only [OfNat.ofNat_ne_one, and_false, and_self, ↓reduceIte]
      · by_cases h11 : (numbFin μ).val = 1 ∧ numbTupleVal ν = 1
        · right
          have hμ : (numbFin μ).val < numColours (pbcgPreord 2 PBCG6) := by omega
          refine ⟨hμ, localPermOfGlobal ⟨(numbFin μ).val, hμ⟩ rot345Perm hpres_rot345,
            fun s t ↦ ?_⟩
          rw [singleColourPerm_localPermOfGlobal _ rot345Perm hpres_rot345
            (fun x hx ↦ hfix_rot345 x (h11.1 ▸ hx))]
          dsimp only [pbcg6PhiRel]; rw [h11.1, h11.2]
          simp only [one_ne_zero, false_and, and_self, ↓reduceIte]
        · left; intro s t; dsimp only [pbcg6PhiRel]
          simp only [h01, h02, h11, ↓reduceIte, not_false_eq_true]

/-- **Intended-domain non-vacuity witness for `thm_pbcg` and `ordered_schreier_sims`**: `PBCG6`
is a 6-vertex, 2-coloured `oPBCG_2` structure whose global local-generator group `G(PBCG6)` is
non-abelian (`Γ_0 ≅ S_3`) while `Aut(PBCG6)` is non-trivial (`1 < |Aut(PBCG6)|`), and the `FPC`
formula produced by `thm_pbcg 2` generates `autTupleSubgroup (pbcgSig 2) PBCG6`. -/
theorem thm_pbcg_nonvacuous :
    IsOPBCG 2 PBCG6 ∧
    numColours (pbcgPreord 2 PBCG6) = 2 ∧
    (∃ g₁ ∈ pbcgGlobalGroup pbcg6_isOPBCG.isTotalPreord,
      ∃ g₂ ∈ pbcgGlobalGroup pbcg6_isOPBCG.isTotalPreord, ¬ Commute g₁ g₂) ∧
    1 < Nat.card (autSubgroup (pbcgSig 2) PBCG6) ∧
    ∃ (pLen : ℕ) (φ : fpcLogic.Formula (pbcgSig 2)
        (List.replicate pLen .numb ++ ([.elem] ++ [.elem]))),
      groupSpan (wp := List.replicate pLen .numb) (wt := [.elem])
        (fpcLogic.Realize PBCG6 φ) = autTupleSubgroup (pbcgSig 2) PBCG6 := by
  have hm2 : numColours (pbcgPreord 2 PBCG6) = 2 := (pbcg6_colourRank_eq 0).2
  have hpres_swap01 : ∀ x : PBCG6, (swap01Perm x).val / 3 = x.val / 3 := by
    intro x; fin_cases x <;> decide
  have hfix_swap01 : ∀ x : PBCG6, x.val / 3 ≠ 0 → swap01Perm x = x := by
    intro x; fin_cases x <;> decide
  have hpres_rot012 : ∀ x : PBCG6, (rot012Perm x).val / 3 = x.val / 3 := by
    intro x; fin_cases x <;> decide
  have hfix_rot012 : ∀ x : PBCG6, x.val / 3 ≠ 0 → rot012Perm x = x := by
    intro x; fin_cases x <;> decide
  let i0 : Fin (numColours (pbcgPreord 2 PBCG6)) := ⟨0, by omega⟩
  have hswap_glob : swap01Perm ∈ pbcgGlobalGroup pbcg6_isOPBCG.isTotalPreord := by
    have hγ : localPermOfGlobal i0 swap01Perm hpres_swap01 ∈ localPhiGroup 2 PBCG6 i0 := by
      refine Subgroup.subset_closure ⟨natToNumbTuple PBCG6 2 1, fun a b ↦ ?_⟩
      rw [pbcgPhi_pbcg6]
      have hv1 : numbTupleVal (natToNumbTuple PBCG6 2 1) = 1 :=
        numbTupleVal_natToNumbTuple (by decide)
      dsimp only [pbcg6PhiRel]
      have hμ0 : (numbFin (mkNumb ⟨i0.val, lt_of_lt_of_le i0.isLt
          ((numColours_le_card _).trans (Nat.le_succ _))⟩ : SortVal PBCG6 .numb)).val = 0 := rfl
      rw [hμ0, hv1]; simp only [and_self, ↓reduceIte]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [← singleColourPerm_localPermOfGlobal i0 swap01Perm hpres_swap01 hfix_swap01,
      pbcgGlobalGroup_eq]
    exact singleColourPerm_mem_prodLocalSubgroup pbcg6_isTotalPreord (localPhiGroup 2 PBCG6) i0 hγ
  have hrot_glob : rot012Perm ∈ pbcgGlobalGroup pbcg6_isOPBCG.isTotalPreord := by
    have hγ : localPermOfGlobal i0 rot012Perm hpres_rot012 ∈ localPhiGroup 2 PBCG6 i0 := by
      refine Subgroup.subset_closure ⟨natToNumbTuple PBCG6 2 2, fun a b ↦ ?_⟩
      rw [pbcgPhi_pbcg6]
      have hv2 : numbTupleVal (natToNumbTuple PBCG6 2 2) = 2 :=
        numbTupleVal_natToNumbTuple (by decide)
      dsimp only [pbcg6PhiRel]
      have hμ0 : (numbFin (mkNumb ⟨i0.val, lt_of_lt_of_le i0.isLt
          ((numColours_le_card _).trans (Nat.le_succ _))⟩ : SortVal PBCG6 .numb)).val = 0 := rfl
      rw [hμ0, hv2]; simp only [OfNat.ofNat_ne_one, and_false, ↓reduceIte, and_self]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [← singleColourPerm_localPermOfGlobal i0 rot012Perm hpres_rot012 hfix_rot012,
      pbcgGlobalGroup_eq]
    exact singleColourPerm_mem_prodLocalSubgroup pbcg6_isTotalPreord (localPhiGroup 2 PBCG6) i0 hγ
  have hnot_comm : ¬ Commute swap01Perm rot012Perm := fun hc ↦ by
    have h0 := Equiv.Perm.ext_iff.mp (hc : swap01Perm * rot012Perm = _) 0
    exact (by decide : (swap01Perm * rot012Perm) 0 ≠ (rot012Perm * swap01Perm) 0) h0
  have hrot345_aut : rot345Perm ∈ autSubgroup (pbcgSig 2) PBCG6 := by
    rw [mem_autSubgroup_iff]
    intro w R xs
    cases R with
    | edge =>
      let x : PBCG6 := xs ⟨0, by decide⟩; let y : PBCG6 := xs ⟨1, by decide⟩
      have hxs : xs = consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple) := by
        ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      have hm : mapTuple rot345Perm xs =
        consTuple (s := .elem) (rot345Perm x) (consTuple (s := .elem) (rot345Perm y) nilTuple) :=
        by rw [hxs]; ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      rw [hm, hxs]
      change pbcgEdge 2 PBCG6 (rot345Perm x) (rot345Perm y) ↔ pbcgEdge 2 PBCG6 x y
      rw [pbcgEdge_pbcg6, pbcgEdge_pbcg6]
      exact (show ∀ a b : Fin 6,
        pbcg6EdgeRel (rot345Perm a) (rot345Perm b) ↔ pbcg6EdgeRel a b by
          dsimp only [pbcg6EdgeRel]; decide) x y
    | preord =>
      let x : PBCG6 := xs ⟨0, by decide⟩; let y : PBCG6 := xs ⟨1, by decide⟩
      have hxs : xs = consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple) := by
        ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      have hm : mapTuple rot345Perm xs =
        consTuple (s := .elem) (rot345Perm x) (consTuple (s := .elem) (rot345Perm y) nilTuple) :=
        by rw [hxs]; ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      rw [hm, hxs]
      change pbcgPreord 2 PBCG6 (rot345Perm x) (rot345Perm y) ↔ pbcgPreord 2 PBCG6 x y
      rw [pbcgPreord_pbcg6, pbcgPreord_pbcg6]
      exact (show ∀ a b : Fin 6,
        (rot345Perm a).val / 3 ≤ (rot345Perm b).val / 3 ↔ a.val / 3 ≤ b.val / 3 by decide) x y
    | phi =>
      let μ_ν := splitTupleLeft (w₁ := List.replicate 3 .numb) xs
      let xy := splitTupleRight (w₁ := List.replicate 3 .numb) xs
      let μ := μ_ν ⟨0, by decide⟩
      let ν : Tuple PBCG6 (List.replicate 2 .numb) := fun j ↦ μ_ν j.succ
      let x : PBCG6 := xy ⟨0, by decide⟩; let y : PBCG6 := xy ⟨1, by decide⟩
      have hxs : xs =
          appendTuple (consTuple μ ν)
            (consTuple (s := .elem) x (consTuple (s := .elem) y nilTuple)) := by
        rw [← appendTuple_splitTuple xs]; congr 1
        · ext ⟨j, hj⟩; cases j <;> rfl
        · ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      have hm : mapTuple rot345Perm xs =
          appendTuple (consTuple μ ν)
            (consTuple (s := .elem) (rot345Perm x)
              (consTuple (s := .elem) (rot345Perm y) nilTuple)) := by
        rw [hxs, mapTuple_append]; congr 1
        · exact mapTuple_replicate_numb_self (k := 3) rot345Perm (consTuple μ ν)
        · ext ⟨j, hj⟩; match j with | 0 => rfl | 1 => rfl
      rw [hm, hxs]
      change pbcgPhi 2 PBCG6 μ ν (rot345Perm x) (rot345Perm y) ↔ pbcgPhi 2 PBCG6 μ ν x y
      rw [pbcgPhi_pbcg6, pbcgPhi_pbcg6]
      dsimp only [pbcg6PhiRel]
      split_ifs with h1 h2 h3
      · exact (show ∀ a b : Fin 6,
          (swap01Perm (rot345Perm a) = rot345Perm b ↔ swap01Perm a = b) by decide) x y
      · exact (show ∀ a b : Fin 6,
          (rot012Perm (rot345Perm a) = rot345Perm b ↔ rot012Perm a = b) by decide) x y
      · exact (show ∀ a b : Fin 6,
          (rot345Perm (rot345Perm a) = rot345Perm b ↔ rot345Perm a = b) by decide) x y
      · exact Iff.rfl
  have hcard_gt1 : 1 < Nat.card (autSubgroup (pbcgSig 2) PBCG6) := by
    let f : Bool → ↥(autSubgroup (pbcgSig 2) PBCG6) :=
      fun b ↦ if b then ⟨rot345Perm, hrot345_aut⟩ else ⟨1, (autSubgroup (pbcgSig 2) PBCG6).one_mem⟩
    have hinj : Function.Injective f := by
      rintro (_ | _) (_ | _) heq <;> try rfl
      · have h3 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) 3
        exact False.elim ((by decide : (1 : Equiv.Perm PBCG6) 3 ≠ rot345Perm 3) h3)
      · have h3 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) 3
        exact False.elim ((by decide : rot345Perm 3 ≠ (1 : Equiv.Perm PBCG6) 3) h3)
    have hle : Nat.card Bool ≤ Nat.card (autSubgroup (pbcgSig 2) PBCG6) :=
      Nat.card_le_card_of_injective f hinj
    have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
    omega
  rcases thm_pbcg 2 with ⟨pLen, φ, hφ⟩
  exact ⟨pbcg6_isOPBCG, hm2, ⟨swap01Perm, hswap_glob, rot012Perm, hrot_glob, hnot_comm⟩,
    hcard_gt1, pLen, φ, hφ PBCG6 pbcg6_isOPBCG⟩

/-- **Intended-domain non-vacuity witness for `WitnessesAccessibility`,
`thm_ordered_schreier_sims`, and `corol_use_of_ord_op`**: on `PBCG6`, `Aut(PBCG6)` is `4`-accessible
from the abelian centre `Z(PBCG6)` with `1 < |Aut(PBCG6)|`, and both `thm_ordered_schreier_sims`
(in `FP + ord`) and `corol_use_of_ord_op` (in `FPC`) produce formulas generating `Aut(PBCG6)`. -/
theorem ordered_schreier_sims_nonvacuous :
    let G : ∀ (A : Type) [Fintype A] [TypedStructure (pbcgSig 2) A],
        Subgroup (Equiv.Perm (Tuple A [.elem])) := fun A _ _ ↦ by
      classical
      exact if h : IsOPBCG 2 A then
        (pbcgCentreGroup h.isTotalPreord).map (elemSinglePermEquiv A).toMonoidHom
      else ⊥
    let H : ∀ (A : Type) [Fintype A] [TypedStructure (pbcgSig 2) A],
        Subgroup (Equiv.Perm (Tuple A [.elem])) :=
      fun A _ _ ↦ autTupleSubgroup (pbcgSig 2) A
    DefinesOrderedGenSet fpcLogic (IsOPBCG 2) [.elem] G ∧
    WitnessesAccessibility fpcLogic (IsOPBCG 2) 4 [.elem] G H ∧
    DefinesOrderedGenSet fpOrdLogic (IsOPBCG 2) [.elem] H ∧
    DefinesOrderedGenSet fpcLogic (IsOPBCG 2) [.elem] H ∧
    1 < Nat.card (H PBCG6) := by
  intro G H
  have hG_fpc : DefinesOrderedGenSet fpcLogic (IsOPBCG 2) [.elem] G := (corol_centre_ordered 2).2.2
  have hAcc_fpc : WitnessesAccessibility fpcLogic (IsOPBCG 2) 4 [.elem] G H :=
    pbcg_witnessesAccessibility (k := 2) (by decide)
  have hG_ord : DefinesOrderedGenSet fpOrdLogic (IsOPBCG 2) [.elem] G := by
    rcases hG_fpc with ⟨pLen, ⟨φ, _⟩, hφ⟩
    exact ⟨pLen, φ, hφ⟩
  have hAcc_ord : WitnessesAccessibility fpOrdLogic (IsOPBCG 2) 4 [.elem] G H := by
    rcases hAcc_fpc with ⟨⟨φ, _⟩, hφ⟩
    exact ⟨φ, hφ⟩
  have hH_ord := thm_ordered_schreier_sims _ _ _ _ _ hG_ord hAcc_ord
  have hH_fpc := thm_pbcg 2
  have hcard : 1 < Nat.card (H PBCG6) := by
    obtain ⟨_, _, _, hgt1, _⟩ := thm_pbcg_nonvacuous
    dsimp only [H]; rw [autTupleSubgroup_eq]
    have hinj : Function.Injective (elemSinglePermEquiv PBCG6).toMonoidHom :=
      (elemSinglePermEquiv PBCG6).injective
    let e : ↥(autSubgroup (pbcgSig 2) PBCG6) ≃
        ↥((autSubgroup (pbcgSig 2) PBCG6).map (elemSinglePermEquiv PBCG6).toMonoidHom) :=
      { toFun := fun x ↦ ⟨elemSinglePermEquiv PBCG6 x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨(elemSinglePermEquiv PBCG6).symm y.1, by
          rcases y.2 with ⟨x, hx, heq⟩
          have : (elemSinglePermEquiv PBCG6).symm y.1 = x := by
            rw [← heq]; exact (elemSinglePermEquiv PBCG6).symm_apply_apply x
          rwa [this]⟩
        left_inv := fun x ↦ Subtype.ext ((elemSinglePermEquiv PBCG6).symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext ((elemSinglePermEquiv PBCG6).apply_symm_apply y.1) }
    rwa [← Nat.card_congr e]
  exact ⟨hG_fpc, hAcc_fpc, hH_ord, hH_fpc, hcard⟩

/-! ### Non-Vacuity Witness for `lem_accessible_schreier_sims` (`Stab_{S_4}(3) ≤ S_4`) -/

private noncomputable def s4PermList : List (Equiv.Perm (Fin 4)) :=
  (List.finRange (Fintype.card (Equiv.Perm (Fin 4)))).map
    (Fintype.equivFin (Equiv.Perm (Fin 4))).symm

private noncomputable def s4GenList : List ℕ :=
  s4PermList.flatMap permToNatList

/-- **Intended-domain non-vacuity witness for `lem_accessible_schreier_sims`**: on `Fin 4`, the
point stabilizer `K = {σ ∈ Sym(Fin 4) | σ 3 = 3} ≅ S_3` (`|K| = 6 > 1`, non-abelian) forms a
`1`-adequate chain of length `1` and index `[S_4 : K] = 4 ≤ 4^1` inside `G = ⊤ = Sym(Fin 4)`, and
`lem_accessible_schreier_sims` produces a polynomial-time
(`Turing.MultiTapeTM.ComputableInPolyTime`) algorithm outputting a generating set for `K`. -/
theorem accessible_schreier_sims_nonvacuous :
    let K : Subgroup (Equiv.Perm (Fin (4 ^ 1))) :=
      { carrier := {σ | σ ⟨3, by decide⟩ = ⟨3, by decide⟩}
        mul_mem' := fun {a b} ha hb ↦ by
          change a (b ⟨3, by decide⟩) = ⟨3, by decide⟩; rw [hb, ha]
        one_mem' := rfl
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ ⟨3, by decide⟩ = ⟨3, by decide⟩
          have ha' : a ⟨3, by decide⟩ = ⟨3, by decide⟩ := ha
          exact (congrArg (⇑a⁻¹) ha'.symm).trans
            (by change (a⁻¹ * a) ⟨3, by decide⟩ = ⟨3, by decide⟩; simp) }
    let Kc : Fin 2 → Subgroup (Equiv.Perm (Fin (4 ^ 1))) :=
      fun i ↦ if i.val = 0 then ⊤ else K
    1 < Nat.card K ∧
    K < ⊤ ∧
    IsKAdequateChain 4 1 Kc ∧
    ∃ alg : List Bool → List ℕ,
      ComputableInPolyTime alg encBits encNatList ∧
      ∀ w : List Bool, Subgroup.closure (decodePermFinset (4 ^ 1) (alg w) : Set _) = K := by
  intro K Kc
  let domSize : List Bool → ℕ := fun _ ↦ 4
  let chainLen : List Bool → ℕ := fun _ ↦ 1
  have hdom : ComputableInPolyTime domSize encBits encUnary :=
    computableInPolyTime_const encBits encUnary 4
  have hlen : ComputableInPolyTime chainLen encBits encUnary :=
    computableInPolyTime_const encBits encUnary 1
  have hgenG : ComputableInPolyTime (fun _ : List Bool ↦ s4GenList) encBits encNatList :=
    computableInPolyTime_const encBits encNatList s4GenList
  let E_in := encPair (encPair encBits encUnary) encNatList
  have hdecK : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × List ℕ ↦ decide (p.2.getD 3 0 = 3)) E_in encBool :=
    ((((computableInPolyTime_snd (encPair encBits encUnary) encNatList).prodMk
      (computableInPolyTime_const E_in encUnary 3)).comp
      computableInPolyTime_getD_binNatList).prodMk
      (computableInPolyTime_const E_in encNat 3)).comp computableInPolyTime_eq_binNat
  obtain ⟨alg, halg_poly, halg_corr⟩ :=
    lem_accessible_schreier_sims 1 1 domSize chainLen (fun _ ↦ s4GenList)
      (fun p ↦ decide (p.2.getD 3 0 = 3)) hdom hlen hgenG hdecK
  have hcard_K : 1 < Nat.card K := by
    let sw : Equiv.Perm (Fin (4 ^ 1)) := Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
    have hsw : sw ∈ K := by
      change (Equiv.swap (⟨0, by decide⟩ : Fin 4) ⟨1, by decide⟩) ⟨3, by decide⟩ = ⟨3, by decide⟩
      decide
    let f : Bool → ↥K := fun b ↦ if b then ⟨sw, hsw⟩ else ⟨1, K.one_mem⟩
    have hinj : Function.Injective f := by
      rintro (_ | _) (_ | _) heq <;> try rfl
      · have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) ⟨0, by decide⟩
        exact False.elim ((by decide : (1 : Equiv.Perm (Fin 4)) ⟨0, by decide⟩ ≠
          sw ⟨0, by decide⟩) h0)
      · have h0 := Equiv.Perm.ext_iff.mp (congrArg Subtype.val heq) ⟨0, by decide⟩
        exact False.elim ((by decide : sw ⟨0, by decide⟩ ≠
          (1 : Equiv.Perm (Fin 4)) ⟨0, by decide⟩) h0)
    have hle : Nat.card Bool ≤ Nat.card K := Nat.card_le_card_of_injective f hinj
    have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
    omega
  have hK_lt_top : K < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro heq
    let sw3 : Equiv.Perm (Fin (4 ^ 1)) := Equiv.swap ⟨0, by decide⟩ ⟨3, by decide⟩
    have hmem : sw3 ∈ K := heq.symm ▸ Subgroup.mem_top sw3
    have h3 : sw3 ⟨3, by decide⟩ = ⟨3, by decide⟩ := hmem
    exact (by decide : sw3 ⟨3, by decide⟩ ≠ ⟨3, by decide⟩) h3
  have hadeq : IsKAdequateChain 4 1 Kc := by
    rw [isKAdequateChain_def]
    refine ⟨?_, by decide, fun i ↦ ?_⟩
    · intro a b hab
      have hab' : a.val ≤ b.val := hab
      dsimp only [Kc]
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · simp only [ha, hb, ↓reduceIte, le_rfl]
      · simp only [ha, hb, ↓reduceIte, le_top]
      · omega
      · simp only [ha, hb, ↓reduceIte, le_rfl]
    · fin_cases i
      change K.relIndex ⊤ ≤ 4 ^ 1
      let proj : ↥(⊤ : Subgroup (Equiv.Perm (Fin 4))) ⧸ K.subgroupOf ⊤ → Fin 4 :=
        Quotient.lift (fun σ ↦ σ.1 ⟨3, by decide⟩) fun a b hab ↦ by
          have hab' : (a.1⁻¹ * b.1) ⟨3, by decide⟩ = ⟨3, by decide⟩ :=
            QuotientGroup.leftRel_apply.mp hab
          calc a.1 ⟨3, by decide⟩
              = (a.1 * (a.1⁻¹ * b.1)) ⟨3, by decide⟩ := (congrArg a.1 hab').symm
            _ = b.1 ⟨3, by decide⟩ := by simp
      have hinj : Function.Injective proj := by
        intro q₁ q₂ hp
        obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        change (a.1⁻¹ * b.1) ⟨3, by decide⟩ = ⟨3, by decide⟩
        change a.1 ⟨3, by decide⟩ = b.1 ⟨3, by decide⟩ at hp
        calc (a.1⁻¹ * b.1) ⟨3, by decide⟩
            = a.1⁻¹ (b.1 ⟨3, by decide⟩) := rfl
          _ = a.1⁻¹ (a.1 ⟨3, by decide⟩) := by rw [← hp]
          _ = (a.1⁻¹ * a.1) ⟨3, by decide⟩ := rfl
          _ = ⟨3, by decide⟩ := by simp
      calc K.relIndex ⊤
          = Nat.card (↥(⊤ : Subgroup (Equiv.Perm (Fin 4))) ⧸ K.subgroupOf ⊤) := rfl
        _ ≤ Nat.card (Fin 4) := Nat.card_le_card_of_injective proj hinj
        _ = 4 ^ 1 := by simp
  have hgen_top : Subgroup.closure
      (decodePermFinset (4 ^ 1) s4GenList : Set (Equiv.Perm (Fin (4 ^ 1)))) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    apply Subgroup.subset_closure
    rw [Finset.mem_coe, mem_decodePermFinset_iff_natListToPerm]
    let idx := Fintype.equivFin (Equiv.Perm (Fin 4)) σ
    have hplen : s4PermList.length = Fintype.card (Equiv.Perm (Fin 4)) := by simp [s4PermList]
    have hflat_len : ∀ l : List (Equiv.Perm (Fin 4)),
        (l.flatMap permToNatList).length = l.length * 4 := fun l ↦ by
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        rw [List.flatMap_cons, List.length_append, permToNatList_length, ih, List.length_cons]
        omega
    refine ⟨idx.val, ?_, ?_⟩
    · rw [s4GenList, hflat_len, hplen]
      have := idx.isLt; omega
    · have hslice : natListSlice s4GenList (idx.val * 4) 4 = permToNatList σ := by
        have hflat : ∀ (l : List (Equiv.Perm (Fin 4))) (k : ℕ) (hk : k < l.length),
            natListSlice (l.flatMap permToNatList) (k * 4) 4 = permToNatList (l[k]) := by
          intro l; induction l with
          | nil => intro _ hk; simp at hk
          | cons hd tl ih =>
            intro k hk
            rcases k with _ | k'
            · simp only [zero_mul, List.flatMap_cons, List.getElem_cons_zero]
              apply List.ext_getElem (by rw [natListSlice_length, permToNatList_length])
              intro j h1 h2
              have hj4 : j < 4 := by rwa [natListSlice_length] at h1
              rw [natListSlice_getElem _ _ _ _ h1, zero_add, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [permToNatList_length]; exact hj4)]
              simp [show j < (permToNatList hd).length by rw [permToNatList_length]; exact hj4]
            · simp only [List.flatMap_cons, List.getElem_cons_succ]
              have hk' : k' < tl.length := Nat.lt_of_succ_lt_succ hk
              rw [← ih k' hk']
              apply List.ext_getElem (by rw [natListSlice_length, natListSlice_length])
              intro j h1 h2
              rw [natListSlice_getElem _ _ _ _ h1, natListSlice_getElem _ _ _ _ h2,
                List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [permToNatList_length]; omega),
                permToNatList_length]
              congr 2; omega
        have hs4_get : ∀ (i : Fin (Fintype.card (Equiv.Perm (Fin 4))))
            (hi : i.val < s4PermList.length),
            s4PermList[i.val]'hi = (Fintype.equivFin (Equiv.Perm (Fin 4))).symm i := by
          unfold s4PermList
          intro i hi
          simp
        rw [s4GenList, hflat s4PermList idx.val (by rw [hplen]; exact idx.isLt),
          hs4_get idx (by rw [hplen]; exact idx.isLt)]
        exact congrArg permToNatList
          ((Fintype.equivFin (Equiv.Perm (Fin 4))).symm_apply_apply σ)
      change natListToPerm 4 (natListSlice s4GenList (idx.val * 4) 4) = some σ
      rw [hslice]; exact natListToPerm_permToNatList σ
  refine ⟨hcard_K, hK_lt_top, hadeq, alg, halg_poly, fun w ↦ ?_⟩
  exact halg_corr w ⊤ K Kc rfl rfl hadeq hgen_top fun i hi σ _ ↦ by
    have hi0 : i = 0 := by dsimp [chainLen] at hi; omega
    subst hi0
    simp only [Kc, Nat.succ_ne_zero, ↓reduceIte, decide_eq_true_eq]
    rw [permToNatList_getD σ ⟨3, by decide⟩]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩

end Papers.arxiv_2609_00499
