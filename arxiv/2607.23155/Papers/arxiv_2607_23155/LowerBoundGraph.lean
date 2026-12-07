module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasine Babu, Pratik Ghosal, Cipriyano
   Simoes, "Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155,
   https://arxiv.org/abs/2607.23155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23155.LowerBoundTree

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Unit Halin Graph Family `G_r` and Claim `clm:unit-mvc` (Section 3, Part 1)

This module constructs the `r`-unit Halin graph `G_r` (`r ≥ 1`) from the tree and planar rotation
of `LowerBoundTree`, establishes exact neighborhood classifications, and proves Claim `clm:unit-mvc`
(`mvc(G_r) = 3r + 2` with a unique minimum vertex cover).
-/

public section

namespace Papers.arxiv_2607_23155

open SimpleGraph

/-! ### 1. Outer Cycle and Halin Graph `G_r` -/

section HalinFamilyConstruction

/-- Outer cycle map `ZMod (4r + 2) → LowerBoundVert r` (`x, y, a_{11}, a_{14}, …`). -/
def lowerBoundCycle (r : ℕ) (idx : ZMod (4 * r + 2)) : LowerBoundVert r :=
  if _ : idx.val = 0 then .x
  else if _ : idx.val = 1 then .y
  else
    have hlt : idx.val < 4 * r + 2 := ZMod.val_lt idx
    let q : Fin r := ⟨(idx.val - 2) / 4, by omega⟩
    let rem := (idx.val - 2) % 4
    if rem = 0 then .unit q 0
    else if rem = 1 then .unit q 3
    else if rem = 2 then .unit q 4
    else .unit q 5

/-- Value of `lowerBoundCycle r 0`. -/
theorem lowerBoundCycle_val_zero (r : ℕ) : lowerBoundCycle r 0 = .x := by
  simp [lowerBoundCycle]

/-- Value of `lowerBoundCycle r 1`. -/
theorem lowerBoundCycle_val_one (r : ℕ) : lowerBoundCycle r 1 = .y := by
  have _ : Fact (1 < 4 * r + 2) := ⟨by omega⟩
  simp [lowerBoundCycle, ZMod.val_one]

/-- Value of `lowerBoundCycle r` on the 4 leaf slots of unit `i`. -/
theorem lowerBoundCycle_unit (r : ℕ) (i : Fin r) (m : ℕ) (hm : m < 4) :
    lowerBoundCycle r ((4 * i.val + 2 + m : ℕ) : ZMod (4 * r + 2)) =
      if m = 0 then .unit i 0
      else if m = 1 then .unit i 3
      else if m = 2 then .unit i 4
      else .unit i 5 := by
  have hlt : 4 * i.val + 2 + m < 4 * r + 2 := by omega
  have hval : (((4 * i.val + 2 + m : ℕ) : ZMod (4 * r + 2)).val) = 4 * i.val + 2 + m := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hq : (4 * i.val + 2 + m - 2) / 4 = i.val := by omega
  have hrem : (4 * i.val + 2 + m - 2) % 4 = m := by omega
  have hne0 : 4 * i.val + 2 + m ≠ 0 := by omega
  have hne1 : 4 * i.val + 2 + m ≠ 1 := by omega
  have hfin : (⟨(4 * i.val + 2 + m - 2) / 4, by omega⟩ : Fin r) = i := Fin.ext hq
  dsimp only [lowerBoundCycle]
  simp only [hval, hne0, hne1, ↓reduceDIte, hrem, hfin]

private lemma lowerBoundCycle_u0 (r : ℕ) (i : Fin r) :
    lowerBoundCycle r ((4 * i.val + 2 + 0 : ℕ) : ZMod (4 * r + 2)) = .unit i 0 := by
  simpa using lowerBoundCycle_unit r i 0 (by omega)

private lemma lowerBoundCycle_u3 (r : ℕ) (i : Fin r) :
    lowerBoundCycle r ((4 * i.val + 2 + 1 : ℕ) : ZMod (4 * r + 2)) = .unit i 3 := by
  simpa using lowerBoundCycle_unit r i 1 (by omega)

private lemma lowerBoundCycle_u4 (r : ℕ) (i : Fin r) :
    lowerBoundCycle r ((4 * i.val + 2 + 2 : ℕ) : ZMod (4 * r + 2)) = .unit i 4 := by
  simpa using lowerBoundCycle_unit r i 2 (by omega)

private lemma lowerBoundCycle_u5 (r : ℕ) (i : Fin r) :
    lowerBoundCycle r ((4 * i.val + 2 + 3 : ℕ) : ZMod (4 * r + 2)) = .unit i 5 := by
  simpa using lowerBoundCycle_unit r i 3 (by omega)

private lemma lowerBoundTree_isInternal_iff {r : ℕ} (v : LowerBoundVert r) :
    IsTreeInternal (lowerBoundTree r) v ↔
      v = .z ∨ ∃ i : Fin r, v = .unit i 1 ∨ v = .unit i 2 := by
  constructor
  · intro hv
    by_contra hnot
    have hleaf : v = .x ∨ v = .y ∨ ∃ i : Fin r, v = .unit i 0 ∨ v = .unit i 3 ∨
        v = .unit i 4 ∨ v = .unit i 5 := by
      cases v with
      | x => exact Or.inl rfl
      | y => exact Or.inr (Or.inl rfl)
      | z => exact absurd (Or.inl rfl) hnot
      | unit i k =>
        rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr ⟨i, Or.inl rfl⟩)
        · exact absurd (Or.inr ⟨i, Or.inl rfl⟩) hnot
        · exact absurd (Or.inr ⟨i, Or.inr rfl⟩) hnot
        · exact Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)
        · exact Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)
        · exact Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)
    rcases isTreeInternal_iff.mp hv with ⟨w₁, w₂, hne, h1, h2⟩
    exact hne ((lowerBoundTree_leaf_unique hleaf h1).trans
      (lowerBoundTree_leaf_unique hleaf h2).symm)
  · rintro (rfl | ⟨i, rfl | rfl⟩)
    · exact isTreeInternal_iff.mpr ⟨.x, .y, by rintro ⟨⟩, lbTree_adj_x_z.symm, lbTree_adj_y_z.symm⟩
    · exact isTreeInternal_iff.mpr ⟨.unit i 0, .unit i 2, by rintro ⟨⟩,
        (lbTree_adj_u0_u1 i).symm, lbTree_adj_u1_u2 i⟩
    · exact isTreeInternal_iff.mpr ⟨.unit i 3, .unit i 4, by rintro ⟨⟩,
        lbTree_adj_u2_u3 i, lbTree_adj_u2_u4 i⟩

private lemma lowerBoundTree_isLeaf_iff {r : ℕ} (v : LowerBoundVert r) :
    IsTreeLeaf (lowerBoundTree r) v ↔
      v = .x ∨ v = .y ∨ ∃ i : Fin r, v = .unit i 0 ∨ v = .unit i 3 ∨
        v = .unit i 4 ∨ v = .unit i 5 := by
  constructor
  · intro hv
    by_contra hnot
    have hint : IsTreeInternal (lowerBoundTree r) v := by
      rw [lowerBoundTree_isInternal_iff]
      cases v with
      | x => exact absurd (Or.inl rfl) hnot
      | y => exact absurd (Or.inr (Or.inl rfl)) hnot
      | z => exact Or.inl rfl
      | unit i k =>
        rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)) hnot
        · exact Or.inr ⟨i, Or.inl rfl⟩
        · exact Or.inr ⟨i, Or.inr rfl⟩
        · exact absurd (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)) hnot
        · exact absurd (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)) hnot
        · exact absurd (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)) hnot
    exact not_isTreeInternal_of_isTreeLeaf hv hint
  · intro hleaf
    have hne : v ≠ .z := by
      rcases hleaf with rfl | rfl | ⟨i, rfl | rfl | rfl | rfl⟩
      · exact lb_x_ne_z
      · exact lb_y_ne_z
      all_goals exact lb_unit_ne_z i _
    exact isTreeLeaf_iff.mpr ⟨lowerBoundParent r v,
      (lowerBoundTree_adj_iff ..).mpr (Or.inl ⟨hne, rfl⟩),
      fun _ hy ↦ lowerBoundTree_leaf_unique hleaf hy⟩

/-- Explicit `HalinGraph` structure for the `r`-unit graph `G_r` (`r ≥ 1`). -/
def halinLowerBound (r : ℕ) (hr : 1 ≤ r) : HalinGraph (LowerBoundVert r) where
  tree := lowerBoundTree r
  isTree := lowerBoundTree_isTree r
  no_deg_two v hv := by
    rcases (lowerBoundTree_isInternal_iff v).mp hv with rfl | ⟨i, rfl | rfl⟩
    · refine ⟨.x, .y, .unit ⟨0, hr⟩ 1, by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩,
        lbTree_adj_x_z.symm, lbTree_adj_y_z.symm, adj_z_unit0 hr⟩
    · refine ⟨leftSpine i, .unit i 0, .unit i 2, leftSpine_ne_unit_zero i, leftSpine_ne_unit_two i,
        by rintro ⟨⟩, adj_leftSpine i, (lbTree_adj_u0_u1 i).symm, lbTree_adj_u1_u2 i⟩
    · refine ⟨.unit i 3, .unit i 4, .unit i 5, by rintro ⟨⟩, by rintro ⟨⟩, by rintro ⟨⟩,
        lbTree_adj_u2_u3 i, lbTree_adj_u2_u4 i, lbTree_adj_u2_u5 i⟩
  exists_internal := ⟨.z, (lowerBoundTree_isInternal_iff .z).mpr (Or.inl rfl)⟩
  rot :=
    have _ : Nontrivial (LowerBoundVert r) := ⟨⟨.x, .y, by rintro ⟨⟩⟩⟩
    mkTreePlanarRotation (lowerBoundTree_isTree r) (lbRotPerm r hr)
      (lbRotPerm_fst hr) (lbRotPerm_sameCycle_of_fst_eq hr) (lbFacePerm_sameCycle hr)
  cycleLen := 4 * r + 2
  three_le_cycleLen := by omega
  cycle := lowerBoundCycle r
  cycle_injective := by
    intro a b hab
    apply ZMod.val_injective
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    dsimp only [lowerBoundCycle] at hab
    by_cases ha0 : a.val = 0
    · simp only [ha0, ↓reduceDIte] at hab
      by_cases hb0 : b.val = 0
      · omega
      · simp only [hb0, ↓reduceDIte] at hab
        by_cases hb1 : b.val = 1
        · simp only [hb1, ↓reduceDIte] at hab; cases hab
        · simp only [hb1, ↓reduceDIte] at hab; split_ifs at hab
    · simp only [ha0, ↓reduceDIte] at hab
      by_cases ha1 : a.val = 1
      · simp only [ha1, ↓reduceDIte] at hab
        by_cases hb0 : b.val = 0
        · simp only [hb0, ↓reduceDIte] at hab; cases hab
        · simp only [hb0, ↓reduceDIte] at hab
          by_cases hb1 : b.val = 1
          · omega
          · simp only [hb1, ↓reduceDIte] at hab; split_ifs at hab
      · simp only [ha1, ↓reduceDIte] at hab
        by_cases hb0 : b.val = 0
        · simp only [hb0, ↓reduceDIte] at hab; split_ifs at hab
        · simp only [hb0, ↓reduceDIte] at hab
          by_cases hb1 : b.val = 1
          · simp only [hb1, ↓reduceDIte] at hab; split_ifs at hab
          · simp only [hb1, ↓reduceDIte] at hab
            have hrem_a : (a.val - 2) % 4 < 4 := Nat.mod_lt _ (by omega)
            have hrem_b : (b.val - 2) % 4 < 4 := Nat.mod_lt _ (by omega)
            interval_cases hma : (a.val - 2) % 4 <;>
            interval_cases hmb : (b.val - 2) % 4 <;>
            simp only [Nat.reduceEqDiff, ↓reduceIte] at hab <;>
            first
            | exact absurd (LowerBoundVert.unit.inj hab).2 (by decide)
            | (have hq := congrArg Fin.val (LowerBoundVert.unit.inj hab).1
               dsimp only at hq; omega)
  isTreeLeaf_iff_mem_range v := by
    rw [lowerBoundTree_isLeaf_iff v, Set.mem_range]
    constructor
    · rintro (rfl | rfl | ⟨i, rfl | rfl | rfl | rfl⟩)
      · exact ⟨0, lowerBoundCycle_val_zero r⟩
      · exact ⟨1, lowerBoundCycle_val_one r⟩
      · exact ⟨((4 * i.val + 2 + 0 : ℕ) : ZMod (4 * r + 2)), lowerBoundCycle_u0 r i⟩
      · exact ⟨((4 * i.val + 2 + 1 : ℕ) : ZMod (4 * r + 2)), lowerBoundCycle_u3 r i⟩
      · exact ⟨((4 * i.val + 2 + 2 : ℕ) : ZMod (4 * r + 2)), lowerBoundCycle_u4 r i⟩
      · exact ⟨((4 * i.val + 2 + 3 : ℕ) : ZMod (4 * r + 2)), lowerBoundCycle_u5 r i⟩
    · rintro ⟨idx, rfl⟩
      dsimp only [lowerBoundCycle]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨_, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨_, Or.inr (Or.inl rfl)⟩)
      · exact Or.inr (Or.inr ⟨_, Or.inr (Or.inr (Or.inl rfl))⟩)
      · exact Or.inr (Or.inr ⟨_, Or.inr (Or.inr (Or.inr rfl))⟩)
  cycle_respects_rot idx d hd := by
    rw [mkTreePlanarRotation_facePerm]
    let fp := dartRev (lowerBoundTree r) * lbRotPerm r hr
    have hfp1 : ∀ x : (lowerBoundTree r).Dart, (fp ^ 1) x = fp x := fun x ↦ by rw [pow_one]
    have hfp2 : ∀ x : (lowerBoundTree r).Dart, (fp ^ 2) x = fp (fp x) := fun x ↦ by
      rw [pow_two, Equiv.Perm.mul_apply]
    have hfp3 : ∀ x : (lowerBoundTree r).Dart, (fp ^ 3) x = fp (fp (fp x)) := fun x ↦ by
      rw [pow_succ, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have not_leaf_of_int : ∀ {v : LowerBoundVert r},
        IsTreeInternal (lowerBoundTree r) v → ¬ IsTreeLeaf (lowerBoundTree r) v :=
      fun hi hl ↦ not_isTreeInternal_of_isTreeLeaf hl hi
    have hz_int : IsTreeInternal (lowerBoundTree r) .z :=
      (lowerBoundTree_isInternal_iff .z).mpr (Or.inl rfl)
    have hu1_int : ∀ i : Fin r, IsTreeInternal (lowerBoundTree r) (.unit i 1) :=
      fun i ↦ (lowerBoundTree_isInternal_iff _).mpr (Or.inr ⟨i, Or.inl rfl⟩)
    have hu2_int : ∀ i : Fin r, IsTreeInternal (lowerBoundTree r) (.unit i 2) :=
      fun i ↦ (lowerBoundTree_isInternal_iff _).mpr (Or.inr ⟨i, Or.inr rfl⟩)
    have hlt := ZMod.val_lt idx
    by_cases h0 : idx.val = 0
    · have hidx0 : idx = 0 := ZMod.val_injective _ (by simpa using h0)
      subst hidx0; rw [lowerBoundCycle_val_zero] at hd
      have hd_eq : d = ⟨(.x, .z), lbTree_adj_x_z⟩ :=
        SimpleGraph.Dart.ext _ _
          (Prod.ext hd ((lowerBoundTree_leaf_unique (Or.inl rfl) (hd ▸ d.adj)).trans lbParent_x))
      subst hd_eq
      refine ⟨2, by omega, ?_, fun m hm0 hm2 hleaf ↦ ?_⟩
      · rw [zero_add, lowerBoundCycle_val_one, hfp2]
        rw [lbFace_x_z hr, lbFace_z_x hr]
      · have hm1 : m = 1 := by omega
        subst hm1; rw [hfp1] at hleaf
        change IsTreeLeaf (lowerBoundTree r) (fp ⟨(.x, .z), lbTree_adj_x_z⟩).fst at hleaf
        rw [lbFace_x_z hr] at hleaf; exact not_leaf_of_int hz_int hleaf
    · by_cases h1 : idx.val = 1
      · have _ : Fact (1 < 4 * r + 2) := ⟨by omega⟩
        have hidx1 : idx = 1 := ZMod.val_injective _ (by rw [h1, ZMod.val_one])
        subst hidx1; rw [lowerBoundCycle_val_one] at hd
        have hd_eq : d = ⟨(.y, .z), lbTree_adj_y_z⟩ :=
          SimpleGraph.Dart.ext _ _
            (Prod.ext hd ((lowerBoundTree_leaf_unique (Or.inr (Or.inl rfl))
              (hd ▸ d.adj)).trans lbParent_y))
        subst hd_eq
        have hent0 : (⟨(.unit ⟨0, hr⟩ 1, .z), (adj_z_unit0 hr).symm⟩ : (lowerBoundTree r).Dart) =
            ⟨(.unit ⟨0, hr⟩ 1, leftSpine ⟨0, hr⟩), adj_leftSpine _⟩ :=
          SimpleGraph.Dart.ext _ _ (Prod.ext rfl (leftSpine_of_zero rfl).symm)
        refine ⟨3, by omega, ?_, fun m hm0 hm3 hleaf ↦ ?_⟩
        · have h2 : (1 : ZMod (4 * r + 2)) + 1 = ((4 * 0 + 2 + 0 : ℕ) : ZMod (4 * r + 2)) := by
            norm_num
          rw [h2, lowerBoundCycle_u0 r ⟨0, hr⟩, hfp3]
          change (fp (fp (fp ⟨(.y, .z), lbTree_adj_y_z⟩))).fst = .unit ⟨0, hr⟩ 0
          rw [lbFace_y_z hr, lbFace_z_y hr, hent0, lbFace_enter hr]
        · interval_cases m
          · rw [hfp1] at hleaf
            change IsTreeLeaf (lowerBoundTree r) (fp ⟨(.y, .z), lbTree_adj_y_z⟩).fst at hleaf
            rw [lbFace_y_z hr] at hleaf; exact not_leaf_of_int hz_int hleaf
          · rw [hfp2] at hleaf
            change IsTreeLeaf (lowerBoundTree r)
              (fp (fp ⟨(.y, .z), lbTree_adj_y_z⟩)).fst at hleaf
            rw [lbFace_y_z hr, lbFace_z_y hr] at hleaf
            exact not_leaf_of_int (hu1_int ⟨0, hr⟩) hleaf
      · let i : Fin r := ⟨(idx.val - 2) / 4, by omega⟩
        let rem := (idx.val - 2) % 4
        have hrem_lt : rem < 4 := Nat.mod_lt _ (by omega)
        have hidx_val : idx.val = 4 * i.val + 2 + rem := by dsimp [i, rem]; omega
        have hidx_cast : idx = ((4 * i.val + 2 + rem : ℕ) : ZMod (4 * r + 2)) := by
          rw [← hidx_val, ZMod.natCast_zmod_val]
        have hsucc_cast : idx + 1 = ((4 * i.val + 2 + (rem + 1) : ℕ) : ZMod (4 * r + 2)) := by
          rw [hidx_cast]; push_cast; ring
        interval_cases hrem_eq : rem
        · rw [hidx_cast, lowerBoundCycle_u0 r i] at hd
          have hd_eq : d = ⟨(.unit i 0, .unit i 1), lbTree_adj_u0_u1 i⟩ :=
            SimpleGraph.Dart.ext _ _
              (Prod.ext hd ((lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
                (hd ▸ d.adj)).trans (lbParent_u0 i)))
          subst hd_eq
          refine ⟨3, by omega, ?_, fun m hm0 hm3 hleaf ↦ ?_⟩
          · rw [hsucc_cast, lowerBoundCycle_u3 r i, hfp3]
            rw [lbFace_u0_u1 hr i, lbFace_u1_u0 hr i, lbFace_u2_u1 hr i]
          · interval_cases m
            · rw [hfp1] at hleaf
              change IsTreeLeaf (lowerBoundTree r)
                (fp ⟨(.unit i 0, .unit i 1), lbTree_adj_u0_u1 i⟩).fst at hleaf
              rw [lbFace_u0_u1 hr i] at hleaf; exact not_leaf_of_int (hu1_int i) hleaf
            · rw [hfp2] at hleaf
              change IsTreeLeaf (lowerBoundTree r)
                (fp (fp ⟨(.unit i 0, .unit i 1), lbTree_adj_u0_u1 i⟩)).fst at hleaf
              rw [lbFace_u0_u1 hr i, lbFace_u1_u0 hr i] at hleaf
              exact not_leaf_of_int (hu2_int i) hleaf
        · rw [hidx_cast, lowerBoundCycle_u3 r i] at hd
          have hd_eq : d = ⟨(.unit i 3, .unit i 2), (lbTree_adj_u2_u3 i).symm⟩ :=
            SimpleGraph.Dart.ext _ _
              (Prod.ext hd ((lowerBoundTree_leaf_unique
                (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)) (hd ▸ d.adj)).trans (lbParent_u3 i)))
          subst hd_eq
          refine ⟨2, by omega, ?_, fun m hm0 hm2 hleaf ↦ ?_⟩
          · rw [hsucc_cast, lowerBoundCycle_u4 r i, hfp2]
            rw [lbFace_u3_u2 hr i, lbFace_u2_u3 hr i]
          · have hm1 : m = 1 := by omega
            subst hm1; rw [hfp1] at hleaf
            change IsTreeLeaf (lowerBoundTree r)
              (fp ⟨(.unit i 3, .unit i 2), (lbTree_adj_u2_u3 i).symm⟩).fst at hleaf
            rw [lbFace_u3_u2 hr i] at hleaf; exact not_leaf_of_int (hu2_int i) hleaf
        · rw [hidx_cast, lowerBoundCycle_u4 r i] at hd
          have hd_eq : d = ⟨(.unit i 4, .unit i 2), (lbTree_adj_u2_u4 i).symm⟩ :=
            SimpleGraph.Dart.ext _ _
              (Prod.ext hd ((lowerBoundTree_leaf_unique
                (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩))
                (hd ▸ d.adj)).trans (lbParent_u4 i)))
          subst hd_eq
          refine ⟨2, by omega, ?_, fun m hm0 hm2 hleaf ↦ ?_⟩
          · rw [hsucc_cast, lowerBoundCycle_u5 r i, hfp2]
            rw [lbFace_u4_u2 hr i, lbFace_u2_u4 hr i]
          · have hm1 : m = 1 := by omega
            subst hm1; rw [hfp1] at hleaf
            change IsTreeLeaf (lowerBoundTree r)
              (fp ⟨(.unit i 4, .unit i 2), (lbTree_adj_u2_u4 i).symm⟩).fst at hleaf
            rw [lbFace_u4_u2 hr i] at hleaf; exact not_leaf_of_int (hu2_int i) hleaf
        · rw [hidx_cast, lowerBoundCycle_u5 r i] at hd
          have hd_eq : d = ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩ :=
            SimpleGraph.Dart.ext _ _
              (Prod.ext hd ((lowerBoundTree_leaf_unique
                (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩))
                (hd ▸ d.adj)).trans (lbParent_u5 i)))
          subst hd_eq
          by_cases hi : i.val + 1 < r
          · refine ⟨3, by omega, ?_, fun m hm0 hm3 hleaf ↦ ?_⟩
            · have hnext : idx + 1 =
                  ((4 * (⟨i.val + 1, hi⟩ : Fin r).val + 2 + 0 : ℕ) : ZMod (4 * r + 2)) := by
                rw [hsucc_cast]; exact congrArg Nat.cast (by dsimp only; omega)
              rw [hnext, lowerBoundCycle_u0 r ⟨i.val + 1, hi⟩, hfp3]
              change (fp (fp (fp ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩))).fst = _
              rw [lbFace_u5_u2 hr i, lbFace_u2_u5_lt hr hi, lbFace_enter hr]
            · interval_cases m
              · rw [hfp1] at hleaf
                change IsTreeLeaf (lowerBoundTree r)
                  (fp ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩).fst at hleaf
                rw [lbFace_u5_u2 hr i] at hleaf; exact not_leaf_of_int (hu2_int i) hleaf
              · rw [hfp2] at hleaf
                change IsTreeLeaf (lowerBoundTree r)
                  (fp (fp ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩)).fst at hleaf
                rw [lbFace_u5_u2 hr i, lbFace_u2_u5_lt hr hi] at hleaf
                exact not_leaf_of_int (hu1_int ⟨i.val + 1, hi⟩) hleaf
          · have hidx_succ0 : idx + 1 = 0 := by
              rw [hsucc_cast]
              have heq : 4 * i.val + 2 + (3 + 1) = 4 * r + 2 := by omega
              rw [heq, ZMod.natCast_self]
            have hret_walk : ∀ (t : ℕ) (ht : t < r),
                (fp ^ (2 * t + 2)) ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩ =
                  ⟨(.unit ⟨r - 1 - t, by omega⟩ 1, .unit ⟨r - 1 - t, by omega⟩ 2),
                    lbTree_adj_u1_u2 _⟩ := by
              intro t
              induction t with
              | zero =>
                intro _
                have hi_eq : (⟨r - 1 - 0, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
                rw [Nat.mul_zero, zero_add, hfp2, hi_eq]
                change fp (fp ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩) = _
                rw [lbFace_u5_u2 hr i, lbFace_u2_u5_last hr hi]
              | succ t ih =>
                intro ht
                let j : Fin r := ⟨r - 1 - t, by omega⟩
                let j' : Fin r := ⟨r - 1 - (t + 1), by omega⟩
                have hj0 : j.val ≠ 0 := by dsimp [j]; omega
                have hj'lt : j'.val + 1 < r := by dsimp [j']; omega
                have hj_eq : (⟨j'.val + 1, hj'lt⟩ : Fin r) = j :=
                  Fin.ext (by dsimp [j, j']; omega)
                have hls : leftSpine j = .unit j' 2 := by
                  rw [leftSpine_of_pos hj0]
                  exact congrArg (fun x ↦ LowerBoundVert.unit x 2)
                    (Fin.ext (by dsimp [j, j']; omega))
                have hpow : 2 * (t + 1) + 2 = 2 + (2 * t + 2) := by omega
                rw [hpow, pow_add, Equiv.Perm.mul_apply, ih (by omega), hfp2]
                change fp (fp ⟨(.unit j 1, .unit j 2), lbTree_adj_u1_u2 j⟩) = _
                rw [lbFace_u1_u2 hr j]
                have hd_mid : (⟨(leftSpine j, .unit j 1), (adj_leftSpine j).symm⟩ :
                    (lowerBoundTree r).Dart) =
                    ⟨(.unit j' 2, .unit ⟨j'.val + 1, hj'lt⟩ 1), adj_unit2_succ hj'lt⟩ :=
                  SimpleGraph.Dart.ext _ _
                    (Prod.ext hls (congrArg (fun x ↦ LowerBoundVert.unit x 1) hj_eq.symm))
                rw [hd_mid, lbFace_u2_succ hr hj'lt]
            have hstep_2r :
                (fp ^ (2 * r)) ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩ =
                  ⟨(.unit ⟨0, hr⟩ 1, .unit ⟨0, hr⟩ 2), lbTree_adj_u1_u2 _⟩ := by
              have h := hret_walk (r - 1) (by omega)
              have heq1 : 2 * (r - 1) + 2 = 2 * r := by omega
              have heq2 : (⟨r - 1 - (r - 1), by omega⟩ : Fin r) = ⟨0, hr⟩ :=
                Fin.ext (by dsimp only; omega)
              simpa [heq1, heq2] using h
            have hstep_2r1 :
                (fp ^ (2 * r + 1)) ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩ =
                  ⟨(.z, .unit ⟨0, hr⟩ 1), adj_z_unit0 hr⟩ := by
              rw [pow_succ', Equiv.Perm.mul_apply, hstep_2r]
              rw [lbFace_u1_u2 hr ⟨0, hr⟩]
              exact SimpleGraph.Dart.ext _ _ (Prod.ext (leftSpine_of_zero rfl) rfl)
            refine ⟨2 * r + 2, by omega, ?_, fun m hm0 hmlt hleaf ↦ ?_⟩
            · rw [hidx_succ0, lowerBoundCycle_val_zero,
                show 2 * r + 2 = (2 * r + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
                hstep_2r1]
              change (fp ⟨(.z, .unit ⟨0, hr⟩ 1), adj_z_unit0 hr⟩).fst = .x
              rw [lbFace_z_a02 hr]
            · by_cases hm1 : m = 1
              · subst hm1; rw [hfp1] at hleaf
                change IsTreeLeaf (lowerBoundTree r)
                  (fp ⟨(.unit i 5, .unit i 2), (lbTree_adj_u2_u5 i).symm⟩).fst at hleaf
                rw [lbFace_u5_u2 hr i] at hleaf; exact not_leaf_of_int (hu2_int i) hleaf
              · by_cases hm_last : m = 2 * r + 1
                · subst hm_last; rw [hstep_2r1] at hleaf; exact not_leaf_of_int hz_int hleaf
                · by_cases heven : m % 2 = 0
                  · let t := (m - 2) / 2
                    have ht : t < r := by omega
                    have hm_eq : m = 2 * t + 2 := by omega
                    rw [hm_eq, hret_walk t ht] at hleaf
                    exact not_leaf_of_int (hu1_int ⟨r - 1 - t, by omega⟩) hleaf
                  · let t := (m - 3) / 2
                    have hm_eq : m = (2 * t + 2) + 1 := by omega
                    rw [hm_eq, pow_succ', Equiv.Perm.mul_apply, hret_walk t (by omega)] at hleaf
                    let j : Fin r := ⟨r - 1 - t, by omega⟩
                    have hj0 : j.val ≠ 0 := by dsimp [j]; omega
                    change IsTreeLeaf (lowerBoundTree r)
                      (fp ⟨(.unit j 1, .unit j 2), lbTree_adj_u1_u2 j⟩).fst at hleaf
                    rw [lbFace_u1_u2 hr j] at hleaf
                    change IsTreeLeaf (lowerBoundTree r) (leftSpine j) at hleaf
                    rw [leftSpine_of_pos hj0] at hleaf
                    exact not_leaf_of_int (hu2_int ⟨j.val - 1, by omega⟩) hleaf

/-- The `r`-unit Halin graph `G_r` (`r ≥ 1`), defined as `(halinLowerBound r hr).graph`. -/
def lowerBoundGraph (r : ℕ) (hr : 1 ≤ r) : SimpleGraph (LowerBoundVert r) :=
  (halinLowerBound r hr).graph

/-- Every `G_r` (`r ≥ 1`) is a Halin graph. -/
theorem isHalin_lowerBoundGraph (r : ℕ) (hr : 1 ≤ r) : IsHalin (lowerBoundGraph r hr) :=
  isHalin_iff.mpr ⟨halinLowerBound r hr, rfl⟩

/-- `lowerBoundGraph` contains all edges of `lowerBoundTree`. -/
theorem lbGraph_adj_of_tree {r : ℕ} (hr : 1 ≤ r) {u v : LowerBoundVert r}
    (h : (lowerBoundTree r).Adj u v) : (lowerBoundGraph r hr).Adj u v :=
  (halinLowerBound r hr).graph_adj_of_tree h

/-- `lowerBoundGraph` contains all outer cycle edges. -/
theorem lbGraph_adj_cycle {r : ℕ} (hr : 1 ≤ r) (idx : ZMod (4 * r + 2)) :
    (lowerBoundGraph r hr).Adj (lowerBoundCycle r idx) (lowerBoundCycle r (idx + 1)) :=
  (halinLowerBound r hr).graph_adj_cycle_succ idx

/-- Adjacency `x -- y` in `G_r`. -/
theorem lbGraph_adj_x_y {r : ℕ} (hr : 1 ≤ r) : (lowerBoundGraph r hr).Adj .x .y := by
  have h := lbGraph_adj_cycle hr 0
  rwa [lowerBoundCycle_val_zero, zero_add, lowerBoundCycle_val_one] at h

/-- Adjacency `x -- z` in `G_r`. -/
theorem lbGraph_adj_x_z {r : ℕ} (hr : 1 ≤ r) : (lowerBoundGraph r hr).Adj .x .z :=
  lbGraph_adj_of_tree hr lbTree_adj_x_z

/-- Adjacency `y -- z` in `G_r`. -/
theorem lbGraph_adj_y_z {r : ℕ} (hr : 1 ≤ r) : (lowerBoundGraph r hr).Adj .y .z :=
  lbGraph_adj_of_tree hr lbTree_adj_y_z

/-- Adjacency `y -- a_{11}` in `G_r`. -/
theorem lbGraph_adj_y_a01 {r : ℕ} (hr : 1 ≤ r) :
    (lowerBoundGraph r hr).Adj .y (.unit ⟨0, hr⟩ 0) := by
  have h := lbGraph_adj_cycle hr 1
  have h2 : (1 : ZMod (4 * r + 2)) + 1 = ((4 * 0 + 2 + 0 : ℕ) : ZMod (4 * r + 2)) := by norm_num
  rw [lowerBoundCycle_val_one, h2, lowerBoundCycle_u0 r ⟨0, hr⟩] at h
  exact h

/-- Adjacency `a_{i1} -- a_{i2}` in `G_r`. -/
theorem lbGraph_adj_a1_a2 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (lowerBoundGraph r hr).Adj (.unit i 0) (.unit i 1) :=
  lbGraph_adj_of_tree hr (lbTree_adj_u0_u1 i)

/-- Adjacency `a_{i2} -- a_{i3}` in `G_r`. -/
theorem lbGraph_adj_a2_a3 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (lowerBoundGraph r hr).Adj (.unit i 1) (.unit i 2) :=
  lbGraph_adj_of_tree hr (lbTree_adj_u1_u2 i)

/-- Adjacency `a_{i3} -- a_{i4}` in `G_r`. -/
theorem lbGraph_adj_a3_a4 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (lowerBoundGraph r hr).Adj (.unit i 2) (.unit i 3) :=
  lbGraph_adj_of_tree hr (lbTree_adj_u2_u3 i)

/-- Adjacency `a_{i3} -- a_{i5}` in `G_r`. -/
theorem lbGraph_adj_a3_a5 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (lowerBoundGraph r hr).Adj (.unit i 2) (.unit i 4) :=
  lbGraph_adj_of_tree hr (lbTree_adj_u2_u4 i)

/-- Adjacency `a_{i3} -- a_{i6}` in `G_r`. -/
theorem lbGraph_adj_a3_a6 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (lowerBoundGraph r hr).Adj (.unit i 2) (.unit i 5) :=
  lbGraph_adj_of_tree hr (lbTree_adj_u2_u5 i)

/-- Adjacency `a_{i1} -- a_{i4}` in `G_r`. -/
theorem lbGraph_adj_a1_a4 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (lowerBoundGraph r hr).Adj (.unit i 0) (.unit i 3) := by
  have h := lbGraph_adj_cycle hr ((4 * i.val + 2 + 0 : ℕ) : ZMod (4 * r + 2))
  have h1 : ((4 * i.val + 2 + 0 : ℕ) : ZMod (4 * r + 2)) + 1 =
      ((4 * i.val + 2 + 1 : ℕ) : ZMod (4 * r + 2)) := by push_cast; ring
  rw [h1, lowerBoundCycle_u0 r i, lowerBoundCycle_u3 r i] at h
  exact h

/-- Adjacency `a_{i4} -- a_{i5}` in `G_r`. -/
theorem lbGraph_adj_a4_a5 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (lowerBoundGraph r hr).Adj (.unit i 3) (.unit i 4) := by
  have h := lbGraph_adj_cycle hr ((4 * i.val + 2 + 1 : ℕ) : ZMod (4 * r + 2))
  have h1 : ((4 * i.val + 2 + 1 : ℕ) : ZMod (4 * r + 2)) + 1 =
      ((4 * i.val + 2 + 2 : ℕ) : ZMod (4 * r + 2)) := by push_cast; ring
  rw [h1, lowerBoundCycle_u3 r i, lowerBoundCycle_u4 r i] at h
  exact h

/-- Adjacency `a_{i5} -- a_{i6}` in `G_r`. -/
theorem lbGraph_adj_a5_a6 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (lowerBoundGraph r hr).Adj (.unit i 4) (.unit i 5) := by
  have h := lbGraph_adj_cycle hr ((4 * i.val + 2 + 2 : ℕ) : ZMod (4 * r + 2))
  have h1 : ((4 * i.val + 2 + 2 : ℕ) : ZMod (4 * r + 2)) + 1 =
      ((4 * i.val + 2 + 3 : ℕ) : ZMod (4 * r + 2)) := by push_cast; ring
  rw [h1, lowerBoundCycle_u4 r i, lowerBoundCycle_u5 r i] at h
  exact h

/-- Adjacency `a_{r6} -- x` in `G_r`. -/
theorem lbGraph_adj_last_a6_x {r : ℕ} (hr : 1 ≤ r) :
    (lowerBoundGraph r hr).Adj (.unit ⟨r - 1, by omega⟩ 5) .x := by
  have h := lbGraph_adj_cycle hr ((4 * (r - 1) + 2 + 3 : ℕ) : ZMod (4 * r + 2))
  have h1 : ((4 * (r - 1) + 2 + 3 : ℕ) : ZMod (4 * r + 2)) + 1 = 0 := by
    have heq : 4 * (r - 1) + 2 + 3 + 1 = 4 * r + 2 := by omega
    change ((4 * (r - 1) + 2 + 3 : ℕ) : ZMod (4 * r + 2)) + ((1 : ℕ) : ZMod (4 * r + 2)) = 0
    rw [← Nat.cast_add, heq, ZMod.natCast_self]
  rw [h1, lowerBoundCycle_u5 r ⟨r - 1, by omega⟩, lowerBoundCycle_val_zero] at h
  exact h

/-- Adjacency `z -- a_{12}` in `G_r`. -/
theorem lbGraph_adj_z_a02 {r : ℕ} (hr : 1 ≤ r) :
    (lowerBoundGraph r hr).Adj .z (.unit ⟨0, hr⟩ 1) :=
  lbGraph_adj_of_tree hr (adj_z_unit0 hr)

private lemma cycleAdj_lowerBound_unit_iff {r : ℕ} (i : Fin r) (k : Fin 6)
    (v : LowerBoundVert r) (h : cycleAdj (lowerBoundCycle r) (.unit i k) v) :
    (k = 0 ∧ (v = .unit i 3 ∨
        (if i.val = 0 then v = .y else v = .unit ⟨i.val - 1, by omega⟩ 5))) ∨
    (k = 3 ∧ (v = .unit i 0 ∨ v = .unit i 4)) ∨
    (k = 4 ∧ (v = .unit i 3 ∨ v = .unit i 5)) ∨
    (k = 5 ∧ (v = .unit i 4 ∨
        (if hi : i.val + 1 < r then v = .unit ⟨i.val + 1, hi⟩ 0 else v = .x))) := by
  rcases cycleAdj_iff.mp h with ⟨idx, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
  · have hlt := ZMod.val_lt idx
    by_cases h0 : idx.val = 0
    · have : idx = 0 := ZMod.val_injective _ (by simpa using h0)
      subst this; rw [lowerBoundCycle_val_zero] at h1; cases h1
    · by_cases h1v : idx.val = 1
      · have _ : Fact (1 < 4 * r + 2) := ⟨by omega⟩
        have : idx = 1 := ZMod.val_injective _ (by rw [h1v, ZMod.val_one])
        subst this; rw [lowerBoundCycle_val_one] at h1; cases h1
      · let q : Fin r := ⟨(idx.val - 2) / 4, by omega⟩
        let rem := (idx.val - 2) % 4
        have hrem_lt : rem < 4 := Nat.mod_lt _ (by omega)
        have hval : idx.val = 4 * q.val + 2 + rem := by dsimp [q, rem]; omega
        have hc : idx = ((4 * q.val + 2 + rem : ℕ) : ZMod (4 * r + 2)) := by
          rw [← hval, ZMod.natCast_zmod_val]
        have hs : idx + 1 = ((4 * q.val + 2 + (rem + 1) : ℕ) : ZMod (4 * r + 2)) := by
          rw [hc]; push_cast; ring
        rw [hc] at h1
        interval_cases hrem : rem
        · rw [lowerBoundCycle_u0 r q] at h1
          rcases LowerBoundVert.unit.inj h1 with ⟨rfl, rfl⟩
          rw [hs, lowerBoundCycle_u3 r q]
          exact Or.inl ⟨rfl, Or.inl rfl⟩
        · rw [lowerBoundCycle_u3 r q] at h1
          rcases LowerBoundVert.unit.inj h1 with ⟨rfl, rfl⟩
          rw [hs, lowerBoundCycle_u4 r q]
          exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
        · rw [lowerBoundCycle_u4 r q] at h1
          rcases LowerBoundVert.unit.inj h1 with ⟨rfl, rfl⟩
          rw [hs, lowerBoundCycle_u5 r q]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
        · rw [lowerBoundCycle_u5 r q] at h1
          rcases LowerBoundVert.unit.inj h1 with ⟨rfl, rfl⟩
          right; right; right; refine ⟨rfl, Or.inr ?_⟩
          split_ifs with hq
          · have hnext : idx + 1 =
                ((4 * (⟨q.val + 1, hq⟩ : Fin r).val + 2 + 0 : ℕ) : ZMod (4 * r + 2)) := by
              rw [hs]; exact congrArg Nat.cast (by dsimp only; omega)
            rw [hnext, lowerBoundCycle_u0 r ⟨q.val + 1, hq⟩]
          · have hnext : idx + 1 = 0 := by
              rw [hs]
              have heq : 4 * q.val + 2 + (3 + 1) = 4 * r + 2 := by omega
              rw [heq, ZMod.natCast_self]
            rw [hnext, lowerBoundCycle_val_zero]
  · let idx' := idx + 1
    have hidx_eq : idx = idx' - 1 := by ring
    change LowerBoundVert.unit i k = lowerBoundCycle r idx' at h1
    rw [hidx_eq]
    have hlt := ZMod.val_lt idx'
    by_cases h0 : idx'.val = 0
    · have : idx' = 0 := ZMod.val_injective _ (by simpa using h0)
      rw [this, lowerBoundCycle_val_zero] at h1; cases h1
    · by_cases h1v : idx'.val = 1
      · have _ : Fact (1 < 4 * r + 2) := ⟨by omega⟩
        have : idx' = 1 := ZMod.val_injective _ (by rw [h1v, ZMod.val_one])
        rw [this, lowerBoundCycle_val_one] at h1; cases h1
      · let q : Fin r := ⟨(idx'.val - 2) / 4, by omega⟩
        let rem := (idx'.val - 2) % 4
        have hrem_lt : rem < 4 := Nat.mod_lt _ (by omega)
        have hval : idx'.val = 4 * q.val + 2 + rem := by dsimp [q, rem]; omega
        have hc : idx' = ((4 * q.val + 2 + rem : ℕ) : ZMod (4 * r + 2)) := by
          rw [← hval, ZMod.natCast_zmod_val]
        rw [hc] at h1
        interval_cases hrem : rem
        · rw [lowerBoundCycle_u0 r q] at h1
          rcases LowerBoundVert.unit.inj h1 with ⟨rfl, rfl⟩
          left; refine ⟨rfl, Or.inr ?_⟩
          split_ifs with hq0
          · have hp : idx' - 1 = 1 := by rw [hc, hq0]; norm_num
            rw [hp, lowerBoundCycle_val_one]
          · have hp : idx' - 1 =
                ((4 * (⟨q.val - 1, by omega⟩ : Fin r).val + 2 + 3 : ℕ) : ZMod (4 * r + 2)) := by
              rw [hc]
              have heq : 4 * q.val + 2 + 0 = (4 * (q.val - 1) + 2 + 3) + 1 := by omega
              dsimp only; rw [heq]; push_cast; ring
            rw [hp, lowerBoundCycle_u5 r ⟨q.val - 1, by omega⟩]
        · rw [lowerBoundCycle_u3 r q] at h1
          rcases LowerBoundVert.unit.inj h1 with ⟨rfl, rfl⟩
          have hp : idx' - 1 = ((4 * q.val + 2 + 0 : ℕ) : ZMod (4 * r + 2)) := by
            rw [hc]; push_cast; ring
          rw [hp, lowerBoundCycle_u0 r q]
          exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · rw [lowerBoundCycle_u4 r q] at h1
          rcases LowerBoundVert.unit.inj h1 with ⟨rfl, rfl⟩
          have hp : idx' - 1 = ((4 * q.val + 2 + 1 : ℕ) : ZMod (4 * r + 2)) := by
            rw [hc]; push_cast; ring
          rw [hp, lowerBoundCycle_u3 r q]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
        · rw [lowerBoundCycle_u5 r q] at h1
          rcases LowerBoundVert.unit.inj h1 with ⟨rfl, rfl⟩
          have hp : idx' - 1 = ((4 * q.val + 2 + 2 : ℕ) : ZMod (4 * r + 2)) := by
            rw [hc]; push_cast; ring
          rw [hp, lowerBoundCycle_u4 r q]
          exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))

/-- Exact neighborhood classification for every vertex of unit `i` in `G_r`. -/
theorem lbGraph_adj_unit_cases {r : ℕ} (hr : 1 ≤ r) (i : Fin r) (k : Fin 6)
    {v : LowerBoundVert r} (h : (lowerBoundGraph r hr).Adj (.unit i k) v) :
    (k = 0 ∧ (v = .unit i 1 ∨ v = .unit i 3 ∨
      (if i.val = 0 then v = .y else v = .unit ⟨i.val - 1, by omega⟩ 5))) ∨
    (k = 1 ∧ (v = leftSpine i ∨ v = .unit i 0 ∨ v = .unit i 2)) ∨
    (k = 2 ∧ (v = .unit i 1 ∨ v = .unit i 3 ∨ v = .unit i 4 ∨ v = .unit i 5 ∨
      ∃ hi : i.val + 1 < r, v = .unit ⟨i.val + 1, hi⟩ 1)) ∨
    (k = 3 ∧ (v = .unit i 2 ∨ v = .unit i 0 ∨ v = .unit i 4)) ∨
    (k = 4 ∧ (v = .unit i 2 ∨ v = .unit i 3 ∨ v = .unit i 5)) ∨
    (k = 5 ∧ (v = .unit i 2 ∨ v = .unit i 4 ∨
      (if hi : i.val + 1 < r then v = .unit ⟨i.val + 1, hi⟩ 0 else v = .x))) := by
  rcases (HalinGraph.graph_adj (halinLowerBound r hr)).mp h with ht | hc
  · rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, Or.inl
        ((lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)) ht).trans (lbParent_u0 i))⟩
    · exact Or.inr (Or.inl ⟨rfl, lowerBoundTree_neighbors_unit1 i ht⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, lowerBoundTree_neighbors_unit2 i ht⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl
        ((lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)) ht).trans
          (lbParent_u3 i))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl
        ((lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)) ht).trans
          (lbParent_u4 i))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl
        ((lowerBoundTree_leaf_unique (Or.inr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)) ht).trans
          (lbParent_u5 i))⟩))))
  · rcases cycleAdj_lowerBound_unit_iff i k v hc with
      ⟨rfl, h0⟩ | ⟨rfl, h3⟩ | ⟨rfl, h4⟩ | ⟨rfl, h5⟩
    · exact Or.inl ⟨rfl, Or.inr h0⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr h4⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr h5⟩))))

/-- Exact neighborhood classification for `x` in `G_r`. -/
theorem lbGraph_adj_x_cases {r : ℕ} (hr : 1 ≤ r) {v : LowerBoundVert r}
    (h : (lowerBoundGraph r hr).Adj .x v) :
    v = .z ∨ v = .y ∨ v = .unit ⟨r - 1, by omega⟩ 5 := by
  rcases (HalinGraph.graph_adj (halinLowerBound r hr)).mp h with ht | hc
  · exact Or.inl ((lowerBoundTree_leaf_unique (Or.inl rfl) ht).trans lbParent_x)
  · change cycleAdj (lowerBoundCycle r) .x v at hc
    rcases cycleAdj_iff.mp hc with ⟨idx, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · have h0 : idx = 0 := by
        apply ZMod.val_injective
        dsimp only [lowerBoundCycle] at h1
        split_ifs at h1 with hz
        simpa using hz
      subst h0; rw [zero_add, lowerBoundCycle_val_one]; exact Or.inr (Or.inl rfl)
    · have h0 : idx + 1 = 0 := by
        apply ZMod.val_injective
        dsimp only [lowerBoundCycle] at h1
        split_ifs at h1 with hz
        simpa using hz
      have hidx : idx = ((4 * (r - 1) + 2 + 3 : ℕ) : ZMod (4 * r + 2)) := by
        have hsum : ((4 * (r - 1) + 2 + 3 : ℕ) : ZMod (4 * r + 2)) + 1 = 0 := by
          have heq : 4 * (r - 1) + 2 + 3 + 1 = 4 * r + 2 := by omega
          change ((4 * (r - 1) + 2 + 3 : ℕ) : ZMod (4 * r + 2)) + ((1 : ℕ) : ZMod (4 * r + 2)) = 0
          rw [← Nat.cast_add, heq, ZMod.natCast_self]
        linear_combination h0 - hsum
      rw [hidx, lowerBoundCycle_u5 r ⟨r - 1, by omega⟩]
      exact Or.inr (Or.inr rfl)

/-- Exact neighborhood classification for `y` in `G_r`. -/
theorem lbGraph_adj_y_cases {r : ℕ} (hr : 1 ≤ r) {v : LowerBoundVert r}
    (h : (lowerBoundGraph r hr).Adj .y v) :
    v = .z ∨ v = .x ∨ v = .unit ⟨0, hr⟩ 0 := by
  rcases (HalinGraph.graph_adj (halinLowerBound r hr)).mp h with ht | hc
  · exact Or.inl ((lowerBoundTree_leaf_unique (Or.inr (Or.inl rfl)) ht).trans lbParent_y)
  · have _ : Fact (1 < 4 * r + 2) := ⟨by omega⟩
    change cycleAdj (lowerBoundCycle r) .y v at hc
    rcases cycleAdj_iff.mp hc with ⟨idx, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
    · have hidx1 : idx = 1 := by
        apply ZMod.val_injective
        dsimp only [lowerBoundCycle] at h1
        split_ifs at h1 with _ h1v
        rw [h1v, ZMod.val_one]
      subst hidx1
      have h2 : (1 : ZMod (4 * r + 2)) + 1 = ((4 * 0 + 2 + 0 : ℕ) : ZMod (4 * r + 2)) := by
        norm_num
      rw [h2, lowerBoundCycle_u0 r ⟨0, hr⟩]
      exact Or.inr (Or.inr rfl)
    · have hidx1 : idx + 1 = 1 := by
        apply ZMod.val_injective
        dsimp only [lowerBoundCycle] at h1
        split_ifs at h1 with _ h1v
        rw [h1v, ZMod.val_one]
      have hidx0 : idx = 0 := by linear_combination hidx1
      rw [hidx0, lowerBoundCycle_val_zero]
      exact Or.inr (Or.inl rfl)

end HalinFamilyConstruction

/-! ### 2. Unit Guard Counts and Claim `clm:unit-mvc` (`mvc(G_r) = 3r + 2`) -/

section UnitMVC

/-- The 6 vertices of unit `U_i` in `G_r`. -/
def unitVerts (r : ℕ) (i : Fin r) : Finset (LowerBoundVert r) :=
  Finset.univ.image (LowerBoundVert.unit i)

/-- The guard count `η_X(U_i) = |X ∩ U_i|` of a configuration `X` on unit `U_i`. -/
noncomputable def unitGuardCount {r : ℕ} (X : Set (LowerBoundVert r)) (i : Fin r) : ℕ :=
  let _ := Classical.decPred (· ∈ X)
  ((unitVerts r i).filter (· ∈ X)).card

/-- Guard count `|X ∩ {x, y, z}|` on the left triangle `xyz`. -/
noncomputable def xyzGuardCount {r : ℕ} (X : Set (LowerBoundVert r)) : ℕ :=
  let _ := Classical.decPred (· ∈ X)
  (({.x, .y, .z} : Finset (LowerBoundVert r)).filter (· ∈ X)).card

/-- Partition identity: for any set `X`, `|X| = |X ∩ {x,y,z}| + ∑ i, η_X(U_i)`. -/
theorem card_eq_xyzGuardCount_add_sum_unitGuardCount {r : ℕ} (X : Set (LowerBoundVert r)) :
    let _ := Classical.decPred (· ∈ X)
    (Finset.univ.filter (· ∈ X)).card =
      xyzGuardCount X + ∑ i : Fin r, unitGuardCount X i := by
  classical
  let sXYZ : Finset (LowerBoundVert r) := {.x, .y, .z}
  let sUnits : Finset (LowerBoundVert r) := Finset.univ.biUnion (unitVerts r)
  have hdisj_units : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) (unitVerts r) := by
    intro i _ j _ hij
    change Disjoint (unitVerts r i) (unitVerts r j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases Finset.mem_image.mp hvi with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hvj with ⟨k₂, _, heq⟩
    exact hij (LowerBoundVert.unit.inj heq).1.symm
  have hdisj_top : Disjoint sXYZ sUnits := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_biUnion.mp hv2 with ⟨i, _, hvi⟩
    rcases Finset.mem_image.mp hvi with ⟨k, _, rfl⟩
    simp [sXYZ] at hv1
  have huniv : (Finset.univ : Finset (LowerBoundVert r)) = sXYZ ∪ sUnits := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, sXYZ, Finset.mem_insert, Finset.mem_singleton,
      sUnits, Finset.mem_biUnion, unitVerts, Finset.mem_image, true_and, true_iff]
    cases v with
    | x => exact Or.inl (Or.inl rfl)
    | y => exact Or.inl (Or.inr (Or.inl rfl))
    | z => exact Or.inl (Or.inr (Or.inr rfl))
    | unit i k => exact Or.inr ⟨i, k, rfl⟩
  dsimp only
  rw [huniv, Finset.filter_union,
    Finset.card_union_of_disjoint
      (hdisj_top.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  simp only [sUnits, Finset.filter_biUnion]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [unitGuardCount]
  · intro i hi j hj hij
    exact (hdisj_units hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Any vertex cover of `G_r` places at least 2 guards on the triangle `{x, y, z}`. -/
theorem two_le_xyzGuardCount {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : (lowerBoundGraph r hr).IsVertexCover X) : 2 ≤ xyzGuardCount X := by
  classical
  have hxy := hX (lbGraph_adj_x_y hr)
  have hxz := hX (lbGraph_adj_x_z hr)
  have hyz := hX (lbGraph_adj_y_z hr)
  change 2 ≤ (({.x, .y, .z} : Finset (LowerBoundVert r)).filter (· ∈ X)).card
  by_cases hx : LowerBoundVert.x ∈ X
  · rcases hyz with hy | hz
    · have hsub : ({.x, .y} : Finset (LowerBoundVert r)) ⊆
          ({.x, .y, .z} : Finset (LowerBoundVert r)).filter (· ∈ X) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [hx, hy]
      calc 2 = ({.x, .y} : Finset (LowerBoundVert r)).card :=
            (Finset.card_pair (by rintro ⟨⟩)).symm
        _ ≤ _ := Finset.card_le_card hsub
    · have hsub : ({.x, .z} : Finset (LowerBoundVert r)) ⊆
          ({.x, .y, .z} : Finset (LowerBoundVert r)).filter (· ∈ X) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [hx, hz]
      calc 2 = ({.x, .z} : Finset (LowerBoundVert r)).card :=
            (Finset.card_pair (by rintro ⟨⟩)).symm
        _ ≤ _ := Finset.card_le_card hsub
  · have hy : LowerBoundVert.y ∈ X := hxy.resolve_left hx
    have hz : LowerBoundVert.z ∈ X := hxz.resolve_left hx
    have hsub : ({.y, .z} : Finset (LowerBoundVert r)) ⊆
        ({.x, .y, .z} : Finset (LowerBoundVert r)).filter (· ∈ X) := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [hy, hz]
    calc 2 = ({.y, .z} : Finset (LowerBoundVert r)).card :=
          (Finset.card_pair (by rintro ⟨⟩)).symm
      _ ≤ _ := Finset.card_le_card hsub

private lemma unitGuardCount_eq_sum_ite {r : ℕ} (X : Set (LowerBoundVert r)) (i : Fin r) :
    let _ := Classical.decPred (· ∈ X)
    unitGuardCount X i =
      (if LowerBoundVert.unit i 0 ∈ X then 1 else 0) +
      (if LowerBoundVert.unit i 1 ∈ X then 1 else 0) +
      (if LowerBoundVert.unit i 2 ∈ X then 1 else 0) +
      (if LowerBoundVert.unit i 3 ∈ X then 1 else 0) +
      (if LowerBoundVert.unit i 4 ∈ X then 1 else 0) +
      (if LowerBoundVert.unit i 5 ∈ X then 1 else 0) := by
  classical
  have huv : unitVerts r i =
      {.unit i 0, .unit i 1, .unit i 2, .unit i 3, .unit i 4, .unit i 5} := by
    ext v
    simp only [unitVerts, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  change ((unitVerts r i).filter (· ∈ X)).card = _
  rw [huv]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp [Finset.card_insert_of_notMem]

/-- Helper for the right 4 vertices `{a_{i3}, a_{i4}, a_{i5}, a_{i6}}` of unit `i`:
their indicator sum is always `≥ 2`, and equals `2` iff `{a_{i3}, a_{i5}} ⊆ X` and
`a_{i4}, a_{i6} ∉ X`. -/
private lemma right_four_indicator_bound {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : (lowerBoundGraph r hr).IsVertexCover X) (i : Fin r) :
    let _ := Classical.decPred (· ∈ X)
    let s := (if LowerBoundVert.unit i 2 ∈ X then 1 else 0) +
             (if LowerBoundVert.unit i 3 ∈ X then 1 else 0) +
             (if LowerBoundVert.unit i 4 ∈ X then 1 else 0) +
             (if LowerBoundVert.unit i 5 ∈ X then 1 else 0)
    2 ≤ s ∧ (s = 2 →
      LowerBoundVert.unit i 2 ∈ X ∧ LowerBoundVert.unit i 3 ∉ X ∧
      LowerBoundVert.unit i 4 ∈ X ∧ LowerBoundVert.unit i 5 ∉ X) := by
  classical
  have h34 := hX (lbGraph_adj_a3_a4 hr i)
  have h35 := hX (lbGraph_adj_a3_a5 hr i)
  have h36 := hX (lbGraph_adj_a3_a6 hr i)
  have h45 := hX (lbGraph_adj_a4_a5 hr i)
  have h56 := hX (lbGraph_adj_a5_a6 hr i)
  dsimp only
  by_cases h2 : LowerBoundVert.unit i 2 ∈ X
  · by_cases h4 : LowerBoundVert.unit i 4 ∈ X
    · refine ⟨?_, fun hs ↦ ⟨h2, ?_, h4, ?_⟩⟩
      · simp only [h2, h4, ↓reduceIte]; omega
      · intro h3; simp only [h2, h3, h4, ↓reduceIte] at hs; omega
      · intro h5; simp only [h2, h4, h5, ↓reduceIte] at hs; omega
    · have h3 : LowerBoundVert.unit i 3 ∈ X := h45.resolve_right h4
      have h5 : LowerBoundVert.unit i 5 ∈ X := h56.resolve_left h4
      refine ⟨?_, fun hs ↦ ?_⟩
      · simp only [h2, h3, h4, h5, ↓reduceIte]; omega
      · simp only [h2, h3, h4, h5, ↓reduceIte] at hs; omega
  · have h3 : LowerBoundVert.unit i 3 ∈ X := h34.resolve_left h2
    have h4 : LowerBoundVert.unit i 4 ∈ X := h35.resolve_left h2
    have h5 : LowerBoundVert.unit i 5 ∈ X := h36.resolve_left h2
    refine ⟨?_, fun hs ↦ ?_⟩
    · simp only [h2, h3, h4, h5, ↓reduceIte]; omega
    · simp only [h2, h3, h4, h5, ↓reduceIte] at hs; omega

/-- Every vertex cover of `G_r` places at least 3 guards in each unit `U_i` (`main.tex:339`). -/
theorem three_le_unitGuardCount {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : (lowerBoundGraph r hr).IsVertexCover X) (i : Fin r) :
    3 ≤ unitGuardCount X i := by
  classical
  have hsum := unitGuardCount_eq_sum_ite X i
  dsimp only at hsum
  have h12 : 1 ≤ (if LowerBoundVert.unit i 0 ∈ X then 1 else 0) +
      (if LowerBoundVert.unit i 1 ∈ X then 1 else 0) := by
    rcases hX (lbGraph_adj_a1_a2 hr i) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hr4 := (right_four_indicator_bound hr hX i).1
  omega

/-- A vertex cover `X` of `G_r` has `η_X(U_i) = 3` iff `X ∩ U_i = {a_{i1}, a_{i3}, a_{i5}}`
(`main.tex:345, 503`). -/
theorem unitGuardCount_eq_three_iff {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : (lowerBoundGraph r hr).IsVertexCover X) (i : Fin r) :
    unitGuardCount X i = 3 ↔
      LowerBoundVert.unit i 0 ∈ X ∧ LowerBoundVert.unit i 1 ∉ X ∧
      LowerBoundVert.unit i 2 ∈ X ∧ LowerBoundVert.unit i 3 ∉ X ∧
      LowerBoundVert.unit i 4 ∈ X ∧ LowerBoundVert.unit i 5 ∉ X := by
  classical
  have hsum := unitGuardCount_eq_sum_ite X i
  dsimp only at hsum
  have h12 : 1 ≤ (if LowerBoundVert.unit i 0 ∈ X then 1 else 0) +
      (if LowerBoundVert.unit i 1 ∈ X then 1 else 0) := by
    rcases hX (lbGraph_adj_a1_a2 hr i) with h0 | h1
    · simp [h0]
    · simp [h1]
  obtain ⟨hr4_ge, hr4_eq⟩ := right_four_indicator_bound hr hX i
  constructor
  · intro h3
    have hs2 : (if LowerBoundVert.unit i 2 ∈ X then 1 else 0) +
        (if LowerBoundVert.unit i 3 ∈ X then 1 else 0) +
        (if LowerBoundVert.unit i 4 ∈ X then 1 else 0) +
        (if LowerBoundVert.unit i 5 ∈ X then 1 else 0) = 2 := by omega
    obtain ⟨h2, h3m, h4, h5⟩ := hr4_eq hs2
    have h0 : LowerBoundVert.unit i 0 ∈ X := (hX (lbGraph_adj_a1_a4 hr i)).resolve_right h3m
    have h1 : LowerBoundVert.unit i 1 ∉ X := by
      intro h1in; simp only [h0, h1in, ↓reduceIte] at hsum; omega
    exact ⟨h0, h1, h2, h3m, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3m, h4, h5⟩
    simp only [h0, h1, h2, h3m, h4, h5, ↓reduceIte] at hsum
    omega

/-- If `a_{i1}, a_{i2} ∈ X` in a vertex cover `X` of `G_r`, then `η_X(U_i) ≥ 4`, and equality
`η_X(U_i) = 4` forces `X ∩ U_i = {a_{i1}, a_{i2}, a_{i3}, a_{i5}}` (`main.tex:508-510`). -/
theorem unitGuardCount_ge_four_of_a1_a2 {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : (lowerBoundGraph r hr).IsVertexCover X) (i : Fin r)
    (ha1 : LowerBoundVert.unit i 0 ∈ X) (ha2 : LowerBoundVert.unit i 1 ∈ X) :
    4 ≤ unitGuardCount X i ∧
      (unitGuardCount X i = 4 →
        LowerBoundVert.unit i 2 ∈ X ∧ LowerBoundVert.unit i 3 ∉ X ∧
        LowerBoundVert.unit i 4 ∈ X ∧ LowerBoundVert.unit i 5 ∉ X) := by
  classical
  have hsum := unitGuardCount_eq_sum_ite X i
  dsimp only at hsum
  simp only [ha1, ha2, ↓reduceIte] at hsum
  obtain ⟨hr4_ge, hr4_eq⟩ := right_four_indicator_bound hr hX i
  exact ⟨by omega, fun h4 ↦ hr4_eq (by omega)⟩

/-- The canonical minimum vertex cover `S = {x, z} ∪ {a_{i1}, a_{i3}, a_{i5}}` of `G_r`. -/
def lowerBoundMinVC (r : ℕ) : Set (LowerBoundVert r) :=
  { v | v = .x ∨ v = .z ∨ ∃ i : Fin r, v = .unit i 0 ∨ v = .unit i 2 ∨ v = .unit i 4 }

/-- Membership characterization for `lowerBoundMinVC r`. -/
theorem mem_lowerBoundMinVC_iff {r : ℕ} (v : LowerBoundVert r) :
    v ∈ lowerBoundMinVC r ↔
      v = .x ∨ v = .z ∨ ∃ i : Fin r, v = .unit i 0 ∨ v = .unit i 2 ∨ v = .unit i 4 := by rfl

/-- `lowerBoundMinVC r` is a vertex cover of `G_r`. -/
theorem lowerBoundMinVC_isVertexCover {r : ℕ} (hr : 1 ≤ r) :
    (lowerBoundGraph r hr).IsVertexCover (lowerBoundMinVC r) := by
  intro u v hadj
  cases u with
  | x => exact Or.inl (Or.inl rfl)
  | z => exact Or.inl (Or.inr (Or.inl rfl))
  | y =>
    rcases lbGraph_adj_y_cases hr hadj with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨⟨0, hr⟩, Or.inl rfl⟩))
  | unit i k =>
    rcases lbGraph_adj_unit_cases hr i k hadj with
      ⟨rfl, _⟩ | ⟨rfl, h1⟩ | ⟨rfl, _⟩ | ⟨rfl, h3⟩ | ⟨rfl, _⟩ | ⟨rfl, h5⟩
    · exact Or.inl (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
    · rcases h1 with rfl | rfl | rfl
      · by_cases hi0 : i.val = 0
        · rw [leftSpine_of_zero hi0]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [leftSpine_of_pos hi0]; exact Or.inr (Or.inr (Or.inr ⟨_, Or.inr (Or.inl rfl)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))
    · rcases h3 with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inr rfl)⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inr rfl)⟩))
    · rcases h5 with rfl | rfl | h5'
      · exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inr rfl)⟩))
      · split_ifs at h5' with hi
        · subst h5'; exact Or.inr (Or.inr (Or.inr ⟨⟨i.val + 1, hi⟩, Or.inl rfl⟩))
        · subst h5'; exact Or.inr (Or.inl rfl)

/-- Cardinality of `lowerBoundMinVC r` is `3r + 2`. -/
theorem encard_lowerBoundMinVC (r : ℕ) : (lowerBoundMinVC r).encard = 3 * r + 2 := by
  classical
  have hcard := card_eq_xyzGuardCount_add_sum_unitGuardCount (lowerBoundMinVC r)
  dsimp only at hcard
  have hxyz : xyzGuardCount (lowerBoundMinVC r) = 2 := by
    have hx : LowerBoundVert.x ∈ lowerBoundMinVC r := Or.inl rfl
    have hy : LowerBoundVert.y ∉ lowerBoundMinVC r := by simp [lowerBoundMinVC]
    have hz : LowerBoundVert.z ∈ lowerBoundMinVC r := Or.inr (Or.inl rfl)
    change (({.x, .y, .z} : Finset (LowerBoundVert r)).filter (· ∈ lowerBoundMinVC r)).card = 2
    simp only [Finset.filter_insert, Finset.filter_singleton, hx, hy, hz, ↓reduceIte]
    exact Finset.card_pair (by rintro ⟨⟩)
  have hunit : ∀ i : Fin r, unitGuardCount (lowerBoundMinVC r) i = 3 := by
    intro i
    have hsum := unitGuardCount_eq_sum_ite (lowerBoundMinVC r) i
    dsimp only at hsum
    have h0 : LowerBoundVert.unit i 0 ∈ lowerBoundMinVC r := Or.inr (Or.inr ⟨i, Or.inl rfl⟩)
    have h1 : LowerBoundVert.unit i 1 ∉ lowerBoundMinVC r := by simp [lowerBoundMinVC]
    have h2 : LowerBoundVert.unit i 2 ∈ lowerBoundMinVC r :=
      Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)
    have h3 : LowerBoundVert.unit i 3 ∉ lowerBoundMinVC r := by simp [lowerBoundMinVC]
    have h4 : LowerBoundVert.unit i 4 ∈ lowerBoundMinVC r :=
      Or.inr (Or.inr ⟨i, Or.inr (Or.inr rfl)⟩)
    have h5 : LowerBoundVert.unit i 5 ∉ lowerBoundMinVC r := by simp [lowerBoundMinVC]
    simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte] at hsum
    omega
  have htot : (Finset.univ.filter (· ∈ lowerBoundMinVC r)).card = 3 * r + 2 := by
    rw [hcard, hxyz]
    simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  rw [← Set.coe_toFinset (lowerBoundMinVC r), Set.encard_coe_eq_coe_finsetCard]
  have htf : (lowerBoundMinVC r).toFinset = Finset.univ.filter (· ∈ lowerBoundMinVC r) := by
    ext v; simp
  rw [htf, htot]; norm_cast

/-- **Claim `clm:unit-mvc`** (`main.tex:341-346`): `mvc(G_r) = 3r + 2`. -/
theorem mvc_lowerBoundGraph {r : ℕ} (hr : 1 ≤ r) :
    mvc (lowerBoundGraph r hr) = 3 * r + 2 := by
  classical
  apply le_antisymm
  · have hle := coe_mvc_le_encard (lowerBoundMinVC_isVertexCover hr)
    rw [encard_lowerBoundMinVC] at hle
    have hcast : (3 * r + 2 : ℕ∞) = ((3 * r + 2 : ℕ) : ℕ∞) := by push_cast; rfl
    rw [hcast] at hle
    exact Nat.cast_le.mp hle
  · obtain ⟨S, hSvc, hScard⟩ := exists_isVertexCover_card_eq_mvc (lowerBoundGraph r hr)
    have hpart := card_eq_xyzGuardCount_add_sum_unitGuardCount (S : Set (LowerBoundVert r))
    dsimp only at hpart
    have hS_eq :
        (@Finset.filter (LowerBoundVert r) (· ∈ (S : Set (LowerBoundVert r)))
          (Classical.decPred _) Finset.univ).card = S.card := by
      congr 1; ext v; simp
    rw [hS_eq] at hpart
    have hxyz := two_le_xyzGuardCount hr hSvc
    have hsum : 3 * r ≤ ∑ i : Fin r, unitGuardCount (S : Set (LowerBoundVert r)) i := by
      calc 3 * r = ∑ _i : Fin r, 3 := by
            simp [Finset.sum_const, Fintype.card_fin, mul_comm]
        _ ≤ ∑ i : Fin r, unitGuardCount (S : Set (LowerBoundVert r)) i :=
            Finset.sum_le_sum fun i _ ↦ three_le_unitGuardCount hr hSvc i
    omega

/-- Uniqueness part of **Claim `clm:unit-mvc`** (`main.tex:341-346`): every minimum vertex cover
of `G_r` equals `lowerBoundMinVC r` and has exactly 3 vertices in each unit. -/
theorem unique_minVertexCover_lowerBoundGraph {r : ℕ} (hr : 1 ≤ r) {S : Set (LowerBoundVert r)}
    (hSvc : (lowerBoundGraph r hr).IsVertexCover S) (hScard : S.encard = 3 * r + 2) :
    S = lowerBoundMinVC r ∧ ∀ i : Fin r, unitGuardCount S i = 3 := by
  classical
  have hpart := card_eq_xyzGuardCount_add_sum_unitGuardCount S
  dsimp only at hpart
  have hfilt_card : (Finset.univ.filter (· ∈ S)).card = 3 * r + 2 := by
    have htf : S.toFinset = Finset.univ.filter (· ∈ S) := by ext v; simp
    have h1 : (S.toFinset.card : ℕ∞) = S.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    rw [htf, hScard] at h1
    have hcast : (3 * r + 2 : ℕ∞) = ((3 * r + 2 : ℕ) : ℕ∞) := by push_cast; rfl
    rw [hcast] at h1
    exact Nat.cast_injective h1
  have hxyz := two_le_xyzGuardCount hr hSvc
  have hge3 : ∀ i : Fin r, 3 ≤ unitGuardCount S i := three_le_unitGuardCount hr hSvc
  have hsum_ge : 3 * r ≤ ∑ i : Fin r, unitGuardCount S i := by
    calc 3 * r = ∑ _i : Fin r, 3 := by simp [Finset.sum_const, Fintype.card_fin, mul_comm]
      _ ≤ ∑ i : Fin r, unitGuardCount S i := Finset.sum_le_sum fun i _ ↦ hge3 i
  have hxyz_eq : xyzGuardCount S = 2 := by omega
  have hsum_eq : ∑ i : Fin r, unitGuardCount S i = 3 * r := by omega
  have hunit_eq : ∀ i : Fin r, unitGuardCount S i = 3 := by
    intro i
    by_contra hne
    have hlt : ∑ j : Fin r, 3 < ∑ j : Fin r, unitGuardCount S j :=
      Finset.sum_lt_sum (fun j _ ↦ hge3 j) ⟨i, Finset.mem_univ i, by have := hge3 i; omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  have hu := fun i ↦ (unitGuardCount_eq_three_iff hr hSvc i).mp (hunit_eq i)
  have hz : LowerBoundVert.z ∈ S :=
    (hSvc (lbGraph_adj_z_a02 hr)).resolve_right (hu ⟨0, hr⟩).2.1
  have hx : LowerBoundVert.x ∈ S :=
    (hSvc (lbGraph_adj_last_a6_x hr)).resolve_left (hu ⟨r - 1, by omega⟩).2.2.2.2.2
  have hy : LowerBoundVert.y ∉ S := by
    intro hyS
    have h3 : (({.x, .y, .z} : Finset (LowerBoundVert r)).filter (· ∈ S)).card = 3 := by
      have heq : ({.x, .y, .z} : Finset (LowerBoundVert r)).filter (· ∈ S) = {.x, .y, .z} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro (rfl | rfl | rfl) <;> assumption
      rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by rintro ⟨⟩)]
    change (({.x, .y, .z} : Finset (LowerBoundVert r)).filter (· ∈ S)).card = 2 at hxyz_eq
    omega
  refine ⟨?_, hunit_eq⟩
  ext v
  cases v with
  | x => simp [hx, lowerBoundMinVC]
  | y => simp [hy, lowerBoundMinVC]
  | z => simp [hz, lowerBoundMinVC]
  | unit i k =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hu i
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h0, h1, h2, h3, h4, h5, lowerBoundMinVC]

end UnitMVC

end Papers.arxiv_2607_23155
