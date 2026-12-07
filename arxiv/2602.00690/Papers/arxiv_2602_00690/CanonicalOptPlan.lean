module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00690.CanonicalPlans

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Canonical Optimal Painting Plans on Co-gem-free Graphs (`arXiv:2602.00690v1`, Sections 4 & 6)

This module proves Claims 1 and 2 (`cla:canonical_optplan:one`, `cla:canonical_optplan:two`) and
Lemma 9 (`lem:canonical_optplan`) of Rosenke and Scheibner (`arXiv:2602.00690v1`), showing that
every finite co-gem-free graph containing an induced `P₄` admits a maximal `(12, <)`-canonical
optimal painting plan.

## Main results

* `cla_canonical_optplan_one` (`cla:canonical_optplan:one`): gap bound `α + 1 ∈ {β, γ, δ, s - 1}`.
* `cla_canonical_optplan_two` (`cla:canonical_optplan:two`): gap bound `σ + 1, σ + 2`, or `σ + 3`
  belongs to `{γ, δ, s - 1}` for `σ ∈ {β, γ, δ}`.
* `lem_canonical_optplan` (`lem:canonical_optplan`): existence of an optimal `(D, k, <)`-canonical
  painting plan with `k ≤ 12` for some dominating induced `P₄` `D`.
* `exists_isMaximalTwelveCanonical_optimal`: existence of a maximal `(12, <)`-canonical optimal
  painting plan.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph

section CanonicalOptPlan

variable {V C : Type*}

/-- Helper: `l.getD k 0 = l[k]` when `k < l.length`. -/
private theorem getD_zero_eq_getElem {l : List ℕ} {k : ℕ} (hk : k < l.length) :
    l.getD k 0 = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- Helper: equal indices yield equal list entries without motive issues. -/
private theorem list_getElem_congr {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

/-- Helper for backwards laminar closure: absorb `B` into `A` if they intersect. -/
private noncomputable def absorbSet (A B : Set V) : Set V := by
  classical exact if (A ∩ B).Nonempty then A ∪ B else A

private theorem subset_absorbSet (A B : Set V) : A ⊆ absorbSet A B := by
  classical
  unfold absorbSet
  split_ifs
  · exact Set.subset_union_left
  · exact le_rfl

private theorem absorbSet_subset (A B : Set V) : absorbSet A B ⊆ A ∪ B := by
  classical
  unfold absorbSet
  split_ifs
  · exact le_rfl
  · exact Set.subset_union_left

private theorem absorbSet_isPaintingArea {G : SimpleGraph V} {A B : Set V}
    (hA : IsPaintingArea G A) (hB : IsPaintingArea G B) :
    IsPaintingArea G (absorbSet A B) := by
  classical
  unfold absorbSet
  split_ifs with h
  · exact hA.union hB h
  · exact hA

private theorem absorbSet_laminar (A B : Set V) :
    B ⊆ absorbSet A B ∨ Disjoint (absorbSet A B) B := by
  classical
  unfold absorbSet
  split_ifs with h
  · exact Or.inl Set.subset_union_right
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

private theorem absorbSet_preserves_laminar {A B C : Set V}
    (hAC : C ⊆ A ∨ Disjoint A C) (hBC : B ⊆ C ∨ Disjoint C B) :
    C ⊆ absorbSet A B ∨ Disjoint (absorbSet A B) C := by
  classical
  rcases hAC with hsub | hdisj
  · exact Or.inl (hsub.trans (subset_absorbSet A B))
  · unfold absorbSet
    split_ifs with hAB
    · rcases hBC with hBC_sub | hCB_disj
      · exfalso
        obtain ⟨w, hwA, hwB⟩ := hAB
        exact Set.disjoint_left.mp hdisj hwA (hBC_sub hwB)
      · exact Or.inr (Disjoint.union_left hdisj hCB_disj.symm)
    · exact Or.inr hdisj

/-- **Claim 1 (`cla:canonical_optplan:one`)**: for a maximal finishing pair `(P, D)` on a
co-gem-free graph `G` with sorted finalizing indices `α ≤ β ≤ γ ≤ δ` of `D` and `s = P.length`,
if `α < s - 1`, then `α + 1 ∈ {β, γ, δ, s - 1}`. -/
theorem cla_canonical_optplan_one
    {G : SimpleGraph V} (hG : IsCoGemFree G) {t : V → C}
    {P : List (Stroke V C)} {D : Finset V} (hmax : IsMaxFinishingPair G t P D)
    (hlt : (sortedFinalizingIndices P D).getD 0 0 < P.length - 1) :
    let L := sortedFinalizingIndices P D
    let α := L.getD 0 0
    α + 1 = L.getD 1 0 ∨ α + 1 = L.getD 2 0 ∨ α + 1 = L.getD 3 0 ∨ α + 1 = P.length - 1 := by
  classical
  dsimp only
  set L := sortedFinalizingIndices P D
  set α := L.getD 0 0
  by_contra hnot
  push Not at hnot
  obtain ⟨hnb, hnc, hnd, hns⟩ := hnot
  have hDcard : D.card = 4 := by
    have := hmax.isInducedP4.ncard_eq_four; rwa [Set.ncard_coe_finset] at this
  have hLlen : L.length = 4 := (length_sortedFinalizingIndices P D).trans hDcard
  have hLpw : L.Pairwise (· ≤ ·) := pairwise_sortedFinalizingIndices P D
  have hDdom : G.IsDominatingSet (D : Set V) := obs_cogemFree_dominatingPfour hG hmax.isInducedP4
  have hDarea : IsPaintingArea G (D : Set V) := hmax.isInducedP4.isPaintingArea
  have hα_lt : α < P.length := by omega
  have hα1_lt : α + 1 < P.length := by omega
  have hL0 : L[0]'(by omega) = α := (getD_zero_eq_getElem (by omega : 0 < L.length)).symm
  have hL1 : L[1]'(by omega) = L.getD 1 0 := (getD_zero_eq_getElem (by omega : 1 < L.length)).symm
  have hL2 : L[2]'(by omega) = L.getD 2 0 := (getD_zero_eq_getElem (by omega : 2 < L.length)).symm
  have hL3 : L[3]'(by omega) = L.getD 3 0 := (getD_zero_eq_getElem (by omega : 3 < L.length)).symm
  have hD_fin : ∀ v ∈ D, finalizingIndex P v = α ∨ α + 1 < finalizingIndex P v := by
    intro v hvD
    have hmem : finalizingIndex P v ∈ L := mem_sortedFinalizingIndices_iff.mpr ⟨v, hvD, rfl⟩
    obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hmem
    have hge_α : α ≤ finalizingIndex P v := by
      rw [← hkEq, ← hL0]
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hLpw 0 k (by omega) hk hpos
    have hne_α1 : finalizingIndex P v ≠ α + 1 := by
      rw [← hkEq]
      have hk4 : k < 4 := hLlen ▸ hk
      interval_cases k
      · rw [hL0]; omega
      · rw [hL1]; exact Ne.symm hnb
      · rw [hL2]; exact Ne.symm hnc
      · rw [hL3]; exact Ne.symm hnd
    omega
  obtain ⟨a, haD, ha_fin⟩ : ∃ a ∈ D, finalizingIndex P a = α := by
    refine mem_sortedFinalizingIndices_iff.mp ?_
    rw [← hL0]
    exact List.getElem_mem (l := L) (n := 0) (by omega)
  let σ₀ : Stroke V C := ⟨P[α + 1].area ∪ (D : Set V), P[α + 1].color⟩
  let σ₁ : Stroke V C := ⟨(P[α].area \ P[α + 1].area) ∪ (D : Set V), P[α].color⟩
  let P' : List (Stroke V C) := (P.set α σ₀).set (α + 1) σ₁
  have hP'len : P'.length = P.length := by simp [P']
  have hP'get_α : P'[α]'(by omega) = σ₀ := by
    simp [P', List.getElem_set_ne (by omega : α + 1 ≠ α)]
  have hP'get_α1 : P'[α + 1]'(by omega) = σ₁ := by
    simp [P']
  have hP'get_other : ∀ j (hj : j < P.length), j ≠ α → j ≠ α + 1 → P'[j]'(by omega) = P[j] := by
    intro j hj hj0 hj1
    simp [P', List.getElem_set_ne (Ne.symm hj1), List.getElem_set_ne (Ne.symm hj0)]
  have hP'areas : ∀ τ ∈ P', IsPaintingArea G τ.area := by
    intro τ hτ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
    have hjP : j < P.length := hP'len ▸ hj
    by_cases hj0 : j = α
    · subst j; rw [hP'get_α]
      exact isPaintingArea_of_superset_dominating hDarea hDdom Set.subset_union_right
    · by_cases hj1 : j = α + 1
      · subst j; rw [hP'get_α1]
        exact isPaintingArea_of_superset_dominating hDarea hDdom Set.subset_union_right
      · rw [hP'get_other j hjP hj0 hj1]
        exact hmax.isOptimalPlan.isPaintingPlan.area_isPaintingArea (List.getElem_mem hjP)
  have hP'paint : applyPlan P' emptyPainting = totalPainting t := by
    funext v
    set j := finalizingIndex P v
    obtain ⟨hfin, _, hcol_j⟩ :=
      mem_finalizedSet_finalizingIndex hmax.isOptimalPlan.isPaintingPlan v
    obtain ⟨hj, hvj, hlast_j⟩ := mem_finalizedSet_iff.mp hfin
    rw [totalPainting_apply]
    by_cases hj_gt : α + 1 < j
    · refine (applyPlan_eq_some_of_last (i := j) (by omega) ?_ ?_).trans ?_
      · rwa [hP'get_other j hj (by omega) (by omega)]
      · intro m hm hjm
        rw [hP'get_other m (hP'len ▸ hm) (by omega) (by omega)]
        exact hlast_j m (hP'len ▸ hm) hjm
      · rw [hP'get_other j hj (by omega) (by omega), hcol_j]
    · by_cases hvD : v ∈ D
      · rcases hD_fin v hvD with hjα | hjgt
        · refine (applyPlan_eq_some_of_last (i := α + 1) (by omega) ?_ ?_).trans ?_
          · rw [hP'get_α1]; exact Or.inr hvD
          · intro m hm hmgt
            rw [hP'get_other m (hP'len ▸ hm) (by omega) (by omega)]
            exact hlast_j m (hP'len ▸ hm) (by omega)
          · rw [hP'get_α1]; simp only [σ₁]
            rw [← list_getElem_congr hj hα_lt hjα, hcol_j]
        · omega
      · by_cases hj_α1 : j = α + 1
        · have hv_α1 : v ∈ P[α + 1].area := by
            rw [← list_getElem_congr hj hα1_lt hj_α1]; exact hvj
          refine (applyPlan_eq_some_of_last (i := α) (by omega) ?_ ?_).trans ?_
          · rw [hP'get_α]; exact Or.inl hv_α1
          · intro m hm hmgt
            by_cases hm1 : m = α + 1
            · subst m
              rw [hP'get_α1]
              rintro (⟨_, hnot1⟩ | hvD')
              · exact hnot1 hv_α1
              · exact hvD hvD'
            · rw [hP'get_other m (hP'len ▸ hm) (by omega) hm1]
              exact hlast_j m (hP'len ▸ hm) (by omega)
          · rw [hP'get_α]; simp only [σ₀]
            rw [← list_getElem_congr hj hα1_lt hj_α1, hcol_j]
        · by_cases hj_α : j = α
          · have hv_α : v ∈ P[α].area := by
              rw [← list_getElem_congr hj hα_lt hj_α]; exact hvj
            have hv_not1 : v ∉ P[α + 1].area := hlast_j (α + 1) hα1_lt (by omega)
            refine (applyPlan_eq_some_of_last (i := α + 1) (by omega) ?_ ?_).trans ?_
            · rw [hP'get_α1]; exact Or.inl ⟨hv_α, hv_not1⟩
            · intro m hm hmgt
              rw [hP'get_other m (hP'len ▸ hm) (by omega) (by omega)]
              exact hlast_j m (hP'len ▸ hm) (by omega)
            · rw [hP'get_α1]; simp only [σ₁]
              rw [← list_getElem_congr hj hα_lt hj_α, hcol_j]
          · have hj_lt : j < α := by omega
            have hv_notα : v ∉ P[α].area := hlast_j α hα_lt hj_lt
            have hv_notα1 : v ∉ P[α + 1].area := hlast_j (α + 1) hα1_lt (by omega)
            refine (applyPlan_eq_some_of_last (i := j) (by omega) ?_ ?_).trans ?_
            · rwa [hP'get_other j hj (by omega) (by omega)]
            · intro m hm hjm
              by_cases hm0 : m = α
              · subst m; rw [hP'get_α]
                rintro (h | h)
                · exact hv_notα1 h
                · exact hvD h
              · by_cases hm1 : m = α + 1
                · subst m; rw [hP'get_α1]
                  rintro (⟨h, _⟩ | h)
                  · exact hv_notα h
                  · exact hvD h
                · rw [hP'get_other m (hP'len ▸ hm) hm0 hm1]
                  exact hlast_j m (hP'len ▸ hm) hjm
            · rw [hP'get_other j hj (by omega) (by omega), hcol_j]
  have hP'opt : IsOptimalPlan G t P' :=
    isOptimalPlan_iff.mpr
      ⟨isPaintingPlan_iff.mpr
          ⟨fun h ↦ by
            have h0 : P'.length = 0 := by simp [h]
            omega, hP'areas, hP'paint⟩,
        fun Q hQ ↦ hP'len ▸ hmax.isOptimalPlan.length_le hQ⟩
  have hD_fin' : ∀ v ∈ D,
      (finalizingIndex P v = α → finalizingIndex P' v = α + 1) ∧
      (α + 1 < finalizingIndex P v → finalizingIndex P' v = finalizingIndex P v) := by
    intro v hvD
    obtain ⟨hj, hvj, hlast_j⟩ := mem_finalizedSet_iff.mp
      (mem_finalizedSet_finalizingIndex hmax.isOptimalPlan.isPaintingPlan v).1
    constructor
    · intro hEq
      refine finalizingIndex_spec (by omega) (by rw [hP'get_α1]; exact Or.inr hvD) ?_
      intro m hm hmgt
      rw [hP'get_other m (hP'len ▸ hm) (by omega) (by omega)]
      exact hlast_j m (hP'len ▸ hm) (by omega)
    · intro hgt
      refine finalizingIndex_spec (by omega) (by rwa [hP'get_other _ hj (by omega) (by omega)]) ?_
      intro m hm hmgt
      rw [hP'get_other m (hP'len ▸ hm) (by omega) (by omega)]
      exact hlast_j m (hP'len ▸ hm) hmgt
  have hle_D : ∀ v ∈ D, finalizingIndex P v ≤ finalizingIndex P' v := by
    intro v hvD
    rcases hD_fin v hvD with h1 | h2
    · rw [(hD_fin' v hvD).1 h1, h1]; omega
    · rw [(hD_fin' v hvD).2 h2]
  have hlt_a : finalizingIndex P a < finalizingIndex P' a := by
    rw [(hD_fin' a haD).1 ha_fin, ha_fin]; omega
  have hstrict := finishingIndexOfFinset_lt_of_pointwise hP'len (by omega) hDcard hle_D
    ⟨a, haD, hlt_a⟩
  have hle_max := hmax.finishingIndex_le hP'opt hmax.isInducedP4
  omega

/-- Backwards laminar closure of strokes `{σ, σ+1, σ+2, σ+3}` in Claim 2 (`main.tex`, lines
822–830): produces a plan `P'` of identical length, identical finalizing indices on every vertex,
and laminar areas (`A_j ⊆ A_i ∨ Disjoint A_i A_j`) for all `σ ≤ i < j ≤ σ + 3`. -/
private theorem exists_laminar_quad
    {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)} {D : Finset V}
    (hmax : IsMaxFinishingPair G t P D) {σ : ℕ} (hσ3 : σ + 3 < P.length) :
    ∃ (P' : List (Stroke V C)) (hlen : P'.length = P.length),
      IsMaxFinishingPair G t P' D ∧
      (∀ v : V, finalizingIndex P' v = finalizingIndex P v) ∧
      (∀ i j (_ : σ ≤ i) (_ : i < j) (_ : j ≤ σ + 3),
        (P'[j]'(by omega)).area ⊆ (P'[i]'(by omega)).area ∨
          Disjoint (P'[i]'(by omega)).area (P'[j]'(by omega)).area) := by
  classical
  let Az := P[σ + 3].area
  let Ay := absorbSet P[σ + 2].area Az
  let S1 := absorbSet P[σ + 1].area Ay
  let Ax := absorbSet S1 Az
  let T1 := absorbSet P[σ].area Ax
  let T2 := absorbSet T1 Ay
  let Aσ := absorbSet T2 Az
  have harea : ∀ k (hk : k < P.length), IsPaintingArea G P[k].area := fun k hk ↦
    hmax.isOptimalPlan.isPaintingPlan.area_isPaintingArea (List.getElem_mem hk)
  have hAz_area : IsPaintingArea G Az := harea (σ + 3) hσ3
  have hAy_area : IsPaintingArea G Ay :=
    absorbSet_isPaintingArea (harea (σ + 2) (by omega)) hAz_area
  have hS1_area : IsPaintingArea G S1 :=
    absorbSet_isPaintingArea (harea (σ + 1) (by omega)) hAy_area
  have hAx_area : IsPaintingArea G Ax := absorbSet_isPaintingArea hS1_area hAz_area
  have hT1_area : IsPaintingArea G T1 := absorbSet_isPaintingArea (harea σ (by omega)) hAx_area
  have hT2_area : IsPaintingArea G T2 := absorbSet_isPaintingArea hT1_area hAy_area
  have hAσ_area : IsPaintingArea G Aσ := absorbSet_isPaintingArea hT2_area hAz_area
  have h_yz : Az ⊆ Ay ∨ Disjoint Ay Az := absorbSet_laminar _ _
  have h_xz : Az ⊆ Ax ∨ Disjoint Ax Az := absorbSet_laminar _ _
  have h_xy : Ay ⊆ Ax ∨ Disjoint Ax Ay :=
    absorbSet_preserves_laminar (absorbSet_laminar _ _) h_yz
  have h_σz : Az ⊆ Aσ ∨ Disjoint Aσ Az := absorbSet_laminar _ _
  have h_σy : Ay ⊆ Aσ ∨ Disjoint Aσ Ay :=
    absorbSet_preserves_laminar (absorbSet_laminar _ _) h_yz
  have h_σx : Ax ⊆ Aσ ∨ Disjoint Aσ Ax :=
    absorbSet_preserves_laminar
      (absorbSet_preserves_laminar (absorbSet_laminar _ _) h_xy) h_xz
  have hAy_sub : Ay ⊆ P[σ + 2].area ∪ P[σ + 3].area := absorbSet_subset _ _
  have hAx_sub : Ax ⊆ P[σ + 1].area ∪ P[σ + 2].area ∪ P[σ + 3].area := by
    intro v hv
    rcases absorbSet_subset S1 Az hv with hS1 | h3
    · rcases absorbSet_subset P[σ + 1].area Ay hS1 with h1 | hAy
      · exact Or.inl (Or.inl h1)
      · rcases hAy_sub hAy with h2 | h3
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
    · exact Or.inr h3
  have hAσ_sub : Aσ ⊆ P[σ].area ∪ P[σ + 1].area ∪ P[σ + 2].area ∪ P[σ + 3].area := by
    intro v hv
    rcases absorbSet_subset T2 Az hv with hT2 | h3
    · rcases absorbSet_subset T1 Ay hT2 with hT1 | hAy
      · rcases absorbSet_subset P[σ].area Ax hT1 with h0 | hAx
        · exact Or.inl (Or.inl (Or.inl h0))
        · rcases hAx_sub hAx with ((h1 | h2) | h3)
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3
      · rcases hAy_sub hAy with h2 | h3
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
    · exact Or.inr h3
  have hP_sub_Ay : P[σ + 2].area ⊆ Ay := subset_absorbSet _ _
  have hP_sub_Ax : P[σ + 1].area ⊆ Ax := (subset_absorbSet _ _).trans (subset_absorbSet _ _)
  have hP_sub_Aσ : P[σ].area ⊆ Aσ :=
    ((subset_absorbSet _ _).trans (subset_absorbSet _ _)).trans (subset_absorbSet _ _)
  let P' : List (Stroke V C) :=
    ((P.set σ ⟨Aσ, P[σ].color⟩).set (σ + 1) ⟨Ax, P[σ + 1].color⟩).set (σ + 2) ⟨Ay, P[σ + 2].color⟩
  have hP'len : P'.length = P.length := by simp [P']
  have hget_σ : P'[σ]'(by omega) = ⟨Aσ, P[σ].color⟩ := by
    simp [P', List.getElem_set_ne (by omega : σ + 2 ≠ σ),
      List.getElem_set_ne (by omega : σ + 1 ≠ σ)]
  have hget_x : P'[σ + 1]'(by omega) = ⟨Ax, P[σ + 1].color⟩ := by
    simp [P', List.getElem_set_ne (by omega : σ + 2 ≠ σ + 1)]
  have hget_y : P'[σ + 2]'(by omega) = ⟨Ay, P[σ + 2].color⟩ := by
    simp [P']
  have hget_other : ∀ k (hk : k < P.length),
      k ≠ σ → k ≠ σ + 1 → k ≠ σ + 2 → P'[k]'(by omega) = P[k] := by
    intro k hk h0 h1 h2
    simp [P', List.getElem_set_ne (Ne.symm h2), List.getElem_set_ne (Ne.symm h1),
      List.getElem_set_ne (Ne.symm h0)]
  have hP'col : ∀ k (hk : k < P.length), (P'[k]'(by omega)).color = P[k].color := by
    intro k hk
    by_cases h0 : k = σ
    · subst k; rw [hget_σ]
    · by_cases h1 : k = σ + 1
      · subst k; rw [hget_x]
      · by_cases h2 : k = σ + 2
        · subst k; rw [hget_y]
        · rw [hget_other k hk h0 h1 h2]
  have hP_sub_P' : ∀ k (hk : k < P.length), P[k].area ⊆ (P'[k]'(by omega)).area := by
    intro k hk
    by_cases h0 : k = σ
    · subst k; rw [hget_σ]; exact hP_sub_Aσ
    · by_cases h1 : k = σ + 1
      · subst k; rw [hget_x]; exact hP_sub_Ax
      · by_cases h2 : k = σ + 2
        · subst k; rw [hget_y]; exact hP_sub_Ay
        · rw [hget_other k hk h0 h1 h2]
  have hP'_areas : ∀ τ ∈ P', IsPaintingArea G τ.area := by
    intro τ hτ
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
    have hkP : k < P.length := hP'len ▸ hk
    by_cases h0 : k = σ
    · subst k; rw [hget_σ]; exact hAσ_area
    · by_cases h1 : k = σ + 1
      · subst k; rw [hget_x]; exact hAx_area
      · by_cases h2 : k = σ + 2
        · subst k; rw [hget_y]; exact hAy_area
        · rw [hget_other k hkP h0 h1 h2]; exact harea k hkP
  have hlast_same : ∀ v : V,
      let j := finalizingIndex P v
      ∃ hj : j < P'.length, v ∈ P'[j].area ∧ ∀ m (hm : m < P'.length), j < m → v ∉ P'[m].area := by
    intro v
    set j := finalizingIndex P v
    obtain ⟨hj, hvj, hlast_j⟩ := mem_finalizedSet_iff.mp
      (mem_finalizedSet_finalizingIndex hmax.isOptimalPlan.isPaintingPlan v).1
    refine ⟨by omega, hP_sub_P' j hj hvj, fun m hm hjm hvm ↦ ?_⟩
    have hmP : m < P.length := hP'len ▸ hm
    by_cases h0 : m = σ
    · subst m; rw [hget_σ] at hvm
      rcases hAσ_sub hvm with (((h | h) | h) | h)
      · exact hlast_j σ (by omega) hjm h
      · exact hlast_j (σ + 1) (by omega) (by omega) h
      · exact hlast_j (σ + 2) (by omega) (by omega) h
      · exact hlast_j (σ + 3) hσ3 (by omega) h
    · by_cases h1 : m = σ + 1
      · subst m; rw [hget_x] at hvm
        rcases hAx_sub hvm with ((h | h) | h)
        · exact hlast_j (σ + 1) (by omega) hjm h
        · exact hlast_j (σ + 2) (by omega) (by omega) h
        · exact hlast_j (σ + 3) hσ3 (by omega) h
      · by_cases h2 : m = σ + 2
        · subst m; rw [hget_y] at hvm
          rcases hAy_sub hvm with h | h
          · exact hlast_j (σ + 2) (by omega) hjm h
          · exact hlast_j (σ + 3) hσ3 (by omega) h
        · rw [hget_other m hmP h0 h1 h2] at hvm
          exact hlast_j m hmP hjm hvm
  have hP'fin : ∀ v : V, finalizingIndex P' v = finalizingIndex P v := by
    intro v
    obtain ⟨hj, hvj, hlast⟩ := hlast_same v
    exact finalizingIndex_spec hj hvj hlast
  have hP'paint : applyPlan P' emptyPainting = totalPainting t := by
    funext v
    obtain ⟨hj, hvj, hlast⟩ := hlast_same v
    obtain ⟨_, hjP, hcol⟩ := mem_finalizedSet_finalizingIndex hmax.isOptimalPlan.isPaintingPlan v
    rw [totalPainting_apply]
    exact (applyPlan_eq_some_of_last hj hvj hlast).trans (by rw [hP'col _ hjP, hcol])
  have hP'opt : IsOptimalPlan G t P' :=
    isOptimalPlan_iff.mpr
      ⟨isPaintingPlan_iff.mpr
          ⟨fun h ↦ by
            have h0 : P'.length = 0 := by simp [h]
            omega, hP'_areas, hP'paint⟩,
        fun Q hQ ↦ hP'len ▸ hmax.isOptimalPlan.length_le hQ⟩
  have hP'max : IsMaxFinishingPair G t P' D := by
    refine isMaxFinishingPair_iff.mpr ⟨hP'opt, hmax.isInducedP4, fun Q D' hQ hD' ↦ ?_⟩
    have hEq : finishingIndexOfFinset P' D = finishingIndexOfFinset P D := by
      rw [finishingIndexOfFinset_eq, finishingIndexOfFinset_eq, hP'len,
        sortedFinalizingIndices_congr fun v _ ↦ hP'fin v]
    rw [hEq]
    exact hmax.finishingIndex_le hQ hD'
  refine ⟨P', hP'len, hP'max, hP'fin, fun i j hi hij hj3 ↦ ?_⟩
  have hget_z : P'[σ + 3]'(by omega) = P[σ + 3] :=
    hget_other (σ + 3) hσ3 (by omega) (by omega) (by omega)
  have hi_cases : i = σ ∨ i = σ + 1 ∨ i = σ + 2 := by omega
  rcases hi_cases with hi_eq | hi_eq | hi_eq
  · subst i
    have hj_cases : j = σ + 1 ∨ j = σ + 2 ∨ j = σ + 3 := by omega
    rcases hj_cases with hj_eq | hj_eq | hj_eq
    · subst j; simpa only [hget_σ, hget_x] using h_σx
    · subst j; simpa only [hget_σ, hget_y] using h_σy
    · subst j; simpa only [hget_σ, hget_z] using h_σz
  · subst i
    have hj_cases : j = σ + 2 ∨ j = σ + 3 := by omega
    rcases hj_cases with hj_eq | hj_eq
    · subst j; simpa only [hget_x, hget_y] using h_xy
    · subst j; simpa only [hget_x, hget_z] using h_xz
  · subst i
    have hj_eq : j = σ + 3 := by omega
    subst j
    simpa only [hget_y, hget_z] using h_yz

/-- Moving stroke `σ + j` directly before stroke `σ` and subtracting `F_P(σ + j)` from strokes
`σ, ..., σ + j - 1` yields a contradiction to `IsMaxFinishingPair` whenever the adjusted areas
remain valid painting areas (`main.tex`, Table 1 & lines 855–898). -/
private theorem false_of_move_stroke_forward
    {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)} {D : Finset V}
    (hmax : IsMaxFinishingPair G t P D) {σ j : ℕ} (hj1 : 1 ≤ j) (hσj : σ + j < P.length)
    (hσ_in_D : ∃ v ∈ D, finalizingIndex P v = σ)
    (hno_D : ∀ v ∈ D, ∀ r, 1 ≤ r → r ≤ j → finalizingIndex P v ≠ σ + r)
    (hvalid : ∀ r (hr : r < j),
      IsPaintingArea G ((P[σ + r]'(by omega)).area \ finalizedSet P (σ + j))) :
    False := by
  classical
  let F := finalizedSet P (σ + j)
  let P' : List (Stroke V C) := List.ofFn fun i : Fin P.length ↦
    if i.val = σ then P[σ + j]
    else if h : σ < i.val ∧ i.val ≤ σ + j then
      ⟨(P[i.val - 1]'(by omega)).area \ F, (P[i.val - 1]'(by omega)).color⟩
    else P[i.val]
  have hP'len : P'.length = P.length := List.length_ofFn
  have hget_σ : P'[σ]'(by omega) = P[σ + j] := by simp [P']
  have hget_mid : ∀ (i : ℕ) (hi : σ < i) (hle : i ≤ σ + j),
      P'[i]'(by omega) = ⟨(P[i - 1]'(by omega)).area \ F, (P[i - 1]'(by omega)).color⟩ := by
    intro i hi hle
    have hne : i ≠ σ := by omega
    have hcond : σ < i ∧ i ≤ σ + j := ⟨hi, hle⟩
    simp only [P', List.getElem_ofFn, hne, ↓reduceIte, hcond, and_self, ↓reduceDIte]
  have hget_out : ∀ (i : ℕ) (hi : i < P.length),
      i < σ ∨ σ + j < i → P'[i]'(by omega) = P[i] := by
    intro i hi hout
    have h1 : i ≠ σ := by omega
    have h2 : ¬ (σ < i ∧ i ≤ σ + j) := by omega
    simp only [P', List.getElem_ofFn, h1, ↓reduceIte, h2, ↓reduceDIte]
  have hP'areas : ∀ τ ∈ P', IsPaintingArea G τ.area := by
    intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    have hiP : i < P.length := hP'len ▸ hi
    by_cases hi0 : i = σ
    · subst i; rw [hget_σ]
      exact hmax.isOptimalPlan.isPaintingPlan.area_isPaintingArea (List.getElem_mem hσj)
    · by_cases him : σ < i ∧ i ≤ σ + j
      · rw [hget_mid i him.1 him.2]
        have hr : i - 1 - σ < j := by omega
        have heq : σ + (i - 1 - σ) = i - 1 := by omega
        simpa only [heq] using hvalid (i - 1 - σ) hr
      · rw [hget_out i hiP (by omega)]
        exact hmax.isOptimalPlan.isPaintingPlan.area_isPaintingArea (List.getElem_mem hiP)
  have hP'spec : ∀ v : V,
      let f := finalizingIndex P v
      let f' := if f = σ + j then σ else if σ ≤ f ∧ f < σ + j then f + 1 else f
      ∃ hf' : f' < P'.length,
        v ∈ P'[f'].area ∧
        (∀ m (hm : m < P'.length), f' < m → v ∉ P'[m].area) ∧
        P'[f'].color = t v := by
    intro v
    set f := finalizingIndex P v
    obtain ⟨hfin, _, hcol_f⟩ :=
      mem_finalizedSet_finalizingIndex hmax.isOptimalPlan.isPaintingPlan v
    obtain ⟨hf, hvf, hlast_f⟩ := mem_finalizedSet_iff.mp hfin
    by_cases hf_eq : f = σ + j
    · simp only [hf_eq, ↓reduceIte]
      have hv_σj : v ∈ P[σ + j].area := by rw [← list_getElem_congr hf hσj hf_eq]; exact hvf
      refine ⟨by omega, by rw [hget_σ]; exact hv_σj, fun m hm hmgt ↦ ?_,
        by rw [hget_σ, ← list_getElem_congr hf hσj hf_eq, hcol_f]⟩
      by_cases hmle : m ≤ σ + j
      · rw [hget_mid m hmgt hmle]
        exact fun h ↦ h.2 (mem_finalizedSet_iff.mpr
          ⟨hσj, hv_σj, fun k hk hlt ↦ hlast_f k hk (by omega)⟩)
      · rw [hget_out m (hP'len ▸ hm) (Or.inr (by omega))]
        exact hlast_f m (hP'len ▸ hm) (by omega)
    · by_cases hf_mid : σ ≤ f ∧ f < σ + j
      · simp only [hf_eq, ↓reduceIte, hf_mid, and_self]
        have hv_notF : v ∉ F := fun h ↦
          hf_eq ((mem_finalizedSet_iff_finalizingIndex_eq hmax.isOptimalPlan.isPaintingPlan).mp h)
        refine ⟨by omega, ?_, fun m hm hmgt ↦ ?_, ?_⟩
        · rw [hget_mid (f + 1) (by omega) (by omega)]
          exact ⟨by simpa using hvf, hv_notF⟩
        · by_cases hmle : m ≤ σ + j
          · rw [hget_mid m (by omega) hmle]
            exact fun h ↦ hlast_f (m - 1) (by omega) (by omega) h.1
          · rw [hget_out m (hP'len ▸ hm) (Or.inr (by omega))]
            exact hlast_f m (hP'len ▸ hm) (by omega)
        · rw [hget_mid (f + 1) (by omega) (by omega)]
          simpa using hcol_f
      · simp only [hf_eq, ↓reduceIte, hf_mid]
        refine ⟨by omega, by rw [hget_out f hf (by omega)]; exact hvf, fun m hm hmgt ↦ ?_,
          by rw [hget_out f hf (by omega)]; exact hcol_f⟩
        by_cases hfl : f < σ
        · by_cases hm0 : m = σ
          · subst m; rw [hget_σ]; exact hlast_f (σ + j) hσj (by omega)
          · by_cases hmm : σ < m ∧ m ≤ σ + j
            · rw [hget_mid m hmm.1 hmm.2]
              exact fun h ↦ hlast_f (m - 1) (by omega) (by omega) h.1
            · rw [hget_out m (hP'len ▸ hm) (by omega)]
              exact hlast_f m (hP'len ▸ hm) hmgt
        · rw [hget_out m (hP'len ▸ hm) (Or.inr (by omega))]
          exact hlast_f m (hP'len ▸ hm) hmgt
  have hP'paint : applyPlan P' emptyPainting = totalPainting t := by
    funext v
    obtain ⟨hf', hv', hlast', hcol'⟩ := hP'spec v
    rw [totalPainting_apply]
    exact (applyPlan_eq_some_of_last hf' hv' hlast').trans (congrArg some hcol')
  have hP'opt : IsOptimalPlan G t P' :=
    isOptimalPlan_iff.mpr
      ⟨isPaintingPlan_iff.mpr
          ⟨fun h ↦ by
            have h0 : P'.length = 0 := by simp [h]
            omega, hP'areas, hP'paint⟩,
        fun Q hQ ↦ hP'len ▸ hmax.isOptimalPlan.length_le hQ⟩
  have hP'fin : ∀ v : V,
      finalizingIndex P' v =
        if finalizingIndex P v = σ + j then σ
        else if σ ≤ finalizingIndex P v ∧ finalizingIndex P v < σ + j then finalizingIndex P v + 1
        else finalizingIndex P v := by
    intro v
    obtain ⟨hf', hv', hlast', _⟩ := hP'spec v
    exact finalizingIndex_spec hf' hv' hlast'
  have hle_D : ∀ v ∈ D, finalizingIndex P v ≤ finalizingIndex P' v := by
    intro v hvD
    rw [hP'fin v]
    have hne : finalizingIndex P v ≠ σ + j := hno_D v hvD j hj1 le_rfl
    simp only [hne, ↓reduceIte]
    split_ifs <;> omega
  obtain ⟨v₀, hv₀D, hv₀_fin⟩ := hσ_in_D
  have hlt_v₀ : finalizingIndex P v₀ < finalizingIndex P' v₀ := by
    have hne : σ ≠ σ + j := by omega
    have hmid : σ ≤ σ ∧ σ < σ + j := ⟨le_rfl, by omega⟩
    rw [hP'fin v₀, hv₀_fin]
    simp only [hne, hmid, and_self, ↓reduceIte]
    omega
  have hDcard : D.card = 4 := by
    have := hmax.isInducedP4.ncard_eq_four; rwa [Set.ncard_coe_finset] at this
  have hstrict := finishingIndexOfFinset_lt_of_pointwise hP'len (by omega) hDcard hle_D
    ⟨v₀, hv₀D, hlt_v₀⟩
  have hle_max := hmax.finishingIndex_le hP'opt hmax.isInducedP4
  omega

/-- Helper: if `A \ F` is nonempty and not a painting area, then `{x : A | x.1 ∈ F}` is a
separator of `G[A]`. -/
private theorem isSeparator_of_not_isPaintingArea_diff {G : SimpleGraph V} {A F : Set V}
    (hdiff_ne : (A \ F).Nonempty) (hnot : ¬ IsPaintingArea G (A \ F)) :
    IsSeparator (G.induce A) {x : A | x.1 ∈ F} := by
  rw [isPaintingArea_iff] at hnot
  push Not at hnot
  have hnot_pre := hnot hdiff_ne
  rw [isSeparator_iff_not_preconnected]
  intro hpre
  apply hnot_pre
  intro ⟨u, huA, huF⟩ ⟨v, hvA, hvF⟩
  have hu_mem : (⟨u, huA⟩ : A) ∈ ({x : A | x.1 ∈ F} : Set A)ᶜ := huF
  have hv_mem : (⟨v, hvA⟩ : A) ∈ ({x : A | x.1 ∈ F} : Set A)ᶜ := hvF
  obtain ⟨w⟩ := hpre ⟨⟨u, huA⟩, hu_mem⟩ ⟨⟨v, hvA⟩, hv_mem⟩
  let φ : ((G.induce A).induce ({x : A | x.1 ∈ F} : Set A)ᶜ) →g G.induce (A \ F) :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun h ↦ h⟩
  exact ⟨w.map φ⟩

/-- **Claim 2 (`cla:canonical_optplan:two`)**: for a maximal finishing pair `(P, D)` on a
co-gem-free graph `G` with sorted finalizing indices `α ≤ β ≤ γ ≤ δ` of `D` and `s = P.length`,
for every `σ ∈ {β, γ, δ}` with `σ + 3 < s`, at least one of `σ + 1`, `σ + 2`, `σ + 3` belongs to
`{γ, δ, s - 1}`. -/
theorem cla_canonical_optplan_two
    {G : SimpleGraph V} (hG : IsCoGemFree G) {t : V → C}
    {P : List (Stroke V C)} {D : Finset V} (hmax : IsMaxFinishingPair G t P D)
    {σ : ℕ}
    (hσ : σ = (sortedFinalizingIndices P D).getD 1 0 ∨
      σ = (sortedFinalizingIndices P D).getD 2 0 ∨
      σ = (sortedFinalizingIndices P D).getD 3 0)
    (hσ3 : σ + 3 < P.length) :
    let L := sortedFinalizingIndices P D
    let T : Set ℕ := {L.getD 2 0, L.getD 3 0, P.length - 1}
    σ + 1 ∈ T ∨ σ + 2 ∈ T ∨ σ + 3 ∈ T := by
  classical
  dsimp only
  set L := sortedFinalizingIndices P D
  set α := L.getD 0 0
  set β := L.getD 1 0
  set γ := L.getD 2 0
  set δ := L.getD 3 0
  have hDcard : D.card = 4 := by
    have := hmax.isInducedP4.ncard_eq_four; rwa [Set.ncard_coe_finset] at this
  have hLlen : L.length = 4 := (length_sortedFinalizingIndices P D).trans hDcard
  have hLpw : L.Pairwise (· ≤ ·) := pairwise_sortedFinalizingIndices P D
  have hL0 : L[0]'(by omega) = α := (getD_zero_eq_getElem (by omega : 0 < L.length)).symm
  have hL1 : L[1]'(by omega) = β := (getD_zero_eq_getElem (by omega : 1 < L.length)).symm
  have hL2 : L[2]'(by omega) = γ := (getD_zero_eq_getElem (by omega : 2 < L.length)).symm
  have hL3 : L[3]'(by omega) = δ := (getD_zero_eq_getElem (by omega : 3 < L.length)).symm
  have hαβ : α ≤ β := by
    rw [← hL0, ← hL1]; exact List.pairwise_iff_getElem.mp hLpw 0 1 (by omega) (by omega) (by omega)
  have hβγ : β ≤ γ := by
    rw [← hL1, ← hL2]; exact List.pairwise_iff_getElem.mp hLpw 1 2 (by omega) (by omega) (by omega)
  have hγδ : γ ≤ δ := by
    rw [← hL2, ← hL3]; exact List.pairwise_iff_getElem.mp hLpw 2 3 (by omega) (by omega) (by omega)
  have hσ' : σ = β ∨ σ = γ ∨ σ = δ := hσ
  have hασ : α ≤ σ := by rcases hσ' with rfl | rfl | rfl <;> omega
  rcases eq_or_lt_of_le hασ with hα_eq | hα_lt
  · have hβ_eq : β = α := by rcases hσ' with rfl | rfl | rfl <;> omega
    have hα_lt_last : (sortedFinalizingIndices P D).getD 0 0 < P.length - 1 := by
      change α < P.length - 1; omega
    have hc1 := cla_canonical_optplan_one hG hmax hα_lt_last
    dsimp only at hc1
    change α + 1 = β ∨ α + 1 = γ ∨ α + 1 = δ ∨ α + 1 = P.length - 1 at hc1
    rcases hc1 with h1 | h2 | h3 | h4
    · omega
    · left; left; omega
    · left; right; left; omega
    · left; right; right; omega
  by_contra hnot
  push Not at hnot
  obtain ⟨h1_not, h2_not, h3_not⟩ := hnot
  obtain ⟨P', hP'len, hmax', hP'fin, hlam⟩ := exists_laminar_quad hmax hσ3
  have hL'eq : sortedFinalizingIndices P' D = L :=
    sortedFinalizingIndices_congr fun v _ ↦ hP'fin v
  have hσ_in_D : ∃ v ∈ D, finalizingIndex P' v = σ := by
    refine mem_sortedFinalizingIndices_iff.mp ?_
    rw [hL'eq]
    rcases hσ' with rfl | rfl | rfl
    · rw [← hL1]; exact List.getElem_mem (by omega)
    · rw [← hL2]; exact List.getElem_mem (by omega)
    · rw [← hL3]; exact List.getElem_mem (by omega)
  have hno_D : ∀ v ∈ D, ∀ r, 1 ≤ r → r ≤ 3 → finalizingIndex P' v ≠ σ + r := by
    intro v hvD r hr1 hr3 hEq
    have hmem : σ + r ∈ L := hL'eq ▸ mem_sortedFinalizingIndices_iff.mpr ⟨v, hvD, hEq⟩
    obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hmem
    have hk4 : k < 4 := hLlen ▸ hk
    interval_cases k
    · rw [hL0] at hkEq; omega
    · rw [hL1] at hkEq; rcases hσ' with rfl | rfl | rfl <;> omega
    · rw [hL2] at hkEq
      interval_cases r
      · exact h1_not (Or.inl hkEq.symm)
      · exact h2_not (Or.inl hkEq.symm)
      · exact h3_not (Or.inl hkEq.symm)
    · rw [hL3] at hkEq
      interval_cases r
      · exact h1_not (Or.inr (Or.inl hkEq.symm))
      · exact h2_not (Or.inr (Or.inl hkEq.symm))
      · exact h3_not (Or.inr (Or.inl hkEq.symm))
  set x := σ + 1
  set y := σ + 2
  set z := σ + 3
  have hσ_lt : σ < P'.length := by omega
  have hx_lt : x < P'.length := by omega
  have hy_lt : y < P'.length := by omega
  have hz_lt : z < P'.length := by omega
  set Aσ := P'[σ].area
  set Ax := P'[x].area
  set Ay := P'[y].area
  set Az := P'[z].area
  set Fσ := finalizedSet P' σ
  set Fx := finalizedSet P' x
  set Fy := finalizedSet P' y
  set Fz := finalizedSet P' z
  have hFσ_ne : Fσ.Nonempty := finalizedSet_nonempty_of_isOptimalPlan hmax'.isOptimalPlan hσ_lt
  have hFx_ne : Fx.Nonempty := finalizedSet_nonempty_of_isOptimalPlan hmax'.isOptimalPlan hx_lt
  have hFy_ne : Fy.Nonempty := finalizedSet_nonempty_of_isOptimalPlan hmax'.isOptimalPlan hy_lt
  have hFz_ne : Fz.Nonempty := finalizedSet_nonempty_of_isOptimalPlan hmax'.isOptimalPlan hz_lt
  have hFσ_sub : Fσ ⊆ Aσ := finalizedSet_subset_area hσ_lt
  have hFx_sub : Fx ⊆ Ax := finalizedSet_subset_area hx_lt
  have hFy_sub : Fy ⊆ Ay := finalizedSet_subset_area hy_lt
  have hFz_sub : Fz ⊆ Az := finalizedSet_subset_area hz_lt
  have hd_σx : Disjoint Fσ Fx := disjoint_finalizedSet (by omega)
  have hd_σy : Disjoint Fσ Fy := disjoint_finalizedSet (by omega)
  have hd_σz : Disjoint Fσ Fz := disjoint_finalizedSet (by omega)
  have hd_xy : Disjoint Fx Fy := disjoint_finalizedSet (by omega)
  have hd_xz : Disjoint Fx Fz := disjoint_finalizedSet (by omega)
  have hd_yz : Disjoint Fy Fz := disjoint_finalizedSet (by omega)
  have hAσ_conn : (G.induce Aσ).Connected :=
    (hmax'.isOptimalPlan.isPaintingPlan.area_isPaintingArea (List.getElem_mem hσ_lt)).connected
  have hAx_conn : (G.induce Ax).Connected :=
    (hmax'.isOptimalPlan.isPaintingPlan.area_isPaintingArea (List.getElem_mem hx_lt)).connected
  have hAy_conn : (G.induce Ay).Connected :=
    (hmax'.isOptimalPlan.isPaintingPlan.area_isPaintingArea (List.getElem_mem hy_lt)).connected
  have hAσ_cog : (G.induce Aσ).IsCograph :=
    isCograph_induce_area_of_gt_alpha hmax' hσ_lt (by rwa [hL'eq])
  have hAx_cog : (G.induce Ax).IsCograph :=
    isCograph_induce_area_of_gt_alpha hmax' hx_lt (by rw [hL'eq]; omega)
  have hAy_cog : (G.induce Ay).IsCograph :=
    isCograph_induce_area_of_gt_alpha hmax' hy_lt (by rw [hL'eq]; omega)
  have hsep_and_sub : ∀ {i k : ℕ} (hi : σ ≤ i) (hik : i < k) (hk : k ≤ z),
      ¬ IsPaintingArea G ((P'[i]'(by omega)).area \ finalizedSet P' k) →
      IsSeparator (G.induce (P'[i]'(by omega)).area)
        {q : (P'[i]'(by omega)).area | q.1 ∈ finalizedSet P' k} ∧
      (P'[k]'(by omega)).area ⊆ (P'[i]'(by omega)).area := by
    intro i k hi hik hk hnot_area
    have hFi_ne :=
      finalizedSet_nonempty_of_isOptimalPlan hmax'.isOptimalPlan (by omega : i < P'.length)
    obtain ⟨w, hw⟩ := hFi_ne
    have hdiff_ne : ((P'[i]'(by omega)).area \ finalizedSet P' k).Nonempty :=
      ⟨w, finalizedSet_subset_area (by omega) hw,
        Set.disjoint_left.mp (disjoint_finalizedSet (by omega : i ≠ k)) hw⟩
    have hsep := isSeparator_of_not_isPaintingArea_diff hdiff_ne hnot_area
    refine ⟨hsep, ?_⟩
    rcases hlam i k hi hik hk with hsub | hdisj
    · exact hsub
    · exfalso
      have hdiff_eq : (P'[i]'(by omega)).area \ finalizedSet P' k = (P'[i]'(by omega)).area := by
        ext q
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hFk ↦
          Set.disjoint_left.mp hdisj h (finalizedSet_subset_area (by omega) hFk)⟩⟩
      rw [hdiff_eq] at hnot_area
      exact hnot_area
        (hmax'.isOptimalPlan.isPaintingPlan.area_isPaintingArea (List.getElem_mem (by omega)))
  have hP1_fail : ¬ IsPaintingArea G (Aσ \ Fx) := by
    intro hok
    exact false_of_move_stroke_forward hmax' (j := 1) le_rfl hx_lt hσ_in_D
      (fun v hv r hr1 hrle ↦ hno_D v hv r hr1 (by omega))
      (fun r hr ↦ by
        have hr0 : r = 0 := by omega
        subst r
        exact hok)
  obtain ⟨hFx_sep_Aσ, hAx_sub_Aσ⟩ := hsep_and_sub le_rfl (by omega : σ < x) (by omega) hP1_fail
  have hAσ_diff_Fy : IsPaintingArea G (Aσ \ Fy) := by
    by_contra hnot
    obtain ⟨hFy_sep_Aσ, _⟩ := hsep_and_sub le_rfl (by omega : σ < y) (by omega) hnot
    have hdisj_sub : Disjoint ({q : Aσ | q.1 ∈ Fx} : Set Aσ) {q : Aσ | q.1 ∈ Fy} :=
      Set.disjoint_left.mpr fun q hqx hqy ↦ Set.disjoint_left.mp hd_xy hqx hqy
    have hcov := obs_cograph_separator_cover hAσ_conn hAσ_cog hFx_sep_Aσ hFy_sep_Aσ hdisj_sub
    obtain ⟨u, hu⟩ := hFσ_ne
    have hmem : (⟨u, hFσ_sub hu⟩ : Aσ) ∈ ({q : Aσ | q.1 ∈ Fx} ∪ {q : Aσ | q.1 ∈ Fy}) := by
      rw [hcov]; exact Set.mem_univ _
    rcases hmem with hux | huy
    · exact Set.disjoint_left.mp hd_σx hu hux
    · exact Set.disjoint_left.mp hd_σy hu huy
  have hP2_fail : ¬ IsPaintingArea G (Ax \ Fy) := by
    intro hok
    exact false_of_move_stroke_forward hmax' (j := 2) (by omega) hy_lt hσ_in_D
      (fun v hv r hr1 hrle ↦ hno_D v hv r hr1 (by omega))
      (fun r hr ↦ by
        interval_cases r
        · exact hAσ_diff_Fy
        · exact hok)
  obtain ⟨hFy_sep_Ax, hAy_sub_Ax⟩ :=
    hsep_and_sub (by omega : σ ≤ x) (by omega : x < y) (by omega) hP2_fail
  have hAσ_diff_Fz : IsPaintingArea G (Aσ \ Fz) := by
    by_contra hnot
    obtain ⟨hFz_sep_Aσ, _⟩ := hsep_and_sub le_rfl (by omega : σ < z) le_rfl hnot
    have hdisj_sub : Disjoint ({q : Aσ | q.1 ∈ Fx} : Set Aσ) {q : Aσ | q.1 ∈ Fz} :=
      Set.disjoint_left.mpr fun q hqx hqz ↦ Set.disjoint_left.mp hd_xz hqx hqz
    have hcov := obs_cograph_separator_cover hAσ_conn hAσ_cog hFx_sep_Aσ hFz_sep_Aσ hdisj_sub
    obtain ⟨u, hu⟩ := hFσ_ne
    have hmem : (⟨u, hFσ_sub hu⟩ : Aσ) ∈ ({q : Aσ | q.1 ∈ Fx} ∪ {q : Aσ | q.1 ∈ Fz}) := by
      rw [hcov]; exact Set.mem_univ _
    rcases hmem with hux | huz
    · exact Set.disjoint_left.mp hd_σx hu hux
    · exact Set.disjoint_left.mp hd_σz hu huz
  have hAx_diff_Fz : IsPaintingArea G (Ax \ Fz) := by
    by_contra hnot
    obtain ⟨hFz_sep_Ax, _⟩ := hsep_and_sub (by omega : σ ≤ x) (by omega : x < z) le_rfl hnot
    have hdisj_sub : Disjoint ({q : Ax | q.1 ∈ Fy} : Set Ax) {q : Ax | q.1 ∈ Fz} :=
      Set.disjoint_left.mpr fun q hqy hqz ↦ Set.disjoint_left.mp hd_yz hqy hqz
    have hcov := obs_cograph_separator_cover hAx_conn hAx_cog hFy_sep_Ax hFz_sep_Ax hdisj_sub
    obtain ⟨u, hu⟩ := hFx_ne
    have hmem : (⟨u, hFx_sub hu⟩ : Ax) ∈ ({q : Ax | q.1 ∈ Fy} ∪ {q : Ax | q.1 ∈ Fz}) := by
      rw [hcov]; exact Set.mem_univ _
    rcases hmem with huy | huz
    · exact Set.disjoint_left.mp hd_xy hu huy
    · exact Set.disjoint_left.mp hd_xz hu huz
  have hP3_fail : ¬ IsPaintingArea G (Ay \ Fz) := by
    intro hok
    exact false_of_move_stroke_forward hmax' (j := 3) (by omega) hz_lt hσ_in_D hno_D
      (fun r hr ↦ by
        interval_cases r
        · exact hAσ_diff_Fz
        · exact hAx_diff_Fz
        · exact hok)
  obtain ⟨hFz_sep_Ay, hAz_sub_Ay⟩ :=
    hsep_and_sub (by omega : σ ≤ y) (by omega : y < z) le_rfl hP3_fail
  let Sx : Set Aσ := {q : Aσ | q.1 ∈ Fx}
  let Sy : Set Ax := {q : Ax | q.1 ∈ Fy}
  let Sz : Set Ay := {q : Ay | q.1 ∈ Fz}
  obtain ⟨u, huFσ⟩ := hFσ_ne
  have huAσ : u ∈ Aσ := hFσ_sub huFσ
  have hu_nSx : (⟨u, huAσ⟩ : Aσ) ∉ Sx := Set.disjoint_left.mp hd_σx huFσ
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := isSeparator_iff.mp hFx_sep_Aσ
  have hex_u' : ∃ (u' : Aσ) (hu' : u' ∉ Sx),
      ¬ ((G.induce Aσ).induce Sxᶜ).Reachable ⟨⟨u, huAσ⟩, hu_nSx⟩ ⟨u', hu'⟩ := by
    by_cases h : ((G.induce Aσ).induce Sxᶜ).Reachable ⟨⟨u, huAσ⟩, hu_nSx⟩ ⟨a₁, ha₁⟩
    · exact ⟨b₁, hb₁, fun h' ↦ hab₁ (h.symm.trans h')⟩
    · exact ⟨a₁, ha₁, h⟩
  obtain ⟨u', hu'_nSx, huu'_nr⟩ := hex_u'
  obtain ⟨v_sub, hvFx, huv, hvu'⟩ :=
    obs_cograph_separator_pthree hAσ_conn hAσ_cog hu_nSx hu'_nSx huu'_nr
  set v : V := v_sub.1
  have hvAx : v ∈ Ax := hFx_sub hvFx
  have hv_nSy : (⟨v, hvAx⟩ : Ax) ∉ Sy := Set.disjoint_left.mp hd_xy hvFx
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂⟩ := isSeparator_iff.mp hFy_sep_Ax
  have hex_c : ∃ (c_sub : Ax) (hc : c_sub ∉ Sy),
      ¬ ((G.induce Ax).induce Syᶜ).Reachable ⟨⟨v, hvAx⟩, hv_nSy⟩ ⟨c_sub, hc⟩ := by
    by_cases h : ((G.induce Ax).induce Syᶜ).Reachable ⟨⟨v, hvAx⟩, hv_nSy⟩ ⟨a₂, ha₂⟩
    · exact ⟨b₂, hb₂, fun h' ↦ hab₂ (h.symm.trans h')⟩
    · exact ⟨a₂, ha₂, h⟩
  obtain ⟨c_sub, hc_nSy, hvc_nr⟩ := hex_c
  have hSx_dom : (G.induce Aσ).IsDominatingSet Sx :=
    obs_cograph_separator_dominate hAσ_conn hAσ_cog hFx_sep_Aσ
  have hex_v' : ∃ (v' : V) (hv'Fx : v' ∈ Fx),
      ¬ ((G.induce Ax).induce Syᶜ).Reachable ⟨⟨v, hvAx⟩, hv_nSy⟩
        ⟨⟨v', hFx_sub hv'Fx⟩, Set.disjoint_left.mp hd_xy hv'Fx⟩ := by
    rcases (SimpleGraph.isDominatingSet_iff.mp hSx_dom) ⟨c_sub.1, hAx_sub_Aσ c_sub.2⟩ with
      hcFx | ⟨v'_sub, hv'Fx, hcv'⟩
    · exact ⟨c_sub.1, hcFx, hvc_nr⟩
    · refine ⟨v'_sub.1, hv'Fx, fun hreach ↦ hvc_nr ?_⟩
      exact hreach.trans (Adj.reachable
        (show ((G.induce Ax).induce Syᶜ).Adj
          ⟨⟨v'_sub.1, hFx_sub hv'Fx⟩, Set.disjoint_left.mp hd_xy hv'Fx⟩
          ⟨c_sub, hc_nSy⟩ from hcv'.symm))
  obtain ⟨v', hv'Fx, hvv'_nr⟩ := hex_v'
  have hv'Ax : v' ∈ Ax := hFx_sub hv'Fx
  have hv'_nSy : (⟨v', hv'Ax⟩ : Ax) ∉ Sy := Set.disjoint_left.mp hd_xy hv'Fx
  obtain ⟨w_sub, hwFy, hvw, hwv'⟩ :=
    obs_cograph_separator_pthree hAx_conn hAx_cog hv_nSy hv'_nSy hvv'_nr
  set w : V := w_sub.1
  have hwAy : w ∈ Ay := hFy_sub hwFy
  have hw_nSz : (⟨w, hwAy⟩ : Ay) ∉ Sz := Set.disjoint_left.mp hd_yz hwFy
  have hSz_dom : (G.induce Ay).IsDominatingSet Sz :=
    obs_cograph_separator_dominate hAy_conn hAy_cog hFz_sep_Ay
  have hex_m : ∃ m ∈ Fz, G.Adj w m := by
    rcases (SimpleGraph.isDominatingSet_iff.mp hSz_dom) ⟨w, hwAy⟩ with hwFz | ⟨m_sub, hmFz, hwm⟩
    · exact (hw_nSz hwFz).elim
    · exact ⟨m_sub.1, hmFz, hwm⟩
  obtain ⟨m, hmFz, hwm⟩ := hex_m
  have hwAσ : w ∈ Aσ := hAx_sub_Aσ (hAy_sub_Ax hwAy)
  have hmAx : m ∈ Ax := hAy_sub_Ax (hAz_sub_Ay (hFz_sub hmFz))
  have hmAσ : m ∈ Aσ := hAx_sub_Aσ hmAx
  have hw_nSx : (⟨w, hwAσ⟩ : Aσ) ∉ Sx := Set.disjoint_right.mp hd_xy hwFy
  have hm_nSx : (⟨m, hmAσ⟩ : Aσ) ∉ Sx := Set.disjoint_right.mp hd_xz hmFz
  have hwm_reach : ((G.induce Aσ).induce Sxᶜ).Reachable
      ⟨⟨w, hwAσ⟩, hw_nSx⟩ ⟨⟨m, hmAσ⟩, hm_nSx⟩ :=
    Adj.reachable (show ((G.induce Aσ).induce Sxᶜ).Adj _ _ from hwm)
  have hex_u₀ : ∃ (u₀ : Aσ) (hu₀_nSx : u₀ ∉ Sx),
      G.Adj u₀.1 v ∧
      ¬ ((G.induce Aσ).induce Sxᶜ).Reachable ⟨u₀, hu₀_nSx⟩ ⟨⟨w, hwAσ⟩, hw_nSx⟩ := by
    by_cases h : ((G.induce Aσ).induce Sxᶜ).Reachable ⟨⟨u, huAσ⟩, hu_nSx⟩ ⟨⟨w, hwAσ⟩, hw_nSx⟩
    · exact ⟨u', hu'_nSx, hvu'.symm, fun h' ↦ huu'_nr (h.trans h'.symm)⟩
    · exact ⟨⟨u, huAσ⟩, hu_nSx, huv, h⟩
  obtain ⟨u₀, hu₀_nSx, hu₀v, hu₀w_nr⟩ := hex_u₀
  have hu₀m_nr : ¬ ((G.induce Aσ).induce Sxᶜ).Reachable ⟨u₀, hu₀_nSx⟩ ⟨⟨m, hmAσ⟩, hm_nSx⟩ :=
    fun h ↦ hu₀w_nr (h.trans hwm_reach.symm)
  have hnu₀w : ¬ G.Adj u₀.1 w := fun h ↦ hu₀w_nr (Adj.reachable
    (show ((G.induce Aσ).induce Sxᶜ).Adj _ _ from h))
  have hnu₀m : ¬ G.Adj u₀.1 m := fun h ↦ hu₀m_nr (Adj.reachable
    (show ((G.induce Aσ).induce Sxᶜ).Adj _ _ from h))
  have hnvv' : ¬ G.Adj v v' := fun h ↦ hvv'_nr (Adj.reachable
    (show ((G.induce Ax).induce Syᶜ).Adj _ _ from h))
  have hP4 := SimpleGraph.isCograph_iff_forall_four.mp hAσ_cog
  have hv'Aσ : v' ∈ Aσ := hAx_sub_Aσ hv'Ax
  have hu₀v' : G.Adj u₀.1 v' := by
    by_contra hnot
    exact hP4 u₀ v_sub ⟨w, hwAσ⟩ ⟨v', hv'Aσ⟩ ⟨hu₀v, hvw, hwv', hnu₀w, hnot, hnvv'⟩
  have hvm : G.Adj v m := by
    by_contra hnot
    exact hP4 u₀ v_sub ⟨w, hwAσ⟩ ⟨m, hmAσ⟩ ⟨hu₀v, hvw, hwm, hnu₀w, hnu₀m, hnot⟩
  have hnv'm : ¬ G.Adj v' m := by
    intro h
    have hm_nSy : (⟨m, hmAx⟩ : Ax) ∉ Sy := Set.disjoint_right.mp hd_yz hmFz
    exact hvv'_nr ((Adj.reachable (show ((G.induce Ax).induce Syᶜ).Adj
      ⟨⟨v, hvAx⟩, hv_nSy⟩ ⟨⟨m, hmAx⟩, hm_nSy⟩ from hvm)).trans
      (Adj.reachable (show ((G.induce Ax).induce Syᶜ).Adj
        ⟨⟨m, hmAx⟩, hm_nSy⟩ ⟨⟨v', hv'Ax⟩, hv'_nSy⟩ from h.symm)))
  exact hP4 u₀ ⟨v', hv'Aσ⟩ ⟨w, hwAσ⟩ ⟨m, hmAσ⟩ ⟨hu₀v', hwv'.symm, hwm, hnu₀w, hnu₀m, hnv'm⟩

/-- **Lemma 9 (`lem:canonical_optplan`)**: for every finite co-gem-free graph `G` containing an
induced `P₄`, every template `t : V → C`, and every linear order on `C`, there exists an optimal
painting plan `P` that is `(D, k, <)`-canonical for some dominating induced `P₄` `D` and some
`k ≤ 12` (hence also `(12, <)`-canonical). -/
theorem lem_canonical_optplan [Finite V] [LinearOrder C]
    {G : SimpleGraph V} (hG : IsCoGemFree G) (hP4 : ∃ D : Set V, IsInducedP4 G D) (t : V → C) :
    ∃ (P : List (Stroke V C)) (D : Set V) (k : ℕ),
      IsOptimalPlan G t P ∧ IsInducedP4 G D ∧ G.IsDominatingSet D ∧
        k ≤ 12 ∧ IsCanonicalPlan G t D k (· < ·) P := by
  classical
  obtain ⟨P, D, hmax⟩ := exists_isMaxFinishingPair hP4 t
  set L := sortedFinalizingIndices P D
  set α := L.getD 0 0
  set β := L.getD 1 0
  set γ := L.getD 2 0
  set δ := L.getD 3 0
  have hDcard : D.card = 4 := by
    have := hmax.isInducedP4.ncard_eq_four; rwa [Set.ncard_coe_finset] at this
  have hLlen : L.length = 4 := (length_sortedFinalizingIndices P D).trans hDcard
  have hLpw : L.Pairwise (· ≤ ·) := pairwise_sortedFinalizingIndices P D
  have hDdom : G.IsDominatingSet (D : Set V) := obs_cogemFree_dominatingPfour hG hmax.isInducedP4
  have hDarea : IsPaintingArea G (D : Set V) := hmax.isInducedP4.isPaintingArea
  have hs_pos : 1 ≤ P.length := List.length_pos_iff.mpr hmax.isOptimalPlan.isPaintingPlan.ne_nil
  have hL0 : L[0]'(by omega) = α := (getD_zero_eq_getElem (by omega : 0 < L.length)).symm
  have hL1 : L[1]'(by omega) = β := (getD_zero_eq_getElem (by omega : 1 < L.length)).symm
  have hL2 : L[2]'(by omega) = γ := (getD_zero_eq_getElem (by omega : 2 < L.length)).symm
  have hL3 : L[3]'(by omega) = δ := (getD_zero_eq_getElem (by omega : 3 < L.length)).symm
  have hαβ : α ≤ β := by
    rw [← hL0, ← hL1]; exact List.pairwise_iff_getElem.mp hLpw 0 1 (by omega) (by omega) (by omega)
  have hβγ : β ≤ γ := by
    rw [← hL1, ← hL2]; exact List.pairwise_iff_getElem.mp hLpw 1 2 (by omega) (by omega) (by omega)
  have hγδ : γ ≤ δ := by
    rw [← hL2, ← hL3]; exact List.pairwise_iff_getElem.mp hLpw 2 3 (by omega) (by omega) (by omega)
  have hδ_lt : δ < P.length := by
    rw [← hL3]
    obtain ⟨v, -, hv⟩ :=
      mem_sortedFinalizingIndices_iff.mp (List.getElem_mem (l := L) (n := 3) (by omega))
    rw [← hv]
    exact (mem_finalizedSet_iff.mp
      (mem_finalizedSet_finalizingIndex hmax.isOptimalPlan.isPaintingPlan v).1).1
  have hs_sub_α : P.length - α ≤ 12 := by
    have h1 : β ≤ α + 1 ∨ P.length - 1 ≤ α + 1 := by
      by_cases hlt : α < P.length - 1
      · have hc := cla_canonical_optplan_one hG hmax hlt
        dsimp only at hc
        change α + 1 = β ∨ α + 1 = γ ∨ α + 1 = δ ∨ α + 1 = P.length - 1 at hc
        rcases hc with h | h | h | h <;> omega
      · omega
    have h2 : γ ≤ β + 3 ∨ P.length - 1 ≤ β + 3 := by
      by_cases hlt : β + 3 < P.length
      · have hc := cla_canonical_optplan_two hG hmax (Or.inl rfl) hlt
        dsimp only at hc
        change β + 1 ∈ ({γ, δ, P.length - 1} : Set ℕ) ∨
          β + 2 ∈ ({γ, δ, P.length - 1} : Set ℕ) ∨
          β + 3 ∈ ({γ, δ, P.length - 1} : Set ℕ) at hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with (h | h | h) | (h | h | h) | (h | h | h) <;> omega
      · omega
    have h3 : δ ≤ γ + 3 ∨ P.length - 1 ≤ γ + 3 := by
      by_cases hlt : γ + 3 < P.length
      · have hc := cla_canonical_optplan_two hG hmax (Or.inr (Or.inl rfl)) hlt
        dsimp only at hc
        change γ + 1 ∈ ({γ, δ, P.length - 1} : Set ℕ) ∨
          γ + 2 ∈ ({γ, δ, P.length - 1} : Set ℕ) ∨
          γ + 3 ∈ ({γ, δ, P.length - 1} : Set ℕ) at hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with (h | h | h) | (h | h | h) | (h | h | h) <;> omega
      · omega
    have h4 : P.length - 1 ≤ δ + 3 := by
      by_cases hlt : δ + 3 < P.length
      · have hc := cla_canonical_optplan_two hG hmax (Or.inr (Or.inr rfl)) hlt
        dsimp only at hc
        change δ + 1 ∈ ({γ, δ, P.length - 1} : Set ℕ) ∨
          δ + 2 ∈ ({γ, δ, P.length - 1} : Set ℕ) ∨
          δ + 3 ∈ ({γ, δ, P.length - 1} : Set ℕ) at hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with (h | h | h) | (h | h | h) | (h | h | h) <;> omega
      · omega
    omega
  have hD_ge_α : ∀ v ∈ D, α ≤ finalizingIndex P v := by
    intro v hvD
    have hmem : finalizingIndex P v ∈ L := mem_sortedFinalizingIndices_iff.mpr ⟨v, hvD, rfl⟩
    obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hmem
    rw [← hkEq, ← hL0]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hLpw 0 k (by omega) hk hpos
  let P₁ : List (Stroke V C) := List.ofFn fun i : Fin P.length ↦
    if i.val ≤ α then ⟨t ⁻¹' {P[i.val].color} ∪ (D : Set V), P[i.val].color⟩ else P[i.val]
  have hP₁len : P₁.length = P.length := List.length_ofFn
  have hP₁areas : ∀ τ ∈ P₁, IsPaintingArea G τ.area := by
    intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    simp only [P₁, List.getElem_ofFn]
    split_ifs
    · exact isPaintingArea_of_superset_dominating hDarea hDdom Set.subset_union_right
    · exact hmax.isOptimalPlan.isPaintingPlan.area_isPaintingArea (List.getElem_mem (hP₁len ▸ hi))
  have hP₁paint : applyPlan P₁ emptyPainting = totalPainting t := by
    funext v
    set j := finalizingIndex P v
    obtain ⟨hfin, _, hcol_j⟩ :=
      mem_finalizedSet_finalizingIndex hmax.isOptimalPlan.isPaintingPlan v
    obtain ⟨hj, hvj, hlast_j⟩ := mem_finalizedSet_iff.mp hfin
    change P[j].color = t v at hcol_j
    rw [totalPainting_apply]
    by_cases hjgt : α < j
    · refine (applyPlan_eq_some_of_last (i := j) (by omega) ?_ ?_).trans ?_
      · simp only [P₁, List.getElem_ofFn, show ¬ j ≤ α by omega, ↓reduceIte]; exact hvj
      · intro m hm hjm
        simp only [P₁, List.getElem_ofFn, show ¬ m ≤ α by omega, ↓reduceIte]
        exact hlast_j m (hP₁len ▸ hm) hjm
      · simp only [P₁, List.getElem_ofFn, show ¬ j ≤ α by omega, ↓reduceIte, hcol_j]
    · have hv_in_j : v ∈ (P₁[j]'(by omega)).area := by
        simp only [P₁, List.getElem_ofFn, show j ≤ α by omega, ↓reduceIte]
        exact Or.inl (by simp [hcol_j])
      let K := (Finset.range (α + 1)).filter fun m ↦
        ∃ hm : m < P₁.length, v ∈ P₁[m].area
      have hKne : K.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by omega, hv_in_j⟩⟩
      let k := K.max' hKne
      have hkK : k ∈ K := Finset.max'_mem K hKne
      obtain ⟨hk_le, hk_lt, hvk⟩ := Finset.mem_filter.mp hkK
      have hjk : j ≤ k := Finset.le_max' K j (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, hv_in_j⟩)
      have hk_le_α : k ≤ α := by rw [Finset.mem_range] at hk_le; omega
      have hcol_k : P₁[k].color = t v := by
        by_cases hkj : k = j
        · rw [list_getElem_congr hk_lt (by omega) hkj]
          simp only [P₁, List.getElem_ofFn, show j ≤ α by omega, ↓reduceIte, hcol_j]
        · have hvD : v ∉ D := fun hvD' ↦ by have := hD_ge_α v hvD'; omega
          simp only [P₁, List.getElem_ofFn, hk_le_α, ↓reduceIte, Set.mem_union,
            Set.mem_preimage, Set.mem_singleton_iff] at hvk ⊢
          rcases hvk with ht | hD'
          · exact ht.symm
          · exact (hvD hD').elim
      refine (applyPlan_eq_some_of_last (i := k) hk_lt hvk ?_).trans (congrArg some hcol_k)
      intro m hm hkm hvm
      by_cases hm_le : m ≤ α
      · have hmK : m ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm, hvm⟩
        have := Finset.le_max' K m hmK
        omega
      · simp only [P₁, List.getElem_ofFn, hm_le, ↓reduceIte] at hvm
        exact hlast_j m (hP₁len ▸ hm) (by omega) hvm
  have hP₁opt : IsOptimalPlan G t P₁ :=
    isOptimalPlan_iff.mpr
      ⟨isPaintingPlan_iff.mpr
          ⟨fun h ↦ by
            have h0 : P₁.length = 0 := by simp [h]
            omega, hP₁areas, hP₁paint⟩,
        fun Q hQ ↦ hP₁len ▸ hmax.isOptimalPlan.length_le hQ⟩
  have hP₁cols_nodup : ∀ i j (hi : i < α) (hj : j ≤ α), i < j →
      (P₁[i]'(by omega)).color ≠ (P₁[j]'(by omega)).color := by
    intro i j hi hj hij hcolEq
    obtain ⟨v, hv_fin⟩ := finalizedSet_nonempty_of_isOptimalPlan hP₁opt (by omega : i < P₁.length)
    obtain ⟨_, hvi, hlast_i⟩ := mem_finalizedSet_iff.mp hv_fin
    have hEq_area : (P₁[i]'(by omega)).area = (P₁[j]'(by omega)).area := by
      simp only [P₁, List.getElem_ofFn, show i ≤ α by omega, hj, ↓reduceIte] at hcolEq ⊢
      rw [hcolEq]
    exact hlast_i j (by omega) hij (hEq_area ▸ hvi)
  let pref := (P₁.take α).mergeSort (fun σ τ ↦ decide (σ.color ≤ τ.color))
  let suff := P₁.drop α
  let P₂ := pref ++ suff
  have hpref_perm : pref.Perm (P₁.take α) := List.mergeSort_perm _ _
  have hpref_len : pref.length = α := by
    rw [hpref_perm.length_eq, List.length_take]; omega
  have hP₂len : P₂.length = P.length := by
    simp only [P₂, List.length_append, hpref_len, suff, List.length_drop, hP₁len]; omega
  have hpref_mem : ∀ σ ∈ pref, ∃ i, ∃ (_ : i < P.length),
      σ = ⟨t ⁻¹' {P[i].color} ∪ (D : Set V), P[i].color⟩ := by
    intro σ hσ
    have hσ' := hpref_perm.mem_iff.mp hσ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ'
    rw [List.length_take] at hi
    rw [List.getElem_take]
    refine ⟨i, by omega, ?_⟩
    simp [P₁, show i ≤ α by omega]
  have hpref_nodup_col : (pref.map Stroke.color).Nodup := by
    rw [List.Perm.nodup_iff (hpref_perm.map Stroke.color)]
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    simp only [List.length_map, List.length_take, hP₁len] at hi hj
    simp only [List.getElem_map, List.getElem_take] at hEq
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hP₁cols_nodup i j (by omega) (by omega) hlt hEq
    · exact hP₁cols_nodup j i (by omega) (by omega) hgt hEq.symm
  have hpref_sorted : pref.Pairwise (fun σ τ ↦ σ.color < τ.color) := by
    have hpw_le : pref.Pairwise (fun σ τ ↦ σ.color ≤ τ.color) := by
      have h := List.pairwise_mergeSort (l := P₁.take α)
        (le := fun σ τ ↦ decide (σ.color ≤ τ.color))
        (fun a b c hab hbc ↦ by simpa using le_trans (by simpa using hab) (by simpa using hbc))
        (fun a b ↦ by simpa using le_total a.color b.color)
      exact h.imp fun {a b} hab ↦ by simpa using hab
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : pref[i].color ≠ pref[j].color := by
      intro hEq
      have hinj : (⟨i, by simpa using hi⟩ : Fin (pref.map Stroke.color).length) =
          ⟨j, by simpa using hj⟩ :=
        List.nodup_iff_injective_getElem.mp hpref_nodup_col (by simpa using hEq)
      simp at hinj
      omega
    exact lt_of_le_of_ne hle hne
  have hP₂areas : ∀ τ ∈ P₂, IsPaintingArea G τ.area := by
    intro τ hτ
    rcases List.mem_append.mp hτ with hτp | hτs
    · exact hP₁areas τ (List.mem_of_mem_take (hpref_perm.mem_iff.mp hτp))
    · exact hP₁areas τ (List.mem_of_mem_drop hτs)
  have hP₂paint_α : applyPlan (pref ++ [P₁[α]'(by omega)]) emptyPainting =
      applyPlan (P₁.take α ++ [P₁[α]'(by omega)]) emptyPainting := by
    funext v
    rw [applyPlan_append, applyPlan_append, applyPlan_cons, applyPlan_nil,
      applyPlan_cons, applyPlan_nil]
    by_cases hvα : v ∈ (P₁[α]'(by omega)).area
    · rw [applyStroke_of_mem hvα, applyStroke_of_mem hvα]
    · rw [applyStroke_of_notMem hvα, applyStroke_of_notMem hvα]
      have hvD : v ∉ D := fun hvD' ↦ by
        apply hvα
        simp only [P₁, List.getElem_ofFn, le_rfl, ↓reduceIte]
        exact Or.inr hvD'
      have hmem_iff : ∀ σ ∈ P₁.take α, v ∈ σ.area ↔ σ.color = t v := by
        intro σ hσ
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
        rw [List.length_take] at hi
        rw [List.getElem_take]
        simp only [P₁, List.getElem_ofFn, show i ≤ α by omega, ↓reduceIte, Set.mem_union,
          Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim Eq.symm (fun hD' ↦ (hvD hD').elim), fun h ↦ Or.inl h.symm⟩
      by_cases hex : ∃ σ ∈ P₁.take α, v ∈ σ.area
      · obtain ⟨σ, hσ_mem, hσ_area⟩ := hex
        have hσ_col : σ.color = t v := (hmem_iff σ hσ_mem).mp hσ_area
        have heval : ∀ (Q : List (Stroke V C)), Q.Perm (P₁.take α) →
            applyPlan Q emptyPainting v = some (t v) := by
          intro Q hQperm
          have hσQ : σ ∈ Q := hQperm.mem_iff.mpr hσ_mem
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσQ
          have huniq : ∀ j (hj : j < Q.length), i < j → v ∉ Q[j].area := by
            intro j hj hij hvj
            have hcolj : Q[j].color = t v :=
              (hmem_iff Q[j] (hQperm.mem_iff.mp (List.getElem_mem hj))).mp hvj
            have hQnodup : (Q.map Stroke.color).Nodup := by
              rw [List.Perm.nodup_iff (hQperm.map Stroke.color)]
              rwa [← List.Perm.nodup_iff (hpref_perm.map Stroke.color)]
            have hinj : (⟨i, by simpa using hi⟩ : Fin (Q.map Stroke.color).length) =
                ⟨j, by simpa using hj⟩ :=
              List.nodup_iff_injective_getElem.mp hQnodup (by simp [hσ_col, hcolj])
            simp at hinj
            omega
          exact (applyPlan_eq_some_of_last hi hσ_area huniq).trans (congrArg some hσ_col)
        rw [heval pref hpref_perm, heval (P₁.take α) (List.Perm.refl _)]
      · push Not at hex
        rw [applyPlan_eq_of_forall_notMem (fun σ hσ ↦ hex σ (hpref_perm.mem_iff.mp hσ)),
          applyPlan_eq_of_forall_notMem hex]
  have hP₂paint : applyPlan P₂ emptyPainting = totalPainting t := by
    have hsuff_split : suff = [P₁[α]'(by omega)] ++ P₁.drop (α + 1) := by
      simp [suff, List.getElem_cons_drop]
    have hP₁_split : P₁ = (P₁.take α ++ [P₁[α]'(by omega)]) ++ P₁.drop (α + 1) := by
      rw [List.append_assoc, ← hsuff_split, List.take_append_drop]
    calc applyPlan P₂ emptyPainting
        = applyPlan (P₁.drop (α + 1)) (applyPlan (pref ++ [P₁[α]'(by omega)]) emptyPainting) := by
          simp only [P₂, hsuff_split, ← List.append_assoc, applyPlan_append]
      _ = applyPlan (P₁.drop (α + 1))
            (applyPlan (P₁.take α ++ [P₁[α]'(by omega)]) emptyPainting) := by
          rw [hP₂paint_α]
      _ = applyPlan P₁ emptyPainting := by
          rw [← applyPlan_append, ← hP₁_split]
      _ = totalPainting t := hP₁paint
  have hP₂opt : IsOptimalPlan G t P₂ :=
    isOptimalPlan_iff.mpr
      ⟨isPaintingPlan_iff.mpr
          ⟨fun h ↦ by
            have h0 : P₂.length = 0 := by simp [h]
            omega, hP₂areas, hP₂paint⟩,
        fun Q hQ ↦ hP₂len ▸ hmax.isOptimalPlan.length_le hQ⟩
  refine ⟨P₂, (D : Set V), P.length - α, hP₂opt, hmax.isInducedP4, hDdom, hs_sub_α, ?_⟩
  have hsub_len : P₂.length - (P.length - α) = α := by rw [hP₂len]; omega
  rw [isCanonicalPlan_iff]
  refine ⟨hP₂opt.isPaintingPlan, hDarea, hDdom, ?_, ?_⟩
  · intro i hi
    have hiα : i < α := hsub_len ▸ hi
    have hget : P₂[i] = pref[i]'(by omega) := List.getElem_append_left (by omega)
    rw [hget]
    obtain ⟨m, _, hmEq⟩ := hpref_mem pref[i] (List.getElem_mem (by omega))
    rw [hmEq]
  · intro i j hi hj hij
    have hiα : i < α := hsub_len ▸ hi
    have hjα : j < α := hsub_len ▸ hj
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact List.pairwise_iff_getElem.mp hpref_sorted i j (by omega) (by omega) hij

/-- Direct `(12, <)`-canonical corollary of Lemma 9 (`main.tex`, lines 498–500): on a finite
co-gem-free graph containing an induced `P₄`, there exists a maximal `(12, <)`-canonical optimal
painting plan. -/
theorem exists_isMaximalTwelveCanonical_optimal [Finite V] [LinearOrder C]
    {G : SimpleGraph V} (hG : IsCoGemFree G) (hP4 : ∃ D : Set V, IsInducedP4 G D) (t : V → C) :
    ∃ P : List (Stroke V C), IsOptimalPlan G t P ∧ IsMaximalTwelveCanonical G t (· < ·) P := by
  obtain ⟨P, D, k, hopt, hD, _, hk, hcan⟩ := lem_canonical_optplan hG hP4 t
  obtain ⟨P', hmax', hlen', _⟩ := obs_maximal (hcan.mono_k hk)
  refine ⟨P', isOptimalPlan_iff.mpr
    ⟨(isCanonicalPlan_iff.mp (isMaximalCanonical_iff.mp hmax').1).1,
      fun Q hQ ↦ hlen' ▸ hopt.length_le hQ⟩,
    isMaximalTwelveCanonical_iff.mpr ⟨D, hD, hmax'⟩⟩

end CanonicalOptPlan

end Papers.arxiv_2602_00690
