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

public import Papers.arxiv_2602_00690.GraphObservations

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find

/-!
# Canonical Painting Plan Foundations and Finishing Indices (`arXiv:2602.00690v1`, Sections 4–5)

This module establishes the foundational existence, upper-bound, maximality, and finishing-index
results needed for the canonical optimal painting plan theorem (`CanonicalOptPlan.lean`):

## Main results

* `exists_isOptimalPlan`: every finite nonempty graph and template admits an optimal painting plan.
* `exists_paintingPlan_length_le_card_add_three` (`sec:canonical_paint_plans`): every co-gem-free
  graph containing an induced `P₄` can be painted in at most `|C_used| + 3` strokes.
* `obs_maximal` (`obs:maximal`): every `(D, k, r)`-canonical painting plan can be augmented to a
  maximal `(D, k, r)`-canonical plan of the same length and with the identical head.
* `IsMaxFinishingPair`, `exists_isMaxFinishingPair`: existence of an optimal plan `P` and induced
  `P₄` `D` maximizing `finishingIndexOfFinset P D`.
* `isCograph_induce_area_of_gt_alpha`: for a maximal finishing pair `(P, D)`, every stroke after
  the earliest finalizing index `α` of `D` induces a cograph.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph

/-! ### Existence of optimal plans, upper bound, and Observation 11 (`obs:maximal`) -/

section BasicCanonical

variable {V C : Type*}

/-- Any finite nonempty graph `G` admits a painting plan (painting each vertex individually),
and hence admits an optimal painting plan. -/
theorem exists_isOptimalPlan [Finite V] [Nonempty V] (G : SimpleGraph V) (t : V → C) :
    ∃ P : List (Stroke V C), IsOptimalPlan G t P := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hex : ∃ n : ℕ, ∃ P : List (Stroke V C), IsPaintingPlan G t P ∧ P.length = n := by
    let vs := (Finset.univ : Finset V).toList
    have hnodup : vs.Nodup := Finset.nodup_toList _
    have hne : vs ≠ [] := by
      intro h
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have : v₀ ∈ vs := Finset.mem_toList.mpr (Finset.mem_univ v₀)
      simp [h] at this
    let P : List (Stroke V C) := vs.map fun v ↦ ⟨{v}, t v⟩
    refine ⟨P.length, P, isPaintingPlan_iff.mpr ⟨by simp [P, hne], ?_, ?_⟩, rfl⟩
    · intro σ hσ
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hσ
      exact isPaintingArea_singleton G v
    · funext v
      have hv : v ∈ vs := Finset.mem_toList.mpr (Finset.mem_univ v)
      obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp hv
      have hiP : i < P.length := by simpa [P] using hi
      rw [totalPainting_apply]
      refine (applyPlan_eq_some_of_last (i := i) hiP ?_ ?_).trans ?_
      · simp [P, hvi]
      · intro j hj hij
        have hjv : j < vs.length := by simpa [P] using hj
        simp only [P, List.getElem_map, Set.mem_singleton_iff]
        intro hEq
        have hinj : (⟨j, hjv⟩ : Fin vs.length) = ⟨i, hi⟩ :=
          List.nodup_iff_injective_getElem.mp hnodup (hEq.symm.trans hvi.symm)
        simp at hinj
        omega
      · simp [P, hvi]
  obtain ⟨P, hP, hPlen⟩ := Nat.find_spec hex
  exact ⟨P, isOptimalPlan_iff.mpr ⟨hP, fun Q hQ ↦ hPlen ▸ Nat.find_min' hex ⟨Q, hQ, rfl⟩⟩⟩

/-- **Section 4 upper bound (`main.tex`, lines 419, 1082)**: on a finite co-gem-free graph `G`
containing an induced `P₄`, template `t` can be painted in at most `|C_used| + 3` strokes. -/
theorem exists_paintingPlan_length_le_card_add_three [Fintype V] [DecidableEq C]
    {G : SimpleGraph V} (hG : IsCoGemFree G) {D : Set V} (hD : IsInducedP4 G D) (t : V → C) :
    ∃ P : List (Stroke V C), IsPaintingPlan G t P ∧ P.length ≤ (Finset.univ.image t).card + 3 := by
  classical
  have hdom : G.IsDominatingSet D := obs_cogemFree_dominatingPfour hG hD
  have hDarea : IsPaintingArea G D := hD.isPaintingArea
  obtain ⟨e⟩ := isInducedP4_iff.mp hD
  let v₀ : V := (e 0).1
  let v₁ : V := (e 1).1
  let v₂ : V := (e 2).1
  let v₃ : V := (e 3).1
  have hv₀D : v₀ ∈ D := (e 0).2
  have hD_eq : ∀ x ∈ D, x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ := by
    intro x hx
    have h := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    rcases hk : e.symm ⟨x, hx⟩ with ⟨k, hklt⟩
    rw [hk] at h
    interval_cases k
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))
  set Cused : Finset C := Finset.univ.image t
  let Cother : List C := (Cused.erase (t v₀)).toList
  have hnodup : Cother.Nodup := Finset.nodup_toList _
  have hv₀_mem : t v₀ ∈ Cused := Finset.mem_image_of_mem t (Finset.mem_univ v₀)
  have hcard_pos : 1 ≤ Cused.card := Finset.card_pos.mpr ⟨t v₀, hv₀_mem⟩
  have hCother_len : Cother.length = Cused.card - 1 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem hv₀_mem]
  let head : List (Stroke V C) := Cother.map fun c ↦ ⟨t ⁻¹' {c} ∪ D, c⟩
  let tail : List (Stroke V C) :=
    [⟨t ⁻¹' {t v₀} ∪ D, t v₀⟩, ⟨{v₁}, t v₁⟩, ⟨{v₂}, t v₂⟩, ⟨{v₃}, t v₃⟩]
  let P := head ++ tail
  refine ⟨P, isPaintingPlan_iff.mpr ⟨by simp [P, tail], ?_, ?_⟩, ?_⟩
  · intro σ hσ
    rcases List.mem_append.mp hσ with hσh | hσt
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hσh
      exact isPaintingArea_of_superset_dominating hDarea hdom Set.subset_union_right
    · simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hσt
      rcases hσt with rfl | rfl | rfl | rfl
      · exact isPaintingArea_of_superset_dominating hDarea hdom Set.subset_union_right
      · exact isPaintingArea_singleton G v₁
      · exact isPaintingArea_singleton G v₂
      · exact isPaintingArea_singleton G v₃
  · funext x
    rw [totalPainting_apply]
    simp only [P, applyPlan_append, tail, applyPlan_cons, applyPlan_nil]
    by_cases hx3 : x = v₃
    · subst hx3; rw [applyStroke_of_mem (Set.mem_singleton _)]
    · rw [applyStroke_of_notMem (Set.mem_singleton_iff.not.mpr hx3)]
      by_cases hx2 : x = v₂
      · subst hx2; rw [applyStroke_of_mem (Set.mem_singleton _)]
      · rw [applyStroke_of_notMem (Set.mem_singleton_iff.not.mpr hx2)]
        by_cases hx1 : x = v₁
        · subst hx1; rw [applyStroke_of_mem (Set.mem_singleton _)]
        · rw [applyStroke_of_notMem (Set.mem_singleton_iff.not.mpr hx1)]
          by_cases hx0 : x = v₀ ∨ t x = t v₀
          · have hmem : x ∈ t ⁻¹' {t v₀} ∪ D := by
              rcases hx0 with rfl | ht
              · exact Or.inr hv₀D
              · exact Or.inl ht
            rw [applyStroke_of_mem hmem]
            rcases hx0 with rfl | ht
            · rfl
            · rw [ht]
          · push Not at hx0
            have hxD : x ∉ D := fun h ↦ by
              rcases hD_eq x h with rfl | rfl | rfl | rfl
              · exact hx0.1 rfl
              · exact hx1 rfl
              · exact hx2 rfl
              · exact hx3 rfl
            have hnot_t0 : x ∉ t ⁻¹' {t v₀} ∪ D := by
              rintro (h | h)
              · exact hx0.2 h
              · exact hxD h
            rw [applyStroke_of_notMem hnot_t0]
            have htx_mem : t x ∈ Cother :=
              Finset.mem_toList.mpr (Finset.mem_erase.mpr
                ⟨hx0.2, Finset.mem_image_of_mem t (Finset.mem_univ x)⟩)
            obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp htx_mem
            have hiH : i < head.length := by simpa [head] using hi
            refine (applyPlan_eq_some_of_last (i := i) hiH ?_ ?_).trans ?_
            · simp [head, hci]
            · intro j hj hij
              have hjC : j < Cother.length := by simpa [head] using hj
              simp only [head, List.getElem_map, Set.mem_union, Set.mem_preimage,
                Set.mem_singleton_iff]
              rintro (htj | hxD')
              · have hinj : (⟨j, hjC⟩ : Fin Cother.length) = ⟨i, hi⟩ :=
                  List.nodup_iff_injective_getElem.mp hnodup (htj.symm.trans hci.symm)
                simp at hinj
                omega
              · exact hxD hxD'
            · simp [head, hci]
  · simp only [P, head, tail, List.length_append, List.length_map, hCother_len, List.length_cons,
      List.length_nil]
    omega

/-- Total sum of cardinalities of all stroke areas in a painting plan (used as termination measure
for Observation 11). -/
private noncomputable def totalAreaCard [Fintype V] (P : List (Stroke V C)) : ℕ := by
  classical exact ∑ i : Fin P.length, (P[i].area.toFinset).card

private theorem totalAreaCard_le [Fintype V] (P : List (Stroke V C)) :
    totalAreaCard P ≤ P.length * Fintype.card V := by
  classical
  unfold totalAreaCard
  calc ∑ i : Fin P.length, (P[i].area.toFinset).card
      ≤ ∑ _i : Fin P.length, Fintype.card V := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_univ _
    _ = P.length * Fintype.card V := by simp

private theorem totalAreaCard_set_insert [Fintype V] {P : List (Stroke V C)} {i : ℕ}
    (hi : i < P.length) {v : V} (hv : v ∉ P[i].area) :
    totalAreaCard (P.set i ⟨insert v P[i].area, P[i].color⟩) = totalAreaCard P + 1 := by
  classical
  let Q := P.set i ⟨insert v P[i].area, P[i].color⟩
  have hQlen : Q.length = P.length := List.length_set
  unfold totalAreaCard
  have hsum_cast : ∑ j : Fin Q.length, (Q[j].area.toFinset).card =
      ∑ j : Fin P.length, ((Q[j.val]'(by omega)).area.toFinset).card :=
    Fintype.sum_equiv (finCongr hQlen) _ _ fun _ ↦ rfl
  rw [hsum_cast]
  let iFin : Fin P.length := ⟨i, hi⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iFin),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ iFin)]
  have hsum_eq :
      ∑ j ∈ Finset.univ.erase iFin, ((Q[j.val]'(by omega)).area.toFinset).card =
      ∑ j ∈ Finset.univ.erase iFin, (P[j.val].area.toFinset).card := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j.val := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
    simp [Q, List.getElem_set_ne hne]
  have hi_card : ((Q[iFin.val]'(by omega)).area.toFinset).card =
      (P[iFin.val].area.toFinset).card + 1 := by
    have hset : (Q[iFin.val]'(by omega)).area = insert v P[i].area := by
      simp [Q, iFin]
    have hfin : (Q[iFin.val]'(by omega)).area.toFinset = insert v P[i].area.toFinset := by
      ext x
      simp [hset]
    rw [hfin, Finset.card_insert_of_notMem (by simpa using hv)]
  change _ + _ = _ + _ + 1
  rw [hsum_eq, hi_card]
  exact Nat.add_right_comm _ 1 _

/-- **Observation 11 (`obs:maximal`)**: for every `(D, k, r)`-canonical painting plan `P` of
length `s` on a finite graph `G`, there exists a maximal `(D, k, r)`-canonical painting plan `P'`
of the same length with the exact same head. -/
theorem obs_maximal [Finite V] {G : SimpleGraph V} {t : V → C} {D : Set V} {k : ℕ}
    {r : C → C → Prop} {P : List (Stroke V C)} (hP : IsCanonicalPlan G t D k r P) :
    ∃ P' : List (Stroke V C),
      IsMaximalCanonical G t D k r P' ∧ P'.length = P.length ∧ planHead k P' = planHead k P := by
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ n : ℕ, ∀ Q : List (Stroke V C), IsCanonicalPlan G t D k r Q →
      Q.length * Fintype.card V - totalAreaCard Q ≤ n →
      ∃ P' : List (Stroke V C),
        IsMaximalCanonical G t D k r P' ∧ P'.length = Q.length ∧ planHead k P' = planHead k Q from
    this (P.length * Fintype.card V - totalAreaCard P) P hP le_rfl
  intro n
  induction n with
  | zero =>
    intro Q hQ hzero
    have hmax : IsMaximalCanonical G t D k r Q := by
      rw [isMaximalCanonical_iff]
      refine ⟨hQ, fun i hi v hv _ ↦ ?_⟩
      have hinc := totalAreaCard_set_insert hi hv
      have hle := totalAreaCard_le (Q.set i ⟨insert v Q[i].area, Q[i].color⟩)
      rw [List.length_set] at hle
      omega
    exact ⟨Q, hmax, rfl, rfl⟩
  | succ n ih =>
    intro Q hQ hbound
    by_cases hmax : IsMaximalCanonical G t D k r Q
    · exact ⟨Q, hmax, rfl, rfl⟩
    · rw [isMaximalCanonical_iff] at hmax
      push Not at hmax
      obtain ⟨i, hi, v, hv, hcan⟩ := hmax hQ
      let Q' := Q.set i ⟨insert v Q[i].area, Q[i].color⟩
      have hQ'len : Q'.length = Q.length := List.length_set
      have hinc : totalAreaCard Q' = totalAreaCard Q + 1 := totalAreaCard_set_insert hi hv
      have hle : totalAreaCard Q' ≤ Q.length * Fintype.card V := by
        simpa [hQ'len] using totalAreaCard_le Q'
      have hige : Q.length - k ≤ i := by
        by_contra hlt
        push Not at hlt
        have h1 : Q[i].area = t ⁻¹' {Q[i].color} ∪ D := (isCanonicalPlan_iff.mp hQ).2.2.2.1 i hlt
        have hiQ' : i < Q'.length - k := by rw [hQ'len]; exact hlt
        have h2 : (Q'[i]'(hQ'len ▸ hi)).area = t ⁻¹' {(Q'[i]'(hQ'len ▸ hi)).color} ∪ D :=
          (isCanonicalPlan_iff.mp hcan).2.2.2.1 i hiQ'
        simp only [Q', List.getElem_set_self] at h2
        rw [← h1] at h2
        exact hv (h2 ▸ Set.mem_insert v Q[i].area)
      have hhead : planHead k Q' = planHead k Q := by
        refine List.ext_getElem (by simp [hQ'len]) fun j hj₁ hj₂ ↦ ?_
        rw [planHead_getElem, planHead_getElem]
        have hji : i ≠ j := by
          simp only [length_planHead, hQ'len] at hj₁
          omega
        exact List.getElem_set_ne hji _
      have hbound' : Q'.length * Fintype.card V - totalAreaCard Q' ≤ n := by
        rw [hQ'len, hinc]; omega
      obtain ⟨P', hP'max, hP'len, hP'head⟩ := ih Q' hcan hbound'
      exact ⟨P', hP'max, hP'len.trans hQ'len, hP'head.trans hhead⟩

end BasicCanonical

/-! ### Sorted finalizing indices and maximal finishing pairs -/

section FinishingIndexHelpers

variable {V C : Type*}

/-- Elementwise monotonicity of `sortedFinalizingIndices` under pointwise `≤` on `D`. -/
private theorem sortedFinalizingIndices_getElem_le
    {P P' : List (Stroke V C)} {D : Finset V}
    (hle : ∀ v ∈ D, finalizingIndex P v ≤ finalizingIndex P' v)
    {j : ℕ} (hj : j < D.card) :
    (sortedFinalizingIndices P D)[j]'(by rw [length_sortedFinalizingIndices]; exact hj) ≤
      (sortedFinalizingIndices P' D)[j]'(by rw [length_sortedFinalizingIndices]; exact hj) := by
  set L := sortedFinalizingIndices P D
  set L' := sortedFinalizingIndices P' D
  have hLlen : L.length = D.card := length_sortedFinalizingIndices P D
  have hL'len : L'.length = D.card := length_sortedFinalizingIndices P' D
  by_contra hlt
  push Not at hlt
  have hLpw : L.Pairwise (· ≤ ·) := pairwise_sortedFinalizingIndices P D
  have hL'pw : L'.Pairwise (· ≤ ·) := pairwise_sortedFinalizingIndices P' D
  set a := L[j]'(hLlen ▸ hj)
  have hcnt_L : D.card - j ≤ L.countP (fun x ↦ decide (a ≤ x)) := by
    have hsub : (L.drop j).filter (fun x ↦ decide (a ≤ x)) = L.drop j := by
      rw [List.filter_eq_self]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.length_drop] at hk
      rw [List.getElem_drop, decide_eq_true_eq]
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
      · simp [a]
      · exact List.pairwise_iff_getElem.mp hLpw j (j + k) (hLlen ▸ hj) (by omega) (by omega)
    calc D.card - j = (L.drop j).length := by simp [hLlen]
      _ = ((L.drop j).filter (fun x ↦ decide (a ≤ x))).length := by rw [hsub]
      _ = (L.drop j).countP (fun x ↦ decide (a ≤ x)) := (List.countP_eq_length_filter ..).symm
      _ ≤ L.countP (fun x ↦ decide (a ≤ x)) := by
        conv_rhs => rw [← List.take_append_drop j L]
        rw [List.countP_append]; omega
  have hcnt_L' : L'.countP (fun x ↦ decide (a ≤ x)) ≤ D.card - (j + 1) := by
    have htake : (L'.take (j + 1)).countP (fun x ↦ decide (a ≤ x)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.length_take] at hk
      rw [List.getElem_take, decide_eq_true_eq]
      have hkj : k ≤ j := by omega
      have hle_b : L'[k]'(by omega) ≤ L'[j]'(hL'len ▸ hj) := by
        rcases eq_or_lt_of_le hkj with rfl | hkl
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hL'pw k j (by omega) (hL'len ▸ hj) hkl
      have hlt' : L'[j]'(hL'len ▸ hj) < a := hlt
      omega
    conv_lhs => rw [← List.take_append_drop (j + 1) L']
    rw [List.countP_append, htake, zero_add]
    exact (List.countP_le_length).trans (by simp [hL'len])
  have hcnt_le : L.countP (fun x ↦ decide (a ≤ x)) ≤ L'.countP (fun x ↦ decide (a ≤ x)) := by
    rw [(perm_sortedFinalizingIndices P D).countP_eq,
      (perm_sortedFinalizingIndices P' D).countP_eq,
      List.countP_map, List.countP_map]
    refine List.countP_mono_left fun v hv hpred ↦ ?_
    simp only [Function.comp_apply, decide_eq_true_eq] at hpred ⊢
    exact hpred.trans (hle v (Finset.mem_toList.mp hv))
  omega

/-- Strict increase of `finishingIndexOfFinset` when every vertex of `D` has non-decreasing
finalizing index and at least one strictly increases. -/
theorem finishingIndexOfFinset_lt_of_pointwise
    {P P' : List (Stroke V C)} {D : Finset V}
    (hlen : P'.length = P.length) (hpos : 0 < P.length) (hDcard : D.card = 4)
    (hle : ∀ v ∈ D, finalizingIndex P v ≤ finalizingIndex P' v)
    (hlt : ∃ v ∈ D, finalizingIndex P v < finalizingIndex P' v) :
    finishingIndexOfFinset P D < finishingIndexOfFinset P' D := by
  rw [finishingIndexOfFinset_eq, finishingIndexOfFinset_eq, hlen]
  set L := sortedFinalizingIndices P D
  set L' := sortedFinalizingIndices P' D
  have hLlen : L.length = 4 := (length_sortedFinalizingIndices P D).trans hDcard
  have hL'len : L'.length = 4 := (length_sortedFinalizingIndices P' D).trans hDcard
  have hgetD_le : ∀ k (hk : k < 4), L.getD k 0 ≤ L'.getD k 0 := by
    intro k hk
    have hkL : k < L.length := by omega
    have hkL' : k < L'.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hkL, List.getElem?_eq_getElem hkL']
    exact sortedFinalizingIndices_getElem_le hle (by omega)
  have h0 := hgetD_le 0 (by omega)
  have h1 := hgetD_le 1 (by omega)
  have h2 := hgetD_le 2 (by omega)
  have h3 := hgetD_le 3 (by omega)
  have hsum_eq : ∀ (Q : List (Stroke V C)),
      (D.toList.map (finalizingIndex Q)).sum = ∑ v ∈ D, finalizingIndex Q v := by
    intro Q
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
  have hsum_lt : L.sum < L'.sum := by
    rw [(perm_sortedFinalizingIndices P D).sum_eq,
      (perm_sortedFinalizingIndices P' D).sum_eq,
      hsum_eq P, hsum_eq P']
    exact Finset.sum_lt_sum hle hlt
  have hLsum : L.sum = L.getD 0 0 + L.getD 1 0 + L.getD 2 0 + L.getD 3 0 := by
    match L, hLlen with
    | [a, b, c, d], _ => simp [List.sum_cons]; omega
  have hL'sum : L'.sum = L'.getD 0 0 + L'.getD 1 0 + L'.getD 2 0 + L'.getD 3 0 := by
    match L', hL'len with
    | [a, b, c, d], _ => simp [List.sum_cons]; omega
  have hstrict : L.getD 0 0 < L'.getD 0 0 ∨ L.getD 1 0 < L'.getD 1 0 ∨
      L.getD 2 0 < L'.getD 2 0 ∨ L.getD 3 0 < L'.getD 3 0 := by
    omega
  exact finishingIndexQuad_lt_of_le h0 h1 h2 h3 hstrict hpos

/-- An optimal plan `P` and induced `P₄` finset `D` maximizing `finishingIndexOfFinset` over all
optimal plans and all induced `P₄`s in `G` (`main.tex`, line 763). -/
def IsMaxFinishingPair (G : SimpleGraph V) (t : V → C)
    (P : List (Stroke V C)) (D : Finset V) : Prop :=
  IsOptimalPlan G t P ∧ IsInducedP4 G (D : Set V) ∧
    ∀ (Q : List (Stroke V C)) (D' : Finset V),
      IsOptimalPlan G t Q → IsInducedP4 G (D' : Set V) →
        finishingIndexOfFinset Q D' ≤ finishingIndexOfFinset P D

/-- Characterization of `IsMaxFinishingPair`. -/
theorem isMaxFinishingPair_iff {G : SimpleGraph V} {t : V → C}
    {P : List (Stroke V C)} {D : Finset V} :
    IsMaxFinishingPair G t P D ↔
      IsOptimalPlan G t P ∧ IsInducedP4 G (D : Set V) ∧
        ∀ (Q : List (Stroke V C)) (D' : Finset V),
          IsOptimalPlan G t Q → IsInducedP4 G (D' : Set V) →
            finishingIndexOfFinset Q D' ≤ finishingIndexOfFinset P D :=
  Iff.rfl

/-- Projection to optimality from `IsMaxFinishingPair`. -/
theorem IsMaxFinishingPair.isOptimalPlan {G : SimpleGraph V}
    {t : V → C} {P : List (Stroke V C)} {D : Finset V} (h : IsMaxFinishingPair G t P D) :
    IsOptimalPlan G t P :=
  h.1

/-- Projection to `IsInducedP4` from `IsMaxFinishingPair`. -/
theorem IsMaxFinishingPair.isInducedP4 {G : SimpleGraph V}
    {t : V → C} {P : List (Stroke V C)} {D : Finset V} (h : IsMaxFinishingPair G t P D) :
    IsInducedP4 G (D : Set V) :=
  h.2.1

/-- Projection to maximality of `finishingIndexOfFinset`. -/
theorem IsMaxFinishingPair.finishingIndex_le {G : SimpleGraph V}
    {t : V → C} {P : List (Stroke V C)} {D : Finset V} (h : IsMaxFinishingPair G t P D)
    {Q : List (Stroke V C)} {D' : Finset V}
    (hQ : IsOptimalPlan G t Q) (hD' : IsInducedP4 G (D' : Set V)) :
    finishingIndexOfFinset Q D' ≤ finishingIndexOfFinset P D :=
  h.2.2 Q D' hQ hD'

/-- Upper bound `finishingIndexOfFinset P D < P.length ^ 4` for any valid plan `P` and 4-vertex
finset `D`. -/
private theorem finishingIndexOfFinset_lt_pow_four {G : SimpleGraph V}
    {t : V → C} {P : List (Stroke V C)} {D : Finset V}
    (hP : IsPaintingPlan G t P) (hDcard : D.card = 4) :
    finishingIndexOfFinset P D < P.length ^ 4 := by
  set L := sortedFinalizingIndices P D
  have hLlen : L.length = 4 := (length_sortedFinalizingIndices P D).trans hDcard
  have hlt : ∀ j < 4, L.getD j 0 < P.length := by
    intro j hj
    have hjL : j < L.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL]
    obtain ⟨v, -, hv⟩ := mem_sortedFinalizingIndices_iff.mp (List.getElem_mem hjL)
    rw [← hv]
    exact (mem_finalizedSet_iff.mp (mem_finalizedSet_finalizingIndex hP v).1).1
  have h0 := hlt 0 (by omega)
  have h1 := hlt 1 (by omega)
  have h2 := hlt 2 (by omega)
  have h3 := hlt 3 (by omega)
  rw [finishingIndexOfFinset_eq]
  exact finishingIndexQuad_lt_pow_four h0 h1 h2 h3

/-- Existence of a maximal finishing pair `(P, D)` on any finite graph containing an induced
`P₄`. -/
theorem exists_isMaxFinishingPair [Finite V] {G : SimpleGraph V}
    (hP4 : ∃ D : Set V, IsInducedP4 G D) (t : V → C) :
    ∃ (P : List (Stroke V C)) (D : Finset V), IsMaxFinishingPair G t P D := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨D₀_set, hD₀_set⟩ := hP4
  have hneV : Nonempty V := by
    obtain ⟨v, _⟩ := hD₀_set.isPaintingArea.nonempty
    exact ⟨v⟩
  obtain ⟨P₀, hP₀⟩ := exists_isOptimalPlan G t
  let s := P₀.length
  let D₀ : Finset V := D₀_set.toFinset
  have hD₀ : IsInducedP4 G (D₀ : Set V) := by simpa [D₀] using hD₀_set
  have hD₀card : D₀.card = 4 := by
    have := hD₀.ncard_eq_four
    rwa [Set.ncard_coe_finset] at this
  let S : Finset ℕ := (Finset.range (s ^ 4 + 1)).filter fun n ↦
    ∃ (Q : List (Stroke V C)) (D' : Finset V),
      IsOptimalPlan G t Q ∧ IsInducedP4 G (D' : Set V) ∧ finishingIndexOfFinset Q D' = n
  have hSne : S.Nonempty := by
    refine ⟨finishingIndexOfFinset P₀ D₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      P₀, D₀, hP₀, hD₀, rfl⟩⟩
    exact Nat.lt_succ_of_lt (finishingIndexOfFinset_lt_pow_four hP₀.isPaintingPlan hD₀card)
  let M := S.max' hSne
  have hM : M ∈ S := Finset.max'_mem S hSne
  obtain ⟨_, P, D, hP, hD, hPM⟩ := Finset.mem_filter.mp hM
  refine ⟨P, D, isMaxFinishingPair_iff.mpr ⟨hP, hD, fun Q D' hQ hD' ↦ ?_⟩⟩
  have hQlen : Q.length = s :=
    le_antisymm (hQ.length_le hP₀.isPaintingPlan) (hP₀.length_le hQ.isPaintingPlan)
  have hD'card : D'.card = 4 := by
    have := hD'.ncard_eq_four
    rwa [Set.ncard_coe_finset] at this
  have hmem : finishingIndexOfFinset Q D' ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Q, D', hQ, hD', rfl⟩
    rw [← hQlen]
    exact Nat.lt_succ_of_lt (finishingIndexOfFinset_lt_pow_four hQ.isPaintingPlan hD'card)
  rw [hPM]
  exact Finset.le_max' S _ hmem

/-- For any maximal finishing pair `(P, D)`, every stroke `i` strictly after the earliest
finalizing index `α = (sortedFinalizingIndices P D).getD 0 0` induces a cograph
(`main.tex`, line 908, for `i > α`). -/
theorem isCograph_induce_area_of_gt_alpha
    {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)} {D : Finset V}
    (hmax : IsMaxFinishingPair G t P D) {i : ℕ} (hi : i < P.length)
    (hgt : (sortedFinalizingIndices P D).getD 0 0 < i) :
    (G.induce P[i].area).IsCograph := by
  classical
  by_contra hnot
  obtain ⟨D'sub, hD'sub⟩ := not_isCograph_iff_exists_isInducedP4.mp hnot
  obtain ⟨e₀⟩ := isInducedP4_iff.mp hD'sub
  let D' : Finset V := (Finset.univ : Finset (Fin 4)).image (fun k ↦ (e₀ k).1.1)
  have hD'_mem : ∀ x : V, x ∈ D' ↔ ∃ a : P[i].area, a ∈ D'sub ∧ a.1 = x := by
    intro x
    simp only [D', Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(e₀ k).1, (e₀ k).2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨e₀.symm ⟨a, ha⟩, ?_⟩
      exact congrArg (fun z : D'sub ↦ z.1.1) (e₀.apply_symm_apply ⟨a, ha⟩)
  let e_sub : (G.induce P[i].area).induce D'sub ≃g G.induce (D' : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr ((hD'_mem x.1.1).mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦
        let hy := (hD'_mem y.1).mp (Finset.mem_coe.mp y.2)
        ⟨⟨y.1, hy.choose_spec.2 ▸ hy.choose.2⟩, by
          have heq : hy.choose = ⟨y.1, hy.choose_spec.2 ▸ hy.choose.2⟩ :=
            Subtype.ext hy.choose_spec.2
          rw [← heq]
          exact hy.choose_spec.1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hD'p4 : IsInducedP4 G (D' : Set V) := isInducedP4_iff.mpr ⟨e₀.trans e_sub⟩
  have hDcard : D.card = 4 := by
    have := hmax.isInducedP4.ncard_eq_four; rwa [Set.ncard_coe_finset] at this
  have hD'card : D'.card = 4 := by
    have := hD'p4.ncard_eq_four; rwa [Set.ncard_coe_finset] at this
  have hLlen : (sortedFinalizingIndices P D).length = 4 :=
    (length_sortedFinalizingIndices P D).trans hDcard
  have hL'len : (sortedFinalizingIndices P D').length = 4 :=
    (length_sortedFinalizingIndices P D').trans hD'card
  have hD'_sub : (D' : Set V) ⊆ P[i].area := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := (hD'_mem x).mp (Finset.mem_coe.mp hx)
    exact a.2
  have hD'_ge : ∀ v ∈ D', i ≤ finalizingIndex P v := by
    intro v hv
    have hv_mem : v ∈ P[i].area := hD'_sub hv
    obtain ⟨_, _, hlast⟩ := mem_finalizedSet_iff.mp
      (mem_finalizedSet_finalizingIndex hmax.isOptimalPlan.isPaintingPlan v).1
    by_contra hlt
    exact hlast i hi (by omega) hv_mem
  have hfst_ge : i ≤ (sortedFinalizingIndices P D').getD 0 0 := by
    have h0L' : 0 < (sortedFinalizingIndices P D').length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0L']
    obtain ⟨v, hvD', hvEq⟩ :=
      mem_sortedFinalizingIndices_iff.mp (List.getElem_mem h0L')
    rw [← hvEq]
    exact hD'_ge v hvD'
  have hlt_s : ∀ j < 4, (sortedFinalizingIndices P D).getD j 0 < P.length := by
    intro j hj
    have hjL : j < (sortedFinalizingIndices P D).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL]
    obtain ⟨v, -, hvEq⟩ :=
      mem_sortedFinalizingIndices_iff.mp (List.getElem_mem hjL)
    rw [← hvEq]
    exact (mem_finalizedSet_iff.mp
      (mem_finalizedSet_finalizingIndex hmax.isOptimalPlan.isPaintingPlan v).1).1
  have hstrict : finishingIndexOfFinset P D < finishingIndexOfFinset P D' := by
    rw [finishingIndexOfFinset_eq, finishingIndexOfFinset_eq]
    exact finishingIndexQuad_lt_of_fst_lt (hlt_s 1 (by omega)) (hlt_s 2 (by omega))
      (hlt_s 3 (by omega)) (hgt.trans_le hfst_ge)
  have hle := hmax.finishingIndex_le hmax.isOptimalPlan hD'p4
  omega

end FinishingIndexHelpers

end Papers.arxiv_2602_00690
