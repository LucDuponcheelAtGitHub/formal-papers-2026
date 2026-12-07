module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.TreeMessage
import Mathlib.Data.Finset.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rerooting and Decomposed Bounds for Marked Tree Messages

Rerooting bound (`lem:rerooting`) and decomposed message bounds (`prop:decomposed-message-property`)
for the marked tree message passing recursion (`arXiv:2610.25391v2`,
`section/coupling-independence.tex`).

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.treeMessage_reroot_le`: rerooting bound (`lem:rerooting`).
* `Papers.arxiv_2610_25391.treeMessage_le_add_mul`,
  `Papers.arxiv_2610_25391.treeMessage_le_div`,
  `Papers.arxiv_2610_25391.treeMessage_alpha_ratio_le`: decomposed message bounds
  (`prop:decomposed-message-property`).

## Source correspondence

`section/coupling-independence.tex` (`arXiv:2610.25391v2`),
`lem:rerooting` and `prop:decomposed-message-property`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open Finset SimpleGraph

/-! ### Rerooting lemma (`lem:rerooting`) -/

section Rerooting

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

private lemma treeMessageSub_child_le (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hcost : ∀ v, 0 ≤ cost v)
    {ρ v w : V} (hw : w ∈ treeChildren hT ρ v) :
    treeMessageSub hT isGood cost α ρ w ≤ α⁻¹ * treeMessageSub hT isGood cost α ρ v := by
  have hge : α * treeMessageSub hT isGood cost α ρ w ≤
      treeMessageSub hT isGood cost α ρ v := by
    rw [treeMessageSub_eq hT isGood cost α ρ v]
    have hc : 0 ≤ cost v := hcost v
    split_ifs
    · have hle := le_fold_max_of_mem (f := treeMessageSub hT isGood cost α ρ) hw
      nlinarith
    · have hle := Finset.single_le_sum
        (fun u _ ↦ treeMessageSub_nonneg hT isGood cost hα₀.le hcost ρ u) hw
      have hnn := treeMessageSub_nonneg hT isGood cost hα₀.le hcost ρ w
      nlinarith
  calc treeMessageSub hT isGood cost α ρ w
    _ = α⁻¹ * (α * treeMessageSub hT isGood cost α ρ w) := by field_simp
    _ ≤ α⁻¹ * treeMessageSub hT isGood cost α ρ v :=
      mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hα₀.le)

private def induceIsoOfEq (T : SimpleGraph V) {S₁ S₂ : Set V} (h : S₁ = S₂) :
    T.induce S₁ ≃g T.induce S₂ where
  toEquiv := { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩, invFun := fun y ↦ ⟨y.1, h.symm ▸ y.2⟩,
               left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private def induceInduceIso {S : Set V} (U : Set S) (W : Set V)
    (hUW : ∀ x : S, x ∈ U ↔ x.1 ∈ W) (hWS : W ⊆ S) :
    (T.induce S).induce U ≃g T.induce W where
  toEquiv := { toFun := fun x ↦ ⟨x.1.1, (hUW x.1).mp x.2⟩,
               invFun := fun y ↦ ⟨⟨y.1, hWS y.2⟩, (hUW ⟨y.1, hWS y.2⟩).mpr y.2⟩,
               left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

omit [Fintype V] in
private lemma treeMessage_glue_le (hT : T.IsTree) [DecidableEq V]
    (isGood : V → Bool) (cost : V → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hcost : ∀ v, 0 ≤ cost v) {A C : Finset V} {a b : V}
    (haA : a ∈ A) (hbC : b ∈ C) (hadj : T.Adj a b) (hdisj : Disjoint A C)
    (hA : (T.induce (A : Set V)).IsTree) (hC : (T.induce (C : Set V)).IsTree)
    (hAC : (T.induce ((A ∪ C : Finset V) : Set V)).IsTree) :
    treeMessage hAC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
        ⟨b, Finset.mem_union_right A hbC⟩ ≤
      treeMessage hA (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α ⟨a, haA⟩ +
      treeMessage hC (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α ⟨b, hbC⟩ := by
  let rB : ((A ∪ C : Finset V) : Set V) := ⟨b, Finset.mem_union_right A hbC⟩
  let rC : (C : Set V) := ⟨b, hbC⟩
  let p_node : ((A ∪ C : Finset V) : Set V) := ⟨a, Finset.mem_union_left C haA⟩
  have hp_child : p_node ∈ treeChildren hAC rB rB := by
    rw [mem_treeChildren hAC, induce_dist_eq hT hAC, dist_self, zero_add, dist_eq_one_iff_adj]
    exact ⟨hadj.symm, hadj.symm⟩
  have hp_desc : ∀ u : ((A ∪ C : Finset V) : Set V),
      u ∈ treeDescendants hAC rB p_node ↔ u.1 ∈ A := by
    intro u
    rw [mem_treeDescendants hAC, induce_dist_eq hT hAC, induce_dist_eq hT hAC,
      induce_dist_eq hT hAC, ← mem_treePath_iff_dist hT]
    constructor
    · intro ha_on; by_contra huA
      have huC : u.1 ∈ C := (Finset.mem_union.mp u.2).resolve_left huA
      exact Finset.disjoint_left.mp hdisj haA
        (mem_of_mem_treePath_of_isTree_induce hT hC hbC huC ha_on)
    · intro huA; by_contra ha_not
      have hb_on : b ∈ (treePath hT a u.1).support :=
        (mem_treePath_iff_notMem_path_of_adj hT hadj (by
          rw [dist_self, zero_add, dist_eq_one_iff_adj]; exact hadj) u.1).mpr ha_not
      exact Finset.disjoint_left.mp hdisj
        (mem_of_mem_treePath_of_isTree_induce hT hA haA huA hb_on) hbC
  have hp_msg : treeMessage (isTree_induce_treeDescendants hAC rB p_node)
        (fun u ↦ isGood u.1.1) (fun u ↦ cost u.1.1) α
        ⟨p_node, self_mem_treeDescendants hAC rB p_node⟩ =
      treeMessage hA (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α ⟨a, haA⟩ := by
    let e := induceInduceIso (T := T) (S := ((A ∪ C : Finset V) : Set V))
      (treeDescendants hAC rB p_node : Set _) (A : Set V)
      (fun x ↦ by simpa using hp_desc x) (fun _ hx ↦ Finset.mem_union_left C hx)
    exact treeMessage_congr_iso (isTree_induce_treeDescendants hAC rB p_node) hA e
      (fun u ↦ isGood u.1.1) (fun u ↦ isGood u.1) (fun _ ↦ rfl)
      (fun u ↦ cost u.1.1) (fun u ↦ cost u.1) (fun _ ↦ rfl) α
      ⟨p_node, self_mem_treeDescendants hAC rB p_node⟩
  let otherB := (treeChildren hAC rB rB).erase p_node
  have hB_eq : treeChildren hAC rB rB = insert p_node otherB := (Finset.insert_erase hp_child).symm
  have hother_memC : ∀ w ∈ otherB, w.1 ∈ C := by
    intro w hw
    simp only [otherB, Finset.mem_erase, mem_treeChildren hAC] at hw
    by_contra hwC
    have hd := (mem_treeDescendants hAC rB p_node w).mp
      ((hp_desc w).mpr ((Finset.mem_union.mp w.2).resolve_right hwC))
    rw [induce_dist_eq hT hAC, induce_dist_eq hT hAC, induce_dist_eq hT hAC] at hd
    have hd' : T.dist b w.1 = T.dist b a + T.dist a w.1 := hd
    have hbw : T.Adj b w.1 := hw.2.1
    have h1 : T.dist b w.1 = 1 := dist_eq_one_iff_adj.mpr hbw
    have h2 : T.dist b a = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    have haw : a = w.1 := by
      by_contra hne
      have hp : 0 < T.dist a w.1 := hT.connected.pos_dist_of_ne hne
      omega
    exact hw.1 (Subtype.ext haw.symm)
  have hchild_desc_C : ∀ w ∈ otherB, ∀ u : ((A ∪ C : Finset V) : Set V),
      u ∈ treeDescendants hAC rB w → u.1 ∈ C := by
    intro w hw u hu; by_contra huC
    exact Finset.disjoint_left.mp
      (disjoint_treeDescendants_of_ne_children hAC (Finset.mem_of_mem_erase hw)
        hp_child (Finset.mem_erase.mp hw).1) hu
      ((hp_desc u).mpr ((Finset.mem_union.mp u.2).resolve_right huC))
  let toC : ∀ w ∈ otherB, {x // x ∈ (C : Set V)} := fun w hw ↦ ⟨w.1, hother_memC w hw⟩
  let gAC : {x // x ∈ ((A ∪ C : Finset V) : Set V)} → ℝ := fun w ↦
    treeMessage (isTree_induce_treeDescendants hAC rB w)
      (fun u ↦ isGood u.1.1) (fun u ↦ cost u.1.1) α
      ⟨w, self_mem_treeDescendants hAC rB w⟩
  let gC : {x // x ∈ (C : Set V)} → ℝ := fun w' ↦
    treeMessage (isTree_induce_treeDescendants hC rC w')
      (fun u ↦ isGood u.1.1) (fun u ↦ cost u.1.1) α
      ⟨w', self_mem_treeDescendants hC rC w'⟩
  have hchild_msg : ∀ w (hw : w ∈ otherB), gAC w = gC (toC w hw) := by
    intro w hw
    let w' : {x // x ∈ (C : Set V)} := toC w hw
    let Dfin : Finset V := C.filter (fun u ↦ T.dist b u = T.dist b w.1 + T.dist w.1 u)
    have hD_AC : ∀ x : {x // x ∈ ((A ∪ C : Finset V) : Set V)},
        x ∈ (treeDescendants hAC rB w : Set _) ↔ x.1 ∈ (Dfin : Set V) := by
      intro x
      simp only [Finset.mem_coe, mem_treeDescendants hAC, induce_dist_eq hT hAC, Dfin,
        Finset.mem_filter]
      exact ⟨fun hd ↦ ⟨hchild_desc_C w hw x (by
        rw [mem_treeDescendants hAC, induce_dist_eq hT hAC, induce_dist_eq hT hAC,
          induce_dist_eq hT hAC]; exact hd), hd⟩, fun h ↦ h.2⟩
    have hD_C : ∀ x : {x // x ∈ (C : Set V)},
        x ∈ (treeDescendants hC rC w' : Set _) ↔ x.1 ∈ (Dfin : Set V) := by
      intro x
      simp only [Finset.mem_coe, mem_treeDescendants hC, induce_dist_eq hT hC, Dfin,
        Finset.mem_filter, w', toC]
      exact ⟨fun hd ↦ ⟨x.2, hd⟩, fun h ↦ h.2⟩
    let e₁ := induceInduceIso (T := T) (treeDescendants hAC rB w : Set _) (Dfin : Set V) hD_AC
      (fun _ hx ↦ Finset.mem_union_right A (Finset.mem_filter.mp hx).1)
    let e₂ := induceInduceIso (T := T) (treeDescendants hC rC w' : Set _) (Dfin : Set V) hD_C
      (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
    have hDT : (T.induce (Dfin : Set V)).IsTree :=
      e₁.isTree_iff.mp (isTree_induce_treeDescendants hAC rB w)
    have h1 := treeMessage_congr_iso (isTree_induce_treeDescendants hAC rB w) hDT e₁
      (fun u ↦ isGood u.1.1) (fun u ↦ isGood u.1) (fun _ ↦ rfl)
      (fun u ↦ cost u.1.1) (fun u ↦ cost u.1) (fun _ ↦ rfl) α
      ⟨w, self_mem_treeDescendants hAC rB w⟩
    have h2 := treeMessage_congr_iso (isTree_induce_treeDescendants hC rC w') hDT e₂
      (fun u ↦ isGood u.1.1) (fun u ↦ isGood u.1) (fun _ ↦ rfl)
      (fun u ↦ cost u.1.1) (fun u ↦ cost u.1) (fun _ ↦ rfl) α
      ⟨w', self_mem_treeDescendants hC rC w'⟩
    have hr_eq : e₁ ⟨w, self_mem_treeDescendants hAC rB w⟩ =
        e₂ ⟨w', self_mem_treeDescendants hC rC w'⟩ := Subtype.ext rfl
    dsimp only [gAC, gC]; rw [h1, h2, hr_eq]
  have hmap : ∀ w (hw : w ∈ otherB), toC w hw ∈ treeChildren hC rC rC := by
    intro w hw
    have hw_ch := Finset.mem_of_mem_erase hw
    rw [mem_treeChildren hAC, induce_dist_eq hT hAC, dist_self, zero_add,
      dist_eq_one_iff_adj] at hw_ch
    rw [mem_treeChildren hC, induce_dist_eq hT hC, dist_self, zero_add, dist_eq_one_iff_adj]
    exact hw_ch
  have hsurj : ∀ w' ∈ treeChildren hC rC rC, ∃ w, ∃ hw : w ∈ otherB, toC w hw = w' := by
    intro w' hw'
    rw [mem_treeChildren hC, induce_dist_eq hT hC, dist_self, zero_add,
      dist_eq_one_iff_adj] at hw'
    let w : {x // x ∈ ((A ∪ C : Finset V) : Set V)} := ⟨w'.1, Finset.mem_union_right A w'.2⟩
    refine ⟨w, Finset.mem_erase.mpr ⟨fun heq ↦ Finset.disjoint_left.mp hdisj
      ((congrArg Subtype.val heq) ▸ haA) w'.2, ?_⟩, Subtype.ext rfl⟩
    rw [mem_treeChildren hAC, induce_dist_eq hT hAC, dist_self, zero_add, dist_eq_one_iff_adj]
    exact hw'
  have htoC_inj : ∀ w₁ hw₁ w₂ hw₂, toC w₁ hw₁ = toC w₂ hw₂ → w₁ = w₂ :=
    fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {x // x ∈ (C : Set V)} ↦ z.1) h)
  rw [treeMessage_eq hAC, treeMessage_eq hC, hB_eq]
  have hp_nn : 0 ≤ treeMessage hA (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α ⟨a, haA⟩ :=
    treeMessage_nonneg hA _ _ hα₀ (fun u ↦ hcost u.1) _
  split_ifs
  · rw [Finset.fold_insert_idem, hp_msg, fold_max_bij toC hmap hsurj hchild_msg]
    have hM_nn := zero_le_fold_max (treeChildren hC rC rC) gC
    have hmax_le := max_le (le_add_of_nonneg_right hM_nn) (le_add_of_nonneg_left hp_nn)
    nlinarith
  · rw [Finset.sum_insert (Finset.notMem_erase p_node _), hp_msg,
      Finset.sum_bij toC hmap htoC_inj hsurj hchild_msg]
    linarith

/-- Rerooting bound (`lem:rerooting`): for `α ∈ (0, 1]`, nonnegative costs, and `ω ≠ ρ` at
distance `ℓ = T.dist ρ ω`, the message on the component of `T - {ρ}` containing `ω` rooted at `ω`
is at most `ℓ * α⁻¹ ^ ℓ * treeMessage hT isGood cost α ρ`. -/
theorem treeMessage_reroot_le (hT : T.IsTree) (isGood : V → Bool) (cost : V → ℝ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hcost : ∀ v, 0 ≤ cost v)
    {ρ ω : V} (hω : ω ≠ ρ) :
    treeMessage (isTree_induce_treeCompAfterDelete hT ρ ω hω)
      (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
      ⟨ω, mem_treeCompAfterDelete_self hT ρ ω hω⟩ ≤
      (T.dist ρ ω : ℝ) * α⁻¹ ^ (T.dist ρ ω) * treeMessage hT isGood cost α ρ := by
  classical
  let p := treePath hT ρ ω
  let ℓ := T.dist ρ ω
  have hℓ_pos : 1 ≤ ℓ := hT.connected.pos_dist_of_ne hω.symm
  have hp_len : p.length = ℓ := length_treePath hT ρ ω
  let γ : ℕ → V := fun i ↦ p.getVert i
  have hγ_zero : γ 0 = ρ := Walk.getVert_zero p
  have hγ_end : γ ℓ = ω := by simp [γ, ← hp_len]
  have hγ_dist : ∀ i ≤ ℓ, T.dist ρ (γ i) = i := fun i hi ↦ dist_treePath_getVert hT ρ ω hi
  have hγ_child : ∀ i < ℓ, γ (i + 1) ∈ treeChildren hT ρ (γ i) := fun i hi ↦
    (mem_treeChildren hT ρ _ _).mpr
      ⟨p.adj_getVert_succ (by omega), by rw [hγ_dist (i + 1) (by omega), hγ_dist i (by omega)]⟩
  have hγ_desc : ∀ {i j : ℕ}, i ≤ j → j ≤ ℓ → γ j ∈ treeDescendants hT ρ (γ i) := by
    intro i j hij hj
    rw [mem_treeDescendants hT, hγ_dist j hj, hγ_dist i (hij.trans hj),
      dist_treePath_getVert_getVert hT ρ ω hij hj]; omega
  let Tset : ℕ → Finset V := fun i ↦
    if i < ℓ then treeDescendants hT ρ (γ i) \ treeDescendants hT ρ (γ (i + 1))
    else treeDescendants hT ρ (γ i)
  let Bset : ℕ → Finset V := fun i ↦
    if i < ℓ then treeDescendants hT ρ (γ 1) \ treeDescendants hT ρ (γ (i + 1))
    else treeDescendants hT ρ (γ 1)
  have hTset_sub : ∀ i, Tset i ⊆ treeDescendants hT ρ (γ i) := fun i ↦ by
    dsimp [Tset]; split_ifs; exacts [Finset.sdiff_subset, Finset.Subset.rfl]
  have hγ_mem_Tset : ∀ i ≤ ℓ, γ i ∈ Tset i := by
    intro i hi; dsimp [Tset]; split_ifs with hlt
    · refine Finset.mem_sdiff.mpr ⟨self_mem_treeDescendants hT ρ (γ i), fun hmem ↦ ?_⟩
      rw [mem_treeDescendants hT, hγ_dist i hi, hγ_dist (i + 1) (by omega)] at hmem; omega
    · exact self_mem_treeDescendants hT ρ (γ i)
  have hγ_mem_Bset : ∀ {i : ℕ}, 1 ≤ i → i ≤ ℓ → γ i ∈ Bset i := by
    intro i hi1 hiℓ; dsimp [Bset]; split_ifs with hlt
    · refine Finset.mem_sdiff.mpr ⟨hγ_desc hi1 hiℓ, fun hmem ↦ ?_⟩
      rw [mem_treeDescendants hT, hγ_dist i hiℓ, hγ_dist (i + 1) (by omega)] at hmem; omega
    · exact hγ_desc hi1 hiℓ
  have hTset_tree : ∀ i ≤ ℓ, (T.induce (Tset i : Set V)).IsTree := by
    intro i hi; by_cases hlt : i < ℓ
    · have heq : Tset i = treeDescendants hT ρ (γ i) \ treeDescendants hT ρ (γ (i + 1)) := by
        simp [Tset, hlt]
      rw [heq]
      refine isTree_induce_treeDescendants_sdiff hT ρ (γ i) (γ (i + 1))
        (hγ_desc (Nat.le_succ i) (by omega)) (fun h ↦ ?_)
      have h1 := hγ_dist i hi; have h2 := hγ_dist (i + 1) (by omega); rw [h] at h2; omega
    · have heq : Tset i = treeDescendants hT ρ (γ i) := by simp [Tset, hlt]
      rw [heq]; exact isTree_induce_treeDescendants hT ρ (γ i)
  have hBset_tree : ∀ {i : ℕ}, 1 ≤ i → i ≤ ℓ → (T.induce (Bset i : Set V)).IsTree := by
    intro i hi1 hiℓ; by_cases hlt : i < ℓ
    · have heq : Bset i = treeDescendants hT ρ (γ 1) \ treeDescendants hT ρ (γ (i + 1)) := by
        simp [Bset, hlt]
      rw [heq]
      refine isTree_induce_treeDescendants_sdiff hT ρ (γ 1) (γ (i + 1))
        (hγ_desc (by omega) (by omega)) (fun h ↦ ?_)
      have h1 := hγ_dist 1 hℓ_pos; have h2 := hγ_dist (i + 1) (by omega); rw [h] at h2; omega
    · have heq : Bset i = treeDescendants hT ρ (γ 1) := by simp [Bset, hlt]
      rw [heq]; exact isTree_induce_treeDescendants hT ρ (γ 1)
  have hγ_msg : ∀ i ≤ ℓ,
      treeMessageSub hT isGood cost α ρ (γ i) ≤ α⁻¹ ^ i * treeMessage hT isGood cost α ρ := by
    intro i; induction i with
    | zero => intro _; simp [hγ_zero, treeMessage_def]
    | succ i ih =>
      intro hi
      calc treeMessageSub hT isGood cost α ρ (γ (i + 1))
        _ ≤ α⁻¹ * treeMessageSub hT isGood cost α ρ (γ i) :=
          treeMessageSub_child_le hT isGood cost hα₀ hα₁ hcost (hγ_child i (by omega))
        _ ≤ α⁻¹ * (α⁻¹ ^ i * treeMessage hT isGood cost α ρ) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (inv_nonneg.mpr hα₀.le)
        _ = α⁻¹ ^ (i + 1) * treeMessage hT isGood cost α ρ := by rw [pow_succ', mul_assoc]
  have hTset_msg : ∀ i (hi : i ≤ ℓ),
      treeMessage (hTset_tree i hi) (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
        ⟨γ i, hγ_mem_Tset i hi⟩ ≤ α⁻¹ ^ i * treeMessage hT isGood cost α ρ := by
    intro i hi
    let hD := isTree_induce_treeDescendants hT ρ (γ i)
    let U : Finset (treeDescendants hT ρ (γ i) : Set V) :=
      Finset.univ.filter (fun u ↦ u.1 ∈ Tset i)
    let e := induceInduceIso (T := T) (U : Set _) (Tset i : Set V)
      (fun x ↦ by simp [U]) (fun _ hx ↦ hTset_sub i hx)
    have hU_tree : ((T.induce (treeDescendants hT ρ (γ i) : Set V)).induce (U : Set _)).IsTree :=
      e.isTree_iff.mpr (hTset_tree i hi)
    have hroot_U : (⟨γ i, self_mem_treeDescendants hT ρ (γ i)⟩ :
        (treeDescendants hT ρ (γ i) : Set V)) ∈ U := by simp [U, hγ_mem_Tset i hi]
    calc treeMessage (hTset_tree i hi) (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
          ⟨γ i, hγ_mem_Tset i hi⟩
      _ = treeMessage hU_tree (fun u ↦ isGood u.1.1) (fun u ↦ cost u.1.1) α
            ⟨⟨γ i, self_mem_treeDescendants hT ρ (γ i)⟩, hroot_U⟩ :=
          (treeMessage_congr_iso hU_tree (hTset_tree i hi) e
            (fun u ↦ isGood u.1.1) (fun u ↦ isGood u.1) (fun _ ↦ rfl)
            (fun u ↦ cost u.1.1) (fun u ↦ cost u.1) (fun _ ↦ rfl)
            α ⟨⟨γ i, self_mem_treeDescendants hT ρ (γ i)⟩, hroot_U⟩).symm
      _ ≤ treeMessage hD (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
            ⟨γ i, self_mem_treeDescendants hT ρ (γ i)⟩ :=
          treeMessage_mono_subtree hD hroot_U hU_tree (fun u ↦ isGood u.1)
            (fun u ↦ cost u.1) hα₀.le (fun u ↦ hcost u.1)
      _ = treeMessageSub hT isGood cost α ρ (γ i) :=
          treeMessage_induce_descendants hT isGood cost α ρ (γ i)
      _ ≤ α⁻¹ ^ i * treeMessage hT isGood cost α ρ := hγ_msg i hi
  have hBset_bound : ∀ i (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ),
      treeMessage (hBset_tree hi1 hiℓ) (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
        ⟨γ i, hγ_mem_Bset hi1 hiℓ⟩ ≤
      (∑ k ∈ Finset.Icc 1 i, α⁻¹ ^ k) * treeMessage hT isGood cost α ρ := by
    intro i hi1 hiℓ
    induction i with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le hi1 with h1 | hgt
      · have hj0 : j = 0 := by omega
        subst hj0
        have hB1_eq : (Bset 1 : Set V) = (Tset 1 : Set V) := by simp [Bset, Tset]
        have heq := treeMessage_congr_iso (hBset_tree hi1 hiℓ) (hTset_tree 1 hiℓ)
          (induceIsoOfEq T hB1_eq)
          (fun u ↦ isGood u.1) (fun u ↦ isGood u.1) (fun _ ↦ rfl)
          (fun u ↦ cost u.1) (fun u ↦ cost u.1) (fun _ ↦ rfl) α ⟨γ 1, hγ_mem_Bset hi1 hiℓ⟩
        simpa [Finset.Icc_self] using heq.le.trans (hTset_msg 1 hiℓ)
      · have hj1 : 1 ≤ j := by omega
        have hjℓ : j < ℓ := by omega
        have hdisj : Disjoint (Bset j) (Tset (j + 1)) := by
          refine Finset.disjoint_left.mpr (fun u huB huT ↦ ?_)
          have hBeq : Bset j = treeDescendants hT ρ (γ 1) \ treeDescendants hT ρ (γ (j + 1)) := by
            simp [Bset, hjℓ]
          exact (Finset.mem_sdiff.mp (hBeq ▸ huB)).2 (hTset_sub (j + 1) huT)
        have hunion : Bset j ∪ Tset (j + 1) = Bset (j + 1) := by
          ext u
          have hBeq : Bset j = treeDescendants hT ρ (γ 1) \ treeDescendants hT ρ (γ (j + 1)) := by
            simp [Bset, hjℓ]
          rw [Finset.mem_union, hBeq, Finset.mem_sdiff]
          by_cases hlt : j + 1 < ℓ
          · have hTeq : Tset (j + 1) =
                treeDescendants hT ρ (γ (j + 1)) \ treeDescendants hT ρ (γ (j + 2)) := by
              simp [Tset, hlt]
            have hB1eq : Bset (j + 1) =
                treeDescendants hT ρ (γ 1) \ treeDescendants hT ρ (γ (j + 2)) := by
              simp [Bset, hlt]
            rw [hTeq, hB1eq, Finset.mem_sdiff, Finset.mem_sdiff]
            refine ⟨?_, fun ⟨h1, h2⟩ ↦ if hu : u ∈ treeDescendants hT ρ (γ (j + 1))
              then Or.inr ⟨hu, h2⟩ else Or.inl ⟨h1, hu⟩⟩
            rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, fun h ↦ h2
                (treeDescendants_subset_of_mem_children hT (hγ_child (j + 1) hlt) h)⟩
            · exact ⟨treeDescendants_trans hT h1 (hγ_desc (by omega) (by omega)), h2⟩
          · have hTeq : Tset (j + 1) = treeDescendants hT ρ (γ (j + 1)) := by simp [Tset, hlt]
            have hB1eq : Bset (j + 1) = treeDescendants hT ρ (γ 1) := by simp [Bset, hlt]
            rw [hTeq, hB1eq]
            refine ⟨?_, fun h1 ↦ if hu : u ∈ treeDescendants hT ρ (γ (j + 1))
              then Or.inr hu else Or.inl ⟨h1, hu⟩⟩
            rintro (⟨h1, _⟩ | h1)
            · exact h1
            · exact treeDescendants_trans hT h1 (hγ_desc (by omega) (by omega))
        have hAC_tree : (T.induce ((Bset j ∪ Tset (j + 1) : Finset V) : Set V)).IsTree := by
          rw [hunion]; exact hBset_tree hi1 hiℓ
        have hstep_msg : treeMessage (hBset_tree hi1 hiℓ)
              (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α ⟨γ (j + 1), hγ_mem_Bset hi1 hiℓ⟩ ≤
            treeMessage (hBset_tree hj1 hjℓ.le)
              (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α ⟨γ j, hγ_mem_Bset hj1 hjℓ.le⟩ +
            treeMessage (hTset_tree (j + 1) hiℓ)
              (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
              ⟨γ (j + 1), hγ_mem_Tset (j + 1) hiℓ⟩ := by
          have hunion_set :
              ((Bset j ∪ Tset (j + 1) : Finset V) : Set V) = (Bset (j + 1) : Set V) :=
            congrArg (fun s : Finset V ↦ (s : Set V)) hunion
          have hiso := treeMessage_congr_iso hAC_tree (hBset_tree hi1 hiℓ)
            (induceIsoOfEq T hunion_set)
            (fun u ↦ isGood u.1) (fun u ↦ isGood u.1) (fun _ ↦ rfl)
            (fun u ↦ cost u.1) (fun u ↦ cost u.1) (fun _ ↦ rfl) α
            ⟨γ (j + 1), Finset.mem_union_right (Bset j) (hγ_mem_Tset (j + 1) hiℓ)⟩
          have hr_eq : induceIsoOfEq T hunion_set
              ⟨γ (j + 1), Finset.mem_union_right (Bset j) (hγ_mem_Tset (j + 1) hiℓ)⟩ =
              ⟨γ (j + 1), hγ_mem_Bset hi1 hiℓ⟩ := Subtype.ext rfl
          rw [hr_eq] at hiso; rw [← hiso]
          exact treeMessage_glue_le hT isGood cost hα₀.le hα₁ hcost
            (hγ_mem_Bset hj1 hjℓ.le) (hγ_mem_Tset (j + 1) hiℓ)
            ((mem_treeChildren hT ρ _ _).mp (hγ_child j hjℓ)).1 hdisj
            (hBset_tree hj1 hjℓ.le) (hTset_tree (j + 1) hiℓ) hAC_tree
        have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        calc treeMessage (hBset_tree hi1 hiℓ) (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
              ⟨γ (j + 1), hγ_mem_Bset hi1 hiℓ⟩
          _ ≤ treeMessage (hBset_tree hj1 hjℓ.le) (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
                ⟨γ j, hγ_mem_Bset hj1 hjℓ.le⟩ +
              treeMessage (hTset_tree (j + 1) hiℓ) (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
                ⟨γ (j + 1), hγ_mem_Tset (j + 1) hiℓ⟩ := hstep_msg
          _ ≤ (∑ k ∈ Finset.Icc 1 j, α⁻¹ ^ k) * treeMessage hT isGood cost α ρ +
              α⁻¹ ^ (j + 1) * treeMessage hT isGood cost α ρ :=
            add_le_add (ih hj1 hjℓ.le) (hTset_msg (j + 1) hiℓ)
          _ = (∑ k ∈ Finset.Icc 1 (j + 1), α⁻¹ ^ k) * treeMessage hT isGood cost α ρ := by
            rw [hIcc, Finset.sum_insert (by simp), add_mul, add_comm]
  have hcomp_eq : (treeCompAfterDelete hT ρ ω : Set V) = (Bset ℓ : Set V) := by
    have h1 := treeCompAfterDelete_eq_descendants hT ρ ω hω
    have h2 : Bset ℓ = treeDescendants hT ρ (γ 1) := by simp [Bset]
    rw [h1, h2]
  have hmsg_eq : treeMessage (isTree_induce_treeCompAfterDelete hT ρ ω hω)
        (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
        ⟨ω, mem_treeCompAfterDelete_self hT ρ ω hω⟩ =
      treeMessage (hBset_tree hℓ_pos le_rfl) (fun u ↦ isGood u.1) (fun u ↦ cost u.1) α
        ⟨γ ℓ, hγ_mem_Bset hℓ_pos le_rfl⟩ := by
    have heq := treeMessage_congr_iso (isTree_induce_treeCompAfterDelete hT ρ ω hω)
      (hBset_tree hℓ_pos le_rfl) (induceIsoOfEq T hcomp_eq)
      (fun u ↦ isGood u.1) (fun u ↦ isGood u.1) (fun _ ↦ rfl)
      (fun u ↦ cost u.1) (fun u ↦ cost u.1) (fun _ ↦ rfl)
      α ⟨ω, mem_treeCompAfterDelete_self hT ρ ω hω⟩
    have hr_eq : induceIsoOfEq T hcomp_eq ⟨ω, mem_treeCompAfterDelete_self hT ρ ω hω⟩ =
        ⟨γ ℓ, hγ_mem_Bset hℓ_pos le_rfl⟩ := Subtype.ext hγ_end.symm
    rwa [hr_eq] at heq
  have hinv_ge : 1 ≤ α⁻¹ := (one_le_inv₀ hα₀).mpr hα₁
  have hsum_pow : ∑ k ∈ Finset.Icc 1 ℓ, α⁻¹ ^ k ≤ (ℓ : ℝ) * α⁻¹ ^ ℓ := by
    calc ∑ k ∈ Finset.Icc 1 ℓ, α⁻¹ ^ k
      _ ≤ ∑ _k ∈ Finset.Icc 1 ℓ, α⁻¹ ^ ℓ :=
        Finset.sum_le_sum (fun k hk ↦ pow_le_pow_right₀ hinv_ge (Finset.mem_Icc.mp hk).2)
      _ = (ℓ : ℝ) * α⁻¹ ^ ℓ := by simp [Finset.sum_const, Nat.card_Icc]
  have hroot_nn : 0 ≤ treeMessage hT isGood cost α ρ :=
    treeMessage_nonneg hT isGood cost hα₀.le hcost ρ
  rw [hmsg_eq]
  exact (hBset_bound ℓ hℓ_pos le_rfl).trans (mul_le_mul_of_nonneg_right hsum_pow hroot_nn)

end Rerooting

/-! ### Decomposed message properties (`prop:decomposed-message-property`) -/

section DecomposedMessage

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- First bullet of `prop:decomposed-message-property`: linear combination upper bound on
`treeMessage` when `cost ≤ costY + W * costZ`. -/
theorem treeMessage_le_add_mul (hT : T.IsTree) (isGood : V → Bool)
    (cost costY costZ : V → ℝ) {α W : ℝ} (hα : 0 ≤ α) (hW : 0 ≤ W)
    (hle : ∀ v, cost v ≤ costY v + W * costZ v) (ρ : V) :
    treeMessage hT isGood cost α ρ ≤
      treeMessage hT isGood costY α ρ + W * treeMessage hT isGood costZ α ρ := by
  calc treeMessage hT isGood cost α ρ
    _ ≤ treeMessage hT isGood (fun v ↦ costY v + W * costZ v) α ρ :=
      treeMessage_mono_cost hT isGood hα hle ρ
    _ ≤ treeMessage hT isGood costY α ρ + treeMessage hT isGood (fun v ↦ W * costZ v) α ρ :=
      treeMessage_add_le hT isGood costY (fun v ↦ W * costZ v) hα ρ
    _ = treeMessage hT isGood costY α ρ + W * treeMessage hT isGood costZ α ρ := by
      rw [treeMessage_smul hT isGood costZ α hW ρ]

/-- Second bullet of `prop:decomposed-message-property`: scaling upper bound on `treeMessage`
when `costZ ≤ costY / A` for `A > 0`. -/
theorem treeMessage_le_div (hT : T.IsTree) (isGood : V → Bool)
    (costY costZ : V → ℝ) {α A : ℝ} (hα : 0 ≤ α) (hA : 0 < A)
    (hle : ∀ v, costZ v ≤ costY v / A) (ρ : V) :
    treeMessage hT isGood costZ α ρ ≤ treeMessage hT isGood costY α ρ / A := by
  have hle' : ∀ v, costZ v ≤ A⁻¹ * costY v := fun v ↦ by simpa [div_eq_inv_mul] using hle v
  calc treeMessage hT isGood costZ α ρ
    _ ≤ treeMessage hT isGood (fun v ↦ A⁻¹ * costY v) α ρ :=
      treeMessage_mono_cost hT isGood hα hle' ρ
    _ = A⁻¹ * treeMessage hT isGood costY α ρ :=
      treeMessage_smul hT isGood costY α (inv_nonneg.mpr hA.le) ρ
    _ = treeMessage hT isGood costY α ρ / A := (div_eq_inv_mul _ _).symm

private lemma treePathVertices_cons_of_mem_children (hT : T.IsTree) [DecidableEq V]
    {ρ v w u : V} (hw : w ∈ treeChildren hT ρ v) (hu : u ∈ treeDescendants hT ρ w) :
    treePathVertices hT v u = insert v (treePathVertices hT w u) ∧
      v ∉ treePathVertices hT w u := by
  rw [mem_treeChildren hT] at hw
  have hnot : v ∉ (treePath hT w u).support :=
    (mem_treePath_iff_notMem_path_of_adj hT hw.1 hw.2 u).mp
      ((mem_treeDescendants_iff_mem_path hT ρ w u).mp hu)
  have hcons : Walk.cons hw.1 (treePath hT w u) = treePath hT v u :=
    treePath_unique hT ((Walk.cons_isPath_iff hw.1 (treePath hT w u)).mpr
      ⟨treePath_isPath hT w u, hnot⟩)
  exact ⟨by ext x; simp only [mem_treePathVertices hT, Finset.mem_insert, ← hcons,
    Walk.support_cons, List.mem_cons], by simpa [mem_treePathVertices hT] using hnot⟩

/-- Third bullet of `prop:decomposed-message-property`: if every path from `ρ` to a node of
positive `costZ` contains at least `ℓ` good nodes other than its endpoint, then decreasing the
attenuation parameter from `α₁` to `α₀` scales `treeMessage` by at most `(α₀ / α₁) ^ ℓ`. -/
theorem treeMessage_alpha_ratio_le (hT : T.IsTree) [DecidableEq V] (isGood : V → Bool)
    (costZ : V → ℝ) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα : α₀ ≤ α₁)
    (hcost : ∀ v, 0 ≤ costZ v) {ρ : V} {ℓ : ℕ}
    (hgood : ∀ u : V, 0 < costZ u →
      ℓ ≤ (((treePathVertices hT ρ u).erase u).filter (fun x ↦ isGood x = true)).card) :
    treeMessage hT isGood costZ α₀ ρ ≤
      (α₀ / α₁) ^ ℓ * treeMessage hT isGood costZ α₁ ρ := by
  have hα₁ : 0 < α₁ := lt_of_lt_of_le hα₀ hα
  have hθ_nn : 0 ≤ α₀ / α₁ := div_nonneg hα₀.le hα₁.le
  suffices h : ∀ v : V, ∀ k : ℕ,
      (∀ u ∈ treeDescendants hT ρ v, 0 < costZ u →
        k ≤ (((treePathVertices hT v u).erase u).filter (fun x ↦ isGood x = true)).card) →
      treeMessageSub hT isGood costZ α₀ ρ v ≤
        (α₀ / α₁) ^ k * treeMessageSub hT isGood costZ α₁ ρ v by
    exact h ρ ℓ (fun u _ hu ↦ hgood u hu)
  intro v
  refine tree_rooted_induction hT ρ
    (P := fun x ↦ ∀ k : ℕ,
      (∀ u ∈ treeDescendants hT ρ x, 0 < costZ u →
        k ≤ (((treePathVertices hT x u).erase u).filter (fun y ↦ isGood y = true)).card) →
      treeMessageSub hT isGood costZ α₀ ρ x ≤
        (α₀ / α₁) ^ k * treeMessageSub hT isGood costZ α₁ ρ x)
    (fun x ih k hk ↦ ?_) v
  cases k with
  | zero => simpa using treeMessageSub_mono_alpha hT isGood costZ hα hα₁.le ρ x
  | succ k' =>
    have hcost_x : costZ x = 0 := by
      by_contra hne
      have hcard :=
        hk x (self_mem_treeDescendants hT ρ x) (lt_of_le_of_ne (hcost x) (Ne.symm hne))
      have hemp : (treePathVertices hT x x).erase x = ∅ := by
        ext y; simp [mem_treePathVertices hT]
      rw [hemp] at hcard; simp at hcard
    rw [treeMessageSub_eq, treeMessageSub_eq, hcost_x, zero_add, zero_add]
    have hchild_card :
        ∀ w ∈ treeChildren hT ρ x, ∀ u ∈ treeDescendants hT ρ w, 0 < costZ u →
          (((treePathVertices hT x u).erase u).filter (fun y ↦ isGood y = true)).card =
            (if isGood x = true then 1 else 0) +
            (((treePathVertices hT w u).erase u).filter (fun y ↦ isGood y = true)).card := by
      intro w hw u hu _
      obtain ⟨hins, hnot⟩ := treePathVertices_cons_of_mem_children hT hw hu
      have hxu : x ≠ u := fun heq ↦ notMem_treeDescendants_of_mem_children hT hw (heq ▸ hu)
      have herase :
          (treePathVertices hT x u).erase u = insert x ((treePathVertices hT w u).erase u) := by
        rw [hins, Finset.erase_insert_of_ne hxu]
      have hnot_er : x ∉ (treePathVertices hT w u).erase u :=
        fun h ↦ hnot (Finset.mem_of_mem_erase h)
      rw [herase, Finset.filter_insert]
      split_ifs with hgx
      · rw [Finset.card_insert_of_notMem (fun h ↦ hnot_er (Finset.mem_filter.mp h).1)]; omega
      · simp
    cases hgx : isGood x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      calc ∑ w ∈ treeChildren hT ρ x, treeMessageSub hT isGood costZ α₀ ρ w
        _ ≤ ∑ w ∈ treeChildren hT ρ x,
            (α₀ / α₁) ^ (k' + 1) * treeMessageSub hT isGood costZ α₁ ρ w := by
          refine Finset.sum_le_sum (fun w hw ↦ ih w hw (k' + 1) (fun u hu hpos ↦ ?_))
          have hc := hchild_card w hw u hu hpos
          simp only [hgx, Bool.false_eq_true, ↓reduceIte, zero_add] at hc
          rw [← hc]; exact hk u (treeDescendants_subset_of_mem_children hT hw hu) hpos
        _ = (α₀ / α₁) ^ (k' + 1) *
            ∑ w ∈ treeChildren hT ρ x, treeMessageSub hT isGood costZ α₁ ρ w := by
          rw [Finset.mul_sum]
    · simp only [↓reduceIte]
      have hfold : (treeChildren hT ρ x).fold max 0 (treeMessageSub hT isGood costZ α₀ ρ) ≤
          (α₀ / α₁) ^ k' *
            (treeChildren hT ρ x).fold max 0 (treeMessageSub hT isGood costZ α₁ ρ) := by
        rw [← fold_max_mul_left _ _ (pow_nonneg hθ_nn k')]
        refine fold_max_mono_fn (fun w hw ↦ ih w hw k' (fun u hu hpos ↦ ?_))
        have hc := hchild_card w hw u hu hpos
        simp only [hgx, ↓reduceIte] at hc
        have hle := hk u (treeDescendants_subset_of_mem_children hT hw hu) hpos
        omega
      have hα_eq : α₀ * ((α₀ / α₁) ^ k' *
          (treeChildren hT ρ x).fold max 0 (treeMessageSub hT isGood costZ α₁ ρ)) =
          (α₀ / α₁) ^ (k' + 1) *
            (α₁ * (treeChildren hT ρ x).fold max 0 (treeMessageSub hT isGood costZ α₁ ρ)) := by
        rw [pow_succ']; field_simp [hα₁.ne']
      exact (mul_le_mul_of_nonneg_left hfold hα₀.le).trans_eq hα_eq

end DecomposedMessage

end Papers.arxiv_2610_25391
