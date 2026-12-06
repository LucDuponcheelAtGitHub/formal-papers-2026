module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei-Huang Chang, Ma-Lian Chia, David Kuo,
   Guan-Ting Lai, "List-distance consistent vertices in trees are confined to a path",
   arXiv:2609.03803, https://arxiv.org/abs/2609.03803. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03803.PathStructure
public import PaperLib.Combinatorics.Caterpillar.Basic

import Mathlib.Order.Prod.Lex.Basic

/-!
# Twin-Leaf Lower Bound

Formalization of Lemma 4.1 (`lem:twoleaves`) of Chang–Chia–Kuo–Lai (`arXiv:2609.03803`):
every tree containing a vertex adjacent to at least two distinct leaves satisfies `ldc(T) ≥ 3`.

## Main declarations

* `Papers.arxiv_2609_03803.lemma_twoleaves`: if a tree `T` has a vertex `w` adjacent to at least
  two distinct leaves, then `3 ≤ listDistanceConsistency T`.

## Source correspondence

* `lem:twoleaves` (`kary.tex:23-48`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_03803

open SimpleGraph

section TwoLeavesLowerBound

variable {V : Type*} [Fintype V]

/-- If `x` is a leaf of `T` adjacent to `w`, then `w` is the unique neighbor of `x` in `T`. -/
theorem neighborFinset_eq_singleton_of_isLeaf_adj {T : SimpleGraph V}
    [DecidableRel T.Adj] {w x : V} (hleaf : T.IsLeaf x) (hadj : T.Adj w x) :
    T.neighborFinset x = {w} := by
  obtain ⟨u, _, hu⟩ := hleaf
  have hwu : w = u := hu w hadj.symm
  ext z
  simp only [mem_neighborFinset, Finset.mem_singleton]
  exact ⟨fun h ↦ (hu z h).trans hwu.symm, fun h ↦ h ▸ hadj.symm⟩

/-- In a tree `T`, if `w` has degree `2` and is adjacent to two distinct leaves `x₁ ≠ x₂`, then
`V = {x₁, w, x₂}`. -/
theorem univ_eq_triple_of_twin_leaves_deg_two [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {w x₁ x₂ : V} (hx12 : x₁ ≠ x₂) (hw1 : T.Adj w x₁)
    (hw2 : T.Adj w x₂) (hl1 : T.IsLeaf x₁) (hl2 : T.IsLeaf x₂) (hdeg : T.degree w = 2) :
    (Finset.univ : Finset V) = {x₁, w, x₂} := by
  have hnbw : T.neighborFinset w = {x₁, x₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · rw [mem_neighborFinset]; exact hw1
      · rw [mem_neighborFinset]; exact hw2
    · rw [Finset.card_pair hx12, card_neighborFinset_eq_degree, hdeg]
  have hnb1 : T.neighborFinset x₁ = {w} := neighborFinset_eq_singleton_of_isLeaf_adj hl1 hw1
  have hnb2 : T.neighborFinset x₂ = {w} := neighborFinset_eq_singleton_of_isLeaf_adj hl2 hw2
  ext z
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_contra hz
  push Not at hz
  obtain ⟨p, hp_path⟩ := (hT.connected w z).exists_isPath
  have hp_len_pos : 0 < p.length := by
    by_contra h0
    have hlen0 : p.length = 0 := by omega
    exact hz.2.1 (Walk.eq_of_length_eq_zero hlen0).symm
  let u₁ := p.getVert 1
  have hadj_wu1 : T.Adj w u₁ := by
    simpa [u₁] using p.adj_getVert_succ hp_len_pos
  have hu1_mem : u₁ ∈ ({x₁, x₂} : Finset V) := by
    rw [← hnbw, mem_neighborFinset]
    exact hadj_wu1
  have hp_len_ge2 : 2 ≤ p.length := by
    by_contra hlt
    have hlen1 : p.length = 1 := by omega
    have hz_eq : z = u₁ := by
      have h1 := Walk.getVert_length p
      rw [hlen1] at h1
      exact h1.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_mem
    rcases hu1_mem with rfl | rfl
    · exact hz.1 hz_eq
    · exact hz.2.2 hz_eq
  let u₂ := p.getVert 2
  have hadj_u1u2 : T.Adj u₁ u₂ := by
    simpa [u₁, u₂] using p.adj_getVert_succ (by omega : 1 < p.length)
  have hu2_ne_w : u₂ ≠ w := by
    intro heq
    cases p with
    | nil => simp at hp_len_pos
    | @cons _ a _ h1 q =>
      cases q with
      | nil => simp at hp_len_ge2
      | @cons _ b _ h2 r =>
        have hb_eq : b = u₂ := by simp [u₂]
        have hnd := List.nodup_cons.mp hp_path.support_nodup
        apply hnd.1
        rw [← heq, ← hb_eq]
        simp [r.start_mem_support]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu1_mem
  rcases hu1_mem with hu1_eq | hu1_eq
  · rw [hu1_eq] at hadj_u1u2
    have hu2_w : u₂ ∈ ({w} : Finset V) := by
      rw [← hnb1, mem_neighborFinset]
      exact hadj_u1u2
    exact hu2_ne_w (Finset.mem_singleton.mp hu2_w)
  · rw [hu1_eq] at hadj_u1u2
    have hu2_w : u₂ ∈ ({w} : Finset V) := by
      rw [← hnb2, mem_neighborFinset]
      exact hadj_u1u2
    exact hu2_ne_w (Finset.mem_singleton.mp hu2_w)

private theorem listDistanceConsistency_le_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : H₁ ≃g H₂) :
    listDistanceConsistency H₁ ≤ listDistanceConsistency H₂ := by
  classical
  have hc : Fintype.card W₁ = Fintype.card W₂ := Fintype.card_congr f.toEquiv
  refine listDistanceConsistency_le_of_forall fun c₁ ↦ ?_
  let c₂ : VertexLabeling W₂ := f.toEquiv.symm.trans (c₁.trans (finCongr hc))
  have hc2_val : ∀ y : W₂, (c₂ y).val = (c₁ (f.symm y)).val := fun _ ↦ rfl
  have hsub : (consistentSet H₁ c₁).image f ⊆ consistentSet H₂ c₂ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_consistentSet] at hx ⊢
    intro u v hdist
    have hdist' : H₁.dist x (f.symm u) < H₁.dist x (f.symm v) := by
      rw [← f.dist_eq, ← f.dist_eq, f.apply_symm_apply, f.apply_symm_apply]
      exact hdist
    have h1 := hx (f.symm u) (f.symm v) hdist'
    simp only [labelDist_def, oneBasedLabel_def, hc2_val, f.symm_apply_apply] at h1 ⊢
    exact h1
  calc (consistentSet H₁ c₁).card
      = ((consistentSet H₁ c₁).image f).card :=
          (Finset.card_image_of_injective _ f.injective).symm
    _ ≤ (consistentSet H₂ c₂).card := Finset.card_le_card hsub
    _ ≤ listDistanceConsistency H₂ := le_listDistanceConsistency_of_card c₂ le_rfl

/-- Graph isomorphism preserves `listDistanceConsistency`. -/
theorem listDistanceConsistency_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    listDistanceConsistency G₁ = listDistanceConsistency G₂ :=
  le_antisymm (listDistanceConsistency_le_of_iso e) (listDistanceConsistency_le_of_iso e.symm)

/-- **Lemma 4.1 (`lem:twoleaves`)**: Let `T` be a tree containing a vertex `w` adjacent to two
distinct leaves `x₁ ≠ x₂`. Then `ldc(T) ≥ 3`. -/
theorem lemma_twoleaves {T : SimpleGraph V} (hT : T.IsTree) {w x₁ x₂ : V}
    (hx12 : x₁ ≠ x₂) (hw1 : T.Adj w x₁) (hw2 : T.Adj w x₂)
    (hl1 : T.IsLeaf x₁) (hl2 : T.IsLeaf x₂) :
    3 ≤ listDistanceConsistency T := by
  classical
  have hx1w : x₁ ≠ w := (T.ne_of_adj hw1).symm
  have hx2w : x₂ ≠ w := (T.ne_of_adj hw2).symm
  have hnb1 : T.neighborFinset x₁ = {w} := neighborFinset_eq_singleton_of_isLeaf_adj hl1 hw1
  have hnb2 : T.neighborFinset x₂ = {w} := neighborFinset_eq_singleton_of_isLeaf_adj hl2 hw2
  by_cases hdeg2 : T.degree w = 2
  · have huniv := univ_eq_triple_of_twin_leaves_deg_two hT hx12 hw1 hw2 hl1 hl2 hdeg2
    have hadj12 : ¬T.Adj x₁ x₂ := fun h ↦ by
      have hm : x₂ ∈ T.neighborFinset x₁ := by rw [mem_neighborFinset]; exact h
      rw [hnb1, Finset.mem_singleton] at hm
      exact hx2w hm
    have hadj21 : ¬T.Adj x₂ x₁ := fun h ↦ hadj12 h.symm
    let e : pathGraph 3 ≃g T :=
      { toFun := fun i ↦ match i with | 0 => x₁ | 1 => w | 2 => x₂
        invFun := fun v ↦ if v = x₁ then 0 else if v = w then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> simp [hx1w.symm, hx2w, hx12.symm]
        right_inv := fun v ↦ by
          have hv : v ∈ ({x₁, w, x₂} : Finset V) := huniv ▸ Finset.mem_univ v
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> simp [hx1w.symm, hx2w, hx12.symm]
        map_rel_iff' := by
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [pathGraph_adj, hw1, hw2, hw1.symm, hw2.symm, hadj12, hadj21] }
    rw [← listDistanceConsistency_eq_of_iso e, proposition_path 3]
  · have hdeg_ge2 : 2 ≤ T.degree w := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : ({x₁, x₂} : Finset V) ⊆ T.neighborFinset w := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [mem_neighborFinset]; exact hw1
        · rw [mem_neighborFinset]; exact hw2
      calc 2 = ({x₁, x₂} : Finset V).card := (Finset.card_pair hx12).symm
        _ ≤ (T.neighborFinset w).card := Finset.card_le_card hsub
    have hdeg_ge3 : 3 ≤ T.degree w := by omega
    let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let key : V → ℕ ×ₗ ℕ := fun v ↦
      if v = x₁ then toLex (0, 0)
      else if v = w then toLex (1, 0)
      else if v = x₂ then toLex (1, 1)
      else toLex (T.dist w v, 2 + (e₀ v).val)
    have hkey_inj : Function.Injective key := by
      intro u v huv
      dsimp only [key] at huv
      split_ifs at huv with hu1 hv1 hv2 hv3 hu2 hv4 hv5 hv6 hu3 hv7 hv8 hv9 <;>
        simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at huv
      all_goals
        first
        | exact hu1.trans hv1.symm
        | exact hu2.trans hv5.symm
        | exact hu3.trans hv9.symm
        | omega
        | (have heq : (e₀ u).val = (e₀ v).val := by have := huv.2; omega;
           exact e₀.injective (Fin.ext heq))
    let img := Finset.univ.image key
    have hcard_img : img.card = Fintype.card V :=
      (Finset.card_image_of_injective _ hkey_inj).trans Finset.card_univ
    let oiso : Fin (Fintype.card V) ≃o img :=
      (Fin.castOrderIso hcard_img.symm).trans (img.orderIsoOfFin rfl)
    let c : VertexLabeling V :=
      ((Equiv.ofInjective key hkey_inj).trans
        (Equiv.subtypeEquivRight fun y ↦ by simp [img])).trans oiso.toEquiv.symm
    have hc_lt_iff : ∀ u v : V, oneBasedLabel c u < oneBasedLabel c v ↔ key u < key v := by
      intro u v
      simp only [oneBasedLabel_def, Nat.add_lt_add_iff_right, c, Equiv.trans_apply,
        Equiv.subtypeEquivRight_apply]
      exact oiso.symm.lt_iff_lt
    have hx1_min : ∀ v : V, v ≠ x₁ → key x₁ < key v := by
      intro v hv
      dsimp only [key]
      simp only [↓reduceIte, hv]
      split_ifs with hvw hvx2
      · simp [Prod.Lex.lt_iff]
      · simp [Prod.Lex.lt_iff]
      · have hpos : 0 < T.dist w v := hT.connected.pos_dist_of_ne (Ne.symm hvw)
        simp [Prod.Lex.lt_iff, hpos]
    have hx1_lbl : oneBasedLabel c x₁ = 1 := by
      have hc0 : (c x₁).val = 0 := by
        by_contra hne
        have hpos : 0 < (c x₁).val := Nat.pos_of_ne_zero hne
        obtain ⟨z, hz⟩ := c.surjective ⟨0, by omega⟩
        have hzx1 : z ≠ x₁ := by
          intro h; subst h; simp [hz] at hpos
        have hlt := (hc_lt_iff x₁ z).mpr (hx1_min z hzx1)
        simp only [oneBasedLabel_def, hz] at hlt
        omega
      simp [oneBasedLabel_def, hc0]
    have hw_lbl : oneBasedLabel c w = 2 := by
      have hc1 : (c w).val = 1 := by
        have hgt0 : 0 < (c w).val := by
          have h := (hc_lt_iff x₁ w).mpr (hx1_min w hx1w.symm)
          simp only [oneBasedLabel_def] at h
          omega
        by_contra hne
        obtain ⟨z, hz⟩ := c.surjective ⟨1, by omega⟩
        have hzx1 : z ≠ x₁ := by
          intro h; subst h; simp [oneBasedLabel_def, hz] at hx1_lbl
        have hzw : z ≠ w := by
          intro h; subst h; simp [hz] at hne
        have hlt : key w < key z := by
          dsimp only [key]
          simp only [hx1w.symm, ↓reduceIte, hzx1, hzw]
          split_ifs with hzx2
          · simp [Prod.Lex.lt_iff]
          · have hpos : 0 < T.dist w z := hT.connected.pos_dist_of_ne (Ne.symm hzw)
            by_cases hd1 : T.dist w z = 1
            · simp [Prod.Lex.lt_iff, hd1]
            · simp [Prod.Lex.lt_iff, show 1 < T.dist w z by omega]
        have hltc := (hc_lt_iff w z).mpr hlt
        simp only [oneBasedLabel_def, hz] at hltc
        omega
      simp [oneBasedLabel_def, hc1]
    have hx2_lbl : oneBasedLabel c x₂ = 3 := by
      have hc2 : (c x₂).val = 2 := by
        have hgt1 : 1 < (c x₂).val := by
          have h : key w < key x₂ := by
            dsimp only [key]
            simp [hx1w.symm, hx12.symm, hx2w, Prod.Lex.lt_iff]
          have hlt := (hc_lt_iff w x₂).mpr h
          simp only [oneBasedLabel_def] at hlt hw_lbl
          omega
        by_contra hne
        obtain ⟨z, hz⟩ := c.surjective ⟨2, by omega⟩
        have hzx1 : z ≠ x₁ := by intro h; subst h; simp [oneBasedLabel_def, hz] at hx1_lbl
        have hzw : z ≠ w := by intro h; subst h; simp [oneBasedLabel_def, hz] at hw_lbl
        have hzx2 : z ≠ x₂ := by intro h; subst h; simp [hz] at hne
        have hlt : key x₂ < key z := by
          dsimp only [key]
          simp only [hx12.symm, hx2w, ↓reduceIte, hzx1, hzw, hzx2]
          have hpos : 0 < T.dist w z := hT.connected.pos_dist_of_ne (Ne.symm hzw)
          by_cases hd1 : T.dist w z = 1
          · simp [Prod.Lex.lt_iff, hd1, show 1 < 2 + (e₀ z).val by omega]
          · simp [Prod.Lex.lt_iff, show 1 < T.dist w z by omega]
        have hltc := (hc_lt_iff x₂ z).mpr hlt
        simp only [oneBasedLabel_def, hz] at hltc
        omega
      simp [oneBasedLabel_def, hc2]
    have hball_w_img : ∀ r : ℕ, 1 ≤ r →
        (T.closedBallFinset w r).image (oneBasedLabel c) =
          Finset.Icc 1 (T.closedBallFinset w r).card := by
      intro r hr
      have hsep : ∀ u ∈ T.closedBallFinset w r, ∀ v ∉ T.closedBallFinset w r,
          oneBasedLabel c u < oneBasedLabel c v := by
        intro u hu v hv
        rw [hT.connected.mem_closedBallFinset_iff] at hu hv
        push Not at hv
        rw [hc_lt_iff]
        have hv1 : v ≠ x₁ := fun h ↦ by
          rw [h, dist_eq_one_iff_adj.mpr hw1] at hv; omega
        have hvw : v ≠ w := fun h ↦ by
          rw [h, SimpleGraph.dist_self] at hv; omega
        have hv2 : v ≠ x₂ := fun h ↦ by
          rw [h, dist_eq_one_iff_adj.mpr hw2] at hv; omega
        dsimp only [key]
        simp only [hv1, hvw, hv2, ↓reduceIte]
        split_ifs with hu1 huw hu2
        · simp [Prod.Lex.lt_iff, show 0 < T.dist w v by omega]
        · simp [Prod.Lex.lt_iff, show 1 < T.dist w v by omega]
        · simp [Prod.Lex.lt_iff, show 1 < T.dist w v by omega]
        · simp [Prod.Lex.lt_iff, show T.dist w u < T.dist w v by omega]
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro k hk
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
        simp only [Finset.mem_Icc]
        refine ⟨(oneBasedLabel_bounds c u).1, ?_⟩
        have hsub_le : Finset.univ.filter (fun z : V ↦ oneBasedLabel c z ≤ oneBasedLabel c u) ⊆
            T.closedBallFinset w r := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          by_contra hz_not
          have hlt := hsep u hu z hz_not
          omega
        have hcard_le :
            (Finset.univ.filter (fun z : V ↦ oneBasedLabel c z ≤ oneBasedLabel c u)).card =
              oneBasedLabel c u := by
          have himg_le :
              (Finset.univ.filter (fun z : V ↦ oneBasedLabel c z ≤ oneBasedLabel c u)).image
                (oneBasedLabel c) = Finset.Icc 1 (oneBasedLabel c u) := by
            ext m
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Icc]
            refine ⟨?_, fun ⟨hm1, hm2⟩ ↦ ?_⟩
            · rintro ⟨z, hz, rfl⟩
              exact ⟨(oneBasedLabel_bounds c z).1, hz⟩
            · have hub := (oneBasedLabel_bounds c u).2
              obtain ⟨z, rfl⟩ := exists_oneBasedLabel_eq c (k := m) hm1 (by omega)
              exact ⟨z, hm2, rfl⟩
          rw [← Finset.card_image_of_injective _ (oneBasedLabel_injective c), himg_le, Nat.card_Icc]
          omega
        calc oneBasedLabel c u
            = (Finset.univ.filter (fun z : V ↦ oneBasedLabel c z ≤ oneBasedLabel c u)).card :=
                hcard_le.symm
          _ ≤ (T.closedBallFinset w r).card := Finset.card_le_card hsub_le
      · rw [Nat.card_Icc, Finset.card_image_of_injective _ (oneBasedLabel_injective c)]
        omega
    have hleaf_ball_one : ∀ {x : V}, T.neighborFinset x = {w} →
        T.closedBallFinset x 1 = {x, w} := by
      intro x hnbx
      ext z
      rw [hT.connected.mem_closedBallFinset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hd ↦ ?_, ?_⟩
      · by_cases hzx : z = x
        · exact Or.inl hzx
        · have hpos : 0 < T.dist x z := hT.connected.pos_dist_of_ne (Ne.symm hzx)
          have hd1 : T.dist x z = 1 := by omega
          rw [dist_eq_one_iff_adj, ← mem_neighborFinset, hnbx, Finset.mem_singleton] at hd1
          exact Or.inr hd1
      · rintro (hz_eq | hz_eq)
        · rw [hz_eq]; simp [SimpleGraph.dist_self]
        · rw [hz_eq]
          have hadj : T.Adj x w := by
            rw [← mem_neighborFinset, hnbx]
            exact Finset.mem_singleton_self w
          rw [dist_eq_one_iff_adj.mpr hadj]
    have hleaf_ball_ge2 : ∀ {x : V}, T.neighborFinset x = {w} → ∀ r : ℕ, 2 ≤ r →
        T.closedBallFinset x r = T.closedBallFinset w (r - 1) := by
      intro x hnbx r hr
      have hadj_xw : T.Adj x w := by
        rw [← mem_neighborFinset, hnbx]
        exact Finset.mem_singleton_self w
      have hdxw : T.dist x w = 1 := dist_eq_one_iff_adj.mpr hadj_xw
      ext z
      rw [hT.connected.mem_closedBallFinset_iff, hT.connected.mem_closedBallFinset_iff]
      refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
      · by_cases hzx : z = x
        · subst hzx
          rw [SimpleGraph.dist_comm, hdxw]
          omega
        · obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x z
          cases p with
          | nil =>
            exact absurd rfl hzx
          | @cons _ u _ hadj q =>
            have hu_w : u = w := by
              rw [← mem_neighborFinset, hnbx, Finset.mem_singleton] at hadj
              exact hadj
            subst hu_w
            have hq_dist := dist_le q
            simp only [Walk.length_cons] at hp
            omega
      · calc T.dist x z ≤ T.dist x w + T.dist w z := hT.connected.dist_triangle
          _ ≤ 1 + (r - 1) := by omega
          _ = r := by omega
    have hM1_ge4 : 4 ≤ (T.closedBallFinset w 1).card := by
      have hsub : insert w (T.neighborFinset w) ⊆ T.closedBallFinset w 1 := by
        intro z hz
        rw [hT.connected.mem_closedBallFinset_iff]
        simp only [Finset.mem_insert, mem_neighborFinset] at hz
        rcases hz with rfl | hadj
        · simp [SimpleGraph.dist_self]
        · rw [dist_eq_one_iff_adj.mpr hadj]
      have hw_not_nb : w ∉ T.neighborFinset w := by
        simp [mem_neighborFinset]
      calc 4 ≤ 1 + T.degree w := by omega
        _ = (insert w (T.neighborFinset w)).card := by
              rw [Finset.card_insert_of_notMem hw_not_nb, card_neighborFinset_eq_degree]; omega
        _ ≤ (T.closedBallFinset w 1).card := Finset.card_le_card hsub
    have hM_ge4 : ∀ s : ℕ, 1 ≤ s → 4 ≤ (T.closedBallFinset w s).card := by
      intro s hs
      have hsub : T.closedBallFinset w 1 ⊆ T.closedBallFinset w s := by
        intro z hz
        rw [hT.connected.mem_closedBallFinset_iff] at hz ⊢
        omega
      exact le_trans hM1_ge4 (Finset.card_le_card hsub)
    have hw_cons : w ∈ consistentSet T c := by
      rw [mem_consistentSet, lemma_ball hT.connected c w]
      intro r x y hx hy
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [hT.connected.mem_closedBallFinset_iff] at hx hy
        push Not at hy
        have hxw : x = w := by
          by_contra hne
          have hpos : 0 < T.dist w x := hT.connected.pos_dist_of_ne (Ne.symm hne)
          omega
        subst hxw
        simp [labelDist_self]
      · have himg := hball_w_img r hr
        have hMr := hM_ge4 r hr
        have hxb : 1 ≤ oneBasedLabel c x ∧
            oneBasedLabel c x ≤ (T.closedBallFinset w r).card := by
          have hm : oneBasedLabel c x ∈ Finset.Icc 1 (T.closedBallFinset w r).card :=
            himg ▸ Finset.mem_image_of_mem _ hx
          exact Finset.mem_Icc.mp hm
        have hy_out : (T.closedBallFinset w r).card < oneBasedLabel c y := by
          by_contra hle
          push Not at hle
          have hm : oneBasedLabel c y ∈ (T.closedBallFinset w r).image (oneBasedLabel c) := by
            rw [himg, Finset.mem_Icc]
            exact ⟨(oneBasedLabel_bounds c y).1, hle⟩
          obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hm
          exact hy (oneBasedLabel_injective c hzy ▸ hz)
        simp only [labelDist_def]
        rw [hw_lbl]
        omega
    have hx1_cons : x₁ ∈ consistentSet T c := by
      rw [mem_consistentSet, lemma_ball hT.connected c x₁]
      intro r x y hx hy
      rcases r with _ | _ | r
      · rw [hT.connected.mem_closedBallFinset_iff] at hx
        have hxx1 : x = x₁ := by
          by_contra hne
          have hpos : 0 < T.dist x₁ x := hT.connected.pos_dist_of_ne (Ne.symm hne)
          omega
        subst hxx1
        simp [labelDist_self]
      · rw [hleaf_ball_one hnb1] at hx hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        push Not at hy
        have hylbl : 3 ≤ oneBasedLabel c y := by
          have hb := (oneBasedLabel_bounds c y).1
          have h1 := (oneBasedLabel_injective c).ne hy.1
          have h2 := (oneBasedLabel_injective c).ne hy.2
          rw [hx1_lbl] at h1
          rw [hw_lbl] at h2
          omega
        rcases hx with rfl | rfl
        · simp only [labelDist_def]; rw [hx1_lbl]; omega
        · simp only [labelDist_def]; rw [hx1_lbl, hw_lbl]; omega
      · rw [hleaf_ball_ge2 hnb1 (r + 2) (by omega)] at hx hy
        have himg := hball_w_img (r + 2 - 1) (by omega)
        have hxb : 1 ≤ oneBasedLabel c x ∧
            oneBasedLabel c x ≤ (T.closedBallFinset w (r + 2 - 1)).card := by
          have hm : oneBasedLabel c x ∈ Finset.Icc 1 (T.closedBallFinset w (r + 2 - 1)).card :=
            himg ▸ Finset.mem_image_of_mem _ hx
          exact Finset.mem_Icc.mp hm
        have hy_out : (T.closedBallFinset w (r + 2 - 1)).card < oneBasedLabel c y := by
          by_contra hle
          push Not at hle
          have hm : oneBasedLabel c y ∈
              (T.closedBallFinset w (r + 2 - 1)).image (oneBasedLabel c) := by
            rw [himg, Finset.mem_Icc]
            exact ⟨(oneBasedLabel_bounds c y).1, hle⟩
          obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hm
          exact hy (oneBasedLabel_injective c hzy ▸ hz)
        simp only [labelDist_def]
        rw [hx1_lbl]
        omega
    have hx2_cons : x₂ ∈ consistentSet T c := by
      rw [mem_consistentSet, lemma_ball hT.connected c x₂]
      intro r x y hx hy
      rcases r with _ | _ | r
      · rw [hT.connected.mem_closedBallFinset_iff] at hx
        have hxx2 : x = x₂ := by
          by_contra hne
          have hpos : 0 < T.dist x₂ x := hT.connected.pos_dist_of_ne (Ne.symm hne)
          omega
        subst hxx2
        simp [labelDist_self]
      · rw [hleaf_ball_one hnb2] at hx hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        push Not at hy
        have hylbl : oneBasedLabel c y = 1 ∨ 4 ≤ oneBasedLabel c y := by
          have hb := (oneBasedLabel_bounds c y).1
          have h1 := (oneBasedLabel_injective c).ne hy.1
          have h2 := (oneBasedLabel_injective c).ne hy.2
          rw [hx2_lbl] at h1
          rw [hw_lbl] at h2
          omega
        rcases hx with rfl | rfl
        · simp only [labelDist_def]; rw [hx2_lbl]; rcases hylbl with hy1 | hy4 <;> omega
        · simp only [labelDist_def]; rw [hx2_lbl, hw_lbl]; rcases hylbl with hy1 | hy4 <;> omega
      · rw [hleaf_ball_ge2 hnb2 (r + 2) (by omega)] at hx hy
        have himg := hball_w_img (r + 2 - 1) (by omega)
        have hMr := hM_ge4 (r + 2 - 1) (by omega)
        have hxb : 1 ≤ oneBasedLabel c x ∧
            oneBasedLabel c x ≤ (T.closedBallFinset w (r + 2 - 1)).card := by
          have hm : oneBasedLabel c x ∈ Finset.Icc 1 (T.closedBallFinset w (r + 2 - 1)).card :=
            himg ▸ Finset.mem_image_of_mem _ hx
          exact Finset.mem_Icc.mp hm
        have hy_out : (T.closedBallFinset w (r + 2 - 1)).card < oneBasedLabel c y := by
          by_contra hle
          push Not at hle
          have hm : oneBasedLabel c y ∈
              (T.closedBallFinset w (r + 2 - 1)).image (oneBasedLabel c) := by
            rw [himg, Finset.mem_Icc]
            exact ⟨(oneBasedLabel_bounds c y).1, hle⟩
          obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hm
          exact hy (oneBasedLabel_injective c hzy ▸ hz)
        simp only [labelDist_def]
        rw [hx2_lbl]
        omega
    have hsub3 : ({x₁, w, x₂} : Finset V) ⊆ consistentSet T c := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hx1_cons
      · exact hw_cons
      · exact hx2_cons
    have hcard3 : ({x₁, w, x₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hx2w.symm]
      simp [hx12, hx1w]
    calc 3 = ({x₁, w, x₂} : Finset V).card := hcard3.symm
      _ ≤ (consistentSet T c).card := Finset.card_le_card hsub3
      _ ≤ listDistanceConsistency T := le_listDistanceConsistency_of_card c le_rfl

end TwoLeavesLowerBound

end Papers.arxiv_2609_03803
