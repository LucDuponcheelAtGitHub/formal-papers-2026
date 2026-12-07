module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenqian Zhang, "Some lemmas on spectral
   radius of graphs: including an application", arXiv:2601.00621 (v3),
   https://arxiv.org/abs/2601.00621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00621.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Papers.arxiv_2601_00621.PlanarBridgeSurgery
import Papers.arxiv_2601_00621.PlanarCycleSurgery
import Papers.arxiv_2601_00621.PlanarJoinForest

/-!
# Claim 6 Edge Addition ($G_3$) and Extremal Planar Family Membership

This module proves that adding the edge between the two dominating vertices preserves
`IsCycleFreePlanar ℓ` (Claim 6 of Lemma `\label{spanning}`), and establishes that $K_{2,n-2}$,
`extremalGraphSmall n ℓ`, and `extremalGraphLarge n ℓ` belong to $\mathcal{G}_{n,\ell}$ for
Section 4 of Wenqian Zhang's *Some lemmas on spectral radius of graphs: including an application*
(`arXiv:2601.00621v3`).

## Main declarations

- `Papers.«arxiv-2601.00621».sup_dom_edge_isCycleFreePlanar`: Claim 6 surgical graph $G_3$
  satisfies `IsCycleFreePlanar ℓ`.
- `Papers.«arxiv-2601.00621».isCycleFreePlanar_completeBipartiteGraph_fin2`: $K_{2,m} \in
  \mathcal{G}_{m+2,\ell}$ for $\ell \ge 5$.
- `Papers.«arxiv-2601.00621».isCycleFreePlanar_extremalGraphSmall`,
  `Papers.«arxiv-2601.00621».isCycleFreePlanar_extremalGraphLarge`: membership of the Case (i) and
  Case (ii) extremal candidate graphs in $\mathcal{G}_{n,\ell}$.

## Source correspondence

Corresponds to Section 4 of `Lemmas_on_spectral_radius.tex`
(`arXiv:2601.00621v3`):
- Lines 475–477 (`\label{spanning}`): $K_{2,n-2} \in \mathcal{G}_{n,\ell}$.
- Lines 596–609 (`\label{spanning}`): Claim 6 edge addition $G_3 = G + u' u''$.
- Lines 138–144, 627–672 (`\label{cycle-planar}`): membership of `extremalGraphSmall` and
  `extremalGraphLarge` in $\mathcal{G}_{n,\ell}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_00621

open SimpleGraph Finset

private lemma fin2_cases' (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨val, hlt⟩
  rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]

private def buildDomOnePathCycle {V : Type*} {G : SimpleGraph V} {u' u'' : V} {ℓ : ℕ}
    (hℓ : 5 ≤ ℓ) (hu : u' ≠ u'') (w : ℕ → V)
    (hw_inj : ∀ i j, i < ℓ - 2 → j < ℓ - 2 → w i = w j → i = j)
    (hw_ne' : ∀ i, i < ℓ - 2 → w i ≠ u') (hw_ne'' : ∀ i, i < ℓ - 2 → w i ≠ u'')
    (hw_adj : ∀ i, i + 1 < ℓ - 2 → G.Adj (w i) (w (i + 1)))
    (hw_dom : ∀ i, i < ℓ - 2 → G.Adj u' (w i) ∧ G.Adj u'' (w i)) :
    Copy (cycleGraph ℓ) G := by
  let ψ : ℕ → V := fun r ↦
    if r = 0 then u' else if r ≤ ℓ - 3 then w (r - 1) else if r = ℓ - 2 then u'' else w (ℓ - 3)
  have hψ_0 : ψ 0 = u' := by simp [ψ]
  have hψ_mid : ∀ r, 1 ≤ r → r ≤ ℓ - 3 → ψ r = w (r - 1) := fun r h1 h2 ↦ by
    dsimp only [ψ]; split_ifs <;> first | omega | rfl
  have hψ_u2 : ψ (ℓ - 2) = u'' := by
    dsimp only [ψ]; split_ifs <;> first | omega | rfl
  have hψ_last : ψ (ℓ - 1) = w (ℓ - 3) := by
    dsimp only [ψ]; split_ifs <;> first | omega | rfl
  have hψ_cases : ∀ r, r < ℓ →
      (r = 0 ∧ ψ r = u') ∨ (1 ≤ r ∧ r ≤ ℓ - 3 ∧ ψ r = w (r - 1)) ∨
      (r = ℓ - 2 ∧ ψ r = u'') ∨ (r = ℓ - 1 ∧ ψ r = w (ℓ - 3)) := fun r hr ↦ by
    by_cases h0 : r = 0
    · exact Or.inl ⟨h0, h0 ▸ hψ_0⟩
    · by_cases h1 : r ≤ ℓ - 3
      · exact Or.inr (Or.inl ⟨by omega, h1, hψ_mid r (by omega) h1⟩)
      · by_cases h2 : r = ℓ - 2
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h2 ▸ hψ_u2⟩))
        · have h3 : r = ℓ - 1 := by omega
          exact Or.inr (Or.inr (Or.inr ⟨h3, h3 ▸ hψ_last⟩))
  have hψ_inj : ∀ {x y : Fin ℓ}, ψ x.val = ψ y.val → x = y := fun {x y} hxy ↦ by
    rcases hψ_cases x.val x.isLt with ⟨hx0, hfx⟩ | ⟨_, hxl, hfx⟩ | ⟨hx2, hfx⟩ | ⟨hx1, hfx⟩ <;>
    rcases hψ_cases y.val y.isLt with ⟨hy0, hfy⟩ | ⟨_, hyl, hfy⟩ | ⟨hy2, hfy⟩ | ⟨hy1, hfy⟩
    all_goals rw [hfx, hfy] at hxy
    · exact Fin.ext (hx0.trans hy0.symm)
    · exact absurd hxy.symm (hw_ne' _ (by omega))
    · exact absurd hxy hu
    · exact absurd hxy.symm (hw_ne' _ (by omega))
    · exact absurd hxy (hw_ne' _ (by omega))
    · exact Fin.ext (by have := hw_inj _ _ (by omega) (by omega) hxy; omega)
    · exact absurd hxy (hw_ne'' _ (by omega))
    · have := hw_inj _ _ (by omega) (by omega) hxy; exact Fin.ext (by omega)
    · exact absurd hxy hu.symm
    · exact absurd hxy.symm (hw_ne'' _ (by omega))
    · exact Fin.ext (hx2.trans hy2.symm)
    · exact absurd hxy.symm (hw_ne'' _ (by omega))
    · exact absurd hxy (hw_ne' _ (by omega))
    · have := hw_inj _ _ (by omega) (by omega) hxy; exact Fin.ext (by omega)
    · exact absurd hxy (hw_ne'' _ (by omega))
    · exact Fin.ext (hx1.trans hy1.symm)
  have hstep : ∀ r, r + 1 < ℓ → G.Adj (ψ r) (ψ (r + 1)) := fun r hr ↦ by
    by_cases hr0 : r = 0
    · rw [hr0, hψ_0, hψ_mid 1 le_rfl (by omega)]
      exact (hw_dom 0 (by omega)).1
    · by_cases hr1 : r + 1 ≤ ℓ - 3
      · rw [hψ_mid r (by omega) (by omega), hψ_mid (r + 1) (by omega) hr1,
          show r + 1 - 1 = (r - 1) + 1 by omega]
        exact hw_adj (r - 1) (by omega)
      · by_cases hr2 : r = ℓ - 3
        · rw [hr2, hψ_mid (ℓ - 3) (by omega) le_rfl, show (ℓ - 3) + 1 = ℓ - 2 by omega, hψ_u2]
          exact (hw_dom (ℓ - 3 - 1) (by omega)).2.symm
        · have hreq : r = ℓ - 2 := by omega
          rw [hreq, hψ_u2, show (ℓ - 2) + 1 = ℓ - 1 by omega, hψ_last]
          exact (hw_dom (ℓ - 3) (by omega)).2
  have hwrap : G.Adj (ψ (ℓ - 1)) (ψ 0) := by
    rw [hψ_last, hψ_0]
    exact (hw_dom (ℓ - 3) (by omega)).1.symm
  exact
    { toHom :=
        { toFun := fun x ↦ ψ x.val
          map_rel' := fun {x y} hadj ↦ by
            rcases cycleGraph_adj_step_succ (by omega : 3 ≤ ℓ) hadj with
              (hy | ⟨hx, hy⟩) | (hx | ⟨hy, hx⟩)
            · rw [hy]; exact hstep x.val (by omega)
            · rw [hx, hy]; exact hwrap
            · rw [hx]; exact (hstep y.val (by omega)).symm
            · rw [hy, hx]; exact hwrap.symm }
      injective' := fun _ _ h ↦ hψ_inj h }

/-- Claim 6 surgical lemma from Lemma `\label{spanning}`: if `G` is a $C_\ell$-free planar graph
on `n ≥ 6` vertices (`5 ≤ ℓ ≤ n`) in which two distinct vertices `u' ≠ u''` are both adjacent
to every remaining vertex (`S = ∅`), then adding the edge `s(u', u'')` yields a graph `G₃` that
still satisfies `IsCycleFreePlanar ℓ`. -/
theorem sup_dom_edge_isCycleFreePlanar {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u' u'' : V} {ℓ : ℕ} (hn : 6 ≤ Fintype.card V) (hℓ : 5 ≤ ℓ) (hℓn : ℓ ≤ Fintype.card V)
    (hu : u' ≠ u'')
    (hdom : ∀ v : V, v ≠ u' → v ≠ u'' → G.Adj u' v ∧ G.Adj u'' v)
    (hG : IsCycleFreePlanar ℓ G) :
    IsCycleFreePlanar ℓ (G ⊔ fromEdgeSet {s(u', u'')}) := by
  classical
  by_cases hadj : G.Adj u' u''
  · have heq : G ⊔ fromEdgeSet {s(u', u'')} = G := by
      ext a b
      rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨?_, Or.inl⟩
      rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact h
      · exact hadj
      · exact hadj.symm
    rwa [heq]
  obtain ⟨hG_pl, hG_fr⟩ := isCycleFreePlanar_iff.mp hG
  let R : Set V := ({u', u''}ᶜ : Set V)
  have hR_dom : ∀ v ∈ R, G.Adj u' v ∧ G.Adj u'' v := fun v hv ↦ by
    simp only [R, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    exact hdom v hv.1 hv.2
  have hR_card : Fintype.card R = Fintype.card V - 2 := by
    have hcompl := Fintype.card_compl_set ({u', u''} : Set V)
    change Fintype.card R = Fintype.card V - Fintype.card ↥({u', u''} : Set V) at hcompl
    rw [hcompl]; simp [Finset.card_pair hu]
  have hdegR : ∀ x : R, (G.induce R).degree x ≤ 2 := degree_induce_common_le_two hG_pl hu hR_dom
  have hacycR : (G.induce R).IsAcyclic := by
    intro x₀ p hp
    have hall_supp : ∀ z : R, z ∈ p.support := fun z ↦ by
      by_contra hz
      have hacyc3 := isAcyclic_induce_common_sdiff_singleton hG_pl hu (hR_dom z.1 z.2)
      have hp_sub : ∀ w ∈ p.support, w.1 ∈ {v : V | G.Adj u' v ∧ G.Adj u'' v} \ {z.1} := fun w hw ↦
        ⟨hR_dom w.1 w.2, fun hweq ↦ hz (Subtype.ext hweq ▸ hw)⟩
      have hlen3 : 3 ≤ p.length := hp.three_le_length
      have hlast : (G.induce ({v : V | G.Adj u' v ∧ G.Adj u'' v} \ {z.1})).Adj
          ⟨(p.getVert (p.length - 1)).1, hp_sub _ (p.getVert_mem_support _)⟩
          ⟨(p.getVert 0).1, hp_sub _ (p.getVert_mem_support _)⟩ := by
        simpa [Walk.getVert_zero, Walk.penultimate] using p.adj_penultimate hp.not_nil
      let fCyc : Copy (cycleGraph p.length)
          (G.induce ({v : V | G.Adj u' v ∧ G.Adj u'' v} \ {z.1})) :=
        { toHom :=
            { toFun := fun i ↦ ⟨(p.getVert i.val).1, hp_sub _ (p.getVert_mem_support i.val)⟩
              map_rel' := fun {i j} hij ↦ by
                rcases cycleGraph_adj_step_succ hlen3 hij with (hj | ⟨hi, hj⟩) | (hi | ⟨hj, hi⟩)
                · rw [hj]; exact p.adj_getVert_succ (by omega)
                · exact show G.Adj (p.getVert i.val).1 (p.getVert j.val).1 by
                    rw [hi, hj]; exact hlast
                · rw [hi]; exact (p.adj_getVert_succ (by omega)).symm
                · exact show G.Adj (p.getVert i.val).1 (p.getVert j.val).1 by
                    rw [hi, hj]; exact hlast.symm }
          injective' := fun i j hij ↦ Fin.ext (hp.getVert_injOn' (by simp; omega)
            (by simp; omega)
            (Subtype.ext (congrArg (fun u : ↥({v : V | G.Adj u' v ∧ G.Adj u'' v} \ {z.1}) ↦ u.1)
              hij))) }
      exact (isAcyclic_iff_free_cycleGraph.mp hacyc3 p.length hlen3) ⟨fCyc⟩
    have hlen_ge : Fintype.card R ≤ p.length := by
      have hsub : (Finset.univ : Finset R) ⊆ p.support.tail.toFinset := fun z _ ↦ by
        rw [List.mem_toFinset]; have hz := hall_supp z
        cases p with
        | nil => exact absurd Walk.Nil.nil hp.not_nil
        | cons _ rest =>
          simp only [Walk.support_cons, List.tail_cons] at hz ⊢
          rcases List.mem_cons.mp hz with rfl | hrest
          · exact rest.end_mem_support
          · exact hrest
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, List.toFinset_card_of_nodup hp.support_nodup] at hcard
      have := p.length_support; simp only [List.length_tail] at hcard; omega
    rw [hR_card] at hlen_ge
    exact hG_fr ⟨buildDomOnePathCycle hℓ hu (fun i ↦ (p.getVert i).1)
      (fun i j hi hj h ↦ hp.getVert_injOn' (by simp; omega) (by simp; omega) (Subtype.ext h))
      (fun i _ h ↦ (hR_dom _ (p.getVert i).2).1.ne h.symm)
      (fun i _ h ↦ (hR_dom _ (p.getVert i).2).2.ne h.symm)
      (fun i hi ↦ p.adj_getVert_succ (by omega))
      (fun i _ ↦ hR_dom _ (p.getVert i).2)⟩
  obtain ⟨t, m, eR, hanti, hpos, hsum⟩ :=
    exists_iso_disjointPaths_of_isAcyclic_degree_le_two (G.induce R) hacycR hdegR
  have hsum_eq : ∑ i : Fin t, m i = Fintype.card V - 2 := hsum.trans hR_card
  let G₃ := G ⊔ fromEdgeSet {s(u', u'')}
  have hadj₃ : G₃.Adj u' u'' := by rw [sup_adj, fromEdgeSet_adj]; exact Or.inr ⟨rfl, hu⟩
  have hdom₃ : ∀ v : V, v ≠ u' → v ≠ u'' → G₃.Adj u' v ∧ G₃.Adj u'' v := fun v h1 h2 ↦
    ⟨by rw [sup_adj]; exact Or.inl (hdom v h1 h2).1,
     by rw [sup_adj]; exact Or.inl (hdom v h1 h2).2⟩
  have hind₃_eq : G₃.induce R = G.induce R := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [R, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb
    change G₃.Adj a b ↔ G.Adj a b
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    exact ⟨fun h ↦ by
      rcases h with h | ⟨⟨rfl, _⟩ | ⟨_, rfl⟩, _⟩
      · exact h
      · exact absurd rfl ha.1
      · exact absurd rfl hb.1, Or.inl⟩
  let eG₃ : G₃ ≃g joinK2 (disjointPaths m) :=
    (isoJoinK2InduceCompl G₃ hadj₃ hdom₃).trans (isoJoinK2 (hind₃_eq ▸ eR))
  have heu' : eG₃ u' = Sum.inl 0 := by dsimp [eG₃]; simp
  have heu'' : eG₃ u'' = Sum.inl 1 := by dsimp [eG₃]; simp
  have hback_adj : ∀ {x y : Fin 2 ⊕ (Σ i : Fin t, Fin (m i))},
      (joinK2 (disjointPaths m)).Adj x y → s(x, y) ≠ s(Sum.inl 0, Sum.inl 1) →
      G.Adj (eG₃.symm x) (eG₃.symm y) := by
    intro x y hadj hne_top
    have hadj₃' : G₃.Adj (eG₃.symm x) (eG₃.symm y) := eG₃.symm.map_rel_iff.mpr hadj
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff] at hadj₃'
    rcases hadj₃' with hGadj | ⟨hsym, _⟩
    · exact hGadj
    · exfalso; apply hne_top
      rcases Sym2.eq_iff.mp hsym with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
      · rw [show x = Sum.inl 0 by rw [← heu', ← hx', eG₃.apply_symm_apply],
          show y = Sum.inl 1 by rw [← heu'', ← hy', eG₃.apply_symm_apply]]
      · rw [show x = Sum.inl 1 by rw [← heu'', ← hx', eG₃.apply_symm_apply],
          show y = Sum.inl 0 by rw [← heu', ← hy', eG₃.apply_symm_apply], Sym2.eq_swap]
  have ht2 : 2 ≤ t := by
    by_contra ht_lt
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · simp at hsum_eq; omega
    · have hm0 : m 0 = Fintype.card V - 2 := by simpa using hsum_eq
      let w : ℕ → V := fun i ↦ if hi : i < ℓ - 2 then eG₃.symm (Sum.inr ⟨0, ⟨i, by omega⟩⟩)
        else u'
      have hw_val : ∀ (i : ℕ) (hi : i < ℓ - 2),
          w i = eG₃.symm (Sum.inr ⟨0, ⟨i, by omega⟩⟩) := fun i hi ↦ by
        dsimp only [w]; split_ifs; rfl
      have hw_ne' : ∀ i, i < ℓ - 2 → w i ≠ u' := fun i hi h ↦ by
        rw [hw_val i hi] at h
        have heq := eG₃.symm.injective (h.trans (eG₃.symm_apply_apply u').symm)
        rw [heu'] at heq; cases heq
      have hw_ne'' : ∀ i, i < ℓ - 2 → w i ≠ u'' := fun i hi h ↦ by
        rw [hw_val i hi] at h
        have heq := eG₃.symm.injective (h.trans (eG₃.symm_apply_apply u'').symm)
        rw [heu''] at heq; cases heq
      exact hG_fr ⟨buildDomOnePathCycle hℓ hu w
        (fun i j hi hj heq ↦ by
          rw [hw_val i hi, hw_val j hj] at heq
          exact Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj
            (eG₃.symm.injective heq))).2))
        hw_ne' hw_ne''
        (fun i hi ↦ by
          rw [hw_val i (by omega), hw_val (i + 1) hi]
          exact hback_adj (joinK2_adj_inr.mpr (disjointPaths_adj_mk_same.mpr
            (pathGraph_adj.mpr (Or.inl rfl)))) (by simp))
        (fun i hi ↦ hdom (w i) (hw_ne' i hi) (hw_ne'' i hi))⟩
  have hm01_le : m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + 3 ≤ ℓ := by
    by_contra hgt
    let a := min (m ⟨0, by omega⟩) (ℓ - 3)
    have ha_le : a ≤ ℓ - 3 := Nat.min_le_right _ _
    let b := ℓ - 2 - a
    have ha1 : 1 ≤ a := by have := hpos ⟨0, by omega⟩; exact le_min this (by omega)
    have hb1 : 1 ≤ b := by omega
    have hb_le : b ≤ m ⟨1, by omega⟩ := by
      rcases min_choice (m ⟨0, by omega⟩) (ℓ - 3) with ha_eq | ha_eq <;>
        have := hpos ⟨1, by omega⟩ <;> omega
    let fJoin := buildTwoPathCycleCopy (ℓ := ℓ) ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) a b
      ha1 (Nat.min_le_left _ _) hb1 hb_le (by omega)
    let fG : Copy (cycleGraph ℓ) G :=
      { toHom :=
          { toFun := fun x ↦ eG₃.symm (fJoin x)
            map_rel' := fun hadj ↦ hback_adj (fJoin.toHom.map_adj hadj)
              (buildTwoPathCycleCopy_ne_top_edge (by simp) ha1 (Nat.min_le_left _ _)
                hb1 hb_le (by omega) hadj) }
        injective' := eG₃.symm.injective.comp fJoin.injective }
    exact hG_fr ⟨fG⟩
  exact (Iso.isCycleFreePlanar_iff eG₃).mpr
    (isCycleFreePlanar_iff.mpr ⟨isTopologicallyPlanar_joinK2_disjointPaths m,
      (joinK2_disjointPaths_cycleGraph_free_iff ht2 hanti hpos (by omega)).mpr hm01_le⟩)

/-- For `ℓ ≥ 5` and any `m : ℕ`, the complete bipartite graph $K_{2,m}$
(`completeBipartiteGraph (Fin 2) (Fin m)`) belongs to `IsCycleFreePlanar ℓ`. -/
theorem isCycleFreePlanar_completeBipartiteGraph_fin2 {m ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    IsCycleFreePlanar ℓ (completeBipartiteGraph (Fin 2) (Fin m)) := by
  refine isCycleFreePlanar_iff.mpr ⟨isTopologicallyPlanar_completeBipartiteGraph_fin2 m, ?_⟩
  rintro ⟨f⟩
  let LeftSet : Finset (Fin ℓ) := Finset.univ.filter fun x ↦ ∃ a : Fin 2, f x = Sum.inl a
  have hLeft_le : LeftSet.card ≤ 2 := by
    let φ : LeftSet → Fin 2 := fun x ↦ Classical.choose (Finset.mem_filter.mp x.2).2
    have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦ by
      have h1 := Classical.choose_spec (Finset.mem_filter.mp x₁.2).2
      have h2 := Classical.choose_spec (Finset.mem_filter.mp x₂.2).2
      have heq : φ x₁ = φ x₂ := h
      dsimp only [φ] at heq
      exact Subtype.ext (f.injective (h1.trans (by rw [heq]; exact h2.symm)))
    simpa using Fintype.card_le_of_injective φ hφ_inj
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, ℓ = d + 3 := ⟨ℓ - 3, by omega⟩
  let shiftEmb : Fin (d + 3) ↪ Fin (d + 3) :=
    ⟨fun u ↦ u - 1, fun u₁ u₂ h ↦ sub_left_inj.mp h⟩
  have huniv : (Finset.univ : Finset (Fin (d + 3))) ⊆ LeftSet ∪ LeftSet.map shiftEmb := by
    intro x _; rw [Finset.mem_union, Finset.mem_map]
    have hadj := f.toHom.map_adj (show (cycleGraph (d + 3)).Adj x (x + 1) by simp [cycleGraph_adj])
    rcases hfx : f x with a | _ <;> rcases hfy : f (x + 1) with b | _
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hfx⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hfx⟩)
    · exact Or.inr ⟨x + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hfy⟩,
        by change (x + 1) - 1 = x; exact add_sub_cancel_right x 1⟩
    · change (completeBipartiteGraph (Fin 2) (Fin m)).Adj (f x) (f (x + 1)) at hadj
      rw [hfx, hfy] at hadj; simp at hadj
  have hcard := (Finset.card_le_card huniv).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_map] at hcard; omega

private lemma sigma_fin_eq {n : ℕ} {K : Fin n → ℕ} {i j : Fin n} (hi : i = j)
    {a : Fin (K i)} {b : Fin (K j)} (hab : a.val = b.val) :
    (⟨i, a⟩ : Σ k, Fin (K k)) = ⟨j, b⟩ := by
  subst hi; exact congrArg (Sigma.mk i) (Fin.ext hab)

private lemma disjointPaths_adj_iff {t : ℕ} {K : Fin t → ℕ} {i j : Fin t}
    {a : Fin (K i)} {b : Fin (K j)} :
    (disjointPaths K).Adj ⟨i, a⟩ ⟨j, b⟩ ↔
      i.val = j.val ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
  rw [disjointPaths_adj]
  constructor
  · rintro ⟨hij, hp⟩
    have hi : i = j := hij
    subst hi
    exact ⟨rfl, pathGraph_adj.mp hp⟩
  · rintro ⟨hval, hp⟩
    have hi : i = j := Fin.ext hval
    subst hi
    exact ⟨rfl, pathGraph_adj.mpr hp⟩

/-- Path-length tuple `[c, f, ..., f, b]` of length `1 + t + 1` matching
`(pathGraph c ⊕g copyPath t f) ⊕g pathGraph b`. -/
def kSmallPos (c t f b : ℕ) : Fin (1 + t + 1) → ℕ := fun j ↦
  if j.val = 0 then c else if j.val ≤ t then f else b

/-- Path-length tuple `[c, f, ..., f]` of length `1 + t` matching
`(pathGraph c ⊕g copyPath t f) ⊕g pathGraph 0`. -/
def kSmallZero (c t f : ℕ) : Fin (1 + t) → ℕ := fun j ↦
  if j.val = 0 then c else f

/-- Graph isomorphism identifying `(pathGraph c ⊕g copyPath t f) ⊕g pathGraph b` with
`disjointPaths (kSmallPos c t f b)`. -/
def isoPathSumCopyPathPathPos (c t f b : ℕ) :
    ((pathGraph c ⊕g copyPath t f) ⊕g pathGraph b) ≃g disjointPaths (kSmallPos c t f b) := by
  have hk0 : kSmallPos c t f b ⟨0, by omega⟩ = c := by simp [kSmallPos]
  have hk_mid : ∀ i : Fin t, kSmallPos c t f b ⟨i.val + 1, by omega⟩ = f := fun i ↦ by
    have := i.isLt; simp [kSmallPos, show i.val + 1 ≤ t by omega]
  have hk_last : kSmallPos c t f b ⟨1 + t, by omega⟩ = b := by
    simp [kSmallPos, show ¬ 1 + t ≤ t by omega]
  let toF : (Fin c ⊕ (Σ _ : Fin t, Fin f)) ⊕ Fin b → Σ j, Fin (kSmallPos c t f b j)
    | Sum.inl (Sum.inl x) => ⟨⟨0, by omega⟩, ⟨x.val, lt_of_lt_of_eq x.isLt hk0.symm⟩⟩
    | Sum.inl (Sum.inr ⟨i, y⟩) =>
        ⟨⟨i.val + 1, by omega⟩, ⟨y.val, lt_of_lt_of_eq y.isLt (hk_mid i).symm⟩⟩
    | Sum.inr z => ⟨⟨1 + t, by omega⟩, ⟨z.val, lt_of_lt_of_eq z.isLt hk_last.symm⟩⟩
  let invF : (Σ j, Fin (kSmallPos c t f b j)) → (Fin c ⊕ (Σ _ : Fin t, Fin f)) ⊕ Fin b :=
    fun p ↦
      if h0 : p.1.val = 0 then
        Sum.inl (Sum.inl ⟨p.2.val, by simpa [kSmallPos, h0] using p.2.isLt⟩)
      else if h1 : p.1.val ≤ t then
        Sum.inl (Sum.inr ⟨⟨p.1.val - 1, by omega⟩,
          ⟨p.2.val, by simpa [kSmallPos, h0, h1] using p.2.isLt⟩⟩)
      else Sum.inr ⟨p.2.val, by simpa [kSmallPos, h0, h1] using p.2.isLt⟩
  have hleft : Function.LeftInverse invF toF := by
    rintro ((x | ⟨i, y⟩) | z)
    · dsimp only [toF, invF]
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
    · have hi := i.isLt
      dsimp only [toF, invF]
      have h0 : ¬ (⟨i.val + 1, by omega⟩ : Fin (1 + t + 1)).val = 0 := by dsimp; omega
      have h1 : (⟨i.val + 1, by omega⟩ : Fin (1 + t + 1)).val ≤ t := by dsimp; omega
      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
      simp
    · dsimp only [toF, invF]
      have h0 : ¬ (⟨1 + t, by omega⟩ : Fin (1 + t + 1)).val = 0 := by dsimp; omega
      have h1 : ¬ (⟨1 + t, by omega⟩ : Fin (1 + t + 1)).val ≤ t := by dsimp; omega
      rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1)]
  have hright : Function.RightInverse invF toF := by
    rintro ⟨j, w⟩
    have hj := j.isLt
    dsimp only [invF]
    by_cases h0 : j.val = 0
    · rw [dite_eq_left_of_eq_true (eq_true h0)]
      dsimp only [toF]
      exact sigma_fin_eq (Fin.ext h0.symm) rfl
    · by_cases h1 : j.val ≤ t
      · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h1)]
        dsimp only [toF]
        exact sigma_fin_eq (Fin.ext (by dsimp; omega)) rfl
      · rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1)]
        dsimp only [toF]
        exact sigma_fin_eq (Fin.ext (by dsimp; omega)) rfl
  have hmap : ∀ u v, (disjointPaths (kSmallPos c t f b)).Adj (toF u) (toF v) ↔
      ((pathGraph c ⊕g copyPath t f) ⊕g pathGraph b).Adj u v := by
    rintro ((x₁ | ⟨i₁, y₁⟩) | z₁) ((x₂ | ⟨i₂, y₂⟩) | z₂)
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      simp only [sum_adj, pathGraph_adj]
      simp
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by change 0 = i₂.val + 1 at h; omega,
        fun h ↦ by simp only [sum_adj] at h⟩
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by change 0 = 1 + t at h; omega,
        fun h ↦ by simp only [sum_adj] at h⟩
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by change i₁.val + 1 = 0 at h; omega,
        fun h ↦ by simp only [sum_adj] at h⟩
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      simp only [sum_adj, copyPath_def, disjointPaths_adj_iff]
      exact ⟨fun ⟨hi, hp⟩ ↦ ⟨by change i₁.val + 1 = i₂.val + 1 at hi; omega, hp⟩,
        fun ⟨hi, hp⟩ ↦ ⟨by omega, hp⟩⟩
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      have := i₁.isLt
      exact ⟨fun ⟨h, _⟩ ↦ by change i₁.val + 1 = 1 + t at h; omega,
        fun h ↦ by simp only [sum_adj] at h⟩
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by change 1 + t = 0 at h; omega,
        fun h ↦ by simp only [sum_adj] at h⟩
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      have := i₂.isLt
      exact ⟨fun ⟨h, _⟩ ↦ by change 1 + t = i₂.val + 1 at h; omega,
        fun h ↦ by simp only [sum_adj] at h⟩
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      simp only [sum_adj, pathGraph_adj]
      simp
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := @fun u v ↦ hmap u v }

/-- Graph isomorphism identifying `(pathGraph c ⊕g copyPath t f) ⊕g pathGraph 0` with
`disjointPaths (kSmallZero c t f)`. -/
def isoPathSumCopyPathPathZero (c t f : ℕ) :
    ((pathGraph c ⊕g copyPath t f) ⊕g pathGraph 0) ≃g disjointPaths (kSmallZero c t f) := by
  have hk0 : kSmallZero c t f ⟨0, by omega⟩ = c := by simp [kSmallZero]
  have hk_mid : ∀ i : Fin t, kSmallZero c t f ⟨i.val + 1, by omega⟩ = f := fun i ↦ by
    have := i.isLt; simp [kSmallZero]
  let toF : (Fin c ⊕ (Σ _ : Fin t, Fin f)) ⊕ Fin 0 → Σ j, Fin (kSmallZero c t f j)
    | Sum.inl (Sum.inl x) => ⟨⟨0, by omega⟩, ⟨x.val, lt_of_lt_of_eq x.isLt hk0.symm⟩⟩
    | Sum.inl (Sum.inr ⟨i, y⟩) =>
        ⟨⟨i.val + 1, by omega⟩, ⟨y.val, lt_of_lt_of_eq y.isLt (hk_mid i).symm⟩⟩
    | Sum.inr z => Fin.elim0 z
  let invF : (Σ j, Fin (kSmallZero c t f j)) → (Fin c ⊕ (Σ _ : Fin t, Fin f)) ⊕ Fin 0 :=
    fun p ↦
      if h0 : p.1.val = 0 then
        Sum.inl (Sum.inl ⟨p.2.val, by simpa [kSmallZero, h0] using p.2.isLt⟩)
      else Sum.inl (Sum.inr ⟨⟨p.1.val - 1, by have := p.1.isLt; omega⟩,
        ⟨p.2.val, by simpa [kSmallZero, h0] using p.2.isLt⟩⟩)
  have hleft : Function.LeftInverse invF toF := by
    rintro ((x | ⟨i, y⟩) | z)
    · dsimp only [toF, invF]
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
    · have hi := i.isLt
      dsimp only [toF, invF]
      have h0 : ¬ (⟨i.val + 1, by omega⟩ : Fin (1 + t)).val = 0 := by dsimp; omega
      rw [dite_eq_right_of_eq_false (eq_false h0)]
      simp
    · exact Fin.elim0 z
  have hright : Function.RightInverse invF toF := by
    rintro ⟨j, w⟩
    have hj := j.isLt
    dsimp only [invF]
    by_cases h0 : j.val = 0
    · rw [dite_eq_left_of_eq_true (eq_true h0)]
      dsimp only [toF]
      exact sigma_fin_eq (Fin.ext h0.symm) rfl
    · rw [dite_eq_right_of_eq_false (eq_false h0)]
      dsimp only [toF]
      exact sigma_fin_eq (Fin.ext (by dsimp; omega)) rfl
  have hmap : ∀ u v, (disjointPaths (kSmallZero c t f)).Adj (toF u) (toF v) ↔
      ((pathGraph c ⊕g copyPath t f) ⊕g pathGraph 0).Adj u v := by
    rintro ((x₁ | ⟨i₁, y₁⟩) | z₁) ((x₂ | ⟨i₂, y₂⟩) | z₂)
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      simp only [sum_adj, pathGraph_adj]
      simp
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by change 0 = i₂.val + 1 at h; omega,
        fun h ↦ by simp only [sum_adj] at h⟩
    · exact Fin.elim0 z₂
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      exact ⟨fun ⟨h, _⟩ ↦ by change i₁.val + 1 = 0 at h; omega,
        fun h ↦ by simp only [sum_adj] at h⟩
    · dsimp only [toF]
      rw [disjointPaths_adj_iff]
      simp only [sum_adj, copyPath_def, disjointPaths_adj_iff]
      exact ⟨fun ⟨hi, hp⟩ ↦ ⟨by change i₁.val + 1 = i₂.val + 1 at hi; omega, hp⟩,
        fun ⟨hi, hp⟩ ↦ ⟨by omega, hp⟩⟩
    · exact Fin.elim0 z₂
    · exact Fin.elim0 z₁
    · exact Fin.elim0 z₁
    · exact Fin.elim0 z₁
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := @fun u v ↦ hmap u v }

/-- For `5 ≤ ℓ` and `3 * ℓ < 2 * n + 5`, the Case (i) extremal candidate graph
`extremalGraphSmall n ℓ` satisfies `IsCycleFreePlanar ℓ`. -/
theorem isCycleFreePlanar_extremalGraphSmall {n ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hℓn : 3 * ℓ < 2 * n + 5) :
    IsCycleFreePlanar ℓ (extremalGraphSmall n ℓ) := by
  let c := (ℓ - 2) / 2; let f := (ℓ - 3) / 2
  let t := (n - ℓ + 1) / f + 1; let b := (n - ℓ + 1) % f
  have hc1 : 1 ≤ c := by omega
  have hf1 : 1 ≤ f := by omega
  have hcf : c + f = ℓ - 3 := by omega
  have hfc : f ≤ c := by omega
  have hbf : b < f := Nat.mod_lt _ hf1
  have ht2 : 2 ≤ t := by
    have hf_le : f ≤ n - ℓ + 1 := by omega
    have := Nat.div_pos hf_le hf1; omega
  have hanti_aux : ∀ {c t f b : ℕ}, 1 ≤ b → b < f → f ≤ c → Antitone (kSmallPos c t f b) :=
    fun hb hbf hfc i j hij ↦ by
      have hij' : i.val ≤ j.val := hij
      dsimp [kSmallPos]
      split_ifs <;> omega
  have hanti0 : Antitone (kSmallZero c t f) := fun i j hij ↦ by
    have hij' : i.val ≤ j.val := hij
    dsimp [kSmallZero]
    split_ifs <;> omega
  rw [extremalGraphSmall_def]
  by_cases hb0 : b = 0
  · have hpos : ∀ i, 1 ≤ kSmallZero c t f i := fun i ↦ by
      dsimp [kSmallZero]; split_ifs <;> [exact hc1; exact hf1]
    have hbound0 : kSmallZero c t f ⟨0, by omega⟩ + kSmallZero c t f ⟨1, by omega⟩ + 3 ≤ ℓ := by
      simp [kSmallZero]; omega
    rw [show (n - ℓ + 1) % ((ℓ - 3) / 2) = 0 from hb0]
    refine (Iso.isCycleFreePlanar_iff (isoJoinK2 (isoPathSumCopyPathPathZero c t f))).mpr ?_
    exact isCycleFreePlanar_iff.mpr ⟨isTopologicallyPlanar_joinK2_disjointPaths _,
      (joinK2_disjointPaths_cycleGraph_free_iff (by omega) hanti0 hpos (by omega)).mpr hbound0⟩
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hpos : ∀ i, 1 ≤ kSmallPos c t f b i := fun i ↦ by
      dsimp [kSmallPos]; split_ifs <;> [exact hc1; exact hf1; exact hb1]
    have hbound : kSmallPos c t f b ⟨0, by omega⟩ + kSmallPos c t f b ⟨1, by omega⟩ + 3 ≤ ℓ := by
      simp [kSmallPos, show 1 ≤ t by omega]; omega
    refine (Iso.isCycleFreePlanar_iff (isoJoinK2 (isoPathSumCopyPathPathPos c t f b))).mpr ?_
    exact isCycleFreePlanar_iff.mpr ⟨isTopologicallyPlanar_joinK2_disjointPaths _,
      (joinK2_disjointPaths_cycleGraph_free_iff (by omega)
        (hanti_aux hb1 hbf hfc) hpos (by omega)).mpr hbound⟩

/-- For `5 ≤ ℓ`, `2 * n + 5 ≤ 3 * ℓ`, and `ℓ ≤ n`, the Case (ii) extremal candidate graph
`extremalGraphLarge n ℓ` satisfies `IsCycleFreePlanar ℓ`. -/
theorem isCycleFreePlanar_extremalGraphLarge {n ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hℓ2 : 2 * n + 5 ≤ 3 * ℓ)
    (hℓn : ℓ ≤ n) : IsCycleFreePlanar ℓ (extremalGraphLarge n ℓ) := by
  let a := 2 * ℓ - n - 4; let b := n - ℓ + 1
  let k : Fin 3 → ℕ := ![a, b, b]
  have hanti : Antitone k := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [k] at hij ⊢ <;> omega
  have hpos : ∀ i : Fin 3, 1 ≤ k i := fun i ↦ by fin_cases i <;> simp [k] <;> omega
  let eLarge : (pathGraph a ⊕g copyPath 2 b) ≃g disjointPaths k :=
    { toFun := fun
        | Sum.inl x => ⟨0, x⟩
        | Sum.inr ⟨0, y⟩ => ⟨1, y⟩
        | Sum.inr ⟨1, y⟩ => ⟨2, y⟩
      invFun := fun
        | ⟨0, x⟩ => Sum.inl x
        | ⟨1, y⟩ => Sum.inr ⟨0, y⟩
        | ⟨2, y⟩ => Sum.inr ⟨1, y⟩
      left_inv := by
        rintro (x | ⟨i, y⟩)
        · rfl
        · rcases fin2_cases' i with rfl | rfl <;> rfl
      right_inv := by rintro ⟨i, w⟩; fin_cases i <;> rfl
      map_rel_iff' := by
        rintro (x₁ | ⟨i₁, y₁⟩) (x₂ | ⟨i₂, y₂⟩)
        · simp [k]
        · rcases fin2_cases' i₂ with rfl | rfl <;> simp [disjointPaths_adj]
        · rcases fin2_cases' i₁ with rfl | rfl <;> simp [disjointPaths_adj]
        · rcases fin2_cases' i₁ with rfl | rfl <;> rcases fin2_cases' i₂ with rfl | rfl <;>
            simp [copyPath_def, disjointPaths_adj, k] }
  rw [extremalGraphLarge_def]
  refine (Iso.isCycleFreePlanar_iff (isoJoinK2 eLarge)).mpr (isCycleFreePlanar_iff.mpr
    ⟨isTopologicallyPlanar_joinK2_disjointPaths k,
     (joinK2_disjointPaths_cycleGraph_free_iff (by decide) hanti hpos (by omega)).mpr ?_⟩)
  change a + b + 3 ≤ ℓ; omega

end Papers.arxiv_2601_00621
