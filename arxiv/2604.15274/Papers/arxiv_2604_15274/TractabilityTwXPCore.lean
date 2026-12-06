module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15274.TractabilityTwXPGraph

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.GetD

/-!
# Soundness and Completeness of the Separator-Component Treewidth DP (`arXiv:2604.15274`)

This module proves the mathematical correctness theorems for the joint Arnborg–Corneil–Proskurowski
separator-component dynamic program (`TractabilityTwXPGraph`) used in **Corollary 16**
(`\label{cor:tw-fpt-xp}`, `paper.tex:770–773`) under standard Lean axioms.

## Main results

* `Papers.«arxiv-2604.15274».xpAllHasTD_of_treewidth_le`: completeness of `xpAllHasTD` when
  `tw(G) ≤ w` and `P ≥ (n + 1) ^ (w + 2)`.
* `Papers.«arxiv-2604.15274».colorable_of_xpAllDP`: unconditional soundness of `xpAllDP`.
* `Papers.«arxiv-2604.15274».xpAllDP_of_xpAllHasTD_and_colorable`: completeness of `xpAllDP`
  given `xpAllHasTD = true`, `k ≤ n`, `P ≥ (n + 1) ^ (2 * w + 4)`, and a proper mixed
  `k`-coloring.
-/

public section

namespace Papers.arxiv_2604_15274

open PaperLib

/-! ### 4. Size-Graded Table Characterizations (Zero-Truncation Regime) -/

private def xpGoodTDAt (G : MixedGraphInstance) (V : List ℕ) (w P m : ℕ) : List (List ℕ × ℕ) :=
  let subs := xpSubsets V.length w P
  (List.range m).foldl
    (fun good idx ↦
      let sz := idx + 1
      let newly := subs.flatMap fun S ↦
        ((List.range V.length).filter fun u ↦
          !decide (u ∈ S) &&
            let C := xpComp G V S u
            decide (C.headD V.length = u) && decide (C.length = sz) &&
              let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
              decide (S₀.length ≤ w) &&
                C.any fun v ↦
                  let S₁ := xpInsert V.length S₀ v
                  (C.filter fun z ↦
                    decide (z ≠ v) && decide ((xpComp G V S₁ z).headD V.length = z)).all fun z ↦
                      decide ((S₁, z) ∈ good)).map fun u ↦ (S, u)
      (good ++ newly).take P)
    []

private theorem xpGoodTDAt_spec {G : MixedGraphInstance} {w P : ℕ}
    (hP : (G.vertices.dedup.length + 1) ^ (w + 2) ≤ P) :
    ∀ m ≤ G.vertices.dedup.length,
      let V := G.vertices.dedup
      let good := xpGoodTDAt G V w P m
      good.Nodup ∧
      (∀ e ∈ good, IsSortedSubset V.length e.1 ∧ e.1.length ≤ w + 1 ∧
        e.2 < V.length ∧ e.2 ∉ e.1 ∧ (xpComp G V e.1 e.2).headD V.length = e.2 ∧
        0 < (xpComp G V e.1 e.2).length ∧ (xpComp G V e.1 e.2).length ≤ m) ∧
      (∀ (S : List ℕ) (u : ℕ),
        IsSortedSubset V.length S → S.length ≤ w + 1 → u < V.length → u ∉ S →
        (xpComp G V S u).headD V.length = u → (xpComp G V S u).length ≤ m →
        ((S, u) ∈ good ↔
          let C := xpComp G V S u
          let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
          S₀.length ≤ w ∧
            ∃ v ∈ C,
              let S₁ := xpInsert V.length S₀ v
              ∀ z ∈ C, z ≠ v → (xpComp G V S₁ z).headD V.length = z → (S₁, z) ∈ good)) := by
  set V := G.vertices.dedup
  set n := V.length
  have hPsub : (n + 1) ^ (w + 1) ≤ P :=
    (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)).trans hP
  obtain ⟨hnd_sub, hmem_sub⟩ := xpSubsets_complete hPsub
  intro m hm
  induction m with
  | zero =>
    simp only [xpGoodTDAt, List.range_zero, List.foldl_nil]
    refine ⟨List.nodup_nil, (fun _ h ↦ nomatch h), fun S u _ _ hu huS _ hlen ↦ ?_⟩
    have hself := self_mem_xpComp ⟨u, hu⟩ huS
    have hpos : 0 < (xpComp G V S u).length := List.length_pos_of_mem hself
    omega
  | succ m ih =>
    obtain ⟨hnd_prev, hinv_prev, hiff_prev⟩ := ih (by omega)
    have hstep : xpGoodTDAt G V w P (m + 1) =
        let good := xpGoodTDAt G V w P m
        let newly := (xpSubsets n w P).flatMap fun S ↦
          ((List.range n).filter fun u ↦
            !decide (u ∈ S) &&
              let C := xpComp G V S u
              decide (C.headD n = u) && decide (C.length = m + 1) &&
                let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
                decide (S₀.length ≤ w) &&
                  C.any fun v ↦
                    let S₁ := xpInsert n S₀ v
                    (C.filter fun z ↦
                      decide (z ≠ v) && decide ((xpComp G V S₁ z).headD n = z)).all fun z ↦
                        decide ((S₁, z) ∈ good)).map fun u ↦ (S, u)
        (good ++ newly).take P := by
      simp [xpGoodTDAt, List.range_succ, List.foldl_append, n]
    dsimp only
    rw [hstep]
    set good := xpGoodTDAt G V w P m
    set newly := (xpSubsets n w P).flatMap fun S ↦
      ((List.range n).filter fun u ↦
        !decide (u ∈ S) &&
          let C := xpComp G V S u
          decide (C.headD n = u) && decide (C.length = m + 1) &&
            let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
            decide (S₀.length ≤ w) &&
              C.any fun v ↦
                let S₁ := xpInsert n S₀ v
                (C.filter fun z ↦
                  decide (z ≠ v) && decide ((xpComp G V S₁ z).headD n = z)).all fun z ↦
                    decide ((S₁, z) ∈ good)).map fun u ↦ (S, u)
    have hmem_new : ∀ (S : List ℕ) (u : ℕ),
        (S, u) ∈ newly ↔
          IsSortedSubset n S ∧ S.length ≤ w + 1 ∧ u < n ∧ u ∉ S ∧
          (xpComp G V S u).headD n = u ∧ (xpComp G V S u).length = m + 1 ∧
          (let C := xpComp G V S u
           let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
           S₀.length ≤ w ∧
             ∃ v ∈ C,
               let S₁ := xpInsert n S₀ v
               ∀ z ∈ C, z ≠ v → (xpComp G V S₁ z).headD n = z → (S₁, z) ∈ good) := by
      intro S u
      simp only [newly, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, List.any_eq_true, List.all_eq_true]
      constructor
      · rintro ⟨S', hS', u', ⟨⟨hu', huS', ⟨hhd, hclen⟩, hS₀len, v, hvC, hall⟩, rfl, rfl⟩⟩
        obtain ⟨hss, hslen⟩ := (hmem_sub S').mp hS'
        exact ⟨hss, hslen, hu', huS', hhd, hclen, hS₀len, v, hvC,
          fun z hz hzv hhd_z ↦ hall z ⟨hz, hzv, hhd_z⟩⟩
      · rintro ⟨hss, hslen, hu', huS', hhd, hclen, hS₀len, v, hvC, hall⟩
        refine ⟨S, (hmem_sub S).mpr ⟨hss, hslen⟩, u, ⟨⟨hu', huS', ⟨hhd, hclen⟩, hS₀len,
          v, hvC, fun z hz ↦ hall z hz.1 hz.2.1 hz.2.2⟩, rfl, rfl⟩⟩
    have hnd_new : newly.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun S _ ↦ (List.nodup_range.filter _).map fun a b h ↦ by simpa using h, ?_⟩
      refine hnd_sub.imp_of_mem fun {S₁ S₂} _ _ hne e h1 h2 ↦ ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
      exact hne (congrArg Prod.fst heq).symm
    have hnd_app : (good ++ newly).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd_prev, hnd_new, fun a ha b hb hab ↦ ?_⟩
      subst hab
      have h1 := (hinv_prev a ha).2.2.2.2.2.2
      have h2 := ((hmem_new a.1 a.2).mp hb).2.2.2.2.2.1
      omega
    have hlen_app : (good ++ newly).length ≤ P := by
      have hsub_prod : (good ++ newly).toFinset ⊆
          (xpSubsets n w P).toFinset ×ˢ Finset.range n := by
        intro e he
        rw [List.mem_toFinset, List.mem_append] at he
        rw [Finset.mem_product, List.mem_toFinset, Finset.mem_range, hmem_sub]
        rcases he with h1 | h2
        · obtain ⟨hs, hsl, hu, _⟩ := hinv_prev e h1
          exact ⟨⟨hs, hsl⟩, hu⟩
        · obtain ⟨hs, hsl, hu, _⟩ := (hmem_new e.1 e.2).mp h2
          exact ⟨⟨hs, hsl⟩, hu⟩
      have hc := Finset.card_le_card hsub_prod
      rw [List.toFinset_card_of_nodup hnd_app, Finset.card_product,
        List.toFinset_card_of_nodup hnd_sub, Finset.card_range] at hc
      have hsub_len : (xpSubsets n w P).length ≤ (n + 1) ^ (w + 1) := by
        have hle_sub : ∀ l : List (List ℕ), l.Nodup →
            (∀ S ∈ l, IsSortedSubset n S ∧ S.length ≤ w + 1) →
            l.length ≤ (n + 1) ^ (w + 1) := fun l hndl hl ↦ by
          have hinj : Set.InjOn (fun S : List ℕ ↦ fun i : Fin (w + 1) ↦
              if hi : i.1 < S.length then
                (⟨min S[i.1] n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1))
              else ⟨n, Nat.lt_succ_self n⟩) l.toFinset := by
            intro S₁ h1 S₂ h2 heq
            obtain ⟨hs1, hl1⟩ := hl S₁ (List.mem_toFinset.mp h1)
            obtain ⟨hs2, hl2⟩ := hl S₂ (List.mem_toFinset.mp h2)
            have hlen_eq : S₁.length = S₂.length := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have h := congrFun heq ⟨S₁.length, by omega⟩
                simp only [lt_irrefl, ↓reduceDIte, hlt, Fin.mk.injEq] at h
                have := hs2.2 S₂[S₁.length] (List.getElem_mem hlt)
                omega
              · have h := congrFun heq ⟨S₂.length, by omega⟩
                simp only [lt_irrefl, ↓reduceDIte, hgt, Fin.mk.injEq] at h
                have := hs1.2 S₁[S₂.length] (List.getElem_mem hgt)
                omega
            refine List.ext_getElem hlen_eq fun i hi1 hi2 ↦ ?_
            have h := congrFun heq ⟨i, by omega⟩
            simp only [hi1, hi2, ↓reduceDIte, Fin.mk.injEq] at h
            have hlt1 := hs1.2 S₁[i] (List.getElem_mem hi1)
            have hlt2 := hs2.2 S₂[i] (List.getElem_mem hi2)
            omega
          have hcard := Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
          simpa [List.toFinset_card_of_nodup hndl, Fintype.card_fun, Fintype.card_fin] using hcard
        exact hle_sub _ hnd_sub fun S hS ↦ (hmem_sub S).mp hS
      have hmul : (xpSubsets n w P).length * n ≤ (n + 1) ^ (w + 2) := by
        rw [pow_succ]
        exact Nat.mul_le_mul hsub_len (Nat.le_succ n)
      exact hc.trans (hmul.trans hP)
    rw [List.take_of_length_le hlen_app]
    refine ⟨hnd_app, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨a, b, c, d, f, g, h⟩ := hinv_prev e h1
        exact ⟨a, b, c, d, f, g, h.trans (Nat.le_succ m)⟩
      · obtain ⟨a, b, c, d, f, g, _⟩ := (hmem_new e.1 e.2).mp h2
        exact ⟨a, b, c, d, f, by omega, g.le⟩
    · intro S u hS hSlen hu huS hhd hclen
      rw [List.mem_append]
      have hchild_lt : ∀ v ∈ xpComp G V S u, ∀ z ∈ xpComp G V S u, z ≠ v →
          let S₀ := S.filter fun s ↦ (xpComp G V S u).any fun c ↦ xpUndirAdj G V s c
          let S₁ := xpInsert n S₀ v
          (S₁, z) ∈ good ++ newly ↔ (S₁, z) ∈ good := by
        intro v hv z hz hzv
        have hv_lt : v < n := (isSortedSubset_xpComp G S u).2 v hv
        have hz_lt : z < n := (isSortedSubset_xpComp G S u).2 z hz
        have hch := xpComp_child_subset hS huS (u := ⟨u, hu⟩) (v := ⟨v, hv_lt⟩) (z := ⟨z, hz_lt⟩)
          hv hz (fun h ↦ hzv (congrArg Fin.val h))
        dsimp only
        rw [List.mem_append]
        refine ⟨fun h ↦ h.resolve_right fun hnew ↦ ?_, Or.inl⟩
        have hlen_ch := ((hmem_new _ _).mp hnew).2.2.2.2.2.1
        have hlt_ch : (xpComp G V (xpInsert n
            (S.filter fun s ↦ (xpComp G V S u).any fun c ↦ xpUndirAdj G V s c) v) z).length <
            (xpComp G V S u).length := hch.2.2
        omega
      rcases Nat.lt_or_eq_of_le hclen with hlt | heq
      · have hnot_new : (S, u) ∉ newly := fun hnew ↦ by
          have := ((hmem_new S u).mp hnew).2.2.2.2.2.1; omega
        rw [or_iff_left hnot_new, hiff_prev S u hS hSlen hu huS hhd (by omega)]
        refine and_congr_right fun _ ↦ exists_congr fun v ↦ and_congr_right fun hv ↦
          forall_congr' fun z ↦ imp_congr_right fun hz ↦ imp_congr_right fun hzv ↦
            imp_congr_right fun _ ↦ (hchild_lt v hv z hz hzv).symm
      · have hnot_prev : (S, u) ∉ good := fun hp ↦ by
          have := (hinv_prev (S, u) hp).2.2.2.2.2.2; dsimp only at this; omega
        rw [or_iff_right hnot_prev, hmem_new]
        dsimp only [n] at *
        simp only [hS, hSlen, hu, huS, not_false_eq_true, hhd, heq, true_and]
        refine and_congr_right fun _ ↦ exists_congr fun v ↦ and_congr_right fun hv ↦
          forall_congr' fun z ↦ imp_congr_right fun hz ↦ imp_congr_right fun hzv ↦
            imp_congr_right fun _ ↦ (hchild_lt v hv z hz hzv).symm

/-! ### 5. Completeness of `xpAllHasTD` When `tw(G) ≤ w` -/

/-- Entrance-bag lemma: in a tree `T`, if `t_S ∉ F` and `F` is a nonempty preconnected subtree,
then there exists an entrance vertex `t₀ ∈ F` lying on the unique path from `t_S` to every
vertex `t_u ∈ F`. -/
private theorem exists_tree_entrance {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {F : Set I} (hF_ne : F.Nonempty) (hF_conn : (T.induce F).Preconnected)
    {t_S : I} (_ht_S : t_S ∉ F) :
    ∃ t₀ ∈ F, ∀ t_u ∈ F, ∀ p : T.Walk t_S t_u, p.IsPath → t₀ ∈ p.support := by
  classical
  obtain ⟨t₁, ht₁⟩ := hF_ne
  obtain ⟨p₁, hp₁, _⟩ := hT.existsUnique_path t_S t₁
  let idxs : Finset ℕ := (Finset.range (p₁.length + 1)).filter fun i ↦ p₁.getVert i ∈ F
  have hne_idxs : idxs.Nonempty := ⟨p₁.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by rwa [SimpleGraph.Walk.getVert_length]⟩⟩
  let k := idxs.min' hne_idxs
  have hk_mem := Finset.mem_filter.mp (Finset.min'_mem idxs hne_idxs)
  have hk_le : k ≤ p₁.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
  let t₀ := p₁.getVert k
  have ht₀ : t₀ ∈ F := hk_mem.2
  have hbefore : ∀ i < k, p₁.getVert i ∉ F := fun i hi hmem ↦ by
    have hin : i ∈ idxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
    exact Nat.not_lt.mpr (Finset.min'_le idxs i hin) hi
  refine ⟨t₀, ht₀, fun t_u ht_u p hp ↦ ?_⟩
  let p_pre : T.Walk t_S t₀ := p₁.takeUntil t₀ (p₁.getVert_mem_support k)
  have hp_pre : p_pre.IsPath := hp₁.takeUntil _
  have hpre_out : ∀ x ∈ p_pre.support, x ≠ t₀ → x ∉ F := by
    intro x hx hne
    have hmem_p1 : x ∈ p₁.support := (p₁.isSubwalk_takeUntil _).support_subset hx
    obtain ⟨i, rfl, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem_p1
    have hi_ne : i ≠ k := fun h ↦ hne (by subst h; rfl)
    by_cases hik : i < k
    · exact hbefore i hik
    · exfalso
      have hgt : k < i := by omega
      have hidx_i : p₁.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          p₁.getVert i :=
        (SimpleGraph.Walk.getVert_eq_support_getElem p₁ hi_le).symm
      have hidx_k : p₁.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = t₀ :=
        (SimpleGraph.Walk.getVert_eq_support_getElem p₁ hk_le).symm
      have htake_eq : p_pre.support = p₁.support.take (k + 1) := by
        have hsp := congrArg SimpleGraph.Walk.support (p₁.take_spec (p₁.getVert_mem_support k))
        rw [SimpleGraph.Walk.support_append] at hsp
        have hlen_pre : p_pre.length = k := by
          have hend : p₁.support[p_pre.length]'(by
              rw [SimpleGraph.Walk.length_support]
              exact Nat.lt_succ_of_le (p₁.length_takeUntil_le_length _)) = t₀ := by
            have h1 : p_pre.support[p_pre.length]'(by
                rw [SimpleGraph.Walk.length_support]; omega) = t₀ := by
              rw [← SimpleGraph.Walk.getVert_eq_support_getElem p_pre le_rfl,
                SimpleGraph.Walk.getVert_length]
            have hsub : p_pre.support <+: p₁.support := by
              rw [← hsp]; exact List.prefix_append _ _
            exact (List.IsPrefix.getElem hsub _).symm.trans h1
          exact (List.Nodup.getElem_inj_iff hp₁.support_nodup).mp (hend.trans hidx_k.symm)
        have hsub : p_pre.support <+: p₁.support := by
          rw [← hsp]; exact List.prefix_append _ _
        refine List.ext_getElem (by rw [SimpleGraph.Walk.length_support, List.length_take,
          SimpleGraph.Walk.length_support, hlen_pre]; omega) fun j hj1 hj2 ↦ ?_
        rw [List.getElem_take, List.IsPrefix.getElem hsub hj1]
      rw [htake_eq] at hx
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
      rw [List.length_take, SimpleGraph.Walk.length_support] at hj
      rw [List.getElem_take] at hget
      have hij : j = i := (List.Nodup.getElem_inj_iff hp₁.support_nodup).mp (hget.trans hidx_i.symm)
      omega
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path t₀ t_u
  have hq_F : ∀ x ∈ q.support, x ∈ F :=
    hT.preconnected_induce_iff_forall_isPath_subset.mp hF_conn ht₀ ht_u hq
  have hcomb : (p_pre.append q).IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    rw [SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨hp_pre.support_nodup, hq.support_nodup.tail, fun x hx1 y hy2 hxy ↦ ?_⟩
    subst hxy
    have hx_q : x ∈ q.support := List.mem_of_mem_tail hy2
    have hx_ne : x ≠ t₀ := by
      intro heq; subst heq
      cases hqe : q with
      | nil => simp [hqe] at hy2
      | cons _ rest =>
        have hnd := hq.support_nodup
        rw [hqe, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        rw [hqe, SimpleGraph.Walk.support_cons, List.tail_cons] at hy2
        exact hnd.1 hy2
    exact hpre_out x hx1 hx_ne (hq_F x hx_q)
  have hp_eq : p = p_pre.append q :=
    (hT.existsUnique_path t_S t_u).unique hp hcomb
  rw [hp_eq, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inr q.start_mem_support

/-- Completeness of `xpAllHasTD`: whenever `tw(G) ≤ w` and `P ≥ (n + 1) ^ (w + 2)`,
`xpAllHasTD G G.vertices.dedup w P = true`. -/
theorem xpAllHasTD_of_treewidth_le {G : MixedGraphInstance} {w P : ℕ}
    (htw : G.toMixedGraph.treewidth ≤ w)
    (hP : (G.vertices.dedup.length + 1) ^ (w + 2) ≤ P) :
    xpAllHasTD G G.vertices.dedup w P = true := by
  set V := G.vertices.dedup
  set n := V.length
  have hHas : G.toMixedGraph.underlyingGraph.HasTreewidthLe w :=
    SimpleGraph.treewidth_le_iff.mp htw
  let iso : (xpGraph G).underlyingGraph ≃g G.toMixedGraph.underlyingGraph :=
    { toEquiv := xpVertEquiv G
      map_rel_iff' := by
        intro i j
        simp only [MixedGraph.underlyingGraph_adj]
        exact Iff.rfl }
  have hHas_idx : (xpGraph G).underlyingGraph.HasTreewidthLe w :=
    (iso.hasTreewidthLe_iff).mpr hHas
  obtain ⟨kI, T, X, hTD⟩ := hHas_idx
  obtain ⟨_, _, hiff⟩ := xpGoodTDAt_spec hP n le_rfl
  have hkey : ∀ (sz : ℕ) (S : List ℕ) (u : Fin n),
      IsSortedSubset n S → S.length ≤ w + 1 → u.1 ∉ S →
      (xpComp G V S u.1).headD n = u.1 → (xpComp G V S u.1).length = sz →
      (∃ t_S : Fin kI, ∀ s : Fin n, s.1 ∈ S → s ∈ X t_S) →
      (S, u.1) ∈ xpGoodTD G V w P := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | ind sz ih =>
      intro S u hS hSlen huS hhd hclen ⟨t_S, ht_S⟩
      have hcle : (xpComp G V S u.1).length ≤ n := by
        have hsub : (xpComp G V S u.1).toFinset ⊆ Finset.range n := fun z hz ↦
          Finset.mem_range.mpr ((isSortedSubset_xpComp G S u.1).2 z (List.mem_toFinset.mp hz))
        have hc := Finset.card_le_card hsub
        rwa [List.toFinset_card_of_nodup (isSortedSubset_xpComp G S u.1).nodup,
          Finset.card_range] at hc
      rw [show xpGoodTD G V w P = xpGoodTDAt G V w P n from rfl,
        hiff S u.1 hS hSlen u.2 huS hhd hcle]
      set C := xpComp G V S u.1
      set S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
      have hS₀ : IsSortedSubset n S₀ := hS.filter _
      let Cset : Set (Fin n) := {i | i.1 ∈ C}
      have hCset_ne : Cset.Nonempty := ⟨u, self_mem_xpComp u huS⟩
      have hCset_conn : ((xpGraph G).underlyingGraph.induce Cset).Preconnected := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        obtain ⟨_, _, haS, hra⟩ := (mem_xpComp_iff u huS a.1).mp ha
        obtain ⟨_, _, hbS, hrb⟩ := (mem_xpComp_iff u huS b.1).mp hb
        obtain ⟨q⟩ := hra.symm.trans hrb
        have hq_C : ∀ x ∈ q.support, x.1 ∈ Cset := fun x hx ↦ by
          have hrx : ((xpGraph G).underlyingGraph.induce (xpComplSet G S)).Reachable
              ⟨a, haS⟩ x := ⟨q.takeUntil x hx⟩
          exact (mem_xpComp_iff u huS x.1.1).mpr ⟨x.1.2, huS, x.2, hra.trans hrx⟩
        let f_rec : ∀ {x y : {i : Fin n // i ∈ xpComplSet G S}}
            (w_q : ((xpGraph G).underlyingGraph.induce (xpComplSet G S)).Walk x y)
            (hx : x.1 ∈ Cset) (hy : y.1 ∈ Cset),
            (∀ z ∈ w_q.support, z.1 ∈ Cset) →
            ((xpGraph G).underlyingGraph.induce Cset).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
          intro x y w_q
          induction w_q with
          | nil => intro hx hy _; exact SimpleGraph.Reachable.refl _
          | @cons x₁ y₁ z₁ hadj rest ihr =>
            intro hx₁ hz₁ hsupp
            have hy₁ : y₁.1 ∈ Cset :=
              hsupp y₁ (List.mem_cons_of_mem x₁ (SimpleGraph.Walk.start_mem_support rest))
            have h1 : ((xpGraph G).underlyingGraph.induce Cset).Adj ⟨x₁.1, hx₁⟩ ⟨y₁.1, hy₁⟩ :=
              hadj
            exact h1.reachable.trans
              (ihr hy₁ hz₁ fun z hz ↦ hsupp z (List.mem_cons_of_mem x₁ hz))
        exact f_rec q ha hb hq_C
      have hF_ne : (SimpleGraph.bagFiber X Cset).Nonempty :=
        hTD.1.bagFiber_nonempty hCset_ne
      have hF_conn : (T.induce (SimpleGraph.bagFiber X Cset)).Preconnected :=
        hTD.1.preconnected_bagFiber hCset_conn
      have ht0_ex : ∃ t₀ ∈ SimpleGraph.bagFiber X Cset, ∀ s : Fin n, s.1 ∈ S₀ → s ∈ X t₀ := by
        by_cases hmemF : t_S ∈ SimpleGraph.bagFiber X Cset
        · exact ⟨t_S, hmemF, fun s hs ↦ ht_S s (List.mem_of_mem_filter hs)⟩
        · obtain ⟨t₀, ht₀F, hpath_t0⟩ := exists_tree_entrance hTD.1.1 hF_ne hF_conn hmemF
          refine ⟨t₀, ht₀F, fun s hs₀ ↦ ?_⟩
          have hs_S : s.1 ∈ S := List.mem_of_mem_filter hs₀
          have hs_adj := List.any_eq_true.mp (List.mem_filter.mp hs₀).2
          obtain ⟨cVal, hcC, hadj_sc⟩ := hs_adj
          have hc_lt : cVal < n := (isSortedSubset_xpComp G S u.1).2 cVal hcC
          have hadj : (xpGraph G).underlyingGraph.Adj s ⟨cVal, hc_lt⟩ :=
            (xpUndirAdj_eq_true_iff G s ⟨cVal, hc_lt⟩).mp hadj_sc
          obtain ⟨t_u, hts_u, htc_u⟩ := hTD.1.exists_bag_of_adj hadj
          have ht_uF : t_u ∈ SimpleGraph.bagFiber X Cset := ⟨⟨cVal, hc_lt⟩, htc_u, hcC⟩
          obtain ⟨p, hp, _⟩ := hTD.1.1.existsUnique_path t_S t_u
          have ht0_on : t₀ ∈ p.support := hpath_t0 t_u ht_uF p hp
          exact hTD.1.1.preconnected_induce_iff_forall_isPath_subset.mp
            (hTD.1.preconnected_fiber s) (ht_S s hs_S) hts_u hp ht0_on
      obtain ⟨t₀, ⟨v, hvX, hvC⟩, ht0_S₀⟩ := ht0_ex
      have hv_not_S₀ : v.1 ∉ S₀ := fun hmem ↦
        ((mem_xpComp_iff u huS v.1).mp hvC).2.2.1 (List.mem_of_mem_filter hmem)
      set S₁ := xpInsert n S₀ v.1
      have hS₁_bag : ∀ s : Fin n, s.1 ∈ S₁ → s ∈ X t₀ := by
        intro s hs
        rcases (mem_xpInsert_iff hS₀.2 v.2 s.1).mp hs with heq | hmem
        · have : s = v := Fin.ext heq; rwa [this]
        · exact ht0_S₀ s hmem
      have hS₁_len_le : S₁.length ≤ w + 1 := by
        have hsub : (S₁.attach.map fun ⟨x, hx⟩ ↦ (⟨x, (isSortedSubset_xpInsert S₀ v.1).2 x hx⟩ :
            Fin n)).toFinset ⊆ (hTD.2 t₀).1.toFinset := by
          intro s hs
          rw [Set.Finite.mem_toFinset]
          rw [List.mem_toFinset, List.mem_map] at hs
          obtain ⟨⟨x, hx⟩, _, rfl⟩ := hs
          exact hS₁_bag ⟨x, (isSortedSubset_xpInsert S₀ v.1).2 x hx⟩ hx
        have hc := Finset.card_le_card hsub
        have hnd_map : (S₁.attach.map fun ⟨x, hx⟩ ↦ (⟨x, (isSortedSubset_xpInsert S₀ v.1).2 x hx⟩ :
            Fin n)).Nodup := by
          refine (List.nodup_attach.mpr (isSortedSubset_xpInsert S₀ v.1).nodup).map ?_
          intro ⟨x₁, _⟩ ⟨x₂, _⟩ heq; exact Subtype.ext (congrArg Fin.val heq)
        rw [List.toFinset_card_of_nodup hnd_map, List.length_map, List.length_attach,
          ← Set.ncard_eq_toFinset_card _ (hTD.2 t₀).1] at hc
        exact hc.trans (hTD.2 t₀).2
      have hS₀_len_le : S₀.length ≤ w := by
        have hlen_ins := length_xpInsert_of_not_mem hS₀ v.2 hv_not_S₀
        dsimp only [S₁] at hS₁_len_le
        omega
      refine ⟨hS₀_len_le, v.1, hvC, fun z hzC hzv hhd_z ↦ ?_⟩
      have hz_lt : z < n := (isSortedSubset_xpComp G S u.1).2 z hzC
      have hch := xpComp_child_subset hS huS (v := v) (z := ⟨z, hz_lt⟩) hvC hzC
        (fun h ↦ hzv (congrArg Fin.val h))
      exact ih (xpComp G V S₁ z).length (hclen ▸ hch.2.2) S₁ ⟨z, hz_lt⟩
        (isSortedSubset_xpInsert S₀ v.1) hS₁_len_le hch.1 hhd_z rfl ⟨t₀, hS₁_bag⟩
  rw [xpAllHasTD_eq_true_iff]
  intro u hu1 hu2
  obtain ⟨t₀⟩ := hTD.1.1.connected.nonempty
  exact hkey (xpComp G V [] u).length [] ⟨u, hu1⟩
    ⟨List.Pairwise.nil, fun _ hm ↦ nomatch hm⟩ (by simp) (List.not_mem_nil) hu2 rfl
    ⟨t₀, fun _ h ↦ nomatch h⟩

/-! ### 6. Soundness and Completeness of `xpGoodCol` and `xpAllDP` -/

private def xpGoodColAt (G : MixedGraphInstance) (V : List ℕ) (k w P m : ℕ) :
    List ((List ℕ × ℕ) × List ℕ) :=
  let subs := xpSubsets V.length w P
  (List.range m).foldl
    (fun good idx ↦
      let sz := idx + 1
      let newly := subs.flatMap fun S ↦
        let cols := (xpColorings k S P).filter fun φ ↦ xpProperOn G V S φ
        ((List.range V.length).filter fun u ↦
          !decide (u ∈ S) &&
            let C := xpComp G V S u
            decide (C.headD V.length = u) && decide (C.length = sz)).flatMap fun u ↦
          let C := xpComp G V S u
          let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
          if decide (S₀.length ≤ w) then
            (cols.filter fun φ ↦
              C.any fun v ↦
                (List.range k).any fun cv ↦
                  xpValidExt G V S φ S₀ v cv &&
                    let S₁ := xpInsert V.length S₀ v
                    let φ₁ := xpExtendCol S φ v cv S₁
                    (C.filter fun z ↦
                      decide (z ≠ v) &&
                        decide ((xpComp G V S₁ z).headD V.length = z)).all fun z ↦
                        decide (((S₁, z), φ₁) ∈ good)).map fun φ ↦ ((S, u), φ)
          else []
      (good ++ newly).take P)
    []

private theorem xpProperOn_eq_true_iff {G : MixedGraphInstance} {S φ : List ℕ}
    (hS : IsSortedSubset G.vertices.dedup.length S) (hlen : φ.length = S.length) :
    xpProperOn G G.vertices.dedup S φ = true ↔
      (∀ (i j : Fin S.length),
        (xpGraph G).Edge ⟨S[i.1], hS.2 _ (List.getElem_mem i.2)⟩
          ⟨S[j.1], hS.2 _ (List.getElem_mem j.2)⟩ →
          φ[i.1]'(hlen.symm ▸ i.2) ≠ φ[j.1]'(hlen.symm ▸ j.2)) ∧
      (∀ (i j : Fin S.length),
        (xpGraph G).Arc ⟨S[i.1], hS.2 _ (List.getElem_mem i.2)⟩
          ⟨S[j.1], hS.2 _ (List.getElem_mem j.2)⟩ →
          φ[i.1]'(hlen.symm ▸ i.2) < φ[j.1]'(hlen.symm ▸ j.2)) := by
  rw [xpProperOn_eq_true_iff_getD]
  simp only [List.getD_eq_getElem?_getD]
  constructor
  · intro h
    refine ⟨fun i j he ↦ ?_, fun i j ha ↦ ?_⟩
    · have hiφ : i.1 < φ.length := hlen.symm ▸ i.2
      have hjφ : j.1 < φ.length := hlen.symm ▸ j.2
      have hij := (h i.1 i.2 j.1 j.2).1
      simp only [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2,
        List.getElem?_eq_getElem hiφ, List.getElem?_eq_getElem hjφ, Option.getD_some] at hij
      exact hij ((xpEdgeBool_eq_true_iff G _ _).mpr he)
    · have hiφ : i.1 < φ.length := hlen.symm ▸ i.2
      have hjφ : j.1 < φ.length := hlen.symm ▸ j.2
      have hij := (h i.1 i.2 j.1 j.2).2
      simp only [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem j.2,
        List.getElem?_eq_getElem hiφ, List.getElem?_eq_getElem hjφ, Option.getD_some] at hij
      exact hij ((xpArcBool_eq_true_iff G _ _).mpr ha)
  · rintro ⟨he, ha⟩ i hi j hj
    have hiφ : i < φ.length := hlen.symm ▸ hi
    have hjφ : j < φ.length := hlen.symm ▸ hj
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hiφ, List.getElem?_eq_getElem hjφ, Option.getD_some]
    exact ⟨fun h1 ↦ he ⟨i, hi⟩ ⟨j, hj⟩ ((xpEdgeBool_eq_true_iff G _ _).mp h1),
      fun h1 ↦ ha ⟨i, hi⟩ ⟨j, hj⟩ ((xpArcBool_eq_true_iff G _ _).mp h1)⟩

private theorem xpGoodColAt_sound_entry {G : MixedGraphInstance} {k w P : ℕ} :
    ∀ (m : ℕ) (e : (List ℕ × ℕ) × List ℕ),
      e ∈ xpGoodColAt G G.vertices.dedup k w P m →
      ∃ m' ≤ m, 0 < m' ∧
      let V := G.vertices.dedup
      let S := e.1.1; let u := e.1.2; let φ := e.2
      IsSortedSubset V.length S ∧ S.length ≤ w + 1 ∧ u < V.length ∧ u ∉ S ∧
      (xpComp G V S u).headD V.length = u ∧ (xpComp G V S u).length = m' ∧
      φ.length = S.length ∧ (∀ c ∈ φ, c < k) ∧ xpProperOn G V S φ = true ∧
      let C := xpComp G V S u
      let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
      S₀.length ≤ w ∧
      ∃ v ∈ C, ∃ cv < k,
        xpValidExt G V S φ S₀ v cv = true ∧
        let S₁ := xpInsert V.length S₀ v
        let φ₁ := xpExtendCol S φ v cv S₁
        ∀ z ∈ C, z ≠ v → (xpComp G V S₁ z).headD V.length = z →
          ((S₁, z), φ₁) ∈ xpGoodColAt G V k w P (m' - 1) := by
  set V := G.vertices.dedup
  set n := V.length
  intro m
  induction m with
  | zero => intro e he; simp [xpGoodColAt] at he
  | succ m ih =>
    intro e he
    have hstep : xpGoodColAt G V k w P (m + 1) =
        let good := xpGoodColAt G V k w P m
        let newly := (xpSubsets n w P).flatMap fun S ↦
          let cols := (xpColorings k S P).filter fun φ ↦ xpProperOn G V S φ
          ((List.range n).filter fun u ↦
            !decide (u ∈ S) &&
              let C := xpComp G V S u
              decide (C.headD n = u) && decide (C.length = m + 1)).flatMap fun u ↦
            let C := xpComp G V S u
            let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
            if decide (S₀.length ≤ w) then
              (cols.filter fun φ ↦
                C.any fun v ↦
                  (List.range k).any fun cv ↦
                    xpValidExt G V S φ S₀ v cv &&
                      let S₁ := xpInsert n S₀ v
                      let φ₁ := xpExtendCol S φ v cv S₁
                      (C.filter fun z ↦
                        decide (z ≠ v) &&
                          decide ((xpComp G V S₁ z).headD n = z)).all fun z ↦
                          decide (((S₁, z), φ₁) ∈ good)).map fun φ ↦ ((S, u), φ)
            else []
        (good ++ newly).take P := by
      simp [xpGoodColAt, List.range_succ, List.foldl_append, n]
    rw [hstep] at he
    rcases List.mem_append.mp (List.mem_of_mem_take he) with hprev | hnew
    · obtain ⟨m', hm', hpos, rest⟩ := ih e hprev
      exact ⟨m', hm'.trans (Nat.le_succ m), hpos, rest⟩
    · simp only [List.mem_flatMap] at hnew
      obtain ⟨S, hS, u, hu, hφ_mem⟩ := hnew
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not] at hu
      obtain ⟨hu_lt, huS, hhd, hclen⟩ := hu
      split_ifs at hφ_mem with hS₀_len
      · simp only [decide_eq_true_eq] at hS₀_len
        simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.any_eq_true,
          List.mem_range, List.all_eq_true, decide_eq_true_eq] at hφ_mem
        obtain ⟨φ, ⟨⟨hφ_c, hφ_p⟩, v, hvC, cv, hcv, hval, hall⟩, rfl⟩ := hφ_mem
        obtain ⟨hSs, hSlen⟩ := xpSubsets_inv_uncond n w P S hS
        obtain ⟨hφl, hφlt⟩ := xpColorings_inv_uncond k S P φ hφ_c
        refine ⟨m + 1, le_rfl, Nat.succ_pos m, hSs, hSlen, hu_lt, huS, hhd, hclen, hφl, hφlt,
          hφ_p, hS₀_len, v, hvC, cv, hcv, hval, fun z hz hzv hhd_z ↦
            hall z ⟨hz, hzv, hhd_z⟩⟩
      · exact nomatch hφ_mem

private theorem xpValidExt_spec {G : MixedGraphInstance} {S φ S₀ : List ℕ} {v cv : ℕ}
    (hv : v < G.vertices.dedup.length)
    (hval : xpValidExt G G.vertices.dedup S φ S₀ v cv = true)
    (s : Fin G.vertices.dedup.length) (hs : s.1 ∈ S₀) :
    let cs := φ.getD (S.idxOf s.1) 0
    ((xpGraph G).Edge s ⟨v, hv⟩ → cs ≠ cv) ∧
    ((xpGraph G).Arc s ⟨v, hv⟩ → cs < cv) ∧
    ((xpGraph G).Arc ⟨v, hv⟩ s → cv < cs) := by
  have h := (xpValidExt_eq_true_iff _ _ _ _ _ _ _).mp hval s.1 hs
  exact ⟨fun he ↦ h.1 ((xpEdgeBool_eq_true_iff G s ⟨v, hv⟩).mpr he),
    fun ha ↦ h.2.1 ((xpArcBool_eq_true_iff G s ⟨v, hv⟩).mpr ha),
    fun ha ↦ h.2.2 ((xpArcBool_eq_true_iff G ⟨v, hv⟩ s).mpr ha)⟩

/-- Unconditional soundness of `xpGoodColAt`: every entry `((S, u), φ)` extends to a proper mixed
`k`-coloring of `xpGraph G` on `S ∪ xpComp G V S u` agreeing with `φ` on `S`. -/
private theorem xpGoodColAt_sound {G : MixedGraphInstance} {k w P : ℕ} :
    ∀ (m : ℕ) (S : List ℕ) (u : ℕ) (φ : List ℕ),
      ((S, u), φ) ∈ xpGoodColAt G G.vertices.dedup k w P m →
      let V := G.vertices.dedup
      let C := xpComp G V S u
      ∃ f : Fin V.length → Fin k,
        (∀ a b : Fin V.length, (a.1 ∈ S ∨ a.1 ∈ C) → (b.1 ∈ S ∨ b.1 ∈ C) →
          (xpGraph G).Edge a b → f a ≠ f b) ∧
        (∀ a b : Fin V.length, (a.1 ∈ S ∨ a.1 ∈ C) → (b.1 ∈ S ∨ b.1 ∈ C) →
          (xpGraph G).Arc a b → f a < f b) ∧
        (∀ s : Fin V.length, s.1 ∈ S → (f s).1 = φ.getD (S.idxOf s.1) 0) := by
  set V := G.vertices.dedup
  set n := V.length
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S u φ he
    obtain ⟨m', hm'_le, hm'_pos, hS, hSlen, hu_lt, huS, hhd, hclen, hφl, hφlt, hφ_p,
      hS₀_len, vVal, hvC, cv, hcv, hval, hall⟩ := xpGoodColAt_sound_entry m _ he
    set C := xpComp G V S u
    set S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
    set S₁ := xpInsert n S₀ vVal
    set φ₁ := xpExtendCol S φ vVal cv S₁
    have hv_lt : vVal < n := (isSortedSubset_xpComp G S u).2 vVal hvC
    let v : Fin n := ⟨vVal, hv_lt⟩
    have hv_notS : vVal ∉ S := ((mem_xpComp_iff ⟨u, hu_lt⟩ huS vVal).mp hvC).2.2.1
    have hS₀ : IsSortedSubset n S₀ := hS.filter _
    have hS₁ : IsSortedSubset n S₁ := isSortedSubset_xpInsert S₀ vVal
    classical
    choose fZ hfZ_edge hfZ_arc hfZ_bag using fun (z : ℕ) (hz : z ∈ C) (hzv : z ≠ vVal)
        (hhd_z : (xpComp G V S₁ z).headD n = z) ↦
      ih (m' - 1) (by omega) S₁ z φ₁ (hall z hz hzv hhd_z)
    have hφ_get_lt : ∀ s : Fin n, s.1 ∈ S → φ.getD (S.idxOf s.1) 0 < k := by
      intro s hs
      have hi : S.idxOf s.1 < S.length := List.idxOf_lt_length_iff.mpr hs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hφl ▸ hi), Option.getD_some]
      exact hφlt _ (List.getElem_mem _)
    have hφ₁_at : ∀ x : Fin n, x.1 ∈ S₁ →
        φ₁.getD (S₁.idxOf x.1) 0 = if x = v then cv else φ.getD (S.idxOf x.1) 0 := by
      intro x hx
      have hi : S₁.idxOf x.1 < S₁.length := List.idxOf_lt_length_iff.mpr hx
      have hget : S₁[S₁.idxOf x.1]'hi = x.1 := List.getElem_idxOf hi
      have hlen1 : φ₁.length = S₁.length := length_xpExtendCol _ _ _ _ _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen1 ▸ hi), Option.getD_some]
      simp only [φ₁, getElem_xpExtendCol, hget]
      by_cases hxv : x = v
      · subst hxv; simp [v]
      · have hne : x.1 ≠ vVal := fun h ↦ hxv (Fin.ext h)
        simp [hne, hxv]
    have hchild_rep : ∀ a : Fin n, a.1 ∈ C → a ≠ v →
        let r := (xpComp G V S₁ a.1).headD n
        r ∈ C ∧ r ≠ vVal ∧ (xpComp G V S₁ r).headD n = r ∧ a.1 ∈ xpComp G V S₁ r := by
      intro a ha hav
      have hch := xpComp_child_subset hS huS (u := ⟨u, hu_lt⟩) (v := v) (z := a) hvC ha hav
      obtain ⟨hr_lt, hrS₁, hreq, hrhd⟩ := xpComp_headD_fixed a hch.1
      have hr_mem : (xpComp G V S₁ a.1).headD n ∈ xpComp G V S₁ a.1 := xpComp_headD_mem a hch.1
      have hr_C := hch.2.1 _ hr_mem
      exact ⟨hr_C.1, hr_C.2, hrhd, by rw [hreq]; exact self_mem_xpComp a hch.1⟩
    let f : Fin n → Fin k := fun a ↦
      if haS : a.1 ∈ S then ⟨φ.getD (S.idxOf a.1) 0, hφ_get_lt a haS⟩
      else if hav : a = v then ⟨cv, hcv⟩
      else if haC : a.1 ∈ C then
        let hcr := hchild_rep a haC hav
        fZ ((xpComp G V S₁ a.1).headD n) hcr.1 hcr.2.1 hcr.2.2.1 a
      else ⟨cv, hcv⟩
    have hf_S : ∀ a : Fin n, a.1 ∈ S → (f a).1 = φ.getD (S.idxOf a.1) 0 := by
      intro a haS; simp [f, haS]
    have hf_v : f v = ⟨cv, hcv⟩ := by
      simp [f, v, hv_notS]
    have hf_eq_fZ : ∀ (z : ℕ) (hz : z ∈ C) (hzv : z ≠ vVal)
        (hhd_z : (xpComp G V S₁ z).headD n = z) (a : Fin n),
        (a.1 ∈ S₁ ∨ a.1 ∈ xpComp G V S₁ z) → f a = fZ z hz hzv hhd_z a := by
      intro z hz hzv hhd_z a ha
      rcases ha with haS₁ | haCz
      · apply Fin.ext
        rw [hfZ_bag z hz hzv hhd_z a haS₁, hφ₁_at a haS₁]
        rcases (mem_xpInsert_iff hS₀.2 hv_lt a.1).mp haS₁ with heq | haS₀
        · have hav : a = v := Fin.ext heq
          subst hav; simp [hf_v]
        · have haS : a.1 ∈ S := List.mem_of_mem_filter haS₀
          have hne : a ≠ v := fun h ↦ hv_notS (by subst h; exact haS)
          simp [hf_S a haS, hne]
      · have hz_lt : z < n := (isSortedSubset_xpComp G S u).2 z hz
        have hch_z := xpComp_child_subset hS huS (u := ⟨u, hu_lt⟩) (v := v) (z := ⟨z, hz_lt⟩)
          hvC hz (fun h ↦ hzv (congrArg Fin.val h))
        have ha_Cv := hch_z.2.1 a.1 haCz
        have ha_notS : a.1 ∉ S := ((mem_xpComp_iff ⟨u, hu_lt⟩ huS a.1).mp ha_Cv.1).2.2.1
        have hav : a ≠ v := fun h ↦ ha_Cv.2 (congrArg Fin.val h)
        have hcomp_eq : xpComp G V S₁ a.1 = xpComp G V S₁ z :=
          xpComp_eq_of_mem hch_z.1 haCz
        have hrep_eq : (xpComp G V S₁ a.1).headD n = z := by rw [hcomp_eq, hhd_z]
        have haC : a.1 ∈ C := ha_Cv.1
        simp only [f, ha_notS, ↓reduceDIte, hav, haC]
        congr 1
    have hmem_S₀_of_adj : ∀ {s c : Fin n}, s.1 ∈ S → c.1 ∈ C →
        (xpGraph G).underlyingGraph.Adj s c → s.1 ∈ S₀ := by
      intro s c hs hc hadj
      exact List.mem_filter.mpr ⟨hs, List.any_eq_true.mpr
        ⟨c.1, hc, (xpUndirAdj_eq_true_iff G s c).mpr hadj⟩⟩
    have hvalid_rel : ∀ a b : Fin n, (a.1 ∈ S ∨ a.1 ∈ C) → (b.1 ∈ S ∨ b.1 ∈ C) →
        ((xpGraph G).Edge a b → f a ≠ f b) ∧ ((xpGraph G).Arc a b → f a < f b) := by
      intro a b ha hb
      have hprop := (xpProperOn_eq_true_iff hS hφl).mp hφ_p
      have hS_case : a.1 ∈ S → b.1 ∈ S →
          ((xpGraph G).Edge a b → f a ≠ f b) ∧ ((xpGraph G).Arc a b → f a < f b) := by
        intro haS hbS
        have hia := List.idxOf_lt_length_iff.mpr haS
        have hib := List.idxOf_lt_length_iff.mpr hbS
        have hga : (⟨S[S.idxOf a.1]'hia, hS.2 _ (List.getElem_mem hia)⟩ : Fin n) = a :=
          Fin.ext (List.getElem_idxOf hia)
        have hgb : (⟨S[S.idxOf b.1]'hib, hS.2 _ (List.getElem_mem hib)⟩ : Fin n) = b :=
          Fin.ext (List.getElem_idxOf hib)
        have hfa : (f a).1 = φ[S.idxOf a.1]'(hφl ▸ hia) := by
          rw [hf_S a haS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hφl ▸ hia),
            Option.getD_some]
        have hfb : (f b).1 = φ[S.idxOf b.1]'(hφl ▸ hib) := by
          rw [hf_S b hbS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hφl ▸ hib),
            Option.getD_some]
        refine ⟨fun he hfeq ↦ ?_, fun ha' ↦ ?_⟩
        · have hne := hprop.1 ⟨S.idxOf a.1, hia⟩ ⟨S.idxOf b.1, hib⟩ (by rwa [hga, hgb])
          exact hne (by rw [← hfa, ← hfb, hfeq])
        · apply Fin.lt_def.mpr
          rw [hfa, hfb]
          exact hprop.2 ⟨S.idxOf a.1, hia⟩ ⟨S.idxOf b.1, hib⟩ (by rwa [hga, hgb])
      rcases ha with haS | haC <;> rcases hb with hbS | hbC
      · exact hS_case haS hbS
      · by_cases hbv : b = v
        · subst hbv
          refine ⟨fun he ↦ ?_, fun harc ↦ ?_⟩
          · have haS₀ := hmem_S₀_of_adj haS hvC (Or.inl he)
            have hvx := xpValidExt_spec hv_lt hval a haS₀
            intro hfeq
            have h1 := congrArg Fin.val hfeq
            rw [hf_S a haS, hf_v] at h1
            exact hvx.1 he h1
          · have haS₀ := hmem_S₀_of_adj haS hvC (Or.inr (Or.inl harc))
            have hvx := xpValidExt_spec hv_lt hval a haS₀
            exact Fin.lt_def.mpr (by rw [hf_S a haS, hf_v]; exact hvx.2.1 harc)
        · have hcr := hchild_rep b hbC hbv
          set r := (xpComp G V S₁ b.1).headD n
          refine ⟨fun he ↦ ?_, fun harc ↦ ?_⟩
          · have haS₁ : a.1 ∈ S₁ := (mem_xpInsert_iff hS₀.2 hv_lt a.1).mpr
              (Or.inr (hmem_S₀_of_adj haS hbC (Or.inl he)))
            rw [hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 a (Or.inl haS₁),
              hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 b (Or.inr hcr.2.2.2)]
            exact hfZ_edge r hcr.1 hcr.2.1 hcr.2.2.1 a b (Or.inl haS₁) (Or.inr hcr.2.2.2) he
          · have haS₁ : a.1 ∈ S₁ := (mem_xpInsert_iff hS₀.2 hv_lt a.1).mpr
              (Or.inr (hmem_S₀_of_adj haS hbC (Or.inr (Or.inl harc))))
            rw [hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 a (Or.inl haS₁),
              hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 b (Or.inr hcr.2.2.2)]
            exact hfZ_arc r hcr.1 hcr.2.1 hcr.2.2.1 a b (Or.inl haS₁) (Or.inr hcr.2.2.2) harc
      · by_cases hav : a = v
        · subst hav
          refine ⟨fun he ↦ ?_, fun harc ↦ ?_⟩
          · have hbS₀ := hmem_S₀_of_adj hbS hvC (Or.inl he.symm)
            have hvx := xpValidExt_spec hv_lt hval b hbS₀
            intro hfeq
            have h1 := congrArg Fin.val hfeq
            rw [hf_v, hf_S b hbS] at h1
            exact hvx.1 he.symm h1.symm
          · have hbS₀ := hmem_S₀_of_adj hbS hvC (Or.inr (Or.inr harc))
            have hvx := xpValidExt_spec hv_lt hval b hbS₀
            exact Fin.lt_def.mpr (by rw [hf_v, hf_S b hbS]; exact hvx.2.2 harc)
        · have hcr := hchild_rep a haC hav
          set r := (xpComp G V S₁ a.1).headD n
          refine ⟨fun he ↦ ?_, fun harc ↦ ?_⟩
          · have hbS₁ : b.1 ∈ S₁ := (mem_xpInsert_iff hS₀.2 hv_lt b.1).mpr
              (Or.inr (hmem_S₀_of_adj hbS haC (Or.inl he.symm)))
            rw [hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 a (Or.inr hcr.2.2.2),
              hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 b (Or.inl hbS₁)]
            exact hfZ_edge r hcr.1 hcr.2.1 hcr.2.2.1 a b (Or.inr hcr.2.2.2) (Or.inl hbS₁) he
          · have hbS₁ : b.1 ∈ S₁ := (mem_xpInsert_iff hS₀.2 hv_lt b.1).mpr
              (Or.inr (hmem_S₀_of_adj hbS haC (Or.inr (Or.inr harc))))
            rw [hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 a (Or.inr hcr.2.2.2),
              hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 b (Or.inl hbS₁)]
            exact hfZ_arc r hcr.1 hcr.2.1 hcr.2.2.1 a b (Or.inr hcr.2.2.2) (Or.inl hbS₁) harc
      · by_cases hav : a = v
        · subst hav
          by_cases hbv : b = v
          · subst hbv
            exact ⟨fun he ↦ (he.ne rfl).elim,
            fun ha ↦ (PaperLib.Digraph.isLoopless_iff.mp (xpGraph G).arc_loopless _ ha).elim⟩
          · have hcr := hchild_rep b hbC hbv
            set r := (xpComp G V S₁ b.1).headD n
            have hvS₁ : v.1 ∈ S₁ := (mem_xpInsert_iff hS₀.2 hv_lt v.1).mpr (Or.inl rfl)
            rw [hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 v (Or.inl hvS₁),
              hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 b (Or.inr hcr.2.2.2)]
            exact ⟨hfZ_edge r hcr.1 hcr.2.1 hcr.2.2.1 v b (Or.inl hvS₁) (Or.inr hcr.2.2.2),
              hfZ_arc r hcr.1 hcr.2.1 hcr.2.2.1 v b (Or.inl hvS₁) (Or.inr hcr.2.2.2)⟩
        · by_cases hbv : b = v
          · subst hbv
            have hcr := hchild_rep a haC hav
            set r := (xpComp G V S₁ a.1).headD n
            have hvS₁ : v.1 ∈ S₁ := (mem_xpInsert_iff hS₀.2 hv_lt v.1).mpr (Or.inl rfl)
            rw [hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 a (Or.inr hcr.2.2.2),
              hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 v (Or.inl hvS₁)]
            exact ⟨hfZ_edge r hcr.1 hcr.2.1 hcr.2.2.1 a v (Or.inr hcr.2.2.2) (Or.inl hvS₁),
              hfZ_arc r hcr.1 hcr.2.1 hcr.2.2.1 a v (Or.inr hcr.2.2.2) (Or.inl hvS₁)⟩
          · have hcr := hchild_rep a haC hav
            set r := (xpComp G V S₁ a.1).headD n
            have hcha := xpComp_child_subset hS huS (u := ⟨u, hu_lt⟩) (v := v) (z := a) hvC haC hav
            have hchb := xpComp_child_subset hS huS (u := ⟨u, hu_lt⟩) (v := v) (z := b) hvC hbC hbv
            have hb_in_r : (xpGraph G).underlyingGraph.Adj a b → b.1 ∈ xpComp G V S₁ r := by
              intro hadj
              have hadj_ind : ((xpGraph G).underlyingGraph.induce (xpComplSet G S₁)).Adj
                  ⟨a, hcha.1⟩ ⟨b, hchb.1⟩ := hadj
              have hrb : b.1 ∈ xpComp G V S₁ a.1 :=
                (mem_xpComp_iff a hcha.1 b.1).mpr ⟨b.2, hcha.1, hchb.1, hadj_ind.reachable⟩
              have hreq := (xpComp_headD_fixed a hcha.1).2.2.1
              rwa [hreq]
            refine ⟨fun he ↦ ?_, fun harc ↦ ?_⟩
            · have hbR := hb_in_r (Or.inl he)
              rw [hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 a (Or.inr hcr.2.2.2),
                hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 b (Or.inr hbR)]
              exact hfZ_edge r hcr.1 hcr.2.1 hcr.2.2.1 a b (Or.inr hcr.2.2.2) (Or.inr hbR) he
            · have hbR := hb_in_r (Or.inr (Or.inl harc))
              rw [hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 a (Or.inr hcr.2.2.2),
                hf_eq_fZ r hcr.1 hcr.2.1 hcr.2.2.1 b (Or.inr hbR)]
              exact hfZ_arc r hcr.1 hcr.2.1 hcr.2.2.1 a b (Or.inr hcr.2.2.2) (Or.inr hbR) harc
    exact ⟨f, fun a b ha hb ↦ (hvalid_rel a b ha hb).1, fun a b ha hb ↦ (hvalid_rel a b ha hb).2,
      hf_S⟩

/-- Unconditional soundness of `xpAllDP`: `xpAllDP G G.vertices.dedup k w P = true` implies
`G.toMixedGraph.Colorable k` (for any `w` and `P`). -/
theorem colorable_of_xpAllDP {G : MixedGraphInstance} {k w P : ℕ}
    (h : xpAllDP G G.vertices.dedup k w P = true) :
    G.toMixedGraph.Colorable k := by
  rw [← xpGraph_colorable_iff]
  set V := G.vertices.dedup
  set n := V.length
  rw [xpAllDP_eq_true_iff] at h
  classical
  have hcomp_col : ∀ (r : ℕ), r < n → (xpComp G V [] r).headD n = r →
      ∃ f : Fin n → Fin k,
        (∀ a b : Fin n, a.1 ∈ xpComp G V [] r → b.1 ∈ xpComp G V [] r →
          (xpGraph G).Edge a b → f a ≠ f b) ∧
        (∀ a b : Fin n, a.1 ∈ xpComp G V [] r → b.1 ∈ xpComp G V [] r →
          (xpGraph G).Arc a b → f a < f b) := by
    intro r hr hhd
    have hmem : (([], r), []) ∈ xpGoodColAt G V k w P n := h r hr hhd
    obtain ⟨f, he, ha, _⟩ := xpGoodColAt_sound n [] r [] hmem
    exact ⟨f, fun a b haC hbC ↦ he a b (Or.inr haC) (Or.inr hbC),
      fun a b haC hbC ↦ ha a b (Or.inr haC) (Or.inr hbC)⟩
  choose fR hfR_edge hfR_arc using hcomp_col
  refine ⟨{
    color := fun a ↦
      let hf := xpComp_headD_fixed a (List.not_mem_nil (a := a.1))
      fR ((xpComp G V [] a.1).headD n) hf.1 hf.2.2.2 a
    valid_edge := fun {a b} he ↦ by
      have hadj : ((xpGraph G).underlyingGraph.induce (xpComplSet G [])).Adj
          ⟨a, List.not_mem_nil⟩ ⟨b, List.not_mem_nil⟩ := Or.inl he
      have hb_in : b.1 ∈ xpComp G V [] a.1 :=
        (mem_xpComp_iff a List.not_mem_nil b.1).mpr
          ⟨b.2, List.not_mem_nil, List.not_mem_nil, hadj.reachable⟩
      have hceq : xpComp G V [] b.1 = xpComp G V [] a.1 :=
        xpComp_eq_of_mem List.not_mem_nil hb_in
      have hfA := xpComp_headD_fixed a List.not_mem_nil
      have ha_in_r : a.1 ∈ xpComp G V [] ((xpComp G V [] a.1).headD n) := by
        rw [hfA.2.2.1]; exact self_mem_xpComp a List.not_mem_nil
      have hb_in_r : b.1 ∈ xpComp G V [] ((xpComp G V [] a.1).headD n) := by
        rw [hfA.2.2.1]; exact hb_in
      simp only [hceq]
      exact hfR_edge _ hfA.1 hfA.2.2.2 a b ha_in_r hb_in_r he
    valid_arc := fun {a b} harc ↦ by
      have hadj : ((xpGraph G).underlyingGraph.induce (xpComplSet G [])).Adj
          ⟨a, List.not_mem_nil⟩ ⟨b, List.not_mem_nil⟩ := Or.inr (Or.inl harc)
      have hb_in : b.1 ∈ xpComp G V [] a.1 :=
        (mem_xpComp_iff a List.not_mem_nil b.1).mpr
          ⟨b.2, List.not_mem_nil, List.not_mem_nil, hadj.reachable⟩
      have hceq : xpComp G V [] b.1 = xpComp G V [] a.1 :=
        xpComp_eq_of_mem List.not_mem_nil hb_in
      have hfA := xpComp_headD_fixed a List.not_mem_nil
      have ha_in_r : a.1 ∈ xpComp G V [] ((xpComp G V [] a.1).headD n) := by
        rw [hfA.2.2.1]; exact self_mem_xpComp a List.not_mem_nil
      have hb_in_r : b.1 ∈ xpComp G V [] ((xpComp G V [] a.1).headD n) := by
        rw [hfA.2.2.1]; exact hb_in
      simp only [hceq]
      exact hfR_arc _ hfA.1 hfA.2.2.2 a b ha_in_r hb_in_r harc }⟩

private theorem xpGoodColAt_complete {G : MixedGraphInstance} {k w P : ℕ}
    (hk : k ≤ G.vertices.dedup.length)
    (hP : (G.vertices.dedup.length + 1) ^ (2 * w + 4) ≤ P) :
    ∀ m ≤ G.vertices.dedup.length,
      let V := G.vertices.dedup
      let good := xpGoodColAt G V k w P m
      good.Nodup ∧
      (∀ e ∈ good, IsSortedSubset V.length e.1.1 ∧ e.1.1.length ≤ w + 1 ∧
        e.1.2 < V.length ∧ e.1.2 ∉ e.1.1 ∧ (xpComp G V e.1.1 e.1.2).headD V.length = e.1.2 ∧
        0 < (xpComp G V e.1.1 e.1.2).length ∧ (xpComp G V e.1.1 e.1.2).length ≤ m ∧
        e.2.length = e.1.1.length ∧ ∀ c ∈ e.2, c < k) ∧
      (∀ (S : List ℕ) (u : ℕ) (φ : List ℕ),
        IsSortedSubset V.length S → S.length ≤ w + 1 → u < V.length → u ∉ S →
        (xpComp G V S u).headD V.length = u → (xpComp G V S u).length ≤ m →
        φ.length = S.length → (∀ c ∈ φ, c < k) → xpProperOn G V S φ = true →
        let C := xpComp G V S u
        let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
        (((S, u), φ) ∈ good ↔
          S₀.length ≤ w ∧
            ∃ v ∈ C, ∃ cv < k,
              xpValidExt G V S φ S₀ v cv = true ∧
              let S₁ := xpInsert V.length S₀ v
              let φ₁ := xpExtendCol S φ v cv S₁
              ∀ z ∈ C, z ≠ v → (xpComp G V S₁ z).headD V.length = z →
                ((S₁, z), φ₁) ∈ good)) := by
  set V := G.vertices.dedup
  set n := V.length
  have hPsub : (n + 1) ^ (w + 1) ≤ P :=
    (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)).trans hP
  obtain ⟨hnd_sub, hmem_sub⟩ := xpSubsets_complete hPsub
  have hPcol : ∀ S : List ℕ, S.length ≤ w + 1 → k ^ S.length ≤ P := fun S hSl ↦ by
    calc k ^ S.length ≤ (n + 1) ^ S.length := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + 1) ^ (2 * w + 4) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
      _ ≤ P := hP
  intro m hm
  induction m with
  | zero =>
    simp only [xpGoodColAt, List.range_zero, List.foldl_nil]
    refine ⟨List.nodup_nil, (fun _ h ↦ nomatch h), fun S u φ _ _ hu huS _ hlen _ _ _ ↦ ?_⟩
    have hpos : 0 < (xpComp G V S u).length :=
      List.length_pos_of_mem (self_mem_xpComp ⟨u, hu⟩ huS)
    omega
  | succ m ih =>
    obtain ⟨hnd_prev, hinv_prev, hiff_prev⟩ := ih (by omega)
    have hstep : xpGoodColAt G V k w P (m + 1) =
        let good := xpGoodColAt G V k w P m
        let newly := (xpSubsets n w P).flatMap fun S ↦
          let cols := (xpColorings k S P).filter fun φ ↦ xpProperOn G V S φ
          ((List.range n).filter fun u ↦
            !decide (u ∈ S) &&
              let C := xpComp G V S u
              decide (C.headD n = u) && decide (C.length = m + 1)).flatMap fun u ↦
            let C := xpComp G V S u
            let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
            if decide (S₀.length ≤ w) then
              (cols.filter fun φ ↦
                C.any fun v ↦
                  (List.range k).any fun cv ↦
                    xpValidExt G V S φ S₀ v cv &&
                      let S₁ := xpInsert n S₀ v
                      let φ₁ := xpExtendCol S φ v cv S₁
                      (C.filter fun z ↦
                        decide (z ≠ v) &&
                          decide ((xpComp G V S₁ z).headD n = z)).all fun z ↦
                          decide (((S₁, z), φ₁) ∈ good)).map fun φ ↦ ((S, u), φ)
            else []
        (good ++ newly).take P := by
      simp [xpGoodColAt, List.range_succ, List.foldl_append, n]
    dsimp only
    rw [hstep]
    set good := xpGoodColAt G V k w P m
    set newly := (xpSubsets n w P).flatMap fun S ↦
      let cols := (xpColorings k S P).filter fun φ ↦ xpProperOn G V S φ
      ((List.range n).filter fun u ↦
        !decide (u ∈ S) &&
          let C := xpComp G V S u
          decide (C.headD n = u) && decide (C.length = m + 1)).flatMap fun u ↦
        let C := xpComp G V S u
        let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
        if decide (S₀.length ≤ w) then
          (cols.filter fun φ ↦
            C.any fun v ↦
              (List.range k).any fun cv ↦
                xpValidExt G V S φ S₀ v cv &&
                  let S₁ := xpInsert n S₀ v
                  let φ₁ := xpExtendCol S φ v cv S₁
                  (C.filter fun z ↦
                    decide (z ≠ v) &&
                      decide ((xpComp G V S₁ z).headD n = z)).all fun z ↦
                      decide (((S₁, z), φ₁) ∈ good)).map fun φ ↦ ((S, u), φ)
        else []
    have hmem_new : ∀ (S : List ℕ) (u : ℕ) (φ : List ℕ),
        ((S, u), φ) ∈ newly ↔
          IsSortedSubset n S ∧ S.length ≤ w + 1 ∧ u < n ∧ u ∉ S ∧
          (xpComp G V S u).headD n = u ∧ (xpComp G V S u).length = m + 1 ∧
          φ.length = S.length ∧ (∀ c ∈ φ, c < k) ∧ xpProperOn G V S φ = true ∧
          (let C := xpComp G V S u
           let S₀ := S.filter fun s ↦ C.any fun c ↦ xpUndirAdj G V s c
           S₀.length ≤ w ∧
             ∃ v ∈ C, ∃ cv < k,
               xpValidExt G V S φ S₀ v cv = true ∧
               let S₁ := xpInsert n S₀ v
               let φ₁ := xpExtendCol S φ v cv S₁
               ∀ z ∈ C, z ≠ v → (xpComp G V S₁ z).headD n = z → ((S₁, z), φ₁) ∈ good) := by
      intro S u φ
      constructor
      · intro h
        simp only [newly, List.mem_flatMap] at h
        obtain ⟨S', hS', u', hu', hφ'⟩ := h
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not] at hu'
        split_ifs at hφ' with hS₀_le
        · simp only [decide_eq_true_eq] at hS₀_le
          simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.any_eq_true,
            List.mem_range, List.all_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hφ'
          obtain ⟨φ', ⟨⟨hφc, hφp⟩, v, hvC, cv, hcv, hval, hall⟩, ⟨rfl, rfl⟩, rfl⟩ := hφ'
          obtain ⟨hSs, hSlen⟩ := (hmem_sub S').mp hS'
          obtain ⟨hφl, hφlt⟩ := (xpColorings_complete (hPcol S' hSlen)).2 φ' |>.mp hφc
          exact ⟨hSs, hSlen, hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2, hφl, hφlt, hφp, hS₀_le,
            v, hvC, cv, hcv, hval, fun z hz hzv hhd_z ↦ hall z ⟨hz, hzv, hhd_z⟩⟩
        · exact nomatch hφ'
      · rintro ⟨hSs, hSlen, hu_lt, huS, hhd, hclen, hφl, hφlt, hφp, hS₀_le,
          v, hvC, cv, hcv, hval, hall⟩
        simp only [newly, List.mem_flatMap]
        refine ⟨S, (hmem_sub S).mpr ⟨hSs, hSlen⟩, u, ?_, ?_⟩
        · simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, decide_eq_false_iff_not]
          exact ⟨hu_lt, huS, hhd, hclen⟩
        · simp only [decide_eq_true hS₀_le, ↓reduceIte, List.mem_map, List.mem_filter,
            Bool.and_eq_true, List.any_eq_true, List.mem_range, List.all_eq_true,
            decide_eq_true_eq]
          refine ⟨φ, ⟨⟨(xpColorings_complete (hPcol S hSlen)).2 φ |>.mpr ⟨hφl, hφlt⟩, hφp⟩,
            v, hvC, cv, hcv, hval, fun z hz ↦ hall z hz.1 hz.2.1 hz.2.2⟩, rfl⟩
    have hnd_new : newly.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun S hS ↦ ?_, ?_⟩
      · obtain ⟨_, hSlen⟩ := (hmem_sub S).mp hS
        have hnd_c := (xpColorings_complete (hPcol S hSlen)).1.filter fun φ ↦
          xpProperOn G V S φ
        rw [List.nodup_flatMap]
        refine ⟨fun u _ ↦ ?_, ?_⟩
        · dsimp only
          split_ifs
          · exact (hnd_c.filter _).map fun a b h ↦ by simpa using h
          · exact List.nodup_nil
        · refine (List.nodup_range.filter _).imp_of_mem fun {u₁ u₂} _ _ hne e h1 h2 ↦ ?_
          dsimp only at h1 h2
          split_ifs at h1 h2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
            obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
            exact hne (congrArg (fun x ↦ x.1.2) heq).symm
          · exact nomatch h2
          · exact nomatch h1
          · exact nomatch h1
      · refine hnd_sub.imp_of_mem fun {S₁ S₂} _ _ hne e h1 h2 ↦ ?_
        obtain ⟨_, _, h1'⟩ := List.mem_flatMap.mp h1
        obtain ⟨_, _, h2'⟩ := List.mem_flatMap.mp h2
        dsimp only at h1' h2'
        split_ifs at h1' h2'
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1'
          obtain ⟨_, _, heq⟩ := List.mem_map.mp h2'
          exact hne (congrArg (fun x ↦ x.1.1) heq).symm
        · exact nomatch h2'
        · exact nomatch h1'
        · exact nomatch h1'
    have hnd_app : (good ++ newly).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd_prev, hnd_new, fun a ha b hb hab ↦ ?_⟩
      subst hab
      have h1 := (hinv_prev a ha).2.2.2.2.2.2.1
      have h2 := ((hmem_new a.1.1 a.1.2 a.2).mp hb).2.2.2.2.2.1
      omega
    have hlen_app : (good ++ newly).length ≤ P := by
      let enc (e : (List ℕ × ℕ) × List ℕ) :
          (Fin (w + 1) → Fin (n + 1)) × Fin (n + 1) × (Fin (w + 1) → Fin (n + 1)) :=
        (fun i ↦ if hi : i.1 < e.1.1.length then
            ⟨min e.1.1[i.1] n, Nat.lt_succ_of_le (min_le_right _ _)⟩
          else ⟨n, Nat.lt_succ_self n⟩,
         ⟨min e.1.2 n, Nat.lt_succ_of_le (min_le_right _ _)⟩,
         fun i ↦ if hi : i.1 < e.2.length then
            ⟨min e.2[i.1] n, Nat.lt_succ_of_le (min_le_right _ _)⟩
          else ⟨n, Nat.lt_succ_self n⟩)
      have hall_inv : ∀ e ∈ good ++ newly,
          IsSortedSubset n e.1.1 ∧ e.1.1.length ≤ w + 1 ∧ e.1.2 < n ∧
          e.2.length = e.1.1.length ∧ ∀ c ∈ e.2, c < k := by
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨a, b, c, _, _, _, _, d, f⟩ := hinv_prev e h1; exact ⟨a, b, c, d, f⟩
        · obtain ⟨a, b, c, _, _, _, d, f, _⟩ := (hmem_new e.1.1 e.1.2 e.2).mp h2
          exact ⟨a, b, c, d, f⟩
      have hinj : Set.InjOn enc (good ++ newly).toFinset := by
        intro e₁ h1 e₂ h2 heq
        obtain ⟨hs1, hl1, hu1, hφl1, hφlt1⟩ := hall_inv e₁ (List.mem_toFinset.mp h1)
        obtain ⟨hs2, hl2, hu2, hφl2, hφlt2⟩ := hall_inv e₂ (List.mem_toFinset.mp h2)
        have hS_eq : e₁.1.1 = e₂.1.1 := by
          have h1eq := congrArg Prod.fst heq
          have hlen_eq : e₁.1.1.length = e₂.1.1.length := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h := congrFun h1eq ⟨e₁.1.1.length, by omega⟩
              dsimp only [enc] at h
              simp only [lt_irrefl, ↓reduceDIte, hlt, Fin.mk.injEq] at h
              have := hs2.2 _ (List.getElem_mem hlt); omega
            · have h := congrFun h1eq ⟨e₂.1.1.length, by omega⟩
              dsimp only [enc] at h
              simp only [lt_irrefl, ↓reduceDIte, hgt, Fin.mk.injEq] at h
              have := hs1.2 _ (List.getElem_mem hgt); omega
          refine List.ext_getElem hlen_eq fun i hi1 hi2 ↦ ?_
          have h := congrFun h1eq ⟨i, by omega⟩
          dsimp only [enc] at h
          simp only [hi1, hi2, ↓reduceDIte, Fin.mk.injEq] at h
          have := hs1.2 _ (List.getElem_mem hi1)
          have := hs2.2 _ (List.getElem_mem hi2)
          omega
        have hu_eq : e₁.1.2 = e₂.1.2 := by
          have h := congrArg (fun x ↦ x.2.1.1) heq
          dsimp only [enc] at h
          omega
        have hφ_eq : e₁.2 = e₂.2 := by
          have h2eq := congrArg (fun x ↦ x.2.2) heq
          have hlen_eq : e₁.2.length = e₂.2.length := by rw [hφl1, hφl2, hS_eq]
          refine List.ext_getElem hlen_eq fun i hi1 hi2 ↦ ?_
          have h := congrFun h2eq ⟨i, by omega⟩
          dsimp only [enc] at h
          simp only [hi1, hi2, ↓reduceDIte, Fin.mk.injEq] at h
          have := hφlt1 _ (List.getElem_mem hi1)
          have := hφlt2 _ (List.getElem_mem hi2)
          omega
        exact Prod.ext (Prod.ext hS_eq hu_eq) hφ_eq
      have hcard := Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
      rw [List.toFinset_card_of_nodup hnd_app, Finset.card_univ] at hcard
      have hcard_rhs : Fintype.card
          ((Fin (w + 1) → Fin (n + 1)) × Fin (n + 1) × (Fin (w + 1) → Fin (n + 1))) =
          (n + 1) ^ (2 * w + 3) := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        calc (n + 1) ^ (w + 1) * ((n + 1) * (n + 1) ^ (w + 1))
            = (n + 1) ^ (w + 1) * (n + 1) ^ (w + 2) := by rw [← pow_succ']
          _ = (n + 1) ^ ((w + 1) + (w + 2)) := by rw [← pow_add]
          _ = (n + 1) ^ (2 * w + 3) := by congr 1; omega
      rw [hcard_rhs] at hcard
      exact hcard.trans ((Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)).trans hP)
    rw [List.take_of_length_le hlen_app]
    refine ⟨hnd_app, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨a, b, c, d, f, g, h, p, q⟩ := hinv_prev e h1
        exact ⟨a, b, c, d, f, g, h.trans (Nat.le_succ m), p, q⟩
      · obtain ⟨a, b, c, d, f, g, h, p, _⟩ := (hmem_new e.1.1 e.1.2 e.2).mp h2
        exact ⟨a, b, c, d, f, by omega, g.le, h, p⟩
    · intro S u φ hS hSlen hu huS hhd hclen hφl hφlt hφp
      rw [List.mem_append]
      have hchild_lt : ∀ v ∈ xpComp G V S u, ∀ cv : ℕ, ∀ z ∈ xpComp G V S u, z ≠ v →
          let S₀ := S.filter fun s ↦ (xpComp G V S u).any fun c ↦ xpUndirAdj G V s c
          let S₁ := xpInsert n S₀ v
          let φ₁ := xpExtendCol S φ v cv S₁
          ((S₁, z), φ₁) ∈ good ++ newly ↔ ((S₁, z), φ₁) ∈ good := by
        intro v hv cv z hz hzv
        have hv_lt : v < n := (isSortedSubset_xpComp G S u).2 v hv
        have hz_lt : z < n := (isSortedSubset_xpComp G S u).2 z hz
        have hch := xpComp_child_subset hS huS (u := ⟨u, hu⟩) (v := ⟨v, hv_lt⟩) (z := ⟨z, hz_lt⟩)
          hv hz (fun h ↦ hzv (congrArg Fin.val h))
        dsimp only
        rw [List.mem_append]
        refine ⟨fun h ↦ h.resolve_right fun hnew ↦ ?_, Or.inl⟩
        have hlen_ch := ((hmem_new _ _ _).mp hnew).2.2.2.2.2.1
        have hlt_ch : (xpComp G V (xpInsert n
            (S.filter fun s ↦ (xpComp G V S u).any fun c ↦ xpUndirAdj G V s c) v) z).length <
            (xpComp G V S u).length := hch.2.2
        omega
      rcases Nat.lt_or_eq_of_le hclen with hlt | heq
      · have hnot_new : ((S, u), φ) ∉ newly := fun hnew ↦ by
          have := ((hmem_new S u φ).mp hnew).2.2.2.2.2.1; omega
        have hp_iff := hiff_prev S u φ hS hSlen hu huS hhd (by omega) hφl hφlt hφp
        dsimp only at hp_iff
        rw [or_iff_left hnot_new, hp_iff]
        refine and_congr_right fun _ ↦ exists_congr fun v ↦ and_congr_right fun hv ↦
          exists_congr fun cv ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
            forall_congr' fun z ↦ imp_congr_right fun hz ↦ imp_congr_right fun hzv ↦
              imp_congr_right fun _ ↦ (hchild_lt v hv cv z hz hzv).symm
      · have hnot_prev : ((S, u), φ) ∉ good := fun hp ↦ by
          have := (hinv_prev ((S, u), φ) hp).2.2.2.2.2.2.1; dsimp only at this; omega
        rw [or_iff_right hnot_prev, hmem_new]
        dsimp only [n] at *
        simp only [hS, hSlen, hu, huS, not_false_eq_true, hhd, heq, hφl, hφp, true_and]
        rw [and_iff_right hφlt]
        refine and_congr_right fun _ ↦ exists_congr fun v ↦ and_congr_right fun hv ↦
          exists_congr fun cv ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
            forall_congr' fun z ↦ imp_congr_right fun hz ↦ imp_congr_right fun hzv ↦
              imp_congr_right fun _ ↦ (hchild_lt v hv cv z hz hzv).symm

/-- Completeness of `xpAllDP` given `xpAllHasTD`: whenever `k ≤ n`, `P ≥ (n + 1) ^ (2 * w + 4)`,
`xpAllHasTD G V w P = true`, and `G.toMixedGraph.Colorable k`, then `xpAllDP G V k w P = true`. -/
theorem xpAllDP_of_xpAllHasTD_and_colorable {G : MixedGraphInstance} {k w P : ℕ}
    (hk : k ≤ G.vertices.dedup.length)
    (hP : (G.vertices.dedup.length + 1) ^ (2 * w + 4) ≤ P)
    (htd : xpAllHasTD G G.vertices.dedup w P = true)
    (hcol : G.toMixedGraph.Colorable k) :
    xpAllDP G G.vertices.dedup k w P = true := by
  set V := G.vertices.dedup
  set n := V.length
  obtain ⟨c⟩ := (xpGraph_colorable_iff G k).mpr hcol
  have hPtd : (n + 1) ^ (w + 2) ≤ P :=
    (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)).trans hP
  obtain ⟨_, hinv_td, hiff_td⟩ := xpGoodTDAt_spec hPtd n le_rfl
  obtain ⟨_, _, hiff_col⟩ := xpGoodColAt_complete hk hP n le_rfl
  let colOf (S : List ℕ) : List ℕ :=
    S.map fun s ↦ if hs : s < n then (c.color ⟨s, hs⟩).1 else 0
  have hcolOf_len : ∀ S : List ℕ, (colOf S).length = S.length := fun S ↦ List.length_map _
  have hcolOf_lt : ∀ S : List ℕ, IsSortedSubset n S → ∀ d ∈ colOf S, d < k := by
    intro S hS d hd
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
    have hlt := hS.2 s hs
    simp only [hlt, ↓reduceDIte]
    exact (c.color ⟨s, hlt⟩).2
  have hcolOf_prop : ∀ S : List ℕ, IsSortedSubset n S → xpProperOn G V S (colOf S) = true := by
    intro S hS
    rw [xpProperOn_eq_true_iff hS (hcolOf_len S)]
    refine ⟨fun i j he ↦ ?_, fun i j ha ↦ ?_⟩
    · simp only [colOf, List.getElem_map, hS.2 _ (List.getElem_mem i.2),
        hS.2 _ (List.getElem_mem j.2), ↓reduceDIte]
      exact fun heq ↦ c.valid_edge he (Fin.ext heq)
    · simp only [colOf, List.getElem_map, hS.2 _ (List.getElem_mem i.2),
        hS.2 _ (List.getElem_mem j.2), ↓reduceDIte]
      exact Fin.lt_def.mp (c.valid_arc ha)
  have hcolOf_getD : ∀ (S : List ℕ), IsSortedSubset n S → ∀ s : Fin n, s.1 ∈ S →
      (colOf S).getD (S.idxOf s.1) 0 = (c.color s).1 := by
    intro S hS s hs
    have hi : S.idxOf s.1 < S.length := List.idxOf_lt_length_iff.mpr hs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcolOf_len S ▸ hi), Option.getD_some]
    simp only [colOf, List.getElem_map, List.getElem_idxOf hi, s.2, ↓reduceDIte, Fin.eta]
  have hkey : ∀ (sz : ℕ) (S : List ℕ) (u : ℕ),
      (S, u) ∈ xpGoodTDAt G V w P n → (xpComp G V S u).length = sz →
      ((S, u), colOf S) ∈ xpGoodColAt G V k w P n := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | ind sz ih =>
      intro S u hmem hclen
      obtain ⟨hS, hSlen, hu_lt, huS, hhd, _, hcle⟩ := hinv_td (S, u) hmem
      obtain ⟨hS₀_le, vVal, hvC, hall_td⟩ := (hiff_td S u hS hSlen hu_lt huS hhd hcle).mp hmem
      have hc_iff := hiff_col S u (colOf S) hS hSlen hu_lt huS hhd hcle (hcolOf_len S)
        (hcolOf_lt S hS) (hcolOf_prop S hS)
      dsimp only at hc_iff
      rw [hc_iff]
      set C := xpComp G V S u
      set S₀ := S.filter fun s ↦ C.any fun x ↦ xpUndirAdj G V s x
      have hv_lt : vVal < n := (isSortedSubset_xpComp G S u).2 vVal hvC
      let v : Fin n := ⟨vVal, hv_lt⟩
      have hv_notS : vVal ∉ S := ((mem_xpComp_iff ⟨u, hu_lt⟩ huS vVal).mp hvC).2.2.1
      set S₁ := xpInsert n S₀ vVal
      have hS₀ : IsSortedSubset n S₀ := hS.filter _
      have hval_ext : xpValidExt G V S (colOf S) S₀ vVal (c.color v).1 = true := by
        rw [xpValidExt_eq_true_iff]
        intro s hs
        have hsS : s ∈ S := List.mem_of_mem_filter hs
        have hs_lt : s < n := hS.2 s hsS
        rw [hcolOf_getD S hS ⟨s, hs_lt⟩ hsS]
        exact ⟨fun he heq ↦ c.valid_edge ((xpEdgeBool_eq_true_iff G ⟨s, hs_lt⟩ v).mp he)
            (Fin.ext heq),
          fun ha ↦ Fin.lt_def.mp (c.valid_arc ((xpArcBool_eq_true_iff G ⟨s, hs_lt⟩ v).mp ha)),
          fun ha ↦ Fin.lt_def.mp (c.valid_arc ((xpArcBool_eq_true_iff G v ⟨s, hs_lt⟩).mp ha))⟩
      have hext_eq : xpExtendCol S (colOf S) vVal (c.color v).1 S₁ = colOf S₁ := by
        rw [xpExtendCol_eq]
        apply List.map_congr_left
        intro x hx
        rcases (mem_xpInsert_iff hS₀.2 hv_lt x).mp hx with rfl | hxS₀
        · simp [hv_lt, v]
        · have hxS : x ∈ S := List.mem_of_mem_filter hxS₀
          have hx_lt : x < n := hS.2 x hxS
          have hne : x ≠ vVal := fun h ↦ hv_notS (h ▸ hxS)
          simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, hx_lt, ↓reduceDIte]
          exact hcolOf_getD S hS ⟨x, hx_lt⟩ hxS
      refine ⟨hS₀_le, vVal, hvC, (c.color v).1, (c.color v).2, hval_ext, fun z hz hzv hhd_z ↦ ?_⟩
      rw [hext_eq]
      have hz_lt : z < n := (isSortedSubset_xpComp G S u).2 z hz
      have hch := xpComp_child_subset hS huS (u := ⟨u, hu_lt⟩) (v := v) (z := ⟨z, hz_lt⟩)
        hvC hz (fun h ↦ hzv (congrArg Fin.val h))
      exact ih (xpComp G V S₁ z).length (hclen ▸ hch.2.2) S₁ z (hall_td z hz hzv hhd_z) rfl
  rw [xpAllDP_eq_true_iff]
  rw [xpAllHasTD_eq_true_iff] at htd
  intro u hu1 hu2
  exact hkey (xpComp G V [] u).length [] u (htd u hu1 hu2) rfl

end Papers.arxiv_2604_15274
