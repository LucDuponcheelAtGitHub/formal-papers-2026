module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Wilson, "Rainbow paths in directed
   graphs", arXiv:2609.06706, https://arxiv.org/abs/2609.06706v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06706.ConnectorRouting

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rainbow Path Forest Stitching and Subdigraph Helpers

This module provides the combinatorial glue for the proof of the main rainbow path theorem in
Chase Wilson's "Rainbow paths in directed graphs" (`arXiv:2609.06706v2`):

1. Transport of out-degrees and robust out-expansion across vertex equivalences, together with
   double-counting extraction of high in-degree start vertices in almost-regular subdigraphs.
2. Extraction of a minimal rainbow prefix extension `P'` of `P` meeting a target vertex set at its
   unique terminal vertex `v₀`.
3. Iterative sequential splicing (`stitch_forest_with_connectors`) of `P'` with a vertex- and
   color-disjoint rainbow path forest using reservoir connector paths from `IsPathConnecterSample`.

## Main declarations

- `outDegree_eq_of_equiv`, `isRobustExtOutExpander_of_equiv`: transport of out-degrees and robust
  out-expansion along digraph isomorphisms.
- `exists_high_indegree_vertices`: double-counting lower bound on the number of high in-degree
  vertices in a digraph with bounded maximum in-degree and large minimum out-degree.
- `exists_minimal_extension_into_finset`: minimal prefix truncation of a rainbow path extension
  first entering a target `Finset`.
- `isRainbowPathFromTo_map_restrictVC`: lifting a rainbow directed path from `restrictVC` to the
  ambient digraph.
- `stitch_forest_with_connectors`: sequential splicing of an initial rainbow path `P'` and a
  disjoint rainbow path forest via reservoir connector paths.

## Source correspondence

- Assembly of `\label{main}` (`rainbow_path_final_paper.tex:620-656`, `arXiv:2609.06706v2`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_06706

open Finset

public section

section DigraphEquivAndDegreeHelpers

/-- Out-degrees are preserved under any bijection `e : W₁ ≃ W₂` respecting digraph adjacency. -/
lemma outDegree_eq_of_equiv {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {D₁ : Digraph W₁} {D₂ : Digraph W₂} (e : W₁ ≃ W₂)
    (hadj : ∀ x y, D₁.Adj x y ↔ D₂.Adj (e x) (e y)) (x : W₁) :
    D₁.outDegree x = D₂.outDegree (e x) := by
  rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard]
  rw [← Set.ncard_image_of_injective (D₁.outNeighborSet x) e.injective]
  congr 1
  ext y
  simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hadj x w).mp hw
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [hadj, e.apply_symm_apply]
    exact hy

/-- Robust `(ν, τ)`-out-expansion is preserved under any bijection `e : W₁ ≃ W₂` respecting
digraph adjacency. -/
lemma isRobustExtOutExpander_of_equiv {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {D₁ : Digraph W₁} {D₂ : Digraph W₂} (e : W₁ ≃ W₂)
    (hadj : ∀ x y, D₁.Adj x y ↔ D₂.Adj (e x) (e y)) {ν τ : ℝ}
    (hrob : IsRobustExtOutExpander D₁ ν τ) :
    IsRobustExtOutExpander D₂ ν τ := by
  classical
  rw [isRobustExtOutExpander_iff] at hrob ⊢
  have hcard_eq : Fintype.card W₁ = Fintype.card W₂ := Fintype.card_congr e
  intro U₂ hlow hhigh
  set U₁ : Finset W₁ := U₂.map e.symm.toEmbedding
  have hU₁_card : #U₁ = #U₂ := Finset.card_map _
  rw [← hcard_eq, ← hU₁_card] at hlow hhigh
  rw [← hcard_eq]
  have h1 := hrob U₁ hlow hhigh
  have himg_eq :
      e '' ((D₁.robustOutNeighborhood ν U₁ : Set W₁) \ (U₁ : Set W₁)) =
      (D₂.robustOutNeighborhood ν U₂ : Set W₂) \ (U₂ : Set W₂) := by
    ext y
    simp only [Set.mem_image, Set.mem_sdiff, Finset.mem_coe, Digraph.mem_robustOutNeighborhood_iff]
    constructor
    · rintro ⟨x, ⟨hx_rob, hx_not⟩, rfl⟩
      refine ⟨?_, fun hyU₂ ↦ hx_not (Finset.mem_map.mpr ⟨e x, hyU₂, e.symm_apply_apply x⟩)⟩
      rw [← hcard_eq]
      have h_in_eq : e '' (D₁.inNeighborSet x ∩ (U₁ : Set W₁)) =
          D₂.inNeighborSet (e x) ∩ (U₂ : Set W₂) := by
        ext z
        simp only [Set.mem_image, Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff, Finset.mem_coe,
          U₁, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨w, ⟨hwx, ⟨z', hz', hw_eq⟩⟩, rfl⟩
          have hz_eq : e w = z' := by rw [← hw_eq]; exact e.apply_symm_apply z'
          exact ⟨(hadj w x).mp hwx, hz_eq ▸ hz'⟩
        · rintro ⟨hzx, hzU₂⟩
          refine ⟨e.symm z, ⟨?_, ⟨z, hzU₂, rfl⟩⟩, e.apply_symm_apply z⟩
          rw [hadj, e.apply_symm_apply]
          exact hzx
      rw [← h_in_eq, Set.ncard_image_of_injective _ e.injective]
      exact hx_rob
    · rintro ⟨hy_rob, hy_not⟩
      refine ⟨e.symm y, ⟨?_, fun hxU₁ ↦ ?_⟩, e.apply_symm_apply y⟩
      · rw [hcard_eq]
        have h_in_eq : e '' (D₁.inNeighborSet (e.symm y) ∩ (U₁ : Set W₁)) =
            D₂.inNeighborSet y ∩ (U₂ : Set W₂) := by
          ext z
          simp only [Set.mem_image, Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff,
            Finset.mem_coe, U₁, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨w, ⟨hwx, ⟨z', hz', hw_eq⟩⟩, rfl⟩
            have hz_eq : e w = z' := by rw [← hw_eq]; exact e.apply_symm_apply z'
            have hadj' := (hadj w (e.symm y)).mp hwx
            rw [e.apply_symm_apply] at hadj'
            exact ⟨hadj', hz_eq ▸ hz'⟩
          · rintro ⟨hzy, hzU₂⟩
            refine ⟨e.symm z, ⟨?_, ⟨z, hzU₂, rfl⟩⟩, e.apply_symm_apply z⟩
            rw [hadj, e.apply_symm_apply, e.apply_symm_apply]
            exact hzy
        rw [← Set.ncard_image_of_injective _ e.injective, h_in_eq]
        exact hy_rob
      · rcases Finset.mem_map.mp hxU₁ with ⟨z, hzU₂, hzeq⟩
        have hyz : y = z := by
          have := congrArg e hzeq
          simpa using this.symm
        exact hy_not (hyz ▸ hzU₂)
  rwa [← himg_eq, Set.ncard_image_of_injective _ e.injective]

private lemma sum_inDegree_eq_sum_outDegree {W : Type*} [Fintype W] (D : Digraph W) :
    ∑ w : W, D.inDegree w = ∑ w : W, D.outDegree w := by
  classical
  have hin : ∀ v : W, D.inDegree v = ∑ u : W, if D.Adj u v then 1 else 0 := by
    intro v
    rw [Digraph.inDegree_eq_ncard, ← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1; ext u; simp [Digraph.mem_inNeighborSet_iff]
  have hout : ∀ u : W, D.outDegree u = ∑ v : W, if D.Adj u v then 1 else 0 := by
    intro u
    rw [Digraph.outDegree_eq_ncard, ← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1; ext v; simp [Digraph.mem_outNeighborSet_iff]
  simp_rw [hin, hout]
  exact Finset.sum_comm

/-- In any finite digraph `H` with minimum out-degree `≥ (3 / 4) * d'` and maximum in-degree
`≤ B_max * d'`, for any `θ ≤ 1 / 4` and `k_req` with `k_req * B_max ≤ |W| / 2`, at least `k_req`
vertices have in-degree at least `θ * d'`. -/
lemma exists_high_indegree_vertices {W : Type*} [Fintype W]
    (H : Digraph W) {d' B_max θ : ℝ} {k_req : ℕ}
    (hd' : 0 < d') (hB : 0 < B_max) (hθ : θ ≤ 1 / 4)
    (hout : ∀ w : W, (3 / 4) * d' ≤ (H.outDegree w : ℝ))
    (hin_max : ∀ w : W, (H.inDegree w : ℝ) ≤ B_max * d')
    (hk : (k_req : ℝ) * B_max ≤ (1 / 2) * (Fintype.card W : ℝ)) :
    k_req ≤ #(Finset.univ.filter fun w : W ↦ θ * d' ≤ (H.inDegree w : ℝ)) := by
  classical
  set n_W : ℝ := (Fintype.card W : ℝ)
  set High : Finset W := Finset.univ.filter fun w : W ↦ θ * d' ≤ (H.inDegree w : ℝ)
  set Low : Finset W := Finset.univ \ High
  have hsum_out : (3 / 4) * d' * n_W ≤ ∑ w : W, (H.outDegree w : ℝ) := by
    calc (3 / 4) * d' * n_W = ∑ _w : W, (3 / 4) * d' := by
          simp [n_W, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ w : W, (H.outDegree w : ℝ) := Finset.sum_le_sum fun w _ ↦ hout w
  have hsum_eq : ∑ w : W, (H.inDegree w : ℝ) = ∑ w : W, (H.outDegree w : ℝ) := by
    exact_mod_cast sum_inDegree_eq_sum_outDegree H
  have hunion : High ∪ Low = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ High)
  have hdisj : Disjoint High Low := disjoint_sdiff_self_right
  have hsum_in : ∑ w : W, (H.inDegree w : ℝ) ≤
      (#High : ℝ) * (B_max * d') + n_W * ((1 / 4) * d') := by
    rw [← hunion, Finset.sum_union hdisj]
    have hH : ∑ w ∈ High, (H.inDegree w : ℝ) ≤ (#High : ℝ) * (B_max * d') := by
      calc ∑ w ∈ High, (H.inDegree w : ℝ) ≤ ∑ _w ∈ High, (B_max * d') :=
            Finset.sum_le_sum fun w _ ↦ hin_max w
        _ = (#High : ℝ) * (B_max * d') := by simp [Finset.sum_const, nsmul_eq_mul]
    have hL : ∑ w ∈ Low, (H.inDegree w : ℝ) ≤ n_W * ((1 / 4) * d') := by
      have hLow_le : (#Low : ℝ) ≤ n_W := by
        dsimp [n_W]; exact Nat.cast_le.mpr (Finset.card_le_univ Low)
      calc ∑ w ∈ Low, (H.inDegree w : ℝ) ≤ ∑ _w ∈ Low, ((1 / 4) * d') := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hnot : ¬ (θ * d' ≤ (H.inDegree w : ℝ)) := by
              simp only [Low, High, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
                true_and] at hw
              exact hw
            have hθd : θ * d' ≤ (1 / 4) * d' := mul_le_mul_of_nonneg_right hθ (le_of_lt hd')
            linarith
        _ = (#Low : ℝ) * ((1 / 4) * d') := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n_W * ((1 / 4) * d') := mul_le_mul_of_nonneg_right hLow_le (by positivity)
    linarith
  have hhalf : ((1 / 2) * n_W) * d' ≤ ((#High : ℝ) * B_max) * d' := by linarith
  have hdiv : (1 / 2) * n_W ≤ (#High : ℝ) * B_max := le_of_mul_le_mul_right hhalf hd'
  have hk_le : (k_req : ℝ) * B_max ≤ (#High : ℝ) * B_max := le_trans hk hdiv
  exact Nat.cast_le.mp (le_of_mul_le_mul_right hk_le hB)

end DigraphEquivAndDegreeHelpers

section MinimalExtensionHelpers

private lemma getLast?_take_succ {V : Type*} {L : List V} {i : ℕ} (hi : i < L.length) :
    (L.take (i + 1)).getLast? = some L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < t.length := by simpa using hi
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      have hne : t.take (j + 1) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        omega
      cases hEq : t.take (j + 1) with
      | nil => exact absurd hEq hne
      | cons b bt =>
        rw [List.getLast?_cons_cons, ← hEq]
        exact ih hj

/-- Given a rainbow path `P` disjoint from `U₂` and a rainbow extension `Q₀` (`P <+: Q₀`) ending
in `U₂` using at most `K ≤ K_nat` additional edges, truncating `Q₀` at its first entry into `U₂`
yields a rainbow prefix `P'` (`P <+: P'`) ending at some `v₀ ∈ U₂` whose only vertex in `U₂` is
`v₀` and which introduces at most `K_nat` new colors beyond `P`. -/
lemma exists_minimal_extension_into_finset {V α : Type*} [DecidableEq α]
    {G : Digraph V} {c : V → V → α} {P Q₀ : List V} {U₂ : Finset V} {K : ℝ} {K_nat : ℕ}
    (hP : IsRainbowPath G c P) (hQ₀ : IsRainbowPath G c Q₀) (hPQ₀ : P <+: Q₀)
    (hdisjP : ∀ u ∈ U₂, u ∉ P)
    (hlen : (pathLength Q₀ - pathLength P : ℝ) ≤ K) (hK_lt : K ≤ (K_nat : ℝ))
    {u_init : V} (hu_init : u_init ∈ U₂) (hlast₀ : Q₀.getLast? = some u_init) :
    ∃ (P' : List V) (v₀ : V),
      v₀ ∈ U₂ ∧
      IsRainbowPath G c P' ∧
      P <+: P' ∧
      P'.getLast? = some v₀ ∧
      pathLength P ≤ pathLength P' ∧
      #((pathColors c P').toFinset \ (pathColors c P).toFinset) ≤ K_nat ∧
      ∀ x ∈ P', x ∈ U₂ → x = v₀ := by
  classical
  have hP_lt_Q₀ : P.length < Q₀.length := by
    have hle := hPQ₀.length_le
    by_contra hnot
    have heq_len : P.length = Q₀.length := by omega
    rcases hPQ₀ with ⟨t, rfl⟩
    have ht_nil : t = [] := by
      have : t.length = 0 := by simpa using heq_len.symm
      exact List.eq_nil_of_length_eq_zero this
    simp only [ht_nil, List.append_nil] at hlast₀
    exact hdisjP u_init hu_init (List.mem_of_getLast? hlast₀)
  set Cand : Finset ℕ := (Finset.Icc (P.length + 1) Q₀.length).filter fun k ↦
    ∃ u ∈ U₂, (Q₀.take k).getLast? = some u
  have hQ₀_mem : Q₀.length ∈ Cand := by
    simp only [Cand, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_rfl⟩, u_init, hu_init, by simpa using hlast₀⟩
  set k₀ : ℕ := Cand.min' ⟨Q₀.length, hQ₀_mem⟩
  have hk₀_mem : k₀ ∈ Cand := Finset.min'_mem Cand ⟨Q₀.length, hQ₀_mem⟩
  simp only [Cand, Finset.mem_filter, Finset.mem_Icc] at hk₀_mem
  obtain ⟨⟨hk₀_low, hk₀_high⟩, v₀, hv₀_U₂, hlast_v₀⟩ := hk₀_mem
  set P' := Q₀.take k₀
  have hP'_rain : IsRainbowPath G c P' := hQ₀.take (by omega)
  have hPP' : P <+: P' := by
    rcases hPQ₀ with ⟨t, rfl⟩
    have hk_eq : k₀ = P.length + (k₀ - P.length) := by omega
    change P <+: (P ++ t).take k₀
    rw [hk_eq, List.take_add]
    simp only [List.take_left]
    exact List.prefix_append _ _
  have hP'_len_eq : P'.length = k₀ := List.length_take_of_le hk₀_high
  have hlen_le : pathLength P ≤ pathLength P' := by
    simp only [pathLength_def, hP'_len_eq]; omega
  have hP'_le_Q₀ : pathLength P' ≤ pathLength Q₀ := by
    simp only [pathLength_def, hP'_len_eq]; omega
  have hP_le_Q₀ : pathLength P ≤ pathLength Q₀ := le_trans hlen_le hP'_le_Q₀
  have hcol_card : #((pathColors c P').toFinset \ (pathColors c P).toFinset) ≤ K_nat := by
    have htakeP : P'.take P.length = P := by rcases hPP' with ⟨t, ht⟩; rw [← ht]; simp
    have hsub : (pathColors c P).toFinset ⊆ (pathColors c P').toFinset := by
      intro a ha
      rw [List.mem_toFinset] at ha ⊢
      rw [← htakeP] at ha
      exact (pathColors_take_sublist c P' P.length).subset ha
    rw [Finset.card_sdiff_of_subset hsub]
    rw [List.toFinset_card_of_nodup (isRainbowPath_iff.mp hP'_rain).2,
      List.toFinset_card_of_nodup (isRainbowPath_iff.mp hP).2,
      length_pathColors, length_pathColors]
    have h1 : pathLength P' - pathLength P ≤ pathLength Q₀ - pathLength P :=
      Nat.sub_le_sub_right hP'_le_Q₀ _
    have h2 : ((pathLength Q₀ - pathLength P : ℕ) : ℝ) ≤ (K_nat : ℝ) := by
      rw [Nat.cast_sub hP_le_Q₀]
      exact le_trans hlen hK_lt
    exact le_trans h1 (Nat.cast_le.mp h2)
  refine ⟨P', v₀, hv₀_U₂, hP'_rain, hPP', hlast_v₀, hlen_le, hcol_card, ?_⟩
  intro x hxP' hxU₂
  obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hxP'
  have hidx_k₀ : idx < k₀ := by simpa [hP'_len_eq] using hidx_lt
  have hidx_Q₀ : idx < Q₀.length := lt_of_lt_of_le hidx_k₀ hk₀_high
  have hP'_get : P'[idx] = Q₀[idx] := List.getElem_take
  have hP_le_idx : P.length ≤ idx := by
    by_contra hlt
    push Not at hlt
    have hmemP : Q₀[idx] ∈ P := by
      rcases hPQ₀ with ⟨t, rfl⟩
      rw [List.getElem_append_left hlt]
      exact List.getElem_mem hlt
    rw [← hP'_get] at hmemP
    exact hdisjP P'[idx] hxU₂ hmemP
  have hmem_cand : idx + 1 ∈ Cand := by
    simp only [Cand, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, P'[idx], hxU₂, ?_⟩
    rw [getLast?_take_succ hidx_Q₀, hP'_get]
  have hk₀_le : k₀ ≤ idx + 1 := Finset.min'_le Cand (idx + 1) hmem_cand
  have hk₀_eq : idx + 1 = k₀ := by omega
  have hlast_eq : (Q₀.take k₀).getLast? = some P'[idx] := by
    rw [← hk₀_eq, getLast?_take_succ hidx_Q₀, hP'_get]
  change P'.getLast? = some P'[idx] at hlast_eq
  rw [hlast_v₀] at hlast_eq
  exact (Option.some.inj hlast_eq).symm

end MinimalExtensionHelpers

section SequentialConnectorStitching

/-- Mapping a rainbow directed path in `restrictVC G c U₂ C_set` via `Subtype.val` yields a rainbow
directed path in the ambient digraph `G` between the underlying vertices. -/
lemma isRainbowPathFromTo_map_restrictVC {V α : Type*}
    {G : Digraph V} {c : V → V → α} {U₂ : Set V} {C_set : Set α}
    {Q : List U₂} {u v : U₂}
    (hQ : IsRainbowPathFromTo (restrictVC G c U₂ C_set) (fun x y ↦ c x.1 y.1) Q u v) :
    IsRainbowPathFromTo G c (Q.map Subtype.val) u.1 v.1 := by
  obtain ⟨hdirFT, hcol_nd⟩ := isRainbowPathFromTo_iff.mp hQ
  rw [restrictVC_def] at hdirFT
  have hmapFT : (subdigraphColors G c C_set).IsDirectedPathFromTo (Q.map Subtype.val) u.1 v.1 :=
    hdirFT.map_subtypeVal
  have hGFT : G.IsDirectedPathFromTo (Q.map Subtype.val) u.1 v.1 :=
    hmapFT.mono (subdigraphColors_le G c C_set)
  refine isRainbowPathFromTo_iff.mpr ⟨hGFT, ?_⟩
  rwa [pathColors_map]

private lemma not_mem_forbidden_of_mem_pathColors_restrictVC {V α : Type*}
    {G : Digraph V} {c : V → V → α} {U₂ : Set V} {C_P : Finset α}
    {Q : List U₂} {u v : U₂}
    (hQ : IsRainbowPathFromTo (restrictVC G c U₂ (C_P : Set α)ᶜ) (fun x y ↦ c x.1 y.1) Q u v)
    {a : α} (ha : a ∈ pathColors (fun x y ↦ c x.1 y.1) Q) :
    a ∉ C_P := by
  obtain ⟨hdirFT, _⟩ := isRainbowPathFromTo_iff.mp hQ
  have hchain := hdirFT.isDirectedPath.isChain
  rw [pathColors_def, List.mem_map] at ha
  rcases ha with ⟨e, he, rfl⟩
  have hadj := mem_pathArcs_adj hchain he
  rw [restrictVC_adj] at hadj
  exact hadj.2

/-- Given an initial rainbow path `P'` ending at `v₀ ∈ U₃`, a reservoir sample `(V₀, C₀)`
satisfying `IsPathConnecterSample` on `restrictVC G c U₂ C_Pᶜ`, and a vertex- and color-disjoint
family of `t_f + 1` rainbow paths `R 0, …, R t_f` in `U₃ ⊆ U₂ \ V₀` avoiding `pathColors c P'` and
`C₀` whose start vertices `startV (j + 1)` have high in-degree in `restrictVC G c U₂ C_Pᶜ`,
sequentially connecting `endV j` to `startV (j + 1)` through `(V₀, C₀)` produces a single rainbow
path `S` of length at least `pathLength P' + ∑ i, pathLength (R i)`. -/
lemma stitch_forest_with_connectors {V α : Type*}
    {G : Digraph V} {c : V → V → α}
    {U₂ U₃ : Finset V} (hU₃_sub : U₃ ⊆ U₂)
    {V₀ : Finset (U₂ : Set V)} {C₀ C_P : Finset α}
    (hU₃_disj_V₀ : ∀ x (hx : x ∈ U₃), (⟨x, hU₃_sub hx⟩ : (U₂ : Set V)) ∉ V₀)
    {P' : List V} {p_start v₀ : V}
    (hP'_ft : IsRainbowPathFromTo G c P' p_start v₀)
    (hP'_only_v₀ : ∀ x ∈ P', x ∈ U₂ → x = v₀)
    (hC₀_no_P' : ∀ a ∈ C₀, a ∉ C_P → a ∉ pathColors c P')
    {t_f M : ℕ} {ν τ p : ℝ}
    (hsamp : IsPathConnecterSample (restrictVC G c (U₂ : Set V) (C_P : Set α)ᶜ)
      (fun x y ↦ c x.1 y.1) ν τ p M V₀ C₀)
    (hM : t_f * (Nat.ceil (1 / ν) + 1) ≤ M)
    {R : Fin (t_f + 1) → List V} {startV endV : Fin (t_f + 1) → V}
    (hstart0 : startV ⟨0, Nat.succ_pos t_f⟩ = v₀)
    (hR_ft : ∀ i, IsRainbowPathFromTo G c (R i) (startV i) (endV i))
    (hR_in_U₃ : ∀ i x, x ∈ R i → x ∈ U₃)
    (hR_vdisj : ∀ i j, i ≠ j → List.Disjoint (R i) (R j))
    (hR_col_out : ∀ i a, a ∈ pathColors c (R i) → a ∉ pathColors c P' ∧ a ∉ C₀)
    (hR_cdisj : ∀ i j, i ≠ j → List.Disjoint (pathColors c (R i)) (pathColors c (R j)))
    (hstart_indeg : ∀ (j : ℕ) (hj1 : j + 1 < t_f + 1),
      (τ + ν) * (Fintype.card (U₂ : Set V) : ℝ) ≤
        ((restrictVC G c (U₂ : Set V) (C_P : Set α)ᶜ).inDegree
          ⟨startV ⟨j + 1, hj1⟩,
            hU₃_sub (hR_in_U₃ ⟨j + 1, hj1⟩ _
              (List.mem_of_head? (isRainbowPathFromTo_iff.mp (hR_ft ⟨j + 1, hj1⟩)).1.head?_eq))⟩ :
            ℝ)) :
    ∃ S : List V,
      IsRainbowPath G c S ∧
      pathLength P' + ∑ i : Fin (t_f + 1), pathLength (R i) ≤ pathLength S := by
  classical
  let c₂ : ↥(U₂ : Set V) → ↥(U₂ : Set V) → α := fun x y ↦ c x.1 y.1
  set stepCap : ℕ := Nat.ceil (1 / ν) + 1
  obtain ⟨_, _, hb3⟩ := isPathConnecterSample_iff.mp hsamp
  have hstart_mem : ∀ i, startV i ∈ R i := fun i ↦
    List.mem_of_head? (isRainbowPathFromTo_iff.mp (hR_ft i)).1.head?_eq
  have hend_mem : ∀ i, endV i ∈ R i := fun i ↦
    List.mem_of_getLast? (isRainbowPathFromTo_iff.mp (hR_ft i)).1.getLast?_eq
  have hind : ∀ j : ℕ, (hj : j ≤ t_f) →
      ∃ (S : List V) (V_used : Finset (U₂ : Set V)) (C_used : Finset α),
        IsRainbowPathFromTo G c S p_start (endV ⟨j, Nat.lt_succ_of_le hj⟩) ∧
        pathLength P' +
          ((Finset.univ : Finset (Fin (t_f + 1))).filter fun i ↦ i.1 ≤ j).sum
            (fun i ↦ pathLength (R i)) ≤ pathLength S ∧
        V_used ⊆ V₀ ∧ #V_used ≤ j * stepCap ∧
        C_used ⊆ C₀ ∧ #C_used ≤ j * stepCap ∧
        (∀ x ∈ S, x ∈ P' ∨ (∃ i : Fin (t_f + 1), i.1 ≤ j ∧ x ∈ R i) ∨
          ∃ y ∈ V_used, y.1 = x) ∧
        (∀ a ∈ pathColors c S, a ∈ pathColors c P' ∨
          (∃ i : Fin (t_f + 1), i.1 ≤ j ∧ a ∈ pathColors c (R i)) ∨ a ∈ C_used) := by
    intro j
    induction j with
    | zero =>
      intro _
      let i0 : Fin (t_f + 1) := ⟨0, Nat.succ_pos t_f⟩
      have hR0_ft : IsRainbowPathFromTo G c (R i0) v₀ (endV i0) := hstart0 ▸ hR_ft i0
      have hvdisj0 : List.Disjoint P' (R i0).tail := by
        intro x hxP' hxtail
        have hxR0 : x ∈ R i0 := List.mem_of_mem_tail hxtail
        have hxv₀ : x = v₀ := hP'_only_v₀ x hxP' (hU₃_sub (hR_in_U₃ i0 x hxR0))
        obtain ⟨hdir0, _⟩ := isRainbowPathFromTo_iff.mp hR0_ft
        have hnd0 := hdir0.isDirectedPath.nodup
        have hhd0 := hdir0.head?_eq
        cases hEq : R i0 with
        | nil => exact absurd hEq hdir0.isDirectedPath.ne_nil
        | cons a tl =>
          rw [hEq] at hnd0 hhd0 hxtail
          simp only [List.head?_cons, Option.some.injEq] at hhd0
          rw [List.nodup_cons] at hnd0
          exact hnd0.1 (hhd0 ▸ hxv₀ ▸ hxtail)
      have hcdisj0 : List.Disjoint (pathColors c P') (pathColors c (R i0)) :=
        fun a haP' haR0 ↦ (hR_col_out i0 a haR0).1 haP'
      set S0 := P' ++ (R i0).tail
      have hS0_ft := hP'_ft.append_tail hR0_ft hvdisj0 hcdisj0
      have hS0_len : pathLength P' + pathLength (R i0) = pathLength S0 :=
        (pathLength_append_tail (isRainbowPathFromTo_iff.mp hP'_ft).1.isDirectedPath.ne_nil
          (isRainbowPathFromTo_iff.mp hR0_ft).1.isDirectedPath.ne_nil).symm
      have hfilt0 : ((Finset.univ : Finset (Fin (t_f + 1))).filter fun i ↦ i.1 ≤ 0) = {i0} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, i0]
        omega
      refine ⟨S0, ∅, ∅, hS0_ft, ?_, Finset.empty_subset _, by simp,
        Finset.empty_subset _, by simp, ?_, ?_⟩
      · rw [hfilt0, Finset.sum_singleton, hS0_len]
      · intro x hx
        rcases List.mem_append.mp hx with hxP' | hxtl
        · exact Or.inl hxP'
        · exact Or.inr (Or.inl ⟨i0, le_rfl, List.mem_of_mem_tail hxtl⟩)
      · intro a ha
        rw [pathColors_append_tail c (isRainbowPathFromTo_iff.mp hP'_ft).1.getLast?_eq
          (isRainbowPathFromTo_iff.mp hR0_ft).1.head?_eq] at ha
        rcases List.mem_append.mp ha with haP' | haR0
        · exact Or.inl haP'
        · exact Or.inr (Or.inl ⟨i0, le_rfl, haR0⟩)
    | succ j ih =>
      intro hj1
      have hj : j ≤ t_f := by omega
      obtain ⟨Sj, V_used, C_used, hSj_ft, hSj_len, hVu_sub, hVu_card, hCu_sub, hCu_card,
        hSj_V, hSj_C⟩ := ih hj
      let ij : Fin (t_f + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      let ij1 : Fin (t_f + 1) := ⟨j + 1, Nat.lt_succ_of_le hj1⟩
      have hij_ne : ij ≠ ij1 := fun h ↦ by simp [ij, ij1] at h
      let u_curr : (U₂ : Set V) := ⟨endV ij, hU₃_sub (hR_in_U₃ ij _ (hend_mem ij))⟩
      let v_next : (U₂ : Set V) := ⟨startV ij1, hU₃_sub (hR_in_U₃ ij1 _ (hstart_mem ij1))⟩
      have huv_ne : u_curr ≠ v_next := fun h ↦ by
        have heq : endV ij = startV ij1 := congrArg Subtype.val h
        exact hR_vdisj ij ij1 hij_ne (hend_mem ij) (heq ▸ hstart_mem ij1)
      have hVu_M : #V_used ≤ M := le_trans hVu_card (le_trans (Nat.mul_le_mul_right _ hj) hM)
      have hCu_M : #C_used ≤ M := le_trans hCu_card (le_trans (Nat.mul_le_mul_right _ hj) hM)
      obtain ⟨Q_sub, hQsub_ft, hQsub_len, hQsub_int, hQsub_col⟩ :=
        hb3 u_curr v_next huv_ne (hstart_indeg j (Nat.lt_succ_of_le hj1))
          V_used C_used hVu_M hCu_M
      have hQlen_cap : pathLength Q_sub ≤ stepCap := by
        have h1 : (pathLength Q_sub : ℝ) ≤ (stepCap : ℝ) := by
          have hc : ν⁻¹ ≤ (Nat.ceil (1 / ν) : ℝ) := by
            rw [← one_div]; exact Nat.le_ceil _
          dsimp [stepCap]; push_cast; linarith
        exact Nat.cast_le.mp h1
      set Q := Q_sub.map Subtype.val
      have hQ_ft : IsRainbowPathFromTo G c Q (endV ij) (startV ij1) :=
        isRainbowPathFromTo_map_restrictVC hQsub_ft
      have hQsub_tail_mem : ∀ y ∈ Q_sub.tail,
          y = v_next ∨ (y ∈ V₀ ∧ y ∉ V_used) := by
        intro y hytl
        obtain ⟨hdirQ, _⟩ := isRainbowPathFromTo_iff.mp hQsub_ft
        have hndQ := hdirQ.isDirectedPath.nodup
        have hhdQ := hdirQ.head?_eq
        have hlastQ := hdirQ.getLast?_eq
        have hyQ : y ∈ Q_sub := List.mem_of_mem_tail hytl
        have hy_ne_u : y ≠ u_curr := by
          cases hEq : Q_sub with
          | nil => exact absurd hEq hdirQ.isDirectedPath.ne_nil
          | cons a tl =>
            rw [hEq] at hndQ hhdQ hytl
            simp only [List.head?_cons, Option.some.injEq] at hhdQ
            rw [List.nodup_cons] at hndQ
            exact fun hyu ↦ hndQ.1 (hhdQ ▸ hyu ▸ hytl)
        by_cases hyv : y = v_next
        · exact Or.inl hyv
        · exact Or.inr (hQsub_int y
            ((Digraph.mem_pathInterior_iff hndQ hhdQ hlastQ).mpr ⟨hyQ, hy_ne_u, hyv⟩))
      have hvdisj_SQ : List.Disjoint Sj Q.tail := by
        intro x hxS hxQtl
        rw [← List.map_tail, List.mem_map] at hxQtl
        rcases hxQtl with ⟨y, hytl, rfl⟩
        rcases hQsub_tail_mem y hytl with rfl | ⟨hyV₀, hy_not_Vu⟩
        · have hxR1 : startV ij1 ∈ R ij1 := hstart_mem ij1
          have hxU₃ : startV ij1 ∈ U₃ := hR_in_U₃ ij1 _ hxR1
          rcases hSj_V (startV ij1) hxS with hxP' | ⟨i, hi_le, hxRi⟩ | ⟨z, hzVu, hzeq⟩
          · have hxv₀ : startV ij1 = v₀ := hP'_only_v₀ _ hxP' (hU₃_sub hxU₃)
            have hi0_ne : (⟨0, Nat.succ_pos t_f⟩ : Fin (t_f + 1)) ≠ ij1 :=
              fun h ↦ by have := congrArg Fin.val h; simp [ij1] at this
            exact hR_vdisj ⟨0, Nat.succ_pos t_f⟩ ij1 hi0_ne
              (hstart0 ▸ hstart_mem ⟨0, Nat.succ_pos t_f⟩) (hxv₀ ▸ hxR1)
          · have hi_ne : i ≠ ij1 := fun h ↦ by subst h; simp [ij1] at hi_le
            exact hR_vdisj i ij1 hi_ne hxRi hxR1
          · have hz_eq : z = ⟨startV ij1, hU₃_sub hxU₃⟩ := Subtype.ext hzeq
            exact hU₃_disj_V₀ _ hxU₃ (hz_eq ▸ hVu_sub hzVu)
        · rcases hSj_V y.1 hxS with hxP' | ⟨i, _, hxRi⟩ | ⟨z, hzVu, hzeq⟩
          · have hyv₀ : y.1 = v₀ := hP'_only_v₀ y.1 hxP' y.2
            have hv₀U₃ : v₀ ∈ U₃ := hstart0 ▸ hR_in_U₃ ⟨0, Nat.succ_pos t_f⟩ _
              (hstart_mem ⟨0, Nat.succ_pos t_f⟩)
            have hy_eq : y = ⟨v₀, hU₃_sub hv₀U₃⟩ := Subtype.ext hyv₀
            exact hU₃_disj_V₀ v₀ hv₀U₃ (hy_eq ▸ hyV₀)
          · have hyU₃ : y.1 ∈ U₃ := hR_in_U₃ i y.1 hxRi
            have hy_eq : y = ⟨y.1, hU₃_sub hyU₃⟩ := Subtype.ext rfl
            exact hU₃_disj_V₀ y.1 hyU₃ (hy_eq ▸ hyV₀)
          · exact hy_not_Vu (Subtype.ext hzeq ▸ hzVu)
      have hcdisj_SQ : List.Disjoint (pathColors c Sj) (pathColors c Q) := by
        intro a haS haQ
        have haQ' : a ∈ pathColors c₂ Q_sub := by rwa [pathColors_map] at haQ
        obtain ⟨haC₀, ha_not_Cu⟩ := hQsub_col a haQ'
        have ha_not_CP : a ∉ C_P := not_mem_forbidden_of_mem_pathColors_restrictVC hQsub_ft haQ'
        rcases hSj_C a haS with haP' | ⟨i, _, haRi⟩ | haCu
        · exact hC₀_no_P' a haC₀ ha_not_CP haP'
        · exact (hR_col_out i a haRi).2 haC₀
        · exact ha_not_Cu haCu
      set S_mid := Sj ++ Q.tail
      have hSmid_ft : IsRainbowPathFromTo G c S_mid p_start (startV ij1) :=
        hSj_ft.append_tail hQ_ft hvdisj_SQ hcdisj_SQ
      have hvdisj_MR : List.Disjoint S_mid (R ij1).tail := by
        intro x hxM hxRtl
        have hxR1 : x ∈ R ij1 := List.mem_of_mem_tail hxRtl
        have hxU₃ : x ∈ U₃ := hR_in_U₃ ij1 x hxR1
        have hx_ne_start : x ≠ startV ij1 := by
          obtain ⟨hdirR, _⟩ := isRainbowPathFromTo_iff.mp (hR_ft ij1)
          have hndR := hdirR.isDirectedPath.nodup
          have hhdR := hdirR.head?_eq
          cases hEq : R ij1 with
          | nil => exact absurd hEq hdirR.isDirectedPath.ne_nil
          | cons a tl =>
            rw [hEq] at hndR hhdR hxRtl
            simp only [List.head?_cons, Option.some.injEq] at hhdR
            rw [List.nodup_cons] at hndR
            exact fun hxs ↦ hndR.1 (hhdR ▸ hxs ▸ hxRtl)
        rcases List.mem_append.mp hxM with hxS | hxQtl
        · rcases hSj_V x hxS with hxP' | ⟨i, hi_le, hxRi⟩ | ⟨z, hzVu, hzeq⟩
          · have hxv₀ : x = v₀ := hP'_only_v₀ x hxP' (hU₃_sub hxU₃)
            have hi0_ne : (⟨0, Nat.succ_pos t_f⟩ : Fin (t_f + 1)) ≠ ij1 :=
              fun h ↦ by have := congrArg Fin.val h; simp [ij1] at this
            exact hR_vdisj ⟨0, Nat.succ_pos t_f⟩ ij1 hi0_ne
              (hstart0 ▸ hstart_mem ⟨0, Nat.succ_pos t_f⟩) (hxv₀ ▸ hxR1)
          · have hi_ne : i ≠ ij1 := fun h ↦ by subst h; simp [ij1] at hi_le
            exact hR_vdisj i ij1 hi_ne hxRi hxR1
          · have hz_eq : z = ⟨x, hU₃_sub hxU₃⟩ := Subtype.ext hzeq
            exact hU₃_disj_V₀ x hxU₃ (hz_eq ▸ hVu_sub hzVu)
        · rw [← List.map_tail, List.mem_map] at hxQtl
          rcases hxQtl with ⟨y, hytl, rfl⟩
          rcases hQsub_tail_mem y hytl with rfl | ⟨hyV₀, _⟩
          · exact hx_ne_start rfl
          · have hy_eq : y = ⟨y.1, hU₃_sub hxU₃⟩ := Subtype.ext rfl
            exact hU₃_disj_V₀ y.1 hxU₃ (hy_eq ▸ hyV₀)
      have hcdisj_MR : List.Disjoint (pathColors c S_mid) (pathColors c (R ij1)) := by
        intro a haM haR1
        rw [pathColors_append_tail c (isRainbowPathFromTo_iff.mp hSj_ft).1.getLast?_eq
          (isRainbowPathFromTo_iff.mp hQ_ft).1.head?_eq] at haM
        rcases List.mem_append.mp haM with haS | haQ
        · rcases hSj_C a haS with haP' | ⟨i, hi_le, haRi⟩ | haCu
          · exact (hR_col_out ij1 a haR1).1 haP'
          · have hi_ne : i ≠ ij1 := fun h ↦ by subst h; simp [ij1] at hi_le
            exact hR_cdisj i ij1 hi_ne haRi haR1
          · exact (hR_col_out ij1 a haR1).2 (hCu_sub haCu)
        · have haQ' : a ∈ pathColors c₂ Q_sub := by rwa [pathColors_map] at haQ
          exact (hR_col_out ij1 a haR1).2 (hQsub_col a haQ').1
      set S_next := S_mid ++ (R ij1).tail
      have hSnext_ft := hSmid_ft.append_tail (hR_ft ij1) hvdisj_MR hcdisj_MR
      set V_new : Finset (U₂ : Set V) := Q_sub.tail.toFinset.erase v_next
      set C_new : Finset α := (pathColors c₂ Q_sub).toFinset
      have hVnew_sub : V_new ⊆ V₀ := by
        intro y hy
        obtain ⟨hy_ne, hytl⟩ := Finset.mem_erase.mp hy
        rcases hQsub_tail_mem y (List.mem_toFinset.mp hytl) with rfl | ⟨hyV₀, _⟩
        · exact absurd rfl hy_ne
        · exact hyV₀
      have hVnew_card : #V_new ≤ stepCap := by
        have h1 : #V_new ≤ #Q_sub.tail.toFinset := Finset.card_erase_le
        have h2 : #Q_sub.tail.toFinset ≤ Q_sub.tail.length := List.toFinset_card_le _
        have h3 : Q_sub.tail.length = pathLength Q_sub := by simp [pathLength_def]
        omega
      have hCnew_sub : C_new ⊆ C₀ := fun a ha ↦ (hQsub_col a (List.mem_toFinset.mp ha)).1
      have hCnew_card : #C_new ≤ stepCap := by
        have h1 : #C_new ≤ (pathColors c₂ Q_sub).length := List.toFinset_card_le _
        rw [length_pathColors] at h1
        exact le_trans h1 hQlen_cap
      refine ⟨S_next, V_used ∪ V_new, C_used ∪ C_new, hSnext_ft, ?_,
        Finset.union_subset hVu_sub hVnew_sub, ?_,
        Finset.union_subset hCu_sub hCnew_sub, ?_, ?_, ?_⟩
      · have hlen1 := pathLength_append_tail
          (isRainbowPathFromTo_iff.mp hSj_ft).1.isDirectedPath.ne_nil
          (isRainbowPathFromTo_iff.mp hQ_ft).1.isDirectedPath.ne_nil
        have hlen2 := pathLength_append_tail
          (isRainbowPathFromTo_iff.mp hSmid_ft).1.isDirectedPath.ne_nil
          (isRainbowPathFromTo_iff.mp (hR_ft ij1)).1.isDirectedPath.ne_nil
        have hfilt_eq :
            ((Finset.univ : Finset (Fin (t_f + 1))).filter fun i ↦ i.1 ≤ j + 1) =
            insert ij1 (((Finset.univ : Finset (Fin (t_f + 1))).filter fun i ↦ i.1 ≤ j)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, ij1]
          omega
        have hnot_mem : ij1 ∉ ((Finset.univ : Finset (Fin (t_f + 1))).filter fun i ↦ i.1 ≤ j) := by
          simp [ij1]
        rw [hfilt_eq, Finset.sum_insert hnot_mem]
        change pathLength P' + _ ≤ pathLength (S_mid ++ (R ij1).tail)
        rw [hlen2]
        change pathLength P' + _ ≤ pathLength (Sj ++ Q.tail) + pathLength (R ij1)
        rw [hlen1]
        omega
      · have h1 := Finset.card_union_le V_used V_new
        have hmul : (j + 1) * stepCap = j * stepCap + stepCap := Nat.succ_mul j stepCap
        omega
      · have h1 := Finset.card_union_le C_used C_new
        have hmul : (j + 1) * stepCap = j * stepCap + stepCap := Nat.succ_mul j stepCap
        omega
      · intro x hx
        rcases List.mem_append.mp hx with hxM | hxRtl
        · rcases List.mem_append.mp hxM with hxS | hxQtl
          · rcases hSj_V x hxS with hxP' | ⟨i, hi_le, hxRi⟩ | ⟨y, hyVu, rfl⟩
            · exact Or.inl hxP'
            · exact Or.inr (Or.inl ⟨i, by omega, hxRi⟩)
            · exact Or.inr (Or.inr ⟨y, Finset.mem_union_left _ hyVu, rfl⟩)
          · rw [← List.map_tail, List.mem_map] at hxQtl
            rcases hxQtl with ⟨y, hytl, rfl⟩
            by_cases hyv : y = v_next
            · rw [hyv]
              exact Or.inr (Or.inl ⟨ij1, le_rfl, hstart_mem ij1⟩)
            · exact Or.inr (Or.inr ⟨y, Finset.mem_union_right _
                (Finset.mem_erase.mpr ⟨hyv, List.mem_toFinset.mpr hytl⟩), rfl⟩)
        · exact Or.inr (Or.inl ⟨ij1, le_rfl, List.mem_of_mem_tail hxRtl⟩)
      · intro a ha
        rw [pathColors_append_tail c (isRainbowPathFromTo_iff.mp hSmid_ft).1.getLast?_eq
          (isRainbowPathFromTo_iff.mp (hR_ft ij1)).1.head?_eq] at ha
        rcases List.mem_append.mp ha with haM | haR1
        · rw [pathColors_append_tail c (isRainbowPathFromTo_iff.mp hSj_ft).1.getLast?_eq
            (isRainbowPathFromTo_iff.mp hQ_ft).1.head?_eq] at haM
          rcases List.mem_append.mp haM with haS | haQ
          · rcases hSj_C a haS with haP' | ⟨i, hi_le, haRi⟩ | haCu
            · exact Or.inl haP'
            · exact Or.inr (Or.inl ⟨i, by omega, haRi⟩)
            · exact Or.inr (Or.inr (Finset.mem_union_left _ haCu))
          · have haQ' : a ∈ pathColors c₂ Q_sub := by rwa [pathColors_map] at haQ
            exact Or.inr (Or.inr (Finset.mem_union_right _ (List.mem_toFinset.mpr haQ')))
        · exact Or.inr (Or.inl ⟨ij1, le_rfl, haR1⟩)
  obtain ⟨S, _, _, hS_ft, hS_len, _, _, _, _, _, _⟩ := hind t_f le_rfl
  have hfilt_all : ((Finset.univ : Finset (Fin (t_f + 1))).filter fun i ↦ i.1 ≤ t_f) =
      Finset.univ := by
    ext i; simp; omega
  rw [hfilt_all] at hS_len
  exact ⟨S, hS_ft.isRainbowPath, hS_len⟩

end SequentialConnectorStitching

end

end Papers.arxiv_2609_06706
