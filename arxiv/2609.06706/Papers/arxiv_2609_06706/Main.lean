module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Wilson, "Rainbow paths in directed
   graphs", arXiv:2609.06706, https://arxiv.org/abs/2609.06706v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06706.DenseSubgraph
public import Papers.arxiv_2609_06706.ExpanderFinder
public import Papers.arxiv_2609_06706.ForestStitching
public import Papers.arxiv_2609_06706.PathConnecter
public import Papers.arxiv_2609_06706.PathForest

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Rainbow Paths in Regular Digraphs and Rearrangeable Group Subsets

This module proves the two headline theorems of Chase Wilson's "Rainbow paths in directed graphs"
(`arXiv:2609.06706v2`) under standard Lean axioms:

1. Every finite nonempty loopless `d`-regular properly arc-colored directed graph contains a
   rainbow directed path of length `d - o(d)` (uniformly over all vertex and color types, both in
   explicit `ε`-threshold form `theorem_main_eps` and universal sublinear-error form
   `theorem_main`).
2. Every subset `S` of a finite group `Γ` contains a rearrangeable subset `S' ⊆ S` of size
   `|S| - o(|S|)` (both in explicit `ε`-threshold form `theorem_main_group_eps` and universal
   sublinear-error form `theorem_main_group`).

## Main declarations

- `mainD0`, `theorem_main_eps`: uniform quantitative degree threshold and `(1 - ε) d` rainbow path
  existence theorem for loopless `d`-regular properly arc-colored digraphs.
- `mainError`, `tendsto_mainError_div`, `theorem_main`: universal sublinear error function
  `mainError d = o(d)` and the `d - o(d)` rainbow path theorem.
- `mainGroupN0`, `theorem_main_group_eps`: uniform subset-size threshold and `(1 - ε) |S|`
  rearrangeable subset theorem for finite groups.
- `groupError`, `tendsto_groupError_div`, `theorem_main_group`: universal sublinear error function
  `groupError m = o(m)` and the `|S| - o(|S|)` rearrangeable subset theorem.
- `nonvacuity_theorem_main_eps`, `nonvacuity_theorem_main_group_eps`: concrete non-vacuity
  witnesses at `ε = 1 / 2`.

## Source correspondence

- `\label{main_group}` (`rainbow_path_final_paper.tex:88`, `arXiv:2609.06706v2`).
- `\label{main}` (`rainbow_path_final_paper.tex:107` and `:620-656`, `arXiv:2609.06706v2`).

## Formalization Notes

In the assembly of `\label{main}` (`rainbow_path_final_paper.tex:631`), forbidding the colors of
`P' - P` only from `C₀` leaves them available in `C(G'') \ C₀`, so forest paths in `H` could reuse
an extension color of `P' - P`; restricting `H` to exclude `pathColors c P'` (`≤ K` extra colors)
costs at most `K = o(d')` out-degree per vertex and ensures complete color disjointness. For
`\label{main_group}` (`rainbow_path_final_paper.tex:88`), passing to `S.erase 1` removes any loop
at the identity element while changing `|S|` by at most `1 = o(|S|)`.
-/

namespace Papers.arxiv_2609_06706

open Finset Filter

section ForestSubgraphExtraction

private lemma extract_forest_subgraph_H {V α : Type*} [DecidableEq α]
    {G : Digraph V} {c : V → V → α}
    {ε γ K δ_ef α₁ τ ν p η_conn d' : ℝ} {d K_nat M N_conn : ℕ}
    {P : List V} {U₁ : Finset V}
    (hloop : G.IsLoopless) (hc : IsProperArcColoring G c)
    (hε0 : 0 < ε) (hγ0 : 0 < γ) (hγ16 : γ ≤ 1 / 16)
    (hK_ge1 : 1 ≤ K) (hKnat_ge1 : 1 ≤ K_nat) (hK_le_Knat : K ≤ (K_nat : ℝ))
    (hδ_eq : δ_ef = γ / K) (hα₁_eq : α₁ = 1 / (2 * K))
    (hτ0 : 0 < τ) (hKτ : K * τ ≤ γ / 8)
    (hν0 : 0 < ν) (hν_le_ef : ν ≤ expanderFinderNu δ_ef τ α₁) (hν_le_τ : ν ≤ τ)
    (hp_eq : p = γ / 6)
    (hη_eq : η_conn = (1 - p) ^ (2 * K_nat) / 2)
    (hNconn_eq : N_conn = pathConnecterN0 ν τ α₁ p M η_conn)
    (hd_conn : Nat.ceil (2 * (N_conn : ℝ) / ε) + 1 ≤ d)
    (hd_Knat : Nat.ceil (2 * (K_nat : ℝ) / (γ * ε)) + 1 ≤ d)
    (hd'_gt_eps : ε * (d : ℝ) < d') (hd'_pos : 0 < d')
    (hP_rain : IsRainbowPath G c P) (hU₁_ne : U₁.Nonempty) (hU₁_disj : ∀ u ∈ U₁, u ∉ P)
    (hU₁_reach : ∀ u ∈ U₁, ∃ Q : List V, IsRainbowPath G c Q ∧ P <+: Q ∧
      (pathLength Q - pathLength P : ℝ) ≤ K ∧ Q.getLast? = some u)
    (hU₁_card : (#U₁ : ℝ) ≤ K * d')
    (hG'_deg : ∀ u : (U₁ : Set V),
      (1 - γ) * d' ≤ ((restrictVC G c (U₁ : Set V)
        (((pathColors c P).toFinset : Finset α) : Set α)ᶜ).outDegree u : ℝ)) :
    ∃ (U₂ U₃ : Finset V) (hU₃_sub : U₃ ⊆ U₂) (P' : List V) (v₀ : V)
      (V₀ : Finset (U₂ : Set V)) (C₀ : Finset α),
      v₀ ∈ U₃ ∧
      (#U₂ : ℝ) ≤ K * d' ∧
      (1 / 4) * d' ≤ (#U₃ : ℝ) ∧
      (∀ x (hx : x ∈ U₃), (⟨x, hU₃_sub hx⟩ : (U₂ : Set V)) ∉ V₀) ∧
      IsRainbowPath G c P' ∧
      P <+: P' ∧
      P'.getLast? = some v₀ ∧
      pathLength P ≤ pathLength P' ∧
      (∀ x ∈ P', x ∈ U₂ → x = v₀) ∧
      (∀ a ∈ C₀, a ∉ (pathColors c P).toFinset → a ∉ pathColors c P') ∧
      IsPathConnecterSample
        (restrictVC G c (U₂ : Set V) (((pathColors c P).toFinset : Finset α) : Set α)ᶜ)
        (fun x y ↦ c x.1 y.1) ν τ p M V₀ C₀ ∧
      (∀ u : (U₃ : Set V), (1 - 3 * γ) * d' ≤
        ((restrictVC G c (U₃ : Set V)
          ({a : α | a ∈ pathColors c P'} ∪ (C₀ : Set α))ᶜ).outDegree u : ℝ)) := by
  classical
  have hK_pos : 0 < K := by linarith
  have hδ_pos : 0 < δ_ef := by rw [hδ_eq]; positivity
  have hα₁_pos : 0 < α₁ := by rw [hα₁_eq]; positivity
  have hα₁_le1 : α₁ ≤ 1 := by rw [hα₁_eq, div_le_iff₀ (by positivity)]; linarith
  have hp0 : 0 < p := by rw [hp_eq]; positivity
  have hp1 : p < 1 := by rw [hp_eq]; linarith
  have hsum_ντ : ν + τ ≤ α₁ := by
    have h1 : (ν + τ) * (2 * K) ≤ 1 := by
      have : K * ν ≤ γ / 8 := le_trans (mul_le_mul_of_nonneg_left hν_le_τ (le_of_lt hK_pos)) hKτ
      linarith
    rw [hα₁_eq, le_div_iff₀ (by positivity)]
    exact h1
  set C_P : Finset α := (pathColors c P).toFinset
  set G' := restrictVC G c (U₁ : Set V) (C_P : Set α)ᶜ
  have : Nonempty (U₁ : Set V) := hU₁_ne.to_subtype
  have hcard_U₁_nat : Fintype.card (U₁ : Set V) = #U₁ := Fintype.card_coe U₁
  have hcard_U₁ : (Fintype.card (U₁ : Set V) : ℝ) = (#U₁ : ℝ) := by
    exact_mod_cast hcard_U₁_nat
  have hG'_min : α₁ * (Fintype.card (U₁ : Set V) : ℝ) ≤ (G'.minOutDegree : ℝ) := by
    rw [Digraph.real_le_minOutDegree_iff, hcard_U₁]
    intro u
    have h1 : α₁ * (#U₁ : ℝ) ≤ α₁ * (K * d') :=
      mul_le_mul_of_nonneg_left hU₁_card (le_of_lt hα₁_pos)
    have h2 : α₁ * (K * d') = (1 / 2) * d' := by rw [hα₁_eq]; field_simp
    have h3 : (1 / 2) * d' ≤ (1 - γ) * d' :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hd'_pos)
    linarith [hG'_deg u]
  obtain ⟨U₂_sub, hU₂sub_ne, hrob_sub, hdeg_sub⟩ :=
    lemma_expander_finder hδ_pos hτ0 hα₁_pos hG'_min
  set U₂ : Finset V := U₂_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hU₂_sub_U₁ : U₂ ⊆ U₁ := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
  have hU₂_ne : U₂.Nonempty := hU₂sub_ne.map
  have hU₂_card_le : (#U₂ : ℝ) ≤ K * d' := by
    have h1 : #U₂_sub ≤ Fintype.card (U₁ : Set V) := Finset.card_le_univ _
    rw [hcard_U₁_nat, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩] at h1
    exact le_trans (Nat.cast_le.mpr h1) hU₁_card
  set G₂ := restrictVC G c (U₂ : Set V) (C_P : Set α)ᶜ
  let eSub : (U₂_sub : Set (U₁ : Set V)) ≃ (U₂ : Set V) :=
    { toFun := fun w ↦ ⟨w.1.1, Finset.mem_map.mpr ⟨w.1, w.2, rfl⟩⟩
      invFun := fun z ↦ ⟨⟨z.1, hU₂_sub_U₁ z.2⟩, by
        rcases Finset.mem_map.mp z.2 with ⟨u, hu, heq⟩
        exact (Subtype.ext heq : u = ⟨z.1, hU₂_sub_U₁ z.2⟩) ▸ hu⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hadj_eSub : ∀ x y, (G'.induce (U₂_sub : Set (U₁ : Set V))).Adj x y ↔
      G₂.Adj (eSub x) (eSub y) := fun _ _ ↦ by simp [G', G₂, eSub]
  have hG₂_rob : IsRobustExtOutExpander G₂ ν τ :=
    (isRobustExtOutExpander_of_equiv eSub hadj_eSub hrob_sub).mono le_rfl hν_le_ef le_rfl
  have hG₂_deg : ∀ z : (U₂ : Set V), (1 - 2 * γ) * d' ≤ (G₂.outDegree z : ℝ) := by
    intro z
    have h1 := hdeg_sub (eSub.symm z)
    have heq_deg := outDegree_eq_of_equiv eSub hadj_eSub (eSub.symm z)
    rw [eSub.apply_symm_apply] at heq_deg
    rw [heq_deg, hcard_U₁] at h1
    have h2 := hG'_deg (eSub.symm z).1
    have hloss : δ_ef * (#U₁ : ℝ) ≤ γ * d' := by
      have hm := mul_le_mul_of_nonneg_left hU₁_card (le_of_lt hδ_pos)
      have hc_cancel : δ_ef * (K * d') = γ * d' := by rw [hδ_eq]; field_simp
      linarith
    linarith
  have : Nonempty (U₂ : Set V) := hU₂_ne.to_subtype
  have hG₂_loop : G₂.IsLoopless := isLoopless_restrictVC hloop c _ _
  have hcard_U₂_coe : Fintype.card (U₂ : Set V) = #U₂ := Fintype.card_coe U₂
  have hU₂_card_gt : (1 / 2) * d' < (#U₂ : ℝ) := by
    obtain ⟨w₀, hw₀⟩ := hU₂_ne
    have hlt_nat : G₂.outDegree ⟨w₀, hw₀⟩ < #U₂ := by
      rw [Digraph.outDegree_eq_ncard]
      have hsub : G₂.outNeighborSet ⟨w₀, hw₀⟩ ⊆
          ((Finset.univ.erase (⟨w₀, hw₀⟩ : (U₂ : Set V)) : Finset (U₂ : Set V)) :
            Set (U₂ : Set V)) := by
        intro y hy
        simp only [Finset.coe_erase, Set.mem_sdiff, Finset.coe_univ, Set.mem_univ, true_and,
          Set.mem_singleton_iff]
        exact fun heq ↦ hG₂_loop.not_adj_self _ (heq ▸ hy)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, hcard_U₂_coe] at hle
      have hpos2 : 0 < #U₂ := Finset.card_pos.mpr ⟨w₀, hw₀⟩
      omega
    have hlt_R : (G₂.outDegree ⟨w₀, hw₀⟩ : ℝ) < (#U₂ : ℝ) := Nat.cast_lt.mpr hlt_nat
    have hhalf : (1 / 2) * d' ≤ (1 - 2 * γ) * d' :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hd'_pos)
    linarith [hG₂_deg ⟨w₀, hw₀⟩]
  -- Minimal extension P' of P into U₂
  obtain ⟨u_init, hu_init⟩ := hU₂_ne
  obtain ⟨Q₀, hQ₀_rain, hPQ₀, hQ₀_len, hQ₀_last⟩ := hU₁_reach u_init (hU₂_sub_U₁ hu_init)
  obtain ⟨P', v₀, hv₀_U₂, hP'_rain, hPP', hP'_last, hP_le_P', hCforb_card, hP'_only_v₀⟩ :=
    exists_minimal_extension_into_finset hP_rain hQ₀_rain hPQ₀
      (fun u hu ↦ hU₁_disj u (hU₂_sub_U₁ hu)) hQ₀_len hK_le_Knat hu_init hQ₀_last
  -- Reservoir sample (V₀, C₀) on G₂
  let c₂ : ↥(U₂ : Set V) → ↥(U₂ : Set V) → α := fun x y ↦ c x.1 y.1
  have hG₂_min : α₁ * (Fintype.card (U₂ : Set V) : ℝ) ≤ (G₂.minOutDegree : ℝ) := by
    rw [Digraph.real_le_minOutDegree_iff, hcard_U₂_coe]
    intro z
    have h1 : α₁ * (#U₂ : ℝ) ≤ α₁ * (K * d') :=
      mul_le_mul_of_nonneg_left hU₂_card_le (le_of_lt hα₁_pos)
    have h2 : α₁ * (K * d') = (1 / 2) * d' := by rw [hα₁_eq]; field_simp
    have h3 : (1 / 2) * d' ≤ (1 - 2 * γ) * d' :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hd'_pos)
    linarith [hG₂_deg z]
  set C_forb : Finset α := (pathColors c P').toFinset \ C_P
  set V_forb : Finset (U₂ : Set V) := {⟨v₀, hv₀_U₂⟩}
  have hn_conn : pathConnecterN0 ν τ α₁ p M ((1 - p) ^ (2 * K_nat) / 2) ≤
      Fintype.card (U₂ : Set V) := by
    rw [← hη_eq, ← hNconn_eq, hcard_U₂_coe]
    have h1 : 2 * (N_conn : ℝ) / ε ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hd_conn))
    have h2 : 2 * (N_conn : ℝ) ≤ (d : ℝ) * ε := (div_le_iff₀ hε0).mp h1
    have h2' : (d : ℝ) * ε = ε * (d : ℝ) := mul_comm _ _
    exact le_of_lt (Nat.cast_lt.mp (by linarith : (N_conn : ℝ) < (#U₂ : ℝ)))
  obtain ⟨V₀, C₀, hsamp, hdisj_V₀, hdisj_C₀⟩ :=
    exists_path_connecter_avoiding hν0 hτ0 hα₁_pos hα₁_le1
      hp0 hp1 hsum_ντ hG₂_loop (hc.restrictVC _ _) hG₂_rob hG₂_min V_forb C_forb
      (by rw [Finset.card_singleton]; exact hKnat_ge1) hCforb_card hn_conn
  have hv₀_not_V₀ : (⟨v₀, hv₀_U₂⟩ : (U₂ : Set V)) ∉ V₀ :=
    Finset.disjoint_right.mp hdisj_V₀ (Finset.mem_singleton_self _)
  -- Residual vertex set U₃ = U₂ \ V₀
  set V₀_val : Finset V := V₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hV₀_val_sub : V₀_val ⊆ U₂ := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩
    exact w.2
  set U₃ : Finset V := U₂ \ V₀_val
  have hU₃_mem_iff : ∀ x : V, x ∈ U₃ ↔ ∃ hx : x ∈ U₂, (⟨x, hx⟩ : (U₂ : Set V)) ∉ V₀ := by
    intro x
    simp only [U₃, V₀_val, Finset.mem_sdiff, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx, hnot⟩
      exact ⟨hx, fun hmem ↦ hnot ⟨⟨x, hx⟩, hmem, rfl⟩⟩
    · rintro ⟨hx, hnot⟩
      refine ⟨hx, ?_⟩
      rintro ⟨w, hw, rfl⟩
      exact hnot hw
  have hU₃_sub : U₃ ⊆ U₂ := fun x hx ↦ ((hU₃_mem_iff x).mp hx).1
  have hU₃_disj_V₀ : ∀ x (hx : x ∈ U₃), (⟨x, hU₃_sub hx⟩ : (U₂ : Set V)) ∉ V₀ :=
    fun x hx ↦ ((hU₃_mem_iff x).mp hx).2
  have hv₀_U₃ : v₀ ∈ U₃ := (hU₃_mem_iff v₀).mpr ⟨hv₀_U₂, hv₀_not_V₀⟩
  obtain ⟨hb1, hb2, _⟩ := isPathConnecterSample_iff.mp hsamp
  have hU₃_card_ge : (1 / 4) * d' ≤ (#U₃ : ℝ) := by
    have hpart : #U₃ + #V₀ = #U₂ := by
      calc #U₃ + #V₀
          = #(U₂ \ V₀_val) + #V₀_val := by rw [Finset.card_map]
        _ = #U₂ := Finset.card_sdiff_add_card_eq_card hV₀_val_sub
    have hpartR : (#U₃ : ℝ) + (#V₀ : ℝ) = (#U₂ : ℝ) := by exact_mod_cast hpart
    rw [hcard_U₂_coe] at hb1
    have hp_small : 2 * p ≤ 1 / 2 := by rw [hp_eq]; linarith
    have hV₀_half : (#V₀ : ℝ) ≤ (1 / 2) * (#U₂ : ℝ) :=
      le_trans hb1 (mul_le_mul_of_nonneg_right hp_small (Nat.cast_nonneg _))
    linarith
  have hC₀_no_P' : ∀ a ∈ C₀, a ∉ C_P → a ∉ pathColors c P' := by
    intro a haC₀ ha_not_CP haP'
    exact Finset.disjoint_left.mp hdisj_C₀ haC₀
      (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr haP', ha_not_CP⟩)
  -- Out-degree lower bound in H
  set H := restrictVC G c (U₃ : Set V) ({a : α | a ∈ pathColors c P'} ∪ (C₀ : Set α))ᶜ
  have hH_out : ∀ u : (U₃ : Set V), (1 - 3 * γ) * d' ≤ (H.outDegree u : ℝ) := by
    intro u
    let u₂ : (U₂ : Set V) := ⟨u.1, hU₃_sub u.2⟩
    have hb2_u := (hb2 u₂).1
    have hdeg_u₂ := hG₂_deg u₂
    set S_G₂ : Finset (U₂ : Set V) := Finset.univ.filter fun w ↦
      G₂.Adj u₂ w ∧ w ∉ V₀ ∧ c₂ u₂ w ∉ C₀
    have hSG₂_card : #S_G₂ = outDegreeVC G₂ c₂ u₂ (V₀ : Set (U₂ : Set V))ᶜ (C₀ : Set α)ᶜ := by
      rw [outDegreeVC_eq_ncard, ← Set.ncard_coe_finset]
      congr 1; ext w; simp [S_G₂]
    set S_keep : Finset (U₂ : Set V) := S_G₂.filter fun w ↦ c u.1 w.1 ∉ pathColors c P'
    set S_drop : Finset (U₂ : Set V) := S_G₂.filter fun w ↦ c u.1 w.1 ∈ C_forb
    have hSG₂_sub : S_G₂ ⊆ S_keep ∪ S_drop := by
      intro w hw
      by_cases hmemP' : c u.1 w.1 ∈ pathColors c P'
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, ?_⟩)
        have hadjG₂ := (Finset.mem_filter.mp hw).2.1
        rw [restrictVC_adj] at hadjG₂
        exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hmemP', hadjG₂.2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hmemP'⟩)
    have hSdrop_le : #S_drop ≤ K_nat := by
      have himg : #(S_drop.image fun w ↦ c u.1 w.1) = #S_drop :=
        Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ heq ↦ by
          have ha₁ := (restrictVC_adj.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2.1).1
          have ha₂ := (restrictVC_adj.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2.1).1
          exact Subtype.ext (hc.out_inj ha₁ ha₂ heq)
      rw [← himg]
      have hsub_C : (S_drop.image fun w ↦ c u.1 w.1) ⊆ C_forb := fun a ha ↦ by
        rcases Finset.mem_image.mp ha with ⟨w, hw, rfl⟩
        exact (Finset.mem_filter.mp hw).2
      exact le_trans (Finset.card_le_card hsub_C) hCforb_card
    have hSkeep_le : #S_keep ≤ H.outDegree u := by
      rw [Digraph.outDegree_eq_ncard]
      have himg : (S_keep.image Subtype.val).card = #S_keep :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have himg_H : (H.outNeighborSet u).ncard = (Subtype.val '' H.outNeighborSet u).ncard :=
        (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      rw [himg_H, ← himg, ← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨w, hw, rfl⟩
      obtain ⟨hwG₂, hw_notP'⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, hadjG₂, hw_notV₀, hw_notC₀⟩ := Finset.mem_filter.mp hwG₂
      rw [restrictVC_adj] at hadjG₂
      have hwU₃ : w.1 ∈ U₃ := (hU₃_mem_iff w.1).mpr ⟨w.2, hw_notV₀⟩
      refine ⟨⟨w.1, hwU₃⟩, ?_, rfl⟩
      rw [Digraph.mem_outNeighborSet_iff, restrictVC_adj]
      exact ⟨hadjG₂.1, fun hcol ↦ hcol.elim hw_notP' hw_notC₀⟩
    have hcard_split : #S_G₂ ≤ H.outDegree u + K_nat := by
      have h1 := Finset.card_le_card hSG₂_sub
      have h2 := Finset.card_union_le S_keep S_drop
      omega
    have hcardR : (outDegreeVC G₂ c₂ u₂ (V₀ : Set (U₂ : Set V))ᶜ (C₀ : Set α)ᶜ : ℝ) ≤
        (H.outDegree u : ℝ) + (K_nat : ℝ) := by
      rw [← hSG₂_card]; exact_mod_cast hcard_split
    have hKnat_small : (K_nat : ℝ) ≤ (γ / 2) * d' := by
      have h1 : 2 * (K_nat : ℝ) / (γ * ε) ≤ (d : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hd_Knat))
      have h2 : 2 * (K_nat : ℝ) ≤ (d : ℝ) * (γ * ε) :=
        (div_le_iff₀ (mul_pos hγ0 hε0)).mp h1
      have h2' : (d : ℝ) * (γ * ε) = γ * (ε * (d : ℝ)) := by ring
      have h3 : γ * (ε * (d : ℝ)) ≤ γ * d' :=
        mul_le_mul_of_nonneg_left (le_of_lt hd'_gt_eps) (le_of_lt hγ0)
      linarith
    have h13p : (1 - 2 * γ - 3 * p) * d' ≤ (1 - 3 * p) * ((1 - 2 * γ) * d') := by
      have hnn : 0 ≤ 6 * p * γ * d' := by positivity
      linarith
    have hmul_deg : (1 - 3 * p) * ((1 - 2 * γ) * d') ≤ (1 - 3 * p) * (G₂.outDegree u₂ : ℝ) :=
      mul_le_mul_of_nonneg_left hdeg_u₂ (by rw [hp_eq]; linarith)
    dsimp only [c₂] at hcardR
    rw [hp_eq] at h13p hmul_deg hb2_u
    have hring_d' : (1 - 3 * γ) * d' + (γ / 2) * d' = (1 - 2 * γ - 3 * (γ / 6)) * d' := by ring
    linarith
  exact ⟨U₂, U₃, hU₃_sub, P', v₀, V₀, C₀, hv₀_U₃, hU₂_card_le, hU₃_card_ge, hU₃_disj_V₀,
    hP'_rain, hPP', hP'_last, hP_le_P', hP'_only_v₀, hC₀_no_P', hsamp, hH_out⟩

end ForestSubgraphExtraction

public section

section MainGraphTheorem

/-- Auxiliary parameter `γ(ε) = min (ε / 8) (1 / 16)` in the proof of the main rainbow path
theorem. -/
noncomputable def mainGamma (ε : ℝ) : ℝ :=
  min (ε / 8) (1 / 16)

/-- Definitional unfolding of `mainGamma`. -/
lemma mainGamma_def (ε : ℝ) : mainGamma ε = min (ε / 8) (1 / 16) := by rfl

/-- Uniform quantitative degree threshold `d₀(ε)` above which every finite nonempty loopless
properly arc-colored `d`-regular digraph contains a rainbow path of length at least
`(1 - ε) * d`. -/
noncomputable def mainD0 (ε : ℝ) : ℕ :=
  let γ := mainGamma ε
  let K := max 1 (sec1MainK ε γ)
  let K_nat := Nat.ceil K + 1
  let δ_ef := γ / K
  let α₁ := 1 / (2 * K)
  let τ := min (γ / (8 * K)) (1 / 16)
  let ν := min (expanderFinderNu δ_ef τ α₁) τ
  let p := γ / 6
  let t_f := Nat.ceil (4 / γ ^ 2)
  let M := t_f * (Nat.ceil (1 / ν) + 1) + 1
  let η_conn := (1 - p) ^ (2 * K_nat) / 2
  let N_conn := pathConnecterN0 ν τ α₁ p M η_conn
  let D_forest := pathForestD0 γ
  max (max (sec1MainD0 ε γ) (Nat.ceil (2 * (N_conn : ℝ) / ε) + 1))
    (max
      (max (Nat.ceil (2 * (K_nat : ℝ) / (γ * ε)) + 1)
        (Nat.ceil (8 * ((t_f + 1 : ℕ) : ℝ) / ε ^ 2) + 1))
      (max (Nat.ceil (1 / (γ * ε)) + 1)
        (Nat.ceil (2 * ((D_forest + 1 : ℕ) : ℝ) / ε) + 1)))

private lemma theorem_main_eps_of_params {V α : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {c : V → V → α}
    {ε γ K δ_ef α₁ τ ν p η_conn : ℝ} {d K_nat M N_conn D_forest : ℕ}
    (hloop : G.IsLoopless) (hreg : G.IsRegularOfDegree d) (hc : IsProperArcColoring G c)
    (hε0 : 0 < ε)
    (hγ0 : 0 < γ) (hγ16 : γ ≤ 1 / 16) (h8γ : 8 * γ ≤ ε)
    (hK_sec1 : sec1MainK ε γ ≤ K) (hK_ge1 : 1 ≤ K)
    (hKnat_ge1 : 1 ≤ K_nat) (hK_le_Knat : K ≤ (K_nat : ℝ))
    (hδ_eq : δ_ef = γ / K) (hα₁_eq : α₁ = 1 / (2 * K))
    (hτ0 : 0 < τ) (hKτ : K * τ ≤ γ / 8)
    (hν0 : 0 < ν) (hν_le_ef : ν ≤ expanderFinderNu δ_ef τ α₁) (hν_le_τ : ν ≤ τ)
    (hp_eq : p = γ / 6)
    (hM_ge : Nat.ceil (4 / γ ^ 2) * (Nat.ceil (1 / ν) + 1) ≤ M)
    (hη_eq : η_conn = (1 - p) ^ (2 * K_nat) / 2)
    (hNconn_eq : N_conn = pathConnecterN0 ν τ α₁ p M η_conn)
    (hDfor_eq : D_forest = pathForestD0 γ)
    (hd_sec1 : sec1MainD0 ε γ ≤ d)
    (hd_conn : Nat.ceil (2 * (N_conn : ℝ) / ε) + 1 ≤ d)
    (hd_Knat : Nat.ceil (2 * (K_nat : ℝ) / (γ * ε)) + 1 ≤ d)
    (hd_tf : Nat.ceil (8 * ((Nat.ceil (4 / γ ^ 2) + 1 : ℕ) : ℝ) / ε ^ 2) + 1 ≤ d)
    (hd_one : Nat.ceil (1 / (γ * ε)) + 1 ≤ d)
    (hd_for : Nat.ceil (2 * ((D_forest + 1 : ℕ) : ℝ) / ε) + 1 ≤ d) :
    ∃ P : List V, IsRainbowPath G c P ∧ (1 - ε) * (d : ℝ) ≤ (pathLength P : ℝ) := by
  classical
  by_contra hno_ex
  push Not at hno_ex
  obtain ⟨P, U₁, hP_rain, hU₁_ne, hU₁_disj, hU₁_reach0, hU₁_card0, _, hG'_deg⟩ :=
    theorem_sec_1_main hloop hreg hc hε0 hγ0 hd_sec1 hno_ex
  have hU₁_reach : ∀ u ∈ U₁, ∃ Q : List V, IsRainbowPath G c Q ∧ P <+: Q ∧
      (pathLength Q - pathLength P : ℝ) ≤ K ∧ Q.getLast? = some u := fun u hu ↦ by
    obtain ⟨Q, h1, h2, h3, h4⟩ := hU₁_reach0 u hu
    exact ⟨Q, h1, h2, le_trans h3 hK_sec1, h4⟩
  have hU₁_card : (#U₁ : ℝ) ≤ K * ((d - pathLength P : ℕ) : ℝ) :=
    le_trans hU₁_card0 (mul_le_mul_of_nonneg_right hK_sec1 (Nat.cast_nonneg _))
  set d' : ℝ := ((d - pathLength P : ℕ) : ℝ)
  have hPlt : (pathLength P : ℝ) < (1 - ε) * (d : ℝ) := hno_ex P hP_rain
  have hd_pos_nat : 1 ≤ d := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hd_one
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have hP_le_d : pathLength P ≤ d := by
    have : (pathLength P : ℝ) ≤ (d : ℝ) := by nlinarith
    exact Nat.cast_le.mp this
  have hd'_eq : d' = (d : ℝ) - (pathLength P : ℝ) := Nat.cast_sub hP_le_d
  have hd'_gt_eps : ε * (d : ℝ) < d' := by linarith
  have hd'_pos : 0 < d' := lt_of_lt_of_le (by positivity) (le_of_lt hd'_gt_eps)
  set C_P : Finset α := (pathColors c P).toFinset
  have hCP_set : ({a : α | a ∈ pathColors c P} : Set α) = (C_P : Set α) := by ext a; simp [C_P]
  have hG'_deg' : ∀ u : (U₁ : Set V),
      (1 - γ) * d' ≤ ((restrictVC G c (U₁ : Set V) (C_P : Set α)ᶜ).outDegree u : ℝ) := by
    intro u; simpa [d', hCP_set] using hG'_deg u
  obtain ⟨U₂, U₃, hU₃_sub, P', v₀, V₀, C₀, hv₀_U₃, hU₂_card_le, hU₃_card_ge, hU₃_disj_V₀,
      hP'_rain, hPP', hP'_last, hP_le_P', hP'_only_v₀, hC₀_no_P', hsamp, hH_out⟩ :=
    extract_forest_subgraph_H hloop hc hε0 hγ0 hγ16 hK_ge1 hKnat_ge1 hK_le_Knat
      hδ_eq hα₁_eq hτ0 hKτ hν0 hν_le_ef hν_le_τ hp_eq hη_eq hNconn_eq
      hd_conn hd_Knat hd'_gt_eps hd'_pos hP_rain hU₁_ne hU₁_disj hU₁_reach hU₁_card hG'_deg'
  set H := restrictVC G c (U₃ : Set V) ({a : α | a ∈ pathColors c P'} ∪ (C₀ : Set α))ᶜ
  set G₂ := restrictVC G c (U₂ : Set V) (C_P : Set α)ᶜ
  set t_f : ℕ := Nat.ceil (4 / γ ^ 2)
  -- High in-degree vertices in H
  have hH_in_le : ∀ u : (U₃ : Set V), (H.inDegree u : ℝ) ≤ (1 / ε) * d' := by
    intro u
    have hle_G : H.inDegree u ≤ G.inDegree u.1 := by
      rw [Digraph.inDegree_eq_ncard, Digraph.inDegree_eq_ncard,
        ← Set.ncard_image_of_injective (H.inNeighborSet u) Subtype.val_injective]
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      rintro x ⟨y, hy, rfl⟩
      rw [Digraph.mem_inNeighborSet_iff, restrictVC_adj] at hy
      exact hy.1
    rw [(hreg u.1).2] at hle_G
    have h1 : (H.inDegree u : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hle_G
    have h2 : (d : ℝ) ≤ (1 / ε) * d' := by rw [one_div, inv_mul_eq_div, le_div_iff₀ hε0]; linarith
    exact le_trans h1 h2
  have hH_out_34 : ∀ u : (U₃ : Set V), (3 / 4) * d' ≤ (H.outDegree u : ℝ) := fun u ↦
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hd'_pos)) (hH_out u)
  have hK_pos : 0 < K := by linarith
  have hθ_le : (τ + ν) * K ≤ 1 / 4 := by
    have : K * ν ≤ γ / 8 := le_trans (mul_le_mul_of_nonneg_left hν_le_τ (le_of_lt hK_pos)) hKτ
    linarith
  have htf_card : ((t_f + 1 : ℕ) : ℝ) * (1 / ε) ≤ (1 / 2) * (Fintype.card (U₃ : Set V) : ℝ) := by
    have hcard_U₃ : (Fintype.card (U₃ : Set V) : ℝ) = (#U₃ : ℝ) := by
      exact_mod_cast Fintype.card_coe U₃
    rw [hcard_U₃]
    have h1 : 8 * ((t_f + 1 : ℕ) : ℝ) / ε ^ 2 ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hd_tf))
    have h2 : 8 * ((t_f + 1 : ℕ) : ℝ) ≤ (d : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε0)).mp h1
    have h3 : ε * (ε * (d : ℝ)) ≤ ε * d' :=
      mul_le_mul_of_nonneg_left (le_of_lt hd'_gt_eps) (le_of_lt hε0)
    have h4 : ε * d' ≤ ε * (4 * (#U₃ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε0)
    rw [mul_one_div, div_le_iff₀ hε0]
    have h5 : (d : ℝ) * ε ^ 2 = ε * (ε * (d : ℝ)) := by ring
    linarith
  have hhigh_count := exists_high_indegree_vertices H hd'_pos (by positivity) hθ_le
    hH_out_34 hH_in_le htf_card
  set High : Finset (U₃ : Set V) :=
    Finset.univ.filter fun w : (U₃ : Set V) ↦ (τ + ν) * K * d' ≤ (H.inDegree w : ℝ)
  let u₀_H : (U₃ : Set V) := ⟨v₀, hv₀_U₃⟩
  have herase_card : t_f ≤ #(High.erase u₀_H) := by
    have h := Finset.pred_card_le_card_erase (s := High) (a := u₀_H)
    change #High - 1 ≤ #(High.erase u₀_H) at h
    change t_f + 1 ≤ #High at hhigh_count
    omega
  obtain ⟨S_high, hShigh_sub, hShigh_card⟩ := Finset.exists_subset_card_eq herase_card
  let eHigh : Fin t_f ≃ S_high := (S_high.equivFinOfCardEq hShigh_card).symm
  let v_H : Fin (t_f + 1) → (U₃ : Set V) := Fin.cons u₀_H (fun i ↦ (eHigh i).1)
  have hvH_inj : Function.Injective v_H := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · rfl
    · simp only [v_H, Fin.cons_zero, Fin.cons_succ] at hij
      exact absurd hij.symm (Finset.mem_erase.mp (hShigh_sub (eHigh j').2)).1
    · simp only [v_H, Fin.cons_zero, Fin.cons_succ] at hij
      exact absurd hij (Finset.mem_erase.mp (hShigh_sub (eHigh i').2)).1
    · simp only [v_H, Fin.cons_succ] at hij
      exact congrArg Fin.succ (eHigh.injective (Subtype.ext hij))
  -- Apply lemma_path_forest on H
  set d_H : ℕ := Nat.floor ((1 - 3 * γ) * d')
  have : Nonempty (U₃ : Set V) := ⟨u₀_H⟩
  have hdH_min : d_H ≤ H.minOutDegree := by
    rw [Digraph.le_minOutDegree_iff]
    intro u
    exact Nat.cast_le.mp
      (le_trans (Nat.floor_le (mul_nonneg (by linarith) (le_of_lt hd'_pos))) (hH_out u))
  have hdH_for : pathForestD0 γ ≤ d_H := by
    rw [← hDfor_eq]
    apply Nat.le_floor
    have h1 : 2 * ((D_forest + 1 : ℕ) : ℝ) / ε ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hd_for))
    have h2 : 2 * ((D_forest + 1 : ℕ) : ℝ) ≤ (d : ℝ) * ε := (div_le_iff₀ hε0).mp h1
    have h2' : (d : ℝ) * ε = ε * (d : ℝ) := mul_comm _ _
    have h3 : (1 / 2) * d' ≤ (1 - 3 * γ) * d' :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hd'_pos)
    have h4 : (D_forest : ℝ) ≤ ((D_forest + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hdH_gt : (1 - 4 * γ) * d' ≤ (d_H : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 - 3 * γ) * d')
    have h1 : 1 / (γ * ε) ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) hd_one))
    have h2 : 1 ≤ (d : ℝ) * (γ * ε) := (div_le_iff₀ (mul_pos hγ0 hε0)).mp h1
    have h2' : (d : ℝ) * (γ * ε) = γ * (ε * (d : ℝ)) := by ring
    have h3 : γ * (ε * (d : ℝ)) ≤ γ * d' :=
      mul_le_mul_of_nonneg_left (le_of_lt hd'_gt_eps) (le_of_lt hγ0)
    linarith
  obtain ⟨P_f, hPf_rain, hPf_vdisj, hPf_cdisj, hPf_len⟩ :=
    lemma_path_forest hγ0 (hc.restrictVC _ _) hdH_for hdH_min v_H hvH_inj
  -- Lift forest paths to List V and stitch with connectors
  let R : Fin (t_f + 1) → List V := fun i ↦ (P_f i).map Subtype.val
  let startV : Fin (t_f + 1) → V := fun i ↦ (v_H i).1
  let endV : Fin (t_f + 1) → V := fun i ↦
    ((P_f i).getLast (isRainbowPath_iff.mp (hPf_rain i).1).1.ne_nil).1
  have hR_ft : ∀ i, IsRainbowPathFromTo G c (R i) (startV i) (endV i) := by
    intro i
    obtain ⟨hdir_i, hcol_i⟩ := isRainbowPath_iff.mp (hPf_rain i).1
    have hlast_i := List.getLast?_eq_some_getLast hdir_i.ne_nil
    have hFT_H : H.IsDirectedPathFromTo (P_f i) (v_H i) ((P_f i).getLast hdir_i.ne_nil) :=
      Digraph.isDirectedPathFromTo_iff.mpr ⟨hdir_i, (hPf_rain i).2, hlast_i⟩
    exact isRainbowPathFromTo_map_restrictVC (isRainbowPathFromTo_iff.mpr ⟨hFT_H, hcol_i⟩)
  have hR_in_U₃ : ∀ i x, x ∈ R i → x ∈ U₃ := by
    intro i x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hR_vdisj : ∀ i j, i ≠ j → List.Disjoint (R i) (R j) := by
    intro i j hij x hxi hxj
    rcases List.mem_map.mp hxi with ⟨yi, hyi, rfl⟩
    rcases List.mem_map.mp hxj with ⟨yj, hyj, heq⟩
    exact hPf_vdisj i j hij hyi (Subtype.ext heq ▸ hyj)
  have hR_col_out : ∀ i a, a ∈ pathColors c (R i) → a ∉ pathColors c P' ∧ a ∉ C₀ := by
    intro i a ha
    rw [pathColors_map, pathColors_def, List.mem_map] at ha
    rcases ha with ⟨e, he, rfl⟩
    have hadj := mem_pathArcs_adj (isRainbowPath_iff.mp (hPf_rain i).1).1.isChain he
    rw [restrictVC_adj] at hadj
    exact ⟨fun h1 ↦ hadj.2 (Or.inl h1), fun h2 ↦ hadj.2 (Or.inr h2)⟩
  have hR_cdisj : ∀ i j, i ≠ j → List.Disjoint (pathColors c (R i)) (pathColors c (R j)) := by
    intro i j hij a hai haj
    rw [pathColors_map] at hai haj
    exact hPf_cdisj i j hij hai haj
  have hCP_sub_P' : ∀ a ∈ C_P, a ∈ pathColors c P' := by
    have htakeP : P'.take P.length = P := by rcases hPP' with ⟨t, rfl⟩; simp
    intro a ha
    have ha' : a ∈ pathColors c P := List.mem_toFinset.mp ha
    rw [← htakeP] at ha'
    exact (pathColors_take_sublist c P' P.length).subset ha'
  have hstart_indeg : ∀ (j : ℕ) (hj1 : j + 1 < t_f + 1),
      (τ + ν) * (Fintype.card (U₂ : Set V) : ℝ) ≤
        (G₂.inDegree ⟨startV ⟨j + 1, hj1⟩,
          hU₃_sub (hR_in_U₃ ⟨j + 1, hj1⟩ _
            (List.mem_of_head? (isRainbowPathFromTo_iff.mp (hR_ft ⟨j + 1, hj1⟩)).1.head?_eq))⟩ :
            ℝ) := by
    intro j hj1
    let j_fin : Fin t_f := ⟨j, by omega⟩
    have hmem_high : v_H j_fin.succ ∈ High :=
      (Finset.mem_erase.mp (hShigh_sub (eHigh j_fin).2)).2
    have hin_H : (τ + ν) * K * d' ≤ (H.inDegree (v_H j_fin.succ) : ℝ) :=
      (Finset.mem_filter.mp hmem_high).2
    have hH_le_G₂ : H.inDegree (v_H j_fin.succ) ≤
        G₂.inDegree ⟨(v_H j_fin.succ).1, hU₃_sub (v_H j_fin.succ).2⟩ := by
      rw [Digraph.inDegree_eq_ncard, Digraph.inDegree_eq_ncard]
      let f : ↥(U₃ : Set V) → ↥(U₂ : Set V) := fun w ↦ ⟨w.1, hU₃_sub w.2⟩
      have hf_inj : Function.Injective f :=
        fun w₁ w₂ h ↦ Subtype.ext (show w₁.1 = w₂.1 from congrArg (·.1) h)
      rw [← Set.ncard_image_of_injective (H.inNeighborSet _) hf_inj]
      apply Set.ncard_le_ncard _ (Set.toFinite _)
      rintro z ⟨w, hw, rfl⟩
      rw [Digraph.mem_inNeighborSet_iff, restrictVC_adj] at hw ⊢
      exact ⟨hw.1, fun haCP ↦ hw.2 (Or.inl (hCP_sub_P' _ haCP))⟩
    have hcard_U₂ : (Fintype.card (U₂ : Set V) : ℝ) ≤ K * d' := by
      rw [show (Fintype.card (U₂ : Set V) : ℝ) = (#U₂ : ℝ) by exact_mod_cast Fintype.card_coe U₂]
      exact hU₂_card_le
    have h1 : (τ + ν) * (Fintype.card (U₂ : Set V) : ℝ) ≤ (τ + ν) * (K * d') :=
      mul_le_mul_of_nonneg_left hcard_U₂ (by positivity)
    have h2 : (H.inDegree (v_H j_fin.succ) : ℝ) ≤
        (G₂.inDegree ⟨(v_H j_fin.succ).1, hU₃_sub (v_H j_fin.succ).2⟩ : ℝ) :=
      Nat.cast_le.mpr hH_le_G₂
    have heq_v : (⟨startV ⟨j + 1, hj1⟩,
        hU₃_sub (hR_in_U₃ ⟨j + 1, hj1⟩ _
          (List.mem_of_head? (isRainbowPathFromTo_iff.mp (hR_ft ⟨j + 1, hj1⟩)).1.head?_eq))⟩ :
          (U₂ : Set V)) = ⟨(v_H j_fin.succ).1, hU₃_sub (v_H j_fin.succ).2⟩ := Subtype.ext rfl
    rw [heq_v]
    linarith
  obtain ⟨hP'_dir, hP'_col⟩ := isRainbowPath_iff.mp hP'_rain
  let p_start : V := P'.head hP'_dir.ne_nil
  have hP'_ft : IsRainbowPathFromTo G c P' p_start v₀ :=
    isRainbowPathFromTo_iff.mpr
      ⟨Digraph.isDirectedPathFromTo_iff.mpr
        ⟨hP'_dir, List.head?_eq_some_head hP'_dir.ne_nil, hP'_last⟩, hP'_col⟩
  obtain ⟨S, hS_rain, hS_len⟩ := stitch_forest_with_connectors hU₃_sub hU₃_disj_V₀ hP'_ft
    hP'_only_v₀ hC₀_no_P' hsamp hM_ge rfl hR_ft hR_in_U₃ hR_vdisj hR_col_out hR_cdisj
    hstart_indeg
  -- Conclude length ≥ (1 - ε) * d, contradicting hno_ex
  have hS_lt : (pathLength S : ℝ) < (1 - ε) * (d : ℝ) := hno_ex S hS_rain
  have hR_sum_eq : (∑ i : Fin (t_f + 1), (pathLength (R i) : ℝ)) =
      ∑ i : Fin (t_f + 1), (pathLength (P_f i) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [R, pathLength_def]
  have hS_lenR : (pathLength P' : ℝ) + ∑ i : Fin (t_f + 1), (pathLength (P_f i) : ℝ) ≤
      (pathLength S : ℝ) := by
    rw [← hR_sum_eq]; exact_mod_cast hS_len
  have hfor_ge : (1 - 5 * γ) * d' ≤ ∑ i : Fin (t_f + 1), (pathLength (P_f i) : ℝ) := by
    have h1 : (1 - γ) * ((1 - 4 * γ) * d') ≤ (1 - γ) * (d_H : ℝ) :=
      mul_le_mul_of_nonneg_left hdH_gt (by linarith)
    have h2 : (1 - 5 * γ) * d' ≤ (1 - γ) * ((1 - 4 * γ) * d') := by
      have : 0 ≤ 4 * γ ^ 2 * d' := by positivity
      linarith
    exact le_trans (le_trans h2 h1) hPf_len
  have hP_le_P'_R : (pathLength P : ℝ) ≤ (pathLength P' : ℝ) := Nat.cast_le.mpr hP_le_P'
  have hP_nn : 0 ≤ 5 * γ * (pathLength P : ℝ) := by positivity
  have h1_sub_eps : (1 - ε) * (d : ℝ) ≤ (1 - 5 * γ) * (d : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hd_pos)
  have hdist : (pathLength P : ℝ) + (1 - 5 * γ) * d' =
      (1 - 5 * γ) * (d : ℝ) + 5 * γ * (pathLength P : ℝ) := by rw [hd'_eq]; ring
  linarith

/-- Quantitative rainbow path theorem: for every `ε > 0` and every `d ≥ mainD0 ε`, every finite
nonempty loopless properly arc-colored `d`-regular directed graph `(G, c)` contains a rainbow
directed path of edge length at least `(1 - ε) * d`. -/
theorem theorem_main_eps {V α : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {c : V → V → α} {ε : ℝ} {d : ℕ}
    (hloop : G.IsLoopless) (hreg : G.IsRegularOfDegree d) (hc : IsProperArcColoring G c)
    (hε : 0 < ε) (hd : mainD0 ε ≤ d) :
    ∃ P : List V, IsRainbowPath G c P ∧ (1 - ε) * (d : ℝ) ≤ (pathLength P : ℝ) := by
  have hγ0 : 0 < mainGamma ε := lt_min (by positivity) (by norm_num)
  have hγ16 : mainGamma ε ≤ 1 / 16 := min_le_right _ _
  have h8γ : 8 * mainGamma ε ≤ ε := by
    have := min_le_left (ε / 8) (1 / 16)
    rw [← mainGamma_def] at this; linarith
  set γ := mainGamma ε
  set K := max 1 (sec1MainK ε γ)
  have hK_ge1 : 1 ≤ K := le_max_left 1 (sec1MainK ε γ)
  set K_nat := Nat.ceil K + 1
  set δ_ef := γ / K
  set α₁ := 1 / (2 * K)
  set τ := min (γ / (8 * K)) (1 / 16)
  have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
  have hKτ : K * τ ≤ γ / 8 := by
    have h1 : τ ≤ γ / (8 * K) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K)
    have h3 : K * (γ / (8 * K)) = γ / 8 := by
      have hK_ne : K ≠ 0 := by linarith
      field_simp
    linarith
  set ν := min (expanderFinderNu δ_ef τ α₁) τ
  have hν0 : 0 < ν := lt_min (expanderFinderNu_pos (by positivity) hτ0 (by positivity)) hτ0
  set p := γ / 6
  set M := Nat.ceil (4 / γ ^ 2) * (Nat.ceil (1 / ν) + 1) + 1
  exact theorem_main_eps_of_params hloop hreg hc hε hγ0 hγ16 h8γ
    (le_max_right 1 (sec1MainK ε γ)) hK_ge1 (Nat.succ_le_succ (Nat.zero_le _))
    (le_trans (Nat.le_ceil K) (by dsimp [K_nat]; push_cast; linarith))
    rfl rfl hτ0 hKτ hν0 (min_le_left _ _) (min_le_right _ _)
    rfl (Nat.le_succ _) rfl rfl rfl
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd)
    (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hd)
    (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hd)
    (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hd)
    (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hd)

end MainGraphTheorem

section SublinearErrorEnvelope

private noncomputable def activeScales (D0 : ℝ → ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun k ↦ 1 ≤ k ∧ D0 (1 / (k : ℝ)) ≤ m

private noncomputable def sublinearError (D0 : ℝ → ℕ) (m : ℕ) : ℝ :=
  if h : (activeScales D0 m).Nonempty then
    (m : ℝ) / (((activeScales D0 m).max' h : ℕ) : ℝ)
  else
    (m : ℝ)

private lemma sublinearError_nonneg (D0 : ℝ → ℕ) (m : ℕ) : 0 ≤ sublinearError D0 m := by
  dsimp [sublinearError]
  split_ifs <;> positivity

private lemma sublinearError_le (D0 : ℝ → ℕ) (m : ℕ) : sublinearError D0 m ≤ (m : ℝ) := by
  dsimp [sublinearError]
  split_ifs with h
  · have hmem := Finset.max'_mem (activeScales D0 m) h
    have hk1 : 1 ≤ (activeScales D0 m).max' h := (Finset.mem_filter.mp hmem).2.1
    exact div_le_self (Nat.cast_nonneg m) (Nat.one_le_cast.mpr hk1)
  · exact le_rfl

private lemma tendsto_sublinearError_div (D0 : ℝ → ℕ) :
    Tendsto (fun m : ℕ ↦ sublinearError D0 m / (m : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℕ := Nat.ceil (1 / ε) + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hinv_lt : 1 / (K : ℝ) < ε := by
    have h1 : 1 / ε < (K : ℝ) := by
      have hc : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      dsimp [K]; push_cast; linarith
    have h2 := mul_lt_mul_of_pos_right h1 hε
    rw [div_mul_cancel₀ 1 (ne_of_gt hε)] at h2
    exact (div_lt_iff₀ hK_pos).mpr (by linarith)
  refine ⟨max K (D0 (1 / (K : ℝ))), fun m hm ↦ ?_⟩
  have hmK : K ≤ m := le_trans (le_max_left _ _) hm
  have hmD0 : D0 (1 / (K : ℝ)) ≤ m := le_trans (le_max_right _ _) hm
  have hm1 : 1 ≤ m := le_trans hK1 hmK
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hK_mem : K ∈ activeScales D0 m := by
    simp only [activeScales, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hK1, hmD0⟩
  have hne : (activeScales D0 m).Nonempty := ⟨K, hK_mem⟩
  set k := (activeScales D0 m).max' hne
  have hKk : K ≤ k := Finset.le_max' (activeScales D0 m) K hK_mem
  have herr_eq : sublinearError D0 m / (m : ℝ) = 1 / (k : ℝ) := by
    dsimp [sublinearError]
    split_ifs
    change ((m : ℝ) / (k : ℝ)) / (m : ℝ) = 1 / (k : ℝ)
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    field_simp
  rw [Real.dist_eq, sub_zero, herr_eq, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le hK_pos (Nat.cast_le.mpr hKk)) hinv_lt

end SublinearErrorEnvelope

section AsymptoticAndGroupTheorems

/-- Universal sublinear error function `o(d)` for the main rainbow path theorem. -/
noncomputable def mainError (d : ℕ) : ℝ :=
  sublinearError mainD0 d

/-- `mainError d` is nonnegative and at most `d`. -/
theorem mainError_bounds (d : ℕ) : 0 ≤ mainError d ∧ mainError d ≤ (d : ℝ) :=
  ⟨sublinearError_nonneg mainD0 d, sublinearError_le mainD0 d⟩

/-- `mainError d = o(d)` as `d → ∞`. -/
theorem tendsto_mainError_div :
    Tendsto (fun d : ℕ ↦ mainError d / (d : ℝ)) atTop (nhds 0) :=
  tendsto_sublinearError_div mainD0

/-- Main graph-theoretic result: every finite nonempty loopless `d`-regular properly arc-colored
directed graph `(G, c)` contains a rainbow directed path of length `d - o(d)` (specifically at
least `d - mainError d`, where `mainError d / d → 0` universally as `d → ∞`). -/
theorem theorem_main {V α : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {c : V → V → α} {d : ℕ}
    (hloop : G.IsLoopless) (hreg : G.IsRegularOfDegree d) (hc : IsProperArcColoring G c) :
    ∃ P : List V, IsRainbowPath G c P ∧ (d : ℝ) - mainError d ≤ (pathLength P : ℝ) := by
  dsimp [mainError, sublinearError]
  split_ifs with h
  · set k := (activeScales mainD0 d).max' h
    have hmem := Finset.max'_mem (activeScales mainD0 d) h
    obtain ⟨hk1, hd0⟩ := (Finset.mem_filter.mp hmem).2
    have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      positivity
    obtain ⟨P, hP, hlen⟩ := theorem_main_eps hloop hreg hc hk_pos hd0
    refine ⟨P, hP, ?_⟩
    have heq : (1 - 1 / (k : ℝ)) * (d : ℝ) = (d : ℝ) - (d : ℝ) / (k : ℝ) := by ring
    linarith
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨[v₀], isRainbowPath_singleton G c v₀, by simp⟩

/-- Uniform subset-size threshold `N₀(ε)` above which every subset `S` of size `≥ N₀(ε)` in a
finite group contains a rearrangeable subset `S' ⊆ S` of size at least `(1 - ε) |S|`. -/
noncomputable def mainGroupN0 (ε : ℝ) : ℕ :=
  max (mainD0 (ε / 2) + 1) (Nat.ceil (2 / ε) + 1)

/-- Quantitative rearrangeable subset theorem: for every `ε > 0`, every finite group `Γ`, and every
subset `S : Finset Γ` with `mainGroupN0 ε ≤ #S`, there exists a rearrangeable subset `S' ⊆ S` with
`(1 - ε) * #S ≤ #S'`. -/
theorem theorem_main_group_eps {Γ : Type*} [Group Γ] [Finite Γ]
    {ε : ℝ} (hε : 0 < ε) (S : Finset Γ) (hS : mainGroupN0 ε ≤ #S) :
    ∃ S' : Finset Γ, S' ⊆ S ∧ IsRearrangeable S' ∧ (1 - ε) * (#S : ℝ) ≤ (#S' : ℝ) := by
  classical
  cases nonempty_fintype Γ
  by_cases hε1 : ε < 1
  swap
  · push Not at hε1
    refine ⟨∅, Finset.empty_subset S, isRearrangeable_empty, ?_⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    have hnn : (0 : ℝ) ≤ (#S : ℝ) := Nat.cast_nonneg _
    nlinarith
  set S₀ : Finset Γ := S.erase 1
  have hS₀_sub : S₀ ⊆ S := Finset.erase_subset 1 S
  have h1_not : (1 : Γ) ∉ S₀ := Finset.notMem_erase 1 S
  have hS_ge1 : 1 ≤ #S :=
    le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_trans (le_max_left _ _) hS)
  have hS₀_card_ge : #S - 1 ≤ #S₀ := Finset.pred_card_le_card_erase
  have hd0_le : mainD0 (ε / 2) ≤ #S₀ := by
    have h1 : mainD0 (ε / 2) + 1 ≤ #S := le_trans (le_max_left _ _) hS
    omega
  obtain ⟨P, hP, hPlen⟩ := theorem_main_eps (isLoopless_cayleyDigraph h1_not)
    (isRegularOfDegree_cayleyDigraph S₀) (isProperArcColoring_cayleyDigraph S₀)
    (by positivity : 0 < ε / 2) hd0_le
  obtain ⟨S', hS'_sub, hS'_card, hS'_rearr⟩ := exists_isRearrangeable_of_isRainbowPath_cayley hP
  refine ⟨S', Subset.trans hS'_sub hS₀_sub, hS'_rearr, ?_⟩
  rw [hS'_card]
  have hS_le_S₀ : (#S : ℝ) - 1 ≤ (#S₀ : ℝ) := by
    have h1 : #S ≤ #S₀ + 1 := by omega
    have h1R : (#S : ℝ) ≤ (#S₀ : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hmul : (1 - ε / 2) * ((#S : ℝ) - 1) ≤ (1 - ε / 2) * (#S₀ : ℝ) :=
    mul_le_mul_of_nonneg_left hS_le_S₀ (by linarith)
  have h2_le : 2 / ε ≤ (#S : ℝ) :=
    le_trans (Nat.le_ceil _)
      (Nat.cast_le.mpr (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hS)))
  have h2_eps : 2 ≤ (#S : ℝ) * ε := (div_le_iff₀ hε).mp h2_le
  have h2_comm : (#S : ℝ) * ε = ε * (#S : ℝ) := mul_comm _ _
  linarith

/-- Universal sublinear error function `o(m)` for the rearrangeable group subset theorem. -/
noncomputable def groupError (m : ℕ) : ℝ :=
  sublinearError mainGroupN0 m

/-- `groupError m` is nonnegative and at most `m`. -/
theorem groupError_bounds (m : ℕ) : 0 ≤ groupError m ∧ groupError m ≤ (m : ℝ) :=
  ⟨sublinearError_nonneg mainGroupN0 m, sublinearError_le mainGroupN0 m⟩

/-- `groupError m = o(m)` as `m → ∞`. -/
theorem tendsto_groupError_div :
    Tendsto (fun m : ℕ ↦ groupError m / (m : ℝ)) atTop (nhds 0) :=
  tendsto_sublinearError_div mainGroupN0

/-- Main group-theoretic result: for any finite group `Γ` and any subset `S : Finset Γ`, there
exists a rearrangeable subset `S' ⊆ S` of size `|S| - o(|S|)` (specifically
`#S - groupError #S ≤ #S' ≤ #S`, where `groupError m / m → 0` universally as `m → ∞`). -/
theorem theorem_main_group {Γ : Type*} [Group Γ] [Finite Γ] (S : Finset Γ) :
    ∃ S' : Finset Γ, S' ⊆ S ∧ IsRearrangeable S' ∧
      (#S : ℝ) - groupError #S ≤ (#S' : ℝ) ∧ #S' ≤ #S := by
  dsimp [groupError, sublinearError]
  split_ifs with h
  · set k := (activeScales mainGroupN0 #S).max' h
    have hmem := Finset.max'_mem (activeScales mainGroupN0 #S) h
    obtain ⟨hk1, hN0⟩ := (Finset.mem_filter.mp hmem).2
    have hk_pos : (0 : ℝ) < 1 / (k : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      positivity
    obtain ⟨S', hsub, hrearr, hcard⟩ := theorem_main_group_eps hk_pos S hN0
    refine ⟨S', hsub, hrearr, ?_, Finset.card_le_card hsub⟩
    have heq : (1 - 1 / (k : ℝ)) * (#S : ℝ) = (#S : ℝ) - (#S : ℝ) / (k : ℝ) := by ring
    linarith
  · exact ⟨∅, Finset.empty_subset S, isRearrangeable_empty, by simp, Nat.zero_le _⟩

/-- Non-vacuity witness for `theorem_main_eps` at `ε = 1 / 2` on the loopless Cayley digraph of
`Multiplicative (ZMod (mainD0 (1 / 2) + 1))` with all non-identity elements. -/
theorem nonvacuity_theorem_main_eps :
    let N := mainD0 (1 / 2) + 1
    let S : Finset (Multiplicative (ZMod N)) := Finset.univ.erase 1
    (cayleyDigraph S).IsLoopless ∧
    (cayleyDigraph S).IsRegularOfDegree (mainD0 (1 / 2)) ∧
    IsProperArcColoring (cayleyDigraph S) cayleyColor ∧
    ∃ P : List (Multiplicative (ZMod N)),
      IsRainbowPath (cayleyDigraph S) cayleyColor P ∧
      (1 - (1 / 2 : ℝ)) * (mainD0 (1 / 2) : ℝ) ≤ (pathLength P : ℝ) := by
  dsimp only
  set d := mainD0 (1 / 2)
  let N := d + 1
  set S : Finset (Multiplicative (ZMod N)) := Finset.univ.erase 1
  have h1_not : (1 : Multiplicative (ZMod N)) ∉ S := Finset.notMem_erase 1 Finset.univ
  have hcardS : #S = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, Fintype.card_multiplicative,
      ZMod.card]
    omega
  have hloop := isLoopless_cayleyDigraph h1_not
  have hreg : (cayleyDigraph S).IsRegularOfDegree d := by
    have h := isRegularOfDegree_cayleyDigraph S
    rwa [hcardS] at h
  have hc := isProperArcColoring_cayleyDigraph S
  exact ⟨hloop, hreg, hc, theorem_main_eps hloop hreg hc (by norm_num : (0 : ℝ) < 1 / 2) le_rfl⟩

/-- Non-vacuity witness for `theorem_main_group_eps` at `ε = 1 / 2` on the full group
`Multiplicative (ZMod (mainGroupN0 (1 / 2) + 1))`. -/
theorem nonvacuity_theorem_main_group_eps :
    let N := mainGroupN0 (1 / 2) + 1
    let S : Finset (Multiplicative (ZMod N)) := Finset.univ
    mainGroupN0 (1 / 2) ≤ #S ∧
    ∃ S' : Finset (Multiplicative (ZMod N)),
      S' ⊆ S ∧ IsRearrangeable S' ∧ (1 - (1 / 2 : ℝ)) * (#S : ℝ) ≤ (#S' : ℝ) := by
  dsimp only
  set m := mainGroupN0 (1 / 2)
  let N := m + 1
  set S : Finset (Multiplicative (ZMod N)) := Finset.univ
  have hcardS : m ≤ #S := by
    rw [Finset.card_univ, Fintype.card_multiplicative, ZMod.card]
    omega
  exact ⟨hcardS, theorem_main_group_eps (by norm_num : (0 : ℝ) < 1 / 2) S hcardS⟩

end AsymptoticAndGroupTheorems

end

end Papers.arxiv_2609_06706
