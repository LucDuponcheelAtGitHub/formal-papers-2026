module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Wilson, "Rainbow paths in directed
   graphs", arXiv:2609.06706, https://arxiv.org/abs/2609.06706v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06706.HeavyIntersecter
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense Subgraph Extraction

This module formalizes the second half of Section 4 of Chase Wilson's "Rainbow paths in directed
graphs" (`arXiv:2609.06706`), extracting a linear-size, high minimum-out-degree subdigraph
`G' ⊆ G[V \ V(P), C \ C(P)]` reachable by short rainbow extensions of `P`:

- Good extensions (`IsGoodExt`) and iterative capture layers (`denseLayer`).
- Out-degree lower bound for good extensions (`claim_good_children`).
- Exponential size bound for the capture layers (`claim_S_growth`) and containment of all good
  extensions (`claim_good_contained_in_S`).
- Dense subgraph extraction (`lemma_dense_extraction`) and the main dense-subgraph theorem
  (`theorem_sec_1_main`, with uniform constants `sec1MainK` and `sec1MainD0`).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2609_06706

open Finset

public section

section GoodExtensions

variable {V α : Type*}

/-- A valid path `P''` extending `P'` is a **good extension** (with respect to `B`, `ε₄`, `T`)
if `V(P'') \ V(P')` contains strictly fewer than `ε₄ * T / 2` vertices of `B`. -/
def IsGoodExt [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ ε₄ : ℝ) (d T : ℕ) (P' : List V) (B : Finset V) (P'' : List V) : Prop :=
  IsValidPath G c v₀ ε₁ d P'' ∧ P' <+: P'' ∧
    (({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) < ε₄ * (T : ℝ) / 2

/-- Definitional unfolding of `IsGoodExt`. -/
lemma isGoodExt_def [Fintype V] (G : Digraph V) (c : V → V → α) (v₀ : V)
    (ε₁ ε₄ : ℝ) (d T : ℕ) (P' : List V) (B : Finset V) (P'' : List V) :
    IsGoodExt G c v₀ ε₁ ε₄ d T P' B P'' =
      (IsValidPath G c v₀ ε₁ d P'' ∧ P' <+: P'' ∧
        (({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) < ε₄ * (T : ℝ) / 2) := by rfl

/-- Characterization of `IsGoodExt`. -/
@[simp] theorem isGoodExt_iff [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ ε₄ : ℝ} {d T : ℕ} {P' : List V} {B : Finset V} {P'' : List V} :
    IsGoodExt G c v₀ ε₁ ε₄ d T P' B P'' ↔
      IsValidPath G c v₀ ε₁ d P'' ∧ P' <+: P'' ∧
        (({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) < ε₄ * (T : ℝ) / 2 := by rfl

/-- Cumulative capture layers `S'_i` around `B` in `G[V, C \ C(P')]`: `S'_0 = B`, and
`S'_{i+1} = S'_i ∪ {w ∉ S'_i : |N^+_{G_col}(w) \ S'_i| ≤ 2 ε₁ d + T}`. -/
noncomputable def denseLayer [Fintype V] (G : Digraph V) (c : V → V → α)
    (ε₁ : ℝ) (d T : ℕ) (P' : List V) (B : Finset V) : ℕ → Finset V
  | 0 => B
  | i + 1 => by
    classical
    let prev := denseLayer G c ε₁ d T P' B i
    let Gcol := subdigraphColors G c ({a : α | a ∈ pathColors c P'})ᶜ
    exact prev ∪ (Finset.univ \ prev).filter fun w ↦
      ((Gcol.outNeighborSet w \ (prev : Set V)).ncard : ℝ) ≤ 2 * ε₁ * (d : ℝ) + (T : ℝ)

/-- Base case of `denseLayer`. -/
@[simp] theorem denseLayer_zero [Fintype V] (G : Digraph V) (c : V → V → α)
    (ε₁ : ℝ) (d T : ℕ) (P' : List V) (B : Finset V) :
    denseLayer G c ε₁ d T P' B 0 = B := by rfl

/-- Membership characterization for `denseLayer` at step `i + 1`. -/
theorem mem_denseLayer_succ_iff [Fintype V] {G : Digraph V} {c : V → V → α}
    {ε₁ : ℝ} {d T i : ℕ} {P' : List V} {B : Finset V} {w : V} :
    w ∈ denseLayer G c ε₁ d T P' B (i + 1) ↔
      w ∈ denseLayer G c ε₁ d T P' B i ∨
        ((subdigraphColors G c ({a : α | a ∈ pathColors c P'})ᶜ).outNeighborSet w \
          (denseLayer G c ε₁ d T P' B i : Set V)).ncard ≤ 2 * ε₁ * (d : ℝ) + (T : ℝ) := by
  classical
  simp only [denseLayer, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  tauto

/-- `denseLayer` is monotone in the step index. -/
theorem denseLayer_mono [Fintype V] (G : Digraph V) (c : V → V → α)
    (ε₁ : ℝ) (d T : ℕ) (P' : List V) (B : Finset V) {i j : ℕ} (hij : i ≤ j) :
    denseLayer G c ε₁ d T P' B i ⊆ denseLayer G c ε₁ d T P' B j := by
  induction hij with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro w hw
    exact mem_denseLayer_succ_iff.mpr (Or.inl (ih hw))

/-- Every prefix `Q` of a nodup list `R` containing `u` can be chosen to end at `u`. -/
private lemma exists_prefix_getLast?_of_mem {R : List V} {u : V} (hu : u ∈ R) :
    ∃ Q : List V, Q ≠ [] ∧ Q <+: R ∧ Q.getLast? = some u := by
  induction R with
  | nil => simp at hu
  | cons a t ih =>
    rw [List.mem_cons] at hu
    rcases hu with rfl | hut
    · exact ⟨[u], by simp, ⟨t, rfl⟩, rfl⟩
    · obtain ⟨Q, hQne, hQt, hQlast⟩ := ih hut
      refine ⟨a :: Q, by simp, ?_, ?_⟩
      · rcases hQt with ⟨s, rfl⟩; exact ⟨s, rfl⟩
      · cases Q with
        | nil => exact absurd rfl hQne
        | cons b s => exact hQlast

/-- Under the avoiding-extension condition on `P'`, every good extension `P''` extends `P'` by
strictly fewer than `T` edges. -/
private lemma goodExt_length_diff_lt [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ ε₄ : ℝ} {d T : ℕ} {P' : List V} {B : Finset V} (hP'ne : P' ≠ [])
    (havoid : ∀ P'' : List V, IsValidPath G c v₀ ε₁ d P'' → P' <+: P'' →
      pathLength P'' - pathLength P' = T →
      ε₄ * (T : ℝ) / 2 ≤ (({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ))
    {P'' : List V} (hgood : IsGoodExt G c v₀ ε₁ ε₄ d T P' B P'') :
    pathLength P'' - pathLength P' < T := by
  by_contra hge
  push Not at hge
  set P₀ := P''.take (P'.length + T)
  have hP'len : 1 ≤ P'.length := List.length_pos_iff.mpr hP'ne
  have hP'le : P'.length ≤ P''.length := hgood.2.1.length_le
  have hlen_le : P'.length + T ≤ P''.length := by
    simp only [pathLength_def] at hge; omega
  have hP₀_len : P₀.length = P'.length + T := List.length_take_of_le hlen_le
  have hP₀_ne : P₀ ≠ [] := by rw [← List.length_pos_iff, hP₀_len]; omega
  have hP₀_pre : P₀ <+: P'' := List.take_prefix _ _
  have hP₀_valid : IsValidPath G c v₀ ε₁ d P₀ := hgood.1.prefix hP₀_ne hP₀_pre
  have hP'_P₀ : P' <+: P₀ := by
    rcases hgood.2.1 with ⟨t, ht⟩
    have hP₀_eq : P₀ = (P' ++ t).take (P'.length + T) := by rw [ht]
    rw [hP₀_eq, List.take_append, List.take_of_length_le (by omega)]
    exact List.prefix_append P' _
  have hdiff : pathLength P₀ - pathLength P' = T := by
    simp only [pathLength_def, hP₀_len]; omega
  have hsub : {x : V | x ∈ P₀ ∧ x ∉ P'} ∩ (B : Set V) ⊆
      {x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V) :=
    fun x hx ↦ ⟨⟨hP₀_pre.subset hx.1.1, hx.1.2⟩, hx.2⟩
  have hle : (({x : V | x ∈ P₀ ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) ≤
      (({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
  linarith [havoid P₀ hP₀_valid hP'_P₀ hdiff, hgood.2.2]

/-- Under the avoiding-extension condition on `P'` (with `C` covering `P` and `P <+: P'`), no
good extension `P''` is raw-terminal. -/
private lemma goodExt_not_isRawTerminal [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ ε₄ : ℝ} {d T : ℕ} {P P' : List V} {C : Finset (List V)} {B : Finset V}
    (hPP' : P <+: P') (hcov : IsPathCover G c v₀ ε₁ d P C)
    (hnoC : ∀ P'' : List V, IsValidPath G c v₀ ε₁ d P'' → P' <+: P'' →
      pathLength P'' - pathLength P' ≤ T → ∀ R ∈ C, ¬ (R <+: P''))
    (havoid : ∀ P'' : List V, IsValidPath G c v₀ ε₁ d P'' → P' <+: P'' →
      pathLength P'' - pathLength P' = T →
      ε₄ * (T : ℝ) / 2 ≤ (({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ))
    {P'' : List V} (hgood : IsGoodExt G c v₀ ε₁ ε₄ d T P' B P'')
    (hP'ne : P' ≠ []) :
    ¬ IsRawTerminal G c v₀ ε₁ d P'' := by
  intro hraw
  have hstrong : IsStrongTerminal G c v₀ ε₁ d P'' := by
    by_contra hns
    exact hgood.1.not_isWeakTerminal (isWeakTerminal_iff.mpr ⟨hraw, hns⟩)
  obtain ⟨R, hRC, hRP''⟩ := hcov.exists_prefix hstrong (hPP'.trans hgood.2.1)
  have hlt := goodExt_length_diff_lt hP'ne havoid hgood
  exact hnoC P'' hgood.1 hgood.2.1 (le_of_lt hlt) R hRC hRP''

/-- Claim (good children): if `P''` is a good extension of `P'` whose `B`-intersection in
`V(P'') \ V(P')` is `< ε₄ * T / 2 - 1`, then strictly more than
`(d - pathLength P') - 2 * ε₁ * d - T` vertices `u` yield a good extension `P'' ++ [u]`. -/
theorem claim_good_children [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ ε₄ : ℝ} {d T : ℕ} (hreg : G.IsRegularOfDegree d) (hc : IsProperArcColoring G c)
    (hpos : 0 < ε₁ * (d : ℝ))
    {P P' : List V} {C : Finset (List V)} {B : Finset V}
    (hP'ne : P' ≠ []) (hPP' : P <+: P') (hcov : IsPathCover G c v₀ ε₁ d P C)
    (hnoC : ∀ Q : List V, IsValidPath G c v₀ ε₁ d Q → P' <+: Q →
      pathLength Q - pathLength P' ≤ T → ∀ R ∈ C, ¬ (R <+: Q))
    (havoid : ∀ Q : List V, IsValidPath G c v₀ ε₁ d Q → P' <+: Q →
      pathLength Q - pathLength P' = T →
      ε₄ * (T : ℝ) / 2 ≤ (({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ))
    {P'' : List V} (hgood : IsGoodExt G c v₀ ε₁ ε₄ d T P' B P'')
    (hB_slack : (({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) + 1 <
      ε₄ * (T : ℝ) / 2) :
    ((d : ℝ) - (pathLength P' : ℝ)) - 2 * ε₁ * (d : ℝ) - (T : ℝ) <
      (({u : V | IsGoodExt G c v₀ ε₁ ε₄ d T P' B (P'' ++ [u])}).ncard : ℝ) := by
  have hnotraw := goodExt_not_isRawTerminal hPP' hcov hnoC havoid hgood hP'ne
  have hltT : pathLength P'' - pathLength P' < T := goodExt_length_diff_lt hP'ne havoid hgood
  have hlen_le : pathLength P' ≤ pathLength P'' := by
    have := hgood.2.1.length_le; simp only [pathLength_def]; omega
  have hlen_bound : (pathLength P'' : ℝ) ≤ (pathLength P' : ℝ) + (T : ℝ) := by
    exact_mod_cast (show pathLength P'' ≤ pathLength P' + T by omega)
  have hchild := valid_children_card_gt hreg hc hpos hgood.1 hnotraw
  have hsub : {u : V | IsValidPath G c v₀ ε₁ d (P'' ++ [u])} ⊆
      {u : V | IsGoodExt G c v₀ ε₁ ε₄ d T P' B (P'' ++ [u])} := by
    intro u hu
    refine ⟨hu, hgood.2.1.trans (List.prefix_append P'' [u]), ?_⟩
    have hBsub : {x : V | x ∈ P'' ++ [u] ∧ x ∉ P'} ∩ (B : Set V) ⊆
        ({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)) ∪ {u} := by
      intro x ⟨⟨hxmem, hxnot⟩, hxB⟩
      rcases List.mem_append.mp hxmem with hxP'' | hxu
      · exact Or.inl ⟨⟨hxP'', hxnot⟩, hxB⟩
      · exact Or.inr (by simpa using hxu)
    have hcard : (({x : V | x ∈ P'' ++ [u] ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) ≤
        (({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) + 1 := by
      have h1 := Set.ncard_le_ncard hBsub (Set.toFinite _)
      have h2 := Set.ncard_union_le ({x : V | x ∈ P'' ∧ x ∉ P'} ∩ (B : Set V)) {u}
      rw [Set.ncard_singleton] at h2
      exact_mod_cast le_trans h1 h2
    linarith
  have hle_good : (({u : V | IsValidPath G c v₀ ε₁ d (P'' ++ [u])}).ncard : ℝ) ≤
      (({u : V | IsGoodExt G c v₀ ε₁ ε₄ d T P' B (P'' ++ [u])}).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
  linarith

/-- Growth bound for the capture layers: if `d' = d - pathLength P' ≥ ε * d` and
`2 * ε₁ * d + T ≤ ε * d / 2`, then each new layer `denseLayer (i + 1) \ denseLayer i` has size
at most `(2 / ε) * |denseLayer i|`. -/
theorem claim_S_growth [Fintype V] [DecidableEq V] {G : Digraph V} {c : V → V → α}
    {ε ε₁ : ℝ} {d T : ℕ} (hreg : G.IsRegularOfDegree d) (hc : IsProperArcColoring G c)
    (hε : 0 < ε) (hd : 0 < d) {P' : List V} (hP' : IsRainbowPath G c P')
    (hd' : ε * (d : ℝ) ≤ (d : ℝ) - (pathLength P' : ℝ))
    (hsmall : 2 * ε₁ * (d : ℝ) + (T : ℝ) ≤ ε * (d : ℝ) / 2)
    (B : Finset V) (i : ℕ) :
    (#(denseLayer G c ε₁ d T P' B (i + 1) \ denseLayer G c ε₁ d T P' B i) : ℝ) ≤
      (2 / ε) * (#(denseLayer G c ε₁ d T P' B i) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set prev := denseLayer G c ε₁ d T P' B i
  set Gcol := subdigraphColors G c ({a : α | a ∈ pathColors c P'})ᶜ
  set Snew := denseLayer G c ε₁ d T P' B (i + 1) \ prev
  have hSnew_spec : ∀ w ∈ Snew,
      ((Gcol.outNeighborSet w \ (prev : Set V)).ncard : ℝ) ≤ 2 * ε₁ * (d : ℝ) + (T : ℝ) := by
    intro w hw
    have ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hw
    exact (mem_denseLayer_succ_iff.mp hmem).resolve_left hnot
  have hcol_out : ∀ w : V, (d : ℝ) - (pathLength P' : ℝ) ≤ (Gcol.outDegree w : ℝ) := by
    classical
    intro w
    have hF : ({a : α | a ∈ pathColors c P'})ᶜ = ((pathColors c P').toFinset : Set α)ᶜ := by
      ext a; simp
    have h1 := outDegree_subdigraphColors_compl_ge hc (pathColors c P').toFinset w
    rw [hreg.outDegree_eq w, List.toFinset_card_of_nodup hP'.colors_nodup,
      length_pathColors] at h1
    have hGcol_eq : Gcol = subdigraphColors G c ((pathColors c P').toFinset : Set α)ᶜ := by
      simp only [Gcol, hF]
    rw [hGcol_eq]
    have hle_nat : pathLength P' ≤ d := by
      have : (pathLength P' : ℝ) ≤ (d : ℝ) := by nlinarith
      exact_mod_cast this
    have hcast : ((d - pathLength P' : ℕ) : ℝ) = (d : ℝ) - (pathLength P' : ℝ) :=
      Nat.cast_sub hle_nat
    rw [← hcast]
    exact Nat.cast_le.mpr h1
  have hdeg_into : ∀ w ∈ Snew,
      ε * (d : ℝ) / 2 ≤ ((Gcol.outNeighborSet w ∩ (prev : Set V)).ncard : ℝ) := by
    intro w hw
    have hsub : Gcol.outNeighborSet w ⊆
        (Gcol.outNeighborSet w ∩ (prev : Set V)) ∪ (Gcol.outNeighborSet w \ (prev : Set V)) :=
      fun u hu ↦ by
        by_cases hup : u ∈ prev
        · exact Or.inl ⟨hu, hup⟩
        · exact Or.inr ⟨hu, hup⟩
    have hcard : (Gcol.outDegree w : ℝ) ≤
        ((Gcol.outNeighborSet w ∩ (prev : Set V)).ncard : ℝ) +
          ((Gcol.outNeighborSet w \ (prev : Set V)).ncard : ℝ) := by
      rw [Digraph.outDegree_eq_ncard]
      exact_mod_cast le_trans (Set.ncard_le_ncard hsub (Set.toFinite _))
        (Set.ncard_union_le _ _)
    linarith [hcol_out w, hSnew_spec w hw]
  have hlow : (#Snew : ℝ) * (ε * (d : ℝ) / 2) ≤ (Gcol.arcCountBetween Snew prev : ℝ) := by
    rw [Gcol.arcCountBetween_eq_sum_outNeighbor, Nat.cast_sum]
    calc (#Snew : ℝ) * (ε * (d : ℝ) / 2) = ∑ _w ∈ Snew, (ε * (d : ℝ) / 2) := by simp
      _ ≤ ∑ w ∈ Snew, ((Gcol.outNeighborSet w ∩ (prev : Set V)).ncard : ℝ) :=
          Finset.sum_le_sum hdeg_into
  have hhigh : (Gcol.arcCountBetween Snew prev : ℝ) ≤ (#prev : ℝ) * (d : ℝ) := by
    have h1 : Gcol.arcCountBetween Snew prev ≤ G.arcCountBetween Snew prev := by
      rw [Gcol.arcCountBetween_eq_sum_outNeighbor, G.arcCountBetween_eq_sum_outNeighbor]
      refine Finset.sum_le_sum fun w _ ↦ Set.ncard_le_ncard ?_ (Set.toFinite _)
      exact Set.inter_subset_inter_left _ fun u hu ↦ (subdigraphColors_le G c _ hu)
    have h2 := G.arcCountBetween_mono_left (Finset.subset_univ Snew) prev
    rw [G.arcCountBetween_univ_left] at h2
    have h3 : ∑ v ∈ prev, G.inDegree v = #prev * d := by simp [hreg.inDegree_eq]
    rw [h3] at h2
    exact_mod_cast le_trans h1 h2
  have hpos_div : 0 < ε * (d : ℝ) / 2 := by positivity
  have hdiv : (#Snew : ℝ) ≤ (#prev : ℝ) * (d : ℝ) / (ε * (d : ℝ) / 2) :=
    (le_div_iff₀ hpos_div).mpr (le_trans hlow hhigh)
  have hsimp : (#prev : ℝ) * (d : ℝ) / (ε * (d : ℝ) / 2) = (2 / ε) * (#prev : ℝ) := by
    field_simp
  rwa [hsimp] at hdiv

/-- Every vertex at the end of a good extension `P''` of `P'` lies in `denseLayer ... T`. -/
theorem claim_good_contained_in_S [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ ε₄ : ℝ} {d T : ℕ} (hc : IsProperArcColoring G c) (hpos : 0 < ε₁ * (d : ℝ))
    {P P' : List V} {C : Finset (List V)} {B : Finset V}
    (hP'ne : P' ≠ []) (hPP' : P <+: P') (hcov : IsPathCover G c v₀ ε₁ d P C)
    (hnoC : ∀ Q : List V, IsValidPath G c v₀ ε₁ d Q → P' <+: Q →
      pathLength Q - pathLength P' ≤ T → ∀ R ∈ C, ¬ (R <+: Q))
    (havoid : ∀ Q : List V, IsValidPath G c v₀ ε₁ d Q → P' <+: Q →
      pathLength Q - pathLength P' = T →
      ε₄ * (T : ℝ) / 2 ≤ (({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ))
    {P'' : List V} (hgood : IsGoodExt G c v₀ ε₁ ε₄ d T P' B P'')
    {w : V} (hw : P''.getLast? = some w) :
    w ∈ denseLayer G c ε₁ d T P' B T := by
  classical
  by_contra hw_not
  set Gcol := subdigraphColors G c ({a : α | a ∈ pathColors c P'})ᶜ
  have hGcol_adj : ∀ x y, Gcol.Adj x y ↔ G.Adj x y ∧ c x y ∉ pathColors c P' :=
    fun _ _ ↦ subdigraphColors_adj
  set r := T - (pathLength P'' - pathLength P')
  have hltT : pathLength P'' - pathLength P' < T := goodExt_length_diff_lt hP'ne havoid hgood
  have hP'le : pathLength P' ≤ pathLength P'' := by
    have := hgood.2.1.length_le; simp only [pathLength_def]; omega
  have hiter : ∀ j : ℕ, j ≤ r → ∃ Qj : List V,
      IsGoodExt G c v₀ ε₁ ε₄ d T P' B Qj ∧
      pathLength Qj - pathLength P' = (pathLength P'' - pathLength P') + j ∧
      ∃ wj : V, Qj.getLast? = some wj ∧ wj ∉ denseLayer G c ε₁ d T P' B (T - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨P'', hgood, by simp, w, hw, by simpa using hw_not⟩
    | succ j ih =>
      intro hj_le
      obtain ⟨Qj, hQj_good, hQj_len, wj, hwj_last, hwj_not⟩ := ih (Nat.le_of_succ_le hj_le)
      have hTj : T - j = (T - (j + 1)) + 1 := by omega
      set prev := denseLayer G c ε₁ d T P' B (T - (j + 1))
      have hwj_not_succ : wj ∉ denseLayer G c ε₁ d T P' B ((T - (j + 1)) + 1) := by
        rwa [← hTj]
      have hmany : 2 * ε₁ * (d : ℝ) + (T : ℝ) <
          ((Gcol.outNeighborSet wj \ (prev : Set V)).ncard : ℝ) := by
        by_contra hle; push Not at hle
        exact hwj_not_succ (mem_denseLayer_succ_iff.mpr (Or.inr hle))
      have hQj_notraw := goodExt_not_isRawTerminal hPP' hcov hnoC havoid hQj_good hP'ne
      set Cand : Finset V := Finset.univ.filter fun u ↦ Gcol.Adj wj u ∧ u ∉ prev
      set BadCol : Finset V := Cand.filter fun u ↦ c wj u ∈ pathColors c Qj
      set BadVert : Finset V := Cand.filter fun u ↦ u ∈ Qj
      set BadWeak : Finset V := Cand.filter fun u ↦ IsWeakTerminal G c v₀ ε₁ d (Qj ++ [u])
      have hCand_card : (#Cand : ℝ) = ((Gcol.outNeighborSet wj \ (prev : Set V)).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset]; congr 2; ext u
        simp [Cand, Digraph.mem_outNeighborSet_iff]
      have hBadCol : #BadCol ≤ T := by
        have himg : #(BadCol.image (c wj)) = #BadCol :=
          Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ by
            simp only [BadCol, Cand, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hu₁ hu₂
            exact hc.out_inj ((hGcol_adj _ _).mp hu₁.1.1).1 ((hGcol_adj _ _).mp hu₂.1.1).1 heq
        rw [← himg]
        have hdrop : BadCol.image (c wj) ⊆ ((pathColors c Qj).drop (pathLength P')).toFinset := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
          simp only [BadCol, Cand, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hnotP' : c wj u ∉ pathColors c P' := ((hGcol_adj _ _).mp hu.1.1).2
          have hsplit : pathColors c Qj =
              pathColors c P' ++ (pathColors c Qj).drop (pathLength P') := by
            have hpre_col : pathColors c P' = (pathColors c Qj).take (pathLength P') := by
              rcases hQj_good.2.1 with ⟨t, ht⟩
              rw [← ht]
              have hP'l : ∃ z, P'.getLast? = some z :=
                ⟨P'.getLast hP'ne, List.getLast?_eq_some_getLast hP'ne⟩
              rcases hP'l with ⟨z, hz⟩
              have htail : P' ++ t = P' ++ (z :: t).tail := rfl
              rw [htail, pathColors_append_tail c hz rfl]
              simp
            conv_lhs => rw [← List.take_append_drop (pathLength P') (pathColors c Qj), ← hpre_col]
          rw [hsplit, List.mem_append] at hu
          exact List.mem_toFinset.mpr (hu.2.resolve_left hnotP')
        have hlen_drop : ((pathColors c Qj).drop (pathLength P')).length ≤ T := by
          rw [List.length_drop, length_pathColors]; omega
        exact le_trans (Finset.card_le_card hdrop) (le_trans (List.toFinset_card_le _) hlen_drop)
      have hBadVert : (#BadVert : ℝ) < ε₁ * (d : ℝ) := by
        have hsub : (BadVert : Set V) ⊆ G.outNeighborSet wj ∩ {x : V | x ∈ Qj} := fun u hu ↦ by
          simp only [BadVert, Cand, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and] at hu
          exact ⟨((hGcol_adj _ _).mp hu.1.1).1, hu.2⟩
        have hle : (#BadVert : ℝ) ≤ ((G.outNeighborSet wj ∩ {x : V | x ∈ Qj}).ncard : ℝ) := by
          rw [← Set.ncard_coe_finset]
          exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
        linarith [hQj_good.1.outNeighbor_inter_lt hQj_notraw hwj_last]
      have hBadWeak : (#BadWeak : ℝ) < ε₁ * (d : ℝ) := by
        by_cases hempty : BadWeak = ∅
        · rw [hempty, Finset.card_empty, Nat.cast_zero]; exact hpos
        · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
          simp only [BadWeak, Cand, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀
          have hlen2 : 2 ≤ (Qj ++ [u₀]).length := by
            have := hQj_good.1.isRainbowPath.isDirectedPath.length_pos; simp; omega
          have hlt : (({u : V | IsRawTerminal G c v₀ ε₁ d (Qj ++ [u])}).ncard : ℝ) <
              ε₁ * (d : ℝ) := by
            by_contra hge; push Not at hge
            exact hu₀.2.not_isStrongTerminal
              (isStrongTerminal_iff.mpr ⟨hu₀.2.isRawTerminal, hlen2, by simpa using hge⟩)
          have hsub : (BadWeak : Set V) ⊆ {u : V | IsRawTerminal G c v₀ ε₁ d (Qj ++ [u])} :=
            fun u hu ↦ (Finset.mem_filter.mp hu).2.isRawTerminal
          have hle : (#BadWeak : ℝ) ≤
              (({u : V | IsRawTerminal G c v₀ ε₁ d (Qj ++ [u])}).ncard : ℝ) := by
            rw [← Set.ncard_coe_finset]
            exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
          linarith
      have hRem_pos : 0 < #(Cand \ (BadCol ∪ BadVert ∪ BadWeak)) := by
        have h1 := Finset.le_card_sdiff (BadCol ∪ BadVert ∪ BadWeak) Cand
        have h2 : #(BadCol ∪ BadVert ∪ BadWeak) ≤ #BadCol + #BadVert + #BadWeak :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hlt_R : (#BadCol : ℝ) + (#BadVert : ℝ) + (#BadWeak : ℝ) < (#Cand : ℝ) := by
          have hBadColR : (#BadCol : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hBadCol
          linarith
        have hlt_nat : #BadCol + #BadVert + #BadWeak < #Cand := by exact_mod_cast hlt_R
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hRem_pos
      simp only [Finset.mem_sdiff, Finset.mem_union, BadCol, BadVert, BadWeak, Finset.mem_filter,
        not_or, not_and] at hu
      have huCand := Finset.mem_filter.mp hu.1
      have hQj_ne := hQj_good.1.isRainbowPath.isDirectedPath.ne_nil
      have hValid_next : IsValidPath G c v₀ ε₁ d (Qj ++ [u]) := by
        rw [isValidPath_iff]
        refine ⟨hQj_good.1.isRainbowPath.append_singleton hwj_last
            ((hGcol_adj _ _).mp huCand.2.1).1 (hu.2.1.2 hu.1) (hu.2.1.1 hu.1),
          ?_, hu.2.2 hu.1, ?_⟩
        · rw [← head?_of_prefix hQj_ne (List.prefix_append Qj [u]), hQj_good.1.head?_eq]
        · intro Q hpre hne
          have hQpre : Q <+: Qj := by simpa using prefix_dropLast_of_strict_prefix hpre hne
          by_cases hQQj : Q = Qj
          · rwa [hQQj]
          · exact hQj_good.1.not_isRawTerminal_of_prefix Q hQpre hQQj
      have hu_notB : u ∉ B := fun huB ↦
        huCand.2.2 (denseLayer_mono G c ε₁ d T P' B (Nat.zero_le _) huB)
      have hGood_next : IsGoodExt G c v₀ ε₁ ε₄ d T P' B (Qj ++ [u]) := by
        refine ⟨hValid_next, hQj_good.2.1.trans (List.prefix_append Qj [u]), ?_⟩
        have heq : {x : V | x ∈ Qj ++ [u] ∧ x ∉ P'} ∩ (B : Set V) =
            {x : V | x ∈ Qj ∧ x ∉ P'} ∩ (B : Set V) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
            Finset.mem_coe]
          exact ⟨fun ⟨⟨hx1, hx2⟩, hxB⟩ ↦
            ⟨⟨hx1.elim id fun h ↦ absurd (h ▸ hxB) hu_notB, hx2⟩, hxB⟩,
            fun ⟨⟨hx1, hx2⟩, hxB⟩ ↦ ⟨⟨Or.inl hx1, hx2⟩, hxB⟩⟩
        rw [heq]; exact hQj_good.2.2
      have hlen_next : pathLength (Qj ++ [u]) - pathLength P' =
          (pathLength P'' - pathLength P') + (j + 1) := by
        rw [pathLength_concat hQj_ne u]
        have hle : pathLength P' ≤ pathLength Qj := by
          have := hQj_good.2.1.length_le; simp only [pathLength_def]; omega
        omega
      exact ⟨Qj ++ [u], hGood_next, hlen_next, u, by simp, huCand.2.2⟩
  obtain ⟨Qr, hQr_good, hQr_len, _, _⟩ := hiter r le_rfl
  have hlt := goodExt_length_diff_lt hP'ne havoid hQr_good
  omega

/-- Every good extension `Q` with at most `i₀ - 1` vertices of `B` in `V(Q) \ V(P')` extends to
a good extension ending in `B \ V(P')` with at most `i₀` vertices of `B` in `V(R) \ V(P')`. -/
private lemma exists_goodExt_ending_in_B [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε₁ ε₄ : ℝ} {d T i₀ : ℕ} (hreg : G.IsRegularOfDegree d) (hc : IsProperArcColoring G c)
    (hpos : 0 < ε₁ * (d : ℝ))
    {P P' : List V} {C : Finset (List V)} {B : Finset V}
    (hP'ne : P' ≠ []) (hPP' : P <+: P') (hcov : IsPathCover G c v₀ ε₁ d P C)
    (hnoC : ∀ Q : List V, IsValidPath G c v₀ ε₁ d Q → P' <+: Q →
      pathLength Q - pathLength P' ≤ T → ∀ R ∈ C, ¬ (R <+: Q))
    (havoid : ∀ Q : List V, IsValidPath G c v₀ ε₁ d Q → P' <+: Q →
      pathLength Q - pathLength P' = T →
      ε₄ * (T : ℝ) / 2 ≤ (({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ))
    (hstep_pos : 0 < ((d : ℝ) - (pathLength P' : ℝ)) - 2 * ε₁ * (d : ℝ) - (T : ℝ))
    (hi₀_lt : (i₀ : ℝ) < ε₄ * (T : ℝ) / 2)
    {Q : List V} (hQ_good : IsGoodExt G c v₀ ε₁ ε₄ d T P' B Q)
    (hQ_B : ({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard + 1 ≤ i₀) :
    ∃ R : List V, IsGoodExt G c v₀ ε₁ ε₄ d T P' B R ∧ Q <+: R ∧
      ({x : V | x ∈ R ∧ x ∉ P'} ∩ (B : Set V)).ncard ≤ i₀ ∧
      ∃ z : V, R.getLast? = some z ∧ z ∈ B ∧ z ∉ P' := by
  suffices h : ∀ k : ℕ, ∀ S : List V, IsGoodExt G c v₀ ε₁ ε₄ d T P' B S →
      ({x : V | x ∈ S ∧ x ∉ P'} ∩ (B : Set V)).ncard + 1 ≤ i₀ →
      T - (pathLength S - pathLength P') ≤ k →
      ∃ R : List V, IsGoodExt G c v₀ ε₁ ε₄ d T P' B R ∧ S <+: R ∧
        ({x : V | x ∈ R ∧ x ∉ P'} ∩ (B : Set V)).ncard ≤ i₀ ∧
        ∃ z : V, R.getLast? = some z ∧ z ∈ B ∧ z ∉ P' from
    h (T - (pathLength Q - pathLength P')) Q hQ_good hQ_B le_rfl
  intro k
  induction k with
  | zero =>
    intro S hS _ hle
    have hlt := goodExt_length_diff_lt hP'ne havoid hS
    omega
  | succ k ih =>
    intro S hS hSB hle
    have hslack : (({x : V | x ∈ S ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) + 1 <
        ε₄ * (T : ℝ) / 2 := by
      have hcast : (({x : V | x ∈ S ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) + 1 ≤ (i₀ : ℝ) := by
        exact_mod_cast hSB
      linarith
    have hchild := claim_good_children hreg hc hpos hP'ne hPP' hcov hnoC havoid hS hslack
    have hgt0 : (0 : ℝ) <
        (({u : V | IsGoodExt G c v₀ ε₁ ε₄ d T P' B (S ++ [u])}).ncard : ℝ) := by linarith
    obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt (Nat.cast_pos.mp hgt0))
    have hu_notS : u ∉ S := fun huS ↦
      (List.nodup_append.mp hu.1.isRainbowPath.isDirectedPath.nodup).2.2 u huS u
        List.mem_cons_self rfl
    have hu_notP' : u ∉ P' := fun huP' ↦ hu_notS (hS.2.1.subset huP')
    by_cases huB : u ∈ B
    · refine ⟨S ++ [u], hu, List.prefix_append S [u], ?_, u, by simp, huB, hu_notP'⟩
      have hsub : {x : V | x ∈ S ++ [u] ∧ x ∉ P'} ∩ (B : Set V) ⊆
          ({x : V | x ∈ S ∧ x ∉ P'} ∩ (B : Set V)) ∪ {u} := by
        intro x ⟨⟨hx1, hx2⟩, hxB⟩
        rcases List.mem_append.mp hx1 with hxS | hxu
        · exact Or.inl ⟨⟨hxS, hx2⟩, hxB⟩
        · exact Or.inr (by simpa using hxu)
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 := Set.ncard_union_le ({x : V | x ∈ S ∧ x ∉ P'} ∩ (B : Set V)) {u}
      rw [Set.ncard_singleton] at h2
      omega
    · have hSB' : ({x : V | x ∈ S ++ [u] ∧ x ∉ P'} ∩ (B : Set V)).ncard + 1 ≤ i₀ := by
        have heq : {x : V | x ∈ S ++ [u] ∧ x ∉ P'} ∩ (B : Set V) =
            {x : V | x ∈ S ∧ x ∉ P'} ∩ (B : Set V) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
            Finset.mem_coe]
          exact ⟨fun ⟨⟨hx1, hx2⟩, hxB⟩ ↦
            ⟨⟨hx1.elim id fun h ↦ absurd (h ▸ hxB) huB, hx2⟩, hxB⟩,
            fun ⟨⟨hx1, hx2⟩, hxB⟩ ↦ ⟨⟨Or.inl hx1, hx2⟩, hxB⟩⟩
        rwa [heq]
      have hSne := hS.1.isRainbowPath.isDirectedPath.ne_nil
      have hlen_next : pathLength (S ++ [u]) = pathLength S + 1 := pathLength_concat hSne u
      have hP'le : pathLength P' ≤ pathLength S := by
        have := hS.2.1.length_le; simp only [pathLength_def]; omega
      have hltS := goodExt_length_diff_lt hP'ne havoid hS
      obtain ⟨R, hRgood, hRpre, hRB, z, hzlast, hzB, hznotP'⟩ :=
        ih (S ++ [u]) hu hSB' (by omega)
      exact ⟨R, hRgood, (List.prefix_append S [u]).trans hRpre, hRB, z, hzlast, hzB, hznotP'⟩

end GoodExtensions

section DenseExtraction

variable {V α : Type*}

/-- Dense extraction lemma (Section 4, second part): given an avoiding extension `P'` of `P`
with respect to `(C, B)` and parameters satisfying `6 ≤ ε₄ * T / 2`, `2 * ε₁ * d + T ≤ ε * d / 2`,
and `4 * K₂ / (ε₄ * T) * d + 2 * ε₁ * d + T < d'`, there exists a nonempty subset
`U ⊆ V \ V(P')` such that:
1. every `u ∈ U` is reached by a rainbow path extending `P'` by strictly fewer than `T` edges;
2. `#U ≤ (1 / ε) * (3 / ε) ^ T * K₂ * d'`;
3. every vertex of `G'' = restrictVC G c U (pathColors c P')ᶜ` has out-degree strictly greater
   than `d' - 2 * ε₁ * d - T - (4 * K₂ / (ε₄ * T)) * d`. -/
theorem lemma_dense_extraction [Fintype V] {G : Digraph V} {c : V → V → α} {v₀ : V}
    {ε ε₁ K₂ ε₄ : ℝ} {d T : ℕ} (hreg : G.IsRegularOfDegree d) (hc : IsProperArcColoring G c)
    (hε : 0 < ε) (hε_le1 : ε ≤ 1) (hε₁ : 0 < ε₁) (hK₂ : 0 < K₂) (hε₄ : 0 < ε₄) (hd : 0 < d)
    (hT6 : 6 ≤ ε₄ * (T : ℝ) / 2)
    (hsmall : 2 * ε₁ * (d : ℝ) + (T : ℝ) ≤ ε * (d : ℝ) / 2)
    (hno : ∀ Q : List V, IsRainbowPath G c Q → (pathLength Q : ℝ) < (1 - ε) * (d : ℝ))
    {P P' : List V} {C : Finset (List V)} {B : Finset V}
    (hP' : IsValidPath G c v₀ ε₁ d P') (hPP' : P <+: P')
    (hcov : IsPathCover G c v₀ ε₁ d P C)
    (hB_card : (#B : ℝ) ≤ K₂ * (d : ℝ))
    (hnoC : ∀ Q : List V, IsValidPath G c v₀ ε₁ d Q → P' <+: Q →
      pathLength Q - pathLength P' ≤ T → ∀ R ∈ C, ¬ (R <+: Q))
    (havoid : ∀ Q : List V, IsValidPath G c v₀ ε₁ d Q → P' <+: Q →
      pathLength Q - pathLength P' = T →
      ε₄ * (T : ℝ) / 2 ≤ (({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ))
    (hdeg_pos : 0 < ((d : ℝ) - (pathLength P' : ℝ)) - 2 * ε₁ * (d : ℝ) - (T : ℝ) -
      (4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ)) :
    ∃ U : Finset V,
      U.Nonempty ∧
      (∀ u ∈ U, u ∉ P') ∧
      (∀ u ∈ U, ∃ Q : List V, IsRainbowPath G c Q ∧ P' <+: Q ∧
        pathLength Q - pathLength P' < T ∧ Q.getLast? = some u) ∧
      (#U : ℝ) ≤ (1 / ε) * (3 / ε) ^ T * K₂ * ((d - pathLength P' : ℕ) : ℝ) ∧
      ∀ u : (U : Set V),
        (((d - pathLength P' : ℕ) : ℝ) - 2 * ε₁ * (d : ℝ) - (T : ℝ) -
          (4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ)) ≤
          ((restrictVC G c (U : Set V) ({a : α | a ∈ pathColors c P'})ᶜ).outDegree u : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpos : 0 < ε₁ * (d : ℝ) := mul_pos hε₁ hd_pos
  have hP'ne : P' ≠ [] := hP'.isRainbowPath.isDirectedPath.ne_nil
  have hP'lt : (pathLength P' : ℝ) < (1 - ε) * (d : ℝ) := hno P' hP'.isRainbowPath
  have hd'_ge : ε * (d : ℝ) ≤ (d : ℝ) - (pathLength P' : ℝ) := by linarith
  have hP'le_d : pathLength P' ≤ d := by
    have : (pathLength P' : ℝ) ≤ (d : ℝ) := by nlinarith
    exact_mod_cast this
  have hd'_cast : ((d - pathLength P' : ℕ) : ℝ) = (d : ℝ) - (pathLength P' : ℝ) :=
    Nat.cast_sub hP'le_d
  have hT_pos : (0 : ℝ) < (T : ℝ) := by nlinarith
  have hγ'_nonneg : 0 ≤ (4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ) := by positivity
  have hstep_pos : 0 < ((d : ℝ) - (pathLength P' : ℝ)) - 2 * ε₁ * (d : ℝ) - (T : ℝ) := by
    linarith
  -- Upper index M = ⌊ε₄ * T / 2⌋ - 1
  set M : ℕ := Nat.floor (ε₄ * (T : ℝ) / 2) - 1
  have hfloor_ge : 6 ≤ Nat.floor (ε₄ * (T : ℝ) / 2) := Nat.le_floor hT6
  have hM_ge2 : 2 ≤ M := by omega
  have hM_lt : (M : ℝ) < ε₄ * (T : ℝ) / 2 := by
    have hfl : (Nat.floor (ε₄ * (T : ℝ) / 2) : ℝ) ≤ ε₄ * (T : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    have hMcast : (M : ℝ) = (Nat.floor (ε₄ * (T : ℝ) / 2) : ℝ) - 1 := by
      have : 1 ≤ Nat.floor (ε₄ * (T : ℝ) / 2) := by omega
      simpa [M] using Nat.cast_sub (R := ℝ) this
    linarith
  have hMsub_ge : ε₄ * (T : ℝ) / 4 ≤ ((M - 1 : ℕ) : ℝ) := by
    have hfl : ε₄ * (T : ℝ) / 2 - 1 < (Nat.floor (ε₄ * (T : ℝ) / 2) : ℝ) := by
      linarith [Nat.lt_floor_add_one (ε₄ * (T : ℝ) / 2)]
    have hcast : ((M - 1 : ℕ) : ℝ) = (Nat.floor (ε₄ * (T : ℝ) / 2) : ℝ) - 2 := by
      have h1 : M - 1 = Nat.floor (ε₄ * (T : ℝ) / 2) - 2 := by omega
      rw [h1, Nat.cast_sub (by omega : 2 ≤ Nat.floor (ε₄ * (T : ℝ) / 2))]
      norm_num
    linarith
  -- Define H_i, V_H i, and B_i
  let inH : ℕ → List V → Prop := fun i R ↦
    IsGoodExt G c v₀ ε₁ ε₄ d T P' B R ∧
      ({x : V | x ∈ R ∧ x ∉ P'} ∩ (B : Set V)).ncard ≤ i ∧
      ∃ z : V, R.getLast? = some z ∧ z ∈ B ∧ z ∉ P'
  let VH : ℕ → Finset V := fun i ↦
    Finset.univ.filter fun u ↦ ∃ R : List V, inH i R ∧ u ∈ R ∧ u ∉ P'
  let Bi : ℕ → Finset V := fun i ↦ VH i ∩ B
  have hBi_mono : ∀ {i j : ℕ}, i ≤ j → Bi i ⊆ Bi j := by
    intro i j hij u hu
    simp only [Bi, VH, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu.1 with ⟨R, ⟨hRgood, hRle, hRlast⟩, huR, hunot⟩
    exact ⟨⟨R, ⟨hRgood, le_trans hRle hij, hRlast⟩, huR, hunot⟩, hu.2⟩
  -- Pigeonhole on i ∈ [2, M] to pick i₀ with |B_{i₀} \ B_{i₀ - 1}| ≤ (4 * K₂ / (ε₄ * T)) * d
  set I : Finset ℕ := Finset.Icc 2 M
  have hI_card : #I = M - 1 := by rw [Nat.card_Icc]; omega
  have hI_ne : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; rw [h, Finset.card_empty] at hI_card; omega
  have hsum_le : ∑ j ∈ I, #(Bi j \ Bi (j - 1)) ≤ #B := by
    have hdisj : Set.PairwiseDisjoint (I : Set ℕ) fun j ↦ Bi j \ Bi (j - 1) := by
      intro i hi j hj hij
      change Disjoint (Bi i \ Bi (i - 1)) (Bi j \ Bi (j - 1))
      rw [Finset.disjoint_left]
      intro u hui huj
      simp only [Finset.mem_sdiff] at hui huj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact huj.2 (hBi_mono (by omega : i ≤ j - 1) hui.1)
      · exact hui.2 (hBi_mono (by omega : j ≤ i - 1) huj.1)
    have hsub : I.biUnion (fun j ↦ Bi j \ Bi (j - 1)) ⊆ B := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨j, _, huj⟩
      exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp huj).1).2
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hex_i0 : ∃ i₀ ∈ I, (#(Bi i₀ \ Bi (i₀ - 1)) : ℝ) ≤ (4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_gt : (#I : ℝ) * ((4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ)) <
        ∑ j ∈ I, (#(Bi j \ Bi (j - 1)) : ℝ) := by
      calc (#I : ℝ) * ((4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ))
          = ∑ _j ∈ I, ((4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ)) := by simp
        _ < ∑ j ∈ I, (#(Bi j \ Bi (j - 1)) : ℝ) := Finset.sum_lt_sum_of_nonempty hI_ne hall
    have hsum_leR : ∑ j ∈ I, (#(Bi j \ Bi (j - 1)) : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hsum_le
    have hI_ge : ε₄ * (T : ℝ) / 4 ≤ (#I : ℝ) := by rw [hI_card]; exact hMsub_ge
    have hprod : K₂ * (d : ℝ) ≤ (#I : ℝ) * ((4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ)) := by
      have h1 : (ε₄ * (T : ℝ) / 4) * ((4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ)) = K₂ * (d : ℝ) := by
        field_simp
      rw [← h1]
      exact mul_le_mul_of_nonneg_right hI_ge hγ'_nonneg
    linarith
  obtain ⟨i₀, hi₀I, hi₀_diff⟩ := hex_i0
  have hi₀_ge2 : 2 ≤ i₀ := (Finset.mem_Icc.mp hi₀I).1
  have hi₀_leM : i₀ ≤ M := (Finset.mem_Icc.mp hi₀I).2
  have hi₀_lt : (i₀ : ℝ) < ε₄ * (T : ℝ) / 2 := lt_of_le_of_lt (Nat.cast_le.mpr hi₀_leM) hM_lt
  set B' : Finset V := Bi i₀ \ Bi (i₀ - 1)
  set U : Finset V := VH i₀ \ B'
  -- Helper: every good child of Q (with ≤ i₀ - 1 vertices in B) lands in VH i₀
  have hchild_in_VH : ∀ (Q : List V), IsGoodExt G c v₀ ε₁ ε₄ d T P' B Q →
      ({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard + 1 ≤ i₀ →
      ∀ u : V, IsGoodExt G c v₀ ε₁ ε₄ d T P' B (Q ++ [u]) → u ∈ VH i₀ := by
    intro Q hQ hQB u hu
    have hu_notQ : u ∉ Q := fun huQ ↦
      (List.nodup_append.mp hu.1.isRainbowPath.isDirectedPath.nodup).2.2 u huQ u
        List.mem_cons_self rfl
    have hu_notP' : u ∉ P' := fun huP' ↦ hu_notQ (hQ.2.1.subset huP')
    by_cases huB : u ∈ B
    · refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, Q ++ [u], ⟨hu, ?_, u, by simp, huB, hu_notP'⟩, by simp, hu_notP'⟩
      have hsub : {x : V | x ∈ Q ++ [u] ∧ x ∉ P'} ∩ (B : Set V) ⊆
          ({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)) ∪ {u} := by
        intro x ⟨⟨hx1, hx2⟩, hxB⟩
        rcases List.mem_append.mp hx1 with hxQ | hxu
        · exact Or.inl ⟨⟨hxQ, hx2⟩, hxB⟩
        · exact Or.inr (by simpa using hxu)
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 := Set.ncard_union_le ({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)) {u}
      rw [Set.ncard_singleton] at h2
      omega
    · have huB_card : ({x : V | x ∈ Q ++ [u] ∧ x ∉ P'} ∩ (B : Set V)).ncard + 1 ≤ i₀ := by
        have heq : {x : V | x ∈ Q ++ [u] ∧ x ∉ P'} ∩ (B : Set V) =
            {x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
            Finset.mem_coe]
          exact ⟨fun ⟨⟨hx1, hx2⟩, hxB⟩ ↦
            ⟨⟨hx1.elim id fun h ↦ absurd (h ▸ hxB) huB, hx2⟩, hxB⟩,
            fun ⟨⟨hx1, hx2⟩, hxB⟩ ↦ ⟨⟨Or.inl hx1, hx2⟩, hxB⟩⟩
        rwa [heq]
      obtain ⟨R, hRgood, hRpre, hRB, z, hzlast, hzB, hznotP'⟩ :=
        exists_goodExt_ending_in_B hreg hc hpos hP'ne hPP' hcov hnoC havoid hstep_pos hi₀_lt
          hu huB_card
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, R, ⟨hRgood, hRB, z, hzlast, hzB, hznotP'⟩,
        hRpre.subset (by simp), hu_notP'⟩
  -- Helper: every u ∈ U is the endpoint of a good extension Q with ≤ i₀ - 1 vertices in B
  have hex_good_prefix : ∀ u ∈ U, ∃ Q : List V, IsGoodExt G c v₀ ε₁ ε₄ d T P' B Q ∧
      Q.getLast? = some u ∧ ({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard + 1 ≤ i₀ := by
    intro u hu
    have ⟨huVH, hunotB'⟩ := Finset.mem_sdiff.mp hu
    by_cases huB : u ∈ B
    · have huBi_prev : u ∈ Bi (i₀ - 1) := by
        by_contra hnot
        exact hunotB' (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨huVH, huB⟩, hnot⟩)
      have huVH_prev : u ∈ VH (i₀ - 1) := (Finset.mem_inter.mp huBi_prev).1
      obtain ⟨R, ⟨hRgood, hRle, _⟩, huR, hunotP'⟩ := (Finset.mem_filter.mp huVH_prev).2
      obtain ⟨Q, hQne, hQR, hQlast⟩ := exists_prefix_getLast?_of_mem huR
      have hP'Q : P' <+: Q :=
        (prefix_or_prefix_of_prefix hRgood.2.1 hQR).elim id fun hQP' ↦
          absurd (hQP'.subset (List.mem_of_getLast? hQlast)) hunotP'
      have hsub : {x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V) ⊆
          {x : V | x ∈ R ∧ x ∉ P'} ∩ (B : Set V) :=
        fun x hx ↦ ⟨⟨hQR.subset hx.1.1, hx.1.2⟩, hx.2⟩
      have hQle : ({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard ≤ i₀ - 1 :=
        le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) hRle
      have hQgood : IsGoodExt G c v₀ ε₁ ε₄ d T P' B Q :=
        ⟨hRgood.1.prefix hQne hQR, hP'Q, lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hi₀_lt⟩
      exact ⟨Q, hQgood, hQlast, by omega⟩
    · obtain ⟨R, ⟨hRgood, hRle, z, hzlast, hzB, hznotP'⟩, huR, hunotP'⟩ :=
        (Finset.mem_filter.mp huVH).2
      obtain ⟨Q, hQne, hQR, hQlast⟩ := exists_prefix_getLast?_of_mem huR
      have hP'Q : P' <+: Q :=
        (prefix_or_prefix_of_prefix hRgood.2.1 hQR).elim id fun hQP' ↦
          absurd (hQP'.subset (List.mem_of_getLast? hQlast)) hunotP'
      have hz_notQ : z ∉ Q := by
        rcases hQR with ⟨t, rfl⟩
        cases t with
        | nil =>
          simp only [List.append_nil] at hzlast
          have heq : u = z := Option.some.inj (hQlast.symm.trans hzlast)
          exact absurd (heq ▸ hzB) huB
        | cons a s =>
          have hzt : z ∈ a :: s := by
            rw [List.getLast?_append_of_ne_nil _ (by simp)] at hzlast
            exact List.mem_of_getLast? hzlast
          exact fun hzQ ↦
            (List.nodup_append.mp hRgood.1.isRainbowPath.isDirectedPath.nodup).2.2 z hzQ z hzt rfl
      have hsub : ({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)) ∪ {z} ⊆
          {x : V | x ∈ R ∧ x ∉ P'} ∩ (B : Set V) := by
        intro x hx
        rcases hx with ⟨⟨hxQ, hxnotP'⟩, hxB⟩ | rfl
        · exact ⟨⟨hQR.subset hxQ, hxnotP'⟩, hxB⟩
        · exact ⟨⟨List.mem_of_getLast? hzlast, hznotP'⟩, hzB⟩
      have hdisj : Disjoint ({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)) {z} :=
        Set.disjoint_singleton_right.mpr fun h ↦ hz_notQ h.1.1
      have hcard : ({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard + 1 ≤
          ({x : V | x ∈ R ∧ x ∉ P'} ∩ (B : Set V)).ncard := by
        have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.finite_singleton z),
          Set.ncard_singleton] at h1
        exact h1
      have hQgood : IsGoodExt G c v₀ ε₁ ε₄ d T P' B Q :=
        ⟨hRgood.1.prefix hQne hQR, hP'Q, lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hi₀_lt⟩
      exact ⟨Q, hQgood, hQlast, by omega⟩
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · -- U.Nonempty (using good children of P')
    have hP'_B : ({x : V | x ∈ P' ∧ x ∉ P'} ∩ (B : Set V)).ncard = 0 := by
      have hempty : {x : V | x ∈ P' ∧ x ∉ P'} ∩ (B : Set V) = ∅ := by ext x; simp
      rw [hempty, Set.ncard_empty]
    have hP'_good : IsGoodExt G c v₀ ε₁ ε₄ d T P' B P' := by
      refine ⟨hP', List.prefix_refl P', ?_⟩
      rw [hP'_B, Nat.cast_zero]; linarith
    have hP'_slack : (({x : V | x ∈ P' ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) + 1 <
        ε₄ * (T : ℝ) / 2 := by
      rw [hP'_B, Nat.cast_zero]; linarith
    have hchild := claim_good_children hreg hc hpos hP'ne hPP' hcov hnoC havoid hP'_good hP'_slack
    set Ch : Finset V := Finset.univ.filter fun u ↦ IsGoodExt G c v₀ ε₁ ε₄ d T P' B (P' ++ [u])
    have hCh_eq : ({u : V | IsGoodExt G c v₀ ε₁ ε₄ d T P' B (P' ++ [u])}).ncard = #Ch := by
      rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [Ch]
    have hCh_sub : Ch \ B' ⊆ U := by
      intro u hu
      have ⟨huCh, hunotB'⟩ := Finset.mem_sdiff.mp hu
      exact Finset.mem_sdiff.mpr
        ⟨hchild_in_VH P' hP'_good (by omega) u (Finset.mem_filter.mp huCh).2, hunotB'⟩
    have hcard_pos : 0 < #U := by
      have h1 : #Ch ≤ #(Ch \ B') + #B' := by
        have := Finset.le_card_sdiff B' Ch; omega
      have h2 : #(Ch \ B') ≤ #U := Finset.card_le_card hCh_sub
      have hlt : (#B' : ℝ) < (#Ch : ℝ) := by rw [← hCh_eq]; linarith
      have hlt_nat : #B' < #Ch := by exact_mod_cast hlt
      omega
    exact Finset.card_pos.mp hcard_pos
  · -- ∀ u ∈ U, u ∉ P'
    intro u hu
    obtain ⟨_, _, _, hunot⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
    exact hunot
  · -- ∀ u ∈ U, reachable in < T steps
    intro u hu
    obtain ⟨Q, hQgood, hQlast, _⟩ := hex_good_prefix u hu
    exact ⟨Q, hQgood.1.isRainbowPath, hQgood.2.1,
      goodExt_length_diff_lt hP'ne havoid hQgood, hQlast⟩
  · -- |U| ≤ (1 / ε) * (3 / ε) ^ T * K₂ * d'
    have hU_sub : U ⊆ denseLayer G c ε₁ d T P' B T := by
      intro u hu
      obtain ⟨Q, hQgood, hQlast, _⟩ := hex_good_prefix u hu
      exact claim_good_contained_in_S hc hpos hP'ne hPP' hcov hnoC havoid hQgood hQlast
    have hlayer_bound : ∀ k : ℕ,
        (#(denseLayer G c ε₁ d T P' B k) : ℝ) ≤ (3 / ε) ^ k * (#B : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hgrow := claim_S_growth hreg hc hε hd hP'.isRainbowPath hd'_ge hsmall B k
        have hsub : denseLayer G c ε₁ d T P' B k ⊆ denseLayer G c ε₁ d T P' B (k + 1) :=
          denseLayer_mono G c ε₁ d T P' B (Nat.le_succ k)
        have hcard_eq : #(denseLayer G c ε₁ d T P' B (k + 1)) =
            #(denseLayer G c ε₁ d T P' B k) +
              #(denseLayer G c ε₁ d T P' B (k + 1) \ denseLayer G c ε₁ d T P' B k) := by
          have := Finset.card_sdiff_add_card_eq_card hsub; omega
        have h1_le : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε_le1
        have h3_ge : 1 + 2 / ε ≤ 3 / ε := by
          have : 1 / ε + 2 / ε = 3 / ε := by ring
          linarith
        have hcardR : (#(denseLayer G c ε₁ d T P' B (k + 1)) : ℝ) ≤
            (3 / ε) * (#(denseLayer G c ε₁ d T P' B k) : ℝ) := by
          have hadd : (#(denseLayer G c ε₁ d T P' B (k + 1)) : ℝ) =
              (#(denseLayer G c ε₁ d T P' B k) : ℝ) +
                (#(denseLayer G c ε₁ d T P' B (k + 1) \ denseLayer G c ε₁ d T P' B k) : ℝ) := by
            exact_mod_cast hcard_eq
          have hnonneg : (0 : ℝ) ≤ (#(denseLayer G c ε₁ d T P' B k) : ℝ) := Nat.cast_nonneg _
          have hmul3 := mul_le_mul_of_nonneg_right h3_ge hnonneg
          linarith
        rw [pow_succ', mul_assoc]
        exact le_trans hcardR (mul_le_mul_of_nonneg_left ih (by positivity))
    have hU_le : (#U : ℝ) ≤ (3 / ε) ^ T * (K₂ * (d : ℝ)) :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card hU_sub))
        (le_trans (hlayer_bound T) (mul_le_mul_of_nonneg_left hB_card (by positivity)))
    have hd_le : (d : ℝ) ≤ (1 / ε) * ((d - pathLength P' : ℕ) : ℝ) := by
      rw [hd'_cast, one_div, inv_mul_eq_div, le_div_iff₀ hε]
      linarith
    have hmul : (3 / ε) ^ T * (K₂ * (d : ℝ)) ≤
        (3 / ε) ^ T * (K₂ * ((1 / ε) * ((d - pathLength P' : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_le (le_of_lt hK₂)) (by positivity)
    have hring : (3 / ε) ^ T * (K₂ * ((1 / ε) * ((d - pathLength P' : ℕ) : ℝ))) =
        (1 / ε) * (3 / ε) ^ T * K₂ * ((d - pathLength P' : ℕ) : ℝ) := by ring
    linarith
  · -- out-degree lower bound for every u : U
    rintro ⟨u, hu⟩
    rw [outDegree_restrictVC]
    obtain ⟨Q, hQgood, hQlast, hQB⟩ := hex_good_prefix u hu
    have hslack : (({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) + 1 <
        ε₄ * (T : ℝ) / 2 := by
      have : (({x : V | x ∈ Q ∧ x ∉ P'} ∩ (B : Set V)).ncard : ℝ) + 1 ≤ (i₀ : ℝ) := by
        exact_mod_cast hQB
      linarith
    have hchild := claim_good_children hreg hc hpos hP'ne hPP' hcov hnoC havoid hQgood hslack
    set Ch : Finset V := Finset.univ.filter fun v ↦ IsGoodExt G c v₀ ε₁ ε₄ d T P' B (Q ++ [v])
    have hCh_eq : ({v : V | IsGoodExt G c v₀ ε₁ ε₄ d T P' B (Q ++ [v])}).ncard = #Ch := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [Ch]
    have hsub : ((Ch \ B' : Finset V) : Set V) ⊆
        {v : V | G.Adj u v ∧ v ∈ (U : Set V) ∧ c u v ∈ ({a : α | a ∈ pathColors c P'})ᶜ} := by
      intro v hv
      have ⟨hvCh, hvnotB'⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)
      have hvgood : IsGoodExt G c v₀ ε₁ ε₄ d T P' B (Q ++ [v]) := (Finset.mem_filter.mp hvCh).2
      have hadj : G.Adj u v := by
        have hchain := hvgood.1.isRainbowPath.isDirectedPath.isChain
        rw [List.isChain_append] at hchain
        exact hchain.2.2 u (by simp [hQlast]) v (by simp)
      have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨hchild_in_VH Q hQgood hQB v hvgood, hvnotB'⟩
      have hcol : c u v ∉ pathColors c P' := by
        have hnd := hvgood.1.isRainbowPath.colors_nodup
        rw [pathColors_append_singleton c hQlast v, List.nodup_append] at hnd
        have hnotQ : c u v ∉ pathColors c Q := fun hmem ↦ hnd.2.2 (c u v) hmem (c u v) (by simp) rfl
        have htake : Q.take P'.length = P' := by rcases hQgood.2.1 with ⟨t, rfl⟩; simp
        intro hmemP'
        rw [← htake] at hmemP'
        exact hnotQ ((pathColors_take_sublist c Q P'.length).subset hmemP')
      exact ⟨hadj, hvU, hcol⟩
    have hcard_le :
        #(Ch \ B') ≤ outDegreeVC G c u (U : Set V) ({a : α | a ∈ pathColors c P'})ᶜ := by
      rw [outDegreeVC_eq_ncard, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have h1 : #Ch ≤ #(Ch \ B') + #B' := by
      have := Finset.le_card_sdiff B' Ch; omega
    have h1R : (#Ch : ℝ) ≤ (#(Ch \ B') : ℝ) + (#B' : ℝ) := by exact_mod_cast h1
    have h2R : (#(Ch \ B') : ℝ) ≤
        (outDegreeVC G c u (U : Set V) ({a : α | a ∈ pathColors c P'})ᶜ : ℝ) :=
      Nat.cast_le.mpr hcard_le
    rw [hCh_eq] at hchild
    rw [hd'_cast]
    dsimp only
    linarith

end DenseExtraction

section MainTheorem

/-- Parameter `ε₁` chosen uniformly from `ε` and `γ` in `theorem_sec_1_main`. -/
noncomputable def sec1Eps1 (ε γ : ℝ) : ℝ :=
  min (ε * min γ (1 / 2) / 6) (ε / 8)

/-- Definitional unfolding of `sec1Eps1`. -/
lemma sec1Eps1_def (ε γ : ℝ) :
    sec1Eps1 ε γ = min (ε * min γ (1 / 2) / 6) (ε / 8) := by rfl

/-- Step length `T` chosen uniformly from `ε` and `γ` in `theorem_sec_1_main`. -/
noncomputable def sec1T (ε γ : ℝ) : ℕ :=
  let ε₁ := sec1Eps1 ε γ
  let K₁ := shortEndsK ε₁
  let ε₂ := shortEndsEps2 ε₁
  let ε₃ := shortEndsEps3 ε₁
  let K₂ := heavyK2 K₁ ε₂ ε₃
  let ε₄ := heavyEps4 ε₂ ε₃
  max (Nat.ceil (12 / ε₄) + 1) (Nat.ceil (8 * K₂ / (ε₄ * min γ (1 / 2) * ε)) + 1)

/-- Uniform constant `K` in Theorem `sec_1_main`, depending only on `ε` and `γ`. -/
noncomputable def sec1MainK (ε γ : ℝ) : ℝ :=
  let ε₁ := sec1Eps1 ε γ
  let K₁ := shortEndsK ε₁
  let ε₂ := shortEndsEps2 ε₁
  let ε₃ := shortEndsEps3 ε₁
  let K₂ := heavyK2 K₁ ε₂ ε₃
  let T := sec1T ε γ
  max (T : ℝ) ((1 / ε) * (3 / ε) ^ T * K₂)

/-- `sec1MainK ε γ` is strictly positive for all `ε, γ`. -/
theorem sec1MainK_pos (ε γ : ℝ) : 0 < sec1MainK ε γ := by
  have hT_pos : 1 ≤ sec1T ε γ := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
  have hT_real : (0 : ℝ) < (sec1T ε γ : ℝ) := by exact_mod_cast hT_pos
  exact lt_of_lt_of_le hT_real (le_max_left _ _)

/-- Uniform degree threshold `d₀` in Theorem `sec_1_main`, depending only on `ε` and `γ`. -/
noncomputable def sec1MainD0 (ε γ : ℝ) : ℕ :=
  let ε₁ := sec1Eps1 ε γ
  let ε₂ := shortEndsEps2 ε₁
  let ε₃ := shortEndsEps3 ε₁
  let ε₄ := heavyEps4 ε₂ ε₃
  let T := sec1T ε γ
  max (max (shortEndsD0 ε₁) (Nat.ceil (1 / ε) + 1))
    (max (Nat.ceil (2 * ((T : ℝ) + 1) / ε₄) + 1) (Nat.ceil ((T : ℝ) / ε₁) + 1))

/-- Parameterized assembly of Steps 1–4 for `theorem_sec_1_main`, keeping `ε₁, K₁, ε₂, ε₃, K₂,
ε₄, T, K` as opaque variables so `linarith` never unfolds compound constants. -/
private lemma theorem_sec_1_main_of_params {V α : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {c : V → V → α} {ε γ γe ε₁ K₁ ε₂ ε₃ K₂ ε₄ K : ℝ} {d T : ℕ}
    (hloop : G.IsLoopless) (hreg : G.IsRegularOfDegree d) (hc : IsProperArcColoring G c)
    (hε : 0 < ε) (hγe_pos : 0 < γe) (hγe_le_half : γe ≤ 1 / 2) (hγe_le_γ : γe ≤ γ)
    (hε₁_pos : 0 < ε₁) (hε₁_le_γ : ε₁ ≤ ε * γe / 6) (hε₁_le_8 : ε₁ ≤ ε / 8)
    (hK₁_eq : K₁ = shortEndsK ε₁) (hε₂_eq : ε₂ = shortEndsEps2 ε₁)
    (hε₃_eq : ε₃ = shortEndsEps3 ε₁) (hK₂_eq : K₂ = heavyK2 K₁ ε₂ ε₃)
    (hε₄_eq : ε₄ = heavyEps4 ε₂ ε₃)
    (hd_short : shortEndsD0 ε₁ ≤ d) (hd_eps : Nat.ceil (1 / ε) + 1 ≤ d)
    (hd_avoid : Nat.ceil (2 * ((T : ℝ) + 1) / ε₄) + 1 ≤ d)
    (hd_T : Nat.ceil ((T : ℝ) / ε₁) + 1 ≤ d)
    (hT_ge1 : 1 ≤ T) (hT_ge12 : 12 / ε₄ ≤ (T : ℝ))
    (hT_ge_K2 : 8 * K₂ / (ε₄ * γe * ε) ≤ (T : ℝ))
    (hK_ge_T : (T : ℝ) ≤ K) (hK_ge_card : (1 / ε) * (3 / ε) ^ T * K₂ ≤ K)
    (hno : ∀ P : List V, IsRainbowPath G c P → (pathLength P : ℝ) < (1 - ε) * (d : ℝ)) :
    ∃ (P : List V) (U : Finset V),
      IsRainbowPath G c P ∧
      U.Nonempty ∧
      (∀ u ∈ U, u ∉ P) ∧
      (∀ u ∈ U, ∃ Q : List V, IsRainbowPath G c Q ∧ P <+: Q ∧
        (pathLength Q - pathLength P : ℝ) ≤ K ∧ Q.getLast? = some u) ∧
      (#U : ℝ) ≤ K * ((d - pathLength P : ℕ) : ℝ) ∧
      (1 - γ) * ((d - pathLength P : ℕ) : ℝ) ≤
        ((restrictVC G c (U : Set V) ({a : α | a ∈ pathColors c P})ᶜ).minOutDegree : ℝ) ∧
      ∀ u : (U : Set V),
        (1 - γ) * ((d - pathLength P : ℕ) : ℝ) ≤
          ((restrictVC G c (U : Set V) ({a : α | a ∈ pathColors c P})ᶜ).outDegree u : ℝ) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hε_lt1 : ε < 1 := by
    by_contra hge; push Not at hge
    have h0 := hno [v₀] (isRainbowPath_singleton G c v₀)
    simp only [pathLength_singleton, Nat.cast_zero] at h0
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith
  have hε_le1 : ε ≤ 1 := le_of_lt hε_lt1
  have hε₁_le_min : ε₁ ≤ min (ε / 2) 1 := le_min (by linarith) (by linarith)
  have hK₁_pos : 0 < K₁ := hK₁_eq ▸ shortEndsK_pos hε₁_pos
  have hε₂_pos : 0 < ε₂ := hε₂_eq ▸ shortEndsEps2_pos hε₁_pos
  have hε₃_pos : 0 < ε₃ := hε₃_eq ▸ shortEndsEps3_pos hε₁_pos
  have hK₂_pos : 0 < K₂ := hK₂_eq ▸ heavyK2_pos hK₁_pos hε₂_pos hε₃_pos
  have hε₄_pos : 0 < ε₄ := hε₄_eq ▸ heavyEps4_pos hε₂_pos hε₃_pos
  have hd_pos_nat : 0 < d := lt_of_lt_of_le (Nat.succ_pos _) hd_eps
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
  have h1_le_epsd : (1 : ℝ) ≤ ε * (d : ℝ) := by
    have h1 : 1 / ε ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hd_eps)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
    rwa [mul_one_div_cancel (ne_of_gt hε)] at h2
  have hT6 : 6 ≤ ε₄ * (T : ℝ) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hT_ge12 (le_of_lt hε₄_pos)
    rw [mul_div_cancel₀ _ (ne_of_gt hε₄_pos)] at h1
    linarith
  have hγ'_le : 4 * K₂ / (ε₄ * (T : ℝ)) ≤ (γe / 2) * ε := by
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_ge1
    have h1 : 8 * K₂ ≤ (T : ℝ) * (ε₄ * γe * ε) := (div_le_iff₀ (by positivity)).mp hT_ge_K2
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hTd : (T : ℝ) + 1 < ε₄ * (d : ℝ) / 2 := by
    have h1 : 2 * ((T : ℝ) + 1) / ε₄ < (d : ℝ) := by
      have hceil : 2 * ((T : ℝ) + 1) / ε₄ ≤ (Nat.ceil (2 * ((T : ℝ) + 1) / ε₄) : ℝ) :=
        Nat.le_ceil _
      have hcast : (Nat.ceil (2 * ((T : ℝ) + 1) / ε₄) : ℝ) + 1 ≤ (d : ℝ) := by
        exact_mod_cast hd_avoid
      linarith
    have h2 := mul_lt_mul_of_pos_left h1 hε₄_pos
    rw [mul_div_cancel₀ _ (ne_of_gt hε₄_pos)] at h2
    linarith
  have hT_le_eps1d : (T : ℝ) ≤ ε₁ * (d : ℝ) := by
    have h1 : (T : ℝ) / ε₁ ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hd_T)
    have h2 := (div_le_iff₀ hε₁_pos).mp h1
    linarith
  have hsmall : 2 * ε₁ * (d : ℝ) + (T : ℝ) ≤ ε * (d : ℝ) / 2 := by
    have h1 : 3 * ε₁ ≤ 3 * (ε / 8) := by linarith
    have h2 : 3 * ε₁ * (d : ℝ) ≤ 3 * (ε / 8) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hd_pos)
    linarith
  -- Step 1: Short-ends cover lemma
  obtain ⟨P, C, Uf, htrip⟩ :=
    lemma_short_ends v₀ hloop hreg hc hε hε₁_pos hε₁_le_min hd_short hno
  have htrip' : IsShortEndsTriple G c v₀ ε₁ K₁ ε₂ ε₃ d P C Uf := by
    rwa [hK₁_eq, hε₂_eq, hε₃_eq]
  -- Step 2: Heavy intersector lemma
  obtain ⟨B, hB_card, hB_hit⟩ :=
    lemma_heavy_intersecter hreg hε hK₁_pos hε₂_pos hε₃_pos h1_le_epsd hno htrip'
  rw [← hK₂_eq] at hB_card
  have hB_hit' : ∀ Q ∈ C, ε₄ * (d : ℝ) ≤
      (({x : V | x ∈ pathSuffix P Q} ∩ (B : Set V)).ncard : ℝ) := by
    intro Q hQ; rw [hε₄_eq]; exact hB_hit Q hQ
  -- Step 3: Avoiding extension lemma
  obtain ⟨P', hP'_valid, hPP', _, hnoC, havoid⟩ :=
    lemma_avoiding_extension hε hε₄_pos hT_ge1 hTd hno htrip'.isValidPath htrip'.isPathCover hB_hit'
  -- Check out-degree slack for Step 4
  have hP'lt : (pathLength P' : ℝ) < (1 - ε) * (d : ℝ) := hno P' hP'_valid.isRainbowPath
  have hd'_ge : ε * (d : ℝ) ≤ (d : ℝ) - (pathLength P' : ℝ) := by linarith
  have hP'le_d : pathLength P' ≤ d := by
    have : (pathLength P' : ℝ) ≤ (d : ℝ) := by nlinarith
    exact_mod_cast this
  have hd'_cast : ((d - pathLength P' : ℕ) : ℝ) = (d : ℝ) - (pathLength P' : ℝ) :=
    Nat.cast_sub hP'le_d
  have hloss1 : 2 * ε₁ * (d : ℝ) + (T : ℝ) ≤ (γe / 2) * ((d : ℝ) - (pathLength P' : ℝ)) := by
    have h1 : 3 * ε₁ ≤ (γe / 2) * ε := by linarith
    have h2 : 3 * ε₁ * (d : ℝ) ≤ ((γe / 2) * ε) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hd_pos)
    have h2' : ((γe / 2) * ε) * (d : ℝ) = (γe / 2) * (ε * (d : ℝ)) := by ring
    have h3 : (γe / 2) * (ε * (d : ℝ)) ≤ (γe / 2) * ((d : ℝ) - (pathLength P' : ℝ)) :=
      mul_le_mul_of_nonneg_left hd'_ge (by positivity)
    linarith
  have hloss2 : (4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ) ≤
      (γe / 2) * ((d : ℝ) - (pathLength P' : ℝ)) := by
    have h1 : (4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ) ≤ ((γe / 2) * ε) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right hγ'_le (le_of_lt hd_pos)
    have h1' : ((γe / 2) * ε) * (d : ℝ) = (γe / 2) * (ε * (d : ℝ)) := by ring
    have h2 : (γe / 2) * (ε * (d : ℝ)) ≤ (γe / 2) * ((d : ℝ) - (pathLength P' : ℝ)) :=
      mul_le_mul_of_nonneg_left hd'_ge (by positivity)
    linarith
  have hd'_pos : 0 < (d : ℝ) - (pathLength P' : ℝ) := lt_of_lt_of_le (by positivity) hd'_ge
  have hdeg_pos : 0 < ((d : ℝ) - (pathLength P' : ℝ)) - 2 * ε₁ * (d : ℝ) - (T : ℝ) -
      (4 * K₂ / (ε₄ * (T : ℝ))) * (d : ℝ) := by
    have h1 : 1 / 2 ≤ 1 - γe := by linarith
    have h2 : (1 / 2) * ((d : ℝ) - (pathLength P' : ℝ)) ≤
        (1 - γe) * ((d : ℝ) - (pathLength P' : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hd'_pos)
    have h3 : (1 - γe) * ((d : ℝ) - (pathLength P' : ℝ)) =
        ((d : ℝ) - (pathLength P' : ℝ)) - (γe / 2) * ((d : ℝ) - (pathLength P' : ℝ)) -
          (γe / 2) * ((d : ℝ) - (pathLength P' : ℝ)) := by ring
    linarith
  -- Step 4: Dense extraction lemma
  obtain ⟨U, hU_ne, hU_disj, hU_reach, hU_card, hU_deg⟩ :=
    lemma_dense_extraction hreg hc hε hε_le1 hε₁_pos hK₂_pos hε₄_pos hd_pos_nat
      hT6 hsmall hno hP'_valid hPP' htrip'.isPathCover hB_card hnoC havoid hdeg_pos
  have hdeg_each : ∀ u : (U : Set V),
      (1 - γ) * ((d - pathLength P' : ℕ) : ℝ) ≤
        ((restrictVC G c (U : Set V) ({a : α | a ∈ pathColors c P'})ᶜ).outDegree u : ℝ) := by
    intro u
    have h1 := hU_deg u
    have h2 : (1 - γ) * ((d : ℝ) - (pathLength P' : ℝ)) ≤
        (1 - γe) * ((d : ℝ) - (pathLength P' : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hd'_pos)
    have h3 : (1 - γe) * ((d : ℝ) - (pathLength P' : ℝ)) =
        ((d : ℝ) - (pathLength P' : ℝ)) - (γe / 2) * ((d : ℝ) - (pathLength P' : ℝ)) -
          (γe / 2) * ((d : ℝ) - (pathLength P' : ℝ)) := by ring
    rw [hd'_cast] at h1 ⊢
    linarith
  have : Nonempty (U : Set V) := hU_ne.to_subtype
  refine ⟨P', U, hP'_valid.isRainbowPath, hU_ne, hU_disj, ?_, ?_, ?_, hdeg_each⟩
  · intro u hu
    obtain ⟨Q, hQ, hP'Q, hlen, hlast⟩ := hU_reach u hu
    have hle_len : pathLength P' ≤ pathLength Q := by
      have := hP'Q.length_le; simp only [pathLength_def]; omega
    have hdiff_le : (pathLength Q : ℝ) - (pathLength P' : ℝ) ≤ (T : ℝ) := by
      rw [← Nat.cast_sub hle_len]
      exact Nat.cast_le.mpr (le_of_lt hlen)
    exact ⟨Q, hQ, hP'Q, le_trans hdiff_le hK_ge_T, hlast⟩
  · exact le_trans hU_card (mul_le_mul_of_nonneg_right hK_ge_card (Nat.cast_nonneg _))
  · exact Digraph.real_le_minOutDegree_iff.mpr hdeg_each

/-- Main dense-subgraph theorem (Theorem `sec_1_main`): for every `ε > 0` and `γ > 0`, with
uniform constants `K = sec1MainK ε γ` and `d₀ = sec1MainD0 ε γ`, every finite nonempty loopless
properly arc-colored `d`-regular digraph (`d ≥ d₀`) with no rainbow path of length `≥ (1 - ε) d`
admits a rainbow path `P` and a nonempty vertex subset `U ⊆ V \ V(P)` such that, letting
`G' = restrictVC G c U (pathColors c P)ᶜ` and `d' = d - pathLength P`:
1. every `u ∈ U` is reached by a rainbow path extending `P` by at most `K` edges;
2. `#U ≤ K * d'`;
3. `G'.minOutDegree ≥ (1 - γ) * d'` (and `G'.outDegree u ≥ (1 - γ) * d'` for every `u : U`). -/
theorem theorem_sec_1_main {V α : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {c : V → V → α} {ε γ : ℝ} {d : ℕ}
    (hloop : G.IsLoopless) (hreg : G.IsRegularOfDegree d) (hc : IsProperArcColoring G c)
    (hε : 0 < ε) (hγ : 0 < γ) (hd : sec1MainD0 ε γ ≤ d)
    (hno : ∀ P : List V, IsRainbowPath G c P → (pathLength P : ℝ) < (1 - ε) * (d : ℝ)) :
    ∃ (P : List V) (U : Finset V),
      IsRainbowPath G c P ∧
      U.Nonempty ∧
      (∀ u ∈ U, u ∉ P) ∧
      (∀ u ∈ U, ∃ Q : List V, IsRainbowPath G c Q ∧ P <+: Q ∧
        (pathLength Q - pathLength P : ℝ) ≤ sec1MainK ε γ ∧ Q.getLast? = some u) ∧
      (#U : ℝ) ≤ sec1MainK ε γ * ((d - pathLength P : ℕ) : ℝ) ∧
      (1 - γ) * ((d - pathLength P : ℕ) : ℝ) ≤
        ((restrictVC G c (U : Set V) ({a : α | a ∈ pathColors c P})ᶜ).minOutDegree : ℝ) ∧
      ∀ u : (U : Set V),
        (1 - γ) * ((d - pathLength P : ℕ) : ℝ) ≤
          ((restrictVC G c (U : Set V) ({a : α | a ∈ pathColors c P})ᶜ).outDegree u : ℝ) := by
  have hγe_pos : 0 < min γ (1 / 2) := lt_min hγ (by norm_num)
  have hε₁_pos : 0 < sec1Eps1 ε γ := by
    rw [sec1Eps1_def]
    exact lt_min (by positivity) (by positivity)
  exact theorem_sec_1_main_of_params hloop hreg hc hε hγe_pos
    (min_le_right _ _) (min_le_left _ _) hε₁_pos
    (min_le_left _ _) (min_le_right _ _)
    rfl rfl rfl rfl rfl
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd)
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd)
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd)
    (le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _))
    (le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_left _ _)))
    (le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)))
    (le_max_left _ _) (le_max_right _ _) hno

end MainTheorem

end

end Papers.arxiv_2609_06706
