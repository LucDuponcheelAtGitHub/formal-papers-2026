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

public import Papers.arxiv_2610_25391.TreeSSM

import Mathlib.Tactic.Linarith

/-!
# Strong Spatial Mixing and Total Influence Decay on Forests and Trees

Extension of the unpinned tree strong spatial mixing (`unpinned_tree_ssm`) and total influence
decay (`unpinned_tree_tid`) bounds to arbitrary feasible boundary pinnings on forests
(`forest_list_coloring_ssm_and_tid`), unpinned and pinned list-coloring instances on trees
(`tree_list_coloring_ssm_and_tid`, `tree_list_coloring_pinned_ssm_and_tid`), and proper
`q`-colorings on trees (`tree_coloring_ssm_and_tid`) from `[CLMM26, Proposition 8.8]`
(`arXiv:2610.25391v2`). All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.isFeasibleColor_mem_effectiveList`,
  `Papers.arxiv_2610_25391.listColoringMarginal_mergePin_eq_induce`,
  `Papers.arxiv_2610_25391.listColoringMarginal_insertPin_eq_induce`.
* `Papers.arxiv_2610_25391.forest_list_coloring_ssm_and_tid`,
  `Papers.arxiv_2610_25391.tree_list_coloring_ssm_and_tid`,
  `Papers.arxiv_2610_25391.tree_list_coloring_pinned_ssm_and_tid`,
  `Papers.arxiv_2610_25391.tree_coloring_ssm_and_tid`.

## Source correspondence

`section/coupling-independence.tex`
(`\label{prop:SSM-TID-on-tree}`, L29–46) and
`appendix/CLMM-clarification.tex`
(`\label{lem:CLMM-list-coloring-extension}`, `arXiv:2610.25391v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### Acyclic Graph Components, Degrees, and Induced Distances -/

section AcyclicComponentBridges

private lemma isAcyclic_edist_eq_length_of_isPath {W : Type*} {G : SimpleGraph W}
    (hG : G.IsAcyclic) {u v : W} {p : G.Walk u v} (hp : p.IsPath) :
    G.edist u v = (p.length : ℕ∞) := by
  classical
  refine le_antisymm (edist_le p) (le_iInf fun q ↦ ?_)
  have hpath : q.toPath = ⟨p, hp⟩ := hG.subsingleton_path u v |>.elim q.toPath ⟨p, hp⟩
  have hle : (q.toPath : G.Walk u v).length ≤ q.length := by
    rw [← Walk.length_darts, ← Walk.length_darts q]
    exact (Walk.darts_bypass_sublist_darts q).length_le
  rw [hpath] at hle
  exact Nat.cast_le.mpr hle

private lemma reachable_induce_of_walk {W : Type*} {H : SimpleGraph W} (v₀ : W) :
    ∀ {u c : W} (w : H.Walk u c) (hu : H.Reachable v₀ u),
      (H.induce {y : W | H.Reachable v₀ y}).Reachable ⟨u, hu⟩ ⟨c, hu.trans w.reachable⟩
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, _, .cons hadj w, hu =>
      (show (H.induce {y : W | H.Reachable v₀ y}).Adj
          ⟨_, hu⟩ ⟨_, hu.trans hadj.reachable⟩ from hadj).reachable.trans
        (reachable_induce_of_walk v₀ w (hu.trans hadj.reachable))

private lemma isTree_induce_reachable {W : Type*} {H : SimpleGraph W}
    (hH : H.IsAcyclic) (v₀ : W) :
    (H.induce {y : W | H.Reachable v₀ y}).IsTree := by
  have : Nonempty {y : W | H.Reachable v₀ y} := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, hH.induce _⟩
  have hreach : ∀ c : {y : W | H.Reachable v₀ y},
      (H.induce {y : W | H.Reachable v₀ y}).Reachable
        ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ c := fun ⟨c, ⟨w⟩⟩ ↦
    reachable_induce_of_walk v₀ w (SimpleGraph.Reachable.refl v₀)
  exact (hreach a).symm.trans (hreach b)

private lemma degree_induce_eq_of_adj_closed {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {S : Set W} [DecidablePred (· ∈ S)]
    (hS : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) (x : S) :
    (H.induce S).degree x = H.degree x.1 := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij (fun (y : S) _ ↦ y.1)
    (fun y hy ↦ (H.mem_neighborFinset x.1 y.1).mpr
      (((H.induce S).mem_neighborFinset x y).mp hy))
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
  have hadj : H.Adj x.1 y := (H.mem_neighborFinset x.1 y).mp hy
  have hyS : y ∈ S := hS x.1 x.2 y hadj
  exact ⟨⟨y, hyS⟩, ((H.induce S).mem_neighborFinset x ⟨y, hyS⟩).mpr hadj, rfl⟩

private lemma degree_induce_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    (x : S) : (G.induce S).degree x ≤ G.degree x.1 := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun y hy ↦ (G.mem_neighborFinset x.1 y.1).mpr
      (((G.induce S).mem_neighborFinset x y).mp hy))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma edist_eq_induce_reachable_edist {V : Type*} {F : SimpleGraph V}
    (hF : F.IsAcyclic) {S : Set V} {v₀ : S}
    (u : {y : S | (F.induce S).Reachable v₀ y}) :
    F.edist v₀.1 u.1.1 =
      ((F.induce S).induce {y : S | (F.induce S).Reachable v₀ y}).edist
        ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ u := by
  let H := F.induce S
  let C : Set S := {y | H.Reachable v₀ y}
  let T_v := H.induce C
  have hTv : T_v.IsTree := isTree_induce_reachable (hF.induce S) v₀
  let v_T : C := ⟨v₀, SimpleGraph.Reachable.refl v₀⟩
  let p := treePath hTv v_T u
  have hp : p.IsPath := treePath_isPath hTv v_T u
  let hom : T_v →g F := (Embedding.induce S).toHom.comp (Embedding.induce C).toHom
  have hpF : (p.map hom).IsPath := hp.map (Subtype.val_injective.comp Subtype.val_injective)
  calc F.edist v₀.1 u.1.1
      = F.edist (hom v_T) (hom u) := rfl
    _ = ((p.map hom).length : ℕ∞) := isAcyclic_edist_eq_length_of_isPath hF hpF
    _ = (p.length : ℕ∞) := by rw [Walk.length_map]
    _ = T_v.edist v_T u := (isAcyclic_edist_eq_length_of_isPath hTv.isAcyclic hp).symm

end AcyclicComponentBridges

/-! ### Pinning Reductions to Effective Lists and Connected Components -/

section PinningAndComponentReductions

private lemma isFeasiblePinning_iff {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (L : V → Finset (Fin q)) (Λ : Finset V) (π : Λ → Fin q) :
    IsFeasiblePinning G L Λ π ↔
      ∃ f : V → Fin q, IsProperListColoring G L f ∧ ∀ x : Λ, f x.1 = π x := Iff.rfl

private lemma isFeasibleColor_iff {V : Type*} (G : SimpleGraph V) {q : ℕ}
    (L : V → Finset (Fin q)) (Λ : Finset V) (π : Λ → Fin q) (v : V) (c : Fin q) :
    IsFeasibleColor G L Λ π v c ↔
      ∃ f : V → Fin q, IsProperListColoring G L f ∧ (∀ x : Λ, f x.1 = π x) ∧ f v = c := Iff.rfl

private lemma hasStrongSpatialMixing_iff {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset (Fin q)) (rate C_SSM : ℝ) :
    HasStrongSpatialMixing G L rate C_SSM ↔
      0 < C_SSM ∧
      ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ (Λ : Finset V) (π : Λ → Fin q), IsFeasiblePinning G L Λ π →
        ∀ v : V, v ∉ Λ → ∀ c : Fin q, IsFeasibleColor G L Λ π v c →
          ∀ σ τ : ↥(sphereFinset G v ℓ \ Λ) → Fin q,
            IsFeasiblePinning G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
              (mergePin Λ (sphereFinset G v ℓ \ Λ) π σ) →
            IsFeasiblePinning G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
              (mergePin Λ (sphereFinset G v ℓ \ Λ) π τ) →
            0 < listColoringMarginal G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
              (mergePin Λ (sphereFinset G v ℓ \ Λ) π σ) v c ∧
            0 < listColoringMarginal G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
              (mergePin Λ (sphereFinset G v ℓ \ Λ) π τ) v c ∧
            |listColoringMarginal G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
                (mergePin Λ (sphereFinset G v ℓ \ Λ) π σ) v c /
              listColoringMarginal G L (Λ ∪ (sphereFinset G v ℓ \ Λ))
                (mergePin Λ (sphereFinset G v ℓ \ Λ) π τ) v c - 1| ≤
              C_SSM * rate ^ ℓ := Iff.rfl

private lemma hasTotalInfluenceDecay_iff {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset (Fin q)) (rate C_TID : ℝ) :
    HasTotalInfluenceDecay G L rate C_TID ↔
      0 < C_TID ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (Λ : Finset V) (π : Λ → Fin q), IsFeasiblePinning G L Λ π →
        ∀ v : V, v ∉ Λ → ∀ a b : Fin q,
          IsFeasibleColor G L Λ π v a → IsFeasibleColor G L Λ π v b →
          ∑ u ∈ sphereFinset G v ℓ \ Λ,
            tvDistVec (listColoringMarginal G L (insert v Λ) (insertPin Λ π v a) u)
              (listColoringMarginal G L (insert v Λ) (insertPin Λ π v b) u) ≤
            C_TID * rate ^ ℓ := Iff.rfl

private lemma restrict_mem_properListColorings_effectiveList {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    {Λ : Finset V} {π : Λ → Fin q} {f : V → Fin q}
    (hf : IsProperListColoring G L f) (hfπ : ∀ x : Λ, f x.1 = π x) :
    (fun x : {y : V | y ∉ Λ} ↦ f x.1) ∈
      properListColorings (G.induce {y : V | y ∉ Λ}) (fun x ↦ effectiveList G L Λ π x.1) := by
  rw [mem_properListColorings, isProperListColoring_iff]
  refine ⟨fun x ↦ mem_effectiveList_iff.mpr ⟨hf.1 x.1, fun z hadj ↦ ?_⟩,
    fun x y hxy ↦ hf.2 x.1 y.1 hxy⟩
  rw [← hfπ z]
  exact (hf.2 x.1 z.1 hadj).symm

private lemma degree_congr_inst {W : Type*} (G : SimpleGraph W) (x : W)
    (inst₁ inst₂ : Fintype (G.neighborSet x)) :
    @SimpleGraph.degree W G x inst₁ = @SimpleGraph.degree W G x inst₂ := by
  cases Subsingleton.elim inst₁ inst₂
  rfl

private lemma effectiveList_induce_degree_slack {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {q Δ : ℕ} (L : V → Finset (Fin q))
    (hL : ∀ x : V, F.degree x + (q - Δ) ≤ (L x).card) (Λ : Finset V) (π : Λ → Fin q)
    (x : {x : V | x ∉ Λ}) {inst : Fintype ((F.induce {x : V | x ∉ Λ}).neighborSet x)} :
    @SimpleGraph.degree _ (F.induce {x : V | x ∉ Λ}) x inst + (q - Δ) ≤
      (effectiveList F L Λ π x.1).card := by
  rcases x with ⟨x, hx⟩
  have hLx := hL x
  dsimp only
  let dF₀ := F.degree x
  let dI₀ := @SimpleGraph.degree _ (F.induce {x : V | x ∉ Λ}) ⟨x, hx⟩ inst
  have hdegF : ∀ instA, @SimpleGraph.degree V F x instA = dF₀ :=
    fun instA ↦ degree_congr_inst F x instA _
  have hdegI : ∀ instB,
      @SimpleGraph.degree _ (F.induce {x : V | x ∉ Λ}) ⟨x, hx⟩ instB = dI₀ :=
    fun instB ↦ degree_congr_inst (F.induce {x : V | x ∉ Λ}) ⟨x, hx⟩ instB inst
  classical
  have hslack := effectiveList_degree_slack F L Λ π hx
  rw [hdegI _, hdegF _] at hslack
  change dI₀ + (q - Δ) ≤ (effectiveList F L Λ π x).card
  change dF₀ + (q - Δ) ≤ (L x).card at hLx
  omega

/-- Any feasible color `c` at `v` under `(Λ, π)` belongs to `effectiveList G L Λ π v`. -/
theorem isFeasibleColor_mem_effectiveList {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} {L : V → Finset (Fin q)} {Λ : Finset V} {π : Λ → Fin q} {v : V} {c : Fin q}
    (hc : IsFeasibleColor G L Λ π v c) : c ∈ effectiveList G L Λ π v := by
  obtain ⟨f, hf, hfπ, hfv⟩ := (isFeasibleColor_iff G L Λ π v c).mp hc
  refine mem_effectiveList_iff.mpr ⟨hfv ▸ hf.1 v, fun z hadj ↦ ?_⟩
  rw [← hfπ z, ← hfv]
  exact (hf.2 v z.1 hadj).symm

/-- Conditional marginal under `mergePin Λ S π σ` equals the conditional marginal on the induced
subgraph `G[V \ Λ]` with effective lists `effectiveList G L Λ π`. -/
theorem listColoringMarginal_mergePin_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    {Λ S : Finset V} {π : Λ → Fin q} (hπ : IsFeasiblePinning G L Λ π)
    (σ : S → Fin q) {v : V} (hv : v ∉ Λ) (c : Fin q) :
    listColoringMarginal G L (Λ ∪ S) (mergePin Λ S π σ) v c =
      listColoringMarginal (G.induce {x : V | x ∉ Λ})
        (fun x ↦ effectiveList G L Λ π x.1)
        (Finset.univ.filter fun x : {x : V | x ∉ Λ} ↦ x.1 ∈ S)
        (fun x ↦ σ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩) ⟨v, hv⟩ c := by
  let H := G.induce {x : V | x ∉ Λ}
  let L' : {x : V | x ∉ Λ} → Finset (Fin q) := fun x ↦ effectiveList G L Λ π x.1
  let S_H : Finset {x : V | x ∉ Λ} := Finset.univ.filter fun x ↦ x.1 ∈ S
  let σ_H : S_H → Fin q := fun x ↦ σ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
  have hpin : pinExtensions G L (Λ ∪ S) (mergePin Λ S π σ) =
      (pinExtensions G L Λ π).filter fun f ↦ ∀ x : S_H, f x.1.1 = σ_H x := by
    ext f
    simp only [pinExtensions_eq_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hf, hf_m⟩
      refine ⟨⟨hf, fun x ↦ ?_⟩, fun x ↦ ?_⟩
      · simpa [mergePin_apply_mem Λ S π σ (Finset.mem_union_left S x.2) x.2] using
          hf_m ⟨x.1, Finset.mem_union_left S x.2⟩
      · have hxS := (Finset.mem_filter.mp x.2).2
        have hx_u : x.1.1 ∈ Λ ∪ S := Finset.mem_union_right Λ hxS
        simpa [mergePin_apply_not_mem Λ S π σ hx_u x.1.2, σ_H] using hf_m ⟨x.1.1, hx_u⟩
    · rintro ⟨⟨hf, hfπ⟩, hfσ⟩
      refine ⟨hf, fun x ↦ ?_⟩
      by_cases hxΛ : x.1 ∈ Λ
      · rw [mergePin_apply_mem Λ S π σ x.2 hxΛ]; exact hfπ ⟨x.1, hxΛ⟩
      · have hxS : x.1 ∈ S := (Finset.mem_union.mp x.2).resolve_left hxΛ
        rw [mergePin_apply_not_mem Λ S π σ x.2 hxΛ]
        exact hfσ ⟨⟨x.1, hxΛ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩⟩
  have hnum := card_pinExtensions_eq_unpinned hπ
    (fun f ↦ (∀ x : S_H, f x.1.1 = σ_H x) ∧ f v = c)
    (fun f g hfg ↦ and_congr
      (forall_congr' fun x ↦ by rw [hfg x.1.1 x.1.2]) (by rw [hfg v hv]))
  have hden := card_pinExtensions_eq_unpinned hπ
    (fun f ↦ ∀ x : S_H, f x.1.1 = σ_H x)
    (fun f g hfg ↦ forall_congr' fun x ↦ by rw [hfg x.1.1 x.1.2])
  have hnum_eq :
      ((pinExtensions G L (Λ ∪ S) (mergePin Λ S π σ)).filter fun f ↦ f v = c).card =
        ((pinExtensions H L' S_H σ_H).filter fun g ↦ g ⟨v, hv⟩ = c).card := by
    rw [hpin, Finset.filter_filter, hnum]
    congr 1; ext g
    dsimp only [H, L']
    simp only [pinExtensions_eq_filter, Finset.mem_filter, hv, ↓reduceDIte, and_assoc]
    refine and_congr Iff.rfl (and_congr (forall_congr' fun x ↦ ?_) Iff.rfl)
    have hxΛ : x.1.1 ∉ Λ := x.1.2
    simp only [hxΛ, ↓reduceDIte]
  have hden_eq : (pinExtensions G L (Λ ∪ S) (mergePin Λ S π σ)).card =
      (pinExtensions H L' S_H σ_H).card := by
    rw [hpin, hden]
    congr 1; ext g
    dsimp only [H, L']
    simp only [pinExtensions_eq_filter, Finset.mem_filter]
    refine and_congr Iff.rfl (forall_congr' fun x ↦ ?_)
    have hxΛ : x.1.1 ∉ Λ := x.1.2
    simp only [hxΛ, ↓reduceDIte]
  rw [listColoringMarginal_eq_div, listColoringMarginal_eq_div, hnum_eq, hden_eq]

/-- Conditional marginal under `insertPin Λ π v a` at `u ∉ Λ` equals the single-vertex
conditional marginal on `G[V \ Λ]` with effective lists `effectiveList G L Λ π`. -/
theorem listColoringMarginal_insertPin_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    {Λ : Finset V} {π : Λ → Fin q} (hπ : IsFeasiblePinning G L Λ π)
    {v u : V} (hv : v ∉ Λ) (hu : u ∉ Λ) (a c : Fin q) :
    listColoringMarginal G L (insert v Λ) (insertPin Λ π v a) u c =
      listColoringMarginal (G.induce {x : V | x ∉ Λ})
        (fun x ↦ effectiveList G L Λ π x.1)
        ({⟨v, hv⟩} : Finset {x : V | x ∉ Λ}) (fun _ ↦ a) ⟨u, hu⟩ c := by
  let H := G.induce {x : V | x ∉ Λ}
  let L' : {x : V | x ∉ Λ} → Finset (Fin q) := fun x ↦ effectiveList G L Λ π x.1
  have hpin : pinExtensions G L (insert v Λ) (insertPin Λ π v a) =
      (pinExtensions G L Λ π).filter fun f ↦ f v = a := by
    ext f
    simp only [pinExtensions_eq_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hf, hf_ins⟩
      refine ⟨⟨hf, fun x ↦ ?_⟩, ?_⟩
      · have hne : x.1 ≠ v := fun h ↦ hv (h ▸ x.2)
        simpa [insertPin_apply_ne Λ π v a (Finset.mem_insert_of_mem x.2) hne] using
          hf_ins ⟨x.1, Finset.mem_insert_of_mem x.2⟩
      · simpa [insertPin_apply_self] using hf_ins ⟨v, Finset.mem_insert_self v Λ⟩
    · rintro ⟨⟨hf, hfπ⟩, hfv⟩
      refine ⟨hf, fun ⟨x, hx⟩ ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv; rw [insertPin_apply_self, hfv]
      · rw [insertPin_apply_ne Λ π v a hx hxv]
        exact hfπ ⟨x, (Finset.mem_insert.mp hx).resolve_left hxv⟩
  have hnum := card_pinExtensions_eq_unpinned hπ (fun f ↦ f v = a ∧ f u = c)
    (fun f g hfg ↦ by simp [hfg v hv, hfg u hu])
  have hden := card_pinExtensions_eq_unpinned hπ (fun f ↦ f v = a)
    (fun f g hfg ↦ by simp [hfg v hv])
  have hnum_eq :
      ((pinExtensions G L (insert v Λ) (insertPin Λ π v a)).filter fun f ↦ f u = c).card =
        ((pinExtensions H L' {⟨v, hv⟩} (fun _ ↦ a)).filter fun g ↦ g ⟨u, hu⟩ = c).card := by
    rw [hpin, Finset.filter_filter, hnum]
    congr 1; ext g
    dsimp only [H, L']
    simp only [pinExtensions_eq_filter, Finset.mem_filter, hv, hu, ↓reduceDIte,
      Subtype.forall, Finset.mem_singleton, forall_eq, and_assoc]
  have hden_eq : (pinExtensions G L (insert v Λ) (insertPin Λ π v a)).card =
      (pinExtensions H L' {⟨v, hv⟩} (fun _ ↦ a)).card := by
    rw [hpin, hden]
    congr 1; ext g
    dsimp only [H, L']
    simp only [pinExtensions_eq_filter, Finset.mem_filter, hv, ↓reduceDIte,
      Subtype.forall, Finset.mem_singleton, forall_eq]
  rw [listColoringMarginal_eq_div, listColoringMarginal_eq_div, hnum_eq, hden_eq]

private lemma listColoringMarginal_component_eq {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {q : ℕ} {L : W → Finset (Fin q)}
    (C : Set W) [DecidablePred (· ∈ C)] (hC : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C)
    {S : Finset W} {σ : S → Fin q} (hσ : IsFeasiblePinning H L S σ)
    {S_C : Finset C} (hSC : ∀ x : C, x.1 ∈ S ↔ x ∈ S_C)
    {σ_C : S_C → Fin q} (hσC : ∀ (x : S_C) (hx : x.1.1 ∈ S), σ_C x = σ ⟨x.1.1, hx⟩)
    {w : W} (hw : w ∈ C) (c : Fin q) :
    listColoringMarginal H L S σ w c =
      listColoringMarginal (H.induce C) (fun x ↦ L x.1) S_C σ_C ⟨w, hw⟩ c := by
  classical
  let P₁ : (C → Fin q) → Prop := fun g₁ ↦ ∀ x : S_C, g₁ x.1 = σ_C x
  let P₂ : ({y : W // y ∉ C} → Fin q) → Prop :=
    fun g₂ ↦ ∀ y : {y : W // y ∉ C}, ∀ hy : y.1 ∈ S, g₂ y = σ ⟨y.1, hy⟩
  have hsplit_cond : ∀ g : W → Fin q,
      (∀ x : S, g x.1 = σ x) ↔ P₁ (fun x ↦ g x.1) ∧ P₂ (fun y ↦ g y.1) := fun g ↦ by
    refine ⟨fun hg ↦ ⟨fun x ↦ ?_, fun y hy ↦ hg ⟨y.1, hy⟩⟩, fun ⟨h₁, h₂⟩ z ↦ ?_⟩
    · have hxS : x.1.1 ∈ S := (hSC x.1).mpr x.2
      exact (hg ⟨x.1.1, hxS⟩).trans (hσC x hxS).symm
    · by_cases hzC : z.1 ∈ C
      · have hzSC : (⟨z.1, hzC⟩ : C) ∈ S_C := (hSC ⟨z.1, hzC⟩).mp z.2
        exact (h₁ ⟨⟨z.1, hzC⟩, hzSC⟩).trans (hσC ⟨⟨z.1, hzC⟩, hzSC⟩ z.2)
      · exact h₂ ⟨z.1, hzC⟩ z.2
  have hnum_split := card_properListColorings_split L C hC
    (fun g₁ ↦ g₁ ⟨w, hw⟩ = c ∧ P₁ g₁) P₂
  have hden_split := card_properListColorings_split L C hC P₁ P₂
  have hlhs_num : (pinExtensions H L S σ).filter (fun g ↦ g w = c) =
      (properListColorings H L).filter fun g ↦
        (g w = c ∧ P₁ (fun x ↦ g x.1)) ∧ P₂ (fun y ↦ g y.1) := by
    ext g; simp only [Finset.mem_filter, pinExtensions_eq_filter, hsplit_cond g]; tauto
  have hrhs_num :
      (pinExtensions (H.induce C) (fun x ↦ L x.1) S_C σ_C).filter (fun g₁ ↦ g₁ ⟨w, hw⟩ = c) =
        (properListColorings (H.induce C) (fun x ↦ L x.1)).filter
          (fun g₁ ↦ g₁ ⟨w, hw⟩ = c ∧ P₁ g₁) := by
    ext g₁; simp only [Finset.mem_filter, pinExtensions_eq_filter, P₁]; tauto
  have hlhs_den : pinExtensions H L S σ =
      (properListColorings H L).filter fun g ↦ P₁ (fun x ↦ g x.1) ∧ P₂ (fun y ↦ g y.1) := by
    ext g; simp only [Finset.mem_filter, pinExtensions_eq_filter, hsplit_cond g]
  have hrhs_den : pinExtensions (H.induce C) (fun x ↦ L x.1) S_C σ_C =
      (properListColorings (H.induce C) (fun x ↦ L x.1)).filter P₁ := by
    ext g₁; simp only [Finset.mem_filter, pinExtensions_eq_filter, P₁]
  obtain ⟨g₀, hg₀, hg₀σ⟩ := (isFeasiblePinning_iff H L S σ).mp hσ
  have hN₂_pos : (0 : ℝ) <
      ((properListColorings (H.induce {y : W | y ∉ C}) (fun y ↦ L y.1)).filter P₂).card := by
    refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun y ↦ g₀ y.1, ?_⟩)
    rw [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff]
    exact ⟨⟨fun y ↦ hg₀.1 y.1, fun _ _ h ↦ hg₀.2 _ _ h⟩, fun y hy ↦ hg₀σ ⟨y.1, hy⟩⟩
  rw [listColoringMarginal_eq_div, listColoringMarginal_eq_div,
    hlhs_num, hrhs_num, hnum_split, hlhs_den, hrhs_den, hden_split]
  push_cast
  rw [mul_div_mul_right _ _ hN₂_pos.ne']

end PinningAndComponentReductions

/-! ### Strong Spatial Mixing and Total Influence Decay on Forests and Trees -/

section ForestAndTreeSSMTID

private lemma clmm_param_bounds {q Δ : ℕ} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ)) (hq : (q : ℝ) = (1 + η) * (Δ : ℝ)) :
    0 < Δ ∧ Δ ≤ q ∧ 2 ≤ q ∧ 8 ≤ q - Δ := by
  have h7_lt : (7 : ℝ) < 7 / η := by rw [lt_div_iff₀ hη₀]; nlinarith
  have h7_le : 7 / η ≤ η * (Δ : ℝ) := by
    rw [div_le_iff₀ hη₀]
    rw [div_le_iff₀ (sq_pos_of_pos hη₀)] at hΔ_lb
    nlinarith
  have hΔ_gt7 : (7 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (by linarith) (by nlinarith)
  have hΔ_pos : 0 < Δ := by exact_mod_cast (by linarith : (0 : ℝ) < (Δ : ℝ))
  have hq_ge_Δ : Δ ≤ q := by exact_mod_cast (by nlinarith : (Δ : ℝ) ≤ (q : ℝ))
  have hM_real : ((q - Δ : ℕ) : ℝ) = η * (Δ : ℝ) := by rw [Nat.cast_sub hq_ge_Δ]; linarith
  have hM_gt7 : (7 : ℝ) < ((q - Δ : ℕ) : ℝ) := hM_real ▸ h7_lt.trans_le h7_le
  have hM_ge8 : 8 ≤ q - Δ := by
    have hlt : 7 < q - Δ := by exact_mod_cast hM_gt7
    omega
  exact ⟨hΔ_pos, hq_ge_Δ, by omega, hM_ge8⟩

private lemma forest_list_coloring_ssm {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) {q Δ : ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ))
    (hq : (q : ℝ) = (1 + η) * (Δ : ℝ)) (L : V → Finset (Fin q))
    (hΔ : ∀ x : V, F.degree x ≤ Δ) (hL : ∀ x : V, F.degree x + (q - Δ) ≤ (L x).card) :
    HasStrongSpatialMixing F L (Real.exp (-η / 4)) (clmmC_SSM q Δ η) := by
  classical
  obtain ⟨hΔ_pos, _, hq2, _⟩ := clmm_param_bounds hη₀ hη₁ hΔ_lb hq
  refine (hasStrongSpatialMixing_iff F L _ _).mpr ⟨clmmC_SSM_pos (by omega) hΔ_pos hη₀, ?_⟩
  intro ℓ hℓ Λ π hπ v hvΛ c hc σ τ hσ hτ
  let S := sphereFinset F v ℓ \ Λ
  let H := F.induce {x : V | x ∉ Λ}
  let L' : {x : V | x ∉ Λ} → Finset (Fin q) := fun x ↦ effectiveList F L Λ π x.1
  let v₀ : {x : V | x ∉ Λ} := ⟨v, hvΛ⟩
  let S_H : Finset {x : V | x ∉ Λ} := Finset.univ.filter fun x ↦ x.1 ∈ S
  let σ_H : S_H → Fin q := fun x ↦ σ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
  let τ_H : S_H → Fin q := fun x ↦ τ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
  let C : Set {x : V | x ∉ Λ} := {y | H.Reachable v₀ y}
  let T_v := H.induce C
  let L'' : C → Finset (Fin q) := fun x ↦ L' x.1
  let v_T : C := ⟨v₀, SimpleGraph.Reachable.refl v₀⟩
  let S_T := sphereFinset T_v v_T ℓ
  have hTv : T_v.IsTree := isTree_induce_reachable (hF.induce _) v₀
  have hC_closed : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C := fun _ hx _ hxy ↦ hx.trans hxy.reachable
  have hSH_iff : ∀ x : C, x.1 ∈ S_H ↔ x ∈ S_T := fun x ↦ by
    have hxΛ : x.1.1 ∉ Λ := x.1.2
    rw [Finset.mem_filter, Finset.mem_sdiff, mem_sphereFinset_iff, mem_sphereFinset_iff]
    simp only [Finset.mem_univ, true_and, hxΛ, not_false_eq_true, and_true]
    exact (congrArg (· = (ℓ : ℕ∞)) (edist_eq_induce_reachable_edist hF x)).to_iff
  let σ_T : S_T → Fin q := fun x ↦ σ_H ⟨x.1.1, (hSH_iff x.1).mpr x.2⟩
  let τ_T : S_T → Fin q := fun x ↦ τ_H ⟨x.1.1, (hSH_iff x.1).mpr x.2⟩
  have hΔ_Tv : ∀ x : C, T_v.degree x ≤ Δ := fun x ↦ by
    rw [degree_induce_eq_of_adj_closed hC_closed x]
    exact (degree_induce_le _ x.1).trans (hΔ x.1.1)
  have hL_Tv : ∀ x : C, T_v.degree x + (q - Δ) ≤ (L'' x).card := fun x ↦ by
    rw [degree_induce_eq_of_adj_closed hC_closed x]
    exact effectiveList_induce_degree_slack F L hL Λ π x.1
  have hc_Tv : c ∈ L'' v_T := isFeasibleColor_mem_effectiveList hc
  have hpin_to_T : ∀ (ρ : S → Fin q),
      IsFeasiblePinning F L (Λ ∪ S) (mergePin Λ S π ρ) →
      IsFeasiblePinning T_v L'' S_T
        (fun x ↦ ρ ⟨x.1.1.1, (Finset.mem_filter.mp ((hSH_iff x.1).mpr x.2)).2⟩) ∧
      listColoringMarginal F L (Λ ∪ S) (mergePin Λ S π ρ) v c =
        listColoringMarginal T_v L'' S_T
          (fun x ↦ ρ ⟨x.1.1.1, (Finset.mem_filter.mp ((hSH_iff x.1).mpr x.2)).2⟩) v_T c := by
    intro ρ hρ
    obtain ⟨f, hf, hf_m⟩ := (isFeasiblePinning_iff F L (Λ ∪ S) (mergePin Λ S π ρ)).mp hρ
    have hfπ : ∀ x : Λ, f x.1 = π x := fun x ↦ by
      simpa [mergePin_apply_mem Λ S π ρ (Finset.mem_union_left S x.2) x.2] using
        hf_m ⟨x.1, Finset.mem_union_left S x.2⟩
    let ρ_H : S_H → Fin q := fun x ↦ ρ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
    have hρ_H : IsFeasiblePinning H L' S_H ρ_H := by
      refine (isFeasiblePinning_iff H L' S_H ρ_H).mpr
        ⟨fun x ↦ f x.1, (mem_properListColorings.mp
          (restrict_mem_properListColorings_effectiveList hf hfπ)), fun x ↦ ?_⟩
      have hxS := (Finset.mem_filter.mp x.2).2
      have hxu : x.1.1 ∈ Λ ∪ S := Finset.mem_union_right Λ hxS
      simpa [mergePin_apply_not_mem Λ S π ρ hxu x.1.2, ρ_H] using hf_m ⟨x.1.1, hxu⟩
    have hρ_T : IsFeasiblePinning T_v L'' S_T
        (fun x ↦ ρ_H ⟨x.1.1, (hSH_iff x.1).mpr x.2⟩) := by
      obtain ⟨g, hg, hgρ⟩ := (isFeasiblePinning_iff H L' S_H ρ_H).mp hρ_H
      exact (isFeasiblePinning_iff T_v L'' S_T _).mpr
        ⟨fun x ↦ g x.1, ⟨fun x ↦ hg.1 x.1, fun _ _ hxy ↦ hg.2 _ _ hxy⟩,
          fun x ↦ hgρ ⟨x.1.1, (hSH_iff x.1).mpr x.2⟩⟩
    have hmarg : listColoringMarginal F L (Λ ∪ S) (mergePin Λ S π ρ) v c =
        listColoringMarginal T_v L'' S_T
          (fun x ↦ ρ_H ⟨x.1.1, (hSH_iff x.1).mpr x.2⟩) v_T c :=
      (listColoringMarginal_mergePin_eq_induce hπ ρ hvΛ c).trans
        (listColoringMarginal_component_eq C hC_closed hρ_H hSH_iff (fun _ _ ↦ rfl)
          (SimpleGraph.Reachable.refl v₀) c)
    exact ⟨hρ_T, hmarg⟩
  obtain ⟨hσ_T, hmarg_σ⟩ := hpin_to_T σ hσ
  obtain ⟨hτ_T, hmarg_τ⟩ := hpin_to_T τ hτ
  rw [hmarg_σ, hmarg_τ]
  exact unpinned_tree_ssm hTv hη₀ hη₁ hΔ_lb hq L'' hΔ_Tv hL_Tv v_T hc_Tv hℓ σ_T τ_T hσ_T hτ_T

private lemma forest_list_coloring_tid {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) {q Δ : ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ))
    (hq : (q : ℝ) = (1 + η) * (Δ : ℝ)) (L : V → Finset (Fin q))
    (hΔ : ∀ x : V, F.degree x ≤ Δ) (hL : ∀ x : V, F.degree x + (q - Δ) ≤ (L x).card) :
    HasTotalInfluenceDecay F L (Real.exp (-η / 4)) (clmmC_TID q Δ η) := by
  classical
  obtain ⟨hΔ_pos, _, hq2, _⟩ := clmm_param_bounds hη₀ hη₁ hΔ_lb hq
  refine (hasTotalInfluenceDecay_iff F L _ _).mpr ⟨clmmC_TID_pos hq2 hΔ_pos hη₀, ?_⟩
  intro ℓ _ Λ π hπ v hvΛ a b ha hb
  let H := F.induce {x : V | x ∉ Λ}
  let L' : {x : V | x ∉ Λ} → Finset (Fin q) := fun x ↦ effectiveList F L Λ π x.1
  let v₀ : {x : V | x ∉ Λ} := ⟨v, hvΛ⟩
  let C : Set {x : V | x ∉ Λ} := {y | H.Reachable v₀ y}
  let T_v := H.induce C
  let L'' : C → Finset (Fin q) := fun x ↦ L' x.1
  let v_T : C := ⟨v₀, SimpleGraph.Reachable.refl v₀⟩
  have hTv : T_v.IsTree := isTree_induce_reachable (hF.induce _) v₀
  have hC_closed : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C := fun _ hx _ hxy ↦ hx.trans hxy.reachable
  have hΔ_Tv : ∀ x : C, T_v.degree x ≤ Δ := fun x ↦ by
    rw [degree_induce_eq_of_adj_closed hC_closed x]
    exact (degree_induce_le _ x.1).trans (hΔ x.1.1)
  have hL_Tv : ∀ x : C, T_v.degree x + (q - Δ) ≤ (L'' x).card := fun x ↦ by
    rw [degree_induce_eq_of_adj_closed hC_closed x]
    exact effectiveList_induce_degree_slack F L hL Λ π x.1
  have hcol_H : ∀ x : Fin q, IsFeasibleColor F L Λ π v x →
      ∃ g ∈ properListColorings H L', g v₀ = x := by
    intro x hx
    obtain ⟨f, hf, hfπ, hfv⟩ := (isFeasibleColor_iff F L Λ π v x).mp hx
    exact ⟨fun y ↦ f y.1, restrict_mem_properListColorings_effectiveList hf hfπ, hfv⟩
  have ha_H := hcol_H a ha
  have hb_H := hcol_H b hb
  have ha_pin_H : IsFeasiblePinning H L' {v₀} (fun _ ↦ a) := by
    obtain ⟨g, hg, hgv⟩ := ha_H
    exact (isFeasiblePinning_iff H L' {v₀} (fun _ ↦ a)).mpr
      ⟨g, mem_properListColorings.mp hg, fun y ↦ by rw [Finset.mem_singleton.mp y.2, hgv]⟩
  have hb_pin_H : IsFeasiblePinning H L' {v₀} (fun _ ↦ b) := by
    obtain ⟨g, hg, hgv⟩ := hb_H
    exact (isFeasiblePinning_iff H L' {v₀} (fun _ ↦ b)).mpr
      ⟨g, mem_properListColorings.mp hg, fun y ↦ by rw [Finset.mem_singleton.mp y.2, hgv]⟩
  have ha_Tv : a ∈ L'' v_T := isFeasibleColor_mem_effectiveList ha
  have hb_Tv : b ∈ L'' v_T := isFeasibleColor_mem_effectiveList hb
  let S_in := (sphereFinset F v ℓ \ Λ).filter
    fun u ↦ ∃ hu : u ∉ Λ, (⟨u, hu⟩ : {x : V | x ∉ Λ}) ∈ C
  have hsum_split :
      ∑ u ∈ sphereFinset F v ℓ \ Λ,
        tvDistVec (listColoringMarginal F L (insert v Λ) (insertPin Λ π v a) u)
          (listColoringMarginal F L (insert v Λ) (insertPin Λ π v b) u) =
      ∑ u ∈ S_in,
        tvDistVec (listColoringMarginal F L (insert v Λ) (insertPin Λ π v a) u)
          (listColoringMarginal F L (insert v Λ) (insertPin Λ π v b) u) := by
    rw [← Finset.sum_filter_add_sum_filter_not (sphereFinset F v ℓ \ Λ)
      (fun u ↦ ∃ hu : u ∉ Λ, (⟨u, hu⟩ : {x : V | x ∉ Λ}) ∈ C)]
    have hzero :
        ∑ u ∈ (sphereFinset F v ℓ \ Λ).filter
            (fun u ↦ ¬ ∃ hu : u ∉ Λ, (⟨u, hu⟩ : {x : V | x ∉ Λ}) ∈ C),
          tvDistVec (listColoringMarginal F L (insert v Λ) (insertPin Λ π v a) u)
            (listColoringMarginal F L (insert v Λ) (insertPin Λ π v b) u) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      obtain ⟨hu_mem, hu_nC⟩ := Finset.mem_filter.mp hu
      have huΛ : u ∉ Λ := (Finset.mem_sdiff.mp hu_mem).2
      have hu_notC : (⟨u, huΛ⟩ : {x : V | x ∉ Λ}) ∉ C := fun h ↦ hu_nC ⟨huΛ, h⟩
      have hmarg_eq : listColoringMarginal F L (insert v Λ) (insertPin Λ π v a) u =
          listColoringMarginal F L (insert v Λ) (insertPin Λ π v b) u := by
        ext c
        rw [listColoringMarginal_insertPin_eq_induce hπ hvΛ huΛ a c,
          listColoringMarginal_insertPin_eq_induce hπ hvΛ huΛ b c]
        exact unpinnedMarginal_cond_disjoint_component C hC_closed
          (SimpleGraph.Reachable.refl v₀) hu_notC a b ha_H hb_H c
      rw [hmarg_eq, tvDistVec_self]
    rw [hzero, add_zero]
  have hsum_bij :
      ∑ u ∈ S_in,
        tvDistVec (listColoringMarginal F L (insert v Λ) (insertPin Λ π v a) u)
          (listColoringMarginal F L (insert v Λ) (insertPin Λ π v b) u) =
      ∑ u_T ∈ sphereFinset T_v v_T ℓ,
        tvDistVec (listColoringMarginal T_v L'' {v_T} (fun _ ↦ a) u_T)
          (listColoringMarginal T_v L'' {v_T} (fun _ ↦ b) u_T) := by
    refine Eq.symm (Finset.sum_bij (fun (u_T : C) _ ↦ u_T.1.1)
      (fun u_T hu_T ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
      (fun u hu ↦ ?_) (fun u_T _ ↦ ?_))
    · rw [mem_sphereFinset_iff] at hu_T
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨mem_sphereFinset_iff.mpr ((edist_eq_induce_reachable_edist hF u_T).trans hu_T),
          u_T.1.2⟩, u_T.1.2, u_T.2⟩
    · obtain ⟨hu_mem, huΛ, huC⟩ := Finset.mem_filter.mp hu
      have hu_sp := mem_sphereFinset_iff.mp (Finset.mem_sdiff.mp hu_mem).1
      refine ⟨⟨⟨u, huΛ⟩, huC⟩, mem_sphereFinset_iff.mpr ?_, rfl⟩
      exact (edist_eq_induce_reachable_edist hF ⟨⟨u, huΛ⟩, huC⟩).symm.trans hu_sp
    · have hsing : ∀ x : C, x.1 ∈ ({v₀} : Finset {x : V | x ∉ Λ}) ↔ x ∈ ({v_T} : Finset C) :=
        fun x ↦ by
          simp only [Finset.mem_singleton]
          exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      have hmarg_eq : ∀ x : Fin q, IsFeasiblePinning H L' {v₀} (fun _ ↦ x) →
          listColoringMarginal F L (insert v Λ) (insertPin Λ π v x) u_T.1.1 =
            listColoringMarginal T_v L'' {v_T} (fun _ ↦ x) u_T := fun x hx_pin ↦ by
        ext c
        exact (listColoringMarginal_insertPin_eq_induce hπ hvΛ u_T.1.2 x c).trans
          (listColoringMarginal_component_eq C hC_closed hx_pin hsing
            (fun _ _ ↦ rfl) u_T.2 c)
      rw [hmarg_eq a ha_pin_H, hmarg_eq b hb_pin_H]
  rw [hsum_split, hsum_bij]
  exact unpinned_tree_tid hTv hη₀ hη₁ hΔ_lb hq L'' hΔ_Tv hL_Tv v_T ha_Tv hb_Tv ℓ

/-- Strong spatial mixing and total influence decay for list-coloring instances on any finite
acyclic graph `F` (forest) with maximum degree at most `Δ` and list slack
`|L(x)| - deg_F(x) ≥ q - Δ`. -/
theorem forest_list_coloring_ssm_and_tid {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) {q Δ : ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ))
    (hq : (q : ℝ) = (1 + η) * (Δ : ℝ)) (L : V → Finset (Fin q))
    (hΔ : ∀ x : V, F.degree x ≤ Δ) (hL : ∀ x : V, F.degree x + (q - Δ) ≤ (L x).card) :
    HasStrongSpatialMixing F L (Real.exp (-η / 4)) (clmmC_SSM q Δ η) ∧
      HasTotalInfluenceDecay F L (Real.exp (-η / 4)) (clmmC_TID q Δ η) :=
  ⟨forest_list_coloring_ssm hF hη₀ hη₁ hΔ_lb hq L hΔ hL,
    forest_list_coloring_tid hF hη₀ hη₁ hΔ_lb hq L hΔ hL⟩

/-- Strong spatial mixing and total influence decay for list-coloring instances on a finite tree
`T` with maximum degree at most `Δ` and list slack `|L(x)| - deg_T(x) ≥ q - Δ`. -/
theorem tree_list_coloring_ssm_and_tid {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q Δ : ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ))
    (hq : (q : ℝ) = (1 + η) * (Δ : ℝ)) (L : V → Finset (Fin q))
    (hΔ : ∀ x : V, T.degree x ≤ Δ) (hL : ∀ x : V, T.degree x + (q - Δ) ≤ (L x).card) :
    HasStrongSpatialMixing T L (Real.exp (-η / 4)) (clmmC_SSM q Δ η) ∧
      HasTotalInfluenceDecay T L (Real.exp (-η / 4)) (clmmC_TID q Δ η) :=
  forest_list_coloring_ssm_and_tid hT.isAcyclic hη₀ hη₁ hΔ_lb hq L hΔ hL

/-- List-coloring extension under a boundary assignment (`lem:CLMM-list-coloring-extension`):
for any tree `T` with maximum degree at most `Δ`, list slack `|L(x)| - deg_T(x) ≥ q - Δ`, and
any assignment `π₀ : Λ₀ → Fin q` on `Λ₀ : Finset V`, the induced residual list-coloring instance
on `T[V \ Λ₀]` with effective lists `effectiveList T L Λ₀ π₀` exhibits strong spatial mixing and
total influence decay with rate `exp(-η / 4)` and constants `clmmC_SSM q Δ η` and
`clmmC_TID q Δ η`. (When `π₀` is feasible, `listColoringMarginal_eq_induce` identifies this
residual Gibbs distribution with the conditional Gibbs distribution of `(T, L)` given `π₀`.) -/
theorem tree_list_coloring_pinned_ssm_and_tid {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q Δ : ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ))
    (hq : (q : ℝ) = (1 + η) * (Δ : ℝ)) (L : V → Finset (Fin q))
    (hΔ : ∀ x : V, T.degree x ≤ Δ) (hL : ∀ x : V, T.degree x + (q - Δ) ≤ (L x).card)
    (Λ₀ : Finset V) (π₀ : Λ₀ → Fin q) :
    HasStrongSpatialMixing (T.induce {x : V | x ∉ Λ₀})
        (fun x ↦ effectiveList T L Λ₀ π₀ x.1) (Real.exp (-η / 4)) (clmmC_SSM q Δ η) ∧
      HasTotalInfluenceDecay (T.induce {x : V | x ∉ Λ₀})
        (fun x ↦ effectiveList T L Λ₀ π₀ x.1) (Real.exp (-η / 4)) (clmmC_TID q Δ η) := by
  refine forest_list_coloring_ssm_and_tid (hT.isAcyclic.induce {x : V | x ∉ Λ₀})
    hη₀ hη₁ hΔ_lb hq (fun x ↦ effectiveList T L Λ₀ π₀ x.1)
    (fun x ↦ (degree_induce_le {x : V | x ∉ Λ₀} x).trans (hΔ x.1)) fun ⟨x, hx⟩ ↦ ?_
  dsimp only
  have hslack := effectiveList_degree_slack T L Λ₀ π₀ hx
  have hLx := hL x
  omega

/-- Strong spatial mixing and total influence decay for proper `q`-colorings on trees
(`prop:SSM-TID-on-tree`, `[CLMM26, Proposition 8.8]`): when `q = (1 + η) * Δ` with `0 < η < 1`
and `7 / η^2 ≤ Δ`, every tree of maximum degree at most `Δ` exhibits SSM and TID with decay rate
`exp(-η / 4)` and constants `clmmC_SSM q Δ η` and `clmmC_TID q Δ η`. -/
theorem tree_coloring_ssm_and_tid {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q Δ : ℕ} {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hΔ_lb : (7 : ℝ) / η ^ 2 ≤ (Δ : ℝ))
    (hq : (q : ℝ) = (1 + η) * (Δ : ℝ)) (hΔ : ∀ x : V, T.degree x ≤ Δ) :
    HasStrongSpatialMixing T (fun _ ↦ (Finset.univ : Finset (Fin q)))
        (Real.exp (-η / 4)) (clmmC_SSM q Δ η) ∧
      HasTotalInfluenceDecay T (fun _ ↦ (Finset.univ : Finset (Fin q)))
        (Real.exp (-η / 4)) (clmmC_TID q Δ η) := by
  obtain ⟨_, hq_ge_Δ, _, _⟩ := clmm_param_bounds hη₀ hη₁ hΔ_lb hq
  refine tree_list_coloring_ssm_and_tid hT hη₀ hη₁ hΔ_lb hq
    (fun _ ↦ (Finset.univ : Finset (Fin q))) hΔ fun x ↦ ?_
  rw [Finset.card_univ, Fintype.card_fin]
  have hDx := hΔ x
  omega

end ForestAndTreeSSMTID

end Papers.arxiv_2610_25391
