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

public import Papers.arxiv_2610_25391.GraphBalls
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# List-Coloring Instances, Uniform Distributions, and Conditional Marginals

Core list-coloring definitions, feasible instances `FeasibleListInstance` in `L(G, q)`, uniform
list-coloring distributions `uniformListColoringDist`, partial pinnings, conditional marginals,
effective lists, and connected-component splitting identities for `arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.degree_induce_eq_card_neighborFinset_inter`
- `Papers.arxiv_2610_25391.IsProperListColoring`,
  `Papers.arxiv_2610_25391.properListColorings`,
  `Papers.arxiv_2610_25391.FeasibleListInstance`,
  `Papers.arxiv_2610_25391.FeasibleListInstance.pin`,
  `Papers.arxiv_2610_25391.FeasibleListInstance.ofColorable`,
  `Papers.arxiv_2610_25391.uniformListColoringDist`,
  `Papers.arxiv_2610_25391.sum_uniformListColoringDist`.
- `Papers.arxiv_2610_25391.IsFeasiblePinning`,
  `Papers.arxiv_2610_25391.IsFeasibleColor`, `Papers.arxiv_2610_25391.mergePin`,
  `Papers.arxiv_2610_25391.insertPin`, `Papers.arxiv_2610_25391.pinExtensions`,
  `Papers.arxiv_2610_25391.listColoringMarginal`,
  `Papers.arxiv_2610_25391.listColoringJointMarginal`,
  `Papers.arxiv_2610_25391.sphereFinset`, `Papers.arxiv_2610_25391.effectiveList`,
  `Papers.arxiv_2610_25391.unpinnedMarginal`,
  `Papers.arxiv_2610_25391.unpinnedJointMarginal`,
  `Papers.arxiv_2610_25391.listColoringMarginal_eq_induce`,
  `Papers.arxiv_2610_25391.unpinnedMarginal_component_eq`,
  `Papers.arxiv_2610_25391.unpinnedMarginal_cond_disjoint_component`.

## Source correspondence

`section/notation.tex`,
`section/coupling-independence.tex`, and
`appendix/CLMM-clarification.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open SimpleGraph
open scoped BigOperators

/-! ### Induced Degree Identity -/

section InducedDegree

variable {V : Type*}

/-- The degree of a vertex `v` in the induced subgraph `G[S]` equals the number of its
neighbors in `G` that lie in `S`. -/
theorem degree_induce_eq_card_neighborFinset_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (G.neighborFinset v.1 ∩ S).card := by
  rw [degree]
  refine Finset.card_bij (fun (u : (S : Set V)) _ ↦ u.1)
    (fun u hu ↦ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.1 u.1).mpr
      (((G.induce (S : Set V)).mem_neighborFinset v u).mp hu), u.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
  rw [Finset.mem_inter, mem_neighborFinset] at hw
  exact ⟨⟨w, hw.2⟩, ((G.induce (S : Set V)).mem_neighborFinset v ⟨w, hw.2⟩).mpr hw.1, rfl⟩

end InducedDegree

/-! ### Proper List-Colorings, Feasible Instances, and Uniform Distributions -/

section ListColoring

variable {V : Type*}

/-- A proper list-coloring of `G` with respect to color lists `L : V → Finset (Fin q)`. -/
def IsProperListColoring (G : SimpleGraph V) {q : ℕ}
    (L : V → Finset (Fin q)) (σ : V → Fin q) : Prop :=
  (∀ v, σ v ∈ L v) ∧ (∀ u v, G.Adj u v → σ u ≠ σ v)

theorem isProperListColoring_def (G : SimpleGraph V) {q : ℕ}
    (L : V → Finset (Fin q)) (σ : V → Fin q) :
    IsProperListColoring G L σ =
      ((∀ v, σ v ∈ L v) ∧ (∀ u v, G.Adj u v → σ u ≠ σ v)) := rfl

theorem isProperListColoring_iff (G : SimpleGraph V) {q : ℕ}
    (L : V → Finset (Fin q)) (σ : V → Fin q) :
    IsProperListColoring G L σ ↔
      (∀ v, σ v ∈ L v) ∧ (∀ u v, G.Adj u v → σ u ≠ σ v) := Iff.rfl

/-- Convert a proper list-coloring of `G` into a `SimpleGraph.Coloring (Fin q)`. -/
def IsProperListColoring.toColoring {G : SimpleGraph V} {q : ℕ}
    {L : V → Finset (Fin q)} {σ : V → Fin q} (h : IsProperListColoring G L σ) :
    G.Coloring (Fin q) :=
  Coloring.mk σ (fun {u v} hadj ↦ h.2 u v hadj)

/-- Decidability of `IsProperListColoring` on finite graphs with decidable adjacency. -/
instance instDecidablePredIsProperListColoring [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) : DecidablePred (IsProperListColoring G L) :=
  fun σ ↦ decidable_of_iff ((∀ v, σ v ∈ L v) ∧ (∀ u v, G.Adj u v → σ u ≠ σ v))
    (isProperListColoring_iff G L σ).symm

/-- The finset of all proper list-colorings of `G` with lists `L`. -/
def properListColorings [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) : Finset (V → Fin q) :=
  Finset.univ.filter (fun σ ↦ IsProperListColoring G L σ)

theorem properListColorings_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) :
    properListColorings G L = Finset.univ.filter (fun σ ↦ IsProperListColoring G L σ) := rfl

@[simp]
theorem mem_properListColorings [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {L : V → Finset (Fin q)} {σ : V → Fin q} :
    σ ∈ properListColorings G L ↔ IsProperListColoring G L σ := by
  simp [properListColorings]

/-- A feasible list-coloring instance `Φ = (G[V_Φ], L_Φ)` in `L(G, q)`, consisting of an active
vertex set `verts ⊆ V`, color lists `lists`, feasibility (`nonempty`), and the list-size slack
inequality `|L_Φ(v)| + deg_G(v) ≥ q + deg_{G[V_Φ]}(v)`. -/
structure FeasibleListInstance [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) where
  /-- Active vertex subset `V_Φ ⊆ V`. -/
  verts : Finset V
  /-- Available color lists `L_Φ(v) ⊆ Fin q` for `v ∈ V_Φ`. -/
  lists : verts → Finset (Fin q)
  /-- Existence of at least one proper list-coloring of `G[V_Φ]`. -/
  nonempty : (properListColorings (G.induce (verts : Set V)) lists).Nonempty
  /-- Slack inequality `|L_Φ(v)| + deg_G(v) ≥ q + deg_{G[V_Φ]}(v)` for every `v ∈ V_Φ`. -/
  slack : ∀ v : verts,
    (lists v).card + G.degree v.1 ≥ q + (G.induce (verts : Set V)).degree v

private theorem card_le_card_sdiff_add_card {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card ≤ (A \ B).card + B.card :=
  (Finset.card_le_card fun c hc ↦ if h : c ∈ B then Finset.mem_union_right _ h
    else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, h⟩)).trans (Finset.card_union_le _ _)

/-- Pinning a subset `Λ ⊆ Φ.verts` to a feasible partial assignment `τ : Λ → Fin q` induces a new
feasible list-coloring instance on `Φ.verts \ Λ` with reduced lists
`L^τ(v) = L(v) \ {τ(u) | u ∈ N(v) ∩ Λ}`. -/
def FeasibleListInstance.pin [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (Λ : Finset V) (hΛ : Λ ⊆ Φ.verts)
    (τ : Λ → Fin q)
    (hτ : ∃ σ ∈ properListColorings (G.induce (Φ.verts : Set V)) Φ.lists,
      ∀ u : Λ, σ ⟨u.1, hΛ u.2⟩ = τ u) :
    FeasibleListInstance G q where
  verts := Φ.verts \ Λ
  lists v :=
    Φ.lists ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ \
      (Finset.univ.filter (fun u : Λ ↦ G.Adj v.1 u.1)).image τ
  nonempty := by
    obtain ⟨σ, hσ, hσ_ext⟩ := hτ
    rw [mem_properListColorings] at hσ
    refine ⟨fun v ↦ σ ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩, mem_properListColorings.mpr ⟨fun v ↦ ?_,
      fun u v hadj ↦ hσ.2 ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩
        ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ hadj⟩⟩
    refine Finset.mem_sdiff.mpr ⟨hσ.1 ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩, fun hmem ↦ ?_⟩
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
    exact hσ.2 ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ ⟨u.1, hΛ u.2⟩
      (Finset.mem_filter.mp hu).2 (heq.symm.trans (hσ_ext u).symm)
  slack v := by
    let v₀ : Φ.verts := ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
    let forb : Finset (Fin q) := (Finset.univ.filter (fun u : Λ ↦ G.Adj v.1 u.1)).image τ
    have hslack : (Φ.lists v₀).card + G.degree v.1 ≥ q + (G.induce (Φ.verts : Set V)).degree v₀ :=
      Φ.slack v₀
    have hforb : forb.card ≤ (G.neighborFinset v.1 ∩ Λ).card := by
      refine Finset.card_image_le.trans (le_of_eq (Finset.card_bij (fun (u : Λ) _ ↦ u.1)
        (fun u hu ↦ Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset v.1 u.1).mpr (Finset.mem_filter.mp hu).2, u.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_))
      rw [Finset.mem_inter, mem_neighborFinset] at hw
      exact ⟨⟨w, hw.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1⟩, rfl⟩
    have hlist := card_le_card_sdiff_add_card (Φ.lists v₀) forb
    have hdeg : (G.induce (Φ.verts : Set V)).degree v₀ =
        (G.induce ((Φ.verts \ Λ : Finset V) : Set V)).degree v +
          (G.neighborFinset v.1 ∩ Λ).card := by
      rw [degree_induce_eq_card_neighborFinset_inter G Φ.verts v₀,
        degree_induce_eq_card_neighborFinset_inter G (Φ.verts \ Λ) v, show v₀.1 = v.1 from rfl,
        ← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2)]
      congr 1; ext u; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ ↦ if h : u ∈ Λ then Or.inr ⟨h1, h⟩ else Or.inl ⟨h1, h2, h⟩,
        fun h ↦ h.elim (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, hΛ h2⟩)⟩
    change (Φ.lists v₀ \ forb).card + G.degree v.1 ≥
      q + (G.induce ((Φ.verts \ Λ : Finset V) : Set V)).degree v
    omega

@[simp]
theorem FeasibleListInstance.pin_verts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (Λ : Finset V) (hΛ : Λ ⊆ Φ.verts) (τ : Λ → Fin q)
    (hτ : ∃ σ ∈ properListColorings (G.induce (Φ.verts : Set V)) Φ.lists,
      ∀ u : Λ, σ ⟨u.1, hΛ u.2⟩ = τ u) :
    (Φ.pin Λ hΛ τ hτ).verts = Φ.verts \ Λ := rfl

@[simp]
theorem FeasibleListInstance.pin_lists [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (Λ : Finset V) (hΛ : Λ ⊆ Φ.verts) (τ : Λ → Fin q)
    (hτ : ∃ σ ∈ properListColorings (G.induce (Φ.verts : Set V)) Φ.lists,
      ∀ u : Λ, σ ⟨u.1, hΛ u.2⟩ = τ u)
    (v : (Φ.pin Λ hΛ τ hτ).verts) :
    (Φ.pin Λ hΛ τ hτ).lists v =
      Φ.lists ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ \
        (Finset.univ.filter (fun u : Λ ↦ G.Adj v.1 u.1)).image τ := rfl

/-- Construct the full-graph feasible list-coloring instance with `L(v) = Finset.univ` from a
`q`-colorability witness `G.Colorable q`. -/
noncomputable def FeasibleListInstance.ofColorable [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (hcol : G.Colorable q) :
    FeasibleListInstance G q where
  verts := Finset.univ
  lists _ := Finset.univ
  nonempty := ⟨fun v ↦ hcol.some v.1, mem_properListColorings.mpr
    ⟨fun _ ↦ Finset.mem_univ _, fun _ _ hadj ↦ hcol.some.valid hadj⟩⟩
  slack v := by
    rw [Finset.card_univ, Fintype.card_fin,
      degree_induce_eq_card_neighborFinset_inter G Finset.univ v, Finset.inter_univ, degree]

@[simp]
theorem FeasibleListInstance.ofColorable_verts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (hcol : G.Colorable q) :
    (FeasibleListInstance.ofColorable hcol).verts = Finset.univ := rfl

@[simp]
theorem FeasibleListInstance.ofColorable_lists [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (hcol : G.Colorable q)
    (v : (FeasibleListInstance.ofColorable hcol).verts) :
    (FeasibleListInstance.ofColorable hcol).lists v = Finset.univ := rfl

/-- The uniform probability distribution on `properListColorings G L` (taking value `0` outside
the support). -/
noncomputable def uniformListColoringDist [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) (σ : V → Fin q) : ℝ :=
  if σ ∈ properListColorings G L then ((properListColorings G L).card : ℝ)⁻¹ else 0

theorem uniformListColoringDist_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) (σ : V → Fin q) :
    uniformListColoringDist G L σ =
      if σ ∈ properListColorings G L then ((properListColorings G L).card : ℝ)⁻¹ else 0 := rfl

/-- Evaluation of `uniformListColoringDist` on a proper list-coloring. -/
theorem uniformListColoringDist_of_mem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {L : V → Finset (Fin q)} {σ : V → Fin q} (hσ : σ ∈ properListColorings G L) :
    uniformListColoringDist G L σ = ((properListColorings G L).card : ℝ)⁻¹ := by
  simp [uniformListColoringDist, hσ]

/-- Evaluation of `uniformListColoringDist` outside the proper list-colorings. -/
theorem uniformListColoringDist_of_notMem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {L : V → Finset (Fin q)} {σ : V → Fin q} (hσ : σ ∉ properListColorings G L) :
    uniformListColoringDist G L σ = 0 := by
  simp [uniformListColoringDist, hσ]

/-- Every probability mass of `uniformListColoringDist` is nonnegative. -/
theorem uniformListColoringDist_nonneg [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) (σ : V → Fin q) :
    0 ≤ uniformListColoringDist G L σ := by
  rw [uniformListColoringDist_def]; split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- `uniformListColoringDist` assigns positive mass to `σ` iff `σ` is a proper list-coloring. -/
theorem uniformListColoringDist_pos_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {L : V → Finset (Fin q)} {σ : V → Fin q} :
    0 < uniformListColoringDist G L σ ↔ σ ∈ properListColorings G L :=
  ⟨fun hpos ↦ by_contra fun hnot ↦ lt_irrefl 0 (uniformListColoringDist_of_notMem hnot ▸ hpos),
   fun hmem ↦ uniformListColoringDist_of_mem hmem ▸
     inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, hmem⟩))⟩

/-- The uniform distribution on a nonempty set of proper list-colorings sums to `1`. -/
theorem sum_uniformListColoringDist [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {L : V → Finset (Fin q)} (hne : (properListColorings G L).Nonempty) :
    ∑ σ : V → Fin q, uniformListColoringDist G L σ = 1 := by
  simp only [uniformListColoringDist, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne')

end ListColoring

/-! ### Partial Pinnings, Marginals, Effective Lists, and Component Splitting -/

section PinningsAndMarginals

variable {V : Type*}

/-- A partial assignment `π : Λ → Fin q` on `Λ : Finset V` is feasible for `(G, L)` if it
extends to at least one proper list-coloring of `(G, L)`. -/
def IsFeasiblePinning (G : SimpleGraph V) {q : ℕ} (L : V → Finset (Fin q))
    (Λ : Finset V) (π : Λ → Fin q) : Prop :=
  ∃ f : V → Fin q, IsProperListColoring G L f ∧ ∀ x : Λ, f x.1 = π x

/-- A color `c : Fin q` is feasible at `v` under a partial pinning `π` on `Λ` if there exists a
proper list-coloring extending `π` that assigns `c` to `v`. -/
def IsFeasibleColor (G : SimpleGraph V) {q : ℕ} (L : V → Finset (Fin q))
    (Λ : Finset V) (π : Λ → Fin q) (v : V) (c : Fin q) : Prop :=
  ∃ f : V → Fin q, IsProperListColoring G L f ∧ (∀ x : Λ, f x.1 = π x) ∧ f v = c

/-- Combine partial assignments `π` on `Λ` and `σ` on `S` into a partial assignment on `Λ ∪ S`
(taking `π` on `Λ`). -/
def mergePin [DecidableEq V] {q : ℕ} (Λ S : Finset V) (π : Λ → Fin q) (σ : S → Fin q) :
    ↥(Λ ∪ S) → Fin q :=
  fun x ↦ if hx : x.1 ∈ Λ then π ⟨x.1, hx⟩ else
    σ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩

/-- Extend a partial assignment `π` on `Λ` by assigning color `c` to `v`. -/
def insertPin [DecidableEq V] {q : ℕ} (Λ : Finset V) (π : Λ → Fin q) (v : V) (c : Fin q) :
    ↥(insert v Λ) → Fin q :=
  fun x ↦ if hx : x.1 = v then c else
    π ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩

lemma mergePin_def [DecidableEq V] {q : ℕ} (Λ S : Finset V) (π : Λ → Fin q) (σ : S → Fin q) :
    mergePin Λ S π σ = fun x ↦ if hx : x.1 ∈ Λ then π ⟨x.1, hx⟩ else
      σ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ := rfl

lemma mergePin_apply_mem [DecidableEq V] {q : ℕ} (Λ S : Finset V) (π : Λ → Fin q)
    (σ : S → Fin q) {x : V} (hx : x ∈ Λ ∪ S) (hxΛ : x ∈ Λ) :
    mergePin Λ S π σ ⟨x, hx⟩ = π ⟨x, hxΛ⟩ := by
  simp [mergePin, hxΛ]

lemma mergePin_apply_not_mem [DecidableEq V] {q : ℕ} (Λ S : Finset V) (π : Λ → Fin q)
    (σ : S → Fin q) {x : V} (hx : x ∈ Λ ∪ S) (hxΛ : x ∉ Λ) :
    mergePin Λ S π σ ⟨x, hx⟩ = σ ⟨x, (Finset.mem_union.mp hx).resolve_left hxΛ⟩ := by
  simp [mergePin, hxΛ]

lemma insertPin_def [DecidableEq V] {q : ℕ} (Λ : Finset V) (π : Λ → Fin q) (v : V) (c : Fin q) :
    insertPin Λ π v c = fun x ↦ if hx : x.1 = v then c else
      π ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩ := rfl

@[simp]
lemma insertPin_apply_self [DecidableEq V] {q : ℕ} (Λ : Finset V) (π : Λ → Fin q) (v : V)
    (c : Fin q) (hv : v ∈ insert v Λ) :
    insertPin Λ π v c ⟨v, hv⟩ = c := by
  simp [insertPin]

lemma insertPin_apply_ne [DecidableEq V] {q : ℕ} (Λ : Finset V) (π : Λ → Fin q) (v : V)
    (c : Fin q) {x : V} (hx : x ∈ insert v Λ) (hne : x ≠ v) :
    insertPin Λ π v c ⟨x, hx⟩ = π ⟨x, (Finset.mem_insert.mp hx).resolve_left hne⟩ := by
  simp [insertPin, hne]

/-- The finite set of proper list-colorings of `(G, L)` extending `π` on `Λ`. -/
def pinExtensions [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (L : V → Finset (Fin q)) (Λ : Finset V) (π : Λ → Fin q) : Finset (V → Fin q) :=
  (properListColorings G L).filter fun f ↦ ∀ x : Λ, f x.1 = π x

/-- Conditional single-site marginal `μ(v ← c | π)` under the uniform proper list-coloring
distribution of `(G, L)` given `π` on `Λ`. -/
noncomputable def listColoringMarginal [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (Λ : Finset V) (π : Λ → Fin q) (v : V) (c : Fin q) : ℝ :=
  (((pinExtensions G L Λ π).filter fun f ↦ f v = c).card : ℝ) /
    ((pinExtensions G L Λ π).card : ℝ)

/-- Conditional two-site joint marginal `μ(v ← a, u ← c | π)` under the uniform proper
list-coloring distribution of `(G, L)` given `π` on `Λ`. -/
noncomputable def listColoringJointMarginal [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (Λ : Finset V) (π : Λ → Fin q) (v u : V) (a c : Fin q) : ℝ :=
  (((pinExtensions G L Λ π).filter fun f ↦ f v = a ∧ f u = c).card : ℝ) /
    ((pinExtensions G L Λ π).card : ℝ)

/-- The `ℓ`-radius sphere `{u ∈ V | G.edist v u = ℓ}` centered at `v`. -/
noncomputable def sphereFinset [Fintype V] (G : SimpleGraph V) (v : V) (ℓ : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ G.edist v u = (ℓ : ℕ∞)

/-- Effective color list at `v` after removing colors assigned by `π` to pinned neighbors. -/
def effectiveList (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (Λ : Finset V) (π : Λ → Fin q) (v : V) : Finset (Fin q) :=
  (L v).filter fun c ↦ ∀ z : Λ, G.Adj v z.1 → π z ≠ c

/-- Unpinned single-site marginal `μ(v ← c)` for `(G, L)`. -/
noncomputable def unpinnedMarginal [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (v : V) (c : Fin q) : ℝ :=
  (((properListColorings G L).filter fun f ↦ f v = c).card : ℝ) /
    ((properListColorings G L).card : ℝ)

/-- Unpinned two-site joint marginal `μ(v ← a, u ← c)` for `(G, L)`. -/
noncomputable def unpinnedJointMarginal [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (v u : V) (a c : Fin q) : ℝ :=
  (((properListColorings G L).filter fun f ↦ f v = a ∧ f u = c).card : ℝ) /
    ((properListColorings G L).card : ℝ)

lemma listColoringMarginal_empty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (π : (∅ : Finset V) → Fin q) (v : V) (c : Fin q) :
    listColoringMarginal G L ∅ π v c = unpinnedMarginal G L v c := by
  simp [listColoringMarginal, unpinnedMarginal, pinExtensions]

lemma listColoringJointMarginal_empty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (L : V → Finset (Fin q))
    (π : (∅ : Finset V) → Fin q) (v u : V) (a c : Fin q) :
    listColoringJointMarginal G L ∅ π v u a c = unpinnedJointMarginal G L v u a c := by
  simp [listColoringJointMarginal, unpinnedJointMarginal, pinExtensions]

lemma mem_effectiveList_iff {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {L : V → Finset (Fin q)} {Λ : Finset V} {π : Λ → Fin q} {v : V} {c : Fin q} :
    c ∈ effectiveList G L Λ π v ↔ c ∈ L v ∧ ∀ z : Λ, G.Adj v z.1 → π z ≠ c := by
  simp [effectiveList]

lemma effectiveList_card_add_ge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    (Λ : Finset V) (π : Λ → Fin q) (v : V) :
    (L v).card ≤ (effectiveList G L Λ π v).card + (G.neighborFinset v ∩ Λ).card := by
  have hsub : L v \ effectiveList G L Λ π v ⊆
      (G.neighborFinset v ∩ Λ).attach.image fun z ↦ π ⟨z.1, (Finset.mem_inter.mp z.2).2⟩ := by
    intro c hc
    rw [Finset.mem_sdiff, mem_effectiveList_iff] at hc
    push Not at hc
    obtain ⟨⟨z, hzΛ⟩, hadj, hπ⟩ := hc.2 hc.1
    refine Finset.mem_image.mpr ⟨⟨z, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v z).mpr hadj, hzΛ⟩⟩, Finset.mem_attach _ _, hπ⟩
  have hle : (L v \ effectiveList G L Λ π v).card ≤ (G.neighborFinset v ∩ Λ).card := by
    calc (L v \ effectiveList G L Λ π v).card
        ≤ ((G.neighborFinset v ∩ Λ).attach.image _).card := Finset.card_le_card hsub
      _ ≤ (G.neighborFinset v ∩ Λ).attach.card := Finset.card_image_le
      _ = (G.neighborFinset v ∩ Λ).card := Finset.card_attach
  have hpart : (L v).card = (effectiveList G L Λ π v).card +
      (L v \ effectiveList G L Λ π v).card := by
    have hfilt : effectiveList G L Λ π v ⊆ L v := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hfilt]
    have hc : (effectiveList G L Λ π v).card ≤ (L v).card := Finset.card_le_card hfilt
    omega
  omega

lemma card_pinExtensions_eq_unpinned [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    {Λ : Finset V} {π : Λ → Fin q}
    (hπ : IsFeasiblePinning G L Λ π) (P : (V → Fin q) → Prop) [DecidablePred P]
    (hP : ∀ f g, (∀ x ∉ Λ, f x = g x) → (P f ↔ P g)) :
    ((pinExtensions G L Λ π).filter P).card =
      ((properListColorings (G.induce {x : V | x ∉ Λ})
          (fun x ↦ effectiveList G L Λ π x.1)).filter
        fun g ↦ P (fun v ↦ if hv : v ∈ Λ then π ⟨v, hv⟩ else g ⟨v, hv⟩)).card := by
  obtain ⟨f₀, hf₀, hf₀π⟩ := hπ
  refine Finset.card_bij
    (fun f _ x ↦ f x.1)
    (fun f hf ↦ ?_)
    (fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_)
    (fun g hg ↦ ?_)
  · simp only [Finset.mem_filter, pinExtensions, mem_properListColorings,
      isProperListColoring_iff] at hf ⊢
    rcases hf with ⟨⟨⟨hfL, hfAdj⟩, hfπ⟩, hPf⟩
    refine ⟨⟨fun x ↦ mem_effectiveList_iff.mpr ⟨hfL x.1, fun z hadj ↦ ?_⟩,
        fun x y hxy ↦ hfAdj x.1 y.1 hxy⟩, ?_⟩
    · rw [← hfπ z]
      exact (hfAdj x.1 z.1 hadj).symm
    · refine (hP f _ fun v hv ↦ ?_).mp hPf
      simp [hv]
  · simp only [Finset.mem_filter, pinExtensions] at hf₁ hf₂
    ext v
    by_cases hv : v ∈ Λ
    · exact congr_arg Fin.val ((hf₁.1.2 ⟨v, hv⟩).trans (hf₂.1.2 ⟨v, hv⟩).symm)
    · exact congr_arg Fin.val (congr_fun hEq ⟨v, hv⟩)
  · simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff] at hg
    rcases hg with ⟨⟨hgL, hgAdj⟩, hPg⟩
    refine ⟨fun v ↦ if hv : v ∈ Λ then π ⟨v, hv⟩ else g ⟨v, hv⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, pinExtensions, mem_properListColorings,
        isProperListColoring_iff]
      refine ⟨⟨⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩, fun x ↦ by simp⟩, hPg⟩
      · by_cases hv : v ∈ Λ
        · simpa [hv, ← hf₀π ⟨v, hv⟩] using hf₀.1 v
        · simpa [hv] using (mem_effectiveList_iff.mp (hgL ⟨v, hv⟩)).1
      · by_cases hu : u ∈ Λ <;> by_cases hv : v ∈ Λ
        · simpa [hu, hv, ← hf₀π ⟨u, hu⟩, ← hf₀π ⟨v, hv⟩] using hf₀.2 u v huv
        · simp only [hu, ↓reduceDIte, hv]
          exact (mem_effectiveList_iff.mp (hgL ⟨v, hv⟩)).2 ⟨u, hu⟩ huv.symm
        · simp only [hu, hv, ↓reduceDIte]
          exact ((mem_effectiveList_iff.mp (hgL ⟨u, hu⟩)).2 ⟨v, hv⟩ huv).symm
        · simpa [hu, hv] using hgAdj ⟨u, hu⟩ ⟨v, hv⟩ huv
    · ext x
      exact congr_arg Fin.val (dite_eq_right fun hx ↦ False.elim (x.2 hx))

lemma listColoringMarginal_eq_induce [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    {Λ : Finset V} {π : Λ → Fin q}
    (hπ : IsFeasiblePinning G L Λ π) {v : V} (hv : v ∉ Λ) (c : Fin q) :
    listColoringMarginal G L Λ π v c =
      unpinnedMarginal (G.induce {x : V | x ∉ Λ})
        (fun x ↦ effectiveList G L Λ π x.1) ⟨v, hv⟩ c := by
  have hnum := card_pinExtensions_eq_unpinned hπ (fun f ↦ f v = c)
    (fun f g hfg ↦ by simp [hfg v hv])
  have hden := card_pinExtensions_eq_unpinned hπ (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  simp only [Finset.filter_true] at hden
  have hnum' : ((pinExtensions G L Λ π).filter fun f ↦ f v = c).card =
      ((properListColorings (G.induce {x : V | x ∉ Λ})
        (fun x ↦ effectiveList G L Λ π x.1)).filter fun g ↦ g ⟨v, hv⟩ = c).card := by
    simpa [hv] using hnum
  rw [listColoringMarginal, unpinnedMarginal, hnum', hden]

lemma listColoringJointMarginal_eq_induce [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    {Λ : Finset V} {π : Λ → Fin q}
    (hπ : IsFeasiblePinning G L Λ π) {v u : V} (hv : v ∉ Λ) (hu : u ∉ Λ) (a c : Fin q) :
    listColoringJointMarginal G L Λ π v u a c =
      unpinnedJointMarginal (G.induce {x : V | x ∉ Λ})
        (fun x ↦ effectiveList G L Λ π x.1) ⟨v, hv⟩ ⟨u, hu⟩ a c := by
  have hnum := card_pinExtensions_eq_unpinned hπ (fun f ↦ f v = a ∧ f u = c)
    (fun f g hfg ↦ by simp [hfg v hv, hfg u hu])
  have hden := card_pinExtensions_eq_unpinned hπ (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  simp only [Finset.filter_true] at hden
  have hnum' : ((pinExtensions G L Λ π).filter fun f ↦ f v = a ∧ f u = c).card =
      ((properListColorings (G.induce {x : V | x ∉ Λ})
        (fun x ↦ effectiveList G L Λ π x.1)).filter
          fun g ↦ g ⟨v, hv⟩ = a ∧ g ⟨u, hu⟩ = c).card := by
    simpa [hv, hu] using hnum
  rw [listColoringJointMarginal, unpinnedJointMarginal, hnum', hden]

lemma card_properListColorings_split {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {q : ℕ} (L : W → Finset (Fin q))
    (S : Set W) [DecidablePred (· ∈ S)] (hS : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S)
    (P₁ : (S → Fin q) → Prop) [DecidablePred P₁]
    (P₂ : ({y : W // y ∉ S} → Fin q) → Prop) [DecidablePred P₂] :
    ((properListColorings H L).filter fun g ↦
        P₁ (fun x ↦ g x.1) ∧ P₂ (fun y ↦ g y.1)).card =
      ((properListColorings (H.induce S) (fun x ↦ L x.1)).filter P₁).card *
        ((properListColorings (H.induce {y : W | y ∉ S}) (fun y ↦ L y.1)).filter P₂).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun g _ ↦ (fun x ↦ g x.1, fun y ↦ g y.1))
    (fun g hg ↦ ?_)
    (fun g₁ _ g₂ _ hEq ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff,
      Finset.mem_product] at hg ⊢
    rcases hg with ⟨⟨hgL, hgAdj⟩, hP₁, hP₂⟩
    exact ⟨⟨⟨fun x ↦ hgL x.1, fun x y hxy ↦ hgAdj x.1 y.1 hxy⟩, hP₁⟩,
      ⟨⟨fun y ↦ hgL y.1, fun x y hxy ↦ hgAdj x.1 y.1 hxy⟩, hP₂⟩⟩
  · ext w
    by_cases hw : w ∈ S
    · exact congr_arg Fin.val (congr_fun (congr_arg Prod.fst hEq) ⟨w, hw⟩)
    · exact congr_arg Fin.val (congr_fun (congr_arg Prod.snd hEq) ⟨w, hw⟩)
  · rcases p with ⟨g₁, g₂⟩
    simp only [Finset.mem_product, Finset.mem_filter, mem_properListColorings,
      isProperListColoring_iff] at hp
    rcases hp with ⟨⟨⟨hg₁L, hg₁Adj⟩, hP₁⟩, ⟨⟨hg₂L, hg₂Adj⟩, hP₂⟩⟩
    refine ⟨fun w ↦ if hw : w ∈ S then g₁ ⟨w, hw⟩ else g₂ ⟨w, hw⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_properListColorings, isProperListColoring_iff]
      refine ⟨⟨fun w ↦ ?_, fun u v huv ↦ ?_⟩, ?_, ?_⟩
      · by_cases hw : w ∈ S
        · simp only [hw, ↓reduceDIte]; exact hg₁L ⟨w, hw⟩
        · simp only [hw, ↓reduceDIte]; exact hg₂L ⟨w, hw⟩
      · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp only [hu, ↓reduceDIte, hv]; exact hg₁Adj ⟨u, hu⟩ ⟨v, hv⟩ huv
        · exact False.elim (hv (hS u hu v huv))
        · exact False.elim (hu (hS v hv u huv.symm))
        · simp only [hu, ↓reduceDIte, hv]; exact hg₂Adj ⟨u, hu⟩ ⟨v, hv⟩ huv
      · refine (congr_arg P₁ (funext fun x ↦ ?_)).mpr hP₁
        split_ifs with h
        · rfl
        · exact False.elim (h x.2)
      · refine (congr_arg P₂ (funext fun y ↦ ?_)).mpr hP₂
        split_ifs with h
        · exact False.elim (y.2 h)
        · rfl
    · refine Prod.ext (funext fun x ↦ ?_) (funext fun y ↦ ?_)
      · dsimp; split_ifs with h
        · rfl
        · exact False.elim (h x.2)
      · dsimp; split_ifs with h
        · exact False.elim (y.2 h)
        · rfl

lemma unpinnedMarginal_component_eq {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {q : ℕ} {L : W → Finset (Fin q)}
    (hNe : (properListColorings H L).Nonempty)
    (S : Set W) [DecidablePred (· ∈ S)] (hS : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S)
    {v : W} (hv : v ∈ S) (c : Fin q) :
    unpinnedMarginal H L v c =
      unpinnedMarginal (H.induce S) (fun x ↦ L x.1) ⟨v, hv⟩ c := by
  have hden := card_properListColorings_split L S hS (fun _ ↦ True) (fun _ ↦ True)
  simp only [and_self, Finset.filter_true] at hden
  have hnum := card_properListColorings_split L S hS (fun g₁ ↦ g₁ ⟨v, hv⟩ = c) (fun _ ↦ True)
  simp only [and_true, Finset.filter_true] at hnum
  have hnum' : ((properListColorings H L).filter fun g ↦ g v = c).card =
      ((properListColorings (H.induce S) (fun x ↦ L x.1)).filter
          fun g₁ ↦ g₁ ⟨v, hv⟩ = c).card *
        (properListColorings (H.induce {y : W | y ∉ S}) (fun y ↦ L y.1)).card := by
    simpa using hnum
  have hpos : (0 : ℝ) < (properListColorings (H.induce {y : W | y ∉ S})
      (fun y ↦ L y.1)).card := by
    have hcard : 0 < (properListColorings H L).card := Finset.card_pos.mpr hNe
    rw [hden] at hcard
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hcard)
  rw [unpinnedMarginal, unpinnedMarginal, hnum', hden]
  push_cast
  rw [mul_div_mul_right _ _ hpos.ne']

lemma unpinnedJointMarginal_component_eq {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {q : ℕ} {L : W → Finset (Fin q)}
    (hNe : (properListColorings H L).Nonempty)
    (S : Set W) [DecidablePred (· ∈ S)] (hS : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S)
    {v u : W} (hv : v ∈ S) (hu : u ∈ S) (a c : Fin q) :
    unpinnedJointMarginal H L v u a c =
      unpinnedJointMarginal (H.induce S) (fun x ↦ L x.1) ⟨v, hv⟩ ⟨u, hu⟩ a c := by
  have hden := card_properListColorings_split L S hS (fun _ ↦ True) (fun _ ↦ True)
  simp only [and_self, Finset.filter_true] at hden
  have hnum := card_properListColorings_split L S hS
    (fun g₁ ↦ g₁ ⟨v, hv⟩ = a ∧ g₁ ⟨u, hu⟩ = c) (fun _ ↦ True)
  simp only [and_true, Finset.filter_true] at hnum
  have hnum' : ((properListColorings H L).filter fun g ↦ g v = a ∧ g u = c).card =
      ((properListColorings (H.induce S) (fun x ↦ L x.1)).filter
          fun g₁ ↦ g₁ ⟨v, hv⟩ = a ∧ g₁ ⟨u, hu⟩ = c).card *
        (properListColorings (H.induce {y : W | y ∉ S}) (fun y ↦ L y.1)).card := by
    simpa using hnum
  have hpos : (0 : ℝ) < (properListColorings (H.induce {y : W | y ∉ S})
      (fun y ↦ L y.1)).card := by
    have hcard : 0 < (properListColorings H L).card := Finset.card_pos.mpr hNe
    rw [hden] at hcard
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hcard)
  rw [unpinnedJointMarginal, unpinnedJointMarginal, hnum', hden]
  push_cast
  rw [mul_div_mul_right _ _ hpos.ne']

lemma unpinnedMarginal_cond_disjoint_component {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {q : ℕ} {L : W → Finset (Fin q)}
    (S : Set W) (hS : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S)
    {v u : W} (hv : v ∈ S) (hu : u ∉ S) (a b : Fin q)
    (ha : ∃ g ∈ properListColorings H L, g v = a)
    (hb : ∃ g ∈ properListColorings H L, g v = b) (c : Fin q) :
    listColoringMarginal H L {v} (fun _ ↦ a) u c =
      listColoringMarginal H L {v} (fun _ ↦ b) u c := by
  classical
  have hcond : ∀ x : Fin q, (∃ g ∈ properListColorings H L, g v = x) →
      listColoringMarginal H L {v} (fun _ ↦ x) u c =
        (((properListColorings (H.induce {y : W | y ∉ S}) (fun y ↦ L y.1)).filter
            fun g₂ ↦ g₂ ⟨u, hu⟩ = c).card : ℝ) /
          ((properListColorings (H.induce {y : W | y ∉ S}) (fun y ↦ L y.1)).card : ℝ) := by
    intro x ⟨g₀, hg₀, hg₀x⟩
    have hnum_split := card_properListColorings_split L S hS
      (fun g₁ ↦ g₁ ⟨v, hv⟩ = x) (fun g₂ ↦ g₂ ⟨u, hu⟩ = c)
    have hden_split := card_properListColorings_split L S hS
      (fun g₁ ↦ g₁ ⟨v, hv⟩ = x) (fun _ ↦ True)
    simp only [and_true, Finset.filter_true] at hden_split
    have hnum_eq : ((pinExtensions H L {v} (fun _ ↦ x)).filter fun g ↦ g u = c).card =
        ((properListColorings (H.induce S) (fun y ↦ L y.1)).filter
            fun g₁ ↦ g₁ ⟨v, hv⟩ = x).card *
          ((properListColorings (H.induce {y : W | y ∉ S}) (fun y ↦ L y.1)).filter
            fun g₂ ↦ g₂ ⟨u, hu⟩ = c).card := by
      convert hnum_split using 2
      ext g
      simp [pinExtensions, and_comm, and_left_comm, and_assoc]
    have hden_eq : (pinExtensions H L {v} (fun _ ↦ x)).card =
        ((properListColorings (H.induce S) (fun y ↦ L y.1)).filter
            fun g₁ ↦ g₁ ⟨v, hv⟩ = x).card *
          (properListColorings (H.induce {y : W | y ∉ S}) (fun y ↦ L y.1)).card := by
      convert hden_split using 2
      ext g
      simp [pinExtensions]
    have hpos : (0 : ℝ) < ((properListColorings (H.induce S) (fun y ↦ L y.1)).filter
        fun g₁ ↦ g₁ ⟨v, hv⟩ = x).card := by
      refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun y ↦ g₀ y.1, ?_⟩)
      simp only [mem_properListColorings, isProperListColoring_iff, Finset.mem_filter] at hg₀ ⊢
      exact ⟨⟨fun y ↦ hg₀.1 y.1, fun y z hyz ↦ hg₀.2 y.1 z.1 hyz⟩, hg₀x⟩
    rw [listColoringMarginal, hnum_eq, hden_eq]
    push_cast
    rw [mul_div_mul_left _ _ hpos.ne']
  exact (hcond a ha).trans (hcond b hb).symm

end PinningsAndMarginals

end Papers.arxiv_2610_25391
