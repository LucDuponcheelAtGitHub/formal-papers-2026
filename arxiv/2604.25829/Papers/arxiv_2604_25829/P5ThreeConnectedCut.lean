module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Defs
public import Papers.arxiv_2604_25829.P5Cuts
public import Papers.arxiv_2604_25829.P5SeparatingTriangle
public import Papers.arxiv_2604_25829.P5Triangulations

/-!
# Separating-Triangle Decomposition and Claim 4.5 (`Proposition \ref{3conP_5ind}`)

Formalizes the structural foundation and **Claim 4.5 (`\label{Clm2indP3}`)** of
**Proposition 4.4 (`\label{3conP_5ind}`)** (`main.tex:1067-1103`) under standard Lean axioms:
* `cutCompSet` and `two_components_of_three_cut`: component vertex-set partition of `G \ X` for any
  separating $3$-cut `X` of a finite $3$-connected topologically planar graph.
* `mkInducedP5Absurd`, `mkHasInducedPathThree`, `mkHasInducedPathFour`, and
  `exists_induced_path_between_sets`: induced-path builders and shortest-path extraction inside
  connected vertex subsets.
* `subregions_of_common_neighbor`: facial-region decomposition subdividing component `H₂` at a
  common neighbor `w` of a separating triangle `{x 0, x 1, x 2}` into three subregions `R 0, R 1,
  R 2` via Wagner planarity ($K_5$ minor exclusion + `obs1`/`obs2`).
* **`claim_two_indPathThree_of_card_ge_three` (`Claim \ref{Clm2indP3}`, `main.tex:1079-1101`)**,
  `no_both_components_ge_three`, and `component_eq_one_of_all_three_indPathThree`.

## Main declarations

* `cutCompSet`, `two_components_of_three_cut`, `subregions_of_common_neighbor`.
* `mkInducedP5Absurd`, `mkHasInducedPathThree`, `mkHasInducedPathFour`,
  `exists_induced_path_between_sets`.
* `claim_two_indPathThree_of_card_ge_three`, `no_both_components_ge_three`,
  `component_eq_one_of_all_three_indPathThree`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 1079–1103 (`Claim \ref{Clm2indP3}`): `claim_two_indPathThree_of_card_ge_three`,
  `no_both_components_ge_three`.
* Lines 1110, 1173, 1189: `component_eq_one_of_all_three_indPathThree`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

/-! ### 1. Component Vertex Sets and Induced-Path Builders -/

section ComponentHelpers

variable {V : Type*}

/-- Ambient vertex set in `V` of a connected component `H` of `G.induce Xᶜ`. -/
@[expose] def cutCompSet (G : SimpleGraph V) (X : Set V)
    (H : (G.induce Xᶜ).ConnectedComponent) : Set V :=
  {v : V | ∃ hv : v ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩ = H}

/-- Cardinality of `{x 0, x 1, x 2}` for injective `x : Fin 3 → V`. -/
theorem ncard_eq_three_of_fin3_inj {x : Fin 3 → V} (hx_inj : Function.Injective x)
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2}) : X.ncard = 3 := by
  rw [hX_eq, Set.ncard_insert_of_notMem (by
      simp [hx_inj.ne (by decide : (0 : Fin 3) ≠ 1), hx_inj.ne (by decide : (0 : Fin 3) ≠ 2)]),
    Set.ncard_pair (hx_inj.ne (by decide : (1 : Fin 3) ≠ 2))]

/-- Every component vertex set `cutCompSet G X H` is nonempty. -/
theorem cutCompSet_nonempty (G : SimpleGraph V) (X : Set V)
    (H : (G.induce Xᶜ).ConnectedComponent) : (cutCompSet G X H).Nonempty := by
  obtain ⟨⟨v, hv⟩, hrep⟩ := H.exists_rep
  exact ⟨v, hv, hrep⟩

private lemma walk_induce_subset {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    ∀ {a b : ↥S}, (G.induce S).Walk a b →
      (G.induce T).Reachable ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩
  | _, _, .nil => Reachable.refl _
  | a, _, @Walk.cons _ _ _ c _ hab p' =>
    have hstep : (G.induce T).Adj ⟨a.1, hST a.2⟩ ⟨c.1, hST c.2⟩ :=
      induce_adj.mpr (induce_adj.mp hab)
    hstep.reachable.trans (walk_induce_subset hST p')

/-- Every component vertex set `cutCompSet G X H` induces a connected subgraph of `G`. -/
theorem cutCompSet_connected (G : SimpleGraph V) (X : Set V)
    (H : (G.induce Xᶜ).ConnectedComponent) : (G.induce (cutCompSet G X H)).Connected := by
  obtain ⟨v₀, hv₀, hrep₀⟩ := cutCompSet_nonempty G X H
  refine (connected_iff _).mpr ⟨fun ⟨a, ha, haH⟩ ⟨b, hb, hbH⟩ ↦ ?_, ⟨⟨v₀, hv₀, hrep₀⟩⟩⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (haH.trans hbH.symm)
  have hwalk : ∀ {r s : ↥Xᶜ} (w : (G.induce Xᶜ).Walk r s)
      (hr : (G.induce Xᶜ).connectedComponentMk r = H)
      (hs : (G.induce Xᶜ).connectedComponentMk s = H),
      (G.induce (cutCompSet G X H)).Reachable ⟨r.1, r.2, hr⟩ ⟨s.1, s.2, hs⟩ := by
    intro r s w
    induction w with
    | nil => intro _ _; exact Reachable.refl _
    | @cons x y z hxy w' ih =>
      intro hxH hzH
      have hyH : (G.induce Xᶜ).connectedComponentMk y = H :=
        (ConnectedComponent.sound hxy.reachable.symm).trans hxH
      have hstep : (G.induce (cutCompSet G X H)).Adj ⟨x.1, x.2, hxH⟩ ⟨y.1, y.2, hyH⟩ :=
        induce_adj.mpr (induce_adj.mp hxy)
      exact hstep.reachable.trans (ih hyH hzH)
  exact hwalk p haH hbH

/-- `X` and `cutCompSet G X H` are disjoint. -/
theorem disjoint_cut_cutCompSet (G : SimpleGraph V) (X : Set V)
    (H : (G.induce Xᶜ).ConnectedComponent) : Disjoint X (cutCompSet G X H) :=
  Set.disjoint_left.mpr fun _ hvX ⟨hvc, _⟩ ↦ hvc hvX

/-- Distinct components of `G.induce Xᶜ` have disjoint vertex sets. -/
theorem disjoint_cutCompSet_of_ne {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hne : H₁ ≠ H₂) :
    Disjoint (cutCompSet G X H₁) (cutCompSet G X H₂) :=
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)

/-- Distinct components of `G.induce Xᶜ` have no `G`-edges between them. -/
theorem not_adj_cutCompSet_of_ne {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hne : H₁ ≠ H₂)
    {u v : V} (hu : u ∈ cutCompSet G X H₁) (hv : v ∈ cutCompSet G X H₂) :
    ¬ G.Adj u v := fun hadj ↦ by
  rcases hu with ⟨huc, huH⟩; rcases hv with ⟨hvc, hvH⟩
  have hind : (G.induce Xᶜ).Adj ⟨u, huc⟩ ⟨v, hvc⟩ := induce_adj.mpr hadj
  exact hne (huH.symm.trans ((ConnectedComponent.sound hind.reachable).trans hvH))

/-- Any vertex outside `X` adjacent to a vertex of `cutCompSet G X H` also lies in
`cutCompSet G X H`. -/
theorem mem_cutCompSet_of_adj {G : SimpleGraph V} {X : Set V}
    {H : (G.induce Xᶜ).ConnectedComponent} {u v : V}
    (hu : u ∈ cutCompSet G X H) (hv : v ∈ Xᶜ) (hadj : G.Adj u v) :
    v ∈ cutCompSet G X H := by
  rcases hu with ⟨huc, huH⟩
  have hind : (G.induce Xᶜ).Adj ⟨v, hv⟩ ⟨u, huc⟩ := induce_adj.mpr hadj.symm
  exact ⟨hv, (ConnectedComponent.sound hind.reachable).trans huH⟩

/-- For a separating $3$-cut `X` of a finite $3$-connected topologically planar graph `G` and a
component `H₁` of `G \ X`, there is a unique other component `H₂ ≠ H₁`, `V = X ⊔ H₁ ⊔ H₂`, and
`3 + (cutCompSet G X H₁).ncard + (cutCompSet G X H₂).ncard = Nat.card V`. -/
theorem two_components_of_three_cut [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3) {X : Set V}
    (hX : X.ncard = 3) (hnc : ¬ (G.induce Xᶜ).Connected)
    (H₁ : (G.induce Xᶜ).ConnectedComponent) :
    ∃ H₂ : (G.induce Xᶜ).ConnectedComponent,
      H₂ ≠ H₁ ∧
      (∀ H : (G.induce Xᶜ).ConnectedComponent, H = H₁ ∨ H = H₂) ∧
      (∀ v : V, v ∈ X ∨ v ∈ cutCompSet G X H₁ ∨ v ∈ cutCompSet G X H₂) ∧
      3 + (cutCompSet G X H₁).ncard + (cutCompSet G X H₂).ncard = Nat.card V := by
  classical
  have htwo := obs2_ncard_components_eq_two_of_planar_cut hpl h3 (by decide) hX hnc
  obtain ⟨u₀, hu₀c, _⟩ := cutCompSet_nonempty G X H₁
  have hnp : ¬ (G.induce Xᶜ).Preconnected := fun hp ↦ hnc ((connected_iff _).mpr ⟨hp, ⟨⟨u₀, hu₀c⟩⟩⟩)
  simp only [Preconnected, not_forall] at hnp
  obtain ⟨a₀, b₀, hnr⟩ := hnp
  obtain ⟨H₂, hH₂⟩ : ∃ H₂ : (G.induce Xᶜ).ConnectedComponent, H₂ ≠ H₁ := by
    by_cases ha : (G.induce Xᶜ).connectedComponentMk a₀ = H₁
    · exact ⟨(G.induce Xᶜ).connectedComponentMk b₀,
        fun hb ↦ hnr (ConnectedComponent.exact (ha.trans hb.symm))⟩
    · exact ⟨(G.induce Xᶜ).connectedComponentMk a₀, ha⟩
  have hall_cc : ∀ H : (G.induce Xᶜ).ConnectedComponent, H = H₁ ∨ H = H₂ := fun H ↦ by
    by_contra hnot
    push Not at hnot
    let f3 : Fin 3 → (G.induce Xᶜ).ConnectedComponent
      | ⟨0, _⟩ => H₁
      | ⟨1, _⟩ => H₂
      | ⟨_ + 2, _⟩ => H
    have hinj : Function.Injective f3 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [f3] at hij
      all_goals first | rfl | exact False.elim (hH₂ hij.symm) | exact False.elim (hH₂ hij) |
        exact False.elim (hnot.1 hij.symm) | exact False.elim (hnot.1 hij) |
        exact False.elim (hnot.2 hij.symm) | exact False.elim (hnot.2 hij)
    have hge3 : 3 ≤ Nat.card (G.induce Xᶜ).ConnectedComponent := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f3 hinj
    omega
  have hpart : ∀ v : V, v ∈ X ∨ v ∈ cutCompSet G X H₁ ∨ v ∈ cutCompSet G X H₂ := fun v ↦ by
    by_cases hvX : v ∈ X
    · exact Or.inl hvX
    · rcases hall_cc ((G.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩) with h1 | h2
      · exact Or.inr (Or.inl ⟨hvX, h1⟩)
      · exact Or.inr (Or.inr ⟨hvX, h2⟩)
  have huniv : X ∪ cutCompSet G X H₁ ∪ cutCompSet G X H₂ = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases hpart v with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd1 : Disjoint X (cutCompSet G X H₁) := disjoint_cut_cutCompSet G X H₁
  have hd2 : Disjoint (X ∪ cutCompSet G X H₁) (cutCompSet G X H₂) :=
    Set.disjoint_union_left.mpr ⟨disjoint_cut_cutCompSet G X H₂, disjoint_cutCompSet_of_ne hH₂.symm⟩
  have hsum : (X ∪ cutCompSet G X H₁ ∪ cutCompSet G X H₂).ncard = Nat.card V := by
    rw [huniv, Set.ncard_univ]
  rw [Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _), hX] at hsum
  exact ⟨H₂, hH₂, hall_cc, hpart, hsum⟩

/-- Explicit contradiction from `5` vertices forming an induced $P_5$ in `G`. -/
theorem mkInducedP5Absurd {G : SimpleGraph V} (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne04 : v₀ ≠ v₄)
    (hne13 : v₁ ≠ v₃) (hne14 : v₁ ≠ v₄) (hne24 : v₂ ≠ v₄)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn04 : ¬ G.Adj v₀ v₄)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) : False := by
  let f : Fin 5 → V
    | ⟨0, _⟩ => v₀ | ⟨1, _⟩ => v₁ | ⟨2, _⟩ => v₂ | ⟨3, _⟩ => v₃ | ⟨_ + 4, _⟩ => v₄
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [f] at hab
    all_goals first | rfl | exact False.elim (h01.ne hab) | exact False.elim (h01.ne hab.symm) |
      exact False.elim (h12.ne hab) | exact False.elim (h12.ne hab.symm) |
      exact False.elim (h23.ne hab) | exact False.elim (h23.ne hab.symm) |
      exact False.elim (h34.ne hab) | exact False.elim (h34.ne hab.symm) |
      exact False.elim (hne02 hab) | exact False.elim (hne02 hab.symm) |
      exact False.elim (hne03 hab) | exact False.elim (hne03 hab.symm) |
      exact False.elim (hne04 hab) | exact False.elim (hne04 hab.symm) |
      exact False.elim (hne13 hab) | exact False.elim (hne13 hab.symm) |
      exact False.elim (hne14 hab) | exact False.elim (hne14 hab.symm) |
      exact False.elim (hne24 hab) | exact False.elim (hne24 hab.symm)
  refine hfree ⟨⟨⟨f, hfinj⟩, @fun a b ↦ ?_⟩⟩
  fin_cases a <;> fin_cases b <;> dsimp only [f]
  all_goals first
    | exact iff_of_false (G.loopless.irrefl _) (by decide)
    | exact iff_of_true h01 (by decide) | exact iff_of_true h01.symm (by decide)
    | exact iff_of_true h12 (by decide) | exact iff_of_true h12.symm (by decide)
    | exact iff_of_true h23 (by decide) | exact iff_of_true h23.symm (by decide)
    | exact iff_of_true h34 (by decide) | exact iff_of_true h34.symm (by decide)
    | exact iff_of_false hn02 (by decide) | exact iff_of_false (fun h ↦ hn02 h.symm) (by decide)
    | exact iff_of_false hn03 (by decide) | exact iff_of_false (fun h ↦ hn03 h.symm) (by decide)
    | exact iff_of_false hn04 (by decide) | exact iff_of_false (fun h ↦ hn04 h.symm) (by decide)
    | exact iff_of_false hn13 (by decide) | exact iff_of_false (fun h ↦ hn13 h.symm) (by decide)
    | exact iff_of_false hn14 (by decide) | exact iff_of_false (fun h ↦ hn14 h.symm) (by decide)
    | exact iff_of_false hn24 (by decide) | exact iff_of_false (fun h ↦ hn24 h.symm) (by decide)

/-- Unpacks `HasInducedPathInto G X v H 3` into explicit vertices `a, b ∈ cutCompSet G X H` with
`v - a - b` induced (`G.Adj v a`, `G.Adj a b`, `v ≠ b`, `¬ G.Adj v b`). -/
theorem unpack_indPathThree {G : SimpleGraph V} {X : Set V} {v : V}
    {H : (G.induce Xᶜ).ConnectedComponent} (hp : HasInducedPathInto G X v H 3) :
    ∃ a b : V, a ∈ cutCompSet G X H ∧ b ∈ cutCompSet G X H ∧
      G.Adj v a ∧ G.Adj a b ∧ v ≠ b ∧ ¬ G.Adj v b := by
  obtain ⟨hpos, f, hf0, hfc⟩ := hasInducedPathInto_iff.mp hp
  have h0_eq : (⟨0, hpos⟩ : Fin 3) = 0 := rfl
  rw [h0_eq] at hf0
  refine ⟨f 1, f 2, hfc 1 (by decide), hfc 2 (by decide),
    hf0 ▸ f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide),
    hf0 ▸ f.injective.ne (by decide),
    hf0 ▸ fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)⟩

/-- Builds `HasInducedPathInto G X v H 3` from `v - a - b` with `a, b ∈ cutCompSet G X H` and
`¬ G.Adj v b`. -/
theorem mkHasInducedPathThree {G : SimpleGraph V} {X : Set V} {v : V} (hvX : v ∈ X)
    {H : (G.induce Xᶜ).ConnectedComponent} {a b : V}
    (ha : a ∈ cutCompSet G X H) (hb : b ∈ cutCompSet G X H)
    (hva : G.Adj v a) (hab : G.Adj a b) (hnvb : ¬ G.Adj v b) :
    HasInducedPathInto G X v H 3 := by
  let f : Fin 3 → V | ⟨0, _⟩ => v | ⟨1, _⟩ => a | ⟨_ + 2, _⟩ => b
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
    all_goals first | rfl | (subst hij; exact False.elim (ha.1 hvX)) |
      (subst hij; exact False.elim (hb.1 hvX)) | exact False.elim (hab.ne hij) |
      exact False.elim (hab.ne hij.symm)
  refine hasInducedPathInto_iff.mpr ⟨by decide, ⟨⟨f, hfinj⟩, @fun i j ↦ ?_⟩, rfl, fun i hi ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp only [f]
    all_goals first | exact iff_of_false (G.loopless.irrefl _) (by decide) |
      exact iff_of_true hva (by decide) | exact iff_of_true hva.symm (by decide) |
      exact iff_of_true hab (by decide) | exact iff_of_true hab.symm (by decide) |
      exact iff_of_false hnvb (by decide) | exact iff_of_false (fun h ↦ hnvb h.symm) (by decide)
  · fin_cases i <;> dsimp only [f]
    · exact ((by decide : ¬ (0 < 0)) hi).elim
    · exact ha
    · exact hb

/-- Builds `HasInducedPathInto G X v H 4` from `v - a - b - c` with `a, b, c ∈ cutCompSet G X H`. -/
theorem mkHasInducedPathFour {G : SimpleGraph V} {X : Set V} {v : V} (hvX : v ∈ X)
    {H : (G.induce Xᶜ).ConnectedComponent} {a b c : V}
    (ha : a ∈ cutCompSet G X H) (hb : b ∈ cutCompSet G X H) (hc : c ∈ cutCompSet G X H)
    (hva : G.Adj v a) (hab : G.Adj a b) (hbc : G.Adj b c) (hac_ne : a ≠ c)
    (hnvb : ¬ G.Adj v b) (hnvc : ¬ G.Adj v c) (hnac : ¬ G.Adj a c) :
    HasInducedPathInto G X v H 4 := by
  let f : Fin 4 → V | ⟨0, _⟩ => v | ⟨1, _⟩ => a | ⟨2, _⟩ => b | ⟨_ + 3, _⟩ => c
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
    all_goals first | rfl | (subst hij; exact False.elim (ha.1 hvX)) |
      (subst hij; exact False.elim (hb.1 hvX)) | (subst hij; exact False.elim (hc.1 hvX)) |
      exact False.elim (hab.ne hij) | exact False.elim (hab.ne hij.symm) |
      exact False.elim (hbc.ne hij) | exact False.elim (hbc.ne hij.symm) |
      exact False.elim (hac_ne hij) | exact False.elim (hac_ne hij.symm)
  refine hasInducedPathInto_iff.mpr ⟨by decide, ⟨⟨f, hfinj⟩, @fun i j ↦ ?_⟩, rfl, fun i hi ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp only [f]
    all_goals first | exact iff_of_false (G.loopless.irrefl _) (by decide) |
      exact iff_of_true hva (by decide) | exact iff_of_true hva.symm (by decide) |
      exact iff_of_true hab (by decide) | exact iff_of_true hab.symm (by decide) |
      exact iff_of_true hbc (by decide) | exact iff_of_true hbc.symm (by decide) |
      exact iff_of_false hnvb (by decide) | exact iff_of_false (fun h ↦ hnvb h.symm) (by decide) |
      exact iff_of_false hnvc (by decide) | exact iff_of_false (fun h ↦ hnvc h.symm) (by decide) |
      exact iff_of_false hnac (by decide) | exact iff_of_false (fun h ↦ hnac h.symm) (by decide)
  · fin_cases i <;> dsimp only [f]
    · exact ((by decide : ¬ (0 < 0)) hi).elim
    · exact ha
    · exact hb
    · exact hc

private lemma walk_split_at {W : Type*} {M : SimpleGraph W} :
    ∀ {a b : W} (p : M.Walk a b) (k : ℕ), k ≤ p.length →
      ∃ (z : W) (qp : M.Walk a z) (qs : M.Walk z b),
        z = p.getVert k ∧ qp.length = k ∧ qp.length + qs.length = p.length
  | a, _, .nil, 0, _ => ⟨a, .nil, .nil, rfl, rfl, rfl⟩
  | a, b, .cons hab p', 0, _ => ⟨a, .nil, .cons hab p', rfl, rfl, Nat.zero_add _⟩
  | a, b, .cons hab p', k + 1, hk => by
    obtain ⟨z, qp, qs, hz, hqp, hsum⟩ := walk_split_at p' k (Nat.le_of_succ_le_succ hk)
    exact ⟨z, .cons hab qp, qs, hz.trans (Walk.getVert_cons_succ p' hab).symm,
      by simp [hqp], by simp [Walk.length_cons]; omega⟩

/-- Shortest-walk induced path inside a connected vertex set `S` between nonempty disjoint subsets
`A ⊆ S` and `B ⊆ S`. -/
theorem exists_induced_path_between_sets {G : SimpleGraph V} {S A B : Set V}
    (hconn : (G.induce S).Connected) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (p : pathGraph (d + 1) ↪g G),
      p ⟨0, Nat.succ_pos d⟩ ∈ A ∧
      p ⟨d, Nat.lt_succ_self d⟩ ∈ B ∧
      (∀ i : Fin (d + 1), p i ∈ S) ∧
      (∀ i : Fin (d + 1), 0 < i.1 → i.1 < d → p i ∉ A ∧ p i ∉ B) ∧
      (∀ a ∈ A, ∀ i : Fin (d + 1), 2 ≤ i.1 → ¬ G.Adj a (p i)) ∧
      (∀ b ∈ B, ∀ i : Fin (d + 1), i.1 + 2 ≤ d → ¬ G.Adj (p i) b) := by
  classical
  let P_len : ℕ → Prop := fun n ↦
    ∃ (u v : ↥S), u.1 ∈ A ∧ v.1 ∈ B ∧ ∃ w : (G.induce S).Walk u v, w.length = n
  have hex : ∃ n, P_len n := by
    obtain ⟨a, ha⟩ := hAne; obtain ⟨b, hb⟩ := hBne
    obtain ⟨w⟩ := hconn.preconnected ⟨a, hAS ha⟩ ⟨b, hBS hb⟩
    exact ⟨w.length, ⟨a, hAS ha⟩, ⟨b, hBS hb⟩, ha, hb, w, rfl⟩
  let d := Nat.find hex
  obtain ⟨u, v, huA, hvB, w, hwlen⟩ := Nat.find_spec hex
  change w.length = d at hwlen
  have hmin : ∀ {u' v' : ↥S}, u'.1 ∈ A → v'.1 ∈ B → ∀ w' : (G.induce S).Walk u' v',
      d ≤ w'.length := fun hu' hv' w' ↦ Nat.find_min' hex ⟨_, _, hu', hv', w', rfl⟩
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have huv : u = v := Walk.eq_of_length_eq_zero (hwlen.trans hd0)
    exact Set.disjoint_left.mp hdisj huA (huv ▸ hvB)
  let f : Fin (d + 1) → V := fun i ↦ (w.getVert i.1).1
  have hfS : ∀ i : Fin (d + 1), f i ∈ S := fun i ↦ (w.getVert i.1).2
  have hf0 : f ⟨0, Nat.succ_pos d⟩ ∈ A := by
    change (w.getVert 0).1 ∈ A; rw [Walk.getVert_zero]; exact huA
  have hfd : f ⟨d, Nat.lt_succ_self d⟩ ∈ B := by
    change (w.getVert d).1 ∈ B; rw [← hwlen, Walk.getVert_length]; exact hvB
  have hno_eq : ∀ {i j : Fin (d + 1)}, i.1 < j.1 → f i ≠ f j := fun {i j} hij heq ↦ by
    obtain ⟨z₁, qp₁, _, hz₁, hlen₁, _⟩ := walk_split_at w i.1 (by omega)
    obtain ⟨z₂, _, qs₂, hz₂, hlen₂, hsum₂⟩ := walk_split_at w j.1 (by omega)
    have hzeq : z₁ = z₂ := Subtype.ext (congrArg Subtype.val hz₁ |>.trans (heq.trans
      (congrArg Subtype.val hz₂).symm))
    let w' : (G.induce S).Walk u v := qp₁.append (hzeq ▸ qs₂)
    have hlt : w'.length < d := by
      have : (hzeq ▸ qs₂ : (G.induce S).Walk z₁ v).length = qs₂.length := by subst hzeq; rfl
      rw [Walk.length_append, this]; omega
    exact Nat.not_lt.mpr (hmin huA hvB w') hlt
  have hno_chord : ∀ {i j : Fin (d + 1)}, i.1 + 1 < j.1 → ¬ G.Adj (f i) (f j) :=
    fun {i j} hij hadj ↦ by
      obtain ⟨z₁, qp₁, _, hz₁, hlen₁, _⟩ := walk_split_at w i.1 (by omega)
      obtain ⟨z₂, _, qs₂, hz₂, hlen₂, hsum₂⟩ := walk_split_at w j.1 (by omega)
      have hind : (G.induce S).Adj z₁ z₂ := induce_adj.mpr (by rw [hz₁, hz₂]; exact hadj)
      let w' : (G.induce S).Walk u v := qp₁.append (.cons hind qs₂)
      have hlt : w'.length < d := by rw [Walk.length_append, Walk.length_cons]; omega
      exact Nat.not_lt.mpr (hmin huA hvB w') hlt
  have hfinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hno_eq hlt hij
    · exact hno_eq hgt hij.symm
  let emb : pathGraph (d + 1) ↪g G :=
    { toFun := f
      inj' := hfinj
      map_rel_iff' := @fun i j ↦ by
        rw [pathGraph_adj]
        change G.Adj (f i) (f j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
        constructor
        · intro hadj
          by_contra hnot
          push Not at hnot
          have hne : i.1 ≠ j.1 := fun h ↦ G.loopless.irrefl _ (Fin.ext h ▸ hadj)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hno_chord (by omega) hadj
          · exact hno_chord (by omega) hadj.symm
        · rintro (h1 | h2)
          · have hadj := w.adj_getVert_succ (i := i.1) (by omega)
            have hj : w.getVert (i.1 + 1) = w.getVert j.1 := congrArg w.getVert h1
            exact induce_adj.mp (hj ▸ hadj)
          · have hadj := w.adj_getVert_succ (i := j.1) (by omega)
            have hi : w.getVert (j.1 + 1) = w.getVert i.1 := congrArg w.getVert h2
            exact (induce_adj.mp (hi ▸ hadj)).symm }
  refine ⟨d, hd1, emb, hf0, hfd, hfS, fun i hi0 hid ↦ ⟨fun hiA ↦ ?_, fun hiB ↦ ?_⟩,
    fun a ha i hi2 hadj ↦ ?_, fun b hb i hi2 hadj ↦ ?_⟩
  · obtain ⟨z, qp, qs, hz, hqp, hsum⟩ := walk_split_at w i.1 (by omega)
    exact Nat.not_lt.mpr (hmin (hz.symm ▸ hiA) hvB qs) (by omega)
  · obtain ⟨z, qp, _, hz, hqp, _⟩ := walk_split_at w i.1 (by omega)
    exact Nat.not_lt.mpr (hmin huA (hz.symm ▸ hiB) qp) (by omega)
  · obtain ⟨z, qp, qs, hz, hqp, hsum⟩ := walk_split_at w i.1 (by omega)
    have hind : (G.induce S).Adj ⟨a, hAS ha⟩ z := induce_adj.mpr (by rw [hz]; exact hadj)
    exact Nat.not_lt.mpr (hmin ha hvB (.cons hind qs)) (by rw [Walk.length_cons]; omega)
  · obtain ⟨z, qp, _, hz, hqp, _⟩ := walk_split_at w i.1 (by omega)
    have hind : (G.induce S).Adj z ⟨b, hBS hb⟩ := induce_adj.mpr (by rw [hz]; exact hadj)
    exact Nat.not_lt.mpr (hmin huA hb (qp.append (.cons hind .nil)))
      (by rw [Walk.length_append, Walk.length_cons, Walk.length_nil]; omega)

end ComponentHelpers

/-! ### 2. Common-Neighbor Triangle Subdivision (`subregions_of_common_neighbor`) -/

section CommonNeighborSubregions

/-- Given a separating triangle `X = {x 0, x 1, x 2}` of a finite $3$-connected topologically
planar graph `G` with components `H₁ ≠ H₂` and a common neighbor `w ∈ cutCompSet G X H₂` of all
three vertices of `X`, `cutCompSet G X H₂ \ {w}` partitions into three subregions `R 0, R 1, R 2`
bounded by `Y i = {x i, x (i + 1), w}`. -/
theorem subregions_of_common_neighbor {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    {x : Fin 3 → V} (hx_inj : Function.Injective x)
    (hx_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x i) (x j))
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2})
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₂ ≠ H₁)
    (hpartX : ∀ v : V, v ∈ X ∨ v ∈ cutCompSet G X H₁ ∨ v ∈ cutCompSet G X H₂)
    {w : V} (hw : w ∈ cutCompSet G X H₂) (hxw : ∀ i : Fin 3, G.Adj (x i) w) :
    ∃ R : Fin 3 → Set V,
      (∀ i, R i ⊆ cutCompSet G X H₂ \ {w}) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      R 0 ∪ R 1 ∪ R 2 = cutCompSet G X H₂ \ {w} ∧
      (cutCompSet G X H₂).ncard = 1 + (R 0).ncard + (R 1).ncard + (R 2).ncard ∧
      (∀ i, ∀ u ∈ R i, ¬ G.Adj (x (i + 2)) u) ∧
      (∀ i j, i ≠ j → ∀ u ∈ R i, ∀ v ∈ R j, ¬ G.Adj u v) ∧
      ∀ i : Fin 3, (R i).Nonempty →
        let Y : Set V := {x i, x (i + 1), w}
        Y.ncard = 3 ∧
        ¬ (G.induce Yᶜ).Connected ∧
        ∃ F₁ F₂ : (G.induce Yᶜ).ConnectedComponent,
          F₁ ≠ F₂ ∧
          cutCompSet G Y F₁ = R i ∧
          cutCompSet G Y F₂ = (Set.univ \ Y) \ R i := by
  classical
  have hX3 : X.ncard = 3 := ncard_eq_three_of_fin3_inj hx_inj hX_eq
  have hx_in_X : ∀ i : Fin 3, x i ∈ X := fun i ↦ by rw [hX_eq]; fin_cases i <;> simp
  have hw_ne_x : ∀ i : Fin 3, w ≠ x i := fun i h ↦ hw.1 (h ▸ hx_in_X i)
  let S : Set V := cutCompSet G X H₂ \ {w}
  let kSet (K : (G.induce S).ConnectedComponent) : Set V :=
    {v : V | ∃ hv : v ∈ S, (G.induce S).connectedComponentMk ⟨v, hv⟩ = K}
  have hk_ne : ∀ K, (kSet K).Nonempty := fun K ↦ by
    obtain ⟨⟨v, hv⟩, hrep⟩ := K.exists_rep; exact ⟨v, hv, hrep⟩
  have hk_conn : ∀ K, (G.induce (kSet K)).Connected := fun K ↦ by
    obtain ⟨v₀, hv₀, hrep₀⟩ := hk_ne K
    refine (connected_iff _).mpr ⟨fun ⟨a, ha, haK⟩ ⟨b, hb, hbK⟩ ↦ ?_, ⟨⟨v₀, hv₀, hrep₀⟩⟩⟩
    obtain ⟨p⟩ := ConnectedComponent.exact (haK.trans hbK.symm)
    have hwalk : ∀ {r s : ↥S} (q : (G.induce S).Walk r s)
        (hr : (G.induce S).connectedComponentMk r = K)
        (hs : (G.induce S).connectedComponentMk s = K),
        (G.induce (kSet K)).Reachable ⟨r.1, r.2, hr⟩ ⟨s.1, s.2, hs⟩ := by
      intro r s q
      induction q with
      | nil => intro _ _; exact Reachable.refl _
      | @cons p₁ p₂ p₃ hp₁₂ q' ih =>
        intro hr hs
        have hp₂ : (G.induce S).connectedComponentMk p₂ = K :=
          (ConnectedComponent.sound hp₁₂.reachable.symm).trans hr
        have hstep : (G.induce (kSet K)).Adj ⟨p₁.1, p₁.2, hr⟩ ⟨p₂.1, p₂.2, hp₂⟩ :=
          induce_adj.mpr (induce_adj.mp hp₁₂)
        exact hstep.reachable.trans (ih hp₂ hs)
    exact hwalk p haK hbK
  have hk_no_out_S : ∀ {K} {u v : V}, u ∈ kSet K → v ∈ S → G.Adj u v → v ∈ kSet K :=
    fun ⟨huS, huK⟩ hvS hadj ↦ ⟨hvS,
      (ConnectedComponent.sound (induce_adj.mpr hadj.symm).reachable).trans huK⟩
  have hk_adj_w : ∀ K, ∃ u ∈ kSet K, G.Adj w u := fun K ↦ by
    by_contra hnow
    push Not at hnow
    obtain ⟨u₀, hu₀S, hu₀K⟩ := hk_ne K
    obtain ⟨p⟩ := (cutCompSet_connected G X H₂).preconnected ⟨u₀, hu₀S.1⟩ ⟨w, hw⟩
    have hstay : ∀ {a b : ↥(cutCompSet G X H₂)} (q : (G.induce (cutCompSet G X H₂)).Walk a b),
        a.1 ∈ kSet K → b.1 ∈ kSet K := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons p₁ p₂ p₃ hp₁₂ q' ih =>
        intro hp₁K
        have hadj : G.Adj p₁.1 p₂.1 := induce_adj.mp hp₁₂
        have hp₂_ne_w : p₂.1 ≠ w := fun heq ↦ hnow p₁.1 hp₁K (heq ▸ hadj.symm)
        exact ih (hk_no_out_S hp₁K ⟨p₂.2, hp₂_ne_w⟩ hadj)
    have hwK : w ∈ kSet K := hstay p ⟨hu₀S, hu₀K⟩
    exact hwK.1.2 rfl
  have hk_misses_some : ∀ K, ∃ i : Fin 3, ∀ u ∈ kSet K, ¬ G.Adj (x (i + 2)) u := fun K ↦ by
    by_contra hall_adj
    push Not at hall_adj
    have hex0 := hall_adj 1
    have hex1 := hall_adj 2
    have hex2 := hall_adj 0
    obtain ⟨uw, huwK, hwuw⟩ := hk_adj_w K
    let B5 : Fin 5 → Set V
      | ⟨0, _⟩ => {x 0}
      | ⟨1, _⟩ => {x 1}
      | ⟨2, _⟩ => {x 2}
      | ⟨3, _⟩ => {w}
      | ⟨_ + 4, _⟩ => kSet K
    have hsing_c : ∀ v : V, (G.induce ({v} : Set V)).Connected := fun v ↦
      (connected_iff _).mpr ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
        rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact Reachable.refl _,
        ⟨⟨v, rfl⟩⟩⟩
    refine not_k5_branch_sets hpl B5 ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> dsimp only [B5]
      exacts [⟨x 0, rfl⟩, ⟨x 1, rfl⟩, ⟨x 2, rfl⟩, ⟨w, rfl⟩, hk_ne K]
    · intro i; fin_cases i <;> dsimp only [B5]
      exacts [hsing_c _, hsing_c _, hsing_c _, hsing_c _, hk_conn K]
    · intro i j hij; rw [Set.disjoint_left]; intro z hzi hzj
      fin_cases i <;> fin_cases j <;> dsimp only [B5] at hzi hzj
      all_goals first
        | exact hij rfl
        | (rw [Set.mem_singleton_iff] at hzi hzj;
           exact hx_inj.ne (by decide) (hzi.symm.trans hzj))
        | (rw [Set.mem_singleton_iff] at hzi hzj; exact hw_ne_x _ (hzj.symm.trans hzi))
        | (rw [Set.mem_singleton_iff] at hzi hzj; exact hw_ne_x _ (hzi.symm.trans hzj))
        | (rw [Set.mem_singleton_iff] at hzi; subst hzi; exact hzj.1.1.1 (hx_in_X _))
        | (rw [Set.mem_singleton_iff] at hzj; subst hzj; exact hzi.1.1.1 (hx_in_X _))
        | (rw [Set.mem_singleton_iff] at hzi; subst hzi; exact hzj.1.2 rfl)
        | (rw [Set.mem_singleton_iff] at hzj; subst hzj; exact hzi.1.2 rfl)
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact ((by decide : ¬ (_ < _)) hij).elim
        | (dsimp only [B5]; exact ⟨_, rfl, _, rfl, hx_tri _ _ (by decide)⟩)
        | (dsimp only [B5]; exact ⟨_, rfl, _, rfl, hxw _⟩)
        | (dsimp only [B5];
           first
             | (obtain ⟨u, hu, ha⟩ := hex0; exact ⟨x 0, rfl, u, hu, ha⟩)
             | (obtain ⟨u, hu, ha⟩ := hex1; exact ⟨x 1, rfl, u, hu, ha⟩)
             | (obtain ⟨u, hu, ha⟩ := hex2; exact ⟨x 2, rfl, u, hu, ha⟩)
             | exact ⟨w, rfl, uw, huwK, hwuw⟩)
  let Y (i : Fin 3) : Set V := {x i, x (i + 1), w}
  have hY3 : ∀ i : Fin 3, (Y i).ncard = 3 := fun i ↦ by
    have h01 : x i ≠ x (i + 1) := hx_inj.ne (by fin_cases i <;> decide)
    rw [Set.ncard_insert_of_notMem (by simp [h01, (hw_ne_x i).symm]),
      Set.ncard_pair (hw_ne_x (i + 1)).symm]
  have hx2_not_Y : ∀ i : Fin 3, x (i + 2) ∈ (Y i)ᶜ := fun i h ↦ by
    simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h1 | h2 | h3
    · exact hx_inj.ne (by fin_cases i <;> decide) h1
    · exact hx_inj.ne (by fin_cases i <;> decide) h2
    · exact hw_ne_x (i + 2) h3.symm
  have hk_closed_Yc : ∀ {K} {i : Fin 3}, (∀ u ∈ kSet K, ¬ G.Adj (x (i + 2)) u) →
      ∀ {u v : V}, u ∈ kSet K → v ∈ (Y i)ᶜ → G.Adj u v → v ∈ kSet K := by
    intro K i hmiss u v huK hvYc hadj
    rcases hpartX v with hvX | hvH1 | hvH2
    · rw [hX_eq] at hvX
      have hidx : ∃ r : Fin 3, v = x r := by
        rcases hvX with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      obtain ⟨r, rfl⟩ := hidx
      have hr : r = i ∨ r = i + 1 ∨ r = i + 2 := by fin_cases i <;> fin_cases r <;> decide
      rcases hr with rfl | rfl | rfl
      · exact (hvYc (by simp [Y])).elim
      · exact (hvYc (by simp [Y])).elim
      · exact (hmiss u huK hadj.symm).elim
    · exact (not_adj_cutCompSet_of_ne hH huK.1.1 hvH1 hadj).elim
    · have hvw : v ≠ w := fun heq ↦ hvYc (by simp [Y, heq])
      exact hk_no_out_S huK ⟨hvH2, hvw⟩ hadj
  have hk_cut_Y : ∀ {K} {i : Fin 3}, (∀ u ∈ kSet K, ¬ G.Adj (x (i + 2)) u) →
      ¬ (G.induce (Y i)ᶜ).Connected ∧
      ∃ F_K : (G.induce (Y i)ᶜ).ConnectedComponent, cutCompSet G (Y i) F_K = kSet K := by
    intro K i hmiss
    obtain ⟨u₀, hu₀K⟩ := hk_ne K
    have hk_sub_Yc : kSet K ⊆ (Y i)ᶜ := fun z hzK hzY ↦ by
      rcases hzY with rfl | rfl | rfl
      · exact hzK.1.1.1 (hx_in_X i)
      · exact hzK.1.1.1 (hx_in_X (i + 1))
      · exact hzK.1.2 rfl
    have hstay_Yc : ∀ {a b : ↥(Y i)ᶜ} (p : (G.induce (Y i)ᶜ).Walk a b),
        a.1 ∈ kSet K → b.1 ∈ kSet K := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons p₁ p₂ p₃ hp₁₂ p' ih =>
        intro hp₁K
        exact ih (hk_closed_Yc hmiss hp₁K p₂.2 (induce_adj.mp hp₁₂))
    let F_K := (G.induce (Y i)ᶜ).connectedComponentMk ⟨u₀, hk_sub_Yc hu₀K⟩
    have hcut_eq : cutCompSet G (Y i) F_K = kSet K := by
      ext z
      constructor
      · rintro ⟨hzYc, hzF⟩
        obtain ⟨p⟩ := ConnectedComponent.exact hzF.symm
        exact hstay_Yc p hu₀K
      · intro hzK
        refine ⟨hk_sub_Yc hzK, ?_⟩
        obtain ⟨p⟩ := (hk_conn K).preconnected ⟨z, hzK⟩ ⟨u₀, hu₀K⟩
        exact ConnectedComponent.sound (walk_induce_subset hk_sub_Yc p)
    have hncY : ¬ (G.induce (Y i)ᶜ).Connected := fun hconn ↦ by
      obtain ⟨p⟩ := hconn.preconnected ⟨u₀, hk_sub_Yc hu₀K⟩ ⟨x (i + 2), hx2_not_Y i⟩
      have hxK : x (i + 2) ∈ kSet K := hstay_Yc p hu₀K
      exact hxK.1.1.1 (hx_in_X (i + 2))
    exact ⟨hncY, F_K, hcut_eq⟩
  have hk_unique_i : ∀ {K} {i j : Fin 3},
      (∀ u ∈ kSet K, ¬ G.Adj (x (i + 2)) u) →
      (∀ u ∈ kSet K, ¬ G.Adj (x (j + 2)) u) → i = j := by
    intro K i j hmi hmj
    by_contra hij
    obtain ⟨hncY, F_K, hFK⟩ := hk_cut_Y hmi
    have hj_in_Yi : x (j + 2) ∈ Y i := by
      have hcases : j + 2 = i ∨ j + 2 = i + 1 := by
        fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
      rcases hcases with h | h <;> simp [Y, h]
    obtain ⟨z, hzF, hadj⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) (hY3 i) hncY F_K
      hj_in_Yi
    have hzK : z.1 ∈ kSet K := hFK ▸ ⟨z.2, hzF⟩
    exact hmj z.1 hzK hadj
  have hk_unique_K : ∀ {K₁ K₂} {i : Fin 3},
      (∀ u ∈ kSet K₁, ¬ G.Adj (x (i + 2)) u) →
      (∀ u ∈ kSet K₂, ¬ G.Adj (x (i + 2)) u) → K₁ = K₂ := by
    intro K₁ K₂ i hm1 hm2
    by_contra hneK
    obtain ⟨hncY, F₁, hF₁⟩ := hk_cut_Y hm1
    obtain ⟨_, F₂, hF₂⟩ := hk_cut_Y hm2
    let F₃ := (G.induce (Y i)ᶜ).connectedComponentMk ⟨x (i + 2), hx2_not_Y i⟩
    have hF12 : F₁ ≠ F₂ := fun h ↦ by
      obtain ⟨u, hu1⟩ := hk_ne K₁
      have hu2 : u ∈ kSet K₂ := hF₂ ▸ h ▸ hF₁.symm ▸ hu1
      exact hneK (hu1.2.symm.trans hu2.2)
    have hF13 : F₁ ≠ F₃ := fun h ↦ by
      have hxK1 : x (i + 2) ∈ kSet K₁ := hF₁ ▸ ⟨hx2_not_Y i, h.symm⟩
      exact hxK1.1.1.1 (hx_in_X (i + 2))
    have hF23 : F₂ ≠ F₃ := fun h ↦ by
      have hxK2 : x (i + 2) ∈ kSet K₂ := hF₂ ▸ ⟨hx2_not_Y i, h.symm⟩
      exact hxK2.1.1.1 (hx_in_X (i + 2))
    have htwo := obs2_ncard_components_eq_two_of_planar_cut hpl h3 (by decide) (hY3 i) hncY
    let f3 : Fin 3 → (G.induce (Y i)ᶜ).ConnectedComponent
      | ⟨0, _⟩ => F₁ | ⟨1, _⟩ => F₂ | ⟨_ + 2, _⟩ => F₃
    have hinj : Function.Injective f3 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp only [f3] at hab
      all_goals first | rfl | exact False.elim (hF12 hab) | exact False.elim (hF12 hab.symm) |
        exact False.elim (hF13 hab) | exact False.elim (hF13 hab.symm) |
        exact False.elim (hF23 hab) | exact False.elim (hF23 hab.symm)
    have hge3 : 3 ≤ Nat.card (G.induce (Y i)ᶜ).ConnectedComponent := by
      simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f3 hinj
    omega
  let R (i : Fin 3) : Set V :=
    {v : V | ∃ hv : v ∈ S,
      ∀ u ∈ kSet ((G.induce S).connectedComponentMk ⟨v, hv⟩), ¬ G.Adj (x (i + 2)) u}
  have hR_sub : ∀ i, R i ⊆ S := fun _ _ ⟨hv, _⟩ ↦ hv
  have hR_disj : ∀ i j, i ≠ j → Disjoint (R i) (R j) := fun i j hij ↦
    Set.disjoint_left.mpr fun v ⟨_, hm1⟩ ⟨_, hm2⟩ ↦ hij (hk_unique_i hm1 hm2)
  have hR_union : R 0 ∪ R 1 ∪ R 2 = S := by
    ext v
    simp only [Set.mem_union]
    constructor
    · rintro ((h | h) | h) <;> exact hR_sub _ h
    · intro hvS
      obtain ⟨i, hmi⟩ := hk_misses_some ((G.induce S).connectedComponentMk ⟨v, hvS⟩)
      have hvR : v ∈ R i := ⟨hvS, hmi⟩
      fin_cases i
      · exact Or.inl (Or.inl hvR)
      · exact Or.inl (Or.inr hvR)
      · exact Or.inr hvR
  have hcard_H2 : (cutCompSet G X H₂).ncard =
      1 + (R 0).ncard + (R 1).ncard + (R 2).ncard := by
    have hSw : S.ncard + 1 = (cutCompSet G X H₂).ncard :=
      Set.ncard_sdiff_singleton_add_one hw (Set.toFinite _)
    have hd01 : Disjoint (R 0) (R 1) := hR_disj 0 1 (by decide)
    have hd012 : Disjoint (R 0 ∪ R 1) (R 2) :=
      Set.disjoint_union_left.mpr ⟨hR_disj 0 2 (by decide), hR_disj 1 2 (by decide)⟩
    have hSu : S.ncard = (R 0).ncard + (R 1).ncard + (R 2).ncard := by
      rw [← hR_union, Set.ncard_union_eq hd012 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hd01 (Set.toFinite _) (Set.toFinite _)]
    omega
  have hR_miss : ∀ i, ∀ u ∈ R i, ¬ G.Adj (x (i + 2)) u :=
    fun _ u ⟨huS, hm⟩ ↦ hm u ⟨huS, rfl⟩
  have hR_no_cross : ∀ i j, i ≠ j → ∀ u ∈ R i, ∀ v ∈ R j, ¬ G.Adj u v :=
    fun _ _ hij _ ⟨huS, hmu⟩ _ ⟨hvS, hmv⟩ hadj ↦ by
      have hsame : (G.induce S).connectedComponentMk ⟨_, huS⟩ =
          (G.induce S).connectedComponentMk ⟨_, hvS⟩ :=
        ConnectedComponent.sound (induce_adj.mpr hadj).reachable
      exact hij (hk_unique_i hmu (hsame ▸ hmv))
  refine ⟨R, hR_sub, hR_disj, hR_union, hcard_H2, hR_miss, hR_no_cross, fun i ⟨u₀, hu₀R⟩ ↦ ?_⟩
  rcases hu₀R with ⟨hu₀S, hm0⟩
  let K₀ := (G.induce S).connectedComponentMk ⟨u₀, hu₀S⟩
  have hRi_eq_K0 : R i = kSet K₀ := by
    ext z
    constructor
    · rintro ⟨hzS, hmz⟩
      exact ⟨hzS, hk_unique_K hmz hm0⟩
    · rintro ⟨hzS, hzK⟩
      exact ⟨hzS, hzK.symm ▸ hm0⟩
  obtain ⟨hncY, F₁, hF₁⟩ := hk_cut_Y hm0
  obtain ⟨F₂, hF₂, _, hpartY, _⟩ := two_components_of_three_cut hpl h3 (hY3 i) hncY F₁
  have hF₁_eq : cutCompSet G (Y i) F₁ = R i := hF₁.trans hRi_eq_K0.symm
  have hF₂_eq : cutCompSet G (Y i) F₂ = (Set.univ \ Y i) \ R i := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_univ, true_and]
    rw [← hF₁_eq]
    constructor
    · intro hz2
      exact ⟨hz2.1, fun hz1 ↦ Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hF₂) hz2 hz1⟩
    · rintro ⟨hzY, hz1⟩
      rcases hpartY z with hY | h1 | h2
      · exact (hzY hY).elim
      · exact (hz1 h1).elim
      · exact h2
  exact ⟨hY3 i, hncY, F₁, F₂, hF₂.symm, hF₁_eq, hF₂_eq⟩

end CommonNeighborSubregions

/-! ### 3. Claim 4.5 (`\label{Clm2indP3}`, `main.tex:1079-1103`) and Corollaries -/

section ClaimOne

/-- **Claim `\ref{Clm2indP3}` (`main.tex:1079-1101`)**: if `X = {x 0, x 1, x 2}` is a separating
triangle of a finite $3$-connected $P_5^{\mathrm{ind}}$-free topologically planar graph `G` and
component `H` of `G \ X` has `3 ≤ (cutCompSet G X H).ncard`, then at least two vertices of `X`
start an induced $P_3$ into `H`. -/
theorem claim_two_indPathThree_of_card_ge_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {x : Fin 3 → V} (hx_inj : Function.Injective x)
    (hx_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x i) (x j))
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2}) (hnc : ¬ (G.induce Xᶜ).Connected)
    {H : (G.induce Xᶜ).ConnectedComponent} (hcard3 : 3 ≤ (cutCompSet G X H).ncard) :
    ∃ i j : Fin 3, i ≠ j ∧ HasInducedPathInto G X (x i) H 3 ∧
      HasInducedPathInto G X (x j) H 3 := by
  classical
  have hX3 : X.ncard = 3 := ncard_eq_three_of_fin3_inj hx_inj hX_eq
  have hx_in_X : ∀ i : Fin 3, x i ∈ X := fun i ↦ by rw [hX_eq]; fin_cases i <;> simp
  obtain ⟨H', hH', _, hpart0, _⟩ := two_components_of_three_cut hpl h3 hX3 hnc H
  have hpart : ∀ v : V, v ∈ X ∨ v ∈ cutCompSet G X H' ∨ v ∈ cutCompSet G X H := fun v ↦
    (hpart0 v).elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)
  have hex_nonnbr_to_p3 : ∀ {i : Fin 3} {u : V}, u ∈ cutCompSet G X H → ¬ G.Adj (x i) u →
      HasInducedPathInto G X (x i) H 3 := fun {i u} ⟨huc, huH⟩ hnadj ↦
    obs6_exists_indPathThree_of_nonadj_component hfree h3 (by decide) hX3 hnc H (hx_in_X i)
      (u := ⟨u, huc⟩) huH hnadj
  have hex_one : ∃ r : Fin 3, ∃ u ∈ cutCompSet G X H, ¬ G.Adj (x r) u := by
    by_contra hall_adj
    push Not at hall_adj
    have hsub : cutCompSet G X H ⊆ {w : V | ∃ hw : w ∈ Xᶜ,
        (G.induce Xᶜ).connectedComponentMk ⟨w, hw⟩ = H ∧ ∀ v ∈ X, G.Adj v w} := by
      rintro w ⟨hwc, hwH⟩
      refine ⟨hwc, hwH, fun v hvX ↦ ?_⟩
      rw [hX_eq] at hvX
      rcases hvX with rfl | rfl | rfl
      · exact hall_adj 0 w ⟨hwc, hwH⟩
      · exact hall_adj 1 w ⟨hwc, hwH⟩
      · exact hall_adj 2 w ⟨hwc, hwH⟩
    have hle1 := obs3_ncard_commonNeighbors_in_component_le_one hpl h3 (by decide) hX3 hnc H
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hle1
    omega
  obtain ⟨r, u_r, hu_r, hnu_r⟩ := hex_one
  by_contra hno_two
  push Not at hno_two
  let y : Fin 3 → V
    | ⟨0, _⟩ => x (r + 1)
    | ⟨1, _⟩ => x (r + 2)
    | ⟨_ + 2, _⟩ => x r
  have hy_inj : Function.Injective y := by
    intro a b hab
    fin_cases r <;> fin_cases a <;> fin_cases b <;> dsimp only [y] at hab <;>
      first | rfl | exact False.elim ((by decide : _ ≠ _) (hx_inj hab))
  have hy_tri : ∀ a b : Fin 3, a ≠ b → G.Adj (y a) (y b) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [y]
    all_goals first | exact (hab rfl).elim |
      exact hx_tri _ _ (by fin_cases r <;> decide)
  have hX_y : X = {y 0, y 1, y 2} := by
    rw [hX_eq]; ext z
    fin_cases r <;> dsimp only [y] <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
  have hall_y0 : ∀ v ∈ cutCompSet G X H, G.Adj (y 0) v := by
    intro v hv
    by_contra hnv
    exact hno_two r (r + 1) (by fin_cases r <;> decide) (hex_nonnbr_to_p3 hu_r hnu_r)
      (hex_nonnbr_to_p3 hv hnv)
  have hall_y1 : ∀ v ∈ cutCompSet G X H, G.Adj (y 1) v := by
    intro v hv
    by_contra hnv
    exact hno_two r (r + 2) (by fin_cases r <;> decide) (hex_nonnbr_to_p3 hu_r hnu_r)
      (hex_nonnbr_to_p3 hv hnv)
  obtain ⟨⟨w, hwc⟩, hwH, hy2w⟩ :=
    obs1_cut_mem_exists_adj_component h3 (by decide) hX3 hnc H (hx_in_X r)
  have hw_mem : w ∈ cutCompSet G X H := ⟨hwc, hwH⟩
  have hyw : ∀ i : Fin 3, G.Adj (y i) w := fun i ↦ by
    fin_cases i <;> dsimp only [y]
    · exact hall_y0 w hw_mem
    · exact hall_y1 w hw_mem
    · exact hy2w
  obtain ⟨R, hR_sub, _, _, hcard_H, hR_miss, _, hR_cut⟩ :=
    subregions_of_common_neighbor hpl h3 hy_inj hy_tri hX_y hH'.symm hpart hw_mem hyw
  have hR1_emp : R 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
    hR_miss 1 z hz (hall_y0 z (hR_sub 1 hz).1)
  have hR2_emp : R 2 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
    hR_miss 2 z hz (hall_y1 z (hR_sub 2 hz).1)
  rw [hR1_emp, hR2_emp, Set.ncard_empty] at hcard_H
  have hR0_ne : (R 0).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨hY0_3, hncY0, F₁, _, _, hF₁_eq, _⟩ := hR_cut 0 hR0_ne
  let Y₀ : Set V := {y 0, y 1, w}
  have hall_w_R0 : ∀ z ∈ R 0, G.Adj w z := by
    intro z hzR0
    by_contra hnwz
    have hzF1 : z ∈ cutCompSet G Y₀ F₁ := hF₁_eq.symm ▸ hzR0
    have hp3 := obs6_exists_indPathThree_of_nonadj_component hfree h3 (by decide) hY0_3 hncY0 F₁
      (by simp [Y₀] : w ∈ Y₀) (u := ⟨z, hzF1.1⟩) hzF1.2 hnwz
    obtain ⟨f1, f2, hf1_F, hf2_F, hwf1, hf12, hwf2_ne, hnwf2⟩ := unpack_indPathThree hp3
    have hf1_R0 : f1 ∈ R 0 := hF₁_eq ▸ hf1_F
    have hf2_R0 : f2 ∈ R 0 := hF₁_eq ▸ hf2_F
    have hp4 : HasInducedPathInto G X (y 2) H 4 := mkHasInducedPathFour (hx_in_X r)
      hw_mem (hR_sub 0 hf1_R0).1 (hR_sub 0 hf2_R0).1 hy2w hwf1 hf12 hwf2_ne
      (hR_miss 0 f1 hf1_R0) (hR_miss 0 f2 hf2_R0) hnwf2
    exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H (hx_in_X r) hp4
  have hsub_cn : R 0 ⊆ {z : V | ∃ hz : z ∈ Y₀ᶜ,
      (G.induce Y₀ᶜ).connectedComponentMk ⟨z, hz⟩ = F₁ ∧ ∀ v ∈ Y₀, G.Adj v z} := by
    intro z hzR0
    have hzF1 : z ∈ cutCompSet G Y₀ F₁ := hF₁_eq.symm ▸ hzR0
    refine ⟨hzF1.1, hzF1.2, fun v hvY ↦ ?_⟩
    rcases hvY with rfl | rfl | rfl
    · exact hall_y0 z (hR_sub 0 hzR0).1
    · exact hall_y1 z (hR_sub 0 hzR0).1
    · exact hall_w_R0 z hzR0
  have hle1 := obs3_ncard_commonNeighbors_in_component_le_one hpl h3 (by decide) hY0_3 hncY0 F₁
  have hle := (Set.ncard_le_ncard hsub_cn (Set.toFinite _)).trans hle1
  omega

/-- **Corollary (`main.tex:1102-1103`)**: for any separating triangle `X = {x 0, x 1, x 2}` of a
finite $3$-connected $P_5^{\mathrm{ind}}$-free topologically planar graph `G` with components
`H₁ ≠ H₂`, it is impossible that both `(cutCompSet G X H₁).ncard ≥ 3` and
`(cutCompSet G X H₂).ncard ≥ 3`. -/
theorem no_both_components_ge_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {x : Fin 3 → V} (hx_inj : Function.Injective x)
    (hx_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x i) (x j))
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2}) (hnc : ¬ (G.induce Xᶜ).Connected)
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (h1 : 3 ≤ (cutCompSet G X H₁).ncard) (h2 : 3 ≤ (cutCompSet G X H₂).ncard) : False := by
  obtain ⟨i₁, j₁, hij₁, hp1_i, hp1_j⟩ :=
    claim_two_indPathThree_of_card_ge_three hpl h3 hfree hx_inj hx_tri hX_eq hnc h1
  obtain ⟨i₂, j₂, hij₂, hp2_i, hp2_j⟩ :=
    claim_two_indPathThree_of_card_ge_three hpl h3 hfree hx_inj hx_tri hX_eq hnc h2
  have hx_in_X : ∀ r : Fin 3, x r ∈ X := fun r ↦ by rw [hX_eq]; fin_cases r <;> simp
  have hoverlap : (i₂ = i₁ ∨ i₂ = j₁) ∨ (j₂ = i₁ ∨ j₂ = j₁) := by
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
    all_goals first | exact (hij₁ rfl).elim | exact (hij₂ rfl).elim | decide
  rcases hoverlap with (rfl | rfl) | (rfl | rfl)
  · exact obs5_not_indPathThree_both_components hfree hH (hx_in_X i₂) ⟨hp1_i, hp2_i⟩
  · exact obs5_not_indPathThree_both_components hfree hH (hx_in_X i₂) ⟨hp1_j, hp2_i⟩
  · exact obs5_not_indPathThree_both_components hfree hH (hx_in_X j₂) ⟨hp1_i, hp2_j⟩
  · exact obs5_not_indPathThree_both_components hfree hH (hx_in_X j₂) ⟨hp1_j, hp2_j⟩

/-- Whenever all three vertices of `X = {x 0, x 1, x 2}` start an induced $P_3$ into `H₂`, every
vertex of `H₁` (`H₁ ≠ H₂`) is a common neighbor of `x 0, x 1, x 2` and
`(cutCompSet G X H₁).ncard = 1` (`main.tex:1110, 1173, 1189`). -/
theorem component_eq_one_of_all_three_indPathThree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {x : Fin 3 → V} (hx_inj : Function.Injective x)
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2}) (hnc : ¬ (G.induce Xᶜ).Connected)
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hall3 : ∀ i : Fin 3, HasInducedPathInto G X (x i) H₂ 3) :
    ∃ h₁ : V, cutCompSet G X H₁ = {h₁} ∧ ∀ i : Fin 3, G.Adj (x i) h₁ := by
  have hX3 : X.ncard = 3 := ncard_eq_three_of_fin3_inj hx_inj hX_eq
  have hx_in_X : ∀ i : Fin 3, x i ∈ X := fun i ↦ by rw [hX_eq]; fin_cases i <;> simp
  have hall_adj : ∀ u ∈ cutCompSet G X H₁, ∀ i : Fin 3, G.Adj (x i) u := by
    intro u ⟨huc, huH⟩ i
    by_contra hnadj
    have hp3 := obs6_exists_indPathThree_of_nonadj_component hfree h3 (by decide) hX3 hnc H₁
      (hx_in_X i) (u := ⟨u, huc⟩) huH hnadj
    exact obs5_not_indPathThree_both_components hfree hH (hx_in_X i) ⟨hp3, hall3 i⟩
  have hsub : cutCompSet G X H₁ ⊆ {w : V | ∃ hw : w ∈ Xᶜ,
      (G.induce Xᶜ).connectedComponentMk ⟨w, hw⟩ = H₁ ∧ ∀ v ∈ X, G.Adj v w} := by
    intro u hu
    refine ⟨hu.1, hu.2, fun v hvX ↦ ?_⟩
    rw [hX_eq] at hvX
    rcases hvX with rfl | rfl | rfl
    exacts [hall_adj u hu 0, hall_adj u hu 1, hall_adj u hu 2]
  have hle1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (obs3_ncard_commonNeighbors_in_component_le_one hpl h3 (by decide) hX3 hnc H₁)
  have hpos := (cutCompSet_nonempty G X H₁).ncard_pos
  obtain ⟨h₁, hh₁_eq⟩ := Set.ncard_eq_one.mp (by omega : (cutCompSet G X H₁).ncard = 1)
  exact ⟨h₁, hh₁_eq, hall_adj h₁ (hh₁_eq ▸ rfl)⟩

end ClaimOne

end Papers.arxiv_2604_25829
