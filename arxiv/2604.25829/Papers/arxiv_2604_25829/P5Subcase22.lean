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

public import Papers.arxiv_2604_25829.P5ThreeConnectedCases

/-!
# Structural Minor Helpers and Subcase 2.2 (Branch A) of `Proposition \ref{3conP_5ind}`

Formalizes the reusable induced-component, cut-closure, and minor helpers together with **Branch A**
(`G.Adj (x 0) b`, `main.tex:1171-1187`) of **Subcase 2.2** of **Proposition 4.4
(`\label{3conP_5ind}`)** under standard Lean axioms:
* `indCompSet`, `connected_of_ncard_lt_of_isVertexConnected`, `cutCompSet_of_closed_outside`,
  `not_closed_outside_of_ncard_le_two`.
* `not_k33_three_sing_vs_conn`, `not_k33_singletons`, `not_k5_three_sing_two_conn`.
* `subcase22_branchA_absurd`.

## Main declarations

* `indCompSet`, `connected_of_ncard_lt_of_isVertexConnected`, `cutCompSet_of_closed_outside`,
  `not_closed_outside_of_ncard_le_two`.
* `not_k33_three_sing_vs_conn`, `not_k33_singletons`, `not_k5_three_sing_two_conn`.
* `subcase22_branchA_absurd`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 1171–1187 (Subcase 2.2, first branch): `subcase22_branchA_absurd`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2604_25829

/-! ### 1. Reusable Induced-Component, Cut-Closure, and Minor Helpers -/

section StructuralHelpers

variable {V : Type*}

/-- Ambient vertex set in `V` of a connected component `K` of `G.induce T`. -/
@[expose] def indCompSet (G : SimpleGraph V) (T : Set V)
    (K : (G.induce T).ConnectedComponent) : Set V :=
  {v : V | ∃ hv : v ∈ T, (G.induce T).connectedComponentMk ⟨v, hv⟩ = K}

/-- Every component set `indCompSet G T K` is contained in `T`. -/
theorem indCompSet_subset (G : SimpleGraph V) (T : Set V)
    (K : (G.induce T).ConnectedComponent) : indCompSet G T K ⊆ T :=
  fun _ ⟨hv, _⟩ ↦ hv

/-- Every component set `indCompSet G T K` is nonempty. -/
theorem indCompSet_nonempty (G : SimpleGraph V) (T : Set V)
    (K : (G.induce T).ConnectedComponent) : (indCompSet G T K).Nonempty := by
  obtain ⟨⟨v, hv⟩, hrep⟩ := K.exists_rep
  exact ⟨v, hv, hrep⟩

/-- Every component set `indCompSet G T K` induces a connected subgraph of `G`. -/
theorem indCompSet_connected (G : SimpleGraph V) (T : Set V)
    (K : (G.induce T).ConnectedComponent) : (G.induce (indCompSet G T K)).Connected := by
  obtain ⟨v₀, hv₀, hrep₀⟩ := indCompSet_nonempty G T K
  refine (connected_iff _).mpr ⟨fun ⟨a, ha, haK⟩ ⟨b, hb, hbK⟩ ↦ ?_, ⟨⟨v₀, hv₀, hrep₀⟩⟩⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (haK.trans hbK.symm)
  have hwalk : ∀ {r s : ↥T}, (G.induce T).Walk r s →
      ∀ (hr : (G.induce T).connectedComponentMk r = K)
        (hs : (G.induce T).connectedComponentMk s = K),
        (G.induce (indCompSet G T K)).Reachable ⟨r.1, r.2, hr⟩ ⟨s.1, s.2, hs⟩ := by
    intro r s w
    induction w with
    | nil => intro _ _; exact Reachable.refl _
    | @cons p₁ p₂ _ hp₁₂ _ ih =>
      intro hr hs
      have hp₂ : (G.induce T).connectedComponentMk p₂ = K :=
        (ConnectedComponent.sound hp₁₂.reachable.symm).trans hr
      have hstep : (G.induce (indCompSet G T K)).Adj ⟨p₁.1, p₁.2, hr⟩ ⟨p₂.1, p₂.2, hp₂⟩ :=
        induce_adj.mpr (induce_adj.mp hp₁₂)
      exact hstep.reachable.trans (ih hp₂ hs)
  exact hwalk p haK hbK

/-- `indCompSet G T K` is closed under `G`-adjacency inside `T`. -/
theorem indCompSet_closed_in {G : SimpleGraph V} {T : Set V}
    {K : (G.induce T).ConnectedComponent} {u v : V}
    (hu : u ∈ indCompSet G T K) (hv : v ∈ T) (hadj : G.Adj u v) :
    v ∈ indCompSet G T K :=
  ⟨hv, (ConnectedComponent.sound (induce_adj.mpr hadj.symm).reachable).trans hu.2⟩

/-- Distinct components of `G.induce T` have disjoint vertex sets. -/
theorem disjoint_indCompSet_of_ne {G : SimpleGraph V} {T : Set V}
    {K₁ K₂ : (G.induce T).ConnectedComponent} (hne : K₁ ≠ K₂) :
    Disjoint (indCompSet G T K₁) (indCompSet G T K₂) :=
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)

/-- Distinct components of `G.induce T` have no `G`-edges between them. -/
theorem not_adj_indCompSet_of_ne {G : SimpleGraph V} {T : Set V}
    {K₁ K₂ : (G.induce T).ConnectedComponent} (hne : K₁ ≠ K₂)
    {u v : V} (hu : u ∈ indCompSet G T K₁) (hv : v ∈ indCompSet G T K₂) :
    ¬ G.Adj u v := fun hadj ↦
  hne ((indCompSet_closed_in hu hv.1 hadj).2.symm.trans hv.2)

/-- Any singleton `{v}` induces a connected subgraph of `G`. -/
theorem singleton_connected (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected :=
  (connected_iff _).mpr ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
    rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; exact Reachable.refl _,
    ⟨⟨v, rfl⟩⟩⟩

/-- Any adjacent pair `{u, v}` induces a connected subgraph of `G`. -/
theorem pair_connected {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (G.induce ({u, v} : Set V)).Connected :=
  (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    have hind : (G.induce ({u, v} : Set V)).Adj ⟨u, by simp⟩ ⟨v, by simp⟩ := induce_adj.mpr huv
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [Reachable.refl _, hind.reachable, hind.symm.reachable, Reachable.refl _],
    ⟨⟨u, by simp⟩⟩⟩

/-- Attaching a vertex `v` with an edge into a connected vertex set `S` yields a connected set
`insert v S`. -/
theorem insert_connected_of_adj {G : SimpleGraph V} {S : Set V} {v s₀ : V}
    (hconn : (G.induce S).Connected) (hs₀ : s₀ ∈ S) (hvs₀ : G.Adj v s₀) :
    (G.induce (insert v S)).Connected := by
  have hwalk : ∀ {a b : ↥S}, (G.induce S).Walk a b →
      (G.induce (insert v S)).Reachable ⟨a.1, Or.inr a.2⟩ ⟨b.1, Or.inr b.2⟩ := by
    intro a b w
    induction w with
    | nil => exact Reachable.refl _
    | @cons p₁ p₂ _ hp₁₂ _ ih =>
      have hstep : (G.induce (insert v S)).Adj ⟨p₁.1, Or.inr p₁.2⟩ ⟨p₂.1, Or.inr p₂.2⟩ :=
        induce_adj.mpr (induce_adj.mp hp₁₂)
      exact hstep.reachable.trans ih
  have hv_reach : ∀ {b : V} (hb : b ∈ S),
      (G.induce (insert v S)).Reachable ⟨v, Or.inl rfl⟩ ⟨b, Or.inr hb⟩ := fun {b} hb ↦ by
    obtain ⟨w⟩ := hconn.preconnected ⟨s₀, hs₀⟩ ⟨b, hb⟩
    have hv₀ : (G.induce (insert v S)).Adj ⟨v, Or.inl rfl⟩ ⟨s₀, Or.inr hs₀⟩ :=
      induce_adj.mpr hvs₀
    exact hv₀.reachable.trans (hwalk w)
  refine (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨v, Or.inl rfl⟩⟩⟩
  rcases ha with rfl | haS <;> rcases hb with rfl | hbS
  · exact Reachable.refl _
  · exact hv_reach hbS
  · exact (hv_reach haS).symm
  · exact (hv_reach haS).symm.trans (hv_reach hbS)

/-- Deleting fewer than `k` vertices from a finite `k`-vertex-connected graph leaves a connected
induced subgraph. -/
theorem connected_of_ncard_lt_of_isVertexConnected [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hconn : G.IsVertexConnected k) {Y : Set V} (hY : Y.ncard < k) :
    (G.induce Yᶜ).Connected := by
  have hcard : k + 1 ≤ Nat.card V := hconn.add_one_le_natCard
  have hYc_ne : Yᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp, Set.ncard_univ] at hY
    omega
  obtain ⟨w₀, hw₀⟩ := hYc_ne
  have hY_encard : Y.encard < (k : ℕ∞) := by
    rw [← (Set.toFinite Y).cast_ncard_eq]
    exact_mod_cast hY
  exact (connected_iff _).mpr ⟨(isVertexConnected_iff.mp hconn).2 hY_encard, ⟨⟨w₀, hw₀⟩⟩⟩

/-- If `S` is a nonempty connected vertex set disjoint from `Y`, `w ∉ Y ∪ S`, and every `G`-edge
leaving `S` lands in `Y`, then `Y` is a separating cut of `G` and `S = cutCompSet G Y F` for some
component `F` of `G.induce Yᶜ`. -/
theorem cutCompSet_of_closed_outside {G : SimpleGraph V} {Y S : Set V} {w : V}
    (hSne : S.Nonempty) (hSconn : (G.induce S).Connected) (hSY : Disjoint S Y)
    (hwY : w ∉ Y) (hwS : w ∉ S)
    (hclosed : ∀ ⦃u v : V⦄, u ∈ S → v ∉ S → G.Adj u v → v ∈ Y) :
    ¬ (G.induce Yᶜ).Connected ∧
      ∃ F : (G.induce Yᶜ).ConnectedComponent, cutCompSet G Y F = S := by
  obtain ⟨s₀, hs₀S⟩ := hSne
  have hS_sub : S ⊆ Yᶜ := fun z hzS hzY ↦ Set.disjoint_left.mp hSY hzS hzY
  have hstay : ∀ {a b : ↥Yᶜ}, (G.induce Yᶜ).Walk a b → a.1 ∈ S → b.1 ∈ S := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons p₁ p₂ _ hp₁₂ _ ih =>
      intro hp₁S
      refine ih ?_
      by_contra hp₂S
      exact p₂.2 (hclosed hp₁S hp₂S (induce_adj.mp hp₁₂))
  have hwalk_in : ∀ {a b : ↥S}, (G.induce S).Walk a b →
      (G.induce Yᶜ).Reachable ⟨a.1, hS_sub a.2⟩ ⟨b.1, hS_sub b.2⟩ := by
    intro a b p
    induction p with
    | nil => exact Reachable.refl _
    | @cons p₁ p₂ _ hp₁₂ _ ih =>
      have hstep : (G.induce Yᶜ).Adj ⟨p₁.1, hS_sub p₁.2⟩ ⟨p₂.1, hS_sub p₂.2⟩ :=
        induce_adj.mpr (induce_adj.mp hp₁₂)
      exact hstep.reachable.trans ih
  let F := (G.induce Yᶜ).connectedComponentMk ⟨s₀, hS_sub hs₀S⟩
  refine ⟨fun hconn ↦ ?_, F, ?_⟩
  · obtain ⟨p⟩ := hconn.preconnected ⟨s₀, hS_sub hs₀S⟩ ⟨w, hwY⟩
    exact hwS (hstay p hs₀S)
  · ext z
    constructor
    · rintro ⟨_, hzF⟩
      obtain ⟨p⟩ := ConnectedComponent.exact hzF.symm
      exact hstay p hs₀S
    · intro hzS
      refine ⟨hS_sub hzS, ?_⟩
      obtain ⟨p⟩ := hSconn.preconnected ⟨z, hzS⟩ ⟨s₀, hs₀S⟩
      exact ConnectedComponent.sound (hwalk_in p)

/-- In a finite $3$-connected graph, no nonempty connected set `S` missing a vertex `w ∉ Y ∪ S` can
have its boundary contained in a set `Y` of size `≤ 2`. -/
theorem not_closed_outside_of_ncard_le_two [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {Y S : Set V} {w : V} (hY : Y.ncard ≤ 2)
    (hSne : S.Nonempty) (hSconn : (G.induce S).Connected) (hSY : Disjoint S Y)
    (hwY : w ∉ Y) (hwS : w ∉ S)
    (hclosed : ∀ ⦃u v : V⦄, u ∈ S → v ∉ S → G.Adj u v → v ∈ Y) : False :=
  (cutCompSet_of_closed_outside hSne hSconn hSY hwY hwS hclosed).1
    (connected_of_ncard_lt_of_isVertexConnected (k := 3) h3 (Nat.lt_succ_of_le hY))

/-- $K_{3,3}$-minor refutation from three distinct singleton vertices `u₀, u₁, u₂` versus three
pairwise disjoint nonempty connected sets `R₀, R₁, R₂` avoiding `{u₀, u₁, u₂}`. -/
theorem not_k33_three_sing_vs_conn {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {u₀ u₁ u₂ : V} (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    {R₀ R₁ R₂ : Set V}
    (hne0 : R₀.Nonempty) (hne1 : R₁.Nonempty) (hne2 : R₂.Nonempty)
    (hc0 : (G.induce R₀).Connected) (hc1 : (G.induce R₁).Connected)
    (hc2 : (G.induce R₂).Connected)
    (hd01 : Disjoint R₀ R₁) (hd02 : Disjoint R₀ R₂) (hd12 : Disjoint R₁ R₂)
    (hmiss : ∀ r ∈ R₀ ∪ R₁ ∪ R₂, r ≠ u₀ ∧ r ≠ u₁ ∧ r ≠ u₂)
    (ha00 : ∃ r ∈ R₀, G.Adj u₀ r) (ha01 : ∃ r ∈ R₁, G.Adj u₀ r) (ha02 : ∃ r ∈ R₂, G.Adj u₀ r)
    (ha10 : ∃ r ∈ R₀, G.Adj u₁ r) (ha11 : ∃ r ∈ R₁, G.Adj u₁ r) (ha12 : ∃ r ∈ R₂, G.Adj u₁ r)
    (ha20 : ∃ r ∈ R₀, G.Adj u₂ r) (ha21 : ∃ r ∈ R₁, G.Adj u₂ r) (ha22 : ∃ r ∈ R₂, G.Adj u₂ r) :
    False := by
  let L : Fin 3 → Set V | ⟨0, _⟩ => {u₀} | ⟨1, _⟩ => {u₁} | ⟨_ + 2, _⟩ => {u₂}
  let R : Fin 3 → Set V | ⟨0, _⟩ => R₀ | ⟨1, _⟩ => R₁ | ⟨_ + 2, _⟩ => R₂
  refine not_k33_branch_sets hpl L R ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp only [L]
    exacts [⟨u₀, rfl⟩, ⟨u₁, rfl⟩, ⟨u₂, rfl⟩]
  · intro j; fin_cases j <;> dsimp only [R]
    exacts [hne0, hne1, hne2]
  · intro i; fin_cases i <;> dsimp only [L] <;> exact singleton_connected G _
  · intro j; fin_cases j <;> dsimp only [R]
    exacts [hc0, hc1, hc2]
  · intro i₁ i₂ hne; rw [Set.disjoint_left]; intro z hz1 hz2
    fin_cases i₁ <;> fin_cases i₂ <;>
      (dsimp only [L] at hz1 hz2; rw [Set.mem_singleton_iff] at hz1 hz2)
    exacts [hne rfl, hu01 (hz1.symm.trans hz2), hu02 (hz1.symm.trans hz2),
      hu01 (hz2.symm.trans hz1), hne rfl, hu12 (hz1.symm.trans hz2),
      hu02 (hz2.symm.trans hz1), hu12 (hz2.symm.trans hz1), hne rfl]
  · intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [R]
    exacts [(hne rfl).elim, hd01, hd02, hd01.symm, (hne rfl).elim, hd12,
      hd02.symm, hd12.symm, (hne rfl).elim]
  · intro i j; rw [Set.disjoint_left]; intro z hzL hzR
    fin_cases i <;> fin_cases j <;>
      (dsimp only [L, R] at hzL hzR; rw [Set.mem_singleton_iff] at hzL; subst hzL)
    exacts [(hmiss _ (Or.inl (Or.inl hzR))).1 rfl,
      (hmiss _ (Or.inl (Or.inr hzR))).1 rfl,
      (hmiss _ (Or.inr hzR)).1 rfl,
      (hmiss _ (Or.inl (Or.inl hzR))).2.1 rfl,
      (hmiss _ (Or.inl (Or.inr hzR))).2.1 rfl,
      (hmiss _ (Or.inr hzR)).2.1 rfl,
      (hmiss _ (Or.inl (Or.inl hzR))).2.2 rfl,
      (hmiss _ (Or.inl (Or.inr hzR))).2.2 rfl,
      (hmiss _ (Or.inr hzR)).2.2 rfl]
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [L, R]
    · obtain ⟨r, hr, ha⟩ := ha00; exact ⟨u₀, rfl, r, hr, ha⟩
    · obtain ⟨r, hr, ha⟩ := ha01; exact ⟨u₀, rfl, r, hr, ha⟩
    · obtain ⟨r, hr, ha⟩ := ha02; exact ⟨u₀, rfl, r, hr, ha⟩
    · obtain ⟨r, hr, ha⟩ := ha10; exact ⟨u₁, rfl, r, hr, ha⟩
    · obtain ⟨r, hr, ha⟩ := ha11; exact ⟨u₁, rfl, r, hr, ha⟩
    · obtain ⟨r, hr, ha⟩ := ha12; exact ⟨u₁, rfl, r, hr, ha⟩
    · obtain ⟨r, hr, ha⟩ := ha20; exact ⟨u₂, rfl, r, hr, ha⟩
    · obtain ⟨r, hr, ha⟩ := ha21; exact ⟨u₂, rfl, r, hr, ha⟩
    · obtain ⟨r, hr, ha⟩ := ha22; exact ⟨u₂, rfl, r, hr, ha⟩

/-- $K_{3,3}$-subgraph refutation from `3` distinct vertices `{u₀, u₁, u₂}` completely joined to `3`
distinct vertices `{v₀, v₁, v₂}`. -/
theorem not_k33_singletons {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {u₀ u₁ u₂ v₀ v₁ v₂ : V}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (h00 : G.Adj u₀ v₀) (h01 : G.Adj u₀ v₁) (h02 : G.Adj u₀ v₂)
    (h10 : G.Adj u₁ v₀) (h11 : G.Adj u₁ v₁) (h12 : G.Adj u₁ v₂)
    (h20 : G.Adj u₂ v₀) (h21 : G.Adj u₂ v₁) (h22 : G.Adj u₂ v₂) : False :=
  not_k33_three_sing_vs_conn hpl hu01 hu02 hu12 ⟨v₀, rfl⟩ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    (singleton_connected G v₀) (singleton_connected G v₁) (singleton_connected G v₂)
    (Set.disjoint_singleton.mpr hv01) (Set.disjoint_singleton.mpr hv02)
    (Set.disjoint_singleton.mpr hv12)
    (by
      rintro r ((rfl | rfl) | rfl)
      · exact ⟨h00.ne.symm, h10.ne.symm, h20.ne.symm⟩
      · exact ⟨h01.ne.symm, h11.ne.symm, h21.ne.symm⟩
      · exact ⟨h02.ne.symm, h12.ne.symm, h22.ne.symm⟩)
    ⟨v₀, rfl, h00⟩ ⟨v₁, rfl, h01⟩ ⟨v₂, rfl, h02⟩
    ⟨v₀, rfl, h10⟩ ⟨v₁, rfl, h11⟩ ⟨v₂, rfl, h12⟩
    ⟨v₀, rfl, h20⟩ ⟨v₁, rfl, h21⟩ ⟨v₂, rfl, h22⟩

/-- $K_5$-minor refutation from a triangle `{u₀, u₁, u₂}` and two disjoint nonempty connected sets
`C₃, C₄` avoiding `{u₀, u₁, u₂}`. -/
theorem not_k5_three_sing_two_conn [Finite V] {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {u₀ u₁ u₂ : V} (he01 : G.Adj u₀ u₁) (he02 : G.Adj u₀ u₂) (he12 : G.Adj u₁ u₂)
    {C₃ C₄ : Set V} (hne3 : C₃.Nonempty) (hne4 : C₄.Nonempty)
    (hc3 : (G.induce C₃).Connected) (hc4 : (G.induce C₄).Connected)
    (hd34 : Disjoint C₃ C₄)
    (hmiss : ∀ z ∈ C₃ ∪ C₄, z ≠ u₀ ∧ z ≠ u₁ ∧ z ≠ u₂)
    (ha03 : ∃ z ∈ C₃, G.Adj u₀ z) (ha13 : ∃ z ∈ C₃, G.Adj u₁ z) (ha23 : ∃ z ∈ C₃, G.Adj u₂ z)
    (ha04 : ∃ z ∈ C₄, G.Adj u₀ z) (ha14 : ∃ z ∈ C₄, G.Adj u₁ z) (ha24 : ∃ z ∈ C₄, G.Adj u₂ z)
    (ha34 : ∃ z₃ ∈ C₃, ∃ z₄ ∈ C₄, G.Adj z₃ z₄) : False := by
  let B5 : Fin 5 → Set V
    | ⟨0, _⟩ => {u₀} | ⟨1, _⟩ => {u₁} | ⟨2, _⟩ => {u₂} | ⟨3, _⟩ => C₃ | ⟨_ + 4, _⟩ => C₄
  refine not_k5_branch_sets hpl B5 ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp only [B5]
    exacts [⟨u₀, rfl⟩, ⟨u₁, rfl⟩, ⟨u₂, rfl⟩, hne3, hne4]
  · intro i; fin_cases i <;> dsimp only [B5]
    exacts [singleton_connected G _, singleton_connected G _, singleton_connected G _, hc3, hc4]
  · intro i j hij; rw [Set.disjoint_left]; intro z hzi hzj
    fin_cases i <;> fin_cases j <;> dsimp only [B5] at hzi hzj
    all_goals first
      | exact hij rfl
      | (rw [Set.mem_singleton_iff] at hzi hzj; exact he01.ne (hzi.symm.trans hzj))
      | (rw [Set.mem_singleton_iff] at hzi hzj; exact he01.ne (hzj.symm.trans hzi))
      | (rw [Set.mem_singleton_iff] at hzi hzj; exact he02.ne (hzi.symm.trans hzj))
      | (rw [Set.mem_singleton_iff] at hzi hzj; exact he02.ne (hzj.symm.trans hzi))
      | (rw [Set.mem_singleton_iff] at hzi hzj; exact he12.ne (hzi.symm.trans hzj))
      | (rw [Set.mem_singleton_iff] at hzi hzj; exact he12.ne (hzj.symm.trans hzi))
      | exact Set.disjoint_left.mp hd34 hzi hzj
      | exact Set.disjoint_left.mp hd34 hzj hzi
      | (rw [Set.mem_singleton_iff] at hzi; subst hzi; exact (hmiss _ (Or.inl hzj)).1 rfl)
      | (rw [Set.mem_singleton_iff] at hzi; subst hzi; exact (hmiss _ (Or.inr hzj)).1 rfl)
      | (rw [Set.mem_singleton_iff] at hzj; subst hzj; exact (hmiss _ (Or.inl hzi)).1 rfl)
      | (rw [Set.mem_singleton_iff] at hzj; subst hzj; exact (hmiss _ (Or.inr hzi)).1 rfl)
      | (rw [Set.mem_singleton_iff] at hzi; subst hzi; exact (hmiss _ (Or.inl hzj)).2.1 rfl)
      | (rw [Set.mem_singleton_iff] at hzi; subst hzi; exact (hmiss _ (Or.inr hzj)).2.1 rfl)
      | (rw [Set.mem_singleton_iff] at hzj; subst hzj; exact (hmiss _ (Or.inl hzi)).2.1 rfl)
      | (rw [Set.mem_singleton_iff] at hzj; subst hzj; exact (hmiss _ (Or.inr hzi)).2.1 rfl)
      | (rw [Set.mem_singleton_iff] at hzi; subst hzi; exact (hmiss _ (Or.inl hzj)).2.2 rfl)
      | (rw [Set.mem_singleton_iff] at hzi; subst hzi; exact (hmiss _ (Or.inr hzj)).2.2 rfl)
      | (rw [Set.mem_singleton_iff] at hzj; subst hzj; exact (hmiss _ (Or.inl hzi)).2.2 rfl)
      | (rw [Set.mem_singleton_iff] at hzj; subst hzj; exact (hmiss _ (Or.inr hzi)).2.2 rfl)
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact ((by decide : ¬ (_ < _)) hij).elim
      | (dsimp only [B5]; exact ⟨u₀, rfl, u₁, rfl, he01⟩)
      | (dsimp only [B5]; exact ⟨u₀, rfl, u₂, rfl, he02⟩)
      | (dsimp only [B5]; exact ⟨u₁, rfl, u₂, rfl, he12⟩)
      | (dsimp only [B5];
         first
           | (obtain ⟨z, hz, ha⟩ := ha03; exact ⟨u₀, rfl, z, hz, ha⟩)
           | (obtain ⟨z, hz, ha⟩ := ha04; exact ⟨u₀, rfl, z, hz, ha⟩)
           | (obtain ⟨z, hz, ha⟩ := ha13; exact ⟨u₁, rfl, z, hz, ha⟩)
           | (obtain ⟨z, hz, ha⟩ := ha14; exact ⟨u₁, rfl, z, hz, ha⟩)
           | (obtain ⟨z, hz, ha⟩ := ha23; exact ⟨u₂, rfl, z, hz, ha⟩)
           | (obtain ⟨z, hz, ha⟩ := ha24; exact ⟨u₂, rfl, z, hz, ha⟩)
           | exact ha34)

end StructuralHelpers

/-! ### 2. Subcase 2.2 (`main.tex:1164-1196`) -/

section Subcase22

private lemma branchA_refute_only_side {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {x₀ x₁ x₂ a b : V} {X : Set V} (hX3 : X.ncard = 3)
    (hx₀_X : x₀ ∈ X) (hx₁_X : x₁ ∈ X) (hx₂_X : x₂ ∈ X)
    (hx01 : G.Adj x₀ x₁) (hx02 : G.Adj x₀ x₂) (hx12 : G.Adj x₁ x₂)
    (hnc : ¬ (G.induce Xᶜ).Connected) {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hpartX : ∀ v : V, v ∈ X ∨ v ∈ cutCompSet G X H₁ ∨ v ∈ cutCompSet G X H₂)
    (_haH2 : a ∈ cutCompSet G X H₂) (hbH2 : b ∈ cutCompSet G X H₂) (hab : G.Adj a b)
    (hx₀a : G.Adj x₀ a) (hx₁a : G.Adj x₁ a) (hnx₂a : ¬ G.Adj x₂ a)
    (hx₀b : G.Adj x₀ b) (hnx₁b : ¬ G.Adj x₁ b) (hx₂b : G.Adj x₂ b)
    {Q₁ Q₂ : Set V} (_hQ1_sub : Q₁ ⊆ cutCompSet G X H₂ \ {a, b})
    (hQ2_sub : Q₂ ⊆ cutCompSet G X H₂ \ {a, b})
    (hpartH2 : ∀ z ∈ cutCompSet G X H₂, z = a ∨ z = b ∨ z ∈ Q₁ ∨ z ∈ Q₂)
    (hno_Q1_Q2 : ∀ u ∈ Q₁, ∀ v ∈ Q₂, ¬ G.Adj u v)
    (hQ2_nx0 : ∀ z ∈ Q₂, ¬ G.Adj x₀ z) (hQ2_ge4 : 4 ≤ Q₂.ncard)
    (hall_a : ∀ z ∈ Q₂, G.Adj a z)
    (hA_x2 : ∀ z ∈ Q₂, ¬ G.Adj b z → G.Adj x₂ z)
    (hA_ne : ∃ z ∈ Q₂, ¬ G.Adj b z) : False := by
  classical
  have hax₂_ne : a ≠ x₂ := fun h ↦ _haH2.1 (h ▸ hx₂_X)
  have hx₁b_ne : x₁ ≠ b := fun h ↦ hbH2.1 (h.symm ▸ hx₁_X)
  let A : Set V := {z ∈ Q₂ | ¬ G.Adj b z}
  let C : Set V := {z ∈ Q₂ | G.Adj b z}
  have hno_AC : ∀ u ∈ A, ∀ w ∈ C, ¬ G.Adj u w := fun u ⟨huQ, hnbu⟩ w ⟨hwQ, hbw⟩ huw ↦
    obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ hx₀_X
      (mkHasInducedPathFour hx₀_X hbH2 (hQ2_sub hwQ).1 (hQ2_sub huQ).1 hx₀b hbw huw.symm
        (fun h ↦ (hQ2_sub huQ).2 (Or.inr h.symm)) (hQ2_nx0 w hwQ) (hQ2_nx0 u huQ) hnbu)
  have hA_closed : ∀ ⦃u v : V⦄, u ∈ A → v ∉ A → G.Adj u v → v ∈ ({a, x₁, x₂} : Set V) := by
    intro u v ⟨huQ, hnbu⟩ hv_notA huv
    rcases hpartX v with hvX | hvH1 | hvH2
    · by_cases hv0 : v = x₀
      · exact (hQ2_nx0 u huQ (hv0 ▸ huv.symm)).elim
      · have hpair : ({x₁, x₂} : Set V) = X \ {x₀} := by
          ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨hx₁_X, hx01.ne.symm⟩
            · exact ⟨hx₂_X, hx02.ne.symm⟩
          · rintro ⟨htX, ht0⟩
            by_contra hnot; push Not at hnot
            have h4 : ({x₀, x₁, x₂, t} : Set V) ⊆ X := by
              rintro s (rfl | rfl | rfl | rfl) <;> assumption
            have hle := Set.ncard_le_ncard h4 (Set.toFinite _)
            rw [Set.ncard_insert_of_notMem (by simp [hx01.ne, hx02.ne, Ne.symm ht0]),
              Set.ncard_insert_of_notMem (by simp [hx12.ne, Ne.symm hnot.1]),
              Set.ncard_pair (Ne.symm hnot.2), hX3] at hle
            omega
        have hv12 : v ∈ ({x₁, x₂} : Set V) := hpair.symm ▸ ⟨hvX, hv0⟩
        rcases hv12 with rfl | rfl <;> simp
    · exact (not_adj_cutCompSet_of_ne hH.symm (hQ2_sub huQ).1 hvH1 huv).elim
    · rcases hpartH2 v hvH2 with rfl | rfl | hvQ1 | hvQ2
      · simp
      · exact (hnbu huv.symm).elim
      · exact (hno_Q1_Q2 v hvQ1 u huQ huv.symm).elim
      · by_cases hbv : G.Adj b v
        · exact (hno_AC u ⟨huQ, hnbu⟩ v ⟨hvQ2, hbv⟩ huv).elim
        · exact (hv_notA ⟨hvQ2, hbv⟩).elim
  obtain ⟨z₀, hz₀Q, hnb_z₀⟩ := hA_ne
  let K₀ := (G.induce A).connectedComponentMk ⟨z₀, hz₀Q, hnb_z₀⟩
  have hv_in_KA : ∃ v ∈ indCompSet G A K₀, G.Adj x₁ v := by
    by_contra hnx1
    push Not at hnx1
    refine not_closed_outside_of_ncard_le_two h3 (Y := {a, x₂}) (w := x₀)
      (Set.ncard_pair hax₂_ne).le (indCompSet_nonempty G A K₀)
      (indCompSet_connected G A K₀)
      (Set.disjoint_left.mpr fun z hzK hzY ↦ by
        have hzA := indCompSet_subset G A K₀ hzK
        rcases hzY with rfl | rfl
        · exact (hQ2_sub hzA.1).2 (Or.inl rfl)
        · exact (hQ2_sub hzA.1).1.1 hx₂_X)
      (by simp [hx₀a.ne, hx02.ne])
      (fun hx0K ↦ (hQ2_sub (indCompSet_subset G A K₀ hx0K).1).1.1 hx₀_X) ?_
    intro u t huK ht_notK hut
    by_cases htA : t ∈ A
    · exact (ht_notK (indCompSet_closed_in huK htA hut)).elim
    · rcases hA_closed (indCompSet_subset G A K₀ huK) htA hut with rfl | rfl | rfl
      · simp
      · exact (hnx1 u huK hut.symm).elim
      · simp
  obtain ⟨v, hvK₀, hx₁v⟩ := hv_in_KA
  have hvA : v ∈ A := indCompSet_subset G A K₀ hvK₀
  have hv_uniq_Q2 : ∀ z ∈ Q₂, G.Adj x₁ z → z = v := by
    intro z hzQ hx₁z
    by_contra hzv
    by_cases hbz : G.Adj b z
    · exact not_k33_three_sing_vs_conn hpl (u₀ := x₀) (u₁ := v) (u₂ := z)
        (R₀ := {a}) (R₁ := {x₁}) (R₂ := {b, x₂})
        (fun h ↦ (hQ2_sub hvA.1).1.1 (h ▸ hx₀_X))
        (fun h ↦ (hQ2_sub hzQ).1.1 (h ▸ hx₀_X)) (Ne.symm hzv)
        ⟨a, rfl⟩ ⟨x₁, rfl⟩ ⟨b, Or.inl rfl⟩
        (singleton_connected G a) (singleton_connected G x₁) (pair_connected hx₂b.symm)
        (Set.disjoint_singleton.mpr hx₁a.ne.symm)
        (Set.disjoint_left.mpr fun t ht hbx ↦ by
          rw [Set.mem_singleton_iff] at ht; subst ht
          rcases hbx with h1 | h2
          · exact hab.ne h1
          · exact hax₂_ne h2)
        (Set.disjoint_left.mpr fun t ht hbx ↦ by
          rw [Set.mem_singleton_iff] at ht; subst ht
          rcases hbx with h1 | h2
          · exact hx₁b_ne h1
          · exact hx12.ne h2)
        (by
          rintro r ((rfl | rfl) | (rfl | rfl))
          · exact ⟨hx₀a.ne.symm, fun h ↦ (hQ2_sub hvA.1).2 (Or.inl h.symm),
              fun h ↦ (hQ2_sub hzQ).2 (Or.inl h.symm)⟩
          · exact ⟨hx01.ne.symm, hx₁v.ne, hx₁z.ne⟩
          · exact ⟨hx₀b.ne.symm, fun h ↦ (hQ2_sub hvA.1).2 (Or.inr h.symm),
              fun h ↦ (hQ2_sub hzQ).2 (Or.inr h.symm)⟩
          · exact ⟨hx02.ne.symm, fun h ↦ (hQ2_sub hvA.1).1.1 (h ▸ hx₂_X),
              fun h ↦ (hQ2_sub hzQ).1.1 (h ▸ hx₂_X)⟩)
        ⟨a, rfl, hx₀a⟩ ⟨x₁, rfl, hx01⟩ ⟨x₂, Or.inr rfl, hx02⟩
        ⟨a, rfl, (hall_a v hvA.1).symm⟩ ⟨x₁, rfl, hx₁v.symm⟩
        ⟨x₂, Or.inr rfl, (hA_x2 v hvA.1 hvA.2).symm⟩
        ⟨a, rfl, (hall_a z hzQ).symm⟩ ⟨x₁, rfl, hx₁z.symm⟩ ⟨b, Or.inl rfl, hbz.symm⟩
    · exact not_k33_singletons hpl (u₀ := a) (u₁ := x₁) (u₂ := x₂)
        (v₀ := x₀) (v₁ := v) (v₂ := z) hx₁a.ne.symm hax₂_ne hx12.ne
        (fun h ↦ (hQ2_sub hvA.1).1.1 (h ▸ hx₀_X))
        (fun h ↦ (hQ2_sub hzQ).1.1 (h ▸ hx₀_X)) (Ne.symm hzv)
        hx₀a.symm (hall_a v hvA.1) (hall_a z hzQ)
        hx01.symm hx₁v hx₁z
        hx02.symm (hA_x2 v hvA.1 hvA.2) (hA_x2 z hzQ hbz)
  by_cases hAv_ne : (A \ {v}).Nonempty
  · obtain ⟨u₀, hu₀Av⟩ := hAv_ne
    let K' := (G.induce (A \ {v})).connectedComponentMk ⟨u₀, hu₀Av⟩
    have hex_vu : ∃ u ∈ indCompSet G (A \ {v}) K', G.Adj v u := by
      by_contra hnv
      push Not at hnv
      refine not_closed_outside_of_ncard_le_two h3 (Y := {a, x₂}) (w := x₀)
        (Set.ncard_pair hax₂_ne).le (indCompSet_nonempty G (A \ {v}) K')
        (indCompSet_connected G (A \ {v}) K')
        (Set.disjoint_left.mpr fun z hzK hzY ↦ by
          have hzA := (indCompSet_subset G (A \ {v}) K' hzK).1
          rcases hzY with rfl | rfl
          · exact (hQ2_sub hzA.1).2 (Or.inl rfl)
          · exact (hQ2_sub hzA.1).1.1 hx₂_X)
        (by simp [hx₀a.ne, hx02.ne])
        (fun hx0K ↦ (hQ2_sub (indCompSet_subset G (A \ {v}) K' hx0K).1.1).1.1 hx₀_X) ?_
      intro u t huK ht_notK hut
      have huAv := indCompSet_subset G (A \ {v}) K' huK
      by_cases htA : t ∈ A
      · by_cases htv : t = v
        · exact (hnv u huK (htv ▸ hut.symm)).elim
        · exact (ht_notK (indCompSet_closed_in huK ⟨htA, htv⟩ hut)).elim
      · rcases hA_closed huAv.1 htA hut with rfl | rfl | rfl
        · simp
        · exact (huAv.2 (hv_uniq_Q2 u huAv.1.1 hut.symm)).elim
        · simp
    obtain ⟨u, huK', hvu⟩ := hex_vu
    have huAv := indCompSet_subset G (A \ {v}) K' huK'
    exact mkInducedP5Absurd hfree hvu.symm hx₁v.symm hx01.symm hx₀b
      (fun h ↦ (hQ2_sub huAv.1.1).1.1 (h ▸ hx₁_X))
      (fun h ↦ (hQ2_sub huAv.1.1).1.1 (h ▸ hx₀_X))
      (fun h ↦ (hQ2_sub huAv.1.1).2 (Or.inr h))
      (fun h ↦ (hQ2_sub hvA.1).1.1 (h ▸ hx₀_X))
      (fun h ↦ (hQ2_sub hvA.1).2 (Or.inr h))
      (fun h ↦ hbH2.1 (h.symm ▸ hx₁_X))
      (fun h ↦ huAv.2 (hv_uniq_Q2 u huAv.1.1 h.symm))
      (fun h ↦ hQ2_nx0 u huAv.1.1 h.symm)
      (fun h ↦ huAv.1.2 h.symm)
      (fun h ↦ hQ2_nx0 v hvA.1 h.symm)
      (fun h ↦ hvA.2 h.symm)
      hnx₁b
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hAv_ne
    have hC_ge3 : 3 ≤ C.ncard := by
      have hAC_u : A ∪ C = Q₂ := by
        ext z; simp only [Set.mem_union]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hz ↦ if hb : G.Adj b z then Or.inr ⟨hz, hb⟩ else Or.inl ⟨hz, hb⟩⟩
      have hAC_d : Disjoint A C := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h1 h2
      have hA_le1 : A.ncard ≤ 1 :=
        (Set.ncard_le_ncard hAv_ne (Set.toFinite _)).trans (Set.ncard_singleton v).le
      have hsum : (A ∪ C).ncard = A.ncard + C.ncard :=
        Set.ncard_union_eq hAC_d (Set.toFinite _) (Set.toFinite _)
      rw [hAC_u] at hsum; omega
    obtain ⟨c, hcC⟩ := Set.nonempty_of_ncard_ne_zero (by omega : C.ncard ≠ 0)
    have hcv_ne : c ≠ v := fun h ↦ hvA.2 (h ▸ hcC.2)
    exact mkInducedP5Absurd hfree hx₁v.symm hx01.symm hx₀b hcC.2
      (fun h ↦ (hQ2_sub hvA.1).1.1 (h ▸ hx₀_X))
      (fun h ↦ (hQ2_sub hvA.1).2 (Or.inr h))
      hcv_ne.symm
      (fun h ↦ hbH2.1 (h.symm ▸ hx₁_X))
      (fun h ↦ (hQ2_sub hcC.1).1.1 (h.symm ▸ hx₁_X))
      (fun h ↦ (hQ2_sub hcC.1).1.1 (h.symm ▸ hx₀_X))
      (fun h ↦ hQ2_nx0 v hvA.1 h.symm)
      (fun h ↦ hvA.2 h.symm)
      (hno_AC v hvA c hcC)
      hnx₁b
      (fun h ↦ hcv_ne (hv_uniq_Q2 c hcC.1 h))
      (hQ2_nx0 c hcC.1)

/-- **Branch A of Subcase 2.2 (`main.tex:1171-1187`)**: refutes the configuration where `b` is
adjacent to `x 0` (`G.Adj (x 0) b` and `¬ G.Adj (x 1) b`). -/
theorem subcase22_branchA_absurd {V : Type*} [Finite V] {G : SimpleGraph V}
    (hV11 : 11 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar) (h3 : G.IsVertexConnected 3)
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    {x : Fin 3 → V} (hx_inj : Function.Injective x)
    (hx_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (x i) (x j))
    {X : Set V} (hX_eq : X = {x 0, x 1, x 2}) (hnc : ¬ (G.induce Xᶜ).Connected)
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    (hH1_le2 : (cutCompSet G X H₁).ncard ≤ 2)
    {a b : V} (haH2 : a ∈ cutCompSet G X H₂) (hbH2 : b ∈ cutCompSet G X H₂) (hab : G.Adj a b)
    (hx0a : G.Adj (x 0) a) (hx1a : G.Adj (x 1) a) (hnx2a : ¬ G.Adj (x 2) a)
    (hx0b : G.Adj (x 0) b) (hnx1b : ¬ G.Adj (x 1) b) (hx2b : G.Adj (x 2) b)
    (hf1 : ∀ K, ∃ u ∈ indCompSet G (cutCompSet G X H₂ \ {a, b}) K, G.Adj a u ∨ G.Adj b u)
    (hf2_3 : ∀ K,
      (∀ u ∈ indCompSet G (cutCompSet G X H₂ \ {a, b}) K, ¬ G.Adj (x 0) u) ∨
      (∀ u ∈ indCompSet G (cutCompSet G X H₂ \ {a, b}) K, ¬ G.Adj (x 1) u)) : False := by
  classical
  have hX3 : X.ncard = 3 := ncard_eq_three_of_fin3_inj hx_inj hX_eq
  have hx_in_X : ∀ i : Fin 3, x i ∈ X := fun i ↦ by rw [hX_eq]; fin_cases i <;> simp
  have hx_ne_a : ∀ i : Fin 3, x i ≠ a := fun i h ↦ haH2.1 (h ▸ hx_in_X i)
  have hx_ne_b : ∀ i : Fin 3, x i ≠ b := fun i h ↦ hbH2.1 (h ▸ hx_in_X i)
  obtain ⟨H₂', hH₂', hall_cc, hpart0, hsumV⟩ := two_components_of_three_cut hpl h3 hX3 hnc H₁
  have hH₂_eq : H₂ = H₂' := (hall_cc H₂).resolve_left hH.symm
  subst hH₂_eq
  let T : Set V := cutCompSet G X H₂ \ {a, b}
  have hno_miss_x1_a : ∀ K, ¬ (∀ u ∈ indCompSet G T K, ¬ G.Adj (x 1) u ∧ ¬ G.Adj a u) := by
    intro K hmiss
    let Y_b : Set V := {x 0, x 2, b}
    have hYb3 : Y_b.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by
          simp [hx_inj.ne (by decide : (0 : Fin 3) ≠ 2), hx_ne_b 0]),
        Set.ncard_pair (hx_ne_b 2)]
    obtain ⟨hncYb, F_K, hFK⟩ := cutCompSet_of_closed_outside (Y := Y_b) (w := x 1)
      (indCompSet_nonempty G T K) (indCompSet_connected G T K)
      (Set.disjoint_left.mpr fun z hzK hzY ↦ by
        have hzT := indCompSet_subset G T K hzK
        rcases hzY with rfl | rfl | rfl
        · exact hzT.1.1 (hx_in_X 0)
        · exact hzT.1.1 (hx_in_X 2)
        · exact hzT.2 (Or.inr rfl))
      (by simp [Y_b, hx_inj.ne (by decide : (1 : Fin 3) ≠ 0),
        hx_inj.ne (by decide : (1 : Fin 3) ≠ 2), hx_ne_b 1])
      (fun hx1K ↦ (indCompSet_subset G T K hx1K).1.1 (hx_in_X 1))
      (fun u v huK hv_notK huv ↦ by
        have huT := indCompSet_subset G T K huK
        rcases hpart0 v with hvX | hvH1 | hvH2
        · rw [hX_eq] at hvX
          rcases hvX with rfl | rfl | rfl
          · simp [Y_b]
          · exact ((hmiss u huK).1 huv.symm).elim
          · simp [Y_b]
        · exact (not_adj_cutCompSet_of_ne hH.symm huT.1 hvH1 huv).elim
        · by_cases hva : v = a
          · exact ((hmiss u huK).2 (hva ▸ huv.symm)).elim
          · by_cases hvb : v = b
            · simp [Y_b, hvb]
            · exact (hv_notK (indCompSet_closed_in huK ⟨hvH2, by simp [hva, hvb]⟩ huv)).elim)
    obtain ⟨c, hcF, hbc⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hYb3 hncYb F_K
      (by simp [Y_b] : b ∈ Y_b)
    have hcK : c.1 ∈ indCompSet G T K := hFK ▸ ⟨c.2, hcF⟩
    have hcT := indCompSet_subset G T K hcK
    obtain ⟨h₁, hh₁H1, hx1_h₁⟩ := obs1_cut_mem_exists_adj_component h3 (by decide) hX3 hnc H₁
      (hx_in_X 1)
    exact mkInducedP5Absurd hfree hbc.symm hab.symm hx1a.symm hx1_h₁
      (fun h ↦ hcT.2 (Or.inl h)) (fun h ↦ hcT.1.1 (h ▸ hx_in_X 1))
      (fun h ↦ Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH.symm) hcT.1 (h ▸ ⟨h₁.2, hh₁H1⟩))
      (fun h ↦ hbH2.1 (h ▸ hx_in_X 1))
      (fun h ↦ Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH.symm) hbH2 (h ▸ ⟨h₁.2, hh₁H1⟩))
      (fun h ↦ Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH.symm) haH2 (h ▸ ⟨h₁.2, hh₁H1⟩))
      (fun h ↦ (hmiss c.1 hcK).2 h.symm)
      (fun h ↦ (hmiss c.1 hcK).1 h.symm)
      (not_adj_cutCompSet_of_ne hH.symm hcT.1 ⟨h₁.2, hh₁H1⟩)
      (fun h ↦ hnx1b h.symm)
      (not_adj_cutCompSet_of_ne hH.symm hbH2 ⟨h₁.2, hh₁H1⟩)
      (not_adj_cutCompSet_of_ne hH.symm haH2 ⟨h₁.2, hh₁H1⟩)
  have hK_dich : ∀ K,
      (∀ u ∈ indCompSet G T K, ¬ G.Adj (x 1) u ∧ ¬ G.Adj (x 2) u) ∨
      (∀ u ∈ indCompSet G T K, ¬ G.Adj (x 0) u) := by
    intro K
    rcases hf2_3 K with hnx0 | hnx1
    · exact Or.inr hnx0
    · by_cases hx2K : ∃ u ∈ indCompSet G T K, G.Adj (x 2) u
      · obtain ⟨u₂, hu₂K, hx2_u₂⟩ := hx2K
        by_cases hx0K : ∃ u ∈ indCompSet G T K, G.Adj (x 0) u
        · obtain ⟨u₀, hu₀K, hx0_u₀⟩ := hx0K
          have haK : ∃ u ∈ indCompSet G T K, G.Adj a u := by
            by_contra hna; push Not at hna
            exact hno_miss_x1_a K fun u huK ↦ ⟨hnx1 u huK, hna u huK⟩
          obtain ⟨ua, huaK, ha_ua⟩ := haK
          exact False.elim (not_k33_three_sing_vs_conn hpl
            (u₀ := x 0) (u₁ := x 2) (u₂ := a)
            (R₀ := {x 1}) (R₁ := {b}) (R₂ := indCompSet G T K)
            (hx_inj.ne (by decide : (0 : Fin 3) ≠ 2))
            (hx_ne_a 0) (hx_ne_a 2)
            ⟨x 1, rfl⟩ ⟨b, rfl⟩ (indCompSet_nonempty G T K)
            (singleton_connected G _) (singleton_connected G _) (indCompSet_connected G T K)
            (Set.disjoint_singleton.mpr (hx_ne_b 1))
            (Set.disjoint_left.mpr fun z hz hzK ↦ by
              rw [Set.mem_singleton_iff] at hz; subst hz
              exact (indCompSet_subset G T K hzK).1.1 (hx_in_X 1))
            (Set.disjoint_left.mpr fun z hz hzK ↦ by
              rw [Set.mem_singleton_iff] at hz; subst hz
              exact (indCompSet_subset G T K hzK).2 (Or.inr rfl))
            (by
              rintro r ((rfl | rfl) | hrK)
              · exact ⟨hx_inj.ne (by decide), hx_inj.ne (by decide),
                  fun h ↦ haH2.1 (h ▸ hx_in_X 1)⟩
              · exact ⟨fun h ↦ hbH2.1 (h ▸ hx_in_X 0),
                  fun h ↦ hbH2.1 (h ▸ hx_in_X 2), hab.ne.symm⟩
              · have hrT := indCompSet_subset G T K hrK
                exact ⟨fun h ↦ hrT.1.1 (h ▸ hx_in_X 0),
                  fun h ↦ hrT.1.1 (h ▸ hx_in_X 2), fun h ↦ hrT.2 (Or.inl h)⟩)
            ⟨x 1, rfl, hx_tri 0 1 (by decide)⟩ ⟨b, rfl, hx0b⟩ ⟨u₀, hu₀K, hx0_u₀⟩
            ⟨x 1, rfl, hx_tri 2 1 (by decide)⟩ ⟨b, rfl, hx2b⟩ ⟨u₂, hu₂K, hx2_u₂⟩
            ⟨x 1, rfl, hx1a.symm⟩ ⟨b, rfl, hab⟩ ⟨ua, huaK, ha_ua⟩)
        · push Not at hx0K
          exact Or.inr hx0K
      · push Not at hx2K
        exact Or.inl fun u huK ↦ ⟨hnx1 u huK, hx2K u huK⟩
  let Q₁ : Set V := {v : V | ∃ hv : v ∈ T,
    ∀ u ∈ indCompSet G T ((G.induce T).connectedComponentMk ⟨v, hv⟩),
      ¬ G.Adj (x 1) u ∧ ¬ G.Adj (x 2) u}
  let Q₂ : Set V := T \ Q₁
  have hQ1_sub : Q₁ ⊆ T := fun _ ⟨hv, _⟩ ↦ hv
  have hQ2_sub : Q₂ ⊆ T := Set.sdiff_subset
  have hQ2_nx0 : ∀ z ∈ Q₂, ¬ G.Adj (x 0) z := fun z ⟨hzT, hz_notQ1⟩ ↦ by
    rcases hK_dich ((G.induce T).connectedComponentMk ⟨z, hzT⟩) with h1 | h2
    · exact (hz_notQ1 ⟨hzT, h1⟩).elim
    · exact h2 z ⟨hzT, rfl⟩
  have hno_Q1_Q2 : ∀ u ∈ Q₁, ∀ v ∈ Q₂, ¬ G.Adj u v := fun u ⟨huT, hmu⟩ v ⟨hvT, hv_not⟩ huv ↦ by
    have hsame : (G.induce T).connectedComponentMk ⟨u, huT⟩ =
        (G.induce T).connectedComponentMk ⟨v, hvT⟩ :=
      ConnectedComponent.sound (induce_adj.mpr huv).reachable
    exact hv_not ⟨hvT, hsame ▸ hmu⟩
  have hpartH2 : ∀ z ∈ cutCompSet G X H₂, z = a ∨ z = b ∨ z ∈ Q₁ ∨ z ∈ Q₂ := fun z hzH2 ↦ by
    by_cases hza : z = a; · exact Or.inl hza
    by_cases hzb : z = b; · exact Or.inr (Or.inl hzb)
    have hzT : z ∈ T := ⟨hzH2, by simp [hza, hzb]⟩
    by_cases hzQ1 : z ∈ Q₁
    · exact Or.inr (Or.inr (Or.inl hzQ1))
    · exact Or.inr (Or.inr (Or.inr ⟨hzT, hzQ1⟩))
  have hT_card : (cutCompSet G X H₂).ncard = 2 + Q₁.ncard + Q₂.ncard := by
    have hab_sub : ({a, b} : Set V) ⊆ cutCompSet G X H₂ := by
      rintro z (rfl | rfl) <;> assumption
    have hab2 : ({a, b} : Set V).ncard = 2 := Set.ncard_pair hab.ne
    have h1 : T.ncard + ({a, b} : Set V).ncard = (cutCompSet G X H₂).ncard := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_left (Set.toFinite _) (Set.toFinite _),
        Set.sdiff_union_of_subset hab_sub]
    have h2 : Q₂.ncard + Q₁.ncard = T.ncard := by
      rw [← Set.ncard_union_eq Set.disjoint_sdiff_left (Set.toFinite _) (Set.toFinite _),
        Set.sdiff_union_of_subset hQ1_sub]
    omega
  let Y_Q1 : Set V := {x 0, a, b}
  let y_q1 : Fin 3 → V | ⟨0, _⟩ => x 0 | ⟨1, _⟩ => a | ⟨_ + 2, _⟩ => b
  have hy_q1_inj : Function.Injective y_q1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [y_q1] at hij
    exacts [rfl, False.elim (hx_ne_a 0 hij), False.elim (hx_ne_b 0 hij),
      False.elim (hx_ne_a 0 hij.symm), rfl, False.elim (hab.ne hij),
      False.elim (hx_ne_b 0 hij.symm), False.elim (hab.ne hij.symm), rfl]
  have hy_q1_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (y_q1 i) (y_q1 j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [y_q1]
    exacts [(hij rfl).elim, hx0a, hx0b, hx0a.symm, (hij rfl).elim, hab,
      hx0b.symm, hab.symm, (hij rfl).elim]
  have hYQ1_3 : Y_Q1.ncard = 3 := ncard_eq_three_of_fin3_inj hy_q1_inj rfl
  have hQ1_cut_of_K : ∀ {K}, (∀ u ∈ indCompSet G T K, ¬ G.Adj (x 1) u ∧ ¬ G.Adj (x 2) u) →
      ¬ (G.induce Y_Q1ᶜ).Connected ∧
      ∃ F : (G.induce Y_Q1ᶜ).ConnectedComponent, cutCompSet G Y_Q1 F = indCompSet G T K := by
    intro K hm
    refine cutCompSet_of_closed_outside (Y := Y_Q1) (w := x 1)
      (indCompSet_nonempty G T K) (indCompSet_connected G T K)
      (Set.disjoint_left.mpr fun z hzK hzY ↦ by
        have hzT := indCompSet_subset G T K hzK
        rcases hzY with rfl | rfl | rfl
        · exact hzT.1.1 (hx_in_X 0)
        · exact hzT.2 (Or.inl rfl)
        · exact hzT.2 (Or.inr rfl))
      (by simp [Y_Q1, hx_inj.ne (by decide : (1 : Fin 3) ≠ 0), hx_ne_a 1, hx_ne_b 1])
      (fun hx1K ↦ (indCompSet_subset G T K hx1K).1.1 (hx_in_X 1)) ?_
    intro u v huK hv_notK huv
    have huT := indCompSet_subset G T K huK
    rcases hpart0 v with hvX | hvH1 | hvH2
    · rw [hX_eq] at hvX
      rcases hvX with rfl | rfl | rfl
      · simp [Y_Q1]
      · exact ((hm u huK).1 huv.symm).elim
      · exact ((hm u huK).2 huv.symm).elim
    · exact (not_adj_cutCompSet_of_ne hH.symm huT.1 hvH1 huv).elim
    · by_cases hva : v = a; · simp [Y_Q1, hva]
      by_cases hvb : v = b; · simp [Y_Q1, hvb]
      exact (hv_notK (indCompSet_closed_in huK ⟨hvH2, by simp [hva, hvb]⟩ huv)).elim
  have hQ1_single_cut : Q₁.Nonempty →
      ¬ (G.induce Y_Q1ᶜ).Connected ∧
      ∃ F₁ F₂ : (G.induce Y_Q1ᶜ).ConnectedComponent, F₁ ≠ F₂ ∧
        cutCompSet G Y_Q1 F₁ = Q₁ ∧
        insert (x 1) (insert (x 2) (cutCompSet G X H₁)) ⊆ cutCompSet G Y_Q1 F₂ := by
    rintro ⟨z₀, hz₀T, hm₀⟩
    let K₀ := (G.induce T).connectedComponentMk ⟨z₀, hz₀T⟩
    obtain ⟨hncQ1, F₁, hF₁⟩ := hQ1_cut_of_K hm₀
    obtain ⟨F₂, hF₂, hallF, hpartF, _⟩ := two_components_of_three_cut hpl h3 hYQ1_3 hncQ1 F₁
    have hQ1_eq_K0 : Q₁ = indCompSet G T K₀ := by
      ext z; constructor
      · rintro ⟨hzT, hmz⟩
        obtain ⟨_, F', hF'⟩ := hQ1_cut_of_K hmz
        have hF'_ne2 : F' ≠ F₂ := fun heq ↦ by
          have hx1_Y : x 1 ∉ Y_Q1 := by
            simp [Y_Q1, hx_inj.ne (by decide : (1 : Fin 3) ≠ 0), hx_ne_a 1, hx_ne_b 1]
          have hx1_not_F1 : x 1 ∉ cutCompSet G Y_Q1 F₁ := fun h ↦
            (indCompSet_subset G T K₀ (hF₁ ▸ h)).1.1 (hx_in_X 1)
          have hx1_F2 : x 1 ∈ cutCompSet G Y_Q1 F₂ := by
            rcases hpartF (x 1) with hY | h1 | h2
            · exact (hx1_Y hY).elim
            · exact (hx1_not_F1 h1).elim
            · exact h2
          exact (indCompSet_subset G T _ (hF' ▸ heq ▸ hx1_F2)).1.1 (hx_in_X 1)
        have hF'_eq1 : F' = F₁ := (hallF F').resolve_right hF'_ne2
        exact hF₁ ▸ hF'_eq1 ▸ hF'.symm ▸ ⟨hzT, rfl⟩
      · exact fun hzK ↦ ⟨hzK.1, hzK.2.symm ▸ hm₀⟩
    refine ⟨hncQ1, F₁, F₂, hF₂.symm, hF₁.trans hQ1_eq_K0.symm, ?_⟩
    rintro v (rfl | rfl | hvH1)
    · have hvY : x 1 ∉ Y_Q1 := by
        simp [Y_Q1, hx_inj.ne (by decide : (1 : Fin 3) ≠ 0), hx_ne_a 1, hx_ne_b 1]
      rcases hpartF (x 1) with hY | h1 | h2
      · exact (hvY hY).elim
      · exact ((indCompSet_subset G T K₀ (hF₁ ▸ h1)).1.1 (hx_in_X 1)).elim
      · exact h2
    · have hvY : x 2 ∉ Y_Q1 := by
        simp [Y_Q1, hx_inj.ne (by decide : (2 : Fin 3) ≠ 0), hx_ne_a 2, hx_ne_b 2]
      rcases hpartF (x 2) with hY | h1 | h2
      · exact (hvY hY).elim
      · exact ((indCompSet_subset G T K₀ (hF₁ ▸ h1)).1.1 (hx_in_X 2)).elim
      · exact h2
    · have hvY : v ∉ Y_Q1 := by
        rintro (rfl | rfl | rfl)
        · exact hvH1.1 (hx_in_X 0)
        · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hvH1 haH2
        · exact Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hvH1 hbH2
      rcases hpartF v with hY | h1 | h2
      · exact (hvY hY).elim
      · exact (Set.disjoint_left.mp (disjoint_cutCompSet_of_ne hH) hvH1
          (indCompSet_subset G T K₀ (hF₁ ▸ h1)).1).elim
      · exact h2
  have hQ1_le2 : Q₁.ncard ≤ 2 := by
    by_contra hgt2
    obtain ⟨hncQ1, F₁, F₂, hF12, hF₁_eq, hsubF2⟩ :=
      hQ1_single_cut (Set.nonempty_of_ncard_ne_zero (by omega))
    have hH1_pos := (cutCompSet_nonempty G X H₁).ncard_pos
    have hx2_not : x 2 ∉ cutCompSet G X H₁ := fun h ↦ h.1 (hx_in_X 2)
    have hx1_not : x 1 ∉ insert (x 2) (cutCompSet G X H₁) := by
      rintro (h12 | h1)
      · exact hx_inj.ne (by decide : (1 : Fin 3) ≠ 2) h12
      · exact h1.1 (hx_in_X 1)
    have hF2_ge3 : 3 ≤ (cutCompSet G Y_Q1 F₂).ncard := by
      have hle := Set.ncard_le_ncard hsubF2 (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem hx1_not (Set.toFinite _),
        Set.ncard_insert_of_notMem hx2_not (Set.toFinite _)] at hle
      omega
    have hF1_eq' : (cutCompSet G Y_Q1 F₁).ncard = Q₁.ncard := congrArg Set.ncard hF₁_eq
    exact no_both_components_ge_three hpl h3 hfree hy_q1_inj hy_q1_tri
      (show Y_Q1 = {y_q1 0, y_q1 1, y_q1 2} from rfl) hncQ1 hF12 (by omega) hF2_ge3
  have hQ2_comp_touch_ab : ∀ K : (G.induce Q₂).ConnectedComponent,
      ∃ z ∈ indCompSet G Q₂ K, G.Adj a z ∨ G.Adj b z := by
    intro K
    obtain ⟨z₀, hz₀K⟩ := indCompSet_nonempty G Q₂ K
    have hz₀Q2 := indCompSet_subset G Q₂ K hz₀K
    let KT := (G.induce T).connectedComponentMk ⟨z₀, hz₀Q2.1⟩
    have hKT_eq : indCompSet G T KT = indCompSet G Q₂ K := by
      ext w; constructor
      · intro hwKT
        obtain ⟨q⟩ := ConnectedComponent.exact hwKT.2.symm
        have hwalk : ∀ {r s : ↥T}, (G.induce T).Walk r s →
            r.1 ∈ indCompSet G T KT → r.1 ∈ indCompSet G Q₂ K →
            s.1 ∈ indCompSet G Q₂ K := by
          intro r s p
          induction p with
          | nil => exact fun _ h ↦ h
          | @cons p₁ p₂ _ hp₁₂ _ ih =>
            intro hp₁KT hp₁K
            have hp₂KT := indCompSet_closed_in hp₁KT p₂.2 (induce_adj.mp hp₁₂)
            have hp₂Q2 : p₂.1 ∈ Q₂ := ⟨p₂.2, fun hQ1 ↦ by
              have heq_cc : (G.induce T).connectedComponentMk ⟨p₂.1, hQ1.1⟩ =
                  (G.induce T).connectedComponentMk ⟨z₀, hz₀Q2.1⟩ := hp₂KT.2
              exact hz₀Q2.2 ⟨hz₀Q2.1, heq_cc ▸ hQ1.2⟩⟩
            exact ih hp₂KT (indCompSet_closed_in hp₁K hp₂Q2 (induce_adj.mp hp₁₂))
        exact hwalk q ⟨hz₀Q2.1, rfl⟩ hz₀K
      · intro hwK
        obtain ⟨q⟩ := (indCompSet_connected G Q₂ K).preconnected ⟨w, hwK⟩ ⟨z₀, hz₀K⟩
        have hwalk2 : ∀ {r s : ↥(indCompSet G Q₂ K)},
            (G.induce (indCompSet G Q₂ K)).Walk r s →
            (G.induce T).Reachable ⟨r.1, hQ2_sub r.2.1⟩ ⟨s.1, hQ2_sub s.2.1⟩ := by
          intro r s p
          induction p with
          | nil => exact Reachable.refl _
          | @cons p₁ p₂ _ hp₁₂ _ ih =>
            have hstep : (G.induce T).Adj ⟨p₁.1, hQ2_sub p₁.2.1⟩ ⟨p₂.1, hQ2_sub p₂.2.1⟩ :=
              induce_adj.mpr (induce_adj.mp hp₁₂)
            exact hstep.reachable.trans ih
        exact ⟨hQ2_sub hwK.1, ConnectedComponent.sound (hwalk2 q)⟩
    rw [← hKT_eq]
    exact hf1 KT
  have hQ2_ne : Q₂.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨z₂, hz₂Q2⟩ := hQ2_ne
  obtain ⟨q₀, hq₀K, hq₀_ab⟩ :=
    hQ2_comp_touch_ab ((G.induce Q₂).connectedComponentMk ⟨z₂, hz₂Q2⟩)
  have hq₀Q2 := indCompSet_subset G Q₂ _ hq₀K
  have hp3_0 : HasInducedPathInto G X (x 0) H₂ 3 := by
    rcases hq₀_ab with haq | hbq
    · exact mkHasInducedPathThree (hx_in_X 0) haH2 (hQ2_sub hq₀Q2).1 hx0a haq (hQ2_nx0 q₀ hq₀Q2)
    · exact mkHasInducedPathThree (hx_in_X 0) hbH2 (hQ2_sub hq₀Q2).1 hx0b hbq (hQ2_nx0 q₀ hq₀Q2)
  have hp3_1 : HasInducedPathInto G X (x 1) H₂ 3 :=
    mkHasInducedPathThree (hx_in_X 1) haH2 hbH2 hx1a hab hnx1b
  have hp3_2 : HasInducedPathInto G X (x 2) H₂ 3 :=
    mkHasInducedPathThree (hx_in_X 2) hbH2 haH2 hx2b hab.symm hnx2a
  obtain ⟨h₁, hh₁_eq, _⟩ := component_eq_one_of_all_three_indPathThree hpl h3 hfree hx_inj hX_eq
    hnc hH fun i ↦ by fin_cases i; exacts [hp3_0, hp3_1, hp3_2]
  have hH1_card1 : (cutCompSet G X H₁).ncard = 1 := by rw [hh₁_eq, Set.ncard_singleton]
  have hH2_ge7 : 7 ≤ (cutCompSet G X H₂).ncard := by omega
  have hQ1_le1 : Q₁.ncard ≤ 1 := by
    by_contra hgt1
    have hQ1_eq2 : Q₁.ncard = 2 := by omega
    obtain ⟨hncQ1, F₁, _, _, hF₁_eq, _⟩ :=
      hQ1_single_cut (Set.nonempty_of_ncard_ne_zero (by omega))
    have hall_ab_Q1 : ∀ z ∈ Q₁, G.Adj a z ∧ G.Adj b z := fun z hzQ1 ↦ by
      have hzF1 : z ∈ cutCompSet G Y_Q1 F₁ := hF₁_eq.symm ▸ hzQ1
      refine ⟨?_, ?_⟩
      · by_contra hnaz
        obtain ⟨z₁, z₂, hz1F, hz2F, haz1, hz12, haz2_ne, hnaz2⟩ := unpack_indPathThree
          (obs6_exists_indPathThree_of_nonadj_component hfree h3 (by decide) hYQ1_3 hncQ1 F₁
            (by simp [Y_Q1] : a ∈ Y_Q1) (u := ⟨z, hzF1.1⟩) hzF1.2 hnaz)
        have hz1Q : z₁ ∈ Q₁ := hF₁_eq ▸ hz1F
        have hz2Q : z₂ ∈ Q₁ := hF₁_eq ▸ hz2F
        exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X 1)
          (mkHasInducedPathFour (hx_in_X 1) haH2 (hQ1_sub hz1Q).1 (hQ1_sub hz2Q).1
            hx1a haz1 hz12 haz2_ne (hz1Q.2 z₁ ⟨hz1Q.1, rfl⟩).1 (hz2Q.2 z₂ ⟨hz2Q.1, rfl⟩).1 hnaz2)
      · by_contra hnbz
        obtain ⟨z₁, z₂, hz1F, hz2F, hbz1, hz12, hbz2_ne, hnbz2⟩ := unpack_indPathThree
          (obs6_exists_indPathThree_of_nonadj_component hfree h3 (by decide) hYQ1_3 hncQ1 F₁
            (by simp [Y_Q1] : b ∈ Y_Q1) (u := ⟨z, hzF1.1⟩) hzF1.2 hnbz)
        have hz1Q : z₁ ∈ Q₁ := hF₁_eq ▸ hz1F
        have hz2Q : z₂ ∈ Q₁ := hF₁_eq ▸ hz2F
        exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X 2)
          (mkHasInducedPathFour (hx_in_X 2) hbH2 (hQ1_sub hz1Q).1 (hQ1_sub hz2Q).1
            hx2b hbz1 hz12 hbz2_ne (hz1Q.2 z₁ ⟨hz1Q.1, rfl⟩).2 (hz2Q.2 z₂ ⟨hz2Q.1, rfl⟩).2 hnbz2)
    have hex_nx0 : ∃ z ∈ Q₁, ¬ G.Adj (x 0) z := by
      by_contra hall_x0; push Not at hall_x0
      have hsub_cn : Q₁ ⊆ {z : V | ∃ hz : z ∈ Y_Q1ᶜ,
          (G.induce Y_Q1ᶜ).connectedComponentMk ⟨z, hz⟩ = F₁ ∧ ∀ v ∈ Y_Q1, G.Adj v z} := by
        intro z hzQ1
        have hzF1 : z ∈ cutCompSet G Y_Q1 F₁ := hF₁_eq.symm ▸ hzQ1
        refine ⟨hzF1.1, hzF1.2, fun v hvY ↦ ?_⟩
        rcases hvY with rfl | rfl | rfl
        exacts [hall_x0 z hzQ1, (hall_ab_Q1 z hzQ1).1, (hall_ab_Q1 z hzQ1).2]
      have hle1 := (Set.ncard_le_ncard hsub_cn (Set.toFinite _)).trans
        (obs3_ncard_commonNeighbors_in_component_le_one hpl h3 (by decide) hYQ1_3 hncQ1 F₁)
      omega
    obtain ⟨z_n, hz_nQ, hnx0_zn⟩ := hex_nx0
    have hznF : z_n ∈ cutCompSet G Y_Q1 F₁ := hF₁_eq.symm ▸ hz_nQ
    obtain ⟨a₁, a₂, ha1F, ha2F, hx0_a1, ha12, hx0_a2_ne, hnx0_a2⟩ := unpack_indPathThree
      (obs6_exists_indPathThree_of_nonadj_component hfree h3 (by decide) hYQ1_3 hncQ1 F₁
        (by simp [Y_Q1] : x 0 ∈ Y_Q1) (u := ⟨z_n, hznF.1⟩) hznF.2 hnx0_zn)
    have ha1Q : a₁ ∈ Q₁ := hF₁_eq ▸ ha1F
    have ha2Q : a₂ ∈ Q₁ := hF₁_eq ▸ ha2F
    have hex_v12 : ∃ v ∈ Q₂, G.Adj (x 1) v ∨ G.Adj (x 2) v := by
      by_contra hnone; push Not at hnone
      exact hz₂Q2.2 ⟨hz₂Q2.1, fun u huK ↦ hnone u ⟨huK.1, fun huQ1 ↦
        hz₂Q2.2 ⟨hz₂Q2.1, huK.2.symm ▸ huQ1.2⟩⟩⟩
    obtain ⟨v, hvQ2, hv12⟩ := hex_v12
    rcases hv12 with hx1v | hx2v
    · exact mkInducedP5Absurd hfree hx1v.symm (hx_tri 1 0 (by decide)) hx0_a1 ha12
        (fun h ↦ (hQ2_sub hvQ2).1.1 (h ▸ hx_in_X 0))
        (fun h ↦ hvQ2.2 (h ▸ ha1Q))
        (fun h ↦ hvQ2.2 (h ▸ ha2Q))
        (fun h ↦ (hQ1_sub ha1Q).1.1 (h.symm ▸ hx_in_X 1))
        (fun h ↦ (hQ1_sub ha2Q).1.1 (h.symm ▸ hx_in_X 1)) hx0_a2_ne
        (fun h ↦ hQ2_nx0 v hvQ2 h.symm)
        (fun h ↦ hno_Q1_Q2 a₁ ha1Q v hvQ2 h.symm)
        (fun h ↦ hno_Q1_Q2 a₂ ha2Q v hvQ2 h.symm)
        (ha1Q.2 a₁ ⟨ha1Q.1, rfl⟩).1 (ha2Q.2 a₂ ⟨ha2Q.1, rfl⟩).1 hnx0_a2
    · exact mkInducedP5Absurd hfree hx2v.symm (hx_tri 2 0 (by decide)) hx0_a1 ha12
        (fun h ↦ (hQ2_sub hvQ2).1.1 (h ▸ hx_in_X 0))
        (fun h ↦ hvQ2.2 (h ▸ ha1Q))
        (fun h ↦ hvQ2.2 (h ▸ ha2Q))
        (fun h ↦ (hQ1_sub ha1Q).1.1 (h.symm ▸ hx_in_X 2))
        (fun h ↦ (hQ1_sub ha2Q).1.1 (h.symm ▸ hx_in_X 2)) hx0_a2_ne
        (fun h ↦ hQ2_nx0 v hvQ2 h.symm)
        (fun h ↦ hno_Q1_Q2 a₁ ha1Q v hvQ2 h.symm)
        (fun h ↦ hno_Q1_Q2 a₂ ha2Q v hvQ2 h.symm)
        (ha1Q.2 a₁ ⟨ha1Q.1, rfl⟩).2 (ha2Q.2 a₂ ⟨ha2Q.1, rfl⟩).2 hnx0_a2
  have hQ2_ge4 : 4 ≤ Q₂.ncard := by omega
  have hQ2_adj_ab : ∀ z ∈ Q₂, G.Adj a z ∨ G.Adj b z := by
    intro z hzQ2
    by_contra hnab; push Not at hnab
    let K := (G.induce Q₂).connectedComponentMk ⟨z, hzQ2⟩
    let Nab : Set V := (G.neighborSet a ∪ G.neighborSet b) ∩ indCompSet G Q₂ K
    obtain ⟨w₀, hw₀K, hw₀_ab⟩ := hQ2_comp_touch_ab K
    obtain ⟨d, hd1, p, hp0, hpd, hpK, hp_int, _, _⟩ := exists_induced_path_between_sets
      (A := Nab) (B := {z}) (indCompSet_connected G Q₂ K) Set.inter_subset_right
      (Set.singleton_subset_iff.mpr ⟨hzQ2, rfl⟩)
      ⟨w₀, hw₀_ab, hw₀K⟩ ⟨z, rfl⟩
      (Set.disjoint_singleton_right.mpr fun h ↦ h.1.elim hnab.1 hnab.2)
    rw [Set.mem_singleton_iff] at hpd
    have hp0_Q2 := indCompSet_subset G Q₂ K (hpK ⟨0, Nat.succ_pos d⟩)
    have hp1_K := hpK ⟨1, by omega⟩
    have hp1_Q2 := indCompSet_subset G Q₂ K hp1_K
    have hp1_not_ab : ¬ G.Adj a (p ⟨1, by omega⟩) ∧ ¬ G.Adj b (p ⟨1, by omega⟩) := by
      by_cases hd_eq1 : d = 1
      · have heq : (⟨1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hd_eq1.symm
        rw [heq, hpd]; exact hnab
      · have hnot := (hp_int ⟨1, by omega⟩ Nat.zero_lt_one (show 1 < d by omega)).1
        exact ⟨fun ha ↦ hnot ⟨Or.inl ha, hp1_K⟩, fun hb ↦ hnot ⟨Or.inr hb, hp1_K⟩⟩
    rcases hp0.1 with hap0 | hbp0
    · exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X 0)
        (mkHasInducedPathFour (hx_in_X 0) haH2 (hQ2_sub hp0_Q2).1 (hQ2_sub hp1_Q2).1
          hx0a hap0 (p.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
          (fun h ↦ (hQ2_sub hp1_Q2).2 (Or.inl h.symm))
          (hQ2_nx0 _ hp0_Q2) (hQ2_nx0 _ hp1_Q2) hp1_not_ab.1)
    · exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X 0)
        (mkHasInducedPathFour (hx_in_X 0) hbH2 (hQ2_sub hp0_Q2).1 (hQ2_sub hp1_Q2).1
          hx0b hbp0 (p.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
          (fun h ↦ (hQ2_sub hp1_Q2).2 (Or.inr h.symm))
          (hQ2_nx0 _ hp0_Q2) (hQ2_nx0 _ hp1_Q2) hp1_not_ab.2)
  have hA_x2 : ∀ z ∈ Q₂, ¬ G.Adj b z → G.Adj (x 2) z := fun z hzQ hnbz ↦ by
    have haz := (hQ2_adj_ab z hzQ).resolve_right hnbz
    by_contra hnx2z
    exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X 2)
      (mkHasInducedPathFour (hx_in_X 2) hbH2 haH2 (hQ2_sub hzQ).1 hx2b hab.symm haz
        (fun h ↦ (hQ2_sub hzQ).2 (Or.inr h.symm)) hnx2a hnx2z hnbz)
  have hB_x1 : ∀ z ∈ Q₂, ¬ G.Adj a z → G.Adj (x 1) z := fun z hzQ hnaz ↦ by
    have hbz := (hQ2_adj_ab z hzQ).resolve_left hnaz
    by_contra hnx1z
    exact obs4_no_indPathFour_from_cut hfree h3 (by decide) hX3 hnc H₂ (hx_in_X 1)
      (mkHasInducedPathFour (hx_in_X 1) haH2 hbH2 (hQ2_sub hzQ).1 hx1a hab hbz
        (fun h ↦ (hQ2_sub hzQ).2 (Or.inl h.symm)) hnx1b hnx1z hnaz)
  have hAB_disj_empty : ¬ ((∃ z ∈ Q₂, ¬ G.Adj b z) ∧ (∃ z ∈ Q₂, ¬ G.Adj a z)) := by
    rintro ⟨⟨vA, hvAQ, hnb_vA⟩, ⟨vB, hvBQ, hna_vB⟩⟩
    have ha_vA := (hQ2_adj_ab vA hvAQ).resolve_right hnb_vA
    have hb_vB := (hQ2_adj_ab vB hvBQ).resolve_left hna_vB
    have hne_AB : vA ≠ vB := fun h ↦ hna_vB (h ▸ ha_vA)
    exact not_k5_three_sing_two_conn hpl (C₃ := {x 1, vB}) (C₄ := {x 2, vA}) hx0a hx0b hab
      ⟨x 1, Or.inl rfl⟩ ⟨x 2, Or.inl rfl⟩
      (pair_connected (hB_x1 vB hvBQ hna_vB)) (pair_connected (hA_x2 vA hvAQ hnb_vA))
      (Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
        rcases hz1 with rfl | rfl <;> rcases hz2 with h2 | rfl
        · exact hx_inj.ne (by decide : (1 : Fin 3) ≠ 2) h2
        · exact (hQ2_sub hvAQ).1.1 (hx_in_X 1)
        · exact (hQ2_sub hvBQ).1.1 (h2 ▸ hx_in_X 2)
        · exact hne_AB rfl)
      (by
        rintro z ((rfl | rfl) | (rfl | rfl))
        · exact ⟨hx_inj.ne (by decide), fun h ↦ haH2.1 (h ▸ hx_in_X 1),
            fun h ↦ hbH2.1 (h ▸ hx_in_X 1)⟩
        · exact ⟨fun h ↦ (hQ2_sub hvBQ).1.1 (h ▸ hx_in_X 0),
            fun h ↦ (hQ2_sub hvBQ).2 (Or.inl h), fun h ↦ (hQ2_sub hvBQ).2 (Or.inr h)⟩
        · exact ⟨hx_inj.ne (by decide), fun h ↦ haH2.1 (h ▸ hx_in_X 2),
            fun h ↦ hbH2.1 (h ▸ hx_in_X 2)⟩
        · exact ⟨fun h ↦ (hQ2_sub hvAQ).1.1 (h ▸ hx_in_X 0),
            fun h ↦ (hQ2_sub hvAQ).2 (Or.inl h), fun h ↦ (hQ2_sub hvAQ).2 (Or.inr h)⟩)
      ⟨x 1, Or.inl rfl, hx_tri 0 1 (by decide)⟩ ⟨x 1, Or.inl rfl, hx1a.symm⟩
      ⟨vB, Or.inr rfl, hb_vB⟩
      ⟨x 2, Or.inl rfl, hx_tri 0 2 (by decide)⟩ ⟨vA, Or.inr rfl, ha_vA⟩
      ⟨x 2, Or.inl rfl, hx2b.symm⟩
      ⟨x 1, Or.inl rfl, x 2, Or.inl rfl, hx_tri 1 2 (by decide)⟩
  by_cases hA_ne : ∃ z ∈ Q₂, ¬ G.Adj b z
  · have hB_emp : ∀ z ∈ Q₂, G.Adj a z := fun z hzQ ↦ by
      by_contra hnaz; exact hAB_disj_empty ⟨hA_ne, ⟨z, hzQ, hnaz⟩⟩
    exact branchA_refute_only_side hpl h3 hfree hX3 (hx_in_X 0) (hx_in_X 1) (hx_in_X 2)
      (hx_tri 0 1 (by decide)) (hx_tri 0 2 (by decide)) (hx_tri 1 2 (by decide))
      hnc hH hpart0 haH2 hbH2 hab hx0a hx1a hnx2a hx0b hnx1b hx2b
      (fun _ h ↦ hQ1_sub h) (fun _ h ↦ hQ2_sub h) hpartH2 hno_Q1_Q2 hQ2_nx0 hQ2_ge4
      hB_emp hA_x2 hA_ne
  · push Not at hA_ne
    by_cases hB_ne : ∃ z ∈ Q₂, ¬ G.Adj a z
    · exact branchA_refute_only_side hpl h3 hfree hX3 (hx_in_X 0) (hx_in_X 2) (hx_in_X 1)
        (hx_tri 0 2 (by decide)) (hx_tri 0 1 (by decide)) (hx_tri 2 1 (by decide))
        hnc hH hpart0 hbH2 haH2 hab.symm hx0b hx2b hnx1b hx0a hnx2a hx1a
        (fun _ h ↦ by
          have ⟨h1, h2⟩ := hQ1_sub h
          exact ⟨h1, fun hba ↦ h2 (hba.elim Or.inr Or.inl)⟩)
        (fun _ h ↦ by
          have ⟨h1, h2⟩ := hQ2_sub h
          exact ⟨h1, fun hba ↦ h2 (hba.elim Or.inr Or.inl)⟩)
        (fun z hz ↦ by
          rcases hpartH2 z hz with rfl | rfl | h1 | h2
          exacts [Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr (Or.inl h1)),
            Or.inr (Or.inr (Or.inr h2))])
        hno_Q1_Q2 hQ2_nx0 hQ2_ge4 hA_ne hB_x1 hB_ne
    · push Not at hB_ne
      have hex_v12 : ∃ v ∈ Q₂, G.Adj (x 1) v ∨ G.Adj (x 2) v := by
        by_contra hnone; push Not at hnone
        exact hz₂Q2.2 ⟨hz₂Q2.1, fun u huK ↦ hnone u ⟨huK.1, fun huQ1 ↦
          hz₂Q2.2 ⟨hz₂Q2.1, huK.2.symm ▸ huQ1.2⟩⟩⟩
      have hkill_C : ∀ (a₀ b₀ u₁ u₂ : V), a₀ ∈ cutCompSet G X H₂ → b₀ ∈ cutCompSet G X H₂ →
          G.Adj a₀ b₀ → G.Adj (x 0) a₀ → G.Adj (x 0) b₀ →
          u₁ ∈ X → u₂ ∈ X → G.Adj (x 0) u₁ → G.Adj (x 0) u₂ →
          G.Adj u₁ u₂ → G.Adj u₁ a₀ → G.Adj u₂ b₀ →
          (∀ z ∈ Q₂, G.Adj a₀ z ∧ G.Adj b₀ z ∧ z ≠ a₀ ∧ z ≠ b₀) →
          (∀ z ∈ cutCompSet G X H₂, z = a₀ ∨ z = b₀ ∨ z ∈ Q₁ ∨ z ∈ Q₂) →
          (∀ w : V, w ∈ X → w = x 0 ∨ w = u₁ ∨ w = u₂) →
          (∃ v ∈ Q₂, G.Adj u₁ v) → False := by
        intro a₀ b₀ u₁ u₂ ha0H hb0H hab0 hx0a0 hx0b0 hu₁X hu₂X hx0u1 hx0u2 hu12 hu1a0 hu2b0
          hQ2_all hpartH2' hX_split ⟨v, hvQ2, hu1v⟩
        have hv_uniq1 : ∀ z ∈ Q₂, G.Adj u₁ z → z = v := fun z hzQ hu1z ↦ by
          by_contra hzv
          exact not_k33_singletons hpl (u₀ := a₀) (u₁ := b₀) (u₂ := u₁)
            (v₀ := x 0) (v₁ := v) (v₂ := z) hab0.ne (fun h ↦ ha0H.1 (h ▸ hu₁X))
            (fun h ↦ hb0H.1 (h ▸ hu₁X))
            (fun h ↦ (hQ2_sub hvQ2).1.1 (h ▸ hx_in_X 0))
            (fun h ↦ (hQ2_sub hzQ).1.1 (h ▸ hx_in_X 0)) (Ne.symm hzv)
            hx0a0.symm (hQ2_all v hvQ2).1 (hQ2_all z hzQ).1
            hx0b0.symm (hQ2_all v hvQ2).2.1 (hQ2_all z hzQ).2.1
            hx0u1.symm hu1v hu1z
        have hno_u2_other : ∀ z ∈ Q₂, z ≠ v → ¬ G.Adj u₂ z := fun z hzQ hzv hu2z ↦
          not_k5_three_sing_two_conn hpl (C₃ := {u₁, v}) (C₄ := {u₂, z}) hx0a0 hx0b0 hab0
            ⟨u₁, Or.inl rfl⟩ ⟨u₂, Or.inl rfl⟩
            (pair_connected hu1v) (pair_connected hu2z)
            (Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
              rcases ht1 with rfl | rfl <;> rcases ht2 with h2 | rfl
              · exact hu12.ne h2
              · exact (hQ2_sub hzQ).1.1 hu₁X
              · exact (hQ2_sub hvQ2).1.1 (h2 ▸ hu₂X)
              · exact hzv.symm rfl)
            (by
              rintro t ((ht1 | htv) | (ht2 | htz))
              · rw [ht1]
                exact ⟨hx0u1.ne.symm, hu1a0.ne, fun h ↦ hb0H.1 (h ▸ hu₁X)⟩
              · rw [htv]
                exact ⟨fun h ↦ (hQ2_sub hvQ2).1.1 (h ▸ hx_in_X 0),
                  (hQ2_all v hvQ2).2.2.1, (hQ2_all v hvQ2).2.2.2⟩
              · rw [ht2]
                exact ⟨hx0u2.ne.symm, fun h ↦ ha0H.1 (h ▸ hu₂X), hu2b0.ne⟩
              · rw [htz]
                exact ⟨fun h ↦ (hQ2_sub hzQ).1.1 (h ▸ hx_in_X 0),
                  (hQ2_all z hzQ).2.2.1, (hQ2_all z hzQ).2.2.2⟩)
            ⟨u₁, Or.inl rfl, hx0u1⟩ ⟨u₁, Or.inl rfl, hu1a0.symm⟩
            ⟨v, Or.inr rfl, (hQ2_all v hvQ2).2.1⟩
            ⟨u₂, Or.inl rfl, hx0u2⟩ ⟨z, Or.inr rfl, (hQ2_all z hzQ).1⟩
            ⟨u₂, Or.inl rfl, hu2b0.symm⟩
            ⟨u₁, Or.inl rfl, u₂, Or.inl rfl, hu12⟩
        let S_rem : Set V := Q₂ \ {v}
        have hS_ge3 : 3 ≤ S_rem.ncard := by
          dsimp only [S_rem]
          have := Set.ncard_sdiff_singleton_add_one hvQ2 (Set.toFinite _)
          omega
        let Z_abv : Set V := {a₀, b₀, v}
        let z_abv : Fin 3 → V | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => b₀ | ⟨_ + 2, _⟩ => v
        have hzabv_inj : Function.Injective z_abv := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp only [z_abv] at hij
          exacts [rfl, False.elim (hab0.ne hij), False.elim ((hQ2_all v hvQ2).2.2.1 hij.symm),
            False.elim (hab0.ne hij.symm), rfl, False.elim ((hQ2_all v hvQ2).2.2.2 hij.symm),
            False.elim ((hQ2_all v hvQ2).2.2.1 hij), False.elim ((hQ2_all v hvQ2).2.2.2 hij), rfl]
        have hzabv_tri : ∀ i j : Fin 3, i ≠ j → G.Adj (z_abv i) (z_abv j) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp only [z_abv]
          exacts [(hij rfl).elim, hab0, (hQ2_all v hvQ2).1,
            hab0.symm, (hij rfl).elim, (hQ2_all v hvQ2).2.1,
            (hQ2_all v hvQ2).1.symm, (hQ2_all v hvQ2).2.1.symm, (hij rfl).elim]
        have hZabv_3 : Z_abv.ncard = 3 := ncard_eq_three_of_fin3_inj hzabv_inj rfl
        have hS_closed : ∀ ⦃p q : V⦄, p ∈ S_rem → q ∉ S_rem → G.Adj p q → q ∈ Z_abv := by
          intro p q ⟨hpQ2, hpv⟩ hq_not hpq
          rcases hpart0 q with hqX | hqH1 | hqH2
          · rcases hX_split q hqX with rfl | rfl | rfl
            · exact (hQ2_nx0 p hpQ2 hpq.symm).elim
            · exact (hpv (hv_uniq1 p hpQ2 hpq.symm)).elim
            · exact (hno_u2_other p hpQ2 hpv hpq.symm).elim
          · exact (not_adj_cutCompSet_of_ne hH.symm (hQ2_sub hpQ2).1 hqH1 hpq).elim
          · rcases hpartH2' q hqH2 with rfl | rfl | hqQ1 | hqQ2
            · simp [Z_abv]
            · simp [Z_abv]
            · exact (hno_Q1_Q2 q hqQ1 p hpQ2 hpq.symm).elim
            · by_cases hqv : q = v
              · simp [Z_abv, hqv]
              · exact (hq_not ⟨hqQ2, hqv⟩).elim
        have hKS_cut : ∀ K : (G.induce S_rem).ConnectedComponent,
            ¬ (G.induce Z_abvᶜ).Connected ∧
            ∃ E : (G.induce Z_abvᶜ).ConnectedComponent,
              cutCompSet G Z_abv E = indCompSet G S_rem K := fun K ↦
          cutCompSet_of_closed_outside (Y := Z_abv) (w := x 0)
            (indCompSet_nonempty G S_rem K) (indCompSet_connected G S_rem K)
            (Set.disjoint_left.mpr fun z hzK hzZ ↦ by
              have hzS := indCompSet_subset G S_rem K hzK
              rcases hzZ with rfl | rfl | rfl
              · exact (hQ2_all _ hzS.1).2.2.1 rfl
              · exact (hQ2_all _ hzS.1).2.2.2 rfl
              · exact hzS.2 rfl)
            (by
              rintro (h | h | h)
              exacts [ha0H.1 (h ▸ hx_in_X 0), hb0H.1 (h ▸ hx_in_X 0),
                (hQ2_sub hvQ2).1.1 (h ▸ hx_in_X 0)])
            (fun hx0K ↦ (hQ2_sub (indCompSet_subset G S_rem K hx0K).1).1.1 (hx_in_X 0))
            (fun p q hpK hq_notK hpq ↦ by
              have hpS := indCompSet_subset G S_rem K hpK
              by_cases hqS : q ∈ S_rem
              · exact (hq_notK (indCompSet_closed_in hpK hqS hpq)).elim
              · exact hS_closed hpS hqS hpq)
        obtain ⟨s₀, hs₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S_rem.ncard ≠ 0)
        let KS₀ := (G.induce S_rem).connectedComponentMk ⟨s₀, hs₀⟩
        obtain ⟨hncZ, E₁, hE₁⟩ := hKS_cut KS₀
        obtain ⟨E₂, hE₂, hallE, hpartE, _⟩ := two_components_of_three_cut hpl h3 hZabv_3 hncZ E₁
        have hX_sub_E2 : X ⊆ cutCompSet G Z_abv E₂ := fun t htX ↦ by
          rcases hpartE t with hZ | h1 | h2
          · rcases hZ with rfl | rfl | rfl
            · exact (ha0H.1 htX).elim
            · exact (hb0H.1 htX).elim
            · exact ((hQ2_sub hvQ2).1.1 htX).elim
          · exact ((hQ2_sub (indCompSet_subset G S_rem KS₀ (hE₁ ▸ h1)).1).1.1 htX).elim
          · exact h2
        have hS_eq_E1 : S_rem = cutCompSet G Z_abv E₁ := by
          ext z; constructor
          · intro hzS
            let Kz := (G.induce S_rem).connectedComponentMk ⟨z, hzS⟩
            obtain ⟨_, Ez, hEz⟩ := hKS_cut Kz
            have hEz_eq1 : Ez = E₁ := (hallE Ez).resolve_right fun heq ↦
              (hQ2_sub (indCompSet_subset G S_rem Kz (hEz ▸ heq ▸ hX_sub_E2 (hx_in_X 0))).1).1.1
                (hx_in_X 0)
            exact hEz_eq1 ▸ hEz.symm ▸ ⟨hzS, rfl⟩
          · exact fun hzE1 ↦ indCompSet_subset G S_rem KS₀ (hE₁ ▸ hzE1)
        have hE1_ncard : (cutCompSet G Z_abv E₁).ncard = S_rem.ncard :=
          congrArg Set.ncard hS_eq_E1.symm
        have hE2_ge3 : 3 ≤ (cutCompSet G Z_abv E₂).ncard := by
          have := Set.ncard_le_ncard hX_sub_E2 (Set.toFinite _)
          omega
        exact no_both_components_ge_three hpl h3 hfree hzabv_inj hzabv_tri
          (show Z_abv = {z_abv 0, z_abv 1, z_abv 2} from rfl) hncZ hE₂.symm (by omega) hE2_ge3
      rcases hex_v12 with ⟨v, hvQ2, hv1 | hv2⟩
      · exact hkill_C a b (x 1) (x 2) haH2 hbH2 hab hx0a hx0b (hx_in_X 1) (hx_in_X 2)
          (hx_tri 0 1 (by decide)) (hx_tri 0 2 (by decide)) (hx_tri 1 2 (by decide)) hx1a hx2b
          (fun z hz ↦ ⟨hB_ne z hz, hA_ne z hz, fun h ↦ (hQ2_sub hz).2 (Or.inl h),
            fun h ↦ (hQ2_sub hz).2 (Or.inr h)⟩)
          hpartH2 (fun w hw ↦ by rw [hX_eq] at hw; exact hw) ⟨v, hvQ2, hv1⟩
      · exact hkill_C b a (x 2) (x 1) hbH2 haH2 hab.symm hx0b hx0a (hx_in_X 2) (hx_in_X 1)
          (hx_tri 0 2 (by decide)) (hx_tri 0 1 (by decide)) (hx_tri 2 1 (by decide)) hx2b hx1a
          (fun z hz ↦ ⟨hA_ne z hz, hB_ne z hz, fun h ↦ (hQ2_sub hz).2 (Or.inr h),
            fun h ↦ (hQ2_sub hz).2 (Or.inl h)⟩)
          (fun z hz ↦ by
            rcases hpartH2 z hz with rfl | rfl | h1 | h2
            exacts [Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr (Or.inl h1)),
              Or.inr (Or.inr (Or.inr h2))])
          (fun w hw ↦ by
            rw [hX_eq] at hw
            rcases hw with h0 | h1 | h2
            exacts [Or.inl h0, Or.inr (Or.inr h1), Or.inr (Or.inl h2)])
          ⟨v, hvQ2, hv2⟩

end Subcase22

end Papers.arxiv_2604_25829
