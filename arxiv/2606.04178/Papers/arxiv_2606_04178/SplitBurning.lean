module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Guillaume and Tyriana Williams, "A
   Structural Approach to Burning Number", arXiv:2606.04178 (v3), https://arxiv.org/abs/2606.04178.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BurningBounds
public import Papers.arxiv_2606_04178.MaxDegreeTwo

/-!
# Burning Number of Connected and Disconnected Split Graphs

Formalizes Section 3.2 of Jean Guillaume and Tyriana Williams, *A Structural Approach to Burning
Number* (`arXiv:2606.04178v3`):
- **Theorem 3.2**: every connected finite split graph `G` has radius at
  most `2`, satisfies `G.burningNumber ≤ 3`, satisfies `G.burningNumber = 3 ↔ G.maxDegree + 2 <
  Fintype.card V` (equivalently `G.maxDegree < Fintype.card V - 2`) on `[Nontrivial V]`, and is
  well-burnable (`Papers.arxiv_2606_04178.IsSplit.isWellBurnable`).
- **Corollary 3.3**: every connected finite threshold graph is well-burnable via
  `SimpleGraph.IsThresholdGraph.isSplit`.
- **Disconnected split component decomposition & Theorem 3.4**: every split graph has at most one
  nontrivial connected component — either `G = ⊥` (Case 1, `G.burningNumber = Fintype.card V`), or
  `G ≠ ⊥` decomposes up to canonical graph isomorphism as `(G.induce G.support) ⊕g ⊥` onto its
  nontrivial connected split component `(G.induce G.support)` together with `k` isolated vertices
  `{v // v ∉ G.support}` (Case 2), where:
  - if `k ≤ 2`, `G.burningNumber ≤ 3` unconditionally;
  - if `3 ≤ k`, `G.burningNumber = k + 1` unconditionally.

## Main declarations

- `Papers.arxiv_2606_04178.IsSplit.radius_le_two`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_le_three`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_eq_three_iff`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_eq_three_only_if_maxDegree_lt`,
  `Papers.arxiv_2606_04178.IsSplit.isWellBurnable`
- `Papers.arxiv_2606_04178.IsThresholdGraph.isWellBurnable_of_isSplit`
- `Papers.arxiv_2606_04178.IsSplit.reachable_of_adj_of_adj`,
  `Papers.arxiv_2606_04178.IsSplit.eq_of_connectedComponent_nontrivial`,
  `Papers.arxiv_2606_04178.IsSplit.connected_induce_support`,
  `Papers.arxiv_2606_04178.isoInduceSupportSumBot`
- `Papers.arxiv_2606_04178.burningNumber_sum_bot_of_exists_edist_le_two`,
  `Papers.arxiv_2606_04178.burningNumber_sum_bot_of_isSplit_connected`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_of_eq_bot`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_le_three_of_ncard_isolated_le_two`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_eq_ncard_isolated_add_one_of_three_le`,
  `Papers.arxiv_2606_04178.IsSplit.disconnected_burningNumber_cases`
- `Papers.arxiv_2606_04178.burningNumber_sunSixGraph_eq_three`,
  `Papers.arxiv_2606_04178.burningNumber_pathFour_sum_two_bot`,
  `Papers.arxiv_2606_04178.burningNumber_pathFour_sum_three_bot`

## Source correspondence

- Section 3.2, Theorem 3.2 (`\label{Connectedsplit}`, `arXiv:2606.04178v3`) & post-proof consequence
  that connected split graphs are well-burnable:
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_le_three`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_eq_three_iff`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_eq_three_only_if_maxDegree_lt`,
  `Papers.arxiv_2606_04178.IsSplit.isWellBurnable`.
- Section 3.2, Corollary 3.3 (`arXiv:2606.04178v3`):
  `Papers.arxiv_2606_04178.IsThresholdGraph.isWellBurnable_of_isSplit`.
- Section 3.2, component structure & Theorem 3.4 (`arXiv:2606.04178v3`, lines 296–314):
  `Papers.arxiv_2606_04178.IsSplit.eq_of_connectedComponent_nontrivial`,
  `Papers.arxiv_2606_04178.IsSplit.connected_induce_support`,
  `Papers.arxiv_2606_04178.isoInduceSupportSumBot`,
  `Papers.arxiv_2606_04178.burningNumber_sum_bot_of_isSplit_connected`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_of_eq_bot`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_le_three_of_ncard_isolated_le_two`,
  `Papers.arxiv_2606_04178.IsSplit.burningNumber_eq_ncard_isolated_add_one_of_three_le`,
  `Papers.arxiv_2606_04178.IsSplit.disconnected_burningNumber_cases`.

## Formalization Notes

None (in Section 3.2).
-/

@[expose] public section

namespace Papers.arxiv_2606_04178

open SimpleGraph

/-! ### Connected Split Graphs: Radius, Burning Number, and Well-Burnability -/

section ConnectedSplit

variable {V : Type*}

/-- Every connected split graph has a vertex within extended distance at most `2` of all vertices
(choosing any vertex in a nonempty clique part `K` of a split partition `(K, I)`, or the unique
vertex when `K = ∅`). -/
theorem IsSplit.exists_forall_edist_le_two {G : SimpleGraph V} (hsplit : G.IsSplit)
    (hconn : G.Connected) : ∃ u : V, ∀ v : V, G.edist u v ≤ 2 := by
  obtain ⟨K, I, hKI⟩ := hsplit
  by_cases hKne : K.Nonempty
  · obtain ⟨u, huK⟩ := hKne
    refine ⟨u, fun v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; simp
    · rcases hKI.mem_or_mem v with hvK | hvI
      · exact (edist_le (Adj.toWalk (hKI.isClique huK hvK huv))).trans (by simp)
      · obtain ⟨p⟩ := hconn v u
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ w _ hvw _ =>
          have hwK : w ∈ K := (hKI.mem_or_mem w).resolve_right fun hwI ↦
            hKI.isIndepSet hvI hwI hvw.ne hvw
          by_cases huw : u = w
          · subst huw
            exact (edist_le (Adj.toWalk hvw.symm)).trans (by simp)
          · exact (edist_le (Walk.cons (hKI.isClique huK hwK huw) (Adj.toWalk hvw.symm))).trans
              (by simp)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    have hI_univ : I = Set.univ := by simpa [hKne] using hKI.union_eq_univ
    obtain ⟨u⟩ := hconn.nonempty
    refine ⟨u, fun v ↦ ?_⟩
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => simp
    | @cons _ w _ huw _ =>
      exact False.elim (hKI.isIndepSet (hI_univ ▸ Set.mem_univ u)
        (hI_univ ▸ Set.mem_univ w) huw.ne huw)

/-- Every connected split graph has extended radius `G.radius ≤ 2`. -/
theorem IsSplit.radius_le_two {G : SimpleGraph V} (hsplit : G.IsSplit) (hconn : G.Connected) :
    G.radius ≤ 2 := by
  obtain ⟨u, hu⟩ := IsSplit.exists_forall_edist_le_two hsplit hconn
  exact (radius_le_eccent (u := u)).trans (iSup_le hu)

/-- Every connected finite split graph `G` satisfies `G.burningNumber ≤ 3`. -/
theorem IsSplit.burningNumber_le_three [Fintype V] {G : SimpleGraph V} (hsplit : G.IsSplit)
    (hconn : G.Connected) : G.burningNumber ≤ 3 := by
  obtain ⟨u, hu⟩ := IsSplit.exists_forall_edist_le_two hsplit hconn
  exact burningNumber_le_succ_of_forall_edist_le hu

/-- On any nontrivial finite connected split graph `G`, `G.burningNumber = 3` holds if and only if
`G.maxDegree < Fintype.card V - 2` (equivalently `G.maxDegree + 2 < Fintype.card V`). -/
theorem IsSplit.burningNumber_eq_three_iff [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hsplit : G.IsSplit) (hconn : G.Connected) :
    G.burningNumber = 3 ↔ G.maxDegree < Fintype.card V - 2 := by
  have hle3 : G.burningNumber ≤ 3 := IsSplit.burningNumber_le_three hsplit hconn
  have hge2 : 2 ≤ G.burningNumber := two_le_burningNumber G
  have h2_iff : G.burningNumber = 2 ↔ Fintype.card V - 2 ≤ G.maxDegree :=
    burningNumber_eq_two_iff_card_sub_two_le_maxDegree
  omega

/-- For any finite simple graph `G`, `G.burningNumber = 3` implies
`G.maxDegree < Fintype.card V - 2` (holding unconditionally without `[Nontrivial V]`, since
`G.burningNumber = 3` itself forces `3 ≤ Fintype.card V`). -/
theorem IsSplit.burningNumber_eq_three_only_if_maxDegree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.burningNumber = 3) :
    G.maxDegree < Fintype.card V - 2 := by
  have hcard : 3 ≤ Fintype.card V := hG ▸ G.burningNumber_le_card
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnot2 : ¬ (Fintype.card V - 2 ≤ G.maxDegree) := fun hge ↦ by
    have hb2 : G.burningNumber = 2 := burningNumber_eq_two_iff_card_sub_two_le_maxDegree.mpr hge
    omega
  omega

/-- Every connected finite split graph `G` is well-burnable (`G.burningNumber ≤ ⌈√|V|⌉₊`). -/
theorem IsSplit.isWellBurnable [Fintype V] {G : SimpleGraph V} (hsplit : G.IsSplit)
    (hconn : G.Connected) : G.IsWellBurnable := by
  rcases le_or_gt (Fintype.card V) 4 with hle4 | hgt4
  · rcases le_or_gt (Fintype.card V) 2 with hle2 | h34
    · exact isWellBurnable_of_card_le_two G hle2
    · classical
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hdeg2 : ∃ v : V, 2 ≤ G.degree v := by
        by_contra! hlt2
        have hsum : ∑ x : V, G.degree x ≤ Fintype.card V := by
          calc
            ∑ x : V, G.degree x ≤ ∑ _x : V, 1 :=
              Finset.sum_le_sum fun x _ ↦ by have := hlt2 x; omega
            _ = Fintype.card V := by simp
        obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
        have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
        have hG_edges : T.edgeFinset.card ≤ G.edgeFinset.card :=
          Finset.card_le_card (edgeFinset_mono hTG)
        have h2e := G.sum_degrees_eq_twice_card_edges
        omega
      obtain ⟨v, hv⟩ := hdeg2
      have hbn2 : G.burningNumber ≤ 2 :=
        burningNumber_le_two_of_card_le_degree_add_two (v := v) (by omega)
      have hceil : 2 ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ := by
        refine Nat.succ_le_of_lt ?_
        rw [← not_le, Nat.ceil_le, Real.sqrt_le_iff]
        intro h
        have h1 : (Fintype.card V : ℝ) ≤ (1 : ℕ) ^ 2 := by simpa using h.2
        have h2 : Fintype.card V ≤ 1 := by exact_mod_cast h1
        omega
      exact hbn2.trans hceil
  · have hbn3 : G.burningNumber ≤ 3 := IsSplit.burningNumber_le_three hsplit hconn
    have hceil3 : 3 ≤ ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊ := by
      refine Nat.succ_le_of_lt ?_
      rw [← not_le, Nat.ceil_le, Real.sqrt_le_iff]
      intro h
      have h1 : (Fintype.card V : ℝ) ≤ ((2 : ℕ) : ℝ) ^ 2 := by simpa using h.2
      have h2 : Fintype.card V ≤ 2 ^ 2 := by exact_mod_cast h1
      omega
    exact hbn3.trans hceil3

/-- Every connected finite threshold graph is well-burnable, deduced directly from
`IsThresholdGraph.isSplit` and `IsSplit.isWellBurnable`. -/
theorem IsThresholdGraph.isWellBurnable_of_isSplit [Fintype V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) (hconn : G.Connected) : G.IsWellBurnable :=
  IsSplit.isWellBurnable hG.isSplit hconn

end ConnectedSplit

/-! ### Disconnected Split Graphs and Component Decomposition -/

section DisconnectedSplit

variable {V : Type*}

/-- Canonical graph isomorphism decomposing any simple graph `G` into the disjoint sum of the
induced graph on its non-isolated vertices `G.support` and the edgeless graph `⊥` on its isolated
vertices `{v : V // v ∉ G.support}`. -/
noncomputable def isoInduceSupportSumBot (G : SimpleGraph V) :
    G ≃g (G.induce G.support) ⊕g (⊥ : SimpleGraph {v : V // v ∉ G.support}) := by
  classical
  let e : V ≃ G.support ⊕ {v : V // v ∉ G.support} :=
    { toFun := fun v ↦ if hv : v ∈ G.support then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩
      invFun := fun | .inl x => x.1 | .inr y => y.1
      left_inv := fun v ↦ by by_cases hv : v ∈ G.support <;> simp [hv]
      right_inv := fun | .inl x => by simp [x.2] | .inr y => by simp [y.2] }
  refine ⟨e, fun {u w} ↦ ?_⟩
  by_cases hu : u ∈ G.support <;> by_cases hw : w ∈ G.support
  · simp [e, hu, hw]
  · refine ⟨fun h ↦ ?_, fun (hadj : G.Adj u w) ↦ (hw hadj.right_mem_support).elim⟩
    have heu : e u = .inl ⟨u, hu⟩ := by simp [e, hu]
    have hew : e w = .inr ⟨w, hw⟩ := by simp [e, hw]
    rw [heu, hew] at h
    exact (not_adj_sum_inl_inr _ _ h).elim
  · refine ⟨fun h ↦ ?_, fun (hadj : G.Adj u w) ↦ (hu hadj.left_mem_support).elim⟩
    have heu : e u = .inr ⟨u, hu⟩ := by simp [e, hu]
    have hew : e w = .inl ⟨w, hw⟩ := by simp [e, hw]
    rw [heu, hew] at h
    exact (not_adj_sum_inl_inr _ _ h.symm).elim
  · refine ⟨fun h ↦ ?_, fun (hadj : G.Adj u w) ↦ (hu hadj.left_mem_support).elim⟩
    have heu : e u = .inr ⟨u, hu⟩ := by simp [e, hu]
    have hew : e w = .inr ⟨w, hw⟩ := by simp [e, hw]
    rw [heu, hew] at h
    simp at h

/-- In any split graph `G`, the endpoints of any two edges belong to the same connected component
(since `G` is `2K₂`-free). -/
theorem IsSplit.reachable_of_adj_of_adj {G : SimpleGraph V} (hG : G.IsSplit) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) : G.Reachable u₁ u₂ := by
  obtain ⟨K, I, hKI⟩ := hG
  have end_in_K {a b : V} (hab : G.Adj a b) : a ∈ K ∨ b ∈ K := by
    rcases hKI.mem_or_mem a with haK | haI
    · exact .inl haK
    · exact .inr ((hKI.mem_or_mem b).resolve_right fun hbI ↦ hKI.isIndepSet haI hbI hab.ne hab)
  have reachK {x y : V} (hx : x ∈ K) (hy : y ∈ K) : G.Reachable x y := by
    by_cases hxy : x = y
    · subst hxy; exact .rfl
    · exact Adj.reachable (hKI.isClique hx hy hxy)
  rcases end_in_K h₁ with hu₁ | hv₁ <;> rcases end_in_K h₂ with hu₂ | hv₂
  · exact reachK hu₁ hu₂
  · exact (reachK hu₁ hv₂).trans h₂.symm.reachable
  · exact h₁.reachable.trans (reachK hv₁ hu₂)
  · exact h₁.reachable.trans ((reachK hv₁ hv₂).trans h₂.symm.reachable)

/-- Every split graph has at most one nontrivial connected component. -/
theorem IsSplit.eq_of_connectedComponent_nontrivial {G : SimpleGraph V} (hG : G.IsSplit)
    {c₁ c₂ : G.ConnectedComponent} (hc₁ : c₁.supp.Nontrivial) (hc₂ : c₂.supp.Nontrivial) :
    c₁ = c₂ := by
  have hasEdge {c : G.ConnectedComponent} (hc : c.supp.Nontrivial) :
      ∃ u w : V, u ∈ c.supp ∧ G.Adj u w := by
    obtain ⟨u, hu, v, hv, huv⟩ := hc
    obtain ⟨p⟩ := ConnectedComponent.exact (hu.trans hv.symm :
      G.connectedComponentMk u = G.connectedComponentMk v)
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ huw _ => exact ⟨u, w, hu, huw⟩
  obtain ⟨u₁, w₁, hu₁c, hadj₁⟩ := hasEdge hc₁
  obtain ⟨u₂, w₂, hu₂c, hadj₂⟩ := hasEdge hc₂
  exact (hu₁c : G.connectedComponentMk u₁ = c₁).symm.trans
    ((ConnectedComponent.eq.mpr (IsSplit.reachable_of_adj_of_adj hG hadj₁ hadj₂)).trans hu₂c)

/-- For any split graph `G ≠ ⊥`, the induced subgraph `G.induce G.support` on its non-isolated
vertices is a nontrivial connected split graph. -/
theorem IsSplit.connected_induce_support {G : SimpleGraph V} (hG : G.IsSplit) (hne : G ≠ ⊥) :
    Nontrivial G.support ∧ (G.induce G.support).Connected ∧ (G.induce G.support).IsSplit := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra! hall
    apply hne
    ext u v
    exact iff_of_false (hall u v) id
  obtain ⟨u₀, v₀, hadj₀⟩ := hex
  have hnt : Nontrivial G.support :=
    ⟨⟨u₀, hadj₀.left_mem_support⟩, ⟨v₀, hadj₀.right_mem_support⟩,
      Subtype.coe_ne_coe.mp hadj₀.ne⟩
  have liftWalk : ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ G.support) (hb : b ∈ G.support),
      (G.induce G.support).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intros; exact .rfl
    | @cons a c b hac _ ih =>
      intro ha hb
      have hc : c ∈ G.support := hac.right_mem_support
      have hstep : (G.induce G.support).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hac
      exact hstep.reachable.trans (ih hc hb)
  have hconn : (G.induce G.support).Connected := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨x', hxx'⟩ := G.mem_support.mp hx
    obtain ⟨y', hyy'⟩ := G.mem_support.mp hy
    obtain ⟨p⟩ := IsSplit.reachable_of_adj_of_adj hG hxx' hyy'
    exact liftWalk p hx hy
  exact ⟨hnt, hconn, hG.induce G.support⟩

/-- General lower bound for burning a disjoint sum `H ⊕g (⊥ : SimpleGraph I)` when `H` is nonempty:
the `|I|` isolated vertices lie in pairwise disjoint closed balls and are unreachable from `H`, so
`(H ⊕g ⊥).burningNumber ≥ |I| + 1`. -/
theorem card_add_one_le_burningNumber_sum_bot {W I : Type*} [Fintype W] [Fintype I] [Nonempty W]
    (H : SimpleGraph W) :
    Fintype.card I + 1 ≤ (H ⊕g (⊥ : SimpleGraph I)).burningNumber := by
  classical
  let m := (H ⊕g (⊥ : SimpleGraph I)).burningNumber
  obtain ⟨x, hx⟩ := (H ⊕g (⊥ : SimpleGraph I)).exists_isBurningSeq_burningNumber
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨kW, hkW⟩ := isBurningSeq_iff.mp hx (.inl w₀)
  have hxW : ∃ w : W, x kW = .inl w := by
    rcases hxk : x kW with w | i
    · exact ⟨w, rfl⟩
    · exfalso
      rw [hxk] at hkW
      have hne_top : (H ⊕g (⊥ : SimpleGraph I)).edist (.inr i) (.inl w₀) ≠ ⊤ :=
        (hkW.trans_lt (ENat.natCast_lt_top _)).ne
      exact not_reachable_sum_inl_inr w₀ i (reachable_of_edist_ne_top hne_top).symm
  have hhitI : ∀ i : I, ∃ k : Fin m, x k = .inr i := fun i ↦ by
    obtain ⟨k, hk⟩ := isBurningSeq_iff.mp hx (.inr i)
    refine ⟨k, ?_⟩
    have hne_top : (H ⊕g (⊥ : SimpleGraph I)).edist (x k) (.inr i) ≠ ⊤ :=
      (hk.trans_lt (ENat.natCast_lt_top _)).ne
    obtain ⟨p⟩ := reachable_of_edist_ne_top hne_top
    rcases hxk : x k with w | j
    · rw [hxk] at p
      exact False.elim (not_reachable_sum_inl_inr w i ⟨p⟩)
    · rw [hxk] at p
      cases p with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        rcases z with w' | j'
        · exact False.elim (not_adj_sum_inl_inr w' j hadj.symm)
        · exact False.elim (sum_adj_inr.mp hadj)
  choose idx hidx using hhitI
  have hinj : Function.Injective idx := fun i₁ i₂ heq ↦
    Sum.inr_injective ((hidx i₁).symm.trans ((congrArg x heq).trans (hidx i₂)))
  have hnotMem : kW ∉ Finset.univ.image idx := by
    rw [Finset.mem_image]
    rintro ⟨i, -, rfl⟩
    obtain ⟨w, hw⟩ := hxW
    exact Sum.inl_ne_inr (hw.symm.trans (hidx i))
  have hcard_ins : (insert kW (Finset.univ.image idx)).card = Fintype.card I + 1 := by
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective _ hinj,
      Finset.card_univ]
  have hle_m : (insert kW (Finset.univ.image idx)).card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  omega

/-- General burning-number formula for `H ⊕g (⊥ : SimpleGraph I)` whenever `H` admits a vertex `u₀`
within extended distance `≤ 2` of all vertices of `H`:
- if `|I| ≤ 2`, `(H ⊕g ⊥).burningNumber ≤ 3`;
- if `3 ≤ |I|`, `(H ⊕g ⊥).burningNumber = |I| + 1`. -/
theorem burningNumber_sum_bot_of_exists_edist_le_two {W I : Type*} [Fintype W] [Fintype I]
    {H : SimpleGraph W} {u₀ : W} (hu₀ : ∀ w : W, H.edist u₀ w ≤ 2) :
    (Fintype.card I ≤ 2 → (H ⊕g (⊥ : SimpleGraph I)).burningNumber ≤ 3) ∧
      (3 ≤ Fintype.card I →
        (H ⊕g (⊥ : SimpleGraph I)).burningNumber = Fintype.card I + 1) := by
  have : Nonempty W := ⟨u₀⟩
  have hlift_edist : ∀ w : W,
      (H ⊕g (⊥ : SimpleGraph I)).edist (.inl u₀) (.inl w) ≤ 2 := fun w ↦ by
    have hne : H.edist u₀ w ≠ ⊤ := ((hu₀ w).trans_lt (by decide : (2 : ℕ∞) < ⊤)).ne
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    refine (edist_le (p.map Embedding.sumInl.toHom)).trans ?_
    rw [Walk.length_map, hp]
    exact hu₀ w
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  constructor
  · intro hle2
    let seq : Fin 3 → W ⊕ I := fun k ↦
      if k.val = 0 then .inl u₀
      else if hk : k.val - 1 < Fintype.card I then .inr (eI ⟨k.val - 1, hk⟩)
      else .inl u₀
    refine burningNumber_le_of_isBurningSeq (m := 3) (x := seq) ?_
    rw [isBurningSeq_iff]
    rintro (w | i)
    · refine ⟨0, ?_⟩
      simpa [seq] using hlift_edist w
    · let idx := eI.symm i
      have hlt : idx.val < Fintype.card I := idx.isLt
      let k₀ : Fin 3 := ⟨idx.val + 1, by omega⟩
      refine ⟨k₀, ?_⟩
      have hseq_eq : seq k₀ = .inr i := by
        dsimp only [seq, k₀]
        have hne0 : idx.val + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, hlt, ↓reduceDIte]
        simp [idx]
      rw [hseq_eq]
      simp
  · intro hge3
    refine le_antisymm ?_ (card_add_one_le_burningNumber_sum_bot H)
    let m := Fintype.card I + 1
    let seq : Fin m → W ⊕ I := fun k ↦
      if hk0 : k.val = 0 then .inl u₀
      else .inr (eI ⟨k.val - 1, by omega⟩)
    refine burningNumber_le_of_isBurningSeq (m := m) (x := seq) ?_
    rw [isBurningSeq_iff]
    rintro (w | i)
    · let k₀ : Fin m := ⟨0, by dsimp [m]; omega⟩
      refine ⟨k₀, ?_⟩
      have hseq0 : seq k₀ = .inl u₀ := by simp [seq, k₀]
      have hrad_ge : 2 ≤ m - 1 - k₀.val := by dsimp [m, k₀]; omega
      rw [hseq0]
      exact (hlift_edist w).trans (Nat.cast_le.mpr hrad_ge)
    · let idx := eI.symm i
      have hlt : idx.val < Fintype.card I := idx.isLt
      let k₁ : Fin m := ⟨idx.val + 1, by dsimp [m]; omega⟩
      refine ⟨k₁, ?_⟩
      have hseq_eq : seq k₁ = .inr i := by
        dsimp only [seq, k₁]
        have hne0 : idx.val + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel]
        simp [idx]
      rw [hseq_eq]
      simp

/-- Exact burning-number formula for an explicit disjoint union `G_c ⊕g (⊥ : SimpleGraph I)` of a
connected split graph `G_c` with `|I|` isolated vertices. -/
theorem burningNumber_sum_bot_of_isSplit_connected {W I : Type*} [Fintype W] [Fintype I]
    {Gc : SimpleGraph W} (hsplit : Gc.IsSplit) (hconn : Gc.Connected) :
    (Fintype.card I ≤ 2 → (Gc ⊕g (⊥ : SimpleGraph I)).burningNumber ≤ 3) ∧
      (3 ≤ Fintype.card I →
        (Gc ⊕g (⊥ : SimpleGraph I)).burningNumber = Fintype.card I + 1) := by
  obtain ⟨u₀, hu₀⟩ := IsSplit.exists_forall_edist_le_two hsplit hconn
  exact burningNumber_sum_bot_of_exists_edist_le_two hu₀

/-- If a finite split graph `G` has no nontrivial connected component (`G = ⊥`, i.e., every vertex
is isolated), then `G.burningNumber = Fintype.card V`. -/
theorem IsSplit.burningNumber_of_eq_bot [Fintype V] {G : SimpleGraph V} (hbot : G = ⊥) :
    G.burningNumber = Fintype.card V := by
  rw [hbot, burningNumber_bot]

/-- If a finite split graph `G` comprises a nontrivial connected component (`G ≠ ⊥`) and at most
`2` isolated vertices (`{v : V | G.IsIsolated v}.ncard ≤ 2`), then `G.burningNumber ≤ 3`. -/
theorem IsSplit.burningNumber_le_three_of_ncard_isolated_le_two [Fintype V] {G : SimpleGraph V}
    (hsplit : G.IsSplit) (hne : G ≠ ⊥) (hiso_le : {v : V | G.IsIsolated v}.ncard ≤ 2) :
    G.burningNumber ≤ 3 := by
  classical
  obtain ⟨_, hconn_supp, hsplit_supp⟩ := IsSplit.connected_induce_support hsplit hne
  have heq : G.burningNumber =
      ((G.induce G.support) ⊕g (⊥ : SimpleGraph {v : V // v ∉ G.support})).burningNumber :=
    (isoInduceSupportSumBot G).burningNumber_eq
  have hset : ({v : V | v ∉ G.support} : Set V) = {v : V | G.IsIsolated v} := by
    ext v; exact G.notMem_support_iff_isIsolated
  have hcard_iso : Fintype.card {v : V // v ∉ G.support} = {v : V | G.IsIsolated v}.ncard := by
    rw [← hset, Set.ncard_eq_toFinset_card', Set.toFinset_card]; rfl
  rw [heq]
  exact (burningNumber_sum_bot_of_isSplit_connected hsplit_supp hconn_supp).1 (by omega)

/-- If a finite split graph `G` comprises a nontrivial connected component (`G ≠ ⊥`) and `n ≥ 3`
isolated vertices (`3 ≤ {v : V | G.IsIsolated v}.ncard`), then
`G.burningNumber = {v : V | G.IsIsolated v}.ncard + 1`. -/
theorem IsSplit.burningNumber_eq_ncard_isolated_add_one_of_three_le [Fintype V] {G : SimpleGraph V}
    (hsplit : G.IsSplit) (hne : G ≠ ⊥) (hiso_ge : 3 ≤ {v : V | G.IsIsolated v}.ncard) :
    G.burningNumber = {v : V | G.IsIsolated v}.ncard + 1 := by
  classical
  obtain ⟨_, hconn_supp, hsplit_supp⟩ := IsSplit.connected_induce_support hsplit hne
  have heq : G.burningNumber =
      ((G.induce G.support) ⊕g (⊥ : SimpleGraph {v : V // v ∉ G.support})).burningNumber :=
    (isoInduceSupportSumBot G).burningNumber_eq
  have hset : ({v : V | v ∉ G.support} : Set V) = {v : V | G.IsIsolated v} := by
    ext v; exact G.notMem_support_iff_isIsolated
  have hcard_iso : Fintype.card {v : V // v ∉ G.support} = {v : V | G.IsIsolated v}.ncard := by
    rw [← hset, Set.ncard_eq_toFinset_card', Set.toFinset_card]; rfl
  rw [heq, (burningNumber_sum_bot_of_isSplit_connected hsplit_supp hconn_supp).2 (by omega),
    hcard_iso]

/-- Complete burning-number dichotomy for any disconnected nonempty finite split graph `G`
(`¬ G.Connected`): either `G = ⊥` and `G.burningNumber = Fintype.card V`, or `G ≠ ⊥` has a unique
nontrivial connected split component together with `k = {v : V | G.IsIsolated v}.ncard ≥ 1`
isolated vertices and satisfies `G.burningNumber ≤ 3` when `k ≤ 2` and `G.burningNumber = k + 1`
when `3 ≤ k`. -/
theorem IsSplit.disconnected_burningNumber_cases [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hsplit : G.IsSplit) (hdisc : ¬ G.Connected) :
    (G = ⊥ ∧ G.burningNumber = Fintype.card V) ∨
      (G ≠ ⊥ ∧ 1 ≤ {v : V | G.IsIsolated v}.ncard ∧
        ({v : V | G.IsIsolated v}.ncard ≤ 2 → G.burningNumber ≤ 3) ∧
        (3 ≤ {v : V | G.IsIsolated v}.ncard →
          G.burningNumber = {v : V | G.IsIsolated v}.ncard + 1)) := by
  by_cases hbot : G = ⊥
  · exact Or.inl ⟨hbot, IsSplit.burningNumber_of_eq_bot hbot⟩
  · refine Or.inr ⟨hbot, ?_,
      IsSplit.burningNumber_le_three_of_ncard_isolated_le_two hsplit hbot,
      IsSplit.burningNumber_eq_ncard_isolated_add_one_of_three_le hsplit hbot⟩
    have hex_iso : ∃ v : V, G.IsIsolated v := by
      by_contra! hno_iso
      apply hdisc
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨u', huu'⟩ := exists_adj_iff_not_isIsolated.mpr (hno_iso u)
      obtain ⟨v', hvv'⟩ := exists_adj_iff_not_isIsolated.mpr (hno_iso v)
      exact IsSplit.reachable_of_adj_of_adj hsplit huu' hvv'
    obtain ⟨v₀, hv₀⟩ := hex_iso
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀⟩

end DisconnectedSplit

/-! ### Non-Degenerate Intended-Domain Benchmarks -/

section Benchmarks

/-- The `6`-vertex `3`-sun (net) split graph: central triangle `{0, 1, 2}` and independent leaves
`{3, 4, 5}` attached to `0, 1, 2` respectively (`maxDegree = 3 < 6 - 2 = 4`). -/
def sunSixGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (u = 0 ∧ v = 3) ∨ (v = 0 ∧ u = 3) ∨
    (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4) ∨
    (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp_all⟩

/-- Decidable adjacency instance for `Papers.arxiv_2606_04178.sunSixGraph`. -/
instance instDecidableRelSunSixGraphAdj : DecidableRel sunSixGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (u = 0 ∧ v = 3) ∨ (v = 0 ∧ u = 3) ∨
    (u = 1 ∧ v = 4) ∨ (v = 1 ∧ u = 4) ∨
    (u = 2 ∧ v = 5) ∨ (v = 2 ∧ u = 5)))

/-- Non-degenerate connected split witness attaining `burningNumber = 3`: `sunSixGraph` is a
connected split graph on `Fin 6` with `maxDegree = 3 < 6 - 2` and `sunSixGraph.burningNumber = 3`.
-/
theorem burningNumber_sunSixGraph_eq_three :
    sunSixGraph.IsSplit ∧ sunSixGraph.Connected ∧ sunSixGraph.burningNumber = 3 := by
  have hsplit : sunSixGraph.IsSplit := by
    refine ⟨({0, 1, 2} : Set (Fin 6)), ({3, 4, 5} : Set (Fin 6)), ?_⟩
    refine ⟨by rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all,
      by ext x; fin_cases x <;> simp, ?_, ?_⟩
    · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [sunSixGraph]
    · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [sunSixGraph]
  have hconn : sunSixGraph.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun w ↦ ?_⟩
    fin_cases w
    · exact .rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : sunSixGraph.Adj 0 1)).trans
        (Adj.reachable (by decide : sunSixGraph.Adj 1 4))
    · exact (Adj.reachable (by decide : sunSixGraph.Adj 0 2)).trans
        (Adj.reachable (by decide : sunSixGraph.Adj 2 5))
  have hbn : sunSixGraph.burningNumber = 3 := by
    rw [IsSplit.burningNumber_eq_three_iff hsplit hconn, Fintype.card_fin]
    have hmax : sunSixGraph.maxDegree ≤ 3 :=
      sunSixGraph.maxDegree_le_of_forall_degree_le 3 fun v ↦ by fin_cases v <;> decide
    omega
  exact ⟨hsplit, hconn, hbn⟩

/-- Non-degenerate `2`-isolated-vertex disconnected split witness:
`pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 2))` is a disconnected split graph with burning number `3`.
-/
theorem burningNumber_pathFour_sum_two_bot :
    (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 2))).IsSplit ∧
      ¬ (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 2))).Connected ∧
      (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 2))).burningNumber = 3 := by
  obtain ⟨K, I, hKI⟩ := isSplit_pathGraph_four
  have hsplit : (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 2))).IsSplit := by
    refine ⟨Sum.inl '' K, (Sum.inl '' I) ∪ Set.range Sum.inr, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, hxK, rfl⟩ (⟨y, hyI, heq⟩ | ⟨z, heq⟩)
      · exact Set.disjoint_left.mp hKI.disjoint hxK (Sum.inl_injective heq ▸ hyI)
      · exact Sum.inl_ne_inr heq.symm
    · ext (x | z)
      · simp only [Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right, Set.mem_range,
          reduceCtorEq, exists_false, or_false, Set.mem_univ, iff_true]
        exact hKI.mem_or_mem x
      · simp
    · rintro _ ⟨x, hxK, rfl⟩ _ ⟨y, hyK, rfl⟩ hne
      exact sum_adj_inl.mpr (hKI.isClique hxK hyK fun h ↦ hne (congrArg Sum.inl h))
    · rintro _ (⟨x, hxI, rfl⟩ | ⟨z, rfl⟩) _ (⟨y, hyI, rfl⟩ | ⟨w, rfl⟩) hne hadj
      · exact hKI.isIndepSet hxI hyI (fun h ↦ hne (congrArg Sum.inl h)) (sum_adj_inl.mp hadj)
      · exact not_adj_sum_inl_inr x w hadj
      · exact not_adj_sum_inl_inr y z hadj.symm
      · exact sum_adj_inr.mp hadj
  have hdisc : ¬ (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 2))).Connected := not_connected_sum
  have hconn4 : (pathGraph 4).Connected := (isTree_pathGraph.mpr (by decide)).connected
  have hle3 : (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 2))).burningNumber ≤ 3 :=
    (burningNumber_sum_bot_of_isSplit_connected isSplit_pathGraph_four hconn4).1 (by simp)
  have hge3 : 3 ≤ (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 2))).burningNumber := by
    simpa using card_add_one_le_burningNumber_sum_bot (I := Fin 2) (pathGraph 4)
  exact ⟨hsplit, hdisc, le_antisymm hle3 hge3⟩

/-- Non-degenerate `3`-isolated-vertex disconnected split witness:
`pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 3))` has burning number `3 + 1 = 4`. -/
theorem burningNumber_pathFour_sum_three_bot :
    (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin 3))).burningNumber = 4 := by
  have hconn4 : (pathGraph 4).Connected := (isTree_pathGraph.mpr (by decide)).connected
  simpa using (burningNumber_sum_bot_of_isSplit_connected (I := Fin 3)
    isSplit_pathGraph_four hconn4).2 (by simp)

end Benchmarks

end Papers.arxiv_2606_04178
