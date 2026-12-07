module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Colby Sherwood, Brian Wilmarth,
   "Clean handshake sequences", arXiv:2610.17602 (v2), https://arxiv.org/abs/2610.17602.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2610_17602.Moc

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card

/-!
# Cross-Matching Bipartitions, Matched Cliques, and Sufficiency for Glove-Optimal Graphs

This module formalizes cross-matching bipartitions (`G[X, Y]` is a matching plus isolated
vertices), the model graph `matchedCliques p` (`K_p ∪ K_p` joined by a perfect matching), and the
valid sufficiency directions of the glove-optimal characterization from Byrne, Sherwood, and
Wilmarth (*Clean handshake sequences*, `arXiv:2610.17602v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.17602».IsCrossMatching`,
  `Papers.«arxiv-2610.17602».HasBalancedMatchingBipartition`,
  `Papers.«arxiv-2610.17602».HasApexBalancedMatchingBipartition`: cross-matching bipartition and
  apex-deletion predicates for glove-optimal graphs.
- `Papers.«arxiv-2610.17602».matchedCliques`,
  `Papers.«arxiv-2610.17602».gloveNumber_matchedCliques_le`,
  `Papers.«arxiv-2610.17602».gloveNumber_matchedCliques`: the model graph `K_p ∪ K_p` with a
  perfect matching between the two cliques, satisfying `gl(matchedCliques p) = p` for `p ≥ 1`.
- `Papers.«arxiv-2610.17602».gloveNumber_eq_half_of_hasBalancedMatchingBipartition`,
  `Papers.«arxiv-2610.17602».gloveNumber_eq_succ_half_of_hasApexBalancedMatchingBipartition`:
  sufficiency directions of Theorem `\label{Glove optimal graphs}`(a) and (b).

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, Section 1.2 line 248, `\label{Glove optimal graphs}`
  lines 275–281, and Section 3.5 lines 524–535): `matchedCliques`, `IsCrossMatching`,
  `HasBalancedMatchingBipartition`, `HasApexBalancedMatchingBipartition`,
  `gloveNumber_eq_half_of_hasBalancedMatchingBipartition`,
  `gloveNumber_eq_succ_half_of_hasApexBalancedMatchingBipartition`.

## Formalization notes

- For the necessity (`→`) directions of `\label{Glove optimal graphs}`, see `GloveOptimal.lean`
  and `Papers/arxiv-2610.17602/README.md`.
-/

public section

namespace Papers.arxiv_2610_17602

open SimpleGraph

/-! ### Private multi-phase handshake verification helpers -/

section HandshakeHelpers

private lemma isCleanFrom_and_subset_of_own {V G : Type*}
    (own : GloveSide G → Set V) {t : ContamState V G} (ht : ∀ c, t c ⊆ own c)
    {l : List (Handshake V G)}
    (hl : ∀ h ∈ l,
      (∃ x a y, h = .single x a y ∧ own a = {x} ∧ own a.flip = {y}) ∨
      (∃ x a b hab y, h = .double x a b hab y ∧
        own a = {x} ∧ own b = {y} ∧ own a.flip = own b.flip)) :
    IsCleanFrom t l ∧ ∀ c, contamAfter t l c ⊆ own c := by
  induction l generalizing t with
  | nil => exact ⟨trivial, ht⟩
  | cons h hs ih =>
    rcases hl h List.mem_cons_self with
      ⟨x, a, y, rfl, ha, haf⟩ | ⟨x, a, b, hab, y, rfl, ha, hb, hflip⟩
    · have hstep : stepIsClean t (.single x a y) := by
        rw [stepIsClean_single]
        exact ⟨(ht a).trans (by rw [ha]), (ht a.flip).trans (by rw [haf])⟩
      have ht' : ∀ c, stepContam t (.single x a y) c ⊆ own c := by
        intro c
        by_cases hca : c = a
        · subst hca
          rw [stepContam_single_left, ha]
          exact Set.union_subset ((ht c).trans (by rw [ha])) Set.Subset.rfl
        · by_cases hcaf : c = a.flip
          · subst hcaf
            rw [stepContam_single_right, haf]
            exact Set.union_subset ((ht a.flip).trans (by rw [haf])) Set.Subset.rfl
          · rw [stepContam_single_other _ _ _ _ hca hcaf]
            exact ht c
      have hrec := ih ht' (fun h' hh' ↦ hl h' (List.mem_cons_of_mem _ hh'))
      exact ⟨⟨hstep, hrec.1⟩, hrec.2⟩
    · have hstep : stepIsClean t (.double x a b hab y) := by
        rw [stepIsClean_double]
        exact ⟨(ht a).trans (by rw [ha]), (ht b).trans (by rw [hb])⟩
      have ht' : ∀ c, stepContam t (.double x a b hab y) c ⊆ own c := by
        intro c
        by_cases hca : c = a
        · subst hca
          rw [stepContam_double_left, ha]
          exact Set.union_subset ((ht c).trans (by rw [ha])) Set.Subset.rfl
        · by_cases hcb : c = b
          · subst hcb
            rw [stepContam_double_right, hb]
            exact Set.union_subset ((ht c).trans (by rw [hb])) Set.Subset.rfl
          · by_cases hcaf : c = a.flip
            · subst hcaf
              rw [stepContam_double_mid_left]
              exact Set.union_subset (ht a.flip) ((ht b.flip).trans (by rw [hflip]))
            · by_cases hcbf : c = b.flip
              · subst hcbf
                rw [stepContam_double_mid_right]
                exact Set.union_subset ((ht a.flip).trans (by rw [hflip])) (ht b.flip)
              · rw [stepContam_double_other _ _ _ _ _ _ hca hcb hcaf hcbf]
                exact ht c
      have hrec := ih ht' (fun h' hh' ↦ hl h' (List.mem_cons_of_mem _ hh'))
      exact ⟨⟨hstep, hrec.1⟩, hrec.2⟩

private lemma nodup_map_univ {α β : Type*} [Fintype α]
    (f : α → β) (hf : Function.Injective f) :
    ((Finset.univ : Finset α).toList.map f).Nodup :=
  (Finset.nodup_toList _).map hf

private lemma isHandshakeSeq_of_nodup_cov {V G : Type*} [Finite V] {H : SimpleGraph V}
    {l : List (Handshake V G)}
    (hnodup : (l.map Handshake.edge).Nodup)
    (hmem : ∀ h ∈ l, h.edge ∈ H.edgeSet)
    (hcov : ∀ e ∈ H.edgeSet, ∃ h ∈ l, h.edge = e) :
    IsHandshakeSeq H l := by
  classical
  have hset : (l.map Handshake.edge).toFinset = H.edgeSet.toFinite.toFinset := by
    ext e
    simp only [List.mem_toFinset, List.mem_map, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨h, hh, heq⟩ ↦ heq ▸ hmem h hh, hcov e⟩
  have hlen : l.length = H.edgeSet.ncard := by
    rw [← List.length_map Handshake.edge, ← List.toFinset_card_of_nodup hnodup, hset,
      ← Set.ncard_eq_toFinset_card]
  exact ⟨hlen, hcov⟩

end HandshakeHelpers

/-! ### Cross-matching bipartitions and matched cliques -/

section GloveOptimalSufficiency

variable {V : Type*}

/-- For subsets `X, Y ⊆ V`, the bipartite restriction `G[X, Y]` is a matching plus isolated
vertices when every vertex in `X` has at most one neighbor in `Y` and every vertex in `Y` has at
most one neighbor in `X`. -/
def IsCrossMatching (G : SimpleGraph V) (X Y : Set V) : Prop :=
  (∀ x ∈ X, {y ∈ Y | G.Adj x y}.Subsingleton) ∧
  (∀ y ∈ Y, {x ∈ X | G.Adj x y}.Subsingleton)

theorem isCrossMatching_def (G : SimpleGraph V) (X Y : Set V) :
    IsCrossMatching G X Y =
      ((∀ x ∈ X, {y ∈ Y | G.Adj x y}.Subsingleton) ∧
       (∀ y ∈ Y, {x ∈ X | G.Adj x y}.Subsingleton)) := by rfl

@[simp] theorem isCrossMatching_iff {G : SimpleGraph V} {X Y : Set V} :
    IsCrossMatching G X Y ↔
      (∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂) ∧
      (∀ y ∈ Y, ∀ x₁ ∈ X, ∀ x₂ ∈ X, G.Adj x₁ y → G.Adj x₂ y → x₁ = x₂) := by
  rw [isCrossMatching_def]
  constructor
  · rintro ⟨hX, hY⟩
    exact ⟨fun x hx y₁ hy₁ y₂ hy₂ h1 h2 ↦ hX x hx ⟨hy₁, h1⟩ ⟨hy₂, h2⟩,
      fun y hy x₁ hx₁ x₂ hx₂ h1 h2 ↦ hY y hy ⟨hx₁, h1⟩ ⟨hx₂, h2⟩⟩
  · rintro ⟨hX, hY⟩
    exact ⟨fun x hx y₁ hy₁ y₂ hy₂ ↦ hX x hx y₁ hy₁.1 y₂ hy₂.1 hy₁.2 hy₂.2,
      fun y hy x₁ hx₁ x₂ hx₂ ↦ hY y hy x₁ hx₁.1 x₂ hx₂.1 hx₁.2 hx₂.2⟩

theorem IsCrossMatching.symm {G : SimpleGraph V} {X Y : Set V}
    (h : IsCrossMatching G X Y) : IsCrossMatching G Y X := by
  rw [isCrossMatching_iff] at h ⊢
  exact ⟨fun y hy x₁ hx₁ x₂ hx₂ h1 h2 ↦ h.2 y hy x₁ hx₁ x₂ hx₂ h1.symm h2.symm,
    fun x hx y₁ hy₁ y₂ hy₂ h1 h2 ↦ h.1 x hx y₁ hy₁ y₂ hy₂ h1.symm h2.symm⟩

theorem IsCrossMatching.mono {G₁ G₂ : SimpleGraph V} {X Y : Set V}
    (hle : G₁ ≤ G₂) (h : IsCrossMatching G₂ X Y) : IsCrossMatching G₁ X Y := by
  rw [isCrossMatching_iff] at h ⊢
  exact ⟨fun x hx y₁ hy₁ y₂ hy₂ h1 h2 ↦ h.1 x hx y₁ hy₁ y₂ hy₂ (hle h1) (hle h2),
    fun y hy x₁ hx₁ x₂ hx₂ h1 h2 ↦ h.2 y hy x₁ hx₁ x₂ hx₂ (hle h1) (hle h2)⟩

/-- `V` can be partitioned into equal-sized parts `X, Y` such that `G[X, Y]` is a matching plus
isolated vertices. -/
def HasBalancedMatchingBipartition (G : SimpleGraph V) : Prop :=
  ∃ X Y : Set V, Disjoint X Y ∧ X ∪ Y = Set.univ ∧ X.ncard = Y.ncard ∧ IsCrossMatching G X Y

theorem hasBalancedMatchingBipartition_def (G : SimpleGraph V) :
    HasBalancedMatchingBipartition G =
      (∃ X Y : Set V, Disjoint X Y ∧ X ∪ Y = Set.univ ∧
        X.ncard = Y.ncard ∧ IsCrossMatching G X Y) := by rfl

@[simp] theorem hasBalancedMatchingBipartition_iff {G : SimpleGraph V} :
    HasBalancedMatchingBipartition G ↔
      ∃ X Y : Set V, Disjoint X Y ∧ X ∪ Y = Set.univ ∧
        X.ncard = Y.ncard ∧ IsCrossMatching G X Y := by rfl

theorem HasBalancedMatchingBipartition.even_card [Finite V] {G : SimpleGraph V}
    (h : HasBalancedMatchingBipartition G) : Even (Nat.card V) := by
  obtain ⟨X, Y, hdisj, huniv, hcard, _⟩ := h
  have hunion : (X ∪ Y).ncard = X.ncard + Y.ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite X) (Set.toFinite Y)
  rw [huniv, Set.ncard_univ] at hunion
  exact ⟨X.ncard, by omega⟩

/-- `G` contains an apex vertex `v` whose deletion `G - v` admits a balanced cross-matching
bipartition. -/
def HasApexBalancedMatchingBipartition (G : SimpleGraph V) : Prop :=
  ∃ v : V, HasBalancedMatchingBipartition (G.induce ({v}ᶜ : Set V))

theorem hasApexBalancedMatchingBipartition_def (G : SimpleGraph V) :
    HasApexBalancedMatchingBipartition G =
      (∃ v : V, HasBalancedMatchingBipartition (G.induce ({v}ᶜ : Set V))) := by rfl

@[simp] theorem hasApexBalancedMatchingBipartition_iff {G : SimpleGraph V} :
    HasApexBalancedMatchingBipartition G ↔
      ∃ v : V, HasBalancedMatchingBipartition (G.induce ({v}ᶜ : Set V)) := by rfl

theorem HasApexBalancedMatchingBipartition.odd_card [Finite V] {G : SimpleGraph V}
    (h : HasApexBalancedMatchingBipartition G) : Odd (Nat.card V) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨m, hm⟩ := hv.even_card
  have hcompl : Nat.card ({v}ᶜ : Set V) + 1 = Nat.card V := by
    rw [Nat.card_coe_set_eq]
    have hunion : (({v} : Set V) ∪ {v}ᶜ).ncard = ({v} : Set V).ncard + ({v}ᶜ : Set V).ncard :=
      Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _)
    rw [Set.union_compl_self, Set.ncard_univ, Set.ncard_singleton] at hunion
    omega
  exact ⟨m, by omega⟩

/-- The graph `K_p ∪ K_p` with a perfect matching `.inl i ~ .inr i` between the two cliques on
`Fin p ⊕ Fin p`. This serves both as the universal supergraph for even balanced cross-matching
bipartitions and as the prism non-example to `moc`-stability. -/
def matchedCliques (p : ℕ) : SimpleGraph (Fin p ⊕ Fin p) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inr i, .inr j => i ≠ j
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
  symm.symm := by
    rintro (i | i) (j | j) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm
  loopless.irrefl := by
    rintro (i | i) h <;> exact h rfl

@[simp] theorem matchedCliques_adj_inl_inl {p : ℕ} {i j : Fin p} :
    (matchedCliques p).Adj (.inl i) (.inl j) ↔ i ≠ j := by rfl

@[simp] theorem matchedCliques_adj_inr_inr {p : ℕ} {i j : Fin p} :
    (matchedCliques p).Adj (.inr i) (.inr j) ↔ i ≠ j := by rfl

@[simp] theorem matchedCliques_adj_inl_inr {p : ℕ} {i j : Fin p} :
    (matchedCliques p).Adj (.inl i) (.inr j) ↔ i = j := by rfl

@[simp] theorem matchedCliques_adj_inr_inl {p : ℕ} {i j : Fin p} :
    (matchedCliques p).Adj (.inr i) (.inl j) ↔ i = j := by rfl

/-- Upper bound `gl(matchedCliques p) ≤ p` via a 3-phase clean handshake sequence with `p`
gloves. -/
theorem gloveNumber_matchedCliques_le (p : ℕ) :
    gloveNumber (matchedCliques p) ≤ p := by
  let W := Fin p ⊕ Fin p
  let l1 : List (Handshake W (Fin p)) :=
    (Finset.univ : Finset {q : Fin p × Fin p // q.1 < q.2}).toList.map fun q ↦
      .double (.inl q.1.1) (.pos q.1.1) (.pos q.1.2)
        (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact q.2.ne) (.inl q.1.2)
  let l2 : List (Handshake W (Fin p)) :=
    (Finset.univ : Finset (Fin p)).toList.map fun i ↦
      .single (.inl i) (.pos i) (.inr i)
  let l3 : List (Handshake W (Fin p)) :=
    (Finset.univ : Finset {q : Fin p × Fin p // q.1 < q.2}).toList.map fun q ↦
      .double (.inr q.1.1) (.neg q.1.1) (.neg q.1.2)
        (by rw [GloveSide.neg_glove, GloveSide.neg_glove]; exact q.2.ne) (.inr q.1.2)
  let l12 := l1 ++ l2
  let l := l12 ++ l3
  let own1 : GloveSide (Fin p) → Set W
    | ⟨i, .pos⟩ => {.inl i}
    | ⟨_, .neg⟩ => ∅
  let own2 : GloveSide (Fin p) → Set W
    | ⟨i, .pos⟩ => {.inl i}
    | ⟨i, .neg⟩ => {.inr i}
  let own3 : GloveSide (Fin p) → Set W
    | ⟨_, .pos⟩ => Set.range Sum.inl
    | ⟨i, .neg⟩ => {.inr i}
  have h1 : IsCleanFrom (fun _ ↦ (∅ : Set W)) l1 ∧
      ∀ c, contamAfter (fun _ ↦ (∅ : Set W)) l1 c ⊆ own1 c := by
    refine isCleanFrom_and_subset_of_own own1 (fun _ ↦ Set.empty_subset _) ?_
    intro h hh
    simp only [l1, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hh
    obtain ⟨q, rfl⟩ := hh
    exact Or.inr ⟨.inl q.1.1, .pos q.1.1, .pos q.1.2, _, .inl q.1.2, rfl, rfl, rfl, rfl⟩
  have h2 : IsCleanFrom (contamAfter (fun _ ↦ (∅ : Set W)) l1) l2 ∧
      ∀ c, contamAfter (contamAfter (fun _ ↦ (∅ : Set W)) l1) l2 c ⊆ own2 c := by
    have ht : ∀ c, contamAfter (fun _ ↦ (∅ : Set W)) l1 c ⊆ own2 c := by
      intro c
      refine (h1.2 c).trans ?_
      rcases c with ⟨i, _ | _⟩ <;> simp [own1, own2]
    refine isCleanFrom_and_subset_of_own own2 ht ?_
    intro h hh
    simp only [l2, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hh
    obtain ⟨i, rfl⟩ := hh
    exact Or.inl ⟨.inl i, .pos i, .inr i, rfl, rfl, rfl⟩
  have h3 : IsCleanFrom (contamAfter (fun _ ↦ (∅ : Set W)) l12) l3 := by
    have ht : ∀ c, contamAfter (fun _ ↦ (∅ : Set W)) l12 c ⊆ own3 c := by
      intro c
      rw [show l12 = l1 ++ l2 from rfl, contamAfter_append]
      refine (h2.2 c).trans ?_
      rcases c with ⟨i, _ | _⟩ <;> simp [own2, own3]
    refine (isCleanFrom_and_subset_of_own own3 ht ?_).1
    intro h hh
    simp only [l3, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hh
    obtain ⟨q, rfl⟩ := hh
    exact Or.inr ⟨.inr q.1.1, .neg q.1.1, .neg q.1.2, _, .inr q.1.2, rfl, rfl, rfl, rfl⟩
  have hclean : IsClean l := by
    rw [isClean_def]
    have h12c : IsCleanFrom (fun _ ↦ (∅ : Set W)) l12 :=
      (isCleanFrom_append _ l1 l2).mpr ⟨h1.1, h2.1⟩
    exact (isCleanFrom_append _ l12 l3).mpr ⟨h12c, h3⟩
  have hnd1 : (l1.map Handshake.edge).Nodup := by
    dsimp only [l1]
    rw [List.map_map]
    exact nodup_map_univ _ fun q₁ q₂ heq ↦ by
      dsimp at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Subtype.ext (Prod.ext (Sum.inl.inj ha) (Sum.inl.inj hb))
      · have hq1 := q₁.2; have hq2 := q₂.2
        have h1' := Sum.inl.inj ha; have h2' := Sum.inl.inj hb
        omega
  have hnd2 : (l2.map Handshake.edge).Nodup := by
    dsimp only [l2]
    rw [List.map_map]
    exact nodup_map_univ _ fun i j heq ↦ by
      dsimp at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Sum.inl.inj ha
      · cases ha
  have hnd3 : (l3.map Handshake.edge).Nodup := by
    dsimp only [l3]
    rw [List.map_map]
    exact nodup_map_univ _ fun q₁ q₂ heq ↦ by
      dsimp at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Subtype.ext (Prod.ext (Sum.inr.inj ha) (Sum.inr.inj hb))
      · have hq1 := q₁.2; have hq2 := q₂.2
        have h1' := Sum.inr.inj ha; have h2' := Sum.inr.inj hb
        omega
  have he1 : ∀ e ∈ l1.map Handshake.edge, ∃ a b, e = s(.inl a, .inl b) := by
    intro e he; rw [List.mem_map] at he; rcases he with ⟨h, hh, rfl⟩
    rw [List.mem_map] at hh; rcases hh with ⟨q, _, rfl⟩
    exact ⟨q.1.1, q.1.2, rfl⟩
  have he2 : ∀ e ∈ l2.map Handshake.edge, ∃ i, e = s(.inl i, .inr i) := by
    intro e he; rw [List.mem_map] at he; rcases he with ⟨h, hh, rfl⟩
    rw [List.mem_map] at hh; rcases hh with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  have he3 : ∀ e ∈ l3.map Handshake.edge, ∃ a b, e = s(.inr a, .inr b) := by
    intro e he; rw [List.mem_map] at he; rcases he with ⟨h, hh, rfl⟩
    rw [List.mem_map] at hh; rcases hh with ⟨q, _, rfl⟩
    exact ⟨q.1.1, q.1.2, rfl⟩
  have hnd12 : (l12.map Handshake.edge).Nodup := by
    rw [show l12 = l1 ++ l2 from rfl, List.map_append, List.nodup_append]
    refine ⟨hnd1, hnd2, fun e₁ hm1 e₂ hm2 heq ↦ ?_⟩
    obtain ⟨a, b, rfl⟩ := he1 e₁ hm1
    obtain ⟨i, rfl⟩ := he2 e₂ hm2
    rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
    · cases hb
    · cases ha
  have hnodup : (l.map Handshake.edge).Nodup := by
    rw [show l = l12 ++ l3 from rfl, List.map_append, List.nodup_append]
    refine ⟨hnd12, hnd3, fun e₁ hm12 e₂ hm3 heq ↦ ?_⟩
    obtain ⟨c, d, rfl⟩ := he3 e₂ hm3
    rw [show l12 = l1 ++ l2 from rfl, List.map_append, List.mem_append] at hm12
    rcases hm12 with hm1 | hm2
    · obtain ⟨a, b, rfl⟩ := he1 e₁ hm1
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha
    · obtain ⟨i, rfl⟩ := he2 e₁ hm2
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha
  have hs : IsHandshakeSeq (matchedCliques p) l := by
    refine isHandshakeSeq_of_nodup_cov hnodup ?_ ?_
    · intro h hh
      simp only [l, l12, l1, l2, l3, List.mem_append, List.mem_map, Finset.mem_toList,
        Finset.mem_univ, true_and] at hh
      rcases hh with (⟨q, rfl⟩ | ⟨i, rfl⟩) | ⟨q, rfl⟩
      · rw [Handshake.edge_double, mem_edgeSet]; exact q.2.ne
      · rw [Handshake.edge_single, mem_edgeSet]; rfl
      · rw [Handshake.edge_double, mem_edgeSet]; exact q.2.ne
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      rcases u with i | i <;> rcases v with j | j
      · rcases lt_or_gt_of_ne (he : i ≠ j) with hlt | hgt
        · refine ⟨.double (.inl i) (.pos i) (.pos j)
            (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact hlt.ne) (.inl j), ?_, rfl⟩
          simp only [l, l12, l1, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact Or.inl (Or.inl ⟨⟨(i, j), hlt⟩, rfl⟩)
        · refine ⟨.double (.inl j) (.pos j) (.pos i)
            (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact hgt.ne) (.inl i),
            ?_, Sym2.eq_swap⟩
          simp only [l, l12, l1, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact Or.inl (Or.inl ⟨⟨(j, i), hgt⟩, rfl⟩)
      · change i = j at he; subst he
        refine ⟨.single (.inl i) (.pos i) (.inr i), ?_, rfl⟩
        simp only [l, l12, l2, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨i, rfl⟩)
      · change i = j at he; subst he
        refine ⟨.single (.inl i) (.pos i) (.inr i), ?_, Sym2.eq_swap⟩
        simp only [l, l12, l2, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨i, rfl⟩)
      · rcases lt_or_gt_of_ne (he : i ≠ j) with hlt | hgt
        · refine ⟨.double (.inr i) (.neg i) (.neg j)
            (by rw [GloveSide.neg_glove, GloveSide.neg_glove]; exact hlt.ne) (.inr j), ?_, rfl⟩
          simp only [l, l3, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨⟨(i, j), hlt⟩, rfl⟩
        · refine ⟨.double (.inr j) (.neg j) (.neg i)
            (by rw [GloveSide.neg_glove, GloveSide.neg_glove]; exact hgt.ne) (.inr i),
            ?_, Sym2.eq_swap⟩
          simp only [l, l3, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨⟨(j, i), hgt⟩, rfl⟩
  calc gloveNumber (matchedCliques p) ≤ cost l := gloveNumber_le_cost hs hclean
    _ ≤ Fintype.card (Fin p) := cost_le_fintype_card
    _ = p := Fintype.card_fin p

/-- Exact glove number `gl(matchedCliques p) = p` for every `p : ℕ`. -/
@[simp] theorem gloveNumber_matchedCliques (p : ℕ) :
    gloveNumber (matchedCliques p) = p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact le_antisymm (gloveNumber_matchedCliques_le 0) (Nat.zero_le _)
  · have hiso : ∀ v : Fin p ⊕ Fin p, ¬ (matchedCliques p).IsIsolated v := by
      rintro (i | i)
      · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp ⟨.inr i, rfl⟩
      · exact SimpleGraph.exists_adj_iff_not_isIsolated.mp ⟨.inl i, rfl⟩
    have hge : p ≤ gloveNumber (matchedCliques p) := by
      have h := ceil_half_card_le_gloveNumber hiso
      have hcard : Nat.card (Fin p ⊕ Fin p) = p + p := by simp
      rw [hcard] at h
      omega
    exact le_antisymm (gloveNumber_matchedCliques_le p) hge

/-- Model supergraph on `(Fin m ⊕ Fin m) ⊕ Unit` obtained by joining `matchedCliques m` to an apex
vertex. -/
private def oddOptimalModel (m : ℕ) : SimpleGraph ((Fin m ⊕ Fin m) ⊕ Unit) where
  Adj
    | .inl u, .inl v => (matchedCliques m).Adj u v
    | .inl _, .inr () => True
    | .inr (), .inl _ => True
    | .inr (), .inr () => False
  symm.symm := by
    rintro (u | ⟨⟩) (v | ⟨⟩) h
    · exact h.symm
    · trivial
    · trivial
    · exact h
  loopless.irrefl := by
    rintro (u | ⟨⟩) h
    · exact (matchedCliques m).loopless.irrefl u h
    · exact h

private lemma gloveNumber_oddOptimalModel_le (m : ℕ) :
    gloveNumber (oddOptimalModel m) ≤ m + 1 := by
  let W := (Fin m ⊕ Fin m) ⊕ Unit
  let G := Fin m ⊕ Unit
  let l1 : List (Handshake W G) :=
    (Finset.univ : Finset {q : Fin m × Fin m // q.1 < q.2}).toList.map fun q ↦
      .double (.inl (.inl q.1.1)) (.pos (.inl q.1.1)) (.pos (.inl q.1.2))
        (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_injective.ne q.2.ne)
        (.inl (.inl q.1.2))
  let l2 : List (Handshake W G) :=
    (Finset.univ : Finset (Fin m)).toList.map fun i ↦
      .double (.inl (.inl i)) (.pos (.inl i)) (.pos (.inr ()))
        (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr) (.inr ())
  let l3 : List (Handshake W G) :=
    (Finset.univ : Finset (Fin m)).toList.map fun i ↦
      .single (.inl (.inl i)) (.pos (.inl i)) (.inl (.inr i))
  let l4 : List (Handshake W G) :=
    (Finset.univ : Finset {q : Fin m × Fin m // q.1 < q.2}).toList.map fun q ↦
      .double (.inl (.inr q.1.1)) (.neg (.inl q.1.1)) (.neg (.inl q.1.2))
        (by rw [GloveSide.neg_glove, GloveSide.neg_glove]; exact Sum.inl_injective.ne q.2.ne)
        (.inl (.inr q.1.2))
  let l5 : List (Handshake W G) :=
    (Finset.univ : Finset (Fin m)).toList.map fun i ↦
      .double (.inl (.inr i)) (.neg (.inl i)) (.pos (.inr ()))
        (by rw [GloveSide.neg_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr) (.inr ())
  let l12 := l1 ++ l2
  let l123 := l12 ++ l3
  let l45 := l4 ++ l5
  let l := l123 ++ l45
  let own1 : GloveSide G → Set W
    | ⟨.inl i, .pos⟩ => {.inl (.inl i)}
    | ⟨.inl _, .neg⟩ => ∅
    | ⟨.inr (), .pos⟩ => {.inr ()}
    | ⟨.inr (), .neg⟩ => ∅
  let own2 : GloveSide G → Set W
    | ⟨.inl i, .pos⟩ => {.inl (.inl i)}
    | ⟨.inl i, .neg⟩ => {.inl (.inr i)}
    | ⟨.inr (), .pos⟩ => {.inr ()}
    | ⟨.inr (), .neg⟩ => ∅
  let own3 : GloveSide G → Set W
    | ⟨.inl _, .pos⟩ => Set.range (fun k : Fin m ↦ .inl (.inl k))
    | ⟨.inl i, .neg⟩ => {.inl (.inr i)}
    | ⟨.inr (), .pos⟩ => {.inr ()}
    | ⟨.inr (), .neg⟩ => Set.range (fun k : Fin m ↦ .inl (.inl k))
  have h12 : IsCleanFrom (fun _ ↦ (∅ : Set W)) l12 ∧
      ∀ c, contamAfter (fun _ ↦ (∅ : Set W)) l12 c ⊆ own1 c := by
    refine isCleanFrom_and_subset_of_own own1 (fun _ ↦ Set.empty_subset _) ?_
    intro h hh
    simp only [l12, l1, l2, List.mem_append, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at hh
    rcases hh with ⟨q, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inr ⟨.inl (.inl q.1.1), .pos (.inl q.1.1), .pos (.inl q.1.2), _,
        .inl (.inl q.1.2), rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨.inl (.inl i), .pos (.inl i), .pos (.inr ()), _, .inr (),
        rfl, rfl, rfl, rfl⟩
  have h3 : IsCleanFrom (contamAfter (fun _ ↦ (∅ : Set W)) l12) l3 ∧
      ∀ c, contamAfter (contamAfter (fun _ ↦ (∅ : Set W)) l12) l3 c ⊆ own2 c := by
    have ht : ∀ c, contamAfter (fun _ ↦ (∅ : Set W)) l12 c ⊆ own2 c := by
      intro c
      refine (h12.2 c).trans ?_
      rcases c with ⟨i | ⟨⟩, _ | _⟩ <;> simp [own1, own2]
    refine isCleanFrom_and_subset_of_own own2 ht ?_
    intro h hh
    simp only [l3, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hh
    obtain ⟨i, rfl⟩ := hh
    exact Or.inl ⟨.inl (.inl i), .pos (.inl i), .inl (.inr i), rfl, rfl, rfl⟩
  have h45 : IsCleanFrom (contamAfter (fun _ ↦ (∅ : Set W)) l123) l45 := by
    have ht : ∀ c, contamAfter (fun _ ↦ (∅ : Set W)) l123 c ⊆ own3 c := by
      intro c
      rw [show l123 = l12 ++ l3 from rfl, contamAfter_append]
      refine (h3.2 c).trans ?_
      rcases c with ⟨i | ⟨⟩, _ | _⟩ <;> simp [own2, own3]
    refine (isCleanFrom_and_subset_of_own own3 ht ?_).1
    intro h hh
    simp only [l45, l4, l5, List.mem_append, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at hh
    rcases hh with ⟨q, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inr ⟨.inl (.inr q.1.1), .neg (.inl q.1.1), .neg (.inl q.1.2), _,
        .inl (.inr q.1.2), rfl, rfl, rfl, rfl⟩
    · exact Or.inr ⟨.inl (.inr i), .neg (.inl i), .pos (.inr ()), _, .inr (),
        rfl, rfl, rfl, rfl⟩
  have hclean : IsClean l := by
    rw [isClean_def]
    have h123c : IsCleanFrom (fun _ ↦ (∅ : Set W)) l123 :=
      (isCleanFrom_append _ l12 l3).mpr ⟨h12.1, h3.1⟩
    exact (isCleanFrom_append _ l123 l45).mpr ⟨h123c, h45⟩
  have hnd1 : (l1.map Handshake.edge).Nodup := by
    dsimp only [l1]; rw [List.map_map]
    exact nodup_map_univ _ fun q₁ q₂ heq ↦ by
      dsimp at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Subtype.ext (Prod.ext (Sum.inl.inj (Sum.inl.inj ha))
          (Sum.inl.inj (Sum.inl.inj hb)))
      · have hq1 := q₁.2; have hq2 := q₂.2
        have h1' := Sum.inl.inj (Sum.inl.inj ha)
        have h2' := Sum.inl.inj (Sum.inl.inj hb)
        omega
  have hnd2 : (l2.map Handshake.edge).Nodup := by
    dsimp only [l2]; rw [List.map_map]
    exact nodup_map_univ _ fun i j heq ↦ by
      dsimp at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Sum.inl.inj (Sum.inl.inj ha)
      · cases ha
  have hnd3 : (l3.map Handshake.edge).Nodup := by
    dsimp only [l3]; rw [List.map_map]
    exact nodup_map_univ _ fun i j heq ↦ by
      dsimp at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Sum.inl.inj (Sum.inl.inj ha)
      · cases Sum.inl.inj ha
  have hnd4 : (l4.map Handshake.edge).Nodup := by
    dsimp only [l4]; rw [List.map_map]
    exact nodup_map_univ _ fun q₁ q₂ heq ↦ by
      dsimp at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Subtype.ext (Prod.ext (Sum.inr.inj (Sum.inl.inj ha))
          (Sum.inr.inj (Sum.inl.inj hb)))
      · have hq1 := q₁.2; have hq2 := q₂.2
        have h1' := Sum.inr.inj (Sum.inl.inj ha)
        have h2' := Sum.inr.inj (Sum.inl.inj hb)
        omega
  have hnd5 : (l5.map Handshake.edge).Nodup := by
    dsimp only [l5]; rw [List.map_map]
    exact nodup_map_univ _ fun i j heq ↦ by
      dsimp at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Sum.inr.inj (Sum.inl.inj ha)
      · cases ha
  have he1 : ∀ e ∈ l1.map Handshake.edge, ∃ a b, e = s(.inl (.inl a), .inl (.inl b)) := by
    intro e he; rw [List.mem_map] at he; rcases he with ⟨_, hh, rfl⟩
    rw [List.mem_map] at hh; rcases hh with ⟨q, _, rfl⟩; exact ⟨q.1.1, q.1.2, rfl⟩
  have he2 : ∀ e ∈ l2.map Handshake.edge, ∃ i, e = s(.inl (.inl i), .inr ()) := by
    intro e he; rw [List.mem_map] at he; rcases he with ⟨_, hh, rfl⟩
    rw [List.mem_map] at hh; rcases hh with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have he3 : ∀ e ∈ l3.map Handshake.edge, ∃ i, e = s(.inl (.inl i), .inl (.inr i)) := by
    intro e he; rw [List.mem_map] at he; rcases he with ⟨_, hh, rfl⟩
    rw [List.mem_map] at hh; rcases hh with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have he4 : ∀ e ∈ l4.map Handshake.edge, ∃ a b, e = s(.inl (.inr a), .inl (.inr b)) := by
    intro e he; rw [List.mem_map] at he; rcases he with ⟨_, hh, rfl⟩
    rw [List.mem_map] at hh; rcases hh with ⟨q, _, rfl⟩; exact ⟨q.1.1, q.1.2, rfl⟩
  have he5 : ∀ e ∈ l5.map Handshake.edge, ∃ i, e = s(.inl (.inr i), .inr ()) := by
    intro e he; rw [List.mem_map] at he; rcases he with ⟨_, hh, rfl⟩
    rw [List.mem_map] at hh; rcases hh with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hnd12 : (l12.map Handshake.edge).Nodup := by
    rw [show l12 = l1 ++ l2 from rfl, List.map_append, List.nodup_append]
    refine ⟨hnd1, hnd2, fun e₁ hm1 e₂ hm2 heq ↦ ?_⟩
    obtain ⟨a, b, rfl⟩ := he1 e₁ hm1; obtain ⟨i, rfl⟩ := he2 e₂ hm2
    rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
    · cases hb
    · cases ha
  have hnd123 : (l123.map Handshake.edge).Nodup := by
    rw [show l123 = l12 ++ l3 from rfl, List.map_append, List.nodup_append]
    refine ⟨hnd12, hnd3, fun e₁ hm12 e₂ hm3 heq ↦ ?_⟩
    obtain ⟨i, rfl⟩ := he3 e₂ hm3
    rw [show l12 = l1 ++ l2 from rfl, List.map_append, List.mem_append] at hm12
    rcases hm12 with hm1 | hm2
    · obtain ⟨a, b, rfl⟩ := he1 e₁ hm1
      rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
      · cases Sum.inl.inj hb
      · cases Sum.inl.inj ha
    · obtain ⟨a, rfl⟩ := he2 e₁ hm2
      rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
      · cases hb
      · cases ha
  have hnd45 : (l45.map Handshake.edge).Nodup := by
    rw [show l45 = l4 ++ l5 from rfl, List.map_append, List.nodup_append]
    refine ⟨hnd4, hnd5, fun e₁ hm4 e₂ hm5 heq ↦ ?_⟩
    obtain ⟨a, b, rfl⟩ := he4 e₁ hm4; obtain ⟨i, rfl⟩ := he5 e₂ hm5
    rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
    · cases hb
    · cases ha
  have hnodup : (l.map Handshake.edge).Nodup := by
    rw [show l = l123 ++ l45 from rfl, List.map_append, List.nodup_append]
    refine ⟨hnd123, hnd45, fun e₁ hm123 e₂ hm45 heq ↦ ?_⟩
    simp only [l123, l12, l45, List.map_append, List.mem_append] at hm123 hm45
    rcases hm123 with (hm1 | hm2) | hm3 <;> rcases hm45 with hm4 | hm5
    · obtain ⟨a, b, rfl⟩ := he1 e₁ hm1; obtain ⟨c, d, rfl⟩ := he4 e₂ hm4
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases Sum.inl.inj ha
    · obtain ⟨a, b, rfl⟩ := he1 e₁ hm1; obtain ⟨c, rfl⟩ := he5 e₂ hm5
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · cases Sum.inl.inj ha
      · cases ha
    · obtain ⟨a, rfl⟩ := he2 e₁ hm2; obtain ⟨c, d, rfl⟩ := he4 e₂ hm4
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · cases Sum.inl.inj ha
      · cases hb
    · obtain ⟨a, rfl⟩ := he2 e₁ hm2; obtain ⟨c, rfl⟩ := he5 e₂ hm5
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · cases Sum.inl.inj ha
      · cases ha
    · obtain ⟨a, rfl⟩ := he3 e₁ hm3; obtain ⟨c, d, rfl⟩ := he4 e₂ hm4
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases Sum.inl.inj ha
    · obtain ⟨a, rfl⟩ := he3 e₁ hm3; obtain ⟨c, rfl⟩ := he5 e₂ hm5
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · cases Sum.inl.inj ha
      · cases ha
  have hs : IsHandshakeSeq (oddOptimalModel m) l := by
    refine isHandshakeSeq_of_nodup_cov hnodup ?_ ?_
    · intro h hh
      simp only [l, l123, l12, l45, l1, l2, l3, l4, l5, List.mem_append, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and] at hh
      rcases hh with ((⟨q, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | (⟨q, rfl⟩ | ⟨i, rfl⟩)
      · rw [Handshake.edge_double, mem_edgeSet]; exact q.2.ne
      · rw [Handshake.edge_double, mem_edgeSet]; trivial
      · rw [Handshake.edge_single, mem_edgeSet]; rfl
      · rw [Handshake.edge_double, mem_edgeSet]; exact q.2.ne
      · rw [Handshake.edge_double, mem_edgeSet]; trivial
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      rcases u with (i | i) | ⟨⟩ <;> rcases v with (j | j) | ⟨⟩
      · rcases lt_or_gt_of_ne (he : i ≠ j) with hlt | hgt
        · refine ⟨.double (.inl (.inl i)) (.pos (.inl i)) (.pos (.inl j))
            (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_injective.ne hlt.ne)
            (.inl (.inl j)), ?_, rfl⟩
          simp only [l, l123, l12, l1, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact Or.inl (Or.inl (Or.inl ⟨⟨(i, j), hlt⟩, rfl⟩))
        · refine ⟨.double (.inl (.inl j)) (.pos (.inl j)) (.pos (.inl i))
            (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_injective.ne hgt.ne)
            (.inl (.inl i)), ?_, Sym2.eq_swap⟩
          simp only [l, l123, l12, l1, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact Or.inl (Or.inl (Or.inl ⟨⟨(j, i), hgt⟩, rfl⟩))
      · change i = j at he; subst he
        refine ⟨.single (.inl (.inl i)) (.pos (.inl i)) (.inl (.inr i)), ?_, rfl⟩
        simp only [l, l123, l3, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨i, rfl⟩)
      · refine ⟨.double (.inl (.inl i)) (.pos (.inl i)) (.pos (.inr ()))
          (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr)
          (.inr ()), ?_, rfl⟩
        simp only [l, l123, l12, l2, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
      · change i = j at he; subst he
        refine ⟨.single (.inl (.inl i)) (.pos (.inl i)) (.inl (.inr i)), ?_, Sym2.eq_swap⟩
        simp only [l, l123, l3, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨i, rfl⟩)
      · rcases lt_or_gt_of_ne (he : i ≠ j) with hlt | hgt
        · refine ⟨.double (.inl (.inr i)) (.neg (.inl i)) (.neg (.inl j))
            (by rw [GloveSide.neg_glove, GloveSide.neg_glove]; exact Sum.inl_injective.ne hlt.ne)
            (.inl (.inr j)), ?_, rfl⟩
          simp only [l, l45, l4, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact Or.inr (Or.inl ⟨⟨(i, j), hlt⟩, rfl⟩)
        · refine ⟨.double (.inl (.inr j)) (.neg (.inl j)) (.neg (.inl i))
            (by rw [GloveSide.neg_glove, GloveSide.neg_glove]; exact Sum.inl_injective.ne hgt.ne)
            (.inl (.inr i)), ?_, Sym2.eq_swap⟩
          simp only [l, l45, l4, List.mem_append, List.mem_map, Finset.mem_toList,
            Finset.mem_univ, true_and]
          exact Or.inr (Or.inl ⟨⟨(j, i), hgt⟩, rfl⟩)
      · refine ⟨.double (.inl (.inr i)) (.neg (.inl i)) (.pos (.inr ()))
          (by rw [GloveSide.neg_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr)
          (.inr ()), ?_, rfl⟩
        simp only [l, l45, l5, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨i, rfl⟩)
      · refine ⟨.double (.inl (.inl j)) (.pos (.inl j)) (.pos (.inr ()))
          (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr)
          (.inr ()), ?_, Sym2.eq_swap⟩
        simp only [l, l123, l12, l2, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
      · refine ⟨.double (.inl (.inr j)) (.neg (.inl j)) (.pos (.inr ()))
          (by rw [GloveSide.neg_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr)
          (.inr ()), ?_, Sym2.eq_swap⟩
        simp only [l, l45, l5, List.mem_append, List.mem_map, Finset.mem_toList,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨j, rfl⟩)
      · exact he.elim
  calc gloveNumber (oddOptimalModel m) ≤ cost l := gloveNumber_le_cost hs hclean
    _ ≤ Fintype.card G := cost_le_fintype_card
    _ = m + 1 := by simp [G]

/-- Aligning a balanced cross-matching bipartition of `G` with
`matchedCliques (Nat.card V / 2)`. -/
private lemma exists_embedding_matchedCliques [Finite V] {G : SimpleGraph V}
    (h : HasBalancedMatchingBipartition G) :
    ∃ φ : V ↪ Fin (Nat.card V / 2) ⊕ Fin (Nat.card V / 2),
      G ≤ (matchedCliques (Nat.card V / 2)).comap φ := by
  classical
  obtain ⟨X, Y, hdisj, huniv, hcardXY, hmatch⟩ := h
  rw [isCrossMatching_iff] at hmatch
  have hVcard : Nat.card V = X.ncard + Y.ncard := by
    rw [← Set.ncard_univ, ← huniv, Set.ncard_union_eq hdisj (Set.toFinite X) (Set.toFinite Y)]
  let p := Nat.card V / 2
  have hpX : X.ncard = p := by omega
  have hpY : Y.ncard = p := by omega
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  let X' : Set X := {x : X | ∃ y : Y, G.Adj x.1 y.1}
  let Y' : Set Y := {y : Y | ∃ x : X, G.Adj x.1 y.1}
  let toY' : X' → Y' := fun x ↦ ⟨x.2.choose, x.1, x.2.choose_spec⟩
  let toX' : Y' → X' := fun y ↦ ⟨y.2.choose, y.1, y.2.choose_spec⟩
  have hleft : Function.LeftInverse toX' toY' := by
    intro x
    have h1 : G.Adj x.1.1 (toY' x).1.1 := x.2.choose_spec
    have h2 : G.Adj (toX' (toY' x)).1.1 (toY' x).1.1 := (toY' x).2.choose_spec
    have heq : (toX' (toY' x)).1.1 = x.1.1 :=
      hmatch.2 (toY' x).1.1 (toY' x).1.2 _ (toX' (toY' x)).1.2 _ x.1.2 h2 h1
    exact Subtype.ext (Subtype.ext heq)
  have hright : Function.RightInverse toX' toY' := by
    intro y
    have h1 : G.Adj (toX' y).1.1 y.1.1 := y.2.choose_spec
    have h2 : G.Adj (toX' y).1.1 (toY' (toX' y)).1.1 := (toX' y).2.choose_spec
    have heq : (toY' (toX' y)).1.1 = y.1.1 :=
      hmatch.1 (toX' y).1.1 (toX' y).1.2 _ (toY' (toX' y)).1.2 _ y.1.2 h2 h1
    exact Subtype.ext (Subtype.ext heq)
  let eM : X' ≃ Y' := ⟨toY', toX', hleft, hright⟩
  have hcard_compl : Fintype.card ↥(X'ᶜ) = Fintype.card ↥(Y'ᶜ) := by
    have hXsum := Fintype.card_congr (Equiv.Set.sumCompl X')
    have hYsum := Fintype.card_congr (Equiv.Set.sumCompl Y')
    rw [Fintype.card_sum] at hXsum hYsum
    have hXcard : Fintype.card X = p := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hpX]
    have hYcard : Fintype.card Y = p := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hpY]
    have hMcard : Fintype.card X' = Fintype.card Y' := Fintype.card_congr eM
    omega
  let eU : ↥(X'ᶜ) ≃ ↥(Y'ᶜ) := Fintype.equivOfCardEq hcard_compl
  let σ : X ≃ Y :=
    (Equiv.Set.sumCompl X').symm.trans ((Equiv.sumCongr eM eU).trans (Equiv.Set.sumCompl Y'))
  have hσ_adj : ∀ (x : X) (y : Y), G.Adj x.1 y.1 → σ x = y := by
    intro x y hxy
    have hx' : x ∈ X' := ⟨y, hxy⟩
    have hσx : σ x = (eM ⟨x, hx'⟩).1 := by
      simp [σ, Equiv.Set.sumCompl_symm_apply_of_mem hx']
    have hadj_eM : G.Adj x.1 (eM ⟨x, hx'⟩).1.1 := hx'.choose_spec
    have heq : (eM ⟨x, hx'⟩).1.1 = y.1 :=
      hmatch.1 x.1 x.2 _ (eM ⟨x, hx'⟩).1.2 _ y.2 hadj_eM hxy
    exact hσx.trans (Subtype.ext heq)
  let eX : X ≃ Fin p :=
    (Fintype.equivFin X).trans
      (finCongr (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hpX]))
  let eY : Y ≃ Fin p := σ.symm.trans eX
  let toSum : V → Fin p ⊕ Fin p := fun v ↦
    if hvX : v ∈ X then .inl (eX ⟨v, hvX⟩)
    else .inr (eY ⟨v, by
      have hv : v ∈ X ∪ Y := huniv ▸ Set.mem_univ v
      exact hv.resolve_left hvX⟩)
  have hinj : Function.Injective toSum := by
    intro u v heq
    by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
    · simp only [toSum, huX, hvX, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eX.injective (Sum.inl.inj heq))
    · simp only [toSum, huX, hvX, ↓reduceDIte] at heq
      cases heq
    · simp only [toSum, huX, hvX, ↓reduceDIte] at heq
      cases heq
    · simp only [toSum, huX, hvX, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eY.injective (Sum.inr.inj heq))
  let φ : V ↪ Fin p ⊕ Fin p := ⟨toSum, hinj⟩
  refine ⟨φ, fun u v huv ↦ ?_⟩
  rw [comap_adj]
  by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
  · simp only [φ, toSum, Function.Embedding.coeFn_mk, huX, hvX, ↓reduceDIte,
      matchedCliques_adj_inl_inl]
    intro heq
    exact huv.ne (by simpa using congrArg Subtype.val (eX.injective heq))
  · have hvY : v ∈ Y := (huniv ▸ Set.mem_univ v).resolve_left hvX
    simp only [φ, toSum, Function.Embedding.coeFn_mk, huX, hvX, ↓reduceDIte,
      matchedCliques_adj_inl_inr]
    have hσeq : σ ⟨u, huX⟩ = ⟨v, hvY⟩ := hσ_adj ⟨u, huX⟩ ⟨v, hvY⟩ huv
    simp [eY, ← hσeq]
  · have huY : u ∈ Y := (huniv ▸ Set.mem_univ u).resolve_left huX
    simp only [φ, toSum, Function.Embedding.coeFn_mk, huX, hvX, ↓reduceDIte,
      matchedCliques_adj_inr_inl]
    have hσeq : σ ⟨v, hvX⟩ = ⟨u, huY⟩ := hσ_adj ⟨v, hvX⟩ ⟨u, huY⟩ huv.symm
    simp [eY, ← hσeq]
  · simp only [φ, toSum, Function.Embedding.coeFn_mk, huX, hvX, ↓reduceDIte,
      matchedCliques_adj_inr_inr]
    intro heq
    exact huv.ne (by simpa using congrArg Subtype.val (eY.injective heq))

/-- Any finite graph admitting a balanced cross-matching bipartition has glove number at most
`⌊|V| / 2⌋`. -/
theorem HasBalancedMatchingBipartition.gloveNumber_le_half [Finite V] {G : SimpleGraph V}
    (h : HasBalancedMatchingBipartition G) :
    gloveNumber G ≤ Nat.card V / 2 := by
  obtain ⟨φ, hle⟩ := exists_embedding_matchedCliques h
  let emb : (matchedCliques (Nat.card V / 2)).comap φ ↪g matchedCliques (Nat.card V / 2) :=
    ⟨φ, fun {_ _} ↦ Iff.rfl⟩
  calc gloveNumber G ≤ gloveNumber ((matchedCliques (Nat.card V / 2)).comap φ) :=
        gloveNumber_mono hle
    _ ≤ gloveNumber (matchedCliques (Nat.card V / 2)) := gloveNumber_le_of_embedding emb
    _ ≤ Nat.card V / 2 := gloveNumber_matchedCliques_le _

/-- Sufficiency for even-order glove-optimal graphs: if a finite graph `G` with no isolated
vertices admits a balanced cross-matching bipartition, then `gl(G) = |V| / 2`. -/
theorem gloveNumber_eq_half_of_hasBalancedMatchingBipartition [Finite V] {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) (h : HasBalancedMatchingBipartition G) :
    gloveNumber G = Nat.card V / 2 := by
  have hle := h.gloveNumber_le_half
  have hge := ceil_half_card_le_gloveNumber hiso
  obtain ⟨p, hp⟩ := h.even_card
  omega

/-- Any finite graph admitting an apex balanced cross-matching bipartition has glove number at
most `⌈|V| / 2⌉`. -/
theorem HasApexBalancedMatchingBipartition.gloveNumber_le_succ_half [Finite V] {G : SimpleGraph V}
    (h : HasApexBalancedMatchingBipartition G) :
    gloveNumber G ≤ (Nat.card V + 1) / 2 := by
  classical
  obtain ⟨v₀, hv₀⟩ := h
  obtain ⟨φ₀, hle₀⟩ := exists_embedding_matchedCliques hv₀
  let m := Nat.card ({v₀}ᶜ : Set V) / 2
  have hcompl : Nat.card ({v₀}ᶜ : Set V) + 1 = Nat.card V := by
    rw [Nat.card_coe_set_eq]
    have hunion : (({v₀} : Set V) ∪ {v₀}ᶜ).ncard =
        ({v₀} : Set V).ncard + ({v₀}ᶜ : Set V).ncard :=
      Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _)
    rw [Set.union_compl_self, Set.ncard_univ, Set.ncard_singleton] at hunion
    omega
  obtain ⟨k, hk⟩ := hv₀.even_card
  have hm_eq : m + 1 = (Nat.card V + 1) / 2 := by
    dsimp only [m]
    omega
  let toOdd : V → (Fin m ⊕ Fin m) ⊕ Unit := fun u ↦
    if hu : u = v₀ then .inr () else .inl (φ₀ ⟨u, hu⟩)
  have hinj : Function.Injective toOdd := by
    intro u w heq
    by_cases hu : u = v₀ <;> by_cases hw : w = v₀
    · rw [hu, hw]
    · simp only [toOdd, hu, hw, ↓reduceDIte] at heq; cases heq
    · simp only [toOdd, hu, hw, ↓reduceDIte] at heq; cases heq
    · simp only [toOdd, hu, hw, ↓reduceDIte] at heq
      exact congrArg Subtype.val (φ₀.injective (Sum.inl.inj heq))
  let φ : V ↪ (Fin m ⊕ Fin m) ⊕ Unit := ⟨toOdd, hinj⟩
  have hle : G ≤ (oddOptimalModel m).comap φ := by
    intro u w huw
    rw [comap_adj]
    by_cases hu : u = v₀ <;> by_cases hw : w = v₀
    · exact (huw.ne (hu.trans hw.symm)).elim
    · simp only [φ, toOdd, Function.Embedding.coeFn_mk, hu, hw, ↓reduceDIte]; trivial
    · simp only [φ, toOdd, Function.Embedding.coeFn_mk, hu, hw, ↓reduceDIte]; trivial
    · simp only [φ, toOdd, Function.Embedding.coeFn_mk, hu, hw, ↓reduceDIte]
      exact hle₀ huw
  let emb : (oddOptimalModel m).comap φ ↪g oddOptimalModel m :=
    ⟨φ, fun {_ _} ↦ Iff.rfl⟩
  calc gloveNumber G ≤ gloveNumber ((oddOptimalModel m).comap φ) := gloveNumber_mono hle
    _ ≤ gloveNumber (oddOptimalModel m) := gloveNumber_le_of_embedding emb
    _ ≤ m + 1 := gloveNumber_oddOptimalModel_le m
    _ = (Nat.card V + 1) / 2 := hm_eq

/-- Sufficiency for odd-order glove-optimal graphs: if a finite graph `G` with no isolated
vertices admits an apex balanced cross-matching bipartition, then `gl(G) = (|V| + 1) / 2`. -/
theorem gloveNumber_eq_succ_half_of_hasApexBalancedMatchingBipartition [Finite V]
    {G : SimpleGraph V} (hiso : ∀ v : V, ¬ G.IsIsolated v)
    (h : HasApexBalancedMatchingBipartition G) :
    gloveNumber G = (Nat.card V + 1) / 2 :=
  le_antisymm h.gloveNumber_le_succ_half (ceil_half_card_le_gloveNumber hiso)

end GloveOptimalSufficiency

end Papers.arxiv_2610_17602
