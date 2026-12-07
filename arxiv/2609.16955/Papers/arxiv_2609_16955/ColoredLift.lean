module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.ColoredCharacterization

/-!
# Color-Forgetting Projection and Grafting Bridge on Half-Step States

This module constructs the uncolored projection `HalfStepColoredState.forgetColors` and canonical
$(2n - 5)$-edge bijection `HalfStepColoredState.edgeEquiv` on intermediate half-step states, and
establishes the graph-isomorphism leaf-reinsertion bridge `forgetColors_eq_reinsertLeaf_of_iso`
together with the skeleton-insertion theorem `forgetColors_of_insertSingletonOnSkeleton` for
arbitrary skeleton edges (`Section 2.2`, lines 1041–1453).

## Main declarations

- `HalfStepColoredState.forgetColors`, `HalfStepColoredState.edgeEquiv`: color-forgetting
  projection and canonical $(2n - 5)$-edge equivalence on intermediate half-step states.
- `HalfStepColoredState.forgetColors_eq_reinsertLeaf_of_iso`,
  `HalfStepColoredState.forgetColors_of_insertSingletonOnSkeleton`: graph-isomorphism reinsertion
  criterion and uncolored commutation when inserting a singleton color onto an arbitrary edge of
  `X'.skeleton`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`),
Section 2.2 (`\label{s: colored steps}`, lines 1041–1453).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset Matrix
open Finset PhylogeneticTree ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Grafted Vertex Embeddings and Surgery Isomorphism Helpers -/

section GraftHelpers

private lemma graftVertEquiv_apply_inr_inr {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAne : ∀ i ∈ C, (A i).Nonempty) (hAdisj : (C : Set ℕ).PairwiseDisjoint A)
    (hAbi : C.biUnion A = L) (a : {x : ℕ // x ∈ L}) :
    graftVertEquiv h0L C hC A hAne hAdisj hAbi (.inr (.inr a)) = .inl a :=
  graftVertEquiv_inr_inr h0L C hC A hAne hAdisj hAbi a

/-- Any vertex of the $i$-th colored subtree other than leaf `0` embeds into the `.inr` branch of
`GraftVert`. -/
theorem embedColoredVert_ne_inl {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (i : C) {w : CladogramVert (insert 0 (A i.1))}
    (hw : w ≠ .inl ⟨0, Finset.mem_insert_self 0 (A i.1)⟩) :
    ∃ z, embedColoredVert C hC A hAbi i w = .inr z := by
  cases w with
  | inl x =>
    have hx0 : x.1 ≠ 0 := fun h0 ↦ hw (congrArg Sum.inl (Subtype.ext h0))
    exact ⟨.inr ⟨x.1, hAbi ▸ Finset.mem_biUnion.mpr
      ⟨i.1, i.2, (Finset.mem_insert.mp x.2).resolve_left hx0⟩⟩,
      embedColoredVert_inl_ne_zero C hC A hAbi i x.2 hx0⟩
  | inr m => exact ⟨.inl ⟨i, m⟩, rfl⟩

/-- Non-zero vertices embedded by `embedColoredVert` from disjoint color classes have distinct
images in `GraftVert`. -/
theorem eq_color_of_embedColoredVert_eq {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAdisj : (C : Set ℕ).PairwiseDisjoint A) (hAbi : C.biUnion A = L)
    {i₁ i₂ : C} {w₁ : CladogramVert (insert 0 (A i₁.1))}
    {w₂ : CladogramVert (insert 0 (A i₂.1))}
    (hw₁ : w₁ ≠ .inl ⟨0, Finset.mem_insert_self 0 (A i₁.1)⟩)
    (hw₂ : w₂ ≠ .inl ⟨0, Finset.mem_insert_self 0 (A i₂.1)⟩)
    (heq : embedColoredVert C hC A hAbi i₁ w₁ = embedColoredVert C hC A hAbi i₂ w₂) :
    i₁ = i₂ := by
  rcases w₁ with ⟨x₁, hx₁⟩ | m₁ <;> rcases w₂ with ⟨x₂, hx₂⟩ | m₂
  · have hx1_0 : x₁ ≠ 0 := fun h0 ↦ hw₁ (congrArg Sum.inl (Subtype.ext h0))
    have hx2_0 : x₂ ≠ 0 := fun h0 ↦ hw₂ (congrArg Sum.inl (Subtype.ext h0))
    rw [embedColoredVert_inl_ne_zero C hC A hAbi i₁ hx₁ hx1_0,
      embedColoredVert_inl_ne_zero C hC A hAbi i₂ hx₂ hx2_0] at heq
    simp only [Sum.inr.injEq, Subtype.mk.injEq] at heq
    subst heq
    have hx1A : x₁ ∈ A i₁.1 := (Finset.mem_insert.mp hx₁).resolve_left hx1_0
    have hx2A : x₁ ∈ A i₂.1 := (Finset.mem_insert.mp hx₂).resolve_left hx2_0
    by_contra hne
    exact Finset.disjoint_left.mp
      (hAdisj i₁.2 i₂.2 (fun h ↦ hne (Subtype.ext h))) hx1A hx2A
  · have hx1_0 : x₁ ≠ 0 := fun h0 ↦ hw₁ (congrArg Sum.inl (Subtype.ext h0))
    rw [embedColoredVert_inl_ne_zero C hC A hAbi i₁ hx₁ hx1_0, embedColoredVert_inr] at heq
    cases heq
  · have hx2_0 : x₂ ≠ 0 := fun h0 ↦ hw₂ (congrArg Sum.inl (Subtype.ext h0))
    rw [embedColoredVert_inr, embedColoredVert_inl_ne_zero C hC A hAbi i₂ hx₂ hx2_0] at heq
    cases heq
  · rw [embedColoredVert_inr, embedColoredVert_inr] at heq
    simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at heq
    exact heq.1

/-- Vertex map sending leaf `0` of colored subtree `i` to its skeleton attachment point
`S.isCladogramGraph_reprGraph.leafInternalNeighbor hC i`, and all other vertices to
`embedColoredVert C hC A hAbi i w`. -/
noncomputable def graftColoredVert {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (S : Cladogram C) (i : C) (w : CladogramVert (insert 0 (A i.1))) :
    GraftVert (L := L) C A :=
  if w = .inl ⟨0, Finset.mem_insert_self 0 (A i.1)⟩ then
    .inl (S.isCladogramGraph_reprGraph.leafInternalNeighbor hC i)
  else
    embedColoredVert C hC A hAbi i w

/-- Value of `graftColoredVert` at root leaf `0`. -/
@[simp]
theorem graftColoredVert_inl_zero {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (S : Cladogram C) (i : C) :
    graftColoredVert C hC A hAbi S i (.inl ⟨0, Finset.mem_insert_self 0 (A i.1)⟩) =
      .inl (S.isCladogramGraph_reprGraph.leafInternalNeighbor hC i) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Value of `graftColoredVert` away from root leaf `0`. -/
theorem graftColoredVert_of_ne_zero {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (S : Cladogram C) (i : C) {w : CladogramVert (insert 0 (A i.1))}
    (hw : w ≠ .inl ⟨0, Finset.mem_insert_self 0 (A i.1)⟩) :
    graftColoredVert C hC A hAbi S i w = embedColoredVert C hC A hAbi i w :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hw

/-- Characterization of when `graftColoredVert` lands in the `.inl` skeleton-vertex piece. -/
theorem graftColoredVert_eq_inl_iff {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (S : Cladogram C) (i : C) (w : CladogramVert (insert 0 (A i.1))) (k : Fin (#C - 2)) :
    graftColoredVert C hC A hAbi S i w = .inl k ↔
      w = .inl ⟨0, Finset.mem_insert_self 0 (A i.1)⟩ ∧
        S.isCladogramGraph_reprGraph.leafInternalNeighbor hC i = k := by
  by_cases hw : w = .inl ⟨0, Finset.mem_insert_self 0 (A i.1)⟩
  · subst hw
    simp only [graftColoredVert_inl_zero, Sum.inl.injEq, true_and]
  · rw [graftColoredVert_of_ne_zero C hC A hAbi S i hw]
    obtain ⟨z, hz⟩ := embedColoredVert_ne_inl C hC A hAbi i hw
    rw [hz]
    exact iff_of_false (fun h ↦ by cases h) fun h ↦ hw h.1

/-- `graftColoredVert` is injective for every active color `i`. -/
theorem graftColoredVert_injective {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (S : Cladogram C) (i : C) :
    Function.Injective (graftColoredVert C hC A hAbi S i) := by
  intro w₁ w₂ h
  dsimp only [graftColoredVert] at h
  split_ifs at h with h1 h2 h2
  · exact h1.trans h2.symm
  · obtain ⟨z, hz⟩ := embedColoredVert_ne_inl C hC A hAbi i h2; rw [hz] at h; cases h
  · obtain ⟨z, hz⟩ := embedColoredVert_ne_inl C hC A hAbi i h1; rw [hz] at h; cases h
  · rcases w₁ with ⟨a₁, ha₁⟩ | m₁ <;> rcases w₂ with ⟨a₂, ha₂⟩ | m₂
    · have ha1 : a₁ ≠ 0 := fun h0 ↦ h1 (congrArg Sum.inl (Subtype.ext h0))
      have ha2 : a₂ ≠ 0 := fun h0 ↦ h2 (congrArg Sum.inl (Subtype.ext h0))
      rw [embedColoredVert_inl_ne_zero C hC A hAbi i ha₁ ha1,
        embedColoredVert_inl_ne_zero C hC A hAbi i ha₂ ha2] at h
      simp only [Sum.inr.injEq, Subtype.mk.injEq] at h
      exact congrArg Sum.inl (Subtype.ext h)
    · have ha1 : a₁ ≠ 0 := fun h0 ↦ h1 (congrArg Sum.inl (Subtype.ext h0))
      rw [embedColoredVert_inl_ne_zero C hC A hAbi i ha₁ ha1, embedColoredVert_inr] at h
      cases h
    · have ha2 : a₂ ≠ 0 := fun h0 ↦ h2 (congrArg Sum.inl (Subtype.ext h0))
      rw [embedColoredVert_inr, embedColoredVert_inl_ne_zero C hC A hAbi i ha₂ ha2] at h
      cases h
    · rw [embedColoredVert_inr, embedColoredVert_inr] at h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq] at h
      exact congrArg Sum.inr h.2

private noncomputable def graftSkeletonVert {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (T : ∀ i : C, Cladogram (insert 0 (A i.1))) :
    CladogramVert C → GraftVert (L := L) C A
  | .inr k => .inl k
  | .inl i => embedColoredVert C hC A hAbi i
      (((T i).isCladogramGraph_reprGraph.existsUnique_adj_inl
        ⟨0, Finset.mem_insert_self 0 _⟩).choose)

private lemma graftSkeletonVert_injective {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAdisj : (C : Set ℕ).PairwiseDisjoint A) (hAbi : C.biUnion A = L)
    (T : ∀ i : C, Cladogram (insert 0 (A i.1))) :
    Function.Injective (graftSkeletonVert C hC A hAbi T) := by
  have hr_ne : ∀ i : C,
      ((T i).isCladogramGraph_reprGraph.existsUnique_adj_inl
        ⟨0, Finset.mem_insert_self 0 _⟩).choose ≠
        .inl ⟨0, Finset.mem_insert_self 0 _⟩ := fun i h0 ↦
    (T i).reprGraph.loopless.irrefl _
      (h0 ▸ ((T i).isCladogramGraph_reprGraph.existsUnique_adj_inl
        ⟨0, Finset.mem_insert_self 0 _⟩).choose_spec.1)
  rintro (i₁ | k₁) (i₂ | k₂) h
  · exact congrArg Sum.inl
      (eq_color_of_embedColoredVert_eq C hC A hAdisj hAbi (hr_ne i₁) (hr_ne i₂) h)
  · obtain ⟨z, hz⟩ := embedColoredVert_ne_inl C hC A hAbi i₁ (hr_ne i₁)
    dsimp only [graftSkeletonVert] at h; rw [hz] at h; cases h
  · obtain ⟨z, hz⟩ := embedColoredVert_ne_inl C hC A hAbi i₂ (hr_ne i₂)
    dsimp only [graftSkeletonVert] at h; rw [hz] at h; cases h
  · exact congrArg Sum.inr (Sum.inl.inj h)

private lemma graftColoredVert_adj {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (T : ∀ i : C, Cladogram (insert 0 (A i.1))) (S : Cladogram C)
    (i : C) {w₁ w₂ : CladogramVert (insert 0 (A i.1))} (hadj : (T i).reprGraph.Adj w₁ w₂) :
    (graftSimpleGraph C hC A hAbi T S).Adj
      (graftColoredVert C hC A hAbi S i w₁) (graftColoredVert C hC A hAbi S i w₂) := by
  let z0 : {a : ℕ // a ∈ insert 0 (A i.1)} := ⟨0, Finset.mem_insert_self 0 _⟩
  let hGT := (T i).isCladogramGraph_reprGraph
  have hr_uniq : ∀ w, (T i).reprGraph.Adj (.inl z0) w →
      w = (hGT.existsUnique_adj_inl z0).choose := (hGT.existsUnique_adj_inl z0).choose_spec.2
  by_cases hw₁ : w₁ = .inl z0
  · subst hw₁
    have hw₂_eq := hr_uniq w₂ hadj
    have hw₂_ne : w₂ ≠ .inl z0 := fun h ↦ (T i).reprGraph.loopless.irrefl _ (h ▸ hadj)
    obtain ⟨z, hz⟩ := embedColoredVert_ne_inl C hC A hAbi i hw₂_ne
    rw [graftColoredVert_inl_zero, graftColoredVert_of_ne_zero C hC A hAbi S i hw₂_ne, hz]
    exact ⟨i, rfl, by dsimp only; rwa [← hw₂_eq]⟩
  · by_cases hw₂ : w₂ = .inl z0
    · subst hw₂
      have hw₁_eq := hr_uniq w₁ hadj.symm
      obtain ⟨z, hz⟩ := embedColoredVert_ne_inl C hC A hAbi i hw₁
      rw [graftColoredVert_of_ne_zero C hC A hAbi S i hw₁, graftColoredVert_inl_zero, hz]
      exact ⟨i, rfl, by dsimp only; rwa [← hw₁_eq]⟩
    · rw [graftColoredVert_of_ne_zero C hC A hAbi S i hw₁,
        graftColoredVert_of_ne_zero C hC A hAbi S i hw₂]
      rcases w₁ with ⟨a₁, ha₁⟩ | m₁ <;> rcases w₂ with ⟨a₂, ha₂⟩ | m₂
      · exfalso
        have ha1 : a₁ ≠ 0 := fun h0 ↦ hw₁ (congrArg Sum.inl (Subtype.ext h0))
        have ha2 : a₂ ≠ 0 := fun h0 ↦ hw₂ (congrArg Sum.inl (Subtype.ext h0))
        have ha1A : a₁ ∈ A i.1 := (Finset.mem_insert.mp ha₁).resolve_left ha1
        have ha2A : a₂ ∈ A i.1 := (Finset.mem_insert.mp ha₂).resolve_left ha2
        by_cases hle1 : #(A i.1) ≤ 1
        · obtain rfl : a₁ = a₂ := Finset.card_le_one.mp hle1 a₁ ha1A a₂ ha2A
          exact (T i).reprGraph.loopless.irrefl _ hadj
        · have h0 : (0 : ℕ) ∉ A i.1 := fun h0 ↦
            h0L (hAbi ▸ Finset.mem_biUnion.mpr ⟨i.1, i.2, h0⟩)
          exact hGT.not_adj_inl_inl
            (by rw [Finset.card_insert_of_notMem h0]; omega) ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hadj
      · have ha1 : a₁ ≠ 0 := fun h0 ↦ hw₁ (congrArg Sum.inl (Subtype.ext h0))
        have ha1A : a₁ ∈ A i.1 := (Finset.mem_insert.mp ha₁).resolve_left ha1
        change (graftSimpleGraph C hC A hAbi T S).Adj (if h : a₁ = 0 then _ else _)
          (.inr (.inl ⟨i, m₂⟩))
        simp only [ha1, ↓reduceDIte]
        exact ⟨ha1A, hadj⟩
      · have ha2 : a₂ ≠ 0 := fun h0 ↦ hw₂ (congrArg Sum.inl (Subtype.ext h0))
        have ha2A : a₂ ∈ A i.1 := (Finset.mem_insert.mp ha₂).resolve_left ha2
        change (graftSimpleGraph C hC A hAbi T S).Adj (.inr (.inl ⟨i, m₁⟩))
          (if h : a₂ = 0 then _ else _)
        simp only [ha2, ↓reduceDIte]
        exact ⟨ha2A, hadj⟩
      · exact ⟨rfl, hadj⟩

private lemma graftSkeletonVert_adj {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (T : ∀ i : C, Cladogram (insert 0 (A i.1))) (S : Cladogram C)
    {w₁ w₂ : CladogramVert C} (hadj : S.reprGraph.Adj w₁ w₂) :
    (graftSimpleGraph C hC A hAbi T S).Adj
      (graftSkeletonVert C hC A hAbi T w₁) (graftSkeletonVert C hC A hAbi T w₂) := by
  have hr_ne : ∀ i : C,
      ((T i).isCladogramGraph_reprGraph.existsUnique_adj_inl
        ⟨0, Finset.mem_insert_self 0 _⟩).choose ≠
        .inl ⟨0, Finset.mem_insert_self 0 _⟩ := fun i h0 ↦
    (T i).reprGraph.loopless.irrefl _
      (h0 ▸ ((T i).isCladogramGraph_reprGraph.existsUnique_adj_inl
        ⟨0, Finset.mem_insert_self 0 _⟩).choose_spec.1)
  rcases w₁ with i₁ | k₁ <;> rcases w₂ with i₂ | k₂
  · exact (S.isCladogramGraph_reprGraph.not_adj_inl_inl hC i₁ i₂ hadj).elim
  · obtain ⟨z, hz⟩ := embedColoredVert_ne_inl C hC A hAbi i₁ (hr_ne i₁)
    dsimp only [graftSkeletonVert]; rw [hz]
    exact ⟨i₁, (S.isCladogramGraph_reprGraph.eq_leafInternalNeighbor_of_adj hC hadj).symm, hz⟩
  · obtain ⟨z, hz⟩ := embedColoredVert_ne_inl C hC A hAbi i₂ (hr_ne i₂)
    dsimp only [graftSkeletonVert]; rw [hz]
    exact ⟨i₂,
      (S.isCladogramGraph_reprGraph.eq_leafInternalNeighbor_of_adj hC hadj.symm).symm, hz⟩
  · exact hadj

private noncomputable def insertLeafAuxMapIso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H) (e : G.edgeSet) :
    insertLeafAux G e ≃g insertLeafAux H (iso.mapEdgeSet e) where
  toEquiv := Equiv.sumCongr iso.toEquiv (Equiv.refl Bool)
  map_rel_iff' := fun {x y} ↦ by
    have hmem : ∀ u, iso u ∈ (iso.mapEdgeSet e).1 ↔ u ∈ e.1 := fun u ↦ by
      change iso u ∈ Sym2.map iso e.1 ↔ u ∈ e.1
      rw [Sym2.mem_map]
      exact ⟨fun ⟨z, hz, hzu⟩ ↦ iso.injective hzu ▸ hz, fun hu ↦ ⟨u, hu, rfl⟩⟩
    rcases x with u | b₁ <;> rcases y with v | b₂
    · change (H.Adj (iso u) (iso v) ∧ s(iso u, iso v) ≠ Sym2.map iso e.1) ↔
        G.Adj u v ∧ s(u, v) ≠ e.1
      rw [iso.map_adj_iff, ← Sym2.map_mk, (Sym2.map.injective iso.injective).ne_iff]
    · exact and_congr_right fun _ ↦ hmem u
    · exact and_congr_right fun _ ↦ hmem v
    · exact Iff.rfl

/-- Graph isomorphism between `T.reprGraph` and `insertLeafAux T'.reprGraph e` whenever `T` is
obtained from `T'` by inserting leaf `x ∉ L₁` onto edge `e` (up to `Cladogram.cast`). -/
noncomputable def reprIsoInsertLeafAux {L₁ L₂ : Finset ℕ}
    {T' : Cladogram L₁} {x : ℕ} (hx : x ∉ L₁) {e : T'.Edge}
    (hcast : insert x L₁ = L₂) {T : Cladogram L₂}
    (hT : T = (T'.insertLeaf hx e).cast hcast) :
    {iso : T.reprGraph ≃g insertLeafAux T'.reprGraph (T'.reprEdgeEquiv.symm e) //
      iso (.inl ⟨x, hcast ▸ Finset.mem_insert_self x L₁⟩) = .inr true ∧
      ∀ a : {y : ℕ // y ∈ L₁},
        iso (.inl ⟨a.1, hcast ▸ Finset.mem_insert_of_mem a.2⟩) = .inl (.inl a)} := by
  let er := T'.reprEdgeEquiv.symm e
  have he : e = Cladogram.edgeEquivOfMk T'.mk_reprGraph er :=
    (T'.reprEdgeEquiv.apply_symm_apply e).symm
  have hmk : Cladogram.mk T.reprGraph T.isCladogramGraph_reprGraph =
      Cladogram.mk
        ((insertLeafGraph T'.reprGraph hx er).map (cladogramVertCast hcast).toEmbedding)
        ((isCladogramGraph_insertLeafGraph T'.isCladogramGraph_reprGraph hx
          er).map_cladogramVertCast hcast) := by
    rw [T.mk_reprGraph, hT, he, Cladogram.insertLeaf_edgeEquivOfMk, Cladogram.cast_mk]
  let lf := (Cladogram.mk_eq_mk_iff.mp hmk).some
  let hL₁ := two_le_card_of_mem_edgeSet er
  let iso : T.reprGraph ≃g insertLeafAux T'.reprGraph er :=
    (lf.1.trans (Iso.map (cladogramVertCast hcast) _).symm).trans
      (Iso.comap (insertLeafVertEquiv hL₁ hx).symm _)
  refine ⟨iso, ?_, fun a ↦ ?_⟩
  · change (insertLeafVertEquiv hL₁ hx).symm
      ((cladogramVertCast hcast).symm (lf (.inl ⟨x, _⟩))) = .inr true
    rw [lf.map_inl]
    have h1 : (cladogramVertCast hcast).symm (.inl ⟨x, hcast ▸ Finset.mem_insert_self x L₁⟩) =
        insertLeafNewLeaf L₁ x := congrArg Sum.inl (Subtype.ext rfl)
    rw [h1]; exact (insertLeafVertEquiv hL₁ hx).symm_apply_eq.mpr rfl
  · change (insertLeafVertEquiv hL₁ hx).symm
      ((cladogramVertCast hcast).symm (lf (.inl ⟨a.1, _⟩))) = .inl (.inl a)
    rw [lf.map_inl]
    have h1 : (cladogramVertCast hcast).symm (.inl ⟨a.1, hcast ▸ Finset.mem_insert_of_mem a.2⟩) =
        insertLeafOldVert hx (.inl a) := congrArg Sum.inl (Subtype.ext rfl)
    rw [h1]; exact (insertLeafVertEquiv hL₁ hx).symm_apply_eq.mpr rfl

/-- Graph isomorphism between `T.reprGraph` and `T'.reprGraph` whenever `T = T'.cast hcast`. -/
noncomputable def reprIsoCast {L₁ L₂ : Finset ℕ}
    {T' : Cladogram L₁} (hcast : L₁ = L₂) {T : Cladogram L₂} (hT : T = T'.cast hcast) :
    {iso : T.reprGraph ≃g T'.reprGraph //
      ∀ a : {y : ℕ // y ∈ L₁}, iso (.inl ⟨a.1, hcast ▸ a.2⟩) = .inl a} := by
  have hmk : Cladogram.mk T.reprGraph T.isCladogramGraph_reprGraph =
      Cladogram.mk (T'.reprGraph.map (cladogramVertCast hcast).toEmbedding)
        (T'.isCladogramGraph_reprGraph.map_cladogramVertCast hcast) := by
    rw [T.mk_reprGraph, hT, ← T'.mk_reprGraph, Cladogram.cast_mk, T'.mk_reprGraph]
  let lf := (Cladogram.mk_eq_mk_iff.mp hmk).some
  refine ⟨lf.1.trans (Iso.map (cladogramVertCast hcast) _).symm, fun a ↦ ?_⟩
  change (cladogramVertCast hcast).symm (lf (.inl ⟨a.1, hcast ▸ a.2⟩)) = .inl a
  rw [lf.map_inl]
  exact congrArg Sum.inl (Subtype.ext rfl)

/-- Internal vertices of `insertLeafAux T'.reprGraph _` map back to internal vertices under
`(reprIsoInsertLeafAux hx hcast hT).1.symm`. -/
theorem exists_inr_of_reprIsoInsertLeafAux {L₁ L₂ : Finset ℕ}
    {T' : Cladogram L₁} {x : ℕ} (hx : x ∉ L₁) {e : T'.Edge}
    (hcast : insert x L₁ = L₂) {T : Cladogram L₂}
    (hT : T = (T'.insertLeaf hx e).cast hcast)
    (w : CladogramVert L₁ ⊕ Bool)
    (hw : w = .inr false ∨ ∃ m : Fin (#L₁ - 2), w = .inl (.inr m)) :
    ∃ k : Fin (#L₂ - 2), (reprIsoInsertLeafAux hx hcast hT).1.symm w = .inr k := by
  subst hcast
  let pack := reprIsoInsertLeafAux hx rfl hT
  cases hk : pack.1.symm w with
  | inr k => exact ⟨k, rfl⟩
  | inl y =>
    have hw_eq : w = pack.1 (.inl y) := by rw [← hk, pack.1.apply_symm_apply]
    by_cases hyx : y.1 = x
    · have hy_eq : y = ⟨x, Finset.mem_insert_self x L₁⟩ := Subtype.ext hyx
      rw [hy_eq, pack.2.1] at hw_eq
      rcases hw with rfl | ⟨m, rfl⟩ <;> cases hw_eq
    · have ha : y.1 ∈ L₁ := (Finset.mem_insert.mp y.2).resolve_left hyx
      have hy_eq : y = ⟨y.1, Finset.mem_insert_of_mem ha⟩ := Subtype.ext rfl
      rw [hy_eq, pack.2.2 ⟨y.1, ha⟩] at hw_eq
      rcases hw with rfl | ⟨m, rfl⟩ <;> cases hw_eq

/-- Internal vertices of `T'.reprGraph` map back to internal vertices under
`(reprIsoCast hcast hT).1.symm`. -/
theorem exists_inr_of_reprIsoCast {L₁ L₂ : Finset ℕ}
    {T' : Cladogram L₁} (hcast : L₁ = L₂) {T : Cladogram L₂} (hT : T = T'.cast hcast)
    (m : Fin (#L₁ - 2)) :
    ∃ k : Fin (#L₂ - 2), (reprIsoCast hcast hT).1.symm (.inr m) = .inr k := by
  subst hcast
  let pack := reprIsoCast rfl hT
  cases hk : pack.1.symm (.inr m) with
  | inr k => exact ⟨k, rfl⟩
  | inl y =>
    have hm_eq : (.inr m : CladogramVert L₁) = pack.1 (.inl y) := by
      rw [← hk, pack.1.apply_symm_apply]
    rw [pack.2 y] at hm_eq
    cases hm_eq

/-- Heterogeneous equality between a cast cladogram and the original cladogram. -/
theorem cast_heq {M₁ M₂ : Finset ℕ} (h : M₁ = M₂) (A : Cladogram M₁) :
    HEq (A.cast h) A := by
  subst h; rfl

/-- Converting heterogeneous equality of cladograms on equal leaf sets into an equality via
`Cladogram.cast`. -/
theorem eq_cast_of_heq {M₁ M₂ : Finset ℕ} (h : M₁ = M₂)
    {A : Cladogram M₁} {B : Cladogram M₂} (hBA : HEq B A) : B = A.cast h := by
  subst h; exact eq_of_heq hBA

/-- Heterogeneous equality of `insertLeaf` under `Cladogram.cast` and `Cladogram.castEdge`. -/
theorem insertLeaf_cast_castEdge_heq {M₁ M₂ : Finset ℕ} (h : M₁ = M₂)
    (T : Cladogram M₁) {x : ℕ} (hx₁ : x ∉ M₁) (hx₂ : x ∉ M₂) (e : T.Edge) :
    HEq ((T.cast h).insertLeaf hx₂ (Cladogram.castEdge h T e)) (T.insertLeaf hx₁ e) := by
  subst h; rfl

/-- If two distinct elements belong to a `Sym2` pair, the pair equals `s(a, b)`. -/
theorem sym2_eq_of_two_mem {α : Type*} {e : Sym2 α} {a b : α}
    (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) : e = s(a, b) := by
  induction e using Sym2.ind with
  | h x y =>
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with h | h
    · exact (hab h.symm).elim
    · rw [h]
    · rw [h, Sym2.eq_swap]
    · exact (hab h.symm).elim

/-- Any edge of `S.reprGraph` (`3 ≤ #C`) containing leaf `.inl j` is the leaf edge at `j`. -/
theorem reprGraph_edge_eq_of_mem_inl {C : Finset ℕ} (S : Cladogram C) (hC : 3 ≤ #C)
    (es : S.reprGraph.edgeSet) (j : {a : ℕ // a ∈ C})
    (hj : (.inl j : CladogramVert C) ∈ es.1) :
    es.1 = s(.inl j, .inr (S.isCladogramGraph_reprGraph.leafInternalNeighbor hC j)) := by
  rcases es with ⟨e_val, he_mem⟩
  induction e_val using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.mp hj with rfl | rfl
    · exact congrArg (fun x ↦ s((.inl j : CladogramVert C), x))
        ((S.isCladogramGraph_reprGraph.adj_inl_iff hC j b).mp he_mem)
    · exact Sym2.eq_swap.trans <| congrArg (fun x ↦ s((.inl j : CladogramVert C), x))
        ((S.isCladogramGraph_reprGraph.adj_inl_iff hC j a).mp he_mem.symm)

end GraftHelpers

/-! ### 2. Half-Step Projection and Canonical Edge Bijection -/

namespace HalfStepColoredState

/-- Color-forgetting projection on intermediate half-step states $X'$, producing an uncolored
cladogram on $\{1, \dots, n\} \setminus \{\ell\}$. -/
noncomputable def forgetColors {n : ℕ} (X' : HalfStepColoredState n) :
    Cladogram ((Finset.Icc 1 n).erase X'.removedLeaf.1) :=
  graftCladogram (by simp) X'.activeColors X'.three_le_card_activeColors X'.leafSet
    X'.leafSet_nonempty X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet X'.coloredTree X'.skeleton

/-- Definitional unfolding of `HalfStepColoredState.forgetColors`. -/
theorem forgetColors_def {n : ℕ} (X' : HalfStepColoredState n) :
    X'.forgetColors =
      graftCladogram (by simp) X'.activeColors X'.three_le_card_activeColors X'.leafSet
        X'.leafSet_nonempty X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet X'.coloredTree
        X'.skeleton := by rfl

/-- Underlying grafted simple graph representing `X'.forgetColors`. -/
noncomputable def halfGraftGraph {n : ℕ} (X' : HalfStepColoredState n) :
    SimpleGraph (GraftVert (L := (Finset.Icc 1 n).erase X'.removedLeaf.1)
      X'.activeColors X'.leafSet) :=
  graftSimpleGraph X'.activeColors X'.three_le_card_activeColors X'.leafSet X'.biUnion_leafSet
    X'.coloredTree X'.skeleton

/-- Definitional unfolding of `HalfStepColoredState.halfGraftGraph`. -/
theorem halfGraftGraph_def {n : ℕ} (X' : HalfStepColoredState n) :
    halfGraftGraph X' =
      graftSimpleGraph X'.activeColors X'.three_le_card_activeColors X'.leafSet X'.biUnion_leafSet
        X'.coloredTree X'.skeleton := by rfl

/-- Maps an edge of `X'.skeleton.reprGraph` into an edge of `halfGraftGraph X'`. -/
noncomputable def skelEdgeToGraftEdge {n : ℕ} (X' : HalfStepColoredState n)
    (es : X'.skeleton.reprGraph.edgeSet) : (halfGraftGraph X').edgeSet :=
  ⟨Sym2.map (graftSkeletonVert X'.activeColors X'.three_le_card_activeColors X'.leafSet
      X'.biUnion_leafSet X'.coloredTree) es.1, by
    rcases es with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | h u v =>
      exact graftSkeletonVert_adj X'.activeColors X'.three_le_card_activeColors X'.leafSet
        X'.biUnion_leafSet X'.coloredTree X'.skeleton he₀⟩

/-- Maps an edge of `(X'.coloredTree i).reprGraph` into an edge of `halfGraftGraph X'`. -/
noncomputable def colEdgeToGraftEdge {n : ℕ} (X' : HalfStepColoredState n)
    (i : X'.activeColors) (ei : (X'.coloredTree i).reprGraph.edgeSet) :
    (halfGraftGraph X').edgeSet :=
  ⟨Sym2.map (graftColoredVert X'.activeColors X'.three_le_card_activeColors X'.leafSet
      X'.biUnion_leafSet X'.skeleton i) ei.1, by
    rcases ei with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | h u v =>
      exact graftColoredVert_adj (by simp) X'.activeColors X'.three_le_card_activeColors
        X'.leafSet X'.biUnion_leafSet X'.coloredTree X'.skeleton i he₀⟩

/-- Underlying `Sym2` pair of `colEdgeToGraftEdge`. -/
theorem colEdgeToGraftEdge_val {n : ℕ} (X' : HalfStepColoredState n)
    (i : X'.activeColors) (ei : (X'.coloredTree i).reprGraph.edgeSet) :
    (colEdgeToGraftEdge X' i ei).1 =
      Sym2.map (graftColoredVert X'.activeColors X'.three_le_card_activeColors X'.leafSet
        X'.biUnion_leafSet X'.skeleton i) ei.1 := by rfl

/-- Canonical map sending an edge of `halfGraftGraph X'` to `X'.forgetColors.Edge`. -/
noncomputable def graftEdgeToForgetEdge {n : ℕ} (X' : HalfStepColoredState n)
    (eH : (halfGraftGraph X').edgeSet) : X'.forgetColors.Edge :=
  let eqv := graftVertEquiv (by simp) X'.activeColors X'.three_le_card_activeColors X'.leafSet
    X'.leafSet_nonempty X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet
  Cladogram.edgeEquivOfMk (X := X'.forgetColors) rfl
    ((Iso.map eqv (halfGraftGraph X')).mapEdgeSet eH)

private lemma graftEdgeToForgetEdge_eq {n : ℕ} (X' : HalfStepColoredState n)
    (eH : (halfGraftGraph X').edgeSet) :
    let eqv := graftVertEquiv (by simp) X'.activeColors X'.three_le_card_activeColors X'.leafSet
      X'.leafSet_nonempty X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet
    graftEdgeToForgetEdge X' eH =
      Cladogram.edgeEquivOfMk (X := X'.forgetColors) rfl
        ((Iso.map eqv (halfGraftGraph X')).mapEdgeSet eH) := rfl

/-- Maps an edge `e : X'.Edge` into `(halfGraftGraph X').edgeSet`. -/
noncomputable def edgeToGraftEdge {n : ℕ} (X' : HalfStepColoredState n) :
    X'.Edge → (halfGraftGraph X').edgeSet
  | .inl ⟨i, ei⟩ => colEdgeToGraftEdge X' i ((X'.coloredTree i).reprEdgeEquiv.symm ei)
  | .inr e0 => skelEdgeToGraftEdge X' (X'.skeleton.reprEdgeEquiv.symm e0.1)

/-- Evaluation of `edgeToGraftEdge` on a colored component edge `.inl ⟨i, ei⟩`. -/
theorem edgeToGraftEdge_inl {n : ℕ} (X' : HalfStepColoredState n)
    (i : X'.activeColors) (ei : (X'.coloredTree i).Edge) :
    edgeToGraftEdge X' (.inl ⟨i, ei⟩) =
      colEdgeToGraftEdge X' i ((X'.coloredTree i).reprEdgeEquiv.symm ei) := by rfl

/-- Evaluation of `edgeToGraftEdge` on an internal skeleton edge `.inr e0`. -/
theorem edgeToGraftEdge_inr {n : ℕ} (X' : HalfStepColoredState n)
    (e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors) :
    edgeToGraftEdge X' (.inr e0) =
      skelEdgeToGraftEdge X' (X'.skeleton.reprEdgeEquiv.symm e0.1) := by rfl

private lemma internalSkeletonEdge_endpoints_inr {C : Finset ℕ} (S : Cladogram C) (hC : 3 ≤ #C)
    (e0 : InternalSkeletonEdge S hC) {w : CladogramVert C}
    (hw : w ∈ (S.reprEdgeEquiv.symm e0.1).1) : ∃ k : Fin (#C - 2), w = .inr k := by
  cases w with
  | inr k => exact ⟨k, rfl⟩
  | inl i =>
    exfalso
    obtain ⟨e_val, he_mem, hes⟩ :
        ∃ e_val he_mem, S.reprEdgeEquiv.symm e0.1 = ⟨e_val, he_mem⟩ := ⟨_, _, rfl⟩
    rw [hes] at hw
    induction e_val using Sym2.ind with
    | h a b =>
      have hadj : S.reprGraph.Adj a b := he_mem
      have hi : a = .inl i ∨ b = .inl i := by
        rcases Sym2.mem_iff.mp hw with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hleaf_eq : s(a, b) =
          s((.inl i : CladogramVert C),
            .inr (S.isCladogramGraph_reprGraph.leafInternalNeighbor hC i)) := by
        rcases hi with rfl | rfl
        · rw [(S.isCladogramGraph_reprGraph.adj_inl_iff hC i b).mp hadj]
        · rw [(S.isCladogramGraph_reprGraph.adj_inl_iff hC i a).mp hadj.symm, Sym2.eq_swap]
      apply e0.2 i
      have h1 : S.reprEdgeEquiv ⟨s(a, b), he_mem⟩ = e0.1 := by
        rw [← hes, S.reprEdgeEquiv.apply_symm_apply]
      rw [← h1, cladogramLeafEdge_def]
      exact congrArg (Cladogram.edgeEquivOfMk S.mk_reprGraph) (Subtype.ext hleaf_eq)

private lemma exists_colEdge_endpoint_ne_zero {n : ℕ} (X' : HalfStepColoredState n)
    (i : X'.activeColors) (er : (X'.coloredTree i).reprGraph.edgeSet) :
    ∃ w : CladogramVert (insert 0 (X'.leafSet i.1)),
      w ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ ∧
      embedColoredVert X'.activeColors X'.three_le_card_activeColors X'.leafSet
        X'.biUnion_leafSet i w ∈ (colEdgeToGraftEdge X' i er).1 := by
  rcases er with ⟨e_val, he_mem⟩
  induction e_val using Sym2.ind with
  | h u v =>
    have hne : u ≠ v := (X'.coloredTree i).reprGraph.ne_of_adj he_mem
    by_cases hu : u = .inl ⟨0, Finset.mem_insert_self 0 _⟩
    · have hv : v ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ := fun h ↦ hne (hu.trans h.symm)
      refine ⟨v, hv, ?_⟩
      change embedColoredVert _ _ _ _ i v ∈
        s(graftColoredVert _ _ _ _ _ i u, graftColoredVert _ _ _ _ _ i v)
      simp [graftColoredVert, hv]
    · refine ⟨u, hu, ?_⟩
      change embedColoredVert _ _ _ _ i u ∈
        s(graftColoredVert _ _ _ _ _ i u, graftColoredVert _ _ _ _ _ i v)
      simp [graftColoredVert, hu]

private lemma edgeToGraftEdge_injective {n : ℕ} (X' : HalfStepColoredState n) :
    Function.Injective (edgeToGraftEdge X') := by
  have hskel_inl : ∀ (e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors)
      (v : GraftVert X'.activeColors X'.leafSet),
      v ∈ (skelEdgeToGraftEdge X' (X'.skeleton.reprEdgeEquiv.symm e0.1)).1 →
      ∃ k : Fin (#X'.activeColors - 2), v = .inl k := by
    intro e0 v hv
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hv
    obtain ⟨k, rfl⟩ := internalSkeletonEdge_endpoints_inr X'.skeleton
      X'.three_le_card_activeColors e0 hw
    exact ⟨k, rfl⟩
  rintro (⟨i₁, ei₁⟩ | e0₁) (⟨i₂, ei₂⟩ | e0₂) h
  · let er₁ := (X'.coloredTree i₁).reprEdgeEquiv.symm ei₁
    let er₂ := (X'.coloredTree i₂).reprEdgeEquiv.symm ei₂
    obtain ⟨w₁, hw₁, hmem₁⟩ := exists_colEdge_endpoint_ne_zero X' i₁ er₁
    have hmem₂ : embedColoredVert X'.activeColors X'.three_le_card_activeColors X'.leafSet
        X'.biUnion_leafSet i₁ w₁ ∈ (colEdgeToGraftEdge X' i₂ er₂).1 := by
      have hval := congrArg Subtype.val h
      dsimp only [edgeToGraftEdge] at hval
      rwa [← hval]
    obtain ⟨w₂, _, hw₂_eq⟩ := Sym2.mem_map.mp hmem₂
    have hw₂ : w₂ ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ := by
      intro h0
      obtain ⟨z, hz⟩ := embedColoredVert_ne_inl X'.activeColors X'.three_le_card_activeColors
        X'.leafSet X'.biUnion_leafSet i₁ hw₁
      rw [h0, graftColoredVert_inl_zero, hz] at hw₂_eq
      cases hw₂_eq
    rw [graftColoredVert_of_ne_zero _ _ _ _ _ _ hw₂] at hw₂_eq
    obtain rfl : i₁ = i₂ := eq_color_of_embedColoredVert_eq X'.activeColors
      X'.three_le_card_activeColors X'.leafSet X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet
      hw₁ hw₂ hw₂_eq.symm
    have her : er₁ = er₂ := Subtype.ext <|
      (Sym2.map.injective (graftColoredVert_injective X'.activeColors
        X'.three_le_card_activeColors X'.leafSet X'.biUnion_leafSet X'.skeleton i₁))
      (congrArg Subtype.val h)
    exact congrArg (fun x ↦ (Sum.inl ⟨i₁, x⟩ : X'.Edge))
      ((X'.coloredTree i₁).reprEdgeEquiv.symm.injective her)
  · exfalso
    obtain ⟨w₁, hw₁, hmem₁⟩ := exists_colEdge_endpoint_ne_zero X' i₁
      ((X'.coloredTree i₁).reprEdgeEquiv.symm ei₁)
    have hval := congrArg Subtype.val h
    dsimp only [edgeToGraftEdge] at hval; rw [hval] at hmem₁
    obtain ⟨k, hk⟩ := hskel_inl e0₂ _ hmem₁
    obtain ⟨z, hz⟩ := embedColoredVert_ne_inl X'.activeColors X'.three_le_card_activeColors
      X'.leafSet X'.biUnion_leafSet i₁ hw₁
    rw [hz] at hk; cases hk
  · exfalso
    obtain ⟨w₂, hw₂, hmem₂⟩ := exists_colEdge_endpoint_ne_zero X' i₂
      ((X'.coloredTree i₂).reprEdgeEquiv.symm ei₂)
    have hval := congrArg Subtype.val h
    dsimp only [edgeToGraftEdge] at hval; rw [← hval] at hmem₂
    obtain ⟨k, hk⟩ := hskel_inl e0₁ _ hmem₂
    obtain ⟨z, hz⟩ := embedColoredVert_ne_inl X'.activeColors X'.three_le_card_activeColors
      X'.leafSet X'.biUnion_leafSet i₂ hw₂
    rw [hz] at hk; cases hk
  · have hes : X'.skeleton.reprEdgeEquiv.symm e0₁.1 = X'.skeleton.reprEdgeEquiv.symm e0₂.1 :=
      Subtype.ext <| (Sym2.map.injective (graftSkeletonVert_injective X'.activeColors
        X'.three_le_card_activeColors X'.leafSet X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet
        X'.coloredTree)) (congrArg Subtype.val h)
    exact congrArg Sum.inr (Subtype.ext (X'.skeleton.reprEdgeEquiv.symm.injective hes))

/-- Canonical bijection between the $(2n - 5)$ edges of $X'$ (partitioned into colored component
edges and internal uncolored skeleton edges) and the $(2n - 5)$ edges of
`X'.forgetColors`. -/
noncomputable def edgeEquiv {n : ℕ} (X' : HalfStepColoredState n) :
    X'.Edge ≃ X'.forgetColors.Edge := by
  let fn : X'.Edge → X'.forgetColors.Edge :=
    fun e ↦ graftEdgeToForgetEdge X' (edgeToGraftEdge X' e)
  have hinj : Function.Injective fn := by
    let eqv := graftVertEquiv (by simp) X'.activeColors X'.three_le_card_activeColors X'.leafSet
      X'.leafSet_nonempty X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet
    exact (Cladogram.edgeEquivOfMk (X := X'.forgetColors) rfl).injective.comp
      (((Iso.map eqv (halfGraftGraph X')).mapEdgeSet).injective.comp
        (edgeToGraftEdge_injective X'))
  have hcard : Fintype.card X'.Edge = Fintype.card X'.forgetColors.Edge := by
    have _ := X'.four_le_of_nonempty
    rw [X'.card_edge, Cladogram.card_edge, Finset.card_erase_of_mem X'.removedLeaf.2,
      Nat.card_Icc]
    omega
  exact Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, hcard⟩)

/-- Pointwise evaluation of `HalfStepColoredState.edgeEquiv`. -/
theorem edgeEquiv_apply {n : ℕ} (X' : HalfStepColoredState n) (e : X'.Edge) :
    X'.edgeEquiv e = graftEdgeToForgetEdge X' (edgeToGraftEdge X' e) := by rfl

/-! ### 3. Graph-Isomorphism Reinsertion Criterion and Singleton Skeleton Insertion -/

/-- Cardinality equality between `GraftVert` of a half-step state augmented with `Bool` and
`GraftVert` of a full colored cladogram. -/
theorem card_halfGraftVert_sum_bool {n : ℕ} (X' : HalfStepColoredState n)
    (Y : ColoredCladogram n) :
    Fintype.card (GraftVert (L := (Finset.Icc 1 n).erase X'.removedLeaf.1)
      X'.activeColors X'.leafSet ⊕ Bool) =
      Fintype.card (GraftVert (L := Finset.Icc 1 n) Y.activeColors Y.leafSet) := by
  have h4 := X'.four_le_of_nonempty
  have hcard1 := card_graftVert (by simp) X'.activeColors X'.three_le_card_activeColors X'.leafSet
    X'.leafSet_nonempty X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet
  have hcard2 := card_graftVert (by simp) Y.activeColors Y.three_le_card_activeColors Y.leafSet
    Y.leafSet_nonempty Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
  rw [Fintype.card_sum, Fintype.card_bool, hcard1, hcard2,
    card_cladogramVert (by rw [Finset.card_erase_of_mem X'.removedLeaf.2, Nat.card_Icc]; omega),
    card_cladogramVert (by rw [Nat.card_Icc]; omega),
    Finset.card_erase_of_mem X'.removedLeaf.2, Nat.card_Icc]
  omega

/-- If `insertLeafAux (halfGraftGraph X') eH` is isomorphic to the grafted graph of `Y` while
fixing old leaves and mapping `.inr true` to `X'.removedLeaf`, then `Y.forgetColors` equals
`Cladogram.reinsertLeaf X'.removedLeaf.2 X'.forgetColors (graftEdgeToForgetEdge X' eH)`. -/
theorem forgetColors_eq_reinsertLeaf_of_iso {n : ℕ} (X' : HalfStepColoredState n)
    (Y : ColoredCladogram n) (eH : (halfGraftGraph X').edgeSet)
    (ψ : insertLeafAux (halfGraftGraph X') eH ≃g
      graftSimpleGraph Y.activeColors Y.three_le_card_activeColors Y.leafSet Y.biUnion_leafSet
        Y.coloredTree Y.skeleton)
    (hψ_new : ψ (.inr true) = .inr (.inr X'.removedLeaf))
    (hψ_old : ∀ a : {x : ℕ // x ∈ (Finset.Icc 1 n).erase X'.removedLeaf.1},
      ψ (.inl (.inr (.inr a))) = .inr (.inr ⟨a.1, Finset.mem_of_mem_erase a.2⟩)) :
    Y.forgetColors = Cladogram.reinsertLeaf X'.removedLeaf.2 X'.forgetColors
      (graftEdgeToForgetEdge X' eH) := by
  let ℓ := X'.removedLeaf
  let L' := (Finset.Icc 1 n).erase ℓ.1
  let hℓ : ℓ.1 ∉ L' := Finset.notMem_erase ℓ.1 _
  let hins : insert ℓ.1 L' = Finset.Icc 1 n := Finset.insert_erase ℓ.2
  let eqvY := graftVertEquiv (by simp) Y.activeColors Y.three_le_card_activeColors Y.leafSet
    Y.leafSet_nonempty Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
  let eqv' := graftVertEquiv (by simp) X'.activeColors X'.three_le_card_activeColors X'.leafSet
    X'.leafSet_nonempty X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet
  let G' := (halfGraftGraph X').map eqv'.toEmbedding
  have hG' : IsCladogramGraph L' G' := isCladogramGraph_graftSimpleGraph (by simp)
    X'.activeColors X'.three_le_card_activeColors X'.leafSet X'.leafSet_nonempty
    X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet X'.coloredTree X'.skeleton
  let e_map : G'.edgeSet := (Iso.map eqv' (halfGraftGraph X')).mapEdgeSet eH
  let hL' := two_le_card_of_mem_edgeSet e_map
  let isoAux := insertLeafAuxMapIso (Iso.map eqv' (halfGraftGraph X')) eH
  let isoIns : insertLeafAux G' e_map ≃g insertLeafGraph G' hℓ e_map :=
    (Iso.comap (insertLeafVertEquiv hL' hℓ).symm _).symm
  let isoCast := Iso.map (cladogramVertCast hins) (insertLeafGraph G' hℓ e_map)
  let HY := graftSimpleGraph Y.activeColors Y.three_le_card_activeColors Y.leafSet
    Y.biUnion_leafSet Y.coloredTree Y.skeleton
  have hmk : Cladogram.mk G' hG' = X'.forgetColors := rfl
  have hins_eq : X'.forgetColors.insertLeaf hℓ (graftEdgeToForgetEdge X' eH) =
      Cladogram.mk (insertLeafGraph G' hℓ e_map)
        (isCladogramGraph_insertLeafGraph hG' hℓ e_map) := by
    rw [graftEdgeToForgetEdge_eq]
    exact Cladogram.insertLeaf_edgeEquivOfMk hmk hℓ e_map
  rw [Cladogram.reinsertLeaf_def, hins_eq, Cladogram.cast_mk, ColoredCladogram.forgetColors_def,
    graftCladogram_def, Cladogram.mk_eq_mk_iff]
  refine ⟨⟨((Iso.map eqvY HY).symm.trans ψ.symm).trans
    ((isoAux.trans isoIns).trans isoCast), fun x ↦ ?_⟩⟩
  have h1 : (Iso.map eqvY HY).symm (.inl x) = .inr (.inr x) :=
    eqvY.injective ((eqvY.apply_symm_apply _).trans
      (graftVertEquiv_apply_inr_inr _ _ _ _ _ _ _ x).symm)
  change isoCast (isoIns (isoAux (ψ.symm ((Iso.map eqvY HY).symm (.inl x))))) = .inl x
  rw [h1]
  by_cases hxℓ : x.1 = ℓ.1
  · obtain rfl : x = ℓ := Subtype.ext hxℓ
    rw [← hψ_new, ψ.symm_apply_apply]
    change cladogramVertCast hins (insertLeafVertEquiv hL' hℓ (.inr true)) = .inl ℓ
    rw [insertLeafVertEquiv_inr_true]
    exact congrArg Sum.inl (Subtype.ext rfl)
  · let a : {y : ℕ // y ∈ L'} := ⟨x.1, Finset.mem_erase.mpr ⟨hxℓ, x.2⟩⟩
    have hx_eq : x = ⟨a.1, Finset.mem_of_mem_erase a.2⟩ := rfl
    rw [hx_eq, ← hψ_old a, ψ.symm_apply_apply]
    change cladogramVertCast hins (insertLeafVertEquiv hL' hℓ (.inl (eqv' (.inr (.inr a))))) =
      .inl x
    rw [graftVertEquiv_apply_inr_inr, insertLeafVertEquiv_inl, insertLeafOldVert_inl,
      cladogramVertCast_inl]

/-- Commutation of `forgetColors` when inserting a singleton color `c_sing` onto an arbitrary edge
`e_s : X'.skeleton.Edge` of `X'.skeleton`. -/
theorem forgetColors_of_insertSingletonOnSkeleton {n : ℕ} (X' : HalfStepColoredState n)
    (Y : ColoredCladogram n) {c_sing : ℕ} (hc_not : c_sing ∉ X'.activeColors)
    (e_s : X'.skeleton.Edge)
    (hC : insert c_sing X'.activeColors = Y.activeColors)
    (hL_sing : Y.leafSet c_sing = {X'.removedLeaf.1})
    (hL_old : ∀ j ∈ X'.activeColors, Y.leafSet j = X'.leafSet j)
    (hT_old : ∀ j : X'.activeColors,
      HEq (Y.coloredTree ⟨j.1, hC ▸ Finset.mem_insert_of_mem j.2⟩) (X'.coloredTree j))
    (hS : Y.skeleton = (X'.skeleton.insertLeaf hc_not e_s).cast hC) :
    Y.forgetColors = Cladogram.reinsertLeaf X'.removedLeaf.2 X'.forgetColors
      (graftEdgeToForgetEdge X'
        (skelEdgeToGraftEdge X' (X'.skeleton.reprEdgeEquiv.symm e_s))) := by
  let ℓ := X'.removedLeaf
  let es := X'.skeleton.reprEdgeEquiv.symm e_s
  let eH := skelEdgeToGraftEdge X' es
  let packS := reprIsoInsertLeafAux hc_not hC hS
  let αS := packS.1
  let cY : Y.activeColors := ⟨c_sing, hC ▸ Finset.mem_insert_self _ _⟩
  let jY : X'.activeColors → Y.activeColors := fun j ↦ ⟨j.1, hC ▸ Finset.mem_insert_of_mem j.2⟩
  have hT_eq : ∀ j : X'.activeColors, Y.coloredTree (jY j) =
      (X'.coloredTree j).cast (by rw [hL_old j.1 j.2]) :=
    fun j ↦ eq_cast_of_heq (by rw [hL_old j.1 j.2]) (hT_old j)
  let packT := fun j : X'.activeColors ↦ reprIsoCast (by rw [hL_old j.1 j.2]) (hT_eq j)
  let αT := fun j : X'.activeColors ↦ (packT j).1
  have hk_old_ex : ∀ k : Fin (#X'.activeColors - 2),
      ∃ kY : Fin (#Y.activeColors - 2), αS.symm (.inl (.inr k)) = .inr kY :=
    fun k ↦ exists_inr_of_reprIsoInsertLeafAux hc_not hC hS _ (Or.inr ⟨k, rfl⟩)
  have hk_new_ex : ∃ kY : Fin (#Y.activeColors - 2), αS.symm (.inr false) = .inr kY :=
    exists_inr_of_reprIsoInsertLeafAux hc_not hC hS _ (Or.inl rfl)
  have hm_old_ex : ∀ (j : X'.activeColors) (m : Fin (#(insert 0 (X'.leafSet j.1)) - 2)),
      ∃ mY : Fin (#(insert 0 (Y.leafSet (jY j).1)) - 2), (αT j).symm (.inr m) = .inr mY :=
    fun j m ↦ exists_inr_of_reprIsoCast (by rw [hL_old j.1 j.2]) (hT_eq j) m
  let kS_old : Fin (#X'.activeColors - 2) → Fin (#Y.activeColors - 2) :=
    fun k ↦ (hk_old_ex k).choose
  let kS_new : Fin (#Y.activeColors - 2) := hk_new_ex.choose
  let mT_old : ∀ j : X'.activeColors, Fin (#(insert 0 (X'.leafSet j.1)) - 2) →
      Fin (#(insert 0 (Y.leafSet (jY j).1)) - 2) := fun j m ↦ (hm_old_ex j m).choose
  have hkS_old_spec : ∀ k, αS (.inr (kS_old k)) = .inl (.inr k) :=
    fun k ↦ αS.eq_symm_apply.mp (hk_old_ex k).choose_spec.symm
  have hkS_new_spec : αS (.inr kS_new) = .inr false :=
    αS.eq_symm_apply.mp hk_new_ex.choose_spec.symm
  have hmT_old_spec : ∀ j m, αT j (.inr (mT_old j m)) = .inr m :=
    fun j m ↦ (αT j).eq_symm_apply.mp (hm_old_ex j m).choose_spec.symm
  let HY := graftSimpleGraph Y.activeColors Y.three_le_card_activeColors Y.leafSet
    Y.biUnion_leafSet Y.coloredTree Y.skeleton
  let HX' := halfGraftGraph X'
  let S' := X'.skeleton
  let SY := Y.skeleton
  let hS'_card := X'.three_le_card_activeColors
  let hSY_card := Y.three_le_card_activeColors
  have hαS_inj : Function.Injective kS_old := fun k₁ k₂ hk ↦ by
    have h1 := hkS_old_spec k₁
    rw [hk, hkS_old_spec k₂] at h1
    exact Sum.inr.inj (Sum.inl.inj h1.symm)
  have hαS_ne : ∀ k, kS_old k ≠ kS_new := fun k hk ↦ by
    have h1 := hkS_old_spec k
    rw [hk, hkS_new_spec] at h1
    cases h1
  have hmT_inj : ∀ j, Function.Injective (mT_old j) := fun j m₁ m₂ hm ↦ by
    have h1 := hmT_old_spec j m₁
    rw [hm, hmT_old_spec j m₂] at h1
    exact Sum.inr.inj h1.symm
  let hGT_Y : ∀ j : Y.activeColors,
      IsCladogramGraph (insert 0 (Y.leafSet j.1)) (Y.coloredTree j).reprGraph :=
    fun j ↦ (Y.coloredTree j).isCladogramGraph_reprGraph
  let z0Y : ∀ j : Y.activeColors, {a : ℕ // a ∈ insert 0 (Y.leafSet j.1)} :=
    fun _ ↦ ⟨0, Finset.mem_insert_self 0 _⟩
  let rY : ∀ j : Y.activeColors, CladogramVert (insert 0 (Y.leafSet j.1)) :=
    fun j ↦ ((hGT_Y j).existsUnique_adj_inl (z0Y j)).choose
  have hcard_cY : #(insert 0 (Y.leafSet cY.1)) = 2 := by
    have h0 : (0 : ℕ) ∉ ({ℓ.1} : Finset ℕ) := by
      have hm := ℓ.2; simp only [Finset.mem_Icc, Finset.mem_singleton] at hm ⊢; omega
    have hLY : Y.leafSet cY.1 = {ℓ.1} := hL_sing
    rw [hLY, Finset.card_insert_of_notMem h0, Finset.card_singleton]
  have hrY_cY : rY cY = .inl ⟨ℓ.1,
      Finset.mem_insert_of_mem (by rw [show Y.leafSet cY.1 = {ℓ.1} from hL_sing]; simp)⟩ := by
    have hadj := ((hGT_Y cY).existsUnique_adj_inl (z0Y cY)).choose_spec.1
    change (Y.coloredTree cY).reprGraph.Adj (.inl (z0Y cY)) (rY cY) at hadj
    rcases hr : rY cY with ⟨a, ha⟩ | m
    · have ha0 : a ≠ 0 := fun h0 ↦ (Y.coloredTree cY).reprGraph.loopless.irrefl _
        (by
          have hsub : (⟨a, ha⟩ : {x // x ∈ insert 0 (Y.leafSet cY.1)}) = z0Y cY := Subtype.ext h0
          rwa [hr, hsub] at hadj)
      have haL : a = ℓ.1 := by
        have hm := (Finset.mem_insert.mp ha).resolve_left ha0
        rw [show Y.leafSet cY.1 = {ℓ.1} from hL_sing] at hm
        exact Finset.mem_singleton.mp hm
      exact congrArg Sum.inl (Subtype.ext haL)
    · exfalso
      have hlt : (m : ℕ) < 2 - 2 := by
        calc (m : ℕ) < #(insert 0 (Y.leafSet cY.1)) - 2 := m.2
          _ = 2 - 2 := by rw [hcard_cY]
      omega
  have hemb_cY_rY :
      embedColoredVert Y.activeColors hSY_card Y.leafSet Y.biUnion_leafSet cY (rY cY) =
        .inr (.inr ℓ) := by
    rw [hrY_cY]
    have hℓ0 : ℓ.1 ≠ 0 := by have := Finset.mem_Icc.mp ℓ.2; omega
    rw [embedColoredVert_inl_ne_zero Y.activeColors hSY_card Y.leafSet Y.biUnion_leafSet cY _ hℓ0]
  let embX' := embedColoredVert X'.activeColors hS'_card X'.leafSet X'.biUnion_leafSet
  let embY := embedColoredVert Y.activeColors hSY_card Y.leafSet Y.biUnion_leafSet
  have hcol_leaf : ∀ (j : X'.activeColors) {a : ℕ} (ha : a ∈ Y.leafSet (jY j).1),
      αT j (.inl ⟨a, Finset.mem_insert_of_mem ha⟩) =
        .inl ⟨a, Finset.mem_insert_of_mem ((hL_old j.1 j.2).symm ▸ ha)⟩ := fun j {a} ha ↦
    (packT j).2 ⟨a, Finset.mem_insert_of_mem ((hL_old j.1 j.2).symm ▸ ha)⟩
  have hcol_rY : ∀ j : X'.activeColors,
      αT j (rY (jY j)) =
        (((X'.coloredTree j).isCladogramGraph_reprGraph).existsUnique_adj_inl
          ⟨0, Finset.mem_insert_self 0 _⟩).choose := by
    intro j
    have hadj_Y : (Y.coloredTree (jY j)).reprGraph.Adj (.inl (z0Y (jY j))) (rY (jY j)) :=
      ((hGT_Y (jY j)).existsUnique_adj_inl (z0Y (jY j))).choose_spec.1
    have hadj_map := (αT j).map_adj_iff.mpr hadj_Y
    have hz_eq : αT j (.inl (z0Y (jY j))) = .inl ⟨0, Finset.mem_insert_self 0 _⟩ :=
      (packT j).2 ⟨0, Finset.mem_insert_self 0 _⟩
    rw [hz_eq] at hadj_map
    exact ((X'.coloredTree j).isCladogramGraph_reprGraph.existsUnique_adj_inl
      ⟨0, Finset.mem_insert_self 0 _⟩).choose_spec.2 _ hadj_map
  have hskel_cY : αS (.inl cY) = .inr true := packS.2.1
  have hskel_jY : ∀ j : X'.activeColors, αS (.inl (jY j)) = .inl (.inl j) := fun j ↦
    packS.2.2 j
  have hadj_S : ∀ u v : CladogramVert X'.activeColors ⊕ Bool,
      SY.reprGraph.Adj (αS.symm u) (αS.symm v) ↔ (insertLeafAux S'.reprGraph es).Adj u v :=
    fun u v ↦ by
      calc SY.reprGraph.Adj (αS.symm u) (αS.symm v)
          ↔ (insertLeafAux S'.reprGraph es).Adj (αS (αS.symm u)) (αS (αS.symm v)) :=
            (αS.map_adj_iff).symm
        _ ↔ (insertLeafAux S'.reprGraph es).Adj u v := by
            rw [αS.apply_symm_apply, αS.apply_symm_apply]
  have hadj_T : ∀ (j : X'.activeColors) (u v : CladogramVert (insert 0 (X'.leafSet j.1))),
      (Y.coloredTree (jY j)).reprGraph.Adj ((αT j).symm u) ((αT j).symm v) ↔
        (X'.coloredTree j).reprGraph.Adj u v := fun j u v ↦ by
    calc (Y.coloredTree (jY j)).reprGraph.Adj ((αT j).symm u) ((αT j).symm v)
        ↔ (X'.coloredTree j).reprGraph.Adj ((αT j) ((αT j).symm u))
            ((αT j) ((αT j).symm v)) := ((αT j).map_adj_iff).symm
      _ ↔ (X'.coloredTree j).reprGraph.Adj u v := by
          rw [(αT j).apply_symm_apply, (αT j).apply_symm_apply]
  let fn : GraftVert (L := (Finset.Icc 1 n).erase ℓ.1) X'.activeColors X'.leafSet ⊕ Bool →
      GraftVert (L := Finset.Icc 1 n) Y.activeColors Y.leafSet
    | .inl (.inl k) => .inl (kS_old k)
    | .inl (.inr (.inl ⟨j, m⟩)) => .inr (.inl ⟨jY j, mT_old j m⟩)
    | .inl (.inr (.inr a)) => .inr (.inr ⟨a.1, Finset.mem_of_mem_erase a.2⟩)
    | .inr false => .inl kS_new
    | .inr true => .inr (.inr ℓ)
  have hfn_inj : Function.Injective fn := by
    rintro (⟨k₁ | (⟨j₁, m₁⟩ | a₁)⟩ | b₁) (⟨k₂ | (⟨j₂, m₂⟩ | a₂)⟩ | b₂) h <;>
      dsimp only [fn] at h
    · exact congrArg (fun z ↦ Sum.inl (Sum.inl z)) (hαS_inj (Sum.inl.inj h))
    · cases h
    · cases h
    · cases b₂
      · exact absurd (Sum.inl.inj h) (hαS_ne k₁)
      · cases h
    · cases h
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h
      obtain rfl : j₁ = j₂ := Subtype.ext (congrArg (Subtype.val : Y.activeColors → ℕ) h.1)
      have hm := eq_of_heq h.2
      simp [hmT_inj j₁ hm]
    · cases h
    · cases b₂ <;> cases h
    · cases h
    · cases h
    · exact congrArg (fun z ↦ Sum.inl (Sum.inr (Sum.inr z)))
        (Subtype.ext (congrArg (Subtype.val : {x // x ∈ Finset.Icc 1 n} → ℕ)
          (Sum.inr.inj (Sum.inr.inj h))))
    · cases b₂
      · cases h
      · have ha : a₁.1 = ℓ.1 := congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h))
        exact absurd ha (Finset.mem_erase.mp a₁.2).1
    · cases b₁
      · exact absurd (Sum.inl.inj h).symm (hαS_ne k₂)
      · cases h
    · cases b₁ <;> cases h
    · cases b₁
      · cases h
      · have ha : a₂.1 = ℓ.1 := (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h))).symm
        exact absurd ha (Finset.mem_erase.mp a₂.2).1
    · rcases b₁ with _ | _ <;> rcases b₂ with _ | _
      · rfl
      · cases h
      · cases h
      · rfl
  let ψEquiv := Equiv.ofBijective fn
    ((Fintype.bijective_iff_injective_and_card fn).mpr
      ⟨hfn_inj, card_halfGraftVert_sum_bool X' Y⟩)
  have hsymm_kold : ∀ k, αS.symm (.inl (.inr k)) = .inr (kS_old k) :=
    fun k ↦ αS.symm_apply_eq.mpr (hkS_old_spec k).symm
  have hsymm_knew : αS.symm (.inr false) = .inr kS_new :=
    αS.symm_apply_eq.mpr hkS_new_spec.symm
  have hsymm_jY : ∀ j : X'.activeColors, αS.symm (.inl (.inl j)) = .inl (jY j) :=
    fun j ↦ αS.symm_apply_eq.mpr (hskel_jY j).symm
  have hsymm_mT : ∀ (j : X'.activeColors) (m : Fin (#(insert 0 (X'.leafSet j.1)) - 2)),
      (αT j).symm (.inr m) = .inr (mT_old j m) :=
    fun j m ↦ (αT j).symm_apply_eq.mpr (hmT_old_spec j m).symm
  have hsymm_leafT : ∀ (j : X'.activeColors) {a : ℕ} (ha : a ∈ X'.leafSet j.1),
      (αT j).symm (.inl ⟨a, Finset.mem_insert_of_mem ha⟩) =
        .inl ⟨a, Finset.mem_insert_of_mem (hL_old j.1 j.2 ▸ ha)⟩ := fun j {a} ha ↦
    (αT j).symm_apply_eq.mpr (hcol_leaf j (hL_old j.1 j.2 ▸ ha)).symm
  let rX : ∀ j : X'.activeColors, CladogramVert (insert 0 (X'.leafSet j.1)) := fun j ↦
    ((X'.coloredTree j).isCladogramGraph_reprGraph.existsUnique_adj_inl
      ⟨0, Finset.mem_insert_self 0 _⟩).choose
  have hrY_jY_eq : ∀ j : X'.activeColors, rY (jY j) = (αT j).symm (rX j) := fun j ↦ by
    have h1 := hcol_rY j
    change αT j (rY (jY j)) = rX j at h1
    rw [← h1, (αT j).symm_apply_apply]
  have hemb_fn_rX : ∀ j : X'.activeColors,
      embY (jY j) (rY (jY j)) = fn (.inl (embX' j (rX j))) := fun j ↦ by
    have hGTX := (X'.coloredTree j).isCladogramGraph_reprGraph
    let z0X : {a : ℕ // a ∈ insert 0 (X'.leafSet j.1)} := ⟨0, Finset.mem_insert_self 0 _⟩
    have hrX_adj : (X'.coloredTree j).reprGraph.Adj (.inl z0X) (rX j) :=
      (hGTX.existsUnique_adj_inl z0X).choose_spec.1
    have hrX_ne : rX j ≠ .inl z0X := fun h ↦
      (X'.coloredTree j).reprGraph.loopless.irrefl _ (h ▸ hrX_adj)
    rw [hrY_jY_eq j]
    rcases hr : rX j with ⟨a, ha⟩ | m
    · have ha0 : a ≠ 0 := fun h0 ↦ hrX_ne (hr.trans (congrArg Sum.inl (Subtype.ext h0)))
      dsimp only [embY, embX', fn]
      rw [hsymm_leafT j ((Finset.mem_insert.mp ha).resolve_left ha0),
        embedColoredVert_inl_ne_zero _ _ _ _ (jY j) _ ha0,
        embedColoredVert_inl_ne_zero _ _ _ _ j _ ha0]
    · dsimp only [embY, embX', fn]
      rw [hsymm_mT j m, embedColoredVert_inr, embedColoredVert_inr]
  let uS' := fun j : X'.activeColors ↦
    S'.isCladogramGraph_reprGraph.leafInternalNeighbor hS'_card j
  let uSY := fun jY_0 : Y.activeColors ↦
    SY.isCladogramGraph_reprGraph.leafInternalNeighbor hSY_card jY_0
  have huSY_jY_mem : ∀ j : X'.activeColors,
      (.inl j : CladogramVert X'.activeColors) ∈ es.1 → uSY (jY j) = kS_new := fun j hj_mem ↦ by
    have hadj : (insertLeafAux S'.reprGraph es).Adj (.inl (.inl j)) (.inr false) := ⟨rfl, hj_mem⟩
    rw [← hadj_S, hsymm_jY j, hsymm_knew] at hadj
    exact (SY.isCladogramGraph_reprGraph.eq_leafInternalNeighbor_of_adj hSY_card hadj).symm
  have huSY_jY_notMem : ∀ j : X'.activeColors,
      (.inl j : CladogramVert X'.activeColors) ∉ es.1 → uSY (jY j) = kS_old (uS' j) :=
    fun j hj_not ↦ by
      have hadjS : S'.reprGraph.Adj (.inl j) (.inr (uS' j)) :=
        S'.isCladogramGraph_reprGraph.adj_leafInternalNeighbor hS'_card j
      have hne : s((.inl j : CladogramVert X'.activeColors), .inr (uS' j)) ≠ es.1 := fun heq ↦
        hj_not (heq ▸ Sym2.mem_mk_left _ _)
      have hadj : (insertLeafAux S'.reprGraph es).Adj (.inl (.inl j)) (.inl (.inr (uS' j))) :=
        ⟨hadjS, hne⟩
      rw [← hadj_S, hsymm_jY j, hsymm_kold (uS' j)] at hadj
      exact (SY.isCladogramGraph_reprGraph.eq_leafInternalNeighbor_of_adj hSY_card hadj).symm
  have huSY_cY : uSY cY = kS_new := by
    have hadj1 := SY.isCladogramGraph_reprGraph.adj_leafInternalNeighbor hSY_card cY
    have hadj2 := (αS.map_adj_iff).mpr hadj1
    rw [hskel_cY] at hadj2
    rcases hα : αS (.inr (uSY cY)) with w | b
    · rw [hα] at hadj2
      exact absurd hadj2.1 (by decide)
    · cases b
      · exact Sum.inr.inj (αS.injective (hα.trans hkS_new_spec.symm))
      · rw [hα] at hadj2
        exact absurd rfl hadj2
  have hmem_eH_inl : ∀ k : Fin (#X'.activeColors - 2),
      ((.inl k : GraftVert X'.activeColors X'.leafSet) ∈ eH.1) ↔
        ((.inr k : CladogramVert X'.activeColors) ∈ es.1) := fun k ↦ by
    change (.inl k : GraftVert X'.activeColors X'.leafSet) ∈
      Sym2.map (graftSkeletonVert X'.activeColors hS'_card X'.leafSet
        X'.biUnion_leafSet X'.coloredTree) es.1 ↔ _
    rw [Sym2.mem_map]
    refine ⟨?_, fun hk ↦ ⟨.inr k, hk, rfl⟩⟩
    rintro ⟨w, hw, hwk⟩
    rcases w with i | k₀
    · exfalso
      have hadj : (X'.coloredTree i).reprGraph.Adj
          (.inl ⟨0, Finset.mem_insert_self 0 _⟩) (rX i) :=
        ((X'.coloredTree i).isCladogramGraph_reprGraph.existsUnique_adj_inl _).choose_spec.1
      have hri_ne : rX i ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ := fun h0 ↦ by
        rw [h0] at hadj
        exact (X'.coloredTree i).reprGraph.loopless.irrefl _ hadj
      obtain ⟨z, hz⟩ := embedColoredVert_ne_inl _ _ _ _ i hri_ne
      dsimp only [graftSkeletonVert] at hwk
      rw [hz] at hwk
      cases hwk
    · exact (Sum.inl.inj hwk) ▸ hw
  have hmem_eH_inr : ∀ z, ((.inr z : GraftVert X'.activeColors X'.leafSet) ∈ eH.1) ↔
      ∃ j : X'.activeColors, (.inl j : CladogramVert X'.activeColors) ∈ es.1 ∧
        embX' j (rX j) = .inr z := fun z ↦ by
    change (.inr z : GraftVert X'.activeColors X'.leafSet) ∈
      Sym2.map (graftSkeletonVert X'.activeColors hS'_card X'.leafSet
        X'.biUnion_leafSet X'.coloredTree) es.1 ↔ _
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨w, hw, hwk⟩
      rcases w with j | k₀
      · exact ⟨j, hw, hwk⟩
      · cases hwk
    · rintro ⟨j, hj, hje⟩
      exact ⟨.inl j, hj, hje⟩
  have hbij_Y : ∀ iY : Y.activeColors, iY = cY ∨ ∃ j : X'.activeColors, iY = jY j := by
    intro iY
    have hm : iY.1 ∈ insert c_sing X'.activeColors := hC.symm ▸ iY.2
    rcases Finset.mem_insert.mp hm with hc | hj
    · exact Or.inl (Subtype.ext hc)
    · exact Or.inr ⟨⟨iY.1, hj⟩, Subtype.ext rfl⟩
  have hfn_inl_inr : ∀ z, ∃ w, fn (.inl (.inr z)) = .inr w := fun z ↦ by
    rcases z with ⟨j, m⟩ | a <;> exact ⟨_, rfl⟩
  have hadj_inl_fn_inr : ∀ (k₁ : Fin (#X'.activeColors - 2)) (z),
      HY.Adj (.inl (kS_old k₁)) (fn (.inl (.inr z))) ↔
        HX'.Adj (.inl k₁) (.inr z) ∧
          s((.inl k₁ : GraftVert X'.activeColors X'.leafSet), .inr z) ≠ eH.1 := fun k₁ z ↦ by
    obtain ⟨w, hw⟩ := hfn_inl_inr z
    rw [hw]
    change (∃ iY : Y.activeColors, uSY iY = kS_old k₁ ∧ embY iY (rY iY) = .inr w) ↔
      (∃ j : X'.activeColors, uS' j = k₁ ∧ embX' j (rX j) = .inr z) ∧
        s((.inl k₁ : GraftVert X'.activeColors X'.leafSet), .inr z) ≠ eH.1
    rw [← hw]
    constructor
    · rintro ⟨iY, hkY, hmem⟩
      rcases hbij_Y iY with rfl | ⟨j, rfl⟩
      · rw [huSY_cY] at hkY
        exact absurd hkY.symm (hαS_ne k₁)
      · have hj_not : (.inl j : CladogramVert X'.activeColors) ∉ es.1 := fun hj_mem ↦ by
          rw [huSY_jY_mem j hj_mem] at hkY
          exact absurd hkY.symm (hαS_ne k₁)
        rw [huSY_jY_notMem j hj_not] at hkY
        have hk_eq : uS' j = k₁ := hαS_inj hkY
        have hemb_eq : embX' j (rX j) = .inr z := by
          have h1 := hemb_fn_rX j
          rw [hmem] at h1
          exact Sum.inl.inj (hfn_inj h1.symm)
        refine ⟨⟨j, hk_eq, hemb_eq⟩, fun heq ↦ hj_not ?_⟩
        have hmem_e : (.inr z : GraftVert X'.activeColors X'.leafSet) ∈ eH.1 :=
          heq ▸ Sym2.mem_mk_right _ _
        obtain ⟨j₀, hj₀, hje₀⟩ := (hmem_eH_inr z).mp hmem_e
        have hg_eq : graftSkeletonVert X'.activeColors hS'_card X'.leafSet X'.biUnion_leafSet
            X'.coloredTree (.inl j₀) =
            graftSkeletonVert X'.activeColors hS'_card X'.leafSet X'.biUnion_leafSet
            X'.coloredTree (.inl j) := hje₀.trans hemb_eq.symm
        obtain rfl : j₀ = j := Sum.inl.inj (graftSkeletonVert_injective X'.activeColors hS'_card
          X'.leafSet X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet X'.coloredTree hg_eq)
        exact hj₀
    · rintro ⟨⟨j, hk, hmem⟩, hne⟩
      have hj_not : (.inl j : CladogramVert X'.activeColors) ∉ es.1 := fun hj_mem ↦ by
        have hk' : S'.isCladogramGraph_reprGraph.leafInternalNeighbor hS'_card j = k₁ := hk
        have hes_eq : es.1 = s(.inl j, .inr k₁) := by
          rw [reprGraph_edge_eq_of_mem_inl S' hS'_card es j hj_mem, hk']
        have heH_eq : eH.1 = s(.inl k₁, .inr z) := by
          change Sym2.map (graftSkeletonVert _ _ _ _ _) es.1 = _
          rw [hes_eq]
          change s(embX' j (rX j), .inl k₁) = _
          rw [hmem, Sym2.eq_swap]
        exact hne heH_eq.symm
      refine ⟨jY j, huSY_jY_notMem j hj_not ▸ hk ▸ rfl, ?_⟩
      exact (hemb_fn_rX j).trans (congrArg (fun x ↦ fn (.inl x)) hmem)
  have hadj_knew_fn_inr : ∀ z,
      HY.Adj (.inl kS_new) (fn (.inl (.inr z))) ↔
        (.inr z : GraftVert X'.activeColors X'.leafSet) ∈ eH.1 := fun z ↦ by
    obtain ⟨w, hw⟩ := hfn_inl_inr z
    rw [hw]
    change (∃ iY : Y.activeColors, uSY iY = kS_new ∧ embY iY (rY iY) = .inr w) ↔
      (.inr z : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
    rw [← hw]
    constructor
    · rintro ⟨iY, hkY, hmem⟩
      rcases hbij_Y iY with rfl | ⟨j, rfl⟩
      · have hemb_cY' : embY cY (rY cY) = .inr (.inr ℓ) := hemb_cY_rY
        rw [hemb_cY'] at hmem
        have hfalse : (Sum.inr true : GraftVert X'.activeColors X'.leafSet ⊕ Bool) =
            .inl (.inr z) := hfn_inj hmem
        cases hfalse
      · have hj_mem : (.inl j : CladogramVert X'.activeColors) ∈ es.1 := by
          by_contra hj_not
          rw [huSY_jY_notMem j hj_not] at hkY
          exact hαS_ne _ hkY
        have hemb_eq : embX' j (rX j) = .inr z := by
          have h1 := hemb_fn_rX j
          rw [hmem] at h1
          exact Sum.inl.inj (hfn_inj h1.symm)
        exact (hmem_eH_inr z).mpr ⟨j, hj_mem, hemb_eq⟩
    · intro hmem
      obtain ⟨j, hj_mem, hemb_eq⟩ := (hmem_eH_inr z).mp hmem
      exact ⟨jY j, huSY_jY_mem j hj_mem,
        (hemb_fn_rX j).trans (congrArg (fun x ↦ fn (.inl x)) hemb_eq)⟩
  have hne_inr_inr_eH : ∀ z₁ z₂,
      HX'.Adj (.inr z₁) (.inr z₂) →
        s((.inr z₁ : GraftVert X'.activeColors X'.leafSet), .inr z₂) ≠ eH.1 := by
    intro z₁ z₂ hadj heq
    have hne : z₁ ≠ z₂ := fun h ↦ HX'.loopless.irrefl (.inr z₁) (h ▸ hadj)
    obtain ⟨j₁, hj₁, hje₁⟩ := (hmem_eH_inr z₁).mp (heq ▸ Sym2.mem_mk_left _ _)
    obtain ⟨j₂, hj₂, hje₂⟩ := (hmem_eH_inr z₂).mp (heq ▸ Sym2.mem_mk_right _ _)
    have hj12 : j₁ ≠ j₂ := fun h ↦ hne (Sum.inr.inj (hje₁.symm.trans (h ▸ hje₂)))
    have hes_eq : es.1 = s(.inl j₁, .inl j₂) :=
      sym2_eq_of_two_mem hj₁ hj₂ (fun h ↦ hj12 (Sum.inl.inj h))
    have hadjS : S'.reprGraph.Adj (.inl j₁) (.inl j₂) := by
      change s(.inl j₁, .inl j₂) ∈ S'.reprGraph.edgeSet
      rw [← hes_eq]
      exact es.2
    exact S'.isCladogramGraph_reprGraph.not_adj_inl_inl hS'_card j₁ j₂ hadjS
  have hadj_iff : ∀ u v : GraftVert (L := (Finset.Icc 1 n).erase ℓ.1)
      X'.activeColors X'.leafSet ⊕ Bool,
      HY.Adj (fn u) (fn v) ↔ (insertLeafAux HX' eH).Adj u v := by
    intro u v
    rcases u with (k₁ | z₁) | b₁ <;> rcases v with (k₂ | z₂) | b₂
    · change SY.reprGraph.Adj (.inr (kS_old k₁)) (.inr (kS_old k₂)) ↔
        S'.reprGraph.Adj (.inr k₁) (.inr k₂) ∧ s((.inl k₁ : GraftVert _ _), .inl k₂) ≠ eH.1
      rw [← hsymm_kold k₁, ← hsymm_kold k₂, hadj_S]
      change (S'.reprGraph.Adj (.inr k₁) (.inr k₂) ∧ s(.inr k₁, .inr k₂) ≠ es.1) ↔ _
      refine and_congr_right fun _ ↦ not_congr ?_
      have hinj := Sym2.map.injective (graftSkeletonVert_injective X'.activeColors hS'_card
        X'.leafSet X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet X'.coloredTree)
      change s(.inr k₁, .inr k₂) = es.1 ↔
        Sym2.map (graftSkeletonVert X'.activeColors hS'_card X'.leafSet
            X'.biUnion_leafSet X'.coloredTree) s(.inr k₁, .inr k₂) =
          Sym2.map (graftSkeletonVert X'.activeColors hS'_card X'.leafSet
            X'.biUnion_leafSet X'.coloredTree) es.1
      exact hinj.eq_iff.symm
    · exact hadj_inl_fn_inr k₁ z₂
    · cases b₂
      · dsimp only [fn]
        change SY.reprGraph.Adj (.inr (kS_old k₁)) (.inr kS_new) ↔
          false = false ∧ (.inl k₁ : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
        rw [← hsymm_kold k₁, ← hsymm_knew, hadj_S]
        change (false = false ∧ (.inr k₁ : CladogramVert X'.activeColors) ∈ es.1) ↔ _
        rw [hmem_eH_inl k₁]
      · dsimp only [fn]
        change (∃ iY : Y.activeColors, uSY iY = kS_old k₁ ∧ embY iY (rY iY) = .inr (.inr ℓ)) ↔
          true = false ∧ (.inl k₁ : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
        simp only [Bool.true_eq_false, false_and, iff_false]
        rintro ⟨iY, hkY, hmem⟩
        rcases hbij_Y iY with rfl | ⟨j, rfl⟩
        · rw [huSY_cY] at hkY
          exact hαS_ne k₁ hkY.symm
        · have h1 := hemb_fn_rX j
          rw [hmem] at h1
          have hfalse : (Sum.inr true : GraftVert X'.activeColors X'.leafSet ⊕ Bool) =
              .inl (embX' j (rX j)) := hfn_inj h1
          cases hfalse
    · rw [HY.adj_comm, (insertLeafAux HX' eH).adj_comm]
      exact hadj_inl_fn_inr k₂ z₁
    · change HY.Adj (fn (.inl (.inr z₁))) (fn (.inl (.inr z₂))) ↔
        HX'.Adj (.inr z₁) (.inr z₂) ∧ s((.inr z₁ : GraftVert _ _), .inr z₂) ≠ eH.1
      have hsub : HY.Adj (fn (.inl (.inr z₁))) (fn (.inl (.inr z₂))) ↔
          HX'.Adj (.inr z₁) (.inr z₂) := by
        rcases z₁ with ⟨j₁, m₁⟩ | a₁ <;> rcases z₂ with ⟨j₂, m₂⟩ | a₂
        · change (∃ h : jY j₁ = jY j₂,
              (Y.coloredTree (jY j₁)).reprGraph.Adj (.inr (mT_old j₁ m₁))
                (.inr (h ▸ mT_old j₂ m₂))) ↔
            ∃ h : j₁ = j₂, (X'.coloredTree j₁).reprGraph.Adj (.inr m₁) (.inr (h ▸ m₂))
          constructor
          · rintro ⟨h, hadj⟩
            obtain rfl : j₁ = j₂ :=
              Subtype.ext (congrArg (Subtype.val : Y.activeColors → ℕ) h)
            change (Y.coloredTree (jY j₁)).reprGraph.Adj (.inr (mT_old j₁ m₁))
              (.inr (mT_old j₁ m₂)) at hadj
            rw [← hsymm_mT j₁ m₁, ← hsymm_mT j₁ m₂, hadj_T] at hadj
            exact ⟨rfl, hadj⟩
          · rintro ⟨h, hadj⟩
            refine ⟨congrArg jY h, ?_⟩
            obtain rfl : j₁ = j₂ := h
            change (Y.coloredTree (jY j₁)).reprGraph.Adj (.inr (mT_old j₁ m₁))
              (.inr (mT_old j₁ m₂))
            rw [← hsymm_mT j₁ m₁, ← hsymm_mT j₁ m₂, hadj_T]
            exact hadj
        · change (∃ ha : a₂.1 ∈ Y.leafSet (jY j₁).1,
              (Y.coloredTree (jY j₁)).reprGraph.Adj (.inr (mT_old j₁ m₁))
                (.inl ⟨a₂.1, Finset.mem_insert_of_mem ha⟩)) ↔
            ∃ ha : a₂.1 ∈ X'.leafSet j₁.1,
              (X'.coloredTree j₁).reprGraph.Adj (.inr m₁)
                (.inl ⟨a₂.1, Finset.mem_insert_of_mem ha⟩)
          refine ⟨fun ⟨haY, hadj⟩ ↦ ?_, fun ⟨haX, hadj⟩ ↦ ?_⟩
          · have haX : a₂.1 ∈ X'.leafSet j₁.1 := (hL_old j₁.1 j₁.2) ▸ haY
            rw [← hsymm_mT j₁ m₁, ← hsymm_leafT j₁ haX, hadj_T] at hadj
            exact ⟨haX, hadj⟩
          · refine ⟨(hL_old j₁.1 j₁.2).symm ▸ haX, ?_⟩
            rw [← hsymm_mT j₁ m₁, ← hsymm_leafT j₁ haX, hadj_T]
            exact hadj
        · change (∃ ha : a₁.1 ∈ Y.leafSet (jY j₂).1,
              (Y.coloredTree (jY j₂)).reprGraph.Adj (.inl ⟨a₁.1, Finset.mem_insert_of_mem ha⟩)
                (.inr (mT_old j₂ m₂))) ↔
            ∃ ha : a₁.1 ∈ X'.leafSet j₂.1,
              (X'.coloredTree j₂).reprGraph.Adj (.inl ⟨a₁.1, Finset.mem_insert_of_mem ha⟩)
                (.inr m₂)
          refine ⟨fun ⟨haY, hadj⟩ ↦ ?_, fun ⟨haX, hadj⟩ ↦ ?_⟩
          · have haX : a₁.1 ∈ X'.leafSet j₂.1 := (hL_old j₂.1 j₂.2) ▸ haY
            rw [← hsymm_mT j₂ m₂, ← hsymm_leafT j₂ haX, hadj_T] at hadj
            exact ⟨haX, hadj⟩
          · refine ⟨(hL_old j₂.1 j₂.2).symm ▸ haX, ?_⟩
            rw [← hsymm_mT j₂ m₂, ← hsymm_leafT j₂ haX, hadj_T]
            exact hadj
        · exact Iff.rfl
      rw [hsub]
      exact ⟨fun h ↦ ⟨h, hne_inr_inr_eH z₁ z₂ h⟩, And.left⟩
    · cases b₂
      · rw [HY.adj_comm, (insertLeafAux HX' eH).adj_comm]
        change HY.Adj (.inl kS_new) (fn (.inl (.inr z₁))) ↔
          false = false ∧ (.inr z₁ : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
        rw [hadj_knew_fn_inr z₁]
        exact (and_iff_right rfl).symm
      · dsimp only [fn]
        rcases z₁ with ⟨j₁, m₁⟩ | a₁
        · change (∃ hℓY : ℓ.1 ∈ Y.leafSet (jY j₁).1,
              (Y.coloredTree (jY j₁)).reprGraph.Adj (.inr (mT_old j₁ m₁))
                (.inl ⟨ℓ.1, Finset.mem_insert_of_mem hℓY⟩)) ↔
            true = false ∧ (.inr (.inl ⟨j₁, m₁⟩) : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
          simp only [Bool.true_eq_false, false_and, iff_false]
          rintro ⟨hℓY, _⟩
          have hℓX : ℓ.1 ∈ X'.leafSet j₁.1 := hL_old j₁.1 j₁.2 ▸ hℓY
          exact (Finset.mem_erase.mp (X'.leafSet_subset_erase j₁.1 hℓX)).1 rfl
        · change False ↔ true = false ∧
              (.inr (.inr a₁) : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
          simp
    · cases b₁
      · rw [HY.adj_comm, (insertLeafAux HX' eH).adj_comm]
        dsimp only [fn]
        change SY.reprGraph.Adj (.inr (kS_old k₂)) (.inr kS_new) ↔
          false = false ∧ (.inl k₂ : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
        rw [← hsymm_kold k₂, ← hsymm_knew, hadj_S]
        change (false = false ∧ (.inr k₂ : CladogramVert X'.activeColors) ∈ es.1) ↔ _
        rw [hmem_eH_inl k₂]
      · rw [HY.adj_comm, (insertLeafAux HX' eH).adj_comm]
        dsimp only [fn]
        change (∃ iY : Y.activeColors, uSY iY = kS_old k₂ ∧ embY iY (rY iY) = .inr (.inr ℓ)) ↔
          true = false ∧ (.inl k₂ : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
        simp only [Bool.true_eq_false, false_and, iff_false]
        rintro ⟨iY, hkY, hmem⟩
        rcases hbij_Y iY with rfl | ⟨j, rfl⟩
        · rw [huSY_cY] at hkY
          exact hαS_ne k₂ hkY.symm
        · have h1 := hemb_fn_rX j
          rw [hmem] at h1
          have hfalse : (Sum.inr true : GraftVert X'.activeColors X'.leafSet ⊕ Bool) =
              .inl (embX' j (rX j)) := hfn_inj h1
          cases hfalse
    · cases b₁
      · change HY.Adj (.inl kS_new) (fn (.inl (.inr z₂))) ↔
          false = false ∧ (.inr z₂ : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
        rw [hadj_knew_fn_inr z₂]
        exact (and_iff_right rfl).symm
      · dsimp only [fn]
        rcases z₂ with ⟨j₂, m₂⟩ | a₂
        · change (∃ hℓY : ℓ.1 ∈ Y.leafSet (jY j₂).1,
              (Y.coloredTree (jY j₂)).reprGraph.Adj (.inl ⟨ℓ.1, Finset.mem_insert_of_mem hℓY⟩)
                (.inr (mT_old j₂ m₂))) ↔
            true = false ∧ (.inr (.inl ⟨j₂, m₂⟩) : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
          simp only [Bool.true_eq_false, false_and, iff_false]
          rintro ⟨hℓY, _⟩
          have hℓX : ℓ.1 ∈ X'.leafSet j₂.1 := hL_old j₂.1 j₂.2 ▸ hℓY
          exact (Finset.mem_erase.mp (X'.leafSet_subset_erase j₂.1 hℓX)).1 rfl
        · change False ↔ true = false ∧
              (.inr (.inr a₂) : GraftVert X'.activeColors X'.leafSet) ∈ eH.1
          simp
    · rcases b₁ with _ | _ <;> rcases b₂ with _ | _
      · dsimp only [fn]
        change SY.reprGraph.Adj (.inr kS_new) (.inr kS_new) ↔ (false ≠ false)
        exact iff_of_false (SY.reprGraph.loopless.irrefl _) (fun h ↦ h rfl)
      · dsimp only [fn]
        change (∃ iY : Y.activeColors, uSY iY = kS_new ∧ embY iY (rY iY) = .inr (.inr ℓ)) ↔
          (false ≠ true)
        exact iff_of_true ⟨cY, huSY_cY, hemb_cY_rY⟩ (by decide)
      · dsimp only [fn]
        change (∃ iY : Y.activeColors, uSY iY = kS_new ∧ embY iY (rY iY) = .inr (.inr ℓ)) ↔
          (true ≠ false)
        exact iff_of_true ⟨cY, huSY_cY, hemb_cY_rY⟩ (by decide)
      · dsimp only [fn]
        change False ↔ (true ≠ true)
        exact iff_of_false id (fun h ↦ h rfl)
  exact forgetColors_eq_reinsertLeaf_of_iso X' Y eH
    { toEquiv := ψEquiv, map_rel_iff' := fun {u v} ↦ hadj_iff u v } rfl (fun _ ↦ rfl)

end HalfStepColoredState

end Papers.arxiv_2609_16955
