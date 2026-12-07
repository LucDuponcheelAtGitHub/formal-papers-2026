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

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2610_17602.GloveNumber
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.Data.Finset.Card

/-!
# Minimum Order of Covering by Two Cliques, General Upper Bound, and `moc`-Stability

This module formalizes the graph parameter `moc(G)` (minimum order of covering by two cliques),
its equivalent characterizations (equal-sized two-clique covers, subgraph containment in
`K_p ∨ 2 K_q`, and the complement balanced-biclique formula
`v'(G) - max {t : K_{t,t} ⊆ \overline{G'}}`), the general upper bound `gl(G) ≤ moc(G)`, and the
definition of `moc`-stability for sequences of finite graphs from Byrne, Sherwood, and Wilmarth
(*Clean handshake sequences*, `arXiv:2610.17602v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.17602».cliqueOn`, `Papers.«arxiv-2610.17602».IsTwoCliqueCover`,
  `Papers.«arxiv-2610.17602».moc`: cliques on subsets, two-clique edge covers, and `moc(G)`.
- `Papers.«arxiv-2610.17602».twoCliqueJoin`, `Papers.«arxiv-2610.17602».nonIsolatedSet`,
  `Papers.«arxiv-2610.17602».nonIsolatedVerts`, `Papers.«arxiv-2610.17602».nonIsolatedGraph`,
  `Papers.«arxiv-2610.17602».HasComplBipartite`,
  `Papers.«arxiv-2610.17602».maxComplBipartite`: `K_p ∨ 2 K_q`, non-isolated vertices `V'(G)`,
  `G' = G[V']`, and `max {t : K_{t,t} ⊆ \overline{G'}}`.
- `Papers.«arxiv-2610.17602».moc_eq_sInf_equal_card`,
  `Papers.«arxiv-2610.17602».moc_eq_sInf_twoCliqueJoin`,
  `Papers.«arxiv-2610.17602».moc_eq_sub_maxComplBipartite`: the three equivalent characterizations
  of `moc(G)`.
- `Papers.«arxiv-2610.17602».gloveNumber_induce_nonIsolated`,
  `Papers.«arxiv-2610.17602».gloveNumber_twoCliqueJoin_le`,
  `Papers.«arxiv-2610.17602».gloveNumber_le_moc`: invariance of `gl(G)` under deleting isolated
  vertices and the general upper bound `gl(G) ≤ moc(G)`.
- `Papers.«arxiv-2610.17602».IsMocStable`: `moc`-stability predicate for sequences of finite
  graphs under linear vertex and edge deletions.

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, `\label{O2 definition}`): `cliqueOn`, `IsTwoCliqueCover`,
  `moc`.
- `revised.tex` (Section 1.2, lines 233–237): `moc_eq_sInf_equal_card`, `twoCliqueJoin`,
  `moc_eq_sInf_twoCliqueJoin`.
- `revised.tex` (`\label{Last equivalence}`, lines 238–240): `nonIsolatedSet`,
  `nonIsolatedVerts`, `nonIsolatedGraph`, `HasComplBipartite`, `maxComplBipartite`,
  `moc_eq_sub_maxComplBipartite`.
- `revised.tex` (Section 1.2, line 243): `IsMocStable`.
- `revised.tex` (`\label{general upper bound}`, lines 289–313): `gloveNumber_le_moc`.

## Formalization notes

- None to theorem statements in this module. In the proof sketch of Lemma
  `\label{general upper bound}` (`revised.tex:297–312`), only cross-edges between `K_s` and the
  two copies of `K_t` are listed; our 5-phase sequence in `gloveNumber_twoCliqueJoin_le` also
  covers all intra-clique edges within `K_s` and within each copy of `K_t`.
-/

@[expose] public section

namespace Papers.arxiv_2610_17602

open SimpleGraph

/-! ### Cliques on subsets, two-clique covers, and `moc(G)` -/

section MocDefs

variable {V W : Type*}

/-- The clique `K_S` with vertex set `S ⊆ V`, realized on vertex type `V`. -/
def cliqueOn (S : Set V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ u ≠ v
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless.irrefl _ h := h.2.2 rfl

theorem cliqueOn_def (S : Set V) :
    (cliqueOn S).Adj = fun u v ↦ u ∈ S ∧ v ∈ S ∧ u ≠ v := rfl

@[simp] theorem cliqueOn_adj {S : Set V} {u v : V} :
    (cliqueOn S).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := Iff.rfl

/-- `S, T ⊆ V` form a two-clique edge cover of `G` when `E(G) ⊆ E(K_S) ∪ E(K_T)`. -/
def IsTwoCliqueCover (G : SimpleGraph V) (S T : Set V) : Prop :=
  G.edgeSet ⊆ (cliqueOn S).edgeSet ∪ (cliqueOn T).edgeSet

theorem isTwoCliqueCover_def (G : SimpleGraph V) (S T : Set V) :
    IsTwoCliqueCover G S T = (G.edgeSet ⊆ (cliqueOn S).edgeSet ∪ (cliqueOn T).edgeSet) := rfl

@[simp] theorem isTwoCliqueCover_iff {G : SimpleGraph V} {S T : Set V} :
    IsTwoCliqueCover G S T ↔
      ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T) := by
  constructor
  · intro hcov u v huv
    have hed : s(u, v) ∈ (cliqueOn S).edgeSet ∪ (cliqueOn T).edgeSet :=
      hcov (G.mem_edgeSet.mpr huv)
    rcases hed with hS | hT
    · rw [mem_edgeSet, cliqueOn_adj] at hS
      exact Or.inl ⟨hS.1, hS.2.1⟩
    · rw [mem_edgeSet, cliqueOn_adj] at hT
      exact Or.inr ⟨hT.1, hT.2.1⟩
  · intro h e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he
    rcases h he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl (by rw [mem_edgeSet, cliqueOn_adj]; exact ⟨hu, hv, he.ne⟩)
    · exact Or.inr (by rw [mem_edgeSet, cliqueOn_adj]; exact ⟨hu, hv, he.ne⟩)

theorem IsTwoCliqueCover.symm {G : SimpleGraph V} {S T : Set V}
    (h : IsTwoCliqueCover G S T) : IsTwoCliqueCover G T S := by
  rw [isTwoCliqueCover_iff] at h ⊢
  intro u v huv
  exact (h huv).symm

theorem IsTwoCliqueCover.mono {G₁ G₂ : SimpleGraph V} {S₁ T₁ S₂ T₂ : Set V}
    (hG : G₁ ≤ G₂) (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) (hcov : IsTwoCliqueCover G₂ S₁ T₁) :
    IsTwoCliqueCover G₁ S₂ T₂ := by
  rw [isTwoCliqueCover_iff] at hcov ⊢
  intro u v huv
  rcases hcov (hG huv) with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨hS hu, hS hv⟩
  · exact Or.inr ⟨hT hu, hT hv⟩

theorem isTwoCliqueCover_univ (G : SimpleGraph V) :
    IsTwoCliqueCover G Set.univ Set.univ := by
  rw [isTwoCliqueCover_iff]
  intro u v _
  exact Or.inl ⟨trivial, trivial⟩

/-- Minimum order of covering a graph `G` by two cliques:
`moc(G) = min {max(|S|, |T|) : E(G) ⊆ E(K_S) ∪ E(K_T)}`. -/
noncomputable def moc (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ S T : Set V,
    S.Finite ∧ T.Finite ∧ IsTwoCliqueCover G S T ∧ max S.ncard T.ncard = m}

theorem moc_def (G : SimpleGraph V) :
    moc G = sInf {m : ℕ | ∃ S T : Set V,
      S.Finite ∧ T.Finite ∧ IsTwoCliqueCover G S T ∧ max S.ncard T.ncard = m} := rfl

theorem moc_le_max_ncard (G : SimpleGraph V) {S T : Set V}
    (hS : S.Finite) (hT : T.Finite) (hcov : IsTwoCliqueCover G S T) :
    moc G ≤ max S.ncard T.ncard := by
  rw [moc_def]
  exact Nat.sInf_le ⟨S, T, hS, hT, hcov, rfl⟩

theorem moc_le_of_isTwoCliqueCover [Finite V] (G : SimpleGraph V) {S T : Set V}
    (hcov : IsTwoCliqueCover G S T) : moc G ≤ max S.ncard T.ncard :=
  moc_le_max_ncard G (Set.toFinite S) (Set.toFinite T) hcov

theorem exists_twoCliqueCover_eq_moc [Finite V] (G : SimpleGraph V) :
    ∃ S T : Set V, IsTwoCliqueCover G S T ∧ max S.ncard T.ncard = moc G := by
  have hne : {m : ℕ | ∃ S T : Set V,
      S.Finite ∧ T.Finite ∧ IsTwoCliqueCover G S T ∧ max S.ncard T.ncard = m}.Nonempty :=
    ⟨max (Set.univ : Set V).ncard (Set.univ : Set V).ncard,
      Set.univ, Set.univ, Set.finite_univ, Set.finite_univ, isTwoCliqueCover_univ G, rfl⟩
  obtain ⟨S, T, _, _, hcov, hm⟩ := Nat.sInf_mem hne
  exact ⟨S, T, hcov, hm⟩

theorem moc_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) : moc G₁ ≤ moc G₂ := by
  obtain ⟨S, T, hcov, hm⟩ := exists_twoCliqueCover_eq_moc G₂
  calc moc G₁ ≤ max S.ncard T.ncard :=
      moc_le_of_isTwoCliqueCover G₁ (hcov.mono hle Set.Subset.rfl Set.Subset.rfl)
    _ = moc G₂ := hm

@[simp] theorem moc_bot : moc (⊥ : SimpleGraph V) = 0 := by
  have hcov : IsTwoCliqueCover (⊥ : SimpleGraph V) ∅ ∅ := by
    rw [isTwoCliqueCover_iff]
    intro u v h
    cases h
  have hle : moc (⊥ : SimpleGraph V) ≤ 0 := by
    simpa using moc_le_max_ncard (⊥ : SimpleGraph V) Set.finite_empty Set.finite_empty hcov
  exact Nat.eq_zero_of_le_zero hle

theorem moc_le_card [Finite V] (G : SimpleGraph V) : moc G ≤ Nat.card V := by
  have h := moc_le_of_isTwoCliqueCover G (isTwoCliqueCover_univ G)
  simpa [Set.ncard_univ] using h

theorem moc_le_of_embedding [Finite W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : G₁ ↪g G₂) : moc G₁ ≤ moc G₂ := by
  classical
  obtain ⟨S₂, T₂, hcov₂, hm₂⟩ := exists_twoCliqueCover_eq_moc G₂
  let S₁ : Set V := f ⁻¹' S₂
  let T₁ : Set V := f ⁻¹' T₂
  have hcov₁ : IsTwoCliqueCover G₁ S₁ T₁ := by
    rw [isTwoCliqueCover_iff] at hcov₂ ⊢
    intro u v huv
    exact hcov₂ (f.map_rel_iff.mpr huv)
  have hSfin : S₁.Finite := Set.Finite.preimage f.injective.injOn (Set.toFinite S₂)
  have hTfin : T₁.Finite := Set.Finite.preimage f.injective.injOn (Set.toFinite T₂)
  have hScard : S₁.ncard ≤ S₂.ncard := by
    calc S₁.ncard = (f '' S₁).ncard := (Set.ncard_image_of_injective S₁ f.injective).symm
      _ ≤ S₂.ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite S₂)
  have hTcard : T₁.ncard ≤ T₂.ncard := by
    calc T₁.ncard = (f '' T₁).ncard := (Set.ncard_image_of_injective T₁ f.injective).symm
      _ ≤ T₂.ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite T₂)
  calc moc G₁ ≤ max S₁.ncard T₁.ncard := moc_le_max_ncard G₁ hSfin hTfin hcov₁
    _ ≤ max S₂.ncard T₂.ncard := max_le_max hScard hTcard
    _ = moc G₂ := hm₂

theorem Iso.moc_eq [Finite V] [Finite W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : moc G₁ = moc G₂ :=
  le_antisymm (moc_le_of_embedding e.toEmbedding) (moc_le_of_embedding e.symm.toEmbedding)

end MocDefs

/-! ### Non-isolated vertices and equivalent characterizations of `moc(G)` -/

section MocEquivalences

variable {V : Type*}

/-- Set of non-isolated vertices `V'(G)` of a graph `G`. -/
def nonIsolatedSet (G : SimpleGraph V) : Set V :=
  {v : V | ¬ G.IsIsolated v}

theorem nonIsolatedSet_def (G : SimpleGraph V) :
    nonIsolatedSet G = {v : V | ¬ G.IsIsolated v} := rfl

@[simp] theorem mem_nonIsolatedSet {G : SimpleGraph V} {v : V} :
    v ∈ nonIsolatedSet G ↔ ∃ w : V, G.Adj v w :=
  SimpleGraph.exists_adj_iff_not_isIsolated.symm

/-- Number of non-isolated vertices `v'(G) = |V'(G)|`. -/
noncomputable def nonIsolatedVerts (G : SimpleGraph V) : ℕ :=
  (nonIsolatedSet G).ncard

theorem nonIsolatedVerts_def (G : SimpleGraph V) :
    nonIsolatedVerts G = (nonIsolatedSet G).ncard := rfl

theorem nonIsolatedVerts_le_card [Finite V] (G : SimpleGraph V) :
    nonIsolatedVerts G ≤ Nat.card V := by
  rw [nonIsolatedVerts_def, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

/-- Induced subgraph `G' = G[V'(G)]` on the non-isolated vertices of `G`. -/
abbrev nonIsolatedGraph (G : SimpleGraph V) : SimpleGraph (nonIsolatedSet G) :=
  G.induce (nonIsolatedSet G)

theorem edgeSet_nonIsolatedGraph_ncard (G : SimpleGraph V) :
    (nonIsolatedGraph G).edgeSet.ncard = G.edgeSet.ncard := by
  let ι : nonIsolatedSet G ↪ V := Function.Embedding.subtype _
  have himg : ι.sym2Map '' (nonIsolatedGraph G).edgeSet = G.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet]
    constructor
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with | _ a b =>
      rw [mem_edgeSet] at he'
      rcases a with ⟨a, _⟩
      rcases b with ⟨b, _⟩
      change s(a, b) = s(u, v) at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he'
      · exact he'.symm
    · intro huv
      have hu : u ∈ nonIsolatedSet G := mem_nonIsolatedSet.mpr ⟨v, huv⟩
      have hv : v ∈ nonIsolatedSet G := mem_nonIsolatedSet.mpr ⟨u, huv.symm⟩
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ ι.sym2Map.injective]

private lemma exists_superset_ncard_eq [Finite V] {S : Set V} {k : ℕ}
    (hSk : S.ncard ≤ k) (hkV : k ≤ Nat.card V) :
    ∃ S' : Set V, S ⊆ S' ∧ S'.ncard = k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let Fs : Finset V := (Set.toFinite S).toFinset
  have hFs_card : Fs.card = S.ncard := (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm
  have hk_rem : k - Fs.card ≤ (Finset.univ \ Fs).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Fs),
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hk_rem
  have hdisj : Disjoint Fs D :=
    Finset.disjoint_left.mpr fun x hxF hxD ↦ (Finset.mem_sdiff.mp (hDsub hxD)).2 hxF
  refine ⟨(Fs ∪ D : Finset V), ?_, ?_⟩
  · intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_union_left D ((Set.Finite.mem_toFinset _).mpr hx))
  · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, hFs_card, hDcard]
    omega

/-- Equal-sized two-clique cover characterization of `moc(G)`:
`moc(G) = min {n : E(G) ⊆ E(K_S) ∪ E(K_T), |S| = |T| = n}` for finite graphs `G`. -/
theorem moc_eq_sInf_equal_card [Finite V] (G : SimpleGraph V) :
    moc G = sInf {n : ℕ | ∃ S T : Set V,
      IsTwoCliqueCover G S T ∧ S.ncard = n ∧ T.ncard = n} := by
  have hmem : moc G ∈ {n : ℕ | ∃ S T : Set V,
      IsTwoCliqueCover G S T ∧ S.ncard = n ∧ T.ncard = n} := by
    obtain ⟨S, T, hcov, hm⟩ := exists_twoCliqueCover_eq_moc G
    have hSc : S.ncard ≤ moc G := hm ▸ le_max_left _ _
    have hTc : T.ncard ≤ moc G := hm ▸ le_max_right _ _
    obtain ⟨S', hSS', hS'c⟩ := exists_superset_ncard_eq hSc (moc_le_card G)
    obtain ⟨T', hTT', hT'c⟩ := exists_superset_ncard_eq hTc (moc_le_card G)
    exact ⟨S', T', hcov.mono le_rfl hSS' hTT', hS'c, hT'c⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  exact le_csInf ⟨moc G, hmem⟩ fun n ⟨S, T, hcov, hSn, hTn⟩ ↦ by
    calc moc G ≤ max S.ncard T.ncard := moc_le_of_isTwoCliqueCover G hcov
      _ = n := by rw [hSn, hTn, max_self]

/-- The model graph `K_p ∨ 2 K_q` on `Fin p ⊕ (Fin q ⊕ Fin q)`. -/
def twoCliqueJoin (p q : ℕ) : SimpleGraph (Fin p ⊕ (Fin q ⊕ Fin q)) :=
  (⊤ : SimpleGraph (Fin p)).join ((⊤ : SimpleGraph (Fin q)) ⊕g (⊤ : SimpleGraph (Fin q)))

theorem twoCliqueJoin_def (p q : ℕ) :
    twoCliqueJoin p q =
      (⊤ : SimpleGraph (Fin p)).join
        ((⊤ : SimpleGraph (Fin q)) ⊕g (⊤ : SimpleGraph (Fin q))) := rfl

@[simp] theorem twoCliqueJoin_adj_inl {p q : ℕ} {i j : Fin p} :
    (twoCliqueJoin p q).Adj (.inl i) (.inl j) ↔ i ≠ j := by
  simp [twoCliqueJoin_def]

@[simp] theorem twoCliqueJoin_adj_inl_inr {p q : ℕ} (i : Fin p) (y : Fin q ⊕ Fin q) :
    (twoCliqueJoin p q).Adj (.inl i) (.inr y) := by
  simp [twoCliqueJoin_def]

@[simp] theorem twoCliqueJoin_adj_inr_inl {p q : ℕ} (y : Fin q ⊕ Fin q) (i : Fin p) :
    (twoCliqueJoin p q).Adj (.inr y) (.inl i) := by
  simp [twoCliqueJoin_def]

@[simp] theorem twoCliqueJoin_adj_inr_inl_inr_inl {p q : ℕ} {i j : Fin q} :
    (twoCliqueJoin p q).Adj (.inr (.inl i)) (.inr (.inl j)) ↔ i ≠ j := by
  simp [twoCliqueJoin_def]

@[simp] theorem twoCliqueJoin_adj_inr_inr_inr_inr {p q : ℕ} {i j : Fin q} :
    (twoCliqueJoin p q).Adj (.inr (.inr i)) (.inr (.inr j)) ↔ i ≠ j := by
  simp [twoCliqueJoin_def]

@[simp] theorem not_twoCliqueJoin_adj_inr_inl_inr_inr {p q : ℕ} (i j : Fin q) :
    ¬ (twoCliqueJoin p q).Adj (.inr (.inl i)) (.inr (.inr j)) := by
  simp [twoCliqueJoin_def]

@[simp] theorem not_twoCliqueJoin_adj_inr_inr_inr_inl {p q : ℕ} (i j : Fin q) :
    ¬ (twoCliqueJoin p q).Adj (.inr (.inr i)) (.inr (.inl j)) := by
  simp [twoCliqueJoin_def]

/-- Canonical two-clique cover with `S, T ⊆ V'(G)` attaining `moc(G)` with `|S| ≥ |T|`. -/
theorem exists_twoCliqueCover_nonIsolated_eq_moc [Finite V] (G : SimpleGraph V) :
    ∃ S T : Set V, S ⊆ nonIsolatedSet G ∧ T ⊆ nonIsolatedSet G ∧
      IsTwoCliqueCover G S T ∧ S.ncard = moc G ∧ T.ncard ≤ S.ncard := by
  obtain ⟨S₀, T₀, hcov₀, hm₀⟩ := exists_twoCliqueCover_eq_moc G
  let S₁ := S₀ ∩ nonIsolatedSet G
  let T₁ := T₀ ∩ nonIsolatedSet G
  have hcov₁ : IsTwoCliqueCover G S₁ T₁ := by
    rw [isTwoCliqueCover_iff] at hcov₀ ⊢
    intro u v huv
    have hu : u ∈ nonIsolatedSet G := mem_nonIsolatedSet.mpr ⟨v, huv⟩
    have hv : v ∈ nonIsolatedSet G := mem_nonIsolatedSet.mpr ⟨u, huv.symm⟩
    rcases hcov₀ huv with ⟨hu₀, hv₀⟩ | ⟨hu₀, hv₀⟩
    · exact Or.inl ⟨⟨hu₀, hu⟩, ⟨hv₀, hv⟩⟩
    · exact Or.inr ⟨⟨hu₀, hu⟩, ⟨hv₀, hv⟩⟩
  have hmax₁ : max S₁.ncard T₁.ncard = moc G := by
    have hge := moc_le_of_isTwoCliqueCover G hcov₁
    have hle : max S₁.ncard T₁.ncard ≤ max S₀.ncard T₀.ncard :=
      max_le_max (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))
        (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))
    omega
  rcases le_total T₁.ncard S₁.ncard with hTS | hST
  · exact ⟨S₁, T₁, Set.inter_subset_right, Set.inter_subset_right, hcov₁,
      by omega, hTS⟩
  · exact ⟨T₁, S₁, Set.inter_subset_right, Set.inter_subset_right, hcov₁.symm,
      by omega, hST⟩

/-- Join characterization of `moc(G)`:
`moc(G) = min {p + q : G[V'(G)] embeds as a spanning subgraph of K_p ∨ 2 K_q}`. -/
theorem moc_eq_sInf_twoCliqueJoin [Finite V] (G : SimpleGraph V) :
    moc G = sInf {n : ℕ | ∃ p q : ℕ, p + q = n ∧
      ∃ φ : nonIsolatedSet G ↪ Fin p ⊕ (Fin q ⊕ Fin q),
        nonIsolatedGraph G ≤ (twoCliqueJoin p q).comap φ} := by
  classical
  have hmem : moc G ∈ {n : ℕ | ∃ p q : ℕ, p + q = n ∧
      ∃ φ : nonIsolatedSet G ↪ Fin p ⊕ (Fin q ⊕ Fin q),
        nonIsolatedGraph G ≤ (twoCliqueJoin p q).comap φ} := by
    obtain ⟨S, T, _, _, hcov, hSc, hTS⟩ := exists_twoCliqueCover_nonIsolated_eq_moc G
    let p := (S ∩ T).ncard
    let q := (S \ T).ncard
    have hS_decomp : (S ∩ T).ncard + (S \ T).ncard = S.ncard :=
      Set.ncard_inter_add_ncard_sdiff_eq_ncard S T (Set.toFinite S)
    have hpq : p + q = moc G := hS_decomp.trans hSc
    have hTS_le : (T \ S).ncard ≤ q := by
      have hT_decomp : (T ∩ S).ncard + (T \ S).ncard = T.ncard :=
        Set.ncard_inter_add_ncard_sdiff_eq_ncard T S (Set.toFinite T)
      rw [Set.inter_comm] at hT_decomp
      omega
    have : Fintype ↥(S ∩ T) := Fintype.ofFinite _
    have : Fintype ↥(S \ T) := Fintype.ofFinite _
    have : Fintype ↥(T \ S) := Fintype.ofFinite _
    let eST : ↥(S ∩ T) ≃ Fin p :=
      (Fintype.equivFin _).trans
        (finCongr (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]))
    let eS : ↥(S \ T) ≃ Fin q :=
      (Fintype.equivFin _).trans
        (finCongr (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]))
    let eT_base : ↥(T \ S) ≃ Fin (T \ S).ncard :=
      (Fintype.equivFin _).trans
        (finCongr (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]))
    let eT : ↥(T \ S) ↪ Fin q := eT_base.toEmbedding.trans (Fin.castLEEmb hTS_le)
    let toSum : nonIsolatedSet G → Fin p ⊕ (Fin q ⊕ Fin q) := fun v ↦
      if hvS : v.1 ∈ S then
        if hvT : v.1 ∈ T then .inl (eST ⟨v.1, hvS, hvT⟩)
        else .inr (.inl (eS ⟨v.1, hvS, hvT⟩))
      else
        if hvT : v.1 ∈ T then .inr (.inr (eT ⟨v.1, hvT, hvS⟩))
        else False.elim (by
          obtain ⟨w, hvw⟩ := mem_nonIsolatedSet.mp v.2
          rw [isTwoCliqueCover_iff] at hcov
          rcases hcov hvw with ⟨hvs, _⟩ | ⟨hvt, _⟩
          · exact hvS hvs
          · exact hvT hvt)
    have hto_ST : ∀ {x : V} (hx : x ∈ nonIsolatedSet G) (hxS : x ∈ S) (hxT : x ∈ T),
        toSum ⟨x, hx⟩ = .inl (eST ⟨x, hxS, hxT⟩) := by
      intro x hx hxS hxT
      simp [toSum, hxS, hxT]
    have hto_S : ∀ {x : V} (hx : x ∈ nonIsolatedSet G) (hxS : x ∈ S) (hxT : x ∉ T),
        toSum ⟨x, hx⟩ = .inr (.inl (eS ⟨x, hxS, hxT⟩)) := by
      intro x hx hxS hxT
      simp [toSum, hxS, hxT]
    have hto_T : ∀ {x : V} (hx : x ∈ nonIsolatedSet G) (hxS : x ∉ S) (hxT : x ∈ T),
        toSum ⟨x, hx⟩ = .inr (.inr (eT ⟨x, hxT, hxS⟩)) := by
      intro x hx hxS hxT
      simp [toSum, hxS, hxT]
    have hST_mem : ∀ {x : V}, x ∈ nonIsolatedSet G → x ∈ S ∨ x ∈ T := by
      intro x hx
      obtain ⟨w, hxw⟩ := mem_nonIsolatedSet.mp hx
      rw [isTwoCliqueCover_iff] at hcov
      rcases hcov hxw with ⟨hxs, _⟩ | ⟨hxt, _⟩
      · exact Or.inl hxs
      · exact Or.inr hxt
    have hinj : Function.Injective toSum := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
      rcases hST_mem hu with huS | huT <;> rcases hST_mem hv with hvS | hvT
      · by_cases huT : u ∈ T <;> by_cases hvT : v ∈ T
        · rw [hto_ST hu huS huT, hto_ST hv hvS hvT] at heq
          exact Subtype.ext (Subtype.mk.inj (eST.injective (Sum.inl.inj heq)))
        · rw [hto_ST hu huS huT, hto_S hv hvS hvT] at heq; cases heq
        · rw [hto_S hu huS huT, hto_ST hv hvS hvT] at heq; cases heq
        · rw [hto_S hu huS huT, hto_S hv hvS hvT] at heq
          exact Subtype.ext (Subtype.mk.inj (eS.injective (Sum.inl.inj (Sum.inr.inj heq))))
      · by_cases huT : u ∈ T <;> by_cases hvS : v ∈ S
        · rw [hto_ST hu huS huT, hto_ST hv hvS hvT] at heq
          exact Subtype.ext (Subtype.mk.inj (eST.injective (Sum.inl.inj heq)))
        · rw [hto_ST hu huS huT, hto_T hv hvS hvT] at heq; cases heq
        · rw [hto_S hu huS huT, hto_ST hv hvS hvT] at heq; cases heq
        · rw [hto_S hu huS huT, hto_T hv hvS hvT] at heq; cases heq
      · by_cases huS : u ∈ S <;> by_cases hvT : v ∈ T
        · rw [hto_ST hu huS huT, hto_ST hv hvS hvT] at heq
          exact Subtype.ext (Subtype.mk.inj (eST.injective (Sum.inl.inj heq)))
        · rw [hto_ST hu huS huT, hto_S hv hvS hvT] at heq; cases heq
        · rw [hto_T hu huS huT, hto_ST hv hvS hvT] at heq; cases heq
        · rw [hto_T hu huS huT, hto_S hv hvS hvT] at heq; cases heq
      · by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
        · rw [hto_ST hu huS huT, hto_ST hv hvS hvT] at heq
          exact Subtype.ext (Subtype.mk.inj (eST.injective (Sum.inl.inj heq)))
        · rw [hto_ST hu huS huT, hto_T hv hvS hvT] at heq; cases heq
        · rw [hto_T hu huS huT, hto_ST hv hvS hvT] at heq; cases heq
        · rw [hto_T hu huS huT, hto_T hv hvS hvT] at heq
          exact Subtype.ext (Subtype.mk.inj (eT.injective (Sum.inr.inj (Sum.inr.inj heq))))
    refine ⟨p, q, hpq, ⟨toSum, hinj⟩, ?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    change G.Adj u v at huv
    change (twoCliqueJoin p q).Adj (toSum ⟨u, hu⟩) (toSum ⟨v, hv⟩)
    have hne : toSum ⟨u, hu⟩ ≠ toSum ⟨v, hv⟩ := hinj.ne (Subtype.coe_ne_coe.mp huv.ne)
    rw [isTwoCliqueCover_iff] at hcov
    rcases hcov huv with ⟨huS, hvS⟩ | ⟨huT, hvT⟩
    · by_cases huT : u ∈ T <;> by_cases hvT : v ∈ T
      · rw [hto_ST hu huS huT, hto_ST hv hvS hvT] at hne ⊢
        exact twoCliqueJoin_adj_inl.mpr (fun h ↦ hne (congrArg Sum.inl h))
      · rw [hto_ST hu huS huT, hto_S hv hvS hvT]
        exact twoCliqueJoin_adj_inl_inr _ _
      · rw [hto_S hu huS huT, hto_ST hv hvS hvT]
        exact twoCliqueJoin_adj_inr_inl _ _
      · rw [hto_S hu huS huT, hto_S hv hvS hvT] at hne ⊢
        exact twoCliqueJoin_adj_inr_inl_inr_inl.mpr (fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) h))
    · by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · rw [hto_ST hu huS huT, hto_ST hv hvS hvT] at hne ⊢
        exact twoCliqueJoin_adj_inl.mpr (fun h ↦ hne (congrArg Sum.inl h))
      · rw [hto_ST hu huS huT, hto_T hv hvS hvT]
        exact twoCliqueJoin_adj_inl_inr _ _
      · rw [hto_T hu huS huT, hto_ST hv hvS hvT]
        exact twoCliqueJoin_adj_inr_inl _ _
      · rw [hto_T hu huS huT, hto_T hv hvS hvT] at hne ⊢
        exact twoCliqueJoin_adj_inr_inr_inr_inr.mpr (fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) h))
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  refine le_csInf ⟨moc G, hmem⟩ ?_
  rintro n ⟨p, q, rfl, φ, hle⟩
  let S : Set V := {v : V | ∃ hv : v ∈ nonIsolatedSet G,
    (∃ i, φ ⟨v, hv⟩ = .inl i) ∨ (∃ j, φ ⟨v, hv⟩ = .inr (.inl j))}
  let T : Set V := {v : V | ∃ hv : v ∈ nonIsolatedSet G,
    (∃ i, φ ⟨v, hv⟩ = .inl i) ∨ (∃ j, φ ⟨v, hv⟩ = .inr (.inr j))}
  have hcov : IsTwoCliqueCover G S T := by
    rw [isTwoCliqueCover_iff]
    intro u v huv
    have hu : u ∈ nonIsolatedSet G := mem_nonIsolatedSet.mpr ⟨v, huv⟩
    have hv : v ∈ nonIsolatedSet G := mem_nonIsolatedSet.mpr ⟨u, huv.symm⟩
    have hadj : (twoCliqueJoin p q).Adj (φ ⟨u, hu⟩) (φ ⟨v, hv⟩) := hle huv
    rcases hu_eq : φ ⟨u, hu⟩ with i | (j | j) <;> rcases hv_eq : φ ⟨v, hv⟩ with i' | (j' | j')
    · exact Or.inl ⟨⟨hu, Or.inl ⟨i, hu_eq⟩⟩, ⟨hv, Or.inl ⟨i', hv_eq⟩⟩⟩
    · exact Or.inl ⟨⟨hu, Or.inl ⟨i, hu_eq⟩⟩, ⟨hv, Or.inr ⟨j', hv_eq⟩⟩⟩
    · exact Or.inr ⟨⟨hu, Or.inl ⟨i, hu_eq⟩⟩, ⟨hv, Or.inr ⟨j', hv_eq⟩⟩⟩
    · exact Or.inl ⟨⟨hu, Or.inr ⟨j, hu_eq⟩⟩, ⟨hv, Or.inl ⟨i', hv_eq⟩⟩⟩
    · exact Or.inl ⟨⟨hu, Or.inr ⟨j, hu_eq⟩⟩, ⟨hv, Or.inr ⟨j', hv_eq⟩⟩⟩
    · rw [hu_eq, hv_eq] at hadj; exact (not_twoCliqueJoin_adj_inr_inl_inr_inr j j' hadj).elim
    · exact Or.inr ⟨⟨hu, Or.inr ⟨j, hu_eq⟩⟩, ⟨hv, Or.inl ⟨i', hv_eq⟩⟩⟩
    · rw [hu_eq, hv_eq] at hadj; exact (not_twoCliqueJoin_adj_inr_inr_inr_inl j j' hadj).elim
    · exact Or.inr ⟨⟨hu, Or.inr ⟨j, hu_eq⟩⟩, ⟨hv, Or.inr ⟨j', hv_eq⟩⟩⟩
  let A : Set (Fin p ⊕ (Fin q ⊕ Fin q)) := Set.range Sum.inl
  let B₁ : Set (Fin p ⊕ (Fin q ⊕ Fin q)) := Set.range (fun j : Fin q ↦ .inr (.inl j))
  let B₂ : Set (Fin p ⊕ (Fin q ⊕ Fin q)) := Set.range (fun j : Fin q ↦ .inr (.inr j))
  have hAc : A.ncard = p := by
    dsimp only [A]; rw [Set.ncard_range_of_injective Sum.inl_injective]; simp
  have hB₁c : B₁.ncard = q := by
    dsimp only [B₁]
    rw [Set.ncard_range_of_injective fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)]; simp
  have hB₂c : B₂.ncard = q := by
    dsimp only [B₂]
    rw [Set.ncard_range_of_injective fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)]; simp
  have hSc : S.ncard ≤ p + q := by
    have hsub : S ⊆ Subtype.val '' (φ ⁻¹' (A ∪ B₁)) := by
      rintro v ⟨hv, ⟨i, hi⟩ | ⟨j, hj⟩⟩
      · exact ⟨⟨v, hv⟩, Or.inl ⟨i, hi.symm⟩, rfl⟩
      · exact ⟨⟨v, hv⟩, Or.inr ⟨j, hj.symm⟩, rfl⟩
    calc S.ncard ≤ (Subtype.val '' (φ ⁻¹' (A ∪ B₁))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (φ ⁻¹' (A ∪ B₁)).ncard := Set.ncard_image_of_injective _ Subtype.coe_injective
      _ = (φ '' (φ ⁻¹' (A ∪ B₁))).ncard := (Set.ncard_image_of_injective _ φ.injective).symm
      _ ≤ (A ∪ B₁).ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite _)
      _ ≤ A.ncard + B₁.ncard := Set.ncard_union_le _ _
      _ = p + q := by rw [hAc, hB₁c]
  have hTc : T.ncard ≤ p + q := by
    have hsub : T ⊆ Subtype.val '' (φ ⁻¹' (A ∪ B₂)) := by
      rintro v ⟨hv, ⟨i, hi⟩ | ⟨j, hj⟩⟩
      · exact ⟨⟨v, hv⟩, Or.inl ⟨i, hi.symm⟩, rfl⟩
      · exact ⟨⟨v, hv⟩, Or.inr ⟨j, hj.symm⟩, rfl⟩
    calc T.ncard ≤ (Subtype.val '' (φ ⁻¹' (A ∪ B₂))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (φ ⁻¹' (A ∪ B₂)).ncard := Set.ncard_image_of_injective _ Subtype.coe_injective
      _ = (φ '' (φ ⁻¹' (A ∪ B₂))).ncard := (Set.ncard_image_of_injective _ φ.injective).symm
      _ ≤ (A ∪ B₂).ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite _)
      _ ≤ A.ncard + B₂.ncard := Set.ncard_union_le _ _
      _ = p + q := by rw [hAc, hB₂c]
  calc moc G ≤ max S.ncard T.ncard := moc_le_of_isTwoCliqueCover G hcov
    _ ≤ p + q := max_le hSc hTc

/-- `G` contains a spanning `K_{t,t}` in `\overline{G'}` (`K_{t,t} ⊆ \overline{G'}`). -/
def HasComplBipartite (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ A B : Set V, A ⊆ nonIsolatedSet G ∧ B ⊆ nonIsolatedSet G ∧
    Disjoint A B ∧ A.ncard = t ∧ B.ncard = t ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

theorem hasComplBipartite_def (G : SimpleGraph V) (t : ℕ) :
    HasComplBipartite G t = (∃ A B : Set V, A ⊆ nonIsolatedSet G ∧ B ⊆ nonIsolatedSet G ∧
      Disjoint A B ∧ A.ncard = t ∧ B.ncard = t ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) := rfl

theorem hasComplBipartite_zero (G : SimpleGraph V) : HasComplBipartite G 0 :=
  ⟨∅, ∅, Set.empty_subset _, Set.empty_subset _, Set.disjoint_left.mpr (by simp),
    Set.ncard_empty V, Set.ncard_empty V, by simp⟩

theorem hasComplBipartite_iff_subgraph [Finite V] (G : SimpleGraph V) (t : ℕ) :
    HasComplBipartite G t ↔
      ∃ φ : Fin t ⊕ Fin t ↪ nonIsolatedSet G,
        completeBipartiteGraph (Fin t) (Fin t) ≤ (nonIsolatedGraph G)ᶜ.comap φ := by
  classical
  constructor
  · rintro ⟨A, B, hAV, hBV, hdisj, hAc, hBc, hno⟩
    have : Fintype A := Fintype.ofFinite A
    have : Fintype B := Fintype.ofFinite B
    let eA : Fin t ≃ A :=
      ((Fintype.equivFin A).trans
        (finCongr (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hAc]))).symm
    let eB : Fin t ≃ B :=
      ((Fintype.equivFin B).trans
        (finCongr (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hBc]))).symm
    let toV : Fin t ⊕ Fin t → nonIsolatedSet G
      | .inl i => ⟨(eA i).1, hAV (eA i).2⟩
      | .inr j => ⟨(eB j).1, hBV (eB j).2⟩
    have hinj : Function.Injective toV := by
      rintro (i | i) (j | j) heq
      · have hval : (eA i).1 = (eA j).1 := Subtype.mk.inj heq
        exact congrArg Sum.inl (eA.injective (Subtype.ext hval : eA i = eA j))
      · exfalso
        exact (Set.disjoint_left.mp hdisj (eA i).2 (Subtype.mk.inj heq ▸ (eB j).2))
      · exfalso
        exact (Set.disjoint_left.mp hdisj (Subtype.mk.inj heq ▸ (eA j).2) (eB i).2)
      · have hval : (eB i).1 = (eB j).1 := Subtype.mk.inj heq
        exact congrArg Sum.inr (eB.injective (Subtype.ext hval : eB i = eB j))
    refine ⟨⟨toV, hinj⟩, fun u v huv ↦ ?_⟩
    rw [comap_adj, compl_adj]
    refine ⟨hinj.ne ((completeBipartiteGraph (Fin t) (Fin t)).ne_of_adj huv), ?_⟩
    rcases u with i | i <;> rcases v with j | j
    · simp [completeBipartiteGraph] at huv
    · exact hno (eA i).1 (eA i).2 (eB j).1 (eB j).2
    · exact fun h ↦ hno (eA j).1 (eA j).2 (eB i).1 (eB i).2 h.symm
    · simp [completeBipartiteGraph] at huv
  · rintro ⟨φ, hle⟩
    let A : Set V := Set.range (fun i : Fin t ↦ (φ (.inl i)).1)
    let B : Set V := Set.range (fun j : Fin t ↦ (φ (.inr j)).1)
    refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact (φ (.inl i)).2
    · rintro _ ⟨j, rfl⟩; exact (φ (.inr j)).2
    · rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      have heq := φ.injective (Subtype.ext hj)
      cases heq
    · have hinj : Function.Injective (fun i : Fin t ↦ (φ (.inl i)).1) :=
        fun _ _ h ↦ Sum.inl.inj (φ.injective (Subtype.ext h))
      dsimp only [A]
      rw [Set.ncard_range_of_injective hinj]
      simp
    · have hinj : Function.Injective (fun j : Fin t ↦ (φ (.inr j)).1) :=
        fun _ _ h ↦ Sum.inr.inj (φ.injective (Subtype.ext h))
      dsimp only [B]
      rw [Set.ncard_range_of_injective hinj]
      simp
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      have hadj : (completeBipartiteGraph (Fin t) (Fin t)).Adj (.inl i) (.inr j) := by
        simp [completeBipartiteGraph]
      have hc := hle hadj
      rw [comap_adj, compl_adj] at hc
      exact hc.2

/-- Maximum `t` such that `K_{t,t} ⊆ \overline{G'}`. -/
noncomputable def maxComplBipartite (G : SimpleGraph V) : ℕ :=
  sSup {t : ℕ | HasComplBipartite G t}

theorem maxComplBipartite_def (G : SimpleGraph V) :
    maxComplBipartite G = sSup {t : ℕ | HasComplBipartite G t} := rfl

theorem HasComplBipartite.two_mul_le [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasComplBipartite G t) : 2 * t ≤ nonIsolatedVerts G := by
  obtain ⟨A, B, hAV, hBV, hdisj, hAc, hBc, _⟩ := h
  have hunion : (A ∪ B).ncard = A.ncard + B.ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B)
  have hle : (A ∪ B).ncard ≤ nonIsolatedVerts G :=
    Set.ncard_le_ncard (Set.union_subset hAV hBV) (Set.toFinite _)
  omega

theorem bddAbove_hasComplBipartite [Finite V] (G : SimpleGraph V) :
    BddAbove {t : ℕ | HasComplBipartite G t} :=
  ⟨nonIsolatedVerts G, fun _ ht ↦ by have := ht.two_mul_le; omega⟩

theorem le_maxComplBipartite [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : HasComplBipartite G t) : t ≤ maxComplBipartite G :=
  le_csSup (bddAbove_hasComplBipartite G) h

theorem maxComplBipartite_le {G : SimpleGraph V} {b : ℕ}
    (hb : ∀ t, HasComplBipartite G t → t ≤ b) : maxComplBipartite G ≤ b :=
  csSup_le ⟨0, hasComplBipartite_zero G⟩ hb

theorem exists_hasComplBipartite_eq_maxComplBipartite [Finite V] (G : SimpleGraph V) :
    HasComplBipartite G (maxComplBipartite G) := by
  by_contra hnot
  have hle : maxComplBipartite G ≤ maxComplBipartite G - 1 := by
    refine maxComplBipartite_le fun t ht ↦ ?_
    have ht_le : t ≤ maxComplBipartite G := le_maxComplBipartite ht
    have ht_ne : t ≠ maxComplBipartite G := fun h ↦ hnot (h ▸ ht)
    omega
  have hz : maxComplBipartite G = 0 := by omega
  exact hnot (hz ▸ hasComplBipartite_zero G)

/-- Complement balanced-biclique characterization of `moc(G)`:
`moc(G) = v'(G) - max {t : K_{t,t} ⊆ \overline{G'}}`. -/
theorem moc_eq_sub_maxComplBipartite [Finite V] (G : SimpleGraph V) :
    moc G = nonIsolatedVerts G - maxComplBipartite G := by
  have hle : moc G ≤ nonIsolatedVerts G - maxComplBipartite G := by
    obtain ⟨A, B, hAV, hBV, hdisj, hAc, hBc, hno⟩ :=
      exists_hasComplBipartite_eq_maxComplBipartite G
    let S := nonIsolatedSet G \ B
    let T := nonIsolatedSet G \ A
    have hcov : IsTwoCliqueCover G S T := by
      rw [isTwoCliqueCover_iff]
      intro u v huv
      have hu : u ∈ nonIsolatedSet G := mem_nonIsolatedSet.mpr ⟨v, huv⟩
      have hv : v ∈ nonIsolatedSet G := mem_nonIsolatedSet.mpr ⟨u, huv.symm⟩
      by_cases hB : u ∈ B ∨ v ∈ B
      · refine Or.inr ⟨⟨hu, fun huA ↦ ?_⟩, ⟨hv, fun hvA ↦ ?_⟩⟩
        · rcases hB with huB | hvB
          · exact Set.disjoint_left.mp hdisj huA huB
          · exact hno u huA v hvB huv
        · rcases hB with huB | hvB
          · exact hno v hvA u huB huv.symm
          · exact Set.disjoint_left.mp hdisj hvA hvB
      · rw [not_or] at hB
        exact Or.inl ⟨⟨hu, hB.1⟩, ⟨hv, hB.2⟩⟩
    have hSc : S.ncard = nonIsolatedVerts G - maxComplBipartite G := by
      rw [Set.ncard_sdiff hBV (Set.toFinite _), hBc, nonIsolatedVerts_def]
    have hTc : T.ncard = nonIsolatedVerts G - maxComplBipartite G := by
      rw [Set.ncard_sdiff hAV (Set.toFinite _), hAc, nonIsolatedVerts_def]
    calc moc G ≤ max S.ncard T.ncard := moc_le_of_isTwoCliqueCover G hcov
      _ = nonIsolatedVerts G - maxComplBipartite G := by rw [hSc, hTc, max_self]
  have hge : nonIsolatedVerts G - maxComplBipartite G ≤ moc G := by
    obtain ⟨S, T, hSV, hTV, hcov, hSc, _⟩ := exists_twoCliqueCover_nonIsolated_eq_moc G
    have hST_univ : S ∪ T = nonIsolatedSet G := by
      refine Set.Subset.antisymm (Set.union_subset hSV hTV) ?_
      intro v hv
      obtain ⟨w, hvw⟩ := mem_nonIsolatedSet.mp hv
      rw [isTwoCliqueCover_iff] at hcov
      rcases hcov hvw with ⟨hvs, _⟩ | ⟨hvt, _⟩
      · exact Or.inl hvs
      · exact Or.inr hvt
    have hVS : (nonIsolatedSet G \ S).ncard = nonIsolatedVerts G - moc G := by
      rw [Set.ncard_sdiff hSV (Set.toFinite _), hSc, nonIsolatedVerts_def]
    have hST_diff_ge : nonIsolatedVerts G - moc G ≤ (S \ T).ncard := by
      have hV_diff : (nonIsolatedSet G \ T).ncard = (S \ T).ncard := by
        congr 1
        rw [← hST_univ]
        ext x
        simp only [Set.mem_sdiff, Set.mem_union]
        tauto
      rw [← hV_diff, Set.ncard_sdiff hTV (Set.toFinite _), nonIsolatedVerts_def]
      omega
    obtain ⟨A, hAS, hAc⟩ := Set.exists_subset_card_eq hST_diff_ge
    let B := nonIsolatedSet G \ S
    have hcompl : HasComplBipartite G (nonIsolatedVerts G - moc G) := by
      refine ⟨A, B, hAS.trans (Set.sdiff_subset.trans hSV), Set.sdiff_subset, ?_, hAc, hVS, ?_⟩
      · exact Set.disjoint_left.mpr fun a ha ⟨_, haS⟩ ↦ haS (hAS ha).1
      · intro a ha b hb hab
        rw [isTwoCliqueCover_iff] at hcov
        rcases hcov hab with ⟨_, hbS⟩ | ⟨haT, _⟩
        · exact hb.2 hbS
        · exact (hAS ha).2 haT
    have ht_le : nonIsolatedVerts G - moc G ≤ maxComplBipartite G := le_maxComplBipartite hcompl
    omega
  exact le_antisymm hle hge

end MocEquivalences

/-! ### General upper bound `gl(G) ≤ moc(G)` -/

section UpperBound

variable {V : Type*}

/-- Deleting isolated vertices does not change the glove number (`gl(G) = gl(G')`). -/
theorem gloveNumber_induce_nonIsolated [Finite V] (G : SimpleGraph V) :
    gloveNumber (nonIsolatedGraph G) = gloveNumber G := by
  refine le_antisymm (gloveNumber_le_of_embedding (SimpleGraph.Embedding.induce _)) ?_
  obtain ⟨l', hs', hc', hcost'⟩ :=
    exists_clean_handshakeSeq_cost_eq_gloveNumber (nonIsolatedGraph G)
  let l := mapHandshakeList Subtype.val id l' (Set.injOn_id _)
  have hs : IsHandshakeSeq G l := by
    constructor
    · rw [mapHandshakeList_length, hs'.1, edgeSet_nonIsolatedGraph_ncard]
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      have hu : u ∈ nonIsolatedSet G := mem_nonIsolatedSet.mpr ⟨v, he⟩
      have hv : v ∈ nonIsolatedSet G := mem_nonIsolatedSet.mpr ⟨u, he.symm⟩
      have he' : s(⟨u, hu⟩, ⟨v, hv⟩) ∈ (nonIsolatedGraph G).edgeSet := by
        rw [mem_edgeSet]
        exact he
      obtain ⟨h, hh, hhe⟩ := hs'.2 _ he'
      refine ⟨h.mapOn Subtype.val id _, mem_mapHandshakeList_iff.mpr ⟨h, hh, rfl⟩, ?_⟩
      rw [Handshake.mapOn_edge, hhe]
      rfl
  have hclean : IsClean l :=
    isCleanFrom_mapHandshakeList Subtype.val id (Set.injOn_id _) Set.Subset.rfl
      (fun _ _ ↦ by simp) hc'
  calc gloveNumber G ≤ cost l := gloveNumber_le_cost hs hclean
    _ = cost l' := cost_mapHandshakeList Subtype.val id l' (Set.injOn_id _)
    _ = gloveNumber (nonIsolatedGraph G) := hcost'

private lemma isCleanFrom_and_subset_of_forall {V G : Type*}
    (own : GloveSide G → Set V) {t : ContamState V G} (ht : ∀ c, t c ⊆ own c)
    {l : List (Handshake V G)}
    (hl : ∀ h ∈ l, ∃ x a b hab y, h = .double x a b hab y ∧
      own a = {x} ∧ own b = {y} ∧ own a.flip = own b.flip) :
    IsCleanFrom t l ∧ ∀ c, contamAfter t l c ⊆ own c := by
  induction l generalizing t with
  | nil => exact ⟨trivial, ht⟩
  | cons h hs ih =>
    obtain ⟨x, a, b, hab, y, rfl, ha, hb, hflip⟩ := hl h List.mem_cons_self
    have hstep : stepIsClean t (.double x a b hab y) := by
      rw [stepIsClean_double]
      exact ⟨(ht a).trans (by rw [ha]), (ht b).trans (by rw [hb])⟩
    have ht' : ∀ c, stepContam t (.double x a b hab y) c ⊆ own c := by
      intro c
      by_cases hca : c = a
      · subst hca; rw [stepContam_double_left, ha]
        exact Set.union_subset ((ht c).trans (by rw [ha])) Set.Subset.rfl
      · by_cases hcb : c = b
        · subst hcb; rw [stepContam_double_right, hb]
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

private lemma nodup_map_of_injective_on_univ {α β : Type*} [Fintype α]
    (f : α → β) (hf : Function.Injective f) :
    ((Finset.univ : Finset α).toList.map f).Nodup :=
  (Finset.nodup_toList _).map hf

/-- Upper bound on the model graph `K_s ∨ 2 K_t`: `gl(K_s ∨ 2 K_t) ≤ s + t`. -/
theorem gloveNumber_twoCliqueJoin_le (s t : ℕ) :
    gloveNumber (twoCliqueJoin s t) ≤ s + t := by
  classical
  let V := Fin s ⊕ (Fin t ⊕ Fin t)
  let G := Fin s ⊕ Fin t
  let l1 : List (Handshake V G) :=
    (Finset.univ : Finset {p : Fin s × Fin s // p.1 < p.2}).toList.map fun p ↦
      .double (.inl p.1.1) (.pos (.inl p.1.1)) (.pos (.inl p.1.2))
        (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_injective.ne p.2.ne)
        (.inl p.1.2)
  let l2 : List (Handshake V G) :=
    (Finset.univ : Finset (Fin s × Fin t)).toList.map fun p ↦
      .double (.inl p.1) (.pos (.inl p.1)) (.pos (.inr p.2))
        (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr)
        (.inr (.inl p.2))
  let l3 : List (Handshake V G) :=
    (Finset.univ : Finset {p : Fin t × Fin t // p.1 < p.2}).toList.map fun p ↦
      .double (.inr (.inl p.1.1)) (.pos (.inr p.1.1)) (.pos (.inr p.1.2))
        (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inr_injective.ne p.2.ne)
        (.inr (.inl p.1.2))
  let l4 : List (Handshake V G) :=
    (Finset.univ : Finset (Fin s × Fin t)).toList.map fun p ↦
      .double (.inl p.1) (.pos (.inl p.1)) (.neg (.inr p.2))
        (by rw [GloveSide.pos_glove, GloveSide.neg_glove]; exact Sum.inl_ne_inr)
        (.inr (.inr p.2))
  let l5 : List (Handshake V G) :=
    (Finset.univ : Finset {p : Fin t × Fin t // p.1 < p.2}).toList.map fun p ↦
      .double (.inr (.inr p.1.1)) (.neg (.inr p.1.1)) (.neg (.inr p.1.2))
        (by rw [GloveSide.neg_glove, GloveSide.neg_glove]; exact Sum.inr_injective.ne p.2.ne)
        (.inr (.inr p.1.2))
  let l123 : List (Handshake V G) := l1 ++ l2 ++ l3
  let l45 : List (Handshake V G) := l4 ++ l5
  let l : List (Handshake V G) := l123 ++ l45
  let own1 : GloveSide G → Set V
    | ⟨.inl i, .pos⟩ => {.inl i}
    | ⟨.inl _, .neg⟩ => ∅
    | ⟨.inr j, .pos⟩ => {.inr (.inl j)}
    | ⟨.inr _, .neg⟩ => ∅
  let own2 : GloveSide G → Set V
    | ⟨.inl i, .pos⟩ => {.inl i}
    | ⟨.inl _, .neg⟩ => Set.range (fun k : Fin t ↦ .inr (.inl k))
    | ⟨.inr _, .pos⟩ => Set.range (fun k : Fin t ↦ .inr (.inl k))
    | ⟨.inr j, .neg⟩ => {.inr (.inr j)}
  have h123 : IsCleanFrom (fun _ ↦ (∅ : Set V)) l123 ∧
      ∀ c, contamAfter (fun _ ↦ (∅ : Set V)) l123 c ⊆ own1 c := by
    refine isCleanFrom_and_subset_of_forall own1 (fun _ ↦ Set.empty_subset _) ?_
    intro h hh
    simp only [l123, l1, l2, l3, List.mem_append, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at hh
    rcases hh with (⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩
    · exact ⟨.inl p.1.1, .pos (.inl p.1.1), .pos (.inl p.1.2), _, .inl p.1.2, rfl,
        rfl, rfl, rfl⟩
    · exact ⟨.inl p.1, .pos (.inl p.1), .pos (.inr p.2), _, .inr (.inl p.2), rfl,
        rfl, rfl, rfl⟩
    · exact ⟨.inr (.inl p.1.1), .pos (.inr p.1.1), .pos (.inr p.1.2), _, .inr (.inl p.1.2), rfl,
        rfl, rfl, rfl⟩
  have h45 : IsCleanFrom (contamAfter (fun _ ↦ (∅ : Set V)) l123) l45 := by
    have ht : ∀ c, contamAfter (fun _ ↦ (∅ : Set V)) l123 c ⊆ own2 c := by
      intro c
      refine (h123.2 c).trans ?_
      rcases c with ⟨i | j, s | s⟩ <;> simp [own1, own2]
    refine (isCleanFrom_and_subset_of_forall own2 ht ?_).1
    intro h hh
    simp only [l45, l4, l5, List.mem_append, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at hh
    rcases hh with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨.inl p.1, .pos (.inl p.1), .neg (.inr p.2), _, .inr (.inr p.2), rfl,
        rfl, rfl, rfl⟩
    · exact ⟨.inr (.inr p.1.1), .neg (.inr p.1.1), .neg (.inr p.1.2), _, .inr (.inr p.1.2), rfl,
        rfl, rfl, rfl⟩
  have hclean : IsClean l := by
    rw [isClean_def]
    exact (isCleanFrom_append _ l123 l45).mpr ⟨h123.1, h45⟩
  have hnodup : (l.map Handshake.edge).Nodup := by
    have hnd1 : (l1.map Handshake.edge).Nodup := by
      dsimp only [l1]
      rw [List.map_map]
      exact nodup_map_of_injective_on_univ _ fun p q heq ↦ by
        dsimp at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inl.inj h2))
        · have hp := p.2; have hq := q.2
          have ha := Sum.inl.inj h1; have hb := Sum.inl.inj h2
          omega
    have hnd2 : (l2.map Handshake.edge).Nodup := by
      dsimp only [l2]
      rw [List.map_map]
      exact nodup_map_of_injective_on_univ _ fun p q heq ↦ by
        dsimp at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inl.inj (Sum.inr.inj h2))
        · cases h1
    have hnd3 : (l3.map Handshake.edge).Nodup := by
      dsimp only [l3]
      rw [List.map_map]
      exact nodup_map_of_injective_on_univ _ fun p q heq ↦ by
        dsimp at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (Prod.ext (Sum.inl.inj (Sum.inr.inj h1))
            (Sum.inl.inj (Sum.inr.inj h2)))
        · have hp := p.2; have hq := q.2
          have ha := Sum.inl.inj (Sum.inr.inj h1)
          have hb := Sum.inl.inj (Sum.inr.inj h2)
          omega
    have hnd4 : (l4.map Handshake.edge).Nodup := by
      dsimp only [l4]
      rw [List.map_map]
      exact nodup_map_of_injective_on_univ _ fun p q heq ↦ by
        dsimp at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj (Sum.inr.inj h2))
        · cases h1
    have hnd5 : (l5.map Handshake.edge).Nodup := by
      dsimp only [l5]
      rw [List.map_map]
      exact nodup_map_of_injective_on_univ _ fun p q heq ↦ by
        dsimp at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (Prod.ext (Sum.inr.inj (Sum.inr.inj h1))
            (Sum.inr.inj (Sum.inr.inj h2)))
        · have hp := p.2; have hq := q.2
          have ha := Sum.inr.inj (Sum.inr.inj h1)
          have hb := Sum.inr.inj (Sum.inr.inj h2)
          omega
    have he1 : ∀ e ∈ l1.map Handshake.edge, ∃ a b, e = s(.inl a, .inl b) := by
      intro e he
      rw [List.mem_map] at he; rcases he with ⟨h, hh, rfl⟩
      rw [List.mem_map] at hh; rcases hh with ⟨p, _, rfl⟩
      exact ⟨p.1.1, p.1.2, rfl⟩
    have he2 : ∀ e ∈ l2.map Handshake.edge, ∃ a b, e = s(.inl a, .inr (.inl b)) := by
      intro e he
      rw [List.mem_map] at he; rcases he with ⟨h, hh, rfl⟩
      rw [List.mem_map] at hh; rcases hh with ⟨p, _, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
    have he3 : ∀ e ∈ l3.map Handshake.edge, ∃ a b, e = s(.inr (.inl a), .inr (.inl b)) := by
      intro e he
      rw [List.mem_map] at he; rcases he with ⟨h, hh, rfl⟩
      rw [List.mem_map] at hh; rcases hh with ⟨p, _, rfl⟩
      exact ⟨p.1.1, p.1.2, rfl⟩
    have he4 : ∀ e ∈ l4.map Handshake.edge, ∃ a b, e = s(.inl a, .inr (.inr b)) := by
      intro e he
      rw [List.mem_map] at he; rcases he with ⟨h, hh, rfl⟩
      rw [List.mem_map] at hh; rcases hh with ⟨p, _, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
    have he5 : ∀ e ∈ l5.map Handshake.edge, ∃ a b, e = s(.inr (.inr a), .inr (.inr b)) := by
      intro e he
      rw [List.mem_map] at he; rcases he with ⟨h, hh, rfl⟩
      rw [List.mem_map] at hh; rcases hh with ⟨p, _, rfl⟩
      exact ⟨p.1.1, p.1.2, rfl⟩
    have h12 : ((l1 ++ l2).map Handshake.edge).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hnd1, hnd2, ?_⟩
      intro e₁ h1 e₂ h2 heq
      obtain ⟨a₁, b₁, rfl⟩ := he1 e₁ h1
      obtain ⟨a₂, b₂, rfl⟩ := he2 e₂ h2
      rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
      · cases hb
      · cases ha
    have h123_nd : (l123.map Handshake.edge).Nodup := by
      rw [show l123 = (l1 ++ l2) ++ l3 from rfl, List.map_append, List.nodup_append]
      refine ⟨h12, hnd3, ?_⟩
      intro e₁ h1 e₃ h3 heq
      obtain ⟨a₃, b₃, rfl⟩ := he3 e₃ h3
      rw [List.map_append, List.mem_append] at h1
      rcases h1 with h1' | h2'
      · obtain ⟨a₁, b₁, rfl⟩ := he1 e₁ h1'
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha
      · obtain ⟨a₂, b₂, rfl⟩ := he2 e₁ h2'
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha
    have h45_nd : (l45.map Handshake.edge).Nodup := by
      rw [show l45 = l4 ++ l5 from rfl, List.map_append, List.nodup_append]
      refine ⟨hnd4, hnd5, ?_⟩
      intro e₄ h4 e₅ h5 heq
      obtain ⟨a₄, b₄, rfl⟩ := he4 e₄ h4
      obtain ⟨a₅, b₅, rfl⟩ := he5 e₅ h5
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha
    rw [show l = l123 ++ l45 from rfl, List.map_append, List.nodup_append]
    refine ⟨h123_nd, h45_nd, ?_⟩
    intro e₁ h123m e₂ h45m heq
    simp only [l123, l45, List.map_append, List.mem_append] at h123m h45m
    rcases h123m with (h1m | h2m) | h3m <;> rcases h45m with h4m | h5m
    · obtain ⟨a, b, rfl⟩ := he1 e₁ h1m; obtain ⟨c, d, rfl⟩ := he4 e₂ h4m
      rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
      · cases hb
      · cases ha
    · obtain ⟨a, b, rfl⟩ := he1 e₁ h1m; obtain ⟨c, d, rfl⟩ := he5 e₂ h5m
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha
    · obtain ⟨a, b, rfl⟩ := he2 e₁ h2m; obtain ⟨c, d, rfl⟩ := he4 e₂ h4m
      rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
      · cases Sum.inr.inj hb
      · cases ha
    · obtain ⟨a, b, rfl⟩ := he2 e₁ h2m; obtain ⟨c, d, rfl⟩ := he5 e₂ h5m
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases ha
    · obtain ⟨a, b, rfl⟩ := he3 e₁ h3m; obtain ⟨c, d, rfl⟩ := he4 e₂ h4m
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · cases ha
      · cases hb
    · obtain ⟨a, b, rfl⟩ := he3 e₁ h3m; obtain ⟨c, d, rfl⟩ := he5 e₂ h5m
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> cases Sum.inr.inj ha
  have hcov : ∀ e ∈ (twoCliqueJoin s t).edgeSet, ∃ h ∈ l, h.edge = e := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he
    rcases u with i | (i | i) <;> rcases v with j | (j | j)
    · have hij : i ≠ j := twoCliqueJoin_adj_inl.mp he
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨.double (.inl i) (.pos (.inl i)) (.pos (.inl j))
            (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_injective.ne hlt.ne)
            (.inl j), ?_, rfl⟩
        simp only [l, l123, l1, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact Or.inl (Or.inl (Or.inl ⟨⟨(i, j), hlt⟩, rfl⟩))
      · refine ⟨.double (.inl j) (.pos (.inl j)) (.pos (.inl i))
            (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_injective.ne hgt.ne)
            (.inl i), ?_, Sym2.eq_swap⟩
        simp only [l, l123, l1, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact Or.inl (Or.inl (Or.inl ⟨⟨(j, i), hgt⟩, rfl⟩))
    · refine ⟨.double (.inl i) (.pos (.inl i)) (.pos (.inr j))
          (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr)
          (.inr (.inl j)), ?_, rfl⟩
      simp only [l, l123, l2, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and]
      exact Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩))
    · refine ⟨.double (.inl i) (.pos (.inl i)) (.neg (.inr j))
          (by rw [GloveSide.pos_glove, GloveSide.neg_glove]; exact Sum.inl_ne_inr)
          (.inr (.inr j)), ?_, rfl⟩
      simp only [l, l45, l4, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and]
      exact Or.inr (Or.inl ⟨(i, j), rfl⟩)
    · refine ⟨.double (.inl j) (.pos (.inl j)) (.pos (.inr i))
          (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inl_ne_inr)
          (.inr (.inl i)), ?_, Sym2.eq_swap⟩
      simp only [l, l123, l2, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and]
      exact Or.inl (Or.inl (Or.inr ⟨(j, i), rfl⟩))
    · have hij : i ≠ j := twoCliqueJoin_adj_inr_inl_inr_inl.mp he
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨.double (.inr (.inl i)) (.pos (.inr i)) (.pos (.inr j))
            (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inr_injective.ne hlt.ne)
            (.inr (.inl j)), ?_, rfl⟩
        simp only [l, l123, l3, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact Or.inl (Or.inr ⟨⟨(i, j), hlt⟩, rfl⟩)
      · refine ⟨.double (.inr (.inl j)) (.pos (.inr j)) (.pos (.inr i))
            (by rw [GloveSide.pos_glove, GloveSide.pos_glove]; exact Sum.inr_injective.ne hgt.ne)
            (.inr (.inl i)), ?_, Sym2.eq_swap⟩
        simp only [l, l123, l3, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact Or.inl (Or.inr ⟨⟨(j, i), hgt⟩, rfl⟩)
    · exact (not_twoCliqueJoin_adj_inr_inl_inr_inr i j he).elim
    · refine ⟨.double (.inl j) (.pos (.inl j)) (.neg (.inr i))
          (by rw [GloveSide.pos_glove, GloveSide.neg_glove]; exact Sum.inl_ne_inr)
          (.inr (.inr i)), ?_, Sym2.eq_swap⟩
      simp only [l, l45, l4, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and]
      exact Or.inr (Or.inl ⟨(j, i), rfl⟩)
    · exact (not_twoCliqueJoin_adj_inr_inr_inr_inl i j he).elim
    · have hij : i ≠ j := twoCliqueJoin_adj_inr_inr_inr_inr.mp he
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨.double (.inr (.inr i)) (.neg (.inr i)) (.neg (.inr j))
            (by rw [GloveSide.neg_glove, GloveSide.neg_glove]; exact Sum.inr_injective.ne hlt.ne)
            (.inr (.inr j)), ?_, rfl⟩
        simp only [l, l45, l5, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact Or.inr (Or.inr ⟨⟨(i, j), hlt⟩, rfl⟩)
      · refine ⟨.double (.inr (.inr j)) (.neg (.inr j)) (.neg (.inr i))
            (by rw [GloveSide.neg_glove, GloveSide.neg_glove]; exact Sum.inr_injective.ne hgt.ne)
            (.inr (.inr i)), ?_, Sym2.eq_swap⟩
        simp only [l, l45, l5, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
          true_and]
        exact Or.inr (Or.inr ⟨⟨(j, i), hgt⟩, rfl⟩)
  have hmem_edge : ∀ h ∈ l, h.edge ∈ (twoCliqueJoin s t).edgeSet := by
    intro h hh
    simp only [l, l123, l45, l1, l2, l3, l4, l5, List.mem_append, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and] at hh
    rcases hh with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · rw [Handshake.edge_double, mem_edgeSet, twoCliqueJoin_adj_inl]; exact p.2.ne
    · change s(Sum.inl p.1, Sum.inr (Sum.inl p.2)) ∈ (twoCliqueJoin s t).edgeSet
      rw [mem_edgeSet]; exact twoCliqueJoin_adj_inl_inr _ _
    · rw [Handshake.edge_double, mem_edgeSet, twoCliqueJoin_adj_inr_inl_inr_inl]; exact p.2.ne
    · change s(Sum.inl p.1, Sum.inr (Sum.inr p.2)) ∈ (twoCliqueJoin s t).edgeSet
      rw [mem_edgeSet]; exact twoCliqueJoin_adj_inl_inr _ _
    · rw [Handshake.edge_double, mem_edgeSet, twoCliqueJoin_adj_inr_inr_inr_inr]; exact p.2.ne
  have hset : (l.map Handshake.edge).toFinset = (twoCliqueJoin s t).edgeSet.toFinite.toFinset := by
    ext e
    simp only [List.mem_toFinset, List.mem_map, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨h, hh, heq⟩ ↦ heq ▸ hmem_edge h hh, hcov e⟩
  have hlen : l.length = (twoCliqueJoin s t).edgeSet.ncard := by
    rw [← List.length_map Handshake.edge, ← List.toFinset_card_of_nodup hnodup, hset,
      ← Set.ncard_eq_toFinset_card]
  have hs : IsHandshakeSeq (twoCliqueJoin s t) l := ⟨hlen, hcov⟩
  calc gloveNumber (twoCliqueJoin s t) ≤ cost l := gloveNumber_le_cost hs hclean
    _ ≤ Fintype.card G := cost_le_fintype_card
    _ = s + t := by simp [G]

/-- For every finite simple graph `G`, `gl(G) ≤ moc(G)`. -/
theorem gloveNumber_le_moc [Finite V] (G : SimpleGraph V) :
    gloveNumber G ≤ moc G := by
  classical
  have : Fintype (nonIsolatedSet G) := Fintype.ofFinite _
  let p₀ := Fintype.card (nonIsolatedSet G)
  let φ₀ : nonIsolatedSet G ↪ Fin p₀ ⊕ (Fin 0 ⊕ Fin 0) :=
    (Fintype.equivFin (nonIsolatedSet G)).toEmbedding.trans Function.Embedding.inl
  have hne : {n : ℕ | ∃ p q : ℕ, p + q = n ∧
      ∃ φ : nonIsolatedSet G ↪ Fin p ⊕ (Fin q ⊕ Fin q),
        nonIsolatedGraph G ≤ (twoCliqueJoin p q).comap φ}.Nonempty := by
    refine ⟨p₀, p₀, 0, add_zero p₀, φ₀, fun u v huv ↦ ?_⟩
    rw [comap_adj]
    exact twoCliqueJoin_adj_inl.mpr (by simpa [φ₀] using huv.ne)
  obtain ⟨s, t, hst, φ, hle⟩ := (moc_eq_sInf_twoCliqueJoin G) ▸ Nat.sInf_mem hne
  let emb : (twoCliqueJoin s t).comap φ ↪g twoCliqueJoin s t :=
    ⟨φ, fun {u v} ↦ Iff.rfl⟩
  calc gloveNumber G = gloveNumber (nonIsolatedGraph G) :=
      (gloveNumber_induce_nonIsolated G).symm
    _ ≤ gloveNumber ((twoCliqueJoin s t).comap φ) := gloveNumber_mono hle
    _ ≤ gloveNumber (twoCliqueJoin s t) := gloveNumber_le_of_embedding emb
    _ ≤ s + t := gloveNumber_twoCliqueJoin_le s t
    _ = moc G := hst

end UpperBound

/-! ### `moc`-stability of graph sequences -/

section MocStable

/-- A sequence `G` of finite graphs is `moc`-stable if for every `ε > 0` there exists `δ > 0`
such that, for every linear edge-deletion constant `K ≥ 0`, there exists an additive constant `M`
with the property that for every `n`, every graph `H` obtained from `G n` by deleting at most
`δ * |V(G n)|` vertices (leaving `S ⊆ V n`) and at most `K * |V(G n)|` edges from `(G n)[S]`
satisfies `moc(H) ≥ moc(G n) - ε * |V(G n)| - M`. -/
def IsMocStable {V : ℕ → Type*} (G : ∀ n : ℕ, SimpleGraph (V n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ K : ℝ, 0 ≤ K → ∃ M : ℝ, ∀ (n : ℕ) (S : Set (V n)) (H : SimpleGraph S),
      (Sᶜ.ncard : ℝ) ≤ δ * (Nat.card (V n) : ℝ) →
      H ≤ (G n).induce S →
      ((((G n).induce S).edgeSet \ H.edgeSet).ncard : ℝ) ≤ K * (Nat.card (V n) : ℝ) →
      (moc (G n) : ℝ) - ε * (Nat.card (V n) : ℝ) - M ≤ (moc H : ℝ)

theorem isMocStable_def {V : ℕ → Type*} (G : ∀ n : ℕ, SimpleGraph (V n)) :
    IsMocStable G =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ K : ℝ, 0 ≤ K → ∃ M : ℝ, ∀ (n : ℕ) (S : Set (V n)) (H : SimpleGraph S),
          (Sᶜ.ncard : ℝ) ≤ δ * (Nat.card (V n) : ℝ) →
          H ≤ (G n).induce S →
          ((((G n).induce S).edgeSet \ H.edgeSet).ncard : ℝ) ≤ K * (Nat.card (V n) : ℝ) →
          (moc (G n) : ℝ) - ε * (Nat.card (V n) : ℝ) - M ≤ (moc H : ℝ)) := rfl

@[simp] theorem isMocStable_iff {V : ℕ → Type*} {G : ∀ n : ℕ, SimpleGraph (V n)} :
    IsMocStable G ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ K : ℝ, 0 ≤ K → ∃ M : ℝ, ∀ (n : ℕ) (S : Set (V n)) (H : SimpleGraph S),
          (Sᶜ.ncard : ℝ) ≤ δ * (Nat.card (V n) : ℝ) →
          H ≤ (G n).induce S →
          ((((G n).induce S).edgeSet \ H.edgeSet).ncard : ℝ) ≤ K * (Nat.card (V n) : ℝ) →
          (moc (G n) : ℝ) - ε * (Nat.card (V n) : ℝ) - M ≤ (moc H : ℝ) := Iff.rfl

end MocStable

end Papers.arxiv_2610_17602
