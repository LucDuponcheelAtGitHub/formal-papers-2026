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
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2610_17602.Handshake

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Glove Number, Basic Bounds, and Small Witnesses

This module develops handshake sequences for finite simple graphs, the glove number `gl(H)`,
monotonicity, isomorphism invariance, the lower bound `⌈|V|/2⌉ ≤ gl(H)` for graphs without
isolated vertices, and the explicit `K_{2,2}` and `K_{1,3}` clean handshake sequences from Byrne,
Sherwood, and Wilmarth (*Clean handshake sequences*, `arXiv:2610.17602v2`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2610.17602».usedGloves`, `Papers.«arxiv-2610.17602».cost`,
  `Papers.«arxiv-2610.17602».IsHandshakeSeq`, `Papers.«arxiv-2610.17602».gloveNumber`: used-glove
  sets, glove cost, handshake sequences covering a graph `H`, and the glove number `gl(H)`.
- `Papers.«arxiv-2610.17602».gloveNumber_mono`,
  `Papers.«arxiv-2610.17602».gloveNumber_le_of_embedding`,
  `Papers.«arxiv-2610.17602».Iso.gloveNumber_eq`: subgraph monotonicity, embedding monotonicity,
  and graph-isomorphism invariance of `gl(H)`.
- `Papers.«arxiv-2610.17602».ceil_half_card_le_gloveNumber`: lower bound `⌈|V(H)|/2⌉ ≤ gl(H)`
  when `H` has no isolated vertices.
- `Papers.«arxiv-2610.17602».k22Witness`, `Papers.«arxiv-2610.17602».k22Witness_trace`,
  `Papers.«arxiv-2610.17602».gloveNumber_completeBipartite_two_two`,
  `Papers.«arxiv-2610.17602».gloveNumber_completeBipartite_one_three`: explicit `K_{2,2}`
  witness (`gl(K_{2,2}) = 2`) and `K_{1,3}` witness (`gl(K_{1,3}) = 2`).

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, `\label{glove number}`): `usedGloves`, `cost`,
  `IsHandshakeSeq`, `gloveNumber`.
- `revised.tex` (Example & Figure `\label{Figure}`, lines 135–140, 198–212): `k22Witness`,
  `k22Witness_trace`, `gloveNumber_completeBipartite_two_two`.
- `revised.tex` (Historical remark, line 222): `gloveNumber_completeBipartite_one_three`.
- `revised.tex` (Sections 1.2 & 3.5, lines 273, 517–519): `ceil_half_card_le_gloveNumber`.

## Formalization notes

- None in this module (see `Handshake.lean` for `Handshake.double` glove-distinctness).
-/

@[expose] public section

namespace Papers.arxiv_2610_17602

open SimpleGraph

/-! ### Glove mapping on handshake lists -/

namespace Handshake

variable {V W G H : Type*}

/-- Map a handshake along `fv : V → W` and a function `fg : G → H` injective on
`h.usedGloves`. -/
def mapOn (fv : V → W) (fg : G → H) :
    ∀ h : Handshake V G, Set.InjOn fg h.usedGloves → Handshake W H
  | single x a y, _ => single (fv x) (a.map fg) (fv y)
  | double x a b hab y, hfg =>
      double (fv x) (a.map fg) (b.map fg)
        (fun heq ↦ hab (hfg (by simp) (by simp) heq)) (fv y)

@[simp] theorem mapOn_lhs (fv : V → W) (fg : G → H) (h : Handshake V G)
    (hfg : Set.InjOn fg h.usedGloves) : (h.mapOn fv fg hfg).lhs = fv h.lhs := by
  cases h <;> rfl

@[simp] theorem mapOn_rhs (fv : V → W) (fg : G → H) (h : Handshake V G)
    (hfg : Set.InjOn fg h.usedGloves) : (h.mapOn fv fg hfg).rhs = fv h.rhs := by
  cases h <;> rfl

@[simp] theorem mapOn_edge (fv : V → W) (fg : G → H) (h : Handshake V G)
    (hfg : Set.InjOn fg h.usedGloves) : (h.mapOn fv fg hfg).edge = Sym2.map fv h.edge := by
  cases h <;> rfl

@[simp] theorem usedGloves_mapOn (fv : V → W) (fg : G → H) (h : Handshake V G)
    (hfg : Set.InjOn fg h.usedGloves) : (h.mapOn fv fg hfg).usedGloves = fg '' h.usedGloves := by
  cases h <;> simp [usedGloves, mapOn]

end Handshake

/-! ### Handshake sequences for a simple graph and glove number -/

section GloveNumber

variable {V W G G' : Type*}

/-- Set of physical gloves used across a handshake list `l`. -/
def usedGloves (l : List (Handshake V G)) : Set G :=
  ⋃ h ∈ l, h.usedGloves

@[simp] theorem mem_usedGloves {l : List (Handshake V G)} {g : G} :
    g ∈ usedGloves l ↔ ∃ h ∈ l, g ∈ h.usedGloves := by
  simp [usedGloves]

@[simp] theorem usedGloves_nil : usedGloves ([] : List (Handshake V G)) = ∅ := by
  simp [usedGloves]

@[simp] theorem usedGloves_cons (h : Handshake V G) (hs : List (Handshake V G)) :
    usedGloves (h :: hs) = h.usedGloves ∪ usedGloves hs := by
  simp [usedGloves]

@[simp] theorem usedGloves_append (l₁ l₂ : List (Handshake V G)) :
    usedGloves (l₁ ++ l₂) = usedGloves l₁ ∪ usedGloves l₂ := by
  ext g
  simp only [mem_usedGloves, List.mem_append, Set.mem_union]
  exact ⟨fun ⟨h, hh, hg⟩ ↦ hh.elim (fun h1 ↦ Or.inl ⟨h, h1, hg⟩) (fun h2 ↦ Or.inr ⟨h, h2, hg⟩),
    fun h ↦ h.elim (fun ⟨k, hk, hg⟩ ↦ ⟨k, Or.inl hk, hg⟩) (fun ⟨k, hk, hg⟩ ↦ ⟨k, Or.inr hk, hg⟩)⟩

theorem usedGloves_finite (l : List (Handshake V G)) : (usedGloves l).Finite := by
  induction l with
  | nil => simp
  | cons h hs ih => exact (usedGloves_cons h hs) ▸ (h.usedGloves_finite.union ih)

theorem usedGloves_sublist {l₁ l₂ : List (Handshake V G)} (hsub : l₁.Sublist l₂) :
    usedGloves l₁ ⊆ usedGloves l₂ := by
  intro g hg
  rw [mem_usedGloves] at hg ⊢
  rcases hg with ⟨h, hh, hgu⟩
  exact ⟨h, hsub.mem hh, hgu⟩

/-- Map a handshake list along `fv : V → W` and a function `fg : G → G'` injective on
`usedGloves l`. -/
def mapHandshakeList (fv : V → W) (fg : G → G') :
    (l : List (Handshake V G)) → Set.InjOn fg (usedGloves l) → List (Handshake W G')
  | [], _ => []
  | h :: hs, hinj =>
      h.mapOn fv fg (hinj.mono (by simp)) ::
        mapHandshakeList fv fg hs (hinj.mono (by simp))

@[simp] theorem mapHandshakeList_length (fv : V → W) (fg : G → G')
    (l : List (Handshake V G)) (hinj : Set.InjOn fg (usedGloves l)) :
    (mapHandshakeList fv fg l hinj).length = l.length := by
  induction l with
  | nil => rfl
  | cons h hs ih => simp [mapHandshakeList, ih]

theorem mem_mapHandshakeList_iff {fv : V → W} {fg : G → G'}
    {l : List (Handshake V G)} {hinj : Set.InjOn fg (usedGloves l)} {h' : Handshake W G'} :
    h' ∈ mapHandshakeList fv fg l hinj ↔
      ∃ (h : Handshake V G) (hh : h ∈ l),
        h' = h.mapOn fv fg (hinj.mono (fun _ hg ↦ mem_usedGloves.mpr ⟨h, hh, hg⟩)) := by
  induction l with
  | nil => simp [mapHandshakeList]
  | cons h hs ih =>
    simp only [mapHandshakeList, List.mem_cons]
    constructor
    · rintro (rfl | hmem)
      · exact ⟨h, Or.inl rfl, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := ih.mp hmem
        exact ⟨k, Or.inr hk, rfl⟩
    · rintro ⟨k, rfl | hk, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr ⟨k, hk, rfl⟩)

theorem usedGloves_mapHandshakeList (fv : V → W) (fg : G → G')
    (l : List (Handshake V G)) (hinj : Set.InjOn fg (usedGloves l)) :
    usedGloves (mapHandshakeList fv fg l hinj) = fg '' usedGloves l := by
  induction l with
  | nil => simp [mapHandshakeList]
  | cons h hs ih =>
    simp [mapHandshakeList, Handshake.usedGloves_mapOn, ih, Set.image_union]

theorem isCleanFrom_mapHandshakeList (fv : V → W) (fg : G → G')
    {U : Set G} (hU : Set.InjOn fg U)
    {l : List (Handshake V G)} (hlU : usedGloves l ⊆ U)
    {t : ContamState V G} {t' : ContamState W G'}
    (ht : ∀ c : GloveSide G, c.glove ∈ U → t' (c.map fg) = fv '' t c)
    (hc : IsCleanFrom t l) :
    IsCleanFrom t' (mapHandshakeList fv fg l (hU.mono hlU)) := by
  induction l generalizing t t' with
  | nil => simp [mapHandshakeList]
  | cons h hs ih =>
    have hhU : h.usedGloves ⊆ U := (by simp : h.usedGloves ⊆ usedGloves (h :: hs)).trans hlU
    have hhsU : usedGloves hs ⊆ U := (by simp : usedGloves hs ⊆ usedGloves (h :: hs)).trans hlU
    simp only [mapHandshakeList, isCleanFrom_cons]
    have hstep : stepIsClean t' (h.mapOn fv fg (hU.mono hhU)) := by
      cases h with
      | single x a y =>
        have haU : a.glove ∈ U := hhU (by simp)
        have hafU : a.flip.glove ∈ U := by simpa using haU
        simp only [Handshake.mapOn, stepIsClean_single, ← GloveSide.map_flip,
          ht a haU, ht a.flip hafU]
        exact ⟨Set.image_subset_iff.mpr fun v hv ↦
            Set.mem_singleton_iff.mpr (congrArg fv (Set.mem_singleton_iff.mp (hc.1.1 hv))),
          Set.image_subset_iff.mpr fun v hv ↦
            Set.mem_singleton_iff.mpr (congrArg fv (Set.mem_singleton_iff.mp (hc.1.2 hv)))⟩
      | double x a b hab y =>
        have haU : a.glove ∈ U := hhU (by simp)
        have hbU : b.glove ∈ U := hhU (by simp)
        simp only [Handshake.mapOn, stepIsClean_double, ht a haU, ht b hbU]
        exact ⟨Set.image_subset_iff.mpr fun v hv ↦
            Set.mem_singleton_iff.mpr (congrArg fv (Set.mem_singleton_iff.mp (hc.1.1 hv))),
          Set.image_subset_iff.mpr fun v hv ↦
            Set.mem_singleton_iff.mpr (congrArg fv (Set.mem_singleton_iff.mp (hc.1.2 hv)))⟩
    refine ⟨hstep, ih hhsU (fun c hcU ↦ ?_) hc.2⟩
    cases h with
    | single x a y =>
      by_cases hca : c = a
      · subst hca
        simp [Handshake.mapOn, ht c hcU]
      · by_cases hcaf : c = a.flip
        · subst hcaf
          simp only [Handshake.mapOn]
          rw [GloveSide.map_flip, stepContam_single_right, stepContam_single_right,
            ← GloveSide.map_flip, ht a.flip hcU, Set.image_union, Set.image_singleton]
        · have hcg : c.glove ≠ a.glove := GloveSide.glove_ne_of_ne_of_ne_flip hca hcaf
          have hfg_ne : fg c.glove ≠ fg a.glove :=
            fun heq ↦ hcg (hU hcU (hhU (by simp)) heq)
          have h1 : c.map fg ≠ a.map fg :=
            fun heq ↦ hfg_ne (congrArg GloveSide.glove heq)
          have h2 : c.map fg ≠ (a.map fg).flip :=
            fun heq ↦ hfg_ne (by simpa using congrArg GloveSide.glove heq)
          simp [Handshake.mapOn, hca, hcaf, h1, h2, ht c hcU]
    | double x a b hab y =>
      have haU : a.glove ∈ U := hhU (by simp)
      have hbU : b.glove ∈ U := hhU (by simp)
      by_cases hca : c = a
      · subst hca
        simp [Handshake.mapOn, ht c hcU]
      · by_cases hcb : c = b
        · subst hcb
          simp [Handshake.mapOn, ht c hcU]
        · by_cases hcaf : c = a.flip
          · subst hcaf
            simp only [Handshake.mapOn]
            rw [GloveSide.map_flip, stepContam_double_mid_left, stepContam_double_mid_left,
              ← GloveSide.map_flip, ← GloveSide.map_flip, ht a.flip haU, ht b.flip hbU,
              Set.image_union]
          · by_cases hcbf : c = b.flip
            · subst hcbf
              simp only [Handshake.mapOn]
              rw [GloveSide.map_flip, stepContam_double_mid_right, stepContam_double_mid_right,
                ← GloveSide.map_flip, ← GloveSide.map_flip, ht a.flip haU, ht b.flip hbU,
                Set.image_union]
            · have hca_g : c.glove ≠ a.glove := GloveSide.glove_ne_of_ne_of_ne_flip hca hcaf
              have hcb_g : c.glove ≠ b.glove := GloveSide.glove_ne_of_ne_of_ne_flip hcb hcbf
              have hfg_a : fg c.glove ≠ fg a.glove := fun heq ↦ hca_g (hU hcU haU heq)
              have hfg_b : fg c.glove ≠ fg b.glove := fun heq ↦ hcb_g (hU hcU hbU heq)
              simp only [Handshake.mapOn]
              rw [stepContam_double_other _ _ _ _ _ _ hca hcb hcaf hcbf,
                stepContam_double_other_glove _ _ _ _ _ _ (by simpa using hfg_a)
                  (by simpa using hfg_b), ht c hcU]

/-- Number of distinct gloves used in a handshake list `l`. -/
noncomputable def cost (l : List (Handshake V G)) : ℕ :=
  (usedGloves l).ncard

theorem cost_def (l : List (Handshake V G)) : cost l = (usedGloves l).ncard := rfl

theorem cost_sublist {l₁ l₂ : List (Handshake V G)} (hsub : l₁.Sublist l₂) :
    cost l₁ ≤ cost l₂ :=
  Set.ncard_le_ncard (usedGloves_sublist hsub) (usedGloves_finite l₂)

theorem cost_le_card {l : List (Handshake V G)} [Finite G] : cost l ≤ Nat.card G := by
  rw [cost_def, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ (usedGloves l)) Set.finite_univ

theorem cost_le_fintype_card {l : List (Handshake V G)} [Fintype G] :
    cost l ≤ Fintype.card G := by
  simpa [Nat.card_eq_fintype_card] using cost_le_card (l := l)

theorem cost_mapHandshakeList (fv : V → W) (fg : G → G')
    (l : List (Handshake V G)) (hinj : Set.InjOn fg (usedGloves l)) :
    cost (mapHandshakeList fv fg l hinj) = cost l := by
  rw [cost_def, cost_def, usedGloves_mapHandshakeList, hinj.ncard_image]

/-- A list `l` is a *handshake sequence* for a finite graph `H` if `l.length = |E(H)|` and every
edge `e ∈ E(H)` is covered by some handshake in `l`. -/
def IsHandshakeSeq (H : SimpleGraph V) (l : List (Handshake V G)) : Prop :=
  l.length = H.edgeSet.ncard ∧ ∀ e ∈ H.edgeSet, ∃ h ∈ l, h.edge = e

theorem isHandshakeSeq_def (H : SimpleGraph V) (l : List (Handshake V G)) :
    IsHandshakeSeq H l = (l.length = H.edgeSet.ncard ∧ ∀ e ∈ H.edgeSet, ∃ h ∈ l, h.edge = e) :=
  rfl

theorem IsHandshakeSeq.length_eq {H : SimpleGraph V} {l : List (Handshake V G)}
    (hs : IsHandshakeSeq H l) : l.length = H.edgeSet.ncard := hs.1

theorem IsHandshakeSeq.exists_mem {H : SimpleGraph V} {l : List (Handshake V G)}
    (hs : IsHandshakeSeq H l) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    ∃ h ∈ l, h.edge = e := hs.2 e he

private lemma nodup_of_length_le_toFinset_card {α : Type*} [DecidableEq α] (l : List α)
    (hle : l.length ≤ l.toFinset.card) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons]
    have ha : a ∉ t := by
      intro hat
      have hcard : (a :: t).toFinset.card = t.toFinset.card := by
        rw [List.toFinset_cons, Finset.insert_eq_of_mem (List.mem_toFinset.mpr hat)]
      rw [List.length_cons, hcard] at hle
      exact absurd (hle.trans (List.toFinset_card_le t)) (Nat.not_succ_le_self _)
    refine ⟨ha, ih ?_⟩
    rw [List.length_cons, List.toFinset_cons,
      Finset.card_insert_of_notMem (by simpa using ha)] at hle
    exact Nat.le_of_succ_le_succ hle

theorem IsHandshakeSeq.nodup_map_edge [Finite V] {H : SimpleGraph V} {l : List (Handshake V G)}
    (hs : IsHandshakeSeq H l) : (l.map Handshake.edge).Nodup := by
  classical
  let E : Finset (Sym2 V) := H.edgeSet.toFinite.toFinset
  have hE_card : E.card = (l.map Handshake.edge).length := by
    rw [List.length_map, hs.1, ← Set.ncard_eq_toFinset_card H.edgeSet H.edgeSet.toFinite]
  have hsub : E ⊆ (l.map Handshake.edge).toFinset := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    obtain ⟨h, hh, rfl⟩ := hs.2 e he
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩)
  exact nodup_of_length_le_toFinset_card _ (hE_card ▸ Finset.card_le_card hsub)

theorem IsHandshakeSeq.nodup [Finite V] {H : SimpleGraph V} {l : List (Handshake V G)}
    (hs : IsHandshakeSeq H l) : l.Nodup :=
  hs.nodup_map_edge.of_map Handshake.edge

theorem IsHandshakeSeq.edge_mem [Finite V] {H : SimpleGraph V} {l : List (Handshake V G)}
    (hs : IsHandshakeSeq H l) {h : Handshake V G} (hh : h ∈ l) : h.edge ∈ H.edgeSet := by
  classical
  let E : Finset (Sym2 V) := H.edgeSet.toFinite.toFinset
  have hE_card : E.card = (l.map Handshake.edge).length := by
    rw [List.length_map, hs.1, ← Set.ncard_eq_toFinset_card H.edgeSet H.edgeSet.toFinite]
  have hsub : E ⊆ (l.map Handshake.edge).toFinset := by
    intro e he
    rw [Set.Finite.mem_toFinset] at he
    obtain ⟨h', hh', rfl⟩ := hs.2 e he
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨h', hh', rfl⟩)
  have hle : (l.map Handshake.edge).toFinset.card ≤ (l.map Handshake.edge).length :=
    List.toFinset_card_le _
  have hcard_eq : E.card = (l.map Handshake.edge).toFinset.card :=
    le_antisymm (Finset.card_le_card hsub) (hE_card.symm ▸ hle)
  have hfin_eq : E = (l.map Handshake.edge).toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  have hmem : h.edge ∈ E := by
    rw [hfin_eq]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨h, hh, rfl⟩)
  exact (Set.Finite.mem_toFinset H.edgeSet.toFinite).mp hmem

theorem IsHandshakeSeq.adj [Finite V] {H : SimpleGraph V} {l : List (Handshake V G)}
    (hs : IsHandshakeSeq H l) {h : Handshake V G} (hh : h ∈ l) : H.Adj h.lhs h.rhs :=
  H.mem_edgeSet.mp (hs.edge_mem hh)

theorem IsHandshakeSeq.lhs_ne_rhs [Finite V] {H : SimpleGraph V} {l : List (Handshake V G)}
    (hs : IsHandshakeSeq H l) {h : Handshake V G} (hh : h ∈ l) : h.lhs ≠ h.rhs :=
  (hs.adj hh).ne

theorem IsHandshakeSeq.filter_subgraph [Finite V] {H₁ H₂ : SimpleGraph V}
    (hle : H₁ ≤ H₂) {l : List (Handshake V G)} (hs : IsHandshakeSeq H₂ l) :
    ∃ l' : List (Handshake V G), l'.Sublist l ∧ IsHandshakeSeq H₁ l' := by
  classical
  refine ⟨l.filter (fun h ↦ h.edge ∈ H₁.edgeSet), List.filter_sublist, ?_, ?_⟩
  · have hnodup : ((l.filter (fun h ↦ h.edge ∈ H₁.edgeSet)).map Handshake.edge).Nodup :=
      hs.nodup_map_edge.sublist (List.Sublist.map Handshake.edge List.filter_sublist)
    have hset : ((l.filter (fun h ↦ h.edge ∈ H₁.edgeSet)).map Handshake.edge).toFinset =
        H₁.edgeSet.toFinite.toFinset := by
      ext e
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨h, ⟨_, he⟩, rfl⟩
        exact he
      · intro he
        obtain ⟨h, hh, rfl⟩ := hs.2 e (edgeSet_subset_edgeSet.mpr hle he)
        exact ⟨h, ⟨hh, he⟩, rfl⟩
    rw [← List.length_map Handshake.edge, ← List.toFinset_card_of_nodup hnodup, hset,
      ← Set.ncard_eq_toFinset_card]
  · intro e he
    obtain ⟨h, hh, rfl⟩ := hs.2 e (edgeSet_subset_edgeSet.mpr hle he)
    exact ⟨h, List.mem_filter.mpr ⟨hh, by simpa using he⟩, rfl⟩

/-- Reindex any clean handshake sequence over an arbitrary glove set `G` into `ℕ` with the
same edge sequence and cost. -/
theorem exists_nat_clean_handshakeSeq {H : SimpleGraph V} {l : List (Handshake V G)}
    (hs : IsHandshakeSeq H l) (hc : IsClean l) :
    ∃ l' : List (Handshake V ℕ), IsHandshakeSeq H l' ∧ IsClean l' ∧ cost l' = cost l := by
  classical
  let U : Finset G := (usedGloves_finite l).toFinset
  let e : U ≃ Fin U.card := U.equivFin
  let fg : G → ℕ := fun g ↦ if hg : g ∈ U then (e ⟨g, hg⟩).1 else 0
  have hinj : Set.InjOn fg (usedGloves l) := by
    intro g₁ hg₁ g₂ hg₂ heq
    have h1 : g₁ ∈ U := (Set.Finite.mem_toFinset _).mpr hg₁
    have h2 : g₂ ∈ U := (Set.Finite.mem_toFinset _).mpr hg₂
    have heq' : (e ⟨g₁, h1⟩).1 = (e ⟨g₂, h2⟩).1 := by simpa [fg, h1, h2] using heq
    have hsub := e.injective (Fin.ext heq')
    exact congrArg Subtype.val hsub
  refine ⟨mapHandshakeList id fg l hinj, ?_, ?_, cost_mapHandshakeList id fg l hinj⟩
  · constructor
    · rw [mapHandshakeList_length, hs.1]
    · intro ed hed
      obtain ⟨h, hh, rfl⟩ := hs.2 ed hed
      refine ⟨h.mapOn id fg _, mem_mapHandshakeList_iff.mpr ⟨h, hh, rfl⟩, ?_⟩
      simp
  · exact isCleanFrom_mapHandshakeList id fg hinj Set.Subset.rfl (fun _ _ ↦ by simp) hc

private lemma nodup_map_snd_zipIdx {α : Type*} :
    ∀ (xs : List α) (k : ℕ), ((xs.zipIdx k).map Prod.snd).Nodup ∧
      ∀ p ∈ xs.zipIdx k, k ≤ p.2
  | [], _ => ⟨List.nodup_nil, fun _ h ↦ by cases h⟩
  | _ :: ts, k => by
    have ⟨hnd, hge⟩ := nodup_map_snd_zipIdx ts (k + 1)
    refine ⟨?_, ?_⟩
    · rw [List.zipIdx_cons, List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      simp only [List.mem_map]
      rintro ⟨p, hp, hpk⟩
      have := hge p hp
      omega
    · intro p hp
      rw [List.zipIdx_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact le_rfl
      · exact Nat.le_of_succ_le (hge p hp)

theorem exists_clean_handshakeSeq [Finite V] (H : SimpleGraph V) :
    ∃ l : List (Handshake V ℕ), IsHandshakeSeq H l ∧ IsClean l := by
  classical
  let E : List (Sym2 V) := H.edgeSet.toFinite.toFinset.toList
  have hElen : E.length = H.edgeSet.ncard := by
    rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card]
  let l : List (Handshake V ℕ) :=
    E.zipIdx.map fun ⟨e, i⟩ ↦
      .single e.out.1 (.pos i) e.out.2
  have hl_len : l.length = H.edgeSet.ncard := by
    simp [l, hElen]
  have hl_cov : ∀ e ∈ H.edgeSet, ∃ h ∈ l, h.edge = e := by
    intro e he
    have heE : e ∈ E :=
      Finset.mem_toList.mpr ((Set.Finite.mem_toFinset H.edgeSet.toFinite).mpr he)
    obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp heE
    refine ⟨.single e.out.1 (.pos i) e.out.2, ?_, ?_⟩
    · refine List.mem_map.mpr ⟨(e, i), ?_, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hi, hei]
    · simp only [Handshake.edge_single]
      exact Sym2.mk_fst_out_snd_out e
  have hnodup : (E.zipIdx.map Prod.snd).Nodup :=
    (nodup_map_snd_zipIdx E 0).1
  have hl_clean_aux : ∀ (xs : List (Sym2 V × ℕ)) (t : ContamState V ℕ),
      (xs.map Prod.snd).Nodup →
      (∀ p ∈ xs, t (.pos p.2) = ∅ ∧ t (.neg p.2) = ∅) →
      IsCleanFrom t (xs.map fun p ↦ .single p.1.out.1 (.pos p.2) p.1.out.2) := by
    intro xs
    induction xs with
    | nil => intro _ _ _; simp
    | cons p ps ih =>
      intro t hnd ht
      rcases p with ⟨e, i⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      simp only [List.map_cons, isCleanFrom_cons, stepIsClean_single]
      obtain ⟨htp, htn⟩ := ht (e, i) List.mem_cons_self
      refine ⟨⟨by simp [htp], by simp [htn]⟩, ih _ hnd.2 ?_⟩
      intro q hq
      have hqi : q.2 ≠ i := fun heq ↦ hnd.1 ⟨q, hq, heq⟩
      have htq := ht q (List.mem_cons_of_mem _ hq)
      constructor
      · rw [stepContam_single_other_glove _ _ _ _ (by simp [hqi])]
        exact htq.1
      · rw [stepContam_single_other_glove _ _ _ _ (by simp [hqi])]
        exact htq.2
  refine ⟨l, ⟨hl_len, hl_cov⟩, ?_⟩
  exact hl_clean_aux E.zipIdx (fun _ ↦ ∅) hnodup (fun _ _ ↦ ⟨rfl, rfl⟩)

/-- The glove number `gl(H)` of a graph `H`: the minimum number of gloves used by a clean
handshake sequence for `H`. -/
noncomputable def gloveNumber (H : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ l : List (Handshake V ℕ), IsHandshakeSeq H l ∧ IsClean l ∧ cost l = k}

theorem gloveNumber_def (H : SimpleGraph V) :
    gloveNumber H =
      sInf {k : ℕ | ∃ l : List (Handshake V ℕ), IsHandshakeSeq H l ∧ IsClean l ∧ cost l = k} :=
  rfl

theorem exists_clean_handshakeSeq_cost_eq_gloveNumber [Finite V] (H : SimpleGraph V) :
    ∃ l : List (Handshake V ℕ), IsHandshakeSeq H l ∧ IsClean l ∧ cost l = gloveNumber H := by
  obtain ⟨l₀, hs₀, hc₀⟩ := exists_clean_handshakeSeq H
  have hne : {k : ℕ | ∃ l : List (Handshake V ℕ),
      IsHandshakeSeq H l ∧ IsClean l ∧ cost l = k}.Nonempty :=
    ⟨cost l₀, l₀, hs₀, hc₀, rfl⟩
  exact Nat.sInf_mem hne

theorem gloveNumber_le_cost {H : SimpleGraph V} {l : List (Handshake V G)}
    (hs : IsHandshakeSeq H l) (hc : IsClean l) : gloveNumber H ≤ cost l := by
  obtain ⟨l', hs', hc', hcost'⟩ := exists_nat_clean_handshakeSeq hs hc
  rw [gloveNumber_def, ← hcost']
  exact Nat.sInf_le ⟨l', hs', hc', rfl⟩

theorem gloveNumber_mono [Finite V] {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) :
    gloveNumber H₁ ≤ gloveNumber H₂ := by
  obtain ⟨l₂, hs₂, hc₂, hcost₂⟩ := exists_clean_handshakeSeq_cost_eq_gloveNumber H₂
  obtain ⟨l₁, hsub, hs₁⟩ := hs₂.filter_subgraph hle
  have hc₁ : IsClean l₁ := hc₂.sublist hsub
  calc gloveNumber H₁ ≤ cost l₁ := gloveNumber_le_cost hs₁ hc₁
    _ ≤ cost l₂ := cost_sublist hsub
    _ = gloveNumber H₂ := hcost₂

@[simp] theorem gloveNumber_bot : gloveNumber (⊥ : SimpleGraph V) = 0 := by
  have hs : IsHandshakeSeq (⊥ : SimpleGraph V) ([] : List (Handshake V ℕ)) := by
    simp [IsHandshakeSeq]
  exact Nat.eq_zero_of_le_zero (by simpa [cost] using gloveNumber_le_cost hs isClean_nil)

theorem gloveNumber_le_of_embedding [Finite W] {H₁ : SimpleGraph V}
    {H₂ : SimpleGraph W} (f : H₁ ↪g H₂) : gloveNumber H₁ ≤ gloveNumber H₂ := by
  classical
  let H₁' : SimpleGraph W := H₁.map f.toEmbedding
  have hle : H₁' ≤ H₂ := by
    intro u v huv
    rw [SimpleGraph.map_adj] at huv
    obtain ⟨a, b, hab, rfl, rfl⟩ := huv
    exact f.map_rel_iff.mpr hab
  obtain ⟨l', hs', hc', hcost'⟩ := exists_clean_handshakeSeq_cost_eq_gloveNumber H₁'
  rcases isEmpty_or_nonempty V with hV | _
  · have hbot : H₁ = ⊥ := by ext u; exact (IsEmpty.false u).elim
    rw [hbot, gloveNumber_bot]
    exact Nat.zero_le _
  · let invF : W → V := Function.invFun f
    have hleft : ∀ a : V, invF (f a) = a := Function.leftInverse_invFun f.injective
    let l := mapHandshakeList invF id l' (Set.injOn_id _)
    have hs_l : IsHandshakeSeq H₁ l := by
      constructor
      · rw [mapHandshakeList_length, hs'.1]
        have himg : H₁'.edgeSet = f.toEmbedding.sym2Map '' H₁.edgeSet :=
          SimpleGraph.edgeSet_map f.toEmbedding H₁
        rw [himg, Set.ncard_map]
      · intro e he
        have he' : f.toEmbedding.sym2Map e ∈ H₁'.edgeSet := by
          rw [SimpleGraph.edgeSet_map]
          exact Set.mem_image_of_mem _ he
        obtain ⟨h, hh, hhe⟩ := hs'.2 (f.toEmbedding.sym2Map e) he'
        refine ⟨h.mapOn invF id _, mem_mapHandshakeList_iff.mpr ⟨h, hh, rfl⟩, ?_⟩
        rw [Handshake.mapOn_edge, hhe]
        induction e using Sym2.ind with | _ a b =>
        simp [hleft]
    have hclean_l : IsClean l :=
      isCleanFrom_mapHandshakeList invF id (Set.injOn_id _) Set.Subset.rfl
        (fun _ _ ↦ by simp) hc'
    calc gloveNumber H₁ ≤ cost l := gloveNumber_le_cost hs_l hclean_l
      _ = cost l' := cost_mapHandshakeList invF id l' (Set.injOn_id _)
      _ = gloveNumber H₁' := hcost'
      _ ≤ gloveNumber H₂ := gloveNumber_mono hle

theorem Iso.gloveNumber_eq [Finite V] [Finite W] {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) : gloveNumber H₁ = gloveNumber H₂ :=
  le_antisymm (gloveNumber_le_of_embedding e.toEmbedding)
    (gloveNumber_le_of_embedding e.symm.toEmbedding)

/-- If a finite graph `H` has no isolated vertices, then `⌈|V(H)| / 2⌉ ≤ gl(H)`. -/
theorem ceil_half_card_le_gloveNumber [Finite V] {H : SimpleGraph V}
    (hiso : ∀ v : V, ¬ H.IsIsolated v) :
    (Nat.card V + 1) / 2 ≤ gloveNumber H := by
  classical
  obtain ⟨l, hs, hc, hcost⟩ := exists_clean_handshakeSeq_cost_eq_gloveNumber H
  have huniv : (Set.univ : Set V) ⊆
      ⋃ g ∈ usedGloves l, {v : V | ∃ h ∈ l, h.TouchesGlove v g} := by
    intro v _
    obtain ⟨w, hvw⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hiso v)
    obtain ⟨h, hh, hhe⟩ := hs.2 s(v, w) (H.mem_edgeSet.mpr hvw)
    have hvmem : v ∈ h.edge := hhe ▸ Sym2.mem_mk_left v w
    obtain ⟨g, htg⟩ := Handshake.exists_touchesGlove_of_mem_edge hvmem
    refine Set.mem_iUnion₂.mpr ⟨g, mem_usedGloves.mpr ⟨h, hh,
      Handshake.touchesGlove_mem_usedGloves htg⟩, h, hh, htg⟩
  have hfin_u : (usedGloves l).Finite := usedGloves_finite l
  let U : Finset ℕ := hfin_u.toFinset
  have hU_card : U.card = gloveNumber H := by
    rw [← hcost, cost_def, ← Set.ncard_eq_toFinset_card _ hfin_u]
  have hcard_le : Nat.card V ≤ ∑ g ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v g}.ncard := by
    have huniv' : (Set.univ : Set V) ⊆
        ⋃ g ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v g} := by
      simpa [U, Set.Finite.mem_toFinset] using huniv
    calc Nat.card V = (Set.univ : Set V).ncard := (Set.ncard_univ V).symm
      _ ≤ (⋃ g ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v g}).ncard :=
          Set.ncard_le_ncard huniv' (Set.toFinite _)
      _ ≤ ∑ g ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v g}.ncard := by
          induction U using Finset.induction with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.sum_insert has]
            simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hsum_le : (∑ g ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v g}.ncard) ≤ 2 * gloveNumber H := by
    calc (∑ g ∈ U, {v : V | ∃ h ∈ l, h.TouchesGlove v g}.ncard)
        ≤ ∑ _g ∈ U, 2 := Finset.sum_le_sum fun g _ ↦ hc.ncard_touchedByGlove_le_two g
      _ = 2 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 2 * gloveNumber H := by rw [hU_card]
  have hbound : Nat.card V ≤ 2 * gloveNumber H := hcard_le.trans hsum_le
  omega

/-- Number of edges in `completeBipartiteGraph A B` equals `|A| * |B|`. -/
theorem card_edgeSet_completeBipartiteGraph (A B : Type*) [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).edgeSet.ncard = Fintype.card A * Fintype.card B := by
  classical
  let f : A × B → (completeBipartiteGraph A B).edgeSet := fun p ↦
    ⟨s(.inl p.1, .inr p.2), by simp [completeBipartiteGraph]⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      have h := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact (Sum.inl_ne_inr h1).elim
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      rcases u with a | b <;> rcases v with a' | b'
      · simp [completeBipartiteGraph] at he
      · exact ⟨(a, b'), rfl⟩
      · exact ⟨(a', b), Subtype.ext (Sym2.eq_swap)⟩
      · simp [completeBipartiteGraph] at he
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card,
    Fintype.card_prod]

/-! ### Small bipartite witnesses (`K_{2,2}` and `K_{1,3}`) -/

/-- Explicit 4-step clean handshake sequence for `K_{2,2}` using 2 gloves. -/
def k22Witness : List (Handshake (Fin 2 ⊕ Fin 2) (Fin 2)) :=
  [ .double (.inl 0) (.pos 0) (.pos 1) (by decide) (.inr 0),
    .single (.inl 0) (.pos 0) (.inr 1),
    .single (.inr 0) (.pos 1) (.inl 1),
    .double (.inl 1) (.neg 1) (.neg 0) (by decide) (.inr 1) ]

theorem k22Witness_isClean : IsClean k22Witness := by
  simp only [k22Witness, isClean_def, isCleanFrom_cons, isCleanFrom_nil,
    stepIsClean_double, stepIsClean_single, and_true]
  refine ⟨⟨Set.empty_subset _, Set.empty_subset _⟩, ?_, ?_, ?_⟩
  · constructor
    · simp
    · rw [stepContam_double_mid_left]
      simp
  · constructor
    · rw [stepContam_single_other (hca := by decide) (hcaf := by decide)]
      simp
    · rw [stepContam_single_other (hca := by decide) (hcaf := by decide),
        stepContam_double_mid_right]
      simp
  · constructor
    · rw [← GloveSide.flip_pos (1 : Fin 2), stepContam_single_right,
        stepContam_single_other (hca := by decide) (hcaf := by decide),
        stepContam_double_mid_right]
      simp
    · rw [stepContam_single_other (hca := by decide) (hcaf := by decide),
        ← GloveSide.flip_pos (0 : Fin 2), stepContam_single_right,
        stepContam_double_mid_left]
      simp

/-- Step-by-step contamination trace of `k22Witness` across all four handshakes. -/
theorem k22Witness_trace :
    let t0 : ContamState (Fin 2 ⊕ Fin 2) (Fin 2) := fun _ ↦ ∅
    let t1 := contamAfter t0 (k22Witness.take 1)
    let t2 := contamAfter t0 (k22Witness.take 2)
    let t3 := contamAfter t0 (k22Witness.take 3)
    let t4 := contamAfter t0 k22Witness
    (t1 (.pos 0) = {.inl 0} ∧ t1 (.neg 0) = ∅ ∧ t1 (.pos 1) = {.inr 0} ∧ t1 (.neg 1) = ∅) ∧
    (t2 (.pos 0) = {.inl 0} ∧ t2 (.neg 0) = {.inr 1} ∧
      t2 (.pos 1) = {.inr 0} ∧ t2 (.neg 1) = ∅) ∧
    (t3 (.pos 0) = {.inl 0} ∧ t3 (.neg 0) = {.inr 1} ∧
      t3 (.pos 1) = {.inr 0} ∧ t3 (.neg 1) = {.inl 1}) ∧
    (t4 (.pos 0) = {.inl 0, .inr 0} ∧ t4 (.neg 0) = {.inr 1} ∧
      t4 (.pos 1) = {.inl 0, .inr 0} ∧ t4 (.neg 1) = {.inl 1}) := by
  simp only [k22Witness, List.take, contamAfter_cons, contamAfter_nil]
  let t0 : ContamState (Fin 2 ⊕ Fin 2) (Fin 2) := fun _ ↦ ∅
  let h1 : Handshake (Fin 2 ⊕ Fin 2) (Fin 2) :=
    .double (.inl 0) (.pos (0 : Fin 2)) (.pos (1 : Fin 2)) (by decide) (.inr 0)
  let h2 : Handshake (Fin 2 ⊕ Fin 2) (Fin 2) :=
    .single (.inl 0) (.pos (0 : Fin 2)) (.inr 1)
  let h3 : Handshake (Fin 2 ⊕ Fin 2) (Fin 2) :=
    .single (.inr 0) (.pos (1 : Fin 2)) (.inl 1)
  let t1 := stepContam t0 h1
  let t2 := stepContam t1 h2
  let t3 := stepContam t2 h3
  have h1a : t1 (.pos (0 : Fin 2)) = {.inl 0} := by simp [t1, h1, t0]
  have h1b : t1 (.neg (0 : Fin 2)) = ∅ := by
    dsimp [t1, h1]; rw [← GloveSide.flip_pos (0 : Fin 2), stepContam_double_mid_left]; simp [t0]
  have h1c : t1 (.pos (1 : Fin 2)) = {.inr 0} := by simp [t1, h1, t0]
  have h1d : t1 (.neg (1 : Fin 2)) = ∅ := by
    dsimp [t1, h1]; rw [← GloveSide.flip_pos (1 : Fin 2), stepContam_double_mid_right]; simp [t0]
  have h2a : t2 (.pos (0 : Fin 2)) = {.inl 0} := by simp [t2, h2, h1a]
  have h2b : t2 (.neg (0 : Fin 2)) = {.inr 1} := by
    dsimp [t2, h2]
    rw [← GloveSide.flip_pos (0 : Fin 2), stepContam_single_right, GloveSide.flip_pos, h1b]
    simp
  have h2c : t2 (.pos (1 : Fin 2)) = {.inr 0} := by
    dsimp [t2, h2]; rw [stepContam_single_other (hca := by decide) (hcaf := by decide)]; exact h1c
  have h2d : t2 (.neg (1 : Fin 2)) = ∅ := by
    dsimp [t2, h2]; rw [stepContam_single_other (hca := by decide) (hcaf := by decide)]; exact h1d
  have h3a : t3 (.pos (0 : Fin 2)) = {.inl 0} := by
    dsimp [t3, h3]; rw [stepContam_single_other (hca := by decide) (hcaf := by decide)]; exact h2a
  have h3b : t3 (.neg (0 : Fin 2)) = {.inr 1} := by
    dsimp [t3, h3]; rw [stepContam_single_other (hca := by decide) (hcaf := by decide)]; exact h2b
  have h3c : t3 (.pos (1 : Fin 2)) = {.inr 0} := by simp [t3, h3, h2c]
  have h3d : t3 (.neg (1 : Fin 2)) = {.inl 1} := by
    dsimp [t3, h3]
    rw [← GloveSide.flip_pos (1 : Fin 2), stepContam_single_right, GloveSide.flip_pos, h2d]
    simp
  refine ⟨⟨h1a, h1b, h1c, h1d⟩, ⟨h2a, h2b, h2c, h2d⟩, ⟨h3a, h3b, h3c, h3d⟩, ?_, ?_, ?_, ?_⟩
  · conv_lhs => arg 3; rw [← GloveSide.flip_neg (0 : Fin 2)]
    rw [stepContam_double_mid_right, GloveSide.flip_neg]
    change t3 (.pos (1 : Fin 2)) ∪ t3 (.pos (0 : Fin 2)) = {.inl 0, .inr 0}
    rw [h3c, h3a]; ext v; simp
  · change stepContam t3 (.double (.inl 1) (.neg 1) (.neg 0) _ (.inr 1)) (.neg 0) = {.inr 1}
    rw [stepContam_double_right, h3b]; simp
  · conv_lhs => arg 3; rw [← GloveSide.flip_neg (1 : Fin 2)]
    rw [stepContam_double_mid_left, GloveSide.flip_neg]
    change t3 (.pos (1 : Fin 2)) ∪ t3 (.pos (0 : Fin 2)) = {.inl 0, .inr 0}
    rw [h3c, h3a]; ext v; simp
  · change stepContam t3 (.double (.inl 1) (.neg 1) (.neg 0) _ (.inr 1)) (.neg 1) = {.inl 1}
    rw [stepContam_double_left, h3d]; simp

theorem k22Witness_isHandshakeSeq :
    IsHandshakeSeq (completeBipartiteGraph (Fin 2) (Fin 2)) k22Witness := by
  constructor
  · rw [card_edgeSet_completeBipartiteGraph]
    rfl
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he
    rcases u with u | u <;> rcases v with v | v
    · simp [completeBipartiteGraph] at he
    · fin_cases u <;> fin_cases v
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          Sym2.eq_swap⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
    · fin_cases u <;> fin_cases v
      · exact ⟨_, List.mem_cons_self, Sym2.eq_swap⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Sym2.eq_swap⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)), Sym2.eq_swap⟩
    · simp [completeBipartiteGraph] at he

/-- The complete bipartite graph `K_{2,2}` has glove number `gl(K_{2,2}) = 2`. -/
theorem gloveNumber_completeBipartite_two_two :
    gloveNumber (completeBipartiteGraph (Fin 2) (Fin 2)) = 2 := by
  have hle : gloveNumber (completeBipartiteGraph (Fin 2) (Fin 2)) ≤ 2 :=
    (gloveNumber_le_cost k22Witness_isHandshakeSeq k22Witness_isClean).trans
      (cost_le_fintype_card.trans_eq (Fintype.card_fin 2))
  have hge : 2 ≤ gloveNumber (completeBipartiteGraph (Fin 2) (Fin 2)) := by
    have hiso : ∀ v : Fin 2 ⊕ Fin 2, ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsIsolated v := by
      intro v
      rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
      rcases v with _ | _
      · exact ⟨.inr 0, by simp⟩
      · exact ⟨.inl 0, by simp⟩
    simpa using ceil_half_card_le_gloveNumber hiso
  omega

/-- The star graph `K_{1,3}` has glove number `gl(K_{1,3}) = 2`. -/
theorem gloveNumber_completeBipartite_one_three :
    gloveNumber (completeBipartiteGraph (Fin 1) (Fin 3)) = 2 := by
  let s : List (Handshake (Fin 1 ⊕ Fin 3) (Fin 2)) :=
    [ .double (.inl 0) (.pos 0) (.pos 1) (by decide) (.inr 0),
      .single (.inl 0) (.pos 0) (.inr 1),
      .double (.inl 0) (.pos 0) (.neg 1) (by decide) (.inr 2) ]
  have hclean : IsClean s := by
    simp only [s, isClean_def, isCleanFrom_cons, isCleanFrom_nil,
      stepIsClean_double, stepIsClean_single, and_true]
    refine ⟨⟨Set.empty_subset _, Set.empty_subset _⟩, ?_, ?_⟩
    · constructor
      · simp
      · rw [stepContam_double_mid_left]
        simp
    · constructor
      · simp
      · rw [stepContam_single_other (hca := by decide) (hcaf := by decide),
          ← GloveSide.flip_pos (1 : Fin 2), stepContam_double_mid_right]
        simp
  have hseq : IsHandshakeSeq (completeBipartiteGraph (Fin 1) (Fin 3)) s := by
    constructor
    · rw [card_edgeSet_completeBipartiteGraph]
      rfl
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeSet] at he
      rcases u with u | u <;> rcases v with v | v
      · simp [completeBipartiteGraph] at he
      · fin_cases u
        fin_cases v
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
      · fin_cases u <;> fin_cases v
        · exact ⟨_, List.mem_cons_self, Sym2.eq_swap⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Sym2.eq_swap⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            Sym2.eq_swap⟩
      · simp [completeBipartiteGraph] at he
  have hle : gloveNumber (completeBipartiteGraph (Fin 1) (Fin 3)) ≤ 2 :=
    (gloveNumber_le_cost hseq hclean).trans (cost_le_fintype_card.trans_eq (Fintype.card_fin 2))
  have hge : 2 ≤ gloveNumber (completeBipartiteGraph (Fin 1) (Fin 3)) := by
    have hiso : ∀ v : Fin 1 ⊕ Fin 3, ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIsolated v := by
      intro v
      rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
      rcases v with _ | _
      · exact ⟨.inr 0, by simp⟩
      · exact ⟨.inl 0, by simp⟩
    simpa using ceil_half_card_le_gloveNumber hiso
  omega

end GloveNumber

end Papers.arxiv_2610_17602
