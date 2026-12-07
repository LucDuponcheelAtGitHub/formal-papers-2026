module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.ColoredCladogram

/-!
# Colored Cladogram Grafting and Color-Forgetting Projection

This module constructs the tree-grafting operation `graftCladogram` that attaches monochromatic
subtrees `T i : Cladogram (insert 0 (A i))` onto an uncolored skeleton `S : Cladogram C`, proves
that the grafted graph satisfies `IsCladogramGraph`, defines the color-forgetting projection
`ColoredCladogram.forgetColors : ColoredCladogram n → CladogramN n`, and establishes the
left-inverse identity `forgetColors (addColors hn x) = x`.

## Main declarations

- `cladogramLeafEdge`, `InternalSkeletonEdge`, `card_internalSkeletonEdge`: partition of edges of a
  cladogram into leaf edges and internal skeleton edges.
- `GraftVert`, `graftSimpleGraph`, `graftVertEquiv`, `isCladogramGraph_graftSimpleGraph`,
  `graftCladogram`: grafting monochromatic subtrees onto an uncolored skeleton cladogram.
- `ColoredCladogram.forgetColors`, `forgetColors_addColors`: projection from colored cladograms
  $\widetilde{\mathcal{C}}_n$ to uncolored cladograms $\mathcal{C}_n$ and its right inverse
  $\mathrm{AddColors}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`):
- Section 2.1 (`\label{s: signed partially colored cladograms}`, lines 773–1037):
  `graftCladogram`, `ColoredCladogram.forgetColors`, `forgetColors_addColors`.
- Section 3.1 (lines 2234–2236): `cladogramLeafEdge`, `InternalSkeletonEdge`,
  `card_internalSkeletonEdge`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Matrix Nat
open Finset PhylogeneticTree ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Internal Skeleton Edges and Leaf Edges of a Cladogram -/

section SkeletonEdges

variable {α : Type*}

/-- The canonical leaf edge of a cladogram $S \in \mathcal{C}(C)$ ($|C| \ge 3$) incident to leaf
$i \in C$. -/
noncomputable def cladogramLeafEdge {C : Finset α} (S : Cladogram C) (hC : 3 ≤ #C)
    (i : {a : α // a ∈ C}) : S.Edge :=
  let hG := S.isCladogramGraph_reprGraph
  let u := hG.leafInternalNeighbor hC i
  Cladogram.edgeEquivOfMk S.mk_reprGraph ⟨s(.inl i, .inr u), hG.adj_leafInternalNeighbor hC i⟩

/-- Definitional unfolding of `cladogramLeafEdge`. -/
theorem cladogramLeafEdge_def {C : Finset α} (S : Cladogram C) (hC : 3 ≤ #C)
    (i : {a : α // a ∈ C}) :
    cladogramLeafEdge S hC i =
      Cladogram.edgeEquivOfMk S.mk_reprGraph
        ⟨s(.inl i, .inr (S.isCladogramGraph_reprGraph.leafInternalNeighbor hC i)),
          S.isCladogramGraph_reprGraph.adj_leafInternalNeighbor hC i⟩ := rfl

/-- Distinct leaves of a cladogram on $C$ ($|C| \ge 3$) have distinct leaf edges. -/
theorem cladogramLeafEdge_injective {C : Finset α} (S : Cladogram C) (hC : 3 ≤ #C) :
    Function.Injective (cladogramLeafEdge S hC) := by
  intro i j hij
  have heq := (Cladogram.edgeEquivOfMk S.mk_reprGraph).injective hij
  have hsym :
      s((.inl i : CladogramVert C),
        .inr (S.isCladogramGraph_reprGraph.leafInternalNeighbor hC i)) =
      s(.inl j, .inr (S.isCladogramGraph_reprGraph.leafInternalNeighbor hC j)) :=
    congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Sum.inl.inj h1
  · cases h1

/-- An internal (uncolored) edge of a cladogram $S \in \mathcal{C}(C)$ ($|C| \ge 3$): an edge of
$S$ not incident to any leaf $i \in C$. -/
def InternalSkeletonEdge {C : Finset α} (S : Cladogram C) (hC : 3 ≤ #C) : Type _ :=
  {e : S.Edge // ∀ i : {a : α // a ∈ C}, e ≠ cladogramLeafEdge S hC i}

/-- Classical `Fintype` instance on `InternalSkeletonEdge S hC`. -/
noncomputable instance instFintypeInternalSkeletonEdge {C : Finset α} (S : Cladogram C)
    (hC : 3 ≤ #C) : Fintype (InternalSkeletonEdge S hC) := by
  classical
  unfold InternalSkeletonEdge
  infer_instance

/-- `InternalSkeletonEdge S hC` has cardinality $|C| - 3$. -/
theorem card_internalSkeletonEdge {C : Finset α} (S : Cladogram C) (hC : 3 ≤ #C) :
    Fintype.card (InternalSkeletonEdge S hC) = #C - 3 := by
  classical
  have hcomp : InternalSkeletonEdge S hC ≃
      {e : S.Edge // e ∉ (Finset.univ.image (cladogramLeafEdge S hC))} :=
    Equiv.subtypeEquivRight fun e ↦ by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, ne_eq]
      exact ⟨fun h i hi ↦ h i hi.symm, fun h i hi ↦ h i hi.symm⟩
  rw [Fintype.card_congr hcomp, Fintype.card_subtype_compl, Cladogram.card_edge,
    Fintype.card_coe, Finset.card_image_of_injective _ (cladogramLeafEdge_injective S hC),
    Finset.card_univ, Fintype.card_coe]
  omega

end SkeletonEdges

/-! ### 2. Color-Forgetting Grafting Projection -/

section Grafting

/-- Concrete vertex carrier obtained by grafting colored subtrees indexed by $C$ onto an
uncolored skeleton on $C$. -/
abbrev GraftVert {L : Finset ℕ} (C : Finset ℕ) (A : ℕ → Finset ℕ) : Type :=
  Fin (#C - 2) ⊕ (Σ i : C, Fin (#(insert 0 (A i.1)) - 2)) ⊕ {a : ℕ // a ∈ L}

/-- Embeds vertices of the $i$-th monochromatic subtree `CladogramVert (insert 0 (A i.1))` into
`GraftVert C A`, mapping the dummy root `0` to `.inl 0`, leaves `a ∈ A i.1` to `.inr (.inr a)`,
and internal vertices to `.inr (.inl ⟨i, m⟩)`. -/
def embedColoredVert {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAbi : C.biUnion A = L) (i : C) :
    CladogramVert (insert 0 (A i.1)) → GraftVert (L := L) C A
  | .inl ⟨a, ha⟩ =>
      if ha0 : a = 0 then .inl ⟨0, by omega⟩
      else
        have haA : a ∈ A i.1 := (Finset.mem_insert.mp ha).resolve_left ha0
        have haL : a ∈ L := hAbi ▸ Finset.mem_biUnion.mpr ⟨i.1, i.2, haA⟩
        .inr (.inr ⟨a, haL⟩)
  | .inr m => .inr (.inl ⟨i, m⟩)

/-- Evaluation of `embedColoredVert` on leaf `0`. -/
theorem embedColoredVert_inl_zero {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAbi : C.biUnion A = L) (i : C) (h0 : 0 ∈ insert 0 (A i.1)) :
    embedColoredVert C hC A hAbi i (.inl ⟨0, h0⟩) = .inl ⟨0, by omega⟩ := rfl

/-- Evaluation of `embedColoredVert` on a non-zero leaf `a ∈ insert 0 (A i.1)`. -/
theorem embedColoredVert_inl_ne_zero {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAbi : C.biUnion A = L) (i : C) {a : ℕ} (ha : a ∈ insert 0 (A i.1)) (ha0 : a ≠ 0) :
    embedColoredVert C hC A hAbi i (.inl ⟨a, ha⟩) =
      .inr (.inr ⟨a, hAbi ▸ Finset.mem_biUnion.mpr
        ⟨i.1, i.2, (Finset.mem_insert.mp ha).resolve_left ha0⟩⟩) := by
  change (if h : a = 0 then _ else _) = _
  exact dite_eq_right ha0

/-- Evaluation of `embedColoredVert` on an internal vertex `.inr m`. -/
theorem embedColoredVert_inr {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAbi : C.biUnion A = L) (i : C) (m : Fin (#(insert 0 (A i.1)) - 2)) :
    embedColoredVert C hC A hAbi i (.inr m) = .inr (.inl ⟨i, m⟩) := rfl

/-- Concrete simple graph on `GraftVert C A` obtained by grafting each monochromatic subtree
`(T i).reprGraph` onto the uncolored skeleton `S.reprGraph` at the unique neighbor of leaf `i`. -/
noncomputable def graftSimpleGraph {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAbi : C.biUnion A = L)
    (T : ∀ i : C, Cladogram (insert 0 (A i.1))) (S : Cladogram C) :
    SimpleGraph (GraftVert (L := L) C A) :=
  let GS := S.reprGraph
  let hGS := S.isCladogramGraph_reprGraph
  let uS : C → Fin (#C - 2) := fun i ↦ hGS.leafInternalNeighbor hC i
  let GT : ∀ i : C, SimpleGraph (CladogramVert (insert 0 (A i.1))) := fun i ↦ (T i).reprGraph
  let hGT : ∀ i : C, IsCladogramGraph (insert 0 (A i.1)) (GT i) :=
    fun i ↦ (T i).isCladogramGraph_reprGraph
  let rT : ∀ i : C, CladogramVert (insert 0 (A i.1)) :=
    fun i ↦ ((hGT i).existsUnique_adj_inl ⟨0, Finset.mem_insert_self 0 _⟩).choose
  let emb : ∀ i : C, CladogramVert (insert 0 (A i.1)) → GraftVert (L := L) C A :=
    embedColoredVert C hC A hAbi
  { Adj := fun v₁ v₂ ↦ match v₁, v₂ with
      | .inl k₁, .inl k₂ => GS.Adj (.inr k₁) (.inr k₂)
      | .inl k, .inr w => ∃ i : C, uS i = k ∧ emb i (rT i) = .inr w
      | .inr w, .inl k => ∃ i : C, uS i = k ∧ emb i (rT i) = .inr w
      | .inr (.inl ⟨i₁, m₁⟩), .inr (.inl ⟨i₂, m₂⟩) =>
          ∃ h : i₁ = i₂, (GT i₁).Adj (.inr m₁) (.inr (h ▸ m₂))
      | .inr (.inl ⟨i, m⟩), .inr (.inr a) =>
          ∃ ha : a.1 ∈ A i.1, (GT i).Adj (.inr m) (.inl ⟨a.1, Finset.mem_insert_of_mem ha⟩)
      | .inr (.inr a), .inr (.inl ⟨i, m⟩) =>
          ∃ ha : a.1 ∈ A i.1, (GT i).Adj (.inl ⟨a.1, Finset.mem_insert_of_mem ha⟩) (.inr m)
      | .inr (.inr _), .inr (.inr _) => False
    symm := ⟨fun v₁ v₂ ↦ by
      rcases v₁ with k₁ | (⟨i₁, m₁⟩ | a₁) <;> rcases v₂ with k₂ | (⟨i₂, m₂⟩ | a₂)
      · exact fun h ↦ h.symm
      · exact id
      · exact id
      · exact id
      · rintro ⟨rfl, hadj⟩; exact ⟨rfl, hadj.symm⟩
      · rintro ⟨ha, hadj⟩; exact ⟨ha, hadj.symm⟩
      · exact id
      · rintro ⟨ha, hadj⟩; exact ⟨ha, hadj.symm⟩
      · exact id⟩
    loopless := ⟨fun v ↦ by
      rcases v with k | (⟨i, m⟩ | a)
      · exact GS.loopless.irrefl (.inr k)
      · rintro ⟨_, hadj⟩; exact (GT i).loopless.irrefl (.inr m) hadj
      · exact id⟩ }

lemma two_le_card_of_partition {L : Finset ℕ} (C : Finset ℕ) (hC : 3 ≤ #C)
    (A : ℕ → Finset ℕ) (hAne : ∀ i ∈ C, (A i).Nonempty)
    (hAdisj : (C : Set ℕ).PairwiseDisjoint A) (hAbi : C.biUnion A = L) : 2 ≤ #L := by
  have hcardL : #L = ∑ i : C, #(A i.1) := by
    rw [← hAbi, Finset.card_biUnion (fun i hi j hj hij ↦ hAdisj hi hj hij),
      ← Finset.sum_coe_sort C fun u ↦ #(A u)]
  have h3 : 3 ≤ ∑ _i : C, 1 := by simp; omega
  have hle : ∑ _i : C, 1 ≤ ∑ i : C, #(A i.1) :=
    Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr (hAne i.1 i.2)
  omega

lemma card_graftVert {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAne : ∀ i ∈ C, (A i).Nonempty)
    (hAdisj : (C : Set ℕ).PairwiseDisjoint A)
    (hAbi : C.biUnion A = L) :
    Fintype.card (GraftVert (L := L) C A) = Fintype.card (CladogramVert L) := by
  have h0not : ∀ i : C, (0 : ℕ) ∉ A i.1 := fun i h0 ↦
    h0L (hAbi ▸ Finset.mem_biUnion.mpr ⟨i.1, i.2, h0⟩)
  have hcardL : #L = ∑ i : C, #(A i.1) := by
    rw [← hAbi, Finset.card_biUnion (fun i hi j hj hij ↦ hAdisj hi hj hij),
      ← Finset.sum_coe_sort C fun u ↦ #(A u)]
  have h2L := two_le_card_of_partition C hC A hAne hAdisj hAbi
  have hsum : ∑ i : C, (#(insert 0 (A i.1)) - 2) = #L - #C := by
    have hterm : ∀ i : C, (#(insert 0 (A i.1)) - 2) + 1 = #(A i.1) := by
      intro i
      rw [Finset.card_insert_of_notMem (h0not i)]
      have hpos : 1 ≤ #(A i.1) := Finset.card_pos.mpr (hAne i.1 i.2)
      omega
    have htot := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      mul_one, ← hcardL] at htot
    omega
  rw [hcardL] at hsum
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe,
    card_cladogramVert h2L, hsum, hcardL]
  have hsum' : ∑ i : C, (#(insert 0 (A i.1)) - 2) = ∑ i : C, #(A i.1) - #C := hsum
  have hCle : #C ≤ ∑ i : C, #(A i.1) := by
    calc #C = ∑ _i : C, 1 := by simp
      _ ≤ ∑ i : C, #(A i.1) := Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr (hAne i.1 i.2)
  have hC' : 3 ≤ #C := hC
  omega

/-- Canonical vertex bijection identifying `GraftVert C A` with `CladogramVert L` while sending
`.inr (.inr a)` to `.inl a` for every leaf `a ∈ L`. -/
noncomputable def graftVertEquiv {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAne : ∀ i ∈ C, (A i).Nonempty)
    (hAdisj : (C : Set ℕ).PairwiseDisjoint A)
    (hAbi : C.biUnion A = L) :
    GraftVert (L := L) C A ≃ CladogramVert L := by
  have hcard := card_graftVert h0L C hC A hAne hAdisj hAbi
  have h2L := two_le_card_of_partition C hC A hAne hAdisj hAbi
  have hcard_int : Fintype.card
      (Fin (#C - 2) ⊕ (Σ i : C, Fin (#(insert 0 (A i.1)) - 2))) = #L - 2 := by
    have h1 : Fintype.card (GraftVert (L := L) C A) =
        Fintype.card (Fin (#C - 2) ⊕ (Σ i : C, Fin (#(insert 0 (A i.1)) - 2))) + #L := by
      simp only [Fintype.card_sum, Fintype.card_coe, Nat.add_assoc]
    rw [h1, card_cladogramVert h2L] at hcard
    omega
  let eqInt : (Fin (#C - 2) ⊕ (Σ i : C, Fin (#(insert 0 (A i.1)) - 2))) ≃ Fin (#L - 2) :=
    (Fintype.equivFin _).trans (finCongr hcard_int)
  exact (Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr eqInt (Equiv.refl {a : ℕ // a ∈ L})).trans (Equiv.sumComm _ _))

/-- `graftVertEquiv` maps `.inr (.inr a)` to leaf `.inl a`. -/
@[simp]
theorem graftVertEquiv_inr_inr {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAne : ∀ i ∈ C, (A i).Nonempty)
    (hAdisj : (C : Set ℕ).PairwiseDisjoint A)
    (hAbi : C.biUnion A = L) (a : {x : ℕ // x ∈ L}) :
    graftVertEquiv h0L C hC A hAne hAdisj hAbi (.inr (.inr a)) = .inl a := by
  simp [graftVertEquiv]

private lemma ncard_neighborSet_iso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (isoMap : G ≃g H) (v : V) : (H.neighborSet (isoMap v)).ncard = (G.neighborSet v).ncard := by
  have heq : H.neighborSet (isoMap v) = isoMap '' G.neighborSet v := by
    ext y
    exact ⟨fun hy ↦ ⟨isoMap.symm y, by simpa using isoMap.symm.apply_mem_neighborSet_iff.mpr hy,
      isoMap.apply_symm_apply y⟩, fun ⟨z, hz, hzy⟩ ↦ hzy ▸ isoMap.apply_mem_neighborSet_iff.mpr hz⟩
  rw [heq, Set.ncard_image_of_injective _ isoMap.injective]

private lemma embedColoredVert_eq_inr_inr {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAbi : C.biUnion A = L) (i : C)
    (w : CladogramVert (insert 0 (A i.1))) (a : {x : ℕ // x ∈ L}) :
    embedColoredVert C hC A hAbi i w = .inr (.inr a) ↔
      ∃ ha : a.1 ∈ A i.1, w = .inl ⟨a.1, Finset.mem_insert_of_mem ha⟩ := by
  have ha0 : a.1 ≠ 0 := fun h0 ↦ h0L (h0 ▸ a.2)
  cases w with
  | inl x =>
    rcases x with ⟨x, hx⟩
    simp only [embedColoredVert]
    split_ifs with hx0
    · simp only [Subtype.mk.injEq, Sum.inl.injEq, false_iff]
      rintro ⟨_, h⟩
      exact ha0 (h.symm.trans hx0)
    · simp only [Sum.inr.injEq, Subtype.mk.injEq, Sum.inl.injEq]
      refine ⟨fun hxa ↦ ?_, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
      subst hxa
      exact ⟨(Finset.mem_insert.mp hx).resolve_left hx0, rfl⟩
  | inr m =>
    simp [embedColoredVert]

private lemma embedColoredVert_eq_inr_inl {L : Finset ℕ}
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAbi : C.biUnion A = L) (i : C)
    (w : CladogramVert (insert 0 (A i.1))) (j : C) (m : Fin (#(insert 0 (A j.1)) - 2)) :
    embedColoredVert C hC A hAbi i w = .inr (.inl ⟨j, m⟩) ↔
      ∃ hij : i = j, w = .inr (hij ▸ m) := by
  cases w with
  | inl x =>
    simp only [embedColoredVert]
    split_ifs <;> simp
  | inr m₀ =>
    simp only [embedColoredVert, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, hm⟩
      exact ⟨rfl, eq_of_heq hm⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, heq_of_eq h⟩

private lemma walk_cons_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (q : G.Walk u v) :
    ∃ (z : V) (h : G.Adj u z) (r : G.Walk z v), q = Walk.cons h r := by
  cases q with
  | nil => exact (huv rfl).elim
  | cons h r => exact ⟨_, h, r, rfl⟩

theorem isCladogramGraph_graftSimpleGraph {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAne : ∀ i ∈ C, (A i).Nonempty)
    (hAdisj : (C : Set ℕ).PairwiseDisjoint A)
    (hAbi : C.biUnion A = L)
    (T : ∀ i : C, Cladogram (insert 0 (A i.1))) (S : Cladogram C) :
    IsCladogramGraph L
      ((graftSimpleGraph C hC A hAbi T S).map
        (graftVertEquiv h0L C hC A hAne hAdisj hAbi).toEmbedding) := by
  classical
  let eqv := graftVertEquiv h0L C hC A hAne hAdisj hAbi
  let H := graftSimpleGraph C hC A hAbi T S
  let iso : H ≃g H.map eqv.toEmbedding := Iso.map eqv H
  let GS := S.reprGraph
  let hGS := S.isCladogramGraph_reprGraph
  let uS : C → Fin (#C - 2) := fun i ↦ hGS.leafInternalNeighbor hC i
  let GT : ∀ i : C, SimpleGraph (CladogramVert (insert 0 (A i.1))) := fun i ↦ (T i).reprGraph
  let hGT : ∀ i : C, IsCladogramGraph (insert 0 (A i.1)) (GT i) :=
    fun i ↦ (T i).isCladogramGraph_reprGraph
  let zeroLeaf : ∀ i : C, {x : ℕ // x ∈ insert 0 (A i.1)} :=
    fun _ ↦ ⟨0, Finset.mem_insert_self 0 _⟩
  let rT : ∀ i : C, CladogramVert (insert 0 (A i.1)) :=
    fun i ↦ ((hGT i).existsUnique_adj_inl (zeroLeaf i)).choose
  let emb : ∀ i : C, CladogramVert (insert 0 (A i.1)) → GraftVert (L := L) C A :=
    embedColoredVert C hC A hAbi
  have hrT_adj : ∀ i : C, (GT i).Adj (.inl (zeroLeaf i)) (rT i) :=
    fun i ↦ ((hGT i).existsUnique_adj_inl (zeroLeaf i)).choose_spec.1
  have hrT_uniq : ∀ (i : C) (w : CladogramVert (insert 0 (A i.1))),
      (GT i).Adj (.inl (zeroLeaf i)) w ↔ w = rT i := fun i w ↦
    ⟨fun hw ↦ ((hGT i).existsUnique_adj_inl (zeroLeaf i)).choose_spec.2 w hw,
     fun hw ↦ hw ▸ hrT_adj i⟩
  have hemb_ne_inl : ∀ (i : C) (w : CladogramVert (insert 0 (A i.1))),
      w ≠ .inl (zeroLeaf i) → ∃ z, emb i w = .inr z := by
    intro i w hw
    cases w with
    | inl x =>
      have hx0 : x.1 ≠ 0 := fun h0 ↦ hw (congrArg Sum.inl (Subtype.ext h0))
      refine ⟨.inr ⟨x.1, hAbi ▸ Finset.mem_biUnion.mpr
        ⟨i.1, i.2, (Finset.mem_insert.mp x.2).resolve_left hx0⟩⟩, ?_⟩
      simp [emb, embedColoredVert, hx0]
    | inr m => exact ⟨.inl ⟨i, m⟩, rfl⟩
  have hemb_adj : ∀ (i : C) {w₁ w₂ : CladogramVert (insert 0 (A i.1))},
      w₁ ≠ .inl (zeroLeaf i) → w₂ ≠ .inl (zeroLeaf i) → (GT i).Adj w₁ w₂ →
      H.Adj (emb i w₁) (emb i w₂) := by
    intro i w₁ w₂ hw₁ hw₂ hadj
    rcases w₁ with ⟨a₁, ha₁⟩ | m₁ <;> rcases w₂ with ⟨a₂, ha₂⟩ | m₂
    · exfalso
      have ha1_0 : a₁ ≠ 0 := fun h0 ↦ hw₁ (congrArg Sum.inl (Subtype.ext h0))
      have ha2_0 : a₂ ≠ 0 := fun h0 ↦ hw₂ (congrArg Sum.inl (Subtype.ext h0))
      have ha1A : a₁ ∈ A i.1 := (Finset.mem_insert.mp ha₁).resolve_left ha1_0
      have ha2A : a₂ ∈ A i.1 := (Finset.mem_insert.mp ha₂).resolve_left ha2_0
      by_cases hle1 : #(A i.1) ≤ 1
      · have heq : a₁ = a₂ := Finset.card_le_one.mp hle1 a₁ ha1A a₂ ha2A
        subst heq
        exact (GT i).loopless.irrefl _ hadj
      · have h0 : (0 : ℕ) ∉ A i.1 := fun h0 ↦
          h0L (hAbi ▸ Finset.mem_biUnion.mpr ⟨i.1, i.2, h0⟩)
        exact (hGT i).not_adj_inl_inl
          (by rw [Finset.card_insert_of_notMem h0]; omega) ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hadj
    · have ha0 : a₁ ≠ 0 := fun h0 ↦ hw₁ (congrArg Sum.inl (Subtype.ext h0))
      have haA : a₁ ∈ A i.1 := (Finset.mem_insert.mp ha₁).resolve_left ha0
      change H.Adj (if h : a₁ = 0 then _ else _) (.inr (.inl ⟨i, m₂⟩))
      rw [dite_eq_right ha0]
      exact ⟨haA, hadj⟩
    · have ha0 : a₂ ≠ 0 := fun h0 ↦ hw₂ (congrArg Sum.inl (Subtype.ext h0))
      have haA : a₂ ∈ A i.1 := (Finset.mem_insert.mp ha₂).resolve_left ha0
      change H.Adj (.inr (.inl ⟨i, m₁⟩)) (if h : a₂ = 0 then _ else _)
      rw [dite_eq_right ha0]
      exact ⟨haA, hadj⟩
    · exact ⟨rfl, hadj⟩
  refine isCladogramGraph_of_connected_of_ncard_neighborSet
    (two_le_card_of_partition C hC A hAne hAdisj hAbi) ?_ ?_ ?_
  · rw [← iso.connected_iff]
    let v₀ : GraftVert (L := L) C A := .inl ⟨0, by omega⟩
    have _ : Nonempty (GraftVert (L := L) C A) := ⟨v₀⟩
    have hreach_inl : ∀ k : Fin (#C - 2), H.Reachable v₀ (.inl k) := by
      intro k
      have hconnS := (hGS.isTree_induce_range_inr hC).connected
      obtain ⟨p⟩ := hconnS ⟨.inr ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩ ⟨.inr k, k, rfl⟩
      cases p with
      | nil => exact Reachable.refl _
      | @cons _ v _ huv q' =>
        obtain ⟨kv, hkv⟩ := v.2
        have hrest : ∀ {x y : Set.range (Sum.inr : Fin (#C - 2) → CladogramVert C)}
            (q : (GS.induce (Set.range (Sum.inr : Fin (#C - 2) → CladogramVert C))).Walk x y),
            ∀ {kx ky}, x.1 = .inr kx → y.1 = .inr ky → H.Reachable (.inl kx) (.inl ky) := by
          intro x y q
          induction q with
          | nil =>
            intro kx ky hx hy
            cases Sum.inr.inj (hx.symm.trans hy)
            exact Reachable.refl _
          | @cons a b c hab _ ih =>
            intro kx kc ha hc
            obtain ⟨kb, hb⟩ := b.2
            have hab' : H.Adj (.inl kx) (.inl kb) := by
              change GS.Adj (.inr kx) (.inr kb)
              rw [← ha, hb]
              exact hab
            exact hab'.reachable.trans (ih hb.symm hc)
        have huv' : H.Adj (.inl ⟨0, by omega⟩) (.inl kv) := by
          change GS.Adj (.inr ⟨0, by omega⟩) (.inr kv)
          rw [hkv]
          exact huv
        exact huv'.reachable.trans (hrest q' hkv.symm rfl)
    have hreach_emb : ∀ (i : C) (w : CladogramVert (insert 0 (A i.1))),
        w ≠ .inl (zeroLeaf i) → H.Reachable v₀ (emb i w) := by
      intro i w hw
      have hrT_ne : rT i ≠ .inl (zeroLeaf i) := fun h ↦
        (GT i).loopless.irrefl (.inl (zeroLeaf i)) (h ▸ hrT_adj i)
      obtain ⟨z, hz⟩ := hemb_ne_inl i (rT i) hrT_ne
      have hadj_bridge : H.Adj (.inl (uS i)) (emb i (rT i)) := by
        rw [hz]
        exact ⟨i, rfl, hz⟩
      let hTree := (hGT i).isTree
      obtain ⟨p, hp⟩ := (hTree.existsUnique_path w (rT i)).exists
      have hnot0 : .inl (zeroLeaf i) ∉ p.support := by
        intro hmem
        let q₁ := p.takeUntil (.inl (zeroLeaf i)) hmem
        let q₂ := p.dropUntil (.inl (zeroLeaf i)) hmem
        have hspec : q₁.append q₂ = p := Walk.take_spec p hmem
        obtain ⟨z₁, hadj₁, r₁, hq₁⟩ := walk_cons_of_ne hw.symm q₁.reverse
        obtain ⟨z₂, hadj₂, r₂, hq₂⟩ := walk_cons_of_ne hrT_ne.symm q₂
        have hnodup : (q₁.support ++ q₂.support.tail).Nodup := by
          rw [← Walk.support_append, hspec]
          exact hp.support_nodup
        have hz₁_mem : z₁ ∈ q₁.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hq₁, Walk.support_cons]
          exact List.mem_cons_of_mem _ r₁.start_mem_support
        have hz₂_mem : z₁ ∈ q₂.support.tail := by
          rw [hq₂, Walk.support_cons, List.tail_cons, (hrT_uniq i z₁).mp hadj₁]
          exact r₂.end_mem_support
        exact List.disjoint_of_nodup_append hnodup hz₁_mem hz₂_mem
      have hwalk_emb : ∀ {u v : CladogramVert (insert 0 (A i.1))}
          (q : (GT i).Walk u v), .inl (zeroLeaf i) ∉ q.support →
          H.Reachable (emb i u) (emb i v) := by
        intro u v q hq
        induction q with
        | nil => exact Reachable.refl _
        | @cons u x v hux q' ih =>
          rw [Walk.support_cons, List.mem_cons, not_or] at hq
          exact (hemb_adj i (Ne.symm hq.1)
            (fun h ↦ hq.2 (h ▸ q'.start_mem_support)) hux).reachable.trans (ih hq.2)
      exact (hreach_inl (uS i)).trans (hadj_bridge.reachable.trans
        (hwalk_emb p hnot0).symm)
    refine ⟨fun v₁ v₂ ↦ ?_⟩
    have hfrom0 : ∀ v : GraftVert (L := L) C A, H.Reachable v₀ v := by
      rintro (k | (⟨i, m⟩ | a))
      · exact hreach_inl k
      · exact hreach_emb i (.inr m) (fun h ↦ by cases h)
      · have haL : a.1 ∈ C.biUnion A := hAbi ▸ a.2
        obtain ⟨i, hi, haA⟩ := Finset.mem_biUnion.mp haL
        have ha0 : a.1 ≠ 0 := fun h0 ↦ h0L (h0 ▸ a.2)
        have heq : emb ⟨i, hi⟩ (.inl ⟨a.1, Finset.mem_insert_of_mem haA⟩) = .inr (.inr a) := by
          simp [emb, embedColoredVert, ha0]
        rw [← heq]
        exact hreach_emb ⟨i, hi⟩ _ (fun h ↦ ha0 (congrArg Subtype.val (Sum.inl.inj h)))
    exact (hfrom0 v₁).symm.trans (hfrom0 v₂)
  · intro a
    have hphi_inl : iso (.inr (.inr a)) = .inl a :=
      graftVertEquiv_inr_inr h0L C hC A hAne hAdisj hAbi a
    rw [← hphi_inl, ncard_neighborSet_iso' iso]
    have haL : a.1 ∈ C.biUnion A := hAbi ▸ a.2
    obtain ⟨i, hi, haA⟩ := Finset.mem_biUnion.mp haL
    let ic : C := ⟨i, hi⟩
    have ha0 : a.1 ≠ 0 := fun h0 ↦ h0L (h0 ▸ a.2)
    have huniq_col : ∀ j : C, a.1 ∈ A j.1 → j = ic := fun j hj ↦ by
      by_contra hji
      exact Finset.disjoint_left.mp
        (hAdisj j.2 ic.2 (fun h ↦ hji (Subtype.ext h))) hj haA
    let aLeaf : {x : ℕ // x ∈ insert 0 (A ic.1)} := ⟨a.1, Finset.mem_insert_of_mem haA⟩
    obtain ⟨w₀, hw₀_adj, hw₀_uniq⟩ := (hGT ic).existsUnique_adj_inl aLeaf
    let target : GraftVert (L := L) C A :=
      if w₀ = .inl (zeroLeaf ic) then .inl (uS ic) else emb ic w₀
    have hneigh : H.neighborSet (.inr (.inr a)) = {target} := by
      ext v
      simp only [mem_neighborSet, Set.mem_singleton_iff]
      rcases v with k | (⟨j, m⟩ | b)
      · dsimp only [H, graftSimpleGraph]
        refine ⟨?_, ?_⟩
        · rintro ⟨j, rfl, hemb_eq⟩
          obtain ⟨haJ, hrT_eq⟩ :=
            (embedColoredVert_eq_inr_inr h0L C hC A hAbi j (rT j) a).mp hemb_eq
          obtain rfl := huniq_col j haJ
          have hw₀_eq : w₀ = .inl (zeroLeaf ic) :=
            (hw₀_uniq (.inl (zeroLeaf ic)) (hrT_eq ▸ hrT_adj ic).symm).symm
          simp [target, hw₀_eq, uS]
        · intro hk
          by_cases hw₀ : w₀ = .inl (zeroLeaf ic)
          · simp only [target, hw₀, ↓reduceIte, Sum.inl.injEq] at hk
            have hrT_eq : rT ic = .inl aLeaf :=
              ((hrT_uniq ic (.inl aLeaf)).mp (hw₀ ▸ hw₀_adj.symm)).symm
            exact ⟨ic, hk.symm, (embedColoredVert_eq_inr_inr h0L C hC A hAbi ic (rT ic) a).mpr
              ⟨haA, hrT_eq⟩⟩
          · simp only [target, hw₀, ↓reduceIte] at hk
            obtain ⟨z, hz⟩ := hemb_ne_inl ic w₀ hw₀
            rw [hz] at hk
            cases hk
      · dsimp only [H, graftSimpleGraph]
        refine ⟨?_, ?_⟩
        · rintro ⟨haJ, hadj⟩
          obtain rfl := huniq_col j haJ
          have hw₀_eq : w₀ = .inr m := (hw₀_uniq (.inr m) hadj).symm
          simp [target, hw₀_eq, emb, embedColoredVert]
        · intro hv
          by_cases hw₀ : w₀ = .inl (zeroLeaf ic)
          · simp [target, hw₀] at hv
          · simp only [target, hw₀, ↓reduceIte] at hv
            generalize hw₀' : w₀ = w at hw₀ hw₀_adj hv
            rcases w with x | m₀
            · exfalso
              have hx0 : x.1 ≠ 0 := fun h0 ↦ hw₀ (congrArg Sum.inl (Subtype.ext h0))
              simp [emb, embedColoredVert, hx0] at hv
            · simp only [emb, embedColoredVert, Sum.inr.injEq, Sum.inl.injEq,
                Sigma.mk.inj_iff] at hv
              obtain ⟨rfl, rfl⟩ := hv
              exact ⟨haA, hw₀_adj⟩
      · dsimp only [H, graftSimpleGraph]
        refine ⟨False.elim, fun hb ↦ ?_⟩
        by_cases hw₀ : w₀ = .inl (zeroLeaf ic)
        · simp [target, hw₀] at hb
        · simp only [target, hw₀, ↓reduceIte] at hb
          obtain ⟨ha_ic, hw₀_eq⟩ :=
            (embedColoredVert_eq_inr_inr h0L C hC A hAbi ic w₀ b).mp hb.symm
          by_cases hle1 : #(A ic.1) ≤ 1
          · have hba : b = a := Subtype.ext (Finset.card_le_one.mp hle1 b.1 ha_ic a.1 haA)
            subst hba
            exact (GT ic).loopless.irrefl (.inl aLeaf) (hw₀_eq ▸ hw₀_adj)
          · have h0 : (0 : ℕ) ∉ A ic.1 := fun h0 ↦
              h0L (hAbi ▸ Finset.mem_biUnion.mpr ⟨ic.1, ic.2, h0⟩)
            exact (hGT ic).not_adj_inl_inl
              (by rw [Finset.card_insert_of_notMem h0]; omega)
              aLeaf ⟨b.1, Finset.mem_insert_of_mem ha_ic⟩ (hw₀_eq ▸ hw₀_adj)
    rw [hneigh, Set.ncard_singleton]
  · intro idx
    obtain ⟨v, hv⟩ := eqv.surjective (.inr idx)
    rw [← hv]
    change ((H.map eqv.toEmbedding).neighborSet (iso v)).ncard = 3
    rw [ncard_neighborSet_iso' iso]
    rcases v with k | (⟨i, m⟩ | a)
    · let gMap : CladogramVert C → GraftVert (L := L) C A
        | .inr k' => .inl k'
        | .inl i => emb i (rT i)
      have hgMap_inj : Function.Injective gMap := by
        intro w₁ w₂ h
        rcases w₁ with i₁ | k₁ <;> rcases w₂ with i₂ | k₂
        · have hrT₁ : rT i₁ ≠ .inl (zeroLeaf i₁) := fun h0 ↦
            (GT i₁).loopless.irrefl (.inl (zeroLeaf i₁)) (h0 ▸ hrT_adj i₁)
          have hrT₂ : rT i₂ ≠ .inl (zeroLeaf i₂) := fun h0 ↦
            (GT i₂).loopless.irrefl (.inl (zeroLeaf i₂)) (h0 ▸ hrT_adj i₂)
          dsimp only [gMap] at h
          generalize h1 : rT i₁ = r₁ at hrT₁ h
          generalize h2 : rT i₂ = r₂ at hrT₂ h
          rcases r₁ with ⟨x₁, hx₁⟩ | m₁ <;> rcases r₂ with ⟨x₂, hx₂⟩ | m₂
          · have hx1_0 : x₁ ≠ 0 := fun h0 ↦ hrT₁ (congrArg Sum.inl (Subtype.ext h0))
            have hx2_0 : x₂ ≠ 0 := fun h0 ↦ hrT₂ (congrArg Sum.inl (Subtype.ext h0))
            simp only [emb, embedColoredVert, hx1_0, hx2_0, ↓reduceDIte,
              Sum.inr.injEq, Subtype.mk.injEq] at h
            subst h
            have hx1A : x₁ ∈ A i₁.1 := (Finset.mem_insert.mp hx₁).resolve_left hx1_0
            have hx2A : x₁ ∈ A i₂.1 := (Finset.mem_insert.mp hx₂).resolve_left hx2_0
            by_contra hne
            exact Finset.disjoint_left.mp
              (hAdisj i₁.2 i₂.2 (fun h0 ↦ hne (congrArg Sum.inl (Subtype.ext h0)))) hx1A hx2A
          · simp [emb, embedColoredVert,
              show x₁ ≠ 0 from fun h0 ↦ hrT₁ (congrArg Sum.inl (Subtype.ext h0))] at h
          · simp [emb, embedColoredVert,
              show x₂ ≠ 0 from fun h0 ↦ hrT₂ (congrArg Sum.inl (Subtype.ext h0))] at h
          · simp only [emb, embedColoredVert, Sum.inr.injEq, Sum.inl.injEq,
              Sigma.mk.inj_iff] at h
            exact congrArg Sum.inl h.1
        · exfalso
          have hrT₁ : rT i₁ ≠ .inl (zeroLeaf i₁) := fun h0 ↦
            (GT i₁).loopless.irrefl (.inl (zeroLeaf i₁)) (h0 ▸ hrT_adj i₁)
          obtain ⟨z, hz⟩ := hemb_ne_inl i₁ (rT i₁) hrT₁
          dsimp only [gMap] at h
          rw [hz] at h
          cases h
        · exfalso
          have hrT₂ : rT i₂ ≠ .inl (zeroLeaf i₂) := fun h0 ↦
            (GT i₂).loopless.irrefl (.inl (zeroLeaf i₂)) (h0 ▸ hrT_adj i₂)
          obtain ⟨z, hz⟩ := hemb_ne_inl i₂ (rT i₂) hrT₂
          dsimp only [gMap] at h
          rw [hz] at h
          cases h
        · exact congrArg Sum.inr (Sum.inl.inj h)
      have himg : H.neighborSet (.inl k) = gMap '' GS.neighborSet (.inr k) := by
        ext v
        simp only [mem_neighborSet, Set.mem_image]
        rcases v with k' | w
        · dsimp only [H, graftSimpleGraph]
          refine ⟨fun hadj ↦ ⟨.inr k', hadj, rfl⟩, ?_⟩
          rintro ⟨u, hadj, hgMapu⟩
          rcases u with i | k₀
          · exfalso
            have hrT_ne : rT i ≠ .inl (zeroLeaf i) := fun h0 ↦
              (GT i).loopless.irrefl (.inl (zeroLeaf i)) (h0 ▸ hrT_adj i)
            obtain ⟨z, hz⟩ := hemb_ne_inl i (rT i) hrT_ne
            dsimp only [gMap] at hgMapu
            rw [hz] at hgMapu
            cases hgMapu
          · simp only [gMap, Sum.inl.injEq] at hgMapu
            exact hgMapu ▸ hadj
        · dsimp only [H, graftSimpleGraph]
          refine ⟨?_, ?_⟩
          · rintro ⟨i, rfl, hemb_eq⟩
            exact ⟨.inl i, (hGS.adj_leafInternalNeighbor hC i).symm, hemb_eq⟩
          · rintro ⟨u, hadj, hgMapu⟩
            rcases u with i | k₀
            · refine ⟨i, ?_, hgMapu⟩
              exact (hGS.eq_leafInternalNeighbor_of_adj hC hadj.symm).symm
            · simp [gMap] at hgMapu
      rw [himg, Set.ncard_image_of_injective _ hgMap_inj]
      exact hGS.ncard_neighborSet_inr k
    · let fMap : CladogramVert (insert 0 (A i.1)) → GraftVert (L := L) C A :=
        fun w ↦ if w = .inl (zeroLeaf i) then .inl (uS i) else emb i w
      have hfMap_inj : Function.Injective fMap := by
        intro w₁ w₂ h
        dsimp only [fMap] at h
        split_ifs at h with h1 h2 h2
        · exact h1.trans h2.symm
        · exfalso
          obtain ⟨z, hz⟩ := hemb_ne_inl i w₂ h2
          rw [hz] at h
          cases h
        · exfalso
          obtain ⟨z, hz⟩ := hemb_ne_inl i w₁ h1
          rw [hz] at h
          cases h
        · rcases w₁ with ⟨a₁, ha₁⟩ | m₁ <;> rcases w₂ with ⟨a₂, ha₂⟩ | m₂
          · have ha1 : a₁ ≠ 0 := fun h0 ↦ h1 (congrArg Sum.inl (Subtype.ext h0))
            have ha2 : a₂ ≠ 0 := fun h0 ↦ h2 (congrArg Sum.inl (Subtype.ext h0))
            simp only [emb, embedColoredVert, ha1, ha2, ↓reduceDIte, Sum.inr.injEq,
              Subtype.mk.injEq] at h
            exact congrArg Sum.inl (Subtype.ext h)
          · simp [emb, embedColoredVert,
              show a₁ ≠ 0 from fun h0 ↦ h1 (congrArg Sum.inl (Subtype.ext h0))] at h
          · simp [emb, embedColoredVert,
              show a₂ ≠ 0 from fun h0 ↦ h2 (congrArg Sum.inl (Subtype.ext h0))] at h
          · simp only [emb, embedColoredVert, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff,
              heq_eq_eq] at h
            exact congrArg Sum.inr h.2
      have himg : H.neighborSet (.inr (.inl ⟨i, m⟩)) = fMap '' (GT i).neighborSet (.inr m) := by
        ext v
        simp only [mem_neighborSet, Set.mem_image]
        rcases v with k | (⟨j, m'⟩ | a)
        · dsimp only [H, graftSimpleGraph]
          refine ⟨?_, ?_⟩
          · rintro ⟨j, rfl, hemb_eq⟩
            obtain ⟨rfl, hrT_eq⟩ :=
              (embedColoredVert_eq_inr_inl C hC A hAbi j (rT j) i m).mp hemb_eq
            exact ⟨.inl (zeroLeaf j), (hrT_eq ▸ hrT_adj j).symm, by simp [fMap, uS]⟩
          · rintro ⟨w, hadj, hfMapw⟩
            dsimp only [fMap] at hfMapw
            split_ifs at hfMapw with hw0
            · rw [hw0] at hadj
              have hrT_eq : rT i = .inr m := ((hrT_uniq i (.inr m)).mp hadj.symm).symm
              simp only [Sum.inl.injEq] at hfMapw
              refine ⟨i, ?_,
                (embedColoredVert_eq_inr_inl C hC A hAbi i (rT i) i m).mpr ⟨rfl, hrT_eq⟩⟩
              exact hfMapw
            · exfalso
              obtain ⟨z, hz⟩ := hemb_ne_inl i w hw0
              rw [hz] at hfMapw
              cases hfMapw
        · dsimp only [H, graftSimpleGraph]
          refine ⟨?_, ?_⟩
          · rintro ⟨rfl, hadj⟩
            refine ⟨.inr m', hadj, ?_⟩
            simp [fMap, emb, embedColoredVert]
          · rintro ⟨w, hadj, hfMapw⟩
            dsimp only [fMap] at hfMapw
            split_ifs at hfMapw with hw0
            rcases w with x | m₀
            · exfalso
              have hx0 : x.1 ≠ 0 := fun h0 ↦ hw0 (congrArg Sum.inl (Subtype.ext h0))
              simp [emb, embedColoredVert, hx0] at hfMapw
            · simp only [emb, embedColoredVert, Sum.inr.injEq, Sum.inl.injEq,
                Sigma.mk.inj_iff] at hfMapw
              obtain ⟨rfl, hm₀⟩ := hfMapw
              obtain rfl := eq_of_heq hm₀
              exact ⟨rfl, hadj⟩
        · dsimp only [H, graftSimpleGraph]
          refine ⟨?_, ?_⟩
          · rintro ⟨haA, hadj⟩
            have ha0 : a.1 ≠ 0 := fun h0 ↦ h0L (h0 ▸ a.2)
            refine ⟨.inl ⟨a.1, Finset.mem_insert_of_mem haA⟩, hadj, ?_⟩
            have hne : (.inl ⟨a.1, Finset.mem_insert_of_mem haA⟩ :
                CladogramVert (insert 0 (A i.1))) ≠ .inl (zeroLeaf i) :=
              fun h ↦ ha0 (congrArg Subtype.val (Sum.inl.inj h))
            simp [fMap, hne, emb, embedColoredVert, ha0]
          · rintro ⟨w, hadj, hfMapw⟩
            dsimp only [fMap] at hfMapw
            split_ifs at hfMapw with hw0
            rcases w with ⟨x, hx⟩ | m₀
            · have hx0 : x ≠ 0 := fun h0 ↦ hw0 (congrArg Sum.inl (Subtype.ext h0))
              simp only [emb, embedColoredVert, hx0, ↓reduceDIte, Sum.inr.injEq] at hfMapw
              subst hfMapw
              exact ⟨(Finset.mem_insert.mp hx).resolve_left hx0, hadj⟩
            · simp [emb, embedColoredVert] at hfMapw
      rw [himg, Set.ncard_image_of_injective _ hfMap_inj]
      exact (hGT i).ncard_neighborSet_inr m
    · exfalso
      rw [graftVertEquiv_inr_inr] at hv
      cases hv

/-- Graft monochromatic subtrees `T i : Cladogram (insert 0 (A i))` onto an uncolored skeleton
`S : Cladogram C` to produce a single uncolored cladogram on `L = C.biUnion A`. -/
noncomputable def graftCladogram {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAne : ∀ i ∈ C, (A i).Nonempty)
    (hAdisj : (C : Set ℕ).PairwiseDisjoint A)
    (hAbi : C.biUnion A = L)
    (T : ∀ i : C, Cladogram (insert 0 (A i.1))) (S : Cladogram C) : Cladogram L :=
  Cladogram.mk _ (isCladogramGraph_graftSimpleGraph h0L C hC A hAne hAdisj hAbi T S)

/-- Definitional unfolding of `graftCladogram`. -/
theorem graftCladogram_def {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAne : ∀ i ∈ C, (A i).Nonempty)
    (hAdisj : (C : Set ℕ).PairwiseDisjoint A)
    (hAbi : C.biUnion A = L)
    (T : ∀ i : C, Cladogram (insert 0 (A i.1))) (S : Cladogram C) :
    graftCladogram h0L C hC A hAne hAdisj hAbi T S =
      Cladogram.mk _ (isCladogramGraph_graftSimpleGraph h0L C hC A hAne hAdisj hAbi T S) := rfl

/-- Color-forgetting projection from colored cladograms $\widetilde{\mathcal{C}}_n$ to
uncolored cladograms $\mathcal{C}_n$. -/
noncomputable def ColoredCladogram.forgetColors {n : ℕ} (X : ColoredCladogram n) : CladogramN n :=
  graftCladogram (by simp) X.activeColors X.three_le_card_activeColors X.leafSet
    X.leafSet_nonempty X.pairwiseDisjoint_leafSet X.biUnion_leafSet X.coloredTree X.skeleton

/-- Definitional unfolding of `ColoredCladogram.forgetColors`. -/
theorem ColoredCladogram.forgetColors_def {n : ℕ} (X : ColoredCladogram n) :
    X.forgetColors =
      graftCladogram (by simp) X.activeColors X.three_le_card_activeColors X.leafSet
        X.leafSet_nonempty X.pairwiseDisjoint_leafSet X.biUnion_leafSet X.coloredTree
        X.skeleton := rfl

/-- Forgetting colors after $\mathrm{AddColors}(x)$ recovers $x$ identically. -/
@[simp]
theorem forgetColors_addColors {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    (addColors hn x).forgetColors = x := by
  let X := addColors hn x
  have h0L : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  let eqv := graftVertEquiv h0L X.activeColors X.three_le_card_activeColors X.leafSet
    X.leafSet_nonempty X.pairwiseDisjoint_leafSet X.biUnion_leafSet
  let H := graftSimpleGraph X.activeColors X.three_le_card_activeColors X.leafSet
    X.biUnion_leafSet X.coloredTree X.skeleton
  rw [ColoredCladogram.forgetColors, graftCladogram]
  rw [← x.mk_reprGraph, Cladogram.mk_eq_mk_iff]
  have hempty : ∀ i : X.activeColors, IsEmpty (Fin (#(insert 0 (X.leafSet i.1)) - 2)) := by
    intro i
    have hi : i.1 ∈ Finset.Icc 1 n := i.2
    have h0 : (0 : ℕ) ∉ ({i.1} : Finset ℕ) := by
      simp only [Finset.mem_Icc] at hi
      simp; omega
    have hcard : #(insert 0 (X.leafSet i.1)) = 2 := by
      simp [X, hi, Finset.card_insert_of_notMem h0]
    rw [hcard]
    exact ⟨fun m ↦ Nat.not_lt_zero m.1 m.2⟩
  let toVert : GraftVert (L := Finset.Icc 1 n) X.activeColors X.leafSet →
      CladogramVert (Finset.Icc 1 n)
    | .inl k => .inr k
    | .inr (.inl ⟨i, m⟩) => (hempty i).elim m
    | .inr (.inr a) => .inl a
  have hbij : Function.Bijective toVert := by
    refine ⟨fun v₁ v₂ h ↦ ?_, fun w ↦ ?_⟩
    · rcases v₁ with k₁ | (⟨i₁, m₁⟩ | a₁) <;> rcases v₂ with k₂ | (⟨i₂, m₂⟩ | a₂)
      · exact congrArg Sum.inl (Sum.inr.inj h)
      · exact (hempty i₂).elim m₂
      · cases h
      · exact (hempty i₁).elim m₁
      · exact (hempty i₁).elim m₁
      · exact (hempty i₁).elim m₁
      · cases h
      · exact (hempty i₂).elim m₂
      · exact congrArg (fun z ↦ Sum.inr (Sum.inr z)) (Sum.inl.inj h)
    · rcases w with a | k
      · exact ⟨.inr (.inr a), rfl⟩
      · exact ⟨.inl k, rfl⟩
  let fEquiv : GraftVert (L := Finset.Icc 1 n) X.activeColors X.leafSet ≃
      CladogramVert (Finset.Icc 1 n) := Equiv.ofBijective toVert hbij
  have hGT_rT : ∀ i : X.activeColors,
      embedColoredVert X.activeColors X.three_le_card_activeColors X.leafSet
        X.biUnion_leafSet i
        ((((X.coloredTree i).isCladogramGraph_reprGraph).existsUnique_adj_inl
          ⟨0, Finset.mem_insert_self 0 _⟩).choose) = .inr (.inr i) := by
    intro i
    let hGT := (X.coloredTree i).isCladogramGraph_reprGraph
    let z0 : {y : ℕ // y ∈ insert 0 (X.leafSet i.1)} := ⟨0, Finset.mem_insert_self 0 _⟩
    let r := (hGT.existsUnique_adj_inl z0).choose
    have hadj : (X.coloredTree i).reprGraph.Adj (.inl z0) r :=
      (hGT.existsUnique_adj_inl z0).choose_spec.1
    change embedColoredVert X.activeColors X.three_le_card_activeColors X.leafSet
      X.biUnion_leafSet i r = .inr (.inr i)
    dsimp only [r, z0] at hadj ⊢
    generalize hr : (hGT.existsUnique_adj_inl ⟨0, Finset.mem_insert_self 0 _⟩).choose = r₀
      at hadj ⊢
    rcases r₀ with ⟨y, hy⟩ | m
    · have hy0 : y ≠ 0 := fun h0 ↦
        (X.coloredTree i).reprGraph.loopless.irrefl (.inl z0)
          (by have : (⟨y, hy⟩ : {z // z ∈ insert 0 (X.leafSet i.1)}) = z0 := Subtype.ext h0
              rwa [this] at hadj)
      have hyA : y ∈ X.leafSet i.1 := (Finset.mem_insert.mp hy).resolve_left hy0
      have hy_eq : y = i.1 := by
        have hi : i.1 ∈ Finset.Icc 1 n := i.2
        simpa [X, hi] using hyA
      simp only [embedColoredVert, hy0, ↓reduceDIte, Sum.inr.injEq]
      exact congrArg Sum.inr (Subtype.ext hy_eq)
    · exact (hempty i).elim m
  have hadj_iff : ∀ v₁ v₂, x.reprGraph.Adj (fEquiv v₁) (fEquiv v₂) ↔ H.Adj v₁ v₂ := by
    intro v₁ v₂
    rcases v₁ with k₁ | (⟨i₁, m₁⟩ | a₁) <;> rcases v₂ with k₂ | (⟨i₂, m₂⟩ | a₂)
    · rfl
    · exact (hempty i₂).elim m₂
    · change x.reprGraph.Adj (.inr k₁) (.inl a₂) ↔
        ∃ i : X.activeColors, x.isCladogramGraph_reprGraph.leafInternalNeighbor
          (by simp; omega) i = k₁ ∧
          embedColoredVert X.activeColors X.three_le_card_activeColors X.leafSet
            X.biUnion_leafSet i _ = .inr (.inr a₂)
      simp_rw [hGT_rT]
      refine ⟨fun hadj ↦ ⟨a₂,
        (x.isCladogramGraph_reprGraph.eq_leafInternalNeighbor_of_adj (by simp; omega)
          hadj.symm).symm, rfl⟩, ?_⟩
      rintro ⟨i, hk, ha⟩
      have hi_eq : i = a₂ := Sum.inr.inj (Sum.inr.inj ha)
      subst hi_eq hk
      exact (x.isCladogramGraph_reprGraph.adj_leafInternalNeighbor (by simp; omega) i).symm
    · exact (hempty i₁).elim m₁
    · exact (hempty i₁).elim m₁
    · exact (hempty i₁).elim m₁
    · change x.reprGraph.Adj (.inl a₁) (.inr k₂) ↔
        ∃ i : X.activeColors, x.isCladogramGraph_reprGraph.leafInternalNeighbor
          (by simp; omega) i = k₂ ∧
          embedColoredVert X.activeColors X.three_le_card_activeColors X.leafSet
            X.biUnion_leafSet i _ = .inr (.inr a₁)
      simp_rw [hGT_rT]
      refine ⟨fun hadj ↦ ⟨a₁,
        (x.isCladogramGraph_reprGraph.eq_leafInternalNeighbor_of_adj (by simp; omega)
          hadj).symm, rfl⟩, ?_⟩
      rintro ⟨i, hk, ha⟩
      have hi_eq : i = a₁ := Sum.inr.inj (Sum.inr.inj ha)
      subst hi_eq hk
      exact x.isCladogramGraph_reprGraph.adj_leafInternalNeighbor (by simp; omega) i
    · exact (hempty i₂).elim m₂
    · change x.reprGraph.Adj (.inl a₁) (.inl a₂) ↔ False
      exact iff_of_false
        (x.isCladogramGraph_reprGraph.not_adj_inl_inl (by simp; omega) a₁ a₂) id
  let isoH : H.map eqv.toEmbedding ≃g x.reprGraph :=
    (Iso.map eqv H).symm.trans { toEquiv := fEquiv, map_rel_iff' := fun {v₁ v₂} ↦ hadj_iff v₁ v₂ }
  dsimp only [eqv, H, X] at isoH
  rw [x.mk_reprGraph]
  refine ⟨⟨isoH, fun a ↦ ?_⟩⟩
  change fEquiv (eqv.symm (.inl a)) = .inl a
  rw [← graftVertEquiv_inr_inr h0L X.activeColors X.three_le_card_activeColors X.leafSet
    X.leafSet_nonempty X.pairwiseDisjoint_leafSet X.biUnion_leafSet a, eqv.symm_apply_apply]
  rfl

end Grafting

end Papers.arxiv_2609_16955
