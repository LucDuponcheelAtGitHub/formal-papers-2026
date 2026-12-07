module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.ColoredLift
public import Papers.arxiv_2609_16955.CouplingTime

/-!
# Projection of the Colored Markov Chain onto the Aldous Chain

This module proves that the color-forgetting projection `ColoredCladogram.forgetColors` projects
each half-step of the colored Markov chain on $\widetilde{\mathcal{C}}_n$ onto the corresponding
half-step of the uncolored Aldous chain on $\mathcal{C}_n$ (`Section 2.2`), and deduces the
exact Markov-chain intertwining `sum_coloredMatrix_forgetColors_eq_aldousMatrix` and
`coloredKernel_map_forgetColors_of_four_le`.

## Main declarations

- `HalfStepColoredState.forgetColors_of_insertOnColorTree`: commutation of `forgetColors` when
  inserting the removed leaf into an existing monochromatic subtree.
- `HalfStepColoredState.forgetColors_insertColorLeaf`: commutation of `forgetColors` with the
  second colored half-step across the canonical edge bijection `HalfStepColoredState.edgeEquiv`.
- `ColoredCladogram.forgetColors_halfStep`: commutation of `forgetColors` with the first colored
  half-step `ColoredCladogram.halfStep`.
- `sum_coloredMatrix_forgetColors_eq_aldousMatrix`, `aldousKernel`,
  `coloredKernel_map_forgetColors_of_four_le`: matrix and Markov-kernel intertwining of the
  colored chain over the Aldous chain on $\mathcal{C}_n$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`),
Section 2.2 (`\label{s: colored steps}`, lines 1041–1453).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Finset Matrix
open Finset MeasureTheory PhylogeneticTree ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Monochromatic Subtree Insertion Bridge -/

private lemma graftSimpleGraph_adj_embedColoredVert_iff {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ)
    (hAdisj : (C : Set ℕ).PairwiseDisjoint A) (hAbi : C.biUnion A = L)
    (T : ∀ i : C, Cladogram (insert 0 (A i.1))) (S : Cladogram C)
    {j₁ j₂ : C} {v₁ : CladogramVert (insert 0 (A j₁.1))}
    {v₂ : CladogramVert (insert 0 (A j₂.1))}
    (hv₁ : v₁ ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩)
    (hv₂ : v₂ ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩) :
    (graftSimpleGraph C hC A hAbi T S).Adj
        (embedColoredVert C hC A hAbi j₁ v₁) (embedColoredVert C hC A hAbi j₂ v₂) ↔
      ∃ h : j₁ = j₂, (T j₁).reprGraph.Adj v₁ (h ▸ v₂) := by
  rcases v₁ with ⟨a₁, ha₁⟩ | m₁ <;> rcases v₂ with ⟨a₂, ha₂⟩ | m₂
  · have ha1 : a₁ ≠ 0 := fun h0 ↦ hv₁ (congrArg Sum.inl (Subtype.ext h0))
    have ha2 : a₂ ≠ 0 := fun h0 ↦ hv₂ (congrArg Sum.inl (Subtype.ext h0))
    rw [embedColoredVert_inl_ne_zero C hC A hAbi j₁ ha₁ ha1,
      embedColoredVert_inl_ne_zero C hC A hAbi j₂ ha₂ ha2]
    refine iff_of_false id ?_
    rintro ⟨rfl, hadj⟩
    have ha1A : a₁ ∈ A j₁.1 := (Finset.mem_insert.mp ha₁).resolve_left ha1
    have ha2A : a₂ ∈ A j₁.1 := (Finset.mem_insert.mp ha₂).resolve_left ha2
    by_cases hle1 : #(A j₁.1) ≤ 1
    · obtain rfl : a₁ = a₂ := Finset.card_le_one.mp hle1 a₁ ha1A a₂ ha2A
      exact (T j₁).reprGraph.loopless.irrefl _ hadj
    · have h0A : (0 : ℕ) ∉ A j₁.1 := fun h0 ↦
        h0L (hAbi ▸ Finset.mem_biUnion.mpr ⟨j₁.1, j₁.2, h0⟩)
      exact (T j₁).isCladogramGraph_reprGraph.not_adj_inl_inl
        (by rw [Finset.card_insert_of_notMem h0A]; omega) ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ hadj
  · have ha1 : a₁ ≠ 0 := fun h0 ↦ hv₁ (congrArg Sum.inl (Subtype.ext h0))
    have ha1A : a₁ ∈ A j₁.1 := (Finset.mem_insert.mp ha₁).resolve_left ha1
    rw [embedColoredVert_inl_ne_zero C hC A hAbi j₁ ha₁ ha1, embedColoredVert_inr]
    change (∃ ha : a₁ ∈ A j₂.1,
        (T j₂).reprGraph.Adj (.inl ⟨a₁, Finset.mem_insert_of_mem ha⟩) (.inr m₂)) ↔
      ∃ h : j₁ = j₂, (T j₁).reprGraph.Adj (.inl ⟨a₁, ha₁⟩) (h ▸ .inr m₂)
    constructor
    · rintro ⟨ha2A, hadj⟩
      have hj : j₁ = j₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (hAdisj j₁.2 j₂.2 (fun h ↦ hne (Subtype.ext h))) ha1A ha2A
      subst hj
      exact ⟨rfl, hadj⟩
    · rintro ⟨rfl, hadj⟩
      exact ⟨ha1A, hadj⟩
  · have ha2 : a₂ ≠ 0 := fun h0 ↦ hv₂ (congrArg Sum.inl (Subtype.ext h0))
    have ha2A : a₂ ∈ A j₂.1 := (Finset.mem_insert.mp ha₂).resolve_left ha2
    rw [embedColoredVert_inr, embedColoredVert_inl_ne_zero C hC A hAbi j₂ ha₂ ha2]
    change (∃ ha : a₂ ∈ A j₁.1,
        (T j₁).reprGraph.Adj (.inr m₁) (.inl ⟨a₂, Finset.mem_insert_of_mem ha⟩)) ↔
      ∃ h : j₁ = j₂, (T j₁).reprGraph.Adj (.inr m₁) (h ▸ .inl ⟨a₂, ha₂⟩)
    constructor
    · rintro ⟨ha1A, hadj⟩
      have hj : j₁ = j₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (hAdisj j₁.2 j₂.2 (fun h ↦ hne (Subtype.ext h))) ha1A ha2A
      subst hj
      exact ⟨rfl, hadj⟩
    · rintro ⟨rfl, hadj⟩
      exact ⟨ha2A, hadj⟩
  · rw [embedColoredVert_inr, embedColoredVert_inr]
    constructor <;> rintro ⟨rfl, hadj⟩ <;> exact ⟨rfl, hadj⟩

private lemma exists_embedColoredVert_eq_inr {L : Finset ℕ} (h0L : (0 : ℕ) ∉ L)
    (C : Finset ℕ) (hC : 3 ≤ #C) (A : ℕ → Finset ℕ) (hAbi : C.biUnion A = L)
    (z : (Σ i : C, Fin (#(insert 0 (A i.1)) - 2)) ⊕ {a : ℕ // a ∈ L}) :
    ∃ (j : C) (w : CladogramVert (insert 0 (A j.1))),
      w ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ ∧
        embedColoredVert C hC A hAbi j w = .inr z := by
  rcases z with ⟨j, m⟩ | a
  · exact ⟨j, .inr m, (fun h ↦ by cases h), rfl⟩
  · have haL : a.1 ∈ C.biUnion A := hAbi ▸ a.2
    obtain ⟨j, hj, haA⟩ := Finset.mem_biUnion.mp haL
    have ha0 : a.1 ≠ 0 := fun h0 ↦ h0L (h0 ▸ a.2)
    refine ⟨⟨j, hj⟩, .inl ⟨a.1, Finset.mem_insert_of_mem haA⟩, ?_, ?_⟩
    · intro h; exact ha0 (congrArg Subtype.val (Sum.inl.inj h))
    · rw [embedColoredVert_inl_ne_zero C hC A hAbi ⟨j, hj⟩ _ ha0]

private lemma reprGraph_edge_eq_of_mem_inl_zero {A : Finset ℕ} (T : Cladogram (insert 0 A))
    (e : T.reprGraph.edgeSet) :
    let z0 : {a : ℕ // a ∈ insert 0 A} := ⟨0, Finset.mem_insert_self 0 A⟩
    (.inl z0 : CladogramVert (insert 0 A)) ∈ e.1 →
      e.1 = s(.inl z0, (T.isCladogramGraph_reprGraph.existsUnique_adj_inl z0).choose) := by
  intro z0 hz0
  rcases e with ⟨e_val, he_mem⟩
  induction e_val using Sym2.ind with
  | h a b =>
    have huniq := (T.isCladogramGraph_reprGraph.existsUnique_adj_inl z0).choose_spec.2
    rcases Sym2.mem_iff.mp hz0 with rfl | rfl
    · exact congrArg (fun x ↦ s(.inl z0, x)) (huniq b he_mem)
    · exact Sym2.eq_swap.trans (congrArg (fun x ↦ s(.inl z0, x)) (huniq a he_mem.symm))

/-- The removed leaf `X'.removedLeaf.1` cannot belong to `insert 0 (X'.leafSet i.1)`. -/
theorem removedLeaf_notMem_insert_leafSet {n : ℕ} (X' : HalfStepColoredState n)
    (i : X'.activeColors) : X'.removedLeaf.1 ∉ insert 0 (X'.leafSet i.1) := by
  simp only [Finset.mem_insert, not_or]
  refine ⟨?_, fun hm ↦ (Finset.mem_erase.mp (X'.leafSet_subset_erase i.1 hm)).1 rfl⟩
  have hmem := Finset.mem_Icc.mp X'.removedLeaf.2
  omega

private lemma insertLeafAux_adj_inl_inr_iff {V : Type*} (G' : SimpleGraph V) (e : G'.edgeSet)
    (u : V) (b : Bool) : (insertLeafAux G' e).Adj (.inl u) (.inr b) ↔ b = false ∧ u ∈ e.1 :=
  Iff.rfl

private lemma insertLeafAux_adj_inr_inl_iff {V : Type*} (G' : SimpleGraph V) (e : G'.edgeSet)
    (b : Bool) (v : V) : (insertLeafAux G' e).Adj (.inr b) (.inl v) ↔ b = false ∧ v ∈ e.1 :=
  Iff.rfl

/-- Commutation of `forgetColors` when inserting `X'.removedLeaf` into the monochromatic tree
of color `i` along edge `ei : (X'.coloredTree i).Edge`. -/
theorem HalfStepColoredState.forgetColors_of_insertOnColorTree {n : ℕ}
    (X' : HalfStepColoredState n) (Y : ColoredCladogram n) (i : X'.activeColors)
    (ei : (X'.coloredTree i).Edge)
    (hC : X'.activeColors = Y.activeColors)
    (hL_i : insert X'.removedLeaf.1 (X'.leafSet i.1) = Y.leafSet i.1)
    (hL_other : ∀ j : X'.activeColors, j ≠ i → Y.leafSet j.1 = X'.leafSet j.1)
    (hT_i : HEq (Y.coloredTree ⟨i.1, hC ▸ i.2⟩)
      ((X'.coloredTree i).insertLeaf (removedLeaf_notMem_insert_leafSet X' i) ei))
    (hT_other : ∀ j : X'.activeColors, j ≠ i →
      HEq (Y.coloredTree ⟨j.1, hC ▸ j.2⟩) (X'.coloredTree j))
    (hS : HEq Y.skeleton X'.skeleton) :
    Y.forgetColors = Cladogram.reinsertLeaf X'.removedLeaf.2 X'.forgetColors
      (X'.graftEdgeToForgetEdge
        (X'.colEdgeToGraftEdge i ((X'.coloredTree i).reprEdgeEquiv.symm ei))) := by
  let ℓ := X'.removedLeaf
  let e_col := (X'.coloredTree i).reprEdgeEquiv.symm ei
  let eH := X'.colEdgeToGraftEdge i e_col
  let jY : X'.activeColors → Y.activeColors := fun j ↦ ⟨j.1, hC ▸ j.2⟩
  have hjY_inj : Function.Injective jY := fun j₁ j₂ h ↦
    Subtype.ext (congrArg (Subtype.val : Y.activeColors → ℕ) h)
  have hjY_surj : ∀ iY : Y.activeColors, ∃ j : X'.activeColors, iY = jY j := fun iY ↦
    ⟨⟨iY.1, hC.symm ▸ iY.2⟩, Subtype.ext rfl⟩
  have hℓ_not_i : ℓ.1 ∉ insert 0 (X'.leafSet i.1) := removedLeaf_notMem_insert_leafSet X' i
  have hcast_i : insert ℓ.1 (insert 0 (X'.leafSet i.1)) = insert 0 (Y.leafSet (jY i).1) := by
    rw [Finset.insert_comm, hL_i]
  have hTi_eq : Y.coloredTree (jY i) = ((X'.coloredTree i).insertLeaf hℓ_not_i ei).cast hcast_i :=
    eq_cast_of_heq hcast_i hT_i
  have hcast_j : ∀ (j : X'.activeColors) (_hj : j ≠ i),
      insert 0 (X'.leafSet j.1) = insert 0 (Y.leafSet (jY j).1) := fun j hj ↦ by
    rw [hL_other j hj]
  have hTj_eq : ∀ (j : X'.activeColors) (hj : j ≠ i),
      Y.coloredTree (jY j) = (X'.coloredTree j).cast (hcast_j j hj) :=
    fun j hj ↦ eq_cast_of_heq (hcast_j j hj) (hT_other j hj)
  have hSY_eq : Y.skeleton = X'.skeleton.cast hC := eq_cast_of_heq hC hS
  let packS := reprIsoCast hC hSY_eq
  let αS := packS.1
  let packTi := reprIsoInsertLeafAux hℓ_not_i hcast_i hTi_eq
  let αTi := packTi.1
  let packTj := fun (j : X'.activeColors) (hj : j ≠ i) ↦ reprIsoCast (hcast_j j hj) (hTj_eq j hj)
  let αTj := fun (j : X'.activeColors) (hj : j ≠ i) ↦ (packTj j hj).1
  have hk_ex : ∀ k : Fin (#X'.activeColors - 2),
      ∃ kY : Fin (#Y.activeColors - 2), αS.symm (.inr k) = .inr kY :=
    fun k ↦ exists_inr_of_reprIsoCast hC hSY_eq k
  have hmi_old_ex : ∀ m : Fin (#(insert 0 (X'.leafSet i.1)) - 2),
      ∃ mY : Fin (#(insert 0 (Y.leafSet (jY i).1)) - 2), αTi.symm (.inl (.inr m)) = .inr mY :=
    fun m ↦ exists_inr_of_reprIsoInsertLeafAux hℓ_not_i hcast_i hTi_eq _ (Or.inr ⟨m, rfl⟩)
  have hmi_new_ex : ∃ mY : Fin (#(insert 0 (Y.leafSet (jY i).1)) - 2),
      αTi.symm (.inr false) = .inr mY :=
    exists_inr_of_reprIsoInsertLeafAux hℓ_not_i hcast_i hTi_eq _ (Or.inl rfl)
  have hmj_ex : ∀ (j : X'.activeColors) (hj : j ≠ i)
      (m : Fin (#(insert 0 (X'.leafSet j.1)) - 2)),
      ∃ mY : Fin (#(insert 0 (Y.leafSet (jY j).1)) - 2), (αTj j hj).symm (.inr m) = .inr mY :=
    fun j hj m ↦ exists_inr_of_reprIsoCast (hcast_j j hj) (hTj_eq j hj) m
  let kS : Fin (#X'.activeColors - 2) → Fin (#Y.activeColors - 2) := fun k ↦ (hk_ex k).choose
  let mi_old : Fin (#(insert 0 (X'.leafSet i.1)) - 2) →
      Fin (#(insert 0 (Y.leafSet (jY i).1)) - 2) := fun m ↦ (hmi_old_ex m).choose
  let mi_new : Fin (#(insert 0 (Y.leafSet (jY i).1)) - 2) := hmi_new_ex.choose
  let mj_old : ∀ (j : X'.activeColors), j ≠ i → Fin (#(insert 0 (X'.leafSet j.1)) - 2) →
      Fin (#(insert 0 (Y.leafSet (jY j).1)) - 2) := fun j hj m ↦ (hmj_ex j hj m).choose
  have hsymm_kS : ∀ k, αS.symm (.inr k) = .inr (kS k) := fun k ↦ (hk_ex k).choose_spec
  have hsymm_mi_old : ∀ m, αTi.symm (.inl (.inr m)) = .inr (mi_old m) :=
    fun m ↦ (hmi_old_ex m).choose_spec
  have hsymm_mi_new : αTi.symm (.inr false) = .inr mi_new := hmi_new_ex.choose_spec
  have hsymm_mj : ∀ j hj m, (αTj j hj).symm (.inr m) = .inr (mj_old j hj m) :=
    fun j hj m ↦ (hmj_ex j hj m).choose_spec
  have hkS_inj : Function.Injective kS := fun k₁ k₂ hk ↦
    Sum.inr.inj (αS.symm.injective ((hsymm_kS k₁).trans (hk ▸ (hsymm_kS k₂).symm)))
  have hmi_old_inj : Function.Injective mi_old := fun m₁ m₂ hm ↦
    Sum.inr.inj (Sum.inl.inj (αTi.symm.injective
      ((hsymm_mi_old m₁).trans (hm ▸ (hsymm_mi_old m₂).symm))))
  have hmi_ne : ∀ m, mi_old m ≠ mi_new := fun m hm ↦ by
    have h1 := αTi.symm.injective ((hsymm_mi_old m).trans (hm ▸ hsymm_mi_new.symm))
    cases h1
  have hmj_inj : ∀ j hj, Function.Injective (mj_old j hj) := fun j hj m₁ m₂ hm ↦
    Sum.inr.inj ((αTj j hj).symm.injective
      ((hsymm_mj j hj m₁).trans (hm ▸ (hsymm_mj j hj m₂).symm)))
  let HY := graftSimpleGraph Y.activeColors Y.three_le_card_activeColors Y.leafSet
    Y.biUnion_leafSet Y.coloredTree Y.skeleton
  let HX'G := graftSimpleGraph X'.activeColors X'.three_le_card_activeColors X'.leafSet
    X'.biUnion_leafSet X'.coloredTree X'.skeleton
  let HX' := X'.halfGraftGraph
  have hadj_HX' : ∀ u v, HX'.Adj u v ↔ HX'G.Adj u v := fun u v ↦ by
    dsimp only [HX']
    rw [HalfStepColoredState.halfGraftGraph_def]
  let S' := X'.skeleton
  let SY := Y.skeleton
  let hS'_card := X'.three_le_card_activeColors
  let hSY_card := Y.three_le_card_activeColors
  let embX' := embedColoredVert X'.activeColors hS'_card X'.leafSet X'.biUnion_leafSet
  let embY := embedColoredVert Y.activeColors hSY_card Y.leafSet Y.biUnion_leafSet
  let uS' : X'.activeColors → Fin (#X'.activeColors - 2) :=
    S'.isCladogramGraph_reprGraph.leafInternalNeighbor hS'_card
  let uSY : Y.activeColors → Fin (#Y.activeColors - 2) :=
    SY.isCladogramGraph_reprGraph.leafInternalNeighbor hSY_card
  let z0X : {a : ℕ // a ∈ insert 0 (X'.leafSet i.1)} := ⟨0, Finset.mem_insert_self 0 _⟩
  let z0Y : ∀ iY : Y.activeColors, {a : ℕ // a ∈ insert 0 (Y.leafSet iY.1)} :=
    fun _ ↦ ⟨0, Finset.mem_insert_self 0 _⟩
  let rX : ∀ j : X'.activeColors, CladogramVert (insert 0 (X'.leafSet j.1)) := fun j ↦
    ((X'.coloredTree j).isCladogramGraph_reprGraph.existsUnique_adj_inl
      ⟨0, Finset.mem_insert_self 0 _⟩).choose
  let rY : ∀ iY : Y.activeColors, CladogramVert (insert 0 (Y.leafSet iY.1)) := fun iY ↦
    ((Y.coloredTree iY).isCladogramGraph_reprGraph.existsUnique_adj_inl (z0Y iY)).choose
  let fn : GraftVert (L := (Finset.Icc 1 n).erase ℓ.1) X'.activeColors X'.leafSet ⊕ Bool →
      GraftVert (L := Finset.Icc 1 n) Y.activeColors Y.leafSet
    | .inl (.inl k) => .inl (kS k)
    | .inl (.inr (.inl ⟨j, m⟩)) =>
        if hji : j = i then .inr (.inl ⟨jY i, mi_old (hji ▸ m)⟩)
        else .inr (.inl ⟨jY j, mj_old j hji m⟩)
    | .inl (.inr (.inr a)) => .inr (.inr ⟨a.1, Finset.mem_of_mem_erase a.2⟩)
    | .inr false => .inr (.inl ⟨jY i, mi_new⟩)
    | .inr true => .inr (.inr ℓ)
  have hfn_inj : Function.Injective fn := by
    rintro (⟨k₁ | (⟨j₁, m₁⟩ | a₁)⟩ | b₁) (⟨k₂ | (⟨j₂, m₂⟩ | a₂)⟩ | b₂) h <;>
      dsimp only [fn] at h
    · exact congrArg (fun x ↦ Sum.inl (Sum.inl x)) (hkS_inj (Sum.inl.inj h))
    · split_ifs at h
    · cases h
    · cases b₂ <;> cases h
    · split_ifs at h
    · split_ifs at h with h1 h2 h2
      · subst h1 h2
        simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq] at h
        rw [hmi_old_inj h.2]
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h
        exact absurd (hjY_inj h.1).symm h2
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h
        exact absurd (hjY_inj h.1) h1
      · simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h
        obtain rfl : j₁ = j₂ := hjY_inj h.1
        rw [hmj_inj j₁ h1 (eq_of_heq h.2)]
    · split_ifs at h <;> cases h
    · cases b₂
      · split_ifs at h with h1
        · subst h1
          simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq] at h
          exact absurd h.2 (hmi_ne m₁)
        · simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h
          exact absurd (hjY_inj h.1) h1
      · split_ifs at h <;> cases h
    · cases h
    · split_ifs at h <;> cases h
    · exact congrArg (fun x ↦ Sum.inl (Sum.inr (Sum.inr x)))
        (Subtype.ext (congrArg (Subtype.val : {x // x ∈ Finset.Icc 1 n} → ℕ)
          (Sum.inr.inj (Sum.inr.inj h))))
    · cases b₂
      · cases h
      · have ha : a₁.1 = ℓ.1 := congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h))
        exact absurd ha (Finset.mem_erase.mp a₁.2).1
    · cases b₁ <;> cases h
    · cases b₁
      · split_ifs at h with h2
        · subst h2
          simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq] at h
          exact absurd h.2.symm (hmi_ne m₂)
        · simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff] at h
          exact absurd (hjY_inj h.1.symm) h2
      · split_ifs at h <;> cases h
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
      ⟨hfn_inj, HalfStepColoredState.card_halfGraftVert_sum_bool X' Y⟩)
  have hsymm_jY : ∀ j : X'.activeColors, αS.symm (.inl j) = .inl (jY j) :=
    fun j ↦ αS.symm_apply_eq.mpr (packS.2 j).symm
  have hadj_S : ∀ u v : CladogramVert X'.activeColors,
      SY.reprGraph.Adj (αS.symm u) (αS.symm v) ↔ S'.reprGraph.Adj u v := fun u v ↦ by
    calc SY.reprGraph.Adj (αS.symm u) (αS.symm v)
        ↔ S'.reprGraph.Adj (αS (αS.symm u)) (αS (αS.symm v)) := (αS.map_adj_iff).symm
      _ ↔ S'.reprGraph.Adj u v := by rw [αS.apply_symm_apply, αS.apply_symm_apply]
  have hadj_Ti : ∀ u v : CladogramVert (insert 0 (X'.leafSet i.1)) ⊕ Bool,
      (Y.coloredTree (jY i)).reprGraph.Adj (αTi.symm u) (αTi.symm v) ↔
        (insertLeafAux (X'.coloredTree i).reprGraph e_col).Adj u v := fun u v ↦ by
    calc (Y.coloredTree (jY i)).reprGraph.Adj (αTi.symm u) (αTi.symm v)
        ↔ (insertLeafAux (X'.coloredTree i).reprGraph e_col).Adj
            (αTi (αTi.symm u)) (αTi (αTi.symm v)) := (αTi.map_adj_iff).symm
      _ ↔ (insertLeafAux (X'.coloredTree i).reprGraph e_col).Adj u v := by
          rw [αTi.apply_symm_apply, αTi.apply_symm_apply]
  have hadj_Tj : ∀ (j : X'.activeColors) (hj : j ≠ i)
      (u v : CladogramVert (insert 0 (X'.leafSet j.1))),
      (Y.coloredTree (jY j)).reprGraph.Adj ((αTj j hj).symm u) ((αTj j hj).symm v) ↔
        (X'.coloredTree j).reprGraph.Adj u v := fun j hj u v ↦ by
    calc (Y.coloredTree (jY j)).reprGraph.Adj ((αTj j hj).symm u) ((αTj j hj).symm v)
        ↔ (X'.coloredTree j).reprGraph.Adj ((αTj j hj) ((αTj j hj).symm u))
            ((αTj j hj) ((αTj j hj).symm v)) := ((αTj j hj).map_adj_iff).symm
      _ ↔ (X'.coloredTree j).reprGraph.Adj u v := by
          rw [(αTj j hj).apply_symm_apply, (αTj j hj).apply_symm_apply]
  have huSY_jY : ∀ j : X'.activeColors, uSY (jY j) = kS (uS' j) := fun j ↦ by
    have hadj1 : S'.reprGraph.Adj (.inl j) (.inr (uS' j)) :=
      S'.isCladogramGraph_reprGraph.adj_leafInternalNeighbor hS'_card j
    rw [← hadj_S, hsymm_jY j, hsymm_kS (uS' j)] at hadj1
    exact (SY.isCladogramGraph_reprGraph.eq_leafInternalNeighbor_of_adj hSY_card hadj1).symm
  have hsymm_Ti_z0 : αTi.symm (.inl (.inl z0X)) = .inl (z0Y (jY i)) :=
    αTi.symm_apply_eq.mpr (packTi.2.2 z0X).symm
  have hsymm_Ti_new : αTi.symm (.inr true) =
      .inl ⟨ℓ.1, Finset.mem_insert_of_mem (hL_i ▸ Finset.mem_insert_self ℓ.1 _)⟩ :=
    αTi.symm_apply_eq.mpr packTi.2.1.symm
  have hsymm_Ti_leaf : ∀ {a : ℕ} (ha : a ∈ X'.leafSet i.1),
      αTi.symm (.inl (.inl ⟨a, Finset.mem_insert_of_mem ha⟩)) =
        .inl ⟨a, Finset.mem_insert_of_mem (hL_i ▸ Finset.mem_insert_of_mem ha)⟩ := fun {a} ha ↦
    αTi.symm_apply_eq.mpr
      (packTi.2.2 ⟨a, Finset.mem_insert_of_mem ha⟩).symm
  have hsymm_Tj_leaf : ∀ (j : X'.activeColors) (hj : j ≠ i) {a : ℕ} (ha : a ∈ X'.leafSet j.1),
      (αTj j hj).symm (.inl ⟨a, Finset.mem_insert_of_mem ha⟩) =
        .inl ⟨a, Finset.mem_insert_of_mem ((hL_other j hj).symm ▸ ha)⟩ := fun j hj {a} ha ↦
    (αTj j hj).symm_apply_eq.mpr ((packTj j hj).2 ⟨a, Finset.mem_insert_of_mem ha⟩).symm
  have hemb_map_i : ∀ w : CladogramVert (insert 0 (X'.leafSet i.1)),
      w ≠ .inl z0X → embY (jY i) (αTi.symm (.inl w)) = fn (.inl (embX' i w)) := by
    intro w hw
    rcases w with ⟨a, ha⟩ | m
    · have ha0 : a ≠ 0 := fun h0 ↦ hw (congrArg Sum.inl (Subtype.ext h0))
      have haX : a ∈ X'.leafSet i.1 := (Finset.mem_insert.mp ha).resolve_left ha0
      dsimp only [embY, embX']
      rw [hsymm_Ti_leaf haX,
        embedColoredVert_inl_ne_zero _ _ _ _ (jY i) _ ha0,
        embedColoredVert_inl_ne_zero _ _ _ _ i _ ha0]
    · dsimp only [embY, embX']
      rw [hsymm_mi_old m, embedColoredVert_inr, embedColoredVert_inr]
      dsimp only [fn]
      simp only [↓reduceDIte]
  have hemb_map_j : ∀ (j : X'.activeColors) (hj : j ≠ i)
      (w : CladogramVert (insert 0 (X'.leafSet j.1))),
      w ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ →
        embY (jY j) ((αTj j hj).symm w) = fn (.inl (embX' j w)) := by
    intro j hj w hw
    rcases w with ⟨a, ha⟩ | m
    · have ha0 : a ≠ 0 := fun h0 ↦ hw (congrArg Sum.inl (Subtype.ext h0))
      have haX : a ∈ X'.leafSet j.1 := (Finset.mem_insert.mp ha).resolve_left ha0
      dsimp only [embY, embX']
      rw [hsymm_Tj_leaf j hj haX,
        embedColoredVert_inl_ne_zero _ _ _ _ (jY j) _ ha0,
        embedColoredVert_inl_ne_zero _ _ _ _ j _ ha0]
    · dsimp only [embY, embX']
      rw [hsymm_mj j hj m, embedColoredVert_inr, embedColoredVert_inr]
      dsimp only [fn]
      simp only [hj, ↓reduceDIte]
  have hemb_i_false : embY (jY i) (αTi.symm (.inr false)) = fn (.inr false) := by
    dsimp only [embY, fn]
    rw [hsymm_mi_new, embedColoredVert_inr]
  have hemb_i_true : embY (jY i) (αTi.symm (.inr true)) = fn (.inr true) := by
    have hℓ0 : ℓ.1 ≠ 0 := by have := Finset.mem_Icc.mp ℓ.2; omega
    dsimp only [embY, fn]
    rw [hsymm_Ti_new, embedColoredVert_inl_ne_zero _ _ _ _ (jY i) _ hℓ0]
  have hrX_ne : ∀ j : X'.activeColors, rX j ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ := by
    intro j h0
    have hadj := ((X'.coloredTree j).isCladogramGraph_reprGraph.existsUnique_adj_inl
      ⟨0, Finset.mem_insert_self 0 _⟩).choose_spec.1
    change (X'.coloredTree j).reprGraph.Adj _ (rX j) at hadj
    rw [h0] at hadj
    exact (X'.coloredTree j).reprGraph.loopless.irrefl _ hadj
  have hrY_ne : ∀ iY : Y.activeColors, rY iY ≠ .inl (z0Y iY) := fun iY h0 ↦ by
    have hadj := ((Y.coloredTree iY).isCladogramGraph_reprGraph.existsUnique_adj_inl
      (z0Y iY)).choose_spec.1
    change (Y.coloredTree iY).reprGraph.Adj _ (rY iY) at hadj
    rw [h0] at hadj
    exact (Y.coloredTree iY).reprGraph.loopless.irrefl _ hadj
  have hrY_other : ∀ (j : X'.activeColors) (hj : j ≠ i), rY (jY j) = (αTj j hj).symm (rX j) := by
    intro j hj
    have hadjX : (X'.coloredTree j).reprGraph.Adj
        (.inl ⟨0, Finset.mem_insert_self 0 _⟩) (rX j) :=
      ((X'.coloredTree j).isCladogramGraph_reprGraph.existsUnique_adj_inl _).choose_spec.1
    have hsymm_z0 : (αTj j hj).symm (.inl ⟨0, Finset.mem_insert_self 0 _⟩) = .inl (z0Y (jY j)) :=
      (αTj j hj).symm_apply_eq.mpr ((packTj j hj).2 ⟨0, Finset.mem_insert_self 0 _⟩).symm
    rw [← hadj_Tj j hj, hsymm_z0] at hadjX
    exact (((Y.coloredTree (jY j)).isCladogramGraph_reprGraph.existsUnique_adj_inl
      (z0Y (jY j))).choose_spec.2 _ hadjX).symm
  have hemb_other : ∀ (j : X'.activeColors) (hj : j ≠ i),
      embY (jY j) (rY (jY j)) = fn (.inl (embX' j (rX j))) := fun j hj ↦ by
    rw [hrY_other j hj]
    exact hemb_map_j j hj (rX j) (hrX_ne j)
  have heH_val : eH.1 = Sym2.map (graftColoredVert X'.activeColors hS'_card X'.leafSet
      X'.biUnion_leafSet X'.skeleton i) e_col.1 :=
    X'.colEdgeToGraftEdge_val i e_col
  have hne_inl_inl_eH : ∀ k₁ k₂ : Fin (#X'.activeColors - 2),
      s((.inl k₁ : GraftVert X'.activeColors X'.leafSet), .inl k₂) ≠ eH.1 := by
    intro k₁ k₂ heq
    have h1 : (.inl k₁ : GraftVert X'.activeColors X'.leafSet) ∈ eH.1 :=
      heq ▸ Sym2.mem_mk_left _ _
    have h2 : (.inl k₂ : GraftVert X'.activeColors X'.leafSet) ∈ eH.1 :=
      heq ▸ Sym2.mem_mk_right _ _
    have hk12 : k₁ ≠ k₂ := fun h ↦ by
      have he_eq : eH.1 = s(.inl k₁, .inl k₁) := by rw [← heq, h]
      exact HX'.loopless.irrefl (.inl k₁) (by
        have hm := eH.2; change eH.1 ∈ HX'.edgeSet at hm; rw [he_eq] at hm; exact hm)
    rw [heH_val] at h1 h2
    obtain ⟨w₁, _, hw₁⟩ := Sym2.mem_map.mp h1
    obtain ⟨w₂, _, hw₂⟩ := Sym2.mem_map.mp h2
    have h1' := (graftColoredVert_eq_inl_iff _ _ _ _ _ i w₁ k₁).mp hw₁
    have h2' := (graftColoredVert_eq_inl_iff _ _ _ _ _ i w₂ k₂).mp hw₂
    exact hk12 (h1'.2.symm.trans h2'.2)
  have h_eH_inr : ∀ z, ((.inr z : GraftVert X'.activeColors X'.leafSet) ∈ eH.1) ↔
      ∃ w : CladogramVert (insert 0 (X'.leafSet i.1)),
        w ≠ .inl z0X ∧ w ∈ e_col.1 ∧ embX' i w = .inr z := fun z ↦ by
    rw [heH_val, Sym2.mem_map]
    constructor
    · rintro ⟨w, hw, hwg⟩
      have hw0 : w ≠ .inl z0X := fun h0 ↦ by
        rw [h0, graftColoredVert_inl_zero] at hwg
        cases hwg
      rw [graftColoredVert_of_ne_zero _ _ _ _ _ i hw0] at hwg
      exact ⟨w, hw0, hw, hwg⟩
    · rintro ⟨w, hw0, hw, hwe⟩
      exact ⟨w, hw, (graftColoredVert_of_ne_zero _ _ _ _ _ i hw0).trans hwe⟩
  have h_eH_inl : ∀ k : Fin (#X'.activeColors - 2),
      ((.inl k : GraftVert X'.activeColors X'.leafSet) ∈ eH.1) ↔
        (.inl z0X ∈ e_col.1 ∧ uS' i = k) := fun k ↦ by
    rw [heH_val, Sym2.mem_map]
    constructor
    · rintro ⟨w, hw, hwg⟩
      obtain ⟨rfl, hk⟩ := (graftColoredVert_eq_inl_iff _ _ _ _ _ i w k).mp hwg
      exact ⟨hw, hk⟩
    · rintro ⟨hz0, rfl⟩
      exact ⟨.inl z0X, hz0, graftColoredVert_inl_zero _ _ _ _ _ i⟩
  have hadj_inl_fn_inr : ∀ (k : Fin (#X'.activeColors - 2)) (z),
      HY.Adj (.inl (kS k)) (fn (.inl (.inr z))) ↔
        HX'.Adj (.inl k) (.inr z) ∧
          s((.inl k : GraftVert X'.activeColors X'.leafSet), .inr z) ≠ eH.1 := by
    intro k z
    have hfn_inr : ∃ w, fn (.inl (.inr z)) = .inr w := by
      rcases z with ⟨j, m⟩ | a
      · dsimp only [fn]; split_ifs <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hfn_inr
    rw [hw, hadj_HX']
    change (∃ iY : Y.activeColors, uSY iY = kS k ∧ embY iY (rY iY) = .inr w) ↔
      (∃ j : X'.activeColors, uS' j = k ∧ embX' j (rX j) = .inr z) ∧
        s((.inl k : GraftVert X'.activeColors X'.leafSet), .inr z) ≠ eH.1
    rw [← hw]
    by_cases hz0 : (.inl z0X : CladogramVert (insert 0 (X'.leafSet i.1))) ∈ e_col.1
    · have hadj_Y : (Y.coloredTree (jY i)).reprGraph.Adj (.inl (z0Y (jY i))) (.inr mi_new) := by
        rw [← hsymm_Ti_z0, ← hsymm_mi_new, hadj_Ti]
        exact ⟨rfl, hz0⟩
      have hrY_i : rY (jY i) = .inr mi_new :=
        (((Y.coloredTree (jY i)).isCladogramGraph_reprGraph.existsUnique_adj_inl
          (z0Y (jY i))).choose_spec.2 _ hadj_Y).symm
      have hemb_i : embY (jY i) (rY (jY i)) = fn (.inr false) := by
        rw [hrY_i]; dsimp only [embY, fn]; rw [embedColoredVert_inr]
      have hecol_eq : e_col.1 = s(.inl z0X, rX i) := reprGraph_edge_eq_of_mem_inl_zero _ e_col hz0
      have heH_eq : eH.1 = s(.inl (uS' i), embX' i (rX i)) := by
        rw [heH_val, hecol_eq, Sym2.map_mk, graftColoredVert_inl_zero,
          graftColoredVert_of_ne_zero _ _ _ _ _ i (hrX_ne i)]
      constructor
      · rintro ⟨iY, hkY, hmem⟩
        obtain ⟨j, rfl⟩ := hjY_surj iY
        have hji : j ≠ i := by
          intro h; subst h
          rw [hemb_i] at hmem
          have hfalse : (Sum.inr false : GraftVert X'.activeColors X'.leafSet ⊕ Bool) =
              .inl (.inr z) := hfn_inj hmem
          cases hfalse
        rw [huSY_jY j] at hkY
        have hk_eq : uS' j = k := hkS_inj hkY
        rw [hemb_other j hji] at hmem
        have hemb_eq : embX' j (rX j) = .inr z := Sum.inl.inj (hfn_inj hmem)
        refine ⟨⟨j, hk_eq, hemb_eq⟩, fun heq ↦ hji ?_⟩
        rw [heH_eq] at heq
        have hinr_mem : (.inr z : GraftVert X'.activeColors X'.leafSet) ∈
            s((.inl (uS' i) : GraftVert _ _), embX' i (rX i)) := heq ▸ Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hinr_mem with h1 | h2
        · cases h1
        · exact eq_color_of_embedColoredVert_eq _ _ _ X'.pairwiseDisjoint_leafSet
            X'.biUnion_leafSet (hrX_ne j) (hrX_ne i) (hemb_eq.trans h2)
      · rintro ⟨⟨j, hk, hemb_eq⟩, hne⟩
        have hji : j ≠ i := fun h ↦ by
          subst h; rw [hk, hemb_eq] at heH_eq; exact hne heH_eq.symm
        exact ⟨jY j, (huSY_jY j).trans (congrArg kS hk),
          (hemb_other j hji).trans (congrArg (fun x ↦ fn (.inl x)) hemb_eq)⟩
    · have hecol_ne : s(.inl z0X, rX i) ≠ e_col.1 := fun heq ↦
        hz0 (heq ▸ Sym2.mem_mk_left _ _)
      have hadj_Y : (Y.coloredTree (jY i)).reprGraph.Adj
          (.inl (z0Y (jY i))) (αTi.symm (.inl (rX i))) := by
        rw [← hsymm_Ti_z0, hadj_Ti]
        exact ⟨((X'.coloredTree i).isCladogramGraph_reprGraph.existsUnique_adj_inl
          z0X).choose_spec.1, hecol_ne⟩
      have hrY_i : rY (jY i) = αTi.symm (.inl (rX i)) :=
        (((Y.coloredTree (jY i)).isCladogramGraph_reprGraph.existsUnique_adj_inl
          (z0Y (jY i))).choose_spec.2 _ hadj_Y).symm
      have hemb_i : embY (jY i) (rY (jY i)) = fn (.inl (embX' i (rX i))) := by
        rw [hrY_i]; exact hemb_map_i (rX i) (hrX_ne i)
      have hemb_all : ∀ j : X'.activeColors,
          embY (jY j) (rY (jY j)) = fn (.inl (embX' j (rX j))) := fun j ↦
        if hj : j = i then hj ▸ hemb_i else hemb_other j hj
      have hne_eH : s((.inl k : GraftVert X'.activeColors X'.leafSet), .inr z) ≠ eH.1 := fun h ↦
        hz0 ((h_eH_inl k).mp (h ▸ Sym2.mem_mk_left _ _)).1
      constructor
      · rintro ⟨iY, hkY, hmem⟩
        obtain ⟨j, rfl⟩ := hjY_surj iY
        rw [huSY_jY j] at hkY
        rw [hemb_all j] at hmem
        exact ⟨⟨j, hkS_inj hkY, Sum.inl.inj (hfn_inj hmem)⟩, hne_eH⟩
      · rintro ⟨⟨j, hk, hemb_eq⟩, _⟩
        exact ⟨jY j, (huSY_jY j).trans (congrArg kS hk),
          (hemb_all j).trans (congrArg (fun x ↦ fn (.inl x)) hemb_eq)⟩
  have hadj_inl_fn_false : ∀ k : Fin (#X'.activeColors - 2),
      HY.Adj (.inl (kS k)) (fn (.inr false)) ↔
        (.inl k : GraftVert X'.activeColors X'.leafSet) ∈ eH.1 := by
    intro k
    change (∃ iY : Y.activeColors, uSY iY = kS k ∧ embY iY (rY iY) = fn (.inr false)) ↔
      (.inl k : GraftVert _ _) ∈ eH.1
    rw [h_eH_inl k]
    by_cases hz0 : (.inl z0X : CladogramVert (insert 0 (X'.leafSet i.1))) ∈ e_col.1
    · have hadj_Y : (Y.coloredTree (jY i)).reprGraph.Adj (.inl (z0Y (jY i))) (.inr mi_new) := by
        rw [← hsymm_Ti_z0, ← hsymm_mi_new, hadj_Ti]
        exact ⟨rfl, hz0⟩
      have hrY_i : rY (jY i) = .inr mi_new :=
        (((Y.coloredTree (jY i)).isCladogramGraph_reprGraph.existsUnique_adj_inl
          (z0Y (jY i))).choose_spec.2 _ hadj_Y).symm
      have hemb_i : embY (jY i) (rY (jY i)) = fn (.inr false) := by
        rw [hrY_i]; dsimp only [embY, fn]; rw [embedColoredVert_inr]
      constructor
      · rintro ⟨iY, hkY, hmem⟩
        obtain ⟨j, rfl⟩ := hjY_surj iY
        have hj : j = i := by_contra fun hne ↦ by
          rw [hemb_other j hne] at hmem
          have hfalse : (Sum.inl (embX' j (rX j)) :
              GraftVert X'.activeColors X'.leafSet ⊕ Bool) = .inr false := hfn_inj hmem
          cases hfalse
        subst hj
        rw [huSY_jY j] at hkY
        exact ⟨hz0, hkS_inj hkY⟩
      · rintro ⟨_, rfl⟩
        exact ⟨jY i, huSY_jY i, hemb_i⟩
    · have hecol_ne : s(.inl z0X, rX i) ≠ e_col.1 := fun heq ↦
        hz0 (heq ▸ Sym2.mem_mk_left _ _)
      have hadj_Y : (Y.coloredTree (jY i)).reprGraph.Adj
          (.inl (z0Y (jY i))) (αTi.symm (.inl (rX i))) := by
        rw [← hsymm_Ti_z0, hadj_Ti]
        exact ⟨((X'.coloredTree i).isCladogramGraph_reprGraph.existsUnique_adj_inl
          z0X).choose_spec.1, hecol_ne⟩
      have hrY_i : rY (jY i) = αTi.symm (.inl (rX i)) :=
        (((Y.coloredTree (jY i)).isCladogramGraph_reprGraph.existsUnique_adj_inl
          (z0Y (jY i))).choose_spec.2 _ hadj_Y).symm
      have hemb_all : ∀ j : X'.activeColors,
          embY (jY j) (rY (jY j)) = fn (.inl (embX' j (rX j))) := fun j ↦ by
        by_cases hj : j = i
        · subst hj; rw [hrY_i]; exact hemb_map_i (rX j) (hrX_ne j)
        · exact hemb_other j hj
      refine iff_of_false ?_ (fun h ↦ hz0 h.1)
      rintro ⟨iY, _, hmem⟩
      obtain ⟨j, rfl⟩ := hjY_surj iY
      rw [hemb_all j] at hmem
      have hfalse : (Sum.inl (embX' j (rX j)) :
          GraftVert X'.activeColors X'.leafSet ⊕ Bool) = .inr false := hfn_inj hmem
      cases hfalse
  have hadj_inl_fn_true : ∀ k : Fin (#X'.activeColors - 2),
      ¬ HY.Adj (.inl (kS k)) (fn (.inr true)) := by
    intro k ⟨iY, _, hmem⟩
    change embY iY (rY iY) = fn (.inr true) at hmem
    obtain ⟨j, rfl⟩ := hjY_surj iY
    by_cases hj : j = i
    · subst hj
      by_cases hz0 : (.inl z0X : CladogramVert (insert 0 (X'.leafSet j.1))) ∈ e_col.1
      · have hadj_Y : (Y.coloredTree (jY j)).reprGraph.Adj (.inl (z0Y (jY j))) (.inr mi_new) := by
          rw [← hsymm_Ti_z0, ← hsymm_mi_new, hadj_Ti]
          exact ⟨rfl, hz0⟩
        have hrY_i : rY (jY j) = .inr mi_new :=
          (((Y.coloredTree (jY j)).isCladogramGraph_reprGraph.existsUnique_adj_inl
            (z0Y (jY j))).choose_spec.2 _ hadj_Y).symm
        rw [hrY_i] at hmem
        rw [show embY (jY j) (.inr mi_new) = fn (.inr false) from
          by dsimp only [embY, fn]; rw [embedColoredVert_inr]] at hmem
        have hfalse : (Sum.inr false :
            GraftVert (L := (Finset.Icc 1 n).erase ℓ.1) X'.activeColors X'.leafSet ⊕ Bool) =
            .inr true := hfn_inj hmem
        cases hfalse
      · have hecol_ne : s(.inl z0X, rX j) ≠ e_col.1 := fun heq ↦
          hz0 (heq ▸ Sym2.mem_mk_left _ _)
        have hadj_Y : (Y.coloredTree (jY j)).reprGraph.Adj
            (.inl (z0Y (jY j))) (αTi.symm (.inl (rX j))) := by
          rw [← hsymm_Ti_z0, hadj_Ti]
          exact ⟨((X'.coloredTree j).isCladogramGraph_reprGraph.existsUnique_adj_inl
            z0X).choose_spec.1, hecol_ne⟩
        have hrY_i : rY (jY j) = αTi.symm (.inl (rX j)) :=
          (((Y.coloredTree (jY j)).isCladogramGraph_reprGraph.existsUnique_adj_inl
            (z0Y (jY j))).choose_spec.2 _ hadj_Y).symm
        rw [hrY_i, hemb_map_i (rX j) (hrX_ne j)] at hmem
        have hfalse : (Sum.inl (embX' j (rX j)) :
            GraftVert (L := (Finset.Icc 1 n).erase ℓ.1) X'.activeColors X'.leafSet ⊕ Bool) =
            .inr true := hfn_inj hmem
        cases hfalse
    · rw [hemb_other j hj] at hmem
      have hfalse : (Sum.inl (embX' j (rX j)) :
          GraftVert (L := (Finset.Icc 1 n).erase ℓ.1) X'.activeColors X'.leafSet ⊕ Bool) =
          .inr true := hfn_inj hmem
      cases hfalse
  have hfn_z : ∀ z, ∃ (j : X'.activeColors) (w : CladogramVert (insert 0 (X'.leafSet j.1))),
      w ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ ∧ embX' j w = .inr z ∧
        (∀ hj : j = i, fn (.inl (.inr z)) = embY (jY i) (αTi.symm (.inl (hj ▸ w)))) ∧
        (∀ hj : j ≠ i, fn (.inl (.inr z)) = embY (jY j) ((αTj j hj).symm w)) := fun z ↦ by
    obtain ⟨j, w, hw, hemb⟩ := exists_embedColoredVert_eq_inr (by simp)
      X'.activeColors hS'_card X'.leafSet X'.biUnion_leafSet z
    refine ⟨j, w, hw, hemb, fun hj ↦ ?_, fun hj ↦ ?_⟩
    · subst hj
      exact (congrArg (fun x ↦ fn (.inl x)) hemb.symm).trans (hemb_map_i w hw).symm
    · exact (congrArg (fun x ↦ fn (.inl x)) hemb.symm).trans (hemb_map_j j hj w hw).symm
  have hTi_symm_ne : ∀ u : CladogramVert (insert 0 (X'.leafSet i.1)) ⊕ Bool,
      u ≠ .inl (.inl z0X) → αTi.symm u ≠ .inl (z0Y (jY i)) := fun u hu h ↦
    hu (αTi.symm.injective (h.trans hsymm_Ti_z0.symm))
  have hTj_symm_ne : ∀ (j : X'.activeColors) (hj : j ≠ i)
      (w : CladogramVert (insert 0 (X'.leafSet j.1))),
      w ≠ .inl ⟨0, Finset.mem_insert_self 0 _⟩ →
        (αTj j hj).symm w ≠ .inl (z0Y (jY j)) := fun j hj w hw h ↦
    hw ((αTj j hj).symm.injective (h.trans ((αTj j hj).symm_apply_eq.mpr
      ((packTj j hj).2 ⟨0, Finset.mem_insert_self 0 _⟩).symm).symm))
  have hadj_iff : ∀ u v : GraftVert (L := (Finset.Icc 1 n).erase ℓ.1)
      X'.activeColors X'.leafSet ⊕ Bool,
      HY.Adj (fn u) (fn v) ↔ (insertLeafAux HX' eH).Adj u v := by
    intro u v
    rcases u with (k₁ | z₁) | b₁ <;> rcases v with (k₂ | z₂) | b₂
    · change SY.reprGraph.Adj (.inr (kS k₁)) (.inr (kS k₂)) ↔
        HX'.Adj (.inl k₁) (.inl k₂) ∧ s((.inl k₁ : GraftVert _ _), .inl k₂) ≠ eH.1
      rw [← hsymm_kS k₁, ← hsymm_kS k₂, hadj_S, hadj_HX']
      exact ⟨fun h ↦ ⟨h, hne_inl_inl_eH k₁ k₂⟩, And.left⟩
    · exact hadj_inl_fn_inr k₁ z₂
    · cases b₂
      · rw [insertLeafAux_adj_inl_inr_iff, hadj_inl_fn_false k₁]
        exact (and_iff_right rfl).symm
      · rw [insertLeafAux_adj_inl_inr_iff]
        exact iff_of_false (hadj_inl_fn_true k₁) (fun h ↦ Bool.noConfusion h.1)
    · rw [HY.adj_comm, (insertLeafAux HX' eH).adj_comm]
      exact hadj_inl_fn_inr k₂ z₁
    · obtain ⟨j₁, w₁, hw₁, hemb₁, hfn_i₁, hfn_j₁⟩ := hfn_z z₁
      obtain ⟨j₂, w₂, hw₂, hemb₂, hfn_i₂, hfn_j₂⟩ := hfn_z z₂
      change HY.Adj (fn (.inl (.inr z₁))) (fn (.inl (.inr z₂))) ↔
        HX'.Adj (.inr z₁) (.inr z₂) ∧ s((.inr z₁ : GraftVert _ _), .inr z₂) ≠ eH.1
      rw [hadj_HX']
      conv_rhs =>
        rw [← hemb₁, ← hemb₂, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
          X'.activeColors hS'_card X'.leafSet X'.pairwiseDisjoint_leafSet X'.biUnion_leafSet
          X'.coloredTree X'.skeleton hw₁ hw₂]
      by_cases h1i : j₁ = i <;> by_cases h2i : j₂ = i
      · obtain rfl := h1i; obtain rfl := h2i
        rw [hfn_i₁ rfl, hfn_i₂ rfl, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
          Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
          Y.coloredTree Y.skeleton (hTi_symm_ne _ (fun h ↦ hw₁ (Sum.inl.inj h)))
          (hTi_symm_ne _ (fun h ↦ hw₂ (Sum.inl.inj h)))]
        simp only [exists_true_left, hadj_Ti]
        change ((X'.coloredTree j₂).reprGraph.Adj w₁ w₂ ∧ s(w₁, w₂) ≠ e_col.1) ↔
          (X'.coloredTree j₂).reprGraph.Adj w₁ w₂ ∧
            s(embedColoredVert _ _ _ _ j₂ w₁, embedColoredVert _ _ _ _ j₂ w₂) ≠ eH.1
        refine and_congr_right fun _ ↦ not_congr ?_
        rw [← graftColoredVert_of_ne_zero _ _ _ _ X'.skeleton j₂ hw₁,
          ← graftColoredVert_of_ne_zero _ _ _ _ X'.skeleton j₂ hw₂,
          heH_val, ← Sym2.map_mk]
        exact (Sym2.map.injective
          (graftColoredVert_injective _ _ _ _ X'.skeleton j₂)).eq_iff.symm
      · have hne_j : j₁ ≠ j₂ := fun h ↦ h2i (h.symm.trans h1i)
        have hne_jY : jY j₁ ≠ jY j₂ := fun h ↦ hne_j (hjY_inj h)
        subst h1i
        rw [hfn_i₁ rfl, hfn_j₂ h2i, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
          Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
          Y.coloredTree Y.skeleton (hTi_symm_ne _ (fun h ↦ hw₁ (Sum.inl.inj h)))
          (hTj_symm_ne j₂ h2i w₂ hw₂)]
        refine iff_of_false (fun ⟨h, _⟩ ↦ hne_jY h) ?_
        rintro ⟨⟨h, _⟩, _⟩
        exact hne_j h
      · have hne_j : j₁ ≠ j₂ := fun h ↦ h1i (h.trans h2i)
        have hne_jY : jY j₁ ≠ jY j₂ := fun h ↦ hne_j (hjY_inj h)
        subst h2i
        rw [hfn_j₁ h1i, hfn_i₂ rfl, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
          Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
          Y.coloredTree Y.skeleton (hTj_symm_ne j₁ h1i w₁ hw₁)
          (hTi_symm_ne _ (fun h ↦ hw₂ (Sum.inl.inj h)))]
        refine iff_of_false (fun ⟨h, _⟩ ↦ hne_jY h) ?_
        rintro ⟨⟨h, _⟩, _⟩
        exact hne_j h
      · rw [hfn_j₁ h1i, hfn_j₂ h2i, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
          Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
          Y.coloredTree Y.skeleton (hTj_symm_ne j₁ h1i w₁ hw₁) (hTj_symm_ne j₂ h2i w₂ hw₂)]
        have hne_e : s(embX' j₁ w₁, embX' j₂ w₂) ≠ eH.1 := fun heq ↦ by
          have hm1 : embX' j₁ w₁ ∈ eH.1 := heq ▸ Sym2.mem_mk_left _ _
          rw [hemb₁] at hm1
          obtain ⟨w, hw0, _, hwe⟩ := (h_eH_inr z₁).mp hm1
          exact h1i (eq_color_of_embedColoredVert_eq _ _ _ X'.pairwiseDisjoint_leafSet
            X'.biUnion_leafSet hw₁ hw0 (hemb₁.trans hwe.symm))
        constructor
        · rintro ⟨h, hadj⟩
          obtain rfl : j₁ = j₂ := hjY_inj h
          rw [hadj_Tj j₁ h1i] at hadj
          exact ⟨⟨rfl, hadj⟩, hne_e⟩
        · rintro ⟨⟨rfl, hadj⟩, _⟩
          exact ⟨rfl, (hadj_Tj j₁ h1i _ _).mpr hadj⟩
    · cases b₂
      · rw [HY.adj_comm, (insertLeafAux HX' eH).adj_comm]
        obtain ⟨j, w, hw, hemb, hfn_i, hfn_j⟩ := hfn_z z₁
        rw [insertLeafAux_adj_inr_inl_iff]
        by_cases hj : j = i
        · subst hj
          rw [← hemb_i_false, hfn_i rfl, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
            Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
            Y.coloredTree Y.skeleton (hTi_symm_ne (.inr false) (fun h ↦ by cases h))
            (hTi_symm_ne _ (fun h ↦ hw (Sum.inl.inj h)))]
          simp only [exists_true_left, hadj_Ti]
          rw [insertLeafAux_adj_inr_inl_iff]
          simp only [true_and, h_eH_inr z₁]
          refine ⟨fun h ↦ ⟨w, hw, h, hemb⟩, ?_⟩
          rintro ⟨w', hw', hw'_mem, hw'_emb⟩
          have heq := graftColoredVert_injective _ _ _ _ X'.skeleton j
            ((graftColoredVert_of_ne_zero _ _ _ _ X'.skeleton j hw').trans
              (hw'_emb.trans hemb.symm) |>.trans
              (graftColoredVert_of_ne_zero _ _ _ _ X'.skeleton j hw).symm)
          rwa [← heq]
        · rw [← hemb_i_false, hfn_j hj, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
            Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
            Y.coloredTree Y.skeleton (hTi_symm_ne (.inr false) (fun h ↦ by cases h))
            (hTj_symm_ne j hj w hw)]
          refine iff_of_false (fun ⟨h, _⟩ ↦ hj (hjY_inj h).symm) ?_
          rintro ⟨_, hm⟩
          obtain ⟨w', hw', _, hw'_emb⟩ := (h_eH_inr z₁).mp hm
          exact hj (eq_color_of_embedColoredVert_eq _ _ _ X'.pairwiseDisjoint_leafSet
            X'.biUnion_leafSet hw hw' (hemb.trans hw'_emb.symm))
      · obtain ⟨j, w, hw, hemb, hfn_i, hfn_j⟩ := hfn_z z₁
        rw [insertLeafAux_adj_inl_inr_iff]
        by_cases hj : j = i
        · subst hj
          rw [← hemb_i_true, hfn_i rfl, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
            Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
            Y.coloredTree Y.skeleton (hTi_symm_ne _ (fun h ↦ hw (Sum.inl.inj h)))
            (hTi_symm_ne (.inr true) (fun h ↦ by cases h))]
          simp only [exists_true_left, hadj_Ti]
          rw [insertLeafAux_adj_inl_inr_iff]
          simp
        · rw [← hemb_i_true, hfn_j hj, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
            Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
            Y.coloredTree Y.skeleton (hTj_symm_ne j hj w hw)
            (hTi_symm_ne (.inr true) (fun h ↦ by cases h))]
          refine iff_of_false (fun ⟨h, _⟩ ↦ hj (hjY_inj h)) ?_
          rintro ⟨h, _⟩
          cases h
    · cases b₁
      · rw [HY.adj_comm, (insertLeafAux HX' eH).adj_comm]
        rw [insertLeafAux_adj_inl_inr_iff, hadj_inl_fn_false k₂]
        exact (and_iff_right rfl).symm
      · rw [HY.adj_comm, (insertLeafAux HX' eH).adj_comm]
        rw [insertLeafAux_adj_inl_inr_iff]
        exact iff_of_false (hadj_inl_fn_true k₂) (fun h ↦ Bool.noConfusion h.1)
    · cases b₁
      · obtain ⟨j, w, hw, hemb, hfn_i, hfn_j⟩ := hfn_z z₂
        rw [insertLeafAux_adj_inr_inl_iff]
        by_cases hj : j = i
        · subst hj
          rw [← hemb_i_false, hfn_i rfl, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
            Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
            Y.coloredTree Y.skeleton (hTi_symm_ne (.inr false) (fun h ↦ by cases h))
            (hTi_symm_ne _ (fun h ↦ hw (Sum.inl.inj h)))]
          simp only [exists_true_left, hadj_Ti]
          rw [insertLeafAux_adj_inr_inl_iff]
          simp only [true_and, h_eH_inr z₂]
          refine ⟨fun h ↦ ⟨w, hw, h, hemb⟩, ?_⟩
          rintro ⟨w', hw', hw'_mem, hw'_emb⟩
          have heq := graftColoredVert_injective _ _ _ _ X'.skeleton j
            ((graftColoredVert_of_ne_zero _ _ _ _ X'.skeleton j hw').trans
              (hw'_emb.trans hemb.symm) |>.trans
              (graftColoredVert_of_ne_zero _ _ _ _ X'.skeleton j hw).symm)
          rwa [← heq]
        · rw [← hemb_i_false, hfn_j hj, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
            Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
            Y.coloredTree Y.skeleton (hTi_symm_ne (.inr false) (fun h ↦ by cases h))
            (hTj_symm_ne j hj w hw)]
          refine iff_of_false (fun ⟨h, _⟩ ↦ hj (hjY_inj h).symm) ?_
          rintro ⟨_, hm⟩
          obtain ⟨w', hw', _, hw'_emb⟩ := (h_eH_inr z₂).mp hm
          exact hj (eq_color_of_embedColoredVert_eq _ _ _ X'.pairwiseDisjoint_leafSet
            X'.biUnion_leafSet hw hw' (hemb.trans hw'_emb.symm))
      · rw [HY.adj_comm, (insertLeafAux HX' eH).adj_comm]
        obtain ⟨j, w, hw, hemb, hfn_i, hfn_j⟩ := hfn_z z₂
        rw [insertLeafAux_adj_inl_inr_iff]
        by_cases hj : j = i
        · subst hj
          rw [← hemb_i_true, hfn_i rfl, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
            Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
            Y.coloredTree Y.skeleton (hTi_symm_ne _ (fun h ↦ hw (Sum.inl.inj h)))
            (hTi_symm_ne (.inr true) (fun h ↦ by cases h))]
          simp only [exists_true_left, hadj_Ti]
          rw [insertLeafAux_adj_inl_inr_iff]
          simp
        · rw [← hemb_i_true, hfn_j hj, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
            Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
            Y.coloredTree Y.skeleton (hTj_symm_ne j hj w hw)
            (hTi_symm_ne (.inr true) (fun h ↦ by cases h))]
          refine iff_of_false (fun ⟨h, _⟩ ↦ hj (hjY_inj h)) ?_
          rintro ⟨h, _⟩
          cases h
    · have hfn_b : ∀ b : Bool, fn (.inr b) = embY (jY i) (αTi.symm (.inr b)) := fun b ↦ by
        cases b
        · exact hemb_i_false.symm
        · exact hemb_i_true.symm
      rw [hfn_b b₁, hfn_b b₂, graftSimpleGraph_adj_embedColoredVert_iff (by simp)
        Y.activeColors hSY_card Y.leafSet Y.pairwiseDisjoint_leafSet Y.biUnion_leafSet
        Y.coloredTree Y.skeleton (hTi_symm_ne (.inr b₁) (fun h ↦ by cases h))
        (hTi_symm_ne (.inr b₂) (fun h ↦ by cases h))]
      simp only [exists_true_left, hadj_Ti]
      rfl
  exact X'.forgetColors_eq_reinsertLeaf_of_iso Y eH
    { toEquiv := ψEquiv, map_rel_iff' := fun {u v} ↦ hadj_iff u v } rfl (fun _ ↦ rfl)

/-! ### 2. Commutation of `forgetColors` with Both Colored Half-Steps -/

private lemma insertColorLeaf_inl_leafSet {n : ℕ} (X' : HalfStepColoredState n)
    (i : X'.activeColors) (ei : (X'.coloredTree i).Edge) (j : ℕ) :
    (X'.insertColorLeaf (.inl ⟨i, ei⟩)).leafSet j =
      if j = i.1 then insert X'.removedLeaf.1 (X'.leafSet j) else X'.leafSet j := rfl

private lemma insertColorLeaf_inl_coloredTree_self_heq {n : ℕ} (X' : HalfStepColoredState n)
    (i : X'.activeColors) (ei : (X'.coloredTree i).Edge) :
    HEq ((X'.insertColorLeaf (.inl ⟨i, ei⟩)).coloredTree i)
      ((X'.coloredTree i).insertLeaf (removedLeaf_notMem_insert_leafSet X' i) ei) :=
  (heq_of_eq (dite_eq_left (rfl : i = i))).trans (cast_heq _ _)

private lemma insertColorLeaf_inl_coloredTree_other_heq {n : ℕ} (X' : HalfStepColoredState n)
    (i : X'.activeColors) (ei : (X'.coloredTree i).Edge) (j : X'.activeColors) (hj : j ≠ i) :
    HEq ((X'.insertColorLeaf (.inl ⟨i, ei⟩)).coloredTree j) (X'.coloredTree j) := by
  change HEq (if hji : j = i then _ else (X'.coloredTree j).cast _) _
  rw [dite_eq_right hj]
  exact cast_heq _ _

private lemma insertColorLeaf_inr_leafSet {n : ℕ} (X' : HalfStepColoredState n)
    (e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors) (j : ℕ) :
    (X'.insertColorLeaf (.inr e0)).leafSet j =
      if j = X'.nextUnusedColor.1 then {X'.removedLeaf.1} else X'.leafSet j := rfl

private lemma insertColorLeaf_inr_coloredTree_heq {n : ℕ} (X' : HalfStepColoredState n)
    (e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors)
    (j : X'.activeColors) :
    HEq ((X'.insertColorLeaf (.inr e0)).coloredTree
        ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
      (X'.coloredTree j) := by
  have hjc : j.1 ≠ X'.nextUnusedColor.1 :=
    fun h ↦ (Finset.mem_sdiff.mp X'.nextUnusedColor.2).2 (h ▸ j.2)
  change HEq (if h : j.1 = X'.nextUnusedColor.1 then _ else
      (X'.coloredTree ⟨j.1, _⟩).cast _) (X'.coloredTree j)
  rw [dite_eq_right hjc]
  exact cast_heq _ _

/-- Forgetting colors after the second colored half-step `(X', e) ↦ X'.insertColorLeaf e`
equals reinserting `X'.removedLeaf` into `X'.forgetColors` along `X'.edgeEquiv e`. -/
theorem HalfStepColoredState.forgetColors_insertColorLeaf {n : ℕ} (X' : HalfStepColoredState n)
    (e : X'.Edge) :
    (X'.insertColorLeaf e).forgetColors =
      Cladogram.reinsertLeaf X'.removedLeaf.2 X'.forgetColors (X'.edgeEquiv e) := by
  rw [X'.edgeEquiv_apply e]
  cases e with
  | inl p =>
    rcases p with ⟨i, ei⟩
    rw [X'.edgeToGraftEdge_inl i ei]
    refine X'.forgetColors_of_insertOnColorTree (X'.insertColorLeaf (.inl ⟨i, ei⟩)) i ei
      rfl (by simp [insertColorLeaf_inl_leafSet]) (fun j hj ↦ by
        have hji : j.1 ≠ i.1 := fun h ↦ hj (Subtype.ext h)
        simp [insertColorLeaf_inl_leafSet, hji])
      (insertColorLeaf_inl_coloredTree_self_heq X' i ei)
      (fun j hj ↦ insertColorLeaf_inl_coloredTree_other_heq X' i ei j hj)
      (HEq.refl _)
  | inr e0 =>
    rw [X'.edgeToGraftEdge_inr e0]
    let cNew := X'.nextUnusedColor
    have hcNew_not : cNew.1 ∉ X'.activeColors := (Finset.mem_sdiff.mp cNew.2).2
    refine X'.forgetColors_of_insertSingletonOnSkeleton (X'.insertColorLeaf (.inr e0))
      hcNew_not e0.1 rfl (by simp [insertColorLeaf_inr_leafSet, cNew])
      (fun j hj ↦ by
        have hjc : j ≠ cNew.1 := fun h ↦ hcNew_not (h ▸ hj)
        simp [insertColorLeaf_inr_leafSet, cNew, hjc])
      (fun j ↦ insertColorLeaf_inr_coloredTree_heq X' e0 j)
      (Cladogram.cast_refl_apply _).symm

private lemma erase_insert_zero_aux {S : Finset ℕ} {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (insert 0 S).erase ℓ = insert 0 (S.erase ℓ) := by
  ext a
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨haℓ, rfl | haS⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨haℓ, haS⟩
  · rintro (rfl | ⟨haℓ, haS⟩)
    · exact ⟨hℓ.symm, Or.inl rfl⟩
    · exact ⟨haℓ, Or.inr haS⟩

private lemma insertLeaf_cast_castEdge_heq_of_eq {M₁ M₂ : Finset ℕ} (h : M₁ = M₂)
    (T₁ : Cladogram M₁) {T₂ : Cladogram M₂} (hT : T₂ = T₁.cast h)
    {x : ℕ} (hx₁ : x ∉ M₁) (hx₂ : x ∉ M₂) (e₁ : T₁.Edge) {e₂ : T₂.Edge}
    (he : HEq e₂ (Cladogram.castEdge h T₁ e₁)) :
    HEq (T₂.insertLeaf hx₂ e₂) (T₁.insertLeaf hx₁ e₁) := by
  subst hT
  cases eq_of_heq he
  exact insertLeaf_cast_castEdge_heq h T₁ hx₁ hx₂ e₁

private def edgeCastOfEq {L : Finset ℕ} {T₁ T₂ : Cladogram L} (h : T₁ = T₂) (e : T₁.Edge) :
    T₂.Edge :=
  h ▸ e

private lemma edgeCastOfEq_heq {L : Finset ℕ} {T₁ T₂ : Cladogram L} (h : T₁ = T₂) (e : T₁.Edge) :
    HEq (edgeCastOfEq h e) e := by
  subst h; rfl

private lemma halfStep_activeColors_eq {n : ℕ} (X : ColoredCladogram n)
    (h4 : 4 ≤ X.numColors) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) :
    (X.halfStep h4 ℓ).activeColors =
      if X.colorSize (X.leafColor ℓ).1 = 1 then X.activeColors.erase (X.leafColor ℓ).1
      else X.activeColors := rfl

private lemma halfStep_leafSet_eq {n : ℕ} (X : ColoredCladogram n)
    (h4 : 4 ≤ X.numColors) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) (j : ℕ) :
    (X.halfStep h4 ℓ).leafSet j = (X.leafSet j).erase ℓ.1 := rfl

private lemma halfStep_skeleton_eq_of_eq_one {n : ℕ} (X : ColoredCladogram n)
    (h4 : 4 ≤ X.numColors) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n})
    (hc1 : X.colorSize (X.leafColor ℓ).1 = 1)
    (hC : (X.halfStep h4 ℓ).activeColors = X.activeColors.erase (X.leafColor ℓ).1) :
    (X.halfStep h4 ℓ).skeleton =
      (X.skeleton.removeLeaf (by have : 4 ≤ #X.activeColors := h4; omega)
        (X.leafColor ℓ)).cast hC.symm :=
  eq_cast_of_heq hC.symm ((heq_of_eq (dite_eq_left hc1)).trans (cast_heq _ _))

private lemma halfStep_skeleton_heq_of_ne_one {n : ℕ} (X : ColoredCladogram n)
    (h4 : 4 ≤ X.numColors) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n})
    (hc1 : X.colorSize (X.leafColor ℓ).1 ≠ 1) :
    HEq X.skeleton (X.halfStep h4 ℓ).skeleton := by
  change HEq X.skeleton (if hc : X.colorSize (X.leafColor ℓ).1 = 1 then _ else X.skeleton.cast _)
  rw [dite_eq_right hc1]
  exact (cast_heq _ _).symm

private lemma halfStep_coloredTree_heq_other {n : ℕ} (X : ColoredCladogram n)
    (h4 : 4 ≤ X.numColors) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n})
    (j : (X.halfStep h4 ℓ).activeColors) (hjc : j.1 ≠ (X.leafColor ℓ).1)
    (hjA : j.1 ∈ X.activeColors) :
    HEq (X.coloredTree ⟨j.1, hjA⟩) ((X.halfStep h4 ℓ).coloredTree j) := by
  change HEq _ (if h : j.1 = (X.leafColor ℓ).1 then _ else (X.coloredTree ⟨j.1, _⟩).cast _)
  rw [dite_eq_right hjc]
  exact (cast_heq _ _).symm

private lemma halfStep_coloredTree_eq_self {n : ℕ} (X : ColoredCladogram n)
    (h4 : 4 ≤ X.numColors) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n})
    (i : (X.halfStep h4 ℓ).activeColors) (hic : i.1 = (X.leafColor ℓ).1)
    (hcard3 : 3 ≤ #(insert 0 (X.leafSet (X.leafColor ℓ).1)))
    (hmem : ℓ.1 ∈ insert 0 (X.leafSet (X.leafColor ℓ).1))
    (h_er : (insert 0 (X.leafSet (X.leafColor ℓ).1)).erase ℓ.1 =
      insert 0 ((X.halfStep h4 ℓ).leafSet i.1)) :
    (X.halfStep h4 ℓ).coloredTree i =
      ((X.coloredTree (X.leafColor ℓ)).removeLeaf hcard3 ⟨ℓ.1, hmem⟩).cast h_er :=
  eq_cast_of_heq h_er ((heq_of_eq (dite_eq_left hic)).trans (cast_heq _ _))

/-- Forgetting colors after the first colored half-step `X.halfStep h4 ℓ` equals removing leaf
`ℓ` from `X.forgetColors`. -/
theorem ColoredCladogram.forgetColors_halfStep {n : ℕ} (X : ColoredCladogram n)
    (h4 : 4 ≤ X.numColors) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) :
    (X.halfStep h4 ℓ).forgetColors =
      X.forgetColors.removeLeaf (by
        have hn4 := h4.trans X.numColors_le
        simp; omega) ℓ := by
  let X' := X.halfStep h4 ℓ
  let c := X.leafColor ℓ
  have hℓ0 : ℓ.1 ≠ 0 := by have := Finset.mem_Icc.mp ℓ.2; omega
  have hℓ_mem : ℓ.1 ∈ X.leafSet c.1 := X.mem_leafSet_leafColor ℓ
  have hℓ_notMem_other : ∀ j : ℕ, j ≠ c.1 → ℓ.1 ∉ X.leafSet j := fun j hj hm ↦ by
    by_cases hjA : j ∈ X.activeColors
    · exact Finset.disjoint_left.mp (X.pairwiseDisjoint_leafSet hjA c.2 hj) hm hℓ_mem
    · rw [X.leafSet_eq_empty_of_notMem j hjA] at hm
      exact Finset.notMem_empty _ hm
  have hnL : 3 ≤ #(Finset.Icc 1 n) := by
    have hn4 : 4 ≤ n := h4.trans X.numColors_le
    simp; omega
  let xf : Cladogram ((Finset.Icc 1 n).erase ℓ.1) := X'.forgetColors
  suffices hreins : ∃ e : xf.Edge, X.forgetColors = Cladogram.reinsertLeaf ℓ.2 xf e by
    obtain ⟨e, he⟩ := hreins
    rw [he, Cladogram.removeLeaf_reinsertLeaf]
  by_cases hc1 : X.colorSize c.1 = 1
  · have hC'_eq : X'.activeColors = X.activeColors.erase c.1 := by
      simp [X', halfStep_activeColors_eq, c, hc1]
    have hC : insert c.1 X'.activeColors = X.activeColors := by
      rw [hC'_eq, Finset.insert_erase c.2]
    have hc_not : c.1 ∉ X'.activeColors := by
      rw [hC'_eq]; exact Finset.notMem_erase c.1 _
    have hC3 : 3 ≤ #X.activeColors := by
      have : 4 ≤ #X.activeColors := h4
      omega
    let S_rem := X.skeleton.removeLeaf hC3 c
    have hS'_eq : X'.skeleton = S_rem.cast hC'_eq.symm :=
      halfStep_skeleton_eq_of_eq_one X h4 ℓ hc1 hC'_eq
    let e_rem : S_rem.Edge := X.skeleton.removedEdge hC3 c
    let e_s : X'.skeleton.Edge :=
      edgeCastOfEq hS'_eq.symm (Cladogram.castEdge hC'_eq.symm S_rem e_rem)
    have hins_heq : HEq (X'.skeleton.insertLeaf hc_not e_s)
        (S_rem.insertLeaf (Finset.notMem_erase c.1 _) e_rem) :=
      insertLeaf_cast_castEdge_heq_of_eq hC'_eq.symm S_rem hS'_eq
        (Finset.notMem_erase c.1 _) hc_not e_rem (edgeCastOfEq_heq hS'_eq.symm _)
    have hS : X.skeleton = (X'.skeleton.insertLeaf hc_not e_s).cast hC := by
      have hreins_S : X.skeleton = (S_rem.insertLeaf (Finset.notMem_erase c.1 _) e_rem).cast
          (Finset.insert_erase c.2) := by
        rw [← Cladogram.reinsertLeaf_def]
        exact (Cladogram.reinsertLeaf_removeLeaf_removedEdge X.skeleton hC3 c).symm
      exact eq_cast_of_heq hC ((heq_of_eq hreins_S).trans
        ((cast_heq _ _).trans hins_heq.symm))
    have hL_sing : X.leafSet c.1 = {ℓ.1} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
      have hxp : ℓ.1 = x := Finset.mem_singleton.mp (hx ▸ hℓ_mem)
      rw [hx, hxp]
    have hL_old : ∀ j ∈ X'.activeColors, X.leafSet j = X'.leafSet j := fun j hj ↦ by
      have hjc : j ≠ c.1 := fun h ↦ hc_not (h ▸ hj)
      dsimp only [X']
      rw [halfStep_leafSet_eq, Finset.erase_eq_of_notMem (hℓ_notMem_other j hjc)]
    have hT_old : ∀ j : X'.activeColors,
        HEq (X.coloredTree ⟨j.1, hC ▸ Finset.mem_insert_of_mem j.2⟩) (X'.coloredTree j) := by
      intro j
      have hjc : j.1 ≠ c.1 := fun h ↦ hc_not (h ▸ j.2)
      exact halfStep_coloredTree_heq_other X h4 ℓ j hjc _
    exact ⟨_, X'.forgetColors_of_insertSingletonOnSkeleton X hc_not e_s hC hL_sing hL_old
      hT_old hS⟩
  · have hC : X'.activeColors = X.activeColors := by
      simp [X', halfStep_activeColors_eq, c, hc1]
    let i : X'.activeColors := ⟨c.1, hC.symm ▸ c.2⟩
    have hc_pos : 1 ≤ X.colorSize c.1 := (X.colorSize_pos_iff c.1).mpr c.2
    have h0c : (0 : ℕ) ∉ X.leafSet c.1 := fun hm ↦ by
      have hsub := Finset.mem_Icc.mp (X.leafSet_subset_icc c.1 hm); omega
    have hcard3 : 3 ≤ #(insert 0 (X.leafSet c.1)) := by
      rw [Finset.card_insert_of_notMem h0c]
      rw [ColoredCladogram.colorSize_def] at hc1 hc_pos
      omega
    have h_er_eq : (insert 0 (X.leafSet c.1)).erase ℓ.1 = insert 0 (X'.leafSet i.1) := by
      rw [erase_insert_zero_aux hℓ0]
      rfl
    let T_rem := (X.coloredTree c).removeLeaf hcard3 ⟨ℓ.1, Finset.mem_insert_of_mem hℓ_mem⟩
    have hTi_eq : X'.coloredTree i = T_rem.cast h_er_eq :=
      halfStep_coloredTree_eq_self X h4 ℓ i rfl hcard3 _ h_er_eq
    let e_rem : T_rem.Edge :=
      (X.coloredTree c).removedEdge hcard3 ⟨ℓ.1, Finset.mem_insert_of_mem hℓ_mem⟩
    let ei : (X'.coloredTree i).Edge :=
      edgeCastOfEq hTi_eq.symm (Cladogram.castEdge h_er_eq T_rem e_rem)
    have hL_i : insert ℓ.1 (X'.leafSet i.1) = X.leafSet i.1 := by
      change insert ℓ.1 ((X.leafSet c.1).erase ℓ.1) = X.leafSet c.1
      exact Finset.insert_erase hℓ_mem
    have hL_other : ∀ j : X'.activeColors, j ≠ i → X.leafSet j.1 = X'.leafSet j.1 := by
      intro j hj
      have hjc : j.1 ≠ c.1 := fun h ↦ hj (Subtype.ext h)
      dsimp only [X']
      rw [halfStep_leafSet_eq, Finset.erase_eq_of_notMem (hℓ_notMem_other j.1 hjc)]
    have hT_i : HEq (X.coloredTree ⟨i.1, hC ▸ i.2⟩)
        ((X'.coloredTree i).insertLeaf (removedLeaf_notMem_insert_leafSet X' i) ei) := by
      have hreins_T : X.coloredTree c =
          (T_rem.insertLeaf (Finset.notMem_erase ℓ.1 _) e_rem).cast
            (Finset.insert_erase (Finset.mem_insert_of_mem hℓ_mem)) := by
        rw [← Cladogram.reinsertLeaf_def]
        exact (Cladogram.reinsertLeaf_removeLeaf_removedEdge (X.coloredTree c) hcard3
          ⟨ℓ.1, Finset.mem_insert_of_mem hℓ_mem⟩).symm
      have hins_heq : HEq
          ((X'.coloredTree i).insertLeaf (removedLeaf_notMem_insert_leafSet X' i) ei)
          (T_rem.insertLeaf (Finset.notMem_erase ℓ.1 _) e_rem) :=
        insertLeaf_cast_castEdge_heq_of_eq h_er_eq T_rem hTi_eq
          (Finset.notMem_erase ℓ.1 _) (removedLeaf_notMem_insert_leafSet X' i) e_rem
          (edgeCastOfEq_heq hTi_eq.symm _)
      exact ((heq_of_eq hreins_T).trans (cast_heq _ _)).trans hins_heq.symm
    have hT_other : ∀ j : X'.activeColors, j ≠ i →
        HEq (X.coloredTree ⟨j.1, hC ▸ j.2⟩) (X'.coloredTree j) := fun j hj ↦
      halfStep_coloredTree_heq_other X h4 ℓ j (fun h ↦ hj (Subtype.ext h)) _
    have hS : HEq X.skeleton X'.skeleton :=
      halfStep_skeleton_heq_of_ne_one X h4 ℓ hc1
    exact ⟨_, X'.forgetColors_of_insertOnColorTree X i ei hC hL_i hL_other hT_i hT_other hS⟩

/-! ### 3. Markov-Chain Intertwining Between Colored and Aldous Chains -/

/-- Exact Markov-chain intertwining between `coloredMatrix n` and `aldousMatrix n` along
`ColoredCladogram.forgetColors` whenever $4 \le X.\mathrm{numColors}$. -/
theorem sum_coloredMatrix_forgetColors_eq_aldousMatrix {n : ℕ} {X : ColoredCladogram n}
    (h4 : 4 ≤ X.numColors) (y : CladogramN n) :
    (∑ Y : ColoredCladogram n, if Y.forgetColors = y then coloredMatrix n X Y else 0) =
      aldousMatrix n X.forgetColors y := by
  classical
  have hn4 : 4 ≤ n := h4.trans X.numColors_le
  have hn3 : 3 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h2n5_pos : 0 < 2 * n - 5 := by omega
  have h2n5_ne : ((2 * n - 5 : ℕ) : ℝ) ≠ 0 := by positivity
  have hLHS :
      (∑ Y : ColoredCladogram n, if Y.forgetColors = y then coloredMatrix n X Y else 0) =
        (1 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) *
          ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
            ∑ e : (X.halfStep h4 ℓ).Edge,
              if ((X.halfStep h4 ℓ).insertColorLeaf e).forgetColors = y then (1 : ℝ) else 0 := by
    simp_rw [coloredMatrix_apply, coloredStepProb_of_four_le h4]
    simp only [Nat.cast_mul]
    have hpull : ∀ Y : ColoredCladogram n,
        (if Y.forgetColors = y then
          (1 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) *
            ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
              ((Finset.univ.filter fun e : (X.halfStep h4 ℓ).Edge ↦
                (X.halfStep h4 ℓ).insertColorLeaf e = Y).card : ℝ)
        else 0) =
        (1 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) *
          ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
            if Y.forgetColors = y then
              ((Finset.univ.filter fun e : (X.halfStep h4 ℓ).Edge ↦
                (X.halfStep h4 ℓ).insertColorLeaf e = Y).card : ℝ)
            else 0 := fun Y ↦ by
      split_ifs <;> simp
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hsplit := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (X.halfStep h4 ℓ).Edge))
      (t := (Finset.univ : Finset (ColoredCladogram n)))
      (g := fun e ↦ (X.halfStep h4 ℓ).insertColorLeaf e)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun e ↦ if ((X.halfStep h4 ℓ).insertColorLeaf e).forgetColors = y then (1 : ℝ) else 0)
    rw [← hsplit]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hcongr :
        ∑ e ∈ Finset.univ.filter (fun e : (X.halfStep h4 ℓ).Edge ↦
          (X.halfStep h4 ℓ).insertColorLeaf e = Y),
          (if ((X.halfStep h4 ℓ).insertColorLeaf e).forgetColors = y then (1 : ℝ) else 0) =
        ∑ _e ∈ Finset.univ.filter (fun e : (X.halfStep h4 ℓ).Edge ↦
          (X.halfStep h4 ℓ).insertColorLeaf e = Y),
          (if Y.forgetColors = y then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    split_ifs <;> ring
  rw [hLHS, aldousMatrix_apply_of_three_le hn3, aldousStepProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only
  let X' := X.halfStep h4 ℓ
  let x' := X.forgetColors.removeLeaf (by simpa using hn3) ℓ
  have hx'_eq : x' = X'.forgetColors := (X.forgetColors_halfStep h4 ℓ).symm
  have hcard_x' : (Fintype.card x'.Edge : ℝ) = ((2 * n - 5 : ℕ) : ℝ) := by
    rw [Cladogram.card_edge, Finset.card_erase_of_mem ℓ.2, Nat.card_Icc]
    have : 2 * (n + 1 - 1 - 1) - 3 = 2 * n - 5 := by omega
    rw [this]
  have hsum_subst :
      (∑ e : x'.Edge, if Cladogram.reinsertLeaf ℓ.2 x' e = y then (1 : ℝ) else 0) =
        ∑ e : X'.forgetColors.Edge,
          if Cladogram.reinsertLeaf ℓ.2 X'.forgetColors e = y then (1 : ℝ) else 0 := by
    have hgen : ∀ {A B : Cladogram ((Finset.Icc 1 n).erase ℓ.1)}, A = B →
        (∑ e : A.Edge, if Cladogram.reinsertLeaf ℓ.2 A e = y then (1 : ℝ) else 0) =
          ∑ e : B.Edge, if Cladogram.reinsertLeaf ℓ.2 B e = y then (1 : ℝ) else 0 := by
      rintro A _ rfl; rfl
    exact hgen hx'_eq
  have hsum_eqv :
      (∑ e : X'.Edge, if (X'.insertColorLeaf e).forgetColors = y then (1 : ℝ) else 0) =
        ∑ e : X'.forgetColors.Edge,
          if Cladogram.reinsertLeaf ℓ.2 X'.forgetColors e = y then (1 : ℝ) else 0 := by
    refine Fintype.sum_equiv X'.edgeEquiv
      (fun e ↦ if (X'.insertColorLeaf e).forgetColors = y then (1 : ℝ) else 0)
      (fun e' ↦ if Cladogram.reinsertLeaf ℓ.2 X'.forgetColors e' = y then (1 : ℝ) else 0)
      fun e ↦ ?_
    rw [X'.forgetColors_insertColorLeaf e]
    rfl
  rw [← Finset.mul_sum, hcard_x', hsum_subst, ← hsum_eqv]
  ring

/-- One-step Markov transition kernel on `CladogramN n` ($n \ge 3$) associated with
`aldousMatrix n`. -/
noncomputable def aldousKernel {n : ℕ} (hn : 3 ≤ n)
    [MeasurableSpace (CladogramN n)] [DiscreteMeasurableSpace (CladogramN n)] :
    Kernel (CladogramN n) (CladogramN n) :=
  stochasticMatrixKernel (isStochasticMatrix_aldousMatrix hn)

/-- Definitional unfolding of `aldousKernel`. -/
theorem aldousKernel_def {n : ℕ} (hn : 3 ≤ n)
    [MeasurableSpace (CladogramN n)] [DiscreteMeasurableSpace (CladogramN n)] :
    aldousKernel hn = stochasticMatrixKernel (isStochasticMatrix_aldousMatrix hn) := by
  rw [aldousKernel]

/-- `aldousKernel hn` is a Markov kernel. -/
theorem isMarkovKernel_aldousKernel {n : ℕ} (hn : 3 ≤ n)
    [MeasurableSpace (CladogramN n)] [DiscreteMeasurableSpace (CladogramN n)] :
    IsMarkovKernel (aldousKernel hn) :=
  instIsMarkovKernelStochasticMatrixKernel (isStochasticMatrix_aldousMatrix hn)

private lemma coloredKernel_eq {n : ℕ} (hn : 4 ≤ n) :
    coloredKernel hn = stochasticMatrixKernel (isStochasticMatrix_coloredMatrix hn) := rfl

/-- Markov-kernel intertwining: for $n \ge 4$ and any colored cladogram $X$ with
$4 \le X.\mathrm{numColors}$, pushing forward `coloredKernel hn X` along
`ColoredCladogram.forgetColors` yields `aldousKernel (by omega) X.forgetColors`. -/
theorem coloredKernel_map_forgetColors_of_four_le {n : ℕ} (hn : 4 ≤ n)
    [MeasurableSpace (CladogramN n)] [DiscreteMeasurableSpace (CladogramN n)]
    {X : ColoredCladogram n} (h4 : 4 ≤ X.numColors) :
    (coloredKernel hn X).map ColoredCladogram.forgetColors =
      aldousKernel (by omega) X.forgetColors := by
  rw [coloredKernel_eq, aldousKernel, stochasticMatrixKernel_map_eq_iff]
  exact sum_coloredMatrix_forgetColors_eq_aldousMatrix h4

end Papers.arxiv_2609_16955
