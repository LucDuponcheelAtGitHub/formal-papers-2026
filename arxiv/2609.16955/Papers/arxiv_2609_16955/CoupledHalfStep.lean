module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.ColoredLiftStep

/-!
# Half-Step Coupling Agreement and Canonical Colored-Edge Bijection

This module formalizes agreement of positive-color components
(`HalfStepColoredState.SameColoredComponents`) between coupled intermediate half-step states
`X'` and `Y'`, constructs the canonical bijection `coupledColorEdgeEquiv` between their colored
component edges (`Section 2.3`, lines 2196–2208), and proves that both the first colored
half-step and both branches of the second colored half-step preserve `SameColoredComponents`.

## Main declarations

- `HalfStepColoredState.SameColoredComponents`: agreement of removed leaf, active colors, leaf
  sets, and rooted monochromatic trees across two intermediate states `X'` and `Y'`.
- `HalfStepColoredState.sameColoredComponents_halfStep`: preservation of component agreement under
  the first colored half-step with a shared leaf label.
- `HalfStepColoredState.coupledColorEdgeEquiv`, `HalfStepColoredState.coupledColorEdgeEquiv_fst`:
  canonical bijection between colored component edges of `X'` and `Y'`.
- `HalfStepColoredState.sameColoredComponents_insertColorLeaf_inl`,
  `HalfStepColoredState.sameColoredComponents_insertColorLeaf_inr`: preservation of
  `SameColoredComponents` across both colored-edge and uncolored-edge reinsertions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`),
Section 2.3 (`\label{s: definition of the two-step coupling}`, lines 2193–2208).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset Nat
open Finset PhylogeneticTree SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Half-Step Invariant Agreement and Canonical Colored-Edge Equivalence -/

/-- Agreement of positive-color components between two half-step states `X'` and `Y'`. -/
structure HalfStepColoredState.SameColoredComponents {n : ℕ}
    (X' Y' : HalfStepColoredState n) : Prop where
  /-- Same removed leaf label. -/
  removedLeaf_eq : X'.removedLeaf = Y'.removedLeaf
  /-- Same remaining active colors. -/
  activeColors_eq : X'.activeColors = Y'.activeColors
  /-- Same remaining leaf sets for every color. -/
  leafSet_eq : X'.leafSet = Y'.leafSet
  /-- Identical rooted monochromatic subtrees for every active color. -/
  coloredTree_heq : ∀ i : X'.activeColors,
    HEq (X'.coloredTree i) (Y'.coloredTree ⟨i.1, activeColors_eq ▸ i.2⟩)

namespace HalfStepColoredState

private lemma leafColor_val_eq_of_sameColoredComponents {n : ℕ} {X Y : ColoredCladogram n}
    (hXY : _root_.Papers.arxiv_2609_16955.SameColoredComponents X Y)
    (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) : (X.leafColor ℓ).1 = (Y.leafColor ℓ).1 := by
  have hmem : ℓ.1 ∈ Y.leafSet (X.leafColor ℓ).1 := by
    rw [← hXY.leafSet_eq]
    exact X.mem_leafSet_leafColor ℓ
  have hcol : Y.leafColor ℓ = ⟨(X.leafColor ℓ).1, hXY.activeColors_eq ▸ (X.leafColor ℓ).2⟩ :=
    (Y.leafColor_eq_iff ℓ ⟨(X.leafColor ℓ).1, hXY.activeColors_eq ▸ (X.leafColor ℓ).2⟩).mpr hmem
  exact (congrArg Subtype.val hcol).symm

private lemma cast_cladogram_heq_of_heq {A₁ A₂ B₁ B₂ : Finset ℕ}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hAB₁ : A₁ = B₁) (hAB₂ : A₂ = B₂)
    {T₁ : Cladogram A₁} {T₂ : Cladogram A₂} (hT : HEq T₁ T₂) :
    HEq (T₁.cast hAB₁) (T₂.cast hAB₂) := by
  subst hA hB
  obtain rfl : T₁ = T₂ := eq_of_heq hT
  exact (cast_heq _ _).trans (cast_heq _ _).symm

private lemma removeLeaf_heq_of_heq {A₁ A₂ B₁ B₂ : Finset ℕ}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hcard₁ : 3 ≤ #A₁) (hcard₂ : 3 ≤ #A₂)
    {T₁ : Cladogram A₁} {T₂ : Cladogram A₂} (hT : HEq T₁ T₂)
    {ℓ₁ : {a : ℕ // a ∈ A₁}} {ℓ₂ : {a : ℕ // a ∈ A₂}} (hℓ : ℓ₁.1 = ℓ₂.1)
    (hAB₁ : A₁.erase ℓ₁.1 = B₁) (hAB₂ : A₂.erase ℓ₂.1 = B₂) :
    HEq ((T₁.removeLeaf hcard₁ ℓ₁).cast hAB₁) ((T₂.removeLeaf hcard₂ ℓ₂).cast hAB₂) := by
  subst hA hB
  obtain rfl : T₁ = T₂ := eq_of_heq hT
  obtain rfl : ℓ₁ = ℓ₂ := Subtype.ext hℓ
  exact (cast_heq _ _).trans (cast_heq _ _).symm

private lemma halfStep_coloredTree_eq_removeLeaf_cast {n : ℕ} (X : ColoredCladogram n)
    (h4 : 4 ≤ X.numColors) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n})
    (i : (X.halfStep h4 ℓ).activeColors) (hic : i.1 = (X.leafColor ℓ).1) :
    ∃ (hcard : 3 ≤ #(insert 0 (X.leafSet (X.leafColor ℓ).1)))
      (hmem : ℓ.1 ∈ insert 0 (X.leafSet (X.leafColor ℓ).1))
      (her : (insert 0 (X.leafSet (X.leafColor ℓ).1)).erase ℓ.1 =
        insert 0 ((X.halfStep h4 ℓ).leafSet i.1)),
      (X.halfStep h4 ℓ).coloredTree i =
        ((X.coloredTree (X.leafColor ℓ)).removeLeaf hcard ⟨ℓ.1, hmem⟩).cast her := by
  have hc_pos : 1 ≤ X.colorSize (X.leafColor ℓ).1 :=
    (X.colorSize_pos_iff _).mpr (X.leafColor ℓ).2
  have hc_ne1 : X.colorSize (X.leafColor ℓ).1 ≠ 1 := by
    intro hc1
    have hi_mem := i.2
    change i.1 ∈ if X.colorSize (X.leafColor ℓ).1 = 1 then
      X.activeColors.erase (X.leafColor ℓ).1 else X.activeColors at hi_mem
    rw [ite_eq_left hc1] at hi_mem
    exact (Finset.mem_erase.mp hi_mem).1 hic
  have h0c : (0 : ℕ) ∉ X.leafSet (X.leafColor ℓ).1 := fun hm ↦ by
    have hsub := Finset.mem_Icc.mp (X.leafSet_subset_icc _ hm)
    omega
  have hcard : 3 ≤ #(insert 0 (X.leafSet (X.leafColor ℓ).1)) := by
    rw [Finset.card_insert_of_notMem h0c]
    rw [ColoredCladogram.colorSize_def] at hc_pos hc_ne1
    omega
  have hmem : ℓ.1 ∈ insert 0 (X.leafSet (X.leafColor ℓ).1) :=
    Finset.mem_insert_of_mem (X.mem_leafSet_leafColor ℓ)
  have hℓ0 : ℓ.1 ≠ 0 := by
    have := Finset.mem_Icc.mp ℓ.2
    omega
  have her : (insert 0 (X.leafSet (X.leafColor ℓ).1)).erase ℓ.1 =
      insert 0 ((X.halfStep h4 ℓ).leafSet i.1) := by
    change (insert 0 (X.leafSet (X.leafColor ℓ).1)).erase ℓ.1 =
      insert 0 ((X.leafSet i.1).erase ℓ.1)
    rw [hic]
    ext a
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨haℓ, rfl | haL⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨haℓ, haL⟩
    · rintro (rfl | ⟨haℓ, haL⟩)
      · exact ⟨hℓ0.symm, Or.inl rfl⟩
      · exact ⟨haℓ, Or.inr haL⟩
  refine ⟨hcard, hmem, her, ?_⟩
  exact eq_cast_of_heq her ((heq_of_eq (dite_eq_left hic)).trans (cast_heq _ _))

private lemma halfStep_coloredTree_eq_cast {n : ℕ} (X : ColoredCladogram n)
    (h4 : 4 ≤ X.numColors) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n})
    (i : (X.halfStep h4 ℓ).activeColors) (hic : i.1 ≠ (X.leafColor ℓ).1) :
    ∃ (hiA : i.1 ∈ X.activeColors) (hL : insert 0 (X.leafSet i.1) =
        insert 0 ((X.halfStep h4 ℓ).leafSet i.1)),
      (X.halfStep h4 ℓ).coloredTree i = (X.coloredTree ⟨i.1, hiA⟩).cast hL := by
  have hiA : i.1 ∈ X.activeColors := by
    have hi_mem := i.2
    change i.1 ∈ if X.colorSize (X.leafColor ℓ).1 = 1 then
      X.activeColors.erase (X.leafColor ℓ).1 else X.activeColors at hi_mem
    split_ifs at hi_mem
    · exact (Finset.mem_erase.mp hi_mem).2
    · exact hi_mem
  have hL : insert 0 (X.leafSet i.1) = insert 0 ((X.halfStep h4 ℓ).leafSet i.1) := by
    change insert 0 (X.leafSet i.1) = insert 0 ((X.leafSet i.1).erase ℓ.1)
    have hnot : ℓ.1 ∉ X.leafSet i.1 := fun hm ↦
      Finset.disjoint_left.mp (X.pairwiseDisjoint_leafSet hiA (X.leafColor ℓ).2 hic)
        hm (X.mem_leafSet_leafColor ℓ)
    rw [Finset.erase_eq_of_notMem hnot]
  refine ⟨hiA, hL, ?_⟩
  exact eq_cast_of_heq hL ((heq_of_eq (dite_eq_right hic)).trans (cast_heq _ _))

/-- The first colored half-step preserves agreement of positive-color components. -/
theorem sameColoredComponents_halfStep {n : ℕ} {X Y : ColoredCladogram n}
    (hXY : _root_.Papers.arxiv_2609_16955.SameColoredComponents X Y)
    (h4X : 4 ≤ X.numColors) (h4Y : 4 ≤ Y.numColors)
    (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) :
    SameColoredComponents (X.halfStep h4X ℓ) (Y.halfStep h4Y ℓ) := by
  have hc_eq : (X.leafColor ℓ).1 = (Y.leafColor ℓ).1 :=
    leafColor_val_eq_of_sameColoredComponents hXY ℓ
  have hcs_eq : X.colorSize (X.leafColor ℓ).1 = Y.colorSize (Y.leafColor ℓ).1 := by
    rw [← hc_eq]
    exact hXY.colorSize_eq (X.leafColor ℓ).1
  have hC_eq : (X.halfStep h4X ℓ).activeColors = (Y.halfStep h4Y ℓ).activeColors := by
    change (if X.colorSize (X.leafColor ℓ).1 = 1 then
        X.activeColors.erase (X.leafColor ℓ).1 else X.activeColors) =
      if Y.colorSize (Y.leafColor ℓ).1 = 1 then
        Y.activeColors.erase (Y.leafColor ℓ).1 else Y.activeColors
    rw [hcs_eq, hc_eq, hXY.activeColors_eq]
  have hL_eq : (X.halfStep h4X ℓ).leafSet = (Y.halfStep h4Y ℓ).leafSet := by
    funext j
    change (X.leafSet j).erase ℓ.1 = (Y.leafSet j).erase ℓ.1
    rw [hXY.leafSet_eq]
  refine ⟨rfl, hC_eq, hL_eq, fun i ↦ ?_⟩
  let iY : (Y.halfStep h4Y ℓ).activeColors := ⟨i.1, hC_eq ▸ i.2⟩
  by_cases hic : i.1 = (X.leafColor ℓ).1
  · have hicY : iY.1 = (Y.leafColor ℓ).1 := hc_eq ▸ hic
    obtain ⟨hcardX, hmemX, herX, hX_eq⟩ := halfStep_coloredTree_eq_removeLeaf_cast X h4X ℓ i hic
    obtain ⟨hcardY, hmemY, herY, hY_eq⟩ := halfStep_coloredTree_eq_removeLeaf_cast Y h4Y ℓ iY hicY
    have hT_c : HEq (X.coloredTree (X.leafColor ℓ)) (Y.coloredTree (Y.leafColor ℓ)) := by
      have h1 := hXY.coloredTree_heq (X.leafColor ℓ)
      have hcY : (⟨(X.leafColor ℓ).1, hXY.activeColors_eq ▸ (X.leafColor ℓ).2⟩ :
          Y.activeColors) = Y.leafColor ℓ := Subtype.ext hc_eq
      rwa [hcY] at h1
    rw [hX_eq, hY_eq]
    exact removeLeaf_heq_of_heq
      ((congrArg (insert 0) (congrFun hXY.leafSet_eq (X.leafColor ℓ).1)).trans
        (by rw [hc_eq]))
      (congrArg (insert 0) (congrFun hL_eq i.1))
      hcardX hcardY hT_c rfl herX herY
  · have hicY : iY.1 ≠ (Y.leafColor ℓ).1 := fun h ↦ hic (h.trans hc_eq.symm)
    obtain ⟨hiAX, hLX, hX_eq⟩ := halfStep_coloredTree_eq_cast X h4X ℓ i hic
    obtain ⟨hiAY, hLY, hY_eq⟩ := halfStep_coloredTree_eq_cast Y h4Y ℓ iY hicY
    have hT_i : HEq (X.coloredTree ⟨i.1, hiAX⟩) (Y.coloredTree ⟨iY.1, hiAY⟩) :=
      hXY.coloredTree_heq ⟨i.1, hiAX⟩
    rw [hX_eq, hY_eq]
    exact cast_cladogram_heq_of_heq
      (congrArg (insert 0) (congrFun hXY.leafSet_eq i.1))
      (congrArg (insert 0) (congrFun hL_eq i.1))
      hLX hLY hT_i

private lemma coupledColorEdgeEquiv_cast_leaf {n : ℕ} {X' Y' : HalfStepColoredState n}
    (h : SameColoredComponents X' Y') (i : X'.activeColors) :
    insert 0 (X'.leafSet i.1) = insert 0 (Y'.leafSet (⟨i.1, h.activeColors_eq ▸ i.2⟩ :
      Y'.activeColors).1) :=
  congrArg (insert 0) (congrFun h.leafSet_eq i.1)

private lemma coupledColorEdgeEquiv_cast_tree {n : ℕ} {X' Y' : HalfStepColoredState n}
    (h : SameColoredComponents X' Y') (i : X'.activeColors) :
    (X'.coloredTree i).cast (coupledColorEdgeEquiv_cast_leaf h i) =
      Y'.coloredTree ⟨i.1, h.activeColors_eq ▸ i.2⟩ :=
  (eq_cast_of_heq (coupledColorEdgeEquiv_cast_leaf h i) (h.coloredTree_heq i).symm).symm

/-- Canonical bijection between colored component edges of `X'` and `Y'` whenever `X'` and `Y'`
share identical positive-color components. -/
noncomputable def coupledColorEdgeEquiv {n : ℕ} {X' Y' : HalfStepColoredState n}
    (h : SameColoredComponents X' Y') :
    (Σ i : X'.activeColors, (X'.coloredTree i).Edge) ≃
      (Σ j : Y'.activeColors, (Y'.coloredTree j).Edge) where
  toFun p :=
    let j : Y'.activeColors := ⟨p.1.1, h.activeColors_eq ▸ p.1.2⟩
    let eCast := Cladogram.castEdge (coupledColorEdgeEquiv_cast_leaf h p.1) (X'.coloredTree p.1) p.2
    ⟨j, coupledColorEdgeEquiv_cast_tree h p.1 ▸ eCast⟩
  invFun q :=
    let i : X'.activeColors := ⟨q.1.1, h.activeColors_eq.symm ▸ q.1.2⟩
    let hL := (coupledColorEdgeEquiv_cast_leaf h i).symm
    let hT : (Y'.coloredTree q.1).cast hL = X'.coloredTree i :=
      (eq_cast_of_heq hL (h.coloredTree_heq i)).symm
    ⟨i, hT ▸ Cladogram.castEdge hL (Y'.coloredTree q.1) q.2⟩
  left_inv p := by
    rcases p with ⟨i, e⟩
    have hC := h.activeColors_eq
    have hL := h.leafSet_eq
    have hT := h.coloredTree_heq
    rcases X' with ⟨rx, cx, _, _, lx, _, _, _, _, tx, sx⟩
    rcases Y' with ⟨ry, cy, _, _, ly, _, _, _, _, ty, sy⟩
    dsimp only at hC hL hT
    subst hC hL
    have htx : tx = ty := funext fun k ↦ eq_of_heq (hT k)
    subst htx
    rfl
  right_inv q := by
    rcases q with ⟨j, e⟩
    have hC := h.activeColors_eq
    have hL := h.leafSet_eq
    have hT := h.coloredTree_heq
    rcases X' with ⟨rx, cx, _, _, lx, _, _, _, _, tx, sx⟩
    rcases Y' with ⟨ry, cy, _, _, ly, _, _, _, _, ty, sy⟩
    dsimp only at hC hL hT
    subst hC hL
    have htx : tx = ty := funext fun k ↦ eq_of_heq (hT k)
    subst htx
    dsimp only
    rfl

/-- Color-preserving projection of `coupledColorEdgeEquiv`. -/
theorem coupledColorEdgeEquiv_fst {n : ℕ} {X' Y' : HalfStepColoredState n}
    (h : SameColoredComponents X' Y')
    (p : Σ i : X'.activeColors, (X'.coloredTree i).Edge) :
    (coupledColorEdgeEquiv h p).1.1 = p.1.1 := by rfl

private lemma coupledColorEdgeEquiv_snd_heq {n : ℕ} {X' Y' : HalfStepColoredState n}
    (h : SameColoredComponents X' Y')
    (p : Σ i : X'.activeColors, (X'.coloredTree i).Edge) :
    HEq p.2 (coupledColorEdgeEquiv h p).2 := by
  rcases p with ⟨i, e⟩
  have hC := h.activeColors_eq
  have hL := h.leafSet_eq
  have hT := h.coloredTree_heq
  rcases X' with ⟨rx, cx, _, _, lx, _, _, _, _, tx, sx⟩
  rcases Y' with ⟨ry, cy, _, _, ly, _, _, _, _, ty, sy⟩
  dsimp only at hC hL hT
  subst hC hL
  have htx : tx = ty := funext fun k ↦ eq_of_heq (hT k)
  subst htx
  dsimp only [coupledColorEdgeEquiv]
  exact HEq.rfl

private lemma insertLeaf_heq_of_heq {L₁ L₂ : Finset ℕ} (hL : L₁ = L₂)
    {T₁ : Cladogram L₁} {T₂ : Cladogram L₂} (hT : HEq T₁ T₂)
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ = ℓ₂) (h1 : ℓ₁ ∉ L₁) (h2 : ℓ₂ ∉ L₂)
    {e₁ : T₁.Edge} {e₂ : T₂.Edge} (he : HEq e₁ e₂) :
    HEq (T₁.insertLeaf h1 e₁) (T₂.insertLeaf h2 e₂) := by
  subst hL hℓ
  obtain rfl : T₁ = T₂ := eq_of_heq hT
  obtain rfl : e₁ = e₂ := eq_of_heq he
  rfl

private lemma insertColorLeaf_inl_coloredTree_self_eq {n : ℕ} (X' : HalfStepColoredState n)
    (p : Σ i : X'.activeColors, (X'.coloredTree i).Edge)
    {i : (X'.insertColorLeaf (.inl p)).activeColors} (hip : i = p.1) :
    ∃ hcast : insert X'.removedLeaf.1 (insert 0 (X'.leafSet p.1.1)) =
        insert 0 ((X'.insertColorLeaf (.inl p)).leafSet i.1),
      (X'.insertColorLeaf (.inl p)).coloredTree i =
        ((X'.coloredTree p.1).insertLeaf
          (removedLeaf_notMem_insert_leafSet X' p.1) p.2).cast hcast := by
  have hcast : insert X'.removedLeaf.1 (insert 0 (X'.leafSet p.1.1)) =
      insert 0 ((X'.insertColorLeaf (.inl p)).leafSet i.1) := by
    have hip1 : i.1 = p.1.1 := congrArg Subtype.val hip
    change insert X'.removedLeaf.1 (insert 0 (X'.leafSet p.1.1)) =
      insert 0 (if i.1 = p.1.1 then insert X'.removedLeaf.1 (X'.leafSet i.1) else X'.leafSet i.1)
    rw [ite_eq_left hip1, hip1, Finset.insert_comm]
  refine ⟨hcast, ?_⟩
  classical
  exact eq_cast_of_heq hcast ((heq_of_eq (dite_eq_left hip)).trans (cast_heq _ _))

private lemma insertColorLeaf_inl_coloredTree_other_eq {n : ℕ} (X' : HalfStepColoredState n)
    (p : Σ i : X'.activeColors, (X'.coloredTree i).Edge)
    {i : (X'.insertColorLeaf (.inl p)).activeColors} (hip : i ≠ p.1) :
    ∃ hcast : insert 0 (X'.leafSet i.1) =
        insert 0 ((X'.insertColorLeaf (.inl p)).leafSet i.1),
      (X'.insertColorLeaf (.inl p)).coloredTree i = (X'.coloredTree i).cast hcast := by
  have hcast : insert 0 (X'.leafSet i.1) =
      insert 0 ((X'.insertColorLeaf (.inl p)).leafSet i.1) := by
    have hip1 : i.1 ≠ p.1.1 := fun h ↦ hip (Subtype.ext h)
    change insert 0 (X'.leafSet i.1) =
      insert 0 (if i.1 = p.1.1 then insert X'.removedLeaf.1 (X'.leafSet i.1) else X'.leafSet i.1)
    rw [ite_eq_right hip1]
  refine ⟨hcast, ?_⟩
  classical
  exact eq_cast_of_heq hcast ((heq_of_eq (dite_eq_right hip)).trans (cast_heq _ _))

/-- Reinserting the removed leaf onto matching colored edges under `coupledColorEdgeEquiv`
preserves `SameColoredComponents`. -/
theorem sameColoredComponents_insertColorLeaf_inl {n : ℕ} {X' Y' : HalfStepColoredState n}
    (h : SameColoredComponents X' Y')
    (p : Σ i : X'.activeColors, (X'.coloredTree i).Edge) :
    _root_.Papers.arxiv_2609_16955.SameColoredComponents
      (X'.insertColorLeaf (.inl p))
      (Y'.insertColorLeaf (.inl (coupledColorEdgeEquiv h p))) := by
  let q := coupledColorEdgeEquiv h p
  have hC : (X'.insertColorLeaf (.inl p)).activeColors =
      (Y'.insertColorLeaf (.inl q)).activeColors := h.activeColors_eq
  have hL : (X'.insertColorLeaf (.inl p)).leafSet =
      (Y'.insertColorLeaf (.inl q)).leafSet := by
    funext j
    change (if j = p.1.1 then insert X'.removedLeaf.1 (X'.leafSet j) else X'.leafSet j) =
      if j = q.1.1 then insert Y'.removedLeaf.1 (Y'.leafSet j) else Y'.leafSet j
    have hpq : p.1.1 = q.1.1 := (coupledColorEdgeEquiv_fst h p).symm
    rw [h.removedLeaf_eq, hpq]
    have hLj := congrFun h.leafSet_eq j
    rw [hLj]
  refine ⟨hC, hL, fun i ↦ ?_⟩
  let jY : (Y'.insertColorLeaf (.inl q)).activeColors := ⟨i.1, hC ▸ i.2⟩
  by_cases hip : i = p.1
  · have hjq : jY = q.1 := Subtype.ext (by
      change i.1 = q.1.1
      rw [hip, coupledColorEdgeEquiv_fst h p])
    obtain ⟨hcastX, hX_eq⟩ := insertColorLeaf_inl_coloredTree_self_eq X' p hip
    obtain ⟨hcastY, hY_eq⟩ := insertColorLeaf_inl_coloredTree_self_eq Y' q hjq
    have hL_p : insert 0 (X'.leafSet p.1.1) = insert 0 (Y'.leafSet q.1.1) := by
      have h1 := congrFun h.leafSet_eq p.1.1
      have h2 : q.1.1 = p.1.1 := coupledColorEdgeEquiv_fst h p
      rw [h2, h1]
    have hT_p : HEq (X'.coloredTree p.1) (Y'.coloredTree q.1) := by
      have h1 := h.coloredTree_heq p.1
      have hq1 : (⟨p.1.1, h.activeColors_eq ▸ p.1.2⟩ : Y'.activeColors) = q.1 :=
        Subtype.ext (coupledColorEdgeEquiv_fst h p).symm
      rwa [hq1] at h1
    have hrem : X'.removedLeaf.1 = Y'.removedLeaf.1 := congrArg Subtype.val h.removedLeaf_eq
    have hins : HEq ((X'.coloredTree p.1).insertLeaf (removedLeaf_notMem_insert_leafSet X' p.1) p.2)
        ((Y'.coloredTree q.1).insertLeaf (removedLeaf_notMem_insert_leafSet Y' q.1) q.2) :=
      insertLeaf_heq_of_heq hL_p hT_p hrem (removedLeaf_notMem_insert_leafSet X' p.1)
        (removedLeaf_notMem_insert_leafSet Y' q.1) (coupledColorEdgeEquiv_snd_heq h p)
    rw [hX_eq, hY_eq]
    exact cast_cladogram_heq_of_heq
      (by rw [h.removedLeaf_eq, hL_p]) (congrArg (insert 0) (congrFun hL i.1))
      hcastX hcastY hins
  · have hjq : jY ≠ q.1 := fun heq ↦ hip (Subtype.ext (by
      change jY.1 = p.1.1
      rw [← coupledColorEdgeEquiv_fst h p]
      exact congrArg Subtype.val heq))
    obtain ⟨hcastX, hX_eq⟩ := insertColorLeaf_inl_coloredTree_other_eq X' p hip
    obtain ⟨hcastY, hY_eq⟩ := insertColorLeaf_inl_coloredTree_other_eq Y' q hjq
    rw [hX_eq, hY_eq]
    exact cast_cladogram_heq_of_heq (congrArg (insert 0) (congrFun h.leafSet_eq i.1))
      (congrArg (insert 0) (congrFun hL i.1)) hcastX hcastY (h.coloredTree_heq i)

private lemma insertColorLeaf_inr_coloredTree_other_eq {n : ℕ} (X' : HalfStepColoredState n)
    (e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors)
    {i : (X'.insertColorLeaf (.inr e0)).activeColors} (hic : i.1 ≠ X'.nextUnusedColor.1) :
    ∃ (hiX : i.1 ∈ X'.activeColors)
      (hcast : insert 0 (X'.leafSet i.1) =
        insert 0 ((X'.insertColorLeaf (.inr e0)).leafSet i.1)),
      (X'.insertColorLeaf (.inr e0)).coloredTree i = (X'.coloredTree ⟨i.1, hiX⟩).cast hcast := by
  have hiX : i.1 ∈ X'.activeColors := (Finset.mem_insert.mp i.2).resolve_left hic
  have hcast : insert 0 (X'.leafSet i.1) =
      insert 0 ((X'.insertColorLeaf (.inr e0)).leafSet i.1) := by
    change insert 0 (X'.leafSet i.1) =
      insert 0 (if i.1 = X'.nextUnusedColor.1 then {X'.removedLeaf.1} else X'.leafSet i.1)
    rw [ite_eq_right hic]
  refine ⟨hiX, hcast, ?_⟩
  exact eq_cast_of_heq hcast ((heq_of_eq (dite_eq_right hic)).trans (cast_heq _ _))

/-- Reinserting the removed leaf onto any pair of uncolored skeleton edges preserves
`SameColoredComponents`. -/
theorem sameColoredComponents_insertColorLeaf_inr {n : ℕ} {X' Y' : HalfStepColoredState n}
    (h : SameColoredComponents X' Y')
    (e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors)
    (f0 : InternalSkeletonEdge Y'.skeleton Y'.three_le_card_activeColors) :
    _root_.Papers.arxiv_2609_16955.SameColoredComponents
      (X'.insertColorLeaf (.inr e0))
      (Y'.insertColorLeaf (.inr f0)) := by
  have hc_eq : X'.nextUnusedColor.1 = Y'.nextUnusedColor.1 :=
    nextUnusedColor_val_eq_of_activeColors_eq h.activeColors_eq
  have hC : (X'.insertColorLeaf (.inr e0)).activeColors =
      (Y'.insertColorLeaf (.inr f0)).activeColors := by
    change insert X'.nextUnusedColor.1 X'.activeColors =
      insert Y'.nextUnusedColor.1 Y'.activeColors
    rw [hc_eq, h.activeColors_eq]
  have hL : (X'.insertColorLeaf (.inr e0)).leafSet =
      (Y'.insertColorLeaf (.inr f0)).leafSet := by
    funext j
    change (if j = X'.nextUnusedColor.1 then {X'.removedLeaf.1} else X'.leafSet j) =
      if j = Y'.nextUnusedColor.1 then {Y'.removedLeaf.1} else Y'.leafSet j
    rw [hc_eq, h.removedLeaf_eq]
    have hLj := congrFun h.leafSet_eq j
    rw [hLj]
  refine ⟨hC, hL, fun i ↦ ?_⟩
  let jY : (Y'.insertColorLeaf (.inr f0)).activeColors := ⟨i.1, hC ▸ i.2⟩
  by_cases hic : i.1 = X'.nextUnusedColor.1
  · have hL_eq : insert 0 ((X'.insertColorLeaf (.inr e0)).leafSet i.1) =
        insert 0 ((Y'.insertColorLeaf (.inr f0)).leafSet jY.1) := by
      rw [hL]
    have hcard : #(insert 0 ((X'.insertColorLeaf (.inr e0)).leafSet i.1)) ≤ 3 := by
      have hsub : (X'.insertColorLeaf (.inr e0)).leafSet i.1 = {X'.removedLeaf.1} := by
        change (if i.1 = X'.nextUnusedColor.1 then {X'.removedLeaf.1} else _) = _
        simp [hic]
      rw [hsub]
      exact (Finset.card_insert_le _ _).trans (by simp)
    have hsub : Subsingleton
        (Cladogram (insert 0 ((X'.insertColorLeaf (.inr e0)).leafSet i.1))) :=
      Cladogram.subsingleton_of_card_le_three hcard
    have hsubY : Subsingleton
        (Cladogram (insert 0 ((Y'.insertColorLeaf (.inr f0)).leafSet jY.1))) :=
      hL_eq ▸ hsub
    have h_eq : ((X'.insertColorLeaf (.inr e0)).coloredTree i).cast hL_eq =
        (Y'.insertColorLeaf (.inr f0)).coloredTree jY :=
      @Subsingleton.elim _ hsubY _ _
    exact (cast_heq hL_eq _).symm.trans (heq_of_eq h_eq)
  · have hicY : jY.1 ≠ Y'.nextUnusedColor.1 := fun heq ↦ hic (heq.trans hc_eq.symm)
    obtain ⟨hiAX, hcastX, hX_eq⟩ := insertColorLeaf_inr_coloredTree_other_eq X' e0 hic
    obtain ⟨hiAY, hcastY, hY_eq⟩ := insertColorLeaf_inr_coloredTree_other_eq Y' f0 hicY
    rw [hX_eq, hY_eq]
    exact cast_cladogram_heq_of_heq (congrArg (insert 0) (congrFun h.leafSet_eq i.1))
      (congrArg (insert 0) (congrFun hL i.1)) hcastX hcastY (h.coloredTree_heq ⟨i.1, hiAX⟩)

end HalfStepColoredState

end Papers.arxiv_2609_16955
