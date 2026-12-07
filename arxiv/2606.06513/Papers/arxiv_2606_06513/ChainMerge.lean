module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, "An Alternative Proof of
   Dilworth's Theorem via Local Chain Merges", arXiv:2606.06513 (v3),
   https://arxiv.org/abs/2606.06513v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.UpperLower.Dilworth
public import Mathlib.Logic.Relation
public import TauCeti.Order.Chain

/-!
# Chain Coloring Schemes, Monochromatic Bottom Segments, and Legal Merges

Formalization of the coloring scheme, monochromatic bottom segments, segment potential $\Phi$,
local legal merge operation, and finite termination lemma for chain partitions on finite subsets
of a partial order, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_06513.IsChainPartitionOn`, `isChainPartitionOn_univ_iff`: chain partitions
  of finite subsets `s : Finset P` and equivalence with `Order.IsChainPartition` on `Finset.univ`.
- `Papers.arxiv_2606_06513.IsChainColoring`, `Papers.arxiv_2606_06513.partitionColor`:
  coloring schemes induced by a chain partition, where elements share a color if and only if they
  belong to the same chain.
- `Papers.arxiv_2606_06513.chainMin`, `Papers.arxiv_2606_06513.chainMax`,
  `Papers.arxiv_2606_06513.bottomSegment`: chain extrema and monochromatic bottom segments of
  chains in a partial order.
- `Papers.arxiv_2606_06513.segCount`, `Papers.arxiv_2606_06513.totalSegments`,
  `Papers.arxiv_2606_06513.IsMonochromaticSegment`, `segCount_eq_card_monochromaticSegments`,
  `card_le_totalSegments_partitionColor`: monochromatic segment count $\Phi$, equivalence with
  maximal monochromatic order-convex subchains, and the lower bound $\Phi \ge |\mathcal{C}|$.
- `Papers.arxiv_2606_06513.IsLegalMerge`, `Papers.arxiv_2606_06513.CanReachByLegalMerges`,
  `Papers.arxiv_2606_06513.HasDistinctMinimalColors`,
  `exists_canReachByLegalMerges_distinctMinimalColors`,
  `exists_legalMerge_sequence_of_chainPartition`: legal merges, strict decrement
  $\Phi(\mathcal{C}_2) + 1 = \Phi(\mathcal{C}_1)$, and termination at a chain partition whose
  minimal elements have pairwise distinct colors.

## Source correspondence

- `main.tex` (Section "Coloring and Legal Merges", lines 27–38,
  and Figure 1):
  - Coloring scheme: `IsChainColoring`, `partitionColor`, `partitionColor_eq_iff`,
    `isChainColoring_partitionColor`.
  - Legal merge operation: `bottomSegment`, `IsLegalMerge`, `isChain_union_bottomSegment`,
    `bottomSegment_union_eq`, `segCount_union_bottomSegment`, `IsLegalMerge.isChainPartitionOn`,
    `IsLegalMerge.card_le`, `IsLegalMerge.totalSegments_add_one`.
  - Termination lemma: `segCount`, `totalSegments`, `card_le_totalSegments_partitionColor`,
    `HasDistinctMinimalColors`, `exists_legalMerge_of_not_hasDistinctMinimalColors`,
    `CanReachByLegalMerges`, `canReachByLegalMerges_iff_exists_seq`,
    `exists_canReachByLegalMerges_distinctMinimalColors`,
    `exists_legalMerge_sequence_of_chainPartition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_06513

/-! ### Chain partitions on finite subsets -/

section ChainPartitionOn

variable (P : Type*) [LE P]

/-- A finite family `𝒞` of finite subsets of `P` is a *chain partition on `s`* if every member of
`𝒞` is a nonempty chain contained in `s`, distinct members of `𝒞` are disjoint, and the union of
`𝒞` equals `s`. -/
def IsChainPartitionOn (s : Finset P) (𝒞 : Finset (Finset P)) : Prop :=
  (∀ C ∈ 𝒞, C.Nonempty ∧ C ⊆ s ∧ IsChain (· ≤ ·) (C : Set P)) ∧
    (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧ (by classical exact 𝒞.biUnion id = s)

/-- Definitional characterization of `IsChainPartitionOn`. -/
theorem isChainPartitionOn_def (s : Finset P) (𝒞 : Finset (Finset P)) :
    IsChainPartitionOn P s 𝒞 ↔
      (∀ C ∈ 𝒞, C.Nonempty ∧ C ⊆ s ∧ IsChain (· ≤ ·) (C : Set P)) ∧
        (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧ (by classical exact 𝒞.biUnion id = s) :=
  Iff.rfl

@[simp, grind =] lemma isChainPartitionOn_iff (s : Finset P) (𝒞 : Finset (Finset P)) :
    IsChainPartitionOn P s 𝒞 ↔
      (∀ C ∈ 𝒞, C.Nonempty ∧ C ⊆ s ∧ IsChain (· ≤ ·) (C : Set P)) ∧
        (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧ (by classical exact 𝒞.biUnion id = s) :=
  Iff.rfl

end ChainPartitionOn

section ChainPartitionOnAPI

variable {P : Type*} [LE P]

/-- Characterization of `IsChainPartitionOn` using an ambient `[DecidableEq P]` instance for
`Finset.biUnion`. -/
theorem isChainPartitionOn_iff_biUnion [DecidableEq P] (s : Finset P)
    (𝒞 : Finset (Finset P)) :
    IsChainPartitionOn P s 𝒞 ↔
      (∀ C ∈ 𝒞, C.Nonempty ∧ C ⊆ s ∧ IsChain (· ≤ ·) (C : Set P)) ∧
        (𝒞 : Set (Finset P)).PairwiseDisjoint id ∧ 𝒞.biUnion id = s := by
  rw [isChainPartitionOn_iff]
  have hbi : @Finset.biUnion (Finset P) P (Classical.decEq P) 𝒞 id = 𝒞.biUnion id := by
    ext x
    simp only [Finset.mem_biUnion, id_eq]
  rw [hbi]

/-- The union of all chains in a chain partition on `s` equals `s`. -/
theorem IsChainPartitionOn.biUnion_eq [DecidableEq P] {s : Finset P} {𝒞 : Finset (Finset P)}
    (h : IsChainPartitionOn P s 𝒞) : 𝒞.biUnion id = s :=
  ((isChainPartitionOn_iff_biUnion s 𝒞).mp h).2.2

/-- Membership in `s` expressed via a chain partition on `s`. -/
theorem IsChainPartitionOn.mem_iff {s : Finset P} {𝒞 : Finset (Finset P)}
    (h : IsChainPartitionOn P s 𝒞) {x : P} : x ∈ s ↔ ∃ C ∈ 𝒞, x ∈ C := by
  classical
  rw [← h.biUnion_eq, Finset.mem_biUnion]
  simp only [id_eq]

/-- In a chain partition on `s`, every element `x ∈ s` belongs to a unique chain in `𝒞`. -/
theorem IsChainPartitionOn.exists_unique_mem {s : Finset P} {𝒞 : Finset (Finset P)}
    (h : IsChainPartitionOn P s 𝒞) (x : P) (hx : x ∈ s) :
    ∃! C : Finset P, C ∈ 𝒞 ∧ x ∈ C := by
  obtain ⟨C, hC, hxC⟩ := h.mem_iff.mp hx
  refine ⟨C, ⟨hC, hxC⟩, fun D ⟨hD, hxD⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (h.2.1 hD hC hne) hxD hxC

/-- On a finite carrier `P`, a chain partition on `Finset.univ` is equivalent to
`Order.IsChainPartition P 𝒞`. -/
theorem isChainPartitionOn_univ_iff (P : Type*) [LE P] [Fintype P]
    (𝒞 : Finset (Finset P)) :
    IsChainPartitionOn P Finset.univ 𝒞 ↔ Order.IsChainPartition P 𝒞 := by
  classical
  rw [isChainPartitionOn_iff_biUnion, Order.isChainPartition_iff]
  refine ⟨fun ⟨hmem, hdisj, hunion⟩ ↦
    ⟨fun C hC ↦ ⟨(hmem C hC).1, (hmem C hC).2.2⟩, hdisj, fun x ↦ ?_⟩,
    fun ⟨hmem, hdisj, hcov⟩ ↦
    ⟨fun C hC ↦ ⟨(hmem C hC).1, Finset.subset_univ C, (hmem C hC).2⟩, hdisj, ?_⟩⟩
  · have hx : x ∈ 𝒞.biUnion id := hunion.symm ▸ Finset.mem_univ x
    simpa only [Finset.mem_biUnion, id_eq] using hx
  · ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact hcov x

/-- Convert a chain partition on `Finset.univ` to `Order.IsChainPartition`. -/
theorem IsChainPartitionOn.toOrderIsChainPartition [Fintype P] {𝒞 : Finset (Finset P)}
    (h : IsChainPartitionOn P Finset.univ 𝒞) : Order.IsChainPartition P 𝒞 :=
  (isChainPartitionOn_univ_iff P 𝒞).mp h

/-- Convert an `Order.IsChainPartition` to a chain partition on `Finset.univ`. -/
theorem Order.IsChainPartition.toIsChainPartitionOn [Fintype P] {𝒞 : Finset (Finset P)}
    (h : Order.IsChainPartition P 𝒞) : IsChainPartitionOn P Finset.univ 𝒞 :=
  (isChainPartitionOn_univ_iff P 𝒞).mpr h

end ChainPartitionOnAPI

/-! ### Coloring schemes induced by chain partitions -/

section ColoringScheme

/-- A function `color : P → α` is a *chain coloring* on `s` if any two elements of `s` with the
same color are comparable. -/
def IsChainColoring (P : Type*) [LE P] {α : Type*} (s : Finset P) (color : P → α) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → color x = color y → x ≤ y ∨ y ≤ x

/-- Definitional characterization of `IsChainColoring`. -/
theorem isChainColoring_def (P : Type*) [LE P] {α : Type*} (s : Finset P) (color : P → α) :
    IsChainColoring P s color ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → color x = color y → x ≤ y ∨ y ≤ x :=
  Iff.rfl

@[simp, grind =] lemma isChainColoring_iff (P : Type*) [LE P] {α : Type*} (s : Finset P)
    (color : P → α) :
    IsChainColoring P s color ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → color x = color y → x ≤ y ∨ y ≤ x :=
  Iff.rfl

/-- Restricting a chain coloring to a subset preserves the chain-coloring property. -/
theorem IsChainColoring.mono {P : Type*} [LE P] {α : Type*} {s t : Finset P} {color : P → α}
    (hc : IsChainColoring P s color) (hts : t ⊆ s) : IsChainColoring P t color :=
  fun _ hx _ hy hcol ↦ hc (hts hx) (hts hy) hcol

/-- The canonical coloring scheme induced by a chain partition `𝒞` on `s`, mapping each `x ∈ s`
to the unique chain in `𝒞` containing `x` (and `∅` outside `s`). -/
noncomputable def partitionColor {P : Type*} [LE P] {s : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s 𝒞) (x : P) : Finset P := by
  classical
  exact if hx : x ∈ s then (h𝒞.exists_unique_mem x hx).choose else ∅

/-- Definitional characterization of `partitionColor`. -/
theorem partitionColor_def {P : Type*} [LE P] {s : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s 𝒞) (x : P) :
    partitionColor h𝒞 x =
      (by classical exact if hx : x ∈ s then (h𝒞.exists_unique_mem x hx).choose else ∅) :=
  rfl

/-- For every `x ∈ s`, `partitionColor h𝒞 x` is a member of `𝒞`. -/
theorem partitionColor_mem {P : Type*} [LE P] {s : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s 𝒞) {x : P} (hx : x ∈ s) :
    partitionColor h𝒞 x ∈ 𝒞 := by
  rw [partitionColor_def]
  split_ifs
  exact (h𝒞.exists_unique_mem x hx).choose_spec.1.1

/-- Every `x ∈ s` belongs to its own color class `partitionColor h𝒞 x`. -/
theorem mem_partitionColor_self {P : Type*} [LE P] {s : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s 𝒞) {x : P} (hx : x ∈ s) :
    x ∈ partitionColor h𝒞 x := by
  rw [partitionColor_def]
  split_ifs
  exact (h𝒞.exists_unique_mem x hx).choose_spec.1.2

/-- If `C ∈ 𝒞` and `x ∈ C`, then `C = partitionColor h𝒞 x`. -/
theorem eq_partitionColor_of_mem {P : Type*} [LE P] {s : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s 𝒞) {C : Finset P} (hC : C ∈ 𝒞) {x : P} (hx : x ∈ C) :
    C = partitionColor h𝒞 x := by
  have hxs : x ∈ s := (h𝒞.1 C hC).2.1 hx
  rw [partitionColor_def]
  split_ifs
  exact (h𝒞.exists_unique_mem x hxs).choose_spec.2 C ⟨hC, hx⟩

/-- Two elements of `s` share the same `partitionColor` if and only if they belong to a common
chain in `𝒞`. -/
theorem partitionColor_eq_iff {P : Type*} [LE P] {s : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s 𝒞) {x y : P} (hx : x ∈ s) (hy : y ∈ s) :
    partitionColor h𝒞 x = partitionColor h𝒞 y ↔ ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C := by
  refine ⟨fun heq ↦ ⟨partitionColor h𝒞 x, partitionColor_mem h𝒞 hx,
    mem_partitionColor_self h𝒞 hx, heq ▸ mem_partitionColor_self h𝒞 hy⟩, ?_⟩
  rintro ⟨C, hC, hxC, hyC⟩
  rw [← eq_partitionColor_of_mem h𝒞 hC hxC, ← eq_partitionColor_of_mem h𝒞 hC hyC]

/-- The partition coloring `partitionColor h𝒞` is a valid chain coloring on `s`. -/
theorem isChainColoring_partitionColor {P : Type*} [Preorder P] {s : Finset P}
    {𝒞 : Finset (Finset P)} (h𝒞 : IsChainPartitionOn P s 𝒞) :
    IsChainColoring P s (partitionColor h𝒞) := by
  intro x hx y hy hcol
  obtain ⟨C, hC, hxC, hyC⟩ := (partitionColor_eq_iff h𝒞 hx hy).mp hcol
  by_cases hxy : x = y
  · exact Or.inl (hxy ▸ le_rfl)
  · exact (h𝒞.1 C hC).2.2 hxC hyC hxy

/-- The image of `s` under `partitionColor h𝒞` is equal to `𝒞`. -/
theorem image_partitionColor_eq {P : Type*} [LE P] [DecidableEq P] {s : Finset P}
    {𝒞 : Finset (Finset P)} (h𝒞 : IsChainPartitionOn P s 𝒞) :
    s.image (partitionColor h𝒞) = 𝒞 := by
  ext C
  simp only [Finset.mem_image]
  refine ⟨?_, fun hC ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact partitionColor_mem h𝒞 hx
  · obtain ⟨x, hxC⟩ := (h𝒞.1 C hC).1
    exact ⟨x, (h𝒞.1 C hC).2.1 hxC, (eq_partitionColor_of_mem h𝒞 hC hxC).symm⟩

end ColoringScheme

/-! ### Chain extrema and monochromatic bottom segments -/

section ChainExtremaAndBottomSegment

variable {P α : Type*} [PartialOrder P]

/-- The minimum element of a nonempty finite chain `C` in a partial order. -/
noncomputable def chainMin (C : Finset P) (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) : P :=
  (hC_ch.exists_isLeast C.finite_toSet hC_ne).choose

/-- Definitional characterization of `chainMin`. -/
theorem chainMin_def (C : Finset P) (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    chainMin C hC_ne hC_ch = (hC_ch.exists_isLeast C.finite_toSet hC_ne).choose :=
  rfl

/-- `chainMin C hC_ne hC_ch` is the least element of `C`. -/
theorem isLeast_chainMin (C : Finset P) (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    IsLeast (C : Set P) (chainMin C hC_ne hC_ch) :=
  (hC_ch.exists_isLeast C.finite_toSet hC_ne).choose_spec

/-- `chainMin C hC_ne hC_ch` belongs to `C`. -/
theorem chainMin_mem (C : Finset P) (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    chainMin C hC_ne hC_ch ∈ C :=
  (isLeast_chainMin C hC_ne hC_ch).1

/-- `chainMin C hC_ne hC_ch` is at most every element of `C`. -/
theorem chainMin_le {C : Finset P} (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) {x : P} (hx : x ∈ C) :
    chainMin C hC_ne hC_ch ≤ x :=
  (isLeast_chainMin C hC_ne hC_ch).2 hx

/-- Any least element of `C` equals `chainMin C hC_ne hC_ch`. -/
theorem eq_chainMin_of_isLeast {C : Finset P} (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) {m : P} (hm : IsLeast (C : Set P) m) :
    m = chainMin C hC_ne hC_ch :=
  hm.unique (isLeast_chainMin C hC_ne hC_ch)

/-- The maximum element of a nonempty finite chain `C` in a partial order. -/
noncomputable def chainMax (C : Finset P) (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) : P :=
  (hC_ch.exists_isGreatest C.finite_toSet hC_ne).choose

/-- Definitional characterization of `chainMax`. -/
theorem chainMax_def (C : Finset P) (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    chainMax C hC_ne hC_ch = (hC_ch.exists_isGreatest C.finite_toSet hC_ne).choose :=
  rfl

/-- `chainMax C hC_ne hC_ch` is the greatest element of `C`. -/
theorem isGreatest_chainMax (C : Finset P) (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    IsGreatest (C : Set P) (chainMax C hC_ne hC_ch) :=
  (hC_ch.exists_isGreatest C.finite_toSet hC_ne).choose_spec

/-- `chainMax C hC_ne hC_ch` belongs to `C`. -/
theorem chainMax_mem (C : Finset P) (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    chainMax C hC_ne hC_ch ∈ C :=
  (isGreatest_chainMax C hC_ne hC_ch).1

/-- Every element of `C` is at most `chainMax C hC_ne hC_ch`. -/
theorem le_chainMax {C : Finset P} (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) {x : P} (hx : x ∈ C) :
    x ≤ chainMax C hC_ne hC_ch :=
  (isGreatest_chainMax C hC_ne hC_ch).2 hx

/-- Any greatest element of `C` equals `chainMax C hC_ne hC_ch`. -/
theorem eq_chainMax_of_isGreatest {C : Finset P} (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) {m : P} (hm : IsGreatest (C : Set P) m) :
    m = chainMax C hC_ne hC_ch :=
  hm.unique (isGreatest_chainMax C hC_ne hC_ch)

/-- The monochromatic bottom segment of `C` with respect to `color`: all `x ∈ C` such that every
`y ∈ C` with `y ≤ x` shares the color of any minimum element of `C`. -/
noncomputable def bottomSegment (color : P → α) (C : Finset P) : Finset P := by
  classical
  exact C.filter fun x ↦ ∀ y ∈ C, y ≤ x → ∀ m ∈ C, (∀ w ∈ C, m ≤ w) → color y = color m

/-- Definitional characterization of `bottomSegment`. -/
theorem bottomSegment_def (color : P → α) (C : Finset P) :
    bottomSegment color C =
      (by
        classical
        exact C.filter fun x ↦ ∀ y ∈ C, y ≤ x → ∀ m ∈ C, (∀ w ∈ C, m ≤ w) → color y = color m) :=
  rfl

/-- `bottomSegment color C` is a subset of `C`. -/
theorem bottomSegment_subset (color : P → α) (C : Finset P) :
    bottomSegment color C ⊆ C := by
  classical
  rw [bottomSegment_def]
  exact Finset.filter_subset _ C

/-- The monochromatic bottom segment of the empty set is empty. -/
@[simp] lemma bottomSegment_empty (color : P → α) :
    bottomSegment color (∅ : Finset P) = ∅ := by
  classical
  rw [bottomSegment_def, Finset.filter_empty]

/-- For any nonempty finite subset `C` of a partial order, `bottomSegment color C` is nonempty. -/
theorem bottomSegment_nonempty (color : P → α) {C : Finset P} (hC : C.Nonempty) :
    (bottomSegment color C).Nonempty := by
  classical
  rw [bottomSegment_def]
  by_cases hm : ∃ m ∈ C, ∀ w ∈ C, m ≤ w
  · obtain ⟨m, hmC, hm_least⟩ := hm
    refine ⟨m, Finset.mem_filter.mpr ⟨hmC, fun y hyC hym m' hm'C hm'_least ↦ ?_⟩⟩
    have hym_eq : y = m := le_antisymm hym (hm_least y hyC)
    have hmm'_eq : m = m' := le_antisymm (hm_least m' hm'C) (hm'_least m hmC)
    rw [hym_eq, hmm'_eq]
  · obtain ⟨x, hxC⟩ := hC
    refine ⟨x, Finset.mem_filter.mpr ⟨hxC, fun _ _ _ m hmC hm_least ↦ ?_⟩⟩
    exact absurd ⟨m, hmC, hm_least⟩ hm

/-- Membership characterization of `bottomSegment color C` when `C` is a nonempty chain. -/
theorem mem_bottomSegment_iff (color : P → α) {C : Finset P} (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) {x : P} :
    x ∈ bottomSegment color C ↔
      x ∈ C ∧ ∀ y ∈ C, y ≤ x → color y = color (chainMin C hC_ne hC_ch) := by
  classical
  rw [bottomSegment_def, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun h y hy hyx ↦
    h y hy hyx (chainMin C hC_ne hC_ch) (chainMin_mem C hC_ne hC_ch)
      (fun w hw ↦ chainMin_le hC_ne hC_ch hw),
    fun h y hy hyx m hm hm_least ↦ ?_⟩
  have hmeq : m = chainMin C hC_ne hC_ch := eq_chainMin_of_isLeast hC_ne hC_ch ⟨hm, hm_least⟩
  rw [hmeq]
  exact h y hy hyx

/-- The minimum element of a nonempty chain belongs to its monochromatic bottom segment. -/
theorem chainMin_mem_bottomSegment (color : P → α) {C : Finset P} (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    chainMin C hC_ne hC_ch ∈ bottomSegment color C := by
  rw [mem_bottomSegment_iff color hC_ne hC_ch]
  refine ⟨chainMin_mem C hC_ne hC_ch, fun y hy hymin ↦ ?_⟩
  rw [le_antisymm hymin (chainMin_le hC_ne hC_ch hy)]

/-- The monochromatic bottom segment of a chain is a chain. -/
theorem isChain_bottomSegment (color : P → α) {C : Finset P}
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    IsChain (· ≤ ·) ((bottomSegment color C : Finset P) : Set P) :=
  hC_ch.mono (Finset.coe_subset.mpr (bottomSegment_subset color C))

/-- The minimum element of `bottomSegment color C` equals `chainMin C hC_ne hC_ch`. -/
theorem chainMin_bottomSegment_eq (color : P → α) {C : Finset P} (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    chainMin (bottomSegment color C) (bottomSegment_nonempty color hC_ne)
      (isChain_bottomSegment color hC_ch) = chainMin C hC_ne hC_ch := by
  symm
  refine eq_chainMin_of_isLeast (bottomSegment_nonempty color hC_ne)
    (isChain_bottomSegment color hC_ch) ⟨chainMin_mem_bottomSegment color hC_ne hC_ch, ?_⟩
  intro w hw
  exact chainMin_le hC_ne hC_ch (bottomSegment_subset color C hw)

/-- Every element in `bottomSegment color C` has the same color as `chainMin C hC_ne hC_ch`. -/
theorem color_eq_of_mem_bottomSegment (color : P → α) {C : Finset P} (hC_ne : C.Nonempty)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) {x : P} (hx : x ∈ bottomSegment color C) :
    color x = color (chainMin C hC_ne hC_ch) := by
  rw [mem_bottomSegment_iff color hC_ne hC_ch] at hx
  exact hx.2 x hx.1 le_rfl

/-- `bottomSegment color C` is downward closed inside `C`. -/
theorem mem_bottomSegment_of_le (color : P → α) {C : Finset P} {x y : P}
    (hy : y ∈ bottomSegment color C) (hx : x ∈ C) (hxy : x ≤ y) :
    x ∈ bottomSegment color C := by
  classical
  rw [bottomSegment_def, Finset.mem_filter] at hy ⊢
  exact ⟨hx, fun z hz hzx m hm hm_least ↦ hy.2 z hz (hzx.trans hxy) m hm hm_least⟩

/-- Every element of `bottomSegment color C` is strictly less than every element of
`C \ bottomSegment color C` when `C` is a chain. -/
theorem lt_of_mem_bottomSegment_of_mem_sdiff [DecidableEq P] (color : P → α) {C : Finset P}
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) {b u : P} (hb : b ∈ bottomSegment color C)
    (hu : u ∈ C \ bottomSegment color C) : b < u := by
  obtain ⟨huC, hu_not⟩ := Finset.mem_sdiff.mp hu
  have hbC : b ∈ C := bottomSegment_subset color C hb
  have hne : b ≠ u := fun heq ↦ hu_not (heq ▸ hb)
  rcases hC_ch hbC huC hne with hbu | hub
  · exact lt_of_le_of_ne hbu hne
  · exact absurd (mem_bottomSegment_of_le color hb huC hub) hu_not

/-- If `C \ bottomSegment color C` is nonempty, its minimum element has a color different from
that of `chainMin C hC_ne hC_ch`. -/
theorem color_chainMin_sdiff_bottomSegment_ne [DecidableEq P] (color : P → α) {C : Finset P}
    (hC_ne : C.Nonempty) (hC_ch : IsChain (· ≤ ·) (C : Set P))
    (hsdiff_ne : (C \ bottomSegment color C).Nonempty) :
    color (chainMin (C \ bottomSegment color C) hsdiff_ne
      (hC_ch.mono (Finset.coe_subset.mpr Finset.sdiff_subset))) ≠
      color (chainMin C hC_ne hC_ch) := by
  set C' := C \ bottomSegment color C
  have hC'_ch : IsChain (· ≤ ·) (C' : Set P) :=
    hC_ch.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  set u := chainMin C' hsdiff_ne hC'_ch
  intro hcol
  have hu_mem : u ∈ C' := chainMin_mem C' hsdiff_ne hC'_ch
  obtain ⟨huC, hu_not⟩ := Finset.mem_sdiff.mp hu_mem
  have hu_bot : u ∈ bottomSegment color C := by
    rw [mem_bottomSegment_iff color hC_ne hC_ch]
    refine ⟨huC, fun y hyC hyu ↦ ?_⟩
    by_cases hy_bot : y ∈ bottomSegment color C
    · exact color_eq_of_mem_bottomSegment color hC_ne hC_ch hy_bot
    · have hyC' : y ∈ C' := Finset.mem_sdiff.mpr ⟨hyC, hy_bot⟩
      have huy : u ≤ y := chainMin_le hsdiff_ne hC'_ch hyC'
      rw [le_antisymm hyu huy, hcol]
  exact hu_not hu_bot

end ChainExtremaAndBottomSegment

/-! ### Monochromatic segment count and maximal order-convex segments -/

section SegmentCount

variable {P α : Type*} [PartialOrder P]

/-- The number of monochromatic segments in a finite chain `C`, defined recursively by peeling off
`bottomSegment color C`. -/
noncomputable def segCount (color : P → α) (C : Finset P) : ℕ := by
  classical
  exact if h : C.Nonempty then 1 + segCount color (C \ bottomSegment color C) else 0
termination_by C.card
decreasing_by
  classical
  exact Finset.card_lt_card
    (Finset.sdiff_ssubset (bottomSegment_subset color C) (bottomSegment_nonempty color h))

/-- The empty chain has `0` monochromatic segments. -/
@[simp] lemma segCount_empty (color : P → α) : segCount color (∅ : Finset P) = 0 := by
  rw [segCount]
  split_ifs with h
  · exact absurd h Finset.not_nonempty_empty
  · rfl

/-- Unfolding `segCount` on a nonempty finite set `C`. -/
theorem segCount_nonempty [DecidableEq P] (color : P → α) {C : Finset P} (hC : C.Nonempty) :
    segCount color C = 1 + segCount color (C \ bottomSegment color C) := by
  rw [segCount]
  split_ifs
  congr 2
  ext x
  simp only [Finset.mem_sdiff]

/-- Every nonempty finite set has strictly positive `segCount`. -/
theorem segCount_pos_of_nonempty (color : P → α) {C : Finset P} (hC : C.Nonempty) :
    0 < segCount color C := by
  classical
  rw [segCount_nonempty color hC]
  omega

/-- The total number of monochromatic segments across a finite family `𝒞` of chains (potential
function $\Phi$). -/
noncomputable def totalSegments (color : P → α) (𝒞 : Finset (Finset P)) : ℕ :=
  ∑ C ∈ 𝒞, segCount color C

/-- Definitional characterization of `totalSegments`. -/
theorem totalSegments_def (color : P → α) (𝒞 : Finset (Finset P)) :
    totalSegments color 𝒞 = ∑ C ∈ 𝒞, segCount color C :=
  rfl

/-- The empty family has `0` total monochromatic segments. -/
@[simp] lemma totalSegments_empty (color : P → α) :
    totalSegments color (∅ : Finset (Finset P)) = 0 :=
  Finset.sum_empty

/-- The number of distinct colors appearing in a chain `C` is at most `segCount color C`. -/
theorem card_image_color_le_segCount [DecidableEq α] (color : P → α) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) :
    (C.image color).card ≤ segCount color C := by
  classical
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    rcases C.eq_empty_or_nonempty with rfl | hC_ne
    · simp
    · set B := bottomSegment color C
      have hB_ne : B.Nonempty := bottomSegment_nonempty color hC_ne
      have hB_sub : B ⊆ C := bottomSegment_subset color C
      have hsdiff_lt : (C \ B).card < n :=
        hn ▸ Finset.card_lt_card (Finset.sdiff_ssubset hB_sub hB_ne)
      have hsdiff_ch : IsChain (· ≤ ·) ((C \ B : Finset P) : Set P) :=
        hC.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
      have ih_step := ih (C \ B).card hsdiff_lt hsdiff_ch rfl
      have hB_img : B.image color = {color (chainMin C hC_ne hC)} := by
        ext a
        simp only [Finset.mem_image, Finset.mem_singleton]
        refine ⟨?_, fun ha ↦ ⟨chainMin C hC_ne hC,
          chainMin_mem_bottomSegment color hC_ne hC, ha.symm⟩⟩
        rintro ⟨x, hx, rfl⟩
        exact color_eq_of_mem_bottomSegment color hC_ne hC hx
      have hC_eq : C = (C \ B) ∪ B := (Finset.sdiff_union_of_subset hB_sub).symm
      rw [segCount_nonempty color hC_ne]
      calc (C.image color).card
          = (((C \ B) ∪ B).image color).card := by rw [← hC_eq]
        _ = ((C \ B).image color ∪ B.image color).card := by rw [Finset.image_union]
        _ ≤ ((C \ B).image color).card + (B.image color).card := Finset.card_union_le _ _
        _ = ((C \ B).image color).card + 1 := by rw [hB_img, Finset.card_singleton]
        _ ≤ segCount color (C \ B) + 1 := Nat.add_le_add_right ih_step 1
        _ = 1 + segCount color (C \ B) := Nat.add_comm _ _

private lemma sum_nat_le_sum_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- For any two chain partitions `𝒞` and `𝒞'` of the same finite set `s`, the potential
`totalSegments (partitionColor h𝒞) 𝒞'` is at least `𝒞.card`. -/
theorem card_le_totalSegments_partitionColor {s : Finset P} {𝒞 𝒞' : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s 𝒞) (h𝒞' : IsChainPartitionOn P s 𝒞') :
    𝒞.card ≤ totalSegments (partitionColor h𝒞) 𝒞' := by
  classical
  let color := partitionColor h𝒞
  have himg_eq : s.image color = 𝒞 := image_partitionColor_eq h𝒞
  have hbiUnion : s.image color = 𝒞'.biUnion (fun C ↦ C.image color) := by
    rw [← h𝒞'.biUnion_eq, Finset.biUnion_image]
    rfl
  calc 𝒞.card
      = (s.image color).card := by rw [himg_eq]
    _ = (𝒞'.biUnion (fun C ↦ C.image color)).card := by rw [hbiUnion]
    _ ≤ ∑ C ∈ 𝒞', (C.image color).card := Finset.card_biUnion_le
    _ ≤ ∑ C ∈ 𝒞', segCount color C :=
        sum_nat_le_sum_nat 𝒞' _ _ fun C hC ↦ card_image_color_le_segCount color (h𝒞'.1 C hC).2.2
    _ = totalSegments color 𝒞' := rfl

/-- `S` is a *monochromatic segment* of `C` if `S` is a nonempty order-convex monochromatic subset
of `C` that is maximal among all nonempty order-convex monochromatic subsets of `C`. -/
def IsMonochromaticSegment (color : P → α) (C S : Finset P) : Prop :=
  S.Nonempty ∧ S ⊆ C ∧
    (∀ ⦃x y z : P⦄, x ∈ S → y ∈ C → z ∈ S → x ≤ y → y ≤ z → y ∈ S) ∧
    (∀ ⦃x y : P⦄, x ∈ S → y ∈ S → color x = color y) ∧
    ∀ ⦃T : Finset P⦄, T.Nonempty → T ⊆ C →
      (∀ ⦃x y z : P⦄, x ∈ T → y ∈ C → z ∈ T → x ≤ y → y ≤ z → y ∈ T) →
      (∀ ⦃x y : P⦄, x ∈ T → y ∈ T → color x = color y) → S ⊆ T → T = S

/-- Definitional characterization of `IsMonochromaticSegment`. -/
theorem isMonochromaticSegment_def (color : P → α) (C S : Finset P) :
    IsMonochromaticSegment color C S ↔
      S.Nonempty ∧ S ⊆ C ∧
        (∀ ⦃x y z : P⦄, x ∈ S → y ∈ C → z ∈ S → x ≤ y → y ≤ z → y ∈ S) ∧
        (∀ ⦃x y : P⦄, x ∈ S → y ∈ S → color x = color y) ∧
        ∀ ⦃T : Finset P⦄, T.Nonempty → T ⊆ C →
          (∀ ⦃x y z : P⦄, x ∈ T → y ∈ C → z ∈ T → x ≤ y → y ≤ z → y ∈ T) →
          (∀ ⦃x y : P⦄, x ∈ T → y ∈ T → color x = color y) → S ⊆ T → T = S :=
  Iff.rfl

@[simp, grind =] lemma isMonochromaticSegment_iff (color : P → α) (C S : Finset P) :
    IsMonochromaticSegment color C S ↔
      S.Nonempty ∧ S ⊆ C ∧
        (∀ ⦃x y z : P⦄, x ∈ S → y ∈ C → z ∈ S → x ≤ y → y ≤ z → y ∈ S) ∧
        (∀ ⦃x y : P⦄, x ∈ S → y ∈ S → color x = color y) ∧
        ∀ ⦃T : Finset P⦄, T.Nonempty → T ⊆ C →
          (∀ ⦃x y z : P⦄, x ∈ T → y ∈ C → z ∈ T → x ≤ y → y ≤ z → y ∈ T) →
          (∀ ⦃x y : P⦄, x ∈ T → y ∈ T → color x = color y) → S ⊆ T → T = S :=
  Iff.rfl

private lemma bottomSegment_isMonochromaticSegment (color : P → α) {C : Finset P}
    (hC_ne : C.Nonempty) (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    IsMonochromaticSegment color C (bottomSegment color C) := by
  refine ⟨bottomSegment_nonempty color hC_ne, bottomSegment_subset color C,
    fun x y z _ hyC hz _ hyz ↦ mem_bottomSegment_of_le color hz hyC hyz,
    fun x y hx hy ↦ ?_, fun T _ hTC hTconv hTmono hBT ↦ ?_⟩
  · rw [color_eq_of_mem_bottomSegment color hC_ne hC_ch hx,
      color_eq_of_mem_bottomSegment color hC_ne hC_ch hy]
  · refine Finset.Subset.antisymm ?_ hBT
    intro t htT
    rw [mem_bottomSegment_iff color hC_ne hC_ch]
    refine ⟨hTC htT, fun y hyC hyt ↦ ?_⟩
    set m := chainMin C hC_ne hC_ch
    have hmT : m ∈ T := hBT (chainMin_mem_bottomSegment color hC_ne hC_ch)
    have hmy : m ≤ y := chainMin_le hC_ne hC_ch hyC
    exact hTmono (hTconv hmT hyC htT hmy hyt) hmT

private lemma disjoint_bottomSegment_of_isMonochromaticSegment (color : P → α)
    {C S : Finset P} (hC_ne : C.Nonempty) (hC_ch : IsChain (· ≤ ·) (C : Set P))
    (hSC : S ⊆ C)
    (hSconv : ∀ ⦃x y z : P⦄, x ∈ S → y ∈ C → z ∈ S → x ≤ y → y ≤ z → y ∈ S)
    (hSmono : ∀ ⦃x y : P⦄, x ∈ S → y ∈ S → color x = color y)
    (hnot_sub : ¬ S ⊆ bottomSegment color C) :
    Disjoint S (bottomSegment color C) := by
  classical
  rw [Finset.disjoint_left]
  intro b hbS hbB
  obtain ⟨u, huS, huB⟩ := Finset.not_subset.mp hnot_sub
  have hsdiff_ne : (C \ bottomSegment color C).Nonempty := ⟨u, Finset.mem_sdiff.mpr ⟨hSC huS, huB⟩⟩
  set C' := C \ bottomSegment color C
  have hC'_ch : IsChain (· ≤ ·) (C' : Set P) :=
    hC_ch.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  set v := chainMin C' hsdiff_ne hC'_ch
  have hv_mem : v ∈ C' := chainMin_mem C' hsdiff_ne hC'_ch
  have hbv : b ≤ v := (lt_of_mem_bottomSegment_of_mem_sdiff color hC_ch hbB hv_mem).le
  have hvu : v ≤ u := chainMin_le hsdiff_ne hC'_ch (Finset.mem_sdiff.mpr ⟨hSC huS, huB⟩)
  have hvS : v ∈ S := hSconv hbS (Finset.sdiff_subset hv_mem) huS hbv hvu
  have hcol_bv : color b = color v := hSmono hbS hvS
  rw [color_eq_of_mem_bottomSegment color hC_ne hC_ch hbB] at hcol_bv
  exact color_chainMin_sdiff_bottomSegment_ne color hC_ne hC_ch hsdiff_ne hcol_bv.symm

private lemma isMonochromaticSegment_sdiff_iff [DecidableEq P] (color : P → α) {C : Finset P}
    (hC_ne : C.Nonempty) (hC_ch : IsChain (· ≤ ·) (C : Set P)) (S : Finset P) :
    (IsMonochromaticSegment color C S ∧ S ≠ bottomSegment color C) ↔
      IsMonochromaticSegment color (C \ bottomSegment color C) S := by
  set B := bottomSegment color C
  set C' := C \ B
  have hconv_lift : ∀ {T : Finset P}, T ⊆ C' →
      (∀ ⦃x y z : P⦄, x ∈ T → y ∈ C' → z ∈ T → x ≤ y → y ≤ z → y ∈ T) →
      ∀ ⦃x y z : P⦄, x ∈ T → y ∈ C → z ∈ T → x ≤ y → y ≤ z → y ∈ T := by
    intro T hTC' hTconv x y z hx hyC hz hxy hyz
    have hyC' : y ∈ C' := Finset.mem_sdiff.mpr ⟨hyC, fun hyB ↦
      not_lt_of_ge hxy (lt_of_mem_bottomSegment_of_mem_sdiff color hC_ch hyB (hTC' hx))⟩
    exact hTconv hx hyC' hz hxy hyz
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hSne, hSC, hSconv, hSmono, hSmax⟩, hSneB⟩
    have hnot_sub : ¬ S ⊆ B := fun hsub ↦
      hSneB (hSmax (bottomSegment_nonempty color hC_ne) (bottomSegment_subset color C)
        (fun _ _ _ _ hyC hz _ hyz ↦ mem_bottomSegment_of_le color hz hyC hyz)
        (fun x y hx hy ↦ by
          rw [color_eq_of_mem_bottomSegment color hC_ne hC_ch hx,
            color_eq_of_mem_bottomSegment color hC_ne hC_ch hy])
        hsub).symm
    have hdisj : Disjoint S B :=
      disjoint_bottomSegment_of_isMonochromaticSegment color hC_ne hC_ch hSC hSconv hSmono
        hnot_sub
    have hSC' : S ⊆ C' := Finset.subset_sdiff.mpr ⟨hSC, hdisj⟩
    refine ⟨hSne, hSC', fun x y z hx hyC' hz hxy hyz ↦
      hSconv hx (Finset.sdiff_subset hyC') hz hxy hyz, hSmono,
      fun T hTne hTC' hTconv hTmono hST ↦ ?_⟩
    exact hSmax hTne (hTC'.trans Finset.sdiff_subset) (hconv_lift hTC' hTconv) hTmono hST
  · rintro ⟨hSne, hSC', hSconv, hSmono, hSmax⟩
    have hSC : S ⊆ C := hSC'.trans Finset.sdiff_subset
    have hSconvC := hconv_lift hSC' hSconv
    refine ⟨⟨hSne, hSC, hSconvC, hSmono, fun T hTne hTC hTconv hTmono hST ↦ ?_⟩, fun hSB ↦ ?_⟩
    · have hnot_sub : ¬ T ⊆ B := by
        obtain ⟨u, huS⟩ := hSne
        exact fun hTB ↦ (Finset.mem_sdiff.mp (hSC' huS)).2 (hTB (hST huS))
      have hdisj : Disjoint T B :=
        disjoint_bottomSegment_of_isMonochromaticSegment color hC_ne hC_ch hTC hTconv hTmono
          hnot_sub
      exact hSmax hTne (Finset.subset_sdiff.mpr ⟨hTC, hdisj⟩)
        (fun x y z hx hyC' hz hxy hyz ↦ hTconv hx (Finset.sdiff_subset hyC') hz hxy hyz)
        hTmono hST
    · obtain ⟨u, huS⟩ := hSne
      exact (Finset.mem_sdiff.mp (hSC' huS)).2 (hSB ▸ huS)

/-- For any finite chain `C`, `segCount color C` equals the number of maximal monochromatic
order-convex subsets of `C`. -/
theorem segCount_eq_card_monochromaticSegments (color : P → α) {C : Finset P}
    (hC : IsChain (· ≤ ·) (C : Set P)) :
    segCount color C =
      (by classical exact (C.powerset.filter (IsMonochromaticSegment color C)).card) := by
  classical
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    rcases C.eq_empty_or_nonempty with rfl | hC_ne
    · have hfilt : ((∅ : Finset P).powerset.filter (IsMonochromaticSegment color ∅)) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
          Finset.notMem_empty, iff_false, not_and]
        rintro rfl hseg
        exact Finset.not_nonempty_empty hseg.1
      have hcard_filt :
          (Finset.filter (IsMonochromaticSegment color (∅ : Finset P))
            (∅ : Finset P).powerset).card = 0 := by
        rw [hfilt, Finset.card_empty]
      rw [segCount_empty]
      convert hcard_filt.symm
    · set B := bottomSegment color C
      set C' := C \ B
      have hB_ne : B.Nonempty := bottomSegment_nonempty color hC_ne
      have hB_sub : B ⊆ C := bottomSegment_subset color C
      have hsdiff_lt : C'.card < n :=
        hn ▸ Finset.card_lt_card (Finset.sdiff_ssubset hB_sub hB_ne)
      have hC'_ch : IsChain (· ≤ ·) (C' : Set P) :=
        hC.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
      have ih_step := ih C'.card hsdiff_lt hC'_ch rfl
      have hfilt_eq : C.powerset.filter (IsMonochromaticSegment color C) =
          insert B (C'.powerset.filter (IsMonochromaticSegment color C')) := by
        ext S
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset]
        by_cases hSB : S = B
        · subst hSB
          simp only [true_or]
          exact ⟨fun _ ↦ trivial,
            fun _ ↦ ⟨hB_sub, bottomSegment_isMonochromaticSegment color hC_ne hC⟩⟩
        · simp only [hSB, false_or]
          have hequiv := isMonochromaticSegment_sdiff_iff color hC_ne hC S
          refine ⟨fun ⟨_, hseg⟩ ↦ let h := hequiv.mp ⟨hseg, hSB⟩; ⟨h.2.1, h⟩,
            fun ⟨_, hseg'⟩ ↦ let h := hequiv.mpr hseg'; ⟨h.1.2.1, h.1⟩⟩
      have hB_not_mem : B ∉ C'.powerset.filter (IsMonochromaticSegment color C') := by
        simp only [Finset.mem_filter, Finset.mem_powerset, not_and]
        intro hBC' _
        obtain ⟨b, hbB⟩ := hB_ne
        exact (Finset.mem_sdiff.mp (hBC' hbB)).2 hbB
      have hcard_eq :
          (C.powerset.filter (IsMonochromaticSegment color C)).card =
            1 + (C'.powerset.filter (IsMonochromaticSegment color C')).card := by
        rw [hfilt_eq, Finset.card_insert_of_notMem hB_not_mem, Nat.add_comm]
      rw [segCount_nonempty color hC_ne]
      convert hcard_eq.symm

end SegmentCount

/-! ### Legal merges and the finite termination lemma -/

section LegalMerges

variable {P α : Type*} [PartialOrder P]

/-- A *legal merge* transforms a chain partition `𝒞₁` on `s` (equipped with a chain coloring
`color`) into `𝒞₂` by selecting two distinct chains `D₁, D₂ ∈ 𝒞₁` whose minimum elements have
the same color and whose monochromatic bottom segments `B₁, B₂` satisfy `max B₁ < max B₂`, and
merging `B₁` into `D₂` (removing `D₁ \ B₁` if it becomes empty). -/
def IsLegalMerge (color : P → α) (s : Finset P) (𝒞₁ 𝒞₂ : Finset (Finset P)) : Prop :=
  IsChainColoring P s color ∧
    IsChainPartitionOn P s 𝒞₁ ∧
    ∃ D₁ ∈ 𝒞₁, ∃ D₂ ∈ 𝒞₁, D₁ ≠ D₂ ∧
      ∃ (h₁ : D₁.Nonempty ∧ IsChain (· ≤ ·) (D₁ : Set P))
        (h₂ : D₂.Nonempty ∧ IsChain (· ≤ ·) (D₂ : Set P)),
        color (chainMin D₁ h₁.1 h₁.2) = color (chainMin D₂ h₂.1 h₂.2) ∧
          ∃ (hB₁ : (bottomSegment color D₁).Nonempty ∧
              IsChain (· ≤ ·) ((bottomSegment color D₁ : Finset P) : Set P))
            (hB₂ : (bottomSegment color D₂).Nonempty ∧
              IsChain (· ≤ ·) ((bottomSegment color D₂ : Finset P) : Set P)),
            chainMax (bottomSegment color D₁) hB₁.1 hB₁.2 <
              chainMax (bottomSegment color D₂) hB₂.1 hB₂.2 ∧
              𝒞₂ = (by
                classical
                exact (({D₁ \ bottomSegment color D₁,
                    D₂ ∪ bottomSegment color D₁} : Finset (Finset P)).filter Finset.Nonempty) ∪
                  (𝒞₁ \ {D₁, D₂}))

/-- Definitional characterization of `IsLegalMerge`. -/
theorem isLegalMerge_def (color : P → α) (s : Finset P) (𝒞₁ 𝒞₂ : Finset (Finset P)) :
    IsLegalMerge color s 𝒞₁ 𝒞₂ ↔
      IsChainColoring P s color ∧
        IsChainPartitionOn P s 𝒞₁ ∧
        ∃ D₁ ∈ 𝒞₁, ∃ D₂ ∈ 𝒞₁, D₁ ≠ D₂ ∧
          ∃ (h₁ : D₁.Nonempty ∧ IsChain (· ≤ ·) (D₁ : Set P))
            (h₂ : D₂.Nonempty ∧ IsChain (· ≤ ·) (D₂ : Set P)),
            color (chainMin D₁ h₁.1 h₁.2) = color (chainMin D₂ h₂.1 h₂.2) ∧
              ∃ (hB₁ : (bottomSegment color D₁).Nonempty ∧
                  IsChain (· ≤ ·) ((bottomSegment color D₁ : Finset P) : Set P))
                (hB₂ : (bottomSegment color D₂).Nonempty ∧
                  IsChain (· ≤ ·) ((bottomSegment color D₂ : Finset P) : Set P)),
                chainMax (bottomSegment color D₁) hB₁.1 hB₁.2 <
                  chainMax (bottomSegment color D₂) hB₂.1 hB₂.2 ∧
                  𝒞₂ = (by
                    classical
                    exact (({D₁ \ bottomSegment color D₁,
                        D₂ ∪ bottomSegment color D₁} : Finset (Finset P)).filter
                      Finset.Nonempty) ∪ (𝒞₁ \ {D₁, D₂})) :=
  Iff.rfl

private lemma bottomSegment_chain_spec (color : P → α)
    {D : Finset P} (hD : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P)) :
    (bottomSegment color D).Nonempty ∧
      IsChain (· ≤ ·) ((bottomSegment color D : Finset P) : Set P) :=
  ⟨bottomSegment_nonempty color hD.1, isChain_bottomSegment color hD.2⟩

/-- Merging the bottom segment `B₁` of `D₁` into `D₂` yields a nonempty chain when `max B₁ < max B₂`
and `color` is a chain coloring. -/
theorem isChain_union_bottomSegment [DecidableEq P] {color : P → α} {s D₁ D₂ : Finset P}
    (hc : IsChainColoring P s color) (hD₁_sub : D₁ ⊆ s) (hD₂_sub : D₂ ⊆ s)
    (h₁ : D₁.Nonempty ∧ IsChain (· ≤ ·) (D₁ : Set P))
    (h₂ : D₂.Nonempty ∧ IsChain (· ≤ ·) (D₂ : Set P))
    (hcol : color (chainMin D₁ h₁.1 h₁.2) = color (chainMin D₂ h₂.1 h₂.2))
    (hmax : chainMax (bottomSegment color D₁) (bottomSegment_nonempty color h₁.1)
        (isChain_bottomSegment color h₁.2) <
      chainMax (bottomSegment color D₂) (bottomSegment_nonempty color h₂.1)
        (isChain_bottomSegment color h₂.2)) :
    (D₂ ∪ bottomSegment color D₁).Nonempty ∧
      IsChain (· ≤ ·) ((D₂ ∪ bottomSegment color D₁ : Finset P) : Set P) := by
  obtain ⟨hB₁_ne, hB₁_ch⟩ := bottomSegment_chain_spec color h₁
  obtain ⟨hB₂_ne, hB₂_ch⟩ := bottomSegment_chain_spec color h₂
  set B₁ := bottomSegment color D₁
  set B₂ := bottomSegment color D₂
  have cmp_cross : ∀ {x y : P}, x ∈ B₁ → y ∈ D₂ → x ≤ y ∨ y ≤ x := by
    intro x y hxB₁ hyD₂
    by_cases hyB₂ : y ∈ B₂
    · have hxs : x ∈ s := hD₁_sub (bottomSegment_subset color D₁ hxB₁)
      have hys : y ∈ s := hD₂_sub (bottomSegment_subset color D₂ hyB₂)
      have hxy_col : color x = color y := by
        rw [color_eq_of_mem_bottomSegment color h₁.1 h₁.2 hxB₁, hcol,
          color_eq_of_mem_bottomSegment color h₂.1 h₂.2 hyB₂]
      exact hc hxs hys hxy_col
    · have hx_le : x ≤ chainMax B₁ hB₁_ne hB₁_ch := le_chainMax hB₁_ne hB₁_ch hxB₁
      have hM₂_lt : chainMax B₂ hB₂_ne hB₂_ch < y :=
        lt_of_mem_bottomSegment_of_mem_sdiff color h₂.2 (chainMax_mem B₂ hB₂_ne hB₂_ch)
          (Finset.mem_sdiff.mpr ⟨hyD₂, hyB₂⟩)
      exact Or.inl (hx_le.trans (hmax.trans hM₂_lt).le)
  refine ⟨h₂.1.mono Finset.subset_union_left, ?_⟩
  intro x hx y hy hne
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
  rcases hx with hxD₂ | hxB₁ <;> rcases hy with hyD₂ | hyB₁
  · exact h₂.2 hxD₂ hyD₂ hne
  · exact (cmp_cross hyB₁ hxD₂).symm
  · exact cmp_cross hxB₁ hyD₂
  · exact hB₁_ch hxB₁ hyB₁ hne

/-- The monochromatic bottom segment of `D₂ ∪ B₁` equals `B₂ ∪ B₁`, and removing it from
`D₂ ∪ B₁` leaves `D₂ \ B₂`. -/
theorem bottomSegment_union_eq [DecidableEq P] {color : P → α} {s D₁ D₂ : Finset P}
    (hc : IsChainColoring P s color) (hD₁_sub : D₁ ⊆ s) (hD₂_sub : D₂ ⊆ s)
    (h₁ : D₁.Nonempty ∧ IsChain (· ≤ ·) (D₁ : Set P))
    (h₂ : D₂.Nonempty ∧ IsChain (· ≤ ·) (D₂ : Set P))
    (hcol : color (chainMin D₁ h₁.1 h₁.2) = color (chainMin D₂ h₂.1 h₂.2))
    (hmax : chainMax (bottomSegment color D₁) (bottomSegment_nonempty color h₁.1)
        (isChain_bottomSegment color h₁.2) <
      chainMax (bottomSegment color D₂) (bottomSegment_nonempty color h₂.1)
        (isChain_bottomSegment color h₂.2)) :
    bottomSegment color (D₂ ∪ bottomSegment color D₁) =
        bottomSegment color D₂ ∪ bottomSegment color D₁ ∧
      (D₂ ∪ bottomSegment color D₁) \ bottomSegment color (D₂ ∪ bottomSegment color D₁) =
        D₂ \ bottomSegment color D₂ := by
  obtain ⟨hB₁_ne, hB₁_ch⟩ := bottomSegment_chain_spec color h₁
  obtain ⟨hB₂_ne, hB₂_ch⟩ := bottomSegment_chain_spec color h₂
  set B₁ := bottomSegment color D₁
  set B₂ := bottomSegment color D₂
  obtain ⟨hU_ne, hU_ch⟩ := isChain_union_bottomSegment hc hD₁_sub hD₂_sub h₁ h₂ hcol hmax
  set mU := chainMin (D₂ ∪ B₁) hU_ne hU_ch
  have hmU_col : color mU = color (chainMin D₂ h₂.1 h₂.2) := by
    have hmU_mem : mU ∈ D₂ ∪ B₁ := chainMin_mem (D₂ ∪ B₁) hU_ne hU_ch
    rcases Finset.mem_union.mp hmU_mem with hmD₂ | hmB₁
    · have hle₁ : mU ≤ chainMin D₂ h₂.1 h₂.2 :=
        chainMin_le hU_ne hU_ch (Finset.mem_union_left B₁ (chainMin_mem D₂ h₂.1 h₂.2))
      have hle₂ : chainMin D₂ h₂.1 h₂.2 ≤ mU := chainMin_le h₂.1 h₂.2 hmD₂
      rw [le_antisymm hle₁ hle₂]
    · rw [color_eq_of_mem_bottomSegment color h₁.1 h₁.2 hmB₁, hcol]
  have hbot_eq : bottomSegment color (D₂ ∪ B₁) = B₂ ∪ B₁ := by
    ext x
    rw [mem_bottomSegment_iff color hU_ne hU_ch, hmU_col]
    simp only [Finset.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxD₂ | hxB₁, hle_col⟩
      · refine Or.inl ((mem_bottomSegment_iff color h₂.1 h₂.2).mpr ⟨hxD₂, fun y hyD₂ hyx ↦ ?_⟩)
        exact hle_col y (Or.inl hyD₂) hyx
      · exact Or.inr hxB₁
    · rintro (hxB₂ | hxB₁)
      · refine ⟨Or.inl (bottomSegment_subset color D₂ hxB₂), fun y hyU hyx ↦ ?_⟩
        rcases hyU with hyD₂ | hyB₁
        · exact color_eq_of_mem_bottomSegment color h₂.1 h₂.2
            (mem_bottomSegment_of_le color hxB₂ hyD₂ hyx)
        · rw [color_eq_of_mem_bottomSegment color h₁.1 h₁.2 hyB₁, hcol]
      · refine ⟨Or.inr hxB₁, fun y hyU hyx ↦ ?_⟩
        rcases hyU with hyD₂ | hyB₁
        · have hy_lt : y < chainMax B₂ hB₂_ne hB₂_ch :=
            (hyx.trans (le_chainMax hB₁_ne hB₁_ch hxB₁)).trans_lt hmax
          by_cases hyB₂ : y ∈ B₂
          · exact color_eq_of_mem_bottomSegment color h₂.1 h₂.2 hyB₂
          · exact absurd (lt_of_mem_bottomSegment_of_mem_sdiff color h₂.2
              (chainMax_mem B₂ hB₂_ne hB₂_ch) (Finset.mem_sdiff.mpr ⟨hyD₂, hyB₂⟩))
              (not_lt_of_gt hy_lt)
        · rw [color_eq_of_mem_bottomSegment color h₁.1 h₁.2 hyB₁, hcol]
  refine ⟨hbot_eq, ?_⟩
  rw [hbot_eq]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  refine ⟨fun ⟨hx, hxB₂, _⟩ ↦ ⟨hx.resolve_right (by tauto), hxB₂⟩,
    fun ⟨hxD₂, hxB₂⟩ ↦ ⟨Or.inl hxD₂, hxB₂, fun hxB₁ ↦ ?_⟩⟩
  have hx_lt : x < chainMax B₂ hB₂_ne hB₂_ch :=
    (le_chainMax hB₁_ne hB₁_ch hxB₁).trans_lt hmax
  exact not_lt_of_gt hx_lt (lt_of_mem_bottomSegment_of_mem_sdiff color h₂.2
    (chainMax_mem B₂ hB₂_ne hB₂_ch) (Finset.mem_sdiff.mpr ⟨hxD₂, hxB₂⟩))

/-- Merging `bottomSegment color D₁` into `D₂` preserves `segCount color`. -/
theorem segCount_union_bottomSegment [DecidableEq P] {color : P → α} {s D₁ D₂ : Finset P}
    (hc : IsChainColoring P s color) (hD₁_sub : D₁ ⊆ s) (hD₂_sub : D₂ ⊆ s)
    (h₁ : D₁.Nonempty ∧ IsChain (· ≤ ·) (D₁ : Set P))
    (h₂ : D₂.Nonempty ∧ IsChain (· ≤ ·) (D₂ : Set P))
    (hcol : color (chainMin D₁ h₁.1 h₁.2) = color (chainMin D₂ h₂.1 h₂.2))
    (hmax : chainMax (bottomSegment color D₁) (bottomSegment_nonempty color h₁.1)
        (isChain_bottomSegment color h₁.2) <
      chainMax (bottomSegment color D₂) (bottomSegment_nonempty color h₂.1)
        (isChain_bottomSegment color h₂.2)) :
    segCount color (D₂ ∪ bottomSegment color D₁) = segCount color D₂ := by
  have hU_ne : (D₂ ∪ bottomSegment color D₁).Nonempty := h₂.1.mono Finset.subset_union_left
  rw [segCount_nonempty color hU_ne, segCount_nonempty color h₂.1,
    (bottomSegment_union_eq hc hD₁_sub hD₂_sub h₁ h₂ hcol hmax).2]

/-- A legal merge produces a valid chain partition on `s`. -/
theorem IsLegalMerge.isChainPartitionOn {color : P → α} {s : Finset P}
    {𝒞₁ 𝒞₂ : Finset (Finset P)} (h : IsLegalMerge color s 𝒞₁ 𝒞₂) :
    IsChainPartitionOn P s 𝒞₂ := by
  classical
  obtain ⟨hc, h𝒞₁, D₁, hD₁, D₂, hD₂, hD₁₂, h₁, h₂, hcol, hB₁, hB₂, hmax, rfl⟩ := h
  set B₁ := bottomSegment color D₁
  have hU := isChain_union_bottomSegment hc (h𝒞₁.1 D₁ hD₁).2.1 (h𝒞₁.1 D₂ hD₂).2.1
    h₁ h₂ hcol hmax
  have hdisj_diff_U : Disjoint (D₁ \ B₁) (D₂ ∪ B₁) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Disjoint.mono_left Finset.sdiff_subset (h𝒞₁.2.1 hD₁ hD₂ hD₁₂), Finset.sdiff_disjoint⟩
  have hdisj_rest : ∀ E ∈ 𝒞₁ \ {D₁, D₂}, Disjoint E (D₁ \ B₁) ∧ Disjoint E (D₂ ∪ B₁) := by
    intro E hE
    obtain ⟨hE₁, hE_not⟩ := Finset.mem_sdiff.mp hE
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hE_not
    have hED₁ : Disjoint E D₁ := h𝒞₁.2.1 hE₁ hD₁ hE_not.1
    have hED₂ : Disjoint E D₂ := h𝒞₁.2.1 hE₁ hD₂ hE_not.2
    refine ⟨Disjoint.mono_right Finset.sdiff_subset hED₁, Finset.disjoint_union_right.mpr
      ⟨hED₂, Disjoint.mono_right (bottomSegment_subset color D₁) hED₁⟩⟩
  rw [isChainPartitionOn_iff_biUnion]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hC_new | hC_old
    · obtain ⟨hC_pair, hC_ne⟩ := Finset.mem_filter.mp hC_new
      rcases Finset.mem_insert.mp hC_pair with rfl | hC_U
      · exact ⟨hC_ne, Finset.sdiff_subset.trans (h𝒞₁.1 D₁ hD₁).2.1,
          h₁.2.mono (Finset.coe_subset.mpr Finset.sdiff_subset)⟩
      · rw [Finset.mem_singleton.mp hC_U]
        exact ⟨hU.1, Finset.union_subset (h𝒞₁.1 D₂ hD₂).2.1
          ((bottomSegment_subset color D₁).trans (h𝒞₁.1 D₁ hD₁).2.1), hU.2⟩
    · exact h𝒞₁.1 C (Finset.mem_sdiff.mp hC_old).1
  · intro C hC C' hC' hCC'
    rcases Finset.mem_union.mp hC with hC_new | hC_old <;>
      rcases Finset.mem_union.mp hC' with hC'_new | hC'_old
    · obtain ⟨hC_p, _⟩ := Finset.mem_filter.mp hC_new
      obtain ⟨hC'_p, _⟩ := Finset.mem_filter.mp hC'_new
      rcases Finset.mem_insert.mp hC_p with rfl | hC_U <;>
        rcases Finset.mem_insert.mp hC'_p with rfl | hC'_U
      · exact absurd rfl hCC'
      · rw [Finset.mem_singleton.mp hC'_U]; exact hdisj_diff_U
      · rw [Finset.mem_singleton.mp hC_U]; exact hdisj_diff_U.symm
      · rw [Finset.mem_singleton.mp hC_U, Finset.mem_singleton.mp hC'_U] at hCC'
        exact absurd rfl hCC'
    · obtain ⟨hC_p, _⟩ := Finset.mem_filter.mp hC_new
      rcases Finset.mem_insert.mp hC_p with rfl | hC_U
      · exact (hdisj_rest C' hC'_old).1.symm
      · rw [Finset.mem_singleton.mp hC_U]; exact (hdisj_rest C' hC'_old).2.symm
    · obtain ⟨hC'_p, _⟩ := Finset.mem_filter.mp hC'_new
      rcases Finset.mem_insert.mp hC'_p with rfl | hC'_U
      · exact (hdisj_rest C hC_old).1
      · rw [Finset.mem_singleton.mp hC'_U]; exact (hdisj_rest C hC_old).2
    · exact h𝒞₁.2.1 (Finset.mem_sdiff.mp hC_old).1 (Finset.mem_sdiff.mp hC'_old).1 hCC'
  · rw [← h𝒞₁.biUnion_eq]
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rintro ⟨C, (⟨rfl | rfl, _⟩ | ⟨hC₁, _⟩), hxC⟩
      · exact ⟨D₁, hD₁, (Finset.mem_sdiff.mp hxC).1⟩
      · rcases Finset.mem_union.mp hxC with hxD₂ | hxB₁
        · exact ⟨D₂, hD₂, hxD₂⟩
        · exact ⟨D₁, hD₁, bottomSegment_subset color D₁ hxB₁⟩
      · exact ⟨C, hC₁, hxC⟩
    · rintro ⟨C, hC₁, hxC⟩
      by_cases hCD₁ : C = D₁
      · rw [hCD₁] at hxC
        by_cases hxB₁ : x ∈ B₁
        · exact ⟨D₂ ∪ B₁, Or.inl ⟨Or.inr rfl, hU.1⟩, Finset.mem_union_right D₂ hxB₁⟩
        · have hx_diff : x ∈ D₁ \ B₁ := Finset.mem_sdiff.mpr ⟨hxC, hxB₁⟩
          exact ⟨D₁ \ B₁, Or.inl ⟨Or.inl rfl, ⟨x, hx_diff⟩⟩, hx_diff⟩
      · by_cases hCD₂ : C = D₂
        · rw [hCD₂] at hxC
          exact ⟨D₂ ∪ B₁, Or.inl ⟨Or.inr rfl, hU.1⟩, Finset.mem_union_left B₁ hxC⟩
        · exact ⟨C, Or.inr ⟨hC₁, fun h ↦ h.elim hCD₁ hCD₂⟩, hxC⟩

/-- A legal merge does not increase the number of chains in the partition. -/
theorem IsLegalMerge.card_le {color : P → α} {s : Finset P} {𝒞₁ 𝒞₂ : Finset (Finset P)}
    (h : IsLegalMerge color s 𝒞₁ 𝒞₂) : 𝒞₂.card ≤ 𝒞₁.card := by
  classical
  obtain ⟨_, _, D₁, hD₁, D₂, hD₂, hD₁₂, _, _, _, _, _, _, rfl⟩ := h
  set B₁ := bottomSegment color D₁
  have hpair_sub : ({D₁, D₂} : Finset (Finset P)) ⊆ 𝒞₁ :=
    Finset.insert_subset hD₁ (Finset.singleton_subset_iff.mpr hD₂)
  have hpair_card : ({D₁, D₂} : Finset (Finset P)).card = 2 :=
    Finset.card_pair hD₁₂
  have hsdiff_card : (𝒞₁ \ {D₁, D₂}).card = 𝒞₁.card - 2 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, hpair_card]
  have htwo_le : 2 ≤ 𝒞₁.card := hpair_card ▸ Finset.card_le_card hpair_sub
  have hfilt_le :
      (({D₁ \ B₁, D₂ ∪ B₁} : Finset (Finset P)).filter Finset.Nonempty).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans Finset.card_le_two
  calc (({D₁ \ B₁, D₂ ∪ B₁} : Finset (Finset P)).filter Finset.Nonempty ∪
          (𝒞₁ \ {D₁, D₂})).card
      ≤ (({D₁ \ B₁, D₂ ∪ B₁} : Finset (Finset P)).filter Finset.Nonempty).card +
          (𝒞₁ \ {D₁, D₂}).card :=
        Finset.card_union_le _ _
    _ ≤ 2 + (𝒞₁.card - 2) := Nat.add_le_add hfilt_le hsdiff_card.le
    _ = 𝒞₁.card := Nat.add_sub_cancel' htwo_le

/-- Each legal merge reduces the monochromatic segment potential `totalSegments` by `1`. -/
theorem IsLegalMerge.totalSegments_add_one {color : P → α} {s : Finset P}
    {𝒞₁ 𝒞₂ : Finset (Finset P)} (h : IsLegalMerge color s 𝒞₁ 𝒞₂) :
    totalSegments color 𝒞₂ + 1 = totalSegments color 𝒞₁ := by
  classical
  obtain ⟨hc, h𝒞₁, D₁, hD₁, D₂, hD₂, hD₁₂, h₁, h₂, hcol, hB₁, hB₂, hmax, rfl⟩ := h
  set B₁ := bottomSegment color D₁
  set ℱ₁ := ({D₁ \ B₁, D₂ ∪ B₁} : Finset (Finset P)).filter Finset.Nonempty
  set ℱ₂ := 𝒞₁ \ {D₁, D₂}
  have hdisj_ℱ : Disjoint ℱ₁ ℱ₂ := by
    rw [Finset.disjoint_left]
    intro C hC₁ hC₂
    obtain ⟨hC_pair, x, hxC⟩ := Finset.mem_filter.mp hC₁
    obtain ⟨hC_mem, hC_not⟩ := Finset.mem_sdiff.mp hC₂
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hC_not
    have hx₁₂ : x ∈ D₁ ∨ x ∈ D₂ := by
      rcases Finset.mem_insert.mp hC_pair with rfl | hC_U
      · exact Or.inl (Finset.sdiff_subset hxC)
      · rw [Finset.mem_singleton.mp hC_U] at hxC
        rcases Finset.mem_union.mp hxC with hxD₂ | hxB₁
        · exact Or.inr hxD₂
        · exact Or.inl (bottomSegment_subset color D₁ hxB₁)
    rcases hx₁₂ with hxD₁ | hxD₂
    · exact Finset.disjoint_left.mp (h𝒞₁.2.1 hC_mem hD₁ hC_not.1) hxC hxD₁
    · exact Finset.disjoint_left.mp (h𝒞₁.2.1 hC_mem hD₂ hC_not.2) hxC hxD₂
  have hpair_sub : ({D₁, D₂} : Finset (Finset P)) ⊆ 𝒞₁ :=
    Finset.insert_subset hD₁ (Finset.singleton_subset_iff.mpr hD₂)
  have h𝒞₁_eq : 𝒞₁ = {D₁, D₂} ∪ ℱ₂ := (Finset.union_sdiff_of_subset hpair_sub).symm
  have hsum_𝒞₁ : totalSegments color 𝒞₁ =
      segCount color D₁ + segCount color D₂ + totalSegments color ℱ₂ := by
    rw [totalSegments_def, h𝒞₁_eq, Finset.sum_union Finset.disjoint_sdiff,
      Finset.sum_pair hD₁₂]
    rfl
  have hsum_𝒞₂ : totalSegments color (ℱ₁ ∪ ℱ₂) =
      totalSegments color ℱ₁ + totalSegments color ℱ₂ :=
    Finset.sum_union hdisj_ℱ
  have hseg_U : segCount color (D₂ ∪ B₁) = segCount color D₂ :=
    segCount_union_bottomSegment hc (h𝒞₁.1 D₁ hD₁).2.1 (h𝒞₁.1 D₂ hD₂).2.1
      h₁ h₂ hcol hmax
  have hseg_D₁ : segCount color D₁ = 1 + segCount color (D₁ \ B₁) :=
    segCount_nonempty color h₁.1
  have hℱ₁_sum : totalSegments color ℱ₁ + 1 = segCount color D₁ + segCount color D₂ := by
    have hU_ne : (D₂ ∪ B₁).Nonempty := h₂.1.mono Finset.subset_union_left
    by_cases hdiff_ne : (D₁ \ B₁).Nonempty
    · have hne_sets : D₁ \ B₁ ≠ D₂ ∪ B₁ := by
        intro heq
        obtain ⟨x, hx⟩ := hdiff_ne
        have hx' : x ∈ D₂ ∪ B₁ := heq ▸ hx
        rcases Finset.mem_union.mp hx' with hxD₂ | hxB₁
        · exact Finset.disjoint_left.mp (h𝒞₁.2.1 hD₁ hD₂ hD₁₂)
            (Finset.sdiff_subset hx) hxD₂
        · exact (Finset.mem_sdiff.mp hx).2 hxB₁
      have hℱ₁_eq : ℱ₁ = {D₁ \ B₁, D₂ ∪ B₁} := by
        ext C
        simp only [ℱ₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro (rfl | rfl)
        · exact hdiff_ne
        · exact hU_ne
      rw [totalSegments_def, hℱ₁_eq, Finset.sum_pair hne_sets, hseg_U, hseg_D₁]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hdiff_ne
      have hℱ₁_eq : ℱ₁ = {D₂ ∪ B₁} := by
        ext C
        simp only [ℱ₁, hdiff_ne, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, fun hC ↦ ⟨Or.inr hC, hC ▸ hU_ne⟩⟩
        rintro ⟨rfl | rfl, hCne⟩
        · exact absurd rfl hCne.ne_empty
        · rfl
      rw [totalSegments_def, hℱ₁_eq, Finset.sum_singleton, hseg_U, hseg_D₁, hdiff_ne,
        segCount_empty]
      omega
  rw [hsum_𝒞₂, hsum_𝒞₁, ← hℱ₁_sum]
  omega

/-- A family `𝒞` of subsets of `P` has *distinct minimal colors* under `color` if whenever two
distinct members `D₁, D₂ ∈ 𝒞` admit least elements `m₁, m₂`, their colors `color m₁` and
`color m₂` are distinct. -/
def HasDistinctMinimalColors (color : P → α) (𝒞 : Finset (Finset P)) : Prop :=
  ∀ ⦃D₁⦄, D₁ ∈ 𝒞 → ∀ ⦃D₂⦄, D₂ ∈ 𝒞 → D₁ ≠ D₂ →
    ∀ ⦃m₁ m₂ : P⦄, IsLeast (D₁ : Set P) m₁ → IsLeast (D₂ : Set P) m₂ → color m₁ ≠ color m₂

/-- Definitional characterization of `HasDistinctMinimalColors`. -/
theorem hasDistinctMinimalColors_def (color : P → α) (𝒞 : Finset (Finset P)) :
    HasDistinctMinimalColors color 𝒞 ↔
      ∀ ⦃D₁⦄, D₁ ∈ 𝒞 → ∀ ⦃D₂⦄, D₂ ∈ 𝒞 → D₁ ≠ D₂ →
        ∀ ⦃m₁ m₂ : P⦄, IsLeast (D₁ : Set P) m₁ → IsLeast (D₂ : Set P) m₂ → color m₁ ≠ color m₂ :=
  Iff.rfl

@[simp, grind =] lemma hasDistinctMinimalColors_iff (color : P → α) (𝒞 : Finset (Finset P)) :
    HasDistinctMinimalColors color 𝒞 ↔
      ∀ ⦃D₁⦄, D₁ ∈ 𝒞 → ∀ ⦃D₂⦄, D₂ ∈ 𝒞 → D₁ ≠ D₂ →
        ∀ ⦃m₁ m₂ : P⦄, IsLeast (D₁ : Set P) m₁ → IsLeast (D₂ : Set P) m₂ → color m₁ ≠ color m₂ :=
  Iff.rfl

private lemma mk_legalMerge_of_lt {color : P → α} {s : Finset P}
    {𝒞₁ : Finset (Finset P)} (hc : IsChainColoring P s color)
    (h𝒞₁ : IsChainPartitionOn P s 𝒞₁) {D₁ D₂ : Finset P} (hD₁ : D₁ ∈ 𝒞₁) (hD₂ : D₂ ∈ 𝒞₁)
    (hD₁₂ : D₁ ≠ D₂) (h₁ : D₁.Nonempty ∧ IsChain (· ≤ ·) (D₁ : Set P))
    (h₂ : D₂.Nonempty ∧ IsChain (· ≤ ·) (D₂ : Set P))
    (hcol : color (chainMin D₁ h₁.1 h₁.2) = color (chainMin D₂ h₂.1 h₂.2))
    (hmax : chainMax (bottomSegment color D₁) (bottomSegment_nonempty color h₁.1)
        (isChain_bottomSegment color h₁.2) <
      chainMax (bottomSegment color D₂) (bottomSegment_nonempty color h₂.1)
        (isChain_bottomSegment color h₂.2)) :
    ∃ 𝒞₂ : Finset (Finset P), IsLegalMerge color s 𝒞₁ 𝒞₂ := by
  classical
  refine ⟨(({D₁ \ bottomSegment color D₁,
      D₂ ∪ bottomSegment color D₁} : Finset (Finset P)).filter Finset.Nonempty) ∪
    (𝒞₁ \ {D₁, D₂}), hc, h𝒞₁, D₁, hD₁, D₂, hD₂, hD₁₂, h₁, h₂, hcol,
    ⟨bottomSegment_nonempty color h₁.1, isChain_bottomSegment color h₁.2⟩,
    ⟨bottomSegment_nonempty color h₂.1, isChain_bottomSegment color h₂.2⟩, hmax, rfl⟩

/-- If `color` is a chain coloring on `s` and `𝒞₁` is a chain partition on `s` that does not have
pairwise distinct minimal colors, then at least one legal merge applies to `𝒞₁`. -/
theorem exists_legalMerge_of_not_hasDistinctMinimalColors {color : P → α} {s : Finset P}
    {𝒞₁ : Finset (Finset P)} (hc : IsChainColoring P s color)
    (h𝒞₁ : IsChainPartitionOn P s 𝒞₁) (hnot : ¬ HasDistinctMinimalColors color 𝒞₁) :
    ∃ 𝒞₂ : Finset (Finset P), IsLegalMerge color s 𝒞₁ 𝒞₂ := by
  classical
  rw [hasDistinctMinimalColors_iff] at hnot
  push Not at hnot
  obtain ⟨D₁, hD₁, D₂, hD₂, hD₁₂, m₁, m₂, hm₁, hm₂, hcol_m⟩ := hnot
  have h₁ : D₁.Nonempty ∧ IsChain (· ≤ ·) (D₁ : Set P) :=
    ⟨(h𝒞₁.1 D₁ hD₁).1, (h𝒞₁.1 D₁ hD₁).2.2⟩
  have h₂ : D₂.Nonempty ∧ IsChain (· ≤ ·) (D₂ : Set P) :=
    ⟨(h𝒞₁.1 D₂ hD₂).1, (h𝒞₁.1 D₂ hD₂).2.2⟩
  have hcol : color (chainMin D₁ h₁.1 h₁.2) = color (chainMin D₂ h₂.1 h₂.2) := by
    rw [← eq_chainMin_of_isLeast h₁.1 h₁.2 hm₁, ← eq_chainMin_of_isLeast h₂.1 h₂.2 hm₂, hcol_m]
  obtain ⟨hB₁_ne, hB₁_ch⟩ := bottomSegment_chain_spec color h₁
  obtain ⟨hB₂_ne, hB₂_ch⟩ := bottomSegment_chain_spec color h₂
  set B₁ := bottomSegment color D₁
  set B₂ := bottomSegment color D₂
  set M₁ := chainMax B₁ hB₁_ne hB₁_ch
  set M₂ := chainMax B₂ hB₂_ne hB₂_ch
  have hM₁_D₁ : M₁ ∈ D₁ := bottomSegment_subset color D₁ (chainMax_mem B₁ hB₁_ne hB₁_ch)
  have hM₂_D₂ : M₂ ∈ D₂ := bottomSegment_subset color D₂ (chainMax_mem B₂ hB₂_ne hB₂_ch)
  have hM_col : color M₁ = color M₂ := by
    rw [color_eq_of_mem_bottomSegment color h₁.1 h₁.2 (chainMax_mem B₁ hB₁_ne hB₁_ch), hcol,
      color_eq_of_mem_bottomSegment color h₂.1 h₂.2 (chainMax_mem B₂ hB₂_ne hB₂_ch)]
  have hM_ne : M₁ ≠ M₂ := fun heq ↦
    Finset.disjoint_left.mp (h𝒞₁.2.1 hD₁ hD₂ hD₁₂) hM₁_D₁ (heq ▸ hM₂_D₂)
  rcases hc ((h𝒞₁.1 D₁ hD₁).2.1 hM₁_D₁) ((h𝒞₁.1 D₂ hD₂).2.1 hM₂_D₂) hM_col with
    hle | hle
  · exact mk_legalMerge_of_lt hc h𝒞₁ hD₁ hD₂ hD₁₂ h₁ h₂ hcol (lt_of_le_of_ne hle hM_ne)
  · exact mk_legalMerge_of_lt hc h𝒞₁ hD₂ hD₁ hD₁₂.symm h₂ h₁ hcol.symm
      (lt_of_le_of_ne hle hM_ne.symm)

/-- Reflexive-transitive closure of `IsLegalMerge color s`: `𝒞₂` can be reached from `𝒞₁` by
finitely many legal merges. -/
def CanReachByLegalMerges (color : P → α) (s : Finset P) :
    Finset (Finset P) → Finset (Finset P) → Prop :=
  Relation.ReflTransGen (IsLegalMerge color s)

/-- Definitional characterization of `CanReachByLegalMerges`. -/
theorem canReachByLegalMerges_def (color : P → α) (s : Finset P)
    (𝒞₁ 𝒞₂ : Finset (Finset P)) :
    CanReachByLegalMerges color s 𝒞₁ 𝒞₂ ↔
      Relation.ReflTransGen (IsLegalMerge color s) 𝒞₁ 𝒞₂ :=
  Iff.rfl

/-- `CanReachByLegalMerges color s 𝒞₁ 𝒞₂` holds if and only if there exists a finite sequence of
chain partitions starting at `𝒞₁` and ending at `𝒞₂` in which each consecutive pair is related
by a legal merge. -/
theorem canReachByLegalMerges_iff_exists_seq (color : P → α) (s : Finset P)
    (𝒞₁ 𝒞₂ : Finset (Finset P)) :
    CanReachByLegalMerges color s 𝒞₁ 𝒞₂ ↔
      ∃ (n : ℕ) (seq : Fin (n + 1) → Finset (Finset P)),
        seq 0 = 𝒞₁ ∧ seq ⟨n, Nat.lt_succ_self n⟩ = 𝒞₂ ∧
          ∀ i : Fin n, IsLegalMerge color s (seq i.castSucc) (seq i.succ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl =>
      exact ⟨0, fun _ ↦ 𝒞₁, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @tail b c _ hstep ih =>
      obtain ⟨n, seq, h0, hlast, hseq⟩ := ih
      refine ⟨n + 1, fun i ↦ if hi : i.val ≤ n then seq ⟨i.val, Nat.lt_succ_of_le hi⟩ else c,
        ?_, ?_, fun i ↦ ?_⟩
      · simp [h0]
      · simp
      · dsimp only
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hi | hi
        · have hi₁ : i.castSucc.val ≤ n := hi.le
          have hi₂ : i.succ.val ≤ n := hi
          rw [dite_eq_left hi₁, dite_eq_left hi₂]
          exact hseq ⟨i.val, hi⟩
        · have hi₁ : i.castSucc.val ≤ n := hi.le
          have hi₂ : ¬ i.succ.val ≤ n := by simp [Fin.succ, hi]
          rw [dite_eq_left hi₁, dite_eq_right hi₂]
          have hi_eq : (⟨i.castSucc.val, Nat.lt_succ_of_le hi₁⟩ : Fin (n + 1)) =
              ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
          rw [hi_eq, hlast]
          exact hstep
  · rintro ⟨n, seq, rfl, rfl, hseq⟩
    suffices h : ∀ k : ℕ, ∀ hk : k ≤ n,
        CanReachByLegalMerges color s (seq 0) (seq ⟨k, Nat.lt_succ_of_le hk⟩) from
      h n le_rfl
    intro k
    induction k with
    | zero =>
      intro _
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have hk_lt : k < n := hk
      exact Relation.ReflTransGen.tail (ih hk_lt.le) (hseq ⟨k, hk_lt⟩)

/-- Reachability by legal merges preserves `IsChainPartitionOn P s`. -/
theorem CanReachByLegalMerges.isChainPartitionOn {color : P → α} {s : Finset P}
    {𝒞₁ 𝒞₂ : Finset (Finset P)} (h𝒞₁ : IsChainPartitionOn P s 𝒞₁)
    (h : CanReachByLegalMerges color s 𝒞₁ 𝒞₂) :
    IsChainPartitionOn P s 𝒞₂ := by
  induction h with
  | refl => exact h𝒞₁
  | tail _ hstep _ => exact hstep.isChainPartitionOn

/-- Reachability by legal merges does not increase the number of chains. -/
theorem CanReachByLegalMerges.card_le {color : P → α} {s : Finset P}
    {𝒞₁ 𝒞₂ : Finset (Finset P)} (h : CanReachByLegalMerges color s 𝒞₁ 𝒞₂) :
    𝒞₂.card ≤ 𝒞₁.card := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact hstep.card_le.trans ih

/-- **Local Merge Termination Lemma** (subset form): given a chain coloring `color` on `s` and any
chain partition `𝒞'` on `s`, there exists a finite sequence of legal merges transforming `𝒞'` into
a chain partition `𝒞''` on `s` with `𝒞''.card ≤ 𝒞'.card`, `totalSegments color 𝒞'' ≤
totalSegments color 𝒞'`, and `HasDistinctMinimalColors color 𝒞''`. -/
theorem exists_canReachByLegalMerges_distinctMinimalColors {s : Finset P} {color : P → α}
    (hc : IsChainColoring P s color) (𝒞' : Finset (Finset P))
    (h𝒞' : IsChainPartitionOn P s 𝒞') :
    ∃ 𝒞'' : Finset (Finset P),
      CanReachByLegalMerges color s 𝒞' 𝒞'' ∧
      IsChainPartitionOn P s 𝒞'' ∧
      𝒞''.card ≤ 𝒞'.card ∧
      totalSegments color 𝒞'' ≤ totalSegments color 𝒞' ∧
      HasDistinctMinimalColors color 𝒞'' := by
  induction hm : totalSegments color 𝒞' using Nat.strong_induction_on generalizing 𝒞' with
  | ind m ih =>
    subst hm
    by_cases hdist : HasDistinctMinimalColors color 𝒞'
    · exact ⟨𝒞', Relation.ReflTransGen.refl, h𝒞', le_rfl, le_rfl, hdist⟩
    · obtain ⟨𝒞₁, hmerge⟩ := exists_legalMerge_of_not_hasDistinctMinimalColors hc h𝒞' hdist
      have hseg_lt : totalSegments color 𝒞₁ < totalSegments color 𝒞' := by
        have hadd := hmerge.totalSegments_add_one
        omega
      obtain ⟨𝒞'', hreach, h𝒞'', hcard, hseg, hdist''⟩ :=
        ih (totalSegments color 𝒞₁) hseg_lt 𝒞₁ hmerge.isChainPartitionOn rfl
      exact ⟨𝒞'', Relation.ReflTransGen.head hmerge hreach, h𝒞'',
        hcard.trans hmerge.card_le, hseg.trans (by omega), hdist''⟩

/-- **Local Merge Termination Lemma** (global finite poset form): for any two chain partitions
`𝒞` and `𝒞'` of a finite partial order `P`, the initial segment potential
`totalSegments (partitionColor h𝒞.toIsChainPartitionOn) 𝒞'` is at least `𝒞.card`, and there exists
a finite sequence of legal merges transforming `𝒞'` into a chain partition `𝒞''` of `P` with
`𝒞''.card ≤ 𝒞'.card` whose minimal elements have pairwise distinct colors. -/
theorem exists_legalMerge_sequence_of_chainPartition [Fintype P]
    (𝒞 𝒞' : Finset (Finset P)) (h𝒞 : Order.IsChainPartition P 𝒞)
    (h𝒞' : Order.IsChainPartition P 𝒞') :
    𝒞.card ≤ totalSegments (partitionColor (Order.IsChainPartition.toIsChainPartitionOn h𝒞)) 𝒞' ∧
      ∃ 𝒞'' : Finset (Finset P),
        CanReachByLegalMerges
          (partitionColor (Order.IsChainPartition.toIsChainPartitionOn h𝒞)) Finset.univ 𝒞' 𝒞'' ∧
        Order.IsChainPartition P 𝒞'' ∧
        𝒞''.card ≤ 𝒞'.card ∧
        HasDistinctMinimalColors
          (partitionColor (Order.IsChainPartition.toIsChainPartitionOn h𝒞)) 𝒞'' := by
  have h𝒞_on := Order.IsChainPartition.toIsChainPartitionOn h𝒞
  have h𝒞'_on := Order.IsChainPartition.toIsChainPartitionOn h𝒞'
  refine ⟨card_le_totalSegments_partitionColor h𝒞_on h𝒞'_on, ?_⟩
  obtain ⟨𝒞'', hreach, h𝒞''_on, hcard, _, hdist⟩ :=
    exists_canReachByLegalMerges_distinctMinimalColors
      (isChainColoring_partitionColor h𝒞_on) 𝒞' h𝒞'_on
  exact ⟨𝒞'', hreach, h𝒞''_on.toOrderIsChainPartition, hcard, hdist⟩

end LegalMerges

/-! ### Non-vacuity and concrete legal-merge witnesses -/

section NonVacuityWitnesses

/-- Coloring on `Fin 4` assigning `false` to `0, 2, 3` and `true` to `1`. -/
def witnessColor : Fin 4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => false

private lemma isChainColoring_witnessColor :
    IsChainColoring (Fin 4) Finset.univ witnessColor := by
  intro x _ y _ _
  exact le_total x y

private lemma isChainPartitionOn_witnessInit :
    IsChainPartitionOn (Fin 4) Finset.univ
      ({({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))} : Finset (Finset (Fin 4))) := by
  rw [isChainPartitionOn_iff_biUnion]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · exact ⟨⟨0, by decide⟩, Finset.subset_univ _, fun x _ y _ _ ↦ le_total x y⟩
    · rw [Finset.mem_singleton.mp hC']
      exact ⟨⟨2, by decide⟩, Finset.subset_univ _, fun x _ y _ _ ↦ le_total x y⟩
  · intro C hC C' hC' hne
    rcases Finset.mem_insert.mp hC with rfl | hC₁ <;>
      rcases Finset.mem_insert.mp hC' with rfl | hC₂
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hC₂]; decide
    · rw [Finset.mem_singleton.mp hC₁]; decide
    · rw [Finset.mem_singleton.mp hC₁, Finset.mem_singleton.mp hC₂] at hne
      exact absurd rfl hne
  · decide

/-- Positive witness: `{{0, 1}, {2, 3}}` on `Fin 4` does not have distinct minimal colors under
`witnessColor`. -/
theorem not_hasDistinctMinimalColors_witnessInit :
    ¬ HasDistinctMinimalColors witnessColor
      ({({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))} : Finset (Finset (Fin 4))) := by
  rw [hasDistinctMinimalColors_iff]
  push Not
  refine ⟨{0, 1}, by decide, {2, 3}, by decide, by decide, (0 : Fin 4), (2 : Fin 4),
    ?_, ?_, rfl⟩
  · refine ⟨by decide, fun x hx ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  · refine ⟨by decide, fun x hx ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide

/-- Positive witness: `exists_legalMerge_of_not_hasDistinctMinimalColors` is inhabited on a
nontrivial 2-chain partition of `Fin 4` with multiple monochromatic segments. -/
theorem exists_legalMerge_witnessInit :
    ∃ 𝒞₂ : Finset (Finset (Fin 4)),
      IsLegalMerge witnessColor Finset.univ
        ({({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))} : Finset (Finset (Fin 4))) 𝒞₂ :=
  exists_legalMerge_of_not_hasDistinctMinimalColors isChainColoring_witnessColor
    isChainPartitionOn_witnessInit not_hasDistinctMinimalColors_witnessInit

end NonVacuityWitnesses

end Papers.arxiv_2606_06513
