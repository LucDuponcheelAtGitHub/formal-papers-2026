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

public import Papers.arxiv_2606_06513.ChainMerge

/-!
# Dilworth's Theorem via Local Chain Merges and Minimal-Decomposition Reachability

Formalization of Tao Zhang's alternative inductive proof of Dilworth's theorem using local chain
merges (`Theorem [Dilworth]`), together with the structural corollary that every chain partition of
a finite poset can be transformed into a minimal chain partition of cardinality equal to the poset
width via finitely many legal merges (`Corollary`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_06513.IsPartitionColoring`,
  `Papers.arxiv_2606_06513.IsPartitionColoring.card_le_of_hasDistinctMinimalColors`,
  `Papers.arxiv_2606_06513.exists_legalMerge_sequence_of_isPartitionColoring`: general partition
  coloring schemes and the upper bound $|\mathcal{C}''| \le |\mathcal{C}|$ when minimal elements
  have pairwise distinct colors.
- `Papers.arxiv_2606_06513.maxAntichainCard`,
  `Papers.arxiv_2606_06513.card_le_card_of_isChainPartitionOn`: weak duality and maximum antichain
  cardinality on finite subsets of a partial order.
- `Papers.arxiv_2606_06513.lowerSlice`, `Papers.arxiv_2606_06513.upperSlice`,
  `Papers.arxiv_2606_06513.upperSubposet`, `Papers.arxiv_2606_06513.matchChain`,
  `Papers.arxiv_2606_06513.partnerChain`: Zhang's inductive decomposition relative to a maximal
  element $e$ and end-to-end concatenation with paired bottom segments.
- `Papers.arxiv_2606_06513.exists_chainPartitionOn_card_eq_maxAntichainCard`,
  `Papers.arxiv_2606_06513.exists_chainPartitionOn_of_forall_antichain_le`,
  `Papers.arxiv_2606_06513.dilworth_chainPartition_via_chainMerge`,
  `Papers.arxiv_2606_06513.minChainCover_eq_antichainWidth_via_chainMerge`: Dilworth's theorem
  proved via local chain merges (without invoking external proofs of Dilworth's theorem).
- `Papers.arxiv_2606_06513.exists_legalMerge_to_minimal_chainPartitionOn`,
  `Papers.arxiv_2606_06513.exists_legalMerge_to_minimal_chainPartition`,
  `Papers.arxiv_2606_06513.exists_legalMerge_seq_to_minimal_chainPartition`,
  `Papers.arxiv_2606_06513.exists_legalMerge_to_minimal_of_isPartitionColoring`: structural
  corollary transforming any chain partition into a minimal chain partition of width cardinality.

## Source correspondence

- `main.tex`:
  - `Theorem [Dilworth]` (lines 48–61): `lowerSlice`, `upperSlice`, `upperSubposet`,
    `isChain_lowerSlice_union`, `exists_chainPartitionOn_card_eq_maxAntichainCard`,
    `exists_chainPartitionOn_of_forall_antichain_le`, `dilworth_chainPartition_via_chainMerge`,
    `minChainCover_eq_antichainWidth_via_chainMerge`.
  - `Corollary` (lines 64–72): `IsPartitionColoring.card_le_of_hasDistinctMinimalColors`,
    `exists_legalMerge_to_minimal_chainPartitionOn`,
    `exists_legalMerge_to_minimal_chainPartition`,
    `exists_legalMerge_seq_to_minimal_chainPartition`,
    `exists_legalMerge_to_minimal_of_isPartitionColoring`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_06513

/-! ### General partition colorings and cardinality bound -/

section PartitionColoring

variable {P α : Type*}

/-- A coloring `color : P → α` is induced by a chain partition `𝒞` on `s` if elements of `s` share
a color if and only if they belong to a common chain in `𝒞`. -/
def IsPartitionColoring (P : Type*) {α : Type*} (s : Finset P)
    (𝒞 : Finset (Finset P)) (color : P → α) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → (color x = color y ↔ ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C)

/-- Definitional characterization of `IsPartitionColoring`. -/
theorem isPartitionColoring_def (P : Type*) {α : Type*} (s : Finset P)
    (𝒞 : Finset (Finset P)) (color : P → α) :
    IsPartitionColoring P s 𝒞 color ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → (color x = color y ↔ ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C) :=
  Iff.rfl

@[simp, grind =] lemma isPartitionColoring_iff (P : Type*) {α : Type*} (s : Finset P)
    (𝒞 : Finset (Finset P)) (color : P → α) :
    IsPartitionColoring P s 𝒞 color ↔
      ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → (color x = color y ↔ ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C) :=
  Iff.rfl

/-- The canonical coloring `partitionColor h𝒞` satisfies `IsPartitionColoring`. -/
theorem isPartitionColoring_partitionColor [LE P] {s : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s 𝒞) :
    IsPartitionColoring P s 𝒞 (partitionColor h𝒞) :=
  fun _ hx _ hy ↦ partitionColor_eq_iff h𝒞 hx hy

/-- Restricting a partition coloring to a subset preserves `IsPartitionColoring`. -/
theorem IsPartitionColoring.mono {s t : Finset P} {𝒞 : Finset (Finset P)} {color : P → α}
    (hcol : IsPartitionColoring P s 𝒞 color) (hts : t ⊆ s) :
    IsPartitionColoring P t 𝒞 color :=
  fun _ hx _ hy ↦ hcol (hts hx) (hts hy)

/-- Any coloring satisfying `IsPartitionColoring` on `s` relative to a chain partition is a valid
chain coloring on `s`. -/
theorem IsPartitionColoring.isChainColoring [Preorder P] {s : Finset P} {𝒞 : Finset (Finset P)}
    {color : P → α} (h𝒞 : IsChainPartitionOn P s 𝒞) (hcol : IsPartitionColoring P s 𝒞 color) :
    IsChainColoring P s color := by
  intro x hx y hy heq
  obtain ⟨C, hC, hxC, hyC⟩ := (hcol hx hy).mp heq
  by_cases hxy : x = y
  · exact Or.inl (hxy ▸ le_rfl)
  · exact (h𝒞.1 C hC).2.2 hxC hyC hxy

/-- If `color` is a partition coloring for `𝒞` on `s`, then any chain partition `𝒞'` on `s` whose
minimal elements have pairwise distinct colors under `color` has cardinality at most `𝒞.card`. -/
theorem IsPartitionColoring.card_le_of_hasDistinctMinimalColors [PartialOrder P] {s t : Finset P}
    {𝒞 𝒞' : Finset (Finset P)} {color : P → α} (h𝒞 : IsChainPartitionOn P s 𝒞)
    (hcol : IsPartitionColoring P s 𝒞 color) (hts : t ⊆ s)
    (h𝒞' : IsChainPartitionOn P t 𝒞') (hdist : HasDistinctMinimalColors color 𝒞') :
    𝒞'.card ≤ 𝒞.card := by
  classical
  let f : {D : Finset P // D ∈ 𝒞'} → Finset P := fun D ↦
    partitionColor h𝒞 (chainMin D.1 (h𝒞'.1 D.1 D.2).1 (h𝒞'.1 D.1 D.2).2.2)
  have hf_mem : ∀ D : {D : Finset P // D ∈ 𝒞'}, f D ∈ 𝒞 := fun D ↦
    partitionColor_mem h𝒞
      (hts ((h𝒞'.1 D.1 D.2).2.1 (chainMin_mem D.1 (h𝒞'.1 D.1 D.2).1 (h𝒞'.1 D.1 D.2).2.2)))
  have hf_inj : Function.Injective f := by
    intro D₁ D₂ heq
    by_contra hne
    have hD_ne : D₁.1 ≠ D₂.1 := fun h ↦ hne (Subtype.ext h)
    have h₁ := h𝒞'.1 D₁.1 D₁.2
    have h₂ := h𝒞'.1 D₂.1 D₂.2
    set m₁ := chainMin D₁.1 h₁.1 h₁.2.2
    set m₂ := chainMin D₂.1 h₂.1 h₂.2.2
    have hm₁_s : m₁ ∈ s := hts (h₁.2.1 (chainMin_mem D₁.1 h₁.1 h₁.2.2))
    have hm₂_s : m₂ ∈ s := hts (h₂.2.1 (chainMin_mem D₂.1 h₂.1 h₂.2.2))
    have hcol_eq : color m₁ = color m₂ :=
      (hcol hm₁_s hm₂_s).mpr ((partitionColor_eq_iff h𝒞 hm₁_s hm₂_s).mp heq)
    exact hdist D₁.2 D₂.2 hD_ne
      (isLeast_chainMin D₁.1 h₁.1 h₁.2.2) (isLeast_chainMin D₂.1 h₂.1 h₂.2.2) hcol_eq
  calc 𝒞'.card
      = 𝒞'.attach.card := Finset.card_attach.symm
    _ = (𝒞'.attach.image f).card := (Finset.card_image_of_injective 𝒞'.attach hf_inj).symm
    _ ≤ 𝒞.card := Finset.card_le_card fun C hC ↦ by
        obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hC
        exact hf_mem D

/-- **Local Merge Termination Lemma** on a subset `t ⊆ s` under a partition coloring `color`
induced by `𝒞` on `s`: any chain partition `𝒞'` on `t` transforms via finitely many legal merges
into a chain partition `𝒞''` on `t` with `𝒞''.card ≤ 𝒞'.card`, `𝒞''.card ≤ 𝒞.card`, and
`HasDistinctMinimalColors color 𝒞''`. -/
theorem exists_legalMerge_sequence_of_isPartitionColoring_subset [PartialOrder P]
    {s t : Finset P} {𝒞 : Finset (Finset P)} {color : P → α}
    (h𝒞 : IsChainPartitionOn P s 𝒞) (hcol : IsPartitionColoring P s 𝒞 color)
    (hts : t ⊆ s) (𝒞' : Finset (Finset P)) (h𝒞' : IsChainPartitionOn P t 𝒞') :
    ∃ 𝒞'' : Finset (Finset P),
      CanReachByLegalMerges color t 𝒞' 𝒞'' ∧
      IsChainPartitionOn P t 𝒞'' ∧
      𝒞''.card ≤ 𝒞'.card ∧
      𝒞''.card ≤ 𝒞.card ∧
      HasDistinctMinimalColors color 𝒞'' := by
  obtain ⟨𝒞'', hreach, h𝒞'', hcard, _, hdist⟩ :=
    exists_canReachByLegalMerges_distinctMinimalColors
      ((hcol.isChainColoring h𝒞).mono hts) 𝒞' h𝒞'
  exact ⟨𝒞'', hreach, h𝒞'', hcard,
    hcol.card_le_of_hasDistinctMinimalColors h𝒞 hts h𝒞'' hdist, hdist⟩

/-- **Local Merge Termination Lemma** under an arbitrary partition coloring `color`: any chain
partition `𝒞'` on `s` can be transformed by finitely many legal merges into a chain partition `𝒞''`
on `s` with `𝒞''.card ≤ 𝒞'.card`, `𝒞''.card ≤ 𝒞.card`, and `HasDistinctMinimalColors color 𝒞''`.
-/
theorem exists_legalMerge_sequence_of_isPartitionColoring [PartialOrder P] {s : Finset P}
    {𝒞 : Finset (Finset P)} {color : P → α} (h𝒞 : IsChainPartitionOn P s 𝒞)
    (hcol : IsPartitionColoring P s 𝒞 color) (𝒞' : Finset (Finset P))
    (h𝒞' : IsChainPartitionOn P s 𝒞') :
    ∃ 𝒞'' : Finset (Finset P),
      CanReachByLegalMerges color s 𝒞' 𝒞'' ∧
      IsChainPartitionOn P s 𝒞'' ∧
      𝒞''.card ≤ 𝒞'.card ∧
      𝒞''.card ≤ 𝒞.card ∧
      HasDistinctMinimalColors color 𝒞'' :=
  exists_legalMerge_sequence_of_isPartitionColoring_subset h𝒞 hcol Finset.Subset.rfl 𝒞' h𝒞'

end PartitionColoring

/-! ### Weak duality and maximum antichain cardinality on finite subsets -/

section WeakDualityAndAntichainCard

variable {P : Type*}

/-- Weak duality on a finite subset `s`: if `𝒞` is a chain partition on `s` and `A ⊆ s` is an
antichain, then `A.card ≤ 𝒞.card`. -/
theorem card_le_card_of_isChainPartitionOn [LE P] {s A : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s 𝒞) (hAs : A ⊆ s)
    (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    A.card ≤ 𝒞.card := by
  classical
  let pick : {x : P // x ∈ A} → Finset P := fun x ↦
    (h𝒞.exists_unique_mem x.1 (hAs x.2)).choose
  have hpick_mem : ∀ x : {x : P // x ∈ A}, pick x ∈ 𝒞 :=
    fun x ↦ (h𝒞.exists_unique_mem x.1 (hAs x.2)).choose_spec.1.1
  have hpick_in : ∀ x : {x : P // x ∈ A}, x.1 ∈ pick x :=
    fun x ↦ (h𝒞.exists_unique_mem x.1 (hAs x.2)).choose_spec.1.2
  have hinj : Function.Injective pick := fun x y hxy ↦ by
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hch := (h𝒞.1 (pick x) (hpick_mem x)).2.2
    have hyin : y.1 ∈ pick x := hxy ▸ hpick_in y
    rcases hch (hpick_in x) hyin hne' with hle | hle
    · exact hA x.2 y.2 hne' hle
    · exact hA y.2 x.2 hne'.symm hle
  calc A.card
      = A.attach.card := Finset.card_attach.symm
    _ = (A.attach.image pick).card := (Finset.card_image_of_injective A.attach hinj).symm
    _ ≤ 𝒞.card := Finset.card_le_card fun C hC ↦ by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
        exact hpick_mem x

/-- The maximum cardinality of an antichain contained in a finite subset `s : Finset P`. -/
noncomputable def maxAntichainCard [LE P] (s : Finset P) : ℕ := by
  classical
  exact (s.powerset.filter (fun A : Finset P ↦ IsAntichain (· ≤ ·) (A : Set P))).sup Finset.card

/-- Definitional characterization of `maxAntichainCard`. -/
theorem maxAntichainCard_def [LE P] (s : Finset P) :
    maxAntichainCard s =
      (by
        classical
        exact (s.powerset.filter (fun A : Finset P ↦ IsAntichain (· ≤ ·) (A : Set P))).sup
          Finset.card) :=
  rfl

/-- Every antichain contained in `s` has cardinality at most `maxAntichainCard s`. -/
theorem card_le_maxAntichainCard [LE P] {s A : Finset P} (hAs : A ⊆ s)
    (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    A.card ≤ maxAntichainCard s := by
  classical
  rw [maxAntichainCard_def]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAs, hA⟩)

/-- Every finite subset `s` admits an antichain of cardinality `maxAntichainCard s`. -/
theorem exists_isAntichain_subset_card_eq_maxAntichainCard [LE P] (s : Finset P) :
    ∃ A : Finset P, A ⊆ s ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = maxAntichainCard s := by
  classical
  let 𝒜 := s.powerset.filter (fun A : Finset P ↦ IsAntichain (· ≤ ·) (A : Set P))
  have hne : 𝒜.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset s), by simp⟩⟩
  obtain ⟨A, hA_mem, hA_eq⟩ := Finset.exists_mem_eq_sup 𝒜 hne Finset.card
  obtain ⟨hAs, hA⟩ := Finset.mem_filter.mp hA_mem
  exact ⟨A, Finset.mem_powerset.mp hAs, hA, hA_eq.symm⟩

/-- `maxAntichainCard` is monotone under subset inclusion. -/
theorem maxAntichainCard_mono [LE P] {s₁ s₂ : Finset P} (hsub : s₁ ⊆ s₂) :
    maxAntichainCard s₁ ≤ maxAntichainCard s₂ := by
  obtain ⟨A, hAs₁, hA, hcard⟩ := exists_isAntichain_subset_card_eq_maxAntichainCard s₁
  exact hcard ▸ card_le_maxAntichainCard (hAs₁.trans hsub) hA

/-- For any chain partition `𝒞` on `s`, `maxAntichainCard s ≤ 𝒞.card`. -/
theorem maxAntichainCard_le_card_of_isChainPartitionOn [LE P] {s : Finset P}
    {𝒞 : Finset (Finset P)} (h𝒞 : IsChainPartitionOn P s 𝒞) :
    maxAntichainCard s ≤ 𝒞.card := by
  obtain ⟨A, hAs, hA, hcard⟩ := exists_isAntichain_subset_card_eq_maxAntichainCard s
  exact hcard ▸ card_le_card_of_isChainPartitionOn h𝒞 hAs hA

/-- On a finite partial order `P`, `maxAntichainCard Finset.univ` equals
`Order.antichainWidth P`. -/
theorem maxAntichainCard_univ_eq_antichainWidth [PartialOrder P] [Fintype P] :
    maxAntichainCard (Finset.univ : Finset P) = Order.antichainWidth P := by
  apply le_antisymm
  · obtain ⟨A, -, hA, hcard⟩ :=
      exists_isAntichain_subset_card_eq_maxAntichainCard (Finset.univ : Finset P)
    exact hcard ▸ Order.card_le_antichainWidth hA
  · obtain ⟨A, hA, hcard⟩ := Order.exists_isAntichain_card_eq_antichainWidth P
    exact hcard ▸ card_le_maxAntichainCard (Finset.subset_univ A) hA

end WeakDualityAndAntichainCard

/-! ### Zhang's inductive decomposition relative to a maximal element -/

section InductiveDecomposition

variable {P : Type*} [PartialOrder P]

/-- The lower slice $L_i = \{c \in C \mid c \le e\}$ of a chain `C` relative to `e`. -/
noncomputable def lowerSlice (C : Finset P) (e : P) : Finset P := by
  classical
  exact C.filter (· ≤ e)

/-- Definitional characterization of `lowerSlice`. -/
theorem lowerSlice_def (C : Finset P) (e : P) :
    lowerSlice C e = (by classical exact C.filter (· ≤ e)) :=
  rfl

/-- Membership criterion for `lowerSlice C e`. -/
@[simp] lemma mem_lowerSlice {C : Finset P} {e x : P} :
    x ∈ lowerSlice C e ↔ x ∈ C ∧ x ≤ e := by
  classical
  rw [lowerSlice_def, Finset.mem_filter]

/-- `lowerSlice C e` is a subset of `C`. -/
theorem lowerSlice_subset (C : Finset P) (e : P) : lowerSlice C e ⊆ C :=
  fun _ hx ↦ (mem_lowerSlice.mp hx).1

/-- The upper slice $U_i = \{c \in C \mid c \nle e\}$ of a chain `C` relative to `e`. -/
noncomputable def upperSlice (C : Finset P) (e : P) : Finset P := by
  classical
  exact C.filter (fun c ↦ ¬ c ≤ e)

/-- Definitional characterization of `upperSlice`. -/
theorem upperSlice_def (C : Finset P) (e : P) :
    upperSlice C e = (by classical exact C.filter (fun c ↦ ¬ c ≤ e)) :=
  rfl

/-- Membership criterion for `upperSlice C e`. -/
@[simp] lemma mem_upperSlice {C : Finset P} {e x : P} :
    x ∈ upperSlice C e ↔ x ∈ C ∧ ¬ x ≤ e := by
  classical
  rw [upperSlice_def, Finset.mem_filter]

/-- `upperSlice C e` is a subset of `C`. -/
theorem upperSlice_subset (C : Finset P) (e : P) : upperSlice C e ⊆ C :=
  fun _ hx ↦ (mem_upperSlice.mp hx).1

/-- The upper subposet $U = \{c \in s \mid c \nle e\}$ of `s` relative to `e`. -/
noncomputable def upperSubposet (s : Finset P) (e : P) : Finset P := by
  classical
  exact s.filter (fun c ↦ ¬ c ≤ e)

/-- Definitional characterization of `upperSubposet`. -/
theorem upperSubposet_def (s : Finset P) (e : P) :
    upperSubposet s e = (by classical exact s.filter (fun c ↦ ¬ c ≤ e)) :=
  rfl

/-- Membership criterion for `upperSubposet s e`. -/
@[simp] lemma mem_upperSubposet {s : Finset P} {e x : P} :
    x ∈ upperSubposet s e ↔ x ∈ s ∧ ¬ x ≤ e := by
  classical
  rw [upperSubposet_def, Finset.mem_filter]

/-- `upperSubposet s e` is a subset of `s`. -/
theorem upperSubposet_subset (s : Finset P) (e : P) : upperSubposet s e ⊆ s :=
  fun _ hx ↦ (mem_upperSubposet.mp hx).1

/-- For any chain partition `𝒞` on `s'`, `upperSubposet s' e` equals the union of `upperSlice C e`
over `C ∈ 𝒞`. -/
theorem upperSubposet_eq_biUnion_upperSlice [DecidableEq P] {s' : Finset P}
    {𝒞 : Finset (Finset P)} (h𝒞 : IsChainPartitionOn P s' 𝒞) (e : P) :
    upperSubposet s' e = 𝒞.biUnion (fun C ↦ upperSlice C e) := by
  ext x
  simp only [mem_upperSubposet, Finset.mem_biUnion, mem_upperSlice, h𝒞.mem_iff]
  exact ⟨fun ⟨⟨C, hC, hxC⟩, hnot⟩ ↦ ⟨C, hC, hxC, hnot⟩,
    fun ⟨C, hC, hxC, hnot⟩ ↦ ⟨⟨C, hC, hxC⟩, hnot⟩⟩

/-- If `e` is maximal in `s`, then `e` is incomparable to every element of
`upperSubposet (s.erase e) e`. -/
theorem not_comparable_of_maximal_of_mem_upperSubposet [DecidableEq P] {s : Finset P} {e u : P}
    (he_max : Maximal (· ∈ s) e) (hu : u ∈ upperSubposet (s.erase e) e) :
    ¬ u ≤ e ∧ ¬ e ≤ u := by
  obtain ⟨hu_erase, hu_not⟩ := mem_upperSubposet.mp hu
  obtain ⟨hne, hus⟩ := Finset.mem_erase.mp hu_erase
  refine ⟨hu_not, fun heu ↦ hne (le_antisymm (he_max.le_of_ge hus heu) heu)⟩

/-- Adjoining a maximal element `e` of `s` to any antichain `A ⊆ upperSubposet (s.erase e) e`
produces an antichain in `s` of cardinality `A.card + 1`. -/
theorem isAntichain_insert_of_subset_upperSubposet [DecidableEq P] {s A : Finset P} {e : P}
    (he : e ∈ s) (he_max : Maximal (· ∈ s) e)
    (hAU : A ⊆ upperSubposet (s.erase e) e) (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    insert e A ⊆ s ∧
      IsAntichain (· ≤ ·) ((insert e A : Finset P) : Set P) ∧
      (insert e A).card = A.card + 1 := by
  have he_not_A : e ∉ A := fun heA ↦
    (Finset.mem_erase.mp (mem_upperSubposet.mp (hAU heA)).1).1 rfl
  refine ⟨Finset.insert_subset he (hAU.trans ((upperSubposet_subset _ e).trans
    (Finset.erase_subset e s))), ?_, Finset.card_insert_of_notMem he_not_A⟩
  intro x hx y hy hne hle
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
  rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
  · exact hne rfl
  · exact (not_comparable_of_maximal_of_mem_upperSubposet he_max (hAU hyA)).2 hle
  · exact (not_comparable_of_maximal_of_mem_upperSubposet he_max (hAU hxA)).1 hle
  · exact hA hxA hyA hne hle

/-- Concatenating `lowerSlice C e` below a nonempty chain `D ⊆ upperSubposet s' e` whose minimum
element belongs to `C` yields a nonempty chain. -/
theorem isChain_lowerSlice_union [DecidableEq P] {s' : Finset P} {C D : Finset P} {e : P}
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) (hD_ne : D.Nonempty)
    (hD_ch : IsChain (· ≤ ·) (D : Set P)) (hDU : D ⊆ upperSubposet s' e)
    (hmin_mem : chainMin D hD_ne hD_ch ∈ C) :
    (lowerSlice C e ∪ D).Nonempty ∧
      IsChain (· ≤ ·) ((lowerSlice C e ∪ D : Finset P) : Set P) := by
  set m := chainMin D hD_ne hD_ch
  have hmD : m ∈ D := chainMin_mem D hD_ne hD_ch
  have hm_not : ¬ m ≤ e := (mem_upperSubposet.mp (hDU hmD)).2
  have cmp_cross : ∀ {x y : P}, x ∈ lowerSlice C e → y ∈ D → x ≤ y := by
    intro x y hx hy
    obtain ⟨hxC, hxe⟩ := mem_lowerSlice.mp hx
    have hxm : x ≤ m := by
      by_cases heq : x = m
      · exact heq ▸ le_rfl
      · rcases hC_ch hxC hmin_mem heq with hle | hle
        · exact hle
        · exact absurd (hle.trans hxe) hm_not
    exact hxm.trans (chainMin_le hD_ne hD_ch hy)
  refine ⟨hD_ne.mono Finset.subset_union_right, ?_⟩
  intro x hx y hy hne
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
  rcases hx with hxL | hxD <;> rcases hy with hyL | hyD
  · exact hC_ch (lowerSlice_subset C e hxL) (lowerSlice_subset C e hyL) hne
  · exact Or.inl (cmp_cross hxL hyD)
  · exact Or.inr (cmp_cross hyL hxD)
  · exact hD_ch hxD hyD hne

/-- Appending `e` above `lowerSlice C e` yields a nonempty chain. -/
theorem isChain_insert_lowerSlice [DecidableEq P] (C : Finset P) (e : P)
    (hC_ch : IsChain (· ≤ ·) (C : Set P)) :
    (insert e (lowerSlice C e)).Nonempty ∧
      IsChain (· ≤ ·) ((insert e (lowerSlice C e) : Finset P) : Set P) := by
  refine ⟨Finset.insert_nonempty e _, ?_⟩
  intro x hx y hy hne
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_lowerSlice] at hx hy
  rcases hx with rfl | ⟨hxC, hxe⟩ <;> rcases hy with rfl | ⟨hyC, hye⟩
  · exact absurd rfl hne
  · exact Or.inr hye
  · exact Or.inl hxe
  · exact hC_ch hxC hyC hne

/-- `lowerSlice C e` is disjoint from any subset `D ⊆ upperSubposet s' e`. -/
theorem disjoint_lowerSlice_of_subset_upperSubposet {s' : Finset P} (C : Finset P)
    {D : Finset P} {e : P} (hDU : D ⊆ upperSubposet s' e) :
    Disjoint (lowerSlice C e) D := by
  rw [Finset.disjoint_left]
  intro x hxL hxD
  exact (mem_upperSubposet.mp (hDU hxD)).2 (mem_lowerSlice.mp hxL).2

/-- The chain `C ∈ 𝒞` paired with a chain `D ∈ 𝒰''` via the color of the minimal element of `D`.
-/
noncomputable def partnerChain {s' : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s' 𝒞) (D : Finset P) : Finset P := by
  classical
  exact if hD : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) then
    partitionColor h𝒞 (chainMin D hD.1 hD.2)
  else ∅

/-- Definitional characterization of `partnerChain`. -/
theorem partnerChain_def {s' : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s' 𝒞) (D : Finset P) :
    partnerChain h𝒞 D =
      (by
        classical
        exact if hD : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) then
          partitionColor h𝒞 (chainMin D hD.1 hD.2)
        else ∅) :=
  rfl

/-- Evaluation of `partnerChain` on a nonempty chain `D`. -/
theorem partnerChain_eq {s' : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s' 𝒞) {D : Finset P}
    (hD : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P)) :
    partnerChain h𝒞 D = partitionColor h𝒞 (chainMin D hD.1 hD.2) := by
  classical
  rw [partnerChain_def, dite_eq_left hD]

/-- The concatenated chain `lowerSlice (partnerChain h𝒞 D) e ∪ D` formed by pairing `D ∈ 𝒰''`
with the lower slice of its matching chain in `𝒞`. -/
noncomputable def matchChain {s' : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s' 𝒞) (e : P) (D : Finset P) : Finset P := by
  classical
  exact if hD : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) then
    lowerSlice (partitionColor h𝒞 (chainMin D hD.1 hD.2)) e ∪ D
  else ∅

/-- Definitional characterization of `matchChain`. -/
theorem matchChain_def {s' : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s' 𝒞) (e : P) (D : Finset P) :
    matchChain h𝒞 e D =
      (by
        classical
        exact if hD : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) then
          lowerSlice (partitionColor h𝒞 (chainMin D hD.1 hD.2)) e ∪ D
        else ∅) :=
  rfl

/-- Evaluation of `matchChain` on a nonempty chain `D`. -/
theorem matchChain_eq [DecidableEq P] {s' : Finset P} {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartitionOn P s' 𝒞) (e : P) {D : Finset P}
    (hD : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P)) :
    matchChain h𝒞 e D = lowerSlice (partnerChain h𝒞 D) e ∪ D := by
  classical
  ext x
  simp only [matchChain_def, dite_eq_left hD, partnerChain_eq h𝒞 hD, Finset.mem_union,
    mem_lowerSlice]

private lemma partnerChain_mem_and_injOn {s' : Finset P} {𝒞 𝒰'' : Finset (Finset P)} {e : P}
    (h𝒞 : IsChainPartitionOn P s' 𝒞) (h𝒰'' : IsChainPartitionOn P (upperSubposet s' e) 𝒰'')
    (hdist : HasDistinctMinimalColors (partitionColor h𝒞) 𝒰'') :
    (∀ D ∈ 𝒰'', partnerChain h𝒞 D ∈ 𝒞) ∧
      Set.InjOn (partnerChain h𝒞) (𝒰'' : Set (Finset P)) := by
  refine ⟨fun D hD ↦ ?_, fun D₁ hD₁ D₂ hD₂ heq ↦ ?_⟩
  · have hD_spec : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) :=
      ⟨(h𝒰''.1 D hD).1, (h𝒰''.1 D hD).2.2⟩
    rw [partnerChain_eq h𝒞 hD_spec]
    exact partitionColor_mem h𝒞
      (upperSubposet_subset s' e ((h𝒰''.1 D hD).2.1 (chainMin_mem D hD_spec.1 hD_spec.2)))
  · by_contra hne
    have h₁ : D₁.Nonempty ∧ IsChain (· ≤ ·) (D₁ : Set P) :=
      ⟨(h𝒰''.1 D₁ hD₁).1, (h𝒰''.1 D₁ hD₁).2.2⟩
    have h₂ : D₂.Nonempty ∧ IsChain (· ≤ ·) (D₂ : Set P) :=
      ⟨(h𝒰''.1 D₂ hD₂).1, (h𝒰''.1 D₂ hD₂).2.2⟩
    rw [partnerChain_eq h𝒞 h₁, partnerChain_eq h𝒞 h₂] at heq
    exact hdist hD₁ hD₂ hne (isLeast_chainMin D₁ h₁.1 h₁.2) (isLeast_chainMin D₂ h₂.1 h₂.2) heq

private lemma matchChain_props [DecidableEq P] {s s' : Finset P} {𝒞 𝒰'' : Finset (Finset P)}
    {e : P} (hs'_sub : s' ⊆ s) (he_not_s' : e ∉ s')
    (h𝒞 : IsChainPartitionOn P s' 𝒞) (h𝒰'' : IsChainPartitionOn P (upperSubposet s' e) 𝒰'')
    (hdist : HasDistinctMinimalColors (partitionColor h𝒞) 𝒰'') :
    (∀ D ∈ 𝒰'', (matchChain h𝒞 e D).Nonempty ∧ matchChain h𝒞 e D ⊆ s ∧
        IsChain (· ≤ ·) ((matchChain h𝒞 e D : Finset P) : Set P) ∧
        e ∉ matchChain h𝒞 e D) ∧
      (∀ D₁ ∈ 𝒰'', ∀ D₂ ∈ 𝒰'', D₁ ≠ D₂ →
        Disjoint (matchChain h𝒞 e D₁) (matchChain h𝒞 e D₂)) ∧
      (∀ C ∈ 𝒞, C ∉ 𝒰''.image (partnerChain h𝒞) → ∀ D ∈ 𝒰'',
        Disjoint (lowerSlice C e) (matchChain h𝒞 e D)) := by
  obtain ⟨hpart_mem, hpart_inj⟩ := partnerChain_mem_and_injOn h𝒞 h𝒰'' hdist
  have hmatch_sub_s' : ∀ D ∈ 𝒰'', matchChain h𝒞 e D ⊆ s' := by
    intro D hD
    have hD_spec : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) :=
      ⟨(h𝒰''.1 D hD).1, (h𝒰''.1 D hD).2.2⟩
    rw [matchChain_eq h𝒞 e hD_spec]
    exact Finset.union_subset
      ((lowerSlice_subset _ e).trans (h𝒞.1 (partnerChain h𝒞 D) (hpart_mem D hD)).2.1)
      ((h𝒰''.1 D hD).2.1.trans (upperSubposet_subset s' e))
  refine ⟨fun D hD ↦ ?_, fun D₁ hD₁ D₂ hD₂ hne ↦ ?_, fun C hC hC_not D hD ↦ ?_⟩
  · have hD_spec : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) :=
      ⟨(h𝒰''.1 D hD).1, (h𝒰''.1 D hD).2.2⟩
    have hP_mem := hpart_mem D hD
    have hmin_mem : chainMin D hD_spec.1 hD_spec.2 ∈ partnerChain h𝒞 D := by
      rw [partnerChain_eq h𝒞 hD_spec]
      exact mem_partitionColor_self h𝒞
        (upperSubposet_subset s' e ((h𝒰''.1 D hD).2.1 (chainMin_mem D hD_spec.1 hD_spec.2)))
    have hch := isChain_lowerSlice_union (h𝒞.1 (partnerChain h𝒞 D) hP_mem).2.2
      hD_spec.1 hD_spec.2 (h𝒰''.1 D hD).2.1 hmin_mem
    rw [matchChain_eq h𝒞 e hD_spec]
    exact ⟨hch.1, (matchChain_eq h𝒞 e hD_spec ▸ hmatch_sub_s' D hD).trans hs'_sub,
      hch.2, fun heM ↦ he_not_s' (hmatch_sub_s' D hD (matchChain_eq h𝒞 e hD_spec ▸ heM))⟩
  · have h₁ : D₁.Nonempty ∧ IsChain (· ≤ ·) (D₁ : Set P) :=
      ⟨(h𝒰''.1 D₁ hD₁).1, (h𝒰''.1 D₁ hD₁).2.2⟩
    have h₂ : D₂.Nonempty ∧ IsChain (· ≤ ·) (D₂ : Set P) :=
      ⟨(h𝒰''.1 D₂ hD₂).1, (h𝒰''.1 D₂ hD₂).2.2⟩
    rw [matchChain_eq h𝒞 e h₁, matchChain_eq h𝒞 e h₂]
    have hp_ne : partnerChain h𝒞 D₁ ≠ partnerChain h𝒞 D₂ :=
      fun heq ↦ hne (hpart_inj hD₁ hD₂ heq)
    have hp_disj : Disjoint (lowerSlice (partnerChain h𝒞 D₁) e)
        (lowerSlice (partnerChain h𝒞 D₂) e) :=
      Disjoint.mono (lowerSlice_subset _ e) (lowerSlice_subset _ e)
        (h𝒞.2.1 (hpart_mem D₁ hD₁) (hpart_mem D₂ hD₂) hp_ne)
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨hp_disj, disjoint_lowerSlice_of_subset_upperSubposet _ (h𝒰''.1 D₂ hD₂).2.1⟩,
       Finset.disjoint_union_right.mpr
        ⟨(disjoint_lowerSlice_of_subset_upperSubposet _ (h𝒰''.1 D₁ hD₁).2.1).symm,
         h𝒰''.2.1 hD₁ hD₂ hne⟩⟩
  · have hD_spec : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) :=
      ⟨(h𝒰''.1 D hD).1, (h𝒰''.1 D hD).2.2⟩
    rw [matchChain_eq h𝒞 e hD_spec]
    have hne : C ≠ partnerChain h𝒞 D := fun heq ↦
      hC_not (Finset.mem_image.mpr ⟨D, hD, heq.symm⟩)
    exact Finset.disjoint_union_right.mpr
      ⟨Disjoint.mono (lowerSlice_subset C e) (lowerSlice_subset _ e)
        (h𝒞.2.1 hC (hpart_mem D hD) hne),
       disjoint_lowerSlice_of_subset_upperSubposet C (h𝒰''.1 D hD).2.1⟩

private lemma inductive_step_of_lt [DecidableEq P] {s : Finset P} {𝒞 : Finset (Finset P)}
    {e : P} (he : e ∈ s) (h𝒞 : IsChainPartitionOn P (s.erase e) 𝒞)
    {𝒰'' : Finset (Finset P)} (h𝒰'' : IsChainPartitionOn P (upperSubposet (s.erase e) e) 𝒰'')
    (hdist : HasDistinctMinimalColors (partitionColor h𝒞) 𝒰'')
    (hlt : 𝒰''.card < 𝒞.card) :
    ∃ 𝒞_new : Finset (Finset P), IsChainPartitionOn P s 𝒞_new ∧ 𝒞_new.card ≤ 𝒞.card := by
  let s' := s.erase e
  let P_paired := 𝒰''.image (partnerChain h𝒞)
  obtain ⟨hpart_mem, hpart_inj⟩ := partnerChain_mem_and_injOn h𝒞 h𝒰'' hdist
  have hP_sub : P_paired ⊆ 𝒞 := fun C hC ↦ by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    exact hpart_mem D hD
  have hP_card : P_paired.card = 𝒰''.card :=
    Finset.card_image_of_injOn hpart_inj
  have hunpaired_ne : (𝒞 \ P_paired).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hP_sub, hP_card]
    omega
  obtain ⟨C₀, hC₀_diff⟩ := hunpaired_ne
  obtain ⟨hC₀_mem, hC₀_not⟩ := Finset.mem_sdiff.mp hC₀_diff
  let rest := (𝒞 \ P_paired) \ {C₀}
  let ℱ_match := 𝒰''.image (matchChain h𝒞 e)
  let K₀ := insert e (lowerSlice C₀ e)
  let ℱ_rem := (rest.image (fun C ↦ lowerSlice C e)).filter Finset.Nonempty
  let 𝒞_new := ℱ_match ∪ insert K₀ ℱ_rem
  obtain ⟨hm_mem, hm_disj, hm_disj_unpaired⟩ :=
    matchChain_props (Finset.erase_subset e s) (Finset.notMem_erase e s) h𝒞 h𝒰'' hdist
  have hK₀_spec := isChain_insert_lowerSlice C₀ e (h𝒞.1 C₀ hC₀_mem).2.2
  have hK₀_sub : K₀ ⊆ s := Finset.insert_subset he
    ((lowerSlice_subset C₀ e).trans ((h𝒞.1 C₀ hC₀_mem).2.1.trans (Finset.erase_subset e s)))
  have hdisj_K₀_match : ∀ D ∈ 𝒰'', Disjoint K₀ (matchChain h𝒞 e D) := by
    intro D hD
    rw [Finset.disjoint_insert_left]
    exact ⟨(hm_mem D hD).2.2.2, hm_disj_unpaired C₀ hC₀_mem hC₀_not D hD⟩
  have hdisj_K₀_rem : ∀ C ∈ rest, Disjoint K₀ (lowerSlice C e) := by
    intro C hC
    obtain ⟨hC_diff, hC_ne₀⟩ := Finset.mem_sdiff.mp hC
    obtain ⟨hC_mem, _⟩ := Finset.mem_sdiff.mp hC_diff
    have hne : C₀ ≠ C := fun heq ↦ hC_ne₀ (Finset.mem_singleton.mpr heq.symm)
    rw [Finset.disjoint_insert_left]
    refine ⟨fun heL ↦ Finset.notMem_erase e s
        ((h𝒞.1 C hC_mem).2.1 (lowerSlice_subset C e heL)),
      Disjoint.mono (lowerSlice_subset C₀ e) (lowerSlice_subset C e)
        (h𝒞.2.1 hC₀_mem hC_mem hne)⟩
  refine ⟨𝒞_new, ?_, ?_⟩
  · rw [isChainPartitionOn_iff_biUnion]
    refine ⟨?_, ?_, ?_⟩
    · intro E hE
      rcases Finset.mem_union.mp hE with hE_m | hE_r
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE_m
        exact ⟨(hm_mem D hD).1, (hm_mem D hD).2.1, (hm_mem D hD).2.2.1⟩
      · rcases Finset.mem_insert.mp hE_r with rfl | hE_rem
        · exact ⟨hK₀_spec.1, hK₀_sub, hK₀_spec.2⟩
        · obtain ⟨hE_img, hE_ne⟩ := Finset.mem_filter.mp hE_rem
          obtain ⟨C, hC_rest, rfl⟩ := Finset.mem_image.mp hE_img
          have hC_mem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hC_rest).1).1
          exact ⟨hE_ne,
            (lowerSlice_subset C e).trans ((h𝒞.1 C hC_mem).2.1.trans (Finset.erase_subset e s)),
            (h𝒞.1 C hC_mem).2.2.mono (Finset.coe_subset.mpr (lowerSlice_subset C e))⟩
    · intro E₁ hE₁ E₂ hE₂ hne
      rcases Finset.mem_union.mp hE₁ with hE₁_m | hE₁_r <;>
        rcases Finset.mem_union.mp hE₂ with hE₂_m | hE₂_r
      · obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp hE₁_m
        obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp hE₂_m
        exact hm_disj D₁ hD₁ D₂ hD₂ fun h ↦ hne (h ▸ rfl)
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE₁_m
        rcases Finset.mem_insert.mp hE₂_r with rfl | hE₂_rem
        · exact (hdisj_K₀_match D hD).symm
        · obtain ⟨C, hC_rest, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hE₂_rem).1
          obtain ⟨hC_mem, hC_not⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hC_rest).1
          exact (hm_disj_unpaired C hC_mem hC_not D hD).symm
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE₂_m
        rcases Finset.mem_insert.mp hE₁_r with rfl | hE₁_rem
        · exact hdisj_K₀_match D hD
        · obtain ⟨C, hC_rest, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hE₁_rem).1
          obtain ⟨hC_mem, hC_not⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hC_rest).1
          exact hm_disj_unpaired C hC_mem hC_not D hD
      · rcases Finset.mem_insert.mp hE₁_r with rfl | hE₁_rem <;>
          rcases Finset.mem_insert.mp hE₂_r with rfl | hE₂_rem
        · exact absurd rfl hne
        · obtain ⟨C, hC_rest, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hE₂_rem).1
          exact hdisj_K₀_rem C hC_rest
        · obtain ⟨C, hC_rest, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hE₁_rem).1
          exact (hdisj_K₀_rem C hC_rest).symm
        · obtain ⟨C₁, hC₁_rest, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hE₁_rem).1
          obtain ⟨C₂, hC₂_rest, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hE₂_rem).1
          have hC₁_mem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hC₁_rest).1).1
          have hC₂_mem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hC₂_rest).1).1
          exact Disjoint.mono (lowerSlice_subset C₁ e) (lowerSlice_subset C₂ e)
            (h𝒞.2.1 hC₁_mem hC₂_mem fun h ↦ hne (h ▸ rfl))
    · ext x
      dsimp only [𝒞_new, ℱ_match, ℱ_rem]
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_union, Finset.mem_insert,
        Finset.mem_filter, Finset.mem_image]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨E, hE_m | (rfl | ⟨⟨C, hC_rest, rfl⟩, _⟩), hxE⟩
        · obtain ⟨D, hD, rfl⟩ := hE_m
          exact (hm_mem D hD).2.1 hxE
        · exact hK₀_sub hxE
        · have hC_mem := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hC_rest).1).1
          exact Finset.erase_subset e s ((h𝒞.1 C hC_mem).2.1 (lowerSlice_subset C e hxE))
      · by_cases hxe : x = e
        · subst hxe
          exact ⟨K₀, Or.inr (Or.inl rfl), Finset.mem_insert_self x _⟩
        · have hxs' : x ∈ s' := Finset.mem_erase.mpr ⟨hxe, hx⟩
          by_cases hxle : x ≤ e
          · obtain ⟨C, hC_mem, hxC⟩ := h𝒞.mem_iff.mp hxs'
            have hxL : x ∈ lowerSlice C e := mem_lowerSlice.mpr ⟨hxC, hxle⟩
            by_cases hC_p : C ∈ P_paired
            · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC_p
              have hD_spec : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) :=
                ⟨(h𝒰''.1 D hD).1, (h𝒰''.1 D hD).2.2⟩
              exact ⟨matchChain h𝒞 e D, Or.inl ⟨D, hD, rfl⟩,
                matchChain_eq h𝒞 e hD_spec ▸ Finset.mem_union_left D hxL⟩
            · by_cases hCC₀ : C = C₀
              · subst hCC₀
                exact ⟨K₀, Or.inr (Or.inl rfl), Finset.mem_insert_of_mem hxL⟩
              · have hC_rest : C ∈ rest :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hC_mem, hC_p⟩,
                    Finset.notMem_singleton.mpr hCC₀⟩
                exact ⟨lowerSlice C e, Or.inr (Or.inr ⟨⟨C, hC_rest, rfl⟩, ⟨x, hxL⟩⟩), hxL⟩
          · have hxU : x ∈ upperSubposet s' e := mem_upperSubposet.mpr ⟨hxs', hxle⟩
            obtain ⟨D, hD, hxD⟩ := h𝒰''.mem_iff.mp hxU
            have hD_spec : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) :=
              ⟨(h𝒰''.1 D hD).1, (h𝒰''.1 D hD).2.2⟩
            exact ⟨matchChain h𝒞 e D, Or.inl ⟨D, hD, rfl⟩,
              matchChain_eq h𝒞 e hD_spec ▸ Finset.mem_union_right _ hxD⟩
  · have hrest_card : rest.card = 𝒞.card - 𝒰''.card - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hC₀_diff),
        Finset.card_sdiff_of_subset hP_sub, hP_card, Finset.card_singleton]
    calc 𝒞_new.card
        ≤ ℱ_match.card + (insert K₀ ℱ_rem).card := Finset.card_union_le _ _
      _ ≤ 𝒰''.card + (1 + ℱ_rem.card) :=
          Nat.add_le_add Finset.card_image_le
            ((Finset.card_insert_le K₀ ℱ_rem).trans (by omega))
      _ ≤ 𝒰''.card + (1 + rest.card) :=
          Nat.add_le_add_left (Nat.add_le_add_left
            ((Finset.card_filter_le _ _).trans Finset.card_image_le) 1) _
      _ = 𝒞.card := by rw [hrest_card]; omega

private lemma inductive_step_of_eq [DecidableEq P] {s : Finset P} {𝒞 : Finset (Finset P)}
    {e : P} (he : e ∈ s) (he_max : Maximal (· ∈ s) e) (h𝒞 : IsChainPartitionOn P (s.erase e) 𝒞)
    {𝒰'' : Finset (Finset P)} (h𝒰'' : IsChainPartitionOn P (upperSubposet (s.erase e) e) 𝒰'')
    (hdist : HasDistinctMinimalColors (partitionColor h𝒞) 𝒰'')
    (heq : 𝒰''.card = 𝒞.card)
    (hU_eq : maxAntichainCard (upperSubposet (s.erase e) e) = 𝒞.card) :
    ∃ 𝒞_new : Finset (Finset P),
      IsChainPartitionOn P s 𝒞_new ∧
      𝒞_new.card ≤ 𝒞.card + 1 ∧
      𝒞.card + 1 ≤ maxAntichainCard s := by
  let s' := s.erase e
  let U := upperSubposet s' e
  let P_paired := 𝒰''.image (partnerChain h𝒞)
  obtain ⟨hpart_mem, hpart_inj⟩ := partnerChain_mem_and_injOn h𝒞 h𝒰'' hdist
  have hP_sub : P_paired ⊆ 𝒞 := fun C hC ↦ by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    exact hpart_mem D hD
  have hP_eq : P_paired = 𝒞 :=
    Finset.eq_of_subset_of_card_le hP_sub
      (by rw [Finset.card_image_of_injOn hpart_inj, heq])
  obtain ⟨hm_mem, hm_disj, _⟩ :=
    matchChain_props (Finset.erase_subset e s) (Finset.notMem_erase e s) h𝒞 h𝒰'' hdist
  let ℱ_match := 𝒰''.image (matchChain h𝒞 e)
  let 𝒞_new := insert ({e} : Finset P) ℱ_match
  have hdisj_sing : ∀ D ∈ 𝒰'', Disjoint ({e} : Finset P) (matchChain h𝒞 e D) := fun D hD ↦
    Finset.disjoint_singleton_left.mpr (hm_mem D hD).2.2.2
  have hpart_new : IsChainPartitionOn P s 𝒞_new := by
    rw [isChainPartitionOn_iff_biUnion]
    refine ⟨?_, ?_, ?_⟩
    · intro E hE
      rcases Finset.mem_insert.mp hE with rfl | hE_m
      · exact ⟨Finset.singleton_nonempty e, Finset.singleton_subset_iff.mpr he, by simp⟩
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE_m
        exact ⟨(hm_mem D hD).1, (hm_mem D hD).2.1, (hm_mem D hD).2.2.1⟩
    · intro E₁ hE₁ E₂ hE₂ hne
      rcases Finset.mem_insert.mp hE₁ with rfl | hE₁_m <;>
        rcases Finset.mem_insert.mp hE₂ with rfl | hE₂_m
      · exact absurd rfl hne
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE₂_m
        exact hdisj_sing D hD
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hE₁_m
        exact (hdisj_sing D hD).symm
      · obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp hE₁_m
        obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp hE₂_m
        exact hm_disj D₁ hD₁ D₂ hD₂ fun h ↦ hne (h ▸ rfl)
    · ext x
      dsimp only [𝒞_new, ℱ_match]
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_image]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨E, rfl | ⟨D, hD, rfl⟩, hxE⟩
        · exact (Finset.mem_singleton.mp hxE) ▸ he
        · exact (hm_mem D hD).2.1 hxE
      · by_cases hxe : x = e
        · subst hxe
          exact ⟨{x}, Or.inl rfl, Finset.mem_singleton_self x⟩
        · have hxs' : x ∈ s' := Finset.mem_erase.mpr ⟨hxe, hx⟩
          by_cases hxle : x ≤ e
          · obtain ⟨C, hC_mem, hxC⟩ := h𝒞.mem_iff.mp hxs'
            have hC_p : C ∈ P_paired := hP_eq ▸ hC_mem
            obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC_p
            have hD_spec : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) :=
              ⟨(h𝒰''.1 D hD).1, (h𝒰''.1 D hD).2.2⟩
            exact ⟨matchChain h𝒞 e D, Or.inr ⟨D, hD, rfl⟩,
              matchChain_eq h𝒞 e hD_spec ▸
                Finset.mem_union_left D (mem_lowerSlice.mpr ⟨hxC, hxle⟩)⟩
          · have hxU : x ∈ U := mem_upperSubposet.mpr ⟨hxs', hxle⟩
            obtain ⟨D, hD, hxD⟩ := h𝒰''.mem_iff.mp hxU
            have hD_spec : D.Nonempty ∧ IsChain (· ≤ ·) (D : Set P) :=
              ⟨(h𝒰''.1 D hD).1, (h𝒰''.1 D hD).2.2⟩
            exact ⟨matchChain h𝒞 e D, Or.inr ⟨D, hD, rfl⟩,
              matchChain_eq h𝒞 e hD_spec ▸ Finset.mem_union_right _ hxD⟩
  obtain ⟨A_U, hA_U_sub, hA_U_anti, hA_U_card⟩ :=
    exists_isAntichain_subset_card_eq_maxAntichainCard U
  have hA_U_eq : A_U.card = 𝒞.card := hA_U_card.trans hU_eq
  obtain ⟨hins_sub, hins_anti, hins_card⟩ :=
    isAntichain_insert_of_subset_upperSubposet he he_max hA_U_sub hA_U_anti
  refine ⟨𝒞_new, hpart_new, ?_, ?_⟩
  · calc 𝒞_new.card
        ≤ 1 + ℱ_match.card := (Finset.card_insert_le _ _).trans (by omega)
      _ ≤ 1 + 𝒰''.card := Nat.add_le_add_left Finset.card_image_le 1
      _ = 𝒞.card + 1 := by rw [heq, Nat.add_comm]
  · calc 𝒞.card + 1
        = (insert e A_U).card := by rw [hins_card, hA_U_eq]
      _ ≤ maxAntichainCard s := card_le_maxAntichainCard hins_sub hins_anti

end InductiveDecomposition

/-! ### Dilworth's theorem via local chain merges -/

section DilworthViaChainMerge

variable {P : Type*} [PartialOrder P]

/-- **Dilworth's Theorem** (finite-subset form, proved via Tao Zhang's local chain-merge induction):
every finite subset `s` of a partially ordered set admits a chain partition whose cardinality equals
`maxAntichainCard s`. -/
theorem exists_chainPartitionOn_card_eq_maxAntichainCard (s : Finset P) :
    ∃ 𝒞 : Finset (Finset P), IsChainPartitionOn P s 𝒞 ∧ 𝒞.card = maxAntichainCard s := by
  classical
  suffices h : ∀ n : ℕ, ∀ t : Finset P, t.card = n →
      ∃ 𝒞 : Finset (Finset P), IsChainPartitionOn P t 𝒞 ∧ 𝒞.card ≤ maxAntichainCard t by
    obtain ⟨𝒞, h𝒞, hle⟩ := h s.card s rfl
    exact ⟨𝒞, h𝒞, le_antisymm hle (maxAntichainCard_le_card_of_isChainPartitionOn h𝒞)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hn
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · refine ⟨∅, ?_, Nat.zero_le _⟩
      rw [isChainPartitionOn_iff_biUnion]
      exact ⟨by simp, by simp, by simp⟩
    · obtain ⟨e, he_max⟩ := s.finite_toSet.exists_maximal (Finset.coe_nonempty.mpr hs_ne)
      have he : e ∈ s := he_max.prop
      set s' := s.erase e
      have hs'_lt : s'.card < n := hn ▸ Finset.card_erase_lt_of_mem he
      obtain ⟨𝒞, h𝒞, h𝒞_le⟩ := ih s'.card hs'_lt s' rfl
      have h𝒞_eq : 𝒞.card = maxAntichainCard s' :=
        le_antisymm h𝒞_le (maxAntichainCard_le_card_of_isChainPartitionOn h𝒞)
      set U := upperSubposet s' e
      have hU_lt : U.card < n :=
        lt_of_le_of_lt (Finset.card_le_card (upperSubposet_subset s' e)) hs'_lt
      obtain ⟨𝒰', h𝒰', h𝒰'_le⟩ := ih U.card hU_lt U rfl
      have hU_max_le : maxAntichainCard U ≤ maxAntichainCard s' :=
        maxAntichainCard_mono (upperSubposet_subset s' e)
      obtain ⟨𝒰'', _, h𝒰'', h𝒰''_le, _, hdist⟩ :=
        exists_legalMerge_sequence_of_isPartitionColoring_subset h𝒞
          (isPartitionColoring_partitionColor h𝒞) (upperSubposet_subset s' e) 𝒰' h𝒰'
      have h𝒰''_le_𝒞 : 𝒰''.card ≤ 𝒞.card :=
        h𝒰''_le.trans (h𝒰'_le.trans (hU_max_le.trans h𝒞_eq.symm.le))
      rcases lt_or_eq_of_le h𝒰''_le_𝒞 with hlt | heq
      · obtain ⟨𝒞_new, h𝒞_new, hcard_new⟩ :=
          inductive_step_of_lt he h𝒞 h𝒰'' hdist hlt
        exact ⟨𝒞_new, h𝒞_new,
          hcard_new.trans (h𝒞_eq.le.trans (maxAntichainCard_mono (Finset.erase_subset e s)))⟩
      · have hU_eq : maxAntichainCard U = 𝒞.card :=
          le_antisymm (hU_max_le.trans h𝒞_eq.symm.le) (heq ▸ h𝒰''_le.trans h𝒰'_le)
        obtain ⟨𝒞_new, h𝒞_new, hcard_new, hmax_ge⟩ :=
          inductive_step_of_eq he he_max h𝒞 h𝒰'' hdist heq hU_eq
        exact ⟨𝒞_new, h𝒞_new, hcard_new.trans hmax_ge⟩

/-- **Dilworth's Theorem** (bounded-antichain subset form): if every antichain `A ⊆ s` has
cardinality at most `w`, then `s` admits a chain partition of cardinality at most `w`. -/
theorem exists_chainPartitionOn_of_forall_antichain_le (s : Finset P) {w : ℕ}
    (hw : ∀ A : Finset P, A ⊆ s → IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w) :
    ∃ 𝒞 : Finset (Finset P), IsChainPartitionOn P s 𝒞 ∧ 𝒞.card ≤ w := by
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_chainPartitionOn_card_eq_maxAntichainCard s
  obtain ⟨A, hAs, hA, hA_card⟩ := exists_isAntichain_subset_card_eq_maxAntichainCard s
  exact ⟨𝒞, h𝒞, hcard.le.trans (hA_card ▸ hw A hAs hA)⟩

variable (P) in
/-- **Dilworth's Theorem** on a finite partial order (proved via local chain merges): `P` admits a
chain partition of cardinality equal to `Order.antichainWidth P`. -/
theorem dilworth_chainPartition_via_chainMerge [Fintype P] :
    ∃ 𝒞 : Finset (Finset P), Order.IsChainPartition P 𝒞 ∧ 𝒞.card = Order.antichainWidth P := by
  obtain ⟨𝒞, h𝒞, hcard⟩ :=
    exists_chainPartitionOn_card_eq_maxAntichainCard (Finset.univ : Finset P)
  exact ⟨𝒞, h𝒞.toOrderIsChainPartition, hcard.trans maxAntichainCard_univ_eq_antichainWidth⟩

variable (P) in
/-- **Dilworth's Min--Max Theorem** on a finite partial order (proved via local chain merges): the
minimum cardinality of a chain cover of `P` equals `Order.antichainWidth P`. -/
theorem minChainCover_eq_antichainWidth_via_chainMerge [Fintype P] :
    Order.minChainCover P = Order.antichainWidth P := by
  obtain ⟨𝒞, h𝒞, hcard⟩ := dilworth_chainPartition_via_chainMerge P
  refine le_antisymm ?_ (Order.antichainWidth_le_minChainCover P)
  rw [← hcard]
  exact (Order.minChainCover_le_iff P 𝒞.card).mpr ⟨𝒞, le_rfl, h𝒞.isChainCover⟩

end DilworthViaChainMerge

/-! ### Structural corollary: reaching a minimal chain decomposition via legal merges -/

section StructuralCorollary

variable {P : Type*} [PartialOrder P]

/-- **Structural Corollary** (finite-subset form): on any finite subset `s` of a partially ordered
set, there exists a minimal chain partition `𝒞` on `s` (`𝒞.card = maxAntichainCard s`) such that
under its induced coloring scheme, every chain partition `𝒞'` on `s` transforms via finitely many
legal merges into a chain partition `𝒞''` on `s` of cardinality `maxAntichainCard s`. -/
theorem exists_legalMerge_to_minimal_chainPartitionOn (s : Finset P) :
    ∃ (𝒞 : Finset (Finset P)) (h𝒞 : IsChainPartitionOn P s 𝒞),
      𝒞.card = maxAntichainCard s ∧
      ∀ 𝒞' : Finset (Finset P), IsChainPartitionOn P s 𝒞' →
        ∃ 𝒞'' : Finset (Finset P),
          CanReachByLegalMerges (partitionColor h𝒞) s 𝒞' 𝒞'' ∧
          IsChainPartitionOn P s 𝒞'' ∧
          𝒞''.card = maxAntichainCard s ∧
          HasDistinctMinimalColors (partitionColor h𝒞) 𝒞'' := by
  obtain ⟨𝒞, h𝒞, hcard⟩ := exists_chainPartitionOn_card_eq_maxAntichainCard s
  refine ⟨𝒞, h𝒞, hcard, fun 𝒞' h𝒞' ↦ ?_⟩
  obtain ⟨𝒞'', hreach, h𝒞'', _, hle_𝒞, hdist⟩ :=
    exists_legalMerge_sequence_of_isPartitionColoring h𝒞
      (isPartitionColoring_partitionColor h𝒞) 𝒞' h𝒞'
  exact ⟨𝒞'', hreach, h𝒞'',
    le_antisymm (hle_𝒞.trans hcard.le) (maxAntichainCard_le_card_of_isChainPartitionOn h𝒞''),
    hdist⟩

variable (P) in
/-- **Structural Corollary** (global finite poset form): on any finite partial order `P`, there
exists a minimal chain partition `𝒞` (`𝒞.card = Order.minChainCover P = Order.antichainWidth P`)
such that under its induced coloring scheme, every chain partition `𝒞'` of `P` can be transformed
into a minimal chain partition `𝒞''` after finitely many legal merges, with `𝒞''.card` equal to
both `Order.minChainCover P` and `Order.antichainWidth P`. -/
theorem exists_legalMerge_to_minimal_chainPartition [Fintype P] :
    ∃ (𝒞 : Finset (Finset P)) (h𝒞 : Order.IsChainPartition P 𝒞),
      𝒞.card = Order.minChainCover P ∧
      𝒞.card = Order.antichainWidth P ∧
      ∀ 𝒞' : Finset (Finset P), Order.IsChainPartition P 𝒞' →
        ∃ 𝒞'' : Finset (Finset P),
          CanReachByLegalMerges
            (partitionColor (Order.IsChainPartition.toIsChainPartitionOn h𝒞)) Finset.univ 𝒞' 𝒞'' ∧
          Order.IsChainPartition P 𝒞'' ∧
          𝒞''.card = Order.minChainCover P ∧
          𝒞''.card = Order.antichainWidth P ∧
          HasDistinctMinimalColors
            (partitionColor (Order.IsChainPartition.toIsChainPartitionOn h𝒞)) 𝒞'' := by
  obtain ⟨𝒞, h𝒞, hcard⟩ := dilworth_chainPartition_via_chainMerge P
  have hmin : Order.minChainCover P = Order.antichainWidth P :=
    minChainCover_eq_antichainWidth_via_chainMerge P
  refine ⟨𝒞, h𝒞, hcard.trans hmin.symm, hcard, fun 𝒞' h𝒞' ↦ ?_⟩
  set h𝒞_on := Order.IsChainPartition.toIsChainPartitionOn h𝒞
  obtain ⟨𝒞'', hreach, h𝒞''_on, _, hle_𝒞, hdist⟩ :=
    exists_legalMerge_sequence_of_isPartitionColoring h𝒞_on
      (isPartitionColoring_partitionColor h𝒞_on) 𝒞'
      (Order.IsChainPartition.toIsChainPartitionOn h𝒞')
  have h𝒞'' := h𝒞''_on.toOrderIsChainPartition
  have hcard'' : 𝒞''.card = Order.antichainWidth P :=
    le_antisymm (hle_𝒞.trans hcard.le)
      (Order.antichainWidth_le_card_of_isChainCover h𝒞''.isChainCover)
  exact ⟨𝒞'', hreach, h𝒞'', hcard''.trans hmin.symm, hcard'', hdist⟩

variable (P) in
/-- Explicit finite-sequence form of the **Structural Corollary**: for any chain partition `𝒞'` of a
finite partial order `P`, there exists a finite sequence `seq 0, seq 1, ..., seq n` of legal merges
starting at `𝒞'` and ending at a minimal chain partition `seq ⟨n, _⟩` of cardinality
`Order.antichainWidth P`. -/
theorem exists_legalMerge_seq_to_minimal_chainPartition [Fintype P] :
    ∃ (𝒞 : Finset (Finset P)) (h𝒞 : Order.IsChainPartition P 𝒞),
      𝒞.card = Order.antichainWidth P ∧
      ∀ 𝒞' : Finset (Finset P), Order.IsChainPartition P 𝒞' →
        ∃ (n : ℕ) (seq : Fin (n + 1) → Finset (Finset P)),
          seq 0 = 𝒞' ∧
          Order.IsChainPartition P (seq ⟨n, Nat.lt_succ_self n⟩) ∧
          (seq ⟨n, Nat.lt_succ_self n⟩).card = Order.minChainCover P ∧
          (seq ⟨n, Nat.lt_succ_self n⟩).card = Order.antichainWidth P ∧
          ∀ i : Fin n,
            IsLegalMerge
              (partitionColor (Order.IsChainPartition.toIsChainPartitionOn h𝒞)) Finset.univ
              (seq i.castSucc) (seq i.succ) := by
  obtain ⟨𝒞, h𝒞, _, hcard, hforall⟩ := exists_legalMerge_to_minimal_chainPartition P
  refine ⟨𝒞, h𝒞, hcard, fun 𝒞' h𝒞' ↦ ?_⟩
  obtain ⟨𝒞'', hreach, h𝒞'', hmin_eq, hwidth_eq, _⟩ := hforall 𝒞' h𝒞'
  obtain ⟨n, seq, h0, hlast, hseq⟩ :=
    (canReachByLegalMerges_iff_exists_seq _ Finset.univ 𝒞' 𝒞'').mp hreach
  exact ⟨n, seq, h0, hlast ▸ h𝒞'', hlast ▸ hmin_eq, hlast ▸ hwidth_eq, hseq⟩

/-- **Structural Corollary** under an arbitrary coloring scheme `color : P → α` induced by a
minimal chain partition `𝒞` of `P` (for example, `color : P → Fin w`): every chain partition `𝒞'` of
`P` transforms via finitely many legal merges under `color` into a minimal chain partition `𝒞''` of
`P` with `𝒞''.card = Order.minChainCover P = Order.antichainWidth P`. -/
theorem exists_legalMerge_to_minimal_of_isPartitionColoring [Fintype P] {α : Type*}
    {𝒞 : Finset (Finset P)} {color : P → α} (h𝒞 : Order.IsChainPartition P 𝒞)
    (h𝒞_min : 𝒞.card = Order.antichainWidth P)
    (hcol : IsPartitionColoring P Finset.univ 𝒞 color)
    (𝒞' : Finset (Finset P)) (h𝒞' : Order.IsChainPartition P 𝒞') :
    ∃ 𝒞'' : Finset (Finset P),
      CanReachByLegalMerges color Finset.univ 𝒞' 𝒞'' ∧
      Order.IsChainPartition P 𝒞'' ∧
      𝒞''.card = Order.minChainCover P ∧
      𝒞''.card = Order.antichainWidth P ∧
      HasDistinctMinimalColors color 𝒞'' := by
  obtain ⟨𝒞'', hreach, h𝒞''_on, _, hle_𝒞, hdist⟩ :=
    exists_legalMerge_sequence_of_isPartitionColoring
      (Order.IsChainPartition.toIsChainPartitionOn h𝒞) hcol 𝒞'
      (Order.IsChainPartition.toIsChainPartitionOn h𝒞')
  have h𝒞'' := h𝒞''_on.toOrderIsChainPartition
  have hcard'' : 𝒞''.card = Order.antichainWidth P :=
    le_antisymm (hle_𝒞.trans h𝒞_min.le)
      (Order.antichainWidth_le_card_of_isChainCover h𝒞''.isChainCover)
  have hmin : Order.minChainCover P = Order.antichainWidth P :=
    minChainCover_eq_antichainWidth_via_chainMerge P
  exact ⟨𝒞'', hreach, h𝒞'', hcard''.trans hmin.symm, hcard'', hdist⟩

end StructuralCorollary

/-! ### Non-vacuity witnesses on non-chain posets -/

section NonVacuityWitnesses

/-- Explicit `Fin 2`-valued coloring on the Boolean square `Bool × Bool`, coloring `(false, false)`
and `(true, false)` with `0`, and `(false, true)` and `(true, true)` with `1`. -/
def boolSquareColor : Bool × Bool → Fin 2
  | (_, false) => 0
  | (_, true) => 1

/-- Minimal 2-chain partition of `Bool × Bool`. -/
def boolSquareMinChains : Finset (Finset (Bool × Bool)) :=
  {{(false, false), (true, false)}, {(false, true), (true, true)}}

/-- Non-minimal 3-chain partition of `Bool × Bool` with two chains sharing minimal color `0`. -/
def boolSquareInitChains : Finset (Finset (Bool × Bool)) :=
  {{(false, false)}, {(true, false), (true, true)}, {(false, true)}}

private lemma isChainPartition_boolSquareMinChains :
    Order.IsChainPartition (Bool × Bool) boolSquareMinChains := by
  rw [Order.isChainPartition_iff, boolSquareMinChains]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · refine ⟨⟨(false, false), by decide⟩, fun x hx y hy _ ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    · rw [Finset.mem_singleton.mp hC']
      refine ⟨⟨(false, true), by decide⟩, fun x hx y hy _ ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_insert.mp hC₁ with rfl | hC₁' <;>
      rcases Finset.mem_insert.mp hC₂ with rfl | hC₂'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hC₂']; decide
    · rw [Finset.mem_singleton.mp hC₁']; decide
    · rw [Finset.mem_singleton.mp hC₁', Finset.mem_singleton.mp hC₂'] at hne
      exact absurd rfl hne
  · intro ⟨a, b⟩
    cases a <;> cases b
    · exact ⟨{(false, false), (true, false)}, by decide, by decide⟩
    · exact ⟨{(false, true), (true, true)}, by decide, by decide⟩
    · exact ⟨{(false, false), (true, false)}, by decide, by decide⟩
    · exact ⟨{(false, true), (true, true)}, by decide, by decide⟩

private lemma isChainPartition_boolSquareInitChains :
    Order.IsChainPartition (Bool × Bool) boolSquareInitChains := by
  rw [Order.isChainPartition_iff, boolSquareInitChains]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · refine ⟨⟨(false, false), by decide⟩, fun x hx y hy hne ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hne
    · rcases Finset.mem_insert.mp hC' with rfl | hC''
      · refine ⟨⟨(true, false), by decide⟩, fun x hx y hy _ ↦ ?_⟩
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
      · rw [Finset.mem_singleton.mp hC'']
        refine ⟨⟨(false, true), by decide⟩, fun x hx y hy hne ↦ ?_⟩
        simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hne
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_insert.mp hC₁ with rfl | hC₁' <;>
      rcases Finset.mem_insert.mp hC₂ with rfl | hC₂'
    · exact absurd rfl hne
    · rcases Finset.mem_insert.mp hC₂' with rfl | hC₂''
      · decide
      · rw [Finset.mem_singleton.mp hC₂'']; decide
    · rcases Finset.mem_insert.mp hC₁' with rfl | hC₁''
      · decide
      · rw [Finset.mem_singleton.mp hC₁'']; decide
    · rcases Finset.mem_insert.mp hC₁' with rfl | hC₁'' <;>
        rcases Finset.mem_insert.mp hC₂' with rfl | hC₂''
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp hC₂'']; decide
      · rw [Finset.mem_singleton.mp hC₁'']; decide
      · rw [Finset.mem_singleton.mp hC₁'', Finset.mem_singleton.mp hC₂''] at hne
        exact absurd rfl hne
  · intro ⟨a, b⟩
    cases a <;> cases b
    · exact ⟨{(false, false)}, by decide, by decide⟩
    · exact ⟨{(false, true)}, by decide, by decide⟩
    · exact ⟨{(true, false), (true, true)}, by decide, by decide⟩
    · exact ⟨{(true, false), (true, true)}, by decide, by decide⟩

private lemma isPartitionColoring_boolSquare :
    IsPartitionColoring (Bool × Bool) Finset.univ boolSquareMinChains boolSquareColor := by
  intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [boolSquareColor, boolSquareMinChains]

/-- Non-vacuity witness for the Structural Corollary on the 4-element Boolean square
`Bool × Bool` (a poset of width `2` that is not a chain): starting from the 3-chain partition
`boolSquareInitChains` and the 2-color scheme `boolSquareColor`, a finite sequence of legal merges
produces a minimal 2-chain partition `𝒞''` with `𝒞''.card = Order.minChainCover (Bool × Bool) =
Order.antichainWidth (Bool × Bool) = 2`. -/
theorem exists_legalMerge_to_minimal_boolSquare :
    ∃ 𝒞'' : Finset (Finset (Bool × Bool)),
      CanReachByLegalMerges boolSquareColor Finset.univ boolSquareInitChains 𝒞'' ∧
      Order.IsChainPartition (Bool × Bool) 𝒞'' ∧
      𝒞''.card = 2 ∧
      HasDistinctMinimalColors boolSquareColor 𝒞'' := by
  have hmin : boolSquareMinChains.card = Order.antichainWidth (Bool × Bool) := by
    rw [Order.antichainWidth_bool_prod]
    decide
  obtain ⟨𝒞'', hreach, hpart, _, hwidth, hdist⟩ :=
    exists_legalMerge_to_minimal_of_isPartitionColoring isChainPartition_boolSquareMinChains hmin
      isPartitionColoring_boolSquare boolSquareInitChains isChainPartition_boolSquareInitChains
  rw [Order.antichainWidth_bool_prod] at hwidth
  exact ⟨𝒞'', hreach, hpart, hwidth, hdist⟩

/-- Post-merge minimal 2-chain partition of `Bool × Bool` obtained by merging `{(false, false)}`
into `{(true, false), (true, true)}`. -/
def boolSquareMergedChains : Finset (Finset (Bool × Bool)) :=
  {{(false, false), (true, false), (true, true)}, {(false, true)}}

/-- Concrete 1-step legal-merge witness on `Bool × Bool`: merging the monochromatic bottom segment
`{(false, false)}` of `{(false, false)}` into `{(true, false), (true, true)}` (whose own
monochromatic bottom segment is `{(true, false)}`, strictly above `(false, false)`) yields the
minimal 2-chain partition `boolSquareMergedChains`. -/
theorem isLegalMerge_boolSquare_step :
    IsLegalMerge boolSquareColor Finset.univ boolSquareInitChains boolSquareMergedChains := by
  have hD₁_mem : ({(false, false)} : Finset (Bool × Bool)) ∈ boolSquareInitChains := by decide
  have hD₂_mem : ({(true, false), (true, true)} : Finset (Bool × Bool)) ∈
      boolSquareInitChains := by
    decide
  have h₁ : ({(false, false)} : Finset (Bool × Bool)).Nonempty ∧
      IsChain (· ≤ ·) (({(false, false)} : Finset (Bool × Bool)) : Set (Bool × Bool)) :=
    ⟨⟨(false, false), by decide⟩, by simp⟩
  have h₂ : ({(true, false), (true, true)} : Finset (Bool × Bool)).Nonempty ∧
      IsChain (· ≤ ·)
        (({(true, false), (true, true)} : Finset (Bool × Bool)) : Set (Bool × Bool)) := by
    refine ⟨⟨(true, false), by decide⟩, fun x hx y hy _ ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have hm₁ : chainMin ({(false, false)} : Finset (Bool × Bool)) h₁.1 h₁.2 = (false, false) :=
    (eq_chainMin_of_isLeast h₁.1 h₁.2 ⟨by decide, fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_singleton] at hx; rw [hx]⟩).symm
  have hm₂ : chainMin ({(true, false), (true, true)} : Finset (Bool × Bool)) h₂.1 h₂.2 =
      (true, false) := by
    symm
    refine eq_chainMin_of_isLeast h₂.1 h₂.2 ⟨by decide, fun x hx ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> decide
  have hB₁_eq : bottomSegment boolSquareColor {(false, false)} = {(false, false)} := by
    ext x
    rw [mem_bottomSegment_iff boolSquareColor h₁.1 h₁.2, hm₁]
    simp only [Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun y hy _ ↦ by rw [hy]⟩⟩
  have hB₂_eq : bottomSegment boolSquareColor {(true, false), (true, true)} =
      {(true, false)} := by
    ext x
    rw [mem_bottomSegment_iff boolSquareColor h₂.1 h₂.2, hm₂]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd (h (true, true) (by decide) le_rfl) (by decide)
    · rintro rfl
      refine ⟨Or.inl rfl, fun y hy hyx ↦ ?_⟩
      rcases hy with rfl | rfl
      · rfl
      · exact absurd hyx (by decide)
  have hB₁_spec : (bottomSegment boolSquareColor {(false, false)}).Nonempty ∧
      IsChain (· ≤ ·) ((bottomSegment boolSquareColor {(false, false)} : Finset (Bool × Bool)) :
        Set (Bool × Bool)) :=
    ⟨bottomSegment_nonempty boolSquareColor h₁.1, isChain_bottomSegment boolSquareColor h₁.2⟩
  have hB₂_spec : (bottomSegment boolSquareColor {(true, false), (true, true)}).Nonempty ∧
      IsChain (· ≤ ·)
        ((bottomSegment boolSquareColor {(true, false), (true, true)} : Finset (Bool × Bool)) :
          Set (Bool × Bool)) :=
    ⟨bottomSegment_nonempty boolSquareColor h₂.1, isChain_bottomSegment boolSquareColor h₂.2⟩
  have hM₁ : chainMax (bottomSegment boolSquareColor {(false, false)}) hB₁_spec.1 hB₁_spec.2 =
      (false, false) := by
    symm
    refine eq_chainMax_of_isGreatest hB₁_spec.1 hB₁_spec.2 ⟨?_, fun x hx ↦ ?_⟩
    · rw [Finset.mem_coe, hB₁_eq]
      exact Finset.mem_singleton_self _
    · rw [Finset.mem_coe, hB₁_eq, Finset.mem_singleton] at hx
      rw [hx]
  have hM₂ : chainMax (bottomSegment boolSquareColor {(true, false), (true, true)})
      hB₂_spec.1 hB₂_spec.2 = (true, false) := by
    symm
    refine eq_chainMax_of_isGreatest hB₂_spec.1 hB₂_spec.2 ⟨?_, fun x hx ↦ ?_⟩
    · rw [Finset.mem_coe, hB₂_eq]
      exact Finset.mem_singleton_self _
    · rw [Finset.mem_coe, hB₂_eq, Finset.mem_singleton] at hx
      rw [hx]
  refine ⟨(isPartitionColoring_boolSquare.isChainColoring
      (Order.IsChainPartition.toIsChainPartitionOn
        isChainPartition_boolSquareMinChains)).mono (Finset.subset_univ _),
    Order.IsChainPartition.toIsChainPartitionOn isChainPartition_boolSquareInitChains,
    {(false, false)}, hD₁_mem, {(true, false), (true, true)}, hD₂_mem, by decide,
    h₁, h₂, by rw [hm₁, hm₂]; decide, hB₁_spec, hB₂_spec,
    by rw [hM₁, hM₂]; exact Prod.lt_iff.mpr (Or.inl ⟨by decide, by decide⟩), ?_⟩
  rw [hB₁_eq]
  ext C
  simp only [boolSquareMergedChains, boolSquareInitChains, Finset.mem_union, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
  simp_rw [Finset.ext_iff]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (hC | hC)
    · refine Or.inl ⟨Or.inr fun p ↦ (hC p).trans (by tauto), ⟨(false, false), ?_⟩⟩
      rw [hC (false, false)]
      tauto
    · exact Or.inr ⟨Or.inr (Or.inr hC), fun h ↦ by
        rcases h with h' | h'
        · have h1 := (hC (false, true)).mpr rfl
          have h2 := (h' (false, true)).mp h1
          exact absurd h2 (by decide)
        · have h1 := (hC (false, true)).mpr rfl
          have h2 := (h' (false, true)).mp h1
          rcases h2 with h2 | h2 <;> exact absurd h2 (by decide)⟩
  · rintro (⟨hC | hC, x, hx⟩ | ⟨hC | hC | hC, hnot⟩)
    · have := (hC x).mp hx
      tauto
    · exact Or.inl fun p ↦ (hC p).trans (by tauto)
    · exact absurd (Or.inl hC) hnot
    · exact absurd (Or.inr hC) hnot
    · exact Or.inr hC

end NonVacuityWitnesses

end Papers.arxiv_2606_06513
