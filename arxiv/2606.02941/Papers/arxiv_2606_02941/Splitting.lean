module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Agnew, "On Local Finiteness of
   Modal K4 Algebras", arXiv:2606.02941, https://arxiv.org/abs/2606.02941. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02941.Prerequisites.Logic.NonClassical.GeneralFrame

/-!
# Partition Splitting, Relative Tuning, and Infinite Descending $\Diamond$-Towers

This module formalizes Propositions 3.1 and 3.2 and Definition 3.3 of Gabriel Agnew,
*On Local Finiteness of Modal K4 Algebras* (`arXiv:2606.02941`):

1. **Partition splitting (Proposition 3.1)**: `splitPartition` and `restrictSplitPartition`,
   showing that splitting a finite admissible partition $\mathcal{A}$ among $\mathcal{B}$ produces
   a finite admissible partition of $\bigcup \mathcal{A}$ refining $\mathcal{A}$.
2. **Relative tuning (Proposition 3.2)**: `IsRTunedWrt` and `exists_refinement_isRTunedWrt`,
   producing a finite admissible refinement of $\mathcal{A}$ tuned with respect to $\mathcal{C}$.
3. **Infinite descending $\Diamond$-towers (Definition 3.3)**: `IsDiamondTower` and
   `HasInfiniteDiamondTower`, together with their transitive monotonicity and disjointness laws in
   $K4$ modal algebras and invariance under modal isomorphisms and embeddings.

## Main declarations

- `Papers.arxiv_2606_02941.splitPartition`,
  `Papers.arxiv_2606_02941.restrictSplitPartition`,
  `Papers.arxiv_2606_02941.splitPartition_finite_isSetPartition_refinement`.
- `Papers.arxiv_2606_02941.IsRTunedWrt`,
  `Papers.arxiv_2606_02941.exists_refinement_isRTunedWrt`.
- `Papers.arxiv_2606_02941.IsDiamondTower`,
  `Papers.arxiv_2606_02941.HasInfiniteDiamondTower`,
  `Papers.arxiv_2606_02941.IsDiamondTower.le_diamond_of_lt`,
  `Papers.arxiv_2606_02941.IsDiamondTower.disjoint_diamond_of_lt`.

## Source correspondence

Corresponds to `main__3_.tex` (`arXiv:2606.02941`):

- `\label{prop:splitting}` (lines 151–167): `splitPartition`, `restrictSplitPartition`,
  `splitPartition_finite_isSetPartition_refinement_aux`,
  `splitPartition_finite_isSetPartition_refinement`, `restrictSplitPartition_properties`.
- `\label{prop:exists_tuned_wrt}` (lines 169–201): `IsRTunedWrt`,
  `exists_refinement_isRTunedWrt_aux`, `exists_refinement_isRTunedWrt`.
- `\label{def:diamond_tower}` (lines 203–214): `IsDiamondTower`, `HasInfiniteDiamondTower`,
  `IsDiamondTower.le_diamond_of_lt`, `IsDiamondTower.disjoint_diamond_of_lt`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Proposition 3.6).
-/

@[expose] public section

namespace Papers.arxiv_2606_02941

open KripkeFrame ModalAlgebra
open scoped Function

/-! ### Splitting partitions in a general frame -/

section Splitting

variable {X : Type*} {R : X → X → Prop}

/-- The **splitting** of a family $\mathcal{A}$ among $\mathcal{B}$, consisting of all nonempty
intersections $A \cap B$ ($A \in \mathcal{A}, B \in \mathcal{B}$) together with all nonempty
remainders $A \setminus \bigcup \mathcal{B}$ ($A \in \mathcal{A}$). -/
def splitPartition (𝒜 ℬ : Set (Set X)) : Set (Set X) :=
  ({S : Set X | ∃ A ∈ 𝒜, ∃ B ∈ ℬ, S = A ∩ B} ∪
    {S : Set X | ∃ A ∈ 𝒜, S = A \ ⋃₀ ℬ}) \ {∅}

lemma splitPartition_def (𝒜 ℬ : Set (Set X)) :
    splitPartition 𝒜 ℬ =
      ({S : Set X | ∃ A ∈ 𝒜, ∃ B ∈ ℬ, S = A ∩ B} ∪
        {S : Set X | ∃ A ∈ 𝒜, S = A \ ⋃₀ ℬ}) \ {∅} := rfl

@[simp, grind =] lemma mem_splitPartition_iff {𝒜 ℬ : Set (Set X)} {S : Set X} :
    S ∈ splitPartition 𝒜 ℬ ↔
      S.Nonempty ∧ ((∃ A ∈ 𝒜, ∃ B ∈ ℬ, S = A ∩ B) ∨ ∃ A ∈ 𝒜, S = A \ ⋃₀ ℬ) := by
  simp only [splitPartition_def, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, ← Set.nonempty_iff_ne_empty]
  exact and_comm

/-- Restriction $\mathcal{A} \upharpoonright B_0$ of the splitting $\mathcal{A}'$ of $\mathcal{A}$
among $\mathcal{B}$ to those blocks having nonempty intersection with $B_0$. -/
def restrictSplitPartition (𝒜 ℬ : Set (Set X)) (B₀ : Set X) : Set (Set X) :=
  {S ∈ splitPartition 𝒜 ℬ | (S ∩ B₀).Nonempty}

lemma restrictSplitPartition_def (𝒜 ℬ : Set (Set X)) (B₀ : Set X) :
    restrictSplitPartition 𝒜 ℬ B₀ = {S ∈ splitPartition 𝒜 ℬ | (S ∩ B₀).Nonempty} := rfl

@[simp, grind =] lemma mem_restrictSplitPartition_iff {𝒜 ℬ : Set (Set X)} {B₀ S : Set X} :
    S ∈ restrictSplitPartition 𝒜 ℬ B₀ ↔ S ∈ splitPartition 𝒜 ℬ ∧ (S ∩ B₀).Nonempty := Iff.rfl

/-- Every block in `splitPartition 𝒜 ℬ` is contained in some block of `𝒜`. -/
theorem exists_subset_of_mem_splitPartition {𝒜 ℬ : Set (Set X)} {S : Set X}
    (hS : S ∈ splitPartition 𝒜 ℬ) : ∃ A ∈ 𝒜, S ⊆ A := by
  rcases (mem_splitPartition_iff.mp hS).2 with ⟨A, hA, _, _, rfl⟩ | ⟨A, hA, rfl⟩
  · exact ⟨A, hA, Set.inter_subset_left⟩
  · exact ⟨A, hA, Set.sdiff_subset⟩

/-- For finite families $\mathcal{A}, \mathcal{B} \subseteq V$ partitioning $\bigcup \mathcal{A}$
and $\bigcup \mathcal{B}$ in a general frame $(X, R, V)$, the splitting of $\mathcal{A}$ among
$\mathcal{B}$ is a finite partition of $\bigcup \mathcal{A}$ refining $\mathcal{A}$ and contained in
$V$. -/
theorem splitPartition_finite_isSetPartition_refinement_aux (V : GeneralFrame R)
    {𝒜 ℬ : Set (Set X)} (h𝒜fin : 𝒜.Finite) (hℬfin : ℬ.Finite)
    (h𝒜part : IsSetPartition 𝒜 (⋃₀ 𝒜)) (hℬpart : IsSetPartition ℬ (⋃₀ ℬ))
    (h𝒜V : ∀ A ∈ 𝒜, V.MemSet A) (hℬV : ∀ B ∈ ℬ, V.MemSet B) :
    (splitPartition 𝒜 ℬ).Finite ∧
      IsSetPartition (splitPartition 𝒜 ℬ) (⋃₀ 𝒜) ∧
      IsPartitionRefinement (splitPartition 𝒜 ℬ) 𝒜 ∧
      ∀ S ∈ splitPartition 𝒜 ℬ, V.MemSet S := by
  have hfin : (splitPartition 𝒜 ℬ).Finite := by
    refine (((h𝒜fin.prod hℬfin).image fun p ↦ p.1 ∩ p.2).union
        (h𝒜fin.image fun A ↦ A \ ⋃₀ ℬ)).subset fun S hS ↦ ?_
    rcases (mem_splitPartition_iff.mp hS).2 with ⟨A, hA, B, hB, rfl⟩ | ⟨A, hA, rfl⟩
    · exact Or.inl ⟨(A, B), ⟨hA, hB⟩, rfl⟩
    · exact Or.inr ⟨A, hA, rfl⟩
  have hpart : IsSetPartition (splitPartition 𝒜 ℬ) (⋃₀ 𝒜) := by
    refine ⟨fun hS ↦ (mem_splitPartition_iff.mp hS).1, ?_, ?_⟩
    · intro S₁ hS₁ S₂ hS₂ hne
      rcases (mem_splitPartition_iff.mp hS₁).2 with ⟨A₁, hA₁, B₁, hB₁, rfl⟩ | ⟨A₁, hA₁, rfl⟩ <;>
        rcases (mem_splitPartition_iff.mp hS₂).2 with ⟨A₂, hA₂, B₂, hB₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩
      · by_cases hA : A₁ = A₂
        · subst hA
          exact (hℬpart.pairwiseDisjoint hB₁ hB₂ fun h ↦ hne (by subst h; rfl)).mono
            Set.inter_subset_right Set.inter_subset_right
        · exact (h𝒜part.pairwiseDisjoint hA₁ hA₂ hA).mono Set.inter_subset_left
            Set.inter_subset_left
      · by_cases hA : A₁ = A₂
        · subst hA; change Disjoint (A₁ ∩ B₁) (A₁ \ ⋃₀ ℬ)
          rw [Set.disjoint_left]; exact fun _ hx₁ hx₂ ↦ hx₂.2 ⟨B₁, hB₁, hx₁.2⟩
        · exact (h𝒜part.pairwiseDisjoint hA₁ hA₂ hA).mono Set.inter_subset_left Set.sdiff_subset
      · by_cases hA : A₁ = A₂
        · subst hA; change Disjoint (A₁ \ ⋃₀ ℬ) (A₁ ∩ B₂)
          rw [Set.disjoint_left]; exact fun _ hx₁ hx₂ ↦ hx₁.2 ⟨B₂, hB₂, hx₂.2⟩
        · exact (h𝒜part.pairwiseDisjoint hA₁ hA₂ hA).mono Set.sdiff_subset Set.inter_subset_left
      · exact (h𝒜part.pairwiseDisjoint hA₁ hA₂ fun h ↦ hne (by subst h; rfl)).mono
          Set.sdiff_subset Set.sdiff_subset
    · ext x; simp only [Set.mem_sUnion]
      refine ⟨fun ⟨S, hS, hxS⟩ ↦ ?_, fun ⟨A, hA, hxA⟩ ↦ ?_⟩
      · obtain ⟨A, hA, hSA⟩ := exists_subset_of_mem_splitPartition hS
        exact ⟨A, hA, hSA hxS⟩
      · by_cases hxℬ : x ∈ ⋃₀ ℬ
        · obtain ⟨B, hB, hxB⟩ := Set.mem_sUnion.mp hxℬ
          exact ⟨A ∩ B, mem_splitPartition_iff.mpr ⟨⟨x, hxA, hxB⟩, Or.inl ⟨A, hA, B, hB, rfl⟩⟩,
            hxA, hxB⟩
        · exact ⟨A \ ⋃₀ ℬ, mem_splitPartition_iff.mpr ⟨⟨x, hxA, hxℬ⟩, Or.inr ⟨A, hA, rfl⟩⟩,
            hxA, hxℬ⟩
  have href : IsPartitionRefinement (splitPartition 𝒜 ℬ) 𝒜 :=
    (isPartitionRefinement_iff_forall_subset hpart h𝒜part).mpr fun _ hS ↦
      exists_subset_of_mem_splitPartition hS
  have hmemV : ∀ S ∈ splitPartition 𝒜 ℬ, V.MemSet S := by
    intro S hS
    rcases (mem_splitPartition_iff.mp hS).2 with ⟨A, hA, B, hB, rfl⟩ | ⟨A, hA, rfl⟩
    · exact V.inter_memSet (h𝒜V A hA) (hℬV B hB)
    · exact V.sdiff_memSet (h𝒜V A hA) (V.sUnion_memSet hℬfin hℬV)
  exact ⟨hfin, hpart, href, hmemV⟩

/-- Let $(X, R, V)$ be a general frame and $\mathcal{A}, \mathcal{B} \subseteq V$ be finite
families partitioning $\bigcup \mathcal{A}$ and $\bigcup \mathcal{B}$, with $\mathcal{A}$
nonempty. Then the splitting of $\mathcal{A}$ among $\mathcal{B}$ is a finite nonempty partition
of $\bigcup \mathcal{A}$ refining $\mathcal{A}$ and contained in $V$. (Generalizes Proposition 3.1
by not requiring $\mathcal{B}$ to be nonempty.) -/
theorem splitPartition_finite_isSetPartition_refinement (V : GeneralFrame R)
    {𝒜 ℬ : Set (Set X)} (h𝒜fin : 𝒜.Finite) (hℬfin : ℬ.Finite) (h𝒜ne : 𝒜.Nonempty)
    (h𝒜part : IsSetPartition 𝒜 (⋃₀ 𝒜)) (hℬpart : IsSetPartition ℬ (⋃₀ ℬ))
    (h𝒜V : ∀ A ∈ 𝒜, V.MemSet A) (hℬV : ∀ B ∈ ℬ, V.MemSet B) :
    (splitPartition 𝒜 ℬ).Finite ∧ (splitPartition 𝒜 ℬ).Nonempty ∧
      IsSetPartition (splitPartition 𝒜 ℬ) (⋃₀ 𝒜) ∧
      IsPartitionRefinement (splitPartition 𝒜 ℬ) 𝒜 ∧
      ∀ S ∈ splitPartition 𝒜 ℬ, V.MemSet S := by
  obtain ⟨A₀, hA₀⟩ := h𝒜ne
  obtain ⟨x₀, hx₀⟩ := h𝒜part.nonempty_of_mem hA₀
  have h := splitPartition_finite_isSetPartition_refinement_aux V h𝒜fin hℬfin h𝒜part hℬpart h𝒜V hℬV
  have hne : (splitPartition 𝒜 ℬ).Nonempty := by
    by_cases hxℬ : x₀ ∈ ⋃₀ ℬ
    · obtain ⟨B, hB, hxB⟩ := Set.mem_sUnion.mp hxℬ
      exact ⟨A₀ ∩ B, mem_splitPartition_iff.mpr ⟨⟨x₀, hx₀, hxB⟩, Or.inl ⟨A₀, hA₀, B, hB, rfl⟩⟩⟩
    · exact ⟨A₀ \ ⋃₀ ℬ, mem_splitPartition_iff.mpr ⟨⟨x₀, hx₀, hxℬ⟩, Or.inr ⟨A₀, hA₀, rfl⟩⟩⟩
  exact ⟨h.1, hne, h.2.1, h.2.2.1, h.2.2.2⟩

/-- When $B_0 \in \mathcal{B}$ and $B_0 \subseteq \bigcup \mathcal{A}$, the restricted splitting
$\mathcal{A} \upharpoonright B_0$ is a finite partition of $B_0$ contained in $V$, and every block
of $\mathcal{A} \upharpoonright B_0$ is contained in some block of $\mathcal{A}$. -/
theorem restrictSplitPartition_properties (V : GeneralFrame R)
    {𝒜 ℬ : Set (Set X)} {B₀ : Set X} (h𝒜fin : 𝒜.Finite) (hℬfin : ℬ.Finite)
    (h𝒜part : IsSetPartition 𝒜 (⋃₀ 𝒜)) (hℬpart : IsSetPartition ℬ (⋃₀ ℬ))
    (h𝒜V : ∀ A ∈ 𝒜, V.MemSet A) (hℬV : ∀ B ∈ ℬ, V.MemSet B)
    (hB₀ : B₀ ∈ ℬ) (hcover : B₀ ⊆ ⋃₀ 𝒜) :
    (restrictSplitPartition 𝒜 ℬ B₀).Finite ∧
      IsSetPartition (restrictSplitPartition 𝒜 ℬ B₀) B₀ ∧
      (∀ S ∈ restrictSplitPartition 𝒜 ℬ B₀, V.MemSet S) ∧
      ∀ S ∈ restrictSplitPartition 𝒜 ℬ B₀, ∃ A ∈ 𝒜, S ⊆ A := by
  obtain ⟨hfin, hpart, _, hV⟩ :=
    splitPartition_finite_isSetPartition_refinement_aux V h𝒜fin hℬfin h𝒜part hℬpart h𝒜V hℬV
  have hsub_B₀ : ∀ S ∈ restrictSplitPartition 𝒜 ℬ B₀, S ⊆ B₀ := by
    intro S hmem
    obtain ⟨hS, x, hxS, hxB₀⟩ := mem_restrictSplitPartition_iff.mp hmem
    rcases (mem_splitPartition_iff.mp hS).2 with ⟨A, _, B, hB, rfl⟩ | ⟨A, _, rfl⟩
    · exact hℬpart.eq_of_mem_of_mem hB hB₀ hxS.2 hxB₀ ▸ Set.inter_subset_right
    · exact False.elim (hxS.2 ⟨B₀, hB₀, hxB₀⟩)
  refine ⟨hfin.subset fun _ hS ↦ hS.1, ⟨fun hS ↦ hpart.nonempty_of_mem hS.1,
    hpart.pairwiseDisjoint.subset fun _ hS ↦ hS.1, ?_⟩,
    fun S hS ↦ hV S hS.1, fun S hS ↦ exists_subset_of_mem_splitPartition hS.1⟩
  refine Set.Subset.antisymm (Set.sUnion_subset hsub_B₀) fun x hxB₀ ↦ ?_
  obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.mp (hcover hxB₀)
  exact Set.mem_sUnion.mpr ⟨A ∩ B₀,
    ⟨mem_splitPartition_iff.mpr ⟨⟨x, hxA, hxB₀⟩, Or.inl ⟨A, hA, B₀, hB₀, rfl⟩⟩,
      ⟨x, ⟨hxA, hxB₀⟩, hxB₀⟩⟩, hxA, hxB₀⟩

end Splitting

/-! ### Relative tuning with respect to another partition -/

section TunedWrt

variable {X : Type*} {R : X → X → Prop}

/-- A partition $\mathcal{A}$ of $\bigcup \mathcal{A}$ is **tuned with respect to $\mathcal{C}$**
(`IsRTunedWrt R 𝒜 𝒞`) if for every partition $\mathcal{B}$ of $\bigcup \mathcal{A}$ refining
$\mathcal{A}$ and all $B \in \mathcal{B}$, $C \in \mathcal{C}$,
$(\exists b \in B,\, \exists c \in C,\, R\,b\,c) \implies \forall b \in B,\, \exists c \in C,\,
R\,b\,c$. -/
def IsRTunedWrt (R : X → X → Prop) (𝒜 𝒞 : Set (Set X)) : Prop :=
  ∀ ℬ : Set (Set X), IsSetPartition ℬ (⋃₀ 𝒜) → IsPartitionRefinement ℬ 𝒜 →
    ∀ B ∈ ℬ, ∀ C ∈ 𝒞, (∃ b ∈ B, ∃ c ∈ C, R b c) → ∀ b ∈ B, ∃ c ∈ C, R b c

lemma isRTunedWrt_def (R : X → X → Prop) (𝒜 𝒞 : Set (Set X)) :
    IsRTunedWrt R 𝒜 𝒞 =
      ∀ ℬ : Set (Set X), IsSetPartition ℬ (⋃₀ 𝒜) → IsPartitionRefinement ℬ 𝒜 →
        ∀ B ∈ ℬ, ∀ C ∈ 𝒞, (∃ b ∈ B, ∃ c ∈ C, R b c) → ∀ b ∈ B, ∃ c ∈ C, R b c := rfl

@[simp, grind =] lemma isRTunedWrt_iff {𝒜 𝒞 : Set (Set X)} :
    IsRTunedWrt R 𝒜 𝒞 ↔
      ∀ ℬ : Set (Set X), IsSetPartition ℬ (⋃₀ 𝒜) → IsPartitionRefinement ℬ 𝒜 →
        ∀ B ∈ ℬ, ∀ C ∈ 𝒞, (∃ b ∈ B, ∃ c ∈ C, R b c) → ∀ b ∈ B, ∃ c ∈ C, R b c := Iff.rfl

/-- Direct blockwise characterization of `IsRTunedWrt`. -/
theorem isRTunedWrt_iff_block {𝒜 𝒞 : Set (Set X)} (h𝒜 : IsSetPartition 𝒜 (⋃₀ 𝒜)) :
    IsRTunedWrt R 𝒜 𝒞 ↔
      ∀ A ∈ 𝒜, ∀ C ∈ 𝒞, (∃ a ∈ A, ∃ c ∈ C, R a c) → ∀ a ∈ A, ∃ c ∈ C, R a c := by
  refine ⟨fun h A hA C hC hex ↦ h 𝒜 h𝒜 (IsPartitionRefinement.refl 𝒜) A hA C hC hex,
    fun h ℬ hℬ href B hB C hC ⟨b₀, hb₀B, c₀, hc₀C, hb₀c₀⟩ b hbB ↦ ?_⟩
  obtain ⟨A, hA, hBA⟩ := (isPartitionRefinement_iff_forall_subset hℬ h𝒜).mp href B hB
  exact h A hA C hC ⟨b₀, hBA hb₀B, c₀, hc₀C, hb₀c₀⟩ b (hBA hbB)

/-- Relative tuning is preserved under partition refinement. -/
theorem IsRTunedWrt.of_refinement {𝒜 ℬ 𝒞 : Set (Set X)} (h : IsRTunedWrt R 𝒜 𝒞)
    (hℬ : IsSetPartition ℬ (⋃₀ 𝒜)) (href : IsPartitionRefinement ℬ 𝒜) :
    IsRTunedWrt R ℬ 𝒞 := by
  intro ℬ' hℬ' href' B' hB' C hC hex
  rw [hℬ.sUnion_eq] at hℬ'
  exact h ℬ' hℬ' (href'.trans href) B' hB' C hC hex

private def diamondProfileCell (R : X → X → Prop) (𝒞 𝒲 : Set (Set X)) : Set X :=
  (⋂ W ∈ 𝒲, diamondRel R W) ∩ ⋂ U ∈ 𝒞 \ 𝒲, boxRel R Uᶜ

private lemma mem_diamondProfileCell_iff {𝒞 𝒲 : Set (Set X)} (h𝒲 : 𝒲 ⊆ 𝒞) {x : X} :
    x ∈ diamondProfileCell R 𝒞 𝒲 ↔ ∀ C ∈ 𝒞, x ∈ diamondRel R C ↔ C ∈ 𝒲 := by
  simp only [diamondProfileCell, Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff,
    ← compl_diamondRel, Set.mem_compl_iff]
  refine ⟨fun ⟨h₁, h₂⟩ C hC ↦ ⟨fun hx ↦ by by_contra hnot; exact h₂ C ⟨hC, hnot⟩ hx, h₁ C⟩,
    fun h ↦ ⟨fun W hW ↦ (h W (h𝒲 hW)).mpr hW, fun U ⟨hU, hnot⟩ hx ↦ hnot ((h U hU).mp hx)⟩⟩

/-- Relative tuning refinement without nonemptiness or partition hypotheses on $\mathcal{A}$
(other than $\mathcal{A}$ partitioning $\bigcup \mathcal{A}$) or $\mathcal{C}$. -/
theorem exists_refinement_isRTunedWrt_aux (V : GeneralFrame R)
    {𝒜 𝒞 : Set (Set X)} (h𝒜fin : 𝒜.Finite) (h𝒞fin : 𝒞.Finite)
    (h𝒜part : IsSetPartition 𝒜 (⋃₀ 𝒜))
    (h𝒜V : ∀ A ∈ 𝒜, V.MemSet A) (h𝒞V : ∀ C ∈ 𝒞, V.MemSet C) :
    ∃ 𝒜' : Set (Set X), 𝒜'.Finite ∧ IsSetPartition 𝒜' (⋃₀ 𝒜) ∧
      (∀ A' ∈ 𝒜', V.MemSet A') ∧ IsPartitionRefinement 𝒜' 𝒜 ∧ IsRTunedWrt R 𝒜' 𝒞 := by
  let 𝒫₀ : Set (Set X) :=
    {P : Set X | P.Nonempty ∧ ∃ 𝒲 ⊆ 𝒞, 𝒲.Nonempty ∧ P = diamondProfileCell R 𝒞 𝒲}
  have h𝒫fin : 𝒫₀.Finite := by
    refine (h𝒞fin.powerset.image (diamondProfileCell R 𝒞)).subset ?_
    rintro P ⟨_, 𝒲, h𝒲𝒞, _, rfl⟩
    exact ⟨𝒲, h𝒲𝒞, rfl⟩
  have h𝒫part : IsSetPartition 𝒫₀ (⋃₀ 𝒫₀) := by
    refine ⟨fun hP ↦ hP.1, ?_, rfl⟩
    rintro P₁ ⟨_, 𝒲₁, h𝒲₁, _, rfl⟩ P₂ ⟨_, 𝒲₂, h𝒲₂, _, rfl⟩ hne
    change Disjoint (diamondProfileCell R 𝒞 𝒲₁) (diamondProfileCell R 𝒞 𝒲₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne; congr 1; ext C
    exact ⟨fun hC₁ ↦ ((mem_diamondProfileCell_iff h𝒲₂).mp hx₂ C (h𝒲₁ hC₁)).mp
        (((mem_diamondProfileCell_iff h𝒲₁).mp hx₁ C (h𝒲₁ hC₁)).mpr hC₁),
      fun hC₂ ↦ ((mem_diamondProfileCell_iff h𝒲₁).mp hx₁ C (h𝒲₂ hC₂)).mp
        (((mem_diamondProfileCell_iff h𝒲₂).mp hx₂ C (h𝒲₂ hC₂)).mpr hC₂)⟩
  have h𝒫V : ∀ P ∈ 𝒫₀, V.MemSet P := by
    rintro P ⟨_, 𝒲, h𝒲𝒞, _, rfl⟩
    have h𝒲fin : 𝒲.Finite := h𝒞fin.subset h𝒲𝒞
    have hdiff_fin : (𝒞 \ 𝒲).Finite := h𝒞fin.subset Set.sdiff_subset
    refine V.inter_memSet ?_ ?_
    · have heq : (⋂ W ∈ 𝒲, diamondRel R W) = ⋂₀ (diamondRel R '' 𝒲) := by ext x; simp
      rw [heq]; refine V.sInter_memSet (h𝒲fin.image _) ?_
      rintro _ ⟨W, hW, rfl⟩; exact V.diamondRel_memSet (h𝒞V W (h𝒲𝒞 hW))
    · have heq : (⋂ U ∈ 𝒞 \ 𝒲, boxRel R Uᶜ) = ⋂₀ ((fun U ↦ boxRel R Uᶜ) '' (𝒞 \ 𝒲)) := by
        ext x; simp
      rw [heq]; refine V.sInter_memSet (hdiff_fin.image _) ?_
      rintro _ ⟨U, hU, rfl⟩; exact V.boxRel_memSet (V.compl_memSet (h𝒞V U hU.1))
  obtain ⟨hfin', hpart', href', hV'⟩ :=
    splitPartition_finite_isSetPartition_refinement_aux V h𝒜fin h𝒫fin h𝒜part h𝒫part h𝒜V h𝒫V
  refine ⟨splitPartition 𝒜 𝒫₀, hfin', hpart', hV', href', ?_⟩
  rw [isRTunedWrt_iff_block (hpart'.sUnion_eq.symm ▸ hpart')]
  intro S hS C hC ⟨b, hbS, c, hcC, hbc⟩ d hdS
  have hbdiam : b ∈ diamondRel R C := ⟨c, hcC, hbc⟩
  let 𝒲b : Set (Set X) := {W ∈ 𝒞 | b ∈ diamondRel R W}
  have h𝒲b_sub : 𝒲b ⊆ 𝒞 := fun _ hW ↦ hW.1
  have hC𝒲b : C ∈ 𝒲b := ⟨hC, hbdiam⟩
  have hb_cell : b ∈ diamondProfileCell R 𝒞 𝒲b :=
    (mem_diamondProfileCell_iff h𝒲b_sub).mpr fun W hW ↦ ⟨fun h ↦ ⟨hW, h⟩, fun h ↦ h.2⟩
  have hcell_mem : diamondProfileCell R 𝒞 𝒲b ∈ 𝒫₀ :=
    ⟨⟨b, hb_cell⟩, 𝒲b, h𝒲b_sub, ⟨C, hC𝒲b⟩, rfl⟩
  rcases (mem_splitPartition_iff.mp hS).2 with ⟨A, _, P, hP, rfl⟩ | ⟨A, _, rfl⟩
  · have ⟨_, 𝒲, _, _, hPeq⟩ := hP
    subst hPeq
    have hEq : diamondProfileCell R 𝒞 𝒲 = diamondProfileCell R 𝒞 𝒲b :=
      h𝒫part.eq_of_mem_of_mem hP hcell_mem hbS.2 hb_cell
    exact ((mem_diamondProfileCell_iff h𝒲b_sub).mp (hEq ▸ hdS.2) C hC).mpr hC𝒲b
  · exact False.elim (hbS.2 ⟨_, hcell_mem, hb_cell⟩)

/-- Let $(X, R, V)$ be a general frame with $\mathcal{A}, \mathcal{C} \subseteq V$ finite
families of subsets of $X$, where $\mathcal{A}$ is nonempty and partitions $\bigcup \mathcal{A}$.
Then there exists a finite nonempty partition refinement $\mathcal{A}' \subseteq V$ of
$\mathcal{A}$ partitioning $\bigcup \mathcal{A}$ which is tuned with respect to $\mathcal{C}$.
(Generalizes Proposition 3.2 by not requiring $\mathcal{C}$ to be nonempty or a partition.) -/
theorem exists_refinement_isRTunedWrt (V : GeneralFrame R)
    {𝒜 𝒞 : Set (Set X)} (h𝒜fin : 𝒜.Finite) (h𝒞fin : 𝒞.Finite) (h𝒜ne : 𝒜.Nonempty)
    (h𝒜part : IsSetPartition 𝒜 (⋃₀ 𝒜))
    (h𝒜V : ∀ A ∈ 𝒜, V.MemSet A) (h𝒞V : ∀ C ∈ 𝒞, V.MemSet C) :
    ∃ 𝒜' : Set (Set X), 𝒜'.Finite ∧ 𝒜'.Nonempty ∧ IsSetPartition 𝒜' (⋃₀ 𝒜) ∧
      (∀ A' ∈ 𝒜', V.MemSet A') ∧ IsPartitionRefinement 𝒜' 𝒜 ∧ IsRTunedWrt R 𝒜' 𝒞 := by
  by_cases hdisj : Disjoint (⋃₀ 𝒜) (diamondRel R (⋃₀ 𝒞))
  · refine ⟨𝒜, h𝒜fin, h𝒜ne, h𝒜part, h𝒜V, IsPartitionRefinement.refl 𝒜, ?_⟩
    rw [isRTunedWrt_iff_block h𝒜part]
    intro A hA C hC ⟨a, haA, c, hcC, hac⟩
    have haU : a ∈ ⋃₀ 𝒜 := Set.subset_sUnion_of_mem hA haA
    have hcU : c ∈ ⋃₀ 𝒞 := Set.subset_sUnion_of_mem hC hcC
    exact False.elim (Set.disjoint_left.mp hdisj haU ⟨c, hcU, hac⟩)
  · obtain ⟨𝒜', hfin', hpart', hV', href', htuned'⟩ :=
      exists_refinement_isRTunedWrt_aux V h𝒜fin h𝒞fin h𝒜part h𝒜V h𝒞V
    have hne' : 𝒜'.Nonempty := (hpart'.nonempty_iff).mpr ((h𝒜part.nonempty_iff).mp h𝒜ne)
    exact ⟨𝒜', hfin', hne', hpart', hV', href', htuned'⟩

end TunedWrt

/-! ### Infinite descending $\Diamond$-towers -/

section DiamondTowerDef

/-- An **infinite descending $\Diamond$-tower** (`IsDiamondTower T`) in a modal algebra `α` is a
countable sequence `T : ℕ → α` of nonzero, pairwise disjoint elements satisfying:
(i) `T (i + 1) ≤ diamond (T i)` for all `i : ℕ`, and
(ii) `Disjoint (T i) (diamond (T (i + 1)))` for all `i : ℕ`. -/
structure IsDiamondTower {α : Type*} [ModalAlgebra α] (T : ℕ → α) : Prop where
  /-- Every layer `T i` is nonzero (`≠ ⊥`). -/
  ne_bot : ∀ i : ℕ, T i ≠ ⊥
  /-- Distinct layers are disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on T)
  /-- Condition (i): each layer lies inside $\Diamond$ of the layer directly above it. -/
  succ_le_diamond : ∀ i : ℕ, T (i + 1) ≤ diamond (T i)
  /-- Condition (ii): each layer is disjoint from $\Diamond$ of the layer directly below it. -/
  disjoint_diamond_succ : ∀ i : ℕ, Disjoint (T i) (diamond (T (i + 1)))

/-- Predicate stating that a modal algebra `α` contains an infinite descending $\Diamond$-tower. -/
def HasInfiniteDiamondTower (α : Type*) [ModalAlgebra α] : Prop :=
  ∃ T : ℕ → α, IsDiamondTower T

lemma hasInfiniteDiamondTower_def (α : Type*) [ModalAlgebra α] :
    HasInfiniteDiamondTower α = ∃ T : ℕ → α, IsDiamondTower T := rfl

end DiamondTowerDef

section DiamondTowerAPI

variable {α : Type*} [ModalAlgebra α]

/-- Definitional characterization of `IsDiamondTower`. -/
theorem isDiamondTower_iff {T : ℕ → α} :
    IsDiamondTower T ↔
      (∀ i : ℕ, T i ≠ ⊥) ∧ Pairwise (Disjoint on T) ∧
        (∀ i : ℕ, T (i + 1) ≤ diamond (T i)) ∧
        (∀ i : ℕ, Disjoint (T i) (diamond (T (i + 1)))) :=
  ⟨fun h ↦ ⟨h.ne_bot, h.pairwise_disjoint, h.succ_le_diamond, h.disjoint_diamond_succ⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

@[simp, grind =] lemma hasInfiniteDiamondTower_iff :
    HasInfiniteDiamondTower α ↔ ∃ T : ℕ → α, IsDiamondTower T := Iff.rfl

/-- In a $K4$ modal algebra, any infinite descending $\Diamond$-tower `T` satisfies
`T j ≤ diamond (T i)` whenever `i < j`. -/
theorem IsDiamondTower.le_diamond_of_lt [IsK4 α] {T : ℕ → α} (hT : IsDiamondTower T)
    {i j : ℕ} (hij : i < j) : T j ≤ diamond (T i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  clear hij
  induction k with
  | zero => simpa using hT.succ_le_diamond i
  | succ k ih =>
    calc
      T (i + (k + 1) + 1) ≤ diamond (T (i + k + 1)) := hT.succ_le_diamond (i + k + 1)
      _ ≤ diamond (diamond (T i)) := diamond_mono ih
      _ ≤ diamond (T i) := diamond_diamond_le_of_isK4 (T i)

/-- In a $K4$ modal algebra, any infinite descending $\Diamond$-tower `T` satisfies
`Disjoint (T i) (diamond (T j))` whenever `i < j`. -/
theorem IsDiamondTower.disjoint_diamond_of_lt [IsK4 α] {T : ℕ → α} (hT : IsDiamondTower T)
    {i j : ℕ} (hij : i < j) : Disjoint (T i) (diamond (T j)) := by
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hlt
  · exact hT.disjoint_diamond_succ i
  · exact (hT.disjoint_diamond_succ i).mono_right
      ((diamond_mono (hT.le_diamond_of_lt hlt)).trans (diamond_diamond_le_of_isK4 _))

/-- Pushing an infinite descending $\Diamond$-tower forward along an injective modal
homomorphism. -/
theorem IsDiamondTower.map_of_injective {β F : Type*} [ModalAlgebra β] [FunLike F α β]
    [ModalHomClass F α β] {T : ℕ → α} (hT : IsDiamondTower T) (f : F)
    (hf : Function.Injective f) : IsDiamondTower (f ∘ T) where
  ne_bot i h := hT.ne_bot i (hf (h.trans (map_bot f).symm))
  pairwise_disjoint i j hij := by
    change Disjoint (f (T i)) (f (T j))
    rw [disjoint_iff, ← map_inf, disjoint_iff.mp (hT.pairwise_disjoint hij), map_bot]
  succ_le_diamond i := by
    change f (T (i + 1)) ≤ diamond (f (T i))
    rw [← map_diamond]; exact OrderHomClass.mono f (hT.succ_le_diamond i)
  disjoint_diamond_succ i := by
    rw [disjoint_iff, Function.comp_apply, Function.comp_apply, ← map_diamond, ← map_inf,
      disjoint_iff.mp (hT.disjoint_diamond_succ i), map_bot]

/-- Modal isomorphisms preserve and reflect `HasInfiniteDiamondTower`. -/
theorem hasInfiniteDiamondTower_iff_of_modalEquiv {β : Type*} [ModalAlgebra β]
    (e : ModalEquiv α β) : HasInfiniteDiamondTower α ↔ HasInfiniteDiamondTower β :=
  ⟨fun ⟨T, hT⟩ ↦ ⟨e ∘ T, hT.map_of_injective e e.injective⟩,
    fun ⟨T, hT⟩ ↦ ⟨e.symm ∘ T, hT.map_of_injective e.symm e.symm.injective⟩⟩

/-- If a modal subalgebra `S : ModalAlgebra.Subalgebra α` contains an infinite descending
$\Diamond$-tower, then `α` contains an infinite descending $\Diamond$-tower. -/
theorem hasInfiniteDiamondTower_of_subalgebra (S : ModalAlgebra.Subalgebra α)
    (hS : HasInfiniteDiamondTower S) : HasInfiniteDiamondTower α :=
  let ⟨T, hT⟩ := hS
  ⟨S.subtype ∘ T, hT.map_of_injective S.subtype S.subtype_injective⟩

end DiamondTowerAPI

end Papers.arxiv_2606_02941
