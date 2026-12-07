module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.ColoredWalk

/-!
# Colored Markov Chain and Quadratic Drift Statistic $\varphi$

This module formalizes the two-half-step Markov chain on colored cladograms
$\widetilde{\mathcal{C}}_n$ (`Section 2.2`, lines 1039–1453) and proves **Lemma 3.1**
(`lem: expected drift`, `Section 3.2`, lines 2268–2320) on the expected one-step drift of the
sum-of-squares statistic $\varphi(X) = \sum_{i=1}^n F_i(X)^2$.

## Main declarations

- `HalfStepColoredState`, `HalfStepColoredState.Edge`, `HalfStepColoredState.card_edge`:
  intermediate colored state $X'$ obtained after removing one leaf $\ell$ from a colored
  cladogram with at least $4$ active colors, together with its $2n - 5$ edges partitioned into
  colored edges and $C' - 3$ uncolored skeleton edges.
- `ColoredCladogram.halfStep`, `expectedPhiDrift_halfStep`: first colored half-step $X \mapsto X'$
  and Equation (3.2) for $\mathbb{E}[\varphi(X') - \varphi(X)]$.
- `HalfStepColoredState.insertColorLeaf`, `expectedPhiDrift_secondHalfStep`: second colored
  half-step $(X', e) \mapsto X''$ and Equation (3.3) for
  $\mathbb{E}[\varphi(X'') - \varphi(X') \mid X']$.
- `coloredStepProb`, `coloredMatrix`, `isStochasticMatrix_coloredMatrix`: transition kernel of
  the colored chain on $\widetilde{\mathcal{C}}_n$.
- `expectedPhiDrift`, `expectedPhiDrift_eq`, `one_le_expectedPhiDrift` (**Lemma 3.1**):
  for every $X \in \widetilde{\mathcal{C}}_n$ with $C(X) \ge 4$,
  $$
    \mathbb{E}[\varphi(X'') - \varphi(X)]
    = \frac{2n - 4}{2n - 5} + \varphi(X)\frac{2}{n(2n - 5)} \ge 1.
  $$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`):
- Section 2.2 (`\label{s: colored steps}`, lines 1039–1453): `HalfStepColoredState`,
  `ColoredCladogram.halfStep`, `HalfStepColoredState.insertColorLeaf`, `coloredStepProb`,
  `coloredMatrix`, `isStochasticMatrix_coloredMatrix`.
- Section 3.1 (lines 2232–2247): `HalfStepColoredState.card_edge`.
- Section 3.2 (`\label{s: a useful statistic}`, Lemma `\label{lem: expected drift}`,
  Equations `\eqref{eq:phiX'-phiX}`, `\eqref{eq:phiX''-phiX'}`, `\eqref{eq:drift}`,
  lines 2268–2320): `expectedPhiDrift_halfStep`, `expectedPhiDrift_secondHalfStep`,
  `expectedPhiDrift_eq`, `one_le_expectedPhiDrift`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Matrix Nat
open Finset PhylogeneticTree ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Intermediate Half-Step State $X'$ and its $2n - 5$ Edges -/

/-- Intermediate colored cladogram $X'$ obtained after the first colored half-step removes a
leaf `removedLeaf ∈ {1, ..., n}` from a colored cladogram with at least $4$ colors. -/
structure HalfStepColoredState (n : ℕ) where
  /-- The removed leaf label $\ell \in \{1, \dots, n\}$. -/
  removedLeaf : {a : ℕ // a ∈ Finset.Icc 1 n}
  /-- Remaining active colors $C' \subseteq \{1, \dots, n\}$ ($|C'| \ge 3$). -/
  activeColors : Finset ℕ
  /-- Active colors lie in $\{1, \dots, n\}$. -/
  activeColors_subset : activeColors ⊆ Finset.Icc 1 n
  /-- At least $3$ colored components remain non-empty. -/
  three_le_card_activeColors : 3 ≤ #activeColors
  /-- Remaining leaf set of color $i$ (empty if $i \notin C'$). -/
  leafSet : ℕ → Finset ℕ
  /-- Every active color has at least one remaining leaf. -/
  leafSet_nonempty : ∀ i ∈ activeColors, (leafSet i).Nonempty
  /-- Inactive colors have empty leaf set. -/
  leafSet_eq_empty_of_notMem : ∀ i ∉ activeColors, leafSet i = ∅
  /-- Leaf sets of distinct active colors are pairwise disjoint. -/
  pairwiseDisjoint_leafSet : (activeColors : Set ℕ).PairwiseDisjoint leafSet
  /-- The active leaf sets partition $\{1, \dots, n\} \setminus \{\ell\}$. -/
  biUnion_leafSet : activeColors.biUnion leafSet = (Finset.Icc 1 n).erase removedLeaf.1
  /-- Monochromatic rooted binary tree of color $i \in C'$ planted at root $0$. -/
  coloredTree : ∀ i : activeColors, Cladogram (insert 0 (leafSet i.1))
  /-- Uncolored binary skeleton connecting the remaining colored components. -/
  skeleton : Cladogram activeColors

namespace HalfStepColoredState

/-- Number of leaves $F'_i(X')$ of color $i$ in $X'$. -/
def colorSize {n : ℕ} (X' : HalfStepColoredState n) (i : ℕ) : ℕ :=
  #(X'.leafSet i)

/-- Definitional unfolding of `HalfStepColoredState.colorSize`. -/
theorem colorSize_def {n : ℕ} (X' : HalfStepColoredState n) (i : ℕ) :
    X'.colorSize i = #(X'.leafSet i) := rfl

/-- Color $i$ is active in $X'$ iff $F'_i(X') > 0$. -/
@[simp]
theorem colorSize_pos_iff {n : ℕ} (X' : HalfStepColoredState n) (i : ℕ) :
    0 < X'.colorSize i ↔ i ∈ X'.activeColors := by
  rw [colorSize_def, Finset.card_pos]
  refine ⟨fun hne ↦ by_contra fun hnot ↦ ?_, X'.leafSet_nonempty i⟩
  rw [X'.leafSet_eq_empty_of_notMem i hnot] at hne
  exact Finset.not_nonempty_empty hne

/-- Inactive colors have $F'_i(X') = 0$. -/
@[simp]
theorem colorSize_eq_zero_of_notMem {n : ℕ} (X' : HalfStepColoredState n) {i : ℕ}
    (hi : i ∉ X'.activeColors) : X'.colorSize i = 0 := by
  simp [colorSize_def, X'.leafSet_eq_empty_of_notMem i hi]

/-- Every remaining leaf set `X'.leafSet i` lies in `(Finset.Icc 1 n).erase X'.removedLeaf.1`. -/
theorem leafSet_subset_erase {n : ℕ} (X' : HalfStepColoredState n) (i : ℕ) :
    X'.leafSet i ⊆ (Finset.Icc 1 n).erase X'.removedLeaf.1 := by
  by_cases hi : i ∈ X'.activeColors
  · rw [← X'.biUnion_leafSet]
    exact Finset.subset_biUnion_of_mem X'.leafSet hi
  · rw [X'.leafSet_eq_empty_of_notMem i hi]
    exact Finset.empty_subset _

/-- Every remaining leaf set `X'.leafSet i` is contained in `Finset.Icc 1 n`. -/
theorem leafSet_subset_icc {n : ℕ} (X' : HalfStepColoredState n) (i : ℕ) :
    X'.leafSet i ⊆ Finset.Icc 1 n :=
  (X'.leafSet_subset_erase i).trans (Finset.erase_subset _ _)

/-- The sum of color sizes of $X'$ equals $n - 1$: $\sum_{i=1}^n F'_i(X') = n - 1$. -/
theorem sum_colorSize {n : ℕ} (X' : HalfStepColoredState n) :
    ∑ i ∈ Finset.Icc 1 n, X'.colorSize i = n - 1 := by
  have hsub : ∑ i ∈ Finset.Icc 1 n, X'.colorSize i = ∑ i ∈ X'.activeColors, X'.colorSize i := by
    refine (Finset.sum_subset X'.activeColors_subset fun i _ hi ↦ ?_).symm
    exact X'.colorSize_eq_zero_of_notMem hi
  rw [hsub]
  simp_rw [colorSize_def]
  rw [← Finset.card_biUnion (fun i hi j hj hij ↦ X'.pairwiseDisjoint_leafSet hi hj hij),
    X'.biUnion_leafSet, Finset.card_erase_of_mem X'.removedLeaf.2, Nat.card_Icc]
  omega

/-- Number of active colors $C' = |X'.\text{activeColors}|$. -/
def numColors {n : ℕ} (X' : HalfStepColoredState n) : ℕ := #X'.activeColors

/-- At least $3$ colors remain active in $X'$. -/
theorem three_le_numColors {n : ℕ} (X' : HalfStepColoredState n) : 3 ≤ X'.numColors :=
  X'.three_le_card_activeColors

/-- At most $n - 1$ colors remain active in $X'$. -/
theorem numColors_le_sub_one {n : ℕ} (X' : HalfStepColoredState n) : X'.numColors ≤ n - 1 := by
  calc X'.numColors = ∑ _i ∈ X'.activeColors, 1 := by simp [numColors]
    _ ≤ ∑ i ∈ X'.activeColors, X'.colorSize i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact (X'.colorSize_pos_iff i).mpr hi
    _ ≤ ∑ i ∈ Finset.Icc 1 n, X'.colorSize i :=
      Finset.sum_le_sum_of_subset_of_nonneg X'.activeColors_subset fun _ _ _ ↦ Nat.zero_le _
    _ = n - 1 := X'.sum_colorSize

/-- Existence of any `X' : HalfStepColoredState n` implies $4 \le n$. -/
theorem four_le_of_nonempty {n : ℕ} (X' : HalfStepColoredState n) : 4 ≤ n := by
  have h3 := X'.three_le_numColors
  have h4 := X'.numColors_le_sub_one
  omega

/-- Sum-of-squares statistic $\varphi(X') = \sum_{i=1}^n F'_i(X')^2$. -/
def phi {n : ℕ} (X' : HalfStepColoredState n) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, (X'.colorSize i) ^ 2

/-- Definitional unfolding of `HalfStepColoredState.phi`. -/
theorem phi_def {n : ℕ} (X' : HalfStepColoredState n) :
    X'.phi = ∑ i ∈ Finset.Icc 1 n, (X'.colorSize i) ^ 2 := rfl

/-- An edge of $X'$: either a colored edge inside `X'.coloredTree i` for some active color
$i \in C'$, or an uncolored internal skeleton edge of `X'.skeleton`. -/
def Edge {n : ℕ} (X' : HalfStepColoredState n) : Type :=
  (Σ i : X'.activeColors, (X'.coloredTree i).Edge) ⊕
    InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors

/-- Canonical equivalence exposing `X'.Edge` as the disjoint sum of colored component edges and
internal skeleton edges. -/
def edgeEquivSum {n : ℕ} (X' : HalfStepColoredState n) :
    X'.Edge ≃
      (Σ i : X'.activeColors, (X'.coloredTree i).Edge) ⊕
        InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors :=
  Equiv.refl _

/-- Left-branch evaluation of `HalfStepColoredState.edgeEquivSum.symm`. -/
theorem edgeEquivSum_symm_inl {n : ℕ} (X' : HalfStepColoredState n)
    (p : Σ i : X'.activeColors, (X'.coloredTree i).Edge) :
    X'.edgeEquivSum.symm (.inl p) = (.inl p : X'.Edge) := rfl

/-- Right-branch evaluation of `HalfStepColoredState.edgeEquivSum.symm`. -/
theorem edgeEquivSum_symm_inr {n : ℕ} (X' : HalfStepColoredState n)
    (e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors) :
    X'.edgeEquivSum.symm (.inr e0) = (.inr e0 : X'.Edge) := rfl

/-- Classical `Fintype` instance on `X'.Edge`. -/
noncomputable instance instFintypeEdge {n : ℕ} (X' : HalfStepColoredState n) : Fintype X'.Edge := by
  classical
  unfold Edge
  infer_instance

/-- The total number of edges of a half-step colored state $X'$ is $2n - 5$. -/
theorem card_edge {n : ℕ} (X' : HalfStepColoredState n) :
    Fintype.card X'.Edge = 2 * n - 5 := by
  classical
  have h4 : 4 ≤ n := X'.four_le_of_nonempty
  have h3 : 3 ≤ #X'.activeColors := X'.three_le_card_activeColors
  have hcol_card : ∀ i : X'.activeColors,
      Fintype.card (X'.coloredTree i).Edge = 2 * X'.colorSize i.1 - 1 := by
    intro i
    have h0 : (0 : ℕ) ∉ X'.leafSet i.1 := fun hm ↦ by
      have hsub := X'.leafSet_subset_icc i.1 hm
      simp only [Finset.mem_Icc] at hsub
      omega
    have hpos : 1 ≤ X'.colorSize i.1 := (X'.colorSize_pos_iff i.1).mpr i.2
    rw [Cladogram.card_edge, Finset.card_insert_of_notMem h0]
    change 2 * (X'.colorSize i.1 + 1) - 3 = 2 * X'.colorSize i.1 - 1
    omega
  have hsum_col :
      (∑ i : X'.activeColors, Fintype.card (X'.coloredTree i).Edge) + 2 * #X'.activeColors =
        2 * (n - 1) + #X'.activeColors := by
    simp_rw [hcol_card]
    have hpt : ∀ i : X'.activeColors,
        (2 * X'.colorSize i.1 - 1) + 2 = 2 * X'.colorSize i.1 + 1 := by
      intro i
      have hpos : 1 ≤ X'.colorSize i.1 := (X'.colorSize_pos_iff i.1).mpr i.2
      omega
    have hsum1 :
        ∑ i : X'.activeColors, ((2 * X'.colorSize i.1 - 1) + 2) =
          (∑ i : X'.activeColors, (2 * X'.colorSize i.1 - 1)) + 2 * #X'.activeColors := by
      rw [Finset.sum_add_distrib]
      simp [mul_comm]
    have hsum2 :
        ∑ i : X'.activeColors, (2 * X'.colorSize i.1 + 1) =
          2 * (∑ i ∈ X'.activeColors, X'.colorSize i) + #X'.activeColors := by
      simp only [Finset.sum_add_distrib, Finset.sum_coe_sort, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
    have hsub : ∑ i ∈ X'.activeColors, X'.colorSize i = n - 1 := by
      rw [← X'.sum_colorSize]
      exact Finset.sum_subset X'.activeColors_subset fun i _ hi ↦
        X'.colorSize_eq_zero_of_notMem hi
    calc (∑ i : X'.activeColors, (2 * X'.colorSize i.1 - 1)) + 2 * #X'.activeColors
        = ∑ i : X'.activeColors, ((2 * X'.colorSize i.1 - 1) + 2) := hsum1.symm
      _ = ∑ i : X'.activeColors, (2 * X'.colorSize i.1 + 1) := Finset.sum_congr rfl fun i _ ↦ hpt i
      _ = 2 * (∑ i ∈ X'.activeColors, X'.colorSize i) + #X'.activeColors := hsum2
      _ = 2 * (n - 1) + #X'.activeColors := by rw [hsub]
  unfold Edge
  rw [Fintype.card_sum, Fintype.card_sigma, card_internalSkeletonEdge]
  omega

/-- `X'.Edge` is nonempty because $2n - 5 \ge 3$ for $n \ge 4$. -/
instance instNonemptyEdge {n : ℕ} (X' : HalfStepColoredState n) : Nonempty X'.Edge := by
  have h4 := X'.four_le_of_nonempty
  have hcard := X'.card_edge
  exact Fintype.card_pos_iff.mp (by omega)

end HalfStepColoredState

/-! ### 2. First Colored Half-Step $X \mapsto X'$ and Equation (3.2) -/

namespace ColoredCladogram

private lemma erase_insert_zero {S : Finset ℕ} {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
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

/-- First colored half-step: remove leaf $\ell \in \{1, \dots, n\}$ from a colored cladogram
$X \in \widetilde{\mathcal{C}}_n$ with $C(X) \ge 4$. If $F_{c(\ell)}(X) = 1$, color $c(\ell)$
becomes empty and is deleted from the skeleton; otherwise leaf $\ell$ is removed from the
monochromatic tree of color $c(\ell)$. -/
noncomputable def halfStep {n : ℕ} (X : ColoredCladogram n) (h4 : 4 ≤ X.numColors)
    (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) : HalfStepColoredState n :=
  let c := X.leafColor ℓ
  let C' : Finset ℕ := if X.colorSize c.1 = 1 then X.activeColors.erase c.1 else X.activeColors
  have hℓ0 : ℓ.1 ≠ 0 := by
    have hmem := ℓ.2
    simp only [Finset.mem_Icc] at hmem
    omega
  have hℓ_mem : ℓ.1 ∈ X.leafSet c.1 := X.mem_leafSet_leafColor ℓ
  have hℓ_notMem_other : ∀ j : ℕ, j ≠ c.1 → ℓ.1 ∉ X.leafSet j := by
    intro j hj hmem
    by_cases hjA : j ∈ X.activeColors
    · exact Finset.disjoint_left.mp (X.pairwiseDisjoint_leafSet hjA c.2 hj) hmem hℓ_mem
    · rw [X.leafSet_eq_empty_of_notMem j hjA] at hmem
      exact Finset.notMem_empty _ hmem
  have hC'_sub : C' ⊆ Finset.Icc 1 n := by
    dsimp only [C']
    split_ifs
    · exact (Finset.erase_subset _ _).trans X.activeColors_subset
    · exact X.activeColors_subset
  have hC'_card : 3 ≤ #C' := by
    dsimp only [C']
    split_ifs
    · rw [Finset.card_erase_of_mem c.2]
      have hA : 4 ≤ #X.activeColors := h4
      omega
    · exact X.three_le_card_activeColors
  have hmem_C' : ∀ j : ℕ, j ∈ C' ↔ j ∈ X.activeColors ∧ (j = c.1 → X.colorSize c.1 ≠ 1) := by
    intro j
    dsimp only [C']
    split_ifs with hc1
    · rw [Finset.mem_erase]
      refine ⟨fun ⟨hjc, hjA⟩ ↦ ⟨hjA, fun h ↦ absurd h hjc⟩, fun ⟨hjA, h⟩ ↦ ⟨?_, hjA⟩⟩
      intro hjc
      exact h hjc hc1
    · exact ⟨fun hjA ↦ ⟨hjA, fun _ ↦ hc1⟩, fun ⟨hjA, _⟩ ↦ hjA⟩
  { removedLeaf := ℓ
    activeColors := C'
    activeColors_subset := hC'_sub
    three_le_card_activeColors := hC'_card
    leafSet := fun j ↦ (X.leafSet j).erase ℓ.1
    leafSet_nonempty := by
      intro j hj
      obtain ⟨hjA, hne1⟩ := (hmem_C' j).mp hj
      by_cases hjc : j = c.1
      · rw [hjc] at hne1 ⊢
        have hgt : 1 < #(X.leafSet c.1) := by
          have hpos : 1 ≤ X.colorSize c.1 := (X.colorSize_pos_iff c.1).mpr c.2
          have hne := hne1 rfl
          rw [colorSize_def] at hpos hne
          omega
        rw [← Finset.card_pos, Finset.card_erase_of_mem hℓ_mem]
        omega
      · rw [Finset.erase_eq_of_notMem (hℓ_notMem_other j hjc)]
        exact X.leafSet_nonempty j hjA
    leafSet_eq_empty_of_notMem := by
      intro j hj
      by_cases hjA : j ∈ X.activeColors
      · have hjc : j = c.1 := by_contra fun hne ↦ hj ((hmem_C' j).mpr ⟨hjA, fun h ↦ absurd h hne⟩)
        have hc1 : X.colorSize c.1 = 1 :=
          by_contra fun hne1 ↦ hj ((hmem_C' j).mpr ⟨hjA, fun _ ↦ hne1⟩)
        rw [hjc, ← Finset.card_eq_zero, Finset.card_erase_of_mem hℓ_mem]
        rw [colorSize_def] at hc1
        omega
      · rw [X.leafSet_eq_empty_of_notMem j hjA, Finset.erase_empty]
    pairwiseDisjoint_leafSet := by
      intro i hi j hj hij
      exact (X.pairwiseDisjoint_leafSet ((hmem_C' i).mp hi).1 ((hmem_C' j).mp hj).1 hij).mono
        (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    biUnion_leafSet := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_erase]
      constructor
      · rintro ⟨j, hj, haℓ, haJ⟩
        refine ⟨haℓ, X.biUnion_leafSet ▸ Finset.mem_biUnion.mpr ⟨j, ((hmem_C' j).mp hj).1, haJ⟩⟩
      · rintro ⟨haℓ, haIcc⟩
        have haBi : a ∈ X.activeColors.biUnion X.leafSet := X.biUnion_leafSet.symm ▸ haIcc
        obtain ⟨j, hjA, haJ⟩ := Finset.mem_biUnion.mp haBi
        refine ⟨j, (hmem_C' j).mpr ⟨hjA, fun hjc hc1 ↦ ?_⟩, haℓ, haJ⟩
        rw [hjc] at haJ
        have hsub : X.leafSet c.1 ⊆ {ℓ.1} := by
          have hcard : #(X.leafSet c.1) = 1 := hc1
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
          have hℓx : ℓ.1 = x := Finset.mem_singleton.mp (hx ▸ hℓ_mem)
          rw [hx, hℓx]
        exact haℓ (Finset.mem_singleton.mp (hsub haJ))
    coloredTree := fun j ↦
      if hjc : j.1 = c.1 then
        have hne1 : X.colorSize c.1 ≠ 1 := ((hmem_C' j.1).mp j.2).2 hjc
        have hpos : 1 ≤ X.colorSize c.1 := (X.colorSize_pos_iff c.1).mpr c.2
        have h0c : (0 : ℕ) ∉ X.leafSet c.1 := fun hm ↦ by
          have hsub := X.leafSet_subset_icc c.1 hm
          simp only [Finset.mem_Icc] at hsub
          omega
        have hcard3 : 3 ≤ #(insert 0 (X.leafSet c.1)) := by
          rw [Finset.card_insert_of_notMem h0c]
          rw [colorSize_def] at hne1 hpos
          omega
        ((X.coloredTree c).removeLeaf hcard3 ⟨ℓ.1, Finset.mem_insert_of_mem hℓ_mem⟩).cast
          (by rw [erase_insert_zero hℓ0, hjc])
      else
        have hjA : j.1 ∈ X.activeColors := ((hmem_C' j.1).mp j.2).1
        (X.coloredTree ⟨j.1, hjA⟩).cast
          (by rw [Finset.erase_eq_of_notMem (hℓ_notMem_other j.1 hjc)])
    skeleton :=
      if hc1 : X.colorSize c.1 = 1 then
        (X.skeleton.removeLeaf (by have hA : 4 ≤ #X.activeColors := h4; omega) c).cast
          (by simp [C', hc1])
      else
        X.skeleton.cast (by simp [C', hc1]) }

/-- Color sizes after `X.halfStep h4 ℓ`: color `X.leafColor ℓ` drops by $1$, and all other
colors keep their exact size. -/
theorem colorSize_halfStep {n : ℕ} (X : ColoredCladogram n) (h4 : 4 ≤ X.numColors)
    (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) (j : ℕ) :
    (X.halfStep h4 ℓ).colorSize j =
      if j = (X.leafColor ℓ).1 then X.colorSize j - 1 else X.colorSize j := by
  dsimp only [halfStep, HalfStepColoredState.colorSize]
  split_ifs with hjc
  · rw [hjc]
    exact Finset.card_erase_of_mem (X.mem_leafSet_leafColor ℓ)
  · rw [Finset.erase_eq_of_notMem]
    · rfl
    · intro hmem
      by_cases hjA : j ∈ X.activeColors
      · exact Finset.disjoint_left.mp
          (X.pairwiseDisjoint_leafSet hjA (X.leafColor ℓ).2 hjc) hmem (X.mem_leafSet_leafColor ℓ)
      · rw [X.leafSet_eq_empty_of_notMem j hjA] at hmem
        exact Finset.notMem_empty _ hmem

/-- Pointwise change of $\varphi$ in the first half-step when removing leaf $\ell$:
$\varphi(X') - \varphi(X) = -2 F_{c(\ell)}(X) + 1$. -/
theorem phi_halfStep_sub_phi {n : ℕ} (X : ColoredCladogram n) (h4 : 4 ≤ X.numColors)
    (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) :
    ((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ) =
      -2 * (X.colorSize (X.leafColor ℓ).1 : ℝ) + 1 := by
  let c := X.leafColor ℓ
  have hc_icc : c.1 ∈ Finset.Icc 1 n := X.activeColors_subset c.2
  have hc_pos : 1 ≤ X.colorSize c.1 := (X.colorSize_pos_iff c.1).mpr c.2
  have hdiff_sum :
      ((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ) =
        ∑ j ∈ Finset.Icc 1 n,
          (((X.halfStep h4 ℓ).colorSize j : ℝ) ^ 2 - (X.colorSize j : ℝ) ^ 2) := by
    simp only [HalfStepColoredState.phi_def, phi_def, Nat.cast_sum, Nat.cast_pow,
      Finset.sum_sub_distrib]
  rw [hdiff_sum, Finset.sum_eq_single c.1]
  · simp only [colorSize_halfStep, c, ↓reduceIte, Nat.cast_sub hc_pos]
    push_cast
    ring
  · intro j _ hjc
    simp only [colorSize_halfStep, c, hjc, ↓reduceIte, sub_self]
  · intro hnot
    exact absurd hc_icc hnot

/-- Expected change of $\varphi$ in the first colored half-step:
$$
  \frac{1}{n} \sum_{\ell=1}^n \big(\varphi(X') - \varphi(X)\big) = -\frac{2\varphi(X)}{n} + 1.
$$ -/
theorem expectedPhiDrift_halfStep {n : ℕ} (X : ColoredCladogram n) (h4 : 4 ≤ X.numColors) :
    (1 / (n : ℝ)) * ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
      (((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ)) =
      -2 * (X.phi : ℝ) / (n : ℝ) + 1 := by
  have hn4 : 4 ≤ n := h4.trans X.numColors_le
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  simp_rw [phi_halfStep_sub_phi X h4]
  have hfiber :
      (∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}, (-2 * (X.colorSize (X.leafColor ℓ).1 : ℝ) + 1)) =
        ∑ i ∈ X.activeColors,
          (X.colorSize i : ℝ) * (-2 * (X.colorSize i : ℝ) + 1) := by
    have hsplit := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset {a : ℕ // a ∈ Finset.Icc 1 n}))
      (t := X.activeColors) (g := fun ℓ ↦ (X.leafColor ℓ).1)
      (fun ℓ _ ↦ (X.leafColor ℓ).2)
      (fun ℓ ↦ (-2 * (X.colorSize (X.leafColor ℓ).1 : ℝ) + 1))
    rw [← hsplit]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hcongr :
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : {a : ℕ // a ∈ Finset.Icc 1 n} ↦ (X.leafColor ℓ).1 = i),
          (-2 * (X.colorSize (X.leafColor ℓ).1 : ℝ) + 1) =
        ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : {a : ℕ // a ∈ Finset.Icc 1 n} ↦ (X.leafColor ℓ).1 = i),
          (-2 * (X.colorSize i : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hli : (X.leafColor ℓ).1 = i := (Finset.mem_filter.mp hℓ).2
      rw [hli]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_eq :
        #(Finset.univ.filter (fun ℓ : {a : ℕ // a ∈ Finset.Icc 1 n} ↦ (X.leafColor ℓ).1 = i)) =
          X.colorSize i := by
      rw [colorSize_def]
      refine Finset.card_bij
        (fun (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) _ ↦ ℓ.1)
        (fun ℓ hℓ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ?_)
      · have hli : (X.leafColor ℓ).1 = i := (Finset.mem_filter.mp hℓ).2
        exact hli ▸ X.mem_leafSet_leafColor ℓ
      · have ha_icc : a ∈ Finset.Icc 1 n := X.leafSet_subset_icc i ha
        refine ⟨⟨a, ha_icc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hcol : X.leafColor ⟨a, ha_icc⟩ = ⟨i, hi⟩ :=
          (X.leafColor_eq_iff ⟨a, ha_icc⟩ ⟨i, hi⟩).mpr ha
        exact congrArg Subtype.val hcol
    exact congrArg Nat.cast hcard_eq
  rw [hfiber]
  have hsum_active :
      ∑ i ∈ X.activeColors, (X.colorSize i : ℝ) * (-2 * (X.colorSize i : ℝ) + 1) =
        ∑ i ∈ Finset.Icc 1 n, (X.colorSize i : ℝ) * (-2 * (X.colorSize i : ℝ) + 1) := by
    refine Finset.sum_subset X.activeColors_subset fun i _ hi ↦ ?_
    simp [X.colorSize_eq_zero_of_notMem hi]
  rw [hsum_active]
  have hexpand :
      ∑ i ∈ Finset.Icc 1 n, (X.colorSize i : ℝ) * (-2 * (X.colorSize i : ℝ) + 1) =
        -2 * (X.phi : ℝ) + (n : ℝ) := by
    have hpt : ∀ i ∈ Finset.Icc 1 n,
        (X.colorSize i : ℝ) * (-2 * (X.colorSize i : ℝ) + 1) =
          -2 * ((X.colorSize i : ℝ) * (X.colorSize i : ℝ)) + (X.colorSize i : ℝ) := fun i _ ↦ by
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum1 : ∑ i ∈ Finset.Icc 1 n, (X.colorSize i : ℝ) * (X.colorSize i : ℝ) = (X.phi : ℝ) := by
      simp only [phi_def, Nat.cast_sum, sq]
      refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    have hsum2 : ∑ i ∈ Finset.Icc 1 n, (X.colorSize i : ℝ) = (n : ℝ) := by
      exact_mod_cast X.sum_colorSize
    rw [hsum1, hsum2]
  rw [hexpand]
  field_simp

end ColoredCladogram

/-! ### 3. Second Colored Half-Step $(X', e) \mapsto X''$ and Equation (3.3) -/

namespace HalfStepColoredState

/-- The canonical unused color $c_{\mathrm{new}} = \min(\{1, \dots, n\} \setminus C')$ assigned
when reinserting the removed leaf onto an uncolored skeleton edge. -/
def nextUnusedColor {n : ℕ} (X' : HalfStepColoredState n) :
    {c : ℕ // c ∈ Finset.Icc 1 n \ X'.activeColors} :=
  have hne : (Finset.Icc 1 n \ X'.activeColors).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset X'.activeColors_subset, Nat.card_Icc]
    have hle := X'.numColors_le_sub_one
    have h4 := X'.four_le_of_nonempty
    change n - X'.numColors > 0
    omega
  ⟨(Finset.Icc 1 n \ X'.activeColors).min' hne, Finset.min'_mem _ hne⟩

/-- Definitional unfolding of `HalfStepColoredState.nextUnusedColor`. -/
theorem nextUnusedColor_def {n : ℕ} (X' : HalfStepColoredState n)
    (hne : (Finset.Icc 1 n \ X'.activeColors).Nonempty) :
    X'.nextUnusedColor.1 = (Finset.Icc 1 n \ X'.activeColors).min' hne := rfl

/-- If two half-step states have identical `activeColors`, they choose the same unused color. -/
theorem nextUnusedColor_val_eq_of_activeColors_eq {n : ℕ} {X' Y' : HalfStepColoredState n}
    (hC : X'.activeColors = Y'.activeColors) :
    X'.nextUnusedColor.1 = Y'.nextUnusedColor.1 := by
  simp only [nextUnusedColor, hC]

/-- Second colored half-step: reinsert `X'.removedLeaf` onto edge `e : X'.Edge`. If `e` has
color $i \in C'$, the leaf joins $\mathcal{P}_i(X')$; if `e` is an uncolored skeleton edge, the
leaf receives the canonical unused color `X'.nextUnusedColor` and is inserted on `e` in
`X'.skeleton`. -/
noncomputable def insertColorLeaf {n : ℕ} (X' : HalfStepColoredState n) (e : X'.Edge) :
    ColoredCladogram n :=
  match e with
  | .inl ⟨i, ei⟩ =>
      have hℓ_notMem_other : ∀ j : ℕ, j ≠ i.1 → X'.removedLeaf.1 ∉ X'.leafSet j := by
        intro j hj hm
        have hsub := X'.leafSet_subset_erase j hm
        exact (Finset.mem_erase.mp hsub).1 rfl
      have hℓ_notMem_i : X'.removedLeaf.1 ∉ insert 0 (X'.leafSet i.1) := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨?_, fun hm ↦ (Finset.mem_erase.mp (X'.leafSet_subset_erase i.1 hm)).1 rfl⟩
        have hmem := X'.removedLeaf.2
        simp only [Finset.mem_Icc] at hmem
        omega
      { activeColors := X'.activeColors
        activeColors_subset := X'.activeColors_subset
        three_le_card_activeColors := X'.three_le_card_activeColors
        leafSet := fun j ↦ if j = i.1 then insert X'.removedLeaf.1 (X'.leafSet j) else X'.leafSet j
        leafSet_nonempty := by
          intro j hj
          split_ifs
          · exact Finset.insert_nonempty _ _
          · exact X'.leafSet_nonempty j hj
        leafSet_eq_empty_of_notMem := by
          intro j hj
          have hji : j ≠ i.1 := fun h ↦ hj (h ▸ i.2)
          simp only [hji, ↓reduceIte, X'.leafSet_eq_empty_of_notMem j hj]
        pairwiseDisjoint_leafSet := by
          intro j₁ hj₁ j₂ hj₂ hj₁₂
          dsimp only [Function.onFun]
          by_cases h1 : j₁ = i.1
          · rw [h1] at hj₁ hj₁₂ ⊢
            simp only [↓reduceIte, hj₁₂.symm]
            exact Finset.disjoint_insert_left.mpr
              ⟨hℓ_notMem_other j₂ hj₁₂.symm, X'.pairwiseDisjoint_leafSet hj₁ hj₂ hj₁₂⟩
          · simp only [h1, ↓reduceIte]
            by_cases h2 : j₂ = i.1
            · rw [h2] at hj₂ hj₁₂ ⊢
              simp only [↓reduceIte]
              exact Finset.disjoint_insert_right.mpr
                ⟨hℓ_notMem_other j₁ hj₁₂, X'.pairwiseDisjoint_leafSet hj₁ hj₂ hj₁₂⟩
            · simp only [h2, ↓reduceIte]
              exact X'.pairwiseDisjoint_leafSet hj₁ hj₂ hj₁₂
        biUnion_leafSet := by
          ext a
          simp only [Finset.mem_biUnion]
          constructor
          · rintro ⟨j, hj, ha⟩
            split_ifs at ha with hji
            · rcases Finset.mem_insert.mp ha with rfl | haJ
              · exact X'.removedLeaf.2
              · exact X'.leafSet_subset_icc j haJ
            · exact X'.leafSet_subset_icc j ha
          · intro ha
            by_cases haℓ : a = X'.removedLeaf.1
            · subst haℓ
              exact ⟨i.1, i.2, by simp⟩
            · have haEr : a ∈ (Finset.Icc 1 n).erase X'.removedLeaf.1 :=
                Finset.mem_erase.mpr ⟨haℓ, ha⟩
              rw [← X'.biUnion_leafSet, Finset.mem_biUnion] at haEr
              obtain ⟨j, hj, haJ⟩ := haEr
              refine ⟨j, hj, ?_⟩
              split_ifs
              · exact Finset.mem_insert_of_mem haJ
              · exact haJ
        coloredTree := fun j ↦
          if hji : j = i then
            ((X'.coloredTree i).insertLeaf hℓ_notMem_i ei).cast
              (by simp only [hji, ↓reduceIte, Finset.insert_comm])
          else
            have hji' : j.1 ≠ i.1 := fun h ↦ hji (Subtype.ext h)
            (X'.coloredTree j).cast (by simp only [hji', ↓reduceIte])
        skeleton := X'.skeleton }
  | .inr e0 =>
      let cNew := X'.nextUnusedColor
      have hcNew_icc : cNew.1 ∈ Finset.Icc 1 n := (Finset.mem_sdiff.mp cNew.2).1
      have hcNew_notMem : cNew.1 ∉ X'.activeColors := (Finset.mem_sdiff.mp cNew.2).2
      { activeColors := insert cNew.1 X'.activeColors
        activeColors_subset := Finset.insert_subset hcNew_icc X'.activeColors_subset
        three_le_card_activeColors := by
          rw [Finset.card_insert_of_notMem hcNew_notMem]
          have h3 := X'.three_le_card_activeColors
          omega
        leafSet := fun j ↦ if j = cNew.1 then {X'.removedLeaf.1} else X'.leafSet j
        leafSet_nonempty := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjA
          · simp
          · have hjc : j ≠ cNew.1 := fun h ↦ hcNew_notMem (h ▸ hjA)
            simp only [hjc, ↓reduceIte]
            exact X'.leafSet_nonempty j hjA
        leafSet_eq_empty_of_notMem := by
          intro j hj
          simp only [Finset.mem_insert, not_or] at hj
          simp only [hj.1, ↓reduceIte, X'.leafSet_eq_empty_of_notMem j hj.2]
        pairwiseDisjoint_leafSet := by
          intro j₁ hj₁ j₂ hj₂ hj₁₂
          dsimp only [Function.onFun]
          by_cases h1 : j₁ = cNew.1
          · rw [h1] at hj₁₂ ⊢
            simp only [↓reduceIte, hj₁₂.symm]
            refine Finset.disjoint_singleton_left.mpr fun hm ↦ ?_
            exact (Finset.mem_erase.mp (X'.leafSet_subset_erase j₂ hm)).1 rfl
          · simp only [h1, ↓reduceIte]
            by_cases h2 : j₂ = cNew.1
            · rw [h2] at hj₁₂ ⊢
              simp only [↓reduceIte]
              refine Finset.disjoint_singleton_right.mpr fun hm ↦ ?_
              exact (Finset.mem_erase.mp (X'.leafSet_subset_erase j₁ hm)).1 rfl
            · simp only [h2, ↓reduceIte]
              have hj₁A : j₁ ∈ X'.activeColors := (Finset.mem_insert.mp hj₁).resolve_left h1
              have hj₂A : j₂ ∈ X'.activeColors := (Finset.mem_insert.mp hj₂).resolve_left h2
              exact X'.pairwiseDisjoint_leafSet hj₁A hj₂A hj₁₂
        biUnion_leafSet := by
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_insert]
          constructor
          · rintro ⟨j, rfl | hjA, ha⟩
            · simp only [↓reduceIte, Finset.mem_singleton] at ha
              subst ha
              exact X'.removedLeaf.2
            · have hjc : j ≠ cNew.1 := fun h ↦ hcNew_notMem (h ▸ hjA)
              simp only [hjc, ↓reduceIte] at ha
              exact X'.leafSet_subset_icc j ha
          · intro ha
            by_cases haℓ : a = X'.removedLeaf.1
            · subst haℓ
              exact ⟨cNew.1, Or.inl rfl, by simp⟩
            · have haEr : a ∈ (Finset.Icc 1 n).erase X'.removedLeaf.1 :=
                Finset.mem_erase.mpr ⟨haℓ, ha⟩
              rw [← X'.biUnion_leafSet, Finset.mem_biUnion] at haEr
              obtain ⟨j, hjA, haJ⟩ := haEr
              have hjc : j ≠ cNew.1 := fun h ↦ hcNew_notMem (h ▸ hjA)
              exact ⟨j, Or.inr hjA, by simpa only [hjc, ↓reduceIte]⟩
        coloredTree := fun j ↦
          if hjc : j.1 = cNew.1 then
            (Cladogram.nonempty_of_two_le_card
              (L := insert 0 (if j.1 = cNew.1 then {X'.removedLeaf.1} else X'.leafSet j.1))
              (by
                have hℓ0 : (0 : ℕ) ∉ ({X'.removedLeaf.1} : Finset ℕ) := by
                  have hmem := X'.removedLeaf.2
                  simp only [Finset.mem_Icc, Finset.mem_singleton] at hmem ⊢
                  omega
                simp [hjc, Finset.card_insert_of_notMem hℓ0])).some
          else
            have hjA : j.1 ∈ X'.activeColors := (Finset.mem_insert.mp j.2).resolve_left hjc
            (X'.coloredTree ⟨j.1, hjA⟩).cast (by simp only [hjc, ↓reduceIte])
        skeleton := X'.skeleton.insertLeaf hcNew_notMem e0.1 }

/-- Color sizes after inserting onto a colored edge `.inl ⟨i, ei⟩`: color `i` increases by $1$
and all other colors are unchanged. -/
theorem colorSize_insertColorLeaf_inl {n : ℕ} (X' : HalfStepColoredState n)
    (i : X'.activeColors) (ei : (X'.coloredTree i).Edge) (j : ℕ) :
    (X'.insertColorLeaf (.inl ⟨i, ei⟩)).colorSize j =
      if j = i.1 then X'.colorSize j + 1 else X'.colorSize j := by
  rw [ColoredCladogram.colorSize_def]
  dsimp only [insertColorLeaf]
  split_ifs with hji
  · rw [hji]
    have hnot : X'.removedLeaf.1 ∉ X'.leafSet i.1 := fun hm ↦
      (Finset.mem_erase.mp (X'.leafSet_subset_erase i.1 hm)).1 rfl
    exact Finset.card_insert_of_notMem hnot
  · rfl

/-- Color sizes after inserting onto an uncolored skeleton edge `.inr e0`: `X'.nextUnusedColor`
becomes size $1$ and all other colors are unchanged. -/
theorem colorSize_insertColorLeaf_inr {n : ℕ} (X' : HalfStepColoredState n)
    (e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors) (j : ℕ) :
    (X'.insertColorLeaf (.inr e0)).colorSize j =
      if j = X'.nextUnusedColor.1 then 1 else X'.colorSize j := by
  rw [ColoredCladogram.colorSize_def]
  dsimp only [insertColorLeaf]
  split_ifs <;> rfl

/-- Pointwise change of $\varphi$ when reinserting onto a colored edge of color $i$:
$\varphi(X'') - \varphi(X') = 2 F'_i(X') + 1$. -/
theorem phi_insertColorLeaf_inl_sub_phi {n : ℕ} (X' : HalfStepColoredState n)
    (i : X'.activeColors) (ei : (X'.coloredTree i).Edge) :
    ((X'.insertColorLeaf (.inl ⟨i, ei⟩)).phi : ℝ) - (X'.phi : ℝ) =
      2 * (X'.colorSize i.1 : ℝ) + 1 := by
  have hi_icc : i.1 ∈ Finset.Icc 1 n := X'.activeColors_subset i.2
  have hdiff_sum :
      ((X'.insertColorLeaf (.inl ⟨i, ei⟩)).phi : ℝ) - (X'.phi : ℝ) =
        ∑ j ∈ Finset.Icc 1 n,
          (((X'.insertColorLeaf (.inl ⟨i, ei⟩)).colorSize j : ℝ) ^ 2 -
            (X'.colorSize j : ℝ) ^ 2) := by
    simp only [ColoredCladogram.phi_def, phi_def, Nat.cast_sum, Nat.cast_pow,
      Finset.sum_sub_distrib]
  rw [hdiff_sum, Finset.sum_eq_single i.1]
  · simp only [colorSize_insertColorLeaf_inl, ↓reduceIte]
    push_cast
    ring
  · intro j _ hji
    simp only [colorSize_insertColorLeaf_inl, hji, ↓reduceIte, sub_self]
  · intro hnot
    exact absurd hi_icc hnot

/-- Pointwise change of $\varphi$ when reinserting onto an uncolored skeleton edge:
$\varphi(X'') - \varphi(X') = 1$. -/
theorem phi_insertColorLeaf_inr_sub_phi {n : ℕ} (X' : HalfStepColoredState n)
    (e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors) :
    ((X'.insertColorLeaf (.inr e0)).phi : ℝ) - (X'.phi : ℝ) = 1 := by
  let cNew := X'.nextUnusedColor
  have hc_icc : cNew.1 ∈ Finset.Icc 1 n := (Finset.mem_sdiff.mp cNew.2).1
  have hc_notMem : cNew.1 ∉ X'.activeColors := (Finset.mem_sdiff.mp cNew.2).2
  have hc_zero : X'.colorSize cNew.1 = 0 := X'.colorSize_eq_zero_of_notMem hc_notMem
  have hdiff_sum :
      ((X'.insertColorLeaf (.inr e0)).phi : ℝ) - (X'.phi : ℝ) =
        ∑ j ∈ Finset.Icc 1 n,
          (((X'.insertColorLeaf (.inr e0)).colorSize j : ℝ) ^ 2 - (X'.colorSize j : ℝ) ^ 2) := by
    simp only [ColoredCladogram.phi_def, phi_def, Nat.cast_sum, Nat.cast_pow,
      Finset.sum_sub_distrib]
  rw [hdiff_sum, Finset.sum_eq_single cNew.1]
  · simp only [colorSize_insertColorLeaf_inr, cNew, ↓reduceIte, hc_zero]
    norm_num
  · intro j _ hjc
    simp only [colorSize_insertColorLeaf_inr, cNew, hjc, ↓reduceIte, sub_self]
  · intro hnot
    exact absurd hc_icc hnot

/-- Conditional expected change of $\varphi$ in the second colored half-step given $X'$:
$$
  \frac{1}{2n - 5} \sum_{e \in E(X')} \big(\varphi(X'') - \varphi(X')\big)
  = 1 + \frac{4\varphi(X')}{2n - 5} - \frac{2(n - 1)}{2n - 5}.
$$ -/
theorem expectedPhiDrift_secondHalfStep {n : ℕ} (X' : HalfStepColoredState n) :
    (1 / ((2 * n - 5 : ℕ) : ℝ)) * ∑ e : X'.Edge,
      (((X'.insertColorLeaf e).phi : ℝ) - (X'.phi : ℝ)) =
      1 + 4 * (X'.phi : ℝ) / ((2 * n - 5 : ℕ) : ℝ) -
        2 * ((n - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ) := by
  classical
  have h4 : 4 ≤ n := X'.four_le_of_nonempty
  have h2n5_pos : 0 < 2 * n - 5 := by omega
  have h2n5_ne : ((2 * n - 5 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcol_card : ∀ i : X'.activeColors,
      (Fintype.card (X'.coloredTree i).Edge : ℝ) = 2 * (X'.colorSize i.1 : ℝ) - 1 := by
    intro i
    have h0 : (0 : ℕ) ∉ X'.leafSet i.1 := fun hm ↦ by
      have hsub := X'.leafSet_subset_icc i.1 hm
      simp only [Finset.mem_Icc] at hsub
      omega
    have hpos : 1 ≤ X'.colorSize i.1 := (X'.colorSize_pos_iff i.1).mpr i.2
    have hnat : Fintype.card (X'.coloredTree i).Edge = 2 * X'.colorSize i.1 - 1 := by
      rw [Cladogram.card_edge, Finset.card_insert_of_notMem h0]
      change 2 * (X'.colorSize i.1 + 1) - 3 = 2 * X'.colorSize i.1 - 1
      omega
    rw [hnat, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hsum_edges :
      (∑ e : X'.Edge, (((X'.insertColorLeaf e).phi : ℝ) - (X'.phi : ℝ))) =
        ((2 * n - 5 : ℕ) : ℝ) +
          ∑ i ∈ X'.activeColors, (2 * (X'.colorSize i : ℝ) - 1) * (2 * (X'.colorSize i : ℝ)) := by
    unfold Edge
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp_rw [phi_insertColorLeaf_inl_sub_phi X', phi_insertColorLeaf_inr_sub_phi X']
    have hinl :
        ∑ i : X'.activeColors, ∑ _ei : (X'.coloredTree i).Edge, (2 * (X'.colorSize i.1 : ℝ) + 1) =
          (∑ i ∈ X'.activeColors, (2 * (X'.colorSize i : ℝ) - 1)) +
            ∑ i ∈ X'.activeColors, (2 * (X'.colorSize i : ℝ) - 1) * (2 * (X'.colorSize i : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcol_card]
      rw [Finset.sum_coe_sort X'.activeColors
        (fun i ↦ (2 * (X'.colorSize i : ℝ) - 1) * (2 * (X'.colorSize i : ℝ) + 1)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hinr :
        (∑ _e0 : InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors, (1 : ℝ)) =
          (Fintype.card (InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors) : ℝ) := by
      simp
    have hcard_split :
        ((2 * n - 5 : ℕ) : ℝ) =
          (∑ i ∈ X'.activeColors, (2 * (X'.colorSize i : ℝ) - 1)) +
            (Fintype.card
              (InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors) : ℝ) := by
      have hnat :
          (2 * n - 5 : ℕ) =
            (∑ i : X'.activeColors, Fintype.card (X'.coloredTree i).Edge) +
              Fintype.card (InternalSkeletonEdge X'.skeleton X'.three_le_card_activeColors) := by
        rw [← Fintype.card_sigma, ← Fintype.card_sum]
        exact X'.card_edge.symm
      rw [hnat, Nat.cast_add, Nat.cast_sum]
      simp only [hcol_card]
      rw [Finset.sum_coe_sort X'.activeColors (fun i ↦ 2 * (X'.colorSize i : ℝ) - 1)]
    rw [hinl, hinr, hcard_split]
    ring
  have hsum_active :
      ∑ i ∈ X'.activeColors, (2 * (X'.colorSize i : ℝ) - 1) * (2 * (X'.colorSize i : ℝ)) =
        ∑ i ∈ Finset.Icc 1 n, (2 * (X'.colorSize i : ℝ) - 1) * (2 * (X'.colorSize i : ℝ)) := by
    refine Finset.sum_subset X'.activeColors_subset fun i _ hi ↦ ?_
    simp [X'.colorSize_eq_zero_of_notMem hi]
  have hexpand :
      ∑ i ∈ Finset.Icc 1 n, (2 * (X'.colorSize i : ℝ) - 1) * (2 * (X'.colorSize i : ℝ)) =
        4 * (X'.phi : ℝ) - 2 * ((n - 1 : ℕ) : ℝ) := by
    have hpt : ∀ i ∈ Finset.Icc 1 n,
        (2 * (X'.colorSize i : ℝ) - 1) * (2 * (X'.colorSize i : ℝ)) =
          4 * ((X'.colorSize i : ℝ) * (X'.colorSize i : ℝ)) -
            2 * (X'.colorSize i : ℝ) := fun i _ ↦ by
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hphi_r :
        ∑ i ∈ Finset.Icc 1 n, (X'.colorSize i : ℝ) * (X'.colorSize i : ℝ) = (X'.phi : ℝ) := by
      simp only [phi_def, Nat.cast_sum, sq]
      refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    have hsum_r : ∑ i ∈ Finset.Icc 1 n, (X'.colorSize i : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast X'.sum_colorSize
    rw [hphi_r, hsum_r]
  rw [hsum_edges, hsum_active, hexpand]
  field_simp
  ring

end HalfStepColoredState

/-! ### 4. Colored Markov Chain Transition Kernel and Lemma 3.1 -/

/-- One-step transition probability $P_{\mathrm{col}}(X, Y)$ of the colored cladogram chain.
When $C(X) \ge 4$, $X$ picks a uniform leaf $\ell \in \{1, \dots, n\}$ and a uniform edge
$e \in E(X')$ and moves to `(X.halfStep h4 ℓ).insertColorLeaf e`; when $C(X) = 3$, $X$ stays
absorbed in the $3$-color locus. -/
noncomputable def coloredStepProb {n : ℕ} (X Y : ColoredCladogram n) : ℝ :=
  if h4 : 4 ≤ X.numColors then
    (1 / ((n * (2 * n - 5) : ℕ) : ℝ)) *
      ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
        ((Finset.univ.filter fun e : (X.halfStep h4 ℓ).Edge ↦
          (X.halfStep h4 ℓ).insertColorLeaf e = Y).card : ℝ)
  else
    if X = Y then 1 else 0

/-- Evaluation of `coloredStepProb` when $C(X) \ge 4$. -/
theorem coloredStepProb_of_four_le {n : ℕ} {X : ColoredCladogram n} (h4 : 4 ≤ X.numColors)
    (Y : ColoredCladogram n) :
    coloredStepProb X Y =
      (1 / ((n * (2 * n - 5) : ℕ) : ℝ)) *
        ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
          ((Finset.univ.filter fun e : (X.halfStep h4 ℓ).Edge ↦
            (X.halfStep h4 ℓ).insertColorLeaf e = Y).card : ℝ) := by
  simp [coloredStepProb, h4]

/-- Evaluation of `coloredStepProb` when $C(X) < 4$ ($C(X) = 3$): the chain stays at $X$. -/
theorem coloredStepProb_of_not_four_le {n : ℕ} {X : ColoredCladogram n}
    (h4 : ¬ 4 ≤ X.numColors) (Y : ColoredCladogram n) :
    coloredStepProb X Y = if X = Y then 1 else 0 := by
  simp [coloredStepProb, h4]

/-- Transition matrix of the colored Markov chain on $\widetilde{\mathcal{C}}_n$. -/
noncomputable def coloredMatrix (n : ℕ) :
    Matrix (ColoredCladogram n) (ColoredCladogram n) ℝ :=
  fun X Y ↦ coloredStepProb X Y

/-- Entrywise evaluation of `coloredMatrix`. -/
@[simp]
theorem coloredMatrix_apply (n : ℕ) (X Y : ColoredCladogram n) :
    coloredMatrix n X Y = coloredStepProb X Y := rfl

/-- `coloredMatrix n` is a row-stochastic transition matrix for every $n \ge 4$. -/
theorem isStochasticMatrix_coloredMatrix {n : ℕ} (hn : 4 ≤ n) :
    IsStochasticMatrix (coloredMatrix n) := by
  classical
  refine ⟨fun X Y ↦ ?_, fun X ↦ ?_⟩
  · dsimp only [coloredMatrix, coloredStepProb]
    split_ifs <;> positivity
  · dsimp only [coloredMatrix, coloredStepProb]
    split_ifs with h4
    · rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
          (∑ Y : ColoredCladogram n,
            ((Finset.univ.filter fun e : (X.halfStep h4 ℓ).Edge ↦
              (X.halfStep h4 ℓ).insertColorLeaf e = Y).card : ℝ)) =
            ((2 * n - 5 : ℕ) : ℝ) := by
        intro ℓ
        norm_cast
        have hpart :
            ∑ Y : ColoredCladogram n,
              (Finset.univ.filter fun e : (X.halfStep h4 ℓ).Edge ↦
                (X.halfStep h4 ℓ).insertColorLeaf e = Y).card =
              Fintype.card (X.halfStep h4 ℓ).Edge := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext e
            simp
          · intro Y₁ _ Y₂ _ hne
            exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
        rw [hpart, (X.halfStep h4 ℓ).card_edge]
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
        add_tsub_cancel_right, nsmul_eq_mul, Nat.cast_mul]
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have h2n5_ne : ((2 * n - 5 : ℕ) : ℝ) ≠ 0 := by
        have : 0 < 2 * n - 5 := by omega
        positivity
      field_simp
    · simp

/-- Expected one-step drift $\mathbb{E}_X[\varphi(X'') - \varphi(X)]$ of $\varphi$ from
$X \in \widetilde{\mathcal{C}}_n$. -/
noncomputable def expectedPhiDrift {n : ℕ} (X : ColoredCladogram n) : ℝ :=
  ∑ Y : ColoredCladogram n, coloredMatrix n X Y * ((Y.phi : ℝ) - (X.phi : ℝ))

/-- Definitional unfolding of `expectedPhiDrift`. -/
theorem expectedPhiDrift_def {n : ℕ} (X : ColoredCladogram n) :
    expectedPhiDrift X =
      ∑ Y : ColoredCladogram n, coloredMatrix n X Y * ((Y.phi : ℝ) - (X.phi : ℝ)) := rfl

/-- Exact formula for the one-step expected drift of $\varphi$: for every
$X \in \widetilde{\mathcal{C}}_n$ with $C(X) \ge 4$,
$$
  \mathbb{E}_X[\varphi(X'') - \varphi(X)]
  = \frac{2n - 4}{2n - 5} + \varphi(X) \frac{2}{n(2n - 5)}.
$$ -/
theorem expectedPhiDrift_eq {n : ℕ} (X : ColoredCladogram n) (h4 : 4 ≤ X.numColors) :
    expectedPhiDrift X =
      ((2 * n - 4 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ) +
        (X.phi : ℝ) * (2 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) := by
  classical
  have hn4 : 4 ≤ n := h4.trans X.numColors_le
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h2n5_pos : 0 < 2 * n - 5 := by omega
  have h2n5_ne : ((2 * n - 5 : ℕ) : ℝ) ≠ 0 := by positivity
  have hexpand :
      expectedPhiDrift X =
        (1 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) *
          ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
            ∑ e : (X.halfStep h4 ℓ).Edge,
              ((((X.halfStep h4 ℓ).insertColorLeaf e).phi : ℝ) - (X.phi : ℝ)) := by
    dsimp only [expectedPhiDrift, coloredMatrix, coloredStepProb]
    simp only [h4, ↓reduceDIte, Nat.cast_mul, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hfib :
        ∑ Y : ColoredCladogram n,
          ((Finset.univ.filter fun e : (X.halfStep h4 ℓ).Edge ↦
            (X.halfStep h4 ℓ).insertColorLeaf e = Y).card : ℝ) *
            ((Y.phi : ℝ) - (X.phi : ℝ)) =
        ∑ e : (X.halfStep h4 ℓ).Edge,
          ((((X.halfStep h4 ℓ).insertColorLeaf e).phi : ℝ) - (X.phi : ℝ)) := by
      have hsplit := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (X.halfStep h4 ℓ).Edge))
        (t := (Finset.univ : Finset (ColoredCladogram n)))
        (g := fun e ↦ (X.halfStep h4 ℓ).insertColorLeaf e)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun e ↦ (((X.halfStep h4 ℓ).insertColorLeaf e).phi : ℝ) - (X.phi : ℝ))
      rw [← hsplit]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      have hcongr :
          ∑ e ∈ Finset.univ.filter (fun e : (X.halfStep h4 ℓ).Edge ↦
            (X.halfStep h4 ℓ).insertColorLeaf e = Y),
            ((((X.halfStep h4 ℓ).insertColorLeaf e).phi : ℝ) - (X.phi : ℝ)) =
          ∑ _e ∈ Finset.univ.filter (fun e : (X.halfStep h4 ℓ).Edge ↦
            (X.halfStep h4 ℓ).insertColorLeaf e = Y),
            ((Y.phi : ℝ) - (X.phi : ℝ)) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have heY : (X.halfStep h4 ℓ).insertColorLeaf e = Y := (Finset.mem_filter.mp he).2
        rw [heY]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    exact hfib
  rw [hexpand]
  have hinner : ∀ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
      (∑ e : (X.halfStep h4 ℓ).Edge,
        ((((X.halfStep h4 ℓ).insertColorLeaf e).phi : ℝ) - (X.phi : ℝ))) =
      ((2 * n - 5 : ℕ) : ℝ) *
        ((((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ)) +
          1 + 4 * ((X.halfStep h4 ℓ).phi : ℝ) / ((2 * n - 5 : ℕ) : ℝ) -
            2 * ((n - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ)) := by
    intro ℓ
    have h2 := (X.halfStep h4 ℓ).expectedPhiDrift_secondHalfStep
    have hsplit :
        ∑ e : (X.halfStep h4 ℓ).Edge,
          ((((X.halfStep h4 ℓ).insertColorLeaf e).phi : ℝ) - (X.phi : ℝ)) =
        (∑ e : (X.halfStep h4 ℓ).Edge,
          ((((X.halfStep h4 ℓ).insertColorLeaf e).phi : ℝ) - ((X.halfStep h4 ℓ).phi : ℝ))) +
        ∑ _e : (X.halfStep h4 ℓ).Edge, (((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    have hsum_e :
        ∑ e : (X.halfStep h4 ℓ).Edge,
          ((((X.halfStep h4 ℓ).insertColorLeaf e).phi : ℝ) - ((X.halfStep h4 ℓ).phi : ℝ)) =
        ((2 * n - 5 : ℕ) : ℝ) *
          (1 + 4 * ((X.halfStep h4 ℓ).phi : ℝ) / ((2 * n - 5 : ℕ) : ℝ) -
            2 * ((n - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ)) := by
      rw [← h2]
      field_simp
    have hconst_e :
        (∑ _e : (X.halfStep h4 ℓ).Edge, (((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ))) =
          ((2 * n - 5 : ℕ) : ℝ) * (((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, (X.halfStep h4 ℓ).card_edge, nsmul_eq_mul]
    rw [hsplit, hsum_e, hconst_e]
    ring
  simp_rw [hinner, ← Finset.mul_sum]
  have h1 := X.expectedPhiDrift_halfStep h4
  have hsum_phi' :
      ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}, ((X.halfStep h4 ℓ).phi : ℝ) =
        (n : ℝ) * ((X.phi : ℝ) - 2 * (X.phi : ℝ) / (n : ℝ) + 1) := by
    have hsum_diff :
        ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}, (((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ)) =
          (n : ℝ) * (-2 * (X.phi : ℝ) / (n : ℝ) + 1) := by
      rw [← h1]
      field_simp
    have hcard_ℓ :
        (∑ _ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}, (X.phi : ℝ)) = (n : ℝ) * (X.phi : ℝ) := by
      simp
    have hadd :
        ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}, ((X.halfStep h4 ℓ).phi : ℝ) =
          (∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}, (((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ))) +
            ∑ _ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}, (X.phi : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hadd, hsum_diff, hcard_ℓ]
    ring
  have hsum_diff' :
      ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}, (((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ)) =
        (n : ℝ) * (-2 * (X.phi : ℝ) / (n : ℝ) + 1) := by
    rw [← h1]
    field_simp
  have hsplit_outer :
      ∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
        ((((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ)) +
          1 + 4 * ((X.halfStep h4 ℓ).phi : ℝ) / ((2 * n - 5 : ℕ) : ℝ) -
            2 * ((n - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ)) =
      (∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}, (((X.halfStep h4 ℓ).phi : ℝ) - (X.phi : ℝ))) +
        (4 / ((2 * n - 5 : ℕ) : ℝ)) *
          (∑ ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}, ((X.halfStep h4 ℓ).phi : ℝ)) +
        ∑ _ℓ : {a : ℕ // a ∈ Finset.Icc 1 n},
          (1 - 2 * ((n - 1 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hsplit_outer, hsum_diff', hsum_phi']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
    add_tsub_cancel_right, nsmul_eq_mul]
  have hcast1 : ((2 * n - 4 : ℕ) : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcast2 : ((2 * n - 5 : ℕ) : ℝ) = 2 * (n : ℝ) - 5 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcast3 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have h2n5_ne' : (n : ℝ) * 2 - 5 ≠ 0 := by linarith
  have h2n5_ne'' : 2 * (n : ℝ) - 5 ≠ 0 := by linarith
  rw [hcast1, hcast2, hcast3]
  field_simp
  ring

/-- Unit lower bound on the expected drift of $\varphi$: for every colored cladogram
$X \in \widetilde{\mathcal{C}}_n$ with at least $4$ active colors,
$$
  \mathbb{E}_X[\varphi(X'') - \varphi(X)] \ge 1.
$$ -/
theorem one_le_expectedPhiDrift {n : ℕ} (X : ColoredCladogram n) (h4 : 4 ≤ X.numColors) :
    1 ≤ expectedPhiDrift X := by
  rw [expectedPhiDrift_eq X h4]
  have hn4 : 4 ≤ n := h4.trans X.numColors_le
  have h2n5_pos : (0 : ℝ) < ((2 * n - 5 : ℕ) : ℝ) := by
    have : 0 < 2 * n - 5 := by omega
    positivity
  have h2n4_ge : ((2 * n - 5 : ℕ) : ℝ) ≤ ((2 * n - 4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * n - 5 ≤ 2 * n - 4)
  have h1 : 1 ≤ ((2 * n - 4 : ℕ) : ℝ) / ((2 * n - 5 : ℕ) : ℝ) :=
    (one_le_div h2n5_pos).mpr h2n4_ge
  have h2 : 0 ≤ (X.phi : ℝ) * (2 / ((n : ℝ) * ((2 * n - 5 : ℕ) : ℝ))) := by positivity
  linarith

end Papers.arxiv_2609_16955
