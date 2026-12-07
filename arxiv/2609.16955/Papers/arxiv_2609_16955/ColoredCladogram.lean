module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Lucas Teyssier,
"The Aldous chain on cladograms mixes in order n^2 steps", arXiv:2609.16955 (v2),
https://arxiv.org/abs/2609.16955. Original paper copyright (c) 2026 Valentin Féray,
Lucas Teyssier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16955.AldousChain

/-!
# Colored Cladograms, Component Statistics, and Initial Coloring

This module formalizes the state space $\widetilde{\mathcal{C}}_n$ (`ColoredCladogram n`) of
colored cladograms of size $n \ge 4$ with at least $3$ non-empty colored components, the color-size
vector $F_i(X)$ (`ColoredCladogram.colorSize`), the number of active colors $C(X)$
(`ColoredCladogram.numColors`), the sum-of-squares statistic $\varphi(X) = \sum_{i=1}^n F_i(X)^2$
(`ColoredCladogram.phi`), the initial coloring map $\mathrm{AddColors} : \mathcal{C}_n \to
\widetilde{\mathcal{C}}_n$ (`addColors`), and the component-agreement invariant
`SameColoredComponents`.

## Main declarations

- `ColoredCladogram`, `ColoredCladogram.ext`, `ColoredCladogram.colorSize`,
  `ColoredCladogram.colorSize_pos_iff`, `ColoredCladogram.sum_colorSize`,
  `ColoredCladogram.numColors`, `ColoredCladogram.three_le_numColors`,
  `ColoredCladogram.numColors_le`, `ColoredCladogram.phi`, `ColoredCladogram.phi_le_sq`:
  colored cladograms $\widetilde{\mathcal{C}}_n$, color sizes $F_i(X)$, and $\varphi(X)$.
- `SameColoredComponents`, `SameColoredComponents.refl`, `SameColoredComponents.symm`,
  `SameColoredComponents.trans`, `eq_of_sameColoredComponents_of_numColors_eq_three`:
  agreement of all positive-color components $\mathcal{P}_i(X) = \mathcal{P}_i(Y)$ ($i \ge 1$),
  implying $X = Y$ whenever $C(X) = 3$.
- `addColors`, `addColors_activeColors`, `addColors_leafSet`, `addColors_skeleton`,
  `sameColoredComponents_addColors`, `colorSize_addColors`, `numColors_addColors`,
  `phi_addColors`: initial $n$-color embedding and its component statistics.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.16955v2`):
- Section 2.1 (`\label{s: signed partially colored cladograms}`, lines 773–1037):
  `ColoredCladogram`, `addColors`.
- Section 2.3 (lines 1465–1466 and 2210–2216): `SameColoredComponents`,
  `sameColoredComponents_addColors`, `eq_of_sameColoredComponents_of_numColors_eq_three`.
- Section 3.1 (lines 2232–2236) & Section 3.2 (lines 2268–2273): `ColoredCladogram.colorSize`,
  `ColoredCladogram.numColors`, `ColoredCladogram.phi`, `ColoredCladogram.phi_le_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Nat
open Finset PhylogeneticTree SimpleGraph

namespace Papers.arxiv_2609_16955

/-! ### 1. Colored Cladograms $\widetilde{\mathcal{C}}_n$ and Component Statistics -/

/-- A colored cladogram of size $n$ (with at least $3$ non-empty colored components), represented
canonically by its set `activeColors ⊆ {1, ..., n}` of non-empty colors ($|C| \ge 3$), the
non-empty leaf partition `(leafSet i)_{i ∈ C}` of `{1, ..., n}`, the monochromatic rooted binary
tree `coloredTree i : Cladogram (insert 0 (leafSet i))` for each $i \in C$, and the uncolored
skeleton `skeleton : Cladogram activeColors`. -/
structure ColoredCladogram (n : ℕ) where
  /-- Set of active colors $i \in \{1, \dots, n\}$ having at least one leaf. -/
  activeColors : Finset ℕ
  /-- Active colors lie in $\{1, \dots, n\}$. -/
  activeColors_subset : activeColors ⊆ Finset.Icc 1 n
  /-- At least three colored components are non-empty. -/
  three_le_card_activeColors : 3 ≤ #activeColors
  /-- Set of leaves of color $i$ (empty when $i \notin \text{activeColors}$). -/
  leafSet : ℕ → Finset ℕ
  /-- Every active color has at least one leaf. -/
  leafSet_nonempty : ∀ i ∈ activeColors, (leafSet i).Nonempty
  /-- Inactive colors have empty leaf set. -/
  leafSet_eq_empty_of_notMem : ∀ i ∉ activeColors, leafSet i = ∅
  /-- Leaf sets of distinct active colors are pairwise disjoint. -/
  pairwiseDisjoint_leafSet : (activeColors : Set ℕ).PairwiseDisjoint leafSet
  /-- The active leaf sets partition $\{1, \dots, n\}$. -/
  biUnion_leafSet : activeColors.biUnion leafSet = Finset.Icc 1 n
  /-- Monochromatic rooted binary tree of color $i$ planted at root $0$. -/
  coloredTree : ∀ i : activeColors, Cladogram (insert 0 (leafSet i.1))
  /-- Uncolored binary skeleton connecting the active colored components. -/
  skeleton : Cladogram activeColors

namespace ColoredCladogram

@[ext (iff := false)]
theorem ext {n : ℕ} {X Y : ColoredCladogram n}
    (hC : X.activeColors = Y.activeColors)
    (hL : X.leafSet = Y.leafSet)
    (hT : ∀ i : X.activeColors,
      HEq (X.coloredTree i) (Y.coloredTree ⟨i.1, hC ▸ i.2⟩))
    (hS : HEq X.skeleton Y.skeleton) : X = Y := by
  cases X with
  | mk C1 _ _ L1 _ _ _ _ T1 S1 =>
  cases Y with
  | mk C2 _ _ L2 _ _ _ _ T2 S2 =>
  simp only at hC hL
  subst hC hL
  simp only [heq_eq_eq] at hT hS
  have hT' : T1 = T2 := funext hT
  subst hT' hS
  rfl

/-- Number of leaves $F_i(X)$ of color $i$ in $X$. -/
def colorSize {n : ℕ} (X : ColoredCladogram n) (i : ℕ) : ℕ :=
  #(X.leafSet i)

/-- Definitional unfolding of `ColoredCladogram.colorSize`. -/
theorem colorSize_def {n : ℕ} (X : ColoredCladogram n) (i : ℕ) :
    X.colorSize i = #(X.leafSet i) := rfl

/-- Color $i$ has strictly positive leaf count if and only if $i \in \text{activeColors}$. -/
@[simp, grind =]
theorem colorSize_pos_iff {n : ℕ} (X : ColoredCladogram n) (i : ℕ) :
    0 < X.colorSize i ↔ i ∈ X.activeColors := by
  rw [colorSize_def, Finset.card_pos]
  refine ⟨fun hne ↦ by_contra fun hnot ↦ ?_, X.leafSet_nonempty i⟩
  rw [X.leafSet_eq_empty_of_notMem i hnot] at hne
  exact Finset.not_nonempty_empty hne

/-- For an inactive color $i \notin \text{activeColors}$, $F_i(X) = 0$. -/
@[simp]
theorem colorSize_eq_zero_of_notMem {n : ℕ} (X : ColoredCladogram n) {i : ℕ}
    (hi : i ∉ X.activeColors) : X.colorSize i = 0 := by
  simp [colorSize_def, X.leafSet_eq_empty_of_notMem i hi]

/-- Every leaf set $X.\text{leafSet } i$ is contained in $\{1, \dots, n\}$. -/
theorem leafSet_subset_icc {n : ℕ} (X : ColoredCladogram n) (i : ℕ) :
    X.leafSet i ⊆ Finset.Icc 1 n := by
  by_cases hi : i ∈ X.activeColors
  · rw [← X.biUnion_leafSet]
    exact Finset.subset_biUnion_of_mem X.leafSet hi
  · rw [X.leafSet_eq_empty_of_notMem i hi]
    exact Finset.empty_subset _

/-- Every leaf $\ell \in \{1, \dots, n\}$ belongs to a unique active color class of $X$. -/
theorem existsUnique_color {n : ℕ} (X : ColoredCladogram n) {ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc 1 n) :
    ∃! i : ℕ, i ∈ X.activeColors ∧ ℓ ∈ X.leafSet i := by
  rw [← X.biUnion_leafSet, Finset.mem_biUnion] at hℓ
  obtain ⟨i, hi, hℓi⟩ := hℓ
  refine ⟨i, ⟨hi, hℓi⟩, fun j ⟨hj, hℓj⟩ ↦ by_contra fun hji ↦ ?_⟩
  exact Finset.disjoint_left.mp (X.pairwiseDisjoint_leafSet hj hi hji) hℓj hℓi

/-- The unique active color of leaf $\ell \in \{1, \dots, n\}$ in $X$. -/
noncomputable def leafColor {n : ℕ} (X : ColoredCladogram n) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) :
    X.activeColors :=
  ⟨(X.existsUnique_color ℓ.2).choose, (X.existsUnique_color ℓ.2).choose_spec.1.1⟩

/-- Leaf $\ell$ belongs to the leaf set of its color `X.leafColor ℓ`. -/
theorem mem_leafSet_leafColor {n : ℕ} (X : ColoredCladogram n)
    (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n}) : ℓ.1 ∈ X.leafSet (X.leafColor ℓ).1 :=
  (X.existsUnique_color ℓ.2).choose_spec.1.2

/-- Characterization of `X.leafColor ℓ`. -/
theorem leafColor_eq_iff {n : ℕ} (X : ColoredCladogram n) (ℓ : {a : ℕ // a ∈ Finset.Icc 1 n})
    (i : X.activeColors) : X.leafColor ℓ = i ↔ ℓ.1 ∈ X.leafSet i.1 := by
  refine ⟨fun h ↦ h ▸ X.mem_leafSet_leafColor ℓ, fun h ↦ Subtype.ext ?_⟩
  exact ((X.existsUnique_color ℓ.2).choose_spec.2 i.1 ⟨i.2, h⟩).symm

/-- The sum of color sizes over $\{1, \dots, n\}$ equals $n$: $\sum_{i=1}^n F_i(X) = n$. -/
theorem sum_colorSize {n : ℕ} (X : ColoredCladogram n) :
    ∑ i ∈ Finset.Icc 1 n, X.colorSize i = n := by
  have hsub : ∑ i ∈ Finset.Icc 1 n, X.colorSize i = ∑ i ∈ X.activeColors, X.colorSize i := by
    refine (Finset.sum_subset X.activeColors_subset fun i _ hi ↦ ?_).symm
    exact X.colorSize_eq_zero_of_notMem hi
  rw [hsub]
  simp_rw [colorSize_def]
  rw [← Finset.card_biUnion (fun i hi j hj hij ↦ X.pairwiseDisjoint_leafSet hi hj hij),
    X.biUnion_leafSet, Nat.card_Icc]
  omega

/-- Number of non-empty colored components $C(X) = |\{i \ge 1 : F_i(X) > 0\}|$. -/
def numColors {n : ℕ} (X : ColoredCladogram n) : ℕ := #X.activeColors

/-- Definitional unfolding of `ColoredCladogram.numColors`. -/
theorem numColors_def {n : ℕ} (X : ColoredCladogram n) : X.numColors = #X.activeColors := rfl

/-- Every colored cladogram in `ColoredCladogram n` has at least $3$ colors. -/
theorem three_le_numColors {n : ℕ} (X : ColoredCladogram n) : 3 ≤ X.numColors :=
  X.three_le_card_activeColors

/-- Every colored cladogram in `ColoredCladogram n` has at most $n$ colors. -/
theorem numColors_le {n : ℕ} (X : ColoredCladogram n) : X.numColors ≤ n := by
  calc X.numColors = #X.activeColors := rfl
    _ ≤ #(Finset.Icc 1 n) := Finset.card_le_card X.activeColors_subset
    _ = n := by simp

/-- Existence of any `X : ColoredCladogram n` implies $3 \le n$. -/
theorem three_le_of_nonempty {n : ℕ} (X : ColoredCladogram n) : 3 ≤ n :=
  X.three_le_numColors.trans X.numColors_le

/-- Sum-of-squares statistic $\varphi(X) = \sum_{i=1}^n F_i(X)^2$. -/
def phi {n : ℕ} (X : ColoredCladogram n) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, (X.colorSize i) ^ 2

/-- Definitional unfolding of `ColoredCladogram.phi`. -/
theorem phi_def {n : ℕ} (X : ColoredCladogram n) :
    X.phi = ∑ i ∈ Finset.Icc 1 n, (X.colorSize i) ^ 2 := rfl

/-- For every colored cladogram $X \in \widetilde{\mathcal{C}}_n$, $\varphi(X) \le n^2$. -/
theorem phi_le_sq {n : ℕ} (X : ColoredCladogram n) : X.phi ≤ n ^ 2 := by
  rw [phi_def]
  calc ∑ i ∈ Finset.Icc 1 n, (X.colorSize i) ^ 2
      ≤ (∑ i ∈ Finset.Icc 1 n, X.colorSize i) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.zero_le _
    _ = n ^ 2 := by rw [X.sum_colorSize]

/-- `ColoredCladogram n` is finite for every $n$. -/
instance instFinite (n : ℕ) : Finite (ColoredCladogram n) := by
  let emb : ColoredCladogram n →
      (Finset.Icc 1 n).powerset ×
        ({i : ℕ // i ∈ Finset.Icc 1 n} → (Finset.Icc 1 n).powerset) ×
        ({i : ℕ // i ∈ Finset.Icc 1 n} →
          Option (Σ S : (Finset.Icc 1 n).powerset, Cladogram (insert 0 S.1))) ×
        (Σ C : (Finset.Icc 1 n).powerset, Cladogram C.1) :=
    fun X ↦
      (⟨X.activeColors, Finset.mem_powerset.mpr X.activeColors_subset⟩,
       fun i ↦ ⟨X.leafSet i.1, Finset.mem_powerset.mpr (X.leafSet_subset_icc i.1)⟩,
       fun i ↦ if hi : i.1 ∈ X.activeColors then
         some ⟨⟨X.leafSet i.1, Finset.mem_powerset.mpr (X.leafSet_subset_icc i.1)⟩,
           X.coloredTree ⟨i.1, hi⟩⟩
         else none,
       ⟨⟨X.activeColors, Finset.mem_powerset.mpr X.activeColors_subset⟩, X.skeleton⟩)
  refine Finite.of_injective emb fun X Y h ↦ ?_
  have hC : X.activeColors = Y.activeColors := congrArg (fun p ↦ p.1.1) h
  have hL : X.leafSet = Y.leafSet := by
    ext i a
    by_cases hi : i ∈ Finset.Icc 1 n
    · exact Finset.ext_iff.mp (congrArg (fun p ↦ (p.2.1 ⟨i, hi⟩).1) h) a
    · have hiX : i ∉ X.activeColors := fun hm ↦ hi (X.activeColors_subset hm)
      have hiY : i ∉ Y.activeColors := hC ▸ hiX
      rw [X.leafSet_eq_empty_of_notMem i hiX, Y.leafSet_eq_empty_of_notMem i hiY]
  have hT_opt := congrArg (fun p ↦ p.2.2.1) h
  have hS_sig := congrArg (fun p ↦ p.2.2.2) h
  cases X with
  | mk C1 C1sub C1card L1 L1ne L1em L1disj L1bi T1 S1 =>
  cases Y with
  | mk C2 C2sub C2card L2 L2ne L2em L2disj L2bi T2 S2 =>
  simp only at hC hL
  subst hC hL
  have hS : S1 = S2 := eq_of_heq (Sigma.mk.inj_iff.mp hS_sig).2
  have hT : T1 = T2 := by
    funext i
    have hi_icc : i.1 ∈ Finset.Icc 1 n := C1sub i.2
    have hfun := congrFun hT_opt ⟨i.1, hi_icc⟩
    simp only [emb, i.2, ↓reduceDIte, Option.some.injEq] at hfun
    exact eq_of_heq (Sigma.mk.inj_iff.mp hfun).2
  subst hT hS
  rfl

/-- Classical `Fintype` instance on `ColoredCladogram n`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (ColoredCladogram n) :=
  Fintype.ofFinite (ColoredCladogram n)

/-- Classical `DecidableEq` instance on `ColoredCladogram n`. -/
noncomputable instance instDecidableEq (n : ℕ) : DecidableEq (ColoredCladogram n) :=
  Classical.decEq (ColoredCladogram n)

end ColoredCladogram

/-! ### 2. Coupling Invariant `SameColoredComponents` and $3$-Color Equality -/

/-- Coupling invariant: two colored cladograms $X, Y \in \widetilde{\mathcal{C}}_n$ have the
exact same positive-color components $\mathcal{P}_i(X) = \mathcal{P}_i(Y)$ for every
$i \in \{1, \dots, n\}$. -/
structure SameColoredComponents {n : ℕ} (X Y : ColoredCladogram n) : Prop where
  /-- $X$ and $Y$ have the same active colors. -/
  activeColors_eq : X.activeColors = Y.activeColors
  /-- Each color has the exact same leaf set in $X$ and $Y$. -/
  leafSet_eq : X.leafSet = Y.leafSet
  /-- Each active color subtree $\mathcal{P}_i$ ($i \ge 1$) is identical in $X$ and $Y$. -/
  coloredTree_heq : ∀ i : X.activeColors,
    HEq (X.coloredTree i) (Y.coloredTree ⟨i.1, activeColors_eq ▸ i.2⟩)

namespace SameColoredComponents

/-- Reflexivity of `SameColoredComponents`. -/
theorem refl {n : ℕ} (X : ColoredCladogram n) : SameColoredComponents X X where
  activeColors_eq := rfl
  leafSet_eq := rfl
  coloredTree_heq _ := HEq.rfl

/-- Symmetry of `SameColoredComponents`. -/
theorem symm {n : ℕ} {X Y : ColoredCladogram n} (h : SameColoredComponents X Y) :
    SameColoredComponents Y X where
  activeColors_eq := h.activeColors_eq.symm
  leafSet_eq := h.leafSet_eq.symm
  coloredTree_heq i := (h.coloredTree_heq ⟨i.1, h.activeColors_eq.symm ▸ i.2⟩).symm

/-- Transitivity of `SameColoredComponents`. -/
theorem trans {n : ℕ} {X Y Z : ColoredCladogram n}
    (hXY : SameColoredComponents X Y) (hYZ : SameColoredComponents Y Z) :
    SameColoredComponents X Z where
  activeColors_eq := hXY.activeColors_eq.trans hYZ.activeColors_eq
  leafSet_eq := hXY.leafSet_eq.trans hYZ.leafSet_eq
  coloredTree_heq i :=
    (hXY.coloredTree_heq i).trans (hYZ.coloredTree_heq ⟨i.1, hXY.activeColors_eq ▸ i.2⟩)

/-- Equal color sizes under `SameColoredComponents`. -/
theorem colorSize_eq {n : ℕ} {X Y : ColoredCladogram n} (h : SameColoredComponents X Y) (i : ℕ) :
    X.colorSize i = Y.colorSize i := by
  simp [ColoredCladogram.colorSize_def, h.leafSet_eq]

/-- Equal number of colors under `SameColoredComponents`. -/
theorem numColors_eq {n : ℕ} {X Y : ColoredCladogram n} (h : SameColoredComponents X Y) :
    X.numColors = Y.numColors := by
  simp [ColoredCladogram.numColors_def, h.activeColors_eq]

/-- Equal $\varphi$ statistic under `SameColoredComponents`. -/
theorem phi_eq {n : ℕ} {X Y : ColoredCladogram n} (h : SameColoredComponents X Y) :
    X.phi = Y.phi := by
  simp [ColoredCladogram.phi_def, h.colorSize_eq]

end SameColoredComponents

/-- Coalescence at three colors: when `X` and `Y` share the same positive-color components and `X`
has only `3` active colors, their uncolored skeletons on the `3`-element active color set coincide
automatically (`Cladogram.subsingleton_of_card_le_three`), so `X = Y`. -/
theorem eq_of_sameColoredComponents_of_numColors_eq_three {n : ℕ} {X Y : ColoredCladogram n}
    (h : SameColoredComponents X Y) (h3 : X.numColors = 3) : X = Y := by
  refine ColoredCladogram.ext h.activeColors_eq h.leafSet_eq h.coloredTree_heq ?_
  have hC := h.activeColors_eq
  have hcard : #X.activeColors = 3 := h3
  cases X with
  | mk C1 _ _ L1 _ _ _ _ T1 S1 =>
  cases Y with
  | mk C2 _ _ L2 _ _ _ _ T2 S2 =>
  simp only at hC hcard
  subst hC
  have _ : Subsingleton (Cladogram C1) := Cladogram.subsingleton_of_card_le_three (by omega)
  exact heq_of_eq (Subsingleton.elim S1 S2)

/-! ### 3. Initial Coloring $\mathrm{AddColors}$ and Color-Forgetting Grafting -/

/-- The initial colored cladogram $\mathrm{AddColors}(x) \in \widetilde{\mathcal{C}}_n$ ($n \ge 4$)
obtained from $x \in \mathcal{C}_n$ by coloring each leaf $i \in \{1, \dots, n\}$ and its pendant
edge with color $i$ and leaving all internal vertices and internal edges uncolored. -/
noncomputable def addColors {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) : ColoredCladogram n where
  activeColors := Finset.Icc 1 n
  activeColors_subset := Finset.Subset.refl _
  three_le_card_activeColors := by simp; omega
  leafSet i := if i ∈ Finset.Icc 1 n then {i} else ∅
  leafSet_nonempty i hi := by simp [hi]
  leafSet_eq_empty_of_notMem i hi := by simp [hi]
  pairwiseDisjoint_leafSet i hi j hj hij := by
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    simp [Function.onFun, hi, hj, hij]
  biUnion_leafSet := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun ⟨i, hi, ha⟩ ↦ ?_, fun ha ↦ ⟨a, ha, by simp [ha]⟩⟩
    simp only [hi, and_self, ↓reduceIte, Finset.mem_singleton] at ha
    rwa [ha]
  coloredTree i :=
    (Cladogram.nonempty_of_two_le_card (L := insert 0 (if i.1 ∈ Finset.Icc 1 n then {i.1} else ∅))
      (by
        have hi := i.2
        have h0 : (0 : ℕ) ∉ ({i.1} : Finset ℕ) := by
          simp only [Finset.mem_Icc] at hi
          simp; omega
        simp [hi, Finset.card_insert_of_notMem h0])).some
  skeleton := x

/-- Active color set of $\mathrm{AddColors}(x)$. -/
@[simp, grind =]
theorem addColors_activeColors {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    (addColors hn x).activeColors = Finset.Icc 1 n := rfl

/-- Color-$i$ leaf set of $\mathrm{AddColors}(x)$. -/
@[simp, grind =]
theorem addColors_leafSet {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) (i : ℕ) :
    (addColors hn x).leafSet i = if i ∈ Finset.Icc 1 n then {i} else ∅ := rfl

/-- Uncolored skeleton of $\mathrm{AddColors}(x)$. -/
@[simp, grind =]
theorem addColors_skeleton {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    (addColors hn x).skeleton = x := rfl

/-- Any two initial colored cladograms $\mathrm{AddColors}(x)$ and $\mathrm{AddColors}(y)$ have
identical colored components. -/
theorem sameColoredComponents_addColors {n : ℕ} (hn : 4 ≤ n) (x y : CladogramN n) :
    SameColoredComponents (addColors hn x) (addColors hn y) where
  activeColors_eq := rfl
  leafSet_eq := rfl
  coloredTree_heq _ := HEq.rfl

/-- In $\mathrm{AddColors}(x)$, every color $i \in \{1, \dots, n\}$ has size $F_i = 1$. -/
@[simp]
theorem colorSize_addColors {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 n) : (addColors hn x).colorSize i = 1 := by
  simp [addColors, ColoredCladogram.colorSize_def, hi]

/-- $\mathrm{AddColors}(x)$ has $n$ active colors. -/
@[simp]
theorem numColors_addColors {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    (addColors hn x).numColors = n := by
  simp [addColors, ColoredCladogram.numColors_def]

/-- For $\mathrm{AddColors}(x)$, $\varphi(\mathrm{AddColors}(x)) = n$. -/
@[simp]
theorem phi_addColors {n : ℕ} (hn : 4 ≤ n) (x : CladogramN n) :
    (addColors hn x).phi = n := by
  rw [ColoredCladogram.phi_def]
  calc ∑ i ∈ Finset.Icc 1 n, ((addColors hn x).colorSize i) ^ 2
      = ∑ _i ∈ Finset.Icc 1 n, 1 :=
        Finset.sum_congr rfl fun i hi ↦ by simp [colorSize_addColors hn x hi]
    _ = n := by simp

end Papers.arxiv_2609_16955
