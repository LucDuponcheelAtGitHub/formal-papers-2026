module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chakshu Gupta, "Height functions on the $m
   \times n$ Miura-ori flip graph: degree sequence and diameter", arXiv:2606.22614,
   https://arxiv.org/abs/2606.22614. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22614.ConePairFamilies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nine-Family Classification and Corner--Corner Counts for Degree-4 Vertices

Partition of the $(2, 2)$ height-function family (`twoMinTwoMaxSet`) into nine boundary-pair
families (`BoundaryPairKind`: $CC$, $CE$, $EE$ for minima and maxima), negation duality,
cone-pair sum representations, and the exact counts for the five $CC$-involving families in
Theorem 3.9 ($CC|CC = 0$, $CC|CE = 0$, $CE|CC = 0$, $CC|EE = 4$, $EE|CC = 4$).

## Main declarations

- **Boundary pair classification**: `Papers.«arxiv-2606.22614».BoundaryPairKind`,
  `Papers.«arxiv-2606.22614».IsCCPair`, `Papers.«arxiv-2606.22614».IsCEPair`,
  `Papers.«arxiv-2606.22614».IsEEPair`, `Papers.«arxiv-2606.22614».HasBoundaryPairKind`.
- **Nine-family decomposition**: `Papers.«arxiv-2606.22614».twoMinTwoMaxSet`,
  `Papers.«arxiv-2606.22614».twoMinTwoMaxFamily`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxSet_eq_sum_nineFamilies`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_swap`,
  `Papers.«arxiv-2606.22614».admissibleConePairKindCount`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_eq_sum`.
- **$CC$-family counts (Theorem 3.9)**:
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_cc_cc`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_cc_ce`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_cc_ee`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_ce_cc`,
  `Papers.«arxiv-2606.22614».card_twoMinTwoMaxFamily_ee_cc`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 3,
  Theorem 3.9).
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid

private local instance instDecidableEvenInt : DecidablePred (Even : ℤ → Prop) :=
  fun k ↦ decidable_of_iff (2 ∣ k) even_iff_two_dvd.symm

section BoundaryPairClassificationAndNineFamilies

/-- Classification of a boundary pair of extrema into `cc`, `ce`, or `ee`. -/
inductive BoundaryPairKind : Type | cc | ce | ee deriving DecidableEq, Repr

/-- `Fintype` instance for `BoundaryPairKind`. -/
instance instFintypeBoundaryPairKind : Fintype BoundaryPairKind :=
  ⟨{.cc, .ce, .ee}, fun k ↦ by cases k <;> simp⟩

/-- Predicate asserting that $s$ is a $2$-element set of corner cells. -/
def IsCCPair {m n : ℕ} (s : Finset (Fin m × Fin n)) : Prop :=
  s.card = 2 ∧ (s ∩ cornerCells m n).card = 2

lemma isCCPair_def {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    IsCCPair s = (s.card = 2 ∧ (s ∩ cornerCells m n).card = 2) := by rfl

@[simp] lemma isCCPair_iff {m n : ℕ} {s : Finset (Fin m × Fin n)} :
    IsCCPair s ↔ s.card = 2 ∧ (s ∩ cornerCells m n).card = 2 := by rfl

/-- Decidability of `IsCCPair`. -/
instance instDecidablePredIsCCPair {m n : ℕ} : DecidablePred (IsCCPair (m := m) (n := n)) :=
  fun _ ↦ decidable_of_iff _ isCCPair_iff.symm

/-- Predicate asserting that $s$ has one corner cell and one non-corner edge cell. -/
def IsCEPair {m n : ℕ} (s : Finset (Fin m × Fin n)) : Prop :=
  s.card = 2 ∧ (s ∩ cornerCells m n).card = 1 ∧ (s ∩ nonCornerEdgeCells m n).card = 1

lemma isCEPair_def {m n : ℕ} (s : Finset (Fin m × Fin n)) : IsCEPair s =
    (s.card = 2 ∧ (s ∩ cornerCells m n).card = 1 ∧
      (s ∩ nonCornerEdgeCells m n).card = 1) := by rfl

@[simp] lemma isCEPair_iff {m n : ℕ} {s : Finset (Fin m × Fin n)} : IsCEPair s ↔
    s.card = 2 ∧ (s ∩ cornerCells m n).card = 1 ∧
      (s ∩ nonCornerEdgeCells m n).card = 1 := by rfl

/-- Decidability of `IsCEPair`. -/
instance instDecidablePredIsCEPair {m n : ℕ} : DecidablePred (IsCEPair (m := m) (n := n)) :=
  fun _ ↦ decidable_of_iff _ isCEPair_iff.symm

/-- Predicate asserting that $s$ is a $2$-element set of non-corner edge cells. -/
def IsEEPair {m n : ℕ} (s : Finset (Fin m × Fin n)) : Prop :=
  s.card = 2 ∧ (s ∩ nonCornerEdgeCells m n).card = 2

lemma isEEPair_def {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    IsEEPair s = (s.card = 2 ∧ (s ∩ nonCornerEdgeCells m n).card = 2) := by rfl

@[simp] lemma isEEPair_iff {m n : ℕ} {s : Finset (Fin m × Fin n)} :
    IsEEPair s ↔ s.card = 2 ∧ (s ∩ nonCornerEdgeCells m n).card = 2 := by rfl

/-- Decidability of `IsEEPair`. -/
instance instDecidablePredIsEEPair {m n : ℕ} : DecidablePred (IsEEPair (m := m) (n := n)) :=
  fun _ ↦ decidable_of_iff _ isEEPair_iff.symm

/-- Dispatch predicate assigning `BoundaryPairKind` to a `Finset (Fin m × Fin n)`. -/
def HasBoundaryPairKind {m n : ℕ} (k : BoundaryPairKind) (s : Finset (Fin m × Fin n)) : Prop :=
  match k with | .cc => IsCCPair s | .ce => IsCEPair s | .ee => IsEEPair s

lemma hasBoundaryPairKind_def {m n : ℕ} (k : BoundaryPairKind) (s : Finset (Fin m × Fin n)) :
    HasBoundaryPairKind k s =
      (match k with | .cc => IsCCPair s | .ce => IsCEPair s | .ee => IsEEPair s) := by rfl

@[simp] lemma hasBoundaryPairKind_cc {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    HasBoundaryPairKind .cc s ↔ IsCCPair s := by rfl

@[simp] lemma hasBoundaryPairKind_ce {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    HasBoundaryPairKind .ce s ↔ IsCEPair s := by rfl

@[simp] lemma hasBoundaryPairKind_ee {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    HasBoundaryPairKind .ee s ↔ IsEEPair s := by rfl

/-- Decidability of `HasBoundaryPairKind`. -/
instance instDecidablePredHasBoundaryPairKind {m n : ℕ} (k : BoundaryPairKind) :
    DecidablePred (HasBoundaryPairKind (m := m) (n := n) k) := fun _ ↦ by
  cases k <;> simp only [hasBoundaryPairKind_cc, hasBoundaryPairKind_ce,
    hasBoundaryPairKind_ee] <;> infer_instance

private lemma card_inter_corner_add_nonCorner_le {m n : ℕ} (s : Finset (Fin m × Fin n)) :
    (s ∩ cornerCells m n).card + (s ∩ nonCornerEdgeCells m n).card ≤ s.card := by
  rw [← Finset.card_union_of_disjoint ((disjoint_cornerCells_nonCornerEdgeCells m n).mono
    Finset.inter_subset_right Finset.inter_subset_right)]
  exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)

lemma hasBoundaryPairKind_card_eq_two {m n : ℕ} {k : BoundaryPairKind}
    {s : Finset (Fin m × Fin n)} (hk : HasBoundaryPairKind k s) : s.card = 2 := by
  cases k <;> simp only [hasBoundaryPairKind_cc, hasBoundaryPairKind_ce, hasBoundaryPairKind_ee,
    isCCPair_iff, isCEPair_iff, isEEPair_iff] at hk <;> exact hk.1

lemma hasBoundaryPairKind_inj {m n : ℕ} {k₁ k₂ : BoundaryPairKind}
    {s : Finset (Fin m × Fin n)} (h1 : HasBoundaryPairKind k₁ s) (h2 : HasBoundaryPairKind k₂ s) :
    k₁ = k₂ := by
  have hle := card_inter_corner_add_nonCorner_le s
  cases k₁ <;> cases k₂ <;> simp only [hasBoundaryPairKind_cc, hasBoundaryPairKind_ce,
    hasBoundaryPairKind_ee, isCCPair_iff, isCEPair_iff, isEEPair_iff] at h1 h2 <;>
    first | rfl | omega

lemma exists_hasBoundaryPairKind {m n : ℕ} {s : Finset (Fin m × Fin n)}
    (hs : s.card = 2) (hsub : s ⊆ boundaryCells m n) :
    ∃ k : BoundaryPairKind, HasBoundaryPairKind k s := by
  have hsum : (s ∩ cornerCells m n).card + (s ∩ nonCornerEdgeCells m n).card = 2 := by
    rw [← Finset.card_union_of_disjoint ((disjoint_cornerCells_nonCornerEdgeCells m n).mono
        Finset.inter_subset_right Finset.inter_subset_right), ← Finset.inter_union_distrib_left,
      ← boundaryCells_eq_union, Finset.inter_eq_left.mpr hsub, hs]
  by_cases h2 : (s ∩ cornerCells m n).card = 2; · exact ⟨.cc, hs, h2⟩
  by_cases h1 : (s ∩ cornerCells m n).card = 1; · exact ⟨.ce, hs, h1, by omega⟩
  exact ⟨.ee, hs, by omega⟩

private lemma pair_inter_card_two_iff {α : Type*} [DecidableEq α] (S : Finset α) (p₁ p₂ : α) :
    (({p₁, p₂} : Finset α).card = 2 ∧ ({p₁, p₂} ∩ S).card = 2) ↔
      p₁ ≠ p₂ ∧ p₁ ∈ S ∧ p₂ ∈ S := by
  refine ⟨fun ⟨hc, hs⟩ ↦ ?_, fun ⟨hne, h1, h2⟩ ↦ ⟨Finset.card_pair hne, ?_⟩⟩
  · have hne : p₁ ≠ p₂ := by rintro rfl; simp at hc
    have hsub : ({p₁, p₂} : Finset α) ∩ S = {p₁, p₂} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc, hs])
    exact ⟨hne, (Finset.mem_inter.mp (hsub ▸ Finset.mem_insert_self _ _)).2,
      (Finset.mem_inter.mp (hsub ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2⟩
  · rw [Finset.inter_eq_left.mpr fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption, Finset.card_pair hne]

lemma isCCPair_pair_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} :
    IsCCPair ({p₁, p₂} : Finset (Fin m × Fin n)) ↔
      p₁ ≠ p₂ ∧ IsCornerCell p₁ ∧ IsCornerCell p₂ := by
  simpa only [isCCPair_iff, mem_cornerCells_iff] using
    pair_inter_card_two_iff (cornerCells m n) p₁ p₂

private lemma pair_inter_singleton_of_disj {α : Type*} [DecidableEq α] {S : Finset α}
    {a b : α} (ha : a ∈ S) (hb : b ∉ S) : ({a, b} : Finset α) ∩ S = {a} := by
  ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hv, hvS⟩ ↦ hv.elim id (fun h ↦ absurd (h ▸ hvS) hb), fun h ↦ ⟨Or.inl h, h ▸ ha⟩⟩

lemma isCEPair_pair_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} :
    IsCEPair ({p₁, p₂} : Finset (Fin m × Fin n)) ↔
      (IsCornerCell p₁ ∧ IsNonCornerEdgeCell p₂) ∨
        (IsNonCornerEdgeCell p₁ ∧ IsCornerCell p₂) := by
  have hof : ∀ {c e : Fin m × Fin n}, IsCornerCell c → IsNonCornerEdgeCell e →
      IsCEPair ({c, e} : Finset (Fin m × Fin n)) := fun {c e} hc he ↦ by
    have hC := pair_inter_singleton_of_disj (mem_cornerCells_iff.mpr hc)
      (fun h ↦ (isNonCornerEdgeCell_iff.mp he).2 (mem_cornerCells_iff.mp h))
    have hE := Finset.pair_comm c e ▸ pair_inter_singleton_of_disj
      (mem_nonCornerEdgeCells_iff.mpr he) (Finset.disjoint_left.mp
        (disjoint_cornerCells_nonCornerEdgeCells m n) (mem_cornerCells_iff.mpr hc))
    exact ⟨Finset.card_pair (fun h ↦ (isNonCornerEdgeCell_iff.mp he).2 (h ▸ hc)),
      by rw [hC, Finset.card_singleton], by rw [hE, Finset.card_singleton]⟩
  refine ⟨fun ⟨_, hc, he⟩ ↦ ?_, fun h ↦
    h.elim (fun ⟨h1, h2⟩ ↦ hof h1 h2) (fun ⟨h1, h2⟩ ↦ Finset.pair_comm p₁ p₂ ▸ hof h2 h1)⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ({p₁, p₂} ∩ cornerCells m n).card)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ({p₁, p₂} ∩ nonCornerEdgeCells m n).card)
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
    mem_cornerCells_iff, mem_nonCornerEdgeCells_iff] at hx hy
  rcases hx with ⟨rfl | rfl, hxc⟩ <;> rcases hy with ⟨rfl | rfl, hye⟩ <;>
    first | exact absurd hxc (isNonCornerEdgeCell_iff.mp hye).2 | tauto

lemma isEEPair_pair_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} :
    IsEEPair ({p₁, p₂} : Finset (Fin m × Fin n)) ↔
      p₁ ≠ p₂ ∧ IsNonCornerEdgeCell p₁ ∧ IsNonCornerEdgeCell p₂ := by
  simpa only [isEEPair_iff, mem_nonCornerEdgeCells_iff] using
    pair_inter_card_two_iff (nonCornerEdgeCells m n) p₁ p₂

lemma hasBoundaryPairKind_ee_pair {m n : ℕ} {u v : Fin m × Fin n}
    (hne : u.1.1 ≠ v.1.1 ∨ u.2.1 ≠ v.2.1)
    (hu : IsNonCornerEdgeCell u) (hv : IsNonCornerEdgeCell v) :
    HasBoundaryPairKind .ee ({u, v} : Finset (Fin m × Fin n)) :=
  (hasBoundaryPairKind_ee _).mpr (isEEPair_pair_iff.mpr ⟨fun h ↦ by cases h; omega, hu, hv⟩)

lemma not_isEEPair_of_corner_mem {m n : ℕ} {s : Finset (Fin m × Fin n)} {c : Fin m × Fin n}
    (hc : IsCornerCell c) (hmem : c ∈ s) : ¬ IsEEPair s := by
  rintro ⟨_, _⟩; have hle := card_inter_corner_add_nonCorner_le s
  have : 1 ≤ (s ∩ cornerCells m n).card :=
    Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨hmem, mem_cornerCells_iff.mpr hc⟩⟩; omega

private lemma card_map_inter_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (σ : α ≃ β) (S : Finset α) (T : Finset β) (h : ∀ v, σ v ∈ T ↔ v ∈ S) (s : Finset α) :
    (s.map σ.toEmbedding ∩ T).card = (s ∩ S).card := by
  rw [show s.map σ.toEmbedding ∩ T = (s ∩ S).map σ.toEmbedding from by
    ext w; simp only [Finset.mem_inter, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨⟨v, hv, e⟩, hw⟩ ↦ ⟨v, ⟨hv, (h v).mp (e ▸ hw)⟩, e⟩,
      fun ⟨v, ⟨hv, hvS⟩, e⟩ ↦ ⟨⟨v, hv, e⟩, e ▸ (h v).mpr hvS⟩⟩, Finset.card_map]

lemma hasBoundaryPairKind_map_equiv {m n m' n' : ℕ} (σ : Fin m × Fin n ≃ Fin m' × Fin n')
    (hcorner : ∀ v, IsCornerCell (σ v) ↔ IsCornerCell v)
    (hedge : ∀ v, IsNonCornerEdgeCell (σ v) ↔ IsNonCornerEdgeCell v)
    (k : BoundaryPairKind) (s : Finset (Fin m × Fin n)) :
    HasBoundaryPairKind k (s.map σ.toEmbedding) ↔ HasBoundaryPairKind k s := by
  have hc : ∀ v, σ v ∈ cornerCells m' n' ↔ v ∈ cornerCells m n := fun _ ↦ by
    simp only [mem_cornerCells_iff, hcorner]
  have he : ∀ v, σ v ∈ nonCornerEdgeCells m' n' ↔ v ∈ nonCornerEdgeCells m n := fun _ ↦ by
    simp only [mem_nonCornerEdgeCells_iff, hedge]
  cases k <;> simp only [hasBoundaryPairKind_cc, hasBoundaryPairKind_ce, hasBoundaryPairKind_ee,
    isCCPair_iff, isCEPair_iff, isEEPair_iff, Finset.card_map, card_map_inter_eq σ _ _ hc,
    card_map_inter_eq σ _ _ he]

/-- Grid height functions with two strict local minima and two strict local maxima. -/
noncomputable def twoMinTwoMaxSet (m n : ℕ) : Finset (RectGridHeightFn m n) :=
  twoMinKMaxSet m n 2

lemma twoMinTwoMaxSet_def (m n : ℕ) : twoMinTwoMaxSet m n = Finset.univ.filter
    fun h : RectGridHeightFn m n ↦ (strictLocalMinSet h).card = 2 ∧
      (strictLocalMaxSet h).card = 2 := twoMinKMaxSet_def m n 2

@[simp] lemma mem_twoMinTwoMaxSet_iff {m n : ℕ} {h : RectGridHeightFn m n} :
    h ∈ twoMinTwoMaxSet m n ↔
      (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2 := by
  simp [twoMinTwoMaxSet_def]

/-- Subfamily of `twoMinTwoMaxSet` $m$ $n$ with minimum kind `minKind` and maximum kind
`maxKind`. -/
noncomputable def twoMinTwoMaxFamily (m n : ℕ) (minKind maxKind : BoundaryPairKind) :
    Finset (RectGridHeightFn m n) :=
  (twoMinTwoMaxSet m n).filter fun h : RectGridHeightFn m n ↦
    HasBoundaryPairKind minKind (strictLocalMinSet h) ∧
      HasBoundaryPairKind maxKind (strictLocalMaxSet h)

lemma twoMinTwoMaxFamily_def (m n : ℕ) (minKind maxKind : BoundaryPairKind) :
    twoMinTwoMaxFamily m n minKind maxKind =
      (twoMinTwoMaxSet m n).filter fun h : RectGridHeightFn m n ↦
        HasBoundaryPairKind minKind (strictLocalMinSet h) ∧
          HasBoundaryPairKind maxKind (strictLocalMaxSet h) := by rfl

@[simp] lemma mem_twoMinTwoMaxFamily_iff {m n : ℕ} {minKind maxKind : BoundaryPairKind}
    {h : RectGridHeightFn m n} :
    h ∈ twoMinTwoMaxFamily m n minKind maxKind ↔
      (strictLocalMinSet h).card = 2 ∧ (strictLocalMaxSet h).card = 2 ∧
        HasBoundaryPairKind minKind (strictLocalMinSet h) ∧
        HasBoundaryPairKind maxKind (strictLocalMaxSet h) := by
  simp only [twoMinTwoMaxFamily_def, Finset.mem_filter, mem_twoMinTwoMaxSet_iff]; tauto

/-- Nine-family partition of `twoMinTwoMaxSet` $m$ $n$. -/
theorem card_twoMinTwoMaxSet_eq_sum_nineFamilies (m n : ℕ) :
    (twoMinTwoMaxSet m n).card =
      (twoMinTwoMaxFamily m n .cc .cc).card + (twoMinTwoMaxFamily m n .cc .ce).card +
      (twoMinTwoMaxFamily m n .cc .ee).card + (twoMinTwoMaxFamily m n .ce .cc).card +
      (twoMinTwoMaxFamily m n .ce .ce).card + (twoMinTwoMaxFamily m n .ce .ee).card +
      (twoMinTwoMaxFamily m n .ee .cc).card + (twoMinTwoMaxFamily m n .ee .ce).card +
      (twoMinTwoMaxFamily m n .ee .ee).card := by
  have hsum : ∀ f : BoundaryPairKind → ℕ, (∑ k, f k) = f .cc + f .ce + f .ee := fun f ↦ by
    rw [show (Finset.univ : Finset BoundaryPairKind) = {.cc, .ce, .ee} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  rw [show twoMinTwoMaxSet m n =
      (Finset.univ : Finset (BoundaryPairKind × BoundaryPairKind)).biUnion
        fun k ↦ twoMinTwoMaxFamily m n k.1 k.2 from by
    ext h; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_twoMinTwoMaxFamily_iff,
      mem_twoMinTwoMaxSet_iff]
    refine ⟨fun hh ↦ ?_, fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
    have hsub := strictLocalExtremaSet_subset_boundaryCells_of_twoTwo hh.1 hh.2
    rw [strictLocalExtremaSet_eq_union] at hsub
    obtain ⟨k₁, hk₁⟩ := exists_hasBoundaryPairKind hh.1 (Finset.subset_union_right.trans hsub)
    obtain ⟨k₂, hk₂⟩ := exists_hasBoundaryPairKind hh.2 (Finset.subset_union_left.trans hsub)
    exact ⟨(k₁, k₂), hh.1, hh.2, hk₁, hk₂⟩, Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro h hm1 hm2
    simp only [mem_twoMinTwoMaxFamily_iff] at hm1 hm2
    exact hne (Prod.ext (hasBoundaryPairKind_inj hm1.2.2.1 hm2.2.2.1)
      (hasBoundaryPairKind_inj hm1.2.2.2 hm2.2.2.2)), Fintype.sum_prod_type]
  simp only [hsum]; ring

private lemma rectGridHeightFn_neg_neg {m n : ℕ} (h : RectGridHeightFn m n) : -(-h) = h := by
  ext v; simp

/-- Negation duality $h \mapsto -h$ swaps the minimum and maximum boundary-pair kinds. -/
theorem card_twoMinTwoMaxFamily_swap (m n : ℕ) (k₁ k₂ : BoundaryPairKind) :
    (twoMinTwoMaxFamily m n k₁ k₂).card = (twoMinTwoMaxFamily m n k₂ k₁).card := by
  have hneg : ∀ {a b h}, h ∈ twoMinTwoMaxFamily m n a b → -h ∈ twoMinTwoMaxFamily m n b a := by
    intro a b h hh; simp only [mem_twoMinTwoMaxFamily_iff, strictLocalMinSet_neg,
      strictLocalMaxSet_neg] at hh ⊢; exact ⟨hh.2.1, hh.1, hh.2.2.2, hh.2.2.1⟩
  refine Finset.card_bij (fun h _ ↦ -h) (fun _ hh ↦ hneg hh) (fun _ _ _ _ heq ↦ ?_)
    (fun h hh ↦ ⟨-h, hneg hh, rectGridHeightFn_neg_neg h⟩)
  have := congrArg Neg.neg heq; rwa [rectGridHeightFn_neg_neg, rectGridHeightFn_neg_neg] at this

/-- Admissible offsets $\delta$ for $(p_1, p_2)$ whose maxima have boundary kind `maxKind`. -/
def admissibleConePairKindCount {m n : ℕ} (maxKind : BoundaryPairKind)
    (p₁ p₂ : Fin m × Fin n) : ℕ :=
  ((Finset.Ioo (-(rectGridDist p₁ p₂ : ℤ)) (rectGridDist p₁ p₂ : ℤ)).filter
    fun δ ↦ Even (δ - (rectGridDist p₁ p₂ : ℤ)) ∧
      HasBoundaryPairKind maxKind (strictLocalMaxSet (conePairRaw p₁ p₂ δ))).card

lemma admissibleConePairKindCount_def {m n : ℕ} (maxKind : BoundaryPairKind)
    (p₁ p₂ : Fin m × Fin n) : admissibleConePairKindCount maxKind p₁ p₂ =
      ((Finset.Ioo (-(rectGridDist p₁ p₂ : ℤ)) (rectGridDist p₁ p₂ : ℤ)).filter
        fun δ ↦ Even (δ - (rectGridDist p₁ p₂ : ℤ)) ∧
          HasBoundaryPairKind maxKind (strictLocalMaxSet (conePairRaw p₁ p₂ δ))).card := by rfl

@[simp] lemma admissibleConePairKindCount_self {m n : ℕ} (maxKind : BoundaryPairKind)
    (p : Fin m × Fin n) : admissibleConePairKindCount maxKind p p = 0 := by
  rw [admissibleConePairKindCount_def, rectGridDist_self]; simp

lemma admissibleConePairKindCount_comm {m n : ℕ} (maxKind : BoundaryPairKind)
    (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKindCount maxKind p₁ p₂ = admissibleConePairKindCount maxKind p₂ p₁ := by
  rw [admissibleConePairKindCount_def, admissibleConePairKindCount_def, rectGridDist_comm p₂ p₁]
  exact card_Ioo_even_filter_comm _ _ _ fun δ ↦ by rw [strictLocalMaxSet_conePairRaw_swap]

/-- Invariance of `admissibleConePairKindCount` under distance-, corner-, and edge-preserving
grid bijections. -/
theorem admissibleConePairKindCount_iso {m n m' n' : ℕ} (maxKind : BoundaryPairKind)
    (σ : Fin m × Fin n ≃ Fin m' × Fin n')
    (hdist : ∀ u v, rectGridDist (σ u) (σ v) = rectGridDist u v)
    (hcorner : ∀ v, IsCornerCell (σ v) ↔ IsCornerCell v)
    (hedge : ∀ v, IsNonCornerEdgeCell (σ v) ↔ IsNonCornerEdgeCell v)
    (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKindCount maxKind (σ p₁) (σ p₂) =
      admissibleConePairKindCount maxKind p₁ p₂ := by
  rw [admissibleConePairKindCount_def, admissibleConePairKindCount_def, hdist p₁ p₂]
  congr 1; ext δ; simp only [Finset.mem_filter, strictLocalMaxSet_conePairRaw_iso σ hdist,
    hasBoundaryPairKind_map_equiv σ hcorner hedge]

lemma admissibleConePairKindCount_gridRowRevEquiv {m n : ℕ}
    (maxKind : BoundaryPairKind) (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKindCount maxKind (gridRowRevEquiv m n p₁) (gridRowRevEquiv m n p₂) =
      admissibleConePairKindCount maxKind p₁ p₂ :=
  admissibleConePairKindCount_iso maxKind _ rectGridDist_gridRowRevEquiv
    (fun _ ↦ isCornerCell_gridRowRevEquiv) (fun _ ↦ isNonCornerEdgeCell_gridRowRevEquiv) p₁ p₂

lemma admissibleConePairKindCount_gridColRevEquiv {m n : ℕ}
    (maxKind : BoundaryPairKind) (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKindCount maxKind (gridColRevEquiv m n p₁) (gridColRevEquiv m n p₂) =
      admissibleConePairKindCount maxKind p₁ p₂ :=
  admissibleConePairKindCount_iso maxKind _ rectGridDist_gridColRevEquiv
    (fun _ ↦ isCornerCell_gridColRevEquiv) (fun _ ↦ isNonCornerEdgeCell_gridColRevEquiv) p₁ p₂

lemma admissibleConePairKindCount_gridSwapEquiv {m n : ℕ}
    (maxKind : BoundaryPairKind) (p₁ p₂ : Fin m × Fin n) :
    admissibleConePairKindCount maxKind (gridSwapEquiv m n p₁) (gridSwapEquiv m n p₂) =
      admissibleConePairKindCount maxKind p₁ p₂ :=
  admissibleConePairKindCount_iso maxKind _ rectGridDist_gridSwapEquiv
    (fun _ ↦ isCornerCell_gridSwapEquiv) (fun _ ↦ isNonCornerEdgeCell_gridSwapEquiv) p₁ p₂

/-- Cone-pair sum representation of each family `(minKind, maxKind)`. -/
theorem card_twoMinTwoMaxFamily_eq_sum (m n : ℕ) (minKind maxKind : BoundaryPairKind) :
    (twoMinTwoMaxFamily m n minKind maxKind).card =
      ∑ p ∈ (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
          IsGridLexLT p.1 p.2 ∧ HasBoundaryPairKind minKind {p.1, p.2}),
        admissibleConePairKindCount maxKind p.1 p.2 := by
  let Q := Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
    IsGridLexLT p.1 p.2 ∧ HasBoundaryPairKind minKind {p.1, p.2}
  let S := Q.sigma fun p ↦
    (Finset.Ioo (-(rectGridDist p.1 p.2 : ℤ)) (rectGridDist p.1 p.2 : ℤ)).filter fun δ ↦
      Even (δ - (rectGridDist p.1 p.2 : ℤ)) ∧
        HasBoundaryPairKind maxKind (strictLocalMaxSet (conePairRaw p.1 p.2 δ))
  have hmemS : ∀ {p δ}, (⟨p, δ⟩ : Σ _ : ((Fin m × Fin n) × (Fin m × Fin n)), ℤ) ∈ S →
      IsGridLexLT p.1 p.2 ∧ HasBoundaryPairKind minKind {p.1, p.2} ∧
        (-(rectGridDist p.1 p.2 : ℤ) < δ ∧ δ < (rectGridDist p.1 p.2 : ℤ)) ∧
        Even (δ - (rectGridDist p.1 p.2 : ℤ)) ∧
        HasBoundaryPairKind maxKind (strictLocalMaxSet (conePairRaw p.1 p.2 δ)) := fun h ↦ by
    simp only [S, Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ioo] at h; exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2⟩
  rw [show (∑ p ∈ Q, admissibleConePairKindCount maxKind p.1 p.2) = S.card from by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [admissibleConePairKindCount_def]]
  symm; refine Finset.card_bij (fun x hx ↦ conePairHeightFn x.1.1 x.1.2 x.2 (hmemS hx).2.2.2.1)
    (fun x hx ↦ ?_) (fun x hx y hy heq ↦ ?_) (fun h hh ↦ ?_)
  · obtain ⟨hlt, hk1, hact, hpar, hk2⟩ := hmemS hx
    have hmin := (strictLocalMinSet_conePairHeightFn_eq_pair_iff hlt.ne hpar).mpr hact
    have hmax := strictLocalMaxSet_conePairHeightFn x.1.1 x.1.2 x.2 hpar
    exact mem_twoMinTwoMaxFamily_iff.mpr ⟨by rw [hmin, Finset.card_pair hlt.ne],
      by rw [hmax]; exact hasBoundaryPairKind_card_eq_two hk2,
      by rw [hmin]; exact hk1, by rw [hmax]; exact hk2⟩
  · obtain ⟨hlt1, _, hact1, hpar1, _⟩ := hmemS hx
    obtain ⟨hlt2, _, hact2, hpar2, _⟩ := hmemS hy
    have hmin1 := (strictLocalMinSet_conePairHeightFn_eq_pair_iff hlt1.ne hpar1).mpr hact1
    have hmin2 := (strictLocalMinSet_conePairHeightFn_eq_pair_iff hlt2.ne hpar2).mpr hact2
    obtain ⟨_, _, huniq⟩ := existsUnique_lexPair_eq
      (show (strictLocalMinSet (conePairHeightFn x.1.1 x.1.2 x.2 hpar1)).card = 2 by
        rw [hmin1, Finset.card_pair hlt1.ne])
    have hp : x.1 = y.1 := congrArg Subtype.val ((huniq ⟨x.1, hlt1⟩ hmin1).trans
      (huniq ⟨y.1, hlt2⟩ (by rw [← heq] at hmin2; exact hmin2)).symm)
    exact Sigma.ext hp (heq_of_eq (by
      rw [← conePairHeightFn_diff hact1.1 hact1.2 hpar1,
        ← conePairHeightFn_diff hact2.1 hact2.2 hpar2, heq, hp]))
  · obtain ⟨hmc, _, hk1, hk2⟩ := mem_twoMinTwoMaxFamily_iff.mp hh
    obtain ⟨⟨p, hlt⟩, hmin, _⟩ := existsUnique_lexPair_eq hmc
    have hpar := rectGridHeightFn_even_sub_dist' h p.1 p.2
    have heq := eq_conePairHeightFn_of_pair hmin hpar
    have hact := (strictLocalMinSet_conePairHeightFn_eq_pair_iff hlt.ne hpar).mp
      (by rw [heq, hmin])
    refine ⟨⟨p, h p.2 - h p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt, hmin ▸ hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr hact, hpar,
        by rw [← strictLocalMaxSet_conePairHeightFn p.1 p.2 _ hpar, heq]; exact hk2⟩⟩, heq⟩

lemma admissibleConePairKindCount_eq_Ico {m n : ℕ} (maxKind : BoundaryPairKind)
    (p₁ p₂ : Fin m × Fin n) : admissibleConePairKindCount maxKind p₁ p₂ =
      ((Finset.Ico 1 (rectGridDist p₁ p₂)).filter fun s : ℕ ↦ HasBoundaryPairKind maxKind
        (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - rectGridDist p₁ p₂)))).card := by
  rw [admissibleConePairKindCount_def]; exact card_Ioo_even_filter_eq _ _

lemma admissibleConePairKindCount_eq_zero_of_forall {m n : ℕ} (k : BoundaryPairKind)
    {p₁ p₂ : Fin m × Fin n} {D : ℕ} (hd : rectGridDist p₁ p₂ = D)
    (h : ∀ s : ℕ, 1 ≤ s → s < D →
      ¬ HasBoundaryPairKind k (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - D)))) :
    admissibleConePairKindCount k p₁ p₂ = 0 := by
  rw [admissibleConePairKindCount_eq_Ico, hd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs; rw [Finset.mem_Ico] at hs; exact h s hs.1 hs.2

lemma admissibleConePairKindCount_eq_card_of_iff {m n : ℕ} (k : BoundaryPairKind)
    {p₁ p₂ : Fin m × Fin n} {D : ℕ} (hd : rectGridDist p₁ p₂ = D) (T : Finset ℕ)
    (hsub : ∀ s ∈ T, 1 ≤ s ∧ s < D) (hiff : ∀ s : ℕ, 1 ≤ s → s < D →
      (HasBoundaryPairKind k (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - D))) ↔
        s ∈ T)) : admissibleConePairKindCount k p₁ p₂ = T.card := by
  rw [admissibleConePairKindCount_eq_Ico, hd, show (Finset.Ico 1 D).filter (fun s : ℕ ↦
      HasBoundaryPairKind k (strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - D)))) = T from by
    ext s; simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨hs, hk⟩ ↦ (hiff s hs.1 hs.2).mp hk,
      fun hs ↦ ⟨hsub s hs, (hiff s (hsub s hs).1 (hsub s hs).2).mpr hs⟩⟩]

end BoundaryPairClassificationAndNineFamilies

section CornerCornerFamily

private lemma admissibleConePairKindCount_topLeft_topRight {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (k : BoundaryPairKind) :
    admissibleConePairKindCount k ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
      (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = 0 := by
  refine admissibleConePairKindCount_eq_zero_of_forall k (D := n - 1)
    (by rw [rectGridDist_def]; dsimp only; omega) fun s hs1 hs2 hk ↦ ?_
  have hle := card_strictLocalMaxSet_topLeft_topRight_le_one hm hn hs1 hs2
  have hcard := hasBoundaryPairKind_card_eq_two hk; omega

private lemma admissibleConePairKindCount_topLeft_bottomRight {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    admissibleConePairKindCount .ee ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
        (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = 2 ∧
      admissibleConePairKindCount .ce ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
        (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = 0 ∧
      admissibleConePairKindCount .cc ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n)
        (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = 0 := by
  let p₁ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p₂ : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  let f : ℕ → Finset (Fin m × Fin n) :=
    fun s ↦ strictLocalMaxSet (conePairRaw p₁ p₂ (2 * (s : ℤ) - (m + n - 2 : ℕ)))
  have hd : rectGridDist p₁ p₂ = m + n - 2 := by rw [rectGridDist_def]; dsimp only [p₁, p₂]; omega
  have hee1 : HasBoundaryPairKind .ee (f 1) := by
    rw [show f 1 = {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)} from by
        ext v; rw [show f 1 = _ from rfl,
          mem_strictLocalMaxSet_topLeft_bottomRight hm hn (by omega) (by omega) v]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]; omega]
    exact hasBoundaryPairKind_ee_pair (Or.inl (by dsimp; omega))
      (isNonCornerEdgeCell_mk _ _ (by omega) (by omega))
      (isNonCornerEdgeCell_mk _ _ (by omega) (by omega))
  have hee2 : HasBoundaryPairKind .ee (f (m + n - 3)) := by
    rw [show f (m + n - 3) = {(⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩),
        (⟨m - 1, by omega⟩, ⟨n - 2, by omega⟩)} from by
        ext v; rw [show f (m + n - 3) = _ from rfl,
          mem_strictLocalMaxSet_topLeft_bottomRight hm hn (by omega) (by omega) v]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff]
        have := v.1.isLt; have := v.2.isLt; omega]
    exact hasBoundaryPairKind_ee_pair (Or.inl (by dsimp; omega))
      (isNonCornerEdgeCell_mk _ _ (by omega) (by omega))
      (isNonCornerEdgeCell_mk _ _ (by omega) (by omega))
  have hmid : ∀ s : ℕ, 2 ≤ s → s ≤ m + n - 4 → ∀ k : BoundaryPairKind,
      ¬ HasBoundaryPairKind k (f s) := by
    intro s hs2 hs4 k hk; let i₀ := if s < n then 0 else s + 1 - n
    have hi0 : i₀ + 2 < m ∧ 2 ≤ s - i₀ ∧ s - i₀ < n := by
      by_cases hsn : s < n <;> simp [i₀, hsn] <;> omega
    have hmem : ∀ a b (ha : a < m) (hb : b < n), a + b = s → (⟨a, ha⟩, ⟨b, hb⟩) ∈ f s :=
      fun _ _ _ _ h ↦
        (mem_strictLocalMaxSet_topLeft_bottomRight hm hn (by omega) (by omega) _).mpr h
    have h3 := three_le_card_of_col_lt (a := (⟨i₀ + 2, by omega⟩, ⟨s - i₀ - 2, by omega⟩))
      (b := (⟨i₀ + 1, by omega⟩, ⟨s - i₀ - 1, by omega⟩))
      (c := (⟨i₀, by omega⟩, ⟨s - i₀, by omega⟩)) (by dsimp; omega) (by dsimp; omega)
      (hmem _ _ _ _ (by omega)) (hmem _ _ _ _ (by omega)) (hmem _ _ _ _ (by omega))
    have h2 := hasBoundaryPairKind_card_eq_two hk; omega
  have hzero : ∀ k : BoundaryPairKind, k ≠ .ee → admissibleConePairKindCount k p₁ p₂ = 0 :=
    fun k hkne ↦ admissibleConePairKindCount_eq_zero_of_forall k hd fun s hs1 hs2 hk ↦ by
      rcases (by omega : s = 1 ∨ s = m + n - 3 ∨ (2 ≤ s ∧ s ≤ m + n - 4)) with
        rfl | rfl | ⟨h2, h4⟩
      · exact hkne (hasBoundaryPairKind_inj hk hee1)
      · exact hkne (hasBoundaryPairKind_inj hk hee2)
      · exact hmid s h2 h4 k hk
  refine ⟨?_, hzero .ce (by decide), hzero .cc (by decide)⟩
  rw [admissibleConePairKindCount_eq_card_of_iff .ee hd {1, m + n - 3}
    (fun s hs ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hs; omega)
    fun s hs1 hs2 ↦ ⟨fun hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact by_contra fun hnot ↦ hmid s (by omega) (by omega) .ee hk,
    fun h ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at h
               rcases h with rfl | rfl <;> assumption⟩, Finset.card_pair (by omega)]

private lemma card_twoMinTwoMaxFamily_cc_any {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (maxKind : BoundaryPairKind) :
    (twoMinTwoMaxFamily m n .cc maxKind).card = if maxKind = .ee then 4 else 0 := by
  rw [card_twoMinTwoMaxFamily_eq_sum]
  let c00 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c01 : Fin m × Fin n := (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  let c10 : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
  let c11 : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have hP : (Finset.univ.filter fun p : (Fin m × Fin n) × (Fin m × Fin n) ↦
      IsGridLexLT p.1 p.2 ∧ HasBoundaryPairKind .cc {p.1, p.2}) =
      {(c00, c01), (c00, c10), (c00, c11), (c01, c10), (c01, c11), (c10, c11)} := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasBoundaryPairKind_cc,
      isCCPair_pair_iff, isCornerCell_four_iff hm hn, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hlt, hne, ha, hb⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> first
        | exact absurd rfl hne
        | exact absurd hlt (by rw [isGridLexLT_iff, Fin.ext_iff]; dsimp; omega)
        | simp [c00, c01, c10, c11]
    · rcases h with h | h | h | h | h | h <;> cases h <;>
        exact ⟨by dsimp [c00, c01, c10, c11]; simp [isGridLexLT_iff, Fin.ext_iff]; omega,
          by dsimp [c00, c01, c10, c11]; simp [Prod.ext_iff, Fin.ext_iff]; omega,
          by dsimp [c00, c01, c10, c11]; simp, by dsimp [c00, c01, c10, c11]; simp⟩
  rw [hP]; repeat' rw [Finset.sum_insert (by
    simp [c00, c01, c10, c11, Prod.ext_iff, Fin.ext_iff]; omega)]
  rw [Finset.sum_singleton]
  have h00_01 := admissibleConePairKindCount_topLeft_topRight hm hn maxKind
  have h00_10 : admissibleConePairKindCount maxKind c00 c10 = 0 := by
    rw [← admissibleConePairKindCount_gridSwapEquiv]
    simpa [c00, c10] using admissibleConePairKindCount_topLeft_topRight hn hm maxKind
  have hR1 : gridRowRevEquiv m n c00 = c10 := by
    ext <;> simp [c00, c10, gridRowRevEquiv_apply, Fin.val_rev]
  have hR2 : gridRowRevEquiv m n c01 = c11 := by
    ext <;> simp [c01, c11, gridRowRevEquiv_apply, Fin.val_rev]
  have hC1 : gridColRevEquiv m n c00 = c01 := by
    ext <;> simp [c00, c01, gridColRevEquiv_apply, Fin.val_rev]
  have hC2 : gridColRevEquiv m n c10 = c11 := by
    ext <;> simp [c10, c11, gridColRevEquiv_apply, Fin.val_rev]
  have hC3 : gridColRevEquiv m n c11 = c10 := by
    ext <;> simp [c10, c11, gridColRevEquiv_apply, Fin.val_rev]; omega
  rw [show admissibleConePairKindCount maxKind c10 c11 = 0 from by
      rw [← hR1, ← hR2, admissibleConePairKindCount_gridRowRevEquiv, h00_01],
    show admissibleConePairKindCount maxKind c01 c11 = 0 from by
      rw [← hC1, ← hC2, admissibleConePairKindCount_gridColRevEquiv, h00_10],
    show admissibleConePairKindCount maxKind c01 c10 =
        admissibleConePairKindCount maxKind c00 c11 from by
      rw [← hC1, ← hC3, admissibleConePairKindCount_gridColRevEquiv], h00_01, h00_10]
  obtain ⟨h_ee, h_ce, h_cc⟩ := admissibleConePairKindCount_topLeft_bottomRight hm hn
  dsimp only [c00, c11]; cases maxKind <;> simp [h_ee, h_ce, h_cc]

/-- Exact count for $CC|CC$ ($m, n \ge 3$): $0$. -/
theorem card_twoMinTwoMaxFamily_cc_cc {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (twoMinTwoMaxFamily m n .cc .cc).card = 0 := by
  simpa using card_twoMinTwoMaxFamily_cc_any hm hn .cc

/-- Exact count for $CC|CE$ ($m, n \ge 3$): $0$. -/
theorem card_twoMinTwoMaxFamily_cc_ce {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (twoMinTwoMaxFamily m n .cc .ce).card = 0 := by
  simpa using card_twoMinTwoMaxFamily_cc_any hm hn .ce

/-- Exact count for $CC|EE$ ($m, n \ge 3$): $4$. -/
theorem card_twoMinTwoMaxFamily_cc_ee {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (twoMinTwoMaxFamily m n .cc .ee).card = 4 := by
  simpa using card_twoMinTwoMaxFamily_cc_any hm hn .ee

/-- Exact count for $CE|CC$ ($m, n \ge 3$): $0$. -/
theorem card_twoMinTwoMaxFamily_ce_cc {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (twoMinTwoMaxFamily m n .ce .cc).card = 0 := by
  rw [card_twoMinTwoMaxFamily_swap]; exact card_twoMinTwoMaxFamily_cc_ce hm hn

/-- Exact count for $EE|CC$ ($m, n \ge 3$): $4$. -/
theorem card_twoMinTwoMaxFamily_ee_cc {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (twoMinTwoMaxFamily m n .ee .cc).card = 4 := by
  rw [card_twoMinTwoMaxFamily_swap]; exact card_twoMinTwoMaxFamily_cc_ee hm hn

end CornerCornerFamily

end Papers.arxiv_2606_22614
