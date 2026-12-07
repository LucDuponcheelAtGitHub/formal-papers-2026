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

public import Papers.arxiv_2606_22614.DiameterBounds
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic.Ring

/-!
# Monotone Rearrangement, Simplicial Neighborhoods, and Slowest-Chain Reduction

This module formalizes the coordinatewise-monotone rearrangement of integer $1$-Lipschitz grid
functions via `Tuple.sort`, closure of simplicial initial segments under the closed grid
neighborhood, and the unconditional reduction of the diameter upper bound on
`Combinatorics.Grid.heightFlipGraph` to `Combinatorics.Grid.SlowestChainConjectureFor` under
standard Lean axioms.

## Main declarations

- **Sorted-tuple $1$-Lipschitz and order helpers**:
  `Papers.«arxiv-2606.22614».oneStepLipschitz_comp_sort`,
  `Papers.«arxiv-2606.22614».natAbs_sub_comp_sort_le_one`,
  `Papers.«arxiv-2606.22614».monotone_comp_sort_of_le`.
- **Monotone rearrangement**: `Papers.«arxiv-2606.22614».rowSort`,
  `Papers.«arxiv-2606.22614».colSort`, `Papers.«arxiv-2606.22614».monotoneRearrangement`,
  `Papers.«arxiv-2606.22614».monotone_monotoneRearrangement`,
  `Papers.«arxiv-2606.22614».multiset_map_monotoneRearrangement`,
  `Papers.«arxiv-2606.22614».l1MedianDisp_monotoneRearrangement`,
  `Papers.«arxiv-2606.22614».IsIntOneLipschitz.monotoneRearrangement`,
  `Papers.«arxiv-2606.22614».prop_monotone_rearrangement`.
- **Simplicial initial-segment closure**:
  `Papers.«arxiv-2606.22614».finsetClosedNeighborFinset_simplicialInitialSegment_closed`,
  `Papers.«arxiv-2606.22614».lem_Ninit`.
- **Reduction to the Slowest-Chain Conjecture**:
  `Papers.«arxiv-2606.22614».diagDispSum_eq_chainDisp_antidiagonalChain`,
  `Papers.«arxiv-2606.22614».sublevelChain`,
  `Papers.«arxiv-2606.22614».isNuChain_sublevelChain`,
  `Papers.«arxiv-2606.22614».l1MedianDisp_eq_chainDisp_sublevelChain`,
  `Papers.«arxiv-2606.22614».l1MedianDisp_le_diagDispSum_of_slowestChainConjectureFor`,
  `Papers.«arxiv-2606.22614».diam_heightFlipGraph_eq_diagDispSum_of_slowestChainConjecture`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`, Section 4):
  - Proposition 4.4: `oneStepLipschitz_comp_sort`, `natAbs_sub_comp_sort_le_one`,
    `monotone_comp_sort_of_le`, `monotoneRearrangement`, `prop_monotone_rearrangement`.
  - Lemma 4.5: `finsetClosedNeighborFinset_simplicialInitialSegment_closed`,
    `lem_Ninit`.
  - Conjecture 4.6: `diagDispSum_eq_chainDisp_antidiagonalChain`,
    `isNuChain_sublevelChain`, `l1MedianDisp_eq_chainDisp_sublevelChain`,
    `l1MedianDisp_le_diagDispSum_of_slowestChainConjectureFor`,
    `diam_heightFlipGraph_eq_diagDispSum_of_slowestChainConjecture`.
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid

section MonotoneRearrangement

private lemma exists_eq_of_oneStepLipschitz_walk {L : ℕ} (f : Fin L → ℤ)
    (hf : ∀ i : Fin L, (h : i.1 + 1 < L) → (f i - f ⟨i.1 + 1, h⟩).natAbs ≤ 1)
    (x : ℤ) :
    ∀ (d : ℕ) (a b : Fin L), b.1 = a.1 + d →
      (f a ≤ x ∧ x ≤ f b) ∨ (f b ≤ x ∧ x ≤ f a) → ∃ i : Fin L, f i = x
  | 0, a, b, hd, hbet => by
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact ⟨a, by omega⟩
  | d + 1, a, b, hd, hbet => by
    have ha1 : a.1 + 1 < L := by have := b.isLt; omega
    let a' : Fin L := ⟨a.1 + 1, ha1⟩
    have hstep := hf a ha1
    by_cases hax : f a = x
    · exact ⟨a, hax⟩
    · by_cases ha'x : f a' = x
      · exact ⟨a', ha'x⟩
      · refine exists_eq_of_oneStepLipschitz_walk f hf x d a' b (by dsimp [a']; omega) ?_
        rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by dsimp [a'] at hstep ha'x ⊢; omega, h2⟩
        · exact Or.inr ⟨h1, by dsimp [a'] at hstep ha'x ⊢; omega⟩

private lemma exists_eq_of_oneStepLipschitz {L : ℕ} (f : Fin L → ℤ)
    (hf : ∀ i : Fin L, (h : i.1 + 1 < L) → (f i - f ⟨i.1 + 1, h⟩).natAbs ≤ 1)
    {a b : Fin L} {x : ℤ} (hax : f a ≤ x) (hxb : x ≤ f b) : ∃ i : Fin L, f i = x := by
  rcases le_or_gt a.1 b.1 with hab | hba
  · exact exists_eq_of_oneStepLipschitz_walk f hf x (b.1 - a.1) a b (by omega)
      (Or.inl ⟨hax, hxb⟩)
  · exact exists_eq_of_oneStepLipschitz_walk f hf x (a.1 - b.1) b a (by omega)
      (Or.inr ⟨hax, hxb⟩)

/-- Sorting a $1$-step Lipschitz integer tuple $f : \mathrm{Fin}\,L \to \mathbb{Z}$ preserves
unit steps with nonnegative increments $0 \le (f \circ \mathrm{Tuple.sort}\,f)(k+1) -
(f \circ \mathrm{Tuple.sort}\,f)(k) \le 1$. -/
lemma oneStepLipschitz_comp_sort {L : ℕ} (f : Fin L → ℤ)
    (hf : ∀ i : Fin L, (h : i.1 + 1 < L) → (f i - f ⟨i.1 + 1, h⟩).natAbs ≤ 1)
    (k : Fin L) (hk : k.1 + 1 < L) :
    0 ≤ (f ∘ Tuple.sort f) ⟨k.1 + 1, hk⟩ - (f ∘ Tuple.sort f) k ∧
      (f ∘ Tuple.sort f) ⟨k.1 + 1, hk⟩ - (f ∘ Tuple.sort f) k ≤ 1 := by
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have hle : (f ∘ Tuple.sort f) k ≤ (f ∘ Tuple.sort f) ⟨k.1 + 1, hk⟩ :=
    hmono (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
  refine ⟨by omega, ?_⟩
  by_contra hgt
  push Not at hgt
  dsimp only [Function.comp_apply] at hle hgt
  let x : ℤ := f (Tuple.sort f k) + 1
  obtain ⟨i, hi⟩ := exists_eq_of_oneStepLipschitz f hf (a := Tuple.sort f k)
    (b := Tuple.sort f ⟨k.1 + 1, hk⟩) (x := x) (by dsimp [x]; omega) (by dsimp [x]; omega)
  let j : Fin L := (Tuple.sort f).symm i
  have hgj : f (Tuple.sort f j) = x := by
    dsimp only [j]
    rw [Equiv.apply_symm_apply]
    exact hi
  rcases le_or_gt j k with hjk | hkj
  · have h1 := hmono hjk
    dsimp only [Function.comp_apply] at h1
    dsimp only [x] at hgj
    omega
  · have hk1j : ⟨k.1 + 1, hk⟩ ≤ j := Fin.le_iff_val_le_val.mpr (by dsimp only; omega)
    have h2 := hmono hk1j
    dsimp only [Function.comp_apply] at h2
    dsimp only [x] at hgj
    omega

private lemma comp_sort_le_add {L : ℕ} (f g : Fin L → ℤ) (d : ℤ)
    (hfg : ∀ i : Fin L, f i ≤ g i + d) (k : Fin L) :
    (f ∘ Tuple.sort f) k ≤ (g ∘ Tuple.sort g) k + d := by
  have hsf := Tuple.monotone_sort f
  have hsg := Tuple.monotone_sort g
  have hcard_f : ∀ a : ℤ,
      (Finset.univ.filter fun i : Fin L ↦ (f ∘ Tuple.sort f) i ≤ a).card =
        (Finset.univ.filter fun i : Fin L ↦ f i ≤ a).card := fun a ↦ by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_equiv (Tuple.sort f) _ _ fun _ ↦ rfl
  have hcard_g : ∀ a : ℤ,
      (Finset.univ.filter fun i : Fin L ↦ (g ∘ Tuple.sort g) i ≤ a).card =
        (Finset.univ.filter fun i : Fin L ↦ g i ≤ a).card := fun a ↦ by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fintype.sum_equiv (Tuple.sort g) _ _ fun _ ↦ rfl
  have hk_lt : (k : ℕ) < (Finset.univ.filter fun i : Fin L ↦
      (g ∘ Tuple.sort g) i ≤ (g ∘ Tuple.sort g) k).card :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone hsg).mpr le_rfl
  have hle_card :
      (Finset.univ.filter fun i : Fin L ↦
        (g ∘ Tuple.sort g) i ≤ (g ∘ Tuple.sort g) k).card ≤
      (Finset.univ.filter fun i : Fin L ↦
        (f ∘ Tuple.sort f) i ≤ (g ∘ Tuple.sort g) k + d).card := by
    rw [hcard_g, hcard_f]
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, (hfg i).trans (add_le_add hi.2 le_rfl)⟩
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone hsf).mp (lt_of_lt_of_le hk_lt hle_card)

/-- Sorting two integer tuples within entrywise distance $1$ preserves entrywise distance $1$. -/
lemma natAbs_sub_comp_sort_le_one {L : ℕ} (f g : Fin L → ℤ)
    (hfg : ∀ i : Fin L, (f i - g i).natAbs ≤ 1) (k : Fin L) :
    ((f ∘ Tuple.sort f) k - (g ∘ Tuple.sort g) k).natAbs ≤ 1 := by
  have h1 := comp_sort_le_add f g 1 (fun i ↦ by have := hfg i; omega) k
  have h2 := comp_sort_le_add g f 1 (fun i ↦ by have := hfg i; omega) k
  omega

/-- Sorting preserves entrywise order between integer tuples. -/
lemma monotone_comp_sort_of_le {L : ℕ} (f g : Fin L → ℤ)
    (hfg : ∀ i : Fin L, f i ≤ g i) (k : Fin L) :
    (f ∘ Tuple.sort f) k ≤ (g ∘ Tuple.sort g) k := by
  simpa using comp_sort_le_add f g 0 (fun i ↦ by simpa using hfg i) k

/-- Row-wise increasing rearrangement of $\varphi : \mathrm{Fin}\,m \times \mathrm{Fin}\,n \to
\mathbb{Z}$. -/
def rowSort {m n : ℕ} (φ : Fin m × Fin n → ℤ) (p : Fin m × Fin n) : ℤ :=
  φ (p.1, Tuple.sort (fun c ↦ φ (p.1, c)) p.2)

/-- Definitional expansion of `rowSort`. -/
lemma rowSort_def {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    rowSort φ = fun p ↦ φ (p.1, Tuple.sort (fun c ↦ φ (p.1, c)) p.2) := by rfl

/-- Pointwise evaluation of `rowSort`. -/
@[simp] lemma rowSort_apply {m n : ℕ} (φ : Fin m × Fin n → ℤ) (p : Fin m × Fin n) :
    rowSort φ p = φ (p.1, Tuple.sort (fun c ↦ φ (p.1, c)) p.2) := by rfl

/-- Column-wise increasing rearrangement of $\varphi : \mathrm{Fin}\,m \times \mathrm{Fin}\,n \to
\mathbb{Z}$. -/
def colSort {m n : ℕ} (φ : Fin m × Fin n → ℤ) (p : Fin m × Fin n) : ℤ :=
  φ (Tuple.sort (fun r ↦ φ (r, p.2)) p.1, p.2)

/-- Definitional expansion of `colSort`. -/
lemma colSort_def {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    colSort φ = fun p ↦ φ (Tuple.sort (fun r ↦ φ (r, p.2)) p.1, p.2) := by rfl

/-- Pointwise evaluation of `colSort`. -/
@[simp] lemma colSort_apply {m n : ℕ} (φ : Fin m × Fin n → ℤ) (p : Fin m × Fin n) :
    colSort φ p = φ (Tuple.sort (fun r ↦ φ (r, p.2)) p.1, p.2) := by rfl

/-- The coordinatewise-monotone rearrangement $\varphi^*$ obtained by sorting each row in
increasing order and then sorting each column of the result in increasing order. -/
def monotoneRearrangement {m n : ℕ} (φ : Fin m × Fin n → ℤ) : Fin m × Fin n → ℤ :=
  colSort (rowSort φ)

/-- Definitional expansion of `monotoneRearrangement`. -/
lemma monotoneRearrangement_def {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    monotoneRearrangement φ = colSort (rowSort φ) := by rfl

/-- Pointwise evaluation of `monotoneRearrangement`. -/
@[simp] lemma monotoneRearrangement_apply {m n : ℕ} (φ : Fin m × Fin n → ℤ)
    (p : Fin m × Fin n) :
    monotoneRearrangement φ p = colSort (rowSort φ) p := by rfl

private def rowSortPerm {m n : ℕ} (φ : Fin m × Fin n → ℤ) : Equiv.Perm (Fin m × Fin n) where
  toFun p := (p.1, Tuple.sort (fun c ↦ φ (p.1, c)) p.2)
  invFun p := (p.1, (Tuple.sort (fun c ↦ φ (p.1, c))).symm p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def colSortPerm {m n : ℕ} (φ : Fin m × Fin n → ℤ) : Equiv.Perm (Fin m × Fin n) where
  toFun p := (Tuple.sort (fun r ↦ φ (r, p.2)) p.1, p.2)
  invFun p := ((Tuple.sort (fun r ↦ φ (r, p.2))).symm p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma multiset_map_comp_perm {α : Type*} [Fintype α] (f : α → ℤ) (σ : Equiv.Perm α) :
    Multiset.map (f ∘ σ) Finset.univ.val = Multiset.map f Finset.univ.val := by
  rw [← Multiset.map_map]
  congr 1
  simp

/-- `rowSort` preserves the multiset of grid values. -/
lemma multiset_map_rowSort {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    Multiset.map (rowSort φ) Finset.univ.val = Multiset.map φ Finset.univ.val := by
  have hcomp : rowSort φ = φ ∘ rowSortPerm φ := funext fun p ↦ rfl
  rw [hcomp]
  exact multiset_map_comp_perm φ (rowSortPerm φ)

/-- `colSort` preserves the multiset of grid values. -/
lemma multiset_map_colSort {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    Multiset.map (colSort φ) Finset.univ.val = Multiset.map φ Finset.univ.val := by
  have hcomp : colSort φ = φ ∘ colSortPerm φ := funext fun p ↦ rfl
  rw [hcomp]
  exact multiset_map_comp_perm φ (colSortPerm φ)

/-- `monotoneRearrangement` preserves the multiset of grid values. -/
lemma multiset_map_monotoneRearrangement {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    Multiset.map (monotoneRearrangement φ) Finset.univ.val = Multiset.map φ Finset.univ.val := by
  rw [monotoneRearrangement_def, multiset_map_colSort, multiset_map_rowSort]

/-- `monotoneRearrangement` preserves `Combinatorics.Grid.l1MedianDisp`. -/
theorem l1MedianDisp_monotoneRearrangement {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    l1MedianDisp (monotoneRearrangement φ) = l1MedianDisp φ :=
  l1MedianDisp_eq_of_map_eq _ _ (multiset_map_monotoneRearrangement φ)

/-- Every row of `rowSort` $\varphi$ is nondecreasing. -/
lemma monotone_rowSort_row {m n : ℕ} (φ : Fin m × Fin n → ℤ) (i : Fin m) :
    Monotone (fun j : Fin n ↦ rowSort φ (i, j)) := by
  have h := Tuple.monotone_sort (fun c ↦ φ (i, c))
  exact h

/-- `colSort` preserves row-wise monotonicity and makes every column nondecreasing. -/
lemma monotone_colSort_of_row_monotone {m n : ℕ} {ψ : Fin m × Fin n → ℤ}
    (hrow : ∀ i : Fin m, Monotone (fun j : Fin n ↦ ψ (i, j))) :
    Monotone (colSort ψ) := by
  have hcol : ∀ j : Fin n, Monotone (fun i : Fin m ↦ colSort ψ (i, j)) := fun j ↦
    Tuple.monotone_sort (fun r ↦ ψ (r, j))
  have hrow' : ∀ i : Fin m, Monotone (fun j : Fin n ↦ colSort ψ (i, j)) := by
    intro i j₁ j₂ hj
    exact monotone_comp_sort_of_le (fun r ↦ ψ (r, j₁)) (fun r ↦ ψ (r, j₂))
      (fun r ↦ hrow r hj) i
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩
  exact (hcol j₁ hi).trans (hrow' i₂ hj)

/-- `monotoneRearrangement` $\varphi$ is monotone in the product order on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
theorem monotone_monotoneRearrangement {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    Monotone (monotoneRearrangement φ) := by
  rw [monotoneRearrangement_def]
  exact monotone_colSort_of_row_monotone (monotone_rowSort_row φ)

private lemma isIntOneLipschitz_iff_row_col {m n : ℕ} (f : Fin m × Fin n → ℤ) :
    IsIntOneLipschitz f ↔
      (∀ (i : Fin m) (j : Fin n) (hj : j.1 + 1 < n),
        (f (i, j) - f (i, ⟨j.1 + 1, hj⟩)).natAbs ≤ 1) ∧
      (∀ (j : Fin n) (i : Fin m) (hi : i.1 + 1 < m),
        (f (i, j) - f (⟨i.1 + 1, hi⟩, j)).natAbs ≤ 1) := by
  rw [isIntOneLipschitz_iff]
  constructor
  · intro hf
    refine ⟨fun i j hj ↦ hf (rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)),
      fun j i hi ↦ hf (rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩))⟩
  · rintro ⟨hrow, hcol⟩ ⟨u1, u2⟩ ⟨v1, v2⟩ huv
    rw [rectGridGraph_adj_iff] at huv
    dsimp only at huv
    rcases huv with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · have hv : (v1, v2) = (u1, ⟨u2.1 + 1, h2 ▸ v2.isLt⟩) :=
        Prod.ext h1.symm (Fin.ext h2.symm)
      rw [hv]
      exact hrow u1 u2 (h2 ▸ v2.isLt)
    · have hu : (u1, u2) = (v1, ⟨v2.1 + 1, h2 ▸ u2.isLt⟩) :=
        Prod.ext h1 (Fin.ext h2.symm)
      rw [hu]
      have h := hrow v1 v2 (h2 ▸ u2.isLt)
      omega
    · have hv : (v1, v2) = (⟨u1.1 + 1, h1 ▸ v1.isLt⟩, u2) :=
        Prod.ext (Fin.ext h1.symm) h2.symm
      rw [hv]
      exact hcol u2 u1 (h1 ▸ v1.isLt)
    · have hu : (u1, u2) = (⟨v1.1 + 1, h1 ▸ u1.isLt⟩, v2) :=
        Prod.ext (Fin.ext h1.symm) h2
      rw [hu]
      have h := hcol v2 v1 (h1 ▸ u1.isLt)
      omega

/-- `rowSort` preserves `IsIntOneLipschitz`. -/
lemma IsIntOneLipschitz.rowSort {m n : ℕ} {φ : Fin m × Fin n → ℤ} (hφ : IsIntOneLipschitz φ) :
    IsIntOneLipschitz (rowSort φ) := by
  obtain ⟨hrow, hcol⟩ := (isIntOneLipschitz_iff_row_col φ).mp hφ
  rw [isIntOneLipschitz_iff_row_col]
  refine ⟨fun i j hj ↦ ?_, fun j i hi ↦ ?_⟩
  · have h := oneStepLipschitz_comp_sort (fun c ↦ φ (i, c)) (hrow i) j hj
    dsimp only [Function.comp_apply] at h
    rw [rowSort_apply, rowSort_apply]
    dsimp only
    omega
  · rw [rowSort_apply, rowSort_apply]
    exact natAbs_sub_comp_sort_le_one (fun c ↦ φ (i, c)) (fun c ↦ φ (⟨i.1 + 1, hi⟩, c))
      (fun c ↦ hcol c i hi) j

/-- `colSort` preserves `IsIntOneLipschitz`. -/
lemma IsIntOneLipschitz.colSort {m n : ℕ} {ψ : Fin m × Fin n → ℤ} (hψ : IsIntOneLipschitz ψ) :
    IsIntOneLipschitz (colSort ψ) := by
  obtain ⟨hrow, hcol⟩ := (isIntOneLipschitz_iff_row_col ψ).mp hψ
  rw [isIntOneLipschitz_iff_row_col]
  refine ⟨fun i j hj ↦ ?_, fun j i hi ↦ ?_⟩
  · rw [colSort_apply, colSort_apply]
    exact natAbs_sub_comp_sort_le_one (fun r ↦ ψ (r, j)) (fun r ↦ ψ (r, ⟨j.1 + 1, hj⟩))
      (fun r ↦ hrow r j hj) i
  · have h := oneStepLipschitz_comp_sort (fun r ↦ ψ (r, j)) (hcol j) i hi
    dsimp only [Function.comp_apply] at h
    rw [colSort_apply, colSort_apply]
    dsimp only
    omega

/-- `monotoneRearrangement` preserves `IsIntOneLipschitz`. -/
theorem IsIntOneLipschitz.monotoneRearrangement {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) : IsIntOneLipschitz (monotoneRearrangement φ) := by
  rw [monotoneRearrangement_def]
  exact hφ.rowSort.colSort

/-- **Monotone Reduction**: every integer $1$-Lipschitz grid function $\varphi$ has the same value
multiset and the same $\ell_1$ median dispersion as a coordinatewise-monotone integer
$1$-Lipschitz function $\psi$. -/
theorem prop_monotone_rearrangement {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) :
    ∃ ψ : Fin m × Fin n → ℤ,
      Monotone ψ ∧ IsIntOneLipschitz ψ ∧
        Multiset.map ψ Finset.univ.val = Multiset.map φ Finset.univ.val ∧
        l1MedianDisp ψ = l1MedianDisp φ :=
  ⟨monotoneRearrangement φ, monotone_monotoneRearrangement φ,
    hφ.monotoneRearrangement, multiset_map_monotoneRearrangement φ,
    l1MedianDisp_monotoneRearrangement φ⟩

end MonotoneRearrangement

section SimplicialNeighborhood

private lemma eq_simplicialInitialSegment_of_downwardClosed {m n : ℕ}
    (A : Finset (Fin m × Fin n))
    (hA : ∀ ⦃u v : Fin m × Fin n⦄, simplicialLT u v → v ∈ A → u ∈ A) :
    A = simplicialInitialSegment m n A.card := by
  let R : Finset ℕ := A.image (simplicialRank m n)
  have hRcard : R.card = A.card :=
    Finset.card_image_of_injective A (simplicialRank_inj m n)
  have hRdown : ∀ x ∈ R, ∀ y < x, y ∈ R := by
    intro x hx y hyx
    obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hx
    have hylt : y < m * n := lt_trans hyx (simplicialRank_lt_mul m n v)
    obtain ⟨u, rfl⟩ := exists_simplicialRank_eq hylt
    exact Finset.mem_image.mpr ⟨u, hA (simplicialRank_lt_iff.mp hyx) hvA, rfl⟩
  have hRsub : R ⊆ Finset.range A.card := by
    intro x hx
    rw [Finset.mem_range]
    have hrange_sub : Finset.range (x + 1) ⊆ R := by
      intro y hy
      rw [Finset.mem_range] at hy
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hy) with hlt | rfl
      · exact hRdown x hx y hlt
      · exact hx
    have hle := Finset.card_le_card hrange_sub
    rw [Finset.card_range, hRcard] at hle
    omega
  have hReq : R = Finset.range A.card :=
    Finset.eq_of_subset_of_card_le hRsub (by rw [Finset.card_range, hRcard])
  ext u
  rw [mem_simplicialInitialSegment_iff, ← Finset.mem_range, ← hReq, Finset.mem_image]
  exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨v, hvA, huv⟩ ↦ (simplicialRank_inj m n huv) ▸ hvA⟩

private lemma simplicialLT_closedNeighbor_simplicialInitialSegment (m n s : ℕ) :
    ∀ ⦃u v : Fin m × Fin n⦄, simplicialLT u v →
      v ∈ (rectGridGraph m n).finsetClosedNeighborFinset (simplicialInitialSegment m n s) →
      u ∈ (rectGridGraph m n).finsetClosedNeighborFinset (simplicialInitialSegment m n s) := by
  intro u v huv hv
  rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hv ⊢
  rcases hv with hvI | ⟨w, hwI, hadj⟩
  · refine Or.inl (mem_simplicialInitialSegment_iff.mpr ?_)
    exact lt_trans (simplicialRank_lt_iff.mpr huv) (mem_simplicialInitialSegment_iff.mp hvI)
  · by_cases hvI : v ∈ simplicialInitialSegment m n s
    · refine Or.inl (mem_simplicialInitialSegment_iff.mpr ?_)
      exact lt_trans (simplicialRank_lt_iff.mpr huv) (mem_simplicialInitialSegment_iff.mp hvI)
    · have hwltv : simplicialLT w v := by
        rw [← simplicialRank_lt_iff]
        have hws := mem_simplicialInitialSegment_iff.mp hwI
        have hvs : s ≤ simplicialRank m n v := by
          by_contra hlt
          push Not at hlt
          exact hvI (mem_simplicialInitialSegment_iff.mpr hlt)
        omega
      have hvw_step :
          (v.1.1 = w.1.1 ∧ v.2.1 = w.2.1 + 1) ∨ (v.1.1 = w.1.1 + 1 ∧ v.2.1 = w.2.1) := by
        rw [rectGridGraph_adj_iff] at hadj
        rw [simplicialLT_iff] at hwltv
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
        · have : (w.1 : ℕ) = v.1 := congrArg Fin.val h1
          exact Or.inl ⟨this.symm, h2.symm⟩
        · have : (w.1 : ℕ) = v.1 := congrArg Fin.val h1
          omega
        · have : (w.2 : ℕ) = v.2 := congrArg Fin.val h2
          exact Or.inr ⟨h1.symm, this.symm⟩
        · have : (w.2 : ℕ) = v.2 := congrArg Fin.val h2
          omega
      rw [simplicialLT_iff] at huv
      by_cases hlt_w : (u.1 : ℕ) + u.2 < (w.1 : ℕ) + w.2
      · refine Or.inl (mem_simplicialInitialSegment_iff.mpr ?_)
        exact lt_trans (simplicialRank_lt_iff.mpr (simplicialLT_iff.mpr (Or.inl hlt_w)))
          (mem_simplicialInitialSegment_iff.mp hwI)
      · by_cases heq_w : (u.1 : ℕ) + u.2 = (w.1 : ℕ) + w.2
        · by_cases hrow : (u.1 : ℕ) ≤ w.1
          · rcases lt_or_eq_of_le hrow with hrow_lt | hrow_eq
            · refine Or.inl (mem_simplicialInitialSegment_iff.mpr ?_)
              exact lt_trans (simplicialRank_lt_iff.mpr
                (simplicialLT_iff.mpr (Or.inr ⟨heq_w, hrow_lt⟩)))
                (mem_simplicialInitialSegment_iff.mp hwI)
            · have huw : u = w := Prod.ext (Fin.ext hrow_eq) (Fin.ext (by omega))
              exact Or.inl (huw ▸ hwI)
          · have hu1_pos : 0 < (u.1 : ℕ) := by omega
            let u' : Fin m × Fin n := (⟨u.1.1 - 1, by omega⟩, u.2)
            have hadj_u : (rectGridGraph m n).Adj u' u :=
              rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl (by dsimp [u']; omega)⟩)
            have hu'w : simplicialLT u' w := by
              rw [simplicialLT_iff]
              exact Or.inl (by dsimp [u']; omega)
            have hu'I : u' ∈ simplicialInitialSegment m n s :=
              mem_simplicialInitialSegment_iff.mpr
                (lt_trans (simplicialRank_lt_iff.mpr hu'w)
                  (mem_simplicialInitialSegment_iff.mp hwI))
            exact Or.inr ⟨u', hu'I, hadj_u⟩
        · have heq_v : (u.1 : ℕ) + u.2 = (v.1 : ℕ) + v.2 ∧ (u.1 : ℕ) < v.1 := by omega
          have hu1_le : (u.1 : ℕ) ≤ w.1 := by rcases hvw_step with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have hu2_pos : 0 < (u.2 : ℕ) := by rcases hvw_step with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          let u' : Fin m × Fin n := (u.1, ⟨u.2.1 - 1, by omega⟩)
          have hadj_u : (rectGridGraph m n).Adj u' u :=
            rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl (by dsimp [u']; omega)⟩)
          have hu'I : u' ∈ simplicialInitialSegment m n s := by
            rcases lt_or_eq_of_le hu1_le with hlt_row | heq_row
            · have hu'w : simplicialLT u' w := by
                rw [simplicialLT_iff]
                refine Or.inr ⟨?_, hlt_row⟩
                rcases hvw_step with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp [u'] <;> omega
              exact mem_simplicialInitialSegment_iff.mpr
                (lt_trans (simplicialRank_lt_iff.mpr hu'w)
                  (mem_simplicialInitialSegment_iff.mp hwI))
            · have hu'w : u' = w := by
                refine Prod.ext (Fin.ext heq_row) (Fin.ext ?_)
                rcases hvw_step with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp [u'] <;> omega
              exact hu'w ▸ hwI
          exact Or.inr ⟨u', hu'I, hadj_u⟩

/-- **Simplicial Closed-Neighborhood Closure**: for all $m, n, s \in \mathbb{N}$, the closed
neighborhood of `Combinatorics.Grid.simplicialInitialSegment` $m$ $n$ $s$ in
`Combinatorics.Grid.rectGridGraph` $m$ $n$ is again a simplicial initial segment. -/
theorem finsetClosedNeighborFinset_simplicialInitialSegment_closed (m n s : ℕ) :
    ∃ t : ℕ,
      (rectGridGraph m n).finsetClosedNeighborFinset (simplicialInitialSegment m n s) =
        simplicialInitialSegment m n t :=
  ⟨((rectGridGraph m n).finsetClosedNeighborFinset (simplicialInitialSegment m n s)).card,
    eq_simplicialInitialSegment_of_downwardClosed _
      (simplicialLT_closedNeighbor_simplicialInitialSegment m n s)⟩

/-- **Initial-Segment Neighborhood Lemma** (Lemma 4.5): for $m \ge n$ and every $s$,
the closed neighborhood of `Combinatorics.Grid.simplicialInitialSegment` $m$ $n$ $s$ is again a
simplicial initial segment. -/
theorem lem_Ninit {m n : ℕ} (_ : n ≤ m) (s : ℕ) :
    ∃ t : ℕ,
      (rectGridGraph m n).finsetClosedNeighborFinset (simplicialInitialSegment m n s) =
        simplicialInitialSegment m n t :=
  finsetClosedNeighborFinset_simplicialInitialSegment_closed m n s

end SimplicialNeighborhood

section SlowestChainReduction

/-- `diagDispSum` $m$ $n$ equals `Combinatorics.Grid.chainDisp` $(m \cdot n)$ of
`Combinatorics.Grid.antidiagonalChain` $m$ $n$. -/
theorem diagDispSum_eq_chainDisp_antidiagonalChain (m n : ℕ) :
    diagDispSum m n = chainDisp (m * n) (antidiagonalChain m n) := by
  by_cases hpos : 0 < m ∧ 0 < n
  · obtain ⟨hm, hn⟩ := hpos
    rw [diagDispSum_def]
    have hbound : ∀ v : Fin m × Fin n,
        (0 : ℤ) ≤ RectGridHeightFn.standard m n v ∧
          (RectGridHeightFn.standard m n v : ℤ) ≤ (m : ℤ) + n - 1 := by
      intro v
      rw [RectGridHeightFn.standard_apply]
      have h1 := v.1.isLt
      have h2 := v.2.isLt
      omega
    rw [l1MedianDisp_eq_sum_levelCrossing (RectGridHeightFn.standard m n) hbound]
    have hnu := isNuChain_antidiagonalChain m n
    rw [hnu.chainDisp_eq_sum_Icc (a := 0) (b := (m : ℤ) + n - 2)
      (fun ℓ hℓ ↦ antidiagonalChain_of_neg hℓ)
      (fun ℓ hℓ ↦ antidiagonalChain_of_ge (by omega))]
    have hIco : Finset.Ico (0 : ℤ) ((m : ℤ) + n - 1) =
        Finset.Icc (0 : ℤ) ((m : ℤ) + n - 2) := by
      ext ℓ
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hIco]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
    have hfilt : (Finset.univ.filter fun v : Fin m × Fin n ↦
        RectGridHeightFn.standard m n v ≤ ℓ) =
        (Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℤ) + p.2 ≤ ℓ) := by
      ext p
      simp [RectGridHeightFn.standard_apply]
    rw [hcard, hfilt, antidiagonalChain_apply]
  · have hmn : m * n = 0 := by
      rcases not_and_or.mp hpos with hm | hn
      · have h0 : m = 0 := by omega
        simp [h0]
      · have h0 : n = 0 := by omega
        simp [h0]
    have hemp : IsEmpty (Fin m × Fin n) := by
      rcases not_and_or.mp hpos with hm | hn
      · have h0 : m = 0 := by omega
        subst h0; infer_instance
      · have h0 : n = 0 := by omega
        subst h0; infer_instance
    have hdisp0 : diagDispSum m n = 0 := by
      rw [diagDispSum_def]
      exact Nat.eq_zero_of_le_zero
        ((l1MedianDisp_le _ 0).trans_eq (by simp [Finset.univ_eq_empty]))
    rw [hdisp0, hmn, chainDisp_zero_left]

/-- The sublevel cardinality sequence $\ell \mapsto \#\{u \in \mathrm{Fin}\,m \times
\mathrm{Fin}\,n \mid \varphi(u) \le \ell\}$. -/
def sublevelChain {m n : ℕ} (φ : Fin m × Fin n → ℤ) (ℓ : ℤ) : ℕ :=
  (Finset.univ.filter fun u : Fin m × Fin n ↦ φ u ≤ ℓ).card

/-- Definitional expansion of `sublevelChain`. -/
lemma sublevelChain_def {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    sublevelChain φ = fun ℓ ↦ (Finset.univ.filter fun u : Fin m × Fin n ↦ φ u ≤ ℓ).card := by
  rfl

/-- Pointwise evaluation of `sublevelChain`. -/
@[simp] lemma sublevelChain_apply {m n : ℕ} (φ : Fin m × Fin n → ℤ) (ℓ : ℤ) :
    sublevelChain φ ℓ = (Finset.univ.filter fun u : Fin m × Fin n ↦ φ u ≤ ℓ).card := by rfl

/-- The sublevel cardinality sequence of a monotone integer $1$-Lipschitz grid function is a
$\nu$-chain (`Combinatorics.Grid.IsNuChain`). -/
theorem isNuChain_sublevelChain {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hm : Monotone φ) (hlip : IsIntOneLipschitz φ) :
    IsNuChain m n (sublevelChain φ) := by
  rw [isNuChain_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [sublevelChain_apply, sublevelChain_apply]
    refine Finset.card_le_card fun u hu ↦ ?_
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.trans hab⟩
  · intro ℓ
    rw [sublevelChain_apply]
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m × Fin n)) fun u ↦ φ u ≤ ℓ
  · by_cases hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty
    · refine ⟨Finset.univ.inf' hne φ - 1, fun ℓ hℓ ↦ ?_⟩
      rw [sublevelChain_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu
      have hmin : Finset.univ.inf' hne φ ≤ φ u := Finset.inf'_le φ hu
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun ℓ _ ↦ ?_⟩
      simp [sublevelChain_apply, hne]
  · by_cases hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty
    · refine ⟨Finset.univ.sup' hne φ, fun ℓ hℓ ↦ ?_⟩
      rw [sublevelChain_apply]
      have hfilt : (Finset.univ.filter fun u : Fin m × Fin n ↦ φ u ≤ ℓ) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro u hu
        exact (Finset.le_sup' φ hu).trans hℓ
      rw [hfilt]; simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcard0 : m * n = 0 := by
        have := congrArg Finset.card hne
        simpa using this
      refine ⟨0, fun ℓ _ ↦ ?_⟩
      simp [sublevelChain_apply, hne, hcard0]
  · intro ℓ
    let A : Finset (Fin m × Fin n) := Finset.univ.filter fun u ↦ φ u ≤ ℓ
    have hA : IsGridOrderIdeal A := by
      rw [isGridOrderIdeal_iff]
      intro u v huv hv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (hm huv).trans hv
    have hsub : (rectGridGraph m n).finsetClosedNeighborFinset A ⊆
        Finset.univ.filter fun u ↦ φ u ≤ ℓ + 1 := by
      intro u hu
      rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ u, ?_⟩
      rcases hu with huA | ⟨v, hvA, hadj⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at huA
        omega
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
        have hstep := isIntOneLipschitz_iff.mp hlip hadj
        omega
    calc
      orderIdealShadowMin m n (sublevelChain φ ℓ)
          = orderIdealShadowMin m n A.card := by rw [sublevelChain_apply]
      _ ≤ ((rectGridGraph m n).finsetClosedNeighborFinset A).card := orderIdealShadowMin_le hA
      _ ≤ (Finset.univ.filter fun u ↦ φ u ≤ ℓ + 1).card := Finset.card_le_card hsub
      _ = sublevelChain φ (ℓ + 1) := by rw [sublevelChain_apply]

/-- For every monotone integer $1$-Lipschitz grid function $\varphi$, its $\ell_1$ median
dispersion equals `Combinatorics.Grid.chainDisp` $(m \cdot n)$ of `sublevelChain` $\varphi$. -/
theorem l1MedianDisp_eq_chainDisp_sublevelChain {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hm : Monotone φ) (hlip : IsIntOneLipschitz φ) :
    l1MedianDisp φ = chainDisp (m * n) (sublevelChain φ) := by
  by_cases hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty
  · let a : ℤ := Finset.univ.inf' hne φ
    let b : ℤ := Finset.univ.sup' hne φ
    have hbound : ∀ u : Fin m × Fin n, a ≤ φ u ∧ φ u ≤ b := fun u ↦
      ⟨Finset.inf'_le φ (Finset.mem_univ u), Finset.le_sup' φ (Finset.mem_univ u)⟩
    rw [l1MedianDisp_eq_sum_levelCrossing φ hbound]
    have hnu := isNuChain_sublevelChain hm hlip
    have ha : ∀ ℓ < a, sublevelChain φ ℓ = 0 := fun ℓ hℓ ↦ by
      rw [sublevelChain_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu
      have hmin : a ≤ φ u := Finset.inf'_le φ hu
      omega
    have hb : ∀ ℓ > b - 1, sublevelChain φ ℓ = m * n := fun ℓ hℓ ↦ by
      rw [sublevelChain_apply]
      have hfilt : (Finset.univ.filter fun u : Fin m × Fin n ↦ φ u ≤ ℓ) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro u hu
        have hmax : φ u ≤ b := Finset.le_sup' φ hu
        omega
      rw [hfilt]; simp
    have hIco : Finset.Ico a b = Finset.Icc a (b - 1) := by
      ext ℓ
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hnu.chainDisp_eq_sum_Icc ha hb, ← hIco]
    have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
    rw [hcard]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [sublevelChain_apply]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcard0 : m * n = 0 := by
      have := congrArg Finset.card hne
      simpa using this
    have hemp : IsEmpty (Fin m × Fin n) := Finset.univ_eq_empty_iff.mp hne
    have hdisp0 : l1MedianDisp φ = 0 :=
      Nat.eq_zero_of_le_zero ((l1MedianDisp_le φ 0).trans_eq (by simp [Finset.univ_eq_empty]))
    rw [hdisp0, hcard0, chainDisp_zero_left]

private lemma isIntOneLipschitz_swap {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) :
    IsIntOneLipschitz (fun p : Fin n × Fin m ↦ φ p.swap) := by
  rw [isIntOneLipschitz_iff] at hφ ⊢
  intro u v huv
  have huv_swap : (rectGridGraph m n).Adj u.swap v.swap := by
    rw [rectGridGraph_adj, rectGridDist_swap]
    exact rectGridGraph_adj.mp huv
  exact hφ huv_swap

private lemma l1MedianDisp_swap {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    l1MedianDisp (fun p : Fin n × Fin m ↦ φ p.swap) = l1MedianDisp φ := by
  refine l1MedianDisp_eq_of_map_eq _ φ ?_
  have huniv :
      (Finset.univ.map (Equiv.prodComm (Fin n) (Fin m)).toEmbedding).val =
        (Finset.univ : Finset (Fin m × Fin n)).val := by
    rw [Finset.map_univ_equiv]
  rw [← huniv, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  rfl

/-- Direct reduction on the $m \times n$ grid: if `Combinatorics.Grid.SlowestChainConjectureFor`
$m$ $n$ holds, then every integer $1$-Lipschitz function on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ has $\ell_1$ median dispersion at most `diagDispSum` $m$
$n$. -/
theorem l1MedianDisp_le_diagDispSum_of_slowestChainConjectureFor {m n : ℕ}
    (hconj : SlowestChainConjectureFor m n) {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) :
    l1MedianDisp φ ≤ diagDispSum m n := by
  obtain ⟨ψ, hmono, hψlip, _, hdisp⟩ := prop_monotone_rearrangement hφ
  rw [← hdisp, l1MedianDisp_eq_chainDisp_sublevelChain hmono hψlip,
    diagDispSum_eq_chainDisp_antidiagonalChain]
  exact (slowestChainConjectureFor_iff m n).mp hconj (sublevelChain ψ)
    (isNuChain_sublevelChain hmono hψlip)

/-- Symmetric reduction via transpose: if `Combinatorics.Grid.SlowestChainConjectureFor`
$(\max m\,n)$ $(\min m\,n)$ holds, then every integer $1$-Lipschitz function on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ has $\ell_1$ median dispersion at most `diagDispSum` $m$
$n$. -/
theorem l1MedianDisp_le_diagDispSum_of_slowestChainConjecture_max_min {m n : ℕ}
    (hconj : SlowestChainConjectureFor (max m n) (min m n)) {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) :
    l1MedianDisp φ ≤ diagDispSum m n := by
  rcases le_total n m with hnm | hmn
  · rw [max_eq_left hnm, min_eq_right hnm] at hconj
    exact l1MedianDisp_le_diagDispSum_of_slowestChainConjectureFor hconj hφ
  · rw [max_eq_right hmn, min_eq_left hmn] at hconj
    rw [← l1MedianDisp_swap φ, diagDispSum_comm]
    exact l1MedianDisp_le_diagDispSum_of_slowestChainConjectureFor hconj
      (isIntOneLipschitz_swap hφ)

/-- **Conditional Diameter Identity**: assuming `Combinatorics.Grid.SlowestChainConjectureFor`
$(\max m\,n)$ $(\min m\,n)$, the diameter of `Combinatorics.Grid.heightFlipGraph` $m$ $n$ equals
`diagDispSum` $m$ $n$. -/
theorem diam_heightFlipGraph_eq_diagDispSum_of_slowestChainConjecture {m n : ℕ}
    (hconj : SlowestChainConjectureFor (max m n) (min m n)) :
    (heightFlipGraph m n).diam = diagDispSum m n := by
  apply le_antisymm
  · exact diam_heightFlipGraph_le_of_forall_lipschitz fun φ hφ ↦
      l1MedianDisp_le_diagDispSum_of_slowestChainConjecture_max_min hconj hφ
  · exact diagDispSum_le_diam_heightFlipGraph m n

/-- **Global Conditional Diameter Theorem**: assuming `Combinatorics.Grid.SlowestChainConjecture`,
`(heightFlipGraph m n).diam = diagDispSum m n` for all $m, n \ge 1$. -/
theorem diam_heightFlipGraph_eq_diagDispSum_of_global_conjecture
    (hconj : SlowestChainConjecture) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (heightFlipGraph m n).diam = diagDispSum m n :=
  diam_heightFlipGraph_eq_diagDispSum_of_slowestChainConjecture
    (slowestChainConjecture_iff.mp hconj (max m n) (min m n) (le_min hm hn) min_le_max)

end SlowestChainReduction

end Papers.arxiv_2606_22614
