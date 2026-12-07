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

public import PaperLib.Combinatorics.Grid.ThreeColoringHeight
public import PaperLib.Combinatorics.Grid.OrderIdealShadow
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Height-Function Extrema, Cell Classification, Cones, and Diameter Dispersion

Foundational paper-level definitions and non-unfolding APIs for the formalization of Chakshu Gupta,
*Height functions on the $m \times n$ Miura-ori flip graph: degree sequence and diameter*
(`arXiv:2606.22614v2`).

## Main declarations

- **Strict local extrema**: `Papers.«arxiv-2606.22614».IsStrictLocalMax`,
  `Papers.«arxiv-2606.22614».IsStrictLocalMin`,
  `Papers.«arxiv-2606.22614».IsStrictLocalExtremum`,
  `Papers.«arxiv-2606.22614».strictLocalMaxSet`,
  `Papers.«arxiv-2606.22614».strictLocalMinSet`,
  `Papers.«arxiv-2606.22614».strictLocalExtremaSet`.
- **Grid cell classification**: `Papers.«arxiv-2606.22614».IsCornerCell`,
  `Papers.«arxiv-2606.22614».IsBoundaryCell`,
  `Papers.«arxiv-2606.22614».IsNonCornerEdgeCell`,
  `Papers.«arxiv-2606.22614».IsInteriorCell`, and their `Finset` counterparts with exact
  cardinalities for $m, n \ge 2$.
- **Cones, anti-cones, and corner gradients**: `Papers.«arxiv-2606.22614».coneHeightFn`,
  `Papers.«arxiv-2606.22614».antiConeHeightFn`, `Papers.«arxiv-2606.22614».cornerVertex`,
  `Papers.«arxiv-2606.22614».cornerGradient`, injectivity, and bijection onto corner cones.
- **Cone-pair envelopes and ridge admissibility**: `Papers.«arxiv-2606.22614».conePairRaw`,
  `Papers.«arxiv-2606.22614».conePairHeightFn`, `Papers.«arxiv-2606.22614».IsAdmissibleRow`,
  `Papers.«arxiv-2606.22614».IsAdmissibleCol`, `Papers.«arxiv-2606.22614».IsDoublyAdmissible`,
  `Papers.«arxiv-2606.22614».OnConePairRidge`.
- **1-Lipschitz functions and diameter dispersion**: `Papers.«arxiv-2606.22614».IsIntOneLipschitz`,
  `Papers.«arxiv-2606.22614».diagDispSum`.

## Source correspondence

- `main.tex` (`arXiv:2606.22614v2`):
  - Section 2: strict local extrema, cones `h_q`, anti-cones `-h_p`.
  - Section 3 (Theorem 3.2, Lemma 3.6,
    Lemma 3.10): corner gradients `h_\varepsilon`, cone-pair envelopes, row/column
    admissibility, and ridge set.
  - Section 4 (Theorem 4.1, Proposition 4.2):
    integer $1$-Lipschitz functions and diameter dispersion `D(m,n)`.
-/

public section

namespace Papers.arxiv_2606_22614

open Combinatorics.Grid

section StrictLocalExtrema

/-- A grid vertex $v$ is a *strict local maximum* of $f : \mathrm{Fin}\,m \times
\mathrm{Fin}\,n \to \mathbb{Z}$ if $f(u) < f(v)$ for every neighbor $u$ of $v$ in
`Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
def IsStrictLocalMax {m n : ℕ} (f : Fin m × Fin n → ℤ) (v : Fin m × Fin n) : Prop :=
  ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u → f u < f v

/-- Definitional expansion of `IsStrictLocalMax`. -/
lemma isStrictLocalMax_def {m n : ℕ} (f : Fin m × Fin n → ℤ) (v : Fin m × Fin n) :
    IsStrictLocalMax f v = ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u → f u < f v := by
  rfl

/-- Characterization of `IsStrictLocalMax`. -/
lemma isStrictLocalMax_iff {m n : ℕ} {f : Fin m × Fin n → ℤ} {v : Fin m × Fin n} :
    IsStrictLocalMax f v ↔ ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u → f u < f v :=
  Iff.rfl

/-- Decidability of `IsStrictLocalMax`. -/
instance instDecidablePredIsStrictLocalMax {m n : ℕ} (f : Fin m × Fin n → ℤ) :
    DecidablePred (IsStrictLocalMax f) :=
  fun v ↦ decidable_of_iff (∀ u, (rectGridGraph m n).Adj v u → f u < f v)
    isStrictLocalMax_iff.symm

/-- On a `Combinatorics.Grid.RectGridHeightFn`, a vertex $v$ is a strict local maximum if and only
if every neighbor $u$ has height $h(v) - 1$. -/
lemma isStrictLocalMax_rectGridHeightFn_iff {m n : ℕ} {h : RectGridHeightFn m n}
    {v : Fin m × Fin n} :
    IsStrictLocalMax h v ↔ ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u → h u = h v - 1 := by
  rw [isStrictLocalMax_iff]
  refine forall₂_congr fun u huv ↦ ?_
  have h1 := isHeightFn_iff.mp h.isHeight huv
  omega

/-- A grid vertex $v$ is a *strict local minimum* of $f : \mathrm{Fin}\,m \times
\mathrm{Fin}\,n \to \mathbb{Z}$ if $f(v) < f(u)$ for every neighbor $u$ of $v$ in
`Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
def IsStrictLocalMin {m n : ℕ} (f : Fin m × Fin n → ℤ) (v : Fin m × Fin n) : Prop :=
  ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u → f v < f u

/-- Definitional expansion of `IsStrictLocalMin`. -/
lemma isStrictLocalMin_def {m n : ℕ} (f : Fin m × Fin n → ℤ) (v : Fin m × Fin n) :
    IsStrictLocalMin f v = ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u → f v < f u := by
  rfl

/-- Characterization of `IsStrictLocalMin`. -/
lemma isStrictLocalMin_iff {m n : ℕ} {f : Fin m × Fin n → ℤ} {v : Fin m × Fin n} :
    IsStrictLocalMin f v ↔ ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u → f v < f u :=
  Iff.rfl

/-- Decidability of `IsStrictLocalMin`. -/
instance instDecidablePredIsStrictLocalMin {m n : ℕ} (f : Fin m × Fin n → ℤ) :
    DecidablePred (IsStrictLocalMin f) :=
  fun v ↦ decidable_of_iff (∀ u, (rectGridGraph m n).Adj v u → f v < f u)
    isStrictLocalMin_iff.symm

/-- On a `Combinatorics.Grid.RectGridHeightFn`, a vertex $v$ is a strict local minimum if and only
if every neighbor $u$ has height $h(v) + 1$. -/
lemma isStrictLocalMin_rectGridHeightFn_iff {m n : ℕ} {h : RectGridHeightFn m n}
    {v : Fin m × Fin n} :
    IsStrictLocalMin h v ↔ ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u → h u = h v + 1 := by
  rw [isStrictLocalMin_iff]
  refine forall₂_congr fun u huv ↦ ?_
  have h1 := isHeightFn_iff.mp h.isHeight huv
  omega

/-- A grid vertex $v$ is a *strict local extremum* of $f$ if it is either a strict local maximum
or a strict local minimum of $f$. -/
def IsStrictLocalExtremum {m n : ℕ} (f : Fin m × Fin n → ℤ) (v : Fin m × Fin n) : Prop :=
  IsStrictLocalMax f v ∨ IsStrictLocalMin f v

/-- Definitional expansion of `IsStrictLocalExtremum`. -/
lemma isStrictLocalExtremum_def {m n : ℕ} (f : Fin m × Fin n → ℤ) (v : Fin m × Fin n) :
    IsStrictLocalExtremum f v = (IsStrictLocalMax f v ∨ IsStrictLocalMin f v) := by rfl

/-- Characterization of `IsStrictLocalExtremum`. -/
lemma isStrictLocalExtremum_iff {m n : ℕ} {f : Fin m × Fin n → ℤ} {v : Fin m × Fin n} :
    IsStrictLocalExtremum f v ↔ IsStrictLocalMax f v ∨ IsStrictLocalMin f v := Iff.rfl

/-- Decidability of `IsStrictLocalExtremum`. -/
instance instDecidablePredIsStrictLocalExtremum {m n : ℕ} (f : Fin m × Fin n → ℤ) :
    DecidablePred (IsStrictLocalExtremum f) :=
  fun v ↦ decidable_of_iff (IsStrictLocalMax f v ∨ IsStrictLocalMin f v)
    isStrictLocalExtremum_iff.symm

@[simp] lemma isStrictLocalMax_neg_iff {m n : ℕ} {f : Fin m × Fin n → ℤ}
    {v : Fin m × Fin n} :
    IsStrictLocalMax (fun u ↦ -f u) v ↔ IsStrictLocalMin f v := by
  rw [isStrictLocalMax_iff, isStrictLocalMin_iff]
  refine forall₂_congr fun u _ ↦ ?_
  omega

@[simp] lemma isStrictLocalMin_neg_iff {m n : ℕ} {f : Fin m × Fin n → ℤ}
    {v : Fin m × Fin n} :
    IsStrictLocalMin (fun u ↦ -f u) v ↔ IsStrictLocalMax f v := by
  rw [isStrictLocalMin_iff, isStrictLocalMax_iff]
  refine forall₂_congr fun u _ ↦ ?_
  omega

@[simp] lemma isStrictLocalExtremum_neg_iff {m n : ℕ} {f : Fin m × Fin n → ℤ}
    {v : Fin m × Fin n} :
    IsStrictLocalExtremum (fun u ↦ -f u) v ↔ IsStrictLocalExtremum f v := by
  rw [isStrictLocalExtremum_iff, isStrictLocalExtremum_iff,
    isStrictLocalMax_neg_iff, isStrictLocalMin_neg_iff, or_comm]

@[simp] lemma isStrictLocalMax_rectGridHeightFn_neg_iff {m n : ℕ} {h : RectGridHeightFn m n}
    {v : Fin m × Fin n} :
    IsStrictLocalMax (-h) v ↔ IsStrictLocalMin h v := by
  have heq : (⇑(-h) : Fin m × Fin n → ℤ) = fun u ↦ -h u := funext fun u ↦ by simp
  rw [heq]
  exact isStrictLocalMax_neg_iff

@[simp] lemma isStrictLocalMin_rectGridHeightFn_neg_iff {m n : ℕ} {h : RectGridHeightFn m n}
    {v : Fin m × Fin n} :
    IsStrictLocalMin (-h) v ↔ IsStrictLocalMax h v := by
  have heq : (⇑(-h) : Fin m × Fin n → ℤ) = fun u ↦ -h u := funext fun u ↦ by simp
  rw [heq]
  exact isStrictLocalMin_neg_iff

@[simp] lemma isStrictLocalExtremum_rectGridHeightFn_neg_iff {m n : ℕ} {h : RectGridHeightFn m n}
    {v : Fin m × Fin n} :
    IsStrictLocalExtremum (-h) v ↔ IsStrictLocalExtremum h v := by
  have heq : (⇑(-h) : Fin m × Fin n → ℤ) = fun u ↦ -h u := funext fun u ↦ by simp
  rw [heq]
  exact isStrictLocalExtremum_neg_iff

lemma isStrictLocalMax_sub_const_iff {m n : ℕ} {f : Fin m × Fin n → ℤ} (c : ℤ)
    {v : Fin m × Fin n} :
    IsStrictLocalMax (fun u ↦ f u - c) v ↔ IsStrictLocalMax f v := by
  rw [isStrictLocalMax_iff, isStrictLocalMax_iff]
  exact forall₂_congr fun u _ ↦ by omega

lemma isStrictLocalMin_sub_const_iff {m n : ℕ} {f : Fin m × Fin n → ℤ} (c : ℤ)
    {v : Fin m × Fin n} :
    IsStrictLocalMin (fun u ↦ f u - c) v ↔ IsStrictLocalMin f v := by
  rw [isStrictLocalMin_iff, isStrictLocalMin_iff]
  exact forall₂_congr fun u _ ↦ by omega

/-- The finset of strict local maxima of $f$ on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def strictLocalMaxSet {m n : ℕ} (f : Fin m × Fin n → ℤ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (IsStrictLocalMax f)

/-- Definitional expansion of `strictLocalMaxSet`. -/
lemma strictLocalMaxSet_def {m n : ℕ} (f : Fin m × Fin n → ℤ) :
    strictLocalMaxSet f = Finset.univ.filter (IsStrictLocalMax f) := by rfl

@[simp] lemma mem_strictLocalMaxSet_iff {m n : ℕ} {f : Fin m × Fin n → ℤ}
    {v : Fin m × Fin n} :
    v ∈ strictLocalMaxSet f ↔ IsStrictLocalMax f v := by
  simp [strictLocalMaxSet_def]

/-- The finset of strict local minima of $f$ on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def strictLocalMinSet {m n : ℕ} (f : Fin m × Fin n → ℤ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (IsStrictLocalMin f)

/-- Definitional expansion of `strictLocalMinSet`. -/
lemma strictLocalMinSet_def {m n : ℕ} (f : Fin m × Fin n → ℤ) :
    strictLocalMinSet f = Finset.univ.filter (IsStrictLocalMin f) := by rfl

@[simp] lemma mem_strictLocalMinSet_iff {m n : ℕ} {f : Fin m × Fin n → ℤ}
    {v : Fin m × Fin n} :
    v ∈ strictLocalMinSet f ↔ IsStrictLocalMin f v := by
  simp [strictLocalMinSet_def]

/-- The finset of strict local extrema of $f$ on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def strictLocalExtremaSet {m n : ℕ} (f : Fin m × Fin n → ℤ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (IsStrictLocalExtremum f)

/-- Definitional expansion of `strictLocalExtremaSet`. -/
lemma strictLocalExtremaSet_def {m n : ℕ} (f : Fin m × Fin n → ℤ) :
    strictLocalExtremaSet f = Finset.univ.filter (IsStrictLocalExtremum f) := by rfl

@[simp] lemma mem_strictLocalExtremaSet_iff {m n : ℕ} {f : Fin m × Fin n → ℤ}
    {v : Fin m × Fin n} :
    v ∈ strictLocalExtremaSet f ↔ IsStrictLocalExtremum f v := by
  simp [strictLocalExtremaSet_def]

/-- When $m n \ge 2$, every vertex of `Combinatorics.Grid.rectGridGraph` $m$ $n$ has at least one
neighbor. -/
lemma exists_adj_rectGridGraph {m n : ℕ} (hmn : 2 ≤ m * n) (v : Fin m × Fin n) :
    ∃ u : Fin m × Fin n, (rectGridGraph m n).Adj v u := by
  have hm : 0 < m := v.1.pos
  have hn : 0 < n := v.2.pos
  have h2 : 2 ≤ m ∨ 2 ≤ n := by
    by_contra hcon
    push Not at hcon
    have : m ≤ 1 := by omega
    have : n ≤ 1 := by omega
    nlinarith
  rcases h2 with hm2 | hn2
  · by_cases hv : v.1.1 = 0
    · refine ⟨(⟨1, by omega⟩, v.2), rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl ?_⟩)⟩
      dsimp only; omega
    · refine ⟨(⟨v.1.1 - 1, by omega⟩, v.2), rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr ?_⟩)⟩
      dsimp only; omega
  · by_cases hv : v.2.1 = 0
    · refine ⟨(v.1, ⟨1, by omega⟩), rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl ?_⟩)⟩
      dsimp only; omega
    · refine ⟨(v.1, ⟨v.2.1 - 1, by omega⟩), rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr ?_⟩)⟩
      dsimp only; omega

/-- When $m n \ge 2$, no vertex can be both a strict local maximum and a strict local minimum. -/
lemma disjoint_strictLocalMaxSet_strictLocalMinSet {m n : ℕ} (hmn : 2 ≤ m * n)
    (f : Fin m × Fin n → ℤ) :
    Disjoint (strictLocalMaxSet f) (strictLocalMinSet f) := by
  rw [Finset.disjoint_left]
  intro v hmax hmin
  rw [mem_strictLocalMaxSet_iff, isStrictLocalMax_iff] at hmax
  rw [mem_strictLocalMinSet_iff, isStrictLocalMin_iff] at hmin
  obtain ⟨u, hadj⟩ := exists_adj_rectGridGraph hmn v
  have hlt1 := hmax u hadj
  have hlt2 := hmin u hadj
  omega

/-- The strict local extrema set is the union of strict local maxima and strict local minima. -/
lemma strictLocalExtremaSet_eq_union {m n : ℕ} (f : Fin m × Fin n → ℤ) :
    strictLocalExtremaSet f = strictLocalMaxSet f ∪ strictLocalMinSet f := by
  ext v
  simp only [mem_strictLocalExtremaSet_iff, Finset.mem_union, mem_strictLocalMaxSet_iff,
    mem_strictLocalMinSet_iff, isStrictLocalExtremum_iff]

/-- When $m n \ge 2$, the number of strict local extrema equals the sum of the numbers of strict
local maxima and strict local minima. -/
lemma card_strictLocalExtremaSet_eq {m n : ℕ} (hmn : 2 ≤ m * n) (f : Fin m × Fin n → ℤ) :
    (strictLocalExtremaSet f).card =
      (strictLocalMaxSet f).card + (strictLocalMinSet f).card := by
  rw [strictLocalExtremaSet_eq_union,
    Finset.card_union_of_disjoint (disjoint_strictLocalMaxSet_strictLocalMinSet hmn f)]

@[simp] lemma strictLocalMaxSet_neg {m n : ℕ} (h : RectGridHeightFn m n) :
    strictLocalMaxSet (-h) = strictLocalMinSet h := by
  ext v
  simp

@[simp] lemma strictLocalMinSet_neg {m n : ℕ} (h : RectGridHeightFn m n) :
    strictLocalMinSet (-h) = strictLocalMaxSet h := by
  ext v
  simp

@[simp] lemma strictLocalExtremaSet_neg {m n : ℕ} (h : RectGridHeightFn m n) :
    strictLocalExtremaSet (-h) = strictLocalExtremaSet h := by
  ext v
  simp

lemma strictLocalMaxSet_sub_const {m n : ℕ} (f : Fin m × Fin n → ℤ) (c : ℤ) :
    strictLocalMaxSet (fun u ↦ f u - c) = strictLocalMaxSet f := by
  ext v
  simp [isStrictLocalMax_sub_const_iff]

lemma strictLocalMinSet_sub_const {m n : ℕ} (f : Fin m × Fin n → ℤ) (c : ℤ) :
    strictLocalMinSet (fun u ↦ f u - c) = strictLocalMinSet f := by
  ext v
  simp [isStrictLocalMin_sub_const_iff]

lemma strictLocalExtremaSet_sub_const {m n : ℕ} (f : Fin m × Fin n → ℤ) (c : ℤ) :
    strictLocalExtremaSet (fun u ↦ f u - c) = strictLocalExtremaSet f := by
  rw [strictLocalExtremaSet_eq_union, strictLocalExtremaSet_eq_union,
    strictLocalMaxSet_sub_const, strictLocalMinSet_sub_const]

end StrictLocalExtrema

section GridCellClassification

/-- A cell $v \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ is a *corner cell* if both coordinates
lie on the grid boundary. -/
def IsCornerCell {m n : ℕ} (v : Fin m × Fin n) : Prop :=
  (v.1.1 = 0 ∨ v.1.1 = m - 1) ∧ (v.2.1 = 0 ∨ v.2.1 = n - 1)

/-- Definitional expansion of `IsCornerCell`. -/
lemma isCornerCell_def {m n : ℕ} (v : Fin m × Fin n) :
    IsCornerCell v = ((v.1.1 = 0 ∨ v.1.1 = m - 1) ∧ (v.2.1 = 0 ∨ v.2.1 = n - 1)) := by rfl

@[simp] lemma isCornerCell_iff {m n : ℕ} {v : Fin m × Fin n} :
    IsCornerCell v ↔ (v.1.1 = 0 ∨ v.1.1 = m - 1) ∧ (v.2.1 = 0 ∨ v.2.1 = n - 1) := Iff.rfl

/-- Decidability of `IsCornerCell`. -/
instance instDecidablePredIsCornerCell {m n : ℕ} :
    DecidablePred (IsCornerCell (m := m) (n := n)) :=
  fun v ↦ decidable_of_iff
    ((v.1.1 = 0 ∨ v.1.1 = m - 1) ∧ (v.2.1 = 0 ∨ v.2.1 = n - 1)) isCornerCell_iff.symm

/-- The finset of corner cells of $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def cornerCells (m n : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter IsCornerCell

/-- Definitional expansion of `cornerCells`. -/
lemma cornerCells_def (m n : ℕ) : cornerCells m n = Finset.univ.filter IsCornerCell := by rfl

@[simp] lemma mem_cornerCells_iff {m n : ℕ} {v : Fin m × Fin n} :
    v ∈ cornerCells m n ↔ IsCornerCell v := by
  simp [cornerCells_def]

/-- A cell $v \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ is a *boundary cell* if at least one
coordinate lies on the grid boundary. -/
def IsBoundaryCell {m n : ℕ} (v : Fin m × Fin n) : Prop :=
  v.1.1 = 0 ∨ v.1.1 = m - 1 ∨ v.2.1 = 0 ∨ v.2.1 = n - 1

/-- Definitional expansion of `IsBoundaryCell`. -/
lemma isBoundaryCell_def {m n : ℕ} (v : Fin m × Fin n) :
    IsBoundaryCell v = (v.1.1 = 0 ∨ v.1.1 = m - 1 ∨ v.2.1 = 0 ∨ v.2.1 = n - 1) := by rfl

@[simp] lemma isBoundaryCell_iff {m n : ℕ} {v : Fin m × Fin n} :
    IsBoundaryCell v ↔ v.1.1 = 0 ∨ v.1.1 = m - 1 ∨ v.2.1 = 0 ∨ v.2.1 = n - 1 := Iff.rfl

/-- Decidability of `IsBoundaryCell`. -/
instance instDecidablePredIsBoundaryCell {m n : ℕ} :
    DecidablePred (IsBoundaryCell (m := m) (n := n)) :=
  fun v ↦ decidable_of_iff (v.1.1 = 0 ∨ v.1.1 = m - 1 ∨ v.2.1 = 0 ∨ v.2.1 = n - 1)
    isBoundaryCell_iff.symm

/-- The finset of boundary cells of $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def boundaryCells (m n : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter IsBoundaryCell

/-- Definitional expansion of `boundaryCells`. -/
lemma boundaryCells_def (m n : ℕ) :
    boundaryCells m n = Finset.univ.filter IsBoundaryCell := by rfl

@[simp] lemma mem_boundaryCells_iff {m n : ℕ} {v : Fin m × Fin n} :
    v ∈ boundaryCells m n ↔ IsBoundaryCell v := by
  simp [boundaryCells_def]

/-- A cell is a *non-corner edge cell* if it is a boundary cell that is not a corner cell. -/
def IsNonCornerEdgeCell {m n : ℕ} (v : Fin m × Fin n) : Prop :=
  IsBoundaryCell v ∧ ¬ IsCornerCell v

/-- Definitional expansion of `IsNonCornerEdgeCell`. -/
lemma isNonCornerEdgeCell_def {m n : ℕ} (v : Fin m × Fin n) :
    IsNonCornerEdgeCell v = (IsBoundaryCell v ∧ ¬ IsCornerCell v) := by rfl

/-- Characterization of `IsNonCornerEdgeCell`. -/
lemma isNonCornerEdgeCell_iff {m n : ℕ} {v : Fin m × Fin n} :
    IsNonCornerEdgeCell v ↔ IsBoundaryCell v ∧ ¬ IsCornerCell v := Iff.rfl

/-- Decidability of `IsNonCornerEdgeCell`. -/
instance instDecidablePredIsNonCornerEdgeCell {m n : ℕ} :
    DecidablePred (IsNonCornerEdgeCell (m := m) (n := n)) :=
  fun v ↦ decidable_of_iff (IsBoundaryCell v ∧ ¬ IsCornerCell v) isNonCornerEdgeCell_iff.symm

/-- The finset of non-corner boundary edge cells of $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def nonCornerEdgeCells (m n : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter IsNonCornerEdgeCell

/-- Definitional expansion of `nonCornerEdgeCells`. -/
lemma nonCornerEdgeCells_def (m n : ℕ) :
    nonCornerEdgeCells m n = Finset.univ.filter IsNonCornerEdgeCell := by rfl

@[simp] lemma mem_nonCornerEdgeCells_iff {m n : ℕ} {v : Fin m × Fin n} :
    v ∈ nonCornerEdgeCells m n ↔ IsNonCornerEdgeCell v := by
  simp [nonCornerEdgeCells_def]

/-- A cell $v \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ is an *interior cell* if both
coordinates satisfy $0 < v_k$ and $v_k + 1 < \text{size}_k$. -/
def IsInteriorCell {m n : ℕ} (v : Fin m × Fin n) : Prop :=
  0 < v.1.1 ∧ v.1.1 + 1 < m ∧ 0 < v.2.1 ∧ v.2.1 + 1 < n

/-- Definitional expansion of `IsInteriorCell`. -/
lemma isInteriorCell_def {m n : ℕ} (v : Fin m × Fin n) :
    IsInteriorCell v = (0 < v.1.1 ∧ v.1.1 + 1 < m ∧ 0 < v.2.1 ∧ v.2.1 + 1 < n) := by rfl

@[simp] lemma isInteriorCell_iff {m n : ℕ} {v : Fin m × Fin n} :
    IsInteriorCell v ↔ 0 < v.1.1 ∧ v.1.1 + 1 < m ∧ 0 < v.2.1 ∧ v.2.1 + 1 < n := Iff.rfl

/-- Decidability of `IsInteriorCell`. -/
instance instDecidablePredIsInteriorCell {m n : ℕ} :
    DecidablePred (IsInteriorCell (m := m) (n := n)) :=
  fun v ↦ decidable_of_iff (0 < v.1.1 ∧ v.1.1 + 1 < m ∧ 0 < v.2.1 ∧ v.2.1 + 1 < n)
    isInteriorCell_iff.symm

/-- The finset of interior cells of $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def interiorCells (m n : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter IsInteriorCell

/-- Definitional expansion of `interiorCells`. -/
lemma interiorCells_def (m n : ℕ) :
    interiorCells m n = Finset.univ.filter IsInteriorCell := by rfl

@[simp] lemma mem_interiorCells_iff {m n : ℕ} {v : Fin m × Fin n} :
    v ∈ interiorCells m n ↔ IsInteriorCell v := by
  simp [interiorCells_def]

/-- A cell is an interior cell if and only if it is not a boundary cell. -/
lemma isInteriorCell_iff_not_isBoundaryCell {m n : ℕ} (v : Fin m × Fin n) :
    IsInteriorCell v ↔ ¬ IsBoundaryCell v := by
  rw [isInteriorCell_iff, isBoundaryCell_iff]
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  omega

/-- Every corner cell is a boundary cell. -/
lemma IsCornerCell.isBoundaryCell {m n : ℕ} {v : Fin m × Fin n} (hv : IsCornerCell v) :
    IsBoundaryCell v := by
  rw [isCornerCell_iff] at hv
  rw [isBoundaryCell_iff]
  rcases hv.1 with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]

/-- Boundary cells decompose as the disjoint union of corner cells and non-corner edge cells. -/
lemma boundaryCells_eq_union (m n : ℕ) :
    boundaryCells m n = cornerCells m n ∪ nonCornerEdgeCells m n := by
  ext v
  simp only [mem_boundaryCells_iff, Finset.mem_union, mem_cornerCells_iff,
    mem_nonCornerEdgeCells_iff, isNonCornerEdgeCell_iff]
  exact ⟨fun h ↦ if hc : IsCornerCell v then Or.inl hc else Or.inr ⟨h, hc⟩,
    fun h ↦ h.elim IsCornerCell.isBoundaryCell And.left⟩

/-- `cornerCells` and `nonCornerEdgeCells` are disjoint. -/
lemma disjoint_cornerCells_nonCornerEdgeCells (m n : ℕ) :
    Disjoint (cornerCells m n) (nonCornerEdgeCells m n) := by
  rw [Finset.disjoint_left]
  intro v hc hnc
  rw [mem_cornerCells_iff] at hc
  rw [mem_nonCornerEdgeCells_iff, isNonCornerEdgeCell_iff] at hnc
  exact hnc.2 hc

/-- `boundaryCells` and `interiorCells` are disjoint. -/
lemma disjoint_boundaryCells_interiorCells (m n : ℕ) :
    Disjoint (boundaryCells m n) (interiorCells m n) := by
  rw [Finset.disjoint_left]
  intro v hb hi
  rw [mem_boundaryCells_iff] at hb
  rw [mem_interiorCells_iff, isInteriorCell_iff_not_isBoundaryCell] at hi
  exact hi hb

/-- All cells partition into `boundaryCells` and `interiorCells`. -/
lemma boundaryCells_union_interiorCells (m n : ℕ) :
    boundaryCells m n ∪ interiorCells m n = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_boundaryCells_iff, mem_interiorCells_iff,
    isInteriorCell_iff_not_isBoundaryCell, Finset.mem_univ, iff_true]
  exact em (IsBoundaryCell v)

/-- For $m, n \ge 2$, an $m \times n$ grid has exactly $4$ corner cells. -/
lemma card_cornerCells {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (cornerCells m n).card = 4 := by
  let c00 : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c01 : Fin m × Fin n := (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  let c10 : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
  let c11 : Fin m × Fin n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have heq : cornerCells m n = {c00, c01, c10, c11} := by
    ext v
    simp only [mem_cornerCells_iff, isCornerCell_iff, Finset.mem_insert, Finset.mem_singleton,
      Prod.ext_iff, Fin.ext_iff]
    dsimp only [c00, c01, c10, c11]
    omega
  rw [heq]
  have hne : c00 ≠ c01 ∧ c00 ≠ c10 ∧ c00 ≠ c11 ∧ c01 ≠ c10 ∧ c01 ≠ c11 ∧ c10 ≠ c11 := by
    simp only [ne_eq, Prod.ext_iff, Fin.ext_iff]
    dsimp only [c00, c01, c10, c11]
    omega
  rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.card_insert_of_notMem (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
    Finset.card_insert_of_notMem (by simp [hne.2.2.2.2.2]), Finset.card_singleton]

/-- For $m, n \ge 2$, an $m \times n$ grid has $(m - 2)(n - 2)$ interior cells. -/
lemma card_interiorCells {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (interiorCells m n).card = (m - 2) * (n - 2) := by
  have heq : interiorCells m n =
      ((Finset.univ : Finset (Fin (m - 2) × Fin (n - 2))).image
        fun p ↦ (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)) := by
    ext v
    simp only [mem_interiorCells_iff, isInteriorCell_iff, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(⟨v.1.1 - 1, by omega⟩, ⟨v.2.1 - 1, by omega⟩), ⟨by dsimp only; omega,
        by dsimp only; omega⟩⟩
    · rintro ⟨p, h1, h2⟩
      have hp1 := p.1.isLt
      have hp2 := p.2.isLt
      omega
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro p q hpq
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hpq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- For $m, n \ge 2$, an $m \times n$ grid has $2(m + n - 4)$ non-corner boundary edge cells. -/
lemma card_nonCornerEdgeCells {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (nonCornerEdgeCells m n).card = 2 * (m + n - 4) := by
  have huniv : (boundaryCells m n).card + (interiorCells m n).card = m * n := by
    have h := Finset.card_union_of_disjoint (disjoint_boundaryCells_interiorCells m n)
    rw [boundaryCells_union_interiorCells, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at h
    exact h.symm
  have hbd : (boundaryCells m n).card =
      (cornerCells m n).card + (nonCornerEdgeCells m n).card := by
    rw [boundaryCells_eq_union,
      Finset.card_union_of_disjoint (disjoint_cornerCells_nonCornerEdgeCells m n)]
  rw [card_interiorCells hm hn] at huniv
  rw [card_cornerCells hm hn] at hbd
  zify [hm, hn, show 4 ≤ m + n by omega]
  have hmul : ((m - 2 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) = ((m : ℤ) - 2) * ((n : ℤ) - 2) := by
    have h1 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    have h2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    rw [h1, h2]
  have hz : ((boundaryCells m n).card : ℤ) + ((m - 2 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) =
      (m : ℤ) * (n : ℤ) := by exact_mod_cast huniv
  have hbdz : ((boundaryCells m n).card : ℤ) = 4 + ((nonCornerEdgeCells m n).card : ℤ) := by
    exact_mod_cast hbd
  rw [hmul] at hz
  linarith

/-- For $m, n \ge 2$, an $m \times n$ grid has $2m + 2n - 4$ boundary cells. -/
lemma card_boundaryCells {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (boundaryCells m n).card = 2 * m + 2 * n - 4 := by
  rw [boundaryCells_eq_union,
    Finset.card_union_of_disjoint (disjoint_cornerCells_nonCornerEdgeCells m n),
    card_cornerCells hm hn, card_nonCornerEdgeCells hm hn]
  omega

end GridCellClassification

section ConesAndGradients

private lemma rectGridDist_adj_natAbs_eq_one {m n : ℕ} (q : Fin m × Fin n)
    {u v : Fin m × Fin n} (huv : (rectGridGraph m n).Adj u v) :
    ((rectGridDist q u : ℤ) - rectGridDist q v).natAbs = 1 := by
  rw [rectGridGraph_adj_iff] at huv
  rw [rectGridDist_def, rectGridDist_def]
  rcases huv with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · have h1v : (u.1 : ℤ) = v.1 := congrArg (fun x : Fin m ↦ (x : ℤ)) h1
    rw [h1v]
    omega
  · have h1v : (u.1 : ℤ) = v.1 := congrArg (fun x : Fin m ↦ (x : ℤ)) h1
    rw [h1v]
    omega
  · have h2v : (u.2 : ℤ) = v.2 := congrArg (fun x : Fin n ↦ (x : ℤ)) h2
    rw [h2v]
    omega
  · have h2v : (u.2 : ℤ) = v.2 := congrArg (fun x : Fin n ↦ (x : ℤ)) h2
    rw [h2v]
    omega

/-- The distance cone height function $h_q(v) := d(q, (0,0)) - d(q, v)$ centered at $q$. -/
def coneHeightFn {m n : ℕ} (q : Fin m × Fin n) : RectGridHeightFn m n where
  toFun v := (rectGridDist q (⟨0, q.1.pos⟩, ⟨0, q.2.pos⟩) : ℤ) - (rectGridDist q v : ℤ)
  isHeight' := by
    rw [isHeightFn_iff]
    intro u v huv
    have h1 := rectGridDist_adj_natAbs_eq_one q huv
    omega
  origin_zero' hm hn := by
    have h0 : ((⟨0, hm⟩, ⟨0, hn⟩) : Fin m × Fin n) = (⟨0, q.1.pos⟩, ⟨0, q.2.pos⟩) := rfl
    rw [h0, sub_self]

/-- Definitional expansion of `coneHeightFn`. -/
lemma coneHeightFn_def {m n : ℕ} (q : Fin m × Fin n) :
    (coneHeightFn q : Fin m × Fin n → ℤ) =
      fun v ↦ (rectGridDist q (⟨0, q.1.pos⟩, ⟨0, q.2.pos⟩) : ℤ) - (rectGridDist q v : ℤ) := by
  rfl

@[simp] lemma coneHeightFn_apply {m n : ℕ} (q v : Fin m × Fin n) :
    coneHeightFn q v =
      (rectGridDist q (⟨0, q.1.pos⟩, ⟨0, q.2.pos⟩) : ℤ) - (rectGridDist q v : ℤ) := by rfl

/-- The anti-cone height function $-h_p$ with unique strict local minimum at $p$. -/
def antiConeHeightFn {m n : ℕ} (p : Fin m × Fin n) : RectGridHeightFn m n :=
  -coneHeightFn p

/-- Definitional expansion of `antiConeHeightFn`. -/
lemma antiConeHeightFn_def {m n : ℕ} (p : Fin m × Fin n) :
    antiConeHeightFn p = -coneHeightFn p := by rfl

@[simp] lemma antiConeHeightFn_apply {m n : ℕ} (p v : Fin m × Fin n) :
    antiConeHeightFn p v =
      (rectGridDist p v : ℤ) - (rectGridDist p (⟨0, p.1.pos⟩, ⟨0, p.2.pos⟩) : ℤ) := by
  change (-coneHeightFn p) v = _
  simp [coneHeightFn_apply]

/-- `coneHeightFn` attains its unique global maximum at its apex $q$. -/
lemma coneHeightFn_le_self {m n : ℕ} (q v : Fin m × Fin n) :
    coneHeightFn q v ≤ coneHeightFn q q := by
  simp only [coneHeightFn_apply, rectGridDist_self, Nat.cast_zero, sub_zero]
  omega

/-- $q$ is the unique strict local maximum of `coneHeightFn` $q$. -/
lemma isStrictLocalMax_coneHeightFn_iff {m n : ℕ} (q v : Fin m × Fin n) :
    IsStrictLocalMax (coneHeightFn q) v ↔ v = q := by
  constructor
  · intro hv
    by_contra hne
    rw [isStrictLocalMax_iff] at hv
    have hcoord : v.1.1 ≠ q.1.1 ∨ v.2.1 ≠ q.2.1 := by
      by_contra hcon
      push Not at hcon
      exact hne (Prod.ext (Fin.ext hcon.1) (Fin.ext hcon.2))
    rcases hcoord with h1 | h2
    · rcases Nat.lt_or_gt_of_ne h1 with hlt | hgt
      · let u : Fin m × Fin n := (⟨v.1.1 + 1, by omega⟩, v.2)
        have hadj : (rectGridGraph m n).Adj v u :=
          rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
        have hu := hv u hadj
        simp only [coneHeightFn_apply, rectGridDist_def, u] at hu
        omega
      · let u : Fin m × Fin n := (⟨v.1.1 - 1, by omega⟩, v.2)
        have hadj : (rectGridGraph m n).Adj v u :=
          rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inr (by dsimp only [u]; omega)⟩)
        have hu := hv u hadj
        simp only [coneHeightFn_apply, rectGridDist_def, u] at hu
        omega
    · rcases Nat.lt_or_gt_of_ne h2 with hlt | hgt
      · let u : Fin m × Fin n := (v.1, ⟨v.2.1 + 1, by omega⟩)
        have hadj : (rectGridGraph m n).Adj v u :=
          rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
        have hu := hv u hadj
        simp only [coneHeightFn_apply, rectGridDist_def, u] at hu
        omega
      · let u : Fin m × Fin n := (v.1, ⟨v.2.1 - 1, by omega⟩)
        have hadj : (rectGridGraph m n).Adj v u :=
          rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp only [u]; omega)⟩)
        have hu := hv u hadj
        simp only [coneHeightFn_apply, rectGridDist_def, u] at hu
        omega
  · rintro rfl
    rw [isStrictLocalMax_iff]
    intro u hu
    rw [rectGridGraph_adj] at hu
    simp only [coneHeightFn_apply, rectGridDist_self, Nat.cast_zero, sub_zero, hu]
    omega

/-- `coneHeightFn` is injective on all grid dimensions. -/
theorem coneHeightFn_injective {m n : ℕ} :
    Function.Injective (coneHeightFn (m := m) (n := n)) := by
  intro q₁ q₂ heq
  have hmax : IsStrictLocalMax (coneHeightFn q₂) q₁ := by
    rw [← heq]
    exact (isStrictLocalMax_coneHeightFn_iff q₁ q₁).mpr rfl
  exact (isStrictLocalMax_coneHeightFn_iff q₂ q₁).mp hmax

/-- `antiConeHeightFn` is injective on all grid dimensions. -/
theorem antiConeHeightFn_injective {m n : ℕ} :
    Function.Injective (antiConeHeightFn (m := m) (n := n)) := by
  intro p₁ p₂ heq
  apply coneHeightFn_injective (m := m) (n := n)
  have hneg := congrArg Neg.neg heq
  simpa [antiConeHeightFn_def] using hneg

/-- The four corner vertices of a nonempty $m \times n$ grid indexed by `Bool × Bool`. -/
def cornerVertex (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (b₁ b₂ : Bool) : Fin m × Fin n :=
  (⟨if b₁ then m - 1 else 0, by cases b₁ <;> dsimp <;> omega⟩,
   ⟨if b₂ then n - 1 else 0, by cases b₂ <;> dsimp <;> omega⟩)

/-- Definitional expansion of `cornerVertex`. -/
lemma cornerVertex_def (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (b₁ b₂ : Bool) :
    cornerVertex m n hm hn b₁ b₂ =
      (⟨if b₁ then m - 1 else 0, by cases b₁ <;> dsimp <;> omega⟩,
       ⟨if b₂ then n - 1 else 0, by cases b₂ <;> dsimp <;> omega⟩) := by rfl

@[simp] lemma cornerVertex_fst_val (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (b₁ b₂ : Bool) :
    ((cornerVertex m n hm hn b₁ b₂).1 : ℕ) = if b₁ then m - 1 else 0 := by rfl

@[simp] lemma cornerVertex_snd_val (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (b₁ b₂ : Bool) :
    ((cornerVertex m n hm hn b₁ b₂).2 : ℕ) = if b₂ then n - 1 else 0 := by rfl

lemma isCornerCell_cornerVertex (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (b₁ b₂ : Bool) :
    IsCornerCell (cornerVertex m n hm hn b₁ b₂) := by
  rw [isCornerCell_iff]
  cases b₁ <;> cases b₂ <;> simp

lemma cornerVertex_injective {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Function.Injective (fun p : Bool × Bool ↦ cornerVertex m n (by omega) (by omega) p.1 p.2) := by
  rintro ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ heq
  have h1 := congrArg (fun v : Fin m × Fin n ↦ (v.1 : ℕ)) heq
  have h2 := congrArg (fun v : Fin m × Fin n ↦ (v.2 : ℕ)) heq
  simp only [cornerVertex_fst_val, cornerVertex_snd_val] at h1 h2
  cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;> simp at h1 h2 <;> try rfl
  all_goals omega

/-- The corner gradient height function $h_\varepsilon(i, j) = \varepsilon_1 i + \varepsilon_2 j$
on `Fin m × Fin n`, where `true` represents $+1$ and `false` represents $-1$. -/
def cornerGradient (m n : ℕ) (b₁ b₂ : Bool) : RectGridHeightFn m n where
  toFun v :=
    (if b₁ then (1 : ℤ) else -1) * (v.1 : ℤ) + (if b₂ then (1 : ℤ) else -1) * (v.2 : ℤ)
  isHeight' := by
    rw [isHeightFn_iff]
    intro u v huv
    rw [rectGridGraph_adj_iff] at huv
    rcases huv with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · have h1v : (u.1 : ℤ) = v.1 := congrArg (fun x : Fin m ↦ (x : ℤ)) h1
      rw [h1v]
      cases b₁ <;> cases b₂ <;> simp <;> omega
    · have h1v : (u.1 : ℤ) = v.1 := congrArg (fun x : Fin m ↦ (x : ℤ)) h1
      rw [h1v]
      cases b₁ <;> cases b₂ <;> simp <;> omega
    · have h2v : (u.2 : ℤ) = v.2 := congrArg (fun x : Fin n ↦ (x : ℤ)) h2
      rw [h2v]
      cases b₁ <;> cases b₂ <;> simp <;> omega
    · have h2v : (u.2 : ℤ) = v.2 := congrArg (fun x : Fin n ↦ (x : ℤ)) h2
      rw [h2v]
      cases b₁ <;> cases b₂ <;> simp <;> omega
  origin_zero' _ _ := by simp

/-- Definitional expansion of `cornerGradient`. -/
lemma cornerGradient_def (m n : ℕ) (b₁ b₂ : Bool) :
    (cornerGradient m n b₁ b₂ : Fin m × Fin n → ℤ) =
      fun v ↦
        (if b₁ then (1 : ℤ) else -1) * (v.1 : ℤ) +
          (if b₂ then (1 : ℤ) else -1) * (v.2 : ℤ) := by rfl

@[simp] lemma cornerGradient_apply (m n : ℕ) (b₁ b₂ : Bool) (v : Fin m × Fin n) :
    cornerGradient m n b₁ b₂ v =
      (if b₁ then (1 : ℤ) else -1) * (v.1 : ℤ) +
        (if b₂ then (1 : ℤ) else -1) * (v.2 : ℤ) := by rfl

lemma cornerGradient_true_true (m n : ℕ) :
    cornerGradient m n true true = RectGridHeightFn.standard m n := by
  ext v; simp

lemma cornerGradient_false_false (m n : ℕ) :
    cornerGradient m n false false = -RectGridHeightFn.standard m n := by
  ext v; simp; ring

/-- Every corner gradient coincides with the distance cone at the corresponding corner vertex. -/
lemma cornerGradient_eq_coneHeightFn {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b₁ b₂ : Bool) :
    cornerGradient m n b₁ b₂ = coneHeightFn (cornerVertex m n hm hn b₁ b₂) := by
  ext v
  simp only [cornerGradient_apply, coneHeightFn_apply, rectGridDist_def, cornerVertex_fst_val,
    cornerVertex_snd_val]
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hv1 : (v.1 : ℤ) < m := Int.ofNat_lt.mpr v.1.isLt
  have hv2 : (v.2 : ℤ) < n := Int.ofNat_lt.mpr v.2.isLt
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.reduceNeg, neg_mul, one_mul,
      CharP.cast_eq_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, sub_zero, Nat.cast_add]
    ring
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.reduceNeg, neg_mul, one_mul,
      CharP.cast_eq_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, sub_zero, Nat.cast_add,
      hn1, Int.natAbs_zero, zero_add]
    omega
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.reduceNeg, neg_mul, one_mul,
      CharP.cast_eq_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, sub_zero, Nat.cast_add,
      hm1, Int.natAbs_zero, add_zero]
    omega
  · simp only [↓reduceIte, one_mul, CharP.cast_eq_zero, sub_zero, Nat.cast_add, hm1, hn1]
    omega

/-- For $m, n \ge 2$, the four corner gradients are pairwise distinct. -/
theorem cornerGradient_injective {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Function.Injective (fun p : Bool × Bool ↦ cornerGradient m n p.1 p.2) := by
  rintro ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ heq
  dsimp only at heq
  rw [cornerGradient_eq_coneHeightFn (by omega) (by omega) b₁ b₂,
    cornerGradient_eq_coneHeightFn (by omega) (by omega) c₁ c₂] at heq
  exact cornerVertex_injective hm hn (coneHeightFn_injective heq)

/-- For $m, n \ge 2$, `cornerGradient` $m$ $n$ maps `Bool × Bool` bijectively onto the corner
cones `{coneHeightFn q | q ∈ cornerCells m n}`. -/
theorem cornerGradient_image_eq_cornerCones {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (Finset.univ.image fun p : Bool × Bool ↦ cornerGradient m n p.1 p.2) =
      (cornerCells m n).image coneHeightFn := by
  ext h
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_cornerCells_iff]
  constructor
  · rintro ⟨⟨b₁, b₂⟩, rfl⟩
    exact ⟨cornerVertex m n (by omega) (by omega) b₁ b₂,
      isCornerCell_cornerVertex m n (by omega) (by omega) b₁ b₂,
      (cornerGradient_eq_coneHeightFn (by omega) (by omega) b₁ b₂).symm⟩
  · rintro ⟨q, hq, rfl⟩
    rw [isCornerCell_iff] at hq
    refine ⟨(decide (q.1.1 = m - 1), decide (q.2.1 = n - 1)), ?_⟩
    rw [cornerGradient_eq_coneHeightFn (by omega) (by omega)]
    congr 1
    ext <;> simp only [cornerVertex_fst_val, cornerVertex_snd_val, decide_eq_true_eq]
    · rcases hq.1 with h0 | hm1 <;> split_ifs <;> omega
    · rcases hq.2 with h0 | hn1 <;> split_ifs <;> omega

/-- Every corner cone equals `cornerGradient` $m$ $n$ $b_1$ $b_2$ for a unique $(b_1, b_2)$. -/
theorem existsUnique_cornerGradient_eq_coneHeightFn {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {q : Fin m × Fin n} (hq : IsCornerCell q) :
    ∃! p : Bool × Bool, cornerGradient m n p.1 p.2 = coneHeightFn q := by
  have hmem : coneHeightFn q ∈ (cornerCells m n).image coneHeightFn :=
    Finset.mem_image.mpr ⟨q, mem_cornerCells_iff.mpr hq, rfl⟩
  rw [← cornerGradient_image_eq_cornerCones hm hn, Finset.mem_image] at hmem
  obtain ⟨p, _, hp⟩ := hmem
  exact ⟨p, hp, fun p' hp' ↦ cornerGradient_injective hm hn (hp'.trans hp.symm)⟩

end ConesAndGradients

section ConePairEnvelopes

/-- Raw (unnormalized) lower envelope of two distance cones $\min(d(p_1, v), \delta + d(p_2, v))$.
-/
def conePairRaw {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ) (v : Fin m × Fin n) : ℤ :=
  min (rectGridDist p₁ v : ℤ) (δ + (rectGridDist p₂ v : ℤ))

/-- Definitional expansion of `conePairRaw`. -/
lemma conePairRaw_def {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ) (v : Fin m × Fin n) :
    conePairRaw p₁ p₂ δ v = min (rectGridDist p₁ v : ℤ) (δ + (rectGridDist p₂ v : ℤ)) := by rfl

@[simp] lemma conePairRaw_apply {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ) (v : Fin m × Fin n) :
    conePairRaw p₁ p₂ δ v = min (rectGridDist p₁ v : ℤ) (δ + (rectGridDist p₂ v : ℤ)) := by rfl

private lemma even_rectGridDist_sub_rectGridDist {m n : ℕ} (p₁ p₂ v : Fin m × Fin n) :
    Even ((rectGridDist p₁ v : ℤ) - (rectGridDist p₂ v : ℤ) - (rectGridDist p₁ p₂ : ℤ)) := by
  rw [rectGridDist_def, rectGridDist_def, rectGridDist_def]
  have hev : ∀ x : ℤ, Even ((x.natAbs : ℤ) - x) := fun x ↦ by
    rcases Int.natAbs_eq x with h | h
    · exact ⟨0, by omega⟩
    · exact ⟨-x, by omega⟩
  obtain ⟨r₁, hr₁⟩ := hev ((p₁.1 : ℤ) - v.1)
  obtain ⟨r₂, hr₂⟩ := hev ((p₁.2 : ℤ) - v.2)
  obtain ⟨s₁, hs₁⟩ := hev ((p₂.1 : ℤ) - v.1)
  obtain ⟨s₂, hs₂⟩ := hev ((p₂.2 : ℤ) - v.2)
  obtain ⟨t₁, ht₁⟩ := hev ((p₁.1 : ℤ) - p₂.1)
  obtain ⟨t₂, ht₂⟩ := hev ((p₁.2 : ℤ) - p₂.2)
  push_cast at hr₁ hr₂ hs₁ hs₂ ht₁ ht₂ ⊢
  exact ⟨r₁ + r₂ - s₁ - s₂ - t₁ - t₂, by linarith⟩

/-- The origin-normalized cone-pair envelope height function obtained when
$\delta \equiv d(p_1, p_2) \pmod 2$. -/
def conePairHeightFn {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) : RectGridHeightFn m n where
  toFun v :=
    conePairRaw p₁ p₂ δ v - conePairRaw p₁ p₂ δ (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩)
  isHeight' := by
    refine IsHeightFn.sub_const ?_ _
    rw [isHeightFn_iff]
    intro u v huv
    have h1 := rectGridDist_adj_natAbs_eq_one p₁ huv
    have h2 := rectGridDist_adj_natAbs_eq_one p₂ huv
    have hlip : (conePairRaw p₁ p₂ δ u - conePairRaw p₁ p₂ δ v).natAbs ≤ 1 := by
      simp only [conePairRaw_apply]
      omega
    have hpar_u : Even (conePairRaw p₁ p₂ δ u - (rectGridDist p₁ u : ℤ)) := by
      have hev := even_rectGridDist_sub_rectGridDist p₁ p₂ u
      rcases hev with ⟨a, ha⟩
      rcases hpar with ⟨b, hb⟩
      simp only [conePairRaw_apply]
      rcases min_choice (rectGridDist p₁ u : ℤ) (δ + (rectGridDist p₂ u : ℤ)) with hmin | hmin
      · rw [hmin]; exact ⟨0, by omega⟩
      · rw [hmin]; exact ⟨b - a, by omega⟩
    have hpar_v : Even (conePairRaw p₁ p₂ δ v - (rectGridDist p₁ v : ℤ)) := by
      have hev := even_rectGridDist_sub_rectGridDist p₁ p₂ v
      rcases hev with ⟨a, ha⟩
      rcases hpar with ⟨b, hb⟩
      simp only [conePairRaw_apply]
      rcases min_choice (rectGridDist p₁ v : ℤ) (δ + (rectGridDist p₂ v : ℤ)) with hmin | hmin
      · rw [hmin]; exact ⟨0, by omega⟩
      · rw [hmin]; exact ⟨b - a, by omega⟩
    obtain ⟨ru, hru⟩ := hpar_u
    obtain ⟨rv, hrv⟩ := hpar_v
    omega
  origin_zero' hm hn := by
    have h0 : ((⟨0, hm⟩, ⟨0, hn⟩) : Fin m × Fin n) = (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) := rfl
    rw [h0, sub_self]

/-- Definitional expansion of `conePairHeightFn`. -/
lemma conePairHeightFn_def {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) :
    (conePairHeightFn p₁ p₂ δ hpar : Fin m × Fin n → ℤ) =
      fun v ↦ conePairRaw p₁ p₂ δ v - conePairRaw p₁ p₂ δ (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) := by
  rfl

lemma conePairHeightFn_apply_eq_sub_raw {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) (v : Fin m × Fin n) :
    conePairHeightFn p₁ p₂ δ hpar v =
      conePairRaw p₁ p₂ δ v - conePairRaw p₁ p₂ δ (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) := by rfl

@[simp] lemma conePairHeightFn_apply {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ)
    (hpar : Even (δ - (rectGridDist p₁ p₂ : ℤ))) (v : Fin m × Fin n) :
    conePairHeightFn p₁ p₂ δ hpar v =
      min (rectGridDist p₁ v : ℤ) (δ + (rectGridDist p₂ v : ℤ)) -
        min (rectGridDist p₁ (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) : ℤ)
          (δ + (rectGridDist p₂ (⟨0, p₁.1.pos⟩, ⟨0, p₁.2.pos⟩) : ℤ)) := by rfl

/-- Row admissibility predicate for the Ridge Lemma: $i \in \{0, m - 1\}$ or $i$ lies strictly
between the row coordinates of $p_1$ and $p_2$. -/
def IsAdmissibleRow {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (i : Fin m) : Prop :=
  i.1 = 0 ∨ i.1 = m - 1 ∨ (min p₁.1.1 p₂.1.1 < i.1 ∧ i.1 < max p₁.1.1 p₂.1.1)

/-- Definitional expansion of `IsAdmissibleRow`. -/
lemma isAdmissibleRow_def {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (i : Fin m) :
    IsAdmissibleRow p₁ p₂ i =
      (i.1 = 0 ∨ i.1 = m - 1 ∨ (min p₁.1.1 p₂.1.1 < i.1 ∧ i.1 < max p₁.1.1 p₂.1.1)) := by rfl

@[simp] lemma isAdmissibleRow_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {i : Fin m} :
    IsAdmissibleRow p₁ p₂ i ↔
      i.1 = 0 ∨ i.1 = m - 1 ∨ (min p₁.1.1 p₂.1.1 < i.1 ∧ i.1 < max p₁.1.1 p₂.1.1) := Iff.rfl

/-- Decidability of `IsAdmissibleRow`. -/
instance instDecidablePredIsAdmissibleRow {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    DecidablePred (IsAdmissibleRow p₁ p₂) :=
  fun i ↦ decidable_of_iff
    (i.1 = 0 ∨ i.1 = m - 1 ∨ (min p₁.1.1 p₂.1.1 < i.1 ∧ i.1 < max p₁.1.1 p₂.1.1))
    isAdmissibleRow_iff.symm

/-- Column admissibility predicate for the Ridge Lemma: $j \in \{0, n - 1\}$ or $j$ lies strictly
between the column coordinates of $p_1$ and $p_2$. -/
def IsAdmissibleCol {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (j : Fin n) : Prop :=
  j.1 = 0 ∨ j.1 = n - 1 ∨ (min p₁.2.1 p₂.2.1 < j.1 ∧ j.1 < max p₁.2.1 p₂.2.1)

/-- Definitional expansion of `IsAdmissibleCol`. -/
lemma isAdmissibleCol_def {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (j : Fin n) :
    IsAdmissibleCol p₁ p₂ j =
      (j.1 = 0 ∨ j.1 = n - 1 ∨ (min p₁.2.1 p₂.2.1 < j.1 ∧ j.1 < max p₁.2.1 p₂.2.1)) := by rfl

@[simp] lemma isAdmissibleCol_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {j : Fin n} :
    IsAdmissibleCol p₁ p₂ j ↔
      j.1 = 0 ∨ j.1 = n - 1 ∨ (min p₁.2.1 p₂.2.1 < j.1 ∧ j.1 < max p₁.2.1 p₂.2.1) := Iff.rfl

/-- Decidability of `IsAdmissibleCol`. -/
instance instDecidablePredIsAdmissibleCol {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    DecidablePred (IsAdmissibleCol p₁ p₂) :=
  fun j ↦ decidable_of_iff
    (j.1 = 0 ∨ j.1 = n - 1 ∨ (min p₁.2.1 p₂.2.1 < j.1 ∧ j.1 < max p₁.2.1 p₂.2.1))
    isAdmissibleCol_iff.symm

/-- A cell $v$ is *doubly admissible* for $(p_1, p_2)$ if both its row and column are admissible.
-/
def IsDoublyAdmissible {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (v : Fin m × Fin n) : Prop :=
  IsAdmissibleRow p₁ p₂ v.1 ∧ IsAdmissibleCol p₁ p₂ v.2

/-- Definitional expansion of `IsDoublyAdmissible`. -/
lemma isDoublyAdmissible_def {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (v : Fin m × Fin n) :
    IsDoublyAdmissible p₁ p₂ v = (IsAdmissibleRow p₁ p₂ v.1 ∧ IsAdmissibleCol p₁ p₂ v.2) := by
  rfl

/-- Characterization of `IsDoublyAdmissible`. -/
lemma isDoublyAdmissible_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {v : Fin m × Fin n} :
    IsDoublyAdmissible p₁ p₂ v ↔ IsAdmissibleRow p₁ p₂ v.1 ∧ IsAdmissibleCol p₁ p₂ v.2 :=
  Iff.rfl

/-- Decidability of `IsDoublyAdmissible`. -/
instance instDecidablePredIsDoublyAdmissible {m n : ℕ} (p₁ p₂ : Fin m × Fin n) :
    DecidablePred (IsDoublyAdmissible p₁ p₂) :=
  fun v ↦ decidable_of_iff (IsAdmissibleRow p₁ p₂ v.1 ∧ IsAdmissibleCol p₁ p₂ v.2)
    isDoublyAdmissible_iff.symm

/-- Ridge predicate for a cone pair: $v$ lies on the ridge where $d(p_1, v) = \delta + d(p_2, v)$.
-/
def OnConePairRidge {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ) (v : Fin m × Fin n) : Prop :=
  (rectGridDist p₁ v : ℤ) = δ + (rectGridDist p₂ v : ℤ)

/-- Definitional expansion of `OnConePairRidge`. -/
lemma onConePairRidge_def {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ) (v : Fin m × Fin n) :
    OnConePairRidge p₁ p₂ δ v = ((rectGridDist p₁ v : ℤ) = δ + (rectGridDist p₂ v : ℤ)) := by rfl

@[simp] lemma onConePairRidge_iff {m n : ℕ} {p₁ p₂ : Fin m × Fin n} {δ : ℤ}
    {v : Fin m × Fin n} :
    OnConePairRidge p₁ p₂ δ v ↔ (rectGridDist p₁ v : ℤ) = δ + (rectGridDist p₂ v : ℤ) := Iff.rfl

/-- Decidability of `OnConePairRidge`. -/
instance instDecidablePredOnConePairRidge {m n : ℕ} (p₁ p₂ : Fin m × Fin n) (δ : ℤ) :
    DecidablePred (OnConePairRidge p₁ p₂ δ) :=
  fun v ↦ decidable_of_iff ((rectGridDist p₁ v : ℤ) = δ + (rectGridDist p₂ v : ℤ))
    onConePairRidge_iff.symm

end ConePairEnvelopes

section LipschitzAndDiameterDispersion

/-- An integer-valued function $\varphi : \mathrm{Fin}\,m \times \mathrm{Fin}\,n \to \mathbb{Z}$ is
*$1$-Lipschitz* on `Combinatorics.Grid.rectGridGraph` $m$ $n$ if $|\varphi(u) - \varphi(v)| \le 1$
across every grid edge. -/
def IsIntOneLipschitz {m n : ℕ} (φ : Fin m × Fin n → ℤ) : Prop :=
  ∀ ⦃u v : Fin m × Fin n⦄, (rectGridGraph m n).Adj u v → (φ u - φ v).natAbs ≤ 1

/-- Definitional expansion of `IsIntOneLipschitz`. -/
lemma isIntOneLipschitz_def {m n : ℕ} (φ : Fin m × Fin n → ℤ) :
    IsIntOneLipschitz φ =
      (∀ ⦃u v : Fin m × Fin n⦄, (rectGridGraph m n).Adj u v → (φ u - φ v).natAbs ≤ 1) := by rfl

@[simp] lemma isIntOneLipschitz_iff {m n : ℕ} {φ : Fin m × Fin n → ℤ} :
    IsIntOneLipschitz φ ↔
      ∀ ⦃u v : Fin m × Fin n⦄, (rectGridGraph m n).Adj u v → (φ u - φ v).natAbs ≤ 1 := Iff.rfl

/-- Negating an integer $1$-Lipschitz function preserves `IsIntOneLipschitz`. -/
lemma IsIntOneLipschitz.neg {m n : ℕ} {φ : Fin m × Fin n → ℤ} (hφ : IsIntOneLipschitz φ) :
    IsIntOneLipschitz (fun v ↦ -φ v) := by
  rw [isIntOneLipschitz_iff] at hφ ⊢
  intro u v huv
  have := hφ huv
  omega

/-- Adding a constant preserves `IsIntOneLipschitz`. -/
lemma IsIntOneLipschitz.add_const {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) (c : ℤ) :
    IsIntOneLipschitz (fun v ↦ φ v + c) := by
  rw [isIntOneLipschitz_iff] at hφ ⊢
  intro u v huv
  have := hφ huv
  omega

/-- Subtracting a constant preserves `IsIntOneLipschitz`. -/
lemma IsIntOneLipschitz.sub_const {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) (c : ℤ) :
    IsIntOneLipschitz (fun v ↦ φ v - c) := by
  rw [isIntOneLipschitz_iff] at hφ ⊢
  intro u v huv
  have := hφ huv
  omega

/-- Every graph height function on `Combinatorics.Grid.rectGridGraph` is integer $1$-Lipschitz. -/
lemma isIntOneLipschitz_of_isHeightFn {m n : ℕ} {h : Fin m × Fin n → ℤ}
    (hh : IsHeightFn (rectGridGraph m n) h) : IsIntOneLipschitz h :=
  fun _ _ huv ↦ hh.lipschitz huv

/-- Every integer $1$-Lipschitz function satisfies $|\varphi(u) - \varphi(v)| \le w.\mathrm{length}$
along any grid walk $w$ from $u$ to $v$. -/
lemma IsIntOneLipschitz.natAbs_sub_le_walk_length {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) :
    (φ u - φ v).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b _ hadj _ ih =>
    have hstep := hφ hadj
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Every integer $1$-Lipschitz function satisfies $|\varphi(u) - \varphi(v)| \le d(u, v)$ for
all $u, v \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
lemma IsIntOneLipschitz.natAbs_sub_le_dist {m n : ℕ} {φ : Fin m × Fin n → ℤ}
    (hφ : IsIntOneLipschitz φ) (u v : Fin m × Fin n) :
    (φ u - φ v).natAbs ≤ rectGridDist u v := by
  obtain ⟨w, hw⟩ := (reachable_rectGridGraph u v).exists_walk_length_eq_dist
  exact (hφ.natAbs_sub_le_walk_length w).trans_eq (hw.trans (rectGridGraph_dist u v))

/-- The closed-form diameter dispersion quantity $D(m, n) = \mathrm{disp}(i + j)$ on an
$m \times n$ grid. -/
noncomputable def diagDispSum (m n : ℕ) : ℕ :=
  l1MedianDisp (RectGridHeightFn.standard m n)

/-- Definitional expansion of `diagDispSum`. -/
lemma diagDispSum_def (m n : ℕ) :
    diagDispSum m n = l1MedianDisp (RectGridHeightFn.standard m n) := by rfl

/-- Symmetry $D(m, n) = D(n, m)$. -/
theorem diagDispSum_comm (m n : ℕ) : diagDispSum m n = diagDispSum n m := by
  rw [diagDispSum_def, diagDispSum_def]
  refine l1MedianDisp_eq_of_map_eq (RectGridHeightFn.standard m n)
    (RectGridHeightFn.standard n m) ?_
  have huniv :
      (Finset.univ.map (Equiv.prodComm (Fin m) (Fin n)).toEmbedding).val =
        (Finset.univ : Finset (Fin n × Fin m)).val := by
    rw [Finset.map_univ_equiv]
  rw [← huniv, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  simp [add_comm]

/-- One-based formulation $D(m, n) = \min_{K \in \mathbb{Z}} \sum_{i=1}^m \sum_{j=1}^n
|(i + j) - K|$. -/
theorem diagDispSum_eq_oneBased (m n : ℕ) :
    diagDispSum m n =
      sInf {d | ∃ K : ℤ,
        d = ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n, ((i + j : ℤ) - K).natAbs} := by
  rw [diagDispSum_def, l1MedianDisp_def]
  congr 1
  ext d
  have hsum : ∀ K : ℤ,
      ∑ v : Fin m × Fin n, ((RectGridHeightFn.standard m n v : ℤ) - K).natAbs =
        ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 n, ((i + j : ℤ) - (K + 2)).natAbs := by
    intro K
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : ℕ,
        (∑ j : Fin n, ((a : ℤ) + (j : ℤ) - K).natAbs) =
          ∑ j ∈ Finset.Icc 1 n, (((a + 1 : ℕ) : ℤ) + (j : ℤ) - (K + 2)).natAbs := by
      intro a
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((a : ℤ) + (j : ℤ) - K).natAbs) n]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ heq; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        exact congrArg Int.natAbs (by push_cast; ring)
    have houter :
        (∑ i : Fin m, ∑ j : Fin n, (RectGridHeightFn.standard m n (i, j) - K).natAbs) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Icc 1 n,
            (((i + 1 : ℕ) : ℤ) + (j : ℤ) - (K + 2)).natAbs := by
      have heq1 :
          (∑ i : Fin m, ∑ j : Fin n, (RectGridHeightFn.standard m n (i, j) - K).natAbs) =
            ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 n,
              (((i.1 + 1 : ℕ) : ℤ) + (j : ℤ) - (K + 2)).natAbs :=
        Finset.sum_congr rfl fun i _ ↦ by
          simpa [RectGridHeightFn.standard_apply] using hinner i.1
      rw [heq1, Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, (((i + 1 : ℕ) : ℤ) + (j : ℤ) - (K + 2)).natAbs) m]
    rw [houter]
    refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ heq; omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      rfl
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K + 2, hK.trans (hsum K)⟩, fun ⟨K, hK⟩ ↦ ⟨K - 2, hK.trans ?_⟩⟩
  have hK := hsum (K - 2)
  simpa [sub_add_cancel] using hK.symm

end LipschitzAndDiameterDispersion

end Papers.arxiv_2606_22614
