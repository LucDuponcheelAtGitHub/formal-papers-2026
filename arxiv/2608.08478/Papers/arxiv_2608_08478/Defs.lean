module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitendra Prajapati, "A counterexample to
   the Etzion-Silberstein conjecture", arXiv:2608.08478 (v2), https://arxiv.org/abs/2608.08478v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FerrersDiagram
public import PaperLib.InformationTheory.Coding.Gabidulin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for the Etzion--Silberstein Counterexample

This module introduces top-left aligned rectangular Ferrers diagrams, their supported matrix
spaces, the Etzion--Silberstein bound `\nu_{\min}` and optimal rank-metric code dimension
`\kappa_F`, a rank-preserving bridge to the canonical square top-right justified
`RankMetric.FerrersDiagram`, the concrete diagrams `\mathcal{E} = (5,5,5,5,1,1)`,
`F_6 = \mathcal{E}^\top`, `E_4`, and `E_5`, the kernel-lift formulation, left--right
equivalence of matrix codes, and the three binary `[4 × 4, 4, 4]` spread-code representatives.

## Main declarations

* `Papers.arxiv_2608_08478.RectFerrersDiagram`: top-left aligned `m × n` Ferrers diagrams,
  with `colHeight`, `ofColHeight`, `transpose`, `matrixSpace`, `nuAt`, `nuMin`, and `toSquare`.
* `Papers.arxiv_2608_08478.IsRectFerrersCode`, `Papers.arxiv_2608_08478.IsRectMFDCode`,
  `Papers.arxiv_2608_08478.kappa`: rectangular Ferrers-diagram rank-metric codes and optimal
  dimension `\kappa_F(D, d)`, bridged to `RankMetric.IsFerrersCode` and
  `RankMetric.EtzionSilbersteinConjectureFor`.
* `Papers.arxiv_2608_08478.diagramE`, `diagramF6`, `diagramE4`, `diagramE5`: the concrete
  diagrams from Sections 2 and 6 and Remarks 7--8, with `nuMin_diagramE`.
* `Papers.arxiv_2608_08478.IsKernelLiftTriple`, `Papers.arxiv_2608_08478.HasKernelLift`:
  the kernel-lift problem of Lemma 2.
* `Papers.arxiv_2608_08478.LREquiv`, `Papers.arxiv_2608_08478.IsSpreadCode4`: left--right
  equivalence of `4 × 4` binary matrix codes and `[4 × 4, 4, 4]` spread codes.
* `Papers.arxiv_2608_08478.matOfUInt16`, `spreadField`, `spreadII`, `spreadIII`,
  `mrdField`, `mrdII`, `mrdIII`: bit-packed `4 × 4` binary matrix encoding and the three
  spread-code class representatives with their Delsarte duals.

## Source correspondence

* `main.tex` (`arXiv:2608.08478v2`):
  Section 2 (lines 97--132), Section 3 (lines 134--178), Section 4 (lines 180--234),
  Section 6 (lines 398--420), Section 7 (lines 422--430).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2608_08478

/-! ### 1. Top-Left Aligned Rectangular Ferrers Diagrams -/

/-- A top-left aligned `m × n` Ferrers diagram: a subset of `Fin m × Fin n` closed upward and
to the left. -/
@[ext]
structure RectFerrersDiagram (m n : ℕ) where
  /-- The active cells `(i, j)` of the diagram. -/
  cells : Finset (Fin m × Fin n)
  /-- Closure to the left: if `(i, j)` belongs to the diagram and `j' ≤ j`, so does `(i, j')`. -/
  left_closed : ∀ {i : Fin m} {j j' : Fin n}, (i, j) ∈ cells → j' ≤ j → (i, j') ∈ cells
  /-- Closure upward: if `(i, j)` belongs to the diagram and `i' ≤ i`, so does `(i', j)`. -/
  top_closed : ∀ {i i' : Fin m} {j : Fin n}, (i, j) ∈ cells → i' ≤ i → (i', j) ∈ cells

namespace RectFerrersDiagram

private lemma card_fin_filter_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ i.val < k)).card = k := by
  refine (Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_).trans (Finset.card_range k)
  · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro a _ b _ hab; exact Fin.ext hab
  · intro r hr; exact ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩, by simpa using hr, rfl⟩

/-- Decidable equality on `RectFerrersDiagram m n` induced by `cells`. -/
instance instDecidableEq {m n : ℕ} : DecidableEq (RectFerrersDiagram m n) :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.cells = D₂.cells)
    ⟨fun h ↦ RectFerrersDiagram.ext h, congrArg cells⟩

/-- The height (number of active cells) in column `j`. -/
def colHeight {m n : ℕ} (D : RectFerrersDiagram m n) (j : Fin n) : ℕ :=
  (D.cells.filter (fun p ↦ p.2 = j)).card

/-- Unfolding characterization of `RectFerrersDiagram.colHeight`. -/
lemma colHeight_def {m n : ℕ} (D : RectFerrersDiagram m n) (j : Fin n) :
    D.colHeight j = (D.cells.filter (fun p ↦ p.2 = j)).card := by rfl

/-- Column height equals the number of active rows in column `j`. -/
lemma colHeight_eq_card_rows {m n : ℕ} (D : RectFerrersDiagram m n) (j : Fin n) :
    D.colHeight j = (Finset.univ.filter (fun i : Fin m ↦ (i, j) ∈ D.cells)).card := by
  rw [colHeight_def]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
  · intro p hp q hq hpq
    exact Prod.ext hpq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  · intro i hi
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩, rfl⟩

/-- Every column height of an `m × n` Ferrers diagram is at most `m`. -/
theorem colHeight_le {m n : ℕ} (D : RectFerrersDiagram m n) (j : Fin n) :
    D.colHeight j ≤ m := by
  rw [colHeight_eq_card_rows]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Column heights of a top-left aligned Ferrers diagram are nonincreasing. -/
theorem colHeight_antitone {m n : ℕ} (D : RectFerrersDiagram m n) : Antitone D.colHeight := by
  intro j₁ j₂ hj
  rw [colHeight_eq_card_rows, colHeight_eq_card_rows]
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.left_closed (Finset.mem_filter.mp hi).2 hj⟩

/-- A cell `(i, j)` belongs to `D` iff `i.val < D.colHeight j`. -/
theorem mem_cells_iff_lt_colHeight {m n : ℕ} (D : RectFerrersDiagram m n) (i : Fin m) (j : Fin n) :
    (i, j) ∈ D.cells ↔ i.val < D.colHeight j := by
  let S : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ (r, j) ∈ D.cells)
  have hS : D.colHeight j = S.card := colHeight_eq_card_rows D j
  have hS_le : S.card ≤ m := by simpa [hS] using D.colHeight_le j
  have hS_sub : S ⊆ Finset.univ.filter (fun r : Fin m ↦ r.val < S.card) := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have hsub : Finset.univ.filter (fun a : Fin m ↦ a.val < r.val + 1) ⊆ S := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        D.top_closed (Finset.mem_filter.mp hr).2
          (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp ha).2))⟩
    have hcard := Finset.card_le_card hsub
    rw [card_fin_filter_lt r.isLt] at hcard
    omega
  have hS_eq : S = Finset.univ.filter (fun r : Fin m ↦ r.val < S.card) :=
    Finset.eq_of_subset_of_card_le hS_sub (card_fin_filter_lt hS_le).le
  have hi : (i, j) ∈ D.cells ↔ i ∈ S := by simp [S]
  rw [hi, hS]; conv_lhs => rw [hS_eq]
  simp

/-- Construct a top-left aligned `m × n` Ferrers diagram from nonincreasing column heights. -/
def ofColHeight {m n : ℕ} (c : Fin n → ℕ) (hanti : Antitone c) : RectFerrersDiagram m n where
  cells := Finset.univ.filter (fun p : Fin m × Fin n ↦ p.1.val < c p.2)
  left_closed := fun hmem hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hmem).2 (hanti hj)⟩
  top_closed := fun hmem hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_le_of_lt hi (Finset.mem_filter.mp hmem).2⟩

@[simp] lemma mem_ofColHeight {m n : ℕ} (c : Fin n → ℕ) (hanti : Antitone c)
    (i : Fin m) (j : Fin n) :
    (i, j) ∈ (ofColHeight (m := m) c hanti).cells ↔ i.val < c j := by
  simp [ofColHeight]

@[simp] lemma colHeight_ofColHeight {m n : ℕ} (c : Fin n → ℕ) (hanti : Antitone c)
    (hle : ∀ j, c j ≤ m) (j : Fin n) :
    (ofColHeight (m := m) c hanti).colHeight j = c j := by
  rw [colHeight_eq_card_rows]
  simpa [ofColHeight] using card_fin_filter_lt (hle j)

/-- Two rectangular Ferrers diagrams are equal iff they have the same column heights. -/
theorem ext_colHeight {m n : ℕ} {D₁ D₂ : RectFerrersDiagram m n} :
    D₁ = D₂ ↔ ∀ j : Fin n, D₁.colHeight j = D₂.colHeight j :=
  ⟨fun h j ↦ h ▸ rfl, fun h ↦ by ext ⟨i, j⟩; simp [mem_cells_iff_lt_colHeight, h j]⟩

/-- The transpose `Dᵀ` of an `m × n` top-left Ferrers diagram, swapping rows and columns. -/
def transpose {m n : ℕ} (D : RectFerrersDiagram m n) : RectFerrersDiagram n m where
  cells := Finset.univ.filter (fun p : Fin n × Fin m ↦ (p.2, p.1) ∈ D.cells)
  left_closed := fun hmem hj ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, D.top_closed (Finset.mem_filter.mp hmem).2 hj⟩
  top_closed := fun hmem hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, D.left_closed (Finset.mem_filter.mp hmem).2 hi⟩

@[simp] lemma mem_transpose {m n : ℕ} (D : RectFerrersDiagram m n) (i : Fin n) (j : Fin m) :
    (i, j) ∈ D.transpose.cells ↔ (j, i) ∈ D.cells := by
  simp [transpose]

@[simp] lemma transpose_transpose {m n : ℕ} (D : RectFerrersDiagram m n) :
    D.transpose.transpose = D := by
  ext ⟨i, j⟩; simp

@[simp] lemma card_transpose {m n : ℕ} (D : RectFerrersDiagram m n) :
    D.transpose.cells.card = D.cells.card := by
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ (mem_transpose D p.1 p.2).mp hp)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ ⟨(q.2, q.1), by simp [hq], rfl⟩)

/-- The `R`-submodule of `m × n` matrices supported on `D`. -/
def matrixSpace (R : Type*) [Semiring R] {m n : ℕ} (D : RectFerrersDiagram m n) :
    Submodule R (Matrix (Fin m) (Fin n) R) where
  carrier := {A | ∀ i j, (i, j) ∉ D.cells → A i j = 0}
  add_mem' := fun hA hB i j hij ↦ by simp [hA i j hij, hB i j hij]
  zero_mem' := fun _ _ _ ↦ rfl
  smul_mem' := fun c _ hA i j hij ↦ by simp [hA i j hij]

@[simp] lemma mem_matrixSpace_iff {R : Type*} [Semiring R] {m n : ℕ}
    (D : RectFerrersDiagram m n) (A : Matrix (Fin m) (Fin n) R) :
    A ∈ D.matrixSpace R ↔ ∀ i j, (i, j) ∉ D.cells → A i j = 0 := by rfl

/-- Column-height characterization of membership in `D.matrixSpace R`. -/
lemma mem_matrixSpace_iff_colHeight {R : Type*} [Semiring R] {m n : ℕ}
    (D : RectFerrersDiagram m n) (A : Matrix (Fin m) (Fin n) R) :
    A ∈ D.matrixSpace R ↔ ∀ i j, D.colHeight j ≤ i.val → A i j = 0 := by
  simp only [mem_matrixSpace_iff, mem_cells_iff_lt_colHeight, not_lt]

/-- Deletion count `\nu_j(D, d) = \sum_{i = j}^{n - 1} \max(0, c_i - d + j + 1)`. -/
def nuAt {m n : ℕ} (D : RectFerrersDiagram m n) (d j : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j ≤ i.val), (D.colHeight i + j + 1 - d)

/-- Unfolding characterization of `RectFerrersDiagram.nuAt`. -/
lemma nuAt_def {m n : ℕ} (D : RectFerrersDiagram m n) (d j : ℕ) :
    D.nuAt d j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j ≤ i.val), (D.colHeight i + j + 1 - d) := by rfl

/-- The Etzion--Silberstein upper bound `\nu_{\min}(D, d) = \min_{0 \le j < d} \nu_j(D, d)`. -/
def nuMin {m n : ℕ} (D : RectFerrersDiagram m n) (d : ℕ) : ℕ :=
  if h : 0 < d then
    (Finset.range d).inf' (Finset.nonempty_range_iff.mpr h.ne') (D.nuAt d)
  else
    D.cells.card

/-- Unfolding characterization of `RectFerrersDiagram.nuMin` for positive `d`. -/
lemma nuMin_pos_def {m n : ℕ} (D : RectFerrersDiagram m n) {d : ℕ} (hd : 0 < d) :
    D.nuMin d = (Finset.range d).inf' (Finset.nonempty_range_iff.mpr hd.ne') (D.nuAt d) := by
  simp [nuMin, hd]

@[simp] lemma nuMin_zero {m n : ℕ} (D : RectFerrersDiagram m n) :
    D.nuMin 0 = D.cells.card := by
  simp [nuMin]

/-- `D.nuMin d ≤ D.nuAt d j` for every `j < d`. -/
lemma nuMin_le_nuAt {m n : ℕ} (D : RectFerrersDiagram m n) {d j : ℕ} (hj : j < d) :
    D.nuMin d ≤ D.nuAt d j := by
  rw [nuMin_pos_def D (lt_of_le_of_lt (Nat.zero_le j) hj)]
  exact Finset.inf'_le (D.nuAt d) (Finset.mem_range.mpr hj)

/-- For `0 < d`, `D.nuMin d` is attained at some `j < d`. -/
lemma exists_nuAt_eq_nuMin {m n : ℕ} (D : RectFerrersDiagram m n) {d : ℕ} (hd : 0 < d) :
    ∃ j < d, D.nuAt d j = D.nuMin d := by
  rw [nuMin_pos_def D hd]
  obtain ⟨j, hj, heq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr hd.ne') (D.nuAt d)
  exact ⟨j, Finset.mem_range.mp hj, heq.symm⟩

/-- `k ≤ D.nuMin d` iff `k ≤ D.nuAt d j` for all `j < d` (when `0 < d`). -/
lemma le_nuMin_iff {m n : ℕ} (D : RectFerrersDiagram m n) {d k : ℕ} (hd : 0 < d) :
    k ≤ D.nuMin d ↔ ∀ j < d, k ≤ D.nuAt d j := by
  rw [nuMin_pos_def D hd, Finset.le_inf'_iff]
  simp only [Finset.mem_range]

/-- For `j < d`, `D.nuAt d j` counts cells `(i, k) ∈ D.cells` with `d - 1 - j ≤ i` and `j ≤ k`. -/
theorem nuAt_eq_card_inter {m n : ℕ} (D : RectFerrersDiagram m n) {d j : ℕ} (hj : j < d) :
    D.nuAt d j =
      (D.cells.filter (fun p ↦ d - 1 - j ≤ p.1.val ∧ j ≤ p.2.val)).card := by
  classical
  let S := D.cells.filter (fun p ↦ d - 1 - j ≤ p.1.val ∧ j ≤ p.2.val)
  have hpart : S = (Finset.univ.filter (fun k : Fin n ↦ j ≤ k.val)).biUnion
      (fun k ↦ S.filter (fun p ↦ p.2 = k)) := by
    ext ⟨i, k⟩
    simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hmem, hi, hk⟩ ↦ ⟨k, hk, ⟨hmem, hi, hk⟩, rfl⟩,
      fun ⟨_, _, ⟨hmem, hi, hk⟩, rfl⟩ ↦ ⟨hmem, hi, hk⟩⟩
  rw [show (D.cells.filter (fun p ↦ d - 1 - j ≤ p.1.val ∧ j ≤ p.2.val)).card = S.card from rfl,
    hpart, Finset.card_biUnion]
  · rw [nuAt_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : j ≤ k.val := (Finset.mem_filter.mp hk).2
    have hcard : (S.filter (fun p ↦ p.2 = k)).card =
        (Finset.Ico (d - 1 - j) (D.colHeight k)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hS, rfl⟩
        rcases Finset.mem_filter.mp hS with ⟨hmem, hi, _⟩
        exact Finset.mem_Ico.mpr ⟨hi, (D.mem_cells_iff_lt_colHeight p.1 p.2).mp hmem⟩
      · intro p hp q hq hpq
        exact Prod.ext (Fin.ext hpq)
          ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
      · intro r hr
        rcases Finset.mem_Ico.mp hr with ⟨hr1, hr2⟩
        have hr_lt : r < m := lt_of_lt_of_le hr2 (D.colHeight_le k)
        exact ⟨(⟨r, hr_lt⟩, k), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(D.mem_cells_iff_lt_colHeight ⟨r, hr_lt⟩ k).mpr hr2, hr1, hk'⟩, rfl⟩, rfl⟩
    rw [hcard, Nat.card_Ico]; omega
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- Transposition reverses the Singleton deletion cuts:
`D.transpose.nuAt d j = D.nuAt d (d - 1 - j)` for `j < d`. -/
theorem nuAt_transpose {m n : ℕ} (D : RectFerrersDiagram m n) {d j : ℕ} (hj : j < d) :
    D.transpose.nuAt d j = D.nuAt d (d - 1 - j) := by
  have hj' : d - 1 - j < d := by omega
  have hsub : d - 1 - (d - 1 - j) = j := by omega
  rw [nuAt_eq_card_inter D.transpose hj, nuAt_eq_card_inter D hj']
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, h1, h2⟩
    refine Finset.mem_filter.mpr ⟨(mem_transpose D p.1 p.2).mp hmem, ?_, h1⟩
    dsimp; omega
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hmem, h1, h2⟩
    refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨(mem_transpose D q.2 q.1).mpr hmem, h2, ?_⟩, rfl⟩
    dsimp; omega

/-- Transposition preserves the Etzion--Silberstein bound `\nu_{\min}`. -/
theorem nuMin_transpose {m n : ℕ} (D : RectFerrersDiagram m n) (d : ℕ) :
    D.transpose.nuMin d = D.nuMin d := by
  by_cases hd : 0 < d
  · apply le_antisymm
    · rw [le_nuMin_iff D hd]
      intro j hj
      have hj' : d - 1 - j < d := by omega
      calc D.transpose.nuMin d ≤ D.transpose.nuAt d (d - 1 - j) := nuMin_le_nuAt D.transpose hj'
        _ = D.nuAt d j := by rw [nuAt_transpose D hj', show d - 1 - (d - 1 - j) = j by omega]
    · rw [le_nuMin_iff D.transpose hd]
      intro j hj
      rw [nuAt_transpose D hj]
      exact nuMin_le_nuAt D (by omega)
  · have hd0 : d = 0 := by omega
    subst hd0; simp

/-! ### 2. Canonical Bridge to `RankMetric.FerrersDiagram` -/

/-- Embed an `m × n` top-left Ferrers diagram into the canonical square top-right justified
`RankMetric.FerrersDiagram (max m n)` by reversing columns and padding leading zero columns and
trailing zero rows. -/
def toSquare {m n : ℕ} (D : RectFerrersDiagram m n) : RankMetric.FerrersDiagram (max m n) :=
  RankMetric.FerrersDiagram.ofColHeight
    (fun k : Fin (max m n) ↦
      if h : max m n - n ≤ k.val then
        D.colHeight ⟨max m n - 1 - k.val, by omega⟩
      else 0)
    (fun k₁ k₂ hk ↦ by
      by_cases h₁ : max m n - n ≤ k₁.val
      · have h₂ : max m n - n ≤ k₂.val := le_trans h₁ hk
        simp only [h₁, h₂, ↓reduceDIte]
        exact D.colHeight_antitone (by change max m n - 1 - k₂.val ≤ max m n - 1 - k₁.val; omega)
      · simp [h₁])

/-- Column heights of `D.toSquare`. -/
lemma colHeight_toSquare {m n : ℕ} (D : RectFerrersDiagram m n) (k : Fin (max m n)) :
    D.toSquare.colHeight k =
      if h : max m n - n ≤ k.val then
        D.colHeight ⟨max m n - 1 - k.val, by omega⟩
      else 0 := by
  unfold toSquare
  refine RankMetric.FerrersDiagram.colHeight_ofColHeight _ _ (fun r ↦ ?_) k
  split_ifs with hr
  · exact le_trans (D.colHeight_le _) (le_max_left m n)
  · exact Nat.zero_le _

/-- Cell membership characterization of `D.toSquare`. -/
lemma mem_cells_toSquare {m n : ℕ} (D : RectFerrersDiagram m n) (i k : Fin (max m n)) :
    (i, k) ∈ D.toSquare.cells ↔
      ∃ (hi : i.val < m) (hk : max m n - n ≤ k.val),
        (⟨i.val, hi⟩, ⟨max m n - 1 - k.val, by omega⟩) ∈ D.cells := by
  rw [RankMetric.FerrersDiagram.mem_cells_iff_lt_colHeight, colHeight_toSquare]
  constructor
  · intro h
    split_ifs at h with hk
    · have him : i.val < m := lt_of_lt_of_le h (D.colHeight_le _)
      exact ⟨him, hk, (D.mem_cells_iff_lt_colHeight _ _).mpr h⟩
    · omega
  · rintro ⟨hi, hk, hmem⟩
    simp only [hk, ↓reduceDIte]
    exact (D.mem_cells_iff_lt_colHeight _ _).mp hmem

/-- `D.toSquare.nuAt d j = D.nuAt d j` for all `j < d`. -/
theorem nuAt_toSquare {m n : ℕ} (D : RectFerrersDiagram m n) {d j : ℕ} (hj : j < d) :
    D.toSquare.nuAt d j = D.nuAt d j := by
  rw [RankMetric.FerrersDiagram.nuAt_def, nuAt_def]
  have hle : n ≤ max m n := le_max_right m n
  have hsplit :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (max m n) ↦ k.val < max m n - j),
          (D.toSquare.colHeight k + j + 1 - d) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (max m n) ↦
            max m n - n ≤ k.val ∧ k.val < max m n - j),
          (D.toSquare.colHeight k + j + 1 - d) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩
    · intro k hk hnot
      have hk1 : k.val < max m n - j := (Finset.mem_filter.mp hk).2
      have hk2 : ¬ (max m n - n ≤ k.val) := fun h ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hk1⟩)
      rw [colHeight_toSquare]
      simp only [hk2, ↓reduceDIte]
      omega
  rw [hsplit]
  refine Finset.sum_bij (fun k hk ↦ ⟨max m n - 1 - k.val, by
      have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    have := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (Finset.mem_filter.mp hk₁).2
    have h2 := (Finset.mem_filter.mp hk₂).2
    have hv := congrArg Fin.val heq; dsimp at hv
    exact Fin.ext (by omega)
  · intro r hr
    have hr' : j ≤ r.val := (Finset.mem_filter.mp hr).2
    refine ⟨⟨max m n - 1 - r.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩
  · intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    rw [colHeight_toSquare]
    simp [hk'.1]

/-- `D.toSquare.nuMin d = D.nuMin d` for all `d`. -/
theorem nuMin_toSquare {m n : ℕ} (D : RectFerrersDiagram m n) (d : ℕ) :
    D.toSquare.nuMin d = D.nuMin d := by
  by_cases hd : 0 < d
  · apply le_antisymm
    · rw [le_nuMin_iff D hd]
      intro j hj
      rw [← nuAt_toSquare D hj]
      exact RankMetric.FerrersDiagram.nuMin_le_nuAt D.toSquare hj
    · rw [RankMetric.FerrersDiagram.le_nuMin_iff D.toSquare hd]
      intro j hj
      rw [nuAt_toSquare D hj]
      exact nuMin_le_nuAt D hj
  · have hd0 : d = 0 := by omega
    subst hd0
    rw [RankMetric.FerrersDiagram.nuMin_zero, nuMin_zero]
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1.val, (mem_cells_toSquare D p.1 p.2).mp hp |>.1⟩,
        ⟨max m n - 1 - p.2.val, by
          have := (mem_cells_toSquare D p.1 p.2).mp hp |>.2.1; omega⟩))
      ?_ ?_ ?_
    · intro p hp
      exact (mem_cells_toSquare D p.1 p.2).mp hp |>.2.2
    · intro p hp q hq heq
      have hp' := (mem_cells_toSquare D p.1 p.2).mp hp
      have hq' := (mem_cells_toSquare D q.1 q.2).mp hq
      have h1 : p.1.val = q.1.val := congrArg (fun x ↦ x.1.val) heq
      have h2 : max m n - 1 - p.2.val = max m n - 1 - q.2.val := congrArg (fun x ↦ x.2.val) heq
      exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
    · intro q hq
      refine ⟨(⟨q.1.val, lt_of_lt_of_le q.1.isLt (le_max_left m n)⟩,
        ⟨max m n - 1 - q.2.val, by omega⟩), ?_, ?_⟩
      · rw [mem_cells_toSquare]
        refine ⟨q.1.isLt, by dsimp; omega, ?_⟩
        convert hq using 2
        ext; dsimp; omega
      · ext <;> dsimp; omega

/-- Linear embedding of `m × n` matrices into `(max m n) × (max m n)` matrices reversing columns
and zero-padding, matching `RectFerrersDiagram.toSquare`. -/
def embedToSquare (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R →ₗ[R] Matrix (Fin (max m n)) (Fin (max m n)) R where
  toFun A i k :=
    if h : i.val < m ∧ max m n - n ≤ k.val then
      A ⟨i.val, h.1⟩ ⟨max m n - 1 - k.val, by omega⟩
    else 0
  map_add' A B := by
    ext i k
    change (if h : i.val < m ∧ max m n - n ≤ k.val then
        (A + B) ⟨i.val, h.1⟩ ⟨max m n - 1 - k.val, by omega⟩ else 0) =
      (if h : i.val < m ∧ max m n - n ≤ k.val then
        A ⟨i.val, h.1⟩ ⟨max m n - 1 - k.val, by omega⟩ else 0) +
      (if h : i.val < m ∧ max m n - n ≤ k.val then
        B ⟨i.val, h.1⟩ ⟨max m n - 1 - k.val, by omega⟩ else 0)
    split_ifs <;> simp
  map_smul' c A := by
    ext i k
    change (if h : i.val < m ∧ max m n - n ≤ k.val then
        (c • A) ⟨i.val, h.1⟩ ⟨max m n - 1 - k.val, by omega⟩ else 0) =
      c * (if h : i.val < m ∧ max m n - n ≤ k.val then
        A ⟨i.val, h.1⟩ ⟨max m n - 1 - k.val, by omega⟩ else 0)
    split_ifs <;> simp

/-- Entry evaluation of `embedToSquare`. -/
lemma embedToSquare_apply {R : Type*} [Semiring R] (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) R) (i k : Fin (max m n)) :
    embedToSquare R m n A i k =
      if h : i.val < m ∧ max m n - n ≤ k.val then
        A ⟨i.val, h.1⟩ ⟨max m n - 1 - k.val, by omega⟩
      else 0 := by rfl

/-- `embedToSquare` is injective. -/
theorem embedToSquare_injective (R : Type*) [Semiring R] (m n : ℕ) :
    Function.Injective (embedToSquare R m n) := by
  intro A B hAB
  ext i j
  have h := congr_fun (congr_fun hAB ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩)
    ⟨max m n - 1 - j.val, by omega⟩
  have hcond : i.val < m ∧ max m n - n ≤ max m n - 1 - j.val := ⟨i.isLt, by omega⟩
  simp only [embedToSquare_apply, hcond, and_self, ↓reduceDIte] at h
  have hj : (⟨max m n - 1 - (max m n - 1 - j.val), by omega⟩ : Fin n) = j :=
    Fin.ext (by dsimp; omega)
  simpa [hj] using h

private lemma finrank_map_of_inj {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {f : V →ₗ[F] W} (hf : Function.Injective f) (S : Submodule F V) :
    Module.finrank F (S.map f) = Module.finrank F S :=
  (Submodule.equivMapOfInjective f hf S).symm.finrank_eq

/-- `embedToSquare` preserves matrix rank over any field. -/
theorem rank_embedToSquare {F : Type*} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    (embedToSquare F m n A).rank = A.rank := by
  let eRow : (Fin m → F) →ₗ[F] (Fin (max m n) → F) :=
    { toFun := fun v i ↦ if h : i.val < m then v ⟨i.val, h⟩ else 0
      map_add' := fun u v ↦ by ext i; by_cases h : i.val < m <;> simp [h]
      map_smul' := fun c v ↦ by ext i; by_cases h : i.val < m <;> simp [h] }
  have heRow_inj : Function.Injective eRow := by
    intro u v huv; ext i
    have h := congr_fun huv ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩
    simpa [eRow, i.isLt] using h
  have hsum_restrict : ∀ (i : Fin (max m n)) (x : Fin (max m n) → F),
      ∑ k : Fin (max m n), embedToSquare F m n A i k * x k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (max m n) ↦ max m n - n ≤ k.val),
          embedToSquare F m n A i k * x k := fun i x ↦ by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hnot : ¬ (max m n - n ≤ k.val) := fun h ↦
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [embedToSquare_apply, hnot]
  have hrange : LinearMap.range (Matrix.mulVecLin (embedToSquare F m n A)) =
      (LinearMap.range (Matrix.mulVecLin A)).map eRow := by
    ext w
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      let y : Fin n → F := fun j ↦ x ⟨max m n - 1 - j.val, by omega⟩
      refine ⟨A.mulVec y, ⟨y, rfl⟩, ?_⟩
      ext i
      simp only [eRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct]
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceDIte]
        rw [hsum_restrict]
        symm
        refine Finset.sum_bij (fun k hk ↦ ⟨max m n - 1 - k.val, by
            have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hv := congrArg Fin.val heq; dsimp at hv
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨max m n - 1 - j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
        · intro k hk
          have hk' : max m n - n ≤ k.val := (Finset.mem_filter.mp hk).2
          simp only [embedToSquare_apply, hi, hk', and_self, ↓reduceDIte, y]
          have hkeq : (⟨max m n - 1 - (max m n - 1 - k.val), by omega⟩ : Fin (max m n)) = k :=
            Fin.ext (by dsimp; omega)
          simp [hkeq]
      · simp only [hi, ↓reduceDIte]
        symm; exact Finset.sum_eq_zero fun k _ ↦ by simp [embedToSquare_apply, hi]
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      let x : Fin (max m n) → F := fun k ↦
        if h : max m n - n ≤ k.val then y ⟨max m n - 1 - k.val, by omega⟩ else 0
      refine ⟨x, ?_⟩
      ext i
      simp only [eRow, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct]
      by_cases hi : i.val < m
      · simp only [hi, ↓reduceDIte]
        rw [hsum_restrict]
        refine Finset.sum_bij (fun k hk ↦ ⟨max m n - 1 - k.val, by
            have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hv := congrArg Fin.val heq; dsimp at hv
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨max m n - 1 - j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
        · intro k hk
          have hk' : max m n - n ≤ k.val := (Finset.mem_filter.mp hk).2
          simp only [embedToSquare_apply, hi, hk', and_self, ↓reduceDIte, x]
      · simp only [hi, ↓reduceDIte]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [embedToSquare_apply, hi]
  rw [Matrix.rank, Matrix.rank, hrange, finrank_map_of_inj heRow_inj]

/-- `embedToSquare` maps `D.matrixSpace R` precisely onto `D.toSquare.matrixSpace R`. -/
theorem map_matrixSpace_embedToSquare (R : Type*) [Semiring R] {m n : ℕ}
    (D : RectFerrersDiagram m n) :
    (D.matrixSpace R).map (embedToSquare R m n) = D.toSquare.matrixSpace R := by
  ext B
  simp only [Submodule.mem_map, mem_matrixSpace_iff, RankMetric.FerrersDiagram.mem_matrixSpace_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩ i k hik
    rw [embedToSquare_apply]
    split_ifs with h
    · exact hA _ _ fun hmem ↦ hik ((mem_cells_toSquare D i k).mpr ⟨h.1, h.2, hmem⟩)
    · rfl
  · intro hB
    let A : Matrix (Fin m) (Fin n) R :=
      Matrix.of fun i j ↦ B ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩
        ⟨max m n - 1 - j.val, by omega⟩
    refine ⟨A, ?_, ?_⟩
    · intro i j hij
      apply hB
      intro hmem
      rcases (mem_cells_toSquare D _ _).mp hmem with ⟨_, _, hcell⟩
      apply hij
      convert hcell using 2
      ext; dsimp; omega
    · ext i k
      rw [embedToSquare_apply]
      split_ifs with h
      · simp only [A, Matrix.of_apply]
        congr 1; ext; dsimp; omega
      · symm
        apply hB
        intro hmem
        rcases (mem_cells_toSquare D i k).mp hmem with ⟨h1, h2, _⟩
        exact h ⟨h1, h2⟩

end RectFerrersDiagram

/-! ### 3. Rectangular Ferrers-Diagram Codes and Optimal Dimension `\kappa_F` -/

/-- A linear `[D, k, d]` Ferrers-diagram rank-metric code over a field `F`: a `k`-dimensional
subspace of `D.matrixSpace F` whose nonzero matrices all have rank at least `d`. -/
def IsRectFerrersCode (F : Type*) [Field F] {m n : ℕ} (D : RectFerrersDiagram m n) (k d : ℕ)
    (C : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  C ≤ D.matrixSpace F ∧ Module.finrank F C = k ∧ ∀ A ∈ C, A ≠ 0 → d ≤ A.rank

@[simp] lemma isRectFerrersCode_iff {F : Type*} [Field F] {m n : ℕ}
    {D : RectFerrersDiagram m n} {k d : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsRectFerrersCode F D k d C ↔
      C ≤ D.matrixSpace F ∧ Module.finrank F C = k ∧ ∀ A ∈ C, A ≠ 0 → d ≤ A.rank := by rfl

/-- A Maximum Ferrers Diagram (MFD) code for `(D, d)` over `F`: a `[D, \nu_{\min}(D, d), d]`
code. -/
def IsRectMFDCode (F : Type*) [Field F] {m n : ℕ} (D : RectFerrersDiagram m n) (d : ℕ)
    (C : Submodule F (Matrix (Fin m) (Fin n) F)) : Prop :=
  IsRectFerrersCode F D (D.nuMin d) d C

@[simp] lemma isRectMFDCode_iff {F : Type*} [Field F] {m n : ℕ}
    {D : RectFerrersDiagram m n} {d : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)} :
    IsRectMFDCode F D d C ↔ IsRectFerrersCode F D (D.nuMin d) d C := by rfl

/-- The Etzion--Silberstein Singleton-like bound for rectangular Ferrers diagrams, derived via
the canonical bridge to `RankMetric.FerrersDiagram`. -/
theorem finrank_le_nuMin_rect {F : Type*} [Field F] {m n : ℕ} (D : RectFerrersDiagram m n)
    {d : ℕ} (hd : 1 ≤ d) {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : C ≤ D.matrixSpace F) (hrank : ∀ A ∈ C, A ≠ 0 → d ≤ A.rank) :
    Module.finrank F C ≤ D.nuMin d := by
  let C' := C.map (RectFerrersDiagram.embedToSquare F m n)
  have hsub : C' ≤ D.toSquare.matrixSpace F := by
    rw [← RectFerrersDiagram.map_matrixSpace_embedToSquare F D]
    exact Submodule.map_mono hC
  have hrank' : ∀ B ∈ C', B ≠ 0 → d ≤ B.rank := by
    rintro _ ⟨A, hA, rfl⟩ hne
    rw [RectFerrersDiagram.rank_embedToSquare]
    exact hrank A hA fun h0 ↦ hne (by simp [h0])
  have hle := RankMetric.finrank_le_nuMin D.toSquare hd hsub hrank'
  have hdim : Module.finrank F C' = Module.finrank F C :=
    (Submodule.equivMapOfInjective (RectFerrersDiagram.embedToSquare F m n)
      (RectFerrersDiagram.embedToSquare_injective F m n) C).symm.finrank_eq
  rw [hdim, RectFerrersDiagram.nuMin_toSquare] at hle
  exact hle

/-- Equivalence between rectangular MFD codes on `D` and `RankMetric.EtzionSilbersteinConjectureFor`
on `D.toSquare`. -/
theorem etzionSilbersteinConjectureFor_toSquare_iff {F : Type*} [Field F] {m n : ℕ}
    (D : RectFerrersDiagram m n) {d : ℕ} (hd : 1 ≤ d) :
    RankMetric.EtzionSilbersteinConjectureFor F D.toSquare d ↔
      ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsRectMFDCode F D d C := by
  rw [RankMetric.etzionSilbersteinConjectureFor_iff]
  have hinj := RectFerrersDiagram.embedToSquare_injective F m n
  constructor
  · rintro ⟨C', hC'⟩
    rw [RankMetric.isMFDCode_iff_rank_ge hd] at hC'
    rcases hC' with ⟨hsub, hdim, hrank⟩
    let C := C'.comap (RectFerrersDiagram.embedToSquare F m n)
    have hmap : C.map (RectFerrersDiagram.embedToSquare F m n) = C' := by
      rw [Submodule.map_comap_eq]
      refine inf_eq_right.mpr (hsub.trans ?_)
      rw [← RectFerrersDiagram.map_matrixSpace_embedToSquare F D]
      rintro _ ⟨A, _, rfl⟩; exact ⟨A, rfl⟩
    refine ⟨C, ?_, ?_, ?_⟩
    · intro A hA
      have hmem : RectFerrersDiagram.embedToSquare F m n A ∈ D.toSquare.matrixSpace F := hsub hA
      rw [← RectFerrersDiagram.map_matrixSpace_embedToSquare F D] at hmem
      rcases hmem with ⟨A₀, hA₀, heq⟩
      rwa [← hinj heq]
    · have hfd : Module.finrank F (C.map (RectFerrersDiagram.embedToSquare F m n)) =
          Module.finrank F C :=
        (Submodule.equivMapOfInjective _ hinj C).symm.finrank_eq
      rw [← hfd, hmap, hdim, RectFerrersDiagram.nuMin_toSquare]
    · intro A hA hA0
      rw [← RectFerrersDiagram.rank_embedToSquare]
      exact hrank _ hA fun h0 ↦ hA0 (hinj (by simpa using h0))
  · rintro ⟨C, hsub, hdim, hrank⟩
    refine ⟨C.map (RectFerrersDiagram.embedToSquare F m n), ?_⟩
    rw [RankMetric.isMFDCode_iff_rank_ge hd]
    refine ⟨?_, ?_, ?_⟩
    · rw [← RectFerrersDiagram.map_matrixSpace_embedToSquare F D]
      exact Submodule.map_mono hsub
    · rw [(Submodule.equivMapOfInjective _ hinj C).symm.finrank_eq, hdim,
        RectFerrersDiagram.nuMin_toSquare]
    · rintro _ ⟨A, hA, rfl⟩ hne
      rw [RectFerrersDiagram.rank_embedToSquare]
      exact hrank A hA fun h0 ↦ hne (by simp [h0])

/-- The maximum dimension `\kappa_F(D, d)` of an `F`-linear Ferrers-diagram code supported on `D`
with minimum nonzero rank at least `d`. -/
noncomputable def kappa (F : Type*) [Field F] {m n : ℕ} (D : RectFerrersDiagram m n) (d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsRectFerrersCode F D k d C}

/-- The set of achievable dimensions of `[D, k, d]` codes is bounded above by `m * n`. -/
lemma bddAbove_achievable_dims (F : Type*) [Field F] {m n : ℕ} (D : RectFerrersDiagram m n)
    (d : ℕ) :
    BddAbove {k : ℕ | ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsRectFerrersCode F D k d C} :=
  ⟨m * n, by
    rintro k ⟨C, _, rfl, _⟩
    calc Module.finrank F C ≤ Module.finrank F (Matrix (Fin m) (Fin n) F) :=
          Submodule.finrank_le C
      _ = m * n := by simp [Module.finrank_matrix]⟩

/-- The zero code `⊥` witnesses `0` as an achievable dimension. -/
lemma zero_mem_achievable_dims (F : Type*) [Field F] {m n : ℕ} (D : RectFerrersDiagram m n)
    (d : ℕ) :
    0 ∈ {k : ℕ | ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsRectFerrersCode F D k d C} :=
  ⟨⊥, bot_le, finrank_bot F _, fun _ hA h0 ↦ (h0 ((Submodule.mem_bot F).mp hA)).elim⟩

/-- Any `[D, k, d]` code has `k ≤ kappa F D d`. -/
theorem le_kappa_of_isRectFerrersCode {F : Type*} [Field F] {m n : ℕ}
    {D : RectFerrersDiagram m n} {k d : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : IsRectFerrersCode F D k d C) :
    k ≤ kappa F D d :=
  le_csSup (bddAbove_achievable_dims F D d) ⟨C, hC⟩

/-- If every `[D, k, d]` code has `k ≤ b`, then `kappa F D d ≤ b`. -/
theorem kappa_le_of_forall {F : Type*} [Field F] {m n : ℕ} {D : RectFerrersDiagram m n} {d b : ℕ}
    (hb : ∀ C : Submodule F (Matrix (Fin m) (Fin n) F),
      C ≤ D.matrixSpace F → (∀ A ∈ C, A ≠ 0 → d ≤ A.rank) → Module.finrank F C ≤ b) :
    kappa F D d ≤ b := by
  refine csSup_le ⟨0, zero_mem_achievable_dims F D d⟩ ?_
  rintro k ⟨C, hsub, rfl, hrank⟩
  exact hb C hsub hrank

/-- There exists an optimal `[D, kappa F D d, d]` code attaining `kappa F D d`. -/
theorem exists_isRectFerrersCode_kappa (F : Type*) [Field F] {m n : ℕ}
    (D : RectFerrersDiagram m n) (d : ℕ) :
    ∃ C : Submodule F (Matrix (Fin m) (Fin n) F), IsRectFerrersCode F D (kappa F D d) d C :=
  Nat.sSup_mem ⟨0, zero_mem_achievable_dims F D d⟩ (bddAbove_achievable_dims F D d)

/-- `kappa F D d ≤ D.nuMin d` for `d ≥ 1`. -/
theorem kappa_le_nuMin (F : Type*) [Field F] {m n : ℕ} (D : RectFerrersDiagram m n)
    {d : ℕ} (hd : 1 ≤ d) :
    kappa F D d ≤ D.nuMin d :=
  kappa_le_of_forall fun _ hsub hrank ↦ finrank_le_nuMin_rect D hd hsub hrank

/-- Matrix transposition as a linear equivalence. -/
def transposeLinearEquiv (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] Matrix (Fin n) (Fin m) R where
  toFun A := Aᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _
  invFun B := Bᵀ
  left_inv _ := Matrix.transpose_transpose _
  right_inv _ := Matrix.transpose_transpose _

@[simp] lemma transposeLinearEquiv_apply {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : transposeLinearEquiv R m n A = Aᵀ := by rfl

@[simp] lemma transposeLinearEquiv_symm_apply {R : Type*} [Semiring R] {m n : ℕ}
    (B : Matrix (Fin n) (Fin m) R) : (transposeLinearEquiv R m n).symm B = Bᵀ := by rfl

/-- Transposition sends `[D, k, d]` codes to `[D.transpose, k, d]` codes. -/
theorem isRectFerrersCode_transpose_map {F : Type*} [Field F] {m n : ℕ}
    {D : RectFerrersDiagram m n} {k d : ℕ} {C : Submodule F (Matrix (Fin m) (Fin n) F)}
    (hC : IsRectFerrersCode F D k d C) :
    IsRectFerrersCode F D.transpose k d (C.map (transposeLinearEquiv F m n).toLinearMap) := by
  refine ⟨?_, by rw [LinearEquiv.finrank_map_eq, hC.2.1], ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ i j hij
    exact hC.1 hA j i fun hmem ↦ hij ((RectFerrersDiagram.mem_transpose D i j).mpr hmem)
  · rintro _ ⟨A, hA, rfl⟩ hne
    change d ≤ Aᵀ.rank
    rw [Matrix.rank_transpose]
    exact hC.2.2 A hA fun h0 ↦ hne (by simp [h0])

/-- Transposition preserves optimal code dimension `\kappa_F`. -/
theorem kappa_transpose (F : Type*) [Field F] {m n : ℕ} (D : RectFerrersDiagram m n) (d : ℕ) :
    kappa F D.transpose d = kappa F D d := by
  apply le_antisymm
  · obtain ⟨C, hC⟩ := exists_isRectFerrersCode_kappa F D.transpose d
    have hC' := isRectFerrersCode_transpose_map hC
    rw [RectFerrersDiagram.transpose_transpose] at hC'
    exact le_kappa_of_isRectFerrersCode hC'
  · obtain ⟨C, hC⟩ := exists_isRectFerrersCode_kappa F D d
    exact le_kappa_of_isRectFerrersCode (isRectFerrersCode_transpose_map hC)

/-! ### 4. Concrete Diagrams `\mathcal{E}`, `F_6`, `E_4`, and `E_5` -/

/-- Column heights `(5, 5, 5, 5, 1, 1)` of the `5 × 6` Ferrers diagram `\mathcal{E}`. -/
def heightsE : Fin 6 → ℕ := ![5, 5, 5, 5, 1, 1]

/-- Unfolding characterization of `heightsE`. -/
lemma heightsE_def : heightsE = ![5, 5, 5, 5, 1, 1] := by rfl

@[simp] lemma heightsE_apply (j : Fin 6) : heightsE j = (![5, 5, 5, 5, 1, 1] : Fin 6 → ℕ) j := by
  rfl

lemma heightsE_antitone : Antitone heightsE := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [heightsE]

/-- The `5 × 6` Ferrers diagram `\mathcal{E}` with column heights `(5, 5, 5, 5, 1, 1)`. -/
def diagramE : RectFerrersDiagram 5 6 :=
  RectFerrersDiagram.ofColHeight heightsE heightsE_antitone

/-- Column heights of `diagramE`. -/
@[simp] lemma colHeight_diagramE (j : Fin 6) :
    diagramE.colHeight j = (![5, 5, 5, 5, 1, 1] : Fin 6 → ℕ) j := by
  refine RectFerrersDiagram.colHeight_ofColHeight heightsE heightsE_antitone ?_ j
  intro k; fin_cases k <;> decide

/-- The three Singleton deletion counts for `(\mathcal{E}, 3)` all equal `12`. -/
theorem nuAt_diagramE (j : ℕ) (hj : j < 3) : diagramE.nuAt 3 j = 12 := by
  interval_cases j <;>
    simp [RectFerrersDiagram.nuAt_def, Fin.sum_univ_six, Finset.sum_filter]

/-- The Etzion--Silberstein bound for `(\mathcal{E}, 3)` is `12`. -/
theorem nuMin_diagramE : diagramE.nuMin 3 = 12 := by
  apply le_antisymm
  · exact (RectFerrersDiagram.nuMin_le_nuAt diagramE (j := 0) (by omega)).trans_eq
      (nuAt_diagramE 0 (by omega))
  · rw [RectFerrersDiagram.le_nuMin_iff diagramE (by omega)]
    intro j hj; rw [nuAt_diagramE j hj]

/-- The transposed `6 × 5` diagram `F_6 = \mathcal{E}^\top` with column heights `(6,4,4,4,4)`. -/
def diagramF6 : RectFerrersDiagram 6 5 := diagramE.transpose

/-- Unfolding characterization of `diagramF6`. -/
lemma diagramF6_def : diagramF6 = diagramE.transpose := by rfl

/-- Column heights of `F_6` are `(6, 4, 4, 4, 4)`. -/
@[simp] theorem colHeight_diagramF6 (j : Fin 5) :
    diagramF6.colHeight j = (![6, 4, 4, 4, 4] : Fin 5 → ℕ) j := by
  fin_cases j <;> decide

/-- The `3 × 4` diagram `E_4 = (3, 3, 1, 1)`. -/
def diagramE4 : RectFerrersDiagram 3 4 :=
  RectFerrersDiagram.ofColHeight ![3, 3, 1, 1] (by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)

/-- Column heights of `diagramE4`. -/
@[simp] lemma colHeight_diagramE4 (j : Fin 4) :
    diagramE4.colHeight j = (![3, 3, 1, 1] : Fin 4 → ℕ) j := by
  refine RectFerrersDiagram.colHeight_ofColHeight ![3, 3, 1, 1] _ ?_ j
  intro k; fin_cases k <;> decide

/-- The Etzion--Silberstein bound for `(E_4, 3)` is `2`. -/
theorem nuMin_diagramE4 : diagramE4.nuMin 3 = 2 := by
  have h0 : diagramE4.nuAt 3 0 = 2 := by decide
  have h1 : diagramE4.nuAt 3 1 = 2 := by decide
  have h2 : diagramE4.nuAt 3 2 = 2 := by decide
  apply le_antisymm
  · exact (RectFerrersDiagram.nuMin_le_nuAt diagramE4 (j := 0) (by omega)).trans_eq h0
  · rw [RectFerrersDiagram.le_nuMin_iff diagramE4 (by omega)]
    intro j hj; interval_cases j <;> omega

/-- The `4 × 5` diagram `E_5 = (4, 4, 4, 1, 1)`. -/
def diagramE5 : RectFerrersDiagram 4 5 :=
  RectFerrersDiagram.ofColHeight ![4, 4, 4, 1, 1] (by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)

/-- Column heights of `diagramE5`. -/
@[simp] lemma colHeight_diagramE5 (j : Fin 5) :
    diagramE5.colHeight j = (![4, 4, 4, 1, 1] : Fin 5 → ℕ) j := by
  refine RectFerrersDiagram.colHeight_ofColHeight ![4, 4, 4, 1, 1] _ ?_ j
  intro k; fin_cases k <;> decide

/-- The Etzion--Silberstein bound for `(E_5, 3)` is `6`. -/
theorem nuMin_diagramE5 : diagramE5.nuMin 3 = 6 := by
  have h0 : diagramE5.nuAt 3 0 = 6 := by decide
  have h1 : diagramE5.nuAt 3 1 = 6 := by decide
  have h2 : diagramE5.nuAt 3 2 = 6 := by decide
  apply le_antisymm
  · exact (RectFerrersDiagram.nuMin_le_nuAt diagramE5 (j := 0) (by omega)).trans_eq h0
  · rw [RectFerrersDiagram.le_nuMin_iff diagramE5 (by omega)]
    intro j hj; interval_cases j <;> omega

/-! ### 5. Kernel-Lift Formulation, Left--Right Equivalence, and the Three Spread Classes -/

/-- The row space of a matrix `M : Matrix (Fin m) (Fin n) F`, i.e., the span of its rows in
`Fin n → F`. -/
def rowSpace {F : Type*} [Field F] {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) :
    Submodule F (Fin n → F) :=
  Submodule.span F (Set.range M)

/-- Unfolding characterization of `rowSpace`. -/
lemma rowSpace_def {F : Type*} [Field F] {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) :
    rowSpace M = Submodule.span F (Set.range M) := by rfl

/-- A binary `[4 × 4, 12, 2]` MRD code: a 12-dimensional subspace of
`Matrix (Fin 4) (Fin 4) (ZMod 2)` whose nonzero matrices all have rank at least `2`. -/
def IsBinaryMRD12 (U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) : Prop :=
  Module.finrank (ZMod 2) U = 12 ∧ ∀ M ∈ U, M ≠ 0 → 2 ≤ M.rank

@[simp] lemma isBinaryMRD12_iff (U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) :
    IsBinaryMRD12 U ↔ Module.finrank (ZMod 2) U = 12 ∧ ∀ M ∈ U, M ≠ 0 → 2 ≤ M.rank := by rfl

/-- A kernel-lift triple `(U, K, R)` as in Lemma 2: `U` is a binary `[4 × 4, 12, 2]` MRD code,
`K ≤ U` has dimension `10` (codimension `2` in `U`), and `R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2)`
avoids `rowSpace M` for every rank-`2` matrix `M ∈ K`. -/
def IsKernelLiftTriple (U K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)))
    (R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2)) : Prop :=
  IsBinaryMRD12 U ∧ K ≤ U ∧ Module.finrank (ZMod 2) K = 10 ∧
    ∀ M : K, M.1.rank = 2 → R M ∉ rowSpace M.1

@[simp] lemma isKernelLiftTriple_iff
    (U K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)))
    (R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2)) :
    IsKernelLiftTriple U K R ↔
      IsBinaryMRD12 U ∧ K ≤ U ∧ Module.finrank (ZMod 2) K = 10 ∧
        ∀ M : K, M.1.rank = 2 → R M ∉ rowSpace M.1 := by rfl

/-- `U` admits a kernel-lift pair `(K, R)` satisfying the avoidance condition of Lemma 2. -/
def HasKernelLift (U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) : Prop :=
  ∃ (K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)))
    (R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2)), IsKernelLiftTriple U K R

@[simp] lemma hasKernelLift_iff (U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) :
    HasKernelLift U ↔
      ∃ (K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)))
        (R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2)), IsKernelLiftTriple U K R := by rfl

/-- Left--right matrix action `(A, B) ↦ (M ↦ A * M * B)` as a linear equivalence for
`A, B ∈ GL (Fin n) F`. -/
def lrAction {F : Type*} [Field F] {n : ℕ} (A B : Matrix.GeneralLinearGroup (Fin n) F) :
    Matrix (Fin n) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun M := A.1 * M * B.1
  map_add' M₁ M₂ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp
  invFun M := A⁻¹.1 * M * B⁻¹.1
  left_inv M := by
    calc A⁻¹.1 * (A.1 * M * B.1) * B⁻¹.1
        = (A⁻¹.1 * A.1) * M * (B.1 * B⁻¹.1) := by simp [Matrix.mul_assoc]
      _ = M := by simp
  right_inv M := by
    calc A.1 * (A⁻¹.1 * M * B⁻¹.1) * B.1
        = (A.1 * A⁻¹.1) * M * (B⁻¹.1 * B.1) := by simp [Matrix.mul_assoc]
      _ = M := by simp

@[simp] lemma lrAction_apply {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin n) F) (M : Matrix (Fin n) (Fin n) F) :
    lrAction A B M = A.1 * M * B.1 := by rfl

@[simp] lemma lrAction_symm_apply {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin n) F) (M : Matrix (Fin n) (Fin n) F) :
    (lrAction A B).symm M = A⁻¹.1 * M * B⁻¹.1 := by rfl

/-- Left--right equivalence of matrix codes in `Matrix (Fin n) (Fin n) F`. -/
def LREquiv {F : Type*} [Field F] {n : ℕ}
    (S₁ S₂ : Submodule F (Matrix (Fin n) (Fin n) F)) : Prop :=
  ∃ A B : Matrix.GeneralLinearGroup (Fin n) F, S₁.map (lrAction A B).toLinearMap = S₂

@[simp] lemma lrEquiv_iff {F : Type*} [Field F] {n : ℕ}
    (S₁ S₂ : Submodule F (Matrix (Fin n) (Fin n) F)) :
    LREquiv S₁ S₂ ↔
      ∃ A B : Matrix.GeneralLinearGroup (Fin n) F, S₁.map (lrAction A B).toLinearMap = S₂ := by rfl

/-- `LREquiv` is reflexive. -/
lemma lrEquiv_refl {F : Type*} [Field F] {n : ℕ}
    (S : Submodule F (Matrix (Fin n) (Fin n) F)) : LREquiv S S :=
  ⟨1, 1, by ext M; simp⟩

/-- `LREquiv` is symmetric. -/
lemma lrEquiv_symm {F : Type*} [Field F] {n : ℕ}
    {S₁ S₂ : Submodule F (Matrix (Fin n) (Fin n) F)} (h : LREquiv S₁ S₂) : LREquiv S₂ S₁ := by
  rcases h with ⟨A, B, rfl⟩
  refine ⟨A⁻¹, B⁻¹, ?_⟩
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, lrAction_apply]
  constructor
  · rintro ⟨_, ⟨N, hN, rfl⟩, rfl⟩
    have : A⁻¹.1 * (A.1 * N * B.1) * B⁻¹.1 = N := by
      calc A⁻¹.1 * (A.1 * N * B.1) * B⁻¹.1
          = (A⁻¹.1 * A.1) * N * (B.1 * B⁻¹.1) := by simp [Matrix.mul_assoc]
        _ = N := by simp
    rwa [this]
  · intro hM
    refine ⟨A.1 * M * B.1, ⟨M, hM, rfl⟩, ?_⟩
    calc A⁻¹.1 * (A.1 * M * B.1) * B⁻¹.1
        = (A⁻¹.1 * A.1) * M * (B.1 * B⁻¹.1) := by simp [Matrix.mul_assoc]
      _ = M := by simp

/-- `LREquiv` is transitive. -/
lemma lrEquiv_trans {F : Type*} [Field F] {n : ℕ}
    {S₁ S₂ S₃ : Submodule F (Matrix (Fin n) (Fin n) F)}
    (h₁₂ : LREquiv S₁ S₂) (h₂₃ : LREquiv S₂ S₃) : LREquiv S₁ S₃ := by
  rcases h₁₂ with ⟨A₁, B₁, rfl⟩
  rcases h₂₃ with ⟨A₂, B₂, rfl⟩
  refine ⟨A₂ * A₁, B₁ * B₂, ?_⟩
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, lrAction_apply, Units.val_mul]
  constructor
  · rintro ⟨N, hN, rfl⟩
    refine ⟨A₁.1 * N * B₁.1, ⟨N, hN, rfl⟩, ?_⟩
    simp [Matrix.mul_assoc]
  · rintro ⟨_, ⟨N, hN, rfl⟩, rfl⟩
    exact ⟨N, hN, by simp [Matrix.mul_assoc]⟩

/-- A binary `[4 × 4, 4, 4]` spread code: a 4-dimensional subspace of
`Matrix (Fin 4) (Fin 4) (ZMod 2)` in which every nonzero matrix is invertible. -/
def IsSpreadCode4 (S : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) : Prop :=
  Module.finrank (ZMod 2) S = 4 ∧ ∀ A ∈ S, A ≠ 0 → IsUnit A.det

@[simp] lemma isSpreadCode4_iff (S : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) :
    IsSpreadCode4 S ↔ Module.finrank (ZMod 2) S = 4 ∧ ∀ A ∈ S, A ≠ 0 → IsUnit A.det := by rfl

/-- Decode a 16-bit integer into a `4 × 4` binary matrix where bit `4 * i + j` is entry `(i, j)`. -/
def matOfUInt16 (w : UInt16) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ if (w.toNat >>> (4 * i.val + j.val)) &&& 1 = 1 then 1 else 0

/-- Entry evaluation of `matOfUInt16`. -/
lemma matOfUInt16_apply (w : UInt16) (i j : Fin 4) :
    matOfUInt16 w i j = if (w.toNat >>> (4 * i.val + j.val)) &&& 1 = 1 then 1 else 0 := by rfl

/-- Encode a `4 × 4` binary matrix into a 16-bit integer (inverse to `matOfUInt16`). -/
def uint16OfMat (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : UInt16 :=
  UInt16.ofNat (∑ i : Fin 4, ∑ j : Fin 4, (M i j).val * 2 ^ (4 * i.val + j.val))

/-- `matOfUInt16` maps `0` to `0`. -/
@[simp] lemma matOfUInt16_zero : matOfUInt16 0 = 0 := by
  ext i j; simp [matOfUInt16_apply]

/-- `matOfUInt16` converts bitwise XOR to matrix addition over `ZMod 2`. -/
theorem matOfUInt16_xor (a b : UInt16) :
    matOfUInt16 (a ^^^ b) = matOfUInt16 a + matOfUInt16 b := by
  ext i j
  simp only [matOfUInt16_apply, Matrix.add_apply, UInt16.toNat_xor]
  have hbit : ((a.toNat ^^^ b.toNat) >>> (4 * i.val + j.val)) &&& 1 =
      (((a.toNat >>> (4 * i.val + j.val)) &&& 1) ^^^
        ((b.toNat >>> (4 * i.val + j.val)) &&& 1)) := by
    rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]
  rw [hbit]
  have ha : (a.toNat >>> (4 * i.val + j.val)) &&& 1 < 2 := by
    have := Nat.and_le_right (n := a.toNat >>> (4 * i.val + j.val)) (m := 1); omega
  have hb : (b.toNat >>> (4 * i.val + j.val)) &&& 1 < 2 := by
    have := Nat.and_le_right (n := b.toNat >>> (4 * i.val + j.val)) (m := 1); omega
  interval_cases ((a.toNat >>> (4 * i.val + j.val)) &&& 1) <;>
    interval_cases ((b.toNat >>> (4 * i.val + j.val)) &&& 1) <;> decide

/-- `matOfUInt16` is injective. -/
theorem matOfUInt16_injective : Function.Injective matOfUInt16 := by
  intro a b hab
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · let i : Fin 4 := ⟨k / 4, by omega⟩
    let j : Fin 4 := ⟨k % 4, by omega⟩
    have h4 : 4 * i.val + j.val = k := by dsimp [i, j]; omega
    have hij := congr_fun (congr_fun hab i) j
    simp only [matOfUInt16_apply, h4] at hij
    have hEq : ((a.toNat >>> k) &&& 1 = 1) ↔ ((b.toNat >>> k) &&& 1 = 1) := by
      by_cases ha : (a.toNat >>> k) &&& 1 = 1 <;>
        by_cases hb : (b.toNat >>> k) &&& 1 = 1 <;> simp_all
    have htb : ∀ n : ℕ, n.testBit k = decide ((n >>> k) &&& 1 = 1) := fun n ↦ by
      rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
      have hm : (n >>> k) % 2 < 2 := Nat.mod_lt _ (by omega)
      interval_cases ((n >>> k) % 2) <;> decide
    rw [htb a.toNat, htb b.toNat, decide_eq_decide]
    exact hEq
  · have ha : a.toNat < 2 ^ k :=
      lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))
    have hb : b.toNat < 2 ^ k :=
      lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

private lemma sum_two_pow_range_lt (k : ℕ) : ∑ r ∈ Finset.range k, 2 ^ r < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- `matOfUInt16` is right-inverse to `uint16OfMat`. -/
@[simp] theorem matOfUInt16_uint16OfMat (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    matOfUInt16 (uint16OfMat M) = M := by
  let S : ℕ := ∑ i : Fin 4, ∑ j : Fin 4, (M i j).val * 2 ^ (4 * i.val + j.val)
  have hS_lt : S < 2 ^ 16 := by
    calc S ≤ ∑ i : Fin 4, ∑ j : Fin 4, 2 ^ (4 * i.val + j.val) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hlt : (M i j).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt (M i j))
            simpa using Nat.mul_le_mul_right (2 ^ (4 * i.val + j.val)) hlt
      _ < 2 ^ 16 := by decide
  have htoNat : (uint16OfMat M).toNat = S := by
    change S % 2 ^ 16 = S
    exact Nat.mod_eq_of_lt hS_lt
  ext i j
  rw [matOfUInt16_apply, htoNat, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  let k := 4 * i.val + j.val
  have hsplit : S = (M i j).val * 2 ^ k +
      ∑ p ∈ Finset.univ.erase (i, j), (M p.1 p.2).val * 2 ^ (4 * p.1.val + p.2.val) := by
    have : S = ∑ p : Fin 4 × Fin 4, (M p.1 p.2).val * 2 ^ (4 * p.1.val + p.2.val) := by
      simp [S, Fintype.sum_prod_type]
    rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j))]
  let Rlo := ∑ p ∈ (Finset.univ.erase (i, j)).filter (fun p : Fin 4 × Fin 4 ↦
      4 * p.1.val + p.2.val < k), (M p.1 p.2).val * 2 ^ (4 * p.1.val + p.2.val)
  let Rhi := ∑ p ∈ (Finset.univ.erase (i, j)).filter (fun p : Fin 4 × Fin 4 ↦
      k < 4 * p.1.val + p.2.val),
      (M p.1 p.2).val * 2 ^ (4 * p.1.val + p.2.val - k)
  have hdecomp : S = Rlo + 2 ^ k * ((M i j).val + Rhi) := by
    rw [hsplit]
    have hdisj : Disjoint
        ((Finset.univ.erase (i, j)).filter (fun p : Fin 4 × Fin 4 ↦ 4 * p.1.val + p.2.val < k))
        ((Finset.univ.erase (i, j)).filter
          (fun p : Fin 4 × Fin 4 ↦ k < 4 * p.1.val + p.2.val)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : Finset.univ.erase (i, j) =
        ((Finset.univ.erase (i, j)).filter (fun p : Fin 4 × Fin 4 ↦ 4 * p.1.val + p.2.val < k)) ∪
        ((Finset.univ.erase (i, j)).filter
          (fun p : Fin 4 × Fin 4 ↦ k < 4 * p.1.val + p.2.val)) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hne
        by_cases hlt : 4 * p.1.val + p.2.val < k
        · exact Or.inl ⟨hne, hlt⟩
        · refine Or.inr ⟨hne, ?_⟩
          have hneq : 4 * p.1.val + p.2.val ≠ k := by
            intro heq; apply hne
            have hp1 : p.1.val = i.val := by omega
            have hp2 : p.2.val = j.val := by omega
            exact Prod.ext (Fin.ext hp1) (Fin.ext hp2)
          omega
      · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
    have hpart :
        ∑ p ∈ Finset.univ.erase (i, j), (M p.1 p.2).val * 2 ^ (4 * p.1.val + p.2.val) =
          Rlo + 2 ^ k * Rhi := by
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hgt : k < 4 * p.1.val + p.2.val := (Finset.mem_filter.mp hp).2
      calc (M p.1 p.2).val * 2 ^ (4 * p.1.val + p.2.val)
          = (M p.1 p.2).val * (2 ^ k * 2 ^ (4 * p.1.val + p.2.val - k)) := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        _ = 2 ^ k * ((M p.1 p.2).val * 2 ^ (4 * p.1.val + p.2.val - k)) := by ring
    rw [hpart]; ring
  have hRlo : Rlo < 2 ^ k := by
    calc Rlo ≤ ∑ p ∈ (Finset.univ.erase (i, j)).filter (fun p : Fin 4 × Fin 4 ↦
            4 * p.1.val + p.2.val < k), 2 ^ (4 * p.1.val + p.2.val) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hlt : (M p.1 p.2).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt (M p.1 p.2))
            simpa using Nat.mul_le_mul_right (2 ^ (4 * p.1.val + p.2.val)) hlt
      _ = ∑ r ∈ Finset.range k, 2 ^ r := by
            refine Finset.sum_bij (fun p _ ↦ 4 * p.1.val + p.2.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            · intro p _ q _ heq
              exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
            · intro r hr
              have hrk : r < k := Finset.mem_range.mp hr
              have hr16 : r < 16 := lt_of_lt_of_le hrk (by omega)
              refine ⟨(⟨r / 4, by omega⟩, ⟨r % 4, by omega⟩), ?_, by dsimp; omega⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
                by dsimp; omega⟩
              intro heq
              have := congrArg (fun p : Fin 4 × Fin 4 ↦ 4 * p.1.val + p.2.val) heq
              dsimp at this; omega
      _ < 2 ^ k := sum_two_pow_range_lt k
  have hdiv : S / 2 ^ k = (M i j).val + Rhi := by
    rw [hdecomp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hRlo, zero_add]
  have heven : 2 ∣ Rhi := by
    refine Finset.dvd_sum fun p hp ↦ ?_
    have hgt : k < 4 * p.1.val + p.2.val := (Finset.mem_filter.mp hp).2
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  have hmod : S / 2 ^ k % 2 = (M i j).val := by
    rcases heven with ⟨q, hq⟩
    rw [hdiv, hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt (M i j))]
  change (if S / 2 ^ k % 2 = 1 then (1 : ZMod 2) else 0) = M i j
  rw [hmod]
  generalize M i j = v
  fin_cases v <;> rfl

/-- `uint16OfMat` is left-inverse to `matOfUInt16`. -/
@[simp] theorem uint16OfMat_matOfUInt16 (w : UInt16) : uint16OfMat (matOfUInt16 w) = w :=
  matOfUInt16_injective (matOfUInt16_uint16OfMat _)

/-- `matOfUInt16` is surjective. -/
theorem matOfUInt16_surjective : Function.Surjective matOfUInt16 :=
  fun M ↦ ⟨uint16OfMat M, matOfUInt16_uint16OfMat M⟩

/-- The basis of the field-class binary `[4 × 4, 4, 4]` spread code (Section 4 table). -/
def spreadFieldBasis : Fin 4 → UInt16 := ![0x829f, 0x41de, 0x29f7, 0x1dea]

/-- Unfolding characterization of `spreadFieldBasis`. -/
lemma spreadFieldBasis_def : spreadFieldBasis = ![0x829f, 0x41de, 0x29f7, 0x1dea] := by rfl

@[simp] lemma spreadFieldBasis_apply (i : Fin 4) :
    spreadFieldBasis i = (![0x829f, 0x41de, 0x29f7, 0x1dea] : Fin 4 → UInt16) i := by rfl

/-- The basis of class II binary `[4 × 4, 4, 4]` spread code (Section 4 table). -/
def spreadIIBasis : Fin 4 → UInt16 := ![0x2ba7, 0x8421, 0xe395, 0x16fb]

/-- Unfolding characterization of `spreadIIBasis`. -/
lemma spreadIIBasis_def : spreadIIBasis = ![0x2ba7, 0x8421, 0xe395, 0x16fb] := by rfl

@[simp] lemma spreadIIBasis_apply (i : Fin 4) :
    spreadIIBasis i = (![0x2ba7, 0x8421, 0xe395, 0x16fb] : Fin 4 → UInt16) i := by rfl

/-- The basis of class III binary `[4 × 4, 4, 4]` spread code (Section 4 table). -/
def spreadIIIBasis : Fin 4 → UInt16 := ![0x263e, 0x53b7, 0x8421, 0x3842]

/-- Unfolding characterization of `spreadIIIBasis`. -/
lemma spreadIIIBasis_def : spreadIIIBasis = ![0x263e, 0x53b7, 0x8421, 0x3842] := by rfl

@[simp] lemma spreadIIIBasis_apply (i : Fin 4) :
    spreadIIIBasis i = (![0x263e, 0x53b7, 0x8421, 0x3842] : Fin 4 → UInt16) i := by rfl

/-- The field-class binary `[4 × 4, 4, 4]` spread code `\mathcal{S}_{\mathrm{field}}`. -/
def spreadField : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range (fun i ↦ matOfUInt16 (spreadFieldBasis i)))

/-- Unfolding characterization of `spreadField`. -/
lemma spreadField_def :
    spreadField = Submodule.span (ZMod 2) (Set.range (fun i ↦ matOfUInt16 (spreadFieldBasis i))) :=
  by rfl

/-- The class II binary `[4 × 4, 4, 4]` spread code `\mathcal{S}_{\mathrm{II}}`. -/
def spreadII : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range (fun i ↦ matOfUInt16 (spreadIIBasis i)))

/-- Unfolding characterization of `spreadII`. -/
lemma spreadII_def :
    spreadII = Submodule.span (ZMod 2) (Set.range (fun i ↦ matOfUInt16 (spreadIIBasis i))) := by
  rfl

/-- The class III binary `[4 × 4, 4, 4]` spread code `\mathcal{S}_{\mathrm{III}}`. -/
def spreadIII : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
  Submodule.span (ZMod 2) (Set.range (fun i ↦ matOfUInt16 (spreadIIIBasis i)))

/-- Unfolding characterization of `spreadIII`. -/
lemma spreadIII_def :
    spreadIII = Submodule.span (ZMod 2) (Set.range (fun i ↦ matOfUInt16 (spreadIIIBasis i))) := by
  rfl

/-- The Delsarte dual `[4 × 4, 12, 2]` MRD code of `spreadField`. -/
def mrdField : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
  RankMetric.delsarteDual spreadField

/-- Unfolding characterization of `mrdField`. -/
lemma mrdField_def : mrdField = RankMetric.delsarteDual spreadField := by rfl

/-- The Delsarte dual `[4 × 4, 12, 2]` MRD code of `spreadII`. -/
def mrdII : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
  RankMetric.delsarteDual spreadII

/-- Unfolding characterization of `mrdII`. -/
lemma mrdII_def : mrdII = RankMetric.delsarteDual spreadII := by rfl

/-- The Delsarte dual `[4 × 4, 12, 2]` MRD code of `spreadIII`. -/
def mrdIII : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
  RankMetric.delsarteDual spreadIII

/-- Unfolding characterization of `mrdIII`. -/
lemma mrdIII_def : mrdIII = RankMetric.delsarteDual spreadIII := by rfl

end Papers.arxiv_2608_08478
