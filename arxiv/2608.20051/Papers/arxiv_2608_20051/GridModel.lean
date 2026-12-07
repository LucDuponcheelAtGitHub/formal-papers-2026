module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Jónás, "A Canonical m-Atomic
   Decomposition of Bipartite Graphs via a Grid Model", arXiv:2608.20051,
   https://arxiv.org/abs/2608.20051. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hall.BipartiteMatching
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Grid Model for Bipartite Graphs: Bricks, Holes, Characteristic, and Auxiliary Bricks

This module develops the foundational grid model of a finite simple bipartite graph in Lean with
standard axioms. Representing a bipartite graph $G$ between column vertices $\mathrm{col}(T)$ and
row vertices $\mathrm{row}(T)$ as a rectangular dot grid $T = \mathrm{row}(T) \times
\mathrm{col}(T)$ places cells $(b, a)$ in correspondence with potential edges $ab$, dot-free
proper sub-bricks (*holes*) in cardinality-preserving bijection with proper independent sets, and
organizes sub-bricks by their characteristic $m = \mathrm{long}(T) - \alpha_p(T)$.

## Main declarations

- `Papers.arxiv_2608_20051.Brick`: nonempty disjoint row and column `Finset`s defining a
  rectangular grid brick, with dimensions `verts`, `vcount`, `imb`, `long`, `small`, orientation
  predicates (`IsBalanced`, `IsVertical`, `IsHorizontal`, `IsVerticallyOriented`), `transpose`,
  sub-brick relations (`IsSubBrick`, `IsProperBrick`), strips (`vstrip`, `hstrip`), and vertex-set
  induced sub-bricks (`Brick.inducedBy`).
- `Papers.arxiv_2608_20051.HasDot`, `Brick.induceGraph`, `brickGraph`, `IsBipartiteBrick`,
  `IsAmbientGraph`, `NoIsolated`, `IsCompleteBipartiteBrick`, `neighborsInRow`, `neighborsInCol`:
  dictionary between grid cells/dots and bipartite `SimpleGraph` structure.
- `Papers.arxiv_2608_20051.OrderedGrid`, `IsIsotope`, `IsVisible`, `IsOriginAligned`,
  `exists_isotope_originAligned`: row/column orderings, isotopes, and permutation of any sub-brick
  to the origin.
- `Papers.arxiv_2608_20051.IsDotFree`, `IsHole`, `IsMaxHole`, `vertAux`, `horizAux`,
  `remoteMate`: dot-free proper sub-bricks, existence and complete-bipartite characterization of
  holes under `NoIsolated`, the four-part partition induced by a proper sub-brick, and preservation
  of `NoIsolated` on the auxiliary bricks of any maximum hole.
- `Papers.arxiv_2608_20051.IsProperIndepSet`, `IsMaxProperIndepSet`, `pisEquivHole`,
  `mpisEquivMaxHole`, `alphaP`, `alphaPGrid`, `alphaPGrid_eq_alphaP`: proper independent sets and
  their exact cardinality-preserving bijections with holes and maximum holes.
- `Papers.arxiv_2608_20051.characteristic`, `deficit`, `IsMExcessive`, `IsExcessive`,
  `IsLiminal`, `IsDeficient`, `characteristic_trichotomy`: the characteristic
  $m = \mathrm{long}(T) - \alpha_p(T)$, deficit $\delta = -m$, and their mutually exclusive
  trichotomy.

## Source correspondence

Corresponds to `GridModelFinal_rev.tex`:
- Section 3 (Definitions 3.1--3.2, lines 262--365): preliminary definitions of proper
  independent sets, characteristic, excess, liminality, deficit, and the grid--graph dictionary.
- Section 5.1 (Definitions 5.1--5.8, Remark 5.9, lines 530--594): bricks, `vcount`, cells and
  dots, isotopes, induced bricks, visible and origin-aligned bricks, strips, proper bricks, and
  holes.
- Section 5.2 (lines 595--610): proper independent sets (PIS / MPIS) and their connection to holes.
- Section 5.4 (Definition 5.12, Proposition 5.13, Corollary 5.14, lines 655--728): sub-brick-induced
  partition (`vertAux`, `horizAux`, `remoteMate`), MPIS--hole correspondence, and
  $\alpha_p(T_0) = \alpha_p(G_0)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20051

section Bricks

variable {V : Type*}

/-- A *brick* on vertex type `V` consists of nonempty, disjoint finite sets of row indices and
column indices, representing the rectangular grid $\mathrm{row}(T) \times \mathrm{col}(T)$. -/
@[ext]
structure Brick (V : Type*) where
  /-- The finite set of row vertices ($B$-side). -/
  row : Finset V
  /-- The finite set of column vertices ($A$-side). -/
  col : Finset V
  /-- Every brick spans at least one row. -/
  row_nonempty : row.Nonempty
  /-- Every brick spans at least one column. -/
  col_nonempty : col.Nonempty
  /-- Column and row vertex sets are disjoint. -/
  disjoint : Disjoint col row

namespace Brick

/-- The combined vertex set $\mathrm{col}(T) \cup \mathrm{row}(T)$ of a brick `T`. -/
noncomputable def verts (T : Brick V) : Finset V := by
  classical
  exact T.col ∪ T.row

/-- Membership in `T.verts` holds iff the vertex belongs to `T.col` or `T.row`. -/
@[simp, grind =] theorem mem_verts {T : Brick V} {v : V} :
    v ∈ T.verts ↔ v ∈ T.col ∨ v ∈ T.row := by
  classical
  change v ∈ T.col ∪ T.row ↔ v ∈ T.col ∨ v ∈ T.row; exact Finset.mem_union

/-- Coercion of `T.verts` to `Set V` is `(T.col : Set V) ∪ (T.row : Set V)`. -/
@[simp] theorem coe_verts (T : Brick V) :
    (T.verts : Set V) = (T.col : Set V) ∪ (T.row : Set V) := by
  ext v; simp [T.mem_verts]

/-- `T.col` is a subset of `T.verts`. -/
theorem col_subset_verts (T : Brick V) : T.col ⊆ T.verts := fun _ hv ↦ T.mem_verts.mpr (Or.inl hv)

/-- `T.row` is a subset of `T.verts`. -/
theorem row_subset_verts (T : Brick V) : T.row ⊆ T.verts := fun _ hv ↦ T.mem_verts.mpr (Or.inr hv)

/-- A column vertex of `T` does not belong to `T.row`. -/
theorem notMem_row_of_mem_col {T : Brick V} {v : V} (hv : v ∈ T.col) : v ∉ T.row :=
  Finset.disjoint_left.mp T.disjoint hv

/-- A row vertex of `T` does not belong to `T.col`. -/
theorem notMem_col_of_mem_row {T : Brick V} {v : V} (hv : v ∈ T.row) : v ∉ T.col :=
  Finset.disjoint_right.mp T.disjoint hv

/-- The total number of rows and columns $\mathrm{vcount}(T) = |\mathrm{row}(T)| +
|\mathrm{col}(T)|$ spanned by a brick `T`. -/
@[expose] def vcount (T : Brick V) : ℕ := T.row.card + T.col.card

/-- Definitional unfolding of `Brick.vcount`. -/
theorem vcount_def (T : Brick V) : T.vcount = T.row.card + T.col.card := rfl

/-- The cardinality of `T.verts` equals `T.col.card + T.row.card`. -/
@[simp] theorem card_verts (T : Brick V) : T.verts.card = T.col.card + T.row.card := by
  classical
  change (T.col ∪ T.row).card = T.col.card + T.row.card
  exact Finset.card_union_of_disjoint T.disjoint

/-- `T.verts.card` agrees with `T.vcount`. -/
theorem card_verts_eq_vcount (T : Brick V) : T.verts.card = T.vcount := by
  rw [T.card_verts, T.vcount_def, Nat.add_comm]

/-- Every brick has positive row count. -/
theorem row_card_pos (T : Brick V) : 0 < T.row.card := T.row_nonempty.card_pos

/-- Every brick has positive column count. -/
theorem col_card_pos (T : Brick V) : 0 < T.col.card := T.col_nonempty.card_pos

/-- Every brick has `2 ≤ T.vcount`. -/
theorem two_le_vcount (T : Brick V) : 2 ≤ T.vcount := by
  have hr := T.row_card_pos; have hc := T.col_card_pos; rw [vcount_def]; omega

/-- The *imbalance* $\mathrm{imb}(T) = ||\mathrm{col}(T)| - |\mathrm{row}(T)||$ of a brick `T`. -/
@[expose] def imb (T : Brick V) : ℕ := Int.natAbs ((T.col.card : ℤ) - (T.row.card : ℤ))

/-- Definitional unfolding of `Brick.imb`. -/
theorem imb_def (T : Brick V) : T.imb = Int.natAbs ((T.col.card : ℤ) - (T.row.card : ℤ)) := rfl

/-- The longer side length $\mathrm{long}(T) = \max(|\mathrm{row}(T)|, |\mathrm{col}(T)|)$. -/
@[expose] def long (T : Brick V) : ℕ := max T.row.card T.col.card

/-- Definitional unfolding of `Brick.long`. -/
theorem long_def (T : Brick V) : T.long = max T.row.card T.col.card := rfl

/-- The shorter side length $\mathrm{small}(T) = \min(|\mathrm{row}(T)|, |\mathrm{col}(T)|)$. -/
@[expose] def small (T : Brick V) : ℕ := min T.row.card T.col.card

/-- Definitional unfolding of `Brick.small`. -/
theorem small_def (T : Brick V) : T.small = min T.row.card T.col.card := rfl

/-- Every brick has `0 < T.small`. -/
theorem small_pos (T : Brick V) : 0 < T.small := lt_min T.row_card_pos T.col_card_pos

/-- Every brick has `0 < T.long`. -/
theorem long_pos (T : Brick V) : 0 < T.long := lt_of_lt_of_le T.small_pos min_le_max

/-- For any brick `T`, `T.small ≤ T.long`. -/
theorem small_le_long (T : Brick V) : T.small ≤ T.long := by
  rw [T.small_def, T.long_def]; exact min_le_max

/-- For any brick `T`, `T.long + T.small = T.vcount`. -/
theorem long_add_small (T : Brick V) : T.long + T.small = T.vcount := by
  rw [T.long_def, T.small_def, T.vcount_def]; omega

/-- For any brick `T`, `T.small + T.imb = T.long`. -/
theorem small_add_imb (T : Brick V) : T.small + T.imb = T.long := by
  rw [T.small_def, T.imb_def, T.long_def]; omega

/-- A brick is *balanced* (square) if it has equally many columns and rows. -/
@[expose] def IsBalanced (T : Brick V) : Prop := T.col.card = T.row.card

/-- A brick is *vertical* if it has strictly fewer columns than rows. -/
@[expose] def IsVertical (T : Brick V) : Prop := T.col.card < T.row.card

/-- A brick is *horizontal* if it has strictly fewer rows than columns. -/
@[expose] def IsHorizontal (T : Brick V) : Prop := T.row.card < T.col.card

/-- A brick is *vertically oriented* if $|\mathrm{col}(T)| \le |\mathrm{row}(T)|$. -/
@[expose] def IsVerticallyOriented (T : Brick V) : Prop := T.col.card ≤ T.row.card

/-- Unfolding of `Brick.IsBalanced`. -/
@[simp, grind =] theorem isBalanced_iff (T : Brick V) : T.IsBalanced ↔ T.col.card = T.row.card :=
  Iff.rfl

/-- Unfolding of `Brick.IsVertical`. -/
@[simp, grind =] theorem isVertical_iff (T : Brick V) : T.IsVertical ↔ T.col.card < T.row.card :=
  Iff.rfl

/-- Unfolding of `Brick.IsHorizontal`. -/
@[simp, grind =] theorem isHorizontal_iff (T : Brick V) :
    T.IsHorizontal ↔ T.row.card < T.col.card := Iff.rfl

/-- Unfolding of `Brick.IsVerticallyOriented`. -/
@[simp, grind =] theorem isVerticallyOriented_iff (T : Brick V) :
    T.IsVerticallyOriented ↔ T.col.card ≤ T.row.card := Iff.rfl

/-- Orientation trichotomy: every brick is vertical, balanced, or horizontal. -/
theorem orientation_trichotomy (T : Brick V) :
    T.IsVertical ∨ T.IsBalanced ∨ T.IsHorizontal := by
  simp only [T.isVertical_iff, T.isBalanced_iff, T.isHorizontal_iff]; omega

/-- When `T.col.card ≤ T.row.card`, the imbalance is `T.row.card - T.col.card`. -/
theorem imb_of_le {T : Brick V} (h : T.col.card ≤ T.row.card) :
    T.imb = T.row.card - T.col.card := by rw [imb_def]; omega

/-- When `T.row.card ≤ T.col.card`, the imbalance is `T.col.card - T.row.card`. -/
theorem imb_of_ge {T : Brick V} (h : T.row.card ≤ T.col.card) :
    T.imb = T.col.card - T.row.card := by rw [imb_def]; omega

/-- The imbalance of a brick is zero if and only if the brick is balanced. -/
@[simp] theorem imb_eq_zero_iff (T : Brick V) : T.imb = 0 ↔ T.IsBalanced := by
  rw [T.imb_def, T.isBalanced_iff]; omega

/-- When `T.col.card ≤ T.row.card`, `T.long = T.row.card`. -/
theorem long_of_le {T : Brick V} (h : T.col.card ≤ T.row.card) : T.long = T.row.card :=
  max_eq_left h

/-- When `T.row.card ≤ T.col.card`, `T.long = T.col.card`. -/
theorem long_of_ge {T : Brick V} (h : T.row.card ≤ T.col.card) : T.long = T.col.card :=
  max_eq_right h

/-- When `T.col.card ≤ T.row.card`, `T.small = T.col.card`. -/
theorem small_of_le {T : Brick V} (h : T.col.card ≤ T.row.card) : T.small = T.col.card :=
  min_eq_right h

/-- When `T.row.card ≤ T.col.card`, `T.small = T.row.card`. -/
theorem small_of_ge {T : Brick V} (h : T.row.card ≤ T.col.card) : T.small = T.row.card :=
  min_eq_left h

/-- The *transpose* of a brick `T`, swapping its row and column sets. -/
@[expose] def transpose (T : Brick V) : Brick V where
  row := T.col
  col := T.row
  row_nonempty := T.col_nonempty
  col_nonempty := T.row_nonempty
  disjoint := T.disjoint.symm

/-- Row set of `T.transpose`. -/
@[simp] theorem transpose_row (T : Brick V) : T.transpose.row = T.col := rfl

/-- Column set of `T.transpose`. -/
@[simp] theorem transpose_col (T : Brick V) : T.transpose.col = T.row := rfl

/-- Transposing twice returns the original brick. -/
@[simp] theorem transpose_transpose (T : Brick V) : T.transpose.transpose = T := rfl

/-- `T.transpose` has the same vertex set as `T`. -/
@[simp] theorem verts_transpose (T : Brick V) : T.transpose.verts = T.verts := by
  ext v; simp [T.transpose.mem_verts, T.mem_verts, or_comm]

/-- `T.transpose` preserves `vcount`. -/
@[simp] theorem vcount_transpose (T : Brick V) : T.transpose.vcount = T.vcount := by
  simp [T.transpose.vcount_def, T.vcount_def, Nat.add_comm]

/-- `T.transpose` preserves `imb`. -/
@[simp] theorem imb_transpose (T : Brick V) : T.transpose.imb = T.imb := by
  simp only [imb_def, transpose_col, transpose_row]; omega

/-- `T.transpose` preserves `long`. -/
@[simp] theorem long_transpose (T : Brick V) : T.transpose.long = T.long := by
  simp [T.transpose.long_def, T.long_def, max_comm]

/-- `T.transpose` preserves `small`. -/
@[simp] theorem small_transpose (T : Brick V) : T.transpose.small = T.small := by
  simp [T.transpose.small_def, T.small_def, min_comm]

/-- `T.transpose` is balanced iff `T` is balanced. -/
theorem isBalanced_transpose_iff (T : Brick V) :
    T.transpose.IsBalanced ↔ T.IsBalanced := by
  rw [Brick.isBalanced_iff, T.transpose_col, T.transpose_row, Brick.isBalanced_iff, eq_comm]

/-- `T.transpose` is vertical iff `T` is horizontal. -/
theorem isVertical_transpose_iff_isHorizontal (T : Brick V) :
    T.transpose.IsVertical ↔ T.IsHorizontal := by rfl

/-- `T.transpose` is horizontal iff `T` is vertical. -/
theorem isHorizontal_transpose_iff_isVertical (T : Brick V) :
    T.transpose.IsHorizontal ↔ T.IsVertical := by rfl

end Brick

/-- `IsSubBrick T T₀` states that `T` is a rectangular sub-brick of `T₀`
($\mathrm{row}(T) \subseteq \mathrm{row}(T_0)$ and
$\mathrm{col}(T) \subseteq \mathrm{col}(T_0)$). -/
@[expose] def IsSubBrick (T T₀ : Brick V) : Prop := T.row ⊆ T₀.row ∧ T.col ⊆ T₀.col

/-- Unfolding of `IsSubBrick`. -/
@[simp, grind =] theorem isSubBrick_iff {T T₀ : Brick V} :
    IsSubBrick T T₀ ↔ T.row ⊆ T₀.row ∧ T.col ⊆ T₀.col := Iff.rfl

/-- Reflexivity of `IsSubBrick`. -/
theorem IsSubBrick.refl (T : Brick V) : IsSubBrick T T :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩

/-- Transitivity of `IsSubBrick`. -/
theorem IsSubBrick.trans {T₁ T₂ T₃ : Brick V} (h₁₂ : IsSubBrick T₁ T₂)
    (h₂₃ : IsSubBrick T₂ T₃) : IsSubBrick T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Antisymmetry of `IsSubBrick`. -/
theorem IsSubBrick.antisymm {T₁ T₂ : Brick V} (h₁₂ : IsSubBrick T₁ T₂)
    (h₂₁ : IsSubBrick T₂ T₁) : T₁ = T₂ :=
  Brick.ext (Finset.Subset.antisymm h₁₂.1 h₂₁.1) (Finset.Subset.antisymm h₁₂.2 h₂₁.2)

/-- If `IsSubBrick T T₀`, then `T.verts ⊆ T₀.verts`. -/
theorem IsSubBrick.verts_subset {T T₀ : Brick V} (h : IsSubBrick T T₀) :
    T.verts ⊆ T₀.verts := fun _ hv ↦
  (Brick.mem_verts.mp hv).elim (fun hc ↦ Brick.mem_verts.mpr (Or.inl (h.2 hc)))
    (fun hr ↦ Brick.mem_verts.mpr (Or.inr (h.1 hr)))

/-- Transpose preserves `IsSubBrick`. -/
theorem isSubBrick_transpose_iff {T T₀ : Brick V} :
    IsSubBrick T.transpose T₀.transpose ↔ IsSubBrick T T₀ := by simp [IsSubBrick, and_comm]

/-- `IsProperBrick T T₀` states that `T` is a proper sub-brick of `T₀`
($\mathrm{row}(T) \subsetneq \mathrm{row}(T_0)$ and $\mathrm{col}(T) \subsetneq
\mathrm{col}(T_0)$). -/
@[expose] def IsProperBrick (T T₀ : Brick V) : Prop := T.row ⊂ T₀.row ∧ T.col ⊂ T₀.col

/-- Unfolding of `IsProperBrick`. -/
@[simp, grind =] theorem isProperBrick_iff {T T₀ : Brick V} :
    IsProperBrick T T₀ ↔ T.row ⊂ T₀.row ∧ T.col ⊂ T₀.col := Iff.rfl

/-- Every proper sub-brick is a sub-brick. -/
theorem IsProperBrick.isSubBrick {T T₀ : Brick V} (h : IsProperBrick T T₀) : IsSubBrick T T₀ :=
  ⟨h.1.subset, h.2.subset⟩

/-- Transpose preserves `IsProperBrick`. -/
theorem isProperBrick_transpose_iff {T T₀ : Brick V} :
    IsProperBrick T.transpose T₀.transpose ↔ IsProperBrick T T₀ := by
  simp [IsProperBrick, and_comm]

/-- The *vertical strip* $\mathrm{vstrip}(T_0, T) = \mathrm{row}(T_0) \times \mathrm{col}(T)$ of a
sub-brick `T` inside an ambient brick `T₀`. -/
@[expose] def vstrip (T₀ T : Brick V) (h : T.col ⊆ T₀.col) : Brick V where
  row := T₀.row
  col := T.col
  row_nonempty := T₀.row_nonempty
  col_nonempty := T.col_nonempty
  disjoint := T₀.disjoint.mono_left h

/-- Row set of `vstrip`. -/
@[simp] theorem vstrip_row (T₀ T : Brick V) (h : T.col ⊆ T₀.col) : (vstrip T₀ T h).row = T₀.row :=
  rfl

/-- Column set of `vstrip`. -/
@[simp] theorem vstrip_col (T₀ T : Brick V) (h : T.col ⊆ T₀.col) : (vstrip T₀ T h).col = T.col :=
  rfl

/-- `vstrip T₀ T h` is a sub-brick of `T₀`. -/
theorem isSubBrick_vstrip (T₀ T : Brick V) (h : T.col ⊆ T₀.col) : IsSubBrick (vstrip T₀ T h) T₀ :=
  ⟨Finset.Subset.rfl, h⟩

/-- The *horizontal strip* $\mathrm{hstrip}(T_0, T) = \mathrm{row}(T) \times \mathrm{col}(T_0)$ of a
sub-brick `T` inside an ambient brick `T₀`. -/
@[expose] def hstrip (T₀ T : Brick V) (h : T.row ⊆ T₀.row) : Brick V where
  row := T.row
  col := T₀.col
  row_nonempty := T.row_nonempty
  col_nonempty := T₀.col_nonempty
  disjoint := T₀.disjoint.mono_right h

/-- Row set of `hstrip`. -/
@[simp] theorem hstrip_row (T₀ T : Brick V) (h : T.row ⊆ T₀.row) : (hstrip T₀ T h).row = T.row :=
  rfl

/-- Column set of `hstrip`. -/
@[simp] theorem hstrip_col (T₀ T : Brick V) (h : T.row ⊆ T₀.row) : (hstrip T₀ T h).col = T₀.col :=
  rfl

/-- `hstrip T₀ T h` is a sub-brick of `T₀`. -/
theorem isSubBrick_hstrip (T₀ T : Brick V) (h : T.row ⊆ T₀.row) : IsSubBrick (hstrip T₀ T h) T₀ :=
  ⟨h, Finset.Subset.rfl⟩

end Bricks

section GraphDictionary

variable {V : Type*}

/-- Cell `(b, a)` (row `b`, column `a`) contains a *dot* with respect to `G` iff `G.Adj a b`. -/
@[expose] def HasDot (G : SimpleGraph V) (cell : V × V) : Prop := G.Adj cell.2 cell.1

/-- Unfolding of `HasDot`. -/
@[simp, grind =] theorem hasDot_iff (G : SimpleGraph V) (cell : V × V) :
    HasDot G cell ↔ G.Adj cell.2 cell.1 := Iff.rfl

/-- Swapping coordinates of a cell preserves `HasDot` by symmetry of `G.Adj`. -/
theorem hasDot_swap_iff (G : SimpleGraph V) (cell : V × V) :
    HasDot G cell.swap ↔ HasDot G cell := G.adj_comm cell.1 cell.2

/-- The induced subgraph of `G` on the vertex set `T.verts` of a brick `T`. -/
@[expose] noncomputable def Brick.induceGraph
    (G : SimpleGraph V) (T : Brick V) : SimpleGraph T.verts :=
  G.induce (T.verts : Set V)

/-- Adjacency in `T.induceGraph G` is adjacency in `G` of the underlying vertices. -/
@[simp] theorem Brick.induceGraph_adj {G : SimpleGraph V} {T : Brick V} {x y : T.verts} :
    (T.induceGraph G).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- The bipartite graph on `V` retaining only edges of `G` between `T.col` and `T.row`. -/
@[expose] def brickGraph (G : SimpleGraph V) (T : Brick V) : SimpleGraph V :=
  G.between (T.col : Set V) (T.row : Set V)

/-- Adjacency characterization of `brickGraph G T`. -/
@[simp, grind =] theorem brickGraph_adj {G : SimpleGraph V} {T : Brick V} {u v : V} :
    (brickGraph G T).Adj u v ↔
      G.Adj u v ∧ ((u ∈ T.col ∧ v ∈ T.row) ∨ (u ∈ T.row ∧ v ∈ T.col)) := Iff.rfl

/-- `brickGraph G T` is a subgraph of `G`. -/
theorem brickGraph_le (G : SimpleGraph V) (T : Brick V) : brickGraph G T ≤ G :=
  SimpleGraph.between_le (s := (T.col : Set V)) (t := (T.row : Set V))

/-- `brickGraph G T` is invariant under `Brick.transpose`. -/
@[simp] theorem brickGraph_transpose (G : SimpleGraph V) (T : Brick V) :
    brickGraph G T.transpose = brickGraph G T :=
  SimpleGraph.between_comm (s := (T.row : Set V)) (t := (T.col : Set V))

/-- `brickGraph G T` is always bipartite with parts `(T.col : Set V)` and `(T.row : Set V)`. -/
theorem brickGraph_isBipartiteWith (G : SimpleGraph V) (T : Brick V) :
    (brickGraph G T).IsBipartiteWith (T.col : Set V) (T.row : Set V) :=
  SimpleGraph.between_isBipartiteWith (Finset.disjoint_coe.mpr T.disjoint)

/-- Monotonicity of `brickGraph` with respect to `IsSubBrick`. -/
theorem IsSubBrick.brickGraph_mono {G : SimpleGraph V} {T₁ T₂ : Brick V}
    (h : IsSubBrick T₁ T₂) : brickGraph G T₁ ≤ brickGraph G T₂ := fun _ _ ⟨hadj, hmem⟩ ↦
  ⟨hadj, hmem.elim (fun ⟨hu, hv⟩ ↦ Or.inl ⟨h.2 hu, h.1 hv⟩)
    (fun ⟨hu, hv⟩ ↦ Or.inr ⟨h.1 hu, h.2 hv⟩)⟩

/-- `IsBipartiteBrick G T` states that within `T.verts`, all edges of `G` join `T.col` and `T.row`
(so `T.col` and `T.row` are independent sets in `G`). -/
@[expose] def IsBipartiteBrick (G : SimpleGraph V) (T : Brick V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ T.verts → v ∈ T.verts → G.Adj u v →
    (u ∈ T.col ∧ v ∈ T.row) ∨ (u ∈ T.row ∧ v ∈ T.col)

/-- Unfolding of `IsBipartiteBrick`. -/
theorem isBipartiteBrick_def (G : SimpleGraph V) (T : Brick V) :
    IsBipartiteBrick G T ↔ ∀ ⦃u v : V⦄, u ∈ T.verts → v ∈ T.verts → G.Adj u v →
      (u ∈ T.col ∧ v ∈ T.row) ∨ (u ∈ T.row ∧ v ∈ T.col) := by rfl

/-- `IsBipartiteBrick` is preserved by `Brick.transpose`. -/
@[simp] theorem isBipartiteBrick_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    IsBipartiteBrick G T.transpose ↔ IsBipartiteBrick G T := by
  simp only [IsBipartiteBrick, Brick.verts_transpose, Brick.transpose_col, Brick.transpose_row]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ or_comm

/-- If `G.IsBipartiteWith (T₀.col : Set V) (T₀.row : Set V)`, then `IsBipartiteBrick G T₀` holds. -/
theorem IsBipartiteBrick.of_isBipartiteWith {G : SimpleGraph V} {T₀ : Brick V}
    (h : G.IsBipartiteWith (T₀.col : Set V) (T₀.row : Set V)) : IsBipartiteBrick G T₀ :=
  fun _ _ _ _ hadj ↦ h.mem_of_adj hadj

/-- `IsBipartiteBrick` is inherited by every sub-brick `T` of `T₀`. -/
theorem IsBipartiteBrick.mono {G : SimpleGraph V} {T T₀ : Brick V}
    (h₀ : IsBipartiteBrick G T₀) (hsub : IsSubBrick T T₀) : IsBipartiteBrick G T := by
  intro u v hu hv hadj
  rcases h₀ (hsub.verts_subset hu) (hsub.verts_subset hv) hadj with ⟨hu₀, hv₀⟩ | ⟨hu₀, hv₀⟩
  · rcases Brick.mem_verts.mp hu with huC | huR
    · exact (Brick.mem_verts.mp hv).elim
        (fun hvC ↦ (T₀.notMem_row_of_mem_col (hsub.2 hvC) hv₀).elim) (fun hvR ↦ Or.inl ⟨huC, hvR⟩)
    · exact (T₀.notMem_row_of_mem_col hu₀ (hsub.1 huR)).elim
  · rcases Brick.mem_verts.mp hu with huC | huR
    · exact (T₀.notMem_row_of_mem_col (hsub.2 huC) hu₀).elim
    · exact (Brick.mem_verts.mp hv).elim (fun hvC ↦ Or.inr ⟨huR, hvC⟩)
        (fun hvR ↦ (T₀.notMem_row_of_mem_col hv₀ (hsub.1 hvR)).elim)

/-- Under `IsBipartiteBrick G T`, `T.col` is an independent set in `G`. -/
theorem IsBipartiteBrick.isIndepSet_col {G : SimpleGraph V} {T : Brick V}
    (hbip : IsBipartiteBrick G T) : G.IsIndepSet (T.col : Set V) := fun _ hu _ hv _ hadj ↦
  (hbip (T.col_subset_verts hu) (T.col_subset_verts hv) hadj).elim
    (fun ⟨_, hvR⟩ ↦ T.notMem_row_of_mem_col hv hvR)
    (fun ⟨huR, _⟩ ↦ T.notMem_row_of_mem_col hu huR)

/-- Under `IsBipartiteBrick G T`, `T.row` is an independent set in `G`. -/
theorem IsBipartiteBrick.isIndepSet_row {G : SimpleGraph V} {T : Brick V}
    (hbip : IsBipartiteBrick G T) : G.IsIndepSet (T.row : Set V) :=
  ((isBipartiteBrick_transpose_iff G T).mpr hbip).isIndepSet_col

/-- Under `IsBipartiteBrick G T`, adjacency in `T.induceGraph G` coincides with adjacency in
`brickGraph G T`. -/
theorem IsBipartiteBrick.induceGraph_adj_iff_brickGraph_adj {G : SimpleGraph V} {T : Brick V}
    (hbip : IsBipartiteBrick G T) {x y : T.verts} :
    (T.induceGraph G).Adj x y ↔ (brickGraph G T).Adj x.1 y.1 := by
  rw [Brick.induceGraph_adj, brickGraph_adj]
  exact ⟨fun h ↦ ⟨h, hbip x.2 y.2 h⟩, fun h ↦ h.1⟩

/-- `IsAmbientGraph G T₀` states that `G` is bipartite with parts `T₀.col` and `T₀.row` covering
all vertices of `V`. -/
@[expose] def IsAmbientGraph (G : SimpleGraph V) (T₀ : Brick V) : Prop :=
  G.IsBipartiteWith (T₀.col : Set V) (T₀.row : Set V) ∧ (T₀.verts : Set V) = Set.univ

/-- Under `G.IsBipartiteWith (T₀.col : Set V) (T₀.row : Set V)`, `brickGraph G T₀ = G`. -/
theorem brickGraph_eq_self_of_isBipartiteWith {G : SimpleGraph V} {T₀ : Brick V}
    (h : G.IsBipartiteWith (T₀.col : Set V) (T₀.row : Set V)) : brickGraph G T₀ = G := by
  ext u v; rw [brickGraph_adj]; exact ⟨fun huv ↦ huv.1, fun huv ↦ ⟨huv, h.mem_of_adj huv⟩⟩

/-- `NoIsolated G T` states that every column of `T` contains at least one dot in `T.row` and every
row of `T` contains at least one dot in `T.col`. -/
@[expose] def NoIsolated (G : SimpleGraph V) (T : Brick V) : Prop :=
  (∀ x ∈ T.col, ∃ y ∈ T.row, G.Adj x y) ∧ (∀ y ∈ T.row, ∃ x ∈ T.col, G.Adj x y)

/-- Unfolding of `NoIsolated`. -/
theorem noIsolated_def (G : SimpleGraph V) (T : Brick V) :
    NoIsolated G T ↔
      (∀ x ∈ T.col, ∃ y ∈ T.row, G.Adj x y) ∧ (∀ y ∈ T.row, ∃ x ∈ T.col, G.Adj x y) := by rfl

/-- `NoIsolated` is preserved by `Brick.transpose`. -/
@[simp] theorem noIsolated_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    NoIsolated G T.transpose ↔ NoIsolated G T := by
  simp only [NoIsolated, Brick.transpose_col, Brick.transpose_row]; rw [and_comm]
  exact and_congr
    (forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ G.adj_comm _ _)
    (forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ G.adj_comm _ _)

/-- `NoIsolated G T` agrees with `NoIsolated (brickGraph G T) T`. -/
@[simp] theorem noIsolated_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    NoIsolated (brickGraph G T) T ↔ NoIsolated G T := by
  simp only [NoIsolated, brickGraph_adj]
  exact and_congr
    (forall₂_congr fun x hx ↦ exists_congr fun y ↦ and_congr_right fun hy ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl ⟨hx, hy⟩⟩⟩)
    (forall₂_congr fun y hy ↦ exists_congr fun x ↦ and_congr_right fun hx ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl ⟨hx, hy⟩⟩⟩)

/-- Under `IsBipartiteBrick G T`, `NoIsolated G T` holds iff `T.induceGraph G` has no isolated
vertices. -/
theorem IsBipartiteBrick.noIsolated_iff_induceGraph {G : SimpleGraph V} {T : Brick V}
    (hbip : IsBipartiteBrick G T) :
    NoIsolated G T ↔ ∀ v : T.verts, ∃ w : T.verts, (T.induceGraph G).Adj v w := by
  constructor
  · rintro ⟨hcol, hrow⟩ ⟨v, hv⟩
    rcases Brick.mem_verts.mp hv with hvC | hvR
    · obtain ⟨y, hyR, hadj⟩ := hcol v hvC; exact ⟨⟨y, T.row_subset_verts hyR⟩, hadj⟩
    · obtain ⟨x, hxC, hadj⟩ := hrow v hvR; exact ⟨⟨x, T.col_subset_verts hxC⟩, hadj.symm⟩
  · intro h; refine ⟨fun x hxC ↦ ?_, fun y hyR ↦ ?_⟩
    · obtain ⟨⟨w, hw⟩, hadj⟩ := h ⟨x, T.col_subset_verts hxC⟩
      exact (hbip (T.col_subset_verts hxC) hw hadj).elim (fun ⟨_, hwR⟩ ↦ ⟨w, hwR, hadj⟩)
        (fun ⟨hxR, _⟩ ↦ (T.notMem_row_of_mem_col hxC hxR).elim)
    · obtain ⟨⟨w, hw⟩, hadj⟩ := h ⟨y, T.row_subset_verts hyR⟩
      exact (hbip (T.row_subset_verts hyR) hw hadj).elim
        (fun ⟨hyC, _⟩ ↦ (T.notMem_col_of_mem_row hyR hyC).elim)
        (fun ⟨_, hwC⟩ ↦ ⟨w, hwC, hadj.symm⟩)

/-- `IsCompleteBipartiteBrick G T` states that every cell of `T` contains a dot (every column vertex
is adjacent in `G` to every row vertex). -/
@[expose] def IsCompleteBipartiteBrick (G : SimpleGraph V) (T : Brick V) : Prop :=
  ∀ x ∈ T.col, ∀ y ∈ T.row, G.Adj x y

/-- Unfolding of `IsCompleteBipartiteBrick`. -/
theorem isCompleteBipartiteBrick_def (G : SimpleGraph V) (T : Brick V) :
    IsCompleteBipartiteBrick G T ↔ ∀ x ∈ T.col, ∀ y ∈ T.row, G.Adj x y := by rfl

/-- `IsCompleteBipartiteBrick` is preserved by `Brick.transpose`. -/
@[simp] theorem isCompleteBipartiteBrick_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    IsCompleteBipartiteBrick G T.transpose ↔ IsCompleteBipartiteBrick G T :=
  ⟨fun h x hx y hy ↦ (h y hy x hx).symm, fun h y hy x hx ↦ (h x hx y hy).symm⟩

/-- Every complete bipartite brick has no isolated vertices. -/
theorem IsCompleteBipartiteBrick.noIsolated {G : SimpleGraph V} {T : Brick V}
    (h : IsCompleteBipartiteBrick G T) : NoIsolated G T :=
  let ⟨y₀, hy₀⟩ := T.row_nonempty; let ⟨x₀, hx₀⟩ := T.col_nonempty
  ⟨fun x hx ↦ ⟨y₀, hy₀, h x hx y₀ hy₀⟩, fun y hy ↦ ⟨x₀, hx₀, h x₀ hx₀ y hy⟩⟩

/-- Neighborhood of a column subset `X` inside `T.row`: the set of rows `y ∈ T.row` adjacent in `G`
to at least one `x ∈ X`. -/
@[expose] noncomputable def neighborsInRow
    (G : SimpleGraph V) (T : Brick V) (X : Finset V) : Finset V :=
  G.neighborsIn T.row X

/-- Neighborhood of a row subset `Y` inside `T.col`: the set of columns `x ∈ T.col` adjacent in `G`
to at least one `y ∈ Y`. -/
@[expose] noncomputable def neighborsInCol
    (G : SimpleGraph V) (T : Brick V) (Y : Finset V) : Finset V :=
  G.neighborsIn T.col Y

/-- Membership characterization of `neighborsInRow`. -/
@[simp, grind =] theorem mem_neighborsInRow {G : SimpleGraph V} {T : Brick V} {X : Finset V}
    {y : V} : y ∈ neighborsInRow G T X ↔ y ∈ T.row ∧ ∃ x ∈ X, G.Adj x y :=
  SimpleGraph.mem_neighborsIn

/-- Membership characterization of `neighborsInCol`. -/
@[simp, grind =] theorem mem_neighborsInCol {G : SimpleGraph V} {T : Brick V} {Y : Finset V}
    {x : V} : x ∈ neighborsInCol G T Y ↔ x ∈ T.col ∧ ∃ y ∈ Y, G.Adj y x :=
  SimpleGraph.mem_neighborsIn

/-- Explicit filter characterization of `neighborsInRow`. -/
theorem neighborsInRow_eq_filter (G : SimpleGraph V) (T : Brick V) (X : Finset V)
    [DecidablePred fun y ↦ ∃ x ∈ X, G.Adj x y] :
    neighborsInRow G T X = T.row.filter fun y ↦ ∃ x ∈ X, G.Adj x y :=
  SimpleGraph.neighborsIn_def G T.row X

/-- Explicit filter characterization of `neighborsInCol`. -/
theorem neighborsInCol_eq_filter (G : SimpleGraph V) (T : Brick V) (Y : Finset V)
    [DecidablePred fun x ↦ ∃ y ∈ Y, G.Adj y x] :
    neighborsInCol G T Y = T.col.filter fun x ↦ ∃ y ∈ Y, G.Adj y x :=
  SimpleGraph.neighborsIn_def G T.col Y

/-- `neighborsInRow G T X` is always a subset of `T.row`. -/
theorem neighborsInRow_subset (G : SimpleGraph V) (T : Brick V) (X : Finset V) :
    neighborsInRow G T X ⊆ T.row := SimpleGraph.neighborsIn_subset G T.row X

/-- `neighborsInCol G T Y` is always a subset of `T.col`. -/
theorem neighborsInCol_subset (G : SimpleGraph V) (T : Brick V) (Y : Finset V) :
    neighborsInCol G T Y ⊆ T.col := SimpleGraph.neighborsIn_subset G T.col Y

/-- `neighborsInRow` of the empty set is empty. -/
@[simp] theorem neighborsInRow_empty (G : SimpleGraph V) (T : Brick V) :
    neighborsInRow G T ∅ = ∅ := SimpleGraph.neighborsIn_empty_right G T.row

/-- `neighborsInCol` of the empty set is empty. -/
@[simp] theorem neighborsInCol_empty (G : SimpleGraph V) (T : Brick V) :
    neighborsInCol G T ∅ = ∅ := SimpleGraph.neighborsIn_empty_right G T.col

/-- Monotonicity of `neighborsInRow` in the vertex subset. -/
theorem neighborsInRow_mono {G : SimpleGraph V} {T : Brick V} {X₁ X₂ : Finset V}
    (h : X₁ ⊆ X₂) : neighborsInRow G T X₁ ⊆ neighborsInRow G T X₂ :=
  SimpleGraph.neighborsIn_mono_right h

/-- Monotonicity of `neighborsInCol` in the vertex subset. -/
theorem neighborsInCol_mono {G : SimpleGraph V} {T : Brick V} {Y₁ Y₂ : Finset V}
    (h : Y₁ ⊆ Y₂) : neighborsInCol G T Y₁ ⊆ neighborsInCol G T Y₂ :=
  SimpleGraph.neighborsIn_mono_right h

/-- `neighborsInRow` on `T.transpose` equals `neighborsInCol` on `T`. -/
@[simp] theorem neighborsInRow_transpose (G : SimpleGraph V) (T : Brick V) (Y : Finset V) :
    neighborsInRow G T.transpose Y = neighborsInCol G T Y := rfl

/-- `neighborsInCol` on `T.transpose` equals `neighborsInRow` on `T`. -/
@[simp] theorem neighborsInCol_transpose (G : SimpleGraph V) (T : Brick V) (X : Finset V) :
    neighborsInCol G T.transpose X = neighborsInRow G T X := rfl

/-- For `X ⊆ T.col`, `neighborsInRow (brickGraph G T) T X = neighborsInRow G T X`. -/
theorem neighborsInRow_brickGraph_of_subset {G : SimpleGraph V} {T : Brick V} {X : Finset V}
    (hX : X ⊆ T.col) : neighborsInRow (brickGraph G T) T X = neighborsInRow G T X := by
  ext y; simp only [mem_neighborsInRow, brickGraph_adj]
  exact and_congr_right fun hyR ↦ exists_congr fun x ↦ and_congr_right fun hxX ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl ⟨hX hxX, hyR⟩⟩⟩

/-- For `Y ⊆ T.row`, `neighborsInCol (brickGraph G T) T Y = neighborsInCol G T Y`. -/
theorem neighborsInCol_brickGraph_of_subset {G : SimpleGraph V} {T : Brick V} {Y : Finset V}
    (hY : Y ⊆ T.row) : neighborsInCol (brickGraph G T) T Y = neighborsInCol G T Y := by
  simpa only [brickGraph_transpose, neighborsInRow_transpose] using
    neighborsInRow_brickGraph_of_subset (G := G) (T := T.transpose) hY

/-- Bridge to `G.neighborSet`: when `G.IsBipartiteWith (T₀.col : Set V) (T₀.row : Set V)` and
`X ⊆ T₀.col`, `(neighborsInRow G T₀ X : Set V)` equals the union $\bigcup_{x \in X} N_G(x)$. -/
theorem coe_neighborsInRow_eq_biUnion_neighborSet {G : SimpleGraph V} {T₀ : Brick V}
    {X : Finset V} (hbip : G.IsBipartiteWith (T₀.col : Set V) (T₀.row : Set V))
    (hX : X ⊆ T₀.col) :
    (neighborsInRow G T₀ X : Set V) = ⋃ x ∈ (X : Set V), G.neighborSet x := by
  ext y; simp only [Finset.mem_coe, mem_neighborsInRow, Set.mem_iUnion, SimpleGraph.mem_neighborSet]
  exact ⟨fun ⟨_, x, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨hbip.mem_of_mem_adj (hX hx) hxy, x, hx, hxy⟩⟩

/-- Bridge to `G.neighborsIn`: by definition `neighborsInRow G T₀ X = G.neighborsIn T₀.row X`. -/
theorem neighborsInRow_eq_neighborsIn (G : SimpleGraph V) (T₀ : Brick V) (X : Finset V) :
    neighborsInRow G T₀ X = G.neighborsIn T₀.row X := rfl

/-- Under `NoIsolated G T`, every nonempty `X ⊆ T.col` has nonempty `neighborsInRow G T X`. -/
theorem NoIsolated.neighborsInRow_nonempty {G : SimpleGraph V} {T : Brick V}
    (hno : NoIsolated G T) {X : Finset V} (hX : X ⊆ T.col) (hne : X.Nonempty) :
    (neighborsInRow G T X).Nonempty :=
  let ⟨x, hx⟩ := hne; let ⟨y, hyR, hadj⟩ := hno.1 x (hX hx)
  ⟨y, mem_neighborsInRow.mpr ⟨hyR, x, hx, hadj⟩⟩

/-- Under `NoIsolated G T`, every nonempty `Y ⊆ T.row` has nonempty `neighborsInCol G T Y`. -/
theorem NoIsolated.neighborsInCol_nonempty {G : SimpleGraph V} {T : Brick V}
    (hno : NoIsolated G T) {Y : Finset V} (hY : Y ⊆ T.row) (hne : Y.Nonempty) :
    (neighborsInCol G T Y).Nonempty :=
  ((noIsolated_transpose_iff G T).mpr hno).neighborsInRow_nonempty hY hne

/-- Under `NoIsolated G T`, the neighborhood of all columns `T.col` in `T.row` is all of `T.row`. -/
@[simp] theorem NoIsolated.neighborsInRow_col {G : SimpleGraph V} {T : Brick V}
    (hno : NoIsolated G T) : neighborsInRow G T T.col = T.row :=
  Finset.Subset.antisymm (neighborsInRow_subset G T T.col) fun y hyR ↦
    let ⟨x, hxC, hadj⟩ := hno.2 y hyR; mem_neighborsInRow.mpr ⟨hyR, x, hxC, hadj⟩

/-- Under `NoIsolated G T`, the neighborhood of all rows `T.row` in `T.col` is all of `T.col`. -/
@[simp] theorem NoIsolated.neighborsInCol_row {G : SimpleGraph V} {T : Brick V}
    (hno : NoIsolated G T) : neighborsInCol G T T.row = T.col :=
  ((noIsolated_transpose_iff G T).mpr hno).neighborsInRow_col

end GraphDictionary

section Isotopes

variable {V : Type*}

/-- An *ordered grid* representation of a brick `T₀` equips `T₀.row` and `T₀.col` with linear
indexings by `Fin T₀.row.card` and `Fin T₀.col.card`. -/
structure OrderedGrid (T₀ : Brick V) where
  /-- Bijection indexing the rows of `T₀` from `0` to `T₀.row.card - 1`. -/
  rowEquiv : Fin T₀.row.card ≃ T₀.row
  /-- Bijection indexing the columns of `T₀` from `0` to `T₀.col.card - 1`. -/
  colEquiv : Fin T₀.col.card ≃ T₀.col

/-- Two ordered grid representations of `T₀` are *isotopes* if they differ by a row permutation
and a column permutation. -/
@[expose] def IsIsotope {T₀ : Brick V} (g₁ g₂ : OrderedGrid T₀) : Prop :=
  ∃ (σ : Equiv.Perm (Fin T₀.row.card)) (τ : Equiv.Perm (Fin T₀.col.card)),
    g₂.rowEquiv = σ.trans g₁.rowEquiv ∧ g₂.colEquiv = τ.trans g₁.colEquiv

/-- Any two ordered grid representations of the same brick `T₀` are isotopes of each other. -/
theorem isIsotope_of_orderedGrid {T₀ : Brick V} (g₁ g₂ : OrderedGrid T₀) : IsIsotope g₁ g₂ :=
  ⟨g₂.rowEquiv.trans g₁.rowEquiv.symm, g₂.colEquiv.trans g₁.colEquiv.symm,
    by ext i; simp, by ext j; simp⟩

/-- A sub-brick `T` is *visible* in an ordered grid `g` of `T₀` if its rows and columns occupy
contiguous index intervals `[r₀, r₀ + |row(T)|)` and `[c₀, c₀ + |col(T)|)`. -/
@[expose] def IsVisible {T₀ : Brick V} (g : OrderedGrid T₀) (T : Brick V) : Prop :=
  (∃ r₀ : ℕ, r₀ + T.row.card ≤ T₀.row.card ∧
      ∀ i : Fin T₀.row.card, (g.rowEquiv i).1 ∈ T.row ↔ r₀ ≤ i.1 ∧ i.1 < r₀ + T.row.card) ∧
  (∃ c₀ : ℕ, c₀ + T.col.card ≤ T₀.col.card ∧
      ∀ j : Fin T₀.col.card, (g.colEquiv j).1 ∈ T.col ↔ c₀ ≤ j.1 ∧ j.1 < c₀ + T.col.card)

/-- A sub-brick `T` is *origin-aligned* in an ordered grid `g` of `T₀` if its rows occupy the
initial interval `[0, |row(T)|)` and its columns occupy `[0, |col(T)|)`. -/
@[expose] def IsOriginAligned {T₀ : Brick V} (g : OrderedGrid T₀) (T : Brick V) : Prop :=
  T.row.card ≤ T₀.row.card ∧ T.col.card ≤ T₀.col.card ∧
    (∀ i : Fin T₀.row.card, (g.rowEquiv i).1 ∈ T.row ↔ i.1 < T.row.card) ∧
    (∀ j : Fin T₀.col.card, (g.colEquiv j).1 ∈ T.col ↔ j.1 < T.col.card)

/-- Every origin-aligned sub-brick is visible (with `r₀ = 0` and `c₀ = 0`). -/
theorem IsOriginAligned.isVisible {T₀ : Brick V} {g : OrderedGrid T₀} {T : Brick V}
    (h : IsOriginAligned g T) : IsVisible g T := by
  obtain ⟨hr, hc, hri, hcj⟩ := h
  exact ⟨⟨0, by omega, fun i ↦ by simp [hri i]⟩, ⟨0, by omega, fun j ↦ by simp [hcj j]⟩⟩

private lemma exists_equiv_initial_segment {α : Type*} {S A : Finset α} (hSA : S ⊆ A) :
    ∃ e : Fin A.card ≃ A, ∀ i : Fin A.card, (e i).1 ∈ S ↔ i.1 < S.card := by
  classical
  have hcard : S.card + (A \ S).card = A.card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSA]
  let eS : Fin S.card ≃ S := (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin S).symm
  let eC : Fin (A \ S).card ≃ ↥(A \ S) :=
    (finCongr (Fintype.card_coe (A \ S)).symm).trans (Fintype.equivFin ↥(A \ S)).symm
  let eSum : Fin S.card ⊕ Fin (A \ S).card ≃ A :=
    { toFun := Sum.elim (fun i ↦ ⟨(eS i).1, hSA (eS i).2⟩)
        (fun j ↦ ⟨(eC j).1, (Finset.mem_sdiff.mp (eC j).2).1⟩)
      invFun := fun a ↦ if haS : a.1 ∈ S then Sum.inl (eS.symm ⟨a.1, haS⟩)
        else Sum.inr (eC.symm ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, haS⟩⟩)
      left_inv := by
        rintro (i | j)
        · simp [(eS i).2]
        · simp [(Finset.mem_sdiff.mp (eC j).2).2]
      right_inv := fun a ↦ by by_cases haS : a.1 ∈ S <;> simp [haS] }
  refine ⟨((finCongr hcard.symm).trans finSumFinEquiv.symm).trans eSum, fun i ↦ ?_⟩
  let i' : Fin (S.card + (A \ S).card) := finCongr hcard.symm i
  change (eSum (finSumFinEquiv.symm i')).1 ∈ S ↔ i.1 < S.card
  rcases hsum : finSumFinEquiv.symm i' with k | k
  · have hval : k.1 = i.1 := by
      simpa [finSumFinEquiv_apply_left, i'] using
        congrArg Fin.val (show finSumFinEquiv (Sum.inl k) = i' by simp [← hsum])
    simp [eSum, (eS k).2, ← hval, k.2]
  · have hval : S.card + k.1 = i.1 := by
      simpa [finSumFinEquiv_apply_right, i'] using
        congrArg Fin.val (show finSumFinEquiv (Sum.inr k) = i' by simp [← hsum])
    simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inr, (Finset.mem_sdiff.mp (eC k).2).2, false_iff]
    omega

/-- Every sub-brick `T` of `T₀` can be moved to the origin: there exists an ordered grid `g` of
`T₀` (an isotope of any given ordering `g₀`) in which `T` is origin-aligned and visible. -/
theorem exists_isotope_originAligned {T₀ T : Brick V} (hsub : IsSubBrick T T₀) :
    ∃ g : OrderedGrid T₀, IsOriginAligned g T ∧ ∀ g₀ : OrderedGrid T₀, IsIsotope g₀ g := by
  obtain ⟨eR, heR⟩ := exists_equiv_initial_segment hsub.1
  obtain ⟨eC, heC⟩ := exists_equiv_initial_segment hsub.2
  refine ⟨⟨eR, eC⟩, ⟨Finset.card_le_card hsub.1, Finset.card_le_card hsub.2, heR, heC⟩,
    fun g₀ ↦ isIsotope_of_orderedGrid g₀ ⟨eR, eC⟩⟩

end Isotopes

section HolesAndPartition

variable {V : Type*}

private lemma IsSubBrick.verts_inter_row [DecidableEq V] {T T₀ : Brick V} (h : IsSubBrick T T₀) :
    T.verts ∩ T₀.row = T.row := by
  ext v; simp only [Finset.mem_inter, Brick.mem_verts]
  exact ⟨fun ⟨hv, hvR⟩ ↦ hv.elim (fun hvC ↦ (T₀.notMem_row_of_mem_col (h.2 hvC) hvR).elim) id,
    fun hvR ↦ ⟨Or.inr hvR, h.1 hvR⟩⟩

private lemma IsSubBrick.verts_inter_col [DecidableEq V] {T T₀ : Brick V} (h : IsSubBrick T T₀) :
    T.verts ∩ T₀.col = T.col := by
  simpa only [Brick.verts_transpose, Brick.transpose_row] using
    IsSubBrick.verts_inter_row (isSubBrick_transpose_iff.mpr h)

/-- The sub-brick of `T₀` induced by `W` with rows `W ∩ T₀.row` and columns `W ∩ T₀.col`. -/
@[expose] def Brick.inducedBy [DecidableEq V] (T₀ : Brick V) (W : Finset V)
    (hrow : (W ∩ T₀.row).Nonempty) (hcol : (W ∩ T₀.col).Nonempty) : Brick V :=
  ⟨W ∩ T₀.row, W ∩ T₀.col, hrow, hcol,
    (T₀.disjoint.mono_left Finset.inter_subset_right).mono_right Finset.inter_subset_right⟩

@[simp] theorem Brick.inducedBy_row [DecidableEq V] (T₀ : Brick V) (W : Finset V)
    (hrow : (W ∩ T₀.row).Nonempty) (hcol : (W ∩ T₀.col).Nonempty) :
    (T₀.inducedBy W hrow hcol).row = W ∩ T₀.row := rfl

@[simp] theorem Brick.inducedBy_col [DecidableEq V] (T₀ : Brick V) (W : Finset V)
    (hrow : (W ∩ T₀.row).Nonempty) (hcol : (W ∩ T₀.col).Nonempty) :
    (T₀.inducedBy W hrow hcol).col = W ∩ T₀.col := rfl

/-- `T₀.inducedBy W hrow hcol` is a sub-brick of `T₀`. -/
theorem Brick.isSubBrick_inducedBy [DecidableEq V] (T₀ : Brick V) (W : Finset V)
    (hrow : (W ∩ T₀.row).Nonempty) (hcol : (W ∩ T₀.col).Nonempty) :
    IsSubBrick (T₀.inducedBy W hrow hcol) T₀ :=
  ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩

@[simp] theorem Brick.inducedBy_verts_of_subset [DecidableEq V] {T₀ : Brick V} {W : Finset V}
    (hW : W ⊆ T₀.verts) (hrow : (W ∩ T₀.row).Nonempty) (hcol : (W ∩ T₀.col).Nonempty) :
    (T₀.inducedBy W hrow hcol).verts = W := by
  ext v; simp only [Brick.mem_verts, Brick.inducedBy_col, Brick.inducedBy_row, Finset.mem_inter]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦
    (Brick.mem_verts.mp (hW hv)).elim (fun hc ↦ Or.inl ⟨hv, hc⟩) (fun hr ↦ Or.inr ⟨hv, hr⟩)⟩

/-- When `W ⊆ T₀.verts`, `vcount` of `T₀.inducedBy W hrow hcol` equals `W.card`. -/
theorem Brick.inducedBy_vcount_of_subset [DecidableEq V] {T₀ : Brick V} {W : Finset V}
    (hW : W ⊆ T₀.verts) (hrow : (W ∩ T₀.row).Nonempty) (hcol : (W ∩ T₀.col).Nonempty) :
    (T₀.inducedBy W hrow hcol).vcount = W.card := by
  rw [← Brick.card_verts_eq_vcount, Brick.inducedBy_verts_of_subset hW]

/-- A brick `T` is *dot-free* with respect to `G` if no cell of `T` contains a dot. -/
@[expose] def IsDotFree (G : SimpleGraph V) (T : Brick V) : Prop :=
  ∀ x ∈ T.col, ∀ y ∈ T.row, ¬ G.Adj x y

@[grind =] theorem isDotFree_iff {G : SimpleGraph V} {T : Brick V} :
    IsDotFree G T ↔ ∀ x ∈ T.col, ∀ y ∈ T.row, ¬ G.Adj x y := Iff.rfl

theorem isDotFree_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    IsDotFree G T.transpose ↔ IsDotFree G T :=
  ⟨fun h x hx y hy hadj ↦ h y hy x hx hadj.symm, fun h y hy x hx hadj ↦ h x hx y hy hadj.symm⟩

/-- Every sub-brick of a dot-free brick is dot-free. -/
theorem IsDotFree.mono {G : SimpleGraph V} {T₁ T₂ : Brick V} (h : IsDotFree G T₂)
    (hsub : IsSubBrick T₁ T₂) : IsDotFree G T₁ := fun x hx y hy ↦ h x (hsub.2 hx) y (hsub.1 hy)

theorem isDotFree_brickGraph_iff {G : SimpleGraph V} {T T₀ : Brick V}
    (hsub : IsSubBrick T T₀) : IsDotFree (brickGraph G T₀) T ↔ IsDotFree G T := by
  simp only [IsDotFree, brickGraph_adj]
  exact forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦
    not_congr ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl ⟨hsub.2 hx, hsub.1 hy⟩⟩⟩

/-- `IsHole G T₀ V₀` states that `V₀` is a *hole* in `T₀`: a dot-free proper sub-brick of `T₀`. -/
@[expose] def IsHole (G : SimpleGraph V) (T₀ V₀ : Brick V) : Prop :=
  IsProperBrick V₀ T₀ ∧ IsDotFree G V₀

@[simp, grind =] theorem isHole_iff {G : SimpleGraph V} {T₀ V₀ : Brick V} :
    IsHole G T₀ V₀ ↔ IsProperBrick V₀ T₀ ∧ IsDotFree G V₀ := Iff.rfl

/-- Every hole is a proper sub-brick of the ambient brick. -/
theorem IsHole.isProperBrick {G : SimpleGraph V} {T₀ V₀ : Brick V} (h : IsHole G T₀ V₀) :
    IsProperBrick V₀ T₀ := h.1

theorem isHole_transpose_iff (G : SimpleGraph V) (T₀ V₀ : Brick V) :
    IsHole G T₀.transpose V₀.transpose ↔ IsHole G T₀ V₀ := by
  rw [isHole_iff, isHole_iff, isProperBrick_transpose_iff, isDotFree_transpose_iff]

theorem isHole_brickGraph_iff (G : SimpleGraph V) (T₀ V₀ : Brick V) :
    IsHole (brickGraph G T₀) T₀ V₀ ↔ IsHole G T₀ V₀ :=
  and_congr_right fun hprop ↦ isDotFree_brickGraph_iff hprop.isSubBrick

/-- Every proper sub-brick of `T₀` has `vcount` at most `T₀.vcount - 2`. -/
theorem IsProperBrick.vcount_le_vcount_sub_two {T₀ V₀ : Brick V} (h : IsProperBrick V₀ T₀) :
    V₀.vcount ≤ T₀.vcount - 2 := by
  have hr := Finset.card_lt_card h.1; have hc := Finset.card_lt_card h.2
  rw [Brick.vcount_def, Brick.vcount_def]; omega

/-- Every hole `V₀` of `T₀` satisfies `V₀.vcount ≤ T₀.vcount - 2`. -/
theorem IsHole.vcount_le_vcount_sub_two {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (h : IsHole G T₀ V₀) : V₀.vcount ≤ T₀.vcount - 2 := h.1.vcount_le_vcount_sub_two

/-- A complete bipartite brick contains no holes. -/
theorem IsCompleteBipartiteBrick.not_isHole {G : SimpleGraph V} {T₀ : Brick V}
    (hc : IsCompleteBipartiteBrick G T₀) (V₀ : Brick V) : ¬ IsHole G T₀ V₀ := fun ⟨hprop, hdot⟩ ↦
  let ⟨x, hx⟩ := V₀.col_nonempty; let ⟨y, hy⟩ := V₀.row_nonempty
  hdot x hx y hy (hc x (hprop.2.subset hx) y (hprop.1.subset hy))

/-- Under `NoIsolated G T₀`, `T₀` contains a hole iff `T₀` is not a complete bipartite brick. -/
theorem exists_hole_iff_not_isCompleteBipartiteBrick {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) : (∃ V₀, IsHole G T₀ V₀) ↔ ¬ IsCompleteBipartiteBrick G T₀ := by
  refine ⟨fun ⟨V₀, hV₀⟩ hc ↦ hc.not_isHole V₀ hV₀, fun hnc ↦ ?_⟩
  rw [isCompleteBipartiteBrick_def] at hnc; push Not at hnc
  obtain ⟨x₀, hx₀, y₀, hy₀, hnadj⟩ := hnc
  obtain ⟨y₁, hy₁, hadj₁⟩ := hno.1 x₀ hx₀; obtain ⟨x₁, hx₁, hadj₂⟩ := hno.2 y₀ hy₀
  refine ⟨Brick.mk {y₀} {x₀} (Finset.singleton_nonempty y₀) (Finset.singleton_nonempty x₀)
      (T₀.disjoint.mono (Finset.singleton_subset_iff.mpr hx₀)
        (Finset.singleton_subset_iff.mpr hy₀)),
    ⟨(Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr hy₀)).mpr
        ⟨y₁, hy₁, Finset.notMem_singleton.mpr fun h ↦ hnadj (h ▸ hadj₁)⟩,
      (Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr hx₀)).mpr
        ⟨x₁, hx₁, Finset.notMem_singleton.mpr fun h ↦ hnadj (h ▸ hadj₂)⟩⟩,
    fun x hx y hy ↦ by rwa [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]⟩

/-- `IsMaxHole G T₀ V₀` states that `V₀` is a hole maximizing `vcount` among all holes in `T₀`. -/
@[expose] def IsMaxHole (G : SimpleGraph V) (T₀ V₀ : Brick V) : Prop :=
  IsHole G T₀ V₀ ∧ ∀ Z : Brick V, IsHole G T₀ Z → Z.vcount ≤ V₀.vcount

theorem isMaxHole_def (G : SimpleGraph V) (T₀ V₀ : Brick V) :
    IsMaxHole G T₀ V₀ ↔
      IsHole G T₀ V₀ ∧ ∀ Z : Brick V, IsHole G T₀ Z → Z.vcount ≤ V₀.vcount := Iff.rfl

/-- Every maximum hole is a proper sub-brick of `T₀`. -/
theorem IsMaxHole.isProperBrick {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) : IsProperBrick V₀ T₀ := hmh.1.1

theorem isMaxHole_transpose_iff (G : SimpleGraph V) (T₀ V₀ : Brick V) :
    IsMaxHole G T₀.transpose V₀.transpose ↔ IsMaxHole G T₀ V₀ := by
  refine and_congr (isHole_transpose_iff G T₀ V₀) ⟨fun h Z hZ ↦ ?_, fun h Z hZ ↦ ?_⟩
  · simpa only [Brick.vcount_transpose] using h Z.transpose ((isHole_transpose_iff G T₀ Z).mpr hZ)
  · have hZ' : IsHole G T₀ Z.transpose := by
      simpa only [Brick.transpose_transpose] using (isHole_transpose_iff G T₀.transpose Z).mpr hZ
    simpa only [Brick.vcount_transpose] using h Z.transpose hZ'

theorem isMaxHole_brickGraph_iff (G : SimpleGraph V) (T₀ V₀ : Brick V) :
    IsMaxHole (brickGraph G T₀) T₀ V₀ ↔ IsMaxHole G T₀ V₀ :=
  and_congr (isHole_brickGraph_iff G T₀ V₀)
    (forall_congr' fun Z ↦ imp_congr_left (isHole_brickGraph_iff G T₀ Z))

/-- Any two maximum holes in `T₀` have the same `vcount`. -/
theorem IsMaxHole.vcount_eq {G : SimpleGraph V} {T₀ V₁ V₂ : Brick V}
    (h₁ : IsMaxHole G T₀ V₁) (h₂ : IsMaxHole G T₀ V₂) : V₁.vcount = V₂.vcount :=
  Nat.le_antisymm (h₂.2 V₁ h₁.1) (h₁.2 V₂ h₂.1)

/-- Whenever `T₀` contains at least one hole, `T₀` contains a maximum hole. -/
theorem exists_isMaxHole {G : SimpleGraph V} {T₀ : Brick V} (hex : ∃ V₀, IsHole G T₀ V₀) :
    ∃ V₀, IsMaxHole G T₀ V₀ := by
  let S : Set ℕ := {n : ℕ | ∃ V₀ : Brick V, IsHole G T₀ V₀ ∧ V₀.vcount = n}
  obtain ⟨W, hW⟩ := hex; have hne : S.Nonempty := ⟨W.vcount, W, hW, rfl⟩
  have hbdd : BddAbove S := ⟨T₀.vcount, fun _ ⟨Z, hZ, hn⟩ ↦
    hn ▸ hZ.vcount_le_vcount_sub_two.trans (Nat.sub_le _ _)⟩
  obtain ⟨V₀, hV₀, hv⟩ := Nat.sSup_mem hne hbdd
  exact ⟨V₀, hV₀, fun Z hZ ↦ hv ▸ le_csSup hbdd ⟨Z, hZ, rfl⟩⟩

/-- The *vertical auxiliary brick* $(\mathrm{row}(T_0) \setminus \mathrm{row}(T)) \times
\mathrm{col}(T)$ induced by a proper sub-brick `T` of `T₀`. -/
@[expose] noncomputable def vertAux (T₀ T : Brick V) (h : IsProperBrick T T₀) : Brick V where
  row := by classical exact T₀.row \ T.row
  col := T.col
  row_nonempty := by classical exact Finset.sdiff_nonempty.mpr h.1.not_subset
  col_nonempty := T.col_nonempty
  disjoint := by classical exact (T₀.disjoint.mono_left h.2.subset).mono_right Finset.sdiff_subset

@[simp] theorem vertAux_row [DecidableEq V] (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    (vertAux T₀ T h).row = T₀.row \ T.row := by unfold vertAux; convert rfl

@[simp] theorem vertAux_col (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    (vertAux T₀ T h).col = T.col := rfl

/-- `vertAux T₀ T h` is a sub-brick of `T₀`. -/
theorem isSubBrick_vertAux (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    IsSubBrick (vertAux T₀ T h) T₀ := by classical exact ⟨by simp [Finset.sdiff_subset], h.2.subset⟩

@[simp] theorem vertAux_vcount (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    (vertAux T₀ T h).vcount = T₀.row.card - T.row.card + T.col.card := by
  classical simp [Brick.vcount_def, Finset.card_sdiff_of_subset h.1.subset]

/-- The *horizontal auxiliary brick* $\mathrm{row}(T) \times (\mathrm{col}(T_0) \setminus
\mathrm{col}(T))$ induced by a proper sub-brick `T` of `T₀`. -/
@[expose] noncomputable def horizAux (T₀ T : Brick V) (h : IsProperBrick T T₀) : Brick V where
  row := T.row
  col := by classical exact T₀.col \ T.col
  row_nonempty := T.row_nonempty
  col_nonempty := by classical exact Finset.sdiff_nonempty.mpr h.2.not_subset
  disjoint := by classical exact (T₀.disjoint.mono_left Finset.sdiff_subset).mono_right h.1.subset

@[simp] theorem horizAux_row (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    (horizAux T₀ T h).row = T.row := rfl

@[simp] theorem horizAux_col [DecidableEq V] (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    (horizAux T₀ T h).col = T₀.col \ T.col := by unfold horizAux; convert rfl

/-- `horizAux T₀ T h` is a sub-brick of `T₀`. -/
theorem isSubBrick_horizAux (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    IsSubBrick (horizAux T₀ T h) T₀ := by
  classical exact ⟨h.1.subset, by simp [Finset.sdiff_subset]⟩

@[simp] theorem horizAux_vcount (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    (horizAux T₀ T h).vcount = T.row.card + (T₀.col.card - T.col.card) := by
  classical simp [Brick.vcount_def, Finset.card_sdiff_of_subset h.2.subset]

theorem vertAux_transpose_eq_transpose_horizAux (T₀ T : Brick V) (h : IsProperBrick T T₀)
    (ht : IsProperBrick T.transpose T₀.transpose := isProperBrick_transpose_iff.mpr h) :
    vertAux T₀.transpose T.transpose ht = (horizAux T₀ T h).transpose := by classical ext <;> simp

theorem horizAux_transpose_eq_transpose_vertAux (T₀ T : Brick V) (h : IsProperBrick T T₀)
    (ht : IsProperBrick T.transpose T₀.transpose := isProperBrick_transpose_iff.mpr h) :
    horizAux T₀.transpose T.transpose ht = (vertAux T₀ T h).transpose := by classical ext <;> simp

/-- The *remote mate* $(\mathrm{row}(T_0) \setminus \mathrm{row}(T)) \times
(\mathrm{col}(T_0) \setminus \mathrm{col}(T))$ of a proper sub-brick `T` inside `T₀`. -/
@[expose] noncomputable def remoteMate (T₀ T : Brick V) (h : IsProperBrick T T₀) : Brick V where
  row := by classical exact T₀.row \ T.row
  col := by classical exact T₀.col \ T.col
  row_nonempty := by classical exact Finset.sdiff_nonempty.mpr h.1.not_subset
  col_nonempty := by classical exact Finset.sdiff_nonempty.mpr h.2.not_subset
  disjoint := by classical exact T₀.disjoint.mono Finset.sdiff_subset Finset.sdiff_subset

@[simp] theorem remoteMate_row [DecidableEq V] (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    (remoteMate T₀ T h).row = T₀.row \ T.row := by unfold remoteMate; convert rfl

@[simp] theorem remoteMate_col [DecidableEq V] (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    (remoteMate T₀ T h).col = T₀.col \ T.col := by unfold remoteMate; convert rfl

/-- The remote mate of a proper sub-brick is again a proper sub-brick of `T₀`. -/
theorem isProperBrick_remoteMate (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    IsProperBrick (remoteMate T₀ T h) T₀ := by
  classical
  obtain ⟨y, hy⟩ := T.row_nonempty; obtain ⟨x, hx⟩ := T.col_nonempty
  exact ⟨(Finset.ssubset_iff_of_subset (by simp [Finset.sdiff_subset])).mpr
      ⟨y, h.1.subset hy, by simp [hy]⟩,
    (Finset.ssubset_iff_of_subset (by simp [Finset.sdiff_subset])).mpr
      ⟨x, h.2.subset hx, by simp [hx]⟩⟩

@[simp] theorem remoteMate_remoteMate (T₀ T : Brick V) (h : IsProperBrick T T₀)
    (hr : IsProperBrick (remoteMate T₀ T h) T₀ := isProperBrick_remoteMate T₀ T h) :
    remoteMate T₀ (remoteMate T₀ T h) hr = T := by
  classical ext v <;> simp [sdiff_sdiff_eq_self h.1.subset, sdiff_sdiff_eq_self h.2.subset]

/-- The vertex set of `remoteMate T₀ T h` is the complement `T₀.verts \ T.verts`. -/
theorem remoteMate_verts [DecidableEq V] (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    (remoteMate T₀ T h).verts = T₀.verts \ T.verts := by
  ext v; simp only [Brick.mem_verts, remoteMate_col, remoteMate_row, Finset.mem_sdiff]
  exact ⟨fun hv ↦ hv.elim
      (fun ⟨hc₀, hc⟩ ↦ ⟨Or.inl hc₀, fun ht ↦ ht.elim hc
        (T₀.notMem_row_of_mem_col hc₀ ∘ fun hr ↦ h.1.subset hr)⟩)
      (fun ⟨hr₀, hr⟩ ↦ ⟨Or.inr hr₀, fun ht ↦ ht.elim
        (T₀.notMem_col_of_mem_row hr₀ ∘ fun hc ↦ h.2.subset hc) hr⟩),
    fun ⟨hv₀, hnv⟩ ↦ hv₀.elim (fun hc ↦ Or.inl ⟨hc, fun hcT ↦ hnv (Or.inl hcT)⟩)
      (fun hr ↦ Or.inr ⟨hr, fun hrT ↦ hnv (Or.inr hrT)⟩)⟩

@[simp] theorem remoteMate_vcount (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    (remoteMate T₀ T h).vcount = (T₀.row.card - T.row.card) + (T₀.col.card - T.col.card) := by
  classical simp [Brick.vcount_def, Finset.card_sdiff_of_subset h.1.subset,
    Finset.card_sdiff_of_subset h.2.subset]

/-- Complementary `vcount` identity: `T.vcount + (remoteMate T₀ T h).vcount = T₀.vcount`. -/
theorem vcount_add_vcount_remoteMate (T₀ T : Brick V) (h : IsProperBrick T T₀) :
    T.vcount + (remoteMate T₀ T h).vcount = T₀.vcount := by
  have hr := Finset.card_le_card h.1.subset; have hc := Finset.card_le_card h.2.subset
  rw [remoteMate_vcount, Brick.vcount_def, Brick.vcount_def]; omega

theorem remoteMate_transpose (T₀ T : Brick V) (h : IsProperBrick T T₀)
    (ht : IsProperBrick T.transpose T₀.transpose := isProperBrick_transpose_iff.mpr h) :
    remoteMate T₀.transpose T.transpose ht = (remoteMate T₀ T h).transpose := by
  classical ext <;> simp

theorem IsHole.row_subset_sdiff_neighborsInRow [DecidableEq V] {G : SimpleGraph V}
    {T₀ V₀ : Brick V} (h : IsHole G T₀ V₀) :
    V₀.row ⊆ T₀.row \ neighborsInRow G T₀ V₀.col := fun y hy ↦
  Finset.mem_sdiff.mpr ⟨h.1.1.subset hy, fun hny ↦
    let ⟨_, x, hx, hadj⟩ := mem_neighborsInRow.mp hny; h.2 x hx y hy hadj⟩

theorem IsHole.col_subset_sdiff_neighborsInCol [DecidableEq V] {G : SimpleGraph V}
    {T₀ V₀ : Brick V} (h : IsHole G T₀ V₀) :
    V₀.col ⊆ T₀.col \ neighborsInCol G T₀ V₀.row :=
  ((isHole_transpose_iff G T₀ V₀).mpr h).row_subset_sdiff_neighborsInRow

/-- For a maximum hole `V₀` with nonempty `neighborsInRow G T₀ V₀.col`, the vertical auxiliary row
set equals `neighborsInRow G T₀ V₀.col`. -/
theorem IsMaxHole.vertAux_row_eq_neighborsInRow_of_nonempty {G : SimpleGraph V}
    {T₀ V₀ : Brick V} (hmh : IsMaxHole G T₀ V₀)
    (hne : (neighborsInRow G T₀ V₀.col).Nonempty) :
    (vertAux T₀ V₀ hmh.isProperBrick).row = neighborsInRow G T₀ V₀.col := by
  classical
  let Y' : Finset V := T₀.row \ neighborsInRow G T₀ V₀.col
  have hsub : V₀.row ⊆ Y' := hmh.1.row_subset_sdiff_neighborsInRow
  obtain ⟨y₁, hy₁⟩ := hne
  let Z : Brick V := Brick.mk Y' V₀.col (V₀.row_nonempty.mono hsub) V₀.col_nonempty
    (T₀.disjoint.mono hmh.1.1.2.subset Finset.sdiff_subset)
  have hZ : IsHole G T₀ Z :=
    ⟨⟨(Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
        ⟨y₁, neighborsInRow_subset G T₀ V₀.col hy₁, Finset.notMem_sdiff_of_mem_right hy₁⟩,
      hmh.1.1.2⟩,
      fun x hx y hy hadj ↦ (Finset.mem_sdiff.mp hy).2
        (mem_neighborsInRow.mpr ⟨(Finset.mem_sdiff.mp hy).1, x, hx, hadj⟩)⟩
  have hv := hmh.2 Z hZ; rw [Brick.vcount_def, Brick.vcount_def] at hv; dsimp only [Z] at hv
  rw [vertAux_row, Finset.eq_of_subset_of_card_le hsub (by omega),
    sdiff_sdiff_eq_self (neighborsInRow_subset G T₀ V₀.col)]

/-- Under `NoIsolated G T₀`, `(vertAux T₀ V₀ hmh.isProperBrick).row = neighborsInRow G T₀ V₀.col`
for every maximum hole `V₀`. -/
theorem IsMaxHole.vertAux_row_eq_neighborsInRow {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) (hno : NoIsolated G T₀) :
    (vertAux T₀ V₀ hmh.isProperBrick).row = neighborsInRow G T₀ V₀.col :=
  hmh.vertAux_row_eq_neighborsInRow_of_nonempty
    (hno.neighborsInRow_nonempty hmh.1.1.2.subset V₀.col_nonempty)

/-- Under `NoIsolated G T₀`, `(horizAux T₀ V₀ hmh.isProperBrick).col = neighborsInCol G T₀ V₀.row`
for every maximum hole `V₀`. -/
theorem IsMaxHole.horizAux_col_eq_neighborsInCol {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) (hno : NoIsolated G T₀) :
    (horizAux T₀ V₀ hmh.isProperBrick).col = neighborsInCol G T₀ V₀.row := by
  simpa only [vertAux_transpose_eq_transpose_horizAux T₀ V₀ hmh.isProperBrick,
    Brick.transpose_row, Brick.transpose_col, neighborsInRow_transpose] using
    ((isMaxHole_transpose_iff G T₀ V₀).mpr hmh).vertAux_row_eq_neighborsInRow
      ((noIsolated_transpose_iff G T₀).mpr hno)

/-- Under `NoIsolated G T₀`, `V₀.row = T₀.row \ neighborsInRow G T₀ V₀.col` for any maximum hole. -/
theorem IsMaxHole.row_eq_sdiff_neighborsInRow [DecidableEq V] {G : SimpleGraph V}
    {T₀ V₀ : Brick V} (hmh : IsMaxHole G T₀ V₀) (hno : NoIsolated G T₀) :
    V₀.row = T₀.row \ neighborsInRow G T₀ V₀.col := by
  rw [← hmh.vertAux_row_eq_neighborsInRow hno, vertAux_row, sdiff_sdiff_eq_self hmh.1.1.1.subset]

/-- Under `NoIsolated G T₀`, `V₀.col = T₀.col \ neighborsInCol G T₀ V₀.row` for any maximum hole. -/
theorem IsMaxHole.col_eq_sdiff_neighborsInCol [DecidableEq V] {G : SimpleGraph V}
    {T₀ V₀ : Brick V} (hmh : IsMaxHole G T₀ V₀) (hno : NoIsolated G T₀) :
    V₀.col = T₀.col \ neighborsInCol G T₀ V₀.row := by
  rw [← hmh.horizAux_col_eq_neighborsInCol hno, horizAux_col, sdiff_sdiff_eq_self hmh.1.1.2.subset]

/-- Under `NoIsolated G T₀`, `vertAux` of any maximum hole has no isolated vertices. -/
theorem IsMaxHole.noIsolated_vertAux {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) (hno : NoIsolated G T₀) :
    NoIsolated G (vertAux T₀ V₀ hmh.isProperBrick) := by
  have hrow := hmh.vertAux_row_eq_neighborsInRow hno
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨y, hy₀, hadj⟩ := hno.1 x (hmh.1.1.2.subset (vertAux_col T₀ V₀ _ ▸ hx))
    exact ⟨y, hrow.symm ▸ mem_neighborsInRow.mpr ⟨hy₀, x, hx, hadj⟩, hadj⟩
  · obtain ⟨_, x, hx, hadj⟩ := mem_neighborsInRow.mp (hrow ▸ hy); exact ⟨x, hx, hadj⟩

/-- Under `NoIsolated G T₀`, `horizAux` of any maximum hole has no isolated vertices. -/
theorem IsMaxHole.noIsolated_horizAux {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) (hno : NoIsolated G T₀) :
    NoIsolated G (horizAux T₀ V₀ hmh.isProperBrick) := by
  have haux := ((isMaxHole_transpose_iff G T₀ V₀).mpr hmh).noIsolated_vertAux
    ((noIsolated_transpose_iff G T₀).mpr hno)
  rwa [vertAux_transpose_eq_transpose_horizAux T₀ V₀ hmh.isProperBrick,
    noIsolated_transpose_iff] at haux

end HolesAndPartition

section ProperIndepSets

variable {V : Type*}

/-- A subset `F ⊆ T₀.verts` is a *proper independent set* of `T₀` with respect to `G` if `F` is
independent in `brickGraph G T₀`, meets both `T₀.col` and `T₀.row`, and contains neither `T₀.col`
nor `T₀.row`. -/
def IsProperIndepSet (G : SimpleGraph V) (T₀ : Brick V) (F : Finset V) : Prop := by
  classical exact F ⊆ T₀.verts ∧ (brickGraph G T₀).IsIndepSet (F : Set V) ∧
    (F ∩ T₀.col).Nonempty ∧ (F ∩ T₀.row).Nonempty ∧ ¬ T₀.col ⊆ F ∧ ¬ T₀.row ⊆ F

theorem isProperIndepSet_iff [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    {F : Finset V} :
    IsProperIndepSet G T₀ F ↔ F ⊆ T₀.verts ∧ (brickGraph G T₀).IsIndepSet (F : Set V) ∧
      (F ∩ T₀.col).Nonempty ∧ (F ∩ T₀.row).Nonempty ∧ ¬ T₀.col ⊆ F ∧ ¬ T₀.row ⊆ F := by
  unfold IsProperIndepSet; convert Iff.rfl

/-- Under `IsBipartiteBrick G T₀`, `IsProperIndepSet G T₀ F` is equivalent to independence in `G`
together with the properness conditions on `F`. -/
theorem IsBipartiteBrick.isProperIndepSet_iff [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    {F : Finset V} (hbip : IsBipartiteBrick G T₀) :
    IsProperIndepSet G T₀ F ↔ F ⊆ T₀.verts ∧ G.IsIndepSet (F : Set V) ∧
      (F ∩ T₀.col).Nonempty ∧ (F ∩ T₀.row).Nonempty ∧ ¬ T₀.col ⊆ F ∧ ¬ T₀.row ⊆ F := by
  rw [Papers.arxiv_2608_20051.isProperIndepSet_iff]
  exact and_congr_right fun hsub ↦ and_congr_left fun _ ↦
    ⟨fun hind u hu v hv hne hadj ↦ hind hu hv hne ⟨hadj, hbip (hsub hu) (hsub hv) hadj⟩,
      fun hind u hu v hv hne hadj ↦ hind hu hv hne hadj.1⟩

/-- `IsMaxProperIndepSet G T₀ F` states that `F` maximizes cardinality among proper independent
sets in `T₀`. -/
@[expose] def IsMaxProperIndepSet (G : SimpleGraph V) (T₀ : Brick V) (F : Finset V) : Prop :=
  IsProperIndepSet G T₀ F ∧ ∀ F' : Finset V, IsProperIndepSet G T₀ F' → F'.card ≤ F.card

theorem isMaxProperIndepSet_def (G : SimpleGraph V) (T₀ : Brick V) (F : Finset V) :
    IsMaxProperIndepSet G T₀ F ↔
      IsProperIndepSet G T₀ F ∧ ∀ F' : Finset V, IsProperIndepSet G T₀ F' → F'.card ≤ F.card :=
  Iff.rfl

private lemma hole_of_isProperIndepSet [DecidableEq V] {G : SimpleGraph V} {T₀ : Brick V}
    {F : Finset V} (hF : IsProperIndepSet G T₀ F) :
    IsHole G T₀ (T₀.inducedBy F (isProperIndepSet_iff.mp hF).2.2.2.1
      (isProperIndepSet_iff.mp hF).2.2.1) := by
  obtain ⟨_, hind, _, _, hncol, hnrow⟩ := isProperIndepSet_iff.mp hF
  refine ⟨⟨⟨Finset.inter_subset_right, fun hr ↦ hnrow (hr.trans Finset.inter_subset_left)⟩,
      ⟨Finset.inter_subset_right, fun hc ↦ hncol (hc.trans Finset.inter_subset_left)⟩⟩,
    fun x hx y hy hadj ↦ ?_⟩
  obtain ⟨hxF, hxC⟩ := Finset.mem_inter.mp hx; obtain ⟨hyF, hyR⟩ := Finset.mem_inter.mp hy
  exact hind hxF hyF (fun hxy ↦ T₀.notMem_row_of_mem_col hxC (hxy ▸ hyR)) ⟨hadj, Or.inl ⟨hxC, hyR⟩⟩

private lemma isProperIndepSet_verts_of_isHole {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hV₀ : IsHole G T₀ V₀) : IsProperIndepSet G T₀ V₀.verts := by
  classical
  have hcol := hV₀.1.isSubBrick.verts_inter_col; have hrow := hV₀.1.isSubBrick.verts_inter_row
  rw [isProperIndepSet_iff, hcol, hrow]
  refine ⟨hV₀.1.isSubBrick.verts_subset, fun u hu v hv _ hadj ↦ ?_,
    V₀.col_nonempty, V₀.row_nonempty,
    fun hc ↦ hV₀.1.2.not_subset (hcol ▸ Finset.subset_inter hc Finset.Subset.rfl),
    fun hr ↦ hV₀.1.1.not_subset (hrow ▸ Finset.subset_inter hr Finset.Subset.rfl)⟩
  rcases hadj.2 with ⟨huC₀, hvR₀⟩ | ⟨huR₀, hvC₀⟩
  · exact hV₀.2 u (hcol ▸ Finset.mem_inter.mpr ⟨hu, huC₀⟩)
      v (hrow ▸ Finset.mem_inter.mpr ⟨hv, hvR₀⟩) hadj.1
  · exact hV₀.2 v (hcol ▸ Finset.mem_inter.mpr ⟨hv, hvC₀⟩)
      u (hrow ▸ Finset.mem_inter.mpr ⟨hu, huR₀⟩) hadj.1.symm

/-- Canonical bijection between proper independent sets `F` of `T₀` and holes `V₀` in `T₀`. -/
@[expose] noncomputable def pisEquivHole (G : SimpleGraph V) (T₀ : Brick V) :
    {F : Finset V // IsProperIndepSet G T₀ F} ≃ {V₀ : Brick V // IsHole G T₀ V₀} where
  toFun F := by
    classical exact ⟨T₀.inducedBy F.1 (isProperIndepSet_iff.mp F.2).2.2.2.1
      (isProperIndepSet_iff.mp F.2).2.2.1, by exact hole_of_isProperIndepSet F.2⟩
  invFun V₀ := ⟨V₀.1.verts, by exact isProperIndepSet_verts_of_isHole V₀.2⟩
  left_inv F := by
    classical exact Subtype.ext (Brick.inducedBy_verts_of_subset (isProperIndepSet_iff.mp F.2).1
      _ _)
  right_inv V₀ := by
    classical exact Subtype.ext (Brick.ext V₀.2.1.isSubBrick.verts_inter_row
      V₀.2.1.isSubBrick.verts_inter_col)

@[simp] theorem pisEquivHole_apply_row [DecidableEq V] (G : SimpleGraph V) (T₀ : Brick V)
    (F : {F : Finset V // IsProperIndepSet G T₀ F}) :
    (pisEquivHole G T₀ F).1.row = F.1 ∩ T₀.row := by unfold pisEquivHole; dsimp; convert rfl

@[simp] theorem pisEquivHole_apply_col [DecidableEq V] (G : SimpleGraph V) (T₀ : Brick V)
    (F : {F : Finset V // IsProperIndepSet G T₀ F}) :
    (pisEquivHole G T₀ F).1.col = F.1 ∩ T₀.col := by unfold pisEquivHole; dsimp; convert rfl

@[simp] theorem pisEquivHole_apply_verts (G : SimpleGraph V) (T₀ : Brick V)
    (F : {F : Finset V // IsProperIndepSet G T₀ F}) : (pisEquivHole G T₀ F).1.verts = F.1 :=
  congrArg Subtype.val ((pisEquivHole G T₀).symm_apply_apply F)

@[simp] theorem pisEquivHole_symm_apply (G : SimpleGraph V) (T₀ : Brick V)
    (V₀ : {V₀ : Brick V // IsHole G T₀ V₀}) : ((pisEquivHole G T₀).symm V₀).1 = V₀.1.verts := rfl

/-- `pisEquivHole` preserves size: `(pisEquivHole G T₀ F).1.vcount = F.1.card`. -/
theorem card_eq_vcount (G : SimpleGraph V) (T₀ : Brick V)
    (F : {F : Finset V // IsProperIndepSet G T₀ F}) :
    (pisEquivHole G T₀ F).1.vcount = F.1.card := by
  rw [← Brick.card_verts_eq_vcount, pisEquivHole_apply_verts]

/-- Bijection between maximum proper independent sets (MPIS) and maximum holes (MH) in `T₀`. -/
@[expose] noncomputable def mpisEquivMaxHole (G : SimpleGraph V) (T₀ : Brick V) :
    {F : Finset V // IsMaxProperIndepSet G T₀ F} ≃ {V₀ : Brick V // IsMaxHole G T₀ V₀} where
  toFun F := ⟨(pisEquivHole G T₀ ⟨F.1, F.2.1⟩).1, by
    refine ⟨(pisEquivHole G T₀ ⟨F.1, F.2.1⟩).2, fun Z hZ ↦ ?_⟩
    rw [card_eq_vcount, ← Brick.card_verts_eq_vcount]
    exact F.2.2 Z.verts ((pisEquivHole G T₀).symm ⟨Z, hZ⟩).2⟩
  invFun V₀ := ⟨V₀.1.verts, by
    refine ⟨((pisEquivHole G T₀).symm ⟨V₀.1, V₀.2.1⟩).2, fun F' hF' ↦ ?_⟩
    rw [Brick.card_verts_eq_vcount, ← card_eq_vcount G T₀ ⟨F', hF'⟩]
    exact V₀.2.2 _ (pisEquivHole G T₀ ⟨F', hF'⟩).2⟩
  left_inv F := by exact Subtype.ext (pisEquivHole_apply_verts G T₀ ⟨F.1, F.2.1⟩)
  right_inv V₀ := by
    apply Subtype.ext; dsimp
    exact congrArg Subtype.val ((pisEquivHole G T₀).apply_symm_apply ⟨V₀.1, V₀.2.1⟩)

@[simp] theorem mpisEquivMaxHole_apply_verts (G : SimpleGraph V) (T₀ : Brick V)
    (F : {F : Finset V // IsMaxProperIndepSet G T₀ F}) : (mpisEquivMaxHole G T₀ F).1.verts = F.1 :=
  pisEquivHole_apply_verts G T₀ ⟨F.1, F.2.1⟩
@[simp] theorem mpisEquivMaxHole_symm_apply (G : SimpleGraph V) (T₀ : Brick V)
    (V₀ : {V₀ : Brick V // IsMaxHole G T₀ V₀}) :
    ((mpisEquivMaxHole G T₀).symm V₀).1 = V₀.1.verts := rfl

/-- Maximum cardinality $\alpha_p(G, T_0)$ of a proper independent set in `T₀` (`0` if none). -/
@[expose] noncomputable def alphaP (G : SimpleGraph V) (T₀ : Brick V) : ℕ :=
  sSup {n : ℕ | ∃ F : Finset V, IsProperIndepSet G T₀ F ∧ F.card = n}
theorem alphaP_def (G : SimpleGraph V) (T₀ : Brick V) :
    alphaP G T₀ = sSup {n : ℕ | ∃ F : Finset V, IsProperIndepSet G T₀ F ∧ F.card = n} := rfl

/-- Maximum `vcount` $\alpha_p(T_0)$ of a hole in `T₀` (`0` if none). -/
@[expose] noncomputable def alphaPGrid (G : SimpleGraph V) (T₀ : Brick V) : ℕ :=
  sSup {n : ℕ | ∃ V₀ : Brick V, IsHole G T₀ V₀ ∧ V₀.vcount = n}
theorem alphaPGrid_def (G : SimpleGraph V) (T₀ : Brick V) :
    alphaPGrid G T₀ = sSup {n : ℕ | ∃ V₀ : Brick V, IsHole G T₀ V₀ ∧ V₀.vcount = n} := rfl

/-- Grid and graph proper independence numbers coincide: `alphaPGrid G T₀ = alphaP G T₀`. -/
theorem alphaPGrid_eq_alphaP (G : SimpleGraph V) (T₀ : Brick V) :
    alphaPGrid G T₀ = alphaP G T₀ := by
  unfold alphaPGrid alphaP; congr 1; ext n
  exact ⟨fun ⟨V₀, hV₀, hn⟩ ↦ ⟨V₀.verts, ((pisEquivHole G T₀).symm ⟨V₀, hV₀⟩).2,
      hn ▸ Brick.card_verts_eq_vcount V₀⟩,
    fun ⟨F, hF, hn⟩ ↦ ⟨(pisEquivHole G T₀ ⟨F, hF⟩).1, (pisEquivHole G T₀ ⟨F, hF⟩).2,
      hn ▸ card_eq_vcount G T₀ ⟨F, hF⟩⟩⟩

private lemma bddAbove_hole_vcounts (G : SimpleGraph V) (T₀ : Brick V) :
    BddAbove {n : ℕ | ∃ V₀ : Brick V, IsHole G T₀ V₀ ∧ V₀.vcount = n} :=
  ⟨T₀.vcount, fun _ ⟨_, hZ, hn⟩ ↦ hn ▸ hZ.vcount_le_vcount_sub_two.trans (Nat.sub_le _ _)⟩

/-- Every hole `V₀` in `T₀` satisfies `V₀.vcount ≤ alphaP G T₀`. -/
theorem IsHole.vcount_le_alphaP {G : SimpleGraph V} {T₀ V₀ : Brick V} (h : IsHole G T₀ V₀) :
    V₀.vcount ≤ alphaP G T₀ := by
  rw [← alphaPGrid_eq_alphaP]; exact le_csSup (bddAbove_hole_vcounts G T₀) ⟨V₀, h, rfl⟩

/-- Upper-bound characterization of `alphaP`: `alphaP G T₀ ≤ k` iff every hole has `vcount ≤ k`. -/
theorem alphaP_le_iff {G : SimpleGraph V} {T₀ : Brick V} {k : ℕ} :
    alphaP G T₀ ≤ k ↔ ∀ V₀, IsHole G T₀ V₀ → V₀.vcount ≤ k := by
  rw [← alphaPGrid_eq_alphaP]
  exact ⟨fun h V₀ hV₀ ↦ (le_csSup (bddAbove_hole_vcounts G T₀) ⟨V₀, hV₀, rfl⟩).trans h,
    fun h ↦ csSup_le' fun _ ⟨V₀, hV₀, hn⟩ ↦ hn ▸ h V₀ hV₀⟩

/-- `alphaP G T₀ = 0` holds if and only if `T₀` contains no holes. -/
theorem alphaP_eq_zero_iff (G : SimpleGraph V) (T₀ : Brick V) :
    alphaP G T₀ = 0 ↔ ¬ ∃ V₀, IsHole G T₀ V₀ := by
  rw [← Nat.le_zero, alphaP_le_iff]
  exact ⟨fun h ⟨V₀, hV₀⟩ ↦ by have := V₀.two_le_vcount; have := h V₀ hV₀; omega,
    fun h V₀ hV₀ ↦ (h ⟨V₀, hV₀⟩).elim⟩

/-- Under `NoIsolated G T₀`, `alphaP G T₀ = 0` holds iff `T₀` is a complete bipartite brick. -/
theorem alphaP_eq_zero_iff_isCompleteBipartiteBrick {G : SimpleGraph V} {T₀ : Brick V}
    (hno : NoIsolated G T₀) : alphaP G T₀ = 0 ↔ IsCompleteBipartiteBrick G T₀ := by
  rw [alphaP_eq_zero_iff, exists_hole_iff_not_isCompleteBipartiteBrick hno, not_not]

/-- Every maximum hole in `T₀` has `vcount = alphaP G T₀`. -/
theorem IsMaxHole.vcount_eq_alphaP {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (hmh : IsMaxHole G T₀ V₀) : V₀.vcount = alphaP G T₀ :=
  Nat.le_antisymm hmh.1.vcount_le_alphaP (alphaP_le_iff.mpr hmh.2)

/-- A hole `V₀` in `T₀` is a maximum hole if and only if `V₀.vcount = alphaP G T₀`. -/
theorem isMaxHole_iff_vcount_eq_alphaP {G : SimpleGraph V} {T₀ V₀ : Brick V}
    (h : IsHole G T₀ V₀) : IsMaxHole G T₀ V₀ ↔ V₀.vcount = alphaP G T₀ :=
  ⟨IsMaxHole.vcount_eq_alphaP, fun heq ↦ ⟨h, heq ▸ fun _ hZ ↦ hZ.vcount_le_alphaP⟩⟩

/-- When `T₀` contains at least one hole, `2 ≤ alphaP G T₀`. -/
theorem two_le_alphaP_of_exists_hole {G : SimpleGraph V} {T₀ : Brick V}
    (hex : ∃ V₀, IsHole G T₀ V₀) : 2 ≤ alphaP G T₀ :=
  let ⟨V₀, hV₀⟩ := hex; V₀.two_le_vcount.trans hV₀.vcount_le_alphaP

/-- For every brick `T₀`, `alphaP G T₀ ≤ T₀.vcount - 2`. -/
theorem alphaP_le_vcount_sub_two (G : SimpleGraph V) (T₀ : Brick V) :
    alphaP G T₀ ≤ T₀.vcount - 2 := alphaP_le_iff.mpr fun _ h ↦ h.vcount_le_vcount_sub_two

@[simp] theorem alphaP_transpose (G : SimpleGraph V) (T₀ : Brick V) :
    alphaP G T₀.transpose = alphaP G T₀ := by
  refine Nat.le_antisymm (alphaP_le_iff.mpr fun V₀ hV₀ ↦ ?_) (alphaP_le_iff.mpr fun V₀ hV₀ ↦ ?_)
  · have h' : IsHole G T₀ V₀.transpose := by
      simpa only [Brick.transpose_transpose] using (isHole_transpose_iff G T₀.transpose V₀).mpr hV₀
    simpa only [Brick.vcount_transpose] using h'.vcount_le_alphaP
  · simpa only [Brick.vcount_transpose] using
      ((isHole_transpose_iff G T₀ V₀).mpr hV₀).vcount_le_alphaP

@[simp] theorem alphaP_brickGraph (G : SimpleGraph V) (T₀ : Brick V) :
    alphaP (brickGraph G T₀) T₀ = alphaP G T₀ :=
  Nat.le_antisymm
    (alphaP_le_iff.mpr fun V₀ hV₀ ↦ ((isHole_brickGraph_iff G T₀ V₀).mp hV₀).vcount_le_alphaP)
    (alphaP_le_iff.mpr fun V₀ hV₀ ↦ ((isHole_brickGraph_iff G T₀ V₀).mpr hV₀).vcount_le_alphaP)

end ProperIndepSets

section Characteristic

variable {V : Type*}

/-- The *characteristic* $m = \mathrm{long}(T) - \alpha_p(G, T)$ of a brick `T`. -/
@[expose] noncomputable def characteristic (G : SimpleGraph V) (T : Brick V) : ℤ :=
  (T.long : ℤ) - (alphaP G T : ℤ)

theorem characteristic_def (G : SimpleGraph V) (T : Brick V) :
    characteristic G T = (T.long : ℤ) - (alphaP G T : ℤ) := rfl

/-- When `T.col.card ≤ T.row.card`, `characteristic G T = T.row.card - alphaP G T`. -/
theorem characteristic_of_le {G : SimpleGraph V} {T : Brick V} (h : T.col.card ≤ T.row.card) :
    characteristic G T = (T.row.card : ℤ) - (alphaP G T : ℤ) := by
  rw [characteristic_def, T.long_of_le h]

/-- When `T.row.card ≤ T.col.card`, `characteristic G T = T.col.card - alphaP G T`. -/
theorem characteristic_of_ge {G : SimpleGraph V} {T : Brick V} (h : T.row.card ≤ T.col.card) :
    characteristic G T = (T.col.card : ℤ) - (alphaP G T : ℤ) := by
  rw [characteristic_def, T.long_of_ge h]

@[simp] theorem characteristic_transpose (G : SimpleGraph V) (T : Brick V) :
    characteristic G T.transpose = characteristic G T := by
  simp [characteristic_def, T.long_transpose]
@[simp] theorem characteristic_brickGraph (G : SimpleGraph V) (T : Brick V) :
    characteristic (brickGraph G T) T = characteristic G T := by
  simp [characteristic_def, alphaP_brickGraph G T]

/-- A complete bipartite brick `T` has `characteristic G T = T.long`. -/
theorem characteristic_eq_long_of_isCompleteBipartiteBrick {G : SimpleGraph V} {T : Brick V}
    (hc : IsCompleteBipartiteBrick G T) : characteristic G T = (T.long : ℤ) := by
  have h0 : alphaP G T = 0 := (alphaP_eq_zero_iff G T).mpr fun ⟨V₀, hV₀⟩ ↦ hc.not_isHole V₀ hV₀
  simp [characteristic_def, h0]

/-- The *deficit* $\delta = -\mathrm{characteristic}(G, T)$ of a brick `T`. -/
@[expose] noncomputable def deficit (G : SimpleGraph V) (T : Brick V) : ℤ := -characteristic G T

theorem deficit_def (G : SimpleGraph V) (T : Brick V) : deficit G T = -characteristic G T := rfl

/-- Explicit difference formula `deficit G T = alphaP G T - T.long`. -/
theorem deficit_eq_sub (G : SimpleGraph V) (T : Brick V) :
    deficit G T = (alphaP G T : ℤ) - (T.long : ℤ) := by
  rw [deficit_def, characteristic_def G T]; omega

@[simp] theorem deficit_transpose (G : SimpleGraph V) (T : Brick V) :
    deficit G T.transpose = deficit G T := by simp [deficit_def, characteristic_transpose G T]
@[simp] theorem deficit_brickGraph (G : SimpleGraph V) (T : Brick V) :
    deficit (brickGraph G T) T = deficit G T := by simp [deficit_def, characteristic_brickGraph G T]
/-- A brick `T` is *$m$-excessive* if `0 < m` and `characteristic G T = m`. -/
@[expose] def IsMExcessive (G : SimpleGraph V) (T : Brick V) (m : ℕ) : Prop :=
  0 < m ∧ characteristic G T = (m : ℤ)
@[simp, grind =] theorem isMExcessive_iff {G : SimpleGraph V} {T : Brick V} {m : ℕ} :
    IsMExcessive G T m ↔ 0 < m ∧ characteristic G T = (m : ℤ) := Iff.rfl
/-- A brick `T` is *excessive* if `0 < characteristic G T`. -/
@[expose] def IsExcessive (G : SimpleGraph V) (T : Brick V) : Prop := 0 < characteristic G T
theorem isExcessive_iff {G : SimpleGraph V} {T : Brick V} :
    IsExcessive G T ↔ 0 < characteristic G T := Iff.rfl
/-- `T` is excessive iff `T` is `m`-excessive for some `m : ℕ`. -/
theorem isExcessive_iff_exists_isMExcessive (G : SimpleGraph V) (T : Brick V) :
    IsExcessive G T ↔ ∃ m : ℕ, IsMExcessive G T m := by
  rw [isExcessive_iff]
  exact ⟨fun h ↦ ⟨(characteristic G T).toNat, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
/-- `T` is excessive iff every hole in `T` has `vcount < T.long`. -/
theorem isExcessive_iff_forall_isHole_vcount_lt_long (G : SimpleGraph V) (T : Brick V) :
    IsExcessive G T ↔ ∀ V₀, IsHole G T V₀ → V₀.vcount < T.long := by
  have hpos := T.long_pos
  have hle : (0 < characteristic G T) ↔ alphaP G T ≤ T.long - 1 := by rw [characteristic_def]; omega
  rw [isExcessive_iff, hle, alphaP_le_iff]; exact forall₂_congr fun _ _ ↦ by omega
/-- Every complete bipartite brick is excessive. -/
theorem IsCompleteBipartiteBrick.isExcessive {G : SimpleGraph V} {T : Brick V}
    (hc : IsCompleteBipartiteBrick G T) : IsExcessive G T := by
  rw [isExcessive_iff, characteristic_eq_long_of_isCompleteBipartiteBrick hc]
  exact Int.ofNat_lt.mpr T.long_pos
@[simp] theorem isExcessive_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    IsExcessive G T.transpose ↔ IsExcessive G T := by
  simp [isExcessive_iff, characteristic_transpose G T]
@[simp] theorem isExcessive_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    IsExcessive (brickGraph G T) T ↔ IsExcessive G T := by
  simp [isExcessive_iff, characteristic_brickGraph G T]
/-- A brick `T` is *liminal* if `characteristic G T = 0`. -/
@[expose] def IsLiminal (G : SimpleGraph V) (T : Brick V) : Prop := characteristic G T = 0
theorem isLiminal_iff {G : SimpleGraph V} {T : Brick V} :
    IsLiminal G T ↔ characteristic G T = 0 := Iff.rfl
/-- `T` is liminal iff all holes in `T` have `vcount ≤ T.long` and some hole attains `T.long`. -/
theorem isLiminal_iff_holes (G : SimpleGraph V) (T : Brick V) :
    IsLiminal G T ↔
      (∃ V₀, IsHole G T V₀ ∧ V₀.vcount = T.long) ∧ ∀ V₀, IsHole G T V₀ → V₀.vcount ≤ T.long := by
  have hpos := T.long_pos
  have heq : (characteristic G T = 0) ↔ alphaP G T = T.long := by rw [characteristic_def]; omega
  rw [isLiminal_iff, heq]
  refine ⟨fun ha ↦ ?_, fun ⟨⟨V₀, hV₀, hv⟩, hall⟩ ↦
    Nat.le_antisymm (alphaP_le_iff.mpr hall) (hv ▸ hV₀.vcount_le_alphaP)⟩
  have hex : ∃ V₀, IsHole G T V₀ := by
    by_contra hno; have h0 := (alphaP_eq_zero_iff G T).mpr hno; omega
  obtain ⟨V₀, hmh⟩ := exists_isMaxHole hex
  exact ⟨⟨V₀, hmh.1, hmh.vcount_eq_alphaP.trans ha⟩, alphaP_le_iff.mp ha.le⟩
@[simp] theorem isLiminal_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    IsLiminal G T.transpose ↔ IsLiminal G T := by
  simp [isLiminal_iff, characteristic_transpose G T]
@[simp] theorem isLiminal_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    IsLiminal (brickGraph G T) T ↔ IsLiminal G T := by
  simp [isLiminal_iff, characteristic_brickGraph G T]
/-- A brick `T` is *deficient* if `characteristic G T < 0`. -/
@[expose] def IsDeficient (G : SimpleGraph V) (T : Brick V) : Prop := characteristic G T < 0
theorem isDeficient_iff {G : SimpleGraph V} {T : Brick V} :
    IsDeficient G T ↔ characteristic G T < 0 := Iff.rfl
/-- `T` is deficient iff `T` contains a hole with `T.long < V₀.vcount`. -/
theorem isDeficient_iff_exists_isHole_long_lt_vcount (G : SimpleGraph V) (T : Brick V) :
    IsDeficient G T ↔ ∃ V₀, IsHole G T V₀ ∧ T.long < V₀.vcount := by
  have hlt : (characteristic G T < 0) ↔ ¬ alphaP G T ≤ T.long := by rw [characteristic_def]; omega
  rw [isDeficient_iff, hlt, alphaP_le_iff]; push Not; rfl
@[simp] theorem isDeficient_transpose_iff (G : SimpleGraph V) (T : Brick V) :
    IsDeficient G T.transpose ↔ IsDeficient G T := by
  simp [isDeficient_iff, characteristic_transpose G T]
@[simp] theorem isDeficient_brickGraph_iff (G : SimpleGraph V) (T : Brick V) :
    IsDeficient (brickGraph G T) T ↔ IsDeficient G T := by
  simp [isDeficient_iff, characteristic_brickGraph G T]
/-- Mutually exclusive and exhaustive characteristic trichotomy for any brick `T`. -/
theorem characteristic_trichotomy (G : SimpleGraph V) (T : Brick V) :
    (IsExcessive G T ∧ ¬ IsLiminal G T ∧ ¬ IsDeficient G T) ∨
      (¬ IsExcessive G T ∧ IsLiminal G T ∧ ¬ IsDeficient G T) ∨
      (¬ IsExcessive G T ∧ ¬ IsLiminal G T ∧ IsDeficient G T) := by
  simp only [isExcessive_iff (G := G) (T := T), isLiminal_iff, isDeficient_iff]; omega
/-- A brick `T` is non-excessive if and only if `0 ≤ deficit G T`. -/
theorem not_isExcessive_iff_nonneg_deficit (G : SimpleGraph V) (T : Brick V) :
    ¬ IsExcessive G T ↔ 0 ≤ deficit G T := by rw [isExcessive_iff, deficit_def G T]; omega
end Characteristic
end Papers.arxiv_2608_20051
