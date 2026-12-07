module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import CslibFrontier.DataStructure.AVLTree.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Strictly Output-Sensitive Color Frequency Reporting

Core mathematical carriers, query specifications, step-counted computation monad, balanced
search-tree helpers, and the color-accumulator table for `arXiv:2603.11898`
("On strictly output sensitive color frequency reporting" by Erwin Glazenburg and Frank Staals).

## Main definitions

* `ColoredPoint`, `PointSet`: colored and weighted points in `d`-dimensional linearly ordered space.
* `DominanceQuery`, `AxisRange`, `BoxQuery`, `ThreeSidedQuery`: dominance, general `i`-sided
  axis-aligned box, and 3-sided 2D query ranges (`sec:Preliminaries`).
* `colorWeight`, `activeColors`, `outputComplexity`, `CorrectReport`: exact color frequency and
  weighted color reporting specifications.
* `Timed`: explicit step-counted value wrapper `(val, steps)` for transparent time analysis.
* `BalancedBST`: static balanced binary search tree with pointer-hop step counts.
* `ColorAcc`: pointer-machine color-accumulator table with `O(1)` update and `O(k)` report/reset.
* `mergeSortTimed`: explicit step-counted merge sort with `O(n log n)` bound.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Colored and weighted points -/

/-- A point in `d`-dimensional space over coordinate type `α`, carrying a color in `Fin φ`
and a weight in `W`. For unweighted color frequency reporting, `W = ℕ` and every point has
weight `1`. -/
@[ext]
public structure ColoredPoint (d φ : ℕ) (α : Type*) (W : Type*) where
  /-- Coordinate vector in `α^d`. -/
  coord : Fin d → α
  /-- Color index in `Fin φ`. -/
  color : Fin φ
  /-- Weight in the commutative monoid `W`. -/
  weight : W

/-- A finite collection (list) of colored weighted points in `d`-dimensional space. -/
public abbrev PointSet (d φ : ℕ) (α : Type*) (W : Type*) := List (ColoredPoint d φ α W)

/-- Construct an unweighted colored point (weight `1 : ℕ`). -/
@[expose] public def ColoredPoint.unweighted {d φ : ℕ} {α : Type*}
    (coord : Fin d → α) (color : Fin φ) : ColoredPoint d φ α ℕ :=
  ⟨coord, color, 1⟩

/-- Coordinate of an unweighted colored point. -/
@[simp] public theorem ColoredPoint.coord_unweighted {d φ : ℕ} {α : Type*}
    (coord : Fin d → α) (color : Fin φ) : (ColoredPoint.unweighted coord color).coord = coord := rfl

/-- Color of an unweighted colored point. -/
@[simp] public theorem ColoredPoint.color_unweighted {d φ : ℕ} {α : Type*}
    (coord : Fin d → α) (color : Fin φ) : (ColoredPoint.unweighted coord color).color = color := rfl

/-- Weight of an unweighted colored point is `1`. -/
@[simp] public theorem ColoredPoint.weight_unweighted {d φ : ℕ} {α : Type*}
    (coord : Fin d → α) (color : Fin φ) : (ColoredPoint.unweighted coord color).weight = 1 := rfl

/-- Project a `(d + 1)`-dimensional colored point to `d` dimensions by discarding coordinate `0`. -/
@[expose] public def ColoredPoint.dropHead {d φ : ℕ} {α W : Type*}
    (p : ColoredPoint (d + 1) φ α W) : ColoredPoint d φ α W :=
  ⟨fun i ↦ p.coord i.succ, p.color, p.weight⟩

/-- Coordinates of `ColoredPoint.dropHead p`. -/
@[simp] public theorem ColoredPoint.coord_dropHead {d φ : ℕ} {α W : Type*}
    (p : ColoredPoint (d + 1) φ α W) (i : Fin d) : p.dropHead.coord i = p.coord i.succ := rfl

/-- Color of `ColoredPoint.dropHead p`. -/
@[simp] public theorem ColoredPoint.color_dropHead {d φ : ℕ} {α W : Type*}
    (p : ColoredPoint (d + 1) φ α W) : p.dropHead.color = p.color := rfl

/-- Weight of `ColoredPoint.dropHead p`. -/
@[simp] public theorem ColoredPoint.weight_dropHead {d φ : ℕ} {α W : Type*}
    (p : ColoredPoint (d + 1) φ α W) : p.dropHead.weight = p.weight := rfl

/-! ### Query ranges: dominance, `i`-sided boxes, and 3-sided 2D queries -/

/-- A `d`-dimensional dominance query `(-∞, q₀] × ⋯ × (-∞, q_{d-1}]` identified by its corner
point `q : Fin d → α`. -/
@[ext]
public structure DominanceQuery (d : ℕ) (α : Type*) where
  /-- Upper corner of the dominance orthant. -/
  corner : Fin d → α

/-- Membership of a coordinate vector `x` in a dominance query `q`: `∀ i, x i ≤ q.corner i`. -/
@[expose] public def DominanceQuery.contains {d : ℕ} {α : Type*} [LE α]
    (q : DominanceQuery d α) (x : Fin d → α) : Prop :=
  ∀ i : Fin d, x i ≤ q.corner i

/-- Characterization of dominance query membership. -/
public theorem DominanceQuery.contains_iff {d : ℕ} {α : Type*} [LE α]
    (q : DominanceQuery d α) (x : Fin d → α) : q.contains x ↔ ∀ i : Fin d, x i ≤ q.corner i :=
  Iff.rfl

public instance DominanceQuery.decidableContains {d : ℕ} {α : Type*} [LE α]
    [DecidableRel (· ≤ · : α → α → Prop)] (q : DominanceQuery d α) (x : Fin d → α) :
    Decidable (q.contains x) :=
  inferInstanceAs (Decidable (∀ i : Fin d, x i ≤ q.corner i))

/-- Project a `(d + 1)`-dimensional dominance query to `d` dimensions by discarding axis `0`. -/
@[expose] public def DominanceQuery.dropHead {d : ℕ} {α : Type*}
    (q : DominanceQuery (d + 1) α) : DominanceQuery d α :=
  ⟨fun i ↦ q.corner i.succ⟩

/-- Corner coordinates of `DominanceQuery.dropHead q`. -/
@[simp] public theorem DominanceQuery.corner_dropHead {d : ℕ} {α : Type*}
    (q : DominanceQuery (d + 1) α) (i : Fin d) : q.dropHead.corner i = q.corner i.succ := rfl

/-- Specification of which sides of an axis-aligned box are bounded in a single coordinate. -/
public inductive AxisSideSpec : Type where
  /-- Bounded above: `(-∞, b]`. -/
  | upper : AxisSideSpec
  /-- Bounded below: `[a, +∞)`. -/
  | lower : AxisSideSpec
  /-- Bounded on both sides: `[a, b]`. -/
  | both : AxisSideSpec
  deriving DecidableEq, Repr

/-- Number of bounding sides contributed by one coordinate specification (`1` or `2`). -/
@[expose] public def AxisSideSpec.sides : AxisSideSpec → ℕ
  | .upper => 1
  | .lower => 1
  | .both => 2

/-- Upper-bounded axis contributes `1` side. -/
@[simp] public theorem AxisSideSpec.sides_upper : AxisSideSpec.upper.sides = 1 := rfl

/-- Lower-bounded axis contributes `1` side. -/
@[simp] public theorem AxisSideSpec.sides_lower : AxisSideSpec.lower.sides = 1 := rfl

/-- Two-sided axis contributes `2` sides. -/
@[simp] public theorem AxisSideSpec.sides_both : AxisSideSpec.both.sides = 2 := rfl

/-- A one-dimensional interval matching an `AxisSideSpec`. -/
public inductive AxisInterval (α : Type*) : AxisSideSpec → Type _ where
  /-- `(-∞, b]`. -/
  | upper (b : α) : AxisInterval α .upper
  /-- `[a, +∞)`. -/
  | lower (a : α) : AxisInterval α .lower
  /-- `[a, b]`. -/
  | both (a b : α) : AxisInterval α .both

/-- Membership of `x : α` in an `AxisInterval`. -/
@[expose] public def AxisInterval.contains {α : Type*} [LE α] {s : AxisSideSpec}
    (I : AxisInterval α s) (x : α) : Prop :=
  match I with
  | .upper b => x ≤ b
  | .lower a => a ≤ x
  | .both a b => a ≤ x ∧ x ≤ b

/-- Membership in `(-∞, b]`. -/
@[simp] public theorem AxisInterval.contains_upper {α : Type*} [LE α] (b x : α) :
    (AxisInterval.upper b).contains x ↔ x ≤ b := Iff.rfl

/-- Membership in `[a, +∞)`. -/
@[simp] public theorem AxisInterval.contains_lower {α : Type*} [LE α] (a x : α) :
    (AxisInterval.lower a).contains x ↔ a ≤ x := Iff.rfl

/-- Membership in `[a, b]`. -/
public theorem AxisInterval.contains_both {α : Type*} [LE α] (a b x : α) :
    (AxisInterval.both a b).contains x ↔ a ≤ x ∧ x ≤ b := Iff.rfl

public instance AxisInterval.decidableContains {α : Type*} [LE α]
    [DecidableRel (· ≤ · : α → α → Prop)] {s : AxisSideSpec}
    (I : AxisInterval α s) (x : α) : Decidable (I.contains x) := by
  cases I with
  | upper b => exact inferInstanceAs (Decidable (x ≤ b))
  | lower a => exact inferInstanceAs (Decidable (a ≤ x))
  | both a b => exact inferInstanceAs (Decidable (a ≤ x ∧ x ≤ b))

/-- A side-signature for axis-aligned boxes in `d` dimensions. -/
public abbrev BoxSignature (d : ℕ) := Fin d → AxisSideSpec

/-- Total number of bounding sides of a `BoxSignature` (always between `d` and `2 * d`). -/
@[expose] public def BoxSignature.totalSides {d : ℕ} (sig : BoxSignature d) : ℕ :=
  ∑ i : Fin d, (sig i).sides

/-- Sum formula for `BoxSignature.totalSides`. -/
public theorem BoxSignature.totalSides_eq_sum {d : ℕ} (sig : BoxSignature d) :
    sig.totalSides = ∑ i : Fin d, (sig i).sides := rfl

/-- The dominance signature (`(-∞, b_i]` in every coordinate, `d` sides). -/
@[expose] public def BoxSignature.dominance (d : ℕ) : BoxSignature d :=
  fun _ ↦ .upper

/-- The full `2d`-sided axis-aligned box signature (`[a_i, b_i]` in every coordinate). -/
@[expose] public def BoxSignature.fullBox (d : ℕ) : BoxSignature d :=
  fun _ ↦ .both

/-- A `d`-dimensional axis-aligned box matching signature `sig`. -/
public structure BoxQuery (d : ℕ) (α : Type*) (sig : BoxSignature d) where
  /-- Coordinate interval for each axis. -/
  axis : (i : Fin d) → AxisInterval α (sig i)

/-- Membership of a point `x` in an axis-aligned box `Q`. -/
@[expose] public def BoxQuery.contains {d : ℕ} {α : Type*} [LE α] {sig : BoxSignature d}
    (Q : BoxQuery d α sig) (x : Fin d → α) : Prop :=
  ∀ i : Fin d, (Q.axis i).contains (x i)

/-- Characterization of axis-aligned box membership. -/
public theorem BoxQuery.contains_iff {d : ℕ} {α : Type*} [LE α] {sig : BoxSignature d}
    (Q : BoxQuery d α sig) (x : Fin d → α) :
    Q.contains x ↔ ∀ i : Fin d, (Q.axis i).contains (x i) := Iff.rfl

public instance BoxQuery.decidableContains {d : ℕ} {α : Type*} [LE α]
    [DecidableRel (· ≤ · : α → α → Prop)] {sig : BoxSignature d}
    (Q : BoxQuery d α sig) (x : Fin d → α) : Decidable (Q.contains x) :=
  inferInstanceAs (Decidable (∀ i : Fin d, (Q.axis i).contains (x i)))

/-- A 3-sided 2D query `[x₁, x₂] × (-∞, y]` (Section 6). -/
@[ext]
public structure ThreeSidedQuery (α : Type*) where
  /-- Left `x`-bound. -/
  xLo : α
  /-- Right `x`-bound. -/
  xHi : α
  /-- Upper `y`-bound. -/
  yHi : α

/-- Membership of a 2D point `(x, y)` in a 3-sided query `[xLo, xHi] × (-∞, yHi]`. -/
@[expose] public def ThreeSidedQuery.contains {α : Type*} [LE α]
    (q : ThreeSidedQuery α) (x : Fin 2 → α) : Prop :=
  q.xLo ≤ x 0 ∧ x 0 ≤ q.xHi ∧ x 1 ≤ q.yHi

/-- Characterization of 3-sided query membership. -/
public theorem ThreeSidedQuery.contains_iff {α : Type*} [LE α]
    (q : ThreeSidedQuery α) (x : Fin 2 → α) :
    q.contains x ↔ q.xLo ≤ x 0 ∧ x 0 ≤ q.xHi ∧ x 1 ≤ q.yHi := by
  cases q; exact Iff.rfl

public instance ThreeSidedQuery.decidableContains {α : Type*} [LE α]
    [DecidableRel (· ≤ · : α → α → Prop)] (q : ThreeSidedQuery α) (x : Fin 2 → α) :
    Decidable (q.contains x) :=
  inferInstanceAs (Decidable (q.xLo ≤ x 0 ∧ x 0 ≤ q.xHi ∧ x 1 ≤ q.yHi))

/-- Total number of sides of `BoxSignature.dominance d` is `d`. -/
@[simp] public theorem BoxSignature.totalSides_dominance (d : ℕ) :
    (BoxSignature.dominance d).totalSides = d := by
  simp [BoxSignature.totalSides, BoxSignature.dominance, AxisSideSpec.sides]

/-- Total number of sides of `BoxSignature.fullBox d` is `2 * d`. -/
@[simp] public theorem BoxSignature.totalSides_fullBox (d : ℕ) :
    (BoxSignature.fullBox d).totalSides = 2 * d := by
  simp [BoxSignature.totalSides, BoxSignature.fullBox, AxisSideSpec.sides, mul_comm]

/-- Every `BoxSignature d` has between `d` and `2 * d` sides. -/
public theorem BoxSignature.d_le_totalSides_le {d : ℕ} (sig : BoxSignature d) :
    d ≤ sig.totalSides ∧ sig.totalSides ≤ 2 * d := by
  constructor
  · calc
      d = ∑ _i : Fin d, 1 := by simp
      _ ≤ ∑ i : Fin d, (sig i).sides := by
        apply Finset.sum_le_sum
        intro i _
        cases sig i <;> simp [AxisSideSpec.sides]
  · calc
      ∑ i : Fin d, (sig i).sides ≤ ∑ _i : Fin d, 2 := by
        apply Finset.sum_le_sum
        intro i _
        cases sig i <;> simp [AxisSideSpec.sides]
      _ = 2 * d := by simp [mul_comm]

/-! ### Color frequency / weighted color reporting specification -/

/-- Total weight of all points of color `c` in `P` satisfying predicate `inQ`. -/
public def colorWeight {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    (P : PointSet d φ α W) (inQ : (Fin d → α) → Prop) [DecidablePred inQ] (c : Fin φ) : W :=
  ((P.filter fun p ↦ decide (inQ p.coord ∧ p.color = c)).map ColoredPoint.weight).sum

/-- Total weight of color `c` over the empty point set is `0`. -/
@[simp] public theorem colorWeight_nil {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    (inQ : (Fin d → α) → Prop) [DecidablePred inQ] (c : Fin φ) :
    colorWeight ([] : PointSet d φ α W) inQ c = 0 := by
  simp [colorWeight]

/-- `colorWeight` is additive under list append. -/
public theorem colorWeight_append {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    (P₁ P₂ : PointSet d φ α W) (inQ : (Fin d → α) → Prop) [DecidablePred inQ] (c : Fin φ) :
    colorWeight (P₁ ++ P₂) inQ c = colorWeight P₁ inQ c + colorWeight P₂ inQ c := by
  simp [colorWeight, List.filter_append, List.map_append, List.sum_append]

/-- `colorWeight` is invariant under list permutation. -/
public theorem colorWeight_perm {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    {P₁ P₂ : PointSet d φ α W} (h : P₁.Perm P₂)
    (inQ : (Fin d → α) → Prop) [DecidablePred inQ] (c : Fin φ) :
    colorWeight P₁ inQ c = colorWeight P₂ inQ c := by
  exact ((h.filter _).map _).sum_eq

/-- `colorWeight` on a singleton list. -/
public theorem colorWeight_singleton {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    (p : ColoredPoint d φ α W) (inQ : (Fin d → α) → Prop) [DecidablePred inQ] (c : Fin φ) :
    colorWeight [p] inQ c = if inQ p.coord ∧ p.color = c then p.weight else 0 := by
  unfold colorWeight
  by_cases h : inQ p.coord ∧ p.color = c <;> simp [h]

/-- If `P` is partitioned into two lists by a predicate, `colorWeight` splits cleanly. -/
public theorem colorWeight_congr_pred {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    (P : PointSet d φ α W) {inQ₁ inQ₂ : (Fin d → α) → Prop}
    [DecidablePred inQ₁] [DecidablePred inQ₂]
    (h : ∀ p ∈ P, inQ₁ p.coord ↔ inQ₂ p.coord) (c : Fin φ) :
    colorWeight P inQ₁ c = colorWeight P inQ₂ c := by
  unfold colorWeight
  congr 1
  congr 1
  apply List.filter_congr
  intro p hp
  simp [h p hp]

/-- For unweighted points (weight `1 : ℕ`), `colorWeight` equals the frequency count
`|{p ∈ P | inQ p.coord ∧ p.color = c}|`. -/
public theorem colorWeight_unweighted_eq_count {d φ : ℕ} {α : Type*}
    (P : PointSet d φ α ℕ) (hw : ∀ p ∈ P, p.weight = 1)
    (inQ : (Fin d → α) → Prop) [DecidablePred inQ] (c : Fin φ) :
    colorWeight P inQ c = (P.filter fun p ↦ decide (inQ p.coord ∧ p.color = c)).length := by
  unfold colorWeight
  have hmap :
      ((P.filter fun p ↦ decide (inQ p.coord ∧ p.color = c)).map ColoredPoint.weight) =
        List.replicate (P.filter fun p ↦ decide (inQ p.coord ∧ p.color = c)).length 1 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro w hmem
    rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
    exact hw p (List.mem_of_mem_filter hp)
  rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]

/-- The finite set of colors with nonzero total weight in `P ∩ Q`. -/
public def activeColors {d φ : ℕ} {α W : Type*} [AddCommMonoid W] [DecidableEq W]
    (P : PointSet d φ α W) (inQ : (Fin d → α) → Prop) [DecidablePred inQ] : Finset (Fin φ) :=
  Finset.univ.filter fun c ↦ colorWeight P inQ c ≠ 0

/-- Output complexity `k` of a color frequency / weight reporting query: the number of distinct
colors with nonzero total weight in `P ∩ Q`. -/
public def outputComplexity {d φ : ℕ} {α W : Type*} [AddCommMonoid W] [DecidableEq W]
    (P : PointSet d φ α W) (inQ : (Fin d → α) → Prop) [DecidablePred inQ] : ℕ :=
  (activeColors P inQ).card

/-- Output complexity is at most the total number of colors `φ`. -/
public theorem outputComplexity_le_colors {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    [DecidableEq W] (P : PointSet d φ α W) (inQ : (Fin d → α) → Prop) [DecidablePred inQ] :
    outputComplexity P inQ ≤ φ := by
  calc
    (activeColors P inQ).card ≤ (Finset.univ : Finset (Fin φ)).card := Finset.card_filter_le _ _
    _ = φ := Fintype.card_fin φ

/-- Output complexity is monotone with respect to sub-point-sets when weights have no zero-sum
cancellation (in particular for `W = ℕ` or any `CanonicallyOrderedAdd` monoid). -/
public theorem outputComplexity_le_of_subset_nat {d φ : ℕ} {α : Type*}
    {P₁ P₂ : PointSet d φ α ℕ}
    (hsub : ∀ c : Fin φ, ∀ inQ : (Fin d → α) → Prop, [DecidablePred inQ] →
      colorWeight P₁ inQ c ≤ colorWeight P₂ inQ c)
    (inQ : (Fin d → α) → Prop) [DecidablePred inQ] :
    outputComplexity P₁ inQ ≤ outputComplexity P₂ inQ := by
  apply Finset.card_le_card
  intro c hc
  simp only [activeColors, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  have hle := hsub c inQ
  omega

/-- Output complexity is monotone whenever every active color of `(P₁, inQ₁)` is active in
`(P₂, inQ₂)`. -/
public theorem outputComplexity_le_of_colorWeight_imp {d₁ d₂ φ : ℕ} {α₁ α₂ W₁ W₂ : Type*}
    [AddCommMonoid W₁] [DecidableEq W₁] [AddCommMonoid W₂] [DecidableEq W₂]
    {P₁ : PointSet d₁ φ α₁ W₁} {P₂ : PointSet d₂ φ α₂ W₂}
    {inQ₁ : (Fin d₁ → α₁) → Prop} {inQ₂ : (Fin d₂ → α₂) → Prop}
    [DecidablePred inQ₁] [DecidablePred inQ₂]
    (himp : ∀ c : Fin φ, colorWeight P₁ inQ₁ c ≠ 0 → colorWeight P₂ inQ₂ c ≠ 0) :
    outputComplexity P₁ inQ₁ ≤ outputComplexity P₂ inQ₂ := by
  unfold outputComplexity
  apply Finset.card_le_card
  intro c hc
  simp only [activeColors, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact himp c hc

/-- Two queries with identical per-color weights have identical `outputComplexity`. -/
public theorem outputComplexity_congr_colorWeight {d₁ d₂ φ : ℕ} {α₁ α₂ W : Type*}
    [AddCommMonoid W] [DecidableEq W]
    {P₁ : PointSet d₁ φ α₁ W} {P₂ : PointSet d₂ φ α₂ W}
    {inQ₁ : (Fin d₁ → α₁) → Prop} {inQ₂ : (Fin d₂ → α₂) → Prop}
    [DecidablePred inQ₁] [DecidablePred inQ₂]
    (heq : ∀ c : Fin φ, colorWeight P₁ inQ₁ c = colorWeight P₂ inQ₂ c) :
    outputComplexity P₁ inQ₁ = outputComplexity P₂ inQ₂ :=
  le_antisymm
    (outputComplexity_le_of_colorWeight_imp fun c h ↦ by rwa [← heq c])
    (outputComplexity_le_of_colorWeight_imp fun c h ↦ by rwa [heq c])

/-- Specification of a correct color frequency / weight reporting output list `out`:
1. The reported colors are pairwise distinct (`Nodup`),
2. Every reported pair `(c, w)` satisfies `w = colorWeight P inQ c` and `w ≠ 0`,
3. Every active color `c` (with `colorWeight P inQ c ≠ 0`) appears in `out`. -/
public structure CorrectReport {d φ : ℕ} {α W : Type*} [AddCommMonoid W] [DecidableEq W]
    (P : PointSet d φ α W) (inQ : (Fin d → α) → Prop) [DecidablePred inQ]
    (out : List (Fin φ × W)) : Prop where
  /-- Each reported color appears at most once. -/
  nodup_colors : (out.map Prod.fst).Nodup
  /-- Every reported entry has exact nonzero weight. -/
  sound : ∀ c w, (c, w) ∈ out → w = colorWeight P inQ c ∧ w ≠ 0
  /-- Every color with nonzero total weight is reported. -/
  complete : ∀ c, colorWeight P inQ c ≠ 0 → (c, colorWeight P inQ c) ∈ out

/-- A correct report has length equal to `outputComplexity P inQ`. -/
public theorem CorrectReport.length_eq {d φ : ℕ} {α W : Type*} [AddCommMonoid W] [DecidableEq W]
    {P : PointSet d φ α W} {inQ : (Fin d → α) → Prop} [DecidablePred inQ]
    {out : List (Fin φ × W)} (h : CorrectReport P inQ out) :
    out.length = outputComplexity P inQ := by
  have hlen : out.length = (out.map Prod.fst).length := by simp
  rw [hlen, ← List.toFinset_card_of_nodup h.nodup_colors]
  unfold outputComplexity activeColors
  congr 1
  ext c
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨c', w⟩, hmem, rfl⟩
    obtain ⟨heq, hne⟩ := h.sound c' w hmem
    rw [← heq]
    exact hne
  · intro hne
    exact ⟨(c, colorWeight P inQ c), h.complete c hne, rfl⟩

/-! ### Step-counted computation monad `Timed` -/

/-- A computation result paired with an explicit operation/step count. -/
@[ext]
public structure Timed (β : Type*) where
  /-- Computed value. -/
  val : β
  /-- Explicit step count (comparisons, pointer hops, and accumulator operations). -/
  steps : ℕ

/-- Return a value with `0` steps. -/
@[expose] public def Timed.pure {β : Type*} (x : β) : Timed β := ⟨x, 0⟩

/-- Sequential composition accumulating step counts. -/
@[expose] public def Timed.bind {β γ : Type*} (t : Timed β) (f : β → Timed γ) : Timed γ :=
  let r := f t.val
  ⟨r.val, t.steps + r.steps⟩

/-- Charge `k` additional steps to a computation. -/
@[expose] public def Timed.tick {β : Type*} (k : ℕ) (t : Timed β) : Timed β :=
  ⟨t.val, t.steps + k⟩

/-- Map a function over the value of a `Timed` computation without changing step count. -/
@[expose] public def Timed.map {β γ : Type*} (f : β → γ) (t : Timed β) : Timed γ :=
  ⟨f t.val, t.steps⟩

@[simp] public theorem Timed.val_pure {β : Type*} (x : β) : (Timed.pure x).val = x := rfl
@[simp] public theorem Timed.steps_pure {β : Type*} (x : β) : (Timed.pure x).steps = 0 := rfl
@[simp] public theorem Timed.val_bind {β γ : Type*} (t : Timed β) (f : β → Timed γ) :
    (t.bind f).val = (f t.val).val := rfl
@[simp] public theorem Timed.steps_bind {β γ : Type*} (t : Timed β) (f : β → Timed γ) :
    (t.bind f).steps = t.steps + (f t.val).steps := rfl
@[simp] public theorem Timed.val_tick {β : Type*} (k : ℕ) (t : Timed β) :
    (t.tick k).val = t.val := rfl
@[simp] public theorem Timed.steps_tick {β : Type*} (k : ℕ) (t : Timed β) :
    (t.tick k).steps = t.steps + k := rfl
@[simp] public theorem Timed.val_map {β γ : Type*} (f : β → γ) (t : Timed β) :
    (t.map f).val = f t.val := rfl
@[simp] public theorem Timed.steps_map {β γ : Type*} (f : β → γ) (t : Timed β) :
    (t.map f).steps = t.steps := rfl

/-! ### Pointer-machine color accumulator (Gupta et al. 1997 / Section 3) -/

/-- The pointer-machine color-frequency accumulator state: a map of running color totals
plus the list of colors currently carrying a nonzero total (representing the linked list of
non-zero color nodes `μ_c` from Section 3). -/
public structure ColorAcc (φ : ℕ) (W : Type*) where
  /-- Current accumulated total per color. -/
  totals : Fin φ → W
  /-- List of colors that have been touched (with no duplicates). -/
  active : List (Fin φ)

/-- Empty accumulator (all totals `0`, empty active list). -/
@[expose] public def ColorAcc.empty (φ : ℕ) (W : Type*) [Zero W] : ColorAcc φ W :=
  ⟨fun _ ↦ 0, []⟩

/-- Totals of the empty accumulator vanish at every color. -/
@[simp] public theorem ColorAcc.totals_empty (φ : ℕ) (W : Type*) [Zero W] (c : Fin φ) :
    (ColorAcc.empty φ W).totals c = 0 := rfl

/-- Active list of the empty accumulator is empty. -/
@[simp] public theorem ColorAcc.active_empty (φ : ℕ) (W : Type*) [Zero W] :
    (ColorAcc.empty φ W).active = [] := rfl

/-- Invariant of `ColorAcc`: `active` has no duplicates and contains every color with nonzero
total (and only colors that were updated with positive/nonzero increments). -/
public structure ColorAcc.Valid {φ : ℕ} {W : Type*} [Zero W] (acc : ColorAcc φ W) : Prop where
  /-- No duplicate colors in the active list. -/
  nodup : acc.active.Nodup
  /-- Every color with nonzero total is in `active`, and every active color has nonzero total. -/
  mem_iff : ∀ c, c ∈ acc.active ↔ acc.totals c ≠ 0

/-- The empty accumulator is valid. -/
public theorem ColorAcc.valid_empty (φ : ℕ) (W : Type*) [Zero W] :
    (ColorAcc.empty φ W).Valid := by
  exact ⟨List.nodup_nil, fun c ↦ by simp [ColorAcc.empty]⟩

/-- Update the accumulator by adding `w` to color `c` (charging `1` pointer-dereference step),
assuming `acc.totals c + w ≠ 0` whenever `w ≠ 0` (automatic in `ℕ` or any zero-sum-free monoid).
If `acc.totals c + w = 0`, we avoid pushing `c` (or only push when transitioning from `0` to
nonzero). -/
public def ColorAcc.addOne {φ : ℕ} {W : Type*} [AddCommMonoid W] [DecidableEq W]
    (acc : ColorAcc φ W) (c : Fin φ) (w : W) : Timed (ColorAcc φ W) :=
  if w = 0 then
    ⟨acc, 1⟩
  else
    let old := acc.totals c
    let nw := old + w
    let totals' := Function.update acc.totals c nw
    let active' := if old = 0 ∧ nw ≠ 0 then c :: acc.active else acc.active
    ⟨⟨totals', active'⟩, 1⟩

/-- Batch-add a list of `(color, weight)` pairs into the accumulator, charging `1` step per pair. -/
public def ColorAcc.addList {φ : ℕ} {W : Type*} [AddCommMonoid W] [DecidableEq W]
    (acc : ColorAcc φ W) : List (Fin φ × W) → Timed (ColorAcc φ W)
  | [] => Timed.pure acc
  | (c, w) :: rest => (acc.addOne c w).bind fun acc' ↦ acc'.addList rest

/-- Extract all `(color, total)` pairs from the active list (charging `1` step per active color). -/
public def ColorAcc.report {φ : ℕ} {W : Type*} (acc : ColorAcc φ W) : Timed (List (Fin φ × W)) :=
  ⟨acc.active.map fun c ↦ (c, acc.totals c), acc.active.length + 1⟩

/-- Helper lemma: `addOne` preserves validity when addition is cancellation-free at zero
(i.e. `a + b = 0 → a = 0 ∧ b = 0`, which holds for `ℕ` and any `CanonicallyOrderedAdd`). -/
public theorem ColorAcc.addOne_valid {φ : ℕ} {W : Type*} [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    {acc : ColorAcc φ W} (hv : acc.Valid) (c : Fin φ) (w : W) :
    (acc.addOne c w).val.Valid ∧
      (∀ c', (acc.addOne c w).val.totals c' =
        acc.totals c' + if c' = c then w else 0) ∧
      (acc.addOne c w).steps = 1 := by
  by_cases hw : w = 0
  · have hadd : acc.addOne c w = ⟨acc, 1⟩ := by simp [ColorAcc.addOne, hw]
    rw [hadd]
    refine ⟨hv, fun c' ↦ ?_, rfl⟩
    split_ifs <;> simp [hw]
  · have hnw : acc.totals c + w ≠ 0 := by
      intro h0
      exact hw (hzero _ _ h0).2
    by_cases hold : acc.totals c = 0
    · have hnotmem : c ∉ acc.active := by
        rw [hv.mem_iff]
        simp [hold]
      have hadd : acc.addOne c w =
          ⟨⟨Function.update acc.totals c (acc.totals c + w), c :: acc.active⟩, 1⟩ := by
        simp [ColorAcc.addOne, hw, hold]
      rw [hadd]
      refine ⟨⟨List.nodup_cons.mpr ⟨hnotmem, hv.nodup⟩, fun c' ↦ ?_⟩, fun c' ↦ ?_, rfl⟩
      · by_cases hcc : c' = c
        · subst hcc
          simp [Function.update, hnw]
        · simp [Function.update, hcc, hv.mem_iff]
      · by_cases hcc : c' = c
        · subst hcc
          simp [Function.update]
        · simp [Function.update, hcc]
    · have hmem : c ∈ acc.active := (hv.mem_iff c).mpr hold
      have hadd : acc.addOne c w =
          ⟨⟨Function.update acc.totals c (acc.totals c + w), acc.active⟩, 1⟩ := by
        simp [ColorAcc.addOne, hw, hold]
      rw [hadd]
      refine ⟨⟨hv.nodup, fun c' ↦ ?_⟩, fun c' ↦ ?_, rfl⟩
      · by_cases hcc : c' = c
        · subst hcc
          simp [Function.update, hnw, hmem]
        · simp [Function.update, hcc, hv.mem_iff]
      · by_cases hcc : c' = c
        · subst hcc
          simp [Function.update]
        · simp [Function.update, hcc]

/-- `addList` preserves validity, adds the exact list weight per color, and takes `xs.length`
steps. -/
public theorem ColorAcc.addList_spec {φ : ℕ} {W : Type*} [AddCommMonoid W] [DecidableEq W]
    (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    {acc : ColorAcc φ W} (hv : acc.Valid) (xs : List (Fin φ × W)) :
    (acc.addList xs).val.Valid ∧
      (∀ c', (acc.addList xs).val.totals c' =
        acc.totals c' + ((xs.filter fun p ↦ decide (p.1 = c')).map Prod.snd).sum) ∧
      (acc.addList xs).steps = xs.length := by
  induction xs generalizing acc with
  | nil =>
    exact ⟨hv, fun c' ↦ by simp [ColorAcc.addList], rfl⟩
  | cons p rest ih =>
    rcases p with ⟨c, w⟩
    obtain ⟨hv1, htot1, hst1⟩ := ColorAcc.addOne_valid hzero hv c w
    obtain ⟨hv2, htot2, hst2⟩ := ih hv1
    refine ⟨hv2, fun c' ↦ ?_, ?_⟩
    · simp only [ColorAcc.addList, Timed.val_bind, htot2, htot1, List.filter_cons]
      by_cases hcc : c = c'
      · subst hcc
        simp [add_assoc]
      · have hne : c' ≠ c := Ne.symm hcc
        simp [hcc, hne]
    · simp [ColorAcc.addList, hst1, hst2, add_comm]

/-- Reporting a valid `ColorAcc` whose totals equal `colorWeight P inQ` produces a
`CorrectReport` in `outputComplexity P inQ + 1` steps. -/
public theorem ColorAcc.report_correct {d φ : ℕ} {α W : Type*} [AddCommMonoid W] [DecidableEq W]
    {P : PointSet d φ α W} {inQ : (Fin d → α) → Prop} [DecidablePred inQ]
    {acc : ColorAcc φ W} (hv : acc.Valid) (htot : ∀ c, acc.totals c = colorWeight P inQ c) :
    CorrectReport P inQ acc.report.val ∧
      acc.report.steps = outputComplexity P inQ + 1 := by
  have hcorr : CorrectReport P inQ acc.report.val := by
    refine ⟨?_, ?_, ?_⟩
    · have hmap : acc.report.val.map Prod.fst = acc.active := by
        simp [ColorAcc.report, Function.comp_def]
      rw [hmap]
      exact hv.nodup
    · intro c w hmem
      simp only [ColorAcc.report, List.mem_map] at hmem
      rcases hmem with ⟨c', hc', heq⟩
      injection heq with hc hw
      subst hc
      subst hw
      exact ⟨htot c', (hv.mem_iff c').mp hc'⟩
    · intro c hne
      simp only [ColorAcc.report, List.mem_map]
      refine ⟨c, (hv.mem_iff c).mpr (by rw [htot c]; exact hne), ?_⟩
      rw [htot c]
  refine ⟨hcorr, ?_⟩
  have hlen := hcorr.length_eq
  simp only [ColorAcc.report, List.length_map] at hlen ⊢
  omega

/-! ### Explicit step-counted merge sort -/

/-- Merge two sorted lists by key `key : β → α`, charging `1` step per element emitted. -/
public def mergeTimed {α β : Type*} [LinearOrder α] (key : β → α) :
    List β → List β → Timed (List β)
  | [], ys => ⟨ys, ys.length⟩
  | xs, [] => ⟨xs, xs.length⟩
  | x :: xs, y :: ys =>
    if key x ≤ key y then
      let r := mergeTimed key xs (y :: ys)
      ⟨x :: r.val, r.steps + 1⟩
    else
      let r := mergeTimed key (x :: xs) ys
      ⟨y :: r.val, r.steps + 1⟩

/-- Exact length, permutation, sortedness, and linear step count of `mergeTimed`. -/
public theorem mergeTimed_spec {α β : Type*} [LinearOrder α] (key : β → α)
    (xs ys : List β) (hxs : xs.Pairwise (fun a b ↦ key a ≤ key b))
    (hys : ys.Pairwise (fun a b ↦ key a ≤ key b)) :
    (mergeTimed key xs ys).val.Perm (xs ++ ys) ∧
      (mergeTimed key xs ys).val.Pairwise (fun a b ↦ key a ≤ key b) ∧
      (mergeTimed key xs ys).steps = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil =>
    exact ⟨by simp [mergeTimed], by simpa [mergeTimed] using hys, by simp [mergeTimed]⟩
  | cons x xs ihx =>
    induction ys with
    | nil =>
      exact ⟨by simp [mergeTimed], by simpa [mergeTimed] using hxs, by simp [mergeTimed]⟩
    | cons y ys ihy =>
      unfold mergeTimed
      split_ifs with hxy
      · rw [List.pairwise_cons] at hxs
        obtain ⟨hperm, hpw, hst⟩ := ihx (y :: ys) hxs.2 hys
        refine ⟨hperm.cons x, List.pairwise_cons.mpr ⟨?_, hpw⟩, ?_⟩
        · intro z hz
          have hmem : z ∈ xs ++ (y :: ys) := hperm.subset hz
          rcases List.mem_append.mp hmem with hz1 | hz2
          · exact hxs.1 z hz1
          · rcases List.mem_cons.mp hz2 with rfl | hz3
            · exact hxy
            · exact le_trans hxy ((List.pairwise_cons.mp hys).1 z hz3)
        · simp [hst]
          omega
      · have hyx : key y ≤ key x := le_of_not_ge hxy
        rw [List.pairwise_cons] at hys
        obtain ⟨hperm, hpw, hst⟩ := ihy hys.2
        refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hpw⟩, ?_⟩
        · exact (hperm.cons y).trans List.perm_middle.symm
        · intro z hz
          have hmem : z ∈ (x :: xs) ++ ys := hperm.subset hz
          rcases List.mem_append.mp hmem with hz1 | hz2
          · rcases List.mem_cons.mp hz1 with rfl | hz3
            · exact hyx
            · exact le_trans hyx ((List.pairwise_cons.mp hxs).1 z hz3)
          · exact hys.1 z hz2
        · simp [hst]
          omega

/-- Step-counted top-down merge sort by key `key : β → α`. -/
public def mergeSortTimed {α β : Type*} [LinearOrder α] (key : β → α) (xs : List β) :
    Timed (List β) :=
  if xs.length ≤ 1 then
    ⟨xs, 1⟩
  else
    let mid := xs.length / 2
    let left := xs.take mid
    let right := xs.drop mid
    let rl := mergeSortTimed key left
    let rr := mergeSortTimed key right
    let rm := mergeTimed key rl.val rr.val
    ⟨rm.val, xs.length + rl.steps + rr.steps + rm.steps⟩
termination_by xs.length
decreasing_by
  all_goals simp_wf; omega

/-- Helper: `Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n` and `Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n`
for `n ≥ 2`. -/
private theorem clog_two_half_add_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n ∧ Nat.clog 2 (n - n / 2) + 1 ≤ Nat.clog 2 n := by
  have h1 : 1 ≤ Nat.clog 2 n := by
    have h2 : Nat.clog 2 2 ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hn
    have h2eq : Nat.clog 2 2 = 1 := by decide
    omega
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hpow' : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
  have hhalf1 : n / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
  have hhalf2 : n - n / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
  have hc1 : Nat.clog 2 (n / 2) ≤ Nat.clog 2 n - 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hhalf1
  have hc2 : Nat.clog 2 (n - n / 2) ≤ Nat.clog 2 n - 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hhalf2
  omega

/-- Correctness and `O(n log n)` step bound of `mergeSortTimed`. -/
public theorem mergeSortTimed_spec {α β : Type*} [LinearOrder α] (key : β → α) (xs : List β) :
    (mergeSortTimed key xs).val.Perm xs ∧
      (mergeSortTimed key xs).val.Pairwise (fun a b ↦ key a ≤ key b) ∧
      (mergeSortTimed key xs).steps ≤
        2 * xs.length * Nat.clog 2 xs.length + max 1 xs.length := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
    unfold mergeSortTimed
    split_ifs with hle
    · refine ⟨List.Perm.refl _, ?_, by dsimp; omega⟩
      cases xs with
      | nil => exact List.Pairwise.nil
      | cons a l =>
        cases l with
        | nil => simp
        | cons _ _ => simp at hle
    · have hn2 : 2 ≤ n := by omega
      have hleft_lt : (xs.take (xs.length / 2)).length < n := by simp [hn]; omega
      have hright_lt : (xs.drop (xs.length / 2)).length < n := by simp [hn]; omega
      obtain ⟨hpl, hpwl, hstl⟩ := ih _ hleft_lt (xs.take (xs.length / 2)) rfl
      obtain ⟨hpr, hpwr, hstr⟩ := ih _ hright_lt (xs.drop (xs.length / 2)) rfl
      obtain ⟨hpm, hpwm, hstm⟩ := mergeTimed_spec key _ _ hpwl hpwr
      have htake_drop : xs.take (xs.length / 2) ++ xs.drop (xs.length / 2) = xs :=
        List.take_append_drop _ _
      refine ⟨hpm.trans ((hpl.append hpr).trans (by rw [htake_drop])), hpwm, ?_⟩
      have hl_len : (xs.take (xs.length / 2)).length = n / 2 := by simp [hn]; omega
      have hr_len : (xs.drop (xs.length / 2)).length = n - n / 2 := by simp [hn]
      have hval_l : (mergeSortTimed key (xs.take (xs.length / 2))).val.length = n / 2 := by
        rw [hpl.length_eq, hl_len]
      have hval_r : (mergeSortTimed key (xs.drop (xs.length / 2))).val.length = n - n / 2 := by
        rw [hpr.length_eq, hr_len]
      obtain ⟨hcl, hcr⟩ := clog_two_half_add_one hn2
      rw [hl_len] at hstl
      rw [hr_len] at hstr
      have hc1 : 2 * (n / 2) * Nat.clog 2 (n / 2) ≤ 2 * (n / 2) * (Nat.clog 2 n - 1) := by
        apply Nat.mul_le_mul_left
        omega
      have hc2 : 2 * (n - n / 2) * Nat.clog 2 (n - n / 2) ≤
          2 * (n - n / 2) * (Nat.clog 2 n - 1) := by
        apply Nat.mul_le_mul_left
        omega
      have hclog_pos : 1 ≤ Nat.clog 2 n := by
        have h2 := Nat.clog_mono_right 2 hn2
        have h2eq : Nat.clog 2 2 = 1 := by decide
        omega
      have hsum_clog :
          2 * (n / 2) * (Nat.clog 2 n - 1) + 2 * (n - n / 2) * (Nat.clog 2 n - 1) + 2 * n =
            2 * n * Nat.clog 2 n := by
        have h1 : n / 2 + (n - n / 2) = n := by omega
        have h2 : Nat.clog 2 n - 1 + 1 = Nat.clog 2 n := by omega
        calc
          2 * (n / 2) * (Nat.clog 2 n - 1) + 2 * (n - n / 2) * (Nat.clog 2 n - 1) + 2 * n
              = 2 * (n / 2 + (n - n / 2)) * (Nat.clog 2 n - 1) + 2 * n * 1 := by ring
          _ = 2 * n * (Nat.clog 2 n - 1 + 1) := by rw [h1]; ring
          _ = 2 * n * Nat.clog 2 n := by rw [h2]
      dsimp only
      rw [hstm, hval_l, hval_r]
      have hstep_sum :
          n + (mergeSortTimed key (xs.take (xs.length / 2))).steps +
            (mergeSortTimed key (xs.drop (xs.length / 2))).steps + (n / 2 + (n - n / 2)) ≤
            2 * n * Nat.clog 2 n + max 1 n := by
        omega
      simpa [hn] using hstep_sum

/-! ### Balanced binary search tree for pointer-machine binary search -/

/-- A static balanced binary search tree storing `(key, value)` pairs, supporting predecessor
lookup in `O(log n)` pointer steps. -/
public inductive BalancedBST (α β : Type*) : Type _ where
  /-- Empty tree. -/
  | empty : BalancedBST α β
  /-- Internal/leaf node storing a key, associated payload, and left/right children. -/
  | node (key : α) (payload : β) (left right : BalancedBST α β) : BalancedBST α β

/-- Number of nodes (structural space) in a `BalancedBST`. -/
@[expose] public def BalancedBST.size {α β : Type*} : BalancedBST α β → ℕ
  | .empty => 0
  | .node _ _ l r => 1 + l.size + r.size

/-- Height of a `BalancedBST`. -/
@[expose] public def BalancedBST.height {α β : Type*} : BalancedBST α β → ℕ
  | .empty => 0
  | .node _ _ l r => 1 + max l.height r.height

/-- Build a balanced binary search tree from the first `n` elements of a sorted list in `O(n)`
steps, returning the tree together with the remaining suffix of the list. -/
public def BalancedBST.buildFromPrefix {α β : Type*} :
    ℕ → List (α × β) → Timed (BalancedBST α β × List (α × β))
  | 0, xs => ⟨(.empty, xs), 1⟩
  | n + 1, xs =>
    let half := n / 2
    let rL := buildFromPrefix half xs
    match rL.val.2 with
    | [] => ⟨(rL.val.1, []), rL.steps + 1⟩
    | (k, v) :: rest =>
      let rR := buildFromPrefix (n - half) rest
      ⟨(.node k v rL.val.1 rR.val.1, rR.val.2), rL.steps + rR.steps + 1⟩
termination_by n => n

/-- Build a `BalancedBST` from a sorted list `xs` in linear time `O(xs.length)`. -/
public def BalancedBST.ofSortedList {α β : Type*} (xs : List (α × β)) : Timed (BalancedBST α β) :=
  (BalancedBST.buildFromPrefix xs.length xs).map Prod.fst

/-- In-order traversal of a `BalancedBST`. -/
@[expose] public def BalancedBST.toList {α β : Type*} : BalancedBST α β → List (α × β)
  | .empty => []
  | .node k v l r => l.toList ++ (k, v) :: r.toList

/-- Specification of `buildFromPrefix`: exact in-order traversal, size, height `≤ clog 2 (n+1)`,
and linear build steps `≤ 2 * n + 1`. -/
public theorem BalancedBST.buildFromPrefix_spec {α β : Type*} :
    ∀ (n : ℕ) (xs : List (α × β)), n ≤ xs.length →
      let r := BalancedBST.buildFromPrefix n xs
      r.val.1.toList = xs.take n ∧
        r.val.2 = xs.drop n ∧
        r.val.1.size = n ∧
        r.val.1.height ≤ Nat.clog 2 (n + 1) ∧
        r.steps ≤ 2 * n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hle
    cases n with
    | zero =>
      simp [BalancedBST.buildFromPrefix, BalancedBST.toList, BalancedBST.size, BalancedBST.height]
    | succ m =>
      have hhalf_lt : m / 2 < m + 1 := by omega
      have hrem_lt : m - m / 2 < m + 1 := by omega
      have hhalf_le : m / 2 ≤ xs.length := by omega
      obtain ⟨hL_list, hL_drop, hL_sz, hL_ht, hL_st⟩ := ih (m / 2) hhalf_lt xs hhalf_le
      have hdrop_ne : xs.drop (m / 2) ≠ [] := by
        intro hnil
        have : (xs.drop (m / 2)).length = 0 := by simp [hnil]
        simp at this
        omega
      obtain ⟨kv, rest, hdrop_eq⟩ := List.exists_cons_of_ne_nil hdrop_ne
      rcases kv with ⟨k, v⟩
      have hrest_len : m - m / 2 ≤ rest.length := by
        have hlen := congrArg List.length hdrop_eq
        simp at hlen
        omega
      obtain ⟨hR_list, hR_drop, hR_sz, hR_ht, hR_st⟩ := ih (m - m / 2) hrem_lt rest hrest_len
      have htake_eq : xs.take (m + 1) = xs.take (m / 2) ++ (k, v) :: rest.take (m - m / 2) := by
        have hsplit := (List.take_append_drop (m / 2) xs).symm
        calc
          xs.take (m + 1)
              = (xs.take (m / 2) ++ xs.drop (m / 2)).take (m + 1) := by rw [← hsplit]
          _ = xs.take (m / 2) ++ (xs.drop (m / 2)).take (m + 1 - (xs.take (m / 2)).length) := by
              rw [List.take_append, List.take_take, Nat.min_eq_right (by omega)]
          _ = xs.take (m / 2) ++ ((k, v) :: rest).take (m + 1 - m / 2) := by
              rw [hdrop_eq, List.length_take, Nat.min_eq_left hhalf_le]
          _ = xs.take (m / 2) ++ (k, v) :: rest.take (m - m / 2) := by
              have hm : m + 1 - m / 2 = (m - m / 2) + 1 := by omega
              rw [hm, List.take_succ_cons]
      have hdrop_final : rest.drop (m - m / 2) = xs.drop (m + 1) := by
        have h1 : rest = xs.drop (m / 2 + 1) := by
          have := congrArg (List.drop 1) hdrop_eq
          simpa [List.drop_drop, add_comm] using this.symm
        rw [h1, List.drop_drop]
        congr 1
        omega
      have hht_bound : 1 + max (Nat.clog 2 (m / 2 + 1)) (Nat.clog 2 (m - m / 2 + 1)) ≤
          Nat.clog 2 (m + 2) := by
        have hclog_ge1 : 1 ≤ Nat.clog 2 (m + 2) := by
          have h2 := Nat.clog_mono_right 2 (show 2 ≤ m + 2 by omega)
          have h2eq : Nat.clog 2 2 = 1 := by decide
          omega
        have hpow : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by decide) (m + 2)
        have hpow' : 2 ^ Nat.clog 2 (m + 2) = 2 * 2 ^ (Nat.clog 2 (m + 2) - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hclog_ge1, pow_succ']
        have h1 : m / 2 + 1 ≤ 2 ^ (Nat.clog 2 (m + 2) - 1) := by omega
        have h2 : m - m / 2 + 1 ≤ 2 ^ (Nat.clog 2 (m + 2) - 1) := by omega
        have hc1 := (Nat.clog_le_iff_le_pow (by decide)).mpr h1
        have hc2 := (Nat.clog_le_iff_le_pow (by decide)).mpr h2
        omega
      simp only [BalancedBST.buildFromPrefix, hL_drop, hdrop_eq]
      refine ⟨?_, hR_drop.trans hdrop_final, ?_, ?_, ?_⟩
      · simp [BalancedBST.toList, hL_list, hR_list, htake_eq]
      · simp [BalancedBST.size, hL_sz, hR_sz]
        omega
      · simp only [BalancedBST.height]
        have hm2 : m + 1 + 1 = m + 2 := by omega
        rw [hm2]
        omega
      · omega

/-- Exact in-order, size, height, and linear step bounds for `BalancedBST.ofSortedList`. -/
public theorem BalancedBST.ofSortedList_spec {α β : Type*} (xs : List (α × β)) :
    let r := BalancedBST.ofSortedList xs
    r.val.toList = xs ∧
      r.val.size = xs.length ∧
      r.val.height ≤ Nat.clog 2 (xs.length + 1) ∧
      r.steps ≤ 2 * xs.length + 1 := by
  obtain ⟨hlist, _, hsz, hht, hst⟩ := BalancedBST.buildFromPrefix_spec xs.length xs le_rfl
  rw [List.take_length] at hlist
  exact ⟨hlist, hsz, hht, hst⟩

/-- Predecessor search in a `BalancedBST`: finds the rightmost entry `(k, v)` with `k ≤ q`
(returning `none` if all keys exceed `q`), charging `1` step per visited node. -/
public def BalancedBST.predSearch {α β : Type*} [LinearOrder α] (q : α) :
    BalancedBST α β → Timed (Option (α × β))
  | .empty => ⟨none, 1⟩
  | .node k v l r =>
    if k ≤ q then
      let rr := r.predSearch q
      match rr.val with
      | some ans => ⟨some ans, rr.steps + 1⟩
      | none => ⟨some (k, v), rr.steps + 1⟩
    else
      let rl := l.predSearch q
      ⟨rl.val, rl.steps + 1⟩

/-- Step count of `BalancedBST.predSearch` is at most `t.height + 1`. -/
public theorem BalancedBST.predSearch_steps_le {α β : Type*} [LinearOrder α] (q : α)
    (t : BalancedBST α β) : (t.predSearch q).steps ≤ t.height + 1 := by
  induction t with
  | empty => simp [BalancedBST.predSearch, BalancedBST.height]
  | node k v l r ihl ihr =>
    unfold BalancedBST.predSearch
    by_cases hkq : k ≤ q
    · simp only [hkq, ↓reduceIte, BalancedBST.height]
      cases (r.predSearch q).val <;> dsimp <;> omega
    · simp only [hkq, ↓reduceIte, BalancedBST.height]
      omega

/-- Exact specification of `BalancedBST.predSearch` on an ordered tree: returns `some (k, v)`
iff `(k, v)` is the last element of `t.toList` with `k ≤ q`, and `none` iff every element in
`t.toList` has `q < k`. -/
public theorem BalancedBST.predSearch_eq_getLast {α β : Type*} [LinearOrder α] (q : α)
    (t : BalancedBST α β) (hsorted : t.toList.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    (t.predSearch q).val = (t.toList.filter fun p ↦ decide (p.1 ≤ q)).getLast? := by
  induction t with
  | empty => simp [BalancedBST.predSearch, BalancedBST.toList]
  | node k v l r ihl ihr =>
    simp only [BalancedBST.toList, List.pairwise_append, List.pairwise_cons] at hsorted
    obtain ⟨hl_pw, ⟨hk_r, hr_pw⟩, hl_kr⟩ := hsorted
    have hk_le_r : ∀ p ∈ r.toList, k ≤ p.1 := fun p hp ↦ hk_r p hp
    unfold BalancedBST.predSearch
    simp only [BalancedBST.toList, List.filter_append, List.filter_cons]
    by_cases hkq : k ≤ q
    · simp only [hkq, ↓reduceIte, decide_true]
      rw [ihr hr_pw]
      simp only [List.getLast?_append]
      cases hr_last : (r.toList.filter fun p ↦ decide (p.1 ≤ q)).getLast? with
      | none =>
        have hr_nil : (r.toList.filter fun p ↦ decide (p.1 ≤ q)) = [] :=
          List.getLast?_eq_none_iff.mp hr_last
        simp [hr_nil]
      | some ans =>
        have hr_ne : (r.toList.filter fun p ↦ decide (p.1 ≤ q)) ≠ [] := by
          intro h
          simp [h] at hr_last
        simp [List.getLast?_cons_of_ne_nil hr_ne, hr_last]
    · have hq_lt_k : q < k := lt_of_not_ge hkq
      have hr_nil : (r.toList.filter fun p ↦ decide (p.1 ≤ q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp [not_le.mpr (lt_of_lt_of_le hq_lt_k (hk_le_r p hp))]
      simp only [hkq, ↓reduceIte, decide_false, Bool.false_eq_true, hr_nil, List.append_nil]
      exact ihl hl_pw

/-! ### Ceiling-division and logarithm helpers -/

/-- Exact ceiling-division iteration identity: `⌈⌈n / a⌉ / b⌉ = ⌈n / (a * b)⌉`. -/
public theorem ceilDiv_ceilDiv (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ((n + a - 1) / a + b - 1) / b = (n + a * b - 1) / (a * b) := by
  cases n with
  | zero =>
    have hab : 0 < a * b := Nat.mul_pos ha hb
    have h1 : (0 + a - 1) / a = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (0 + b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    have h3 : (0 + a * b - 1) / (a * b) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, h2, h3]
  | succ m =>
    have h1 : m + 1 + a - 1 = m + a := by omega
    have h2 : (m + a) / a = m / a + 1 := Nat.add_div_right m ha
    have h3 : m / a + 1 + b - 1 = m / a + b := by
      rw [add_right_comm, Nat.add_sub_cancel]
    have h4 : (m / a + b) / b = m / a / b + 1 := Nat.add_div_right (m / a) hb
    have h5 : m + 1 + a * b - 1 = m + a * b := by
      have hab : 0 < a * b := Nat.mul_pos ha hb
      omega
    have h6 : (m + a * b) / (a * b) = m / (a * b) + 1 :=
      Nat.add_div_right m (Nat.mul_pos ha hb)
    rw [h1, h2, h3, h4, h5, h6, Nat.div_div_eq_div_mul]

/-- Real base-`s` logarithm `log n / log s`. -/
@[expose] public noncomputable def logBase (s n : ℝ) : ℝ :=
  Real.log n / Real.log s

/-- Quotient formula for `logBase`. -/
public theorem logBase_eq_div (s n : ℝ) : logBase s n = Real.log n / Real.log s := rfl

/-- For `2 ≤ s` and `1 ≤ n`, `Nat.clog s n` is at most `logBase s n + 1`. -/
public theorem nat_clog_le_logBase_add_one {s n : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n) :
    (Nat.clog s n : ℝ) ≤ logBase s n + 1 := by
  by_cases h1 : n = 1
  · subst h1
    simp [logBase]
  · have hclog_pos : 1 ≤ Nat.clog s n := by
      have h0 : Nat.clog s n ≠ 0 := by
        intro h0
        have := Nat.le_pow_clog (by omega : 1 < s) n
        rw [h0, pow_zero] at this
        omega
      omega
    have hlt : s ^ (Nat.clog s n - 1) < n := by
      have hnot : ¬ (n ≤ s ^ (Nat.clog s n - 1)) := by
        intro hle
        have hcle := (Nat.clog_le_iff_le_pow (by omega : 1 < s)).mpr hle
        omega
      omega
    have hltR : ((s : ℝ) ^ (Nat.clog s n - 1)) < (n : ℝ) := by exact_mod_cast hlt
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hlogs_pos : (0 : ℝ) < Real.log (s : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < s by omega))
    have hlog_lt : ((Nat.clog s n - 1 : ℕ) : ℝ) * Real.log (s : ℝ) < Real.log (n : ℝ) := by
      have := Real.log_lt_log (pow_pos hs_pos _) hltR
      rwa [Real.log_pow] at this
    have hdiv : ((Nat.clog s n - 1 : ℕ) : ℝ) < logBase s n := by
      unfold logBase
      exact (lt_div_iff₀ hlogs_pos).mpr hlog_lt
    have hcast : ((Nat.clog s n - 1 : ℕ) : ℝ) = (Nat.clog s n : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    linarith

/-- For `2 ≤ s ≤ n`, `1 ≤ logBase s n` and `Nat.clog s n ≤ 2 * logBase s n`. -/
public theorem nat_clog_le_two_mul_logBase {s n : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    1 ≤ logBase s n ∧ (Nat.clog s n : ℝ) ≤ 2 * logBase s n := by
  have hlogs_pos : (0 : ℝ) < Real.log (s : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < s by omega))
  have hlog_le : Real.log (s : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hsn)
  have hge1 : 1 ≤ logBase s n := by
    unfold logBase
    exact (one_le_div hlogs_pos).mpr hlog_le
  have hle := nat_clog_le_logBase_add_one hs (by omega : 1 ≤ n)
  exact ⟨hge1, by linarith⟩

/-- For `2 ≤ s ≤ n`, `Nat.clog s n * Nat.clog 2 s ≤ 4 * logBase 2 n`. -/
public theorem clog_mul_clog_le_four_logBase_two {s n : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    ((Nat.clog s n * Nat.clog 2 s : ℕ) : ℝ) ≤ 4 * logBase 2 n := by
  obtain ⟨hge1, h1⟩ := nat_clog_le_two_mul_logBase hs hsn
  obtain ⟨hge2, h2⟩ := nat_clog_le_two_mul_logBase (le_refl 2) hs
  have hlogs_ne : Real.log (s : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < s by omega)))
  have hprod : logBase s n * logBase 2 s = logBase 2 n := by
    unfold logBase
    field_simp [hlogs_ne]
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast2] at hge2 h2
  calc
    ((Nat.clog s n * Nat.clog 2 s : ℕ) : ℝ)
        = (Nat.clog s n : ℝ) * (Nat.clog 2 s : ℝ) := by push_cast; rfl
    _ ≤ (2 * logBase s n) * (2 * logBase 2 s) :=
        mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)
    _ = 4 * (logBase s n * logBase 2 s) := by ring
    _ = 4 * logBase 2 n := by rw [hprod]

/-- Height of a valid `Cslib.DataStructure.AVLTree` is bounded by `2 * Nat.clog 2 (numNodes + 1)`
(using `AVLTree.fib_height_le_numNodes_add_one` from `CslibFrontier`). -/
public theorem avl_height_le_two_mul_clog {α : Type*} [LinearOrder α]
    {t : Cslib.DataStructure.AVLTree α} (hv : t.Valid) :
    t.cachedHeight ≤ 2 * Nat.clog 2 (t.numNodes + 1) := by
  have hfib := Cslib.DataStructure.AVLTree.fib_height_le_numNodes_add_one
    hv.heightConsistent hv.balanced
  have hpow_fib : ∀ k : ℕ, 2 ^ k ≤ Nat.fib (2 * k + 2) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hstep : Nat.fib (2 * (k + 1) + 2) =
          Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := by
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, Nat.fib_add_two]
      have hmono : Nat.fib (2 * k + 2) ≤ Nat.fib (2 * k + 3) :=
        Nat.fib_mono (by omega)
      rw [pow_succ', hstep]
      omega
  set h := t.cachedHeight
  set c := Nat.clog 2 (t.numNodes + 1)
  by_contra hgt
  push Not at hgt
  have hfib_le : Nat.fib (2 * c + 3) ≤ Nat.fib (h + 2) :=
    Nat.fib_mono (by omega)
  have hfib_step : Nat.fib (2 * c + 2) + 1 ≤ Nat.fib (2 * c + 3) := by
    have hadd : Nat.fib (2 * c + 3) = Nat.fib (2 * c + 1) + Nat.fib (2 * c + 2) := by
      rw [show 2 * c + 3 = (2 * c + 1) + 2 by omega, Nat.fib_add_two]
    have hpos : 1 ≤ Nat.fib (2 * c + 1) := by
      have : Nat.fib 1 ≤ Nat.fib (2 * c + 1) := Nat.fib_mono (by omega)
      simpa using this
    omega
  have hpow : t.numNodes + 1 ≤ 2 ^ c := Nat.le_pow_clog (by decide) (t.numNodes + 1)
  have hpow_c := hpow_fib c
  omega

end Papers.arxiv_2603_11898
