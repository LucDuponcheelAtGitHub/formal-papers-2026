module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Optimal discrepancy for
   triangles", arXiv:2610.00375, https://arxiv.org/abs/2610.00375. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.GaussianSlab
public import PaperLib.Combinatorics.Discrepancy.SetSystem
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Geometry.Polygon.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Compactness.Compact

/-!
# Geometric Discrepancy Carriers, Halfplane Bodies, Slab Intersections, and Gradient Energy

This module establishes the shared geometric and analytic definitions for the formalization of
Gleb Smirnov, *Optimal discrepancy for triangles* (`arXiv:2610.00375`, `arXiv:2610.00375v2`),
proved under standard Lean axioms:

1. **Planar halfplanes and triangles** (`IsHalfplane`, `IsTriangle`): open and closed affine
   halfplanes `{x | ⟪v, x⟫ ≤ c}` and `{x | ⟪v, x⟫ < c}` (`v ≠ 0`) in `EuclideanSpace ℝ (Fin 2)`
   and planar triangles `convexHull ℝ {a, b, c}`, with the canonical bridge from
   `Affine.Triangle.closedInterior`.
2. **Halfplane traces, prefixes, and discrepancy sums** (`pointSet`, `prefixPointSet`,
   `IsHalfplaneTrace`, `halfplaneTraces`, `indexHalfplaneTraces`, `indicatorVec`,
   `indexIndicatorVec`, `coloringSum`, `prefixColoringSum`, `setColoringSum`): finite halfplane
   trace families `ℋ(X)`, open/closed trace equivalence on finite point sets, indicator vectors
   `𝟏_F ∈ ℝⁿ`, Euclidean `L²`-distance identity `‖𝟏_A - 𝟏_B‖² = #(A ∆ B)`, and signed discrepancy
   pairings.
3. **Slab bodies, halfplane discrepancy bodies, and Dirichlet gradient energy** (`slabBody`,
   `halfplaneBody`, `gradEnergy`): intersections of symmetric slabs
   `K = {z | ∀ j, |⟪v_j, z⟫| ≤ r_j}`, halfplane discrepancy bodies
   `K_D(X) = {z | ∀ F ∈ ℋ(X), |⟪𝟏_F, z⟫| ≤ D}` with convexity, central symmetry
   (`Discrepancy.IsZeroSymmetric`), and the injective boundedness inclusion
   `K_D(X) ⊆ [-2D, 2D]ⁿ`, together with the gradient energy `ℰ(ψ) = ∫ ‖gradient ψ z‖²` and `C_c^∞`
   integrability guards.

## Main declarations

* `Papers.arxiv_2610_00375.IsHalfplane`, `Papers.arxiv_2610_00375.IsTriangle`,
  `Papers.arxiv_2610_00375.isTriangle_closedInterior`
* `Papers.arxiv_2610_00375.pointSet`, `Papers.arxiv_2610_00375.prefixPointSet`,
  `Papers.arxiv_2610_00375.halfplaneTraces`, `Papers.arxiv_2610_00375.indexHalfplaneTraces`
* `Papers.arxiv_2610_00375.indicatorVec`, `Papers.arxiv_2610_00375.indexIndicatorVec`,
  `Papers.arxiv_2610_00375.coloringSum`, `Papers.arxiv_2610_00375.prefixColoringSum`,
  `Papers.arxiv_2610_00375.setColoringSum`
* `Papers.arxiv_2610_00375.slabBody`, `Papers.arxiv_2610_00375.halfplaneBody`,
  `Papers.arxiv_2610_00375.halfplaneBody_subset_box`, `Papers.arxiv_2610_00375.gradEnergy`

## Source correspondence

Corresponds to the standing definitions in `main.tex`
(`arXiv:2610.00375v2`):
* §1 (`main.tex:110-131`): colorings `χ ∈ {-1, 1}ⁿ` (`Discrepancy.IsSignVector`), `χ(F)`,
  planar triangles `IsTriangle`, halfplane traces `ℋ(X)` (`halfplaneTraces`), prefixes `X_k`
  (`prefixPointSet`).
* §2 (`main.tex:171-185`): gradient energy `ℰ(ψ)` (`gradEnergy`) and slab intersection body `K`
  (`slabBody`).
* §3 (`main.tex:387-406`, `420-426`): indicator vectors `𝟏_F` (`indicatorVec`,
  `indexIndicatorVec`), `‖𝟏_F - 𝟏_G‖₂² = |F ∆ G|`, discrepancy body `K_D(X)` (`halfplaneBody`),
  and boundedness `K_D(X) ⊂ [-2D, 2D]ⁿ` (`halfplaneBody_subset_box`,
  `isBounded_halfplaneBody_of_injective`).

## Formalization Notes

None.
-/

public section

open scoped ContDiff RealInnerProductSpace
open MeasureTheory Set

namespace Papers.arxiv_2610_00375

noncomputable section

/-! ### 1. Planar Halfplanes and Triangles -/

/-- A subset `P ⊆ ℝ²` is an affine *halfplane* if it is either a closed halfplane
`{x | ⟪v, x⟫ ≤ c}` or an open halfplane `{x | ⟪v, x⟫ < c}` for a nonzero normal `v ≠ 0`. -/
def IsHalfplane (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ), v ≠ 0 ∧
    (P = {x | ⟪v, x⟫ ≤ c} ∨ P = {x | ⟪v, x⟫ < c})

lemma isHalfplane_def (P : Set (EuclideanSpace ℝ (Fin 2))) :
    IsHalfplane P = ∃ (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ), v ≠ 0 ∧
      (P = {x | ⟪v, x⟫ ≤ c} ∨ P = {x | ⟪v, x⟫ < c}) := by rfl

@[simp]
lemma isHalfplane_iff {P : Set (EuclideanSpace ℝ (Fin 2))} :
    IsHalfplane P ↔ ∃ (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ), v ≠ 0 ∧
      (P = {x | ⟪v, x⟫ ≤ c} ∨ P = {x | ⟪v, x⟫ < c}) := by rfl

/-- Every closed affine halfplane `{x | ⟪v, x⟫ ≤ c}` with `v ≠ 0` satisfies `IsHalfplane`. -/
lemma isHalfplane_closed {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (c : ℝ) :
    IsHalfplane {x | ⟪v, x⟫ ≤ c} :=
  ⟨v, c, hv, Or.inl rfl⟩

/-- Every open affine halfplane `{x | ⟪v, x⟫ < c}` with `v ≠ 0` satisfies `IsHalfplane`. -/
lemma isHalfplane_open {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (c : ℝ) :
    IsHalfplane {x | ⟪v, x⟫ < c} :=
  ⟨v, c, hv, Or.inr rfl⟩

/-- The complement of an affine halfplane is again an affine halfplane. -/
lemma IsHalfplane.compl {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHalfplane P) :
    IsHalfplane Pᶜ := by
  rcases hP with ⟨v, c, hv, rfl | rfl⟩
  · refine ⟨-v, -c, neg_ne_zero.mpr hv, Or.inr ?_⟩
    ext x
    simp only [mem_compl_iff, Set.mem_ofPred_eq, inner_neg_left, not_le]
    constructor <;> intro h <;> linarith
  · refine ⟨-v, -c, neg_ne_zero.mpr hv, Or.inl ?_⟩
    ext x
    simp only [mem_compl_iff, Set.mem_ofPred_eq, inner_neg_left, not_lt]
    constructor <;> intro h <;> linarith

/-- Every planar halfplane is convex. -/
lemma IsHalfplane.convex {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHalfplane P) :
    Convex ℝ P := by
  rcases hP with ⟨v, c, _, rfl | rfl⟩
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * ⟪v, x⟫ + b * ⟪v, y⟫
        ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * c := by ring
      _ = c := by rw [hab, one_mul]
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab
      simpa using hy
    · have h1 : a * ⟪v, x⟫ < a * c := mul_lt_mul_of_pos_left hx ha'
      have h2 : b * ⟪v, y⟫ ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
      calc a * ⟪v, x⟫ + b * ⟪v, y⟫
          < a * c + b * c := add_lt_add_of_lt_of_le h1 h2
        _ = (a + b) * c := by ring
        _ = c := by rw [hab, one_mul]

/-- A subset `T ⊆ ℝ²` is a planar *triangle* if it is the convex hull of three points in `ℝ²`. -/
def IsTriangle (T : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ a b c : EuclideanSpace ℝ (Fin 2), T = convexHull ℝ {a, b, c}

lemma isTriangle_def (T : Set (EuclideanSpace ℝ (Fin 2))) :
    IsTriangle T = ∃ a b c : EuclideanSpace ℝ (Fin 2), T = convexHull ℝ {a, b, c} := by rfl

@[simp]
lemma isTriangle_iff {T : Set (EuclideanSpace ℝ (Fin 2))} :
    IsTriangle T ↔ ∃ a b c : EuclideanSpace ℝ (Fin 2), T = convexHull ℝ {a, b, c} := by rfl

/-- The convex hull of any three points in `ℝ²` is a triangle. -/
lemma isTriangle_convexHull (a b c : EuclideanSpace ℝ (Fin 2)) :
    IsTriangle (convexHull ℝ {a, b, c}) :=
  ⟨a, b, c, rfl⟩

/-- The closed interior of any non-degenerate `Affine.Triangle` in `ℝ²` satisfies `IsTriangle`. -/
lemma isTriangle_closedInterior (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsTriangle t.closedInterior := by
  refine ⟨t.points 0, t.points 1, t.points 2, ?_⟩
  rw [← Affine.Triangle.toPolygon_hull_eq_closedInterior, Polygon.hull_def, Polygon.vertexSet_def]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false]
  tauto

/-- Every planar triangle is convex. -/
lemma IsTriangle.convex {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : IsTriangle T) :
    Convex ℝ T := by
  rcases hT with ⟨a, b, c, rfl⟩
  exact convex_convexHull ℝ {a, b, c}

/-! ### 2. Point Sets, Prefixes, and Halfplane Traces -/

section PointSets

variable {n : ℕ}

/-- The finite set of points `X = {p₁, …, pₙ} ⊂ ℝ²` enumerated by `p : Fin n → ℝ²`. -/
def pointSet (p : Fin n → EuclideanSpace ℝ (Fin 2)) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact Finset.univ.image p

lemma pointSet_def [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    pointSet p = Finset.univ.image p := by
  ext x
  simp [pointSet]

@[simp]
lemma mem_pointSet_iff {p : Fin n → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ pointSet p ↔ ∃ i : Fin n, p i = x := by
  classical
  simp [pointSet]

lemma card_pointSet_le (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (pointSet p).card ≤ n := by
  classical
  simpa [pointSet] using Finset.card_image_le (f := p) (s := Finset.univ)

lemma card_pointSet_of_injective {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) : (pointSet p).card = n := by
  classical
  simp [pointSet, Finset.card_image_of_injective _ hp]

/-- The `k`-th prefix point set `X_k = {p_i | i < k}` of an ordered point family `p`. -/
def prefixPointSet (p : Fin n → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).image p

@[simp]
lemma mem_prefixPointSet_iff {p : Fin n → EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ prefixPointSet p k ↔ ∃ i : Fin n, (i : ℕ) < k ∧ p i = x := by
  classical
  simp [prefixPointSet]

@[simp]
lemma prefixPointSet_zero (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    prefixPointSet p 0 = ∅ := by
  ext x
  simp

lemma prefixPointSet_of_ge (p : Fin n → EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : n ≤ k) :
    prefixPointSet p k = pointSet p := by
  ext x
  simp only [mem_prefixPointSet_iff, mem_pointSet_iff]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, lt_of_lt_of_le i.isLt hk, hi⟩⟩

lemma prefixPointSet_subset_pointSet (p : Fin n → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    prefixPointSet p k ⊆ pointSet p := by
  intro x hx
  rcases mem_prefixPointSet_iff.mp hx with ⟨i, _, rfl⟩
  exact mem_pointSet_iff.mpr ⟨i, rfl⟩

/-- `IsHalfplaneTrace X F` holds when `F = X ∩ P` for some affine halfplane `P ⊆ ℝ²`. -/
def IsHalfplaneTrace (X F : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ P, IsHalfplane P ∧ ∀ x, x ∈ F ↔ x ∈ X ∧ x ∈ P

lemma isHalfplaneTrace_def (X F : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsHalfplaneTrace X F = ∃ P, IsHalfplane P ∧ ∀ x, x ∈ F ↔ x ∈ X ∧ x ∈ P := by rfl

@[simp]
lemma isHalfplaneTrace_iff {X F : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsHalfplaneTrace X F ↔ ∃ P, IsHalfplane P ∧ ∀ x, x ∈ F ↔ x ∈ X ∧ x ∈ P := by rfl

lemma IsHalfplaneTrace.subset {X F : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsHalfplaneTrace X F) : F ⊆ X := by
  rcases h with ⟨P, _, hF⟩
  exact fun x hx ↦ ((hF x).mp hx).1

/-- The finite family `ℋ(X)` of halfplane traces `X ∩ P` on a finite planar point set `X`. -/
def halfplaneTraces (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact X.powerset.filter (IsHalfplaneTrace X)

@[simp]
lemma mem_halfplaneTraces_iff {X F : Finset (EuclideanSpace ℝ (Fin 2))} :
    F ∈ halfplaneTraces X ↔ IsHalfplaneTrace X F := by
  classical
  simp only [halfplaneTraces, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.subset, h⟩⟩

lemma subset_powerset_halfplaneTraces (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    halfplaneTraces X ⊆ X.powerset := by
  intro F hF
  exact Finset.mem_powerset.mpr (mem_halfplaneTraces_iff.mp hF).subset

private lemma unitVec_fin2_ne_zero :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
  intro h
  have h0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun v ↦ v 0) h
  simp at h0

/-- On any finite planar set `X`, open and closed halfplane traces coincide: every trace in
`ℋ(X)` is cut out by a closed halfplane `{x | ⟪v, x⟫ ≤ c}`. -/
lemma mem_halfplaneTraces_iff_exists_closed {X F : Finset (EuclideanSpace ℝ (Fin 2))} :
    F ∈ halfplaneTraces X ↔
      ∃ (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ), v ≠ 0 ∧ ∀ x, x ∈ F ↔ x ∈ X ∧ ⟪v, x⟫ ≤ c := by
  classical
  rw [mem_halfplaneTraces_iff, isHalfplaneTrace_iff]
  constructor
  · rintro ⟨P, ⟨v, c, hv, rfl | rfl⟩, hF⟩
    · exact ⟨v, c, hv, hF⟩
    · by_cases hne : F.Nonempty
      · let vals := F.image (fun x ↦ ⟪v, x⟫)
        have hvne : vals.Nonempty := hne.image _
        refine ⟨v, vals.max' hvne, hv, fun x ↦ ?_⟩
        constructor
        · intro hxF
          exact ⟨((hF x).mp hxF).1, Finset.le_max' vals _ (Finset.mem_image_of_mem _ hxF)⟩
        · rintro ⟨hxX, hle⟩
          obtain ⟨y, hyF, hy_eq⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvne)
          have hy_lt : ⟪v, y⟫ < c := ((hF y).mp hyF).2
          exact (hF x).mpr ⟨hxX, lt_of_le_of_lt (hy_eq ▸ hle) hy_lt⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        by_cases hX : X.Nonempty
        · let vals := X.image (fun x ↦ ⟪v, x⟫)
          refine ⟨v, vals.min' (hX.image _) - 1, hv, fun x ↦ ?_⟩
          simp only [Finset.notMem_empty, false_iff, not_and]
          intro hxX hle
          have hge := Finset.min'_le vals _ (Finset.mem_image_of_mem _ hxX)
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hX
          subst hX
          exact ⟨v, 0, hv, fun x ↦ by simp⟩
  · rintro ⟨v, c, hv, hF⟩
    exact ⟨{x | ⟪v, x⟫ ≤ c}, isHalfplane_closed hv c, hF⟩

/-- On any finite planar set `X`, every trace in `ℋ(X)` is also cut out by an open halfplane
`{x | ⟪v, x⟫ < c}`. -/
lemma mem_halfplaneTraces_iff_exists_open {X F : Finset (EuclideanSpace ℝ (Fin 2))} :
    F ∈ halfplaneTraces X ↔
      ∃ (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ), v ≠ 0 ∧ ∀ x, x ∈ F ↔ x ∈ X ∧ ⟪v, x⟫ < c := by
  classical
  rw [mem_halfplaneTraces_iff_exists_closed]
  constructor
  · rintro ⟨v, c, hv, hF⟩
    let comp := X \ F
    by_cases hne : comp.Nonempty
    · let vals := comp.image (fun x ↦ ⟪v, x⟫)
      refine ⟨v, vals.min' (hne.image _), hv, fun x ↦ ?_⟩
      constructor
      · intro hxF
        have hxX : x ∈ X := ((hF x).mp hxF).1
        have hxc : ⟪v, x⟫ ≤ c := ((hF x).mp hxF).2
        obtain ⟨y, hyC, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem vals (hne.image _))
        rw [Finset.mem_sdiff] at hyC
        have hy_gt : c < ⟪v, y⟫ := not_le.mp fun hle ↦ hyC.2 ((hF y).mpr ⟨hyC.1, hle⟩)
        exact ⟨hxX, lt_of_le_of_lt hxc (hy_eq ▸ hy_gt)⟩
      · rintro ⟨hxX, hlt⟩
        by_contra hxF
        have hxC : x ∈ comp := Finset.mem_sdiff.mpr ⟨hxX, hxF⟩
        have hge := Finset.min'_le vals _ (Finset.mem_image_of_mem _ hxC)
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      have hXF : F = X := Finset.Subset.antisymm (fun x hx ↦ ((hF x).mp hx).1) hne
      rw [hXF]
      by_cases hX : X.Nonempty
      · let vals := X.image (fun x ↦ ⟪v, x⟫)
        refine ⟨v, vals.max' (hX.image _) + 1, hv, fun x ↦ ?_⟩
        constructor
        · intro hxX
          have hle := Finset.le_max' vals _ (Finset.mem_image_of_mem _ hxX)
          exact ⟨hxX, by linarith⟩
        · exact fun h ↦ h.1
      · rw [Finset.not_nonempty_iff_eq_empty] at hX
        subst hX
        exact ⟨v, 0, hv, fun x ↦ by simp⟩
  · rintro ⟨v, c, hv, hF⟩
    exact (mem_halfplaneTraces_iff_exists_closed).mp
      (mem_halfplaneTraces_iff.mpr ⟨{x | ⟪v, x⟫ < c}, isHalfplane_open hv c, hF⟩)

/-- The empty set belongs to `ℋ(X)` for every finite planar set `X`. -/
lemma empty_mem_halfplaneTraces (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∅ ∈ halfplaneTraces X := by
  classical
  rw [mem_halfplaneTraces_iff_exists_closed]
  let v := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  by_cases hX : X.Nonempty
  · let vals := X.image (fun x ↦ ⟪v, x⟫)
    refine ⟨v, vals.min' (hX.image _) - 1, unitVec_fin2_ne_zero, fun x ↦ ?_⟩
    simp only [Finset.notMem_empty, false_iff, not_and]
    intro hxX hle
    have hge := Finset.min'_le vals _ (Finset.mem_image_of_mem _ hxX)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    exact ⟨v, 0, unitVec_fin2_ne_zero, fun x ↦ by simp⟩

/-- The full set `X` belongs to `ℋ(X)` for every finite planar set `X`. -/
lemma self_mem_halfplaneTraces (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    X ∈ halfplaneTraces X := by
  classical
  rw [mem_halfplaneTraces_iff_exists_closed]
  let v := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  by_cases hX : X.Nonempty
  · let vals := X.image (fun x ↦ ⟪v, x⟫)
    refine ⟨v, vals.max' (hX.image _), unitVec_fin2_ne_zero, fun x ↦ ?_⟩
    exact ⟨fun hxX ↦ ⟨hxX, Finset.le_max' vals _ (Finset.mem_image_of_mem _ hxX)⟩, fun h ↦ h.1⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    exact ⟨v, 0, unitVec_fin2_ne_zero, fun x ↦ by simp⟩

/-- Restricting a halfplane trace `F ∈ ℋ(X)` to a subset `Y ⊆ X` yields a trace in `ℋ(Y)`. -/
lemma inter_mem_halfplaneTraces [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {X Y F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hF : F ∈ halfplaneTraces X) (hYX : Y ⊆ X) : F ∩ Y ∈ halfplaneTraces Y := by
  rcases mem_halfplaneTraces_iff.mp hF with ⟨P, hP, hFP⟩
  refine mem_halfplaneTraces_iff.mpr ⟨P, hP, fun x ↦ ?_⟩
  rw [Finset.mem_inter, hFP x]
  exact ⟨fun ⟨⟨_, hxP⟩, hxY⟩ ↦ ⟨hxY, hxP⟩, fun ⟨hxY, hxP⟩ ↦ ⟨⟨hYX hxY, hxP⟩, hxY⟩⟩

/-- Index-level halfplane traces `{i : Fin n | p i ∈ P}` on `Fin n` induced by `p : Fin n → ℝ²`. -/
def indexHalfplaneTraces (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.powerset.filter fun A ↦ ∃ P, IsHalfplane P ∧ ∀ i : Fin n, i ∈ A ↔ p i ∈ P

@[simp]
lemma mem_indexHalfplaneTraces_iff {p : Fin n → EuclideanSpace ℝ (Fin 2)} {A : Finset (Fin n)} :
    A ∈ indexHalfplaneTraces p ↔ ∃ P, IsHalfplane P ∧ ∀ i : Fin n, i ∈ A ↔ p i ∈ P := by
  classical
  simp [indexHalfplaneTraces]

lemma empty_mem_indexHalfplaneTraces (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∅ ∈ indexHalfplaneTraces p := by
  rcases mem_halfplaneTraces_iff.mp (empty_mem_halfplaneTraces (pointSet p)) with ⟨P, hP, h0⟩
  refine mem_indexHalfplaneTraces_iff.mpr ⟨P, hP, fun i ↦ ?_⟩
  simp only [Finset.notMem_empty, false_iff]
  intro hiP
  exact Finset.notMem_empty (p i) ((h0 (p i)).mpr ⟨mem_pointSet_iff.mpr ⟨i, rfl⟩, hiP⟩)

lemma filter_mem_indexHalfplaneTraces {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    {F : Finset (EuclideanSpace ℝ (Fin 2))} (hF : F ∈ halfplaneTraces (pointSet p))
    [DecidablePred (fun i : Fin n ↦ p i ∈ F)] :
    Finset.univ.filter (fun i : Fin n ↦ p i ∈ F) ∈ indexHalfplaneTraces p := by
  rcases mem_halfplaneTraces_iff.mp hF with ⟨P, hP, hFP⟩
  refine mem_indexHalfplaneTraces_iff.mpr ⟨P, hP, fun i ↦ ?_⟩
  simp [hFP (p i), mem_pointSet_iff]

lemma image_mem_halfplaneTraces_of_mem_indexHalfplaneTraces [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} {A : Finset (Fin n)}
    (hA : A ∈ indexHalfplaneTraces p) :
    A.image p ∈ halfplaneTraces (pointSet p) := by
  rcases mem_indexHalfplaneTraces_iff.mp hA with ⟨P, hP, hAP⟩
  refine mem_halfplaneTraces_iff.mpr ⟨P, hP, fun x ↦ ?_⟩
  simp only [Finset.mem_image, mem_pointSet_iff]
  constructor
  · rintro ⟨i, hiA, rfl⟩
    exact ⟨⟨i, rfl⟩, (hAP i).mp hiA⟩
  · rintro ⟨⟨i, rfl⟩, hiP⟩
    exact ⟨i, (hAP i).mpr hiP, rfl⟩

/-! ### 3. Indicator Vectors, Discrepancy Pairings, and Discrepancy Bodies -/

/-- The indicator vector `𝟏_F ∈ ℝⁿ` of a planar point set `F` along `p : Fin n → ℝ²`. -/
def indicatorVec (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact WithLp.toLp 2 fun i : Fin n ↦ if p i ∈ F then (1 : ℝ) else 0

@[simp]
lemma indicatorVec_apply (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) (i : Fin n) [Decidable (p i ∈ F)] :
    indicatorVec p F i = if p i ∈ F then 1 else 0 := by
  simp only [indicatorVec, PiLp.toLp_apply]
  split_ifs <;> rfl

@[simp]
lemma indicatorVec_empty (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    indicatorVec p ∅ = 0 := by
  ext i
  simp [indicatorVec]

/-- Inner product formula `⟪𝟏_F, z⟫ = ∑_{p_i ∈ F} z_i`. -/
lemma inner_indicatorVec (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) (z : EuclideanSpace ℝ (Fin n))
    [DecidablePred (fun i : Fin n ↦ p i ∈ F)] :
    ⟪indicatorVec p F, z⟫ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ p i ∈ F), z i := by
  rw [PiLp.inner_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [indicatorVec_apply, RCLike.inner_apply, conj_trivial]
  split_ifs <;> ring

/-- The index-level indicator vector `𝟏_A ∈ ℝⁿ` of a subset `A ⊆ Fin n`. -/
def indexIndicatorVec (A : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if i ∈ A then (1 : ℝ) else 0

lemma indexIndicatorVec_def (A : Finset (Fin n)) :
    indexIndicatorVec A = WithLp.toLp 2 fun i : Fin n ↦ if i ∈ A then (1 : ℝ) else 0 := by rfl

@[simp]
lemma indexIndicatorVec_apply (A : Finset (Fin n)) (i : Fin n) :
    indexIndicatorVec A i = if i ∈ A then 1 else 0 := by rfl

@[simp]
lemma indexIndicatorVec_empty : indexIndicatorVec (∅ : Finset (Fin n)) = 0 := by
  ext i
  simp [indexIndicatorVec]

lemma inner_indexIndicatorVec (A : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪indexIndicatorVec A, z⟫ = ∑ i ∈ A, z i := by
  rw [PiLp.inner_apply]
  have hrew : ∀ i : Fin n, @inner ℝ ℝ _ (indexIndicatorVec A i) (z i) =
      if i ∈ A then z i else 0 := by
    intro i
    simp only [indexIndicatorVec_apply, RCLike.inner_apply, conj_trivial]
    split_ifs <;> ring
  simp_rw [hrew, Finset.sum_ite_mem, Finset.univ_inter]

lemma indicatorVec_eq_indexIndicatorVec (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) [DecidablePred (fun i : Fin n ↦ p i ∈ F)] :
    indicatorVec p F = indexIndicatorVec (Finset.univ.filter fun i : Fin n ↦ p i ∈ F) := by
  ext i
  simp [indicatorVec_apply, indexIndicatorVec_apply]

/-- Exact Euclidean `L²`-distance identity `‖𝟏_A - 𝟏_B‖₂² = #(A ∆ B)` on `Fin n`. -/
lemma norm_indexIndicatorVec_sub_sq (A B : Finset (Fin n)) :
    ‖indexIndicatorVec A - indexIndicatorVec B‖ ^ 2 = ((symmDiff A B).card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : Fin n,
      ‖(indexIndicatorVec A - indexIndicatorVec B) i‖ ^ 2 =
        if i ∈ symmDiff A B then (1 : ℝ) else 0 := by
    intro i
    simp only [PiLp.sub_apply, indexIndicatorVec_apply, Real.norm_eq_abs, sq_abs,
      Finset.mem_symmDiff]
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, mul_one,
    nsmul_eq_mul, mul_zero, add_zero]
  congr 2
  ext i
  simp

/-- Signed discrepancy sum `χ(F) = ∑_{p_i ∈ F} χ_i`. -/
def coloringSum (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    (F : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ p i ∈ F), χ i

lemma coloringSum_eq_sum_filter (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    (F : Finset (EuclideanSpace ℝ (Fin 2))) [DecidablePred (fun i : Fin n ↦ p i ∈ F)] :
    coloringSum p χ F = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ p i ∈ F), χ i := by
  classical
  simp only [coloringSum]
  congr 1
  ext i
  simp

lemma coloringSum_eq_inner (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    coloringSum p χ F = ⟪indicatorVec p F, WithLp.toLp 2 χ⟫ := by
  classical
  rw [inner_indicatorVec, coloringSum_eq_sum_filter]

@[simp]
lemma coloringSum_empty (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ) :
    coloringSum p χ ∅ = 0 := by
  simp [coloringSum]

/-- Signed prefix discrepancy sum `∑_{i < k, p_i ∈ F} χ_i`, coinciding with `χ(F ∩ X_k)` when `p`
is injective. -/
def prefixColoringSum (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    (F : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k ∧ p i ∈ F), χ i

lemma prefixColoringSum_eq_sum_filter (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    (F : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    [DecidablePred (fun i : Fin n ↦ (i : ℕ) < k ∧ p i ∈ F)] :
    prefixColoringSum p χ F k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k ∧ p i ∈ F), χ i := by
  classical
  simp only [prefixColoringSum]
  congr 1
  ext i
  simp

@[simp]
lemma prefixColoringSum_zero (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    prefixColoringSum p χ F 0 = 0 := by
  simp [prefixColoringSum]

lemma prefixColoringSum_of_ge (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    (F : Finset (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : n ≤ k) :
    prefixColoringSum p χ F k = coloringSum p χ F := by
  classical
  rw [prefixColoringSum_eq_sum_filter, coloringSum_eq_sum_filter]
  congr 1
  ext i
  simp [lt_of_lt_of_le i.isLt hk]

lemma prefixColoringSum_eq_coloringSum_inter_of_injective
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) (χ : Fin n → ℝ) (F : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    prefixColoringSum p χ F k = coloringSum p χ (F ∩ prefixPointSet p k) := by
  classical
  rw [prefixColoringSum_eq_sum_filter, coloringSum_eq_sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    mem_prefixPointSet_iff]
  constructor
  · rintro ⟨hik, hiF⟩
    exact ⟨hiF, i, hik, rfl⟩
  · rintro ⟨hiF, j, hjk, hjp⟩
    obtain rfl := hp hjp
    exact ⟨hjk, hiF⟩

/-- Signed discrepancy sum `χ(X ∩ S) = ∑_{p_i ∈ S} χ_i` over an arbitrary planar region `S ⊆ ℝ²`. -/
def setColoringSum (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ p i ∈ S), χ i

lemma setColoringSum_eq_sum_filter (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) [DecidablePred (fun i : Fin n ↦ p i ∈ S)] :
    setColoringSum p χ S = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ p i ∈ S), χ i := by
  classical
  simp only [setColoringSum]
  congr 1
  ext i
  simp

lemma setColoringSum_coe_finset (p : Fin n → EuclideanSpace ℝ (Fin 2)) (χ : Fin n → ℝ)
    (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    setColoringSum p χ (F : Set (EuclideanSpace ℝ (Fin 2))) = coloringSum p χ F := by
  classical
  rw [setColoringSum_eq_sum_filter, coloringSum_eq_sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp

/-- Intersection of symmetric slabs `K = {z ∈ ℝⁿ | ∀ j, |⟪v_j, z⟫| ≤ r_j}`. -/
def slabBody {M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ j : Fin M, |⟪v j, z⟫| ≤ r j}

lemma slabBody_def {M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ) :
    slabBody v r = {z | ∀ j : Fin M, |⟪v j, z⟫| ≤ r j} := by rfl

@[simp]
lemma mem_slabBody_iff {M : ℕ} {v : Fin M → EuclideanSpace ℝ (Fin n)} {r : Fin M → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ slabBody v r ↔ ∀ j : Fin M, |⟪v j, z⟫| ≤ r j := by rfl

lemma convex_slabBody {M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ) :
    Convex ℝ (slabBody v r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_slabBody_iff] at hx hy ⊢
  intro j
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc |a * ⟪v j, x⟫ + b * ⟪v j, y⟫|
      ≤ |a * ⟪v j, x⟫| + |b * ⟪v j, y⟫| := abs_add_le _ _
    _ = a * |⟪v j, x⟫| + b * |⟪v j, y⟫| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r j + b * r j := add_le_add (mul_le_mul_of_nonneg_left (hx j) ha)
        (mul_le_mul_of_nonneg_left (hy j) hb)
    _ = (a + b) * r j := by ring
    _ = r j := by rw [hab, one_mul]

lemma isZeroSymmetric_slabBody {M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ) :
    Discrepancy.IsZeroSymmetric (slabBody v r) := by
  rw [Discrepancy.isZeroSymmetric_iff]
  intro z hz
  rw [mem_slabBody_iff] at hz ⊢
  intro j
  simpa [inner_neg_right] using hz j

lemma isClosed_slabBody {M : ℕ} (v : Fin M → EuclideanSpace ℝ (Fin n)) (r : Fin M → ℝ) :
    IsClosed (slabBody v r) := by
  have h_eq : slabBody v r = ⋂ j : Fin M, {z | abs ⟪v j, z⟫ ≤ r j} := by
    ext z
    simp
  rw [h_eq]
  exact isClosed_iInter fun j ↦
    isClosed_le (continuous_abs.comp (continuous_const.inner continuous_id)) continuous_const

/-- The halfplane discrepancy body `K_D(X) = {z ∈ ℝⁿ | ∀ F ∈ ℋ(X), |⟪𝟏_F, z⟫| ≤ D}`. -/
def halfplaneBody (p : Fin n → EuclideanSpace ℝ (Fin 2)) (D : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ F ∈ halfplaneTraces (pointSet p), |⟪indicatorVec p F, z⟫| ≤ D}

lemma halfplaneBody_def (p : Fin n → EuclideanSpace ℝ (Fin 2)) (D : ℝ) :
    halfplaneBody p D =
      {z | ∀ F ∈ halfplaneTraces (pointSet p), |⟪indicatorVec p F, z⟫| ≤ D} := by rfl

@[simp]
lemma mem_halfplaneBody_iff {p : Fin n → EuclideanSpace ℝ (Fin 2)} {D : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ halfplaneBody p D ↔
      ∀ F ∈ halfplaneTraces (pointSet p), |⟪indicatorVec p F, z⟫| ≤ D := by rfl

lemma convex_halfplaneBody (p : Fin n → EuclideanSpace ℝ (Fin 2)) (D : ℝ) :
    Convex ℝ (halfplaneBody p D) := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfplaneBody_iff] at hx hy ⊢
  intro F hF
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc |a * ⟪indicatorVec p F, x⟫ + b * ⟪indicatorVec p F, y⟫|
      ≤ |a * ⟪indicatorVec p F, x⟫| + |b * ⟪indicatorVec p F, y⟫| := abs_add_le _ _
    _ = a * |⟪indicatorVec p F, x⟫| + b * |⟪indicatorVec p F, y⟫| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * D + b * D := add_le_add (mul_le_mul_of_nonneg_left (hx F hF) ha)
        (mul_le_mul_of_nonneg_left (hy F hF) hb)
    _ = (a + b) * D := by ring
    _ = D := by rw [hab, one_mul]

lemma isZeroSymmetric_halfplaneBody (p : Fin n → EuclideanSpace ℝ (Fin 2)) (D : ℝ) :
    Discrepancy.IsZeroSymmetric (halfplaneBody p D) := by
  rw [Discrepancy.isZeroSymmetric_iff]
  intro z hz
  rw [mem_halfplaneBody_iff] at hz ⊢
  intro F hF
  simpa [inner_neg_right] using hz F hF

lemma isClosed_halfplaneBody (p : Fin n → EuclideanSpace ℝ (Fin 2)) (D : ℝ) :
    IsClosed (halfplaneBody p D) := by
  have h_eq : halfplaneBody p D =
      ⋂ F ∈ halfplaneTraces (pointSet p), {z | abs ⟪indicatorVec p F, z⟫ ≤ D} := by
    ext z
    simp only [mem_halfplaneBody_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h_eq]
  exact isClosed_biInter fun F _ ↦
    isClosed_le (continuous_abs.comp (continuous_const.inner continuous_id)) continuous_const

/-- Existence of a separating direction `u ∈ ℝ² \ {0}` making `i ↦ ⟪u, p i⟫` injective whenever
`p : Fin n → ℝ²` is injective. -/
lemma exists_direction_injective_inner {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) :
    ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧ Function.Injective (fun i : Fin n ↦ ⟪u, p i⟫) := by
  classical
  let badSlopes : Finset ℝ :=
    (Finset.univ ×ˢ Finset.univ).biUnion fun q : Fin n × Fin n ↦
      if p q.1 1 = p q.2 1 then ∅ else {-(p q.1 0 - p q.2 0) / (p q.1 1 - p q.2 1)}
  let t : ℝ := if h : badSlopes.Nonempty then badSlopes.max' h + 1 else 0
  have ht_notMem : t ∉ badSlopes := by
    by_cases h : badSlopes.Nonempty
    · simp only [t, h, ↓reduceDIte]
      intro hmem
      have hle := Finset.le_max' badSlopes _ hmem
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, t]
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 : u 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h0
    simp [u] at h1
  refine ⟨u, hu_ne, fun i j hij ↦ ?_⟩
  by_contra hne
  have hcalc : (p i 0 - p j 0) + t * (p i 1 - p j 1) = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, u, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial] at hij
    linarith
  by_cases hy : p i 1 = p j 1
  · have hy0 : p i 1 - p j 1 = 0 := sub_eq_zero.mpr hy
    rw [hy0, mul_zero, add_zero] at hcalc
    have hx : p i 0 = p j 0 := sub_eq_zero.mp hcalc
    apply hne (hp ?_)
    ext k
    fin_cases k
    · exact hx
    · exact hy
  · apply ht_notMem
    rw [Finset.mem_biUnion]
    refine ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, ?_⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, Finset.mem_singleton]
    have hsub : p i 1 - p j 1 ≠ 0 := sub_ne_zero.mpr hy
    apply eq_div_of_mul_eq hsub
    linarith

/-- Boundedness of the halfplane discrepancy body: for any injective point set `p : Fin n → ℝ²`
and `z ∈ K_D(X)`, every coordinate satisfies `|z_i| ≤ 2D`. -/
lemma halfplaneBody_subset_box {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) {D : ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ halfplaneBody p D) (i : Fin n) : |z i| ≤ 2 * D := by
  classical
  obtain ⟨u, hu_ne, hu_inj⟩ := exists_direction_injective_inner hp
  let c := ⟪u, p i⟫
  let F₁ : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (pointSet p).filter fun x ↦ ⟪u, x⟫ ≤ c
  let F₂ : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (pointSet p).filter fun x ↦ ⟪u, x⟫ < c
  have hF₁ : F₁ ∈ halfplaneTraces (pointSet p) :=
    mem_halfplaneTraces_iff_exists_closed.mpr ⟨u, c, hu_ne, fun x ↦ by simp [F₁]⟩
  have hF₂ : F₂ ∈ halfplaneTraces (pointSet p) :=
    mem_halfplaneTraces_iff_exists_open.mpr ⟨u, c, hu_ne, fun x ↦ by simp [F₂]⟩
  have hdiff : ⟪indicatorVec p F₁, z⟫ - ⟪indicatorVec p F₂, z⟫ = z i := by
    rw [inner_indicatorVec, inner_indicatorVec]
    have hf₁ : Finset.univ.filter (fun j : Fin n ↦ p j ∈ F₁) =
        insert i (Finset.univ.filter fun j : Fin n ↦ p j ∈ F₂) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, F₁, F₂,
        mem_pointSet_iff]
      constructor
      · rintro ⟨_, hle⟩
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl (hu_inj heq)
        · exact Or.inr ⟨⟨j, rfl⟩, hlt⟩
      · rintro (heq | ⟨_, hlt⟩)
        · rw [heq]
          exact ⟨⟨i, rfl⟩, le_rfl⟩
        · exact ⟨⟨j, rfl⟩, hlt.le⟩
    have hi_notMem : i ∉ Finset.univ.filter (fun j : Fin n ↦ p j ∈ F₂) := by
      simp [F₂, c]
    rw [hf₁, Finset.sum_insert hi_notMem]
    ring
  rw [mem_halfplaneBody_iff] at hz
  calc |z i| = |⟪indicatorVec p F₁, z⟫ - ⟪indicatorVec p F₂, z⟫| := by rw [hdiff]
    _ ≤ |⟪indicatorVec p F₁, z⟫| + |⟪indicatorVec p F₂, z⟫| := abs_sub _ _
    _ ≤ D + D := add_le_add (hz F₁ hF₁) (hz F₂ hF₂)
    _ = 2 * D := by ring

/-- When `p` is injective, `K_D(X)` is bounded in `ℝⁿ`. -/
lemma isBounded_halfplaneBody_of_injective {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) (D : ℝ) :
    Bornology.IsBounded (halfplaneBody p D) := by
  by_cases hD : 0 ≤ D
  · refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
      ⟨2 * D * Real.sqrt n, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ (2 * D * Real.sqrt n) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖z i‖ ^ 2
          ≤ ∑ _i : Fin n, (2 * D) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            have hb := halfplaneBody_subset_box hp hz i
            have h2D : 0 ≤ 2 * D := by positivity
            exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg h2D]; exact hb)
        _ = (n : ℝ) * (2 * D) ^ 2 := by simp [mul_comm]
        _ = (Real.sqrt n) ^ 2 * (2 * D) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        _ = (2 * D * Real.sqrt n) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  · have hemp : halfplaneBody p D = ∅ := by
      ext z
      simp only [mem_halfplaneBody_iff, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨∅, empty_mem_halfplaneTraces _, ?_⟩
      simp only [indicatorVec_empty, inner_zero_left, abs_zero, not_le]
      linarith
    rw [hemp]
    exact Bornology.isBounded_empty

end PointSets

/-! ### 4. Dirichlet / Gradient Energy on `ℝⁿ` -/

section Energy

variable {n : ℕ}

/-- The Dirichlet gradient energy `ℰ(ψ) = ∫_{ℝⁿ} ‖gradient ψ z‖₂² dz`. -/
def gradEnergy (ψ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ z, ‖gradient ψ z‖ ^ 2

lemma gradEnergy_def (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    gradEnergy ψ = ∫ z, ‖gradient ψ z‖ ^ 2 := by rfl

lemma gradEnergy_nonneg (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ gradEnergy ψ := by
  rw [gradEnergy_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Every `C_c^∞(ℝⁿ)` function has integrable square. -/
lemma integrable_sq_of_contDiff_hasCompactSupport {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fun z ↦ ψ z ^ 2) := by
  refine Continuous.integrable_of_hasCompactSupport (hψ.continuous.pow 2) ?_
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun z hz ↦ ?_
  rw [Function.mem_support] at hz
  exact subset_tsupport ψ (Function.mem_support.mpr fun h0 ↦ hz (by simp [h0]))

/-- Every `C_c^∞(ℝⁿ)` function has integrable squared gradient norm `‖gradient ψ z‖²`. -/
lemma integrable_norm_gradient_sq_of_contDiff_hasCompactSupport {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fun z ↦ ‖gradient ψ z‖ ^ 2) := by
  have hcont_fderiv : Continuous (fun z ↦ fderiv ℝ ψ z) :=
    hψ.continuous_fderiv (by simp)
  have hcont_grad : Continuous (gradient ψ) := by
    have heq : gradient ψ = fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ ψ z) := rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hcont_fderiv
  refine Continuous.integrable_of_hasCompactSupport ((continuous_norm.comp hcont_grad).pow 2) ?_
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun z hz ↦ ?_
  rw [Function.mem_support] at hz
  by_contra hnot
  have hzero : ψ =ᶠ[nhds z] 0 := by
    rw [Filter.EventuallyEq, eventually_nhds_iff]
    refine ⟨(tsupport ψ)ᶜ, fun y hy ↦ ?_, (isClosed_tsupport ψ).isOpen_compl, hnot⟩
    by_contra hy0
    exact hy (subset_tsupport ψ (Function.mem_support.mpr hy0))
  have hg0 : gradient ψ z = 0 := by
    rw [hzero.gradient_eq]
    simp [gradient]
  exact hz (by simp [hg0])

/-- Translation invariance of `gradEnergy`: `ℰ(z ↦ ψ(z + z₀)) = ℰ(ψ)`. -/
lemma gradEnergy_comp_add_right (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n)) :
    gradEnergy (fun z ↦ ψ (z + z₀)) = gradEnergy ψ := by
  rw [gradEnergy_def, gradEnergy_def]
  have hgrad : ∀ z, gradient (fun w ↦ ψ (w + z₀)) z = gradient ψ (z + z₀) := by
    intro z
    simp [gradient, fderiv_comp_add_right]
  simp_rw [hgrad]
  exact integral_add_right_eq_self (fun z ↦ ‖gradient ψ z‖ ^ 2) z₀

end Energy

end

end Papers.arxiv_2610_00375
