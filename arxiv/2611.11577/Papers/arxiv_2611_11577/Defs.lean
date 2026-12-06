module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Levit, "No regular icosahedron has
   a rational point on every face: a proof checked in Lean", arXiv:2611.11577 (v1),
   https://arxiv.org/abs/2611.11577v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Definitions for the Regular Icosahedron Rational Face Problem

Canonical definitions of the regular icosahedron, its 12 vertices, its 20 closed triangular
faces, rational points in `ℝ^3`, and the predicate `HasRatPoint` for a transformed face
`t + s • (R *ᵥ F_j)`.

## Main declarations

- `Papers.arxiv_2611_11577.φ`: the golden ratio `(1 + √5) / 2`.
- `Papers.arxiv_2611_11577.ev`: evaluates `(a, b) : ℤ × ℤ` as `a + b * φ : ℝ`.
- `Papers.arxiv_2611_11577.vtxCode`, `vertex`: the 12 vertices of the canonical icosahedron.
- `Papers.arxiv_2611_11577.faceIdx`, `face`: the 20 closed triangular faces as convex hulls.
- `Papers.arxiv_2611_11577.IsRat`, `HasRatPoint`: rationality of points and face intersections.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Section 2 and Section 5
  (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

open Matrix

/-- The golden ratio `(1 + √5) / 2`. -/
noncomputable def φ : ℝ := Real.goldenRatio

theorem φ_def : φ = Real.goldenRatio := by unfold φ; rfl

theorem φ_eq : φ = (1 + Real.sqrt 5) / 2 := by unfold φ; rfl

@[simp]
theorem φ_sq : φ ^ 2 = φ + 1 := by
  rw [φ_def]
  exact Real.goldenRatio_sq

/-- Evaluation of an element `a + b φ` of `ℤ[φ]` in `ℝ`. -/
noncomputable def ev (x : ℤ × ℤ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * φ

@[simp]
theorem ev_apply (x : ℤ × ℤ) : ev x = (x.1 : ℝ) + (x.2 : ℝ) * φ := by unfold ev; rfl

/-- Integer-golden-ratio coordinates `(a, b)` for the 12 vertices of the canonical regular
icosahedron `I₀` of edge length `2`. Indices `0..11` are ordered so that antipodal pairs are
`(0, 3)`, `(1, 2)`, `(4, 7)`, `(5, 6)`, `(8, 11)`, `(9, 10)`. -/
def vtxCode : Fin 12 → Fin 3 → ℤ × ℤ :=
  ![ ![(0, 0),  (1, 0),  (0, 1)],
     ![(0, 0),  (1, 0),  (0, -1)],
     ![(0, 0),  (-1, 0), (0, 1)],
     ![(0, 0),  (-1, 0), (0, -1)],
     ![(0, 1),  (0, 0),  (1, 0)],
     ![(0, -1), (0, 0),  (1, 0)],
     ![(0, 1),  (0, 0),  (-1, 0)],
     ![(0, -1), (0, 0),  (-1, 0)],
     ![(1, 0),  (0, 1),  (0, 0)],
     ![(1, 0),  (0, -1), (0, 0)],
     ![(-1, 0), (0, 1),  (0, 0)],
     ![(-1, 0), (0, -1), (0, 0)] ]

theorem vtxCode_def (i : Fin 12) :
    vtxCode i = (![ ![(0, 0),  (1, 0),  (0, 1)],
                    ![(0, 0),  (1, 0),  (0, -1)],
                    ![(0, 0),  (-1, 0), (0, 1)],
                    ![(0, 0),  (-1, 0), (0, -1)],
                    ![(0, 1),  (0, 0),  (1, 0)],
                    ![(0, -1), (0, 0),  (1, 0)],
                    ![(0, 1),  (0, 0),  (-1, 0)],
                    ![(0, -1), (0, 0),  (-1, 0)],
                    ![(1, 0),  (0, 1),  (0, 0)],
                    ![(1, 0),  (0, -1), (0, 0)],
                    ![(-1, 0), (0, 1),  (0, 0)],
                    ![(-1, 0), (0, -1), (0, 0)] ] : Fin 12 → Fin 3 → ℤ × ℤ) i := by
  unfold vtxCode; rfl

/-- The 12 vertices of the canonical regular icosahedron `I₀` in `ℝ^3`. -/
noncomputable def vertex (i : Fin 12) : Fin 3 → ℝ := fun c ↦ ev (vtxCode i c)

@[simp]
theorem vertex_apply (i : Fin 12) (c : Fin 3) : vertex i c = ev (vtxCode i c) := by
  unfold vertex; rfl

/-- The 20 faces of `I₀` as triples of vertex indices. Indices `0..9` are chosen
representatives `F₀, ..., F₉`, and `10 + i` is the opposite face `-Fᵢ`. -/
def faceIdx : Fin 20 → Fin 3 → Fin 12 :=
  ![ ![0, 2, 4],
     ![0, 2, 5],
     ![0, 4, 8],
     ![0, 5, 10],
     ![0, 8, 10],
     ![1, 6, 8],
     ![1, 7, 10],
     ![1, 8, 10],
     ![4, 6, 8],
     ![4, 6, 9],
     ![3, 1, 7],
     ![3, 1, 6],
     ![3, 7, 11],
     ![3, 6, 9],
     ![3, 11, 9],
     ![2, 5, 11],
     ![2, 4, 9],
     ![2, 11, 9],
     ![7, 5, 11],
     ![7, 5, 10] ]

theorem faceIdx_def (j : Fin 20) :
    faceIdx j = (![ ![0, 2, 4],
                    ![0, 2, 5],
                    ![0, 4, 8],
                    ![0, 5, 10],
                    ![0, 8, 10],
                    ![1, 6, 8],
                    ![1, 7, 10],
                    ![1, 8, 10],
                    ![4, 6, 8],
                    ![4, 6, 9],
                    ![3, 1, 7],
                    ![3, 1, 6],
                    ![3, 7, 11],
                    ![3, 6, 9],
                    ![3, 11, 9],
                    ![2, 5, 11],
                    ![2, 4, 9],
                    ![2, 11, 9],
                    ![7, 5, 11],
                    ![7, 5, 10] ] : Fin 20 → Fin 3 → Fin 12) j := by
  unfold faceIdx; rfl

/-- Each closed triangular face `F_j` of `I₀` as the convex hull of its three vertices. -/
noncomputable def face (j : Fin 20) : Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range fun k ↦ vertex (faceIdx j k))

theorem face_def (j : Fin 20) :
    face j = convexHull ℝ (Set.range fun k ↦ vertex (faceIdx j k)) := by
  unfold face; rfl

/-- Predicate expressing that a point in `ℝ^3` has rational coordinates. -/
def IsRat (x : Fin 3 → ℝ) : Prop := ∃ q : Fin 3 → ℚ, ∀ c, x c = (q c : ℝ)

@[simp]
theorem isRat_iff (x : Fin 3 → ℝ) : IsRat x ↔ ∃ q : Fin 3 → ℚ, ∀ c, x c = (q c : ℝ) := by
  unfold IsRat; rfl

/-- Predicate expressing that the `j`-th closed face of the transformed regular icosahedron
`t + s • (R *ᵥ I₀)` contains a rational point. -/
def HasRatPoint (t : Fin 3 → ℝ) (s : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 20) : Prop :=
  ∃ x ∈ face j, IsRat (t + s • (R *ᵥ x))

@[simp]
theorem hasRatPoint_iff (t : Fin 3 → ℝ) (s : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 20) :
    HasRatPoint t s R j ↔ ∃ x ∈ face j, IsRat (t + s • (R *ᵥ x)) := by
  unfold HasRatPoint; rfl

end Papers.arxiv_2611_11577
