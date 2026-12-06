module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "On two conjectures on
   triangulations of 2-manifolds", arXiv:2608.06863, https://arxiv.org/abs/2608.06863. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06863.KleinBottleTriangulation
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

/-!
# Fundamental-Square Quotient and Barycentric Subdivision for the Klein Bottle

Formalization of the unit-square side-pairing quotient $[0, 1]^2 / {\sim}$ and its 16-triangle
barycentric chart cover corresponding to Cervone's 8-vertex Klein bottle triangulation
`kleinBottle8` in Section 4 of John M. Campbell, *On two conjectures on triangulations of
2-manifolds* (`arXiv:2608.06863`, `TriangulationsV274.tex` lines 427–447).

## Main declarations

- `Papers.arxiv_2608_06863.kbTriVert`: vertex ordering of the 16 triangles of `kleinBottle8`.
- `Papers.arxiv_2608_06863.kbVertCoord`, `Papers.arxiv_2608_06863.kbBary`,
  `Papers.arxiv_2608_06863.kbTriSet`, `Papers.arxiv_2608_06863.kbTriVec`,
  `Papers.arxiv_2608_06863.kbTriVecRealization`, `Papers.arxiv_2608_06863.kbTriVec_agree`:
  16 barycentric charts on $[0, 1]^2$ glued into `KleinBottleQuotient`.

## Source correspondence

- Section 4 (`TriangulationsV274.tex` lines 427–447): the 16 barycentric charts covering $[0, 1]^2$
  and inducing the side-pairing quotient map to `KleinBottleQuotient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06863

open AbstractSimplicialComplex PreAbstractSimplicialComplex unitInterval

section SquareSubdivision

/-- Ordered triple of vertices in `Fin 8` for each of the 16 triangles of `kleinBottle8`. -/
@[expose, nolint defsWithUnderscore] def kbTriVert (k : Fin 16) : Fin 3 → Fin 8 :=
  match k.1 with
  | 0 => ![0, 1, 2]
  | 1 => ![0, 1, 3]
  | 2 => ![0, 2, 4]
  | 3 => ![0, 3, 5]
  | 4 => ![0, 4, 5]
  | 5 => ![1, 2, 5]
  | 6 => ![1, 3, 4]
  | 7 => ![1, 4, 6]
  | 8 => ![1, 5, 7]
  | 9 => ![1, 6, 7]
  | 10 => ![2, 3, 4]
  | 11 => ![2, 3, 7]
  | 12 => ![2, 5, 6]
  | 13 => ![2, 6, 7]
  | 14 => ![3, 5, 7]
  | _ => ![4, 5, 6]

/-- Unit-square coordinates of the three vertices of chart `k : Fin 16`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kbVertCoord (k : Fin 16) : Fin 3 → ℝ × ℝ :=
  match k.1 with
  | 0 => ![((2 / 3 : ℝ), (1 / 3 : ℝ)), ((1 : ℝ), (2 / 3 : ℝ)), ((1 / 3 : ℝ), (2 / 3 : ℝ))]
  | 1 => ![((2 / 3 : ℝ), (1 / 3 : ℝ)), ((1 : ℝ), (2 / 3 : ℝ)), ((1 : ℝ), (1 / 3 : ℝ))]
  | 2 => ![((2 / 3 : ℝ), (1 / 3 : ℝ)), ((1 / 3 : ℝ), (2 / 3 : ℝ)), ((1 / 3 : ℝ), (1 / 3 : ℝ))]
  | 3 => ![((2 / 3 : ℝ), (1 / 3 : ℝ)), ((1 : ℝ), (1 / 3 : ℝ)), ((2 / 3 : ℝ), (0 : ℝ))]
  | 4 => ![((2 / 3 : ℝ), (1 / 3 : ℝ)), ((1 / 3 : ℝ), (1 / 3 : ℝ)), ((2 / 3 : ℝ), (0 : ℝ))]
  | 5 => ![((1 : ℝ), (2 / 3 : ℝ)), ((1 / 3 : ℝ), (2 / 3 : ℝ)), ((2 / 3 : ℝ), (1 : ℝ))]
  | 6 => ![((0 : ℝ), (1 / 3 : ℝ)), ((0 : ℝ), (2 / 3 : ℝ)), ((1 / 3 : ℝ), (1 / 3 : ℝ))]
  | 7 => ![((0 : ℝ), (1 / 3 : ℝ)), ((1 / 3 : ℝ), (1 / 3 : ℝ)), ((1 / 3 : ℝ), (0 : ℝ))]
  | 8 => ![((1 : ℝ), (2 / 3 : ℝ)), ((2 / 3 : ℝ), (1 : ℝ)), ((1 : ℝ), (1 : ℝ))]
  | 9 => ![((0 : ℝ), (1 / 3 : ℝ)), ((1 / 3 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))]
  | 10 => ![((1 / 3 : ℝ), (2 / 3 : ℝ)), ((0 : ℝ), (2 / 3 : ℝ)), ((1 / 3 : ℝ), (1 / 3 : ℝ))]
  | 11 => ![((1 / 3 : ℝ), (2 / 3 : ℝ)), ((0 : ℝ), (2 / 3 : ℝ)), ((0 : ℝ), (1 : ℝ))]
  | 12 => ![((1 / 3 : ℝ), (2 / 3 : ℝ)), ((2 / 3 : ℝ), (1 : ℝ)), ((1 / 3 : ℝ), (1 : ℝ))]
  | 13 => ![((1 / 3 : ℝ), (2 / 3 : ℝ)), ((1 / 3 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))]
  | 14 => ![((1 : ℝ), (1 / 3 : ℝ)), ((2 / 3 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))]
  | _ => ![((1 / 3 : ℝ), (1 / 3 : ℝ)), ((2 / 3 : ℝ), (0 : ℝ)), ((1 / 3 : ℝ), (0 : ℝ))]

/-- Zeroth barycentric coordinate on chart `k : Fin 16`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kbBary0 (k : Fin 16) (p : ℝ × ℝ) : ℝ :=
  match k.1 with
  | 0 => 2 - 3 * p.2
  | 1 => 3 - 3 * p.1
  | 2 => 3 * p.1 - 1
  | 3 => 2 - 3 * p.1 + 3 * p.2
  | 4 => 3 * p.1 + 3 * p.2 - 2
  | 5 => (3 / 2) * p.1 - (3 / 2) * p.2 + 1 / 2
  | 6 => 2 - 3 * p.1 - 3 * p.2
  | 7 => 1 - 3 * p.1
  | 8 => 3 - 3 * p.2
  | 9 => 3 * p.2
  | 10 => 3 * p.1 + 3 * p.2 - 2
  | 11 => 3 * p.1
  | 12 => 3 - 3 * p.2
  | 13 => 3 - 3 * p.2
  | 14 => 3 * p.2
  | _ => 3 * p.2

/-- First barycentric coordinate on chart `k : Fin 16`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kbBary1 (k : Fin 16) (p : ℝ × ℝ) : ℝ :=
  match k.1 with
  | 0 => (3 / 2) * (p.1 + p.2 - 1)
  | 1 => 3 * p.2 - 1
  | 2 => 3 * p.2 - 1
  | 3 => 3 * p.1 - 2
  | 4 => 2 - 3 * p.1
  | 5 => -(3 / 2) * (p.1 + p.2 - 5 / 3)
  | 6 => 3 * p.2 - 1
  | 7 => 3 * p.1 + 3 * p.2 - 1
  | 8 => 3 - 3 * p.1
  | 9 => 3 * p.1
  | 10 => 1 - 3 * p.1
  | 11 => 3 - 3 * p.1 - 3 * p.2
  | 12 => 3 * p.1 - 1
  | 13 => 3 * p.1 + 3 * p.2 - 3
  | 14 => 3 - 3 * p.1
  | _ => 3 * p.1 - 1

/-- Second barycentric coordinate on chart `k : Fin 16`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kbBary2 (k : Fin 16) (p : ℝ × ℝ) : ℝ :=
  match k.1 with
  | 0 => (3 / 2) * (-p.1 + p.2 + 1 / 3)
  | 1 => 3 * p.1 - 3 * p.2 - 1
  | 2 => -3 * p.1 - 3 * p.2 + 3
  | 3 => 1 - 3 * p.2
  | 4 => 1 - 3 * p.2
  | 5 => 3 * p.2 - 2
  | 6 => 3 * p.1
  | 7 => 1 - 3 * p.2
  | 8 => 3 * p.1 + 3 * p.2 - 5
  | 9 => 1 - 3 * p.1 - 3 * p.2
  | 10 => 2 - 3 * p.2
  | 11 => 3 * p.2 - 2
  | 12 => -3 * p.1 + 3 * p.2 - 1
  | 13 => 1 - 3 * p.1
  | 14 => 3 * p.1 - 3 * p.2 - 2
  | _ => 2 - 3 * p.1 - 3 * p.2

/-- Barycentric coordinate tuple on chart `k : Fin 16`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kbBary (k : Fin 16) (p : ℝ × ℝ) : Fin 3 → ℝ
  | 0 => kbBary0 k p
  | 1 => kbBary1 k p
  | 2 => kbBary2 k p

/-- Zeroth barycentric coordinate projection. -/
lemma kbBary_zero (k : Fin 16) (p : ℝ × ℝ) : kbBary k p 0 = kbBary0 k p := rfl
/-- First barycentric coordinate projection. -/
lemma kbBary_one (k : Fin 16) (p : ℝ × ℝ) : kbBary k p 1 = kbBary1 k p := rfl
/-- Second barycentric coordinate projection. -/
lemma kbBary_two (k : Fin 16) (p : ℝ × ℝ) : kbBary k p 2 = kbBary2 k p := rfl

/-- Vertex support in `Finset (Fin 8)` of chart `k : Fin 16`. -/
@[expose, nolint defsWithUnderscore] def kbTriSupport (k : Fin 16) : Finset (Fin 8) :=
  {kbTriVert k 0, kbTriVert k 1, kbTriVert k 2}

/-- Definitional unfolding of `kbTriSupport`. -/
lemma kbTriSupport_def (k : Fin 16) :
    kbTriSupport k = {kbTriVert k 0, kbTriVert k 1, kbTriVert k 2} :=
  rfl

/-- Injectivity of the vertex tuple `kbTriVert k`. -/
lemma kbTriVert_inj (k : Fin 16) : Function.Injective (kbTriVert k) := by
  fin_cases k <;> decide

/-- Cardinality of the 3-vertex support `kbTriSupport k`. -/
lemma kbTriSupport_card (k : Fin 16) : (kbTriSupport k).card = 3 := by
  fin_cases k <;> decide

/-- Distinct charts have distinct 3-vertex supports. -/
lemma kbTriSupport_inj : ∀ a b : Fin 16, kbTriSupport a = kbTriSupport b → a = b := by
  decide

/-- The 24 edges of `kleinBottle8` paired with their two incident chart indices. -/
@[expose, nolint defsWithUnderscore] def kbEdges : List (Fin 8 × Fin 8 × Fin 16 × Fin 16) :=
  [(0, 1, 0, 1), (0, 2, 0, 2), (0, 3, 1, 3), (0, 4, 2, 4), (0, 5, 3, 4),
   (1, 2, 0, 5), (1, 3, 1, 6), (1, 4, 6, 7), (1, 5, 5, 8), (1, 6, 7, 9),
   (1, 7, 8, 9), (2, 3, 10, 11), (2, 4, 2, 10), (2, 5, 5, 12), (2, 6, 12, 13),
   (2, 7, 11, 13), (3, 4, 6, 10), (3, 5, 3, 14), (3, 7, 11, 14), (4, 5, 4, 15),
   (4, 6, 7, 15), (5, 6, 12, 15), (5, 7, 8, 14), (6, 7, 9, 13)]

/-- Definitional unfolding of `kbEdges`. -/
lemma kbEdges_def :
    kbEdges =
      [(0, 1, 0, 1), (0, 2, 0, 2), (0, 3, 1, 3), (0, 4, 2, 4), (0, 5, 3, 4),
       (1, 2, 0, 5), (1, 3, 1, 6), (1, 4, 6, 7), (1, 5, 5, 8), (1, 6, 7, 9),
       (1, 7, 8, 9), (2, 3, 10, 11), (2, 4, 2, 10), (2, 5, 5, 12), (2, 6, 12, 13),
       (2, 7, 11, 13), (3, 4, 6, 10), (3, 5, 3, 14), (3, 7, 11, 14), (4, 5, 4, 15),
       (4, 6, 7, 15), (5, 6, 12, 15), (5, 7, 8, 14), (6, 7, 9, 13)] :=
  rfl

/-- Every ordered pair of vertices in a chart support belongs to `kbEdges`. -/
lemma kbEdge_pair_mem {u w : Fin 8} {k : Fin 16}
    (huw : u < w) (hu : u ∈ kbTriSupport k) (hw : w ∈ kbTriSupport k) :
    ∃ e ∈ kbEdges, e.1 = u ∧ e.2.1 = w ∧ (e.2.2.1 = k ∨ e.2.2.2 = k) := by
  have hchk : (List.finRange 8).all (fun a ↦ (List.finRange 8).all fun b ↦
      (List.finRange 16).all fun m ↦
        !(decide (a < b) && decide (a ∈ kbTriSupport m) && decide (b ∈ kbTriSupport m)) ||
        kbEdges.any fun e ↦ e.1 == a && e.2.1 == b && (e.2.2.1 == m || e.2.2.2 == m)) = true := by
    decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    hchk u (List.mem_finRange u)) w (List.mem_finRange w)) k (List.mem_finRange k)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    List.any_eq_true, beq_iff_eq] at h1
  rcases h1 with hnot | ⟨e, he, ⟨rfl, rfl⟩, hk⟩
  · exfalso
    simp [huw, hu, hw] at hnot
  · exact ⟨e, he, rfl, rfl, hk⟩

/-- Evaluation of `kbTriVert 0`. -/
lemma kbTriVert_0 : kbTriVert 0 = ![0, 1, 2] := rfl
/-- Evaluation of `kbTriVert 1`. -/
lemma kbTriVert_1 : kbTriVert 1 = ![0, 1, 3] := rfl
/-- Evaluation of `kbTriVert 2`. -/
lemma kbTriVert_2 : kbTriVert 2 = ![0, 2, 4] := rfl
/-- Evaluation of `kbTriVert 3`. -/
lemma kbTriVert_3 : kbTriVert 3 = ![0, 3, 5] := rfl
/-- Evaluation of `kbTriVert 4`. -/
lemma kbTriVert_4 : kbTriVert 4 = ![0, 4, 5] := rfl
/-- Evaluation of `kbTriVert 5`. -/
lemma kbTriVert_5 : kbTriVert 5 = ![1, 2, 5] := rfl
/-- Evaluation of `kbTriVert 6`. -/
lemma kbTriVert_6 : kbTriVert 6 = ![1, 3, 4] := rfl
/-- Evaluation of `kbTriVert 7`. -/
lemma kbTriVert_7 : kbTriVert 7 = ![1, 4, 6] := rfl
/-- Evaluation of `kbTriVert 8`. -/
lemma kbTriVert_8 : kbTriVert 8 = ![1, 5, 7] := rfl
/-- Evaluation of `kbTriVert 9`. -/
lemma kbTriVert_9 : kbTriVert 9 = ![1, 6, 7] := rfl
/-- Evaluation of `kbTriVert 10`. -/
lemma kbTriVert_10 : kbTriVert 10 = ![2, 3, 4] := rfl
/-- Evaluation of `kbTriVert 11`. -/
lemma kbTriVert_11 : kbTriVert 11 = ![2, 3, 7] := rfl
/-- Evaluation of `kbTriVert 12`. -/
lemma kbTriVert_12 : kbTriVert 12 = ![2, 5, 6] := rfl
/-- Evaluation of `kbTriVert 13`. -/
lemma kbTriVert_13 : kbTriVert 13 = ![2, 6, 7] := rfl
/-- Evaluation of `kbTriVert 14`. -/
lemma kbTriVert_14 : kbTriVert 14 = ![3, 5, 7] := rfl
/-- Evaluation of `kbTriVert 15`. -/
lemma kbTriVert_15 : kbTriVert 15 = ![4, 5, 6] := rfl

/-- Evaluation of `kbVertCoord 0`. -/
lemma kbVertCoord_0 : kbVertCoord 0 =
    ![((2 / 3 : ℝ), (1 / 3 : ℝ)), ((1 : ℝ), (2 / 3 : ℝ)),
      ((1 / 3 : ℝ), (2 / 3 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 1`. -/
lemma kbVertCoord_1 : kbVertCoord 1 =
    ![((2 / 3 : ℝ), (1 / 3 : ℝ)), ((1 : ℝ), (2 / 3 : ℝ)),
      ((1 : ℝ), (1 / 3 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 2`. -/
lemma kbVertCoord_2 : kbVertCoord 2 =
    ![((2 / 3 : ℝ), (1 / 3 : ℝ)), ((1 / 3 : ℝ), (2 / 3 : ℝ)),
      ((1 / 3 : ℝ), (1 / 3 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 3`. -/
lemma kbVertCoord_3 : kbVertCoord 3 =
    ![((2 / 3 : ℝ), (1 / 3 : ℝ)), ((1 : ℝ), (1 / 3 : ℝ)),
      ((2 / 3 : ℝ), (0 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 4`. -/
lemma kbVertCoord_4 : kbVertCoord 4 =
    ![((2 / 3 : ℝ), (1 / 3 : ℝ)), ((1 / 3 : ℝ), (1 / 3 : ℝ)),
      ((2 / 3 : ℝ), (0 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 5`. -/
lemma kbVertCoord_5 : kbVertCoord 5 =
    ![((1 : ℝ), (2 / 3 : ℝ)), ((1 / 3 : ℝ), (2 / 3 : ℝ)),
      ((2 / 3 : ℝ), (1 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 6`. -/
lemma kbVertCoord_6 : kbVertCoord 6 =
    ![((0 : ℝ), (1 / 3 : ℝ)), ((0 : ℝ), (2 / 3 : ℝ)),
      ((1 / 3 : ℝ), (1 / 3 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 7`. -/
lemma kbVertCoord_7 : kbVertCoord 7 =
    ![((0 : ℝ), (1 / 3 : ℝ)), ((1 / 3 : ℝ), (1 / 3 : ℝ)),
      ((1 / 3 : ℝ), (0 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 8`. -/
lemma kbVertCoord_8 : kbVertCoord 8 =
    ![((1 : ℝ), (2 / 3 : ℝ)), ((2 / 3 : ℝ), (1 : ℝ)),
      ((1 : ℝ), (1 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 9`. -/
lemma kbVertCoord_9 : kbVertCoord 9 =
    ![((0 : ℝ), (1 / 3 : ℝ)), ((1 / 3 : ℝ), (0 : ℝ)),
      ((0 : ℝ), (0 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 10`. -/
lemma kbVertCoord_10 : kbVertCoord 10 =
    ![((1 / 3 : ℝ), (2 / 3 : ℝ)), ((0 : ℝ), (2 / 3 : ℝ)),
      ((1 / 3 : ℝ), (1 / 3 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 11`. -/
lemma kbVertCoord_11 : kbVertCoord 11 =
    ![((1 / 3 : ℝ), (2 / 3 : ℝ)), ((0 : ℝ), (2 / 3 : ℝ)),
      ((0 : ℝ), (1 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 12`. -/
lemma kbVertCoord_12 : kbVertCoord 12 =
    ![((1 / 3 : ℝ), (2 / 3 : ℝ)), ((2 / 3 : ℝ), (1 : ℝ)),
      ((1 / 3 : ℝ), (1 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 13`. -/
lemma kbVertCoord_13 : kbVertCoord 13 =
    ![((1 / 3 : ℝ), (2 / 3 : ℝ)), ((1 / 3 : ℝ), (1 : ℝ)),
      ((0 : ℝ), (1 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 14`. -/
lemma kbVertCoord_14 : kbVertCoord 14 =
    ![((1 : ℝ), (1 / 3 : ℝ)), ((2 / 3 : ℝ), (0 : ℝ)),
      ((1 : ℝ), (0 : ℝ))] := rfl
/-- Evaluation of `kbVertCoord 15`. -/
lemma kbVertCoord_15 : kbVertCoord 15 =
    ![((1 / 3 : ℝ), (1 / 3 : ℝ)), ((2 / 3 : ℝ), (0 : ℝ)),
      ((1 / 3 : ℝ), (0 : ℝ))] := rfl

/-- Evaluation of `kbBary0 0`. -/
lemma kbBary0_0 (p : ℝ × ℝ) : kbBary0 0 p = 2 - 3 * p.2 := rfl
/-- Evaluation of `kbBary0 1`. -/
lemma kbBary0_1 (p : ℝ × ℝ) : kbBary0 1 p = 3 - 3 * p.1 := rfl
/-- Evaluation of `kbBary0 2`. -/
lemma kbBary0_2 (p : ℝ × ℝ) : kbBary0 2 p = 3 * p.1 - 1 := rfl
/-- Evaluation of `kbBary0 3`. -/
lemma kbBary0_3 (p : ℝ × ℝ) : kbBary0 3 p = 2 - 3 * p.1 + 3 * p.2 := rfl
/-- Evaluation of `kbBary0 4`. -/
lemma kbBary0_4 (p : ℝ × ℝ) : kbBary0 4 p = 3 * p.1 + 3 * p.2 - 2 := rfl
/-- Evaluation of `kbBary0 5`. -/
lemma kbBary0_5 (p : ℝ × ℝ) : kbBary0 5 p = (3 / 2) * p.1 - (3 / 2) * p.2 + 1 / 2 := rfl
/-- Evaluation of `kbBary0 6`. -/
lemma kbBary0_6 (p : ℝ × ℝ) : kbBary0 6 p = 2 - 3 * p.1 - 3 * p.2 := rfl
/-- Evaluation of `kbBary0 7`. -/
lemma kbBary0_7 (p : ℝ × ℝ) : kbBary0 7 p = 1 - 3 * p.1 := rfl
/-- Evaluation of `kbBary0 8`. -/
lemma kbBary0_8 (p : ℝ × ℝ) : kbBary0 8 p = 3 - 3 * p.2 := rfl
/-- Evaluation of `kbBary0 9`. -/
lemma kbBary0_9 (p : ℝ × ℝ) : kbBary0 9 p = 3 * p.2 := rfl
/-- Evaluation of `kbBary0 10`. -/
lemma kbBary0_10 (p : ℝ × ℝ) : kbBary0 10 p = 3 * p.1 + 3 * p.2 - 2 := rfl
/-- Evaluation of `kbBary0 11`. -/
lemma kbBary0_11 (p : ℝ × ℝ) : kbBary0 11 p = 3 * p.1 := rfl
/-- Evaluation of `kbBary0 12`. -/
lemma kbBary0_12 (p : ℝ × ℝ) : kbBary0 12 p = 3 - 3 * p.2 := rfl
/-- Evaluation of `kbBary0 13`. -/
lemma kbBary0_13 (p : ℝ × ℝ) : kbBary0 13 p = 3 - 3 * p.2 := rfl
/-- Evaluation of `kbBary0 14`. -/
lemma kbBary0_14 (p : ℝ × ℝ) : kbBary0 14 p = 3 * p.2 := rfl
/-- Evaluation of `kbBary0 15`. -/
lemma kbBary0_15 (p : ℝ × ℝ) : kbBary0 15 p = 3 * p.2 := rfl

/-- Evaluation of `kbBary1 0`. -/
lemma kbBary1_0 (p : ℝ × ℝ) : kbBary1 0 p = (3 / 2) * p.1 + (3 / 2) * p.2 - 3 / 2 := by
  change (3 / 2) * (p.1 + p.2 - 1) = _; ring
/-- Evaluation of `kbBary1 1`. -/
lemma kbBary1_1 (p : ℝ × ℝ) : kbBary1 1 p = 3 * p.2 - 1 := rfl
/-- Evaluation of `kbBary1 2`. -/
lemma kbBary1_2 (p : ℝ × ℝ) : kbBary1 2 p = 3 * p.2 - 1 := rfl
/-- Evaluation of `kbBary1 3`. -/
lemma kbBary1_3 (p : ℝ × ℝ) : kbBary1 3 p = 3 * p.1 - 2 := rfl
/-- Evaluation of `kbBary1 4`. -/
lemma kbBary1_4 (p : ℝ × ℝ) : kbBary1 4 p = 2 - 3 * p.1 := rfl
/-- Evaluation of `kbBary1 5`. -/
lemma kbBary1_5 (p : ℝ × ℝ) : kbBary1 5 p = -(3 / 2) * p.1 - (3 / 2) * p.2 + 5 / 2 := by
  change -(3 / 2) * (p.1 + p.2 - 5 / 3) = _; ring
/-- Evaluation of `kbBary1 6`. -/
lemma kbBary1_6 (p : ℝ × ℝ) : kbBary1 6 p = 3 * p.2 - 1 := rfl
/-- Evaluation of `kbBary1 7`. -/
lemma kbBary1_7 (p : ℝ × ℝ) : kbBary1 7 p = 3 * p.1 + 3 * p.2 - 1 := rfl
/-- Evaluation of `kbBary1 8`. -/
lemma kbBary1_8 (p : ℝ × ℝ) : kbBary1 8 p = 3 - 3 * p.1 := rfl
/-- Evaluation of `kbBary1 9`. -/
lemma kbBary1_9 (p : ℝ × ℝ) : kbBary1 9 p = 3 * p.1 := rfl
/-- Evaluation of `kbBary1 10`. -/
lemma kbBary1_10 (p : ℝ × ℝ) : kbBary1 10 p = 1 - 3 * p.1 := rfl
/-- Evaluation of `kbBary1 11`. -/
lemma kbBary1_11 (p : ℝ × ℝ) : kbBary1 11 p = 3 - 3 * p.1 - 3 * p.2 := rfl
/-- Evaluation of `kbBary1 12`. -/
lemma kbBary1_12 (p : ℝ × ℝ) : kbBary1 12 p = 3 * p.1 - 1 := rfl
/-- Evaluation of `kbBary1 13`. -/
lemma kbBary1_13 (p : ℝ × ℝ) : kbBary1 13 p = 3 * p.1 + 3 * p.2 - 3 := rfl
/-- Evaluation of `kbBary1 14`. -/
lemma kbBary1_14 (p : ℝ × ℝ) : kbBary1 14 p = 3 - 3 * p.1 := rfl
/-- Evaluation of `kbBary1 15`. -/
lemma kbBary1_15 (p : ℝ × ℝ) : kbBary1 15 p = 3 * p.1 - 1 := rfl

/-- Evaluation of `kbBary2 0`. -/
lemma kbBary2_0 (p : ℝ × ℝ) : kbBary2 0 p = -(3 / 2) * p.1 + (3 / 2) * p.2 + 1 / 2 := by
  change (3 / 2) * (-p.1 + p.2 + 1 / 3) = _; ring
/-- Evaluation of `kbBary2 1`. -/
lemma kbBary2_1 (p : ℝ × ℝ) : kbBary2 1 p = 3 * p.1 - 3 * p.2 - 1 := rfl
/-- Evaluation of `kbBary2 2`. -/
lemma kbBary2_2 (p : ℝ × ℝ) : kbBary2 2 p = -3 * p.1 - 3 * p.2 + 3 := rfl
/-- Evaluation of `kbBary2 3`. -/
lemma kbBary2_3 (p : ℝ × ℝ) : kbBary2 3 p = 1 - 3 * p.2 := rfl
/-- Evaluation of `kbBary2 4`. -/
lemma kbBary2_4 (p : ℝ × ℝ) : kbBary2 4 p = 1 - 3 * p.2 := rfl
/-- Evaluation of `kbBary2 5`. -/
lemma kbBary2_5 (p : ℝ × ℝ) : kbBary2 5 p = 3 * p.2 - 2 := rfl
/-- Evaluation of `kbBary2 6`. -/
lemma kbBary2_6 (p : ℝ × ℝ) : kbBary2 6 p = 3 * p.1 := rfl
/-- Evaluation of `kbBary2 7`. -/
lemma kbBary2_7 (p : ℝ × ℝ) : kbBary2 7 p = 1 - 3 * p.2 := rfl
/-- Evaluation of `kbBary2 8`. -/
lemma kbBary2_8 (p : ℝ × ℝ) : kbBary2 8 p = 3 * p.1 + 3 * p.2 - 5 := rfl
/-- Evaluation of `kbBary2 9`. -/
lemma kbBary2_9 (p : ℝ × ℝ) : kbBary2 9 p = 1 - 3 * p.1 - 3 * p.2 := rfl
/-- Evaluation of `kbBary2 10`. -/
lemma kbBary2_10 (p : ℝ × ℝ) : kbBary2 10 p = 2 - 3 * p.2 := rfl
/-- Evaluation of `kbBary2 11`. -/
lemma kbBary2_11 (p : ℝ × ℝ) : kbBary2 11 p = 3 * p.2 - 2 := rfl
/-- Evaluation of `kbBary2 12`. -/
lemma kbBary2_12 (p : ℝ × ℝ) : kbBary2 12 p = -3 * p.1 + 3 * p.2 - 1 := rfl
/-- Evaluation of `kbBary2 13`. -/
lemma kbBary2_13 (p : ℝ × ℝ) : kbBary2 13 p = 1 - 3 * p.1 := rfl
/-- Evaluation of `kbBary2 14`. -/
lemma kbBary2_14 (p : ℝ × ℝ) : kbBary2 14 p = 3 * p.1 - 3 * p.2 - 2 := rfl
/-- Evaluation of `kbBary2 15`. -/
lemma kbBary2_15 (p : ℝ × ℝ) : kbBary2 15 p = 2 - 3 * p.1 - 3 * p.2 := rfl

/-- Boundary-image classification of chart-vertex pairs `(k, u)` with `u ∈ kbTriSupport k`. -/
lemma kbUnitSupport_part (k : Fin 16) (u : Fin 8) (huS : u ∈ kbTriSupport k) :
    (k, u) ∈ ([(0, 1), (1, 1), (5, 1), (8, 1)] : List (Fin 16 × Fin 8)) ∨
    (k, u) ∈ ([(1, 3), (3, 3), (14, 3)] : List (Fin 16 × Fin 8)) ∨
    (k, u) ∈ ([(5, 5), (8, 5), (12, 5)] : List (Fin 16 × Fin 8)) ∨
    (k, u) ∈ ([(12, 6), (13, 6)] : List (Fin 16 × Fin 8)) ∨
    (k, u) ∈ ([(11, 7), (13, 7)] : List (Fin 16 × Fin 8)) ∨
    (k, u) = (8, 7) ∨ (k, u) = (14, 7) ∨
    (k, u) ∈ ([(0, 0), (0, 2), (1, 0), (2, 0), (2, 2), (2, 4), (3, 0), (3, 5),
      (4, 0), (4, 4), (4, 5), (5, 2), (6, 1), (6, 3), (6, 4), (7, 1), (7, 4), (7, 6),
      (9, 1), (9, 6), (9, 7), (10, 2), (10, 3), (10, 4), (11, 2), (11, 3),
      (12, 2), (13, 2), (14, 5), (15, 4), (15, 5), (15, 6)] : List (Fin 16 × Fin 8)) := by
  have hchk : (List.finRange 16).all (fun a ↦ (List.finRange 8).all fun b ↦
      !decide (b ∈ kbTriSupport a) ||
      decide ((a, b) ∈ ([(0, 1), (1, 1), (5, 1), (8, 1)] : List (Fin 16 × Fin 8)) ∨
        (a, b) ∈ ([(1, 3), (3, 3), (14, 3)] : List (Fin 16 × Fin 8)) ∨
        (a, b) ∈ ([(5, 5), (8, 5), (12, 5)] : List (Fin 16 × Fin 8)) ∨
        (a, b) ∈ ([(12, 6), (13, 6)] : List (Fin 16 × Fin 8)) ∨
        (a, b) ∈ ([(11, 7), (13, 7)] : List (Fin 16 × Fin 8)) ∨
        (a, b) = (8, 7) ∨ (a, b) = (14, 7) ∨
        (a, b) ∈ ([(0, 0), (0, 2), (1, 0), (2, 0), (2, 2), (2, 4), (3, 0), (3, 5),
          (4, 0), (4, 4), (4, 5), (5, 2), (6, 1), (6, 3), (6, 4), (7, 1), (7, 4), (7, 6),
          (9, 1), (9, 6), (9, 7), (10, 2), (10, 3), (10, 4), (11, 2), (11, 3),
          (12, 2), (13, 2), (14, 5), (15, 4), (15, 5),
          (15, 6)] : List (Fin 16 × Fin 8)))) = true := by
    decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk k (List.mem_finRange k)) u
    (List.mem_finRange u)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h1
  exact h1.resolve_left (not_not.mpr huS)

attribute [local simp]
  kbTriVert_0 kbTriVert_1 kbTriVert_2 kbTriVert_3 kbTriVert_4 kbTriVert_5
  kbTriVert_6 kbTriVert_7 kbTriVert_8 kbTriVert_9 kbTriVert_10 kbTriVert_11
  kbTriVert_12 kbTriVert_13 kbTriVert_14 kbTriVert_15
  kbVertCoord_0 kbVertCoord_1 kbVertCoord_2 kbVertCoord_3 kbVertCoord_4
  kbVertCoord_5 kbVertCoord_6 kbVertCoord_7 kbVertCoord_8 kbVertCoord_9
  kbVertCoord_10 kbVertCoord_11 kbVertCoord_12 kbVertCoord_13 kbVertCoord_14
  kbVertCoord_15
  kbBary0_0 kbBary0_1 kbBary0_2 kbBary0_3 kbBary0_4 kbBary0_5
  kbBary0_6 kbBary0_7 kbBary0_8 kbBary0_9 kbBary0_10 kbBary0_11
  kbBary0_12 kbBary0_13 kbBary0_14 kbBary0_15
  kbBary1_0 kbBary1_1 kbBary1_2 kbBary1_3 kbBary1_4 kbBary1_5
  kbBary1_6 kbBary1_7 kbBary1_8 kbBary1_9 kbBary1_10 kbBary1_11
  kbBary1_12 kbBary1_13 kbBary1_14 kbBary1_15
  kbBary2_0 kbBary2_1 kbBary2_2 kbBary2_3 kbBary2_4 kbBary2_5
  kbBary2_6 kbBary2_7 kbBary2_8 kbBary2_9 kbBary2_10 kbBary2_11
  kbBary2_12 kbBary2_13 kbBary2_14 kbBary2_15

attribute [local irreducible] kbVertCoord kbBary0 kbBary1 kbBary2

/-- Barycentric coordinates on chart `k` sum to `1`. -/
lemma kbBary_sum (k : Fin 16) (p : ℝ × ℝ) :
    kbBary k p 0 + kbBary k p 1 + kbBary k p 2 = 1 := by
  fin_cases k <;> simp [kbBary] <;> ring

/-- Barycentric coordinates on chart `k` reconstruct the point `p : ℝ × ℝ`. -/
lemma kbBary_reconstruct (k : Fin 16) (p : ℝ × ℝ) :
    kbBary k p 0 * (kbVertCoord k 0).1 + kbBary k p 1 * (kbVertCoord k 1).1 +
      kbBary k p 2 * (kbVertCoord k 2).1 = p.1 ∧
    kbBary k p 0 * (kbVertCoord k 0).2 + kbBary k p 1 * (kbVertCoord k 1).2 +
      kbBary k p 2 * (kbVertCoord k 2).2 = p.2 := by
  fin_cases k <;> simp [kbBary] <;> constructor <;> norm_num <;> ring

/-- Uniqueness of affine barycentric weights on non-degenerate triangle `k`. -/
lemma kbBary_unique (k : Fin 16) (p : ℝ × ℝ) (w0 w1 w2 : ℝ)
    (hsum : w0 + w1 + w2 = 1)
    (hx : w0 * (kbVertCoord k 0).1 + w1 * (kbVertCoord k 1).1 + w2 * (kbVertCoord k 2).1 = p.1)
    (hy : w0 * (kbVertCoord k 0).2 + w1 * (kbVertCoord k 1).2 + w2 * (kbVertCoord k 2).2 = p.2) :
    w0 = kbBary k p 0 ∧ w1 = kbBary k p 1 ∧ w2 = kbBary k p 2 := by
  fin_cases k <;>
    (simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, kbBary,
      kbVertCoord_0, kbVertCoord_1, kbVertCoord_2, kbVertCoord_3,
      kbVertCoord_4, kbVertCoord_5, kbVertCoord_6, kbVertCoord_7,
      kbVertCoord_8, kbVertCoord_9, kbVertCoord_10, kbVertCoord_11,
      kbVertCoord_12, kbVertCoord_13, kbVertCoord_14, kbVertCoord_15,
      kbBary0_0, kbBary0_1, kbBary0_2, kbBary0_3,
      kbBary0_4, kbBary0_5, kbBary0_6, kbBary0_7,
      kbBary0_8, kbBary0_9, kbBary0_10, kbBary0_11,
      kbBary0_12, kbBary0_13, kbBary0_14, kbBary0_15,
      kbBary1_0, kbBary1_1, kbBary1_2, kbBary1_3,
      kbBary1_4, kbBary1_5, kbBary1_6, kbBary1_7,
      kbBary1_8, kbBary1_9, kbBary1_10, kbBary1_11,
      kbBary1_12, kbBary1_13, kbBary1_14, kbBary1_15,
      kbBary2_0, kbBary2_1, kbBary2_2, kbBary2_3,
      kbBary2_4, kbBary2_5, kbBary2_6, kbBary2_7,
      kbBary2_8, kbBary2_9, kbBary2_10, kbBary2_11,
      kbBary2_12, kbBary2_13, kbBary2_14, kbBary2_15,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hx hy ⊢
     norm_num at hx hy ⊢
     exact ⟨by linarith, by linarith, by linarith⟩)

/-- Closed triangle subset of $I \times I$ covered by chart `k : Fin 16`. -/
@[nolint defsWithUnderscore]
def kbTriSet (k : Fin 16) : Set (I × I) :=
  {q | 0 ≤ kbBary k (q.1, q.2) 0 ∧ 0 ≤ kbBary k (q.1, q.2) 1 ∧ 0 ≤ kbBary k (q.1, q.2) 2}

/-- Membership criterion for `kbTriSet`. -/
lemma mem_kbTriSet_iff (k : Fin 16) (q : I × I) :
    q ∈ kbTriSet k ↔
      0 ≤ kbBary0 k (q.1, q.2) ∧ 0 ≤ kbBary1 k (q.1, q.2) ∧ 0 ≤ kbBary2 k (q.1, q.2) :=
  Iff.rfl

/-- Each chart subset `kbTriSet k` is closed in $I \times I$. -/
lemma isClosed_kbTriSet (k : Fin 16) : IsClosed (kbTriSet k) := by
  have hc0 : Continuous fun q : I × I ↦ kbBary0 k (q.1, q.2) := by
    fin_cases k <;>
      (simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        kbBary0_0, kbBary0_1, kbBary0_2, kbBary0_3,
        kbBary0_4, kbBary0_5, kbBary0_6, kbBary0_7,
        kbBary0_8, kbBary0_9, kbBary0_10, kbBary0_11,
        kbBary0_12, kbBary0_13, kbBary0_14, kbBary0_15]
       fun_prop)
  have hc1 : Continuous fun q : I × I ↦ kbBary1 k (q.1, q.2) := by
    fin_cases k <;>
      (simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        kbBary1_0, kbBary1_1, kbBary1_2, kbBary1_3,
        kbBary1_4, kbBary1_5, kbBary1_6, kbBary1_7,
        kbBary1_8, kbBary1_9, kbBary1_10, kbBary1_11,
        kbBary1_12, kbBary1_13, kbBary1_14, kbBary1_15]
       fun_prop)
  have hc2 : Continuous fun q : I × I ↦ kbBary2 k (q.1, q.2) := by
    fin_cases k <;>
      (simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        kbBary2_0, kbBary2_1, kbBary2_2, kbBary2_3,
        kbBary2_4, kbBary2_5, kbBary2_6, kbBary2_7,
        kbBary2_8, kbBary2_9, kbBary2_10, kbBary2_11,
        kbBary2_12, kbBary2_13, kbBary2_14, kbBary2_15]
       fun_prop)
  exact (isClosed_le continuous_const hc0).inter
    ((isClosed_le continuous_const hc1).inter (isClosed_le continuous_const hc2))

/-- The 16 charts `kbTriSet k` cover $I \times I$. -/
lemma kbTriSet_cover (q : I × I) : ∃ k : Fin 16, q ∈ kbTriSet k := by
  have hx0 : (0 : ℝ) ≤ q.1 := q.1.2.1
  have hx1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
  have hy0 : (0 : ℝ) ≤ q.2 := q.2.2.1
  have hy1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
  by_cases hx13 : (q.1 : ℝ) ≤ 1 / 3
  · by_cases hy13 : (q.2 : ℝ) ≤ 1 / 3
    · by_cases hd : (q.1 : ℝ) + q.2 ≤ 1 / 3
      · refine ⟨9, ?_⟩
        simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_9, kbBary1_9, kbBary2_9]
        exact ⟨by linarith, by linarith, by linarith⟩
      · refine ⟨7, ?_⟩
        simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_7, kbBary1_7, kbBary2_7]
        exact ⟨by linarith, by linarith, by linarith⟩
    · by_cases hy23 : (q.2 : ℝ) ≤ 2 / 3
      · by_cases hd : (q.1 : ℝ) + q.2 ≤ 2 / 3
        · refine ⟨6, ?_⟩
          simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_6, kbBary1_6, kbBary2_6]
          exact ⟨by linarith, by linarith, by linarith⟩
        · refine ⟨10, ?_⟩
          simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_10, kbBary1_10, kbBary2_10]
          exact ⟨by linarith, by linarith, by linarith⟩
      · by_cases hd : (q.1 : ℝ) + q.2 ≤ 1
        · refine ⟨11, ?_⟩
          simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_11, kbBary1_11, kbBary2_11]
          exact ⟨by linarith, by linarith, by linarith⟩
        · refine ⟨13, ?_⟩
          simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_13, kbBary1_13, kbBary2_13]
          exact ⟨by linarith, by linarith, by linarith⟩
  · by_cases hx23 : (q.1 : ℝ) ≤ 2 / 3
    · by_cases hy13 : (q.2 : ℝ) ≤ 1 / 3
      · by_cases hd : (q.1 : ℝ) + q.2 ≤ 2 / 3
        · refine ⟨15, ?_⟩
          simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_15, kbBary1_15, kbBary2_15]
          exact ⟨by linarith, by linarith, by linarith⟩
        · refine ⟨4, ?_⟩
          simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_4, kbBary1_4, kbBary2_4]
          exact ⟨by linarith, by linarith, by linarith⟩
      · by_cases hy23 : (q.2 : ℝ) ≤ 2 / 3
        · by_cases hd : (q.1 : ℝ) + q.2 ≤ 1
          · refine ⟨2, ?_⟩
            simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_2, kbBary1_2, kbBary2_2]
            exact ⟨by linarith, by linarith, by linarith⟩
          · refine ⟨0, ?_⟩
            simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_0, kbBary1_0, kbBary2_0]
            exact ⟨by linarith, by linarith, by linarith⟩
        · by_cases hd : (q.2 : ℝ) - q.1 ≤ 1 / 3
          · refine ⟨5, ?_⟩
            simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_5, kbBary1_5, kbBary2_5]
            exact ⟨by linarith, by linarith, by linarith⟩
          · refine ⟨12, ?_⟩
            simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_12, kbBary1_12, kbBary2_12]
            exact ⟨by linarith, by linarith, by linarith⟩
    · by_cases hy13 : (q.2 : ℝ) ≤ 1 / 3
      · by_cases hd : (q.2 : ℝ) - q.1 ≤ -(2 / 3)
        · refine ⟨14, ?_⟩
          simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_14, kbBary1_14, kbBary2_14]
          exact ⟨by linarith, by linarith, by linarith⟩
        · refine ⟨3, ?_⟩
          simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_3, kbBary1_3, kbBary2_3]
          exact ⟨by linarith, by linarith, by linarith⟩
      · by_cases hy23 : (q.2 : ℝ) ≤ 2 / 3
        · by_cases hd : (q.1 : ℝ) - q.2 ≤ 1 / 3
          · refine ⟨0, ?_⟩
            simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_0, kbBary1_0, kbBary2_0]
            exact ⟨by linarith, by linarith, by linarith⟩
          · refine ⟨1, ?_⟩
            simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_1, kbBary1_1, kbBary2_1]
            exact ⟨by linarith, by linarith, by linarith⟩
        · by_cases hd : (q.1 : ℝ) + q.2 ≤ 5 / 3
          · refine ⟨5, ?_⟩
            simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_5, kbBary1_5, kbBary2_5]
            exact ⟨by linarith, by linarith, by linarith⟩
          · refine ⟨8, ?_⟩
            simp only [kbTriSet, Set.mem_ofPred_eq, kbBary, kbBary0_8, kbBary1_8, kbBary2_8]
            exact ⟨by linarith, by linarith, by linarith⟩

/-- Affine embedding of chart `k : Fin 16` into `Fin 8 →₀ ℝ`. -/
@[expose, nolint defsWithUnderscore] noncomputable def kbTriVec (k : Fin 16) (p : ℝ × ℝ) :
    Fin 8 →₀ ℝ :=
  kbBary k p 0 • Finsupp.single (kbTriVert k 0) 1 +
  kbBary k p 1 • Finsupp.single (kbTriVert k 1) 1 +
  kbBary k p 2 • Finsupp.single (kbTriVert k 2) 1

/-- Definitional unfolding of `kbTriVec`. -/
lemma kbTriVec_def (k : Fin 16) (p : ℝ × ℝ) :
    kbTriVec k p =
      kbBary0 k p • Finsupp.single (kbTriVert k 0) 1 +
      kbBary1 k p • Finsupp.single (kbTriVert k 1) 1 +
      kbBary2 k p • Finsupp.single (kbTriVert k 2) 1 :=
  rfl

/-- Lift of a point in `kbTriSet k` to `Realization kleinBottle8`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kbTriVecRealization {k : Fin 16} {q : I × I} (hq : q ∈ kbTriSet k) :
    Realization kleinBottle8 := by
  refine ⟨kbTriVec k (q.1, q.2), mem_realization_iff.mpr
    ⟨{kbTriVert k 0, kbTriVert k 1, kbTriVert k 2}, ?_, ?_⟩⟩
  · change ({kbTriVert k 0, kbTriVert k 1, kbTriVert k 2} : Finset (Fin 8)) ∈
      kleinBottle8.faces
    rw [kleinBottle8_def]
    fin_cases k <;> simp [kleinBottle8Faces_def, kbTriVert_0, kbTriVert_1, kbTriVert_2,
      kbTriVert_3, kbTriVert_4, kbTriVert_5, kbTriVert_6, kbTriVert_7, kbTriVert_8,
      kbTriVert_9, kbTriVert_10, kbTriVert_11, kbTriVert_12, kbTriVert_13, kbTriVert_14,
      kbTriVert_15]
  · let S : Set (Fin 8 →₀ ℝ) :=
      Finset.image (fun v ↦ Finsupp.single v (1 : ℝ)) {kbTriVert k 0, kbTriVert k 1, kbTriVert k 2}
    let f : Fin 3 → Fin 8 →₀ ℝ := fun i ↦ Finsupp.single (kbTriVert k i) 1
    let w : Fin 3 → ℝ := fun i ↦ kbBary k (q.1, q.2) i
    have hcm := Finset.centerMass_mem_convexHull (s := S) (t := Finset.univ)
      (w := w) (z := f) (fun i _ ↦ by
        fin_cases i
        · exact hq.1
        · exact hq.2.1
        · exact hq.2.2)
      (by simp [Fin.sum_univ_three, w, kbBary_sum])
      (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨kbTriVert k i, by fin_cases i <;> simp, rfl⟩))
    rw [Finset.centerMass, Fin.sum_univ_three] at hcm
    have hsum1 : w 0 + w 1 + w 2 = 1 := kbBary_sum k (q.1, q.2)
    rw [hsum1, inv_one, one_smul, Fin.sum_univ_three] at hcm
    convert hcm
    simp only [w, f, kbTriVec, add_assoc]

/-- Underlying coordinate vector of `kbTriVecRealization`. -/
@[simp]
lemma kbTriVecRealization_val {k : Fin 16} {q : I × I} (hq : q ∈ kbTriSet k) :
    (kbTriVecRealization hq).1 = kbTriVec k (q.1, q.2) :=
  rfl

private lemma kbTriVec_ext_fin8 {a0 a1 a2 b0 b1 b2 : ℝ} {u0 u1 u2 w0 w1 w2 : Fin 8}
    (h : ∀ v : Fin 8,
      (if u0 = v then a0 else 0) + (if u1 = v then a1 else 0) + (if u2 = v then a2 else 0) =
      (if w0 = v then b0 else 0) + (if w1 = v then b1 else 0) + (if w2 = v then b2 else 0)) :
    (a0 • Finsupp.single u0 1 + a1 • Finsupp.single u1 1 + a2 • Finsupp.single u2 1 :
      Fin 8 →₀ ℝ) =
    (b0 • Finsupp.single w0 1 + b1 • Finsupp.single w1 1 + b2 • Finsupp.single w2 1) := by
  ext v
  simpa only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero] using h v

private lemma kbTriVec_agree_0a {k₂ : Fin 16} (hk2 : k₂ ∈ ([1, 2] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 0) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 0 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_0, kbBary1_0, kbBary2_0,
       kbBary0_1, kbBary0_2, kbBary1_1, kbBary1_2, kbBary2_1, kbBary2_2, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_0, kbTriVert_1, kbTriVert_2,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_0b {k₂ : Fin 16} (hk2 : k₂ ∈ ([3, 4] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 0) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 0 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_0, kbBary1_0, kbBary2_0,
       kbBary0_3, kbBary0_4, kbBary1_3, kbBary1_4, kbBary2_3, kbBary2_4, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_0, kbTriVert_3, kbTriVert_4,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_0c {k₂ : Fin 16} (hk2 : k₂ ∈ ([5, 8, 10] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 0) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 0 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_0, kbBary1_0, kbBary2_0, kbBary0_5, kbBary0_8, kbBary0_10,
       kbBary1_5, kbBary1_8, kbBary1_10, kbBary2_5, kbBary2_8, kbBary2_10, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_0, kbTriVert_5, kbTriVert_8, kbTriVert_10,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_0d {k₂ : Fin 16} (hk2 : k₂ ∈ ([11, 12, 13] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 0) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 0 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_0, kbBary1_0, kbBary2_0, kbBary0_11, kbBary0_12, kbBary0_13,
       kbBary1_11, kbBary1_12, kbBary1_13, kbBary2_11, kbBary2_12, kbBary2_13, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_0, kbTriVert_11, kbTriVert_12, kbTriVert_13,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_1a {k₂ : Fin 16} (hk2 : k₂ ∈ ([2, 3, 4] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 1) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 1 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_1, kbBary1_1, kbBary2_1, kbBary0_2, kbBary0_3, kbBary0_4,
       kbBary1_2, kbBary1_3, kbBary1_4, kbBary2_2, kbBary2_3, kbBary2_4, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_1, kbTriVert_2, kbTriVert_3, kbTriVert_4,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_1b {k₂ : Fin 16} (hk2 : k₂ ∈ ([5, 8, 14] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 1) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 1 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_1, kbBary1_1, kbBary2_1, kbBary0_5, kbBary0_8, kbBary0_14,
       kbBary1_5, kbBary1_8, kbBary1_14, kbBary2_5, kbBary2_8, kbBary2_14, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_1, kbTriVert_5, kbTriVert_8, kbTriVert_14,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_2a {k₂ : Fin 16} (hk2 : k₂ ∈ ([3, 4] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 2) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 2 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_2, kbBary1_2, kbBary2_2,
       kbBary0_3, kbBary0_4, kbBary1_3, kbBary1_4, kbBary2_3, kbBary2_4, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_2, kbTriVert_3, kbTriVert_4,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_2b {k₂ : Fin 16} (hk2 : k₂ ∈ ([5, 6] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 2) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 2 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_2, kbBary1_2, kbBary2_2,
       kbBary0_5, kbBary0_6, kbBary1_5, kbBary1_6, kbBary2_5, kbBary2_6, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_2, kbTriVert_5, kbTriVert_6,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_2c {k₂ : Fin 16} (hk2 : k₂ ∈ ([7, 10, 11] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 2) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 2 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_2, kbBary1_2, kbBary2_2, kbBary0_7, kbBary0_10, kbBary0_11,
       kbBary1_7, kbBary1_10, kbBary1_11, kbBary2_7, kbBary2_10, kbBary2_11, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_2, kbTriVert_7, kbTriVert_10, kbTriVert_11,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_2d {k₂ : Fin 16} (hk2 : k₂ ∈ ([12, 13, 15] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 2) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 2 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_2, kbBary1_2, kbBary2_2, kbBary0_12, kbBary0_13, kbBary0_15,
       kbBary1_12, kbBary1_13, kbBary1_15, kbBary2_12, kbBary2_13, kbBary2_15, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_2, kbTriVert_12, kbTriVert_13, kbTriVert_15,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_3 {k₂ : Fin 16} (hk2 : k₂ ∈ ([4, 14, 15] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 3) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 3 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_3, kbBary1_3, kbBary2_3, kbBary0_4, kbBary0_14, kbBary0_15,
       kbBary1_4, kbBary1_14, kbBary1_15, kbBary2_4, kbBary2_14, kbBary2_15, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_3, kbTriVert_4, kbTriVert_14, kbTriVert_15,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_4a {k₂ : Fin 16} (hk2 : k₂ ∈ ([6, 7, 10] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 4) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 4 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_4, kbBary1_4, kbBary2_4, kbBary0_6, kbBary0_7, kbBary0_10,
       kbBary1_6, kbBary1_7, kbBary1_10, kbBary2_6, kbBary2_7, kbBary2_10, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_4, kbTriVert_6, kbTriVert_7, kbTriVert_10,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_4b {k₂ : Fin 16} (hk2 : k₂ ∈ ([14, 15] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 4) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 4 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_4, kbBary1_4, kbBary2_4,
       kbBary0_14, kbBary0_15, kbBary1_14, kbBary1_15, kbBary2_14, kbBary2_15, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_4, kbTriVert_14, kbTriVert_15,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_5a {k₂ : Fin 16} (hk2 : k₂ ∈ ([8, 10, 11] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 5) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 5 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_5, kbBary1_5, kbBary2_5, kbBary0_8, kbBary0_10, kbBary0_11,
       kbBary1_8, kbBary1_10, kbBary1_11, kbBary2_8, kbBary2_10, kbBary2_11, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_5, kbTriVert_8, kbTriVert_10, kbTriVert_11,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_5b {k₂ : Fin 16} (hk2 : k₂ ∈ ([12, 13] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 5) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 5 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_5, kbBary1_5, kbBary2_5,
       kbBary0_12, kbBary0_13, kbBary1_12, kbBary1_13, kbBary2_12, kbBary2_13, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_5, kbTriVert_12, kbTriVert_13,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_6a {k₂ : Fin 16} (hk2 : k₂ ∈ ([7, 9, 10] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 6) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 6 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_6, kbBary1_6, kbBary2_6, kbBary0_7, kbBary0_9, kbBary0_10,
       kbBary1_7, kbBary1_9, kbBary1_10, kbBary2_7, kbBary2_9, kbBary2_10, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_6, kbTriVert_7, kbTriVert_9, kbTriVert_10,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_6b {k₂ : Fin 16} (hk2 : k₂ ∈ ([11, 15] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 6) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 6 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_6, kbBary1_6, kbBary2_6,
       kbBary0_11, kbBary0_15, kbBary1_11, kbBary1_15, kbBary2_11, kbBary2_15, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_6, kbTriVert_11, kbTriVert_15,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_7 {k₂ : Fin 16} (hk2 : k₂ ∈ ([9, 10, 15] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 7) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 7 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_7, kbBary1_7, kbBary2_7, kbBary0_9, kbBary0_10, kbBary0_15,
       kbBary1_9, kbBary1_10, kbBary1_15, kbBary2_9, kbBary2_10, kbBary2_15, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_7, kbTriVert_9, kbTriVert_10, kbTriVert_15,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_8_9_14 {k₁ k₂ : Fin 16}
    (hk : (k₁, k₂) ∈ ([(8, 12), (9, 15), (14, 15)] : List (Fin 16 × Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet k₁) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec k₁ (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  obtain ⟨h1a, h1b, h1c⟩ := h1; obtain ⟨h2a, h2b, h2c⟩ := h2
  fin_cases k₁ <;> fin_cases k₂
  all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Fin.isValue] at *
  all_goals first | (exfalso; revert hk; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_8, kbBary0_9, kbBary0_12, kbBary0_14, kbBary0_15,
       kbBary1_8, kbBary1_9, kbBary1_12, kbBary1_14, kbBary1_15,
       kbBary2_8, kbBary2_9, kbBary2_12, kbBary2_14, kbBary2_15, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_8, kbTriVert_9, kbTriVert_12, kbTriVert_14, kbTriVert_15,
          Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_10a {k₂ : Fin 16} (hk2 : k₂ ∈ ([11, 12] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 10) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 10 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_10, kbBary1_10, kbBary2_10,
       kbBary0_11, kbBary0_12, kbBary1_11, kbBary1_12, kbBary2_11, kbBary2_12, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_10, kbTriVert_11, kbTriVert_12,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_10b {k₂ : Fin 16} (hk2 : k₂ ∈ ([13, 15] : List (Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet 10) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec 10 (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases And.intro h1 h2 with ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩
  fin_cases k₂ <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals first | (exfalso; revert hk2; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_10, kbBary1_10, kbBary2_10,
       kbBary0_13, kbBary0_15, kbBary1_13, kbBary1_15, kbBary2_13, kbBary2_15, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_10, kbTriVert_13, kbTriVert_15,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_agree_11_12 {k₁ k₂ : Fin 16}
    (hk : (k₁, k₂) ∈ ([(11, 12), (11, 13), (12, 13)] : List (Fin 16 × Fin 16)))
    {q : I × I} (h1 : q ∈ kbTriSet k₁) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec k₁ (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  obtain ⟨h1a, h1b, h1c⟩ := h1; obtain ⟨h2a, h2b, h2c⟩ := h2
  fin_cases k₁ <;> fin_cases k₂
  all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Fin.isValue] at *
  all_goals first | (exfalso; revert hk; decide) |
    (rw [kbTriVec_def, kbTriVec_def]
     simp only [kbBary, kbBary0_11, kbBary0_12, kbBary0_13,
       kbBary1_11, kbBary1_12, kbBary1_13, kbBary2_11, kbBary2_12, kbBary2_13, Fin.isValue]
       at *
     refine kbTriVec_ext_fin8 fun v ↦ ?_; fin_cases v <;>
       (simp only [kbTriVert_11, kbTriVert_12, kbTriVert_13,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq, Fin.isValue]; split_ifs with h <;>
          first | (exfalso; revert h; decide) | linarith only [h1a, h1b, h1c, h2a, h2b, h2c]))

private lemma kbTriVec_disjoint_lt {k₁ k₂ : Fin 16} (hlt : k₁ < k₂)
    (h0a : ¬(k₁ = 0 ∧ k₂ ∈ ([1, 2] : List (Fin 16))))
    (h0b : ¬(k₁ = 0 ∧ k₂ ∈ ([3, 4] : List (Fin 16))))
    (h0c : ¬(k₁ = 0 ∧ k₂ ∈ ([5, 8, 10] : List (Fin 16))))
    (h0d : ¬(k₁ = 0 ∧ k₂ ∈ ([11, 12, 13] : List (Fin 16))))
    (h1a : ¬(k₁ = 1 ∧ k₂ ∈ ([2, 3, 4] : List (Fin 16))))
    (h1b : ¬(k₁ = 1 ∧ k₂ ∈ ([5, 8, 14] : List (Fin 16))))
    (h2a : ¬(k₁ = 2 ∧ k₂ ∈ ([3, 4] : List (Fin 16))))
    (h2b : ¬(k₁ = 2 ∧ k₂ ∈ ([5, 6] : List (Fin 16))))
    (h2c : ¬(k₁ = 2 ∧ k₂ ∈ ([7, 10, 11] : List (Fin 16))))
    (h2d : ¬(k₁ = 2 ∧ k₂ ∈ ([12, 13, 15] : List (Fin 16))))
    (h3 : ¬(k₁ = 3 ∧ k₂ ∈ ([4, 14, 15] : List (Fin 16))))
    (h4a : ¬(k₁ = 4 ∧ k₂ ∈ ([6, 7, 10] : List (Fin 16))))
    (h4b : ¬(k₁ = 4 ∧ k₂ ∈ ([14, 15] : List (Fin 16))))
    (h5a : ¬(k₁ = 5 ∧ k₂ ∈ ([8, 10, 11] : List (Fin 16))))
    (h5b : ¬(k₁ = 5 ∧ k₂ ∈ ([12, 13] : List (Fin 16))))
    (h6a : ¬(k₁ = 6 ∧ k₂ ∈ ([7, 9, 10] : List (Fin 16))))
    (h6b : ¬(k₁ = 6 ∧ k₂ ∈ ([11, 15] : List (Fin 16))))
    (h7 : ¬(k₁ = 7 ∧ k₂ ∈ ([9, 10, 15] : List (Fin 16))))
    (h89 : ¬((k₁, k₂) ∈ ([(8, 12), (9, 15), (14, 15)] : List (Fin 16 × Fin 16))))
    (h10a : ¬(k₁ = 10 ∧ k₂ ∈ ([11, 12] : List (Fin 16))))
    (h10b : ¬(k₁ = 10 ∧ k₂ ∈ ([13, 15] : List (Fin 16))))
    (h11 : ¬((k₁, k₂) ∈ ([(11, 12), (11, 13), (12, 13)] : List (Fin 16 × Fin 16))))
    {q : I × I} (h1 : q ∈ kbTriSet k₁) (h2 : q ∈ kbTriSet k₂) : False := by
  have hx0 : (0 : ℝ) ≤ q.1 := q.1.2.1; have hx1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
  have hy0 : (0 : ℝ) ≤ q.2 := q.2.2.1; have hy1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
  obtain ⟨h1a', h1b', h1c'⟩ := h1; obtain ⟨h2a', h2b', h2c'⟩ := h2
  fin_cases k₁ <;> fin_cases k₂
  all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at *
  all_goals simp only [Fin.reduceEq, Fin.reduceLT, Fin.isValue, lt_self_iff_false,
              List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true, and_false,
              or_true, not_true_eq_false, not_false_eq_true]
              at hlt h0a h0b h0c h0d h1a h1b h2a h2b h2c h2d
                 h3 h4a h4b h5a h5b h6a h6b h7 h89 h10a h10b h11
  all_goals simp only [kbBary,
      kbBary0_0, kbBary0_1, kbBary0_2, kbBary0_3, kbBary0_4, kbBary0_5,
      kbBary0_6, kbBary0_7, kbBary0_8, kbBary0_9, kbBary0_10, kbBary0_11,
      kbBary0_12, kbBary0_13, kbBary0_14, kbBary0_15,
      kbBary1_0, kbBary1_1, kbBary1_2, kbBary1_3, kbBary1_4, kbBary1_5,
      kbBary1_6, kbBary1_7, kbBary1_8, kbBary1_9, kbBary1_10, kbBary1_11,
      kbBary1_12, kbBary1_13, kbBary1_14, kbBary1_15,
      kbBary2_0, kbBary2_1, kbBary2_2, kbBary2_3, kbBary2_4, kbBary2_5,
      kbBary2_6, kbBary2_7, kbBary2_8, kbBary2_9, kbBary2_10, kbBary2_11,
      kbBary2_12, kbBary2_13, kbBary2_14, kbBary2_15, Fin.isValue]
      at h1a' h1b' h1c' h2a' h2b' h2c'
  all_goals linarith

private lemma kbTriVec_agree_lt {k₁ k₂ : Fin 16} (hlt : k₁ < k₂) {q : I × I}
    (h1 : q ∈ kbTriSet k₁) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec k₁ (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  by_cases h0a : k₁ = 0 ∧ k₂ ∈ ([1, 2] : List (Fin 16))
  · rcases h0a with ⟨rfl, hk2⟩; exact kbTriVec_agree_0a hk2 h1 h2
  by_cases h0b : k₁ = 0 ∧ k₂ ∈ ([3, 4] : List (Fin 16))
  · rcases h0b with ⟨rfl, hk2⟩; exact kbTriVec_agree_0b hk2 h1 h2
  by_cases h0c : k₁ = 0 ∧ k₂ ∈ ([5, 8, 10] : List (Fin 16))
  · rcases h0c with ⟨rfl, hk2⟩; exact kbTriVec_agree_0c hk2 h1 h2
  by_cases h0d : k₁ = 0 ∧ k₂ ∈ ([11, 12, 13] : List (Fin 16))
  · rcases h0d with ⟨rfl, hk2⟩; exact kbTriVec_agree_0d hk2 h1 h2
  by_cases h1a : k₁ = 1 ∧ k₂ ∈ ([2, 3, 4] : List (Fin 16))
  · rcases h1a with ⟨rfl, hk2⟩; exact kbTriVec_agree_1a hk2 h1 h2
  by_cases h1b : k₁ = 1 ∧ k₂ ∈ ([5, 8, 14] : List (Fin 16))
  · rcases h1b with ⟨rfl, hk2⟩; exact kbTriVec_agree_1b hk2 h1 h2
  by_cases h2a : k₁ = 2 ∧ k₂ ∈ ([3, 4] : List (Fin 16))
  · rcases h2a with ⟨rfl, hk2⟩; exact kbTriVec_agree_2a hk2 h1 h2
  by_cases h2b : k₁ = 2 ∧ k₂ ∈ ([5, 6] : List (Fin 16))
  · rcases h2b with ⟨rfl, hk2⟩; exact kbTriVec_agree_2b hk2 h1 h2
  by_cases h2c : k₁ = 2 ∧ k₂ ∈ ([7, 10, 11] : List (Fin 16))
  · rcases h2c with ⟨rfl, hk2⟩; exact kbTriVec_agree_2c hk2 h1 h2
  by_cases h2d : k₁ = 2 ∧ k₂ ∈ ([12, 13, 15] : List (Fin 16))
  · rcases h2d with ⟨rfl, hk2⟩; exact kbTriVec_agree_2d hk2 h1 h2
  by_cases h3 : k₁ = 3 ∧ k₂ ∈ ([4, 14, 15] : List (Fin 16))
  · rcases h3 with ⟨rfl, hk2⟩; exact kbTriVec_agree_3 hk2 h1 h2
  by_cases h4a : k₁ = 4 ∧ k₂ ∈ ([6, 7, 10] : List (Fin 16))
  · rcases h4a with ⟨rfl, hk2⟩; exact kbTriVec_agree_4a hk2 h1 h2
  by_cases h4b : k₁ = 4 ∧ k₂ ∈ ([14, 15] : List (Fin 16))
  · rcases h4b with ⟨rfl, hk2⟩; exact kbTriVec_agree_4b hk2 h1 h2
  by_cases h5a : k₁ = 5 ∧ k₂ ∈ ([8, 10, 11] : List (Fin 16))
  · rcases h5a with ⟨rfl, hk2⟩; exact kbTriVec_agree_5a hk2 h1 h2
  by_cases h5b : k₁ = 5 ∧ k₂ ∈ ([12, 13] : List (Fin 16))
  · rcases h5b with ⟨rfl, hk2⟩; exact kbTriVec_agree_5b hk2 h1 h2
  by_cases h6a : k₁ = 6 ∧ k₂ ∈ ([7, 9, 10] : List (Fin 16))
  · rcases h6a with ⟨rfl, hk2⟩; exact kbTriVec_agree_6a hk2 h1 h2
  by_cases h6b : k₁ = 6 ∧ k₂ ∈ ([11, 15] : List (Fin 16))
  · rcases h6b with ⟨rfl, hk2⟩; exact kbTriVec_agree_6b hk2 h1 h2
  by_cases h7 : k₁ = 7 ∧ k₂ ∈ ([9, 10, 15] : List (Fin 16))
  · rcases h7 with ⟨rfl, hk2⟩; exact kbTriVec_agree_7 hk2 h1 h2
  by_cases h89 : (k₁, k₂) ∈ ([(8, 12), (9, 15), (14, 15)] : List (Fin 16 × Fin 16))
  · exact kbTriVec_agree_8_9_14 h89 h1 h2
  by_cases h10a : k₁ = 10 ∧ k₂ ∈ ([11, 12] : List (Fin 16))
  · rcases h10a with ⟨rfl, hk2⟩; exact kbTriVec_agree_10a hk2 h1 h2
  by_cases h10b : k₁ = 10 ∧ k₂ ∈ ([13, 15] : List (Fin 16))
  · rcases h10b with ⟨rfl, hk2⟩; exact kbTriVec_agree_10b hk2 h1 h2
  by_cases h11 : (k₁, k₂) ∈ ([(11, 12), (11, 13), (12, 13)] : List (Fin 16 × Fin 16))
  · exact kbTriVec_agree_11_12 h11 h1 h2
  exact (kbTriVec_disjoint_lt hlt h0a h0b h0c h0d h1a h1b h2a h2b h2c h2d h3 h4a h4b
    h5a h5b h6a h6b h7 h89 h10a h10b h11 h1 h2).elim

/-- Any two charts covering a point `q ∈ I × I` assign the same realization vector. -/
lemma kbTriVec_agree {k₁ k₂ : Fin 16} {q : I × I}
    (h1 : q ∈ kbTriSet k₁) (h2 : q ∈ kbTriSet k₂) :
    kbTriVec k₁ (q.1, q.2) = kbTriVec k₂ (q.1, q.2) := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact kbTriVec_agree_lt hlt h1 h2
  · rfl
  · exact (kbTriVec_agree_lt hgt h2 h1).symm

end SquareSubdivision

end Papers.arxiv_2608_06863

end
