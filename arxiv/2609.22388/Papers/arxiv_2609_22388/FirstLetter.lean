module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Parrochia, "Descartes' Circle
   Theorem, Princess Elizabeth, and Spinors", arXiv:2609.22388 (v2),
   https://arxiv.org/abs/2609.22388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DescartesCircle.Basic

import Mathlib.Tactic

/-!
# Descartes' First Letter: Right-Triangle Coordinate System and Planar Elimination

This module formalizes Section 2 (and the Bos projection formulas in Section 3, Footnote 4) of
Daniel Parrochia's *"Descartes' Circle Theorem, Princess Elizabeth, and Spinors"*
(`arXiv:2609.22388v2`) under standard Lean axioms:

1. **Descartes' radii polynomial and first-letter algebraic elimination**:
   - `Papers.«arxiv-2609.22388».firstLetter_linear_z_equation` and
     `Papers.«arxiv-2609.22388».firstLetter_linear_y_equation`: side-by-side subtractions
     cancelling `x^2 + y^2 + z^2` to express `z` and `y` linearly in terms of `x`.
   - `Papers.«arxiv-2609.22388».firstLetter_nonTouching_x_elimination`: general quadratic
     elimination of `y, z` in terms of `x` without assuming mutual tangency of the outer circles.
   - `Papers.«arxiv-2609.22388».firstLetter_bos_projection_formulas` and
     `Papers.«arxiv-2609.22388».firstLetter_descartes_radii_equation`: Bos's projection and
     altitude formulas for `d, f, e^2` in terms of `a, b, c` and division-free elimination to
     `EuclideanGeometry.descartesRadiusPoly a b c x = 0`.
   - `Papers.«arxiv-2609.22388».firstLetterWitness_satisfies`: rational verification on
     `(a, b, c, d, e, f, x, y, z) = (1, 2, 3, 0, 3, 4, 6 / 23, 21 / 23, -20 / 23)`.

2. **Euclidean plane orthogonal frame and geometric first-letter derivations**:
   - `Papers.«arxiv-2609.22388».lineUnit`, `Papers.«arxiv-2609.22388».lineNormal`,
     `Papers.«arxiv-2609.22388».lineProj`, `Papers.«arxiv-2609.22388».perpLineProj`, and
     `Papers.«arxiv-2609.22388».euclid_elements_II_13_plane`: Euclidean plane frame along `AC`,
     orthogonal projections, and Euclid Book II Proposition 13 in `EuclideanSpace ℝ (Fin 2)`.
   - `Papers.«arxiv-2609.22388».firstLetter_plane_pythagoras_and_elimination`,
     `Papers.«arxiv-2609.22388».firstLetter_plane_nonTouching_x_elimination`, and
     `Papers.«arxiv-2609.22388».firstLetter_plane_descartes`: planar derivations directly from
     circles in `EuclideanSpace ℝ (Fin 2)`, instantiated on
     `Papers.«arxiv-2609.22388».secondLetterPlaneCircles`.

## Source correspondence

- `Appolonius.tex` (`arXiv:2609.22388v2`), Section 2 (lines
  92--144) and Section 3 Footnote 4 (lines 193--197).
-/

public section

open scoped EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2609_22388

/-- Subtracting `(a + x)^2 = (d - z)^2 + y^2` from `(c + x)^2 = (f + z)^2 + y^2` cancels
`x^2 + y^2 + z^2` and gives the linear relation
`c^2 + 2 * c * x - a^2 - 2 * a * x = f^2 + 2 * f * z - d^2 + 2 * d * z`. -/
theorem firstLetter_linear_z_equation {a c d f x y z : ℝ}
    (h1 : (a + x) ^ 2 = (d - z) ^ 2 + y ^ 2)
    (h3 : (c + x) ^ 2 = (f + z) ^ 2 + y ^ 2) :
    c ^ 2 + 2 * c * x - a ^ 2 - 2 * a * x = f ^ 2 + 2 * f * z - d ^ 2 + 2 * d * z := by
  linear_combination h3 - h1

/-- Subtracting `(b + x)^2 = (e - y)^2 + z^2` from `(a + x)^2 = (d - z)^2 + y^2` cancels
`x^2 + y^2 + z^2` and gives the linear relation
`a^2 + 2 * a * x - b^2 - 2 * b * x = d^2 - 2 * d * z - e^2 + 2 * e * y`. -/
theorem firstLetter_linear_y_equation {a b d e x y z : ℝ}
    (h1 : (a + x) ^ 2 = (d - z) ^ 2 + y ^ 2)
    (h2 : (b + x) ^ 2 = (e - y) ^ 2 + z ^ 2) :
    a ^ 2 + 2 * a * x - b ^ 2 - 2 * b * x = d ^ 2 - 2 * d * z - e ^ 2 + 2 * e * y := by
  linear_combination h1 - h2

/-- Division-free quadratic elimination of `y` and `z` in terms of `x` for general non-touching
outer circles from Descartes' three first-letter right-triangle equations alone:
`(e * ((d + f)^2 + (a^2 - c^2) + 2 * (a - c) * x))^2 + ((d + f) * ((a^2 - b^2) + 2 * (a - b) * x
+ e^2 - d^2) + d * ((c^2 - a^2) + 2 * (c - a) * x + d^2 - f^2))^2 = 4 * (d + f)^2 * e^2 *
(a + x)^2`. -/
theorem firstLetter_nonTouching_x_elimination {a b c d e f x y z : ℝ}
    (h1 : (a + x) ^ 2 = (d - z) ^ 2 + y ^ 2)
    (h2 : (b + x) ^ 2 = (e - y) ^ 2 + z ^ 2)
    (h3 : (c + x) ^ 2 = (f + z) ^ 2 + y ^ 2) :
    (e * ((d + f) ^ 2 + (a ^ 2 - c ^ 2) + 2 * (a - c) * x)) ^ 2 +
        ((d + f) * ((a ^ 2 - b ^ 2) + 2 * (a - b) * x + e ^ 2 - d ^ 2) +
          d * ((c ^ 2 - a ^ 2) + 2 * (c - a) * x + d ^ 2 - f ^ 2)) ^ 2 =
      4 * (d + f) ^ 2 * e ^ 2 * (a + x) ^ 2 := by
  have hz := firstLetter_linear_z_equation h1 h3
  have hy := firstLetter_linear_y_equation h1 h2
  have hdz : e * ((d + f) ^ 2 + (a ^ 2 - c ^ 2) + 2 * (a - c) * x) =
      2 * (d + f) * e * (d - z) := by
    linear_combination -e * hz
  have hey : (d + f) * ((a ^ 2 - b ^ 2) + 2 * (a - b) * x + e ^ 2 - d ^ 2) +
        d * ((c ^ 2 - a ^ 2) + 2 * (c - a) * x + d ^ 2 - f ^ 2) =
      2 * (d + f) * e * y := by
    linear_combination (d + f) * hy + d * hz
  rw [hdz, hey]
  linear_combination -4 * (d + f) ^ 2 * e ^ 2 * h1

/-- Bos's algebraic projection and altitude identities expressing `d`, `f`, and `e^2` in terms of
the outer radii `a, b, c` when the three outer circles are mutually externally tangent. -/
theorem firstLetter_bos_projection_formulas {a b c d e f : ℝ}
    (hbase : d + f = a + c)
    (haeb : d ^ 2 + e ^ 2 = (a + b) ^ 2)
    (hceb : f ^ 2 + e ^ 2 = (b + c) ^ 2) :
    2 * (a + c) * d = 2 * (a ^ 2 + a * c + a * b - b * c) ∧
      2 * (a + c) * f = 2 * (c ^ 2 + b * c + a * c - a * b) ∧
      (a + c) ^ 2 * e ^ 2 = 4 * a * b * c * (a + b + c) := by
  have hd2f2 : d ^ 2 - f ^ 2 = (a + b) ^ 2 - (b + c) ^ 2 := by
    linear_combination haeb - hceb
  have hd_eq : 2 * (a + c) * d = 2 * (a ^ 2 + a * c + a * b - b * c) := by
    calc 2 * (a + c) * d
      _ = 2 * (d + f) * d := by rw [hbase]
      _ = (d + f) ^ 2 + (d ^ 2 - f ^ 2) := by ring
      _ = (a + c) ^ 2 + ((a + b) ^ 2 - (b + c) ^ 2) := by rw [hbase, hd2f2]
      _ = 2 * (a ^ 2 + a * c + a * b - b * c) := by ring
  have hf_eq : 2 * (a + c) * f = 2 * (c ^ 2 + b * c + a * c - a * b) := by
    linear_combination 2 * (a + c) * hbase - hd_eq
  have he_eq : (a + c) ^ 2 * e ^ 2 = 4 * a * b * c * (a + b + c) := by
    calc (a + c) ^ 2 * e ^ 2
      _ = (a + c) ^ 2 * (d ^ 2 + e ^ 2) - (1 / 4 : ℝ) * (2 * (a + c) * d) ^ 2 := by ring
      _ = (a + c) ^ 2 * (a + b) ^ 2 -
            (1 / 4 : ℝ) * (2 * (a ^ 2 + a * c + a * b - b * c)) ^ 2 := by
          rw [haeb, hd_eq]
      _ = 4 * a * b * c * (a + b + c) := by ring
  exact ⟨hd_eq, hf_eq, he_eq⟩

/-- Complete division-free elimination of the spatial coordinates `(d, e, f, y, z)` from
Descartes' first-letter right-triangle system yields Descartes' symmetric degree-four radii
equation `EuclideanGeometry.descartesRadiusPoly a b c x = 0`. -/
theorem firstLetter_descartes_radii_equation {a b c d e f x y z : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (h1 : (a + x) ^ 2 = (d - z) ^ 2 + y ^ 2)
    (h2 : (b + x) ^ 2 = (e - y) ^ 2 + z ^ 2)
    (h3 : (c + x) ^ 2 = (f + z) ^ 2 + y ^ 2)
    (hbase : d + f = a + c)
    (haeb : d ^ 2 + e ^ 2 = (a + b) ^ 2)
    (hceb : f ^ 2 + e ^ 2 = (b + c) ^ 2) :
    EuclideanGeometry.descartesRadiusPoly a b c x = 0 := by
  obtain ⟨hd_eq, _, he_eq⟩ := firstLetter_bos_projection_formulas hbase haeb hceb
  have hz_eq := firstLetter_linear_z_equation h1 h3
  have hy_eq := firstLetter_linear_y_equation h1 h2
  have hd2f2 : d ^ 2 - f ^ 2 = (a + b) ^ 2 - (b + c) ^ 2 := by
    linear_combination haeb - hceb
  have h2dz : 2 * (a + c) * d = (a + c) ^ 2 + (a + b) ^ 2 - (b + c) ^ 2 := by
    linear_combination hd_eq
  have hzz : (a + c) * z = (c - a) * (x - b) := by
    have h2zz : 2 * ((a + c) * z) = 2 * ((c - a) * (x - b)) := by
      calc 2 * ((a + c) * z)
        _ = 2 * (a + c) * z := by ring
        _ = 2 * (d + f) * z := by rw [hbase]
        _ = (f ^ 2 + 2 * f * z - d ^ 2 + 2 * d * z) + (d ^ 2 - f ^ 2) := by ring
        _ = (c ^ 2 + 2 * c * x - a ^ 2 - 2 * a * x) +
              ((a + b) ^ 2 - (b + c) ^ 2) := by rw [← hz_eq, hd2f2]
        _ = 2 * ((c - a) * (x - b)) := by ring
    linarith
  have h4es : 4 * (a + c) ^ 2 * e ^ 2 = 16 * a * b * c * (a + b + c) := by
    linear_combination 4 * he_eq
  have h4ey : 4 * (a + c) ^ 2 * (e * y) =
      2 * (a + c) ^ 2 * ((a + x) ^ 2 - (b + x) ^ 2 + (a + b) ^ 2) -
        (2 * (a + c) * d) ^ 2 + 2 * (2 * (a + c) * d) * ((a + c) * z) := by
    calc 4 * (a + c) ^ 2 * (e * y)
      _ = 2 * (a + c) ^ 2 * (2 * e * y) := by ring
      _ = 2 * (a + c) ^ 2 * ((a ^ 2 + 2 * a * x - b ^ 2 - 2 * b * x) +
            (d ^ 2 + e ^ 2) - 2 * d ^ 2 + 2 * d * z) := by
          rw [hy_eq]; ring
      _ = 2 * (a + c) ^ 2 * ((a + x) ^ 2 - (b + x) ^ 2 + (a + b) ^ 2) -
            (2 * (a + c) * d) ^ 2 + 2 * (2 * (a + c) * d) * ((a + c) * z) := by
          rw [haeb]; ring
  have h4ys : 4 * (a + c) ^ 2 * y ^ 2 =
      4 * (a + c) ^ 2 * (a + x) ^ 2 -
        (2 * (a + c) * d - 2 * ((a + c) * z)) ^ 2 := by
    calc 4 * (a + c) ^ 2 * y ^ 2
      _ = 4 * (a + c) ^ 2 * ((d - z) ^ 2 + y ^ 2) -
            (2 * (a + c) * d - 2 * ((a + c) * z)) ^ 2 := by ring
      _ = 4 * (a + c) ^ 2 * (a + x) ^ 2 -
            (2 * (a + c) * d - 2 * ((a + c) * z)) ^ 2 := by rw [← h1]
  have hPQ : 16 * a * b * c * (a + b + c) * (4 * (a + c) ^ 2 * y ^ 2) -
      (4 * (a + c) ^ 2 * (e * y)) ^ 2 = 0 := by
    rw [← h4es]; ring
  rw [h4ys, h4ey, h2dz, hzz] at hPQ
  have hpoly : 16 * a * b * c * (a + b + c) *
      (4 * (a + c) ^ 2 * (a + x) ^ 2 -
        ((a + c) ^ 2 + (a + b) ^ 2 - (b + c) ^ 2 - 2 * ((c - a) * (x - b))) ^ 2) -
      (2 * (a + c) ^ 2 * ((a + x) ^ 2 - (b + x) ^ 2 + (a + b) ^ 2) -
        ((a + c) ^ 2 + (a + b) ^ 2 - (b + c) ^ 2) ^ 2 +
        2 * ((a + c) ^ 2 + (a + b) ^ 2 - (b + c) ^ 2) * ((c - a) * (x - b))) ^ 2 =
      -64 * (a + c) ^ 2 * EuclideanGeometry.descartesRadiusPoly a b c x := by
    rw [EuclideanGeometry.descartesRadiusPoly_def]
    ring
  rw [hpoly] at hPQ
  have hac : a + c ≠ 0 := (add_pos ha hc).ne'
  have hpref : -64 * (a + c) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hac)
  exact (mul_eq_zero.mp hPQ).resolve_left hpref

/-- Concrete non-degenerate rational verification for Descartes' first-letter right-triangle
equations `(tri_ADF, tri_BDG, tri_CDF, base_sum, tri_AEB, tri_CEB)` and all derived elimination
identities on the Soddy quadruple `(a, b, c, d, e, f, x, y, z) = (1, 2, 3, 0, 3, 4, 6 / 23,
21 / 23, -20 / 23)`. -/
theorem firstLetterWitness_satisfies :
    let a : ℝ := 1
    let b : ℝ := 2
    let c : ℝ := 3
    let d : ℝ := 0
    let e : ℝ := 3
    let f : ℝ := 4
    let x : ℝ := 6 / 23
    let y : ℝ := 21 / 23
    let z : ℝ := -20 / 23
    ((a + x) ^ 2 = (d - z) ^ 2 + y ^ 2 ∧
      (b + x) ^ 2 = (e - y) ^ 2 + z ^ 2 ∧
      (c + x) ^ 2 = (f + z) ^ 2 + y ^ 2 ∧
      d + f = a + c ∧
      d ^ 2 + e ^ 2 = (a + b) ^ 2 ∧
      f ^ 2 + e ^ 2 = (b + c) ^ 2) ∧
    (c ^ 2 + 2 * c * x - a ^ 2 - 2 * a * x = f ^ 2 + 2 * f * z - d ^ 2 + 2 * d * z ∧
      a ^ 2 + 2 * a * x - b ^ 2 - 2 * b * x = d ^ 2 - 2 * d * z - e ^ 2 + 2 * e * y) ∧
    ((e * ((d + f) ^ 2 + (a ^ 2 - c ^ 2) + 2 * (a - c) * x)) ^ 2 +
        ((d + f) * ((a ^ 2 - b ^ 2) + 2 * (a - b) * x + e ^ 2 - d ^ 2) +
          d * ((c ^ 2 - a ^ 2) + 2 * (c - a) * x + d ^ 2 - f ^ 2)) ^ 2 =
      4 * (d + f) ^ 2 * e ^ 2 * (a + x) ^ 2) ∧
    (2 * (a + c) * d = 2 * (a ^ 2 + a * c + a * b - b * c) ∧
      2 * (a + c) * f = 2 * (c ^ 2 + b * c + a * c - a * b) ∧
      (a + c) ^ 2 * e ^ 2 = 4 * a * b * c * (a + b + c)) ∧
    EuclideanGeometry.descartesRadiusPoly a b c x = 0 := by
  intro a b c d e f x y z
  have h1 : (a + x) ^ 2 = (d - z) ^ 2 + y ^ 2 := by norm_num [a, d, x, y, z]
  have h2 : (b + x) ^ 2 = (e - y) ^ 2 + z ^ 2 := by norm_num [b, e, x, y, z]
  have h3 : (c + x) ^ 2 = (f + z) ^ 2 + y ^ 2 := by norm_num [c, f, x, y, z]
  have hbase : d + f = a + c := by norm_num [a, c, d, f]
  have haeb : d ^ 2 + e ^ 2 = (a + b) ^ 2 := by norm_num [a, b, d, e]
  have hceb : f ^ 2 + e ^ 2 = (b + c) ^ 2 := by norm_num [b, c, e, f]
  exact ⟨⟨h1, h2, h3, hbase, haeb, hceb⟩,
    ⟨firstLetter_linear_z_equation h1 h3, firstLetter_linear_y_equation h1 h2⟩,
    firstLetter_nonTouching_x_elimination h1 h2 h3,
    firstLetter_bos_projection_formulas hbase haeb hceb,
    firstLetter_descartes_radii_equation (by norm_num [a]) (by norm_num [c])
      h1 h2 h3 hbase haeb hceb⟩

/-! ### Euclidean Plane Orthogonal Frame and First-Letter Geometry -/

private lemma euclid2_inner_eq (X Y : EuclideanSpace ℝ (Fin 2)) :
    ⟪X, Y⟫ = X 0 * Y 0 + X 1 * Y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma euclid2_dist_sq (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, euclid2_inner_eq]
  simp only [PiLp.sub_apply]
  ring

/-- Unit vector along the directed line from `A` to `C` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lineUnit (A C : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(C 0 - A 0) / dist A C, (C 1 - A 1) / dist A C]

/-- Definitional unfolding of `lineUnit`. -/
theorem lineUnit_def (A C : EuclideanSpace ℝ (Fin 2)) :
    lineUnit A C = !₂[(C 0 - A 0) / dist A C, (C 1 - A 1) / dist A C] := by
  rfl

/-- Unit normal vector obtained by rotating `lineUnit A C` counterclockwise by `π / 2` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lineNormal (A C : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(C 1 - A 1) / dist A C, (C 0 - A 0) / dist A C]

/-- Definitional unfolding of `lineNormal`. -/
theorem lineNormal_def (A C : EuclideanSpace ℝ (Fin 2)) :
    lineNormal A C = !₂[-(C 1 - A 1) / dist A C, (C 0 - A 0) / dist A C] := by
  rfl

/-- Orthogonal projection of a point `P` onto line `AC` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lineProj (A C P : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  A + ⟪P - A, lineUnit A C⟫ • lineUnit A C

/-- Definitional unfolding of `lineProj`. -/
theorem lineProj_def (A C P : EuclideanSpace ℝ (Fin 2)) :
    lineProj A C P = A + ⟪P - A, lineUnit A C⟫ • lineUnit A C := by
  rfl

/-- Orthogonal projection of `D` onto the line through `B` perpendicular to `AC` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def perpLineProj (A C B D : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  lineProj A C B + ⟪D - A, lineNormal A C⟫ • lineNormal A C

/-- Definitional unfolding of `perpLineProj`. -/
theorem perpLineProj_def (A C B D : EuclideanSpace ℝ (Fin 2)) :
    perpLineProj A C B D = lineProj A C B + ⟪D - A, lineNormal A C⟫ • lineNormal A C := by
  rfl

private lemma dist_sq_AC_eq (A C : EuclideanSpace ℝ (Fin 2)) :
    dist A C ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
  rw [euclid2_dist_sq]
  ring

private lemma dist_pow_four_AC_eq (A C : EuclideanSpace ℝ (Fin 2)) :
    dist A C ^ 4 = ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) ^ 2 := by
  calc dist A C ^ 4 = (dist A C ^ 2) ^ 2 := by ring
    _ = ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) ^ 2 := by rw [dist_sq_AC_eq]

/-- Signed projection of `C - A` along `lineUnit A C` equals `dist A C` when `A ≠ C`. -/
theorem inner_C_sub_A_lineUnit {A C : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C) :
    ⟪C - A, lineUnit A C⟫ = dist A C := by
  have hdist_ne : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  rw [euclid2_inner_eq]
  simp only [PiLp.sub_apply, lineUnit_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hdist_ne]
  rw [dist_sq_AC_eq]

/-- Orthogonality of `C - A` and `lineNormal A C`. -/
theorem inner_C_sub_A_lineNormal (A C : EuclideanSpace ℝ (Fin 2)) :
    ⟪C - A, lineNormal A C⟫ = 0 := by
  rw [euclid2_inner_eq]
  simp only [PiLp.sub_apply, lineNormal_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The displacement `P - lineProj A C P` is orthogonal to `C - A` whenever `A ≠ C`. -/
theorem inner_sub_lineProj {A C : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C)
    (P : EuclideanSpace ℝ (Fin 2)) :
    ⟪P - lineProj A C P, C - A⟫ = 0 := by
  have hdist_ne : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  rw [euclid2_inner_eq]
  simp only [lineProj_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [euclid2_inner_eq]
  simp only [PiLp.sub_apply, lineUnit_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hdist_ne]
  rw [dist_sq_AC_eq]
  ring

/-- The displacement `D - perpLineProj A C B D` is orthogonal to the altitude `B - lineProj A C B`
whenever `A ≠ C`. -/
theorem inner_sub_perpLineProj {A C : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C)
    (B D : EuclideanSpace ℝ (Fin 2)) :
    ⟪D - perpLineProj A C B D, B - lineProj A C B⟫ = 0 := by
  have hdist_ne : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  rw [euclid2_inner_eq]
  simp only [perpLineProj_def, lineProj_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, euclid2_inner_eq, lineUnit_def, lineNormal_def, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hdist_ne]
  rw [dist_pow_four_AC_eq, dist_sq_AC_eq]
  ring

/-- Squared Euclidean distance expressed in the orthonormal frame `(lineUnit A C, lineNormal A C)`
centered at `A` (`A ≠ C`). -/
theorem dist_sq_eq_frame_coords {A C : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C)
    (X Y : EuclideanSpace ℝ (Fin 2)) :
    dist X Y ^ 2 =
      (⟪X - A, lineUnit A C⟫ - ⟪Y - A, lineUnit A C⟫) ^ 2 +
        (⟪X - A, lineNormal A C⟫ - ⟪Y - A, lineNormal A C⟫) ^ 2 := by
  have hdist_ne : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  rw [euclid2_dist_sq]
  simp only [euclid2_inner_eq, PiLp.sub_apply, lineUnit_def, lineNormal_def,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hdist_ne]
  rw [dist_sq_AC_eq]
  ring

/-- **Euclid's Elements, Book II, Proposition 13** in `EuclideanSpace ℝ (Fin 2)`: for any triangle
`ACP` with `A ≠ C`, the square of side `PC` opposite angle `A` equals `PA^2 + AC^2` minus twice
the product of `AC` and the signed orthogonal projection `⟪P - A, lineUnit A C⟫` onto `AC`. -/
theorem euclid_elements_II_13_plane {A C P : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C) :
    dist P C ^ 2 = dist P A ^ 2 + dist A C ^ 2 - 2 * dist A C * ⟪P - A, lineUnit A C⟫ := by
  have hA0 : A - A = 0 := sub_self A
  have hPA := dist_sq_eq_frame_coords hAC P A
  have hPC := dist_sq_eq_frame_coords hAC P C
  rw [hA0, inner_zero_left, inner_zero_left] at hPA
  rw [inner_C_sub_A_lineUnit hAC, inner_C_sub_A_lineNormal A C] at hPC
  linear_combination hPC - hPA

/-- Unsigned distance from `A` to `lineProj A C P` when `0 ≤ ⟪P - A, lineUnit A C⟫`. -/
theorem dist_lineProj_eq {A C : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C)
    (P : EuclideanSpace ℝ (Fin 2)) (hnonneg : 0 ≤ ⟪P - A, lineUnit A C⟫) :
    dist A (lineProj A C P) = ⟪P - A, lineUnit A C⟫ := by
  have hdist_ne : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have hsq : dist A (lineProj A C P) ^ 2 = ⟪P - A, lineUnit A C⟫ ^ 2 := by
    rw [euclid2_dist_sq]
    simp only [lineProj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid2_inner_eq,
      PiLp.sub_apply, lineUnit_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hdist_ne]
    rw [dist_sq_AC_eq]
    ring
  exact (sq_eq_sq₀ dist_nonneg hnonneg).mp hsq

/-- Unsigned altitude distance from `P` to `lineProj A C P` when `0 ≤ ⟪P - A, lineNormal A C⟫`. -/
theorem dist_sub_lineProj_eq {A C : EuclideanSpace ℝ (Fin 2)} (hAC : A ≠ C)
    (P : EuclideanSpace ℝ (Fin 2)) (hnonneg : 0 ≤ ⟪P - A, lineNormal A C⟫) :
    dist P (lineProj A C P) = ⟪P - A, lineNormal A C⟫ := by
  have hdist_ne : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have hsq : dist P (lineProj A C P) ^ 2 = ⟪P - A, lineNormal A C⟫ ^ 2 := by
    rw [euclid2_dist_sq]
    simp only [lineProj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid2_inner_eq,
      PiLp.sub_apply, lineUnit_def, lineNormal_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hdist_ne]
    rw [dist_sq_AC_eq]
    ring
  exact (sq_eq_sq₀ dist_nonneg hnonneg).mp hsq

/-- **Euclidean Plane First-Letter Derivation (General Non-Touching Outer Circles)**:
given three outer circles `cA, cB, cC` in `EuclideanSpace ℝ (Fin 2)` with distinct centers
`cA.center ≠ cC.center` (**not** assumed mutually tangent) and a fourth circle `cD` externally
tangent to all three (`AD = a + x`, `BD = b + x`, `CD = c + x`), let `E = lineProj A C B`,
`F = lineProj A C D`, `G = perpLineProj A C B D`, and let `d, e, f, y, z` be the signed frame
coordinates. Then:
1. `BE ⟂ AC`, `DF ⟂ AC`, and `DG ⟂ BE`;
2. the three Pythagorean right-triangle identities `(a + x)^2 = (d - z)^2 + y^2`,
   `(b + x)^2 = (e - y)^2 + z^2`, and `(c + x)^2 = (f + z)^2 + y^2` hold;
3. eliminating `x^2 + y^2 + z^2` yields the general linear relations
   `c^2 + 2*c*x - a^2 - 2*a*x = f^2 + 2*f*z - d^2 + 2*d*z` and
   `a^2 + 2*a*x - b^2 - 2*b*x = d^2 - 2*d*z - e^2 + 2*e*y`. -/
theorem firstLetter_plane_pythagoras_and_elimination
    (cA cB cC cD : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hAC : cA.center ≠ cC.center)
    (hAD : cA.IsExtTangent cD) (hBD : cB.IsExtTangent cD) (hCD : cC.IsExtTangent cD) :
    let A := cA.center
    let B := cB.center
    let C := cC.center
    let D := cD.center
    let E := lineProj A C B
    let F := lineProj A C D
    let G := perpLineProj A C B D
    let d := ⟪B - A, lineUnit A C⟫
    let e := ⟪B - A, lineNormal A C⟫
    let f := dist A C - d
    let y := ⟪D - A, lineNormal A C⟫
    let z := d - ⟪D - A, lineUnit A C⟫
    let a := cA.radius
    let b := cB.radius
    let c := cC.radius
    let x := cD.radius
    (⟪B - E, C - A⟫ = 0 ∧ ⟪D - F, C - A⟫ = 0 ∧ ⟪D - G, B - E⟫ = 0) ∧
    ((a + x) ^ 2 = (d - z) ^ 2 + y ^ 2 ∧
      (b + x) ^ 2 = (e - y) ^ 2 + z ^ 2 ∧
      (c + x) ^ 2 = (f + z) ^ 2 + y ^ 2) ∧
    (c ^ 2 + 2 * c * x - a ^ 2 - 2 * a * x = f ^ 2 + 2 * f * z - d ^ 2 + 2 * d * z ∧
      a ^ 2 + 2 * a * x - b ^ 2 - 2 * b * x = d ^ 2 - 2 * d * z - e ^ 2 + 2 * e * y) := by
  intro A B C D E F G d e f y z a b c x
  have horth : ⟪B - E, C - A⟫ = 0 ∧ ⟪D - F, C - A⟫ = 0 ∧ ⟪D - G, B - E⟫ = 0 :=
    ⟨inner_sub_lineProj hAC B, inner_sub_lineProj hAC D, inner_sub_perpLineProj hAC B D⟩
  have hA0 : A - A = 0 := sub_self A
  have hA0u : ⟪A - A, lineUnit A C⟫ = 0 := by rw [hA0, inner_zero_left]
  have hA0v : ⟪A - A, lineNormal A C⟫ = 0 := by rw [hA0, inner_zero_left]
  have hCu : ⟪C - A, lineUnit A C⟫ = d + f := by
    rw [inner_C_sub_A_lineUnit hAC]; dsimp only [f]; ring
  have hCv : ⟪C - A, lineNormal A C⟫ = 0 := inner_C_sub_A_lineNormal A C
  have hDu : ⟪D - A, lineUnit A C⟫ = d - z := by dsimp only [z]; ring
  have h1 : (a + x) ^ 2 = (d - z) ^ 2 + y ^ 2 := by
    have hdist : dist A D = a + x := by
      rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hAD; exact hAD.1
    have hfr := dist_sq_eq_frame_coords hAC A D
    rw [hdist, hA0u, hA0v, hDu] at hfr
    dsimp only [y] at hfr ⊢
    linear_combination hfr
  have h2 : (b + x) ^ 2 = (e - y) ^ 2 + z ^ 2 := by
    have hdist : dist B D = b + x := by
      rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hBD; exact hBD.1
    have hfr := dist_sq_eq_frame_coords hAC B D
    rw [hdist, hDu] at hfr
    dsimp only [d, e, y] at hfr ⊢
    linear_combination hfr
  have h3 : (c + x) ^ 2 = (f + z) ^ 2 + y ^ 2 := by
    have hdist : dist C D = c + x := by
      rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hCD; exact hCD.1
    have hfr := dist_sq_eq_frame_coords hAC C D
    rw [hdist, hCu, hCv, hDu] at hfr
    dsimp only [y] at hfr ⊢
    linear_combination hfr
  refine ⟨horth, ⟨h1, h2, h3⟩, ?_, ?_⟩
  · exact firstLetter_linear_z_equation h1 h3
  · exact firstLetter_linear_y_equation h1 h2

/-- **Euclidean Plane Non-Touching First-Letter Elimination**: given three outer circles
`cA, cB, cC` in `EuclideanSpace ℝ (Fin 2)` with `cA.center ≠ cC.center` (**not** assumed
mutually tangent) and a fourth circle `cD` externally tangent to all three, eliminating the
Cartesian offsets `y, z` via `firstLetter_plane_pythagoras_and_elimination` and
`firstLetter_nonTouching_x_elimination` yields the general quadratic elimination equation for
`x = cD.radius` in terms of the frame coordinates `d, e, f` and outer radii `a, b, c`. -/
theorem firstLetter_plane_nonTouching_x_elimination
    (cA cB cC cD : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hAC : cA.center ≠ cC.center)
    (hAD : cA.IsExtTangent cD) (hBD : cB.IsExtTangent cD) (hCD : cC.IsExtTangent cD) :
    let A := cA.center
    let B := cB.center
    let C := cC.center
    let d := ⟪B - A, lineUnit A C⟫
    let e := ⟪B - A, lineNormal A C⟫
    let f := dist A C - d
    let a := cA.radius
    let b := cB.radius
    let c := cC.radius
    let x := cD.radius
    (e * ((d + f) ^ 2 + (a ^ 2 - c ^ 2) + 2 * (a - c) * x)) ^ 2 +
        ((d + f) * ((a ^ 2 - b ^ 2) + 2 * (a - b) * x + e ^ 2 - d ^ 2) +
          d * ((c ^ 2 - a ^ 2) + 2 * (c - a) * x + d ^ 2 - f ^ 2)) ^ 2 =
      4 * (d + f) ^ 2 * e ^ 2 * (a + x) ^ 2 := by
  intro A B C d e f a b c x
  have hplane := firstLetter_plane_pythagoras_and_elimination cA cB cC cD hAC hAD hBD hCD
  dsimp only at hplane
  exact firstLetter_nonTouching_x_elimination hplane.2.1.1 hplane.2.1.2.1 hplane.2.1.2.2

/-- Descartes' radii equation for four mutually externally tangent circles in `EuclideanSpace ℝ
(Fin 2)` deduced directly via `firstLetter_plane_pythagoras_and_elimination` and
`firstLetter_descartes_radii_equation`. -/
theorem firstLetter_plane_descartes
    (cA cB cC cD : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (ha : 0 < cA.radius) (hc : 0 < cC.radius)
    (hAB : cA.IsExtTangent cB) (hBC : cB.IsExtTangent cC) (hCA : cC.IsExtTangent cA)
    (hAD : cA.IsExtTangent cD) (hBD : cB.IsExtTangent cD) (hCD : cC.IsExtTangent cD) :
    EuclideanGeometry.descartesRadiusPoly cA.radius cB.radius cC.radius cD.radius = 0 := by
  have hAC_dist : dist cA.center cC.center = cA.radius + cC.radius := by
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hCA
    rw [dist_comm, add_comm]; exact hCA.1
  have hAC : cA.center ≠ cC.center := dist_ne_zero.mp (by linarith)
  have hplane := firstLetter_plane_pythagoras_and_elimination cA cB cC cD hAC hAD hBD hCD
  dsimp only at hplane
  set d := ⟪cB.center - cA.center, lineUnit cA.center cC.center⟫
  set e := ⟪cB.center - cA.center, lineNormal cA.center cC.center⟫
  set f := dist cA.center cC.center - d
  have hA0 : cA.center - cA.center = 0 := sub_self cA.center
  have hA0u : ⟪cA.center - cA.center, lineUnit cA.center cC.center⟫ = 0 := by
    rw [hA0, inner_zero_left]
  have hA0v : ⟪cA.center - cA.center, lineNormal cA.center cC.center⟫ = 0 := by
    rw [hA0, inner_zero_left]
  have hCu : ⟪cC.center - cA.center, lineUnit cA.center cC.center⟫ = d + f := by
    rw [inner_C_sub_A_lineUnit hAC]; dsimp only [f]; ring
  have hCv : ⟪cC.center - cA.center, lineNormal cA.center cC.center⟫ = 0 :=
    inner_C_sub_A_lineNormal cA.center cC.center
  have hbase : d + f = cA.radius + cC.radius := by dsimp only [f]; linarith
  have hAEB : d ^ 2 + e ^ 2 = (cA.radius + cB.radius) ^ 2 := by
    have hdAB : dist cA.center cB.center = cA.radius + cB.radius := by
      rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hAB; exact hAB.1
    have hfr := dist_sq_eq_frame_coords hAC cA.center cB.center
    rw [hdAB, hA0u, hA0v] at hfr
    dsimp only [d, e] at hfr ⊢
    linear_combination -hfr
  have hCEB : f ^ 2 + e ^ 2 = (cB.radius + cC.radius) ^ 2 := by
    have hdBC : dist cB.center cC.center = cB.radius + cC.radius := by
      rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hBC; exact hBC.1
    have hfr := dist_sq_eq_frame_coords hAC cB.center cC.center
    rw [hdBC, hCu, hCv] at hfr
    dsimp only [d, e, f] at hfr ⊢
    linear_combination -hfr
  exact firstLetter_descartes_radii_equation ha hc hplane.2.1.1 hplane.2.1.2.1 hplane.2.1.2.2
    hbase hAEB hCEB

/-- Explicit planar Soddy configuration `secondLetterPlaneCircles` in `EuclideanSpace ℝ (Fin 2)`
with centers `(0, 0)`, `(0, 3)`, `(4, 0)`, `(20/23, 21/23)` and radii `(1, 2, 3, 6/23)`. -/
noncomputable def secondLetterPlaneCircles :
    Fin 4 → EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))
  | 0 => ⟨!₂[0, 0], 1⟩
  | 1 => ⟨!₂[0, 3], 2⟩
  | 2 => ⟨!₂[4, 0], 3⟩
  | 3 => ⟨!₂[20 / 23, 21 / 23], 6 / 23⟩

/-- Definitional unfolding of `secondLetterPlaneCircles`. -/
theorem secondLetterPlaneCircles_def (j : Fin 4) :
    secondLetterPlaneCircles j =
      match j with
      | 0 => ⟨!₂[0, 0], 1⟩
      | 1 => ⟨!₂[0, 3], 2⟩
      | 2 => ⟨!₂[4, 0], 3⟩
      | 3 => ⟨!₂[20 / 23, 21 / 23], 6 / 23⟩ := by
  rfl

@[simp]
lemma secondLetterPlaneCircles_zero_radius : (secondLetterPlaneCircles 0).radius = 1 := by rfl

@[simp]
lemma secondLetterPlaneCircles_one_radius : (secondLetterPlaneCircles 1).radius = 2 := by rfl

@[simp]
lemma secondLetterPlaneCircles_two_radius : (secondLetterPlaneCircles 2).radius = 3 := by rfl

@[simp]
lemma secondLetterPlaneCircles_three_radius : (secondLetterPlaneCircles 3).radius = 6 / 23 := by
  rfl

private lemma euclid2_isExtTangent_mk_iff (p q : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    (⟨p, r₁⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).IsExtTangent ⟨q, r₂⟩ ↔
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (r₁ + r₂) ^ 2 ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ := by
  rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
  refine and_congr_left fun ⟨hr₁, hr₂⟩ ↦ ?_
  rw [← sq_eq_sq₀ dist_nonneg (add_nonneg hr₁ hr₂), euclid2_dist_sq]

/-- All six distinct pairs of `secondLetterPlaneCircles` are mutually externally tangent. -/
theorem secondLetterPlaneCircles_isExtTangent (j k : Fin 4) (hjk : j ≠ k) :
    (secondLetterPlaneCircles j).IsExtTangent (secondLetterPlaneCircles k) := by
  fin_cases j <;> fin_cases k <;> simp only [secondLetterPlaneCircles]
  all_goals first
    | exact absurd rfl hjk
    | (rw [euclid2_isExtTangent_mk_iff]; norm_num)

/-- Applying `firstLetter_plane_descartes` directly to `secondLetterPlaneCircles` recovers
`EuclideanGeometry.descartesRadiusPoly 1 2 3 (6 / 23) = 0`. -/
theorem secondLetterPlaneCircles_firstLetter_descartes :
    EuclideanGeometry.descartesRadiusPoly
      (secondLetterPlaneCircles 0).radius (secondLetterPlaneCircles 1).radius
      (secondLetterPlaneCircles 2).radius (secondLetterPlaneCircles 3).radius = 0 :=
  firstLetter_plane_descartes (secondLetterPlaneCircles 0) (secondLetterPlaneCircles 1)
    (secondLetterPlaneCircles 2) (secondLetterPlaneCircles 3)
    (by simp) (by simp)
    (secondLetterPlaneCircles_isExtTangent 0 1 (by decide))
    (secondLetterPlaneCircles_isExtTangent 1 2 (by decide))
    (secondLetterPlaneCircles_isExtTangent 2 0 (by decide))
    (secondLetterPlaneCircles_isExtTangent 0 3 (by decide))
    (secondLetterPlaneCircles_isExtTangent 1 3 (by decide))
    (secondLetterPlaneCircles_isExtTangent 2 3 (by decide))

/-- Applying `firstLetter_plane_nonTouching_x_elimination` directly to `secondLetterPlaneCircles`
verifies the general quadratic elimination equation on its Euclidean plane frame coordinates. -/
theorem secondLetterPlaneCircles_nonTouching_x_elimination :
    let cA := secondLetterPlaneCircles 0
    let cB := secondLetterPlaneCircles 1
    let cC := secondLetterPlaneCircles 2
    let cD := secondLetterPlaneCircles 3
    let A := cA.center
    let B := cB.center
    let C := cC.center
    let d := ⟪B - A, lineUnit A C⟫
    let e := ⟪B - A, lineNormal A C⟫
    let f := dist A C - d
    let a := cA.radius
    let b := cB.radius
    let c := cC.radius
    let x := cD.radius
    (e * ((d + f) ^ 2 + (a ^ 2 - c ^ 2) + 2 * (a - c) * x)) ^ 2 +
        ((d + f) * ((a ^ 2 - b ^ 2) + 2 * (a - b) * x + e ^ 2 - d ^ 2) +
          d * ((c ^ 2 - a ^ 2) + 2 * (c - a) * x + d ^ 2 - f ^ 2)) ^ 2 =
      4 * (d + f) ^ 2 * e ^ 2 * (a + x) ^ 2 := by
  have hAC : (secondLetterPlaneCircles 0).center ≠ (secondLetterPlaneCircles 2).center := by
    intro h
    have h0 := congrArg (fun p ↦ p 0) h
    norm_num [secondLetterPlaneCircles] at h0
  exact firstLetter_plane_nonTouching_x_elimination (secondLetterPlaneCircles 0)
    (secondLetterPlaneCircles 1) (secondLetterPlaneCircles 2) (secondLetterPlaneCircles 3) hAC
    (secondLetterPlaneCircles_isExtTangent 0 3 (by decide))
    (secondLetterPlaneCircles_isExtTangent 1 3 (by decide))
    (secondLetterPlaneCircles_isExtTangent 2 3 (by decide))

private lemma dist_origin_four_zero :
    dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[4, 0] = 4 :=
  (sq_eq_sq₀ dist_nonneg (by norm_num)).mp (by rw [euclid2_dist_sq]; norm_num)

/-- Counterexample showing that omitting the factor `b` from the middle term `2 * b * x` in
`(b + x)^2` (`b^2 + 2 * x + x^2 = e^2 - 2 * e * y + y^2 + z^2`) fails on the planar Soddy
configuration `secondLetterPlaneCircles` (`(b, e, x, y, z) = (2, 3, 6 / 23, 21 / 23, -20 / 23)`). -/
theorem firstLetter_eq2_printed_counterexample :
    let A := (secondLetterPlaneCircles 0).center
    let B := (secondLetterPlaneCircles 1).center
    let C := (secondLetterPlaneCircles 2).center
    let D := (secondLetterPlaneCircles 3).center
    let d := ⟪B - A, lineUnit A C⟫
    let e := ⟪B - A, lineNormal A C⟫
    let y := ⟪D - A, lineNormal A C⟫
    let z := d - ⟪D - A, lineUnit A C⟫
    let b := (secondLetterPlaneCircles 1).radius
    let x := (secondLetterPlaneCircles 3).radius
    (∀ j k, j ≠ k → (secondLetterPlaneCircles j).IsExtTangent (secondLetterPlaneCircles k)) ∧
      b ^ 2 + 2 * x + x ^ 2 ≠ e ^ 2 - 2 * e * y + y ^ 2 + z ^ 2 := by
  refine ⟨secondLetterPlaneCircles_isExtTangent, ?_⟩
  simp only [euclid2_inner_eq, lineUnit_def, lineNormal_def, secondLetterPlaneCircles,
    dist_origin_four_zero, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Counterexample showing that omitting the constant term `+ f^2` when subtracting
`(a + x)^2 = (d - z)^2 + y^2` from `(c + x)^2 = (f + z)^2 + y^2`
(`c^2 + 2 * c * x - a^2 - 2 * a * x = 2 * f * z - d^2 + 2 * d * z`) fails on the planar Soddy
configuration `secondLetterPlaneCircles`. -/
theorem firstLetter_z_subtraction_printed_counterexample :
    let A0 := (secondLetterPlaneCircles 0).center
    let B0 := (secondLetterPlaneCircles 1).center
    let C0 := (secondLetterPlaneCircles 2).center
    let D0 := (secondLetterPlaneCircles 3).center
    let d := ⟪B0 - A0, lineUnit A0 C0⟫
    let f := dist A0 C0 - d
    let z := d - ⟪D0 - A0, lineUnit A0 C0⟫
    let a := (secondLetterPlaneCircles 0).radius
    let c := (secondLetterPlaneCircles 2).radius
    let x := (secondLetterPlaneCircles 3).radius
    (∀ j k, j ≠ k → (secondLetterPlaneCircles j).IsExtTangent (secondLetterPlaneCircles k)) ∧
      c ^ 2 + 2 * c * x - a ^ 2 - 2 * a * x ≠ 2 * f * z - d ^ 2 + 2 * d * z := by
  refine ⟨secondLetterPlaneCircles_isExtTangent, ?_⟩
  simp only [euclid2_inner_eq, lineUnit_def, secondLetterPlaneCircles, dist_origin_four_zero,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Counterexample showing that evaluating `2 * √(a * b * c * (a + b + c) / (a + c))` without
squaring `(a + c)` inside the radical gives `6 ≠ 3 = e` on `secondLetterPlaneCircles`
(`(a, b, c, e) = (1, 2, 3, 3)`), whereas `2 * √(a * b * c * (a + b + c) / (a + c) ^ 2) = e`
holds. -/
theorem bos_height_formula_printed_counterexample :
    let cA := secondLetterPlaneCircles 0
    let cB := secondLetterPlaneCircles 1
    let cC := secondLetterPlaneCircles 2
    let a := cA.radius
    let b := cB.radius
    let c := cC.radius
    let e := ⟪cB.center - cA.center, lineNormal cA.center cC.center⟫
    (∀ j k, j ≠ k → (secondLetterPlaneCircles j).IsExtTangent (secondLetterPlaneCircles k)) ∧
      2 * Real.sqrt (a * b * c * (a + b + c) / (a + c)) ≠ e ∧
      2 * Real.sqrt (a * b * c * (a + b + c) / (a + c) ^ 2) = e := by
  refine ⟨secondLetterPlaneCircles_isExtTangent, ?_, ?_⟩
  · simp only [euclid2_inner_eq, lineNormal_def, secondLetterPlaneCircles, dist_origin_four_zero,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h9 : ((1 : ℝ) * 2 * 3 * (1 + 2 + 3) / (1 + 3)) = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
    norm_num
  · simp only [euclid2_inner_eq, lineNormal_def, secondLetterPlaneCircles, dist_origin_four_zero,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h94 : ((1 : ℝ) * 2 * 3 * (1 + 2 + 3) / (1 + 3) ^ 2) = (3 / 2) ^ 2 := by norm_num
    rw [h94, Real.sqrt_sq (by norm_num)]
    norm_num

end Papers.arxiv_2609_22388
