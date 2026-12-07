module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tserendorj Batbold, "A Proof of Liu's
   Conjecture on the Fundamental Triangle Inequality", arXiv:2609.10633 (v2),
   https://arxiv.org/abs/2609.10633v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.EquilateralTriangle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Papers.arxiv_2609_10633.AlgebraicLemma

import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle

/-!
# Proof of Liu's Conjecture on the Fundamental Triangle Inequality

This module formalizes Theorem 2.2 of Tserendorj Batbold,
*A Proof of Liu's Conjecture on the Fundamental Triangle Inequality* (`arXiv:2609.10633v2`):
for every nondegenerate Euclidean triangle $ABC$ (`Affine.Triangle ℝ P`) with side lengths
$a, b, c$, circumradius $R$, and inradius $r$,
$$
  \sum_{\mathrm{cyc}} \left(\frac{a(b+c-a)}{bc}\right)^k
  \begin{cases}
    \ge 2 + \left(\frac{2r}{R}\right)^k, & k > 1,\\
    \le 2 + \left(\frac{2r}{R}\right)^k, & k < 1,
  \end{cases}
$$
with equality for $k \ne 0, 1$ if and only if $ABC$ is isosceles, and equality for every
nondegenerate triangle when $k = 0$ or $k = 1$.

## Main declarations

* `Papers.arxiv_2609_10633.sideA`, `sideB`, `sideC`, `semiperimeter`,
  `raviU`, `raviV`, `raviW`: side lengths, semiperimeter, and positive Ravi parameters
  $u = s - a$, $v = s - b$, $w = s - c$ of an `Affine.Triangle ℝ P`.
* `Papers.arxiv_2609_10633.cycTermA`, `cycTermB`, `cycTermC`: the three cyclic terms
  $\frac{a(b+c-a)}{bc}$, $\frac{b(c+a-b)}{ca}$, $\frac{c(a+b-c)}{ab}$.
* `Papers.arxiv_2609_10633.IsIsosceles`: predicate stating that two side lengths of a triangle
  are equal.
* `Papers.arxiv_2609_10633.inradius_eq_volume_div_semiperimeter`,
  `circumradius_eq_mul_sides_div_four_volume`, `volume_sq_eq_heron`,
  `two_mul_inradius_div_circumradius_eq`: classical metric relations $r = \Delta / s$,
  $R = abc / (4\Delta)$, Heron's formula $\Delta^2 = (u+v+w)uvw$, and Euler's ratio
  $2r / R = 8uvw / ((u+v)(v+w)(w+u)) \in (0, 1]$.
* `Papers.arxiv_2609_10633.liu_conjecture_gt_one`,
  `liu_conjecture_lt_one`, `liu_conjecture_eq_iff_isosceles`,
  `liu_conjecture_eq_of_eq_zero_or_eq_one`: Theorem 2.2.

## Source correspondence

* Section 1, Eq. (5): `cycTerm_add_eq`.
* Section 2, Theorem 2.2 (`\label{thm:main}`, `\eqref{eq:mainplus}`, `\eqref{eq:mainminus}`,
  `\eqref{eq:prodXYZ}`, `\eqref{eq:sumXYZ}`, `\eqref{eq:q}`): `liu_conjecture_gt_one`,
  `liu_conjecture_lt_one`, `liu_conjecture_eq_iff_isosceles`,
  `liu_conjecture_eq_of_eq_zero_or_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_10633

open Affine Simplex EuclideanGeometry
open scoped EuclideanGeometry

section MetricElements

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Side length $a = d(B, C)$ opposite vertex `0` of a Euclidean triangle $ABC$. -/
noncomputable def sideA (T : Affine.Triangle ℝ P) : ℝ :=
  dist (T.points 1) (T.points 2)

/-- Definitional unfolding of `sideA`. -/
theorem sideA_def (T : Affine.Triangle ℝ P) :
    sideA T = dist (T.points 1) (T.points 2) :=
  rfl

/-- Side length $b = d(C, A)$ opposite vertex `1` of a Euclidean triangle $ABC$. -/
noncomputable def sideB (T : Affine.Triangle ℝ P) : ℝ :=
  dist (T.points 2) (T.points 0)

/-- Definitional unfolding of `sideB`. -/
theorem sideB_def (T : Affine.Triangle ℝ P) :
    sideB T = dist (T.points 2) (T.points 0) :=
  rfl

/-- Side length $c = d(A, B)$ opposite vertex `2` of a Euclidean triangle $ABC$. -/
noncomputable def sideC (T : Affine.Triangle ℝ P) : ℝ :=
  dist (T.points 0) (T.points 1)

/-- Definitional unfolding of `sideC`. -/
theorem sideC_def (T : Affine.Triangle ℝ P) :
    sideC T = dist (T.points 0) (T.points 1) :=
  rfl

/-- Semiperimeter $s = (a + b + c) / 2$ of a Euclidean triangle. -/
noncomputable def semiperimeter (T : Affine.Triangle ℝ P) : ℝ :=
  (sideA T + sideB T + sideC T) / 2

/-- Definitional unfolding of `semiperimeter`. -/
theorem semiperimeter_def (T : Affine.Triangle ℝ P) :
    semiperimeter T = (sideA T + sideB T + sideC T) / 2 :=
  rfl

/-- First Ravi parameter $u = s - a$ of a Euclidean triangle. -/
noncomputable def raviU (T : Affine.Triangle ℝ P) : ℝ :=
  semiperimeter T - sideA T

/-- Definitional unfolding of `raviU`. -/
theorem raviU_def (T : Affine.Triangle ℝ P) :
    raviU T = semiperimeter T - sideA T :=
  rfl

/-- Second Ravi parameter $v = s - b$ of a Euclidean triangle. -/
noncomputable def raviV (T : Affine.Triangle ℝ P) : ℝ :=
  semiperimeter T - sideB T

/-- Definitional unfolding of `raviV`. -/
theorem raviV_def (T : Affine.Triangle ℝ P) :
    raviV T = semiperimeter T - sideB T :=
  rfl

/-- Third Ravi parameter $w = s - c$ of a Euclidean triangle. -/
noncomputable def raviW (T : Affine.Triangle ℝ P) : ℝ :=
  semiperimeter T - sideC T

/-- Definitional unfolding of `raviW`. -/
theorem raviW_def (T : Affine.Triangle ℝ P) :
    raviW T = semiperimeter T - sideC T :=
  rfl

/-- First cyclic term $X = \frac{a(b + c - a)}{bc}$ of a Euclidean triangle. -/
noncomputable def cycTermA (T : Affine.Triangle ℝ P) : ℝ :=
  sideA T * (sideB T + sideC T - sideA T) / (sideB T * sideC T)

/-- Definitional unfolding of `cycTermA`. -/
theorem cycTermA_def (T : Affine.Triangle ℝ P) :
    cycTermA T = sideA T * (sideB T + sideC T - sideA T) / (sideB T * sideC T) :=
  rfl

/-- Second cyclic term $Y = \frac{b(c + a - b)}{ca}$ of a Euclidean triangle. -/
noncomputable def cycTermB (T : Affine.Triangle ℝ P) : ℝ :=
  sideB T * (sideC T + sideA T - sideB T) / (sideC T * sideA T)

/-- Definitional unfolding of `cycTermB`. -/
theorem cycTermB_def (T : Affine.Triangle ℝ P) :
    cycTermB T = sideB T * (sideC T + sideA T - sideB T) / (sideC T * sideA T) :=
  rfl

/-- Third cyclic term $Z = \frac{c(a + b - c)}{ab}$ of a Euclidean triangle. -/
noncomputable def cycTermC (T : Affine.Triangle ℝ P) : ℝ :=
  sideC T * (sideA T + sideB T - sideC T) / (sideA T * sideB T)

/-- Definitional unfolding of `cycTermC`. -/
theorem cycTermC_def (T : Affine.Triangle ℝ P) :
    cycTermC T = sideC T * (sideA T + sideB T - sideC T) / (sideA T * sideB T) :=
  rfl

/-- Predicate stating that a Euclidean triangle $ABC$ is isosceles (has at least two equal
side lengths). -/
def IsIsosceles (T : Affine.Triangle ℝ P) : Prop :=
  sideA T = sideB T ∨ sideB T = sideC T ∨ sideC T = sideA T

/-- Definitional characterization of `IsIsosceles`. -/
@[simp, grind =]
theorem isIsosceles_iff (T : Affine.Triangle ℝ P) :
    IsIsosceles T ↔ sideA T = sideB T ∨ sideB T = sideC T ∨ sideC T = sideA T :=
  Iff.rfl

/-! ### Side positivity, Heron's formula, Ravi substitution, and $r, R$ identities -/

/-- Side length $a$ of a nondegenerate Euclidean triangle is strictly positive. -/
theorem sideA_pos (T : Affine.Triangle ℝ P) : 0 < sideA T :=
  T.dist_points_pos (by decide)

/-- Side length $b$ of a nondegenerate Euclidean triangle is strictly positive. -/
theorem sideB_pos (T : Affine.Triangle ℝ P) : 0 < sideB T :=
  T.dist_points_pos (by decide)

/-- Side length $c$ of a nondegenerate Euclidean triangle is strictly positive. -/
theorem sideC_pos (T : Affine.Triangle ℝ P) : 0 < sideC T :=
  T.dist_points_pos (by decide)

/-- **Heron's formula**: $\Delta^2 = s(s - a)(s - b)(s - c) = (u + v + w)uvw$. -/
theorem volume_sq_eq_heron (T : Affine.Triangle ℝ P) :
    T.volume ^ 2 = (raviU T + raviV T + raviW T) * raviU T * raviV T * raviW T := by
  let θ := ∠ (T.points 1) (T.points 0) (T.points 2)
  have hvol : T.volume = 2⁻¹ * sideC T * sideB T * Real.sin θ := by
    simpa [sideB_def, sideC_def, θ, dist_comm] using
      T.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)
  have hcos : sideA T ^ 2 = sideC T ^ 2 + sideB T ^ 2 - 2 * sideC T * sideB T * Real.cos θ := by
    have hlaw := EuclideanGeometry.law_cos (T.points 1) (T.points 0) (T.points 2)
    simpa [sideA_def, sideB_def, sideC_def, θ, sq, dist_comm] using hlaw
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hsin_eq : 2 * sideC T * sideB T * Real.sin θ = 4 * T.volume := by linarith
  have hcos_eq : 2 * sideC T * sideB T * Real.cos θ =
      sideC T ^ 2 + sideB T ^ 2 - sideA T ^ 2 := by linarith
  have h16 : (4 * T.volume) ^ 2 + (sideC T ^ 2 + sideB T ^ 2 - sideA T ^ 2) ^ 2 =
      (2 * sideC T * sideB T) ^ 2 := by
    calc
      (4 * T.volume) ^ 2 + (sideC T ^ 2 + sideB T ^ 2 - sideA T ^ 2) ^ 2
        = (2 * sideC T * sideB T * Real.sin θ) ^ 2 +
            (2 * sideC T * sideB T * Real.cos θ) ^ 2 := by rw [hsin_eq, hcos_eq]
      _ = (2 * sideC T * sideB T) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = (2 * sideC T * sideB T) ^ 2 := by rw [htrig, mul_one]
  dsimp [raviU, raviV, raviW, semiperimeter]
  linear_combination (1 / 16 : ℝ) * h16

/-- First Ravi parameter $u = s - a$ is strictly positive. -/
theorem raviU_pos (T : Affine.Triangle ℝ P) : 0 < raviU T := by
  have hu_nonneg : 0 ≤ raviU T := by
    dsimp [raviU, semiperimeter, sideA, sideB, sideC]
    linarith [dist_triangle (T.points 1) (T.points 0) (T.points 2),
      dist_comm (T.points 1) (T.points 0), dist_comm (T.points 0) (T.points 2)]
  refine lt_of_le_of_ne hu_nonneg fun hu0 ↦ ?_
  have hv := volume_sq_eq_heron T
  rw [← hu0] at hv
  have hpos : 0 < T.volume ^ 2 := sq_pos_of_pos T.volume_pos
  linarith

/-- Second Ravi parameter $v = s - b$ is strictly positive. -/
theorem raviV_pos (T : Affine.Triangle ℝ P) : 0 < raviV T := by
  have hv_nonneg : 0 ≤ raviV T := by
    dsimp [raviV, semiperimeter, sideA, sideB, sideC]
    linarith [dist_triangle (T.points 2) (T.points 1) (T.points 0),
      dist_comm (T.points 2) (T.points 1), dist_comm (T.points 1) (T.points 0)]
  refine lt_of_le_of_ne hv_nonneg fun hv0 ↦ ?_
  have hv := volume_sq_eq_heron T
  rw [← hv0] at hv
  have hpos : 0 < T.volume ^ 2 := sq_pos_of_pos T.volume_pos
  linarith

/-- Third Ravi parameter $w = s - c$ is strictly positive. -/
theorem raviW_pos (T : Affine.Triangle ℝ P) : 0 < raviW T := by
  have hw_nonneg : 0 ≤ raviW T := by
    dsimp [raviW, semiperimeter, sideA, sideB, sideC]
    linarith [dist_triangle (T.points 0) (T.points 2) (T.points 1),
      dist_comm (T.points 0) (T.points 2), dist_comm (T.points 2) (T.points 1)]
  refine lt_of_le_of_ne hw_nonneg fun hw0 ↦ ?_
  have hv := volume_sq_eq_heron T
  rw [← hw0] at hv
  have hpos : 0 < T.volume ^ 2 := sq_pos_of_pos T.volume_pos
  linarith

/-- Ravi side identities $a = v + w$, $b = w + u$, $c = u + v$. -/
theorem side_eq_ravi (T : Affine.Triangle ℝ P) :
    sideA T = raviV T + raviW T ∧
      sideB T = raviW T + raviU T ∧
      sideC T = raviU T + raviV T := by
  dsimp [raviU, raviV, raviW, semiperimeter]
  refine ⟨by ring, by ring, by ring⟩

/-- Inradius formula $r = \Delta / (u + v + w) = \Delta / s$. -/
theorem inradius_eq_volume_div_semiperimeter (T : Affine.Triangle ℝ P) :
    T.inradius = T.volume / (raviU T + raviV T + raviW T) := by
  have hvol0 : (T.height 0)⁻¹ = sideA T / (2 * T.volume) := by
    have h := T.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
    have hvol_pos : 0 < T.volume := T.volume_pos
    have hh_pos : 0 < T.height 0 := T.height_pos 0
    rw [← sideA_def] at h
    field_simp [hh_pos.ne', hvol_pos.ne'] at h ⊢
    linarith
  have hvol1 : (T.height 1)⁻¹ = sideB T / (2 * T.volume) := by
    have h := T.volume_eq_height_mul (i₁ := 1) (i₂ := 2) (i₃ := 0)
      (by decide) (by decide) (by decide)
    have hvol_pos : 0 < T.volume := T.volume_pos
    have hh_pos : 0 < T.height 1 := T.height_pos 1
    rw [← sideB_def] at h
    field_simp [hh_pos.ne', hvol_pos.ne'] at h ⊢
    linarith
  have hvol2 : (T.height 2)⁻¹ = sideC T / (2 * T.volume) := by
    have h := T.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1)
      (by decide) (by decide) (by decide)
    have hvol_pos : 0 < T.volume := T.volume_pos
    have hh_pos : 0 < T.height 2 := T.height_pos 2
    rw [← sideC_def] at h
    field_simp [hh_pos.ne', hvol_pos.ne'] at h ⊢
    linarith
  have hsum_inv : ∑ i : Fin 3, T.excenterWeightsUnnorm ∅ i =
      (raviU T + raviV T + raviW T) / T.volume := by
    rw [Fin.sum_univ_three]
    simp only [excenterWeightsUnnorm_empty_apply, hvol0, hvol1, hvol2]
    dsimp [raviU, raviV, raviW, semiperimeter]
    ring
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  have hvol_pos : 0 < T.volume := T.volume_pos
  rw [T.inradius_eq_abs_inv_sum, hsum_inv, inv_div, abs_of_pos (by positivity)]

/-- Circumradius formula $R = \frac{(u + v)(v + w)(w + u)}{4\Delta} = \frac{abc}{4\Delta}$. -/
theorem circumradius_eq_mul_sides_div_four_volume (T : Affine.Triangle ℝ P) :
    T.circumradius =
      (raviU T + raviV T) * (raviV T + raviW T) * (raviW T + raviU T) / (4 * T.volume) := by
  let θ := ∠ (T.points 1) (T.points 0) (T.points 2)
  have hvol : T.volume = 2⁻¹ * sideC T * sideB T * Real.sin θ := by
    simpa [sideB_def, sideC_def, θ, dist_comm] using
      T.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)
  have hsin_ne : Real.sin θ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hvol
    linarith [T.volume_pos]
  have hcirc : sideA T / Real.sin θ = 2 * T.circumradius := by
    simpa [sideA_def, θ] using
      T.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 1) (i₂ := 0) (i₃ := 2)
        (by decide) (by decide) (by decide)
  have hprod_eq : sideA T * sideB T * sideC T = 4 * T.volume * T.circumradius := by
    have h1 : sideA T = 2 * T.circumradius * Real.sin θ := (div_eq_iff hsin_ne).mp hcirc
    rw [h1, hvol]
    ring
  obtain ⟨ha, hb, hc⟩ := side_eq_ravi T
  have hvol_pos : 0 < T.volume := T.volume_pos
  rw [eq_div_iff (by positivity), ← ha, ← hb, ← hc]
  linarith

/-- Geometric ratio identity (`\eqref{eq:q}`):
$\frac{2r}{R} = \frac{8uvw}{(u + v)(v + w)(w + u)}$. -/
theorem two_mul_inradius_div_circumradius_eq (T : Affine.Triangle ℝ P) :
    2 * T.inradius / T.circumradius =
      8 * raviU T * raviV T * raviW T /
        ((raviU T + raviV T) * (raviV T + raviW T) * (raviW T + raviU T)) := by
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  have hvol_pos : 0 < T.volume := T.volume_pos
  rw [inradius_eq_volume_div_semiperimeter T, circumradius_eq_mul_sides_div_four_volume T]
  have hden1 : raviU T + raviV T + raviW T ≠ 0 := by positivity
  have hden2 : (raviU T + raviV T) * (raviV T + raviW T) * (raviW T + raviU T) ≠ 0 := by
    positivity
  calc
    2 * (T.volume / (raviU T + raviV T + raviW T)) /
        ((raviU T + raviV T) * (raviV T + raviW T) * (raviW T + raviU T) / (4 * T.volume))
      = 8 * T.volume ^ 2 /
          ((raviU T + raviV T + raviW T) *
            ((raviU T + raviV T) * (raviV T + raviW T) * (raviW T + raviU T))) := by
        field_simp [hden1, hden2, hvol_pos.ne']
        norm_num
    _ = 8 * raviU T * raviV T * raviW T /
          ((raviU T + raviV T) * (raviV T + raviW T) * (raviW T + raviU T)) := by
        rw [volume_sq_eq_heron T]
        field_simp [hden1, hden2]

/-- Positivity $0 < 2r / R$ for every nondegenerate triangle. -/
theorem zero_lt_two_mul_inradius_div_circumradius (T : Affine.Triangle ℝ P) :
    0 < 2 * T.inradius / T.circumradius := by
  rw [two_mul_inradius_div_circumradius_eq T]
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  positivity

/-- **Euler's inequality**: $2r / R \le 1$ (i.e., $R \ge 2r$) for every nondegenerate triangle. -/
theorem two_mul_inradius_div_circumradius_le_one (T : Affine.Triangle ℝ P) :
    2 * T.inradius / T.circumradius ≤ 1 := by
  rw [two_mul_inradius_div_circumradius_eq T]
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  rw [div_le_one (by positivity)]
  have hid :
      (raviU T + raviV T) * (raviV T + raviW T) * (raviW T + raviU T) -
          8 * raviU T * raviV T * raviW T =
        raviU T * (raviV T - raviW T) ^ 2 +
          raviV T * (raviW T - raviU T) ^ 2 +
          raviW T * (raviU T - raviV T) ^ 2 := by
    ring
  have hnonneg :
      0 ≤ raviU T * (raviV T - raviW T) ^ 2 +
        raviV T * (raviW T - raviU T) ^ 2 +
        raviW T * (raviU T - raviV T) ^ 2 := by
    positivity
  linarith

/-! ### Ravi expressions for the cyclic terms $X, Y, Z$ -/

/-- Ravi form of $X = \frac{a(b+c-a)}{bc} = \frac{2u(v+w)}{(u+v)(u+w)}$. -/
theorem cycTermA_eq_ravi (T : Affine.Triangle ℝ P) :
    cycTermA T =
      2 * raviU T * (raviV T + raviW T) / ((raviU T + raviV T) * (raviU T + raviW T)) := by
  obtain ⟨ha, hb, hc⟩ := side_eq_ravi T
  dsimp [cycTermA]
  rw [ha, hb, hc]
  congr 1 <;> ring

/-- Ravi form of $Y = \frac{b(c+a-b)}{ca} = \frac{2v(w+u)}{(v+w)(u+v)}$. -/
theorem cycTermB_eq_ravi (T : Affine.Triangle ℝ P) :
    cycTermB T =
      2 * raviV T * (raviW T + raviU T) / ((raviV T + raviW T) * (raviU T + raviV T)) := by
  obtain ⟨ha, hb, hc⟩ := side_eq_ravi T
  dsimp [cycTermB]
  rw [ha, hb, hc]
  congr 1 <;> ring

/-- Ravi form of $Z = \frac{c(a+b-c)}{ab} = \frac{2w(u+v)}{(u+w)(v+w)}$. -/
theorem cycTermC_eq_ravi (T : Affine.Triangle ℝ P) :
    cycTermC T =
      2 * raviW T * (raviU T + raviV T) / ((raviU T + raviW T) * (raviV T + raviW T)) := by
  obtain ⟨ha, hb, hc⟩ := side_eq_ravi T
  dsimp [cycTermC]
  rw [ha, hb, hc]
  congr 1 <;> ring

/-- Positivity of $X = \frac{a(b+c-a)}{bc}$. -/
theorem cycTermA_pos (T : Affine.Triangle ℝ P) : 0 < cycTermA T := by
  rw [cycTermA_eq_ravi T]
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  positivity

/-- Positivity of $Y = \frac{b(c+a-b)}{ca}$. -/
theorem cycTermB_pos (T : Affine.Triangle ℝ P) : 0 < cycTermB T := by
  rw [cycTermB_eq_ravi T]
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  positivity

/-- Positivity of $Z = \frac{c(a+b-c)}{ab}$. -/
theorem cycTermC_pos (T : Affine.Triangle ℝ P) : 0 < cycTermC T := by
  rw [cycTermC_eq_ravi T]
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  positivity

/-- Product identity (`\eqref{eq:prodXYZ}`): $XYZ = 2r / R$. -/
theorem cycTerm_mul_eq (T : Affine.Triangle ℝ P) :
    cycTermA T * cycTermB T * cycTermC T = 2 * T.inradius / T.circumradius := by
  rw [cycTermA_eq_ravi T, cycTermB_eq_ravi T, cycTermC_eq_ravi T,
    two_mul_inradius_div_circumradius_eq T]
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  have huv : raviU T + raviV T ≠ 0 := by positivity
  have hvw : raviV T + raviW T ≠ 0 := by positivity
  have hwu : raviW T + raviU T ≠ 0 := by positivity
  have huw : raviU T + raviW T ≠ 0 := by positivity
  field_simp [huv, hvw, hwu, huw]
  ring

/-- Sum identity (`\eqref{eq:sumXYZ}` and `\eqref{eq:k1}`):
$\sum_{\mathrm{cyc}} \frac{a(b+c-a)}{bc} = 2 + \frac{2r}{R}$. -/
theorem cycTerm_add_eq (T : Affine.Triangle ℝ P) :
    cycTermA T + cycTermB T + cycTermC T = 2 + 2 * T.inradius / T.circumradius := by
  rw [cycTermA_eq_ravi T, cycTermB_eq_ravi T, cycTermC_eq_ravi T,
    two_mul_inradius_div_circumradius_eq T]
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  have huv : raviU T + raviV T ≠ 0 := by positivity
  have hvw : raviV T + raviW T ≠ 0 := by positivity
  have hwu : raviW T + raviU T ≠ 0 := by positivity
  have huw : raviU T + raviW T ≠ 0 := by positivity
  field_simp [huv, hvw, hwu, huw]
  ring

private lemma cycTermA_eq_one_iff (T : Affine.Triangle ℝ P) :
    cycTermA T = 1 ↔ (raviU T - raviV T) * (raviW T - raviU T) = 0 := by
  rw [cycTermA_eq_ravi T]
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  have hden : (raviU T + raviV T) * (raviU T + raviW T) ≠ 0 := by positivity
  rw [div_eq_iff hden, one_mul]
  constructor <;> intro h <;> linear_combination h

private lemma cycTermB_eq_one_iff (T : Affine.Triangle ℝ P) :
    cycTermB T = 1 ↔ (raviV T - raviW T) * (raviU T - raviV T) = 0 := by
  rw [cycTermB_eq_ravi T]
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  have hden : (raviV T + raviW T) * (raviU T + raviV T) ≠ 0 := by positivity
  rw [div_eq_iff hden, one_mul]
  constructor <;> intro h <;> linear_combination h

private lemma cycTermC_eq_one_iff (T : Affine.Triangle ℝ P) :
    cycTermC T = 1 ↔ (raviW T - raviV T) * (raviU T - raviW T) = 0 := by
  rw [cycTermC_eq_ravi T]
  have hu := raviU_pos T
  have hv := raviV_pos T
  have hw := raviW_pos T
  have hden : (raviU T + raviW T) * (raviV T + raviW T) ≠ 0 := by positivity
  rw [div_eq_iff hden, one_mul]
  constructor <;> intro h <;> linear_combination h

/-- Characterization of permutations of $(2r/R, 1, 1)$: $(X, Y, Z)$ is a permutation of
$(2r/R, 1, 1)$ if and only if the triangle is isosceles. -/
theorem cycTerms_perm_iff_isosceles (T : Affine.Triangle ℝ P) :
    ((cycTermA T = 2 * T.inradius / T.circumradius ∧ cycTermB T = 1 ∧ cycTermC T = 1) ∨
      (cycTermA T = 1 ∧ cycTermB T = 2 * T.inradius / T.circumradius ∧ cycTermC T = 1) ∨
      (cycTermA T = 1 ∧ cycTermB T = 1 ∧ cycTermC T = 2 * T.inradius / T.circumradius)) ↔
      IsIsosceles T := by
  obtain ⟨ha, hb, hc⟩ := side_eq_ravi T
  rw [isIsosceles_iff, ha, hb, hc]
  constructor
  · rintro (⟨_, hY, hZ⟩ | ⟨hX, _, hZ⟩ | ⟨hX, hY, _⟩)
    · rw [cycTermB_eq_one_iff T, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hY
      rw [cycTermC_eq_one_iff T, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hZ
      by_cases hvw : raviV T = raviW T
      · right; left; linarith
      · have huv : raviU T = raviV T := hY.resolve_left hvw
        have huw : raviU T = raviW T := hZ.resolve_left (Ne.symm hvw)
        exfalso; exact hvw (huv.symm.trans huw)
    · rw [cycTermA_eq_one_iff T, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hX
      rw [cycTermC_eq_one_iff T, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hZ
      by_cases hwu : raviW T = raviU T
      · right; right; linarith
      · have huv : raviU T = raviV T := hX.resolve_right hwu
        have hwv : raviW T = raviV T := hZ.resolve_right (Ne.symm hwu)
        exfalso; exact hwu (hwv.trans huv.symm)
    · rw [cycTermA_eq_one_iff T, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hX
      rw [cycTermB_eq_one_iff T, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hY
      by_cases huv : raviU T = raviV T
      · left; linarith
      · have hwu : raviW T = raviU T := hX.resolve_left huv
        have hvw : raviV T = raviW T := hY.resolve_right huv
        exfalso; exact huv (hwu.symm.trans hvw.symm)
  · rintro (hab | hbc | hca)
    · have huv : raviU T = raviV T := by linarith
      have hX : cycTermA T = 1 := (cycTermA_eq_one_iff T).mpr (by rw [huv]; ring)
      have hY : cycTermB T = 1 := (cycTermB_eq_one_iff T).mpr (by rw [huv]; ring)
      have hZ : cycTermC T = 2 * T.inradius / T.circumradius := by
        linarith [cycTerm_add_eq T]
      exact Or.inr (Or.inr ⟨hX, hY, hZ⟩)
    · have hvw : raviV T = raviW T := by linarith
      have hY : cycTermB T = 1 := (cycTermB_eq_one_iff T).mpr (by rw [hvw]; ring)
      have hZ : cycTermC T = 1 := (cycTermC_eq_one_iff T).mpr (by rw [hvw]; ring)
      have hX : cycTermA T = 2 * T.inradius / T.circumradius := by
        linarith [cycTerm_add_eq T]
      exact Or.inl ⟨hX, hY, hZ⟩
    · have hwu : raviW T = raviU T := by linarith
      have hX : cycTermA T = 1 := (cycTermA_eq_one_iff T).mpr (by rw [hwu]; ring)
      have hZ : cycTermC T = 1 := (cycTermC_eq_one_iff T).mpr (by rw [hwu]; ring)
      have hY : cycTermB T = 2 * T.inradius / T.circumradius := by
        linarith [cycTerm_add_eq T]
      exact Or.inr (Or.inl ⟨hX, hY, hZ⟩)

/-! ### Main Theorem 2.2 -/

/-- **Theorem 2.2 (`\label{thm:main}`, `\eqref{eq:mainplus}`)**: for every nondegenerate Euclidean
triangle $ABC$ and every $k > 1$,
$\sum_{\mathrm{cyc}} \left(\frac{a(b+c-a)}{bc}\right)^k \ge 2 + \left(\frac{2r}{R}\right)^k$. -/
theorem liu_conjecture_gt_one (T : Affine.Triangle ℝ P) {k : ℝ} (hk : 1 < k) :
    2 + (2 * T.inradius / T.circumradius) ^ k ≤
      (cycTermA T) ^ k + (cycTermB T) ^ k + (cycTermC T) ^ k :=
  power_sum_ge_of_one_lt (zero_lt_two_mul_inradius_div_circumradius T)
    (two_mul_inradius_div_circumradius_le_one T)
    (cycTermA_pos T) (cycTermB_pos T) (cycTermC_pos T)
    (cycTerm_add_eq T) (cycTerm_mul_eq T) hk

/-- **Theorem 2.2 (`\label{thm:main}`, `\eqref{eq:mainminus}`)**: for every nondegenerate Euclidean
triangle $ABC$ and every $k < 1$,
$\sum_{\mathrm{cyc}} \left(\frac{a(b+c-a)}{bc}\right)^k \le 2 + \left(\frac{2r}{R}\right)^k$. -/
theorem liu_conjecture_lt_one (T : Affine.Triangle ℝ P) {k : ℝ} (hk : k < 1) :
    (cycTermA T) ^ k + (cycTermB T) ^ k + (cycTermC T) ^ k ≤
      2 + (2 * T.inradius / T.circumradius) ^ k :=
  power_sum_le_of_lt_one (zero_lt_two_mul_inradius_div_circumradius T)
    (two_mul_inradius_div_circumradius_le_one T)
    (cycTermA_pos T) (cycTermB_pos T) (cycTermC_pos T)
    (cycTerm_add_eq T) (cycTerm_mul_eq T) hk

/-- **Theorem 2.2 (`\label{thm:main}`, equality case for $k \ne 0, 1$)**: for every nondegenerate
Euclidean triangle $ABC$ and every $k \ne 0, 1$, equality holds if and only if $ABC$ is
isosceles. -/
theorem liu_conjecture_eq_iff_isosceles (T : Affine.Triangle ℝ P) {k : ℝ}
    (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    (cycTermA T) ^ k + (cycTermB T) ^ k + (cycTermC T) ^ k =
      2 + (2 * T.inradius / T.circumradius) ^ k ↔ IsIsosceles T :=
  (power_sum_eq_iff_of_ne_zero_ne_one (zero_lt_two_mul_inradius_div_circumradius T)
    (two_mul_inradius_div_circumradius_le_one T)
    (cycTermA_pos T) (cycTermB_pos T) (cycTermC_pos T)
    (cycTerm_add_eq T) (cycTerm_mul_eq T) hk0 hk1).trans (cycTerms_perm_iff_isosceles T)

/-- **Theorem 2.2 (`\label{thm:main}`, identity cases $k = 0$ and $k = 1$)**: for every
nondegenerate Euclidean triangle $ABC$ and $k \in \{0, 1\}$, equality holds identically. -/
theorem liu_conjecture_eq_of_eq_zero_or_eq_one (T : Affine.Triangle ℝ P) {k : ℝ}
    (hk : k = 0 ∨ k = 1) :
    (cycTermA T) ^ k + (cycTermB T) ^ k + (cycTermC T) ^ k =
      2 + (2 * T.inradius / T.circumradius) ^ k :=
  power_sum_eq_of_eq_zero_or_eq_one (cycTerm_add_eq T) hk

end MetricElements

/-! ### Non-degenerate planar triangle instances and strict vs. equality witnesses -/

/-- The unit planar equilateral triangle $\Delta_{\mathrm{eq}}(1)$ in $\mathbb{R}^2$ is isosceles
and attains equality in Liu's inequality for every real exponent $k$. -/
theorem modelEquilateral_eq_for_all_exp (k : ℝ) :
    let T := EuclideanGeometry.modelEquilateralTriangle 1 zero_lt_one
    (cycTermA T) ^ k + (cycTermB T) ^ k + (cycTermC T) ^ k =
      2 + (2 * T.inradius / T.circumradius) ^ k := by
  intro T
  by_cases hk0 : k = 0
  · exact liu_conjecture_eq_of_eq_zero_or_eq_one T (Or.inl hk0)
  · by_cases hk1 : k = 1
    · exact liu_conjecture_eq_of_eq_zero_or_eq_one T (Or.inr hk1)
    · refine (liu_conjecture_eq_iff_isosceles T hk0 hk1).mpr (Or.inl ?_)
      rw [sideA_def, sideB_def,
        EuclideanGeometry.dist_modelEquilateralTriangle_points zero_lt_one (by decide),
        EuclideanGeometry.dist_modelEquilateralTriangle_points zero_lt_one (by decide)]

/-- The planar right-isosceles triangle with vertices $(0, 0), (1, 0), (0, 1)$ in $\mathbb{R}^2$
is isosceles and attains equality in Liu's inequality for every real exponent $k$. -/
theorem rightIsosceles_eq_for_all_exp (k : ℝ) :
    let T := EuclideanGeometry.rightIsoscelesTriangle
    (cycTermA T) ^ k + (cycTermB T) ^ k + (cycTermC T) ^ k =
      2 + (2 * T.inradius / T.circumradius) ^ k := by
  intro T
  by_cases hk0 : k = 0
  · exact liu_conjecture_eq_of_eq_zero_or_eq_one T (Or.inl hk0)
  · by_cases hk1 : k = 1
    · exact liu_conjecture_eq_of_eq_zero_or_eq_one T (Or.inr hk1)
    · refine (liu_conjecture_eq_iff_isosceles T hk0 hk1).mpr (Or.inr (Or.inl ?_))
      have hsq1 : sideB T ^ 2 = 1 := by
        rw [sideB_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [T, EuclideanGeometry.rightIsoscelesTriangle_points,
          EuclideanGeometry.rightIsoscelesVertices_zero,
          EuclideanGeometry.rightIsoscelesVertices_two]
      have hsq2 : sideC T ^ 2 = 1 := by
        rw [sideC_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [T, EuclideanGeometry.rightIsoscelesTriangle_points,
          EuclideanGeometry.rightIsoscelesVertices_zero,
          EuclideanGeometry.rightIsoscelesVertices_one]
      nlinarith [sideB_pos T, sideC_pos T]

end Papers.arxiv_2609_10633
