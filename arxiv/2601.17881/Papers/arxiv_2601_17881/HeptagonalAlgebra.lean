module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanley Rabinowitz, Francisco Javier García
   Capitán, "Some Geometric Properties of the Yff Points of a Triangle", arXiv:2601.17881 (v2),
   https://arxiv.org/abs/2601.17881. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17881.YffPoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heptagonal Triangles: Angle, Side-Length, and Algebraic Reductions

Definitions, side-ratio laws (Lemma 4.1), minimal polynomial equations
and rational bounds for $a/c$ and $u/c$, and polynomial power-reduction identities over
$\mathbb{Q}(\alpha, \mu)$ used to prove Theorems 4.3–4.9 in `HeptagonalTheorems.lean`.

## Main declarations
* `Papers.arxiv_2601_17881.IsHeptagonal`: unordered heptagonal triangle predicate requiring the
  set of interior angles to equal $\{4\pi/7, 2\pi/7, \pi/7\}$.
* `Papers.arxiv_2601_17881.IsHeptagonalOrdered`: ordered heptagonal triangle with
  $\angle A = 4\pi/7$, $\angle B = 2\pi/7$, $\angle C = \pi/7$, proved equivalent to
  `IsHeptagonal T ∧ sideC T < sideB T ∧ sideB T < sideA T`
  (`isHeptagonalOrdered_iff_isHeptagonal_and_sides_lt`).
* `Papers.arxiv_2601_17881.IsHeptagonalOrdered.sideA_div_sin_eq_sideB_div_sin`,
  `Papers.arxiv_2601_17881.IsHeptagonalOrdered.sideB_div_sin_eq_sideC_div_sin`: Lemma 4.1.
* `Papers.arxiv_2601_17881.HeptaAlg`, `Papers.arxiv_2601_17881.heptaPoly9Margin`: algebraic
  extension relations and interval-positivity certificate for heptagonal Yff quantities.

## Source correspondence
* `GeometricYff.tex` (`arXiv:2601.17881v2`):
  - Section 4, heptagonal definition and Lemma 4.1: `IsHeptagonal`,
    `IsHeptagonalOrdered`, `isHeptagonalOrdered_iff_isHeptagonal_and_sides_lt`,
    `IsHeptagonalOrdered.sideA_div_sin_eq_sideB_div_sin`,
    `IsHeptagonalOrdered.sideB_div_sin_eq_sideC_div_sin`, `IsHeptagonalOrdered.sideB_sq_eq`,
    `IsHeptagonalOrdered.sideA_sq_eq`, `IsHeptagonalOrdered.sideA_mul_sideB_eq`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped Real InnerProductSpace
open EuclideanGeometry

namespace Papers.arxiv_2601_17881

section HeptagonalDefinitionAndSides

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- A Euclidean triangle `T` is a heptagonal triangle if the set of its three interior angles
equals $\{4\pi/7, 2\pi/7, \pi/7\}$. -/
def IsHeptagonal (T : Affine.Triangle ℝ P) : Prop :=
  ({∠ (T.points 1) (T.points 0) (T.points 2),
    ∠ (T.points 0) (T.points 1) (T.points 2),
    ∠ (T.points 0) (T.points 2) (T.points 1)} : Set ℝ) =
    {4 * Real.pi / 7, 2 * Real.pi / 7, Real.pi / 7}

/-- Definitional unfolding of `IsHeptagonal`. -/
theorem isHeptagonal_def (T : Affine.Triangle ℝ P) :
    IsHeptagonal T =
      (({∠ (T.points 1) (T.points 0) (T.points 2),
        ∠ (T.points 0) (T.points 1) (T.points 2),
        ∠ (T.points 0) (T.points 2) (T.points 1)} : Set ℝ) =
        {4 * Real.pi / 7, 2 * Real.pi / 7, Real.pi / 7}) :=
  rfl

/-- A Euclidean triangle `T` is a heptagonal triangle ordered with $AB < AC < BC$ ($c < b < a$)
when its interior angles satisfy $\angle A = 4\pi/7$, $\angle B = 2\pi/7$, and
$\angle C = \pi/7$. -/
def IsHeptagonalOrdered (T : Affine.Triangle ℝ P) : Prop :=
  ∠ (T.points 1) (T.points 0) (T.points 2) = 4 * Real.pi / 7 ∧
    ∠ (T.points 0) (T.points 1) (T.points 2) = 2 * Real.pi / 7 ∧
    ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 7

/-- Definitional unfolding of `IsHeptagonalOrdered`. -/
theorem isHeptagonalOrdered_def (T : Affine.Triangle ℝ P) :
    IsHeptagonalOrdered T =
      (∠ (T.points 1) (T.points 0) (T.points 2) = 4 * Real.pi / 7 ∧
        ∠ (T.points 0) (T.points 1) (T.points 2) = 2 * Real.pi / 7 ∧
        ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 7) :=
  rfl

/-- Equivalence characterization of `IsHeptagonalOrdered`. -/
@[simp, grind =]
theorem isHeptagonalOrdered_iff {T : Affine.Triangle ℝ P} :
    IsHeptagonalOrdered T ↔
      ∠ (T.points 1) (T.points 0) (T.points 2) = 4 * Real.pi / 7 ∧
        ∠ (T.points 0) (T.points 1) (T.points 2) = 2 * Real.pi / 7 ∧
        ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 7 :=
  Iff.rfl

/-- Interior angle at vertex $A$ in an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.angle_A {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    ∠ (T.points 1) (T.points 0) (T.points 2) = 4 * Real.pi / 7 :=
  h.1

/-- Interior angle at vertex $B$ in an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.angle_B {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    ∠ (T.points 0) (T.points 1) (T.points 2) = 2 * Real.pi / 7 :=
  h.2.1

/-- Interior angle at vertex $C$ in an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.angle_C {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi / 7 :=
  h.2.2

private theorem sin_heptagonal_pos :
    0 < Real.sin (Real.pi / 7) ∧
      0 < Real.sin (2 * Real.pi / 7) ∧
      0 < Real.sin (4 * Real.pi / 7) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private theorem cos_pi_div_seven_pos : 0 < Real.cos (Real.pi / 7) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Lower bound $\frac{1}{2} < \cos(\pi/7)$. -/
theorem cos_pi_div_seven_gt_half : (1 / 2 : ℝ) < Real.cos (Real.pi / 7) := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private theorem sin_two_pi_div_seven_eq :
    Real.sin (2 * Real.pi / 7) = 2 * Real.sin (Real.pi / 7) * Real.cos (Real.pi / 7) := by
  rw [show 2 * Real.pi / 7 = 2 * (Real.pi / 7) by ring, Real.sin_two_mul]

private theorem sin_four_pi_div_seven_eq :
    Real.sin (4 * Real.pi / 7) =
      Real.sin (Real.pi / 7) * (4 * Real.cos (Real.pi / 7) ^ 2 - 1) := by
  rw [show 4 * Real.pi / 7 = Real.pi - 3 * (Real.pi / 7) by ring, Real.sin_pi_sub,
    Real.sin_three_mul,
    show Real.sin (Real.pi / 7) ^ 3 = Real.sin (Real.pi / 7) ^ 2 * Real.sin (Real.pi / 7) by ring,
    Real.sin_sq]
  ring

private theorem cos_pi_div_seven_cubic :
    8 * Real.cos (Real.pi / 7) ^ 3 - 4 * Real.cos (Real.pi / 7) ^ 2 -
      4 * Real.cos (Real.pi / 7) + 1 = 0 := by
  have h1 := sin_four_pi_div_seven_eq
  have h2 :
      Real.sin (4 * Real.pi / 7) =
        2 * Real.sin (2 * Real.pi / 7) * Real.cos (2 * Real.pi / 7) := by
    rw [show 4 * Real.pi / 7 = 2 * (2 * Real.pi / 7) by ring, Real.sin_two_mul]
  rw [sin_two_pi_div_seven_eq, show 2 * Real.pi / 7 = 2 * (Real.pi / 7) by ring,
    Real.cos_two_mul] at h2
  exact (mul_eq_zero.mp (by linear_combination h1 - h2)).resolve_left sin_heptagonal_pos.1.ne'

private theorem sideA_eq_two_mul_circumradius_mul_sin_of_sin_ne
    (T : Affine.Triangle ℝ P)
    (hsin : Real.sin (∠ (T.points 1) (T.points 0) (T.points 2)) ≠ 0) :
    sideA T =
      2 * T.circumradius * Real.sin (∠ (T.points 1) (T.points 0) (T.points 2)) := by
  rw [circumradius_eq_prod_sides_div_four_area, triangleArea_eq_half_sideB_sideC_sin_A]
  field_simp [(sideB_pos T).ne', (sideC_pos T).ne', hsin]
  ring

private theorem sideB_eq_two_mul_circumradius_mul_sin_of_sin_ne
    (T : Affine.Triangle ℝ P)
    (hsin : Real.sin (∠ (T.points 0) (T.points 1) (T.points 2)) ≠ 0) :
    sideB T =
      2 * T.circumradius * Real.sin (∠ (T.points 0) (T.points 1) (T.points 2)) := by
  rw [circumradius_eq_prod_sides_div_four_area, triangleArea_eq_half_sideC_sideA_sin_B,
    angle_comm (T.points 2) (T.points 1) (T.points 0)]
  field_simp [(sideA_pos T).ne', (sideC_pos T).ne', hsin]
  ring

private theorem sideC_eq_two_mul_circumradius_mul_sin_of_sin_ne
    (T : Affine.Triangle ℝ P)
    (hsin : Real.sin (∠ (T.points 0) (T.points 2) (T.points 1)) ≠ 0) :
    sideC T =
      2 * T.circumradius * Real.sin (∠ (T.points 0) (T.points 2) (T.points 1)) := by
  rw [circumradius_eq_prod_sides_div_four_area, triangleArea_def]
  field_simp [(sideA_pos T).ne', (sideB_pos T).ne', hsin]
  ring

/-- Law of Sines side formula $a = 2 R \sin(4\pi/7)$ for an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.sideA_eq_two_mul_circumradius_mul_sin {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    sideA T = 2 * T.circumradius * Real.sin (4 * Real.pi / 7) := by
  have hsin := sin_heptagonal_pos.2.2.ne'
  rw [← h.angle_A] at hsin ⊢
  exact sideA_eq_two_mul_circumradius_mul_sin_of_sin_ne T hsin

/-- Law of Sines side formula $b = 2 R \sin(2\pi/7)$ for an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.sideB_eq_two_mul_circumradius_mul_sin {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    sideB T = 2 * T.circumradius * Real.sin (2 * Real.pi / 7) := by
  have hsin := sin_heptagonal_pos.2.1.ne'
  rw [← h.angle_B] at hsin ⊢
  exact sideB_eq_two_mul_circumradius_mul_sin_of_sin_ne T hsin

/-- Law of Sines side formula $c = 2 R \sin(\pi/7)$ for an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.sideC_eq_two_mul_circumradius_mul_sin {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    sideC T = 2 * T.circumradius * Real.sin (Real.pi / 7) := by
  have hsin := sin_heptagonal_pos.1.ne'
  rw [← h.angle_C] at hsin ⊢
  exact sideC_eq_two_mul_circumradius_mul_sin_of_sin_ne T hsin

/-- Lemma 4.1, first ratio:
$a / \sin(4\pi/7) = b / \sin(2\pi/7)$. -/
theorem IsHeptagonalOrdered.sideA_div_sin_eq_sideB_div_sin {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    sideA T / Real.sin (4 * Real.pi / 7) = sideB T / Real.sin (2 * Real.pi / 7) := by
  rw [h.sideA_eq_two_mul_circumradius_mul_sin, h.sideB_eq_two_mul_circumradius_mul_sin]
  field_simp [sin_heptagonal_pos.2.2.ne', sin_heptagonal_pos.2.1.ne']

/-- Lemma 4.1, second ratio:
$b / \sin(2\pi/7) = c / \sin(\pi/7)$. -/
theorem IsHeptagonalOrdered.sideB_div_sin_eq_sideC_div_sin {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    sideB T / Real.sin (2 * Real.pi / 7) = sideC T / Real.sin (Real.pi / 7) := by
  rw [h.sideB_eq_two_mul_circumradius_mul_sin, h.sideC_eq_two_mul_circumradius_mul_sin]
  field_simp [sin_heptagonal_pos.2.1.ne', sin_heptagonal_pos.1.ne']

/-- Side formula $b = 2 \cos(\pi/7)\, c$ for an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.sideB_eq_two_mul_cos_mul_sideC {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    sideB T = 2 * Real.cos (Real.pi / 7) * sideC T := by
  have hr := h.sideB_div_sin_eq_sideC_div_sin
  rw [sin_two_pi_div_seven_eq] at hr
  field_simp [sin_heptagonal_pos.1.ne', cos_pi_div_seven_pos.ne'] at hr
  linarith

private theorem IsHeptagonalOrdered.sideA_eq_quad_cos_mul_sideC {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    sideA T = (4 * Real.cos (Real.pi / 7) ^ 2 - 1) * sideC T := by
  have hr := h.sideA_div_sin_eq_sideB_div_sin.trans h.sideB_div_sin_eq_sideC_div_sin
  rw [sin_four_pi_div_seven_eq] at hr
  have hne : 4 * Real.cos (Real.pi / 7) ^ 2 - 1 ≠ 0 := by
    nlinarith [cos_pi_div_seven_gt_half]
  field_simp [sin_heptagonal_pos.1.ne', hne] at hr
  linarith

/-- Quadratic side relation $b^2 = c(c + a)$ for an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.sideB_sq_eq {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    sideB T ^ 2 = sideC T * (sideC T + sideA T) := by
  rw [h.sideB_eq_two_mul_cos_mul_sideC, h.sideA_eq_quad_cos_mul_sideC]
  ring

/-- Quadratic side relation $a^2 = b(b + c)$ for an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.sideA_sq_eq {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    sideA T ^ 2 = sideB T * (sideB T + sideC T) := by
  rw [h.sideA_eq_quad_cos_mul_sideC, h.sideB_eq_two_mul_cos_mul_sideC]
  linear_combination (2 * Real.cos (Real.pi / 7) + 1) * sideC T ^ 2 * cos_pi_div_seven_cubic

/-- Reciprocal-sum side relation $ab = bc + ca$ for an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.sideA_mul_sideB_eq {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    sideA T * sideB T = sideB T * sideC T + sideC T * sideA T := by
  rw [h.sideA_eq_quad_cos_mul_sideC, h.sideB_eq_two_mul_cos_mul_sideC]
  linear_combination sideC T ^ 2 * cos_pi_div_seven_cubic

/-- Strict side inequality $c < b$ ($AB < AC$) for an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.sideC_lt_sideB {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    sideC T < sideB T := by
  rw [h.sideB_eq_two_mul_cos_mul_sideC]
  nlinarith [cos_pi_div_seven_gt_half, sideC_pos T]

/-- Strict side inequality $b < a$ ($AC < BC$) for an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.sideB_lt_sideA {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    sideB T < sideA T := by
  have hsq : sideB T ^ 2 < sideA T ^ 2 := by
    rw [h.sideA_sq_eq]
    linarith [h.sideB_sq_eq, mul_pos (sideB_pos T) (sideC_pos T)]
  nlinarith [sideA_pos T, sideB_pos T]

/-- A triangle is ordered-heptagonal ($\angle A = 4\pi/7, \angle B = 2\pi/7, \angle C = \pi/7$)
if and only if it is heptagonal and its sides satisfy $AB < AC < BC$ ($c < b < a$). -/
theorem isHeptagonalOrdered_iff_isHeptagonal_and_sides_lt (T : Affine.Triangle ℝ P) :
    IsHeptagonalOrdered T ↔ IsHeptagonal T ∧ sideC T < sideB T ∧ sideB T < sideA T := by
  constructor
  · intro h
    refine ⟨?_, h.sideC_lt_sideB, h.sideB_lt_sideA⟩
    rw [isHeptagonal_def, h.angle_A, h.angle_B, h.angle_C]
  · rintro ⟨hH, hcb, hba⟩
    rw [isHeptagonal_def] at hH
    have hmemA :
        ∠ (T.points 1) (T.points 0) (T.points 2) ∈
          ({4 * Real.pi / 7, 2 * Real.pi / 7, Real.pi / 7} : Set ℝ) := by
      rw [← hH]; simp
    have hmemB :
        ∠ (T.points 0) (T.points 1) (T.points 2) ∈
          ({4 * Real.pi / 7, 2 * Real.pi / 7, Real.pi / 7} : Set ℝ) := by
      rw [← hH]; simp
    have hmemC :
        ∠ (T.points 0) (T.points 2) (T.points 1) ∈
          ({4 * Real.pi / 7, 2 * Real.pi / 7, Real.pi / 7} : Set ℝ) := by
      rw [← hH]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmemA hmemB hmemC
    have hsin_pos_of :
        ∀ {θ : ℝ}, θ = 4 * Real.pi / 7 ∨ θ = 2 * Real.pi / 7 ∨ θ = Real.pi / 7 →
          0 < Real.sin θ := by
      rintro θ (rfl | rfl | rfl)
      · exact sin_heptagonal_pos.2.2
      · exact sin_heptagonal_pos.2.1
      · exact sin_heptagonal_pos.1
    have hsinA := hsin_pos_of hmemA
    have hsinB := hsin_pos_of hmemB
    have hsinC := hsin_pos_of hmemC
    have hsA := sideA_eq_two_mul_circumradius_mul_sin_of_sin_ne T hsinA.ne'
    have hsB := sideB_eq_two_mul_circumradius_mul_sin_of_sin_ne T hsinB.ne'
    have hsC := sideC_eq_two_mul_circumradius_mul_sin_of_sin_ne T hsinC.ne'
    have hR : 0 < T.circumradius := by nlinarith [sideA_pos T]
    have hsinCB :
        Real.sin (∠ (T.points 0) (T.points 2) (T.points 1)) <
          Real.sin (∠ (T.points 0) (T.points 1) (T.points 2)) := by
      nlinarith
    have hsinBA :
        Real.sin (∠ (T.points 0) (T.points 1) (T.points 2)) <
          Real.sin (∠ (T.points 1) (T.points 0) (T.points 2)) := by
      nlinarith
    have hsin12 : Real.sin (Real.pi / 7) < Real.sin (2 * Real.pi / 7) :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
    have hsin24 : Real.sin (2 * Real.pi / 7) < Real.sin (4 * Real.pi / 7) := by
      rw [show (4 * Real.pi / 7 : ℝ) = Real.pi - 3 * Real.pi / 7 by ring, Real.sin_pi_sub]
      exact Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
    rcases hmemA with hA | hA | hA <;>
      rcases hmemB with hB | hB | hB <;>
      rcases hmemC with hC | hC | hC <;>
      first
      | exact ⟨hA, hB, hC⟩
      | (rw [hA] at hsinBA; rw [hB] at hsinCB hsinBA; rw [hC] at hsinCB
         linarith [hsin12, hsin24])

/-- Dimensionless ratio $b / c = (a / c)^2 - (a / c) - 1$ in an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.sideB_div_sideC_eq {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    sideB T / sideC T = (sideA T / sideC T) ^ 2 - sideA T / sideC T - 1 := by
  have hc := (sideC_pos T).ne'
  have h1 := h.sideB_sq_eq
  have h2 := h.sideA_sq_eq
  field_simp [hc]
  linear_combination -h1 - h2

/-- Minimal cubic equation $\alpha^3 - 2\alpha^2 - \alpha + 1 = 0$ for $\alpha = a/c$. -/
theorem IsHeptagonalOrdered.sideA_div_sideC_cubic {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    (sideA T / sideC T) ^ 3 - 2 * (sideA T / sideC T) ^ 2 - sideA T / sideC T + 1 = 0 := by
  have hc := (sideC_pos T).ne'
  have hb := h.sideB_div_sideC_eq
  have h1 := h.sideB_sq_eq
  set al := sideA T / sideC T
  set be := sideB T / sideC T
  have hbe_sq : be ^ 2 = 1 + al := by
    dsimp [al, be]
    field_simp [hc]
    linear_combination h1
  exact (mul_eq_zero.mp (show al * (al ^ 3 - 2 * al ^ 2 - al + 1) = 0 by
    linear_combination -(be + al ^ 2 - al - 1) * hb + hbe_sq)).resolve_left
    (div_pos (sideA_pos T) (sideC_pos T)).ne'

/-- Minimal cubic equation for $\mu = u/c$ over $\mathbb{Q}(\alpha)$. -/
theorem IsHeptagonalOrdered.yffParam_div_sideC_cubic {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    let al := sideA T / sideC T
    let mu := yffParam T / sideC T
    2 * mu ^ 3 - al ^ 2 * mu ^ 2 + 2 * (al ^ 2 - 1) * mu - (al ^ 2 - 1) = 0 := by
  intro al mu
  have hc := (sideC_pos T).ne'
  have hcub := yffParam_cubed T
  have hb := h.sideB_div_sideC_eq
  have hPal := h.sideA_div_sideC_cubic
  have hyff : mu ^ 3 = (al - mu) * (sideB T / sideC T - mu) * (1 - mu) := by
    dsimp [al, mu]
    field_simp [hc]
    linear_combination hcub
  dsimp [al, mu] at hyff ⊢
  rw [hb] at hyff
  linear_combination hyff + (1 - yffParam T / sideC T) * hPal

private theorem IsHeptagonalOrdered.sideA_div_sideC_bounds {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    56 / 25 < sideA T / sideC T ∧ sideA T / sideC T < 9 / 4 := by
  have hPal := h.sideA_div_sideC_cubic
  have hc := sideC_pos T
  have h1 := h.sideC_lt_sideB
  have h2 := h.sideB_lt_sideA
  have hsq := h.sideA_sq_eq
  have hsqB := h.sideB_sq_eq
  have hgt2 : 2 < sideA T / sideC T := by
    rw [lt_div_iff₀ hc]
    nlinarith
  set al := sideA T / sideC T
  have hfac : al ^ 3 - 2 * al ^ 2 - al + 1 = (al - 2) * (al ^ 2 - 1) - 1 := by ring
  exact ⟨by by_contra hle; push Not at hle; nlinarith,
    by by_contra hge; push Not at hge; nlinarith⟩

private theorem IsHeptagonalOrdered.yffParam_div_sideC_bounds {T : Affine.Triangle ℝ P}
    (h : IsHeptagonalOrdered T) :
    37 / 50 < yffParam T / sideC T ∧ yffParam T / sideC T < 3 / 4 := by
  have ⟨hal1, hal2⟩ := h.sideA_div_sideC_bounds
  have hPmu := h.yffParam_div_sideC_cubic
  dsimp only at hPmu
  set al := sideA T / sideC T
  set mu := yffParam T / sideC T
  have hmu0 : 0 < mu := div_pos (yffParam_pos T) (sideC_pos T)
  have hmu1 : mu < 1 := (div_lt_one (sideC_pos T)).mpr (yffParam_lt_sideC T)
  have hdecomp :
      2 * mu ^ 3 - al ^ 2 * mu ^ 2 + 2 * (al ^ 2 - 1) * mu - (al ^ 2 - 1) =
        (2 * mu ^ 3 - 2 * mu + 1) - al ^ 2 * (1 - mu) ^ 2 := by
    ring
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hpoly :
        2 * mu ^ 3 - 2 * mu + 1 ≤
          2 * (37 / 50 : ℝ) ^ 3 - 2 * (37 / 50 : ℝ) + 1 := by
      by_cases hmu_half : mu ≤ 1 / 2
      · nlinarith [show (2 * (37 / 50 : ℝ) ^ 3 - 2 * (37 / 50 : ℝ) + 1) -
            (2 * mu ^ 3 - 2 * mu + 1) =
          (2 * (37 / 50 : ℝ) ^ 3 - 2 * (37 / 50 : ℝ)) + 2 * mu * (1 - mu ^ 2) by ring]
      · push Not at hmu_half
        nlinarith [show (2 * (37 / 50 : ℝ) ^ 3 - 2 * (37 / 50 : ℝ) + 1) -
            (2 * mu ^ 3 - 2 * mu + 1) =
          2 * (37 / 50 - mu) * ((37 / 50) ^ 2 + (37 / 50) * mu + mu ^ 2 - 1) by ring]
    nlinarith [show (56 / 25 : ℝ) ^ 2 < al ^ 2 by nlinarith,
      show (13 / 50 : ℝ) ^ 2 ≤ (1 - mu) ^ 2 by nlinarith]
  · by_contra hge
    push Not at hge
    have hpoly :
        2 * (3 / 4 : ℝ) ^ 3 - 2 * (3 / 4 : ℝ) + 1 ≤ 2 * mu ^ 3 - 2 * mu + 1 := by
      nlinarith [show (2 * mu ^ 3 - 2 * mu + 1) -
          (2 * (3 / 4 : ℝ) ^ 3 - 2 * (3 / 4 : ℝ) + 1) =
        2 * (mu - 3 / 4) * (mu ^ 2 + (3 / 4) * mu + (3 / 4) ^ 2 - 1) by ring]
    nlinarith [show al ^ 2 < (9 / 4 : ℝ) ^ 2 by nlinarith,
      show (1 - mu) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 by nlinarith]

end HeptagonalDefinitionAndSides

section AlgebraicReductionHelpers

/-- Polynomial ratio $\beta = \alpha^2 - \alpha - 1 = b/c$ for a heptagonal triangle. -/
def heptaBeta (al : ℝ) : ℝ := al ^ 2 - al - 1

/-- Definitional unfolding of `heptaBeta`. -/
theorem heptaBeta_def (al : ℝ) : heptaBeta al = al ^ 2 - al - 1 := rfl

/-- Normalized Conway factor $S_A / c^2 = (\beta^2 + 1 - \alpha^2)/2$. -/
noncomputable def heptaSA (al : ℝ) : ℝ := (heptaBeta al ^ 2 + 1 - al ^ 2) / 2

/-- Definitional unfolding of `heptaSA`. -/
theorem heptaSA_def (al : ℝ) : heptaSA al = (heptaBeta al ^ 2 + 1 - al ^ 2) / 2 := rfl

/-- Normalized Conway factor $S_B / c^2 = (1 + \alpha^2 - \beta^2)/2$. -/
noncomputable def heptaSB (al : ℝ) : ℝ := (1 + al ^ 2 - heptaBeta al ^ 2) / 2

/-- Definitional unfolding of `heptaSB`. -/
theorem heptaSB_def (al : ℝ) : heptaSB al = (1 + al ^ 2 - heptaBeta al ^ 2) / 2 := rfl

/-- Normalized Conway factor $S_C / c^2 = (\alpha^2 + \beta^2 - 1)/2$. -/
noncomputable def heptaSC (al : ℝ) : ℝ := (al ^ 2 + heptaBeta al ^ 2 - 1) / 2

/-- Definitional unfolding of `heptaSC`. -/
theorem heptaSC_def (al : ℝ) : heptaSC al = (al ^ 2 + heptaBeta al ^ 2 - 1) / 2 := rfl

/-- Dimensionless barycentric inner product on displacement coordinates `(x₁, y₁)` and `(x₂, y₂)`
with respect to side ratios $(\alpha, \beta, 1)$. -/
noncomputable def heptaDot (al x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  x₁ * x₂ * heptaBeta al ^ 2 + y₁ * y₂ * al ^ 2 + (x₁ * y₂ + y₁ * x₂) * heptaSC al

/-- Definitional unfolding of `heptaDot`. -/
theorem heptaDot_def (al x₁ y₁ x₂ y₂ : ℝ) :
    heptaDot al x₁ y₁ x₂ y₂ =
      x₁ * x₂ * heptaBeta al ^ 2 + y₁ * y₂ * al ^ 2 + (x₁ * y₂ + y₁ * x₂) * heptaSC al :=
  rfl

/-- Unnormalized displacement coordinates $(s_Q P_1 - s_P Q_1, s_Q P_2 - s_P Q_2)$ between two
homogeneous barycentric points `P` and `Q`. -/
def heptaSDisp (P Q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let sP := P.1 + P.2.1 + P.2.2
  let sQ := Q.1 + Q.2.1 + Q.2.2
  (sQ * P.1 - sP * Q.1, sQ * P.2.1 - sP * Q.2.1)

/-- Definitional unfolding of `heptaSDisp`. -/
theorem heptaSDisp_def (P Q : ℝ × ℝ × ℝ) :
    heptaSDisp P Q =
      ((Q.1 + Q.2.1 + Q.2.2) * P.1 - (P.1 + P.2.1 + P.2.2) * Q.1,
       (Q.1 + Q.2.1 + Q.2.2) * P.2.1 - (P.1 + P.2.1 + P.2.2) * Q.2.1) :=
  rfl

/-- Dimensionless barycentric dot product between segment `P Q` and segment `R S`. -/
noncomputable def heptaDotSD (al : ℝ) (P Q R S : ℝ × ℝ × ℝ) : ℝ :=
  heptaDot al (heptaSDisp P Q).1 (heptaSDisp P Q).2 (heptaSDisp R S).1 (heptaSDisp R S).2

/-- Definitional unfolding of `heptaDotSD`. -/
theorem heptaDotSD_def (al : ℝ) (P Q R S : ℝ × ℝ × ℝ) :
    heptaDotSD al P Q R S =
      heptaDot al (heptaSDisp P Q).1 (heptaSDisp P Q).2
        (heptaSDisp R S).1 (heptaSDisp R S).2 :=
  rfl

/-- Dimensionless barycentric dot product for angle $\angle P Q R$. -/
noncomputable def heptaDotPair (al : ℝ) (P Q R : ℝ × ℝ × ℝ) : ℝ :=
  heptaDotSD al P Q R Q

/-- Definitional unfolding of `heptaDotPair`. -/
theorem heptaDotPair_def (al : ℝ) (P Q R : ℝ × ℝ × ℝ) :
    heptaDotPair al P Q R = heptaDotSD al P Q R Q :=
  rfl

/-- Normalized barycentric coordinates $(\alpha : \beta : 1)$ of $X_1$. -/
noncomputable def heptaX1 (al : ℝ) : ℝ × ℝ × ℝ := (al, heptaBeta al, 1)

/-- Definitional unfolding of `heptaX1`. -/
theorem heptaX1_def (al : ℝ) : heptaX1 al = (al, heptaBeta al, 1) := rfl

/-- Normalized barycentric coordinates of $X_3$. -/
noncomputable def heptaX3 (al : ℝ) : ℝ × ℝ × ℝ :=
  (al ^ 2 * heptaSA al, heptaBeta al ^ 2 * heptaSB al, heptaSC al)

/-- Definitional unfolding of `heptaX3`. -/
theorem heptaX3_def (al : ℝ) :
    heptaX3 al = (al ^ 2 * heptaSA al, heptaBeta al ^ 2 * heptaSB al, heptaSC al) := rfl

/-- Normalized barycentric coordinates of $X_5$. -/
noncomputable def heptaX5 (al : ℝ) : ℝ × ℝ × ℝ :=
  let be := heptaBeta al
  (al ^ 2 * (be ^ 2 + 1) - (be ^ 2 - 1) ^ 2,
   be ^ 2 * (1 + al ^ 2) - (1 - al ^ 2) ^ 2,
   (al ^ 2 + be ^ 2) - (al ^ 2 - be ^ 2) ^ 2)

/-- Definitional unfolding of `heptaX5`. -/
theorem heptaX5_def (al : ℝ) :
    heptaX5 al =
      (al ^ 2 * (heptaBeta al ^ 2 + 1) - (heptaBeta al ^ 2 - 1) ^ 2,
       heptaBeta al ^ 2 * (1 + al ^ 2) - (1 - al ^ 2) ^ 2,
       (al ^ 2 + heptaBeta al ^ 2) - (al ^ 2 - heptaBeta al ^ 2) ^ 2) :=
  rfl

/-- Normalized barycentric coordinates of $X_{21}$ (Schiffler center). -/
noncomputable def heptaX21 (al : ℝ) : ℝ × ℝ × ℝ :=
  let be := heptaBeta al
  (al * (1 + al) * (al + be) * (be + 1 - al),
   be * (al + be) * (be + 1) * (1 + al - be),
   (be + 1) * (1 + al) * (al + be - 1))

/-- Definitional unfolding of `heptaX21`. -/
theorem heptaX21_def (al : ℝ) :
    heptaX21 al =
      (al * (1 + al) * (al + heptaBeta al) * (heptaBeta al + 1 - al),
       heptaBeta al * (al + heptaBeta al) * (heptaBeta al + 1) * (1 + al - heptaBeta al),
       (heptaBeta al + 1) * (1 + al) * (al + heptaBeta al - 1)) :=
  rfl

/-- Normalized barycentric coordinates of $X_{28}$. -/
noncomputable def heptaX28 (al : ℝ) : ℝ × ℝ × ℝ :=
  let be := heptaBeta al
  (al * (1 + al) * (al + be) * heptaSB al * heptaSC al,
   be * (al + be) * (be + 1) * heptaSC al * heptaSA al,
   (be + 1) * (1 + al) * heptaSA al * heptaSB al)

/-- Definitional unfolding of `heptaX28`. -/
theorem heptaX28_def (al : ℝ) :
    heptaX28 al =
      (al * (1 + al) * (al + heptaBeta al) * heptaSB al * heptaSC al,
       heptaBeta al * (al + heptaBeta al) * (heptaBeta al + 1) * heptaSC al * heptaSA al,
       (heptaBeta al + 1) * (1 + al) * heptaSA al * heptaSB al) :=
  rfl

/-- Normalized barycentric coordinates of $Y_1$. -/
noncomputable def heptaY1 (al mu : ℝ) : ℝ × ℝ × ℝ :=
  let be := heptaBeta al
  (mu ^ 2, (al - mu) * (be - mu), mu * (be - mu))

/-- Definitional unfolding of `heptaY1`. -/
theorem heptaY1_def (al mu : ℝ) :
    heptaY1 al mu = (mu ^ 2, (al - mu) * (heptaBeta al - mu), mu * (heptaBeta al - mu)) :=
  rfl

/-- Normalized barycentric coordinates of $Y_2$. -/
noncomputable def heptaY2 (al mu : ℝ) : ℝ × ℝ × ℝ :=
  let be := heptaBeta al
  ((al - mu) * (be - mu), mu ^ 2, mu * (al - mu))

/-- Definitional unfolding of `heptaY2`. -/
theorem heptaY2_def (al mu : ℝ) :
    heptaY2 al mu = ((al - mu) * (heptaBeta al - mu), mu ^ 2, mu * (al - mu)) :=
  rfl

/-- Normalized barycentric coordinates of the reflection $Y_1'$ of $Y_1$ across side $BC$. -/
noncomputable def heptaY1Refl (al mu : ℝ) : ℝ × ℝ × ℝ :=
  let be := heptaBeta al
  let p := mu ^ 2
  let q := (al - mu) * (be - mu)
  let r := mu * (be - mu)
  (al ^ 2 * p, (1 - be ^ 2) * p - al ^ 2 * (p + q), (be ^ 2 - 1) * p - al ^ 2 * (p + r))

/-- Definitional unfolding of `heptaY1Refl`. -/
theorem heptaY1Refl_def (al mu : ℝ) :
    heptaY1Refl al mu =
      (al ^ 2 * mu ^ 2,
       (1 - heptaBeta al ^ 2) * mu ^ 2 - al ^ 2 * (mu ^ 2 + (al - mu) * (heptaBeta al - mu)),
       (heptaBeta al ^ 2 - 1) * mu ^ 2 - al ^ 2 * (mu ^ 2 + mu * (heptaBeta al - mu))) :=
  rfl

/-- Normalized barycentric coordinates of the foot $P$ of the perpendicular from $Y_1$ to $AC$. -/
noncomputable def heptaPFoot (al mu : ℝ) : ℝ × ℝ × ℝ :=
  let be := heptaBeta al
  let y1 := heptaY1 al mu
  let sY1 := y1.1 + y1.2.1 + y1.2.2
  let numT := heptaDot al (heptaSDisp y1 (1, 0, 0)).1 (heptaSDisp y1 (1, 0, 0)).2 (-1) 0
  (be ^ 2 * sY1 - numT, 0, numT)

/-- Definitional unfolding of `heptaPFoot`. -/
theorem heptaPFoot_def (al mu : ℝ) :
    heptaPFoot al mu =
      (heptaBeta al ^ 2 * ((heptaY1 al mu).1 + (heptaY1 al mu).2.1 + (heptaY1 al mu).2.2) -
        heptaDot al (heptaSDisp (heptaY1 al mu) (1, 0, 0)).1
          (heptaSDisp (heptaY1 al mu) (1, 0, 0)).2 (-1) 0,
       0,
       heptaDot al (heptaSDisp (heptaY1 al mu) (1, 0, 0)).1
         (heptaSDisp (heptaY1 al mu) (1, 0, 0)).2 (-1) 0) :=
  rfl

/-- Basis-reduced bivariate polynomial $\sum_{i,j \le 2} c_{ij} \alpha^i \mu^j$. -/
def heptaPoly9 (al mu c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℝ) : ℝ :=
  c00 + c10 * al + c20 * al ^ 2 + (c01 + c11 * al + c21 * al ^ 2) * mu +
    (c02 + c12 * al + c22 * al ^ 2) * mu ^ 2

/-- Definitional unfolding of `heptaPoly9`. -/
theorem heptaPoly9_def (al mu c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℝ) :
    heptaPoly9 al mu c00 c10 c20 c01 c11 c21 c02 c12 c22 =
      c00 + c10 * al + c20 * al ^ 2 + (c01 + c11 * al + c21 * al ^ 2) * mu +
        (c02 + c12 * al + c22 * al ^ 2) * mu ^ 2 :=
  rfl

/-- Interval margin condition certifying strict positivity of `heptaPoly9` on the rectangle
$(56/25, 9/4) \times (37/50, 3/4)$ around $(449/200, 149/200)$. -/
def heptaPoly9Margin (c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℝ) : Prop :=
  let a₀ : ℝ := 449 / 200
  let m₀ : ℝ := 149 / 200
  let r : ℝ := 1 / 200
  let v00 :=
    c00 + c10 * a₀ + c20 * a₀ ^ 2 + (c01 + c11 * a₀ + c21 * a₀ ^ 2) * m₀ +
      (c02 + c12 * a₀ + c22 * a₀ ^ 2) * m₀ ^ 2
  let v10 :=
    c10 + 2 * c20 * a₀ + (c11 + 2 * c21 * a₀) * m₀ + (c12 + 2 * c22 * a₀) * m₀ ^ 2
  let v01 := c01 + c11 * a₀ + c21 * a₀ ^ 2 + 2 * (c02 + c12 * a₀ + c22 * a₀ ^ 2) * m₀
  let v20 := c20 + c21 * m₀ + c22 * m₀ ^ 2
  let v11 := c11 + 2 * c21 * a₀ + 2 * (c12 + 2 * c22 * a₀) * m₀
  let v02 := c02 + c12 * a₀ + c22 * a₀ ^ 2
  let v21 := c21 + 2 * c22 * m₀
  let v12 := c12 + 2 * c22 * a₀
  let v22 := c22
  |v10| * r + |v01| * r + |v20| * r ^ 2 + |v11| * r ^ 2 + |v02| * r ^ 2 +
    |v21| * r ^ 3 + |v12| * r ^ 3 + |v22| * r ^ 4 < v00

/-- Algebraic defining equations for $(\alpha, \mu) = (a/c, u/c)$ in an ordered heptagonal
triangle. -/
def HeptaAlg (al mu : ℝ) : Prop :=
  al ^ 3 - 2 * al ^ 2 - al + 1 = 0 ∧
    2 * mu ^ 3 - al ^ 2 * mu ^ 2 + 2 * (al ^ 2 - 1) * mu - (al ^ 2 - 1) = 0

/-- Reduced polynomial for the dot product $\langle C - X_1, Y_2 - X_1 \rangle$. -/
noncomputable def r_d_CX1_Y2X1 (a m : ℝ) : ℝ :=
  heptaPoly9 a m (5/2) (-3/2) (-6) (-29/2) (17/2) 33 (17/2) (-9/2) (-37/2)

/-- Reduced polynomial for the squared norm $\Vert C - X_1 \Vert^2$. -/
noncomputable def r_n_CX1 (a m : ℝ) : ℝ :=
  heptaPoly9 a m (-5) 3 12 0 0 0 0 0 0

/-- Reduced polynomial for the squared norm $\Vert Y_2 - X_1 \Vert^2$. -/
noncomputable def r_n_Y2X1 (a m : ℝ) : ℝ :=
  heptaPoly9 a m (37/2) (-21/2) (-167/4) (-101/2) 28 (227/2) (117/4) (-63/4) (-261/4)

/-- Reduced polynomial for the dot product $\langle X_1 - C, Y_1 - C \rangle$. -/
noncomputable def r_d_X1C_Y1C (a m : ℝ) : ℝ :=
  heptaPoly9 a m (-6) (7/2) (27/2) 6 (-7/2) (-27/2) (-5/2) (3/2) 6

/-- Reduced polynomial for the squared norm $\Vert Y_1 - C \Vert^2$. -/
noncomputable def r_n_Y1C (a m : ℝ) : ℝ :=
  heptaPoly9 a m (-2) (3/4) 4 (1/2) (-1/2) (-3/2) 0 (5/4) (7/4)

private theorem neg_abs_mul_le {v x B : ℝ} (hx : |x| ≤ B) : -(|v| * B) ≤ v * x := by
  have h1 : -(v * x) ≤ |v * x| := neg_le_abs _
  have h2 : |v * x| ≤ |v| * B := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg v)
  linarith

/-- Interval positivity theorem: `heptaPoly9Margin` implies `0 < heptaPoly9 al mu ...` whenever
`al ∈ (56/25, 9/4)` and `mu ∈ (37/50, 3/4)`. -/
theorem heptaPoly9_pos_of_bounds {al mu : ℝ}
    (hal1 : 56 / 25 < al) (hal2 : al < 9 / 4) (hmu1 : 37 / 50 < mu) (hmu2 : mu < 3 / 4)
    (c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℝ)
    (hmargin : heptaPoly9Margin c00 c10 c20 c01 c11 c21 c02 c12 c22) :
    0 < heptaPoly9 al mu c00 c10 c20 c01 c11 c21 c02 c12 c22 := by
  dsimp only [heptaPoly9Margin] at hmargin
  set a₀ : ℝ := 449 / 200
  set m₀ : ℝ := 149 / 200
  set r : ℝ := 1 / 200
  set da := al - a₀
  set dm := mu - m₀
  set v00 :=
    c00 + c10 * a₀ + c20 * a₀ ^ 2 + (c01 + c11 * a₀ + c21 * a₀ ^ 2) * m₀ +
      (c02 + c12 * a₀ + c22 * a₀ ^ 2) * m₀ ^ 2
  set v10 :=
    c10 + 2 * c20 * a₀ + (c11 + 2 * c21 * a₀) * m₀ + (c12 + 2 * c22 * a₀) * m₀ ^ 2
  set v01 := c01 + c11 * a₀ + c21 * a₀ ^ 2 + 2 * (c02 + c12 * a₀ + c22 * a₀ ^ 2) * m₀
  set v20 := c20 + c21 * m₀ + c22 * m₀ ^ 2
  set v11 := c11 + 2 * c21 * a₀ + 2 * (c12 + 2 * c22 * a₀) * m₀
  set v02 := c02 + c12 * a₀ + c22 * a₀ ^ 2
  set v21 := c21 + 2 * c22 * m₀
  set v12 := c12 + 2 * c22 * a₀
  set v22 := c22
  have hda : |da| ≤ r := by dsimp [da, a₀, r]; rw [abs_le]; constructor <;> linarith
  have hdm : |dm| ≤ r := by dsimp [dm, m₀, r]; rw [abs_le]; constructor <;> linarith
  have hda2 : |da ^ 2| ≤ r ^ 2 := by rw [abs_pow, sq, sq]; nlinarith [abs_nonneg da]
  have hdm2 : |dm ^ 2| ≤ r ^ 2 := by rw [abs_pow, sq, sq]; nlinarith [abs_nonneg dm]
  have hdadm : |da * dm| ≤ r ^ 2 := by
    rw [abs_mul, sq]; nlinarith [abs_nonneg da, abs_nonneg dm]
  have hda2dm : |da ^ 2 * dm| ≤ r ^ 3 := by
    rw [abs_mul]; nlinarith [abs_nonneg (da ^ 2), abs_nonneg dm]
  have hdadm2 : |da * dm ^ 2| ≤ r ^ 3 := by
    rw [abs_mul]; nlinarith [abs_nonneg da, abs_nonneg (dm ^ 2)]
  have hda2dm2 : |da ^ 2 * dm ^ 2| ≤ r ^ 4 := by
    rw [abs_mul]; nlinarith [abs_nonneg (da ^ 2), abs_nonneg (dm ^ 2)]
  have hexp :
      heptaPoly9 al mu c00 c10 c20 c01 c11 c21 c02 c12 c22 =
        v00 + (v10 * da + v01 * dm + v20 * da ^ 2 + v11 * (da * dm) + v02 * dm ^ 2 +
          v21 * (da ^ 2 * dm) + v12 * (da * dm ^ 2) + v22 * (da ^ 2 * dm ^ 2)) := by
    dsimp [v00, v10, v01, v20, v11, v02, v21, v12, v22, heptaPoly9, da, dm, a₀, m₀]; ring
  linarith [neg_abs_mul_le (v := v10) hda, neg_abs_mul_le (v := v01) hdm,
    neg_abs_mul_le (v := v20) hda2, neg_abs_mul_le (v := v11) hdadm,
    neg_abs_mul_le (v := v02) hdm2, neg_abs_mul_le (v := v21) hda2dm,
    neg_abs_mul_le (v := v12) hdadm2, neg_abs_mul_le (v := v22) hda2dm2]

section PowerReduction

variable {a m : ℝ} (h : HeptaAlg a m)

include h

private theorem al3 : a ^ 3 = -1 + a + 2 * a ^ 2 := by
  linear_combination (1) * h.1

private theorem al4 : a ^ 4 = -2 + a + 5 * a ^ 2 := by
  linear_combination (2 + a) * h.1

private theorem al5 : a ^ 5 = -5 + 3 * a + 11 * a ^ 2 := by
  linear_combination (5 + 2 * a + a ^ 2) * h.1

private theorem al6 : a ^ 6 = -11 + 6 * a + 25 * a ^ 2 := by
  linear_combination (11 + 5 * a + 2 * a ^ 2 + a ^ 3) * h.1

private theorem al7 : a ^ 7 = -25 + 14 * a + 56 * a ^ 2 := by
  linear_combination (25 + 11 * a + 5 * a ^ 2 + 2 * a ^ 3 + a ^ 4) * h.1

private theorem al8 : a ^ 8 = -56 + 31 * a + 126 * a ^ 2 := by
  linear_combination (56 + 25 * a + 11 * a ^ 2 + 5 * a ^ 3 + 2 * a ^ 4 + a ^ 5) * h.1

private theorem al9 : a ^ 9 = -126 + 70 * a + 283 * a ^ 2 := by
  linear_combination (126 + 56 * a + 25 * a ^ 2 + 11 * a ^ 3 + 5 * a ^ 4 + 2 * a ^ 5 +
    a ^ 6) * h.1

private theorem al10 : a ^ 10 = -283 + 157 * a + 636 * a ^ 2 := by
  linear_combination (283 + 126 * a + 56 * a ^ 2 + 25 * a ^ 3 + 11 * a ^ 4 + 5 * a ^ 5 +
    2 * a ^ 6 + a ^ 7) * h.1

private theorem al11 : a ^ 11 = -636 + 353 * a + 1429 * a ^ 2 := by
  linear_combination (636 + 283 * a + 126 * a ^ 2 + 56 * a ^ 3 + 25 * a ^ 4 + 11 * a ^ 5 +
    5 * a ^ 6 + 2 * a ^ 7 + a ^ 8) * h.1

private theorem al12 : a ^ 12 = -1429 + 793 * a + 3211 * a ^ 2 := by
  linear_combination (1429 + 636 * a + 283 * a ^ 2 + 126 * a ^ 3 + 56 * a ^ 4 + 25 * a ^ 5 +
    11 * a ^ 6 + 5 * a ^ 7 + 2 * a ^ 8 + a ^ 9) * h.1

private theorem al13 : a ^ 13 = -3211 + 1782 * a + 7215 * a ^ 2 := by
  linear_combination (3211 + 1429 * a + 636 * a ^ 2 + 283 * a ^ 3 + 126 * a ^ 4 + 56 * a ^ 5 +
    25 * a ^ 6 + 11 * a ^ 7 + 5 * a ^ 8 + 2 * a ^ 9 + a ^ 10) * h.1

private theorem al14 : a ^ 14 = -7215 + 4004 * a + 16212 * a ^ 2 := by
  linear_combination (7215 + 3211 * a + 1429 * a ^ 2 + 636 * a ^ 3 + 283 * a ^ 4 + 126 * a ^ 5 +
    56 * a ^ 6 + 25 * a ^ 7 + 11 * a ^ 8 + 5 * a ^ 9 + 2 * a ^ 10 + a ^ 11) * h.1

private theorem mu3 :
    m ^ 3 = -1 / 2 + m + (1 / 2) * a ^ 2 - a ^ 2 * m + (1 / 2) * a ^ 2 * m ^ 2 := by
  linear_combination (1 / 2) * h.2

private theorem mu4 :
    m ^ 4 = -1 / 2 + (1 / 2) * m + (1 / 2) * m ^ 2 + (1 / 4) * a + (-1 / 2) * a * m +
      (1 / 4) * a * m ^ 2 + a ^ 2 + (-3 / 2) * a ^ 2 * m + (1 / 4) * a ^ 2 * m ^ 2 := by
  linear_combination (1 / 2 - m + (1 / 2) * m ^ 2 + (1 / 4) * a + (-1 / 2) * a * m +
    (1 / 4) * a * m ^ 2) * h.1 + ((1 / 2) * m + (1 / 4) * a ^ 2) * h.2

private theorem mu5 :
    m ^ 5 = -5 / 8 + (3 / 4) * m + (1 / 8) * m ^ 2 + (1 / 8) * a + (-1 / 4) * a * m ^ 2 +
      a ^ 2 - a ^ 2 * m + (-3 / 8) * a ^ 2 * m ^ 2 := by
  linear_combination (1 / 8 + (1 / 4) * m + (-5 / 8) * m ^ 2 + (1 / 4) * a * m +
    (-3 / 8) * a * m ^ 2 + (1 / 4) * a ^ 2 + (-1 / 2) * a ^ 2 * m + (1 / 4) * a ^ 2 * m ^ 2 +
    (1 / 8) * a ^ 3 + (-1 / 4) * a ^ 3 * m + (1 / 8) * a ^ 3 * m ^ 2) * h.1 +
    (1 / 2 + (1 / 2) * m ^ 2 + (-1 / 2) * a ^ 2 + (1 / 4) * a ^ 2 * m + (1 / 8) * a ^ 4) * h.2

private theorem mu6 :
    m ^ 6 = 7 / 16 + (-3 / 2) * m + (5 / 4) * m ^ 2 + (-3 / 16) * a + (1 / 2) * a * m +
      (-5 / 16) * a * m ^ 2 + (-15 / 16) * a ^ 2 + (23 / 8) * a ^ 2 * m +
      (-17 / 8) * a ^ 2 * m ^ 2 := by
  linear_combination (-3 / 16 + (1 / 2) * m + (-1 / 4) * m ^ 2 + (1 / 16) * a * m ^ 2 +
    (-7 / 16) * a ^ 2 + (9 / 8) * a ^ 2 * m + (-13 / 16) * a ^ 2 * m ^ 2 + (-1 / 4) * a ^ 3 +
    (5 / 8) * a ^ 3 * m + (-7 / 16) * a ^ 3 * m ^ 2 + (1 / 8) * a ^ 4 + (-1 / 4) * a ^ 4 * m +
    (1 / 8) * a ^ 4 * m ^ 2 + (1 / 16) * a ^ 5 + (-1 / 8) * a ^ 5 * m +
    (1 / 16) * a ^ 5 * m ^ 2) * h.1 + (-1 / 4 + (1 / 2) * m + (1 / 2) * m ^ 3 +
    (3 / 4) * a ^ 2 + (-1 / 2) * a ^ 2 * m + (1 / 4) * a ^ 2 * m ^ 2 + (-1 / 2) * a ^ 4 +
    (1 / 8) * a ^ 4 * m + (1 / 16) * a ^ 6) * h.2

private theorem mu7 :
    m ^ 7 = 53 / 32 + (-23 / 8) * m + (25 / 32) * m ^ 2 + (-17 / 16) * a +
      (31 / 16) * a * m + (-23 / 32) * a * m ^ 2 + (-63 / 16) * a ^ 2 + (111 / 16) * a ^ 2 * m +
      (-17 / 8) * a ^ 2 * m ^ 2 := by
  linear_combination (-69 / 32 + (33 / 8) * m + (-57 / 32) * m ^ 2 + (-35 / 32) * a +
    (35 / 16) * a * m + (-17 / 16) * a * m ^ 2 + (9 / 32) * a ^ 2 - a ^ 2 * m + a ^ 2 * m ^ 2 +
    (1 / 4) * a ^ 3 + (-3 / 4) * a ^ 3 * m + (21 / 32) * a ^ 3 * m ^ 2 + (-15 / 32) * a ^ 4 +
    (17 / 16) * a ^ 4 * m + (-21 / 32) * a ^ 4 * m ^ 2 + (-1 / 4) * a ^ 5 + (9 / 16) * a ^ 5 * m +
    (-11 / 32) * a ^ 5 * m ^ 2 + (1 / 16) * a ^ 6 + (-1 / 8) * a ^ 6 * m +
    (1 / 16) * a ^ 6 * m ^ 2 + (1 / 32) * a ^ 7 + (-1 / 16) * a ^ 7 * m +
    (1 / 32) * a ^ 7 * m ^ 2) * h.1 + (1 / 2 + (-1 / 4) * m + (1 / 2) * m ^ 2 +
    (1 / 2) * m ^ 4 + (-5 / 4) * a ^ 2 + (3 / 4) * a ^ 2 * m + (-1 / 2) * a ^ 2 * m ^ 2 +
    (1 / 4) * a ^ 2 * m ^ 3 + (9 / 8) * a ^ 4 + (-1 / 2) * a ^ 4 * m + (1 / 8) * a ^ 4 * m ^ 2 +
    (-3 / 8) * a ^ 6 + (1 / 16) * a ^ 6 * m + (1 / 32) * a ^ 8) * h.2

private theorem mu8 :
    m ^ 8 = 67 / 32 + (-81 / 32) * m + (-25 / 64) * m ^ 2 + (-17 / 16) * a +
      (17 / 16) * a * m + (33 / 64) * a * m ^ 2 + (-293 / 64) * a ^ 2 +
      (167 / 32) * a ^ 2 * m + (83 / 64) * a ^ 2 * m ^ 2 := by
  linear_combination (-51 / 32 + (33 / 32) * m + (105 / 64) * m ^ 2 + (-17 / 32) * a +
    (-1 / 32) * a * m + (9 / 8) * a * m ^ 2 + (-89 / 64) * a ^ 2 + (49 / 16) * a ^ 2 * m +
    (-121 / 64) * a ^ 2 * m ^ 2 + (-55 / 64) * a ^ 3 + (63 / 32) * a ^ 3 * m +
    (-41 / 32) * a ^ 3 * m ^ 2 + (53 / 64) * a ^ 4 + (-17 / 8) * a ^ 4 * m +
    (25 / 16) * a ^ 4 * m ^ 2 + (1 / 2) * a ^ 5 + (-5 / 4) * a ^ 5 * m +
    (57 / 64) * a ^ 5 * m ^ 2 + (-23 / 64) * a ^ 6 + (25 / 32) * a ^ 6 * m +
    (-29 / 64) * a ^ 6 * m ^ 2 + (-3 / 16) * a ^ 7 + (13 / 32) * a ^ 7 * m +
    (-15 / 64) * a ^ 7 * m ^ 2 + (1 / 32) * a ^ 8 + (-1 / 16) * a ^ 8 * m +
    (1 / 32) * a ^ 8 * m ^ 2 + (1 / 64) * a ^ 9 + (-1 / 32) * a ^ 9 * m +
    (1 / 64) * a ^ 9 * m ^ 2) * h.1 + (-1 / 2 + (1 / 2) * m + (-1 / 4) * m ^ 2 +
    (1 / 2) * m ^ 3 + (1 / 2) * m ^ 5 + (7 / 4) * a ^ 2 + (-5 / 4) * a ^ 2 * m +
    (3 / 4) * a ^ 2 * m ^ 2 + (-1 / 2) * a ^ 2 * m ^ 3 + (1 / 4) * a ^ 2 * m ^ 4 +
    (-35 / 16) * a ^ 4 + (9 / 8) * a ^ 4 * m + (-1 / 2) * a ^ 4 * m ^ 2 +
    (1 / 8) * a ^ 4 * m ^ 3 + (19 / 16) * a ^ 6 + (-3 / 8) * a ^ 6 * m +
    (1 / 16) * a ^ 6 * m ^ 2 + (-1 / 4) * a ^ 8 + (1 / 32) * a ^ 8 * m +
    (1 / 64) * a ^ 10) * h.2

private theorem quadA_mul (c0 c1 c2 d0 d1 d2 : ℝ) :
    (c0 + c1 * a + c2 * a ^ 2) * (d0 + d1 * a + d2 * a ^ 2) =
      (-2 * c2 * d2 - c2 * d1 - c1 * d2 + c0 * d0) +
      (c2 * d2 + c2 * d1 + c1 * d2 + c1 * d0 + c0 * d1) * a +
      (5 * c2 * d2 + 2 * c2 * d1 + c2 * d0 + 2 * c1 * d2 + c1 * d1 + c0 * d2) * a ^ 2 := by
  linear_combination (c2 * d1 + c1 * d2) * al3 h + c2 * d2 * al4 h

private theorem a_mul_quadA (x0 x1 x2 : ℝ) :
    a * (x0 + x1 * a + x2 * a ^ 2) = -x2 + (x0 + x2) * a + (x1 + 2 * x2) * a ^ 2 := by
  linear_combination x2 * al3 h

private theorem a2_mul_quadA (x0 x1 x2 : ℝ) :
    a ^ 2 * (x0 + x1 * a + x2 * a ^ 2) =
      (-2 * x2 - x1) + (x2 + x1) * a + (x0 + 2 * x1 + 5 * x2) * a ^ 2 := by
  linear_combination x1 * al3 h + x2 * al4 h

private theorem quadM_mul (C₀ C₁ C₂ D₀ D₁ D₂ : ℝ) :
    (C₀ + C₁ * m + C₂ * m ^ 2) * (D₀ + D₁ * m + D₂ * m ^ 2) =
      (C₀ * D₀ - (1 / 2 : ℝ) * (C₁ * D₂) - (1 / 2 : ℝ) * (C₂ * D₁) - (1 / 2 : ℝ) * (C₂ * D₂) +
        (1 / 4 : ℝ) * (a * (C₂ * D₂)) + (1 / 2 : ℝ) * (a ^ 2 * (C₁ * D₂)) +
        (1 / 2 : ℝ) * (a ^ 2 * (C₂ * D₁)) + a ^ 2 * (C₂ * D₂)) +
      (C₀ * D₁ + C₁ * D₀ + C₁ * D₂ + C₂ * D₁ + (1 / 2 : ℝ) * (C₂ * D₂) -
        (1 / 2 : ℝ) * (a * (C₂ * D₂)) - a ^ 2 * (C₁ * D₂) - a ^ 2 * (C₂ * D₁) -
        (3 / 2 : ℝ) * (a ^ 2 * (C₂ * D₂))) * m +
      (C₀ * D₂ + C₁ * D₁ + C₂ * D₀ + (1 / 2 : ℝ) * (C₂ * D₂) +
        (1 / 4 : ℝ) * (a * (C₂ * D₂)) + (1 / 2 : ℝ) * (a ^ 2 * (C₁ * D₂)) +
        (1 / 2 : ℝ) * (a ^ 2 * (C₂ * D₁)) + (1 / 4 : ℝ) * (a ^ 2 * (C₂ * D₂))) * m ^ 2 := by
  linear_combination (C₁ * D₂ + C₂ * D₁) * mu3 h + C₂ * D₂ * mu4 h

private theorem p9_mul (c00 c10 c20 c01 c11 c21 c02 c12 c22
    d00 d10 d20 d01 d11 d21 d02 d12 d22 : ℝ) :
    heptaPoly9 a m c00 c10 c20 c01 c11 c21 c02 c12 c22 *
      heptaPoly9 a m d00 d10 d20 d01 d11 d21 d02 d12 d22 =
    heptaPoly9 a m
      ((-45/4) * c22 * d22 - 5 * c22 * d12 + (-9/4) * c22 * d02 +
        (-9/2) * c22 * d21 - 2 * c22 * d11 - c22 * d01 - 5 * c12 * d22 +
        (-9/4) * c12 * d12 - c12 * d02 - 2 * c12 * d21 - c12 * d11 + (-1/2) * c12 * d01 +
        (-9/4) * c02 * d22 - c02 * d12 + (-1/2) * c02 * d02 - c02 * d21 + (-1/2) * c02 * d11 +
        (-1/2) * c02 * d01 +
        (-9/2) * c21 * d22 - 2 * c21 * d12 - c21 * d02 - 2 * c11 * d22 - c11 * d12 +
        (-1/2) * c11 * d02 - c01 * d22 + (-1/2) * c01 * d12 +
        (-1/2) * c01 * d02 - 2 * c20 * d20 - c20 * d10 - c10 * d20 + c00 * d00)
      ((25/4) * c22 * d22 + (11/4) * c22 * d12 + (5/4) * c22 * d02 + (5/2) * c22 * d21 +
        c22 * d11 + (1/2) * c22 * d01 + (11/4) * c12 * d22 + (5/4) * c12 * d12 +
        (1/2) * c12 * d02 + c12 * d21 + (1/2) * c12 * d11 + (5/4) * c02 * d22 +
        (1/2) * c02 * d12 + (1/4) * c02 * d02 + (1/2) * c02 * d21 + (5/2) * c21 * d22 +
        c21 * d12 + (1/2) * c21 * d02 + c11 * d22 + (1/2) * c11 * d12 + (1/2) * c01 * d22 +
        c20 * d20 + c20 * d10 + c10 * d20 + c10 * d00 + c00 * d10)
      ((101/4) * c22 * d22 + (45/4) * c22 * d12 + 5 * c22 * d02 + 10 * c22 * d21 +
        (9/2) * c22 * d11 + 2 * c22 * d01 + (45/4) * c12 * d22 + 5 * c12 * d12 +
        (9/4) * c12 * d02 + (9/2) * c12 * d21 + 2 * c12 * d11 + c12 * d01 + 5 * c02 * d22 +
        (9/4) * c02 * d12 + c02 * d02 + 2 * c02 * d21 + c02 * d11 + (1/2) * c02 * d01 +
        10 * c21 * d22 + (9/2) * c21 * d12 + 2 * c21 * d02 + (9/2) * c11 * d22 + 2 * c11 * d12 +
        c11 * d02 + 2 * c01 * d22 + c01 * d12 + (1/2) * c01 * d02 + 5 * c20 * d20 +
        2 * c20 * d10 + c20 * d00 + 2 * c10 * d20 + c10 * d10 + c00 * d20)
      (18 * c22 * d22 + 8 * c22 * d12 + (7/2) * c22 * d02 + 9 * c22 * d21 + 4 * c22 * d11 +
        2 * c22 * d01 + 8 * c12 * d22 + (7/2) * c12 * d12 + (3/2) * c12 * d02 + 4 * c12 * d21 +
        2 * c12 * d11 + c12 * d01 + (7/2) * c02 * d22 + (3/2) * c02 * d12 + (1/2) * c02 * d02 +
        2 * c02 * d21 + c02 * d11 + c02 * d01 + 9 * c21 * d22 + 4 * c21 * d12 +
        2 * c21 * d02 - 2 * c21 * d20 - c21 * d10 + 4 * c11 * d22 + 2 * c11 * d12 +
        c11 * d02 - c11 * d20 + 2 * c01 * d22 + c01 * d12 + c01 * d02 +
        c01 * d00 - 2 * c20 * d21 - c20 * d11 - c10 * d21 + c00 * d01)
      (-10 * c22 * d22 +
        (-9/2) * c22 * d12 - 2 * c22 * d02 - 5 * c22 * d21 - 2 * c22 * d11 - c22 * d01 +
        (-9/2) * c12 * d22 - 2 * c12 * d12 - c12 * d02 - 2 * c12 * d21 - c12 * d11
        - 2 * c02 * d22 - c02 * d12 +
        (-1/2) * c02 * d02 - c02 * d21 - 5 * c21 * d22 - 2 * c21 * d12 - c21 * d02 + c21 * d20 +
        c21 * d10 - 2 * c11 * d22 - c11 * d12 + c11 * d20 + c11 * d00 - c01 * d22 + c01 * d10 +
        c20 * d21 + c20 * d11 + c10 * d21 + c10 * d01 + c00 * d11)
      ((-81/2) * c22 * d22 - 18 * c22 * d12 - 8 * c22 * d02 - 20 * c22 * d21 - 9 * c22 * d11
        - 4 * c22 * d01 - 18 * c12 * d22 - 8 * c12 * d12 +
        (-7/2) * c12 * d02 - 9 * c12 * d21 - 4 * c12 * d11 - 2 * c12 * d01 - 8 * c02 * d22 +
        (-7/2) * c02 * d12 +
        (-3/2) * c02 * d02 - 4 * c02 * d21 - 2 * c02 * d11 - c02 * d01 - 20 * c21 * d22
        - 9 * c21 * d12 - 4 * c21 * d02 + 5 * c21 * d20 + 2 * c21 * d10 +
        c21 * d00 - 9 * c11 * d22 - 4 * c11 * d12 - 2 * c11 * d02 + 2 * c11 * d20 +
        c11 * d10 - 4 * c01 * d22 - 2 * c01 * d12 - c01 * d02 + c01 * d20 + 5 * c20 * d21 +
        2 * c20 * d11 + c20 * d01 + 2 * c10 * d21 + c10 * d11 + c00 * d21)
      (-5 * c22 * d22 + (-9/4) * c22 * d12 + (-3/4) * c22 * d02 + (-11/2) * c22 * d21 +
        (-5/2) * c22 * d11 - c22 * d01 - 2 * c22 * d20 - c22 * d10 + (-9/4) * c12 * d22 +
        (-3/4) * c12 * d12 + (-1/4) * c12 * d02 + (-5/2) * c12 * d21 - c12 * d11 +
        (-1/2) * c12 * d01 - c12 * d20 + (-3/4) * c02 * d22 + (-1/4) * c02 * d12 +
        (1/2) * c02 * d02 - c02 * d21 + (-1/2) * c02 * d11 + c02 * d00 + (-11/2) * c21 * d22 +
        (-5/2) * c21 * d12 - c21 * d02 - 2 * c21 * d21 - c21 * d11 +
        (-5/2) * c11 * d22 - c11 * d12 + (-1/2) * c11 * d02 - c11 * d21 - c01 * d22 +
        (-1/2) * c01 * d12 + c01 * d01 - 2 * c20 * d22 - c20 * d12 - c10 * d22 + c00 * d02)
      ((11/4) * c22 * d22 + (3/2) * c22 * d12 + (1/2) * c22 * d02 + 3 * c22 * d21 +
        (3/2) * c22 * d11 + (1/2) * c22 * d01 + c22 * d20 + c22 * d10 + (3/2) * c12 * d22 +
        (1/2) * c12 * d12 + (3/4) * c12 * d02 + (3/2) * c12 * d21 + (1/2) * c12 * d11 +
        (1/2) * c12 * d01 + c12 * d20 + c12 * d00 + (1/2) * c02 * d22 + (3/4) * c02 * d12 +
        (1/4) * c02 * d02 + (1/2) * c02 * d21 + (1/2) * c02 * d11 + c02 * d10 + 3 * c21 * d22 +
        (3/2) * c21 * d12 + (1/2) * c21 * d02 + c21 * d21 + c21 * d11 + (3/2) * c11 * d22 +
        (1/2) * c11 * d12 + (1/2) * c11 * d02 + c11 * d21 + c11 * d01 + (1/2) * c01 * d22 +
        (1/2) * c01 * d12 + c01 * d11 + c20 * d22 + c20 * d12 + c10 * d22 + c10 * d02 + c00 * d12)
      ((23/2) * c22 * d22 + 5 * c22 * d12 + (9/4) * c22 * d02 + (25/2) * c22 * d21 +
        (11/2) * c22 * d11 + (5/2) * c22 * d01 + 5 * c22 * d20 + 2 * c22 * d10 + c22 * d00 +
        5 * c12 * d22 + (9/4) * c12 * d12 + (3/4) * c12 * d02 + (11/2) * c12 * d21 +
        (5/2) * c12 * d11 + c12 * d01 + 2 * c12 * d20 + c12 * d10 + (9/4) * c02 * d22 +
        (3/4) * c02 * d12 + (1/4) * c02 * d02 + (5/2) * c02 * d21 + c02 * d11 +
        (1/2) * c02 * d01 + c02 * d20 + (25/2) * c21 * d22 + (11/2) * c21 * d12 +
        (5/2) * c21 * d02 + 5 * c21 * d21 + 2 * c21 * d11 + c21 * d01 + (11/2) * c11 * d22 +
        (5/2) * c11 * d12 + c11 * d02 + 2 * c11 * d21 + c11 * d11 + (5/2) * c01 * d22 +
        c01 * d12 + (1/2) * c01 * d02 + c01 * d21 + 5 * c20 * d22 + 2 * c20 * d12 + c20 * d02 +
        2 * c10 * d22 + c10 * d12 + c00 * d22) := by
  dsimp only [heptaPoly9]
  rw [quadM_mul h, quadA_mul h c00 c10 c20 d00 d10 d20, quadA_mul h c00 c10 c20 d01 d11 d21,
    quadA_mul h c01 c11 c21 d00 d10 d20, quadA_mul h c00 c10 c20 d02 d12 d22,
    quadA_mul h c01 c11 c21 d01 d11 d21, quadA_mul h c02 c12 c22 d00 d10 d20,
    quadA_mul h c01 c11 c21 d02 d12 d22, quadA_mul h c02 c12 c22 d01 d11 d21,
    quadA_mul h c02 c12 c22 d02 d12 d22, a_mul_quadA h, a2_mul_quadA h,
    a2_mul_quadA h, a2_mul_quadA h]
  congr 1
  · congr 1
    · ring
    · congr 1; ring
  · congr 1; ring

private theorem hb2_sq_mul_p9 (c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℝ) :
    (heptaBeta a / 2) ^ 2 * heptaPoly9 a m c00 c10 c20 c01 c11 c21 c02 c12 c22 =
    heptaPoly9 a m
      ((-1/4) * c20 + (1/4) * c00)
      ((1/4) * c20 + (1/4) * c10 + (1/4) * c00)
      ((3/4) * c20 + (1/4) * c10)
      ((-1/4) * c21 + (1/4) * c01)
      ((1/4) * c21 + (1/4) * c11 + (1/4) * c01)
      ((3/4) * c21 + (1/4) * c11)
      ((-1/4) * c22 + (1/4) * c02)
      ((1/4) * c22 + (1/4) * c12 + (1/4) * c02)
      ((3/4) * c22 + (1/4) * c12) := by
  dsimp [heptaBeta, heptaPoly9]
  ring_nf
  simp only [al6 h, al5 h, al4 h, al3 h]
  ring

/-- Reduced form of `heptaDot a x₁ y₁ x₂ y₂` modulo `HeptaAlg a m`. -/
theorem heptaDot_red (x₁ y₁ x₂ y₂ : ℝ) :
    heptaDot a x₁ y₁ x₂ y₂ =
      x₁ * x₂ * (a + 1) + y₁ * y₂ * a ^ 2 + (x₁ * y₂ + y₁ * x₂) * ((a ^ 2 + a) / 2) := by
  dsimp [heptaDot, heptaSC, heptaBeta]
  linear_combination (a * (2 * x₁ * x₂ + x₁ * y₂ + x₂ * y₁) / 2) * h.1

private theorem r_pts_eq :
    (heptaX3 a = (heptaPoly9 a 0 (1/2) 0 (-1/2) 0 0 0 0 0 0,
      heptaPoly9 a 0 (-1/2) 0 1 0 0 0 0 0 0,
      heptaPoly9 a 0 0 (1/2) (1/2) 0 0 0 0 0 0)) ∧
    (heptaX5 a = (heptaPoly9 a 0 (-1) 1 3 0 0 0 0 0 0,
      heptaPoly9 a 0 1 1 0 0 0 0 0 0 0,
      heptaPoly9 a 0 0 0 1 0 0 0 0 0 0)) ∧
    (heptaX21 a = (heptaPoly9 a 0 (-1) 1 3 0 0 0 0 0 0,
      heptaPoly9 a 0 (-3) 1 6 0 0 0 0 0 0,
      heptaPoly9 a 0 (-2) 2 5 0 0 0 0 0 0)) ∧
    (heptaX28 a = (heptaPoly9 a 0 (-13) (29/4) (117/4) 0 0 0 0 0 0,
      heptaPoly9 a 0 (5/2) (-3/2) (-23/4) 0 0 0 0 0 0,
      heptaPoly9 a 0 (1/2) (-1/4) (-1) 0 0 0 0 0 0)) ∧
    (heptaPFoot a m = (heptaPoly9 a m (-3/2) (1/2) 3 (3/2) (-1/2) (-3) 1 (3/2) (1/2),
      heptaPoly9 a m 0 0 0 0 0 0 0 0 0,
      heptaPoly9 a m (-1/2) (-1/2) 0 (-3/2) (-1/2) 2 0 (-1/2) (-1/2))) ∧
    (heptaY1 a m = (heptaPoly9 a m 0 0 0 0 0 0 1 0 0,
      heptaPoly9 a m (-1) 0 1 1 0 (-1) 1 0 0,
      heptaPoly9 a m 0 0 0 (-1) (-1) 1 (-1) 0 0)) ∧
    (heptaY2 a m = (heptaPoly9 a m (-1) 0 1 1 0 (-1) 1 0 0,
      heptaPoly9 a m 0 0 0 0 0 0 1 0 0,
      heptaPoly9 a m 0 0 0 0 1 0 (-1) 0 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> (
    dsimp [heptaDotSD, heptaDot, heptaSDisp, heptaX1, heptaX3, heptaX5, heptaX21, heptaX28,
      heptaPFoot, heptaY1, heptaY2, heptaBeta, heptaSA, heptaSB, heptaSC, heptaPoly9]
    first
    | ring1
    | (ring_nf
       simp only [al14 h, al13 h, al12 h, al11 h, al10 h, al9 h, al8 h, al7 h, al6 h, al5 h,
         al4 h, al3 h]
       ring1))

/-- Reduced polynomial formulas (part 1) for heptagonal inner products used in Theorems 4.4–4.7. -/
theorem hepta_small_dots_a :
    (heptaDotSD a (0, 0, 1) (heptaX1 a) (heptaY2 a m) (heptaX1 a) = r_d_CX1_Y2X1 a m) ∧
    (heptaDotSD a (0, 0, 1) (heptaX1 a) (0, 0, 1) (heptaX1 a) = r_n_CX1 a m) ∧
    (heptaDotSD a (heptaY2 a m) (heptaX1 a) (heptaY2 a m) (heptaX1 a) = r_n_Y2X1 a m) ∧
    (heptaDotSD a (heptaX1 a) (0, 0, 1) (heptaY1 a m) (0, 0, 1) = r_d_X1C_Y1C a m) ∧
    (heptaDotSD a (heptaY1 a m) (0, 0, 1) (heptaY1 a m) (0, 0, 1) = r_n_Y1C a m) ∧
    (heptaDotSD a (heptaY1 a m) (0, 0, 1) (heptaX3 a) (0, 0, 1) =
      heptaPoly9 a m (-11/2) 3 (49/4) (11/2) (-3) (-49/4) (-7/4) (3/2) (19/4)) ∧
    (heptaDotSD a (heptaX3 a) (0, 0, 1) (heptaX3 a) (0, 0, 1) =
      heptaPoly9 a m (-17/4) (5/2) (39/4) 0 0 0 0 0 0) ∧
    (heptaDotSD a (0, 0, 1) (0, 1, 0) (heptaX5 a) (0, 1, 0) =
      heptaPoly9 a m (-4) 2 (19/2) 0 0 0 0 0 0) ∧
    (heptaDotSD a (0, 0, 1) (0, 1, 0) (0, 0, 1) (0, 1, 0) =
      heptaPoly9 a m 0 0 1 0 0 0 0 0 0) ∧
    (heptaDotSD a (heptaX5 a) (0, 1, 0) (heptaX5 a) (0, 1, 0) =
      heptaPoly9 a m (-54) 30 122 0 0 0 0 0 0) ∧
    (heptaDotSD a (heptaY2 a m) (heptaY1 a m) (heptaPFoot a m) (heptaY1 a m) =
      heptaPoly9 a m (-293/64) (41/16) (165/16) (55/16) (-61/32)
        (-247/32) (-279/64) (155/64) (157/16)) := by
  rcases r_pts_eq h with ⟨hX3, hX5, _, _, hPF, hY1, hY2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    rw [heptaDotSD, heptaDot_red h]
    repeat first | rw [hX3] | rw [hX5] | rw [hPF] | rw [hY1] | rw [hY2]
    dsimp [heptaSDisp, heptaX1, heptaBeta, heptaPoly9, r_d_CX1_Y2X1, r_n_CX1, r_n_Y2X1,
      r_d_X1C_Y1C, r_n_Y1C]
    first
    | ring1
    | (ring_nf
       try simp only [mu7 h, mu6 h, mu5 h, mu4 h, mu3 h]
       try ring_nf
       simp only [al12 h, al11 h, al10 h, al9 h, al8 h, al7 h, al6 h, al5 h, al4 h, al3 h]
       ring1))

/-- Reduced polynomial formulas (part 2) for heptagonal inner products and differences used in
Theorems 4.4 and 4.7–4.9. -/
theorem hepta_small_dots_b :
    (heptaDotSD a (heptaY2 a m) (heptaY1 a m) (heptaY2 a m) (heptaY1 a m) =
      heptaPoly9 a m (-3) (3/2) (13/2) 4 (-3) (-10) (-7/2) 2 8) ∧
    (heptaDotSD a (heptaPFoot a m) (heptaY1 a m) (heptaPFoot a m) (heptaY1 a m) =
      heptaPoly9 a m (-5223/256) (361/32) (11723/256) (1177/128) (-659/128) (-663/32)
        (-617/64) (173/32) (5563/256)) ∧
    (heptaDotSD a (heptaX21 a) (heptaX1 a) (heptaY2 a m) (heptaX1 a) =
      heptaPoly9 a m (133/2) (-37) (-299/2) (-234) 130 526 112 (-62) (-503/2)) ∧
    (heptaDotSD a (heptaX21 a) (heptaX1 a) (heptaX21 a) (heptaX1 a) =
      heptaPoly9 a m (-1182) 656 2656 0 0 0 0 0 0) ∧
    (heptaDotSD a (0, 0, 1) (heptaY1 a m) (heptaY2 a m) (heptaY1 a m) =
      heptaPoly9 a m (-2) (3/8) (29/8) 2 (-3/4) (-4) (-13/8) (5/4) 4) ∧
    (heptaDotSD a (heptaY2 a m) (heptaX1 a) (heptaY2 a m) (heptaY1 a m) =
      heptaPoly9 a m (-51/4) (57/8) (229/8) (37/2) (-41/4) (-83/2) (-39/8) (11/4) (45/4)) ∧
    (heptaDotSD a (heptaX28 a) (0, 0, 1) (heptaY1 a m) (0, 0, 1) =
      heptaPoly9 a m (-1117/8) (155/2) (1255/4) (1117/8) (-155/2) (-1255/4)
        (-539/8) (299/8) (1211/8)) ∧
    (heptaDotSD a (heptaX28 a) (0, 0, 1) (heptaX28 a) (0, 0, 1) =
      heptaPoly9 a m (-7865/2) (17459/8) (35345/4) 0 0 0 0 0 0) ∧
    (r_d_CX1_Y2X1 a m ^ 2 - (heptaBeta a / 2) ^ 2 * (r_n_CX1 a m * r_n_Y2X1 a m) =
      heptaPoly9 a m (5407/8) (-3001/8) (-24299/16) (-12037/8) 835 (27047/8)
        (12341/16) (-6847/16) (-27729/16)) ∧
    (r_d_X1C_Y1C a m ^ 2 - (heptaBeta a / 2) ^ 2 * (r_n_CX1 a m * r_n_Y1C a m) =
      heptaPoly9 a m (-17/8) (5/4) (39/8) (-55/2) (61/4) (247/4) 7 (-4) (-127/8)) := by
  rcases r_pts_eq h with ⟨_, _, hX21, hX28, hPF, hY1, hY2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    try (rw [heptaDotSD, heptaDot_red h]
         repeat first | rw [hX21] | rw [hX28] | rw [hPF] | rw [hY1] | rw [hY2])
    dsimp [heptaSDisp, heptaX1, heptaBeta, heptaPoly9, r_d_CX1_Y2X1, r_n_CX1, r_n_Y2X1,
      r_d_X1C_Y1C, r_n_Y1C]
    ring_nf
    try simp only [mu8 h, mu7 h, mu6 h, mu5 h, mu4 h, mu3 h]
    try ring_nf
    simp only [al12 h, al11 h, al10 h, al9 h, al8 h, al7 h, al6 h, al5 h, al4 h, al3 h]
    ring1)

/-- Quadratic cosine-addition polynomial identity underlying Theorem 4.4. -/
theorem thm44_quad_eq :
    let na := r_n_CX1 a m * r_n_Y2X1 a m
    let nb := r_n_CX1 a m * r_n_Y1C a m
    (r_d_CX1_Y2X1 a m ^ 2 * nb + r_d_X1C_Y1C a m ^ 2 * na +
      (heptaBeta a / 2) ^ 2 * na * nb - na * nb) ^ 2 =
      4 * (heptaBeta a / 2) ^ 2 * r_d_CX1_Y2X1 a m ^ 2 * r_d_X1C_Y1C a m ^ 2 * na * nb := by
  intro na nb
  let pD1 := heptaPoly9 a m (12945/8) (-14369/16) (-58175/16) (-4060) (18025/8) (36491/4)
    (35777/16) (-4963/4) (-20097/4)
  let pD2 := heptaPoly9 a m (-1423/16) (395/8) (1599/8) (33/4) (-37/8) (-149/8) (-699/16)
    (389/16) (393/4)
  let pNA := heptaPoly9 a m (4643/4) (-2577/4) (-10433/4) (-3148) 1747 (14147/2) (3609/2)
    (-4005/4) (-8109/2)
  let pNB := heptaPoly9 a m (-107) (237/4) (961/4) 44 (-49/2) (-99) (-249/4) 35 (281/2)
  let p1 := heptaPoly9 a m (129326953/64) (-287084175/256) (-290595025/64) (-333255503/128)
    (184942849/128) (748818315/128) (-34033657/64) (75549019/256) (305891733/256)
  let p2 := heptaPoly9 a m (586210639/256) (-325322361/256) (-1317203349/256) (-59064859/16)
    (131114095/64) (1061740267/128) (52571085/128) (-58349501/256) (-118126155/128)
  let p3 := heptaPoly9 a m (52466409/32) (-7279165/8) (-235781901/64) (-71842037/32)
    (19934661/16) (161427591/32) (-23347277/64) (12956761/64) (52460855/64)
  let p4 := heptaPoly9 a m (340714719/256) (-189082403/256) (-765579023/256) (-58317407/32)
    (32363719/32) (524152095/128) (-18952033/64) (42070339/256) (85169663/128)
  let pQ := heptaPoly9 a m (512250949/128) (-568555659/256) (-575508717/64) (-751675855/128)
    (417148627/128) (1689000313/128) (-6705741/128) (7442813/256) (30135329/256)
  let p5 := heptaPoly9 a m (-26247492908128512965/131072) (7283129818135760953/65536)
    (117955162426567266283/262144) (75233470579231726503/131072)
    (-20875713151550317459/65536) (-169048073908411821921/131072)
    (-108258143984597207545/262144) (60078737368937746137/262144)
    (243253841469698723979/262144)
  let p6 := heptaPoly9 a m (1464142183/512) (-1625075221/1024) (-6579795243/1024)
    (-566950279/128) (1258534669/512) (2547851425/256) (421671257/1024)
    (-7312809/32) (-236871677/256)
  let p7 := heptaPoly9 a m (9508079609/4096) (-2638293049/2048) (-10682230475/2048)
    (-3681751983/1024) (4086436403/2048) (16545643219/2048) (1369157965/4096)
    (-759825339/4096) (-769117503/1024)
  have hbase : r_d_CX1_Y2X1 a m ^ 2 = pD1 ∧ r_d_X1C_Y1C a m ^ 2 = pD2 ∧
      na = pNA ∧ nb = pNB := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (
      try rw [sq]
      dsimp [na, nb, pD1, pD2, pNA, pNB, r_d_CX1_Y2X1, r_d_X1C_Y1C, r_n_CX1, r_n_Y2X1, r_n_Y1C]
      rw [p9_mul h]; congr 1 <;> norm_num)
  rcases hbase with ⟨hd1, hd2, hna, hnb⟩
  rw [hd1, hd2, hna, hnb]
  have h1 : pD1 * pNB = p1 := by
    dsimp [pD1, pNB, p1]; rw [p9_mul h]; congr 1 <;> norm_num
  have h2 : pD2 * pNA = p2 := by
    dsimp [pD2, pNA, p2]; rw [p9_mul h]; congr 1 <;> norm_num
  have h3 : pNA * pNB = p3 := by
    dsimp [pNA, pNB, p3]; rw [p9_mul h]; congr 1 <;> norm_num
  have h4 : (heptaBeta a / 2) ^ 2 * p3 = p4 := by
    dsimp [p3, p4]; rw [hb2_sq_mul_p9 h]; congr 1 <;> norm_num
  have hQ : p1 + p2 + p4 - p3 = pQ := by
    dsimp [p1, p2, p3, p4, pQ, heptaPoly9]; ring
  have h5 : pQ ^ 2 = p5 := by
    rw [sq]; dsimp [pQ, p5]; rw [p9_mul h]; congr 1 <;> norm_num
  have h6 : pD1 * pD2 = p6 := by
    dsimp [pD1, pD2, p6]; rw [p9_mul h]; congr 1 <;> norm_num
  have h7 : (heptaBeta a / 2) ^ 2 * p6 = p7 := by
    dsimp [p6, p7]; rw [hb2_sq_mul_p9 h]; congr 1 <;> norm_num
  have h8 : 4 * p7 * p3 = p5 := by
    rw [mul_assoc, show p7 * p3 = heptaPoly9 a m
      (-26247492908128512965/524288) (7283129818135760953/262144)
      (117955162426567266283/1048576) (75233470579231726503/524288)
      (-20875713151550317459/262144) (-169048073908411821921/524288)
      (-108258143984597207545/1048576) (60078737368937746137/1048576)
      (243253841469698723979/1048576) by
        dsimp [p7, p3]; rw [p9_mul h]; congr 1 <;> norm_num]
    dsimp [p5, heptaPoly9]; ring
  rw [h1, h2, mul_assoc ((heptaBeta a / 2) ^ 2) pNA pNB, h3, h4, hQ, h5]
  rw [show 4 * (heptaBeta a / 2) ^ 2 * pD1 * pD2 * pNA * pNB =
    4 * ((heptaBeta a / 2) ^ 2 * (pD1 * pD2)) * (pNA * pNB) by ring]
  rw [h6, h7, h3, h8]

/-- Squared-cosine polynomial identities for Theorems 4.6 and 4.7. -/
theorem hepta_thm46_47_polys :
    let q1 := heptaPoly9 a m (-17/4) (5/2) (39/4) 0 0 0 0 0 0
    let q2 := heptaPoly9 a m (-11/2) 3 (49/4) (11/2) (-3) (-49/4) (-7/4) (3/2) (19/4)
    let q3p := heptaPoly9 a m (-4) 2 (19/2) 0 0 0 0 0 0
    let q4 := heptaPoly9 a m (-3) (3/2) (13/2) 4 (-3) (-10) (-7/2) 2 8
    let q5 := heptaPoly9 a m (-5223/256) (361/32) (11723/256) (1177/128)
      (-659/128) (-663/32) (-617/64) (173/32) (5563/256)
    let q6 := heptaPoly9 a m (-293/64) (41/16) (165/16) (55/16)
      (-61/32) (-247/32) (-279/64) (155/64) (157/16)
    let q7 := heptaPoly9 a m 0 0 1 0 0 0 0 0 0
    let q8 := heptaPoly9 a m (-54) 30 122 0 0 0 0 0 0
    (r_d_CX1_Y2X1 a m ^ 2 * (r_n_Y1C a m * q1) = q2 ^ 2 * (r_n_CX1 a m * r_n_Y2X1 a m)) ∧
    (q3p ^ 2 * (q4 * q5) = q6 ^ 2 * (q7 * q8)) := by
  intro q1 q2 q3p q4 q5 q6 q7 q8
  have h8 : r_d_CX1_Y2X1 a m ^ 2 = heptaPoly9 a m (12945/8) (-14369/16) (-58175/16) (-4060)
      (18025/8) (36491/4) (35777/16) (-4963/4) (-20097/4) ∧
    r_n_Y1C a m * q1 = heptaPoly9 a m (-1389/16) (385/8) 195 (143/4)
      (-159/8) (-643/8) (-811/16) (453/16) (913/8) ∧
    q2 ^ 2 = heptaPoly9 a m (-4365/64) (605/16) (9805/64) (699/32)
      (-389/32) (-393/8) (-797/16) (445/16) (7177/64) ∧
    r_n_CX1 a m * r_n_Y2X1 a m = heptaPoly9 a m (4643/4) (-2577/4) (-10433/4) (-3148)
      1747 (14147/2) (3609/2) (-4005/4) (-8109/2) ∧
    q3p ^ 2 = heptaPoly9 a m (-405/2) (449/4) (1821/4) 0 0 0 0 0 0 ∧
    q4 * q5 = heptaPoly9 a m (-1858039/2048) (1031179/2048) (521879/256) (1066881/1024)
      (-148017/256) (-599313/256) (-658741/2048) (182805/1024) (1480223/2048) ∧
    q6 ^ 2 = heptaPoly9 a m (-10984647/16384) (3048013/8192) (12341143/8192) (3153609/4096)
      (-3500241/8192) (-14172189/8192) (-3894535/16384) (2161309/16384) (2187737/4096) ∧
    q7 * q8 = heptaPoly9 a m (-274) 152 616 0 0 0 0 0 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      try rw [sq]
      dsimp [q1, q2, q3p, q4, q5, q6, q7, q8, r_d_CX1_Y2X1, r_n_CX1, r_n_Y2X1, r_n_Y1C]
      rw [p9_mul h]; congr 1 <;> norm_num)
  rcases h8 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, ?_⟩
  · rw [h1, h2, h3, h4, p9_mul h, p9_mul h]; congr 1 <;> norm_num
  · rw [h5, h6, h7, h8, p9_mul h, p9_mul h]; congr 1 <;> norm_num

/-- Squared-cosine polynomial identities for Theorems 4.8 and 4.9. -/
theorem hepta_thm48_49_polys :
    let q4 := heptaPoly9 a m (-3) (3/2) (13/2) 4 (-3) (-10) (-7/2) 2 8
    let q9 := heptaPoly9 a m (133/2) (-37) (-299/2) (-234) 130 526 112 (-62) (-503/2)
    let q10 := heptaPoly9 a m (-2) (3/8) (29/8) 2 (-3/4) (-4) (-13/8) (5/4) 4
    let q11 := heptaPoly9 a m (-1182) 656 2656 0 0 0 0 0 0
    let q12 := heptaPoly9 a m (-51/4) (57/8) (229/8) (37/2) (-41/4) (-83/2)
      (-39/8) (11/4) (45/4)
    let q13 := heptaPoly9 a m (-7865/2) (17459/8) (35345/4) 0 0 0 0 0 0
    let q14 := heptaPoly9 a m (-1117/8) (155/2) (1255/4) (1117/8)
      (-155/2) (-1255/4) (-539/8) (299/8) (1211/8)
    (q9 ^ 2 * (r_n_Y1C a m * q4) = q10 ^ 2 * (q11 * r_n_Y2X1 a m)) ∧
    (q12 ^ 2 * (q13 * r_n_Y1C a m) = q14 ^ 2 * (r_n_Y2X1 a m * q4)) := by
  intro q4 q9 q10 q11 q12 q13 q14
  have h8 : q9 ^ 2 = heptaPoly9 a m (6982831/16) (-3875179/16) (-15690279/16) (-1816319/2)
      (1007981/2) (16324927/8) (1551669/4) (-3444445/16) (-6973137/8) ∧
    r_n_Y1C a m * q4 = heptaPoly9 a m (-3251/32) (1817/32) (7321/32)
      (481/4) (-537/8) (-4331/16) (-477/16) (525/32) (1069/16) ∧
    q10 ^ 2 = heptaPoly9 a m (-9999/128) (11201/256) (5633/32)
      (10857/128) (-6073/128) (-24455/128) (-511/128) (517/256) (2233/256) ∧
    q11 * r_n_Y2X1 a m = heptaPoly9 a m 255185 (-141617) (-1146791/2) (-692045)
      384056 1555011 (793341/2) (-440271/2) (-1782621/2) ∧
    q12 ^ 2 = heptaPoly9 a m (124397/128) (-138071/256) (-139759/64) (-107955/128)
      (59911/128) (242573/128) (-88825/128) (98593/256) (399181/256) ∧
    q13 * r_n_Y1C a m = heptaPoly9 a m (-1250907/16) (694201/16) (5621525/32) (515747/16)
      (-143109/8) (-1158873/16) (-1465323/32) (813193/32) (3292551/32) ∧
    q14 ^ 2 = heptaPoly9 a m (-6831473/128) (7582363/256) (30700361/256) (7865/32)
      (-17459/128) (-35345/64) (-4049055/256) (140441/16) (284317/8) ∧
    r_n_Y2X1 a m * q4 = heptaPoly9 a m (-19521/32) (5419/16) (43869/32) (35429/16)
      (-19663/16) (-39805/8) (-15701/8) (17425/16) (141115/32) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      try rw [sq]
      dsimp [q4, q9, q10, q11, q12, q13, q14, r_n_Y2X1, r_n_Y1C]
      rw [p9_mul h]; congr 1 <;> norm_num)
  rcases h8 with ⟨h9, h10, h11, h12, h13, h14, h15, h16⟩
  refine ⟨?_, ?_⟩
  · rw [h9, h10, h11, h12, p9_mul h, p9_mul h]; congr 1 <;> norm_num
  · rw [h13, h14, h15, h16, p9_mul h, p9_mul h]; congr 1 <;> norm_num

/-- Cross-product vanishing certifying $X_1 Y_2 \parallel Y_1' C$ in Theorem 4.3. -/
theorem thm43_cross_eq_zero :
    (heptaSDisp (heptaX1 a) (heptaY2 a m)).1 * (heptaSDisp (heptaY1Refl a m) (0, 0, 1)).2 -
      (heptaSDisp (heptaX1 a) (heptaY2 a m)).2 *
        (heptaSDisp (heptaY1Refl a m) (0, 0, 1)).1 = 0 := by
  dsimp [heptaSDisp, heptaX1, heptaY2, heptaY1Refl, heptaBeta]
  ring_nf
  simp only [mu4 h, mu3 h]
  ring_nf
  simp only [al10 h, al9 h, al8 h, al7 h, al6 h, al5 h, al4 h, al3 h]
  ring

end PowerReduction

/-- Positivity of `heptaPoly9` from `heptaPoly9Margin` and explicit bounds on `al` and `mu`. -/
theorem hepta_r_pos {al mu : ℝ} (hal1 : 56 / 25 < al) (hal2 : al < 9 / 4)
    (hmu1 : 37 / 50 < mu) (hmu2 : mu < 3 / 4)
    {c00 c10 c20 c01 c11 c21 c02 c12 c22 : ℝ}
    (hm : heptaPoly9Margin c00 c10 c20 c01 c11 c21 c02 c12 c22 := by
      dsimp [heptaPoly9Margin]; norm_num) :
    0 < heptaPoly9 al mu c00 c10 c20 c01 c11 c21 c02 c12 c22 :=
  heptaPoly9_pos_of_bounds hal1 hal2 hmu1 hmu2 _ _ _ _ _ _ _ _ _ hm

/-- Positivity of the second positive-cone coefficient in Theorem 4.5. -/
theorem cone1_t2_pos {al mu : ℝ} (hPal : al ^ 3 - 2 * al ^ 2 - al + 1 = 0)
    (hal1 : 56 / 25 < al) (hal2 : al < 9 / 4) (hmu1 : 37 / 50 < mu) (hmu2 : mu < 3 / 4) :
    0 < (al - mu) * (heptaBeta al - mu) * al - mu ^ 2 * heptaBeta al := by
  have hid :
      (al - mu) * (heptaBeta al - mu) * al - mu ^ 2 * heptaBeta al =
        heptaPoly9 al mu (-1) 0 2 1 0 (-2) 1 2 (-1) := by
    dsimp [heptaBeta, heptaPoly9]
    linear_combination (al - mu + 1) * hPal
  rw [hid]
  exact hepta_r_pos hal1 hal2 hmu1 hmu2

/-- Positivity of the barycentric weight sum of `heptaX28 al`. -/
theorem etc28_sum_pos {al : ℝ} (hPal : al ^ 3 - 2 * al ^ 2 - al + 1 = 0)
    (hal1 : 56 / 25 < al) :
    0 < (heptaX28 al).1 + (heptaX28 al).2.1 + (heptaX28 al).2.2 := by
  have hid :
      (heptaX28 al).1 + (heptaX28 al).2.1 + (heptaX28 al).2.2 =
        45 * al ^ 2 / 2 + 11 * al / 2 - 10 := by
    dsimp [heptaX28, heptaBeta, heptaSA, heptaSB, heptaSC]
    linear_combination (al ^ 11 / 4 - al ^ 10 + al ^ 9 / 4 + 5 * al ^ 8 / 2 - al ^ 7 -
      5 * al ^ 6 / 2 + al ^ 5 / 2 + 3 * al ^ 4 / 2 + al ^ 3 + 2 * al ^ 2 +
      9 * al / 2 + 10) * hPal
  rw [hid]
  nlinarith

/-- Symmetry under simultaneous reversal of both displacement segments in `heptaDot`. -/
theorem heptaDot_sdisp_neg (al : ℝ) (P Q R S : ℝ × ℝ × ℝ) :
    heptaDot al (heptaSDisp P Q).1 (heptaSDisp P Q).2 (heptaSDisp R S).1 (heptaSDisp R S).2 =
      heptaDot al (heptaSDisp Q P).1 (heptaSDisp Q P).2 (heptaSDisp S R).1 (heptaSDisp S R).2 := by
  dsimp [heptaDot, heptaSDisp]
  ring

/-- Combined algebraic package `56/25 < al < 9/4`, `37/50 < mu < 3/4`, and `HeptaAlg al mu`
for an ordered heptagonal triangle. -/
theorem IsHeptagonalOrdered.alg_data
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {T : Affine.Triangle ℝ P} (h : IsHeptagonalOrdered T) :
    let al := sideA T / sideC T
    let mu := yffParam T / sideC T
    56 / 25 < al ∧ al < 9 / 4 ∧ 37 / 50 < mu ∧ mu < 3 / 4 ∧ HeptaAlg al mu := by
  have ⟨hal1, hal2⟩ := h.sideA_div_sideC_bounds
  have ⟨hmu1, hmu2⟩ := h.yffParam_div_sideC_bounds
  have hPmu := h.yffParam_div_sideC_cubic
  dsimp only at hPmu
  exact ⟨hal1, hal2, hmu1, hmu2, h.sideA_div_sideC_cubic, hPmu⟩

end AlgebraicReductionHelpers

end Papers.arxiv_2601_17881
