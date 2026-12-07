module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Ulyanov, "Graph Puzzles II.1:
   Counterexamples to Jain's Second Unit Vector Flows Conjecture", arXiv:2603.23328 (v1),
   https://arxiv.org/abs/2603.23328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2603_23328.Icosidodecahedron

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Coordinates and Small-Circle Geometry of the First Sphere Counterexample

This module formalizes the coordinate ring $\frac{1}{2}\mathbb{Z}[1, \varphi, x, y]$ (with
$x = 2 / \sqrt[4]{5}$ and $y = x \varphi$), the 50-point expansion `counterexample1Set` of the
unit icosidodecahedron on $S^2$, and its small-circle intersection geometry from Nikolay Ulyanov,
*Graph Puzzles II.1: Counterexamples to Jain's Second Unit Vector Flows Conjecture*
(`arXiv:2603.23328` / `arXiv:2603.23328v1`), under standard Lean axioms.

## Main declarations

- `ce1ParamX`, `ce1ParamY`, `ce1ParamX_sq`, `ce1HalfEval`, `ce1HalfEval_eq_zero_iff`,
  `ce1HalfEval_injective`: exact coordinates in $\frac{1}{2}\mathbb{Z}[1, \varphi, x, y]$.
- `ce1RepIntCoord`, `ce1Rep`, `ce1Point`, `counterexample1Set`, `ce1Point_injective`,
  `ncard_counterexample1Set`, `icosidodecahedronSet_subset_counterexample1Set`,
  `two_smul_counterexample1Set_coords`: the 50-point configuration on `Sphere2`.
- `smallCircleNegHalf`, `cos_two_pi_div_five`, `angle_sphere2_eq_two_pi_div_five_iff`,
  `icosDecagonalCircle`, `counterexample1Set_eq_singleCircleExpansion`,
  `ce1AllCirclesExpansionSet`, `ncard_ce1AllCirclesExpansionSet`,
  `ce1AllCirclesExpansionSet_ncard_ne_fifty`: single-circle (`50`) vs all-circles (`150`)
  small-circle expansions of $\mathcal{ICOS}$.

## Source correspondence

- Section 3.1 (*Counterexample 1*, `gp2-1.tex` lines 207--217, small-circle expansion at
  $\langle x, p \rangle = -1/2$ for pairs at spherical distance $2\pi / 5$ and coordinates in
  $\mathbb{Z}[1, \varphi, x, y]$ when scaled by $R = 2$): `smallCircleNegHalf`,
  `cos_two_pi_div_five`, `angle_sphere2_eq_two_pi_div_five_iff`, `icosDecagonalCircle`,
  `ce1ParamX`, `ce1ParamY`, `ce1HalfEval`, `counterexample1Set`, `ncard_counterexample1Set`,
  `two_smul_counterexample1Set_coords`, `counterexample1Set_eq_singleCircleExpansion`,
  `ce1AllCirclesExpansionSet`, `ncard_ce1AllCirclesExpansionSet`,
  `ce1AllCirclesExpansionSet_ncard_ne_fifty`.

## Formalization Notes

- Section 3.1 (`gp2-1.tex` line 211): intersecting the small circles $\langle x, p \rangle = -1/2$
  across *all* pairs $p, q \in \mathcal{ICOS}$ at spherical distance $2\pi / 5$ (all 6 decagonal
  great circles) yields `150` total points (`ncard_ce1AllCirclesExpansionSet`,
  `ce1AllCirclesExpansionSet_ncard_ne_fifty`), whereas restricting to the pairs on *one* of the 6
  decagonal great circles yields the 50-point set `counterexample1Set`
  (`counterexample1Set_eq_singleCircleExpansion`, `ncard_counterexample1Set`). See
  `README.md#formalization-notes`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2603_23328

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Exact Coordinate Ring $\frac{1}{2}\mathbb{Z}[1, \varphi, x, y]$ -/

/-- The coordinate parameter $x = 2 / 5^{1/4} \in \mathbb{R}$ for the 50-point expansion. -/
noncomputable def ce1ParamX : ℝ := 2 / (5 : ℝ) ^ ((1 : ℝ) / 4)
theorem ce1ParamX_def : ce1ParamX = 2 / (5 : ℝ) ^ ((1 : ℝ) / 4) := by rfl

/-- The companion coordinate parameter $y = x \varphi \in \mathbb{R}$. -/
noncomputable def ce1ParamY : ℝ := ce1ParamX * Real.goldenRatio
theorem ce1ParamY_def : ce1ParamY = ce1ParamX * Real.goldenRatio := by rfl

/-- The coordinate parameter `ce1ParamX` is strictly positive. -/
theorem ce1ParamX_pos : 0 < ce1ParamX :=
  div_pos zero_lt_two (Real.rpow_pos_of_pos (by norm_num) _)
private lemma five_rpow_quarter_sq : ((5 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 5 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num [Real.sqrt_eq_rpow]
/-- Exact square identity $x^2 = 4 / \sqrt{5}$ for `ce1ParamX`. -/
theorem ce1ParamX_sq : ce1ParamX ^ 2 = 4 / Real.sqrt 5 := by
  rw [ce1ParamX_def, div_pow, five_rpow_quarter_sq]; norm_num
private lemma ce1ParamX_sq_eq_mul_sqrt5 : ce1ParamX ^ 2 = 4 / 5 * Real.sqrt 5 := by
  rw [ce1ParamX_sq]; field_simp [Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < 5 by norm_num)]
  linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-- Evaluation map $(a, b, c, d) \mapsto (a + b\varphi + c x + d y) / 2 \in \mathbb{R}$. -/
noncomputable def ce1HalfEval (c : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  ((c.1 : ℝ) + (c.2.1 : ℝ) * Real.goldenRatio + (c.2.2.1 : ℝ) * ce1ParamX +
    (c.2.2.2 : ℝ) * ce1ParamY) / 2
theorem ce1HalfEval_def (c : ℤ × ℤ × ℤ × ℤ) :
    ce1HalfEval c = ((c.1 : ℝ) + (c.2.1 : ℝ) * Real.goldenRatio + (c.2.2.1 : ℝ) * ce1ParamX +
      (c.2.2.2 : ℝ) * ce1ParamY) / 2 := by rfl
@[simp] theorem ce1HalfEval_zero : ce1HalfEval (0, 0, 0, 0) = 0 := by simp [ce1HalfEval]

/-- `ce1HalfEval` commutes with negation of integer coordinate 4-tuples. -/
theorem ce1HalfEval_neg (c : ℤ × ℤ × ℤ × ℤ) : ce1HalfEval (-c) = -ce1HalfEval c := by
  rcases c with ⟨a, b, e, f⟩
  simp only [ce1HalfEval, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

/-- `ce1HalfEval` commutes with addition of integer coordinate 4-tuples. -/
theorem ce1HalfEval_add (c₁ c₂ : ℤ × ℤ × ℤ × ℤ) :
    ce1HalfEval (c₁ + c₂) = ce1HalfEval c₁ + ce1HalfEval c₂ := by
  rcases c₁ with ⟨a₁, b₁, e₁, f₁⟩; rcases c₂ with ⟨a₂, b₂, e₂, f₂⟩
  simp only [ce1HalfEval, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

/-- `ce1HalfEval` commutes with subtraction of integer coordinate 4-tuples. -/
theorem ce1HalfEval_sub (c₁ c₂ : ℤ × ℤ × ℤ × ℤ) :
    ce1HalfEval (c₁ - c₂) = ce1HalfEval c₁ - ce1HalfEval c₂ := by
  rcases c₁ with ⟨a₁, b₁, e₁, f₁⟩; rcases c₂ with ⟨a₂, b₂, e₂, f₂⟩
  simp only [ce1HalfEval, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
private lemma eq_zero_of_int_add_sqrt5_eq_zero {p q : ℤ}
    (h : (p : ℝ) + (q : ℝ) * Real.sqrt 5 = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq; exact ⟨by simpa using h, rfl⟩
  · exfalso; have hrat : ((-(p : ℚ) / (q : ℚ) : ℚ) : ℝ) = Real.sqrt 5 := by
      push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr hq)]; linarith
    exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)) ⟨-(p : ℚ) / (q : ℚ), hrat⟩
private lemma eq_zero_of_sq_eq_five_mul_sq {u v : ℤ} (h : u ^ 2 = 5 * v ^ 2) : u = 0 ∧ v = 0 := by
  have hR : (u : ℝ) ^ 2 = ((v : ℝ) * Real.sqrt 5) ^ 2 := by
    have hcast : ((u ^ 2 : ℤ) : ℝ) = ((5 * v ^ 2 : ℤ) : ℝ) := congrArg Int.cast h
    push_cast at hcast
    linear_combination hcast - (v : ℝ) ^ 2 * Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hR with hpos | hneg
  · obtain ⟨hu, hv⟩ := eq_zero_of_int_add_sqrt5_eq_zero
      (show (u : ℝ) + ((-v : ℤ) : ℝ) * Real.sqrt 5 = 0 by push_cast; linarith)
    exact ⟨hu, neg_eq_zero.mp hv⟩
  · exact eq_zero_of_int_add_sqrt5_eq_zero (show (u : ℝ) + (v : ℝ) * Real.sqrt 5 = 0 by linarith)

/-- Linear independence of $(1, \varphi, x, y)$ over $\mathbb{Z}$: `ce1HalfEval c = 0` holds iff
all four integer coefficients vanish. -/
@[simp, grind =] theorem ce1HalfEval_eq_zero_iff {c : ℤ × ℤ × ℤ × ℤ} :
    ce1HalfEval c = 0 ↔ c = (0, 0, 0, 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact ce1HalfEval_zero⟩
  rcases c with ⟨a, b, e, d⟩
  let A : ℤ := 2 * a + b; let B : ℤ := b; let C : ℤ := 2 * e + d; let D : ℤ := d
  have h4 : (A : ℝ) + (B : ℝ) * Real.sqrt 5 =
      -(((C : ℝ) + (D : ℝ) * Real.sqrt 5) * ce1ParamX) := by
    simp only [ce1HalfEval, ce1ParamY, Real.goldenRatio] at h
    simp only [A, B, C, D]; push_cast; linarith
  have hcomb : (((5 * A ^ 2 + 25 * B ^ 2 - 40 * C * D : ℤ) : ℝ) +
      ((10 * A * B - 4 * C ^ 2 - 20 * D ^ 2 : ℤ) : ℝ) * Real.sqrt 5) = 0 := by
    have hsq0 : 5 * ((A : ℝ) + (B : ℝ) * Real.sqrt 5) ^ 2 -
        4 * Real.sqrt 5 * ((C : ℝ) + (D : ℝ) * Real.sqrt 5) ^ 2 = 0 := by
      rw [h4, show (-(((C : ℝ) + (D : ℝ) * Real.sqrt 5) * ce1ParamX)) ^ 2 =
        ((C : ℝ) + (D : ℝ) * Real.sqrt 5) ^ 2 * ce1ParamX ^ 2 by ring, ce1ParamX_sq_eq_mul_sqrt5]
      ring
    push_cast; rw [← hsq0]; ring_nf
    rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring
  obtain ⟨h1_raw, h2_raw⟩ := eq_zero_of_int_add_sqrt5_eq_zero hcomb
  have h1 : A ^ 2 + 5 * B ^ 2 - 8 * C * D = 0 := by linarith
  have h2 : 2 * (C ^ 2 + 5 * D ^ 2) - 5 * A * B = 0 := by linarith
  have hsum_sq : 5 * (A ^ 2 - 5 * B ^ 2) ^ 2 + 16 * (C ^ 2 - 5 * D ^ 2) ^ 2 = 0 := by
    linear_combination 5 * (A ^ 2 + 5 * B ^ 2 + 8 * C * D) * h1 +
      4 * (2 * (C ^ 2 + 5 * D ^ 2) + 5 * A * B) * h2
  have hAB : (A ^ 2 - 5 * B ^ 2) ^ 2 = 0 :=
    by nlinarith [sq_nonneg (A ^ 2 - 5 * B ^ 2), sq_nonneg (C ^ 2 - 5 * D ^ 2)]
  have hCD : (C ^ 2 - 5 * D ^ 2) ^ 2 = 0 :=
    by nlinarith [sq_nonneg (A ^ 2 - 5 * B ^ 2), sq_nonneg (C ^ 2 - 5 * D ^ 2)]
  obtain ⟨hA0, hB0⟩ := eq_zero_of_sq_eq_five_mul_sq (sub_eq_zero.mp (sq_eq_zero_iff.mp hAB))
  obtain ⟨hC0, hD0⟩ := eq_zero_of_sq_eq_five_mul_sq (sub_eq_zero.mp (sq_eq_zero_iff.mp hCD))
  have hb : b = 0 := hB0; have ha : a = 0 := by omega
  have hd : d = 0 := hD0; have he : e = 0 := by omega
  simp [ha, hb, he, hd]

/-- The half-integer evaluation map `ce1HalfEval` is injective on `ℤ × ℤ × ℤ × ℤ`. -/
theorem ce1HalfEval_injective : Function.Injective ce1HalfEval := fun _ _ h ↦
  sub_eq_zero.mp (ce1HalfEval_eq_zero_iff.mp (by rw [ce1HalfEval_sub, h, sub_self]))
private def ce1IntMul10 (u v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let a₁ := u.1; let b₁ := u.2.1; let c₁ := u.2.2.1; let d₁ := u.2.2.2
  let a₂ := v.1; let b₂ := v.2.1; let c₂ := v.2.2.1; let d₂ := v.2.2.2
  (5 * (a₁ * a₂ + b₁ * b₂) - 4 * c₁ * c₂ + 8 * (c₁ * d₂ + d₁ * c₂) + 4 * d₁ * d₂,
   5 * (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) + 8 * c₁ * c₂ + 4 * (c₁ * d₂ + d₁ * c₂) + 12 * d₁ * d₂,
   5 * (a₁ * c₂ + c₁ * a₂ + b₁ * d₂ + d₁ * b₂),
   5 * (a₁ * d₂ + d₁ * a₂ + b₁ * c₂ + c₁ * b₂ + b₁ * d₂ + d₁ * b₂))
private lemma ten_mul_ce1HalfEval_mul (u v : ℤ × ℤ × ℤ × ℤ) :
    10 * (ce1HalfEval u * ce1HalfEval v) = ce1HalfEval (ce1IntMul10 u v) := by
  rcases u with ⟨a₁, b₁, c₁, d₁⟩; rcases v with ⟨a₂, b₂, c₂, d₂⟩
  simp only [ce1HalfEval, ce1IntMul10, ce1ParamY, Real.goldenRatio]; push_cast; ring_nf
  rw [ce1ParamX_sq_eq_mul_sqrt5]; ring_nf
  rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring

/-! ### 2. The 50-Point Configuration `counterexample1Set` on `Sphere2` -/

/-- Exact integer 4-tuple coordinates `(a, b, c, d)` representing `(a + b φ + c x + d y) / 2` for
all 25 canonical antipodal representatives (`0..14` in `icosidodecahedronSet`, `15..24` added). -/
@[expose] def ce1RepIntCoord (i : Fin 25) : Fin 3 → ℤ × ℤ × ℤ × ℤ :=
  match i.1 with
  | 0 => ![(-2, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)]
  | 1 => ![(0, 0, 0, 0), (-2, 0, 0, 0), (0, 0, 0, 0)]
  | 2 => ![(0, 0, 0, 0), (0, 0, 0, 0), (-2, 0, 0, 0)]
  | 3 => ![(1, -1, 0, 0), (-1, 0, 0, 0), (0, -1, 0, 0)]
  | 4 => ![(1, -1, 0, 0), (-1, 0, 0, 0), (0, 1, 0, 0)]
  | 5 => ![(1, -1, 0, 0), (1, 0, 0, 0), (0, -1, 0, 0)]
  | 6 => ![(1, -1, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0)]
  | 7 => ![(-1, 0, 0, 0), (0, -1, 0, 0), (1, -1, 0, 0)]
  | 8 => ![(-1, 0, 0, 0), (0, 1, 0, 0), (1, -1, 0, 0)]
  | 9 => ![(1, 0, 0, 0), (0, -1, 0, 0), (1, -1, 0, 0)]
  | 10 => ![(1, 0, 0, 0), (0, 1, 0, 0), (1, -1, 0, 0)]
  | 11 => ![(0, -1, 0, 0), (1, -1, 0, 0), (-1, 0, 0, 0)]
  | 12 => ![(0, 1, 0, 0), (1, -1, 0, 0), (-1, 0, 0, 0)]
  | 13 => ![(0, -1, 0, 0), (1, -1, 0, 0), (1, 0, 0, 0)]
  | 14 => ![(0, 1, 0, 0), (1, -1, 0, 0), (1, 0, 0, 0)]
  | 15 => ![(2, -1, -1, 0), (1, -1, 1, -1), (1, 0, 0, 0)]
  | 16 => ![(2, -1, 1, 0), (1, -1, -1, 1), (1, 0, 0, 0)]
  | 17 => ![(-2, 1, 1, 0), (-1, 1, -1, 1), (1, 0, 0, 0)]
  | 18 => ![(-2, 1, -1, 0), (-1, 1, 1, -1), (1, 0, 0, 0)]
  | 19 => ![(0, 0, 1, 0), (0, 0, -1, 1), (-2, 2, 0, 0)]
  | 20 => ![(0, 0, -1, 0), (0, 0, 1, -1), (-2, 2, 0, 0)]
  | 21 => ![(-1, 1, -1, 0), (-1, 0, 1, -1), (2, -1, 0, 0)]
  | 22 => ![(-1, 1, 1, 0), (-1, 0, -1, 1), (2, -1, 0, 0)]
  | 23 => ![(-1, 1, 1, 0), (-1, 0, -1, 1), (-2, 1, 0, 0)]
  | _ => ![(-1, 1, -1, 0), (-1, 0, 1, -1), (-2, 1, 0, 0)]

private def ce1VecDot10 (u v : Fin 3 → ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ce1IntMul10 (u 0) (v 0) + ce1IntMul10 (u 1) (v 1) + ce1IntMul10 (u 2) (v 2)

/-- Every representative coordinate vector `ce1RepIntCoord i` has Euclidean norm squared `1`. -/
theorem ce1Rep_sq_sum_eq_one (i : Fin 25) :
    ce1HalfEval (ce1RepIntCoord i 0) ^ 2 + ce1HalfEval (ce1RepIntCoord i 1) ^ 2 +
      ce1HalfEval (ce1RepIntCoord i 2) ^ 2 = 1 := by
  have hd : ce1VecDot10 (ce1RepIntCoord i) (ce1RepIntCoord i) = (20, 0, 0, 0) := by
    revert i; decide
  have h10 : 10 * (ce1HalfEval (ce1RepIntCoord i 0) ^ 2 + ce1HalfEval (ce1RepIntCoord i 1) ^ 2 +
      ce1HalfEval (ce1RepIntCoord i 2) ^ 2) =
      ce1HalfEval (ce1VecDot10 (ce1RepIntCoord i) (ce1RepIntCoord i)) := by
    simp only [sq, mul_add, ten_mul_ce1HalfEval_mul, ← ce1HalfEval_add, ce1VecDot10]
  rw [hd] at h10; linarith [show ce1HalfEval (20, 0, 0, 0) = 10 by norm_num [ce1HalfEval]]

/-- The 25 canonical antipodal representative unit vectors on `Sphere2`. -/
noncomputable def ce1Rep (i : Fin 25) : Sphere2 :=
  mkSphere2 (ce1HalfEval (ce1RepIntCoord i 0)) (ce1HalfEval (ce1RepIntCoord i 1))
    (ce1HalfEval (ce1RepIntCoord i 2)) (ce1Rep_sq_sum_eq_one i)
theorem ce1Rep_def (i : Fin 25) :
    ce1Rep i = mkSphere2 (ce1HalfEval (ce1RepIntCoord i 0)) (ce1HalfEval (ce1RepIntCoord i 1))
      (ce1HalfEval (ce1RepIntCoord i 2)) (ce1Rep_sq_sum_eq_one i) := by rfl

/-- Signed integer 4-tuple coordinate table for all 50 points `(i, b) : Fin 25 × Bool`. -/
@[expose] def ce1PointIntCoord (p : Fin 25 × Bool) (d : Fin 3) : ℤ × ℤ × ℤ × ℤ :=
  if p.2 then -ce1RepIntCoord p.1 d else ce1RepIntCoord p.1 d

/-- Parametrization of all 50 points of the expanded icosidodecahedron on `Sphere2`. -/
noncomputable def ce1Point (p : Fin 25 × Bool) : Sphere2 :=
  if p.2 then -ce1Rep p.1 else ce1Rep p.1
theorem ce1Point_def (p : Fin 25 × Bool) :
    ce1Point p = if p.2 then -ce1Rep p.1 else ce1Rep p.1 := by rfl
@[simp] theorem ce1Point_false (i : Fin 25) : ce1Point (i, false) = ce1Rep i := by rfl
@[simp] theorem ce1Point_true (i : Fin 25) : ce1Point (i, true) = -ce1Rep i := by rfl
@[simp] theorem ce1Point_not (p : Fin 25 × Bool) : ce1Point (p.1, !p.2) = -ce1Point p := by
  rcases p with ⟨i, b⟩; cases b <;> simp [ce1Point]

/-- Each Euclidean coordinate of `ce1Point p` evaluates its integer 4-tuple via `ce1HalfEval`. -/
theorem ce1Point_ofLp_eq_ce1HalfEval (p : Fin 25 × Bool) (d : Fin 3) :
    (ce1Point p : EuclideanSpace ℝ (Fin 3)).ofLp d = ce1HalfEval (ce1PointIntCoord p d) := by
  rcases p with ⟨i, b⟩
  cases b <;> fin_cases d <;> simp [ce1Point, ce1Rep, ce1PointIntCoord, ce1HalfEval_neg]

/-- Two signed points `ce1Point p₁` and `ce1Point p₂` agree if and only if their integer coordinate
4-tuples agree along all three axes. -/
theorem ce1Point_eq_iff_intCoord (p₁ p₂ : Fin 25 × Bool) :
    ce1Point p₁ = ce1Point p₂ ↔ ∀ d : Fin 3, ce1PointIntCoord p₁ d = ce1PointIntCoord p₂ d :=
  ⟨fun h d ↦ ce1HalfEval_injective
    (by rw [← ce1Point_ofLp_eq_ce1HalfEval, ← ce1Point_ofLp_eq_ce1HalfEval, h]),
   fun h ↦ Subtype.ext (by ext d; rw [ce1Point_ofLp_eq_ce1HalfEval, ce1Point_ofLp_eq_ce1HalfEval,
    h d])⟩

/-- All 50 signed points `ce1Point : Fin 25 × Bool → Sphere2` are pairwise distinct. -/
theorem ce1Point_injective : Function.Injective ce1Point := by
  have hinj : ∀ p₁ p₂ : Fin 25 × Bool,
      (∀ d : Fin 3, ce1PointIntCoord p₁ d = ce1PointIntCoord p₂ d) → p₁ = p₂ := by
    rintro ⟨i₁, b₁⟩ p₂; fin_cases i₁ <;> cases b₁ <;> revert p₂ <;> decide
  exact fun p₁ p₂ h ↦ hinj p₁ p₂ ((ce1Point_eq_iff_intCoord p₁ p₂).mp h)

/-- The 50-point subset of `Sphere2` forming the first counterexample to Jain's second unit vector
flows conjecture. -/
noncomputable def counterexample1Set : Set Sphere2 := Set.range ce1Point
theorem counterexample1Set_def : counterexample1Set = Set.range ce1Point := by rfl
/-- `counterexample1Set` has exact cardinality `50`. -/
theorem ncard_counterexample1Set : counterexample1Set.ncard = 50 := by
  rw [counterexample1Set, Set.ncard_range_of_injective ce1Point_injective,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- `counterexample1Set` is closed under antipodal negation `x ↦ -x`. -/
theorem neg_mem_counterexample1Set {x : Sphere2} (hx : x ∈ counterexample1Set) :
    -x ∈ counterexample1Set := by
  rcases hx with ⟨⟨i, b⟩, rfl⟩; exact ⟨(i, !b), ce1Point_not (i, b)⟩
/-- Scaling `counterexample1Set` by radius `R = 2` places every coordinate in
$\mathbb{Z}[1, \varphi, x, y]$. -/
theorem two_smul_counterexample1Set_coords {p : Sphere2} (hp : p ∈ counterexample1Set)
    (d : Fin 3) : ∃ a b c e : ℤ, ((2 : ℝ) • (p : EuclideanSpace ℝ (Fin 3))).ofLp d =
      (a : ℝ) + (b : ℝ) * Real.goldenRatio + (c : ℝ) * ce1ParamX + (e : ℝ) * ce1ParamY := by
  rcases hp with ⟨q, rfl⟩; rcases h : ce1PointIntCoord q d with ⟨a, b, c, e⟩
  refine ⟨a, b, c, e, ?_⟩
  rw [PiLp.smul_apply, smul_eq_mul, ce1Point_ofLp_eq_ce1HalfEval, h, ce1HalfEval]; ring
private def ce1EvenPermFin3 : Fin 3 → Equiv.Perm (Fin 3)
  | 0 => 1 | 1 => Equiv.swap 0 1 * Equiv.swap 1 2 | 2 => Equiv.swap 0 2 * Equiv.swap 1 2
private lemma ce1_sign_eq_one_iff (σ : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign σ = 1 ↔ ∃ k : Fin 3, σ = ce1EvenPermFin3 k := by revert σ; decide
private def ce1EvenPermGenCoord : (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool × Bool) →
    Fin 3 → ℤ × ℤ × ℤ × ℤ
  | .inl (k, s) => fun d ↦
    (![(0, 0, 0, 0), (0, 0, 0, 0), if s then (-2, 0, 0, 0) else (2, 0, 0, 0)] :
      Fin 3 → ℤ × ℤ × ℤ × ℤ) ((ce1EvenPermFin3 k).symm d)
  | .inr (k, s₁, s₂, s₃) => fun d ↦
    (![if s₁ then (1, -1, 0, 0) else (-1, 1, 0, 0),
       if s₂ then (-1, 0, 0, 0) else (1, 0, 0, 0),
       if s₃ then (0, -1, 0, 0) else (0, 1, 0, 0)] :
      Fin 3 → ℤ × ℤ × ℤ × ℤ) ((ce1EvenPermFin3 k).symm d)
private lemma ce1IcosCoord_range_eq_evenPermGen :
    (∀ p : Fin 15 × Bool, ∃ g, ∀ d : Fin 3,
      ce1PointIntCoord (Fin.castLE (by decide) p.1, p.2) d = ce1EvenPermGenCoord g d) ∧
    (∀ g, ∃ p : Fin 15 × Bool, ∀ d : Fin 3,
      ce1EvenPermGenCoord g d = ce1PointIntCoord (Fin.castLE (by decide) p.1, p.2) d) := by
  refine ⟨fun ⟨i, b⟩ ↦ by fin_cases i <;> cases b <;> decide, ?_⟩
  rintro (⟨k, s⟩ | ⟨k, s₁, s₂, s₃⟩)
  · fin_cases k <;> cases s <;> decide
  · fin_cases k <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> decide
private lemma ce1HalfEval_evenPermGen_inl (k : Fin 3) (s : Bool) (d : Fin 3) :
    ce1HalfEval (ce1EvenPermGenCoord (.inl (k, s)) (ce1EvenPermFin3 k d)) =
      (![0, 0, if s then (-1 : ℝ) else 1] : Fin 3 → ℝ) d := by
  simp only [ce1EvenPermGenCoord, Equiv.symm_apply_apply]; fin_cases d <;> cases s <;>
    simp [ce1HalfEval]
private lemma ce1HalfEval_evenPermGen_inr (k : Fin 3) (s₁ s₂ s₃ : Bool) (d : Fin 3) :
    ce1HalfEval (ce1EvenPermGenCoord (.inr (k, s₁, s₂, s₃)) (ce1EvenPermFin3 k d)) =
      (![(if s₁ then -1 else 1) * ((Real.goldenRatio - 1) / 2),
        (if s₂ then -1 else 1) * (1 / 2),
        (if s₃ then -1 else 1) * (Real.goldenRatio / 2)] : Fin 3 → ℝ) d := by
  simp only [ce1EvenPermGenCoord, Equiv.symm_apply_apply]
  fin_cases d <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> simp [ce1HalfEval] <;> ring
/-- Exact identification of `icosidodecahedronSet` with the first 15 antipodal orbits of
`ce1Point`. -/
theorem icosidodecahedronSet_eq_range_ce1Point_castLE :
    icosidodecahedronSet =
      Set.range (fun p : Fin 15 × Bool ↦ ce1Point (Fin.castLE (by decide) p.1, p.2)) := by
  rw [icosidodecahedronSet_eq_evenPerm]; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_range]; constructor
  · rintro ⟨σ, hsign, ⟨s, hs⟩ | ⟨s₁, s₂, s₃, hs⟩⟩
    · obtain ⟨k, rfl⟩ := (ce1_sign_eq_one_iff σ).mp hsign
      obtain ⟨p, hp⟩ := ce1IcosCoord_range_eq_evenPermGen.2 (.inl (k, s))
      refine ⟨p, Subtype.ext ?_⟩; ext d
      have hd := congrFun hs ((ce1EvenPermFin3 k).symm d)
      simp only [Equiv.apply_symm_apply] at hd; rw [ce1Point_ofLp_eq_ce1HalfEval, ← hp d, hd]
      simpa using ce1HalfEval_evenPermGen_inl k s ((ce1EvenPermFin3 k).symm d)
    · obtain ⟨k, rfl⟩ := (ce1_sign_eq_one_iff σ).mp hsign
      obtain ⟨p, hp⟩ := ce1IcosCoord_range_eq_evenPermGen.2 (.inr (k, s₁, s₂, s₃))
      refine ⟨p, Subtype.ext ?_⟩; ext d
      have hd := congrFun hs ((ce1EvenPermFin3 k).symm d)
      simp only [Equiv.apply_symm_apply] at hd; rw [ce1Point_ofLp_eq_ce1HalfEval, ← hp d, hd]
      simpa using ce1HalfEval_evenPermGen_inr k s₁ s₂ s₃ ((ce1EvenPermFin3 k).symm d)
  · rintro ⟨p, rfl⟩
    obtain ⟨⟨k, s⟩ | ⟨k, s₁, s₂, s₃⟩, hg⟩ := ce1IcosCoord_range_eq_evenPermGen.1 p
    · exact ⟨ce1EvenPermFin3 k, (ce1_sign_eq_one_iff _).mpr ⟨k, rfl⟩, Or.inl ⟨s, funext fun d ↦ by
        rw [ce1Point_ofLp_eq_ce1HalfEval, hg, ce1HalfEval_evenPermGen_inl]⟩⟩
    · exact ⟨ce1EvenPermFin3 k, (ce1_sign_eq_one_iff _).mpr ⟨k, rfl⟩,
        Or.inr ⟨s₁, s₂, s₃, funext fun d ↦ by
          rw [ce1Point_ofLp_eq_ce1HalfEval, hg, ce1HalfEval_evenPermGen_inr]⟩⟩
/-- `counterexample1Set` contains all 30 vertices of `icosidodecahedronSet`. -/
theorem icosidodecahedronSet_subset_counterexample1Set :
    icosidodecahedronSet ⊆ counterexample1Set := by
  rw [icosidodecahedronSet_eq_range_ce1Point_castLE, counterexample1Set]
  rintro _ ⟨p, rfl⟩; exact ⟨(Fin.castLE (by decide) p.1, p.2), rfl⟩

/-! ### 3. Small-Circle Intersections: Single Decagonal Circle (50) vs All Circles (150) -/

/-- The small circle on `Sphere2` at inner-product height `-1 / 2` from `p : Sphere2`. -/
noncomputable def smallCircleNegHalf (p : Sphere2) : Set Sphere2 :=
  {x : Sphere2 | ⟪(x : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫ = -1 / 2}
theorem smallCircleNegHalf_def (p : Sphere2) :
    smallCircleNegHalf p =
      {x : Sphere2 | ⟪(x : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫ = -1 / 2} :=
  by rfl
@[simp, grind =] theorem mem_smallCircleNegHalf {x p : Sphere2} :
    x ∈ smallCircleNegHalf p ↔
      ⟪(x : EuclideanSpace ℝ (Fin 3)), (p : EuclideanSpace ℝ (Fin 3))⟫ = -1 / 2 := by
  simp [smallCircleNegHalf]

/-- Exact value $\cos(2\pi / 5) = (\varphi - 1) / 2$. -/
theorem cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.goldenRatio - 1) / 2 := by
  let θ : ℝ := 2 * Real.pi / 5; let c : ℝ := Real.cos θ
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hc_lt_one : c < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ_pos.le, by linarith⟩ hθ_pos
  have hcos2 : Real.cos (2 * θ) = 2 * c ^ 2 - 1 := by
    rw [show 2 * θ = θ + θ by ring, Real.cos_add]; linarith [Real.sin_sq_add_cos_sq θ]
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * c := by
    rw [show 2 * θ = θ + θ by ring, Real.sin_add]; dsimp [c]; ring
  have hcos3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, hcos2, hsin2]
    dsimp [c]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have heq23 : Real.cos (3 * θ) = Real.cos (2 * θ) := by
    rw [show 3 * θ = 2 * Real.pi - 2 * θ by dsimp [θ]; ring, Real.cos_two_pi_sub]
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 :=
    (mul_eq_zero.mp (by linarith [hcos2, hcos3, heq23] : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0))
      |>.resolve_left (sub_ne_zero.mpr hc_lt_one.ne)
  have hsq : (4 * c + 1) ^ 2 = Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; linarith
  have h4c : 4 * c + 1 = Real.sqrt 5 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < 5 by norm_num); linarith)
  dsimp [c, θ] at h4c ⊢; rw [Real.goldenRatio]; linarith

/-- Two points on `Sphere2` have angular distance $2\pi / 5$ iff their inner product is
$(\varphi - 1) / 2$. -/
theorem angle_sphere2_eq_two_pi_div_five_iff (p q : Sphere2) :
    InnerProductGeometry.angle (p : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) =
      2 * Real.pi / 5 ↔
      ⟪(p : EuclideanSpace ℝ (Fin 3)), (q : EuclideanSpace ℝ (Fin 3))⟫ =
        (Real.goldenRatio - 1) / 2 := by
  rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
    (norm_eq_of_mem_sphere p) (norm_eq_of_mem_sphere q), ← cos_two_pi_div_five]
  refine ⟨fun h ↦ by rw [h], fun h ↦ Real.injOn_cos ?_ ?_ h⟩
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · constructor <;> linarith [Real.pi_pos]

/-- The distinguished decagonal great circle of `icosidodecahedronSet` orthogonal to
$(\varphi, 1, 0)$. -/
noncomputable def icosDecagonalCircle : Set Sphere2 :=
  {p ∈ icosidodecahedronSet |
    ⟪(p : EuclideanSpace ℝ (Fin 3)), WithLp.toLp 2 ![Real.goldenRatio, 1, 0]⟫ = 0}
theorem icosDecagonalCircle_def :
    icosDecagonalCircle =
      {p ∈ icosidodecahedronSet |
        ⟪(p : EuclideanSpace ℝ (Fin 3)), WithLp.toLp 2 ![Real.goldenRatio, 1, 0]⟫ = 0} := by rfl
@[simp, grind =] theorem mem_icosDecagonalCircle {p : Sphere2} :
    p ∈ icosDecagonalCircle ↔ p ∈ icosidodecahedronSet ∧
      ⟪(p : EuclideanSpace ℝ (Fin 3)), WithLp.toLp 2 ![Real.goldenRatio, 1, 0]⟫ = 0 := by
  simp [icosDecagonalCircle]

private lemma inner_fin3_eq (u v : E3) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma sq_sum_ofLp_eq_one (p : Sphere2) :
    (p : E3).ofLp 0 ^ 2 + (p : E3).ofLp 1 ^ 2 + (p : E3).ofLp 2 ^ 2 = 1 := by
  have h : ⟪(p : E3), (p : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  rw [inner_fin3_eq] at h; linear_combination h
private lemma ten_mul_inner_ce1Point (p q : Fin 25 × Bool) :
    10 * ⟪(ce1Point p : E3), (ce1Point q : E3)⟫ =
      ce1HalfEval (ce1VecDot10 (ce1PointIntCoord p) (ce1PointIntCoord q)) := by
  rw [inner_fin3_eq]; simp only [ce1Point_ofLp_eq_ce1HalfEval, mul_add, ten_mul_ce1HalfEval_mul,
    ← ce1HalfEval_add, ce1VecDot10]
private lemma inner_ce1Point_eq_neg_half_iff (p q : Fin 25 × Bool) :
    ⟪(ce1Point p : E3), (ce1Point q : E3)⟫ = -1 / 2 ↔
      ce1VecDot10 (ce1PointIntCoord p) (ce1PointIntCoord q) = (-10, 0, 0, 0) := by
  have hev : ce1HalfEval (-10, 0, 0, 0) = -5 := by norm_num [ce1HalfEval]
  refine ⟨fun h ↦ ce1HalfEval_injective (by rw [← ten_mul_inner_ce1Point, h, hev]; norm_num),
    fun h ↦ ?_⟩
  have h10 := ten_mul_inner_ce1Point p q; rw [h, hev] at h10; linarith
private lemma inner_ce1Point_eq_cos_two_pi_div_five_iff (p q : Fin 25 × Bool) :
    ⟪(ce1Point p : E3), (ce1Point q : E3)⟫ = (Real.goldenRatio - 1) / 2 ↔
      ce1VecDot10 (ce1PointIntCoord p) (ce1PointIntCoord q) = (-10, 10, 0, 0) := by
  have hev : ce1HalfEval (-10, 10, 0, 0) = 10 * ((Real.goldenRatio - 1) / 2) := by
    simp only [ce1HalfEval]; push_cast; ring
  refine ⟨fun h ↦ ce1HalfEval_injective (by rw [← ten_mul_inner_ce1Point, h, hev]), fun h ↦ ?_⟩
  have h10 := ten_mul_inner_ce1Point p q; rw [h, hev] at h10; linarith

private lemma r3_smallCircle_inter_unique {p₀ p₁ p₂ q₀ q₁ q₂ a₀ a₁ a₂ b₀ b₁ b₂ x₀ x₁ x₂ : ℝ}
    (hp_sq : p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2 = 1) (hq_sq : q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 = 1)
    (ha_sq : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1) (hb_sq : b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = 1)
    (hx_sq : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1) (hpq_lt : (p₀ * q₀ + p₁ * q₁ + p₂ * q₂) ^ 2 < 1)
    (hab_ne : ¬ (a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂))
    (hap : a₀ * p₀ + a₁ * p₁ + a₂ * p₂ = -1 / 2) (haq : a₀ * q₀ + a₁ * q₁ + a₂ * q₂ = -1 / 2)
    (hbp : b₀ * p₀ + b₁ * p₁ + b₂ * p₂ = -1 / 2) (hbq : b₀ * q₀ + b₁ * q₁ + b₂ * q₂ = -1 / 2)
    (hxp : x₀ * p₀ + x₁ * p₁ + x₂ * p₂ = -1 / 2) (hxq : x₀ * q₀ + x₁ * q₁ + x₂ * q₂ = -1 / 2) :
    (x₀ = a₀ ∧ x₁ = a₁ ∧ x₂ = a₂) ∨ (x₀ = b₀ ∧ x₁ = b₁ ∧ x₂ = b₂) := by
  have hw_pos : 0 < ((a₀ - b₀) / 2) ^ 2 + ((a₁ - b₁) / 2) ^ 2 + ((a₂ - b₂) / 2) ^ 2 := by
    by_contra hle
    have hsq0 : ∀ u v w : ℝ, ¬ 0 < u ^ 2 + v ^ 2 + w ^ 2 → u = 0 := fun u v w h ↦ by
      by_contra hu; linarith [sq_pos_of_ne_zero hu, sq_nonneg v, sq_nonneg w]
    have e0 := hsq0 _ _ _ hle
    have e1 := hsq0 ((a₁ - b₁) / 2) ((a₀ - b₀) / 2) ((a₂ - b₂) / 2) (by linarith)
    have e2 := hsq0 ((a₂ - b₂) / 2) ((a₀ - b₀) / 2) ((a₁ - b₁) / 2) (by linarith)
    exact hab_ne ⟨by linarith, by linarith, by linarith⟩
  have hcol : ∀ z₀ z₁ z₂ : ℝ,
      z₀ * p₀ + z₁ * p₁ + z₂ * p₂ = 0 → z₀ * q₀ + z₁ * q₁ + z₂ * q₂ = 0 →
      let c₀ := p₁ * q₂ - p₂ * q₁; let c₁ := p₂ * q₀ - p₀ * q₂; let c₂ := p₀ * q₁ - p₁ * q₀
      (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) * z₀ = (z₀ * c₀ + z₁ * c₁ + z₂ * c₂) * c₀ ∧
        (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) * z₁ = (z₀ * c₀ + z₁ * c₁ + z₂ * c₂) * c₁ ∧
        (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) * z₂ = (z₀ * c₀ + z₁ * c₁ + z₂ * c₂) * c₂ :=
    fun z₀ z₁ z₂ hp hq ↦
      ⟨by linear_combination ((p₀ * q₁ - p₁ * q₀) * q₁ - (p₂ * q₀ - p₀ * q₂) * q₂) * hp +
            ((p₂ * q₀ - p₀ * q₂) * p₂ - (p₀ * q₁ - p₁ * q₀) * p₁) * hq,
       by linear_combination ((p₁ * q₂ - p₂ * q₁) * q₂ - (p₀ * q₁ - p₁ * q₀) * q₀) * hp +
            ((p₀ * q₁ - p₁ * q₀) * p₀ - (p₁ * q₂ - p₂ * q₁) * p₂) * hq,
       by linear_combination ((p₂ * q₀ - p₀ * q₂) * q₀ - (p₁ * q₂ - p₂ * q₁) * q₁) * hp +
            ((p₁ * q₂ - p₂ * q₁) * p₁ - (p₂ * q₀ - p₀ * q₂) * p₀) * hq⟩
  obtain ⟨hwc₀, hwc₁, hwc₂⟩ := hcol ((a₀ - b₀) / 2) ((a₁ - b₁) / 2) ((a₂ - b₂) / 2)
    (by linarith) (by linarith)
  obtain ⟨hyc₀, hyc₁, hyc₂⟩ := hcol (x₀ - (a₀ + b₀) / 2) (x₁ - (a₁ + b₁) / 2)
    (x₂ - (a₂ + b₂) / 2) (by linarith) (by linarith)
  have hlag : (p₁ * q₂ - p₂ * q₁) ^ 2 + (p₂ * q₀ - p₀ * q₂) ^ 2 + (p₀ * q₁ - p₁ * q₀) ^ 2 =
      (p₀ ^ 2 + p₁ ^ 2 + p₂ ^ 2) * (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2) -
        (p₀ * q₀ + p₁ * q₁ + p₂ * q₂) ^ 2 := by ring
  generalize (p₁ * q₂ - p₂ * q₁) ^ 2 + (p₂ * q₀ - p₀ * q₂) ^ 2 + (p₀ * q₁ - p₁ * q₀) ^ 2 = N
    at hlag hwc₀ hwc₁ hwc₂ hyc₀ hyc₁ hyc₂
  have hN_pos : 0 < N := by rw [hlag, hp_sq, hq_sq]; linarith
  generalize p₁ * q₂ - p₂ * q₁ = c₀, p₂ * q₀ - p₀ * q₂ = c₁, p₀ * q₁ - p₁ * q₀ = c₂
    at hwc₀ hwc₁ hwc₂ hyc₀ hyc₁ hyc₂
  generalize (a₀ - b₀) / 2 * c₀ + (a₁ - b₁) / 2 * c₁ + (a₂ - b₂) / 2 * c₂ = sw at hwc₀ hwc₁ hwc₂
  generalize (x₀ - (a₀ + b₀) / 2) * c₀ + (x₁ - (a₁ + b₁) / 2) * c₁ +
    (x₂ - (a₂ + b₂) / 2) * c₂ = sy at hyc₀ hyc₁ hyc₂
  have hsw_ne : sw ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hwc₀ hwc₁ hwc₂
    rw [(mul_eq_zero.mp hwc₀).resolve_left hN_pos.ne',
      (mul_eq_zero.mp hwc₁).resolve_left hN_pos.ne',
      (mul_eq_zero.mp hwc₂).resolve_left hN_pos.ne'] at hw_pos; norm_num at hw_pos
  have hrel0 : sw * (x₀ - (a₀ + b₀) / 2) = sy * ((a₀ - b₀) / 2) := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linear_combination sw * hyc₀ - sy * hwc₀ : N * _ = 0)).resolve_left
      hN_pos.ne')
  have hrel1 : sw * (x₁ - (a₁ + b₁) / 2) = sy * ((a₁ - b₁) / 2) := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linear_combination sw * hyc₁ - sy * hwc₁ : N * _ = 0)).resolve_left
      hN_pos.ne')
  have hrel2 : sw * (x₂ - (a₂ + b₂) / 2) = sy * ((a₂ - b₂) / 2) := sub_eq_zero.mp
    ((mul_eq_zero.mp (by linear_combination sw * hyc₂ - sy * hwc₂ : N * _ = 0)).resolve_left
      hN_pos.ne')
  have hprod : (sy ^ 2 - sw ^ 2) *
      (((a₀ - b₀) / 2) ^ 2 + ((a₁ - b₁) / 2) ^ 2 + ((a₂ - b₂) / 2) ^ 2) = 0 := by
    linear_combination
      sw ^ 2 * hx_sq - (sw * (sw + sy) / 2) * ha_sq - (sw * (sw - sy) / 2) * hb_sq -
        (sw * x₀ + sw * (a₀ + b₀) / 2 + sy * (a₀ - b₀) / 2) * hrel0 -
        (sw * x₁ + sw * (a₁ + b₁) / 2 + sy * (a₁ - b₁) / 2) * hrel1 -
        (sw * x₂ + sw * (a₂ + b₂) / 2 + sy * (a₂ - b₂) / 2) * hrel2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hw_pos.ne')) with hs_eq | hs_neg
  · left; rw [hs_eq] at hrel0 hrel1 hrel2
    have e0 := mul_left_cancel₀ hsw_ne hrel0; have e1 := mul_left_cancel₀ hsw_ne hrel1
    have e2 := mul_left_cancel₀ hsw_ne hrel2; exact ⟨by linarith, by linarith, by linarith⟩
  · right; rw [hs_neg] at hrel0 hrel1 hrel2
    have e0 := mul_left_cancel₀ hsw_ne (by rw [hrel0]; ring : _ = sw * (-(a₀ - b₀) / 2))
    have e1 := mul_left_cancel₀ hsw_ne (by rw [hrel1]; ring : _ = sw * (-(a₁ - b₁) / 2))
    have e2 := mul_left_cancel₀ hsw_ne (by rw [hrel2]; ring : _ = sw * (-(a₂ - b₂) / 2))
    exact ⟨by linarith, by linarith, by linarith⟩
private lemma mem_smallCircleNegHalf_inter_eq_or_eq {p q v₁ v₂ x : Sphere2}
    (hpq : |⟪(p : E3), (q : E3)⟫| < 1) (hvne : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ smallCircleNegHalf p ∩ smallCircleNegHalf q)
    (hv₂ : v₂ ∈ smallCircleNegHalf p ∩ smallCircleNegHalf q)
    (hx : x ∈ smallCircleNegHalf p ∩ smallCircleNegHalf q) : x = v₁ ∨ x = v₂ := by
  have hpq_lt : ((p : E3).ofLp 0 * (q : E3).ofLp 0 + (p : E3).ofLp 1 * (q : E3).ofLp 1 +
      (p : E3).ofLp 2 * (q : E3).ofLp 2) ^ 2 < 1 := by
    rw [inner_fin3_eq] at hpq; rcases abs_lt.mp hpq with ⟨h1, h2⟩; nlinarith
  have hne : ¬ ((v₁ : E3).ofLp 0 = (v₂ : E3).ofLp 0 ∧ (v₁ : E3).ofLp 1 = (v₂ : E3).ofLp 1 ∧
      (v₁ : E3).ofLp 2 = (v₂ : E3).ofLp 2) :=
    fun ⟨h0, h1, h2⟩ ↦ hvne <| Subtype.ext (by ext d; fin_cases d <;> assumption)
  rcases r3_smallCircle_inter_unique (sq_sum_ofLp_eq_one p) (sq_sum_ofLp_eq_one q)
    (sq_sum_ofLp_eq_one v₁) (sq_sum_ofLp_eq_one v₂) (sq_sum_ofLp_eq_one x) hpq_lt hne
    (by simpa [inner_fin3_eq] using hv₁.1) (by simpa [inner_fin3_eq] using hv₁.2)
    (by simpa [inner_fin3_eq] using hv₂.1) (by simpa [inner_fin3_eq] using hv₂.2)
    (by simpa [inner_fin3_eq] using hx.1) (by simpa [inner_fin3_eq] using hx.2) with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl <| Subtype.ext (by ext d; fin_cases d <;> assumption)
  · exact Or.inr <| Subtype.ext (by ext d; fin_cases d <;> assumption)
private def ce1DecOrbitIdx : Fin 5 → Fin 15 | 0 => 2 | 1 => 5 | 2 => 6 | 3 => 8 | 4 => 9
private def ce1DecPointIdx (u : Fin 5 × Bool) : Fin 25 × Bool :=
  (Fin.castLE (by decide) (ce1DecOrbitIdx u.1), u.2)
private lemma ce1DecNormal_dot_zero_iff (p : Fin 15 × Bool) :
    ce1VecDot10 (ce1PointIntCoord (Fin.castLE (by decide) p.1, p.2))
      ![(0, 2, 0, 0), (2, 0, 0, 0), (0, 0, 0, 0)] = (0, 0, 0, 0) ↔
      ∃ a : Fin 5, p.1 = ce1DecOrbitIdx a := by revert p; decide
private lemma mem_icosDecagonalCircle_iff_exists_decIdx {x : Sphere2} :
    x ∈ icosDecagonalCircle ↔ ∃ u : Fin 5 × Bool, x = ce1Point (ce1DecPointIdx u) := by
  rw [mem_icosDecagonalCircle, icosidodecahedronSet_eq_range_ce1Point_castLE]
  have hv_coord : ∀ d : Fin 3, (WithLp.toLp 2 ![Real.goldenRatio, (1 : ℝ), 0] : E3).ofLp d =
      ce1HalfEval (![(0, 2, 0, 0), (2, 0, 0, 0), (0, 0, 0, 0)] d) :=
    fun d ↦ by fin_cases d <;> simp [ce1HalfEval]
  have hdot_iff : ∀ p : Fin 15 × Bool,
      ⟪(ce1Point (Fin.castLE (by decide) p.1, p.2) : E3),
        WithLp.toLp 2 ![Real.goldenRatio, 1, 0]⟫ = 0 ↔ ∃ a : Fin 5, p.1 = ce1DecOrbitIdx a :=
    fun p ↦ by
      have h10 : 10 * ⟪(ce1Point (Fin.castLE (by decide) p.1, p.2) : E3),
          WithLp.toLp 2 ![Real.goldenRatio, 1, 0]⟫ =
          ce1HalfEval (ce1VecDot10 (ce1PointIntCoord (Fin.castLE (by decide) p.1, p.2))
            ![(0, 2, 0, 0), (2, 0, 0, 0), (0, 0, 0, 0)]) := by
        rw [inner_fin3_eq, hv_coord 0, hv_coord 1, hv_coord 2]
        simp only [ce1Point_ofLp_eq_ce1HalfEval, mul_add, ten_mul_ce1HalfEval_mul,
          ← ce1HalfEval_add, ce1VecDot10]
      rw [show (⟪(ce1Point (Fin.castLE (by decide) p.1, p.2) : E3),
          WithLp.toLp 2 ![Real.goldenRatio, 1, 0]⟫ = 0) ↔
          ce1VecDot10 (ce1PointIntCoord (Fin.castLE (by decide) p.1, p.2))
            ![(0, 2, 0, 0), (2, 0, 0, 0), (0, 0, 0, 0)] = (0, 0, 0, 0) from by
        rw [← ce1HalfEval_eq_zero_iff, ← h10]
        exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ by linarith⟩]
      exact ce1DecNormal_dot_zero_iff p
  refine ⟨fun ⟨⟨⟨i, b⟩, hx⟩, hin⟩ ↦ ?_, fun ⟨⟨a, b⟩, hx⟩ ↦ ?_⟩
  · subst hx; obtain ⟨a, rfl⟩ := (hdot_iff (i, b)).mp hin; exact ⟨(a, b), rfl⟩
  · subst hx; exact ⟨⟨(ce1DecOrbitIdx a, b), rfl⟩, (hdot_iff (ce1DecOrbitIdx a, b)).mpr ⟨a, rfl⟩⟩

private def ce1DecPairWitness (u v : Fin 5 × Bool) (branch : Bool) : Fin 25 × Bool :=
  match u.1, v.1 with
  | 0, 3 | 3, 0 => (if branch then 15 else 16, u.2)
  | 0, 4 | 4, 0 => (if branch then 17 else 18, u.2)
  | 1, 2 => (if branch then 19 else 20, u.2) | 2, 1 => (if branch then 19 else 20, v.2)
  | 1, 4 => (if branch then 21 else 22, u.2) | 4, 1 => (if branch then 21 else 22, v.2)
  | 2, 3 | 3, 2 => (if branch then 23 else 24, u.2)
  | _, _ => (if branch then 15 else 16, false)
private lemma ce1DecPairWitness_ne (u v : Fin 5 × Bool) :
    ce1DecPairWitness u v true ≠ ce1DecPairWitness u v false := by
  rcases u with ⟨a, bu⟩; rcases v with ⟨b, bv⟩
  fin_cases a <;> fin_cases b <;> cases bu <;> cases bv <;> decide
private lemma ce1DecPairWitness_dot (u v : Fin 5 × Bool) (branch : Bool) :
    ce1VecDot10 (ce1PointIntCoord (ce1DecPointIdx u)) (ce1PointIntCoord (ce1DecPointIdx v)) =
      (-10, 10, 0, 0) →
    ce1VecDot10 (ce1PointIntCoord (ce1DecPairWitness u v branch))
      (ce1PointIntCoord (ce1DecPointIdx u)) = (-10, 0, 0, 0) ∧
    ce1VecDot10 (ce1PointIntCoord (ce1DecPairWitness u v branch))
      (ce1PointIntCoord (ce1DecPointIdx v)) = (-10, 0, 0, 0) := by
  rcases u with ⟨a, bu⟩; rcases v with ⟨b, bv⟩; fin_cases a <;> revert b bu bv branch <;> decide
private def ce1NewOrbitSourcePair : Fin 10 → (Fin 5 × Bool) × (Fin 5 × Bool)
  | 0 | 1 => ((0, false), (3, false)) | 2 | 3 => ((0, false), (4, false))
  | 4 | 5 => ((1, false), (2, true)) | 6 | 7 => ((1, false), (4, true))
  | 8 | 9 => ((2, false), (3, false))
private lemma ce1NewPoint_source_spec (k : Fin 10) (b : Bool) :
    ce1VecDot10
      (ce1PointIntCoord (ce1DecPointIdx ((ce1NewOrbitSourcePair k).1.1,
        xor b (ce1NewOrbitSourcePair k).1.2)))
      (ce1PointIntCoord (ce1DecPointIdx ((ce1NewOrbitSourcePair k).2.1,
        xor b (ce1NewOrbitSourcePair k).2.2))) = (-10, 10, 0, 0) ∧
    ce1VecDot10 (ce1PointIntCoord (⟨15 + k.1, by omega⟩, b))
      (ce1PointIntCoord (ce1DecPointIdx ((ce1NewOrbitSourcePair k).1.1,
        xor b (ce1NewOrbitSourcePair k).1.2))) = (-10, 0, 0, 0) ∧
    ce1VecDot10 (ce1PointIntCoord (⟨15 + k.1, by omega⟩, b))
      (ce1PointIntCoord (ce1DecPointIdx ((ce1NewOrbitSourcePair k).2.1,
        xor b (ce1NewOrbitSourcePair k).2.2))) = (-10, 0, 0, 0) := by revert k b; decide

/-- **Exact geometric construction of `counterexample1Set`** from pairs on `icosDecagonalCircle`
at angular distance $2\pi / 5$. -/
theorem counterexample1Set_eq_singleCircleExpansion :
    counterexample1Set = icosidodecahedronSet ∪
      {x : Sphere2 | ∃ p ∈ icosDecagonalCircle, ∃ q ∈ icosDecagonalCircle,
        InnerProductGeometry.angle (p : EuclideanSpace ℝ (Fin 3))
          (q : EuclideanSpace ℝ (Fin 3)) = 2 * Real.pi / 5 ∧
          x ∈ smallCircleNegHalf p ∩ smallCircleNegHalf q} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨i, b⟩, rfl⟩; by_cases hi : i.1 < 15
    · left; rw [icosidodecahedronSet_eq_range_ce1Point_castLE]; exact ⟨(⟨i.1, hi⟩, b), rfl⟩
    · right; let k : Fin 10 := ⟨i.1 - 15, by omega⟩
      have hik : (⟨15 + k.1, by omega⟩ : Fin 25) = i := Fin.ext (by dsimp [k]; omega)
      have hsp := ce1NewPoint_source_spec k b
      let u : Fin 5 × Bool := ((ce1NewOrbitSourcePair k).1.1, xor b (ce1NewOrbitSourcePair k).1.2)
      let v : Fin 5 × Bool := ((ce1NewOrbitSourcePair k).2.1, xor b (ce1NewOrbitSourcePair k).2.2)
      refine ⟨ce1Point (ce1DecPointIdx u), mem_icosDecagonalCircle_iff_exists_decIdx.mpr ⟨u, rfl⟩,
        ce1Point (ce1DecPointIdx v), mem_icosDecagonalCircle_iff_exists_decIdx.mpr ⟨v, rfl⟩,
        (angle_sphere2_eq_two_pi_div_five_iff _ _).mpr
          ((inner_ce1Point_eq_cos_two_pi_div_five_iff _ _).mpr hsp.1), ?_⟩
      rw [← hik]; exact ⟨(inner_ce1Point_eq_neg_half_iff _ _).mpr hsp.2.1,
        (inner_ce1Point_eq_neg_half_iff _ _).mpr hsp.2.2⟩
  · rintro x (hx | ⟨p, hp, q, hq, hang, hx_inter⟩)
    · exact icosidodecahedronSet_subset_counterexample1Set hx
    · obtain ⟨u, rfl⟩ := mem_icosDecagonalCircle_iff_exists_decIdx.mp hp
      obtain ⟨v, rfl⟩ := mem_icosDecagonalCircle_iff_exists_decIdx.mp hq
      have hin := (angle_sphere2_eq_two_pi_div_five_iff _ _).mp hang
      have hdot := (inner_ce1Point_eq_cos_two_pi_div_five_iff _ _).mp hin
      obtain ⟨hw1u, hw1v⟩ := ce1DecPairWitness_dot u v true hdot
      obtain ⟨hw2u, hw2v⟩ := ce1DecPairWitness_dot u v false hdot
      have habs : |⟪(ce1Point (ce1DecPointIdx u) : E3),
          (ce1Point (ce1DecPointIdx v) : E3)⟫| < 1 := by
        rw [hin, abs_lt]
        constructor <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
      rcases mem_smallCircleNegHalf_inter_eq_or_eq habs
        (fun heq ↦ ce1DecPairWitness_ne u v (ce1Point_injective heq))
        ⟨(inner_ce1Point_eq_neg_half_iff _ _).mpr hw1u,
         (inner_ce1Point_eq_neg_half_iff _ _).mpr hw1v⟩
        ⟨(inner_ce1Point_eq_neg_half_iff _ _).mpr hw2u,
         (inner_ce1Point_eq_neg_half_iff _ _).mpr hw2v⟩ hx_inter with rfl | rfl <;>
        exact ⟨_, rfl⟩

/-- The all-pairs small-circle expansion of `icosidodecahedronSet` across all six decagonal great
circles. -/
noncomputable def ce1AllCirclesExpansionSet : Set Sphere2 :=
  icosidodecahedronSet ∪
    {x : Sphere2 | ∃ p ∈ icosidodecahedronSet, ∃ q ∈ icosidodecahedronSet,
      InnerProductGeometry.angle (p : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) =
        2 * Real.pi / 5 ∧ x ∈ smallCircleNegHalf p ∩ smallCircleNegHalf q}
theorem ce1AllCirclesExpansionSet_def :
    ce1AllCirclesExpansionSet = icosidodecahedronSet ∪
      {x : Sphere2 | ∃ p ∈ icosidodecahedronSet, ∃ q ∈ icosidodecahedronSet,
        InnerProductGeometry.angle (p : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) =
          2 * Real.pi / 5 ∧ x ∈ smallCircleNegHalf p ∩ smallCircleNegHalf q} := by rfl

/-- `counterexample1Set` is a subset of `ce1AllCirclesExpansionSet`. -/
theorem counterexample1Set_subset_ce1AllCirclesExpansionSet :
    counterexample1Set ⊆ ce1AllCirclesExpansionSet := by
  rw [counterexample1Set_eq_singleCircleExpansion, ce1AllCirclesExpansionSet_def]
  rintro x (hx | ⟨p, hp, q, hq, hang, hinter⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨p, hp.1, q, hq.1, hang, hinter⟩

private def ce1Cyc : Fin 3 → Fin 3 → Fin 3
  | 0 => ![0, 1, 2] | 1 => ![2, 0, 1] | 2 => ![1, 2, 0]
private def ce1InvCyc : Fin 3 → Fin 3 → Fin 3
  | 0 => ![0, 1, 2] | 1 => ![1, 2, 0] | 2 => ![2, 0, 1]
private def ce1ActPerm (inv : Bool) (c : Fin 3) : Fin 3 → Fin 3 :=
  if inv then ce1InvCyc c else ce1Cyc c
private def ce1ActSign (inv : Bool) (c : Fin 3) (f : Bool) (d : Fin 3) : Bool :=
  f && (if inv then d == 0 else ce1Cyc c d == 0)
private def ce1ActIntVec (inv : Bool) (c : Fin 3) (f : Bool) (v : Fin 3 → ℤ × ℤ × ℤ × ℤ)
    (d : Fin 3) : ℤ × ℤ × ℤ × ℤ :=
  if ce1ActSign inv c f d then -v (ce1ActPerm inv c d) else v (ce1ActPerm inv c d)
private noncomputable def ce1ActEuclid (inv : Bool) (c : Fin 3) (f : Bool) (x : E3) : E3 :=
  WithLp.toLp 2 fun d ↦
    if ce1ActSign inv c f d then -x.ofLp (ce1ActPerm inv c d) else x.ofLp (ce1ActPerm inv c d)
private lemma inner_ce1ActEuclid (inv : Bool) (c : Fin 3) (f : Bool) (x y : E3) :
    ⟪ce1ActEuclid inv c f x, ce1ActEuclid inv c f y⟫ = ⟪x, y⟫ := by
  rw [inner_fin3_eq, inner_fin3_eq]
  cases inv <;> fin_cases c <;> cases f <;>
    simp [ce1ActEuclid, ce1ActPerm, ce1ActSign, ce1Cyc, ce1InvCyc] <;> ring
private noncomputable def ce1ActSphere (inv : Bool) (c : Fin 3) (f : Bool) (p : Sphere2) :
    Sphere2 :=
  ⟨ce1ActEuclid inv c f p, mem_sphere_zero_iff_norm.mpr <| by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_ce1ActEuclid,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p]⟩
private lemma ce1ActSphere_inv (c : Fin 3) (f : Bool) (p : Sphere2) :
    ce1ActSphere false c f (ce1ActSphere true c f p) = p := by
  apply Subtype.ext; ext d; fin_cases c <;> cases f <;> fin_cases d <;>
    simp [ce1ActSphere, ce1ActEuclid, ce1ActPerm, ce1ActSign, ce1Cyc, ce1InvCyc]
private lemma ce1ActIntVec_inv (c : Fin 3) (f : Bool) (v : Fin 3 → ℤ × ℤ × ℤ × ℤ) (d : Fin 3) :
    ce1ActIntVec true c f (ce1ActIntVec false c f v) d = v d := by
  fin_cases c <;> cases f <;> fin_cases d <;>
    simp [ce1ActIntVec, ce1ActPerm, ce1ActSign, ce1Cyc, ce1InvCyc]
private lemma ce1ActSphere_ofLp_ce1Point (inv : Bool) (c : Fin 3) (f : Bool) (p : Fin 25 × Bool)
    (d : Fin 3) : (ce1ActSphere inv c f (ce1Point p) : E3).ofLp d =
      ce1HalfEval (ce1ActIntVec inv c f (ce1PointIntCoord p) d) := by
  cases inv <;> fin_cases c <;> cases f <;> fin_cases d <;>
    simp [ce1ActSphere, ce1ActEuclid, ce1ActIntVec, ce1ActPerm, ce1ActSign, ce1Cyc, ce1InvCyc,
      ce1Point_ofLp_eq_ce1HalfEval, ce1HalfEval_neg]
private lemma ce1ActIntVec_preserves_icos (c : Fin 3) (f : Bool) (u : Fin 15 × Bool) :
    ∃ v : Fin 15 × Bool, ∀ d : Fin 3,
      ce1ActIntVec false c f (ce1PointIntCoord (Fin.castLE (by decide) u.1, u.2)) d =
        ce1PointIntCoord (Fin.castLE (by decide) v.1, v.2) d := by
  fin_cases c <;> cases f <;> rcases u with ⟨i, b⟩ <;> fin_cases i <;> cases b <;> decide
private lemma ce1ActSphere_mem_icosidodecahedronSet (c : Fin 3) (f : Bool) {p : Sphere2}
    (hp : p ∈ icosidodecahedronSet) : ce1ActSphere false c f p ∈ icosidodecahedronSet := by
  rw [icosidodecahedronSet_eq_range_ce1Point_castLE] at hp ⊢
  rcases hp with ⟨u, rfl⟩; obtain ⟨v, hv⟩ := ce1ActIntVec_preserves_icos c f u
  exact ⟨v, Subtype.ext (by ext d; rw [ce1Point_ofLp_eq_ce1HalfEval, ce1ActSphere_ofLp_ce1Point,
    hv d])⟩
private lemma icosPair_two_pi_div_five_maps_to_decCircle (u v : Fin 15 × Bool) :
    ce1VecDot10 (ce1PointIntCoord (Fin.castLE (by decide) u.1, u.2))
      (ce1PointIntCoord (Fin.castLE (by decide) v.1, v.2)) = (-10, 10, 0, 0) →
    ∃ (c : Fin 3) (f : Bool) (a b : Fin 5 × Bool),
      (∀ d : Fin 3, ce1ActIntVec true c f (ce1PointIntCoord (Fin.castLE (by decide) u.1, u.2)) d =
        ce1PointIntCoord (ce1DecPointIdx a) d) ∧
      (∀ d : Fin 3, ce1ActIntVec true c f (ce1PointIntCoord (Fin.castLE (by decide) v.1, v.2)) d =
        ce1PointIntCoord (ce1DecPointIdx b) d) := by
  rcases u with ⟨i, bu⟩; fin_cases i <;> cases bu <;> revert v <;> decide
private def ce1AllParamIntCoord :
    (Fin 15 × Bool) ⊕ (Fin 3 × Bool × Fin 10 × Bool) → Fin 3 → ℤ × ℤ × ℤ × ℤ
  | .inl p => ce1PointIntCoord (Fin.castLE (by decide) p.1, p.2)
  | .inr (c, f, k, s) => ce1ActIntVec false c f (ce1PointIntCoord (⟨15 + k.1, by omega⟩, s))
private noncomputable def ce1AllParamPoint :
    (Fin 15 × Bool) ⊕ (Fin 3 × Bool × Fin 10 × Bool) → Sphere2
  | .inl p => ce1Point (Fin.castLE (by decide) p.1, p.2)
  | .inr (c, f, k, s) => ce1ActSphere false c f (ce1Point (⟨15 + k.1, by omega⟩, s))
private lemma ce1AllParamPoint_ofLp (idx : (Fin 15 × Bool) ⊕ (Fin 3 × Bool × Fin 10 × Bool))
    (d : Fin 3) :
    (ce1AllParamPoint idx : E3).ofLp d = ce1HalfEval (ce1AllParamIntCoord idx d) := by
  rcases idx with p | ⟨c, f, k, s⟩
  · exact ce1Point_ofLp_eq_ce1HalfEval _ d
  · exact ce1ActSphere_ofLp_ce1Point false c f _ d
private lemma ce1AllParamIntCoord_inl_c_eq_zero (p : Fin 15 × Bool) (d : Fin 3) :
    (ce1AllParamIntCoord (.inl p) d).2.2.1 = 0 := by revert p d; decide
private lemma ce1AllParamIntCoord_inr_c_zero_iff (c : Fin 3) (f : Bool) (k : Fin 10) (s : Bool)
    (d : Fin 3) :
    (ce1AllParamIntCoord (.inr (c, f, k, s)) d).2.2.1 = 0 ↔ d = ce1InvCyc c 2 := by
  fin_cases c <;> cases f <;> revert k s d <;> decide
private lemma ce1AllParamIntCoord_inr_sum_c_zero_iff (c : Fin 3) (f : Bool) (k : Fin 10)
    (s : Bool) :
    (ce1AllParamIntCoord (.inr (c, f, k, s)) (ce1InvCyc c 0)).2.2.1 +
      (ce1AllParamIntCoord (.inr (c, f, k, s)) (ce1InvCyc c 1)).2.2.1 = 0 ↔ f = false := by
  fin_cases c <;> cases f <;> revert k s <;> decide
private lemma ce1AllParamPoint_injective : Function.Injective ce1AllParamPoint := by
  have hne02 : ∀ c : Fin 3, ce1InvCyc c 0 ≠ ce1InvCyc c 2 := by decide
  have hinj_inv2 : ∀ c₁ c₂ : Fin 3, ce1InvCyc c₁ 2 = ce1InvCyc c₂ 2 → c₁ = c₂ := by decide
  intro x₁ x₂ h
  have hc : ∀ d : Fin 3, ce1AllParamIntCoord x₁ d = ce1AllParamIntCoord x₂ d := fun d ↦
    ce1HalfEval_injective (by rw [← ce1AllParamPoint_ofLp, ← ce1AllParamPoint_ofLp, h])
  rcases x₁ with ⟨i₁, b₁⟩ | ⟨c₁, f₁, k₁, s₁⟩ <;> rcases x₂ with ⟨i₂, b₂⟩ | ⟨c₂, f₂, k₂, s₂⟩
  · have hinj := ce1Point_injective h
    have hi : i₁ = i₂ := Fin.ext (by
      have := congrArg (fun q : Fin 25 × Bool ↦ q.1.1) hinj; simpa using this)
    have hb : b₁ = b₂ := congrArg Prod.snd hinj; subst hi hb; rfl
  · exact absurd ((ce1AllParamIntCoord_inr_c_zero_iff c₂ f₂ k₂ s₂ (ce1InvCyc c₂ 0)).mp
      (by rw [← hc, ce1AllParamIntCoord_inl_c_eq_zero])) (hne02 c₂)
  · exact absurd ((ce1AllParamIntCoord_inr_c_zero_iff c₁ f₁ k₁ s₁ (ce1InvCyc c₁ 0)).mp
      (by rw [hc, ce1AllParamIntCoord_inl_c_eq_zero])) (hne02 c₁)
  · have hc_eq : c₁ = c₂ := hinj_inv2 c₁ c₂ <|
      (ce1AllParamIntCoord_inr_c_zero_iff c₂ f₂ k₂ s₂ (ce1InvCyc c₁ 2)).mp
        (by rw [← hc]; exact (ce1AllParamIntCoord_inr_c_zero_iff c₁ f₁ k₁ s₁ _).mpr rfl)
    subst hc_eq
    have hf_eq : f₁ = f₂ := by
      have h1 := ce1AllParamIntCoord_inr_sum_c_zero_iff c₁ f₁ k₁ s₁
      rw [hc (ce1InvCyc c₁ 0), hc (ce1InvCyc c₁ 1)] at h1
      have hff := h1.symm.trans (ce1AllParamIntCoord_inr_sum_c_zero_iff c₁ f₂ k₂ s₂)
      cases f₁ <;> cases f₂ <;> simp at hff ⊢
    subst hf_eq
    have hinj := ce1Point_injective <| (ce1Point_eq_iff_intCoord _ _).mpr fun d ↦ by
      simpa [ce1AllParamIntCoord, ce1ActIntVec_inv] using
        congrArg (fun v ↦ ce1ActIntVec true c₁ f₁ v d) (funext hc)
    have hk : k₁ = k₂ := Fin.ext (by
      have := congrArg (fun q : Fin 25 × Bool ↦ q.1.1) hinj; dsimp at this; omega)
    have hs : s₁ = s₂ := congrArg Prod.snd hinj; subst hk hs; rfl
private lemma ce1AllCirclesExpansionSet_eq_range :
    ce1AllCirclesExpansionSet = Set.range ce1AllParamPoint := by
  apply Set.Subset.antisymm
  · rintro x (hx | ⟨p, hp, q, hq, hang, hx_inter⟩)
    · rw [icosidodecahedronSet_eq_range_ce1Point_castLE] at hx
      rcases hx with ⟨u, rfl⟩; exact ⟨.inl u, rfl⟩
    · rw [icosidodecahedronSet_eq_range_ce1Point_castLE] at hp hq
      rcases hp with ⟨u, rfl⟩; rcases hq with ⟨v, rfl⟩
      have hin := (angle_sphere2_eq_two_pi_div_five_iff _ _).mp hang
      obtain ⟨c, f, a, b, ha, hb⟩ := icosPair_two_pi_div_five_maps_to_decCircle u v
        ((inner_ce1Point_eq_cos_two_pi_div_five_iff _ _).mp hin)
      have hp' : ce1ActSphere true c f (ce1Point (Fin.castLE (by decide) u.1, u.2)) =
          ce1Point (ce1DecPointIdx a) := Subtype.ext (by
        ext d; rw [ce1ActSphere_ofLp_ce1Point, ce1Point_ofLp_eq_ce1HalfEval, ha d])
      have hq' : ce1ActSphere true c f (ce1Point (Fin.castLE (by decide) v.1, v.2)) =
          ce1Point (ce1DecPointIdx b) := Subtype.ext (by
        ext d; rw [ce1ActSphere_ofLp_ce1Point, ce1Point_ofLp_eq_ce1HalfEval, hb d])
      have hx'_mem : ce1ActSphere true c f x ∈ counterexample1Set := by
        rw [counterexample1Set_eq_singleCircleExpansion]
        refine Or.inr ⟨_, mem_icosDecagonalCircle_iff_exists_decIdx.mpr ⟨a, rfl⟩,
          _, mem_icosDecagonalCircle_iff_exists_decIdx.mpr ⟨b, rfl⟩, ?_, ?_⟩
        · rw [angle_sphere2_eq_two_pi_div_five_iff, ← hp', ← hq']
          exact (inner_ce1ActEuclid true c f _ _).trans hin
        · rw [← hp', ← hq']
          exact ⟨(inner_ce1ActEuclid true c f _ _).trans hx_inter.1,
            (inner_ce1ActEuclid true c f _ _).trans hx_inter.2⟩
      rcases hx'_mem with ⟨⟨i, s⟩, hxi⟩
      rw [show x = ce1ActSphere false c f (ce1Point (i, s)) by rw [hxi, ce1ActSphere_inv]]
      by_cases hi : i.1 < 15
      · have hicos : ce1ActSphere false c f (ce1Point (i, s)) ∈ icosidodecahedronSet := by
          apply ce1ActSphere_mem_icosidodecahedronSet c f
          rw [icosidodecahedronSet_eq_range_ce1Point_castLE]; exact ⟨(⟨i.1, hi⟩, s), rfl⟩
        rw [icosidodecahedronSet_eq_range_ce1Point_castLE] at hicos
        rcases hicos with ⟨w, hw⟩; exact ⟨.inl w, hw⟩
      · let k : Fin 10 := ⟨i.1 - 15, by omega⟩
        have hik : (⟨15 + k.1, by omega⟩ : Fin 25) = i := Fin.ext (by dsimp [k]; omega)
        exact ⟨.inr (c, f, k, s), by simp [ce1AllParamPoint, hik]⟩
  · rintro _ ⟨u | ⟨c, f, k, s⟩, rfl⟩
    · left; rw [icosidodecahedronSet_eq_range_ce1Point_castLE]; exact ⟨u, rfl⟩
    · right; have hsp := ce1NewPoint_source_spec k s
      let u : Fin 5 × Bool := ((ce1NewOrbitSourcePair k).1.1, xor s (ce1NewOrbitSourcePair k).1.2)
      let v : Fin 5 × Bool := ((ce1NewOrbitSourcePair k).2.1, xor s (ce1NewOrbitSourcePair k).2.2)
      refine ⟨_, ce1ActSphere_mem_icosidodecahedronSet c f
          (mem_icosDecagonalCircle_iff_exists_decIdx.mpr ⟨u, rfl⟩).1,
        _, ce1ActSphere_mem_icosidodecahedronSet c f
          (mem_icosDecagonalCircle_iff_exists_decIdx.mpr ⟨v, rfl⟩).1, ?_, ?_⟩
      · rw [angle_sphere2_eq_two_pi_div_five_iff]
        exact (inner_ce1ActEuclid false c f _ _).trans
          ((inner_ce1Point_eq_cos_two_pi_div_five_iff _ _).mpr hsp.1)
      · exact ⟨(inner_ce1ActEuclid false c f _ _).trans
            ((inner_ce1Point_eq_neg_half_iff _ _).mpr hsp.2.1),
          (inner_ce1ActEuclid false c f _ _).trans
            ((inner_ce1Point_eq_neg_half_iff _ _).mpr hsp.2.2)⟩

/-- **All-pairs small-circle expansion cardinality**: intersecting `smallCircleNegHalf p` and
`smallCircleNegHalf q` across all pairs `p, q ∈ icosidodecahedronSet` at angular distance
$2\pi / 5$ produces `150` points (`30` vertices of `icosidodecahedronSet` plus `120` small-circle
intersection points across all six decagonal great circles). -/
theorem ncard_ce1AllCirclesExpansionSet : ce1AllCirclesExpansionSet.ncard = 150 := by
  rw [ce1AllCirclesExpansionSet_eq_range, Set.ncard_range_of_injective ce1AllParamPoint_injective,
    Nat.card_eq_fintype_card, Fintype.card_sum]
  simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- The all-pairs small-circle expansion of `icosidodecahedronSet` does not have size `50`. -/
theorem ce1AllCirclesExpansionSet_ncard_ne_fifty : ce1AllCirclesExpansionSet.ncard ≠ 50 := by
  rw [ncard_ce1AllCirclesExpansionSet]; decide
end Papers.arxiv_2603_23328
