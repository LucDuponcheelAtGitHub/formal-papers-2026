module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanori Nakazato, "Affine Angles via Area
   Cross Ratio and Isoptic Hyperbolas", arXiv:2603.22218, https://arxiv.org/abs/2603.22218.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2603_22218.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Area Invariance, First-Order Cayley--Klein Degeneration, and Formalization Witnesses

This module formalizes Appendix A and Appendix B of Masanori Nakazato,
*Affine Angles via Area Cross Ratio and Isoptic Hyperbolas* (`arXiv:2603.22218v2`), together
with explicit compiling witnesses for items 1–3 of `README.md` (`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_2603_22218.circlePt`, `circleChordIntersection`,
  `circleChordIntersection_on_chords`, `circle_area_invariance`: equal-arc area invariance of
  quadrilateral `BCRQ` on a circle.
* `Papers.arxiv_2603_22218.parabolaPt`, `parabolaChordIntersection`,
  `parabolaChordIntersection_on_chords`, `parabola_area_invariance`: equal-abscissa area
  invariance of quadrilateral `BCRQ` on a parabola `y = κ * x ^ 2`.
* `Papers.arxiv_2603_22218.hyperbolaPt`, `hyperbola_chord_eq`,
  `hyperbolaChordIntersection`, `hyperbola_chord_intersection_eq`,
  `prop_hyperbola_area_invariance`: geometric-progression area invariance on a rectangular
  hyperbola `x * y = κ`.
* `Papers.arxiv_2603_22218.dualCrossRatio`, `dualCrossRatio_def`, `dualCrossRatio_eq`,
  `log_dualCrossRatio_isBigO`, `tendsto_log_dualCrossRatio_div`: first-order asymptotic
  expansion `O(t^3)` and degenerate limit `m₁ - m₂` of the Cayley--Klein angle.
* `Papers.arxiv_2603_22218.erratum_two_branches_example`,
  `Papers.arxiv_2603_22218.erratum_parallel_segment_example`,
  `Papers.arxiv_2603_22218.erratum_central_inversion_example`:
  explicit witnesses for items 1–3 of `README.md` (`## Formalization Notes`).
* `Papers.arxiv_2603_22218.appendix_nonvacuity`: unconditional non-vacuity witness for the
  Appendix A area-invariance and Appendix B asymptotic theorems.

## Source correspondence

Citing `affine-angles-acr.tex` (`arXiv:2603.22218v2`):

* Appendix A, Propositions 10–12 (`affine-angles-acr.tex:1967-2154`):
  `circleChordIntersection_on_chords`, `circle_area_invariance`,
  `parabolaChordIntersection_on_chords`, `parabola_area_invariance`,
  `hyperbola_chord_eq`, `hyperbola_chord_intersection_eq`, `prop_hyperbola_area_invariance`.
* Appendix B, Lemma 6 & Limit (`affine-angles-acr.tex:2180-2242`):
  `dualCrossRatio`, `dualCrossRatio_eq`, `log_dualCrossRatio_isBigO`,
  `tendsto_log_dualCrossRatio_div`.

## Formalization notes

See `README.md` (`## Formalization Notes`, items 1–3) for the statement clarifications
corresponding to `erratum_two_branches_example`, `erratum_parallel_segment_example`,
and `erratum_central_inversion_example`.
-/

public section

namespace Papers.arxiv_2603_22218

open scoped LinearAlgebra.Projectivization

noncomputable section

/-! ### Appendix A: Area Invariance under Equal Spacing and Geometric Progression -/

/-- Point `r • (cos t, sin t)` on the circle of radius `r`. -/
def circlePt (r t : ℝ) : Plane :=
  mkPt (r * Real.cos t) (r * Real.sin t)

/-- Intersection of chords `(t₁, t₂)` and `(t₃, t₄)` on the circle of radius `r`. -/
def circleChordIntersection (r t₁ t₂ t₃ t₄ : ℝ) : Plane :=
  let m₁ := (t₁ + t₂) / 2
  let d₁ := (t₁ - t₂) / 2
  let m₂ := (t₃ + t₄) / 2
  let d₂ := (t₃ - t₄) / 2
  let s := Real.sin (m₂ - m₁)
  mkPt (r * (Real.cos d₁ * Real.sin m₂ - Real.sin m₁ * Real.cos d₂) / s)
    (r * (Real.cos m₁ * Real.cos d₂ - Real.cos d₁ * Real.cos m₂) / s)

/-- Verification that `circleChordIntersection` lies on both chords `L(t₁, t₂)` and
`L(t₃, t₄)`. -/
theorem circleChordIntersection_on_chords {r t₁ t₂ t₃ t₄ : ℝ}
    (hs : Real.sin ((t₃ + t₄) / 2 - (t₁ + t₂) / 2) ≠ 0) :
    let Z := circleChordIntersection r t₁ t₂ t₃ t₄
    let m₁ := (t₁ + t₂) / 2
    let d₁ := (t₁ - t₂) / 2
    let m₂ := (t₃ + t₄) / 2
    let d₂ := (t₃ - t₄) / 2
    Real.cos m₁ * Z 0 + Real.sin m₁ * Z 1 = r * Real.cos d₁ ∧
      Real.cos m₂ * Z 0 + Real.sin m₂ * Z 1 = r * Real.cos d₂ := by
  intro Z m₁ d₁ m₂ d₂
  dsimp [Z, circleChordIntersection]
  simp only [mkPt_zero, mkPt_one]
  have hs' : Real.sin (m₂ - m₁) ≠ 0 := hs
  have h1 :
      Real.cos m₁ *
          (r * (Real.cos d₁ * Real.sin m₂ - Real.sin m₁ * Real.cos d₂) / Real.sin (m₂ - m₁)) +
        Real.sin m₁ *
          (r * (Real.cos m₁ * Real.cos d₂ - Real.cos d₁ * Real.cos m₂) / Real.sin (m₂ - m₁)) =
        r * Real.cos d₁ := by
    field_simp [hs']
    rw [Real.sin_sub m₂ m₁]
    ring
  have h2 :
      Real.cos m₂ *
          (r * (Real.cos d₁ * Real.sin m₂ - Real.sin m₁ * Real.cos d₂) / Real.sin (m₂ - m₁)) +
        Real.sin m₂ *
          (r * (Real.cos m₁ * Real.cos d₂ - Real.cos d₁ * Real.cos m₂) / Real.sin (m₂ - m₁)) =
        r * Real.cos d₂ := by
    field_simp [hs']
    rw [Real.sin_sub m₂ m₁]
    ring
  exact ⟨h1, h2⟩

/-- Appendix A (Circle Proposition): for four equally spaced points `A, B, C, D` with angular step
`δ` on a circle of radius `r`, and any point `P` at angle `α + φ` with non-parallel chords
`Q = AC ∩ PB` and `R = BD ∩ PC`, the signed and unsigned areas of quadrilateral `BCRQ` are
independent of `φ`. -/
theorem circle_area_invariance (r α δ φ : ℝ)
    (hu : Real.sin ((φ - δ) / 2) ≠ 0) (hv : Real.sin ((φ - 2 * δ) / 2) ≠ 0) :
    let B := circlePt r (α + δ)
    let C := circlePt r (α + 2 * δ)
    let Q := circleChordIntersection r α (α + 2 * δ) (α + φ) (α + δ)
    let R := circleChordIntersection r (α + δ) (α + 3 * δ) (α + φ) (α + 2 * δ)
    signedArea B C R + signedArea B R Q = 2 * r ^ 2 * Real.sin (δ / 2) ^ 2 * Real.sin δ ∧
      |signedArea B C R + signedArea B R Q| =
        2 * r ^ 2 * Real.sin (δ / 2) ^ 2 * |Real.sin δ| := by
  intro B C Q R
  set u := (φ - δ) / 2
  set v := (φ - 2 * δ) / 2
  set m₁ := α + δ
  set m₂ := α + 2 * δ
  have hQ_coords :
      Q 0 = r * (Real.cos δ * Real.sin (m₁ + u) - Real.sin m₁ * Real.cos u) / Real.sin u ∧
        Q 1 = r * (Real.cos m₁ * Real.cos u - Real.cos δ * Real.cos (m₁ + u)) / Real.sin u := by
    have hm1 : (α + (α + 2 * δ)) / 2 = m₁ := by dsimp [m₁]; ring
    have hd1 : (α - (α + 2 * δ)) / 2 = -δ := by ring
    have hm2 : (α + φ + (α + δ)) / 2 = m₁ + u := by dsimp [m₁, u]; ring
    have hd2 : (α + φ - (α + δ)) / 2 = u := by dsimp [u]; ring
    have hdiff : m₁ + u - m₁ = u := add_sub_cancel_left m₁ u
    dsimp [Q, circleChordIntersection]
    rw [hm1, hd1, hm2, hd2, hdiff, Real.cos_neg]
    simp only [mkPt_zero, mkPt_one, true_and]
  have hR_coords :
      R 0 = r * (Real.cos δ * Real.sin (m₂ + v) - Real.sin m₂ * Real.cos v) / Real.sin v ∧
        R 1 = r * (Real.cos m₂ * Real.cos v - Real.cos δ * Real.cos (m₂ + v)) / Real.sin v := by
    have hm1 : (α + δ + (α + 3 * δ)) / 2 = m₂ := by dsimp [m₂]; ring
    have hd1 : (α + δ - (α + 3 * δ)) / 2 = -δ := by ring
    have hm2 : (α + φ + (α + 2 * δ)) / 2 = m₂ + v := by dsimp [m₂, v]; ring
    have hd2 : (α + φ - (α + 2 * δ)) / 2 = v := by dsimp [v]; ring
    have hdiff : m₂ + v - m₂ = v := add_sub_cancel_left m₂ v
    dsimp [R, circleChordIntersection]
    rw [hm1, hd1, hm2, hd2, hdiff, Real.cos_neg]
    simp only [mkPt_zero, mkPt_one, true_and]
  set lamQ := Real.sin δ + (Real.cos δ - 1) * Real.cos u / Real.sin u
  set lamR := -Real.sin δ + (Real.cos δ - 1) * Real.cos v / Real.sin v
  have hCQ :
      C 0 - Q 0 = lamQ * (-r * Real.sin m₁) ∧ C 1 - Q 1 = lamQ * (r * Real.cos m₁) := by
    have hC0 : C 0 = r * Real.cos (m₁ + δ) := by
      dsimp [C, circlePt, m₁]; simp only [mkPt_zero]; congr 2; ring
    have hC1 : C 1 = r * Real.sin (m₁ + δ) := by
      dsimp [C, circlePt, m₁]; simp only [mkPt_one]; congr 2; ring
    rw [hC0, hC1, hQ_coords.1, hQ_coords.2, Real.cos_add m₁ δ, Real.sin_add m₁ δ,
      Real.sin_add m₁ u, Real.cos_add m₁ u]
    dsimp [lamQ]
    refine ⟨?_, ?_⟩
    · field_simp [hu]
      ring
    · field_simp [hu]
      ring
  have hBR :
      B 0 - R 0 = lamR * (-r * Real.sin m₂) ∧ B 1 - R 1 = lamR * (r * Real.cos m₂) := by
    have hB0 : B 0 = r * Real.cos (m₂ - δ) := by
      dsimp [B, circlePt, m₂]; simp only [mkPt_zero]; congr 2; ring
    have hB1 : B 1 = r * Real.sin (m₂ - δ) := by
      dsimp [B, circlePt, m₂]; simp only [mkPt_one]; congr 2; ring
    rw [hB0, hB1, hR_coords.1, hR_coords.2, Real.cos_sub m₂ δ, Real.sin_sub m₂ δ,
      Real.sin_add m₂ v, Real.cos_add m₂ v]
    dsimp [lamR]
    refine ⟨?_, ?_⟩
    · field_simp [hv]
      ring
    · field_simp [hv]
      ring
  have harea_det :
      signedArea B C R + signedArea B R Q =
        (1 / 2 : ℝ) * ((Q 0 - C 0) * (B 1 - R 1) - (Q 1 - C 1) * (B 0 - R 0)) := by
    rw [signedArea_eq, signedArea_eq]
    ring
  have hdet_m :
      (-r * Real.sin m₁) * (r * Real.cos m₂) - (r * Real.cos m₁) * (-r * Real.sin m₂) =
        r ^ 2 * Real.sin δ := by
    have hm_diff : m₂ - m₁ = δ := by dsimp [m₁, m₂]; ring
    calc
      (-r * Real.sin m₁) * (r * Real.cos m₂) - (r * Real.cos m₁) * (-r * Real.sin m₂)
          = r ^ 2 * (Real.sin m₂ * Real.cos m₁ - Real.cos m₂ * Real.sin m₁) := by ring
      _ = r ^ 2 * Real.sin (m₂ - m₁) := by rw [← Real.sin_sub]
      _ = r ^ 2 * Real.sin δ := by rw [hm_diff]
  have hδ2 : 2 * (δ / 2) = δ := by ring
  have hsinδ : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
    conv_lhs => rw [← hδ2, Real.sin_two_mul]
  have hcosδ : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
    conv_lhs => rw [← hδ2, Real.cos_two_mul']
    linear_combination Real.sin_sq_add_cos_sq (δ / 2)
  have h_neg_lamQ : -lamQ = -2 * Real.sin (δ / 2) * Real.sin v / Real.sin u := by
    have hv_eq : v = u - δ / 2 := by dsimp [u, v]; ring
    dsimp [lamQ]
    rw [hsinδ, hcosδ, hv_eq, Real.sin_sub]
    field_simp [hu]
    ring
  have h_lamR : lamR = -2 * Real.sin (δ / 2) * Real.sin u / Real.sin v := by
    have hu_eq : u = v + δ / 2 := by dsimp [u, v]; ring
    dsimp [lamR]
    rw [hsinδ, hcosδ, hu_eq, Real.sin_add]
    field_simp [hv]
    ring
  have hQ0 : Q 0 - C 0 = (-lamQ) * (-r * Real.sin m₁) := by linarith [hCQ.1]
  have hQ1 : Q 1 - C 1 = (-lamQ) * (r * Real.cos m₁) := by linarith [hCQ.2]
  have hsigned :
      signedArea B C R + signedArea B R Q = 2 * r ^ 2 * Real.sin (δ / 2) ^ 2 * Real.sin δ := by
    rw [harea_det, hQ0, hQ1, hBR.1, hBR.2]
    have hfactor :
        (-lamQ) * (-r * Real.sin m₁) * (lamR * (r * Real.cos m₂)) -
          (-lamQ) * (r * Real.cos m₁) * (lamR * (-r * Real.sin m₂)) =
        ((-lamQ) * lamR) *
          ((-r * Real.sin m₁) * (r * Real.cos m₂) - (r * Real.cos m₁) * (-r * Real.sin m₂)) := by
      ring
    rw [hfactor, hdet_m, h_neg_lamQ, h_lamR]
    field_simp [hu, hv]
  refine ⟨hsigned, ?_⟩
  rw [hsigned, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_sq, abs_sq]

/-- Point `(x, κ * x ^ 2)` on the parabola `y = κ * x ^ 2`. -/
def parabolaPt (κ x : ℝ) : Plane :=
  mkPt x (κ * x ^ 2)

/-- Intersection of chords `(x₁, x₂)` and `(x₃, x₄)` on the parabola `y = κ * x ^ 2`. -/
def parabolaChordIntersection (κ x₁ x₂ x₃ x₄ : ℝ) : Plane :=
  let xZ := (x₁ * x₂ - x₃ * x₄) / ((x₁ + x₂) - (x₃ + x₄))
  mkPt xZ (κ * (x₁ + x₂) * xZ - κ * x₁ * x₂)

/-- Verification that `parabolaChordIntersection` lies on both chords `L(x₁, x₂)` and
`L(x₃, x₄)` on the parabola `y = κ * x ^ 2`. -/
theorem parabolaChordIntersection_on_chords {κ x₁ x₂ x₃ x₄ : ℝ}
    (hden : x₁ + x₂ ≠ x₃ + x₄) :
    let Z := parabolaChordIntersection κ x₁ x₂ x₃ x₄
    Z 1 - κ * x₁ ^ 2 = κ * (x₁ + x₂) * (Z 0 - x₁) ∧
      Z 1 - κ * x₃ ^ 2 = κ * (x₃ + x₄) * (Z 0 - x₃) := by
  intro Z
  have hd : (x₁ + x₂) - (x₃ + x₄) ≠ 0 := sub_ne_zero.mpr hden
  dsimp [Z, parabolaChordIntersection]
  simp only [mkPt_zero, mkPt_one]
  refine ⟨by ring, ?_⟩
  field_simp [hd]
  ring

/-- Appendix A (Parabola Proposition): for four points `A, B, C, D` with equally spaced
abscissae `a, a + h, a + 2h, a + 3h` on `y = κ * x ^ 2` (`h ≠ 0`) and `P` at `p`
(`p ≠ a + h`, `p ≠ a + 2 * h`), the area `|signedArea B C R + signedArea B R Q|` equals
`|κ| * |h| ^ 3`, independent of `p`. -/
theorem parabola_area_invariance (κ : ℝ) {h : ℝ} (hh : h ≠ 0) (a p : ℝ)
    (hpB : p ≠ a + h) (hpC : p ≠ a + 2 * h) :
    let B := parabolaPt κ (a + h)
    let C := parabolaPt κ (a + 2 * h)
    let Q := parabolaChordIntersection κ a (a + 2 * h) p (a + h)
    let R := parabolaChordIntersection κ (a + h) (a + 3 * h) p (a + 2 * h)
    signedArea B C R + signedArea B R Q = κ * h ^ 3 ∧
      |signedArea B C R + signedArea B R Q| = |κ| * |h| ^ 3 := by
  intro B C Q R
  have hdQ : a + h - p ≠ 0 := sub_ne_zero.mpr hpB.symm
  have hdR : a + 2 * h - p ≠ 0 := sub_ne_zero.mpr hpC.symm
  have hdR' : a + h * 2 - p ≠ 0 := by intro h0; apply hdR; linarith
  have hdenQ : a + (a + 2 * h) - (p + (a + h)) = a + h - p := by ring
  have hdenR : a + h + (a + 3 * h) - (p + (a + 2 * h)) = a + 2 * h - p := by ring
  have hQC0 : Q 0 - C 0 = -h * (a + 2 * h - p) / (a + h - p) := by
    dsimp [Q, C, parabolaPt, parabolaChordIntersection]
    simp only [mkPt_zero]
    rw [hdenQ]
    field_simp [hdQ]
    ring
  have hBR0 : B 0 - R 0 = -h * (a + h - p) / (a + 2 * h - p) := by
    dsimp [B, R, parabolaPt, parabolaChordIntersection]
    simp only [mkPt_zero]
    rw [hdenR]
    field_simp [hdR, hdR']
    ring
  have hQC1 : Q 1 - C 1 = κ * (2 * a + 2 * h) * (Q 0 - C 0) := by
    dsimp [Q, C, parabolaPt, parabolaChordIntersection]
    simp only [mkPt_zero, mkPt_one]
    ring
  have hBR1 : B 1 - R 1 = κ * (2 * a + 4 * h) * (B 0 - R 0) := by
    dsimp [B, R, parabolaPt, parabolaChordIntersection]
    simp only [mkPt_zero, mkPt_one]
    rw [hdenR]
    field_simp [hdR, hdR']
    ring
  have harea :
      signedArea B C R + signedArea B R Q =
        (1 / 2 : ℝ) * ((Q 0 - C 0) * (B 1 - R 1) - (Q 1 - C 1) * (B 0 - R 0)) := by
    rw [signedArea_eq, signedArea_eq]
    ring
  have hsigned : signedArea B C R + signedArea B R Q = κ * h ^ 3 := by
    rw [harea, hQC1, hBR1, hQC0, hBR0]
    field_simp [hdQ, hdR]
    ring
  refine ⟨hsigned, ?_⟩
  rw [hsigned, abs_mul, abs_pow]

/-- Point `(t, κ / t)` on the rectangular hyperbola `x * y = κ`. -/
def hyperbolaPt (κ t : ℝ) : Plane :=
  mkPt t (κ / t)

/-- Appendix A, Lemma 1 (Equation of a chord on `x * y = κ`): for distinct nonzero parameters
`t₁ ≠ t₂`, a point `Z` is collinear with `hyperbolaPt κ t₁` and `hyperbolaPt κ t₂` if and only if
`Z 1 = κ * ((t₁ + t₂) - Z 0) / (t₁ * t₂)`. -/
theorem hyperbola_chord_eq (κ : ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht : t₁ ≠ t₂) (Z : Plane) :
    Projectivization.detFinTwo (hyperbolaPt κ t₂ - hyperbolaPt κ t₁)
        (Z - hyperbolaPt κ t₁) = 0 ↔
      Z 1 = κ * ((t₁ + t₂) - Z 0) / (t₁ * t₂) := by
  rw [Projectivization.detFinTwo_def]
  dsimp [hyperbolaPt]
  simp only [mkPt_zero, mkPt_one]
  have hsub : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr ht.symm
  constructor
  · intro hdet
    field_simp [ht₁, ht₂] at hdet ⊢
    have hfac : (t₂ - t₁) * (t₁ * t₂ * Z 1 - κ * (t₁ + t₂ - Z 0)) = 0 := by
      linarith [hdet]
    have hzero : t₁ * t₂ * Z 1 - κ * (t₁ + t₂ - Z 0) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hsub
    linarith
  · intro hZ1
    rw [hZ1]
    field_simp [ht₁, ht₂]
    ring

/-- Intersection of two chords `L(t₁, t₂)` and `L(t₃, t₄)` on `x * y = κ`. -/
def hyperbolaChordIntersection (κ t₁ t₂ t₃ t₄ : ℝ) : Plane :=
  let xZ := ((t₃ + t₄) * (t₁ * t₂) - (t₁ + t₂) * (t₃ * t₄)) / (t₁ * t₂ - t₃ * t₄)
  mkPt xZ (κ * ((t₁ + t₂) - xZ) / (t₁ * t₂))

/-- Appendix A, Lemma 2 (Intersection of two chords on `x * y = κ`): when `t₁ * t₂ ≠ t₃ * t₄`,
`Z = hyperbolaChordIntersection κ t₁ t₂ t₃ t₄` satisfies both chord equations. -/
theorem hyperbola_chord_intersection_eq {κ t₁ t₂ t₃ t₄ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0)
    (ht₃ : t₃ ≠ 0) (ht₄ : t₄ ≠ 0) (hden : t₁ * t₂ ≠ t₃ * t₄) :
    let Z := hyperbolaChordIntersection κ t₁ t₂ t₃ t₄
    Z 0 = ((t₃ + t₄) * (t₁ * t₂) - (t₁ + t₂) * (t₃ * t₄)) / (t₁ * t₂ - t₃ * t₄) ∧
      Z 1 = κ * ((t₁ + t₂) - Z 0) / (t₁ * t₂) ∧
      Z 1 = κ * ((t₃ + t₄) - Z 0) / (t₃ * t₄) := by
  intro Z
  have hd : t₁ * t₂ - t₃ * t₄ ≠ 0 := sub_ne_zero.mpr hden
  dsimp [Z, hyperbolaChordIntersection]
  simp only [mkPt_zero, mkPt_one, true_and]
  field_simp [ht₁, ht₂, ht₃, ht₄, hd]
  ring

/-- Appendix A (Proposition 12, `affine-angles-acr.tex:2017-2032`): for four points `A, B, C, D` in
geometric progression `a, a * r, a * r ^ 2, a * r ^ 3` (`a > 0`, `r > 0`, `r ≠ 1`) on
`x * y = κ` (`κ ≠ 0`), and `P = (p, κ / p)` (`p > 0`, `p ≠ a * r`, `p ≠ a * r ^ 2`), the area of
quadrilateral `BCRQ` is `|κ| * ((r + 1) * |r - 1| ^ 3 / (2 * r ^ 2))`, independent of `p`. -/
theorem prop_hyperbola_area_invariance {κ a r p : ℝ} (hκ : κ ≠ 0) (ha : 0 < a) (hr : 0 < r)
    (hr1 : r ≠ 1) (hp : 0 < p) (hpB : p ≠ a * r) (hpC : p ≠ a * r ^ 2) :
    let B := hyperbolaPt κ (a * r)
    let C := hyperbolaPt κ (a * r ^ 2)
    let Q := hyperbolaChordIntersection κ a (a * r ^ 2) p (a * r)
    let R := hyperbolaChordIntersection κ (a * r) (a * r ^ 3) p (a * r ^ 2)
    signedArea B C R + signedArea B R Q = κ * ((r + 1) * (r - 1) ^ 3 / (2 * r ^ 2)) ∧
      |signedArea B C R + signedArea B R Q| =
        |κ| * ((r + 1) * |r - 1| ^ 3 / (2 * r ^ 2)) := by
  intro B C Q R
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hdQ1 : a * r - p ≠ 0 := sub_ne_zero.mpr hpB.symm
  have hdR1 : a * r ^ 2 - p ≠ 0 := sub_ne_zero.mpr hpC.symm
  have hdenQ : a * (a * r ^ 2) - p * (a * r) = a * r * (a * r - p) := by ring
  have hdenR : a * r * (a * r ^ 3) - p * (a * r ^ 2) = a * r ^ 2 * (a * r ^ 2 - p) := by ring
  have hdQ_full : a * r * (a * r - p) ≠ 0 := mul_ne_zero (mul_ne_zero ha_ne hr_ne) hdQ1
  have hdR_full : a * r ^ 2 * (a * r ^ 2 - p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha_ne (pow_ne_zero 2 hr_ne)) hdR1
  have hQC0 : Q 0 - C 0 = -a * (a * r ^ 2 - p) * (r - 1) / (a * r - p) := by
    dsimp [Q, C, hyperbolaPt, hyperbolaChordIntersection]
    simp only [mkPt_zero]
    rw [hdenQ]
    field_simp [hdQ_full, hdQ1]
    ring
  have hBR0 : B 0 - R 0 = a * r ^ 2 * (p - a * r) * (r - 1) / (a * r ^ 2 - p) := by
    dsimp [B, R, hyperbolaPt, hyperbolaChordIntersection]
    simp only [mkPt_zero]
    rw [hdenR]
    field_simp [hdR_full, hdR1]
    ring
  have hQC1 : Q 1 - C 1 = (-κ / (a ^ 2 * r ^ 2)) * (Q 0 - C 0) := by
    dsimp [Q, C, hyperbolaPt, hyperbolaChordIntersection]
    simp only [mkPt_zero, mkPt_one]
    field_simp [ha_ne, hr_ne]
    ring
  have hBR1 : B 1 - R 1 = (-κ / (a ^ 2 * r ^ 4)) * (B 0 - R 0) := by
    dsimp [B, R, hyperbolaPt, hyperbolaChordIntersection]
    simp only [mkPt_zero, mkPt_one]
    field_simp [ha_ne, hr_ne]
    ring
  have harea :
      signedArea B C R + signedArea B R Q =
        (1 / 2 : ℝ) * ((Q 0 - C 0) * (B 1 - R 1) - (Q 1 - C 1) * (B 0 - R 0)) := by
    rw [signedArea_eq, signedArea_eq]
    ring
  have hsigned :
      signedArea B C R + signedArea B R Q = κ * ((r + 1) * (r - 1) ^ 3 / (2 * r ^ 2)) := by
    rw [harea, hQC1, hBR1, hQC0, hBR0]
    field_simp [ha_ne, hr_ne, hdQ1, hdR1]
    ring
  refine ⟨hsigned, ?_⟩
  rw [hsigned, abs_mul, abs_div, abs_mul, abs_pow,
    abs_of_pos (by linarith : 0 < r + 1), abs_of_pos (by positivity : 0 < 2 * r ^ 2)]

/-! ### Appendix B: First-Order Degenerate Limit of the Cayley--Klein Angle -/

/-- The Cayley--Klein dual cross-ratio `Cr(1 / m₁, 1 / m₂; t, -t)` for slopes `m₁, m₂` and
degeneration parameter `t`. -/
def dualCrossRatio (m₁ m₂ t : ℝ) : ℝ :=
  crossRatioReal (1 / m₁) (1 / m₂) t (-t)

/-- Defining formula for `dualCrossRatio`. -/
theorem dualCrossRatio_def (m₁ m₂ t : ℝ) :
    dualCrossRatio m₁ m₂ t = crossRatioReal (1 / m₁) (1 / m₂) t (-t) := by
  delta dualCrossRatio; rfl

/-- Rational factorization of `dualCrossRatio m₁ m₂ t`. -/
theorem dualCrossRatio_eq {m₁ m₂ t : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (h1 : 1 + m₁ * t ≠ 0) (h2 : 1 - m₂ * t ≠ 0) :
    dualCrossRatio m₁ m₂ t = ((1 - m₁ * t) * (1 + m₂ * t)) / ((1 + m₁ * t) * (1 - m₂ * t)) := by
  rw [dualCrossRatio_def, crossRatioReal_def]
  have hnum1 : 1 / m₁ - t = (1 - m₁ * t) / m₁ := by field_simp [hm₁]
  have hnum2 : 1 / m₂ - -t = (1 + m₂ * t) / m₂ := by field_simp [hm₂]; ring
  have hden1 : 1 / m₁ - -t = (1 + m₁ * t) / m₁ := by field_simp [hm₁]; ring
  have hden2 : 1 / m₂ - t = (1 - m₂ * t) / m₂ := by field_simp [hm₂]
  rw [hnum1, hnum2, hden1, hden2]
  field_simp [hm₁, hm₂, h1, h2]

private def logRemainder (u : ℝ) : ℝ :=
  Real.log (1 - u) - Real.log (1 + u) + 2 * u

private theorem logRemainder_zero : logRemainder 0 = 0 := by
  simp [logRemainder]

private theorem logRemainder_neg (u : ℝ) : logRemainder (-u) = -logRemainder u := by
  dsimp [logRemainder]
  ring_nf

private theorem hasDerivAt_logRemainder {u : ℝ} (hu1 : 1 - u ≠ 0) (hu2 : 1 + u ≠ 0) :
    HasDerivAt logRemainder (-2 * u ^ 2 / (1 - u ^ 2)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
  have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have htot := ((h1.log hu1).sub (h2.log hu2)).add h3
  have hval : -1 / (1 - u) - 1 / (1 + u) + 2 = -2 * u ^ 2 / (1 - u ^ 2) := by
    have hsq : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [hsq]
    field_simp [hu1, hu2]
    ring
  rw [hval] at htot
  exact htot

private theorem abs_logRemainder_le {u : ℝ} (hu : |u| < 1 / 2) :
    |logRemainder u| ≤ 3 * |u| ^ 3 := by
  have hnonneg : ∀ v : ℝ, 0 ≤ v → v < 1 / 2 → |logRemainder v| ≤ 3 * v ^ 3 := by
    intro v hv0 hv12
    have hconv : Convex ℝ (Set.Icc (0 : ℝ) v) := convex_Icc 0 v
    have hderiv :
        ∀ x ∈ Set.Icc (0 : ℝ) v,
          HasDerivWithinAt logRemainder (-2 * x ^ 2 / (1 - x ^ 2)) (Set.Icc (0 : ℝ) v) x := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hxv : x ≤ v := hx.2
      exact (hasDerivAt_logRemainder (by linarith) (by linarith)).hasDerivWithinAt
    have hbound :
        ∀ x ∈ Set.Icc (0 : ℝ) v, ‖-2 * x ^ 2 / (1 - x ^ 2)‖ ≤ 3 * v ^ 2 := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hxv : x ≤ v := hx.2
      have hx2_le : x ^ 2 ≤ v ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hx0, abs_of_nonneg hv0]; exact hxv)
      have hv2_lt : v ^ 2 < 1 / 4 := by nlinarith
      have hden : 3 / 4 ≤ 1 - x ^ 2 := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos two_pos, abs_sq,
        abs_of_pos (by linarith : 0 < 1 - x ^ 2)]
      calc
        2 * x ^ 2 / (1 - x ^ 2) ≤ 2 * v ^ 2 / (3 / 4) :=
          div_le_div₀ (by positivity) (by linarith) (by norm_num) hden
        _ ≤ 3 * v ^ 2 := by nlinarith
    have hmvt :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hconv
        (Set.left_mem_Icc.mpr hv0) (Set.right_mem_Icc.mpr hv0)
    rw [logRemainder_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hv0] at hmvt
    calc
      |logRemainder v| ≤ 3 * v ^ 2 * v := hmvt
      _ = 3 * v ^ 3 := by ring
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu ⊢
    exact hnonneg u hu0 hu
  · have hneg0 : 0 ≤ -u := by linarith
    have hneg12 : -u < 1 / 2 := by rwa [abs_of_neg hu0] at hu
    have h := hnonneg (-u) hneg0 hneg12
    rw [logRemainder_neg, abs_neg, ← abs_of_neg hu0] at h
    exact h

/-- Appendix B Lemma (First-order expansion): for nonzero slopes `m₁, m₂`,
`Real.log (dualCrossRatio m₁ m₂ t) = -2 * (m₁ - m₂) * t + O(t ^ 3)` as `t → 0`. -/
theorem log_dualCrossRatio_isBigO {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun t ↦ Real.log (dualCrossRatio m₁ m₂ t) - (-2 * (m₁ - m₂) * t))
      (fun t ↦ t ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  set M := max |m₁| |m₂| + 1
  have hM : 0 < M := by positivity
  set δ := 1 / (2 * M)
  have hδ : 0 < δ := by positivity
  refine ⟨3 * (|m₁| ^ 3 + |m₂| ^ 3), ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  rw [Real.dist_eq, sub_zero] at ht
  have hm₁_le : |m₁| ≤ M := le_trans (le_max_left _ _) (by linarith)
  have hm₂_le : |m₂| ≤ M := le_trans (le_max_right _ _) (by linarith)
  have hu₁ : |m₁ * t| < 1 / 2 := by
    rw [abs_mul]
    calc
      |m₁| * |t| ≤ M * |t| := mul_le_mul_of_nonneg_right hm₁_le (abs_nonneg _)
      _ < M * δ := mul_lt_mul_of_pos_left ht hM
      _ = 1 / 2 := by dsimp [δ]; field_simp [ne_of_gt hM]
  have hu₂ : |m₂ * t| < 1 / 2 := by
    rw [abs_mul]
    calc
      |m₂| * |t| ≤ M * |t| := mul_le_mul_of_nonneg_right hm₂_le (abs_nonneg _)
      _ < M * δ := mul_lt_mul_of_pos_left ht hM
      _ = 1 / 2 := by dsimp [δ]; field_simp [ne_of_gt hM]
  have ha₁ : 0 < 1 - m₁ * t := by linarith [(abs_lt.mp hu₁).2]
  have hb₁ : 0 < 1 + m₁ * t := by linarith [(abs_lt.mp hu₁).1]
  have ha₂ : 0 < 1 - m₂ * t := by linarith [(abs_lt.mp hu₂).2]
  have hb₂ : 0 < 1 + m₂ * t := by linarith [(abs_lt.mp hu₂).1]
  have hcr :
      dualCrossRatio m₁ m₂ t =
        ((1 - m₁ * t) * (1 + m₂ * t)) / ((1 + m₁ * t) * (1 - m₂ * t)) :=
    dualCrossRatio_eq hm₁ hm₂ (ne_of_gt hb₁) (ne_of_gt ha₂)
  have hlog :
      Real.log (dualCrossRatio m₁ m₂ t) =
        Real.log (1 - m₁ * t) + Real.log (1 + m₂ * t) -
          Real.log (1 + m₁ * t) - Real.log (1 - m₂ * t) := by
    rw [hcr, Real.log_div (ne_of_gt (mul_pos ha₁ hb₂)) (ne_of_gt (mul_pos hb₁ ha₂)),
      Real.log_mul (ne_of_gt ha₁) (ne_of_gt hb₂),
      Real.log_mul (ne_of_gt hb₁) (ne_of_gt ha₂)]
    ring
  have hdiff :
      Real.log (dualCrossRatio m₁ m₂ t) - (-2 * (m₁ - m₂) * t) =
        logRemainder (m₁ * t) - logRemainder (m₂ * t) := by
    rw [hlog]
    dsimp [logRemainder]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_pow]
  calc
    |logRemainder (m₁ * t) - logRemainder (m₂ * t)|
        ≤ |logRemainder (m₁ * t)| + |logRemainder (m₂ * t)| := abs_sub _ _
    _ ≤ 3 * |m₁ * t| ^ 3 + 3 * |m₂ * t| ^ 3 :=
        add_le_add (abs_logRemainder_le hu₁) (abs_logRemainder_le hu₂)
    _ = 3 * (|m₁| ^ 3 + |m₂| ^ 3) * |t| ^ 3 := by
        rw [abs_mul, abs_mul, mul_pow, mul_pow]
        ring

/-- Appendix B Limit: as `t → 0` (`t ≠ 0`), `(1 / (-2 * t)) * Real.log (dualCrossRatio m₁ m₂ t)`
converges to the difference of slopes `m₁ - m₂`. -/
theorem tendsto_log_dualCrossRatio_div {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    Filter.Tendsto (fun t ↦ (1 / (-2 * t)) * Real.log (dualCrossRatio m₁ m₂ t))
      (nhdsWithin 0 {0}ᶜ) (nhds (m₁ - m₂)) := by
  have hbigO :
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) {0}ᶜ)
        (fun t ↦ Real.log (dualCrossRatio m₁ m₂ t) - (-2 * (m₁ - m₂) * t))
        (fun t ↦ t ^ 3) :=
    (log_dualCrossRatio_isBigO hm₁ hm₂).mono nhdsWithin_le_nhds
  rw [Asymptotics.isBigO_iff] at hbigO
  rcases hbigO with ⟨C, hC⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC1 : 0 < |C| + 1 := by positivity
  set r := Real.sqrt (ε / ((|C| + 1) / 2))
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hε (by positivity))
  have hr2 : r ^ 2 = ε / ((|C| + 1) / 2) := Real.sq_sqrt (by positivity)
  have hball : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, dist t 0 < r :=
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds 0 hr)
  filter_upwards [hC, self_mem_nhdsWithin, hball] with t hCt ht0 htr
  have ht_ne : t ≠ 0 := ht0
  rw [Real.dist_eq, sub_zero] at htr
  rw [Real.dist_eq]
  have h_id :
      (1 / (-2 * t)) * Real.log (dualCrossRatio m₁ m₂ t) - (m₁ - m₂) =
        (Real.log (dualCrossRatio m₁ m₂ t) - (-2 * (m₁ - m₂) * t)) / (-2 * t) := by
    field_simp [ht_ne]
    ring
  rw [h_id, abs_div, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hCt
  have h_le1 :
      |Real.log (dualCrossRatio m₁ m₂ t) - (-2 * (m₁ - m₂) * t)| / (2 * |t|) ≤
        ((|C| + 1) / 2) * |t| ^ 2 := by
    have hC_le : C * |t| ^ 3 ≤ (|C| + 1) * |t| ^ 3 :=
      mul_le_mul_of_nonneg_right (le_trans (le_abs_self C) (by linarith)) (by positivity)
    calc
      |Real.log (dualCrossRatio m₁ m₂ t) - (-2 * (m₁ - m₂) * t)| / (2 * |t|)
          ≤ ((|C| + 1) * |t| ^ 3) / (2 * |t|) :=
            div_le_div_of_nonneg_right (le_trans hCt hC_le) (by positivity)
      _ = ((|C| + 1) / 2) * |t| ^ 2 := by
            have habs_ne : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
            field_simp [habs_ne]
  have ht2_lt : |t| ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hr])
  calc
    |Real.log (dualCrossRatio m₁ m₂ t) - (-2 * (m₁ - m₂) * t)| / (2 * |t|)
        ≤ ((|C| + 1) / 2) * |t| ^ 2 := h_le1
    _ < ((|C| + 1) / 2) * r ^ 2 := mul_lt_mul_of_pos_left ht2_lt (by positivity)
    _ = ε := by rw [hr2]; field_simp [ne_of_gt hC1]

/-! ### Compiling Witnesses for the Section 4 and Section 5 Formalization Notes -/

private theorem sinh_half_log_two :
    Real.sinh ((1 / 2 : ℝ) * Real.log 2) = 1 / (2 * Real.sqrt 2) := by
  have hlog2 : (1 / 2 : ℝ) * Real.log 2 = Real.log (Real.sqrt 2) := by
    rw [Real.log_sqrt (by norm_num)]
    ring
  rw [hlog2, Real.sinh_eq, Real.exp_log (Real.sqrt_pos.mpr (by norm_num)),
    Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  linarith

private theorem cosh_half_log_two :
    Real.cosh ((1 / 2 : ℝ) * Real.log 2) = 3 / (2 * Real.sqrt 2) := by
  have hlog2 : (1 / 2 : ℝ) * Real.log 2 = Real.log (Real.sqrt 2) := by
    rw [Real.log_sqrt (by norm_num)]
    ring
  rw [hlog2, Real.cosh_eq, Real.exp_log (Real.sqrt_pos.mpr (by norm_num)),
    Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]
  linarith

private theorem coth_half_log_two : Real.coth ((1 / 2 : ℝ) * Real.log 2) = 3 := by
  rw [Real.coth_def, cosh_half_log_two, sinh_half_log_two]
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hne]

/-- Formalization note 1 (`mthe:equal-angle-set` / `prop:isoptic-branch`): for
`θ = (1 / 2) * Real.log 2`, the two points `P_pos = (0, -3 + 2 * √2)` and
`P_neg = (0, -3 - 2 * √2)` lie on opposite branches of the isoptic hyperbola
`(y + coth θ)^2 - x^2 = 1 / sinh^2 θ` and both attain the exact same signed affine angle `θ`. -/
theorem erratum_two_branches_example :
    let θ := (1 / 2 : ℝ) * Real.log 2
    let P_pos := mkPt 0 (-3 + 2 * Real.sqrt 2)
    let P_neg := mkPt 0 (-3 - 2 * Real.sqrt 2)
    0 < P_pos 1 + 3 ∧ P_neg 1 + 3 < 0 ∧
      (P_pos 1 + Real.coth θ) ^ 2 - (P_pos 0) ^ 2 = 1 / Real.sinh θ ^ 2 ∧
      (P_neg 1 + Real.coth θ) ^ 2 - (P_neg 0) ^ 2 = 1 / Real.sinh θ ^ 2 ∧
      affineAngle RefDirections.diag P_pos (mkPt (-1) 0) (mkPt 1 0) = θ ∧
      affineAngle RefDirections.diag P_neg (mkPt (-1) 0) (mkPt 1 0) = θ := by
  intro θ P_pos P_neg
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcoth : Real.coth θ = 3 := coth_half_log_two
  have hsinh : Real.sinh θ = 1 / (2 * Real.sqrt 2) := sinh_half_log_two
  have hbranch_pos : 0 < P_pos 1 + 3 := by
    dsimp [P_pos]; simp only [mkPt_one]; linarith
  have hbranch_neg : P_neg 1 + 3 < 0 := by
    dsimp [P_neg]; simp only [mkPt_one]; linarith
  have hhyp_pos : (P_pos 1 + Real.coth θ) ^ 2 - (P_pos 0) ^ 2 = 1 / Real.sinh θ ^ 2 := by
    dsimp [P_pos]
    rw [hcoth, hsinh]
    simp only [mkPt_zero, mkPt_one]
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
    field_simp [hne]
    nlinarith
  have hhyp_neg : (P_neg 1 + Real.coth θ) ^ 2 - (P_neg 0) ^ 2 = 1 / Real.sinh θ ^ 2 := by
    dsimp [P_neg]
    rw [hcoth, hsinh]
    simp only [mkPt_zero, mkPt_one]
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
    field_simp [hne]
    nlinarith
  have hangle_pos : affineAngle RefDirections.diag P_pos (mkPt (-1) 0) (mkPt 1 0) = θ := by
    rw [affineAngle_def, canonicalSlopeRatio_def, canonicalSlopeRatio_def,
      RefDirections.diag_u, RefDirections.diag_v, Projectivization.detFinTwo_def,
      Projectivization.detFinTwo_def, Projectivization.detFinTwo_def,
      Projectivization.detFinTwo_def]
    dsimp [P_pos, θ]
    simp only [mkPt_zero, mkPt_one]
    have hden1 : (-1 - 0) * (-1) - (0 - (-3 + 2 * Real.sqrt 2)) * 1 ≠ 0 := by nlinarith
    have hden2 : (1 - 0) * (-1) - (0 - (-3 + 2 * Real.sqrt 2)) * 1 ≠ 0 := by nlinarith
    have hnum1 : (-1 - 0) * 1 - (0 - (-3 + 2 * Real.sqrt 2)) * 1 ≠ 0 := by nlinarith
    have hnum2 : (1 - 0) * 1 - (0 - (-3 + 2 * Real.sqrt 2)) * 1 ≠ 0 := by nlinarith
    have hratio :
        (((-1 - 0) * 1 - (0 - (-3 + 2 * Real.sqrt 2)) * 1) /
            ((-1 - 0) * (-1) - (0 - (-3 + 2 * Real.sqrt 2)) * 1)) /
          (((1 - 0) * 1 - (0 - (-3 + 2 * Real.sqrt 2)) * 1) /
            ((1 - 0) * (-1) - (0 - (-3 + 2 * Real.sqrt 2)) * 1)) = 2 := by
      rw [div_div_div_eq, div_eq_iff (mul_ne_zero hden1 hnum2)]
      linarith [hsq2]
    rw [hratio]
  have hangle_neg : affineAngle RefDirections.diag P_neg (mkPt (-1) 0) (mkPt 1 0) = θ := by
    rw [affineAngle_def, canonicalSlopeRatio_def, canonicalSlopeRatio_def,
      RefDirections.diag_u, RefDirections.diag_v, Projectivization.detFinTwo_def,
      Projectivization.detFinTwo_def, Projectivization.detFinTwo_def,
      Projectivization.detFinTwo_def]
    dsimp [P_neg, θ]
    simp only [mkPt_zero, mkPt_one]
    have hden1 : (-1 - 0) * (-1) - (0 - (-3 - 2 * Real.sqrt 2)) * 1 ≠ 0 := by nlinarith
    have hden2 : (1 - 0) * (-1) - (0 - (-3 - 2 * Real.sqrt 2)) * 1 ≠ 0 := by nlinarith
    have hnum1 : (-1 - 0) * 1 - (0 - (-3 - 2 * Real.sqrt 2)) * 1 ≠ 0 := by nlinarith
    have hnum2 : (1 - 0) * 1 - (0 - (-3 - 2 * Real.sqrt 2)) * 1 ≠ 0 := by nlinarith
    have hratio :
        (((-1 - 0) * 1 - (0 - (-3 - 2 * Real.sqrt 2)) * 1) /
            ((-1 - 0) * (-1) - (0 - (-3 - 2 * Real.sqrt 2)) * 1)) /
          (((1 - 0) * 1 - (0 - (-3 - 2 * Real.sqrt 2)) * 1) /
            ((1 - 0) * (-1) - (0 - (-3 - 2 * Real.sqrt 2)) * 1)) = 2 := by
      rw [div_div_div_eq, div_eq_iff (mul_ne_zero hden1 hnum2)]
      linarith [hsq2]
    rw [hratio]
  exact ⟨hbranch_pos, hbranch_neg, hhyp_pos, hhyp_neg, hangle_pos, hangle_neg⟩

/-- Formalization note 2 (`mthe:equal-angle-set` when `AB` is parallel to `u`): for `A = (0, 0)`,
`B = (1, 0)`, `RefDirections.std`, and `θ = (1 / 2) * Real.log 2`, on the admissible domain
`SameComponent RefDirections.std (A - P) (B - P)` (`q ≠ 0`, `p ≠ 0`, `p ≠ 1`), the locus of
points `P = (p, q)` satisfying `affineAngle RefDirections.std P A B = θ` is the straight line
`p = -1`, rather than a non-degenerate hyperbola. -/
theorem erratum_parallel_segment_example (p q : ℝ) (hq : q ≠ 0) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    SameComponent RefDirections.std (mkPt 0 0 - mkPt p q) (mkPt 1 0 - mkPt p q) ∧
        affineAngle RefDirections.std (mkPt p q) (mkPt 0 0) (mkPt 1 0) =
          (1 / 2 : ℝ) * Real.log 2 ↔
      p = -1 := by
  have hs1 : canonicalSlopeRatio RefDirections.std (mkPt 0 0 - mkPt p q) = -q / p := by
    rw [canonicalSlopeRatio_def, RefDirections.std_u, RefDirections.std_v,
      Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
    simp only [Pi.sub_apply, mkPt_zero, mkPt_one]
    have hp0' : -p ≠ 0 := neg_ne_zero.mpr hp0
    field_simp [hp0, hp0']
    ring
  have hs2 : canonicalSlopeRatio RefDirections.std (mkPt 1 0 - mkPt p q) = -q / (p - 1) := by
    rw [canonicalSlopeRatio_def, RefDirections.std_u, RefDirections.std_v,
      Projectivization.detFinTwo_def, Projectivization.detFinTwo_def]
    simp only [Pi.sub_apply, mkPt_zero, mkPt_one]
    have hp1' : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
    have hp1'' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
    field_simp [hp1', hp1'']
    ring
  have hcomp :
      SameComponent RefDirections.std (mkPt 0 0 - mkPt p q) (mkPt 1 0 - mkPt p q) ↔
        0 < (p - 1) / p := by
    rw [sameComponent_iff, hs1, hs2]
    have hp1'' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
    have hprod : (-q / p) * (-q / (p - 1)) = q ^ 2 / (p * (p - 1)) := by
      field_simp [hp0, hp1'']
    rw [hprod]
    have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
    constructor
    · intro hpos
      have hden : 0 < p * (p - 1) := (div_pos_iff_of_pos_left hq2).mp hpos
      rw [div_pos_iff]
      rcases mul_pos_iff.mp hden with ⟨hp_pos, hp1_pos⟩ | ⟨hp_neg, hp1_neg⟩
      · exact Or.inl ⟨hp1_pos, hp_pos⟩
      · exact Or.inr ⟨hp1_neg, hp_neg⟩
    · intro hpos
      rw [div_pos_iff] at hpos
      have hden : 0 < p * (p - 1) := by
        rcases hpos with ⟨hp1_pos, hp_pos⟩ | ⟨hp1_neg, hp_neg⟩
        · exact mul_pos hp_pos hp1_pos
        · exact mul_pos_of_neg_of_neg hp_neg hp1_neg
      exact div_pos hq2 hden
  have hratio :
      canonicalSlopeRatio RefDirections.std (mkPt 0 0 - mkPt p q) /
          canonicalSlopeRatio RefDirections.std (mkPt 1 0 - mkPt p q) =
        (p - 1) / p := by
    rw [hs1, hs2]
    have hp1'' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
    field_simp [hq, hp0, hp1'']
  rw [hcomp, affineAngle_def, hratio]
  constructor
  · rintro ⟨hpos, h⟩
    have hlog : Real.log ((p - 1) / p) = Real.log 2 := by linarith
    have heq : (p - 1) / p = 2 :=
      Real.log_injOn_pos hpos (by norm_num : (0 : ℝ) < 2) hlog
    field_simp [hp0] at heq
    linarith
  · intro hp
    rw [hp]
    norm_num

/-- Formalization note 3 (`Invariant transformation group` in Section 4): central inversion
`X ↦ -X` preserves `affineAngle` identically even though its eigenvalues `(-1, -1)` do not
belong to `(0, ∞) × (0, ∞)`. -/
theorem erratum_central_inversion_example :
    let T : Plane ≃ᵃ[ℝ] Plane := (LinearEquiv.neg ℝ).toAffineEquiv
    T (mkPt 0 0) = mkPt 0 0 ∧
      (∀ d : RefDirections, T.linear d.u = (-1 : ℝ) • d.u ∧ T.linear d.v = (-1 : ℝ) • d.v) ∧
      ¬ (0 < (-1 : ℝ)) ∧
      (∀ (d : RefDirections) (O A B : Plane),
        affineAngle d (T O) (T A) (T B) = affineAngle d O A B) := by
  intro T
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · ext i
    fin_cases i <;> simp [T]
  · intro d
    refine ⟨?_, ?_⟩ <;>
    · rw [neg_one_smul]
      rfl
  · intro d O A B
    have hAO : T A - T O = (-1 : ℝ) • (A - O) := by
      ext i
      simp [T, sub_eq_add_neg, add_comm]
    have hBO : T B - T O = (-1 : ℝ) • (B - O) := by
      ext i
      simp [T, sub_eq_add_neg, add_comm]
    rw [affineAngle_def, affineAngle_def, hAO, hBO,
      canonicalSlopeRatio_smul d (by norm_num : (-1 : ℝ) ≠ 0),
      canonicalSlopeRatio_smul d (by norm_num : (-1 : ℝ) ≠ 0)]

/-- Unconditional non-vacuity witness for Appendix A and Appendix B: concrete non-degenerate
parameters satisfy the hypotheses and nonzero area / asymptotic conclusions of
`circle_area_invariance`, `parabola_area_invariance`, `prop_hyperbola_area_invariance`, and
`log_dualCrossRatio_isBigO`. -/
theorem appendix_nonvacuity :
    (let r : ℝ := 1
     let α : ℝ := 0
     let δ : ℝ := Real.pi / 2
     let φ : ℝ := 7 * Real.pi / 4
     let B := circlePt r (α + δ)
     let C := circlePt r (α + 2 * δ)
     let Q := circleChordIntersection r α (α + 2 * δ) (α + φ) (α + δ)
     let R := circleChordIntersection r (α + δ) (α + 3 * δ) (α + φ) (α + 2 * δ)
     Real.sin ((φ - δ) / 2) ≠ 0 ∧ Real.sin ((φ - 2 * δ) / 2) ≠ 0 ∧
       signedArea B C R + signedArea B R Q ≠ 0 ∧
       |signedArea B C R + signedArea B R Q| =
         2 * r ^ 2 * Real.sin (δ / 2) ^ 2 * |Real.sin δ|) ∧
    (let B := parabolaPt 1 (0 + 1)
     let C := parabolaPt 1 (0 + 2 * 1)
     let Q := parabolaChordIntersection 1 0 (0 + 2 * 1) 4 (0 + 1)
     let R := parabolaChordIntersection 1 (0 + 1) (0 + 3 * 1) 4 (0 + 2 * 1)
     signedArea B C R + signedArea B R Q = 1 ∧
       |signedArea B C R + signedArea B R Q| = 1) ∧
    (let B := hyperbolaPt 1 (1 * 2)
     let C := hyperbolaPt 1 (1 * 2 ^ 2)
     let Q := hyperbolaChordIntersection 1 1 (1 * 2 ^ 2) 16 (1 * 2)
     let R := hyperbolaChordIntersection 1 (1 * 2) (1 * 2 ^ 3) 16 (1 * 2 ^ 2)
     signedArea B C R + signedArea B R Q = 3 / 8 ∧
       |signedArea B C R + signedArea B R Q| = 3 / 8) ∧
    ((2 : ℝ) - 1 ≠ 0 ∧
      Asymptotics.IsBigO (nhds (0 : ℝ))
        (fun t ↦ Real.log (dualCrossRatio 2 1 t) - (-2 * ((2 : ℝ) - 1) * t))
        (fun t ↦ t ^ 3) ∧
      Filter.Tendsto (fun t ↦ (1 / (-2 * t)) * Real.log (dualCrossRatio 2 1 t))
        (nhdsWithin 0 {0}ᶜ) (nhds ((2 : ℝ) - 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hu : Real.sin ((7 * Real.pi / 4 - Real.pi / 2) / 2) ≠ 0 := by
      have hpos : 0 < (7 * Real.pi / 4 - Real.pi / 2) / 2 := by linarith [Real.pi_pos]
      have hlt : (7 * Real.pi / 4 - Real.pi / 2) / 2 < Real.pi := by linarith [Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
    have hv : Real.sin ((7 * Real.pi / 4 - 2 * (Real.pi / 2)) / 2) ≠ 0 := by
      have hpos : 0 < (7 * Real.pi / 4 - 2 * (Real.pi / 2)) / 2 := by linarith [Real.pi_pos]
      have hlt : (7 * Real.pi / 4 - 2 * (Real.pi / 2)) / 2 < Real.pi := by linarith [Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
    have hcirc := circle_area_invariance 1 0 (Real.pi / 2) (7 * Real.pi / 4) hu hv
    have hs1 : Real.sin ((Real.pi / 2) / 2) ≠ 0 := by
      have hpos : 0 < (Real.pi / 2) / 2 := by linarith [Real.pi_pos]
      have hlt : (Real.pi / 2) / 2 < Real.pi := by linarith [Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
    have hs2 : Real.sin (Real.pi / 2) ≠ 0 := by simp [Real.sin_pi_div_two]
    have hne :
        signedArea (circlePt 1 (0 + Real.pi / 2)) (circlePt 1 (0 + 2 * (Real.pi / 2)))
            (circleChordIntersection 1 (0 + Real.pi / 2) (0 + 3 * (Real.pi / 2))
              (0 + 7 * Real.pi / 4) (0 + 2 * (Real.pi / 2))) +
          signedArea (circlePt 1 (0 + Real.pi / 2))
            (circleChordIntersection 1 (0 + Real.pi / 2) (0 + 3 * (Real.pi / 2))
              (0 + 7 * Real.pi / 4) (0 + 2 * (Real.pi / 2)))
            (circleChordIntersection 1 0 (0 + 2 * (Real.pi / 2))
              (0 + 7 * Real.pi / 4) (0 + Real.pi / 2)) ≠ 0 := by
      rw [hcirc.1]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero two_ne_zero (by norm_num)) (pow_ne_zero 2 hs1)) hs2
    exact ⟨hu, hv, hne, hcirc.2⟩
  · have hpar := parabola_area_invariance 1 (h := 1) (by norm_num) 0 4 (by norm_num) (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [hpar.1]; norm_num
    · rw [hpar.2]; norm_num
  · have hhyp := prop_hyperbola_area_invariance (κ := 1) (a := 1) (r := 2) (p := 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [hhyp.1]; norm_num
    · rw [hhyp.2]; norm_num
  · refine ⟨by norm_num, log_dualCrossRatio_isBigO (by norm_num) (by norm_num),
      tendsto_log_dualCrossRatio_div (by norm_num) (by norm_num)⟩

end

end Papers.arxiv_2603_22218
