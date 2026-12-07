module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Largest Circle Enclosing
   Exactly $n$ Interior Lattice Points. II", arXiv:2609.16081 (v1),
   https://arxiv.org/abs/2609.16081. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16081.Defs
public import Papers.arxiv_2609_16081.SemicircleCriterion
import Papers.arxiv_2609_16081.VolumeBounds
import Papers.arxiv_2609_16081.Perturbation
import Papers.arxiv_2609_16081.MainTheorems
import Papers.arxiv_2609_16081.PlanarCriteria

/-!
# Explicit Circles, Perturbation Constructions, Counterexamples, and Erratum Witness

This module formalizes the concrete geometric constructions, perturbation witnesses, and
counterexamples across Sections 1, 2, 4, 6, and 7 of Jianqiang Zhao, *"Largest Circle Enclosing
Exactly $n$ Interior Lattice Points. II"* (`arXiv:2609.16081v1`):

- **Small-$n$ largest circles ($n = 0, 1, 2, 3, 4, 7$) and $R_3$ witness**:
  exact enclosing and decoration witnesses for $R_0 = \sqrt{2}/2$, $R_1 = 1$, $R_2 = \sqrt{5}/2$,
  $R_3 = 5\sqrt{2}/6$, $R_4 = \sqrt{10}/2$, and $R_7 = 5/3$, together with a disproof that any
  circle of radius $5\sqrt{2}/3$ (printed on line 92 of `arxiv2.tex`) can enclose $3$ interior
  lattice points.
- **Section 2 perturbation construction for $n = 5, 6$**: explicit shrinking and translation along
  $\langle 1, 3\rangle$ from the $4$-MAC circle $M_4$ of radius $\sqrt{10}/2$, proving
  $\sqrt{10}/2 \le R_5$ and $\sqrt{10}/2 \le R_6$.
- **Section 4 lattice-circle examples ($n = 322, 941, 230, 56$)**: non-lattice-equivalent MAC
  circles for $n = 322$ and $n = 941$, equal-radius $230$-lattice circles $C_1, C_2$ with $5$ and
  $4$ decorations, and equal-radius circles $C_3, M_{56}$ of radius $\sqrt{3770}/14$.
- **Section 6 ($n = 336$) and Section 7 ($d = 3, n = 16$) witnesses**: the semicircle-decorated
  $336$-lattice circle of radius $5\sqrt{157}/6$ and the tight $3$-MAC sphere $M_{16}^{(3)}$
  centered at $(1/3, 1/3, 0)$ of radius $\sqrt{26}/3$ with $6$ decorations.

## Main declarations

- `circle_zero_witness`, `isMAC_zero_and_no_acute_decoration_triangle`,
  `circle_two_witness`, `circle_three_witness`,
  `no_three_enclosing_circle_radius_five_sqrt_two_div_three`
- `circle_four_witness`, `circle_seven_witness`
- `section2_five_circle_perturbation`, `lubor_two_five_and_six_ge`
- `section4_322_non_equivalent_circles`, `section4_941_non_equivalent_circles`
- `section4_230_equal_radius_decorations`, `section4_56_60_equal_radius_circles`
- `section6_336_semicircle_witness`, `section7_three_dim_16_tight_sphere`,
  `section7_three_dim_zero_latticeEnclosingRadii_infinite`

## Source correspondence

- `arxiv2.tex` (`arXiv:2609.16081v1`):
  - Section 1, lines 92–94 (`R_0, R_1, R_2, R_3, R_4, R_7`).
  - Section 2, Claim (lines 163–181, perturbation of $M_4$ for $n = 5, 6$).
  - Section 4.1–4.3, lines 310–338 ($n = 322, 941, 230, 56$).
  - Section 6, line 556 and Figure 8 ($n = 336$).
  - Section 7, line 632 ($d = 3, n = 16$).
-/

public section

namespace Papers.arxiv_2609_16081

open Metric

/-- Helper characterizing membership in `interiorLatticePoints 2 c r` for `0 < r` via squared
coordinates. -/
lemma mem_interiorLatticePoints_two_iff_sq {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (z : Fin 2 → ℤ) :
    z ∈ interiorLatticePoints 2 c r ↔
      ((z 0 : ℝ) - c 0) ^ 2 + ((z 1 : ℝ) - c 1) ^ 2 < r ^ 2 := by
  rw [mem_interiorLatticePoints, mem_ball, dist_eq_norm]
  have hsq_iff : ‖latticePoint 2 z - c‖ < r ↔ ‖latticePoint 2 z - c‖ ^ 2 < r ^ 2 := by
    constructor
    · intro hlt
      exact sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]; exact hlt)
    · intro hsq; nlinarith [norm_nonneg (latticePoint 2 z - c)]
  rw [hsq_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs]

/-- Helper characterizing membership in `decorations 2 c r` for `0 ≤ r` via squared coordinates. -/
lemma mem_decorations_two_iff_sq {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (z : Fin 2 → ℤ) :
    z ∈ decorations 2 c r ↔
      ((z 0 : ℝ) - c 0) ^ 2 + ((z 1 : ℝ) - c 1) ^ 2 = r ^ 2 := by
  rw [mem_decorations, mem_sphere, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs]

/-! ### 1. Section 1 small-`n` circles (`n = 0, 2, 3, 4, 7`) and `R_3` erratum disproof -/

/-- Section 1 (a): the circle centered at `(1/2, 1/2)` of radius `√2 / 2` encloses `0` interior
lattice points and passes through the `4` decorations `(0, 0), (1, 0), (0, 1), (1, 1)`. -/
theorem circle_zero_witness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let r : ℝ := √2 / 2
    IsNEnclosing 2 0 c r ∧
    ({![0, 0], ![1, 0], ![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ)) ⊆ decorations 2 c r := by
  dsimp only
  have hr : 0 < √2 / 2 := by positivity
  have hr_sq : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨⟨hr, ?_⟩, ?_⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_interiorLatticePoints_two_iff_sq hr, hr_sq] at hz
    have h0 : (1 / 4 : ℝ) ≤ ((z 0 : ℝ) - 1 / 2) ^ 2 := by
      rcases le_or_gt (z 0) 0 with hle | hgt
      · have hz0 : (z 0 : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
        nlinarith
      · have hz0 : (1 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        nlinarith
    have h1 : (1 / 4 : ℝ) ≤ ((z 1 : ℝ) - 1 / 2) ^ 2 := by
      rcases le_or_gt (z 1) 0 with hle | hgt
      · have hz1 : (z 1 : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
        nlinarith
      · have hz1 : (1 : ℝ) ≤ (z 1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        nlinarith
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz
    linarith
  · intro z hz
    rw [mem_decorations_two_iff_sq hr.le, hr_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (simp; norm_num)

/-- Counterexample at `n = 0` to the preprint's literal "acute" wording of Theorem 19
(`arxiv2.tex:540`): `0` is a MAC number (`IsMAC 0`), yet for every largest lattice `0`-circle
`(c, maxLatticeRadius 2 0)` its decorations form a unit square, so no three distinct decorations
form a strictly acute triangle (`IsAcuteTriangle2`). -/
theorem isMAC_zero_and_no_acute_decoration_triangle :
    IsMAC 0 ∧
    ∀ c : EuclideanSpace ℝ (Fin 2),
      IsNEnclosing 2 0 c (maxLatticeRadius 2 0) → IsLatticeSphere 2 c (maxLatticeRadius 2 0) →
      ∀ z₁ ∈ decorations 2 c (maxLatticeRadius 2 0),
      ∀ z₂ ∈ decorations 2 c (maxLatticeRadius 2 0),
      ∀ z₃ ∈ decorations 2 c (maxLatticeRadius 2 0),
      z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ →
      ¬ IsAcuteTriangle2 (latticePoint 2 z₁) (latticePoint 2 z₂) (latticePoint 2 z₃) := by
  have hmac0 : IsMAC 0 := (isDMAC_zero le_rfl).1
  have hmax_eq : maxLatticeRadius 2 0 = √2 / 2 := by
    rw [(isMAC_iff_maxLatticeRadius_eq_lubor 0).mp hmac0]
    have h0 := (isDMAC_zero (d := 2) le_rfl).2
    norm_num at h0
    exact h0
  refine ⟨hmac0, ?_⟩
  rw [hmax_eq]
  intro c hc_encl _ z₁ hz₁ z₂ hz₂ z₃ hz₃ h12 h13 h23 hacute
  have hr : 0 < √2 / 2 := by positivity
  have hr_sq : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hno_in : ∀ z : Fin 2 → ℤ,
      1 / 2 ≤ ((z 0 : ℝ) - c 0) ^ 2 + ((z 1 : ℝ) - c 1) ^ 2 := by
    intro z
    have hnot : z ∉ interiorLatticePoints 2 c (√2 / 2) := by
      have hcard := hc_encl.2
      rw [Finset.card_eq_zero] at hcard
      rw [hcard]
      exact Finset.notMem_empty z
    rw [mem_interiorLatticePoints_two_iff_sq hr, hr_sq] at hnot
    exact le_of_not_gt hnot
  let a : ℤ := ⌊c 0⌋
  let b : ℤ := ⌊c 1⌋
  let u : ℝ := c 0 - a
  let v : ℝ := c 1 - b
  have hu0 : 1 / 2 ≤ u ^ 2 + v ^ 2 := by
    have h := hno_in ![a, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    convert h using 2 <;> [ring; ring]
  have hu1 : 1 / 2 ≤ (1 - u) ^ 2 + v ^ 2 := by
    have h := hno_in ![a + 1, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_one] at h
    convert h using 2 <;> [ring; ring]
  have hv1 : 1 / 2 ≤ u ^ 2 + (1 - v) ^ 2 := by
    have h := hno_in ![a, b + 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_one] at h
    convert h using 2 <;> [ring; ring]
  have huv1 : 1 / 2 ≤ (1 - u) ^ 2 + (1 - v) ^ 2 := by
    have h := hno_in ![a + 1, b + 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_one] at h
    convert h using 2 <;> [ring; ring]
  have huv_eq : u = 1 / 2 ∧ v = 1 / 2 := by
    rcases le_or_gt u (1 / 2) with hu_le | hu_gt <;>
        rcases le_or_gt v (1 / 2) with hv_le | hv_gt
    · have ha0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le (c 0))
      have hb0 : 0 ≤ v := sub_nonneg.mpr (Int.floor_le (c 1))
      constructor <;> nlinarith
    · have ha0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le (c 0))
      have hb1 : v < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (c 1))
      constructor <;> nlinarith
    · have ha1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (c 0))
      have hb0 : 0 ≤ v := sub_nonneg.mpr (Int.floor_le (c 1))
      constructor <;> nlinarith
    · have ha1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (c 0))
      have hb1 : v < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (c 1))
      constructor <;> nlinarith
  have hc0 : c 0 = (a : ℝ) + 1 / 2 := by linarith [huv_eq.1]
  have hc1 : c 1 = (b : ℝ) + 1 / 2 := by linarith [huv_eq.2]
  have hcorner : ∀ z ∈ decorations 2 c (√2 / 2),
      (z 0 - a = 0 ∨ z 0 - a = 1) ∧ (z 1 - b = 0 ∨ z 1 - b = 1) := by
    intro z hz
    rw [mem_decorations_two_iff_sq hr.le, hr_sq, hc0, hc1] at hz
    have hsq : (2 * (z 0 - a) - 1) ^ 2 + (2 * (z 1 - b) - 1) ^ 2 = 2 := by
      have hreal : ((2 * (z 0 - a) - 1 : ℤ) : ℝ) ^ 2 +
          ((2 * (z 1 - b) - 1 : ℤ) : ℝ) ^ 2 = 2 := by
        push_cast
        linarith
      exact_mod_cast hreal
    have hdx_lo : -1 ≤ 2 * (z 0 - a) - 1 := by nlinarith
    have hdx_hi : 2 * (z 0 - a) - 1 ≤ 1 := by nlinarith
    have hdy_lo : -1 ≤ 2 * (z 1 - b) - 1 := by nlinarith
    have hdy_hi : 2 * (z 1 - b) - 1 ≤ 1 := by nlinarith
    omega
  obtain ⟨hx1, hy1⟩ := hcorner z₁ hz₁
  obtain ⟨hx2, hy2⟩ := hcorner z₂ hz₂
  obtain ⟨hx3, hy3⟩ := hcorner z₃ hz₃
  have hdiff : ∀ u₁ u₂ : Fin 2 → ℤ, u₁ ≠ u₂ →
      u₁ 0 - a ≠ u₂ 0 - a ∨ u₁ 1 - b ≠ u₂ 1 - b := by
    intro u₁ u₂ hne
    by_contra h
    push Not at h
    apply hne; ext i; fin_cases i
    · dsimp; exact sub_left_inj.mp h.1
    · dsimp; exact sub_left_inj.mp h.2
  have hinner : ∀ u₁ u₂ u₃ : Fin 2 → ℤ,
      0 < inner ℝ (latticePoint 2 u₂ - latticePoint 2 u₁)
          (latticePoint 2 u₃ - latticePoint 2 u₁) →
      0 < ((u₂ 0 - a) - (u₁ 0 - a)) * ((u₃ 0 - a) - (u₁ 0 - a)) +
          ((u₂ 1 - b) - (u₁ 1 - b)) * ((u₃ 1 - b) - (u₁ 1 - b)) := by
    intro u₁ u₂ u₃ hpos
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hpos
    simp only [PiLp.sub_apply, latticePoint_apply, RCLike.inner_apply, conj_trivial] at hpos
    have hreal : (0 : ℝ) <
        (((u₂ 0 - a) - (u₁ 0 - a) : ℤ) * ((u₃ 0 - a) - (u₁ 0 - a) : ℤ) +
         ((u₂ 1 - b) - (u₁ 1 - b) : ℤ) * ((u₃ 1 - b) - (u₁ 1 - b) : ℤ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  have hunit : ∀ x₁ y₁ x₂ y₂ x₃ y₃ : ℤ,
      (x₁ = 0 ∨ x₁ = 1) → (y₁ = 0 ∨ y₁ = 1) →
      (x₂ = 0 ∨ x₂ = 1) → (y₂ = 0 ∨ y₂ = 1) →
      (x₃ = 0 ∨ x₃ = 1) → (y₃ = 0 ∨ y₃ = 1) →
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → (x₁ ≠ x₃ ∨ y₁ ≠ y₃) → (x₂ ≠ x₃ ∨ y₂ ≠ y₃) →
      ¬ (0 < (x₂ - x₁) * (x₃ - x₁) + (y₂ - y₁) * (y₃ - y₁) ∧
         0 < (x₁ - x₂) * (x₃ - x₂) + (y₁ - y₂) * (y₃ - y₂) ∧
         0 < (x₁ - x₃) * (x₂ - x₃) + (y₁ - y₃) * (y₂ - y₃)) := by
    intro x₁ y₁ x₂ y₂ x₃ y₃ hx₁' hy₁' hx₂' hy₂' hx₃' hy₃' h12' h13' h23'
    rcases hx₁' with rfl | rfl <;> rcases hy₁' with rfl | rfl <;>
      rcases hx₂' with rfl | rfl <;> rcases hy₂' with rfl | rfl <;>
      rcases hx₃' with rfl | rfl <;> rcases hy₃' with rfl | rfl <;>
      omega
  exact hunit (z₁ 0 - a) (z₁ 1 - b) (z₂ 0 - a) (z₂ 1 - b) (z₃ 0 - a) (z₃ 1 - b)
    hx1 hy1 hx2 hy2 hx3 hy3 (hdiff z₁ z₂ h12) (hdiff z₁ z₃ h13) (hdiff z₂ z₃ h23)
    ⟨hinner z₁ z₂ z₃ hacute.1,
     hinner z₂ z₁ z₃ hacute.2.1,
     hinner z₃ z₁ z₂ hacute.2.2⟩

/-- Section 1 (c): the circle centered at `(1/2, 0)` of radius `√5 / 2` encloses `2` interior
lattice points `{(0, 0), (1, 0)}` and passes through the `4` decorations
`(0, 1), (0, -1), (1, 1), (1, -1)`, proving `√5 / 2 ≤ R_2`. -/
theorem circle_two_witness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let r : ℝ := √5 / 2
    IsNEnclosing 2 2 c r ∧
    ({![0, 1], ![0, -1], ![1, 1], ![1, -1]} : Finset (Fin 2 → ℤ)) ⊆ decorations 2 c r ∧
    √5 / 2 ≤ lubor 2 2 := by
  dsimp only
  have hr : 0 < √5 / 2 := by positivity
  have hr_sq : (√5 / 2 : ℝ) ^ 2 = 5 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hinter : interiorLatticePoints 2 (WithLp.toLp 2 ![1 / 2, 0]) (√5 / 2) =
      {![0, 0], ![1, 0]} := by
    ext z
    rw [mem_interiorLatticePoints_two_iff_sq hr, hr_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hlt
      have hy0 : z 1 = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(z 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have hsq1 : (1 : ℝ) ≤ (z 1 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
        have hx_ge : (1 / 4 : ℝ) ≤ ((z 0 : ℝ) - 1 / 2) ^ 2 := by
          rcases le_or_gt (z 0) 0 with hle | hgt
          · have hz0 : (z 0 : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
            nlinarith
          · have hz0 : (1 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
            nlinarith
        linarith
      have hx_lo : -1 ≤ z 0 := by
        have hx_sq : ((z 0 : ℝ) - 1 / 2) ^ 2 < 5 / 4 := by nlinarith [sq_nonneg (z 1 : ℝ)]
        have hlo : (-1 : ℝ) < (z 0 : ℝ) := by nlinarith
        have hlo' : (-1 : ℤ) < z 0 := by exact_mod_cast hlo
        omega
      have hx_hi : z 0 ≤ 2 := by
        have hx_sq : ((z 0 : ℝ) - 1 / 2) ^ 2 < 5 / 4 := by nlinarith [sq_nonneg (z 1 : ℝ)]
        have hhi : (z 0 : ℝ) < 2 := by nlinarith
        have hhi' : z 0 < (2 : ℤ) := by exact_mod_cast hhi
        omega
      interval_cases h0 : z 0 <;> (simp [hy0] at hlt; norm_num at hlt)
      · left; ext i; fin_cases i <;> simp [h0, hy0]
      · right; ext i; fin_cases i <;> simp [h0, hy0]
    · rintro (rfl | rfl) <;> (simp; norm_num)
  have hcard2 : (interiorLatticePoints 2 (WithLp.toLp 2 ![1 / 2, 0]) (√5 / 2)).card = 2 := by
    rw [hinter]; decide
  have hencl : IsNEnclosing 2 2 (WithLp.toLp 2 ![1 / 2, 0]) (√5 / 2) := ⟨hr, hcard2⟩
  refine ⟨hencl, ?_, le_csSup (enclosingRadii_bddAbove le_rfl) ⟨_, hencl⟩⟩
  intro z hz
  rw [mem_decorations_two_iff_sq hr.le, hr_sq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> (simp; norm_num)

/-- Section 1 (d) corrected (`R_3 = 5\sqrt{2}/6`): the circle centered at `(1/6, 1/6)` of radius
`5 * √2 / 6` encloses `3` interior lattice points `{(0, 0), (1, 0), (0, 1)}` and passes through
`(-1, 0), (0, -1), (1, 1)`, proving `5 * √2 / 6 ≤ R_3`. -/
theorem circle_three_witness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 6, 1 / 6]
    let r : ℝ := 5 * √2 / 6
    IsNEnclosing 2 3 c r ∧
    ({![-1, 0], ![0, -1], ![1, 1]} : Finset (Fin 2 → ℤ)) ⊆ decorations 2 c r ∧
    5 * √2 / 6 ≤ lubor 2 3 := by
  dsimp only
  have hr : 0 < 5 * √2 / 6 := by positivity
  have hr_sq : (5 * √2 / 6 : ℝ) ^ 2 = 25 / 18 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hinter : interiorLatticePoints 2 (WithLp.toLp 2 ![1 / 6, 1 / 6]) (5 * √2 / 6) =
      {![0, 0], ![1, 0], ![0, 1]} := by
    ext z
    rw [mem_interiorLatticePoints_two_iff_sq hr, hr_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hlt
      have hx_lo : -1 ≤ z 0 := by
        have hx_sq : ((z 0 : ℝ) - 1 / 6) ^ 2 < 25 / 18 := by
          nlinarith [sq_nonneg ((z 1 : ℝ) - 1 / 6)]
        have hlo : (-2 : ℝ) < (z 0 : ℝ) := by nlinarith
        have hlo' : (-2 : ℤ) < z 0 := by exact_mod_cast hlo
        omega
      have hx_hi : z 0 ≤ 1 := by
        have hx_sq : ((z 0 : ℝ) - 1 / 6) ^ 2 < 25 / 18 := by
          nlinarith [sq_nonneg ((z 1 : ℝ) - 1 / 6)]
        have hhi : (z 0 : ℝ) < 2 := by nlinarith
        have hhi' : z 0 < (2 : ℤ) := by exact_mod_cast hhi
        omega
      have hy_lo : -1 ≤ z 1 := by
        have hy_sq : ((z 1 : ℝ) - 1 / 6) ^ 2 < 25 / 18 := by
          nlinarith [sq_nonneg ((z 0 : ℝ) - 1 / 6)]
        have hlo : (-2 : ℝ) < (z 1 : ℝ) := by nlinarith
        have hlo' : (-2 : ℤ) < z 1 := by exact_mod_cast hlo
        omega
      have hy_hi : z 1 ≤ 1 := by
        have hy_sq : ((z 1 : ℝ) - 1 / 6) ^ 2 < 25 / 18 := by
          nlinarith [sq_nonneg ((z 0 : ℝ) - 1 / 6)]
        have hhi : (z 1 : ℝ) < 2 := by nlinarith
        have hhi' : z 1 < (2 : ℤ) := by exact_mod_cast hhi
        omega
      interval_cases h0 : z 0 <;> interval_cases h1 : z 1 <;> norm_num at hlt
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl | rfl) <;> (simp; norm_num)
  have hcard3 :
      (interiorLatticePoints 2 (WithLp.toLp 2 ![1 / 6, 1 / 6]) (5 * √2 / 6)).card = 3 := by
    rw [hinter]; decide
  have hencl : IsNEnclosing 2 3 (WithLp.toLp 2 ![1 / 6, 1 / 6]) (5 * √2 / 6) := ⟨hr, hcard3⟩
  refine ⟨hencl, ?_, le_csSup (enclosingRadii_bddAbove le_rfl) ⟨_, hencl⟩⟩
  intro z hz
  rw [mem_decorations_two_iff_sq hr.le, hr_sq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> (simp; norm_num)

/-- Erratum disproof for `arXiv:2609.16081v1` line 92 (`R_3 = 5\sqrt{2}/3`): NO circle of radius
`5 * √2 / 3` in `ℝ^2` can enclose `3` interior lattice points (every such circle encloses at least
`4` interior lattice points, corresponding to the four corners of a unit square containing the
center). -/
theorem no_three_enclosing_circle_radius_five_sqrt_two_div_three (c : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsNEnclosing 2 3 c (5 * √2 / 3) := by
  rintro ⟨hr, hcard⟩
  obtain ⟨c₀, hc₀_box, hcard_eq, _⟩ := exists_unitBox_center_eq_counts 2 c (5 * √2 / 3)
  have hr_sq : (5 * √2 / 3 : ℝ) ^ 2 = 50 / 9 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let S : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1], ![1, 1]}
  have hsub : S ⊆ interiorLatticePoints 2 c₀ (5 * √2 / 3) := by
    intro z hz
    rw [mem_interiorLatticePoints_two_iff_sq hr, hr_sq]
    have hx0 := (hc₀_box 0).1
    have hx1 := (hc₀_box 0).2
    have hy0 := (hc₀_box 1).1
    have hy1 := (hc₀_box 1).2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp <;> nlinarith
  have hcard_S : S.card = 4 := by decide
  have h4 : 4 ≤ (interiorLatticePoints 2 c₀ (5 * √2 / 3)).card := by
    have hle := Finset.card_le_card hsub
    omega
  omega

/-- Section 1: the circle centered at `(1/2, 1/2)` of radius `√10 / 2` encloses `4` interior
lattice points `{(0, 0), (1, 0), (0, 1), (1, 1)}` and has `8` decorations, proving
`√10 / 2 ≤ R_4`. -/
theorem circle_four_witness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let r : ℝ := √10 / 2
    IsNEnclosing 2 4 c r ∧
    ({![-1, 0], ![-1, 1], ![0, -1], ![1, -1], ![2, 0], ![2, 1], ![0, 2], ![1, 2]} :
      Finset (Fin 2 → ℤ)) ⊆ decorations 2 c r ∧
    √10 / 2 ≤ lubor 2 4 := by
  dsimp only
  have hr : 0 < √10 / 2 := by positivity
  have hr_sq : (√10 / 2 : ℝ) ^ 2 = 5 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hinter : interiorLatticePoints 2 (WithLp.toLp 2 ![1 / 2, 1 / 2]) (√10 / 2) =
      {![0, 0], ![1, 0], ![0, 1], ![1, 1]} := by
    ext z
    rw [mem_interiorLatticePoints_two_iff_sq hr, hr_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hlt
      have hx_lo : -1 ≤ z 0 := by
        have hx_sq : ((z 0 : ℝ) - 1 / 2) ^ 2 < 5 / 2 := by
          nlinarith [sq_nonneg ((z 1 : ℝ) - 1 / 2)]
        have hlo : (-2 : ℝ) < (z 0 : ℝ) := by nlinarith
        have hlo' : (-2 : ℤ) < z 0 := by exact_mod_cast hlo
        omega
      have hx_hi : z 0 ≤ 2 := by
        have hx_sq : ((z 0 : ℝ) - 1 / 2) ^ 2 < 5 / 2 := by
          nlinarith [sq_nonneg ((z 1 : ℝ) - 1 / 2)]
        have hhi : (z 0 : ℝ) < 3 := by nlinarith
        have hhi' : z 0 < (3 : ℤ) := by exact_mod_cast hhi
        omega
      have hy_lo : -1 ≤ z 1 := by
        have hy_sq : ((z 1 : ℝ) - 1 / 2) ^ 2 < 5 / 2 := by
          nlinarith [sq_nonneg ((z 0 : ℝ) - 1 / 2)]
        have hlo : (-2 : ℝ) < (z 1 : ℝ) := by nlinarith
        have hlo' : (-2 : ℤ) < z 1 := by exact_mod_cast hlo
        omega
      have hy_hi : z 1 ≤ 2 := by
        have hy_sq : ((z 1 : ℝ) - 1 / 2) ^ 2 < 5 / 2 := by
          nlinarith [sq_nonneg ((z 0 : ℝ) - 1 / 2)]
        have hhi : (z 1 : ℝ) < 3 := by nlinarith
        have hhi' : z 1 < (3 : ℤ) := by exact_mod_cast hhi
        omega
      interval_cases h0 : z 0 <;> interval_cases h1 : z 1 <;> norm_num at hlt
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl | rfl | rfl) <;> (simp; norm_num)
  have hcard4 :
      (interiorLatticePoints 2 (WithLp.toLp 2 ![1 / 2, 1 / 2]) (√10 / 2)).card = 4 := by
    rw [hinter]; decide
  have hencl : IsNEnclosing 2 4 (WithLp.toLp 2 ![1 / 2, 1 / 2]) (√10 / 2) := ⟨hr, hcard4⟩
  refine ⟨hencl, ?_, le_csSup (enclosingRadii_bddAbove le_rfl) ⟨_, hencl⟩⟩
  intro z hz
  rw [mem_decorations_two_iff_sq hr.le, hr_sq]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp; norm_num)

/-- Section 1: the circle centered at `(1/3, 0)` (lattice-equivalent to `(0, 1/3)`) of radius
`5 / 3` encloses `7` interior lattice points and passes through `(2, 0), (-1, 1), (-1, -1)`, proving
`5 / 3 ≤ R_7`. -/
theorem circle_seven_witness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 3, 0]
    let r : ℝ := 5 / 3
    IsNEnclosing 2 7 c r ∧
    ({![2, 0], ![-1, 1], ![-1, -1]} : Finset (Fin 2 → ℤ)) ⊆ decorations 2 c r ∧
    5 / 3 ≤ lubor 2 7 := by
  dsimp only
  have hr : 0 < (5 / 3 : ℝ) := by norm_num
  have hinter : interiorLatticePoints 2 (WithLp.toLp 2 ![1 / 3, 0]) (5 / 3) =
      {![-1, 0], ![0, 0], ![1, 0], ![0, 1], ![0, -1], ![1, 1], ![1, -1]} := by
    ext z
    rw [mem_interiorLatticePoints_two_iff_sq hr]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hlt
      have hx_lo : -1 ≤ z 0 := by
        have hx_sq : ((z 0 : ℝ) - 1 / 3) ^ 2 < (5 / 3) ^ 2 := by nlinarith [sq_nonneg (z 1 : ℝ)]
        have hlo : (-2 : ℝ) < (z 0 : ℝ) := by nlinarith
        have hlo' : (-2 : ℤ) < z 0 := by exact_mod_cast hlo
        omega
      have hx_hi : z 0 ≤ 1 := by
        have hx_sq : ((z 0 : ℝ) - 1 / 3) ^ 2 < (5 / 3) ^ 2 := by nlinarith [sq_nonneg (z 1 : ℝ)]
        have hhi : (z 0 : ℝ) < 2 := by nlinarith
        have hhi' : z 0 < (2 : ℤ) := by exact_mod_cast hhi
        omega
      have hy_lo : -1 ≤ z 1 := by
        have hy_sq : (z 1 : ℝ) ^ 2 < (5 / 3) ^ 2 := by nlinarith [sq_nonneg ((z 0 : ℝ) - 1 / 3)]
        have hlo : (-2 : ℝ) < (z 1 : ℝ) := by nlinarith
        have hlo' : (-2 : ℤ) < z 1 := by exact_mod_cast hlo
        omega
      have hy_hi : z 1 ≤ 1 := by
        have hy_sq : (z 1 : ℝ) ^ 2 < (5 / 3) ^ 2 := by nlinarith [sq_nonneg ((z 0 : ℝ) - 1 / 3)]
        have hhi : (z 1 : ℝ) < 2 := by nlinarith
        have hhi' : z 1 < (2 : ℤ) := by exact_mod_cast hhi
        omega
      interval_cases h0 : z 0 <;> interval_cases h1 : z 1 <;> norm_num at hlt
      all_goals
        solve
        | (left; ext i; fin_cases i <;> simp [h0, h1])
        | (right; left; ext i; fin_cases i <;> simp [h0, h1])
        | (right; right; left; ext i; fin_cases i <;> simp [h0, h1])
        | (right; right; right; left; ext i; fin_cases i <;> simp [h0, h1])
        | (right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1])
        | (right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1])
        | (right; right; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1])
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> (simp; norm_num)
  have hcard7 : (interiorLatticePoints 2 (WithLp.toLp 2 ![1 / 3, 0]) (5 / 3)).card = 7 := by
    rw [hinter]; decide
  have hencl : IsNEnclosing 2 7 (WithLp.toLp 2 ![1 / 3, 0]) (5 / 3) := ⟨hr, hcard7⟩
  refine ⟨hencl, ?_, le_csSup (enclosingRadii_bddAbove le_rfl) ⟨_, hencl⟩⟩
  intro z hz
  rw [mem_decorations_two_iff_sq hr.le]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> (simp; norm_num)

/-! ### 2. Section 2 perturbation construction for `n = 5` and `n = 6` -/

/-- Section 2 Claim (`arxiv2.tex:163-181`): for every `0 < ε < 1 / 100`, shrinking the `4`-MAC
circle centered at `(1/2, 1/2)` of radius `R_4 = √10 / 2` to radius `R_4 - ε` and translating its
center by `(6 * ε / (5 * √10)) • ⟨1, 3⟩` (distance `1.2 * ε` along `⟨1, 3⟩`) yields a circle
enclosing precisely the `5` interior lattice points `{(0, 0), (1, 0), (0, 1), (1, 1), (1, 2)}`. -/
theorem section2_five_circle_perturbation {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 100) :
    let δ : ℝ := 6 * ε / (5 * √10)
    let c' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2 + δ, 1 / 2 + 3 * δ]
    let r' : ℝ := √10 / 2 - ε
    IsNEnclosing 2 5 c' r' := by
  dsimp only
  have hsqrt10_gt : (3.16 : ℝ) < √10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.16)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt10_lt : √10 < (3.17 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.17)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr'_pos : 0 < √10 / 2 - ε := by linarith
  have hinter : interiorLatticePoints 2
      (WithLp.toLp 2 ![1 / 2 + 6 * ε / (5 * √10), 1 / 2 + 3 * (6 * ε / (5 * √10))])
      (√10 / 2 - ε) = {![0, 0], ![1, 0], ![0, 1], ![1, 1], ![1, 2]} := by
    ext z
    rw [mem_interiorLatticePoints_two_iff_sq hr'_pos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_insert, Finset.mem_singleton]
    generalize hδ_def : 6 * ε / (5 * √10) = δ
    have hδ_pos : 0 < δ := by rw [← hδ_def]; positivity
    have hδ_lt : δ < 1 / 100 := by
      rw [← hδ_def, div_lt_iff₀ (by positivity)]; linarith
    have h10δ : 10 * δ * √10 = 12 * ε := by
      rw [← hδ_def]; field_simp; ring
    have hr'_sq : (√10 / 2 - ε) ^ 2 = 5 / 2 - √10 * ε + ε ^ 2 := by
      rw [sub_sq, div_pow, Real.sq_sqrt (by norm_num)]; ring
    constructor
    · intro hlt
      have hx_lo : -1 ≤ z 0 := by
        have hx_sq : ((z 0 : ℝ) - (1 / 2 + δ)) ^ 2 < 5 / 2 := by nlinarith
        have hlo : (-2 : ℝ) < (z 0 : ℝ) := by nlinarith
        have hlo' : (-2 : ℤ) < z 0 := by exact_mod_cast hlo
        omega
      have hx_hi : z 0 ≤ 2 := by
        have hx_sq : ((z 0 : ℝ) - (1 / 2 + δ)) ^ 2 < 5 / 2 := by nlinarith
        have hhi : (z 0 : ℝ) < 3 := by nlinarith
        have hhi' : z 0 < (3 : ℤ) := by exact_mod_cast hhi
        omega
      have hy_lo : -1 ≤ z 1 := by
        have hy_sq : ((z 1 : ℝ) - (1 / 2 + 3 * δ)) ^ 2 < 5 / 2 := by nlinarith
        have hlo : (-2 : ℝ) < (z 1 : ℝ) := by nlinarith
        have hlo' : (-2 : ℤ) < z 1 := by exact_mod_cast hlo
        omega
      have hy_hi : z 1 ≤ 2 := by
        have hy_sq : ((z 1 : ℝ) - (1 / 2 + 3 * δ)) ^ 2 < 5 / 2 := by nlinarith
        have hhi : (z 1 : ℝ) < 3 := by nlinarith
        have hhi' : z 1 < (3 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hr'_sq] at hlt
      interval_cases h0 : z 0 <;> interval_cases h1 : z 1
      all_goals
        solve
        | (left; ext i; fin_cases i <;> simp [h0, h1])
        | (right; left; ext i; fin_cases i <;> simp [h0, h1])
        | (right; right; left; ext i; fin_cases i <;> simp [h0, h1])
        | (right; right; right; left; ext i; fin_cases i <;> simp [h0, h1])
        | (right; right; right; right; ext i; fin_cases i <;> simp [h0, h1])
        | nlinarith only [hε_pos, hε_lt, hsqrt10_gt, hsqrt10_lt, hδ_pos, hδ_lt, h10δ,
            sq_nonneg δ, sq_nonneg ε, hlt]
    · rw [hr'_sq]
      rintro (rfl | rfl | rfl | rfl | rfl) <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Int.cast_zero, Int.cast_one, Int.cast_ofNat];
          nlinarith only [hε_pos, hε_lt, hsqrt10_gt, hsqrt10_lt, hδ_pos, hδ_lt, h10δ,
            sq_nonneg δ, sq_nonneg ε])
  have hcard5 : (interiorLatticePoints 2
      (WithLp.toLp 2 ![1 / 2 + 6 * ε / (5 * √10), 1 / 2 + 3 * (6 * ε / (5 * √10))])
      (√10 / 2 - ε)).card = 5 := by
    rw [hinter]; decide
  exact ⟨hr'_pos, hcard5⟩

/-- Section 2 consequence: `R_5 ≥ √10 / 2` and `R_6 ≥ √10 / 2`. -/
theorem lubor_two_five_and_six_ge :
    √10 / 2 ≤ lubor 2 5 ∧ √10 / 2 ≤ lubor 2 6 := by
  have h5 : √10 / 2 ≤ lubor 2 5 := by
    refine le_of_forall_pos_lt_add (fun ε hε ↦ ?_)
    let ε' := min (ε / 2) (1 / 200)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
    have hε'_lt : ε' < 1 / 100 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hencl := section2_five_circle_perturbation hε'_pos hε'_lt
    have hle_sup : √10 / 2 - ε' ≤ lubor 2 5 :=
      le_csSup (enclosingRadii_bddAbove le_rfl) ⟨_, hencl⟩
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    linarith
  exact ⟨h5, le_trans h5 (lubor_monotone le_rfl (by omega : 5 ≤ 6))⟩

/-! ### 3. Section 4, 6, and 7 explicit lattice circles and spheres -/

/-- Section 4.1 (`n = 322`): `M_{322, 1}` centered at `(1/2, 3/34)` and `M_{322, 2}` centered at
`(9/34, 9/34)` both lie in the fundamental triangle `Δ`, have radius `5 * √4810 / 34`, pass
through their four listed decorations, and are not lattice-equivalent. -/
theorem section4_322_non_equivalent_circles :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 3 / 34]
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 34, 9 / 34]
    let r : ℝ := 5 * √4810 / 34
    c₁ ∈ fundamentalTriangle ∧ c₂ ∈ fundamentalTriangle ∧
    ({![-7, 7], ![-1, -10], ![2, -10], ![8, 7]} : Finset (Fin 2 → ℤ)) ⊆ decorations 2 c₁ r ∧
    ({![-9, -4], ![-5, 9], ![-4, -9], ![9, -5]} : Finset (Fin 2 → ℤ)) ⊆ decorations 2 c₂ r ∧
    ¬ LatticeEquivSphere 2 c₁ r c₂ r := by
  dsimp only
  have hr : 0 < 5 * √4810 / 34 := by positivity
  have hr_sq : (5 * √4810 / 34 : ℝ) ^ 2 = 60125 / 578 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc₁_tri : (WithLp.toLp 2 ![1 / 2, 3 / 34] : EuclideanSpace ℝ (Fin 2)) ∈
      fundamentalTriangle := by
    rw [mem_fundamentalTriangle_iff]; norm_num
  have hc₂_tri : (WithLp.toLp 2 ![9 / 34, 9 / 34] : EuclideanSpace ℝ (Fin 2)) ∈
      fundamentalTriangle := by
    rw [mem_fundamentalTriangle_iff]; norm_num
  refine ⟨hc₁_tri, hc₂_tri, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_decorations_two_iff_sq hr.le, hr_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (simp; norm_num)
  · intro z hz
    rw [mem_decorations_two_iff_sq hr.le, hr_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (simp; norm_num)
  · intro heq
    obtain ⟨c₀, _, huniq⟩ := existsUnique_latticeEquivCircle_mem_fundamentalTriangle
      (WithLp.toLp 2 ![1 / 2, 3 / 34]) (5 * √4810 / 34)
    have e1 := huniq (WithLp.toLp 2 ![1 / 2, 3 / 34])
      ⟨hc₁_tri, latticeEquivSphere_refl 2 _ _⟩
    have e2 := huniq (WithLp.toLp 2 ![9 / 34, 9 / 34]) ⟨hc₂_tri, heq⟩
    have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (e1.trans e2.symm)
    simp at h0; norm_num at h0

/-- Section 4.1 (`n = 941`): `M_{941, 1}` centered at `(51/134, 29/134)` and `M_{941, 2}`
centered at `(57/134, 27/134)` both lie in `Δ`, have the same radius
`r = √(5418650 / 17956)`, pass through their three listed decorations, and are not
lattice-equivalent. -/
theorem section4_941_non_equivalent_circles :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![51 / 134, 29 / 134]
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![57 / 134, 27 / 134]
    let r : ℝ := √(5418650 / 17956)
    c₁ ∈ fundamentalTriangle ∧ c₂ ∈ fundamentalTriangle ∧
    ({![-16, 6], ![-8, -15], ![14, 11]} : Finset (Fin 2 → ℤ)) ⊆ decorations 2 c₁ r ∧
    ({![-4, 17], ![-2, -17], ![17, -5]} : Finset (Fin 2 → ℤ)) ⊆ decorations 2 c₂ r ∧
    ¬ LatticeEquivSphere 2 c₁ r c₂ r := by
  dsimp only
  have hr : 0 < √(5418650 / 17956) := by positivity
  have hr_sq : √(5418650 / 17956) ^ 2 = 5418650 / 17956 := Real.sq_sqrt (by norm_num)
  have hc₁_tri : (WithLp.toLp 2 ![51 / 134, 29 / 134] : EuclideanSpace ℝ (Fin 2)) ∈
      fundamentalTriangle := by
    rw [mem_fundamentalTriangle_iff]; norm_num
  have hc₂_tri : (WithLp.toLp 2 ![57 / 134, 27 / 134] : EuclideanSpace ℝ (Fin 2)) ∈
      fundamentalTriangle := by
    rw [mem_fundamentalTriangle_iff]; norm_num
  refine ⟨hc₁_tri, hc₂_tri, ?_, ?_, ?_⟩
  · intro z hz
    rw [mem_decorations_two_iff_sq hr.le, hr_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> (simp; norm_num)
  · intro z hz
    rw [mem_decorations_two_iff_sq hr.le, hr_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> (simp; norm_num)
  · intro heq
    obtain ⟨c₀, _, huniq⟩ := existsUnique_latticeEquivCircle_mem_fundamentalTriangle
      (WithLp.toLp 2 ![51 / 134, 29 / 134]) √(5418650 / 17956)
    have e1 := huniq (WithLp.toLp 2 ![51 / 134, 29 / 134])
      ⟨hc₁_tri, latticeEquivSphere_refl 2 _ _⟩
    have e2 := huniq (WithLp.toLp 2 ![57 / 134, 27 / 134]) ⟨hc₂_tri, heq⟩
    have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) (e1.trans e2.symm)
    simp at h0

/-- Section 4.2 (`n = 230`): circles `C_1` centered at `(1/14, 1/14)` and `C_2` centered at
`(1/2, 3/14)` both have radius `85 * √2 / 14` and contain at least `5` and `4` decorations
respectively. -/
theorem section4_230_equal_radius_decorations :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 14, 1 / 14]
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 3 / 14]
    let r : ℝ := 85 * √2 / 14
    ({![-6, -6], ![3, -8], ![7, -5], ![-5, 7], ![-8, 3]} : Finset (Fin 2 → ℤ)) ⊆
      decorations 2 c₁ r ∧
    ({![-8, -1], ![-2, -8], ![3, -8], ![9, -1]} : Finset (Fin 2 → ℤ)) ⊆
      decorations 2 c₂ r := by
  dsimp only
  have hr : 0 ≤ 85 * √2 / 14 := by positivity
  have hr_sq : (85 * √2 / 14 : ℝ) ^ 2 = 7225 / 98 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [mem_decorations_two_iff_sq hr, hr_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> (simp; norm_num)
  · intro z hz
    rw [mem_decorations_two_iff_sq hr, hr_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (simp; norm_num)

/-- Section 4.3 (`n = 56, 60`, `arxiv2.tex:337-338`): lattice circles `C_3` centered at
`(3/14, 3/14)` and `M_{56}` centered at `(1/2, 5/14)` both have radius `√3770 / 14` and at least
`4` decorations (`IsLatticeSphere`), while enclosing `60` and `56` interior lattice points
respectively. -/
theorem section4_56_60_equal_radius_circles :
    let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 14, 3 / 14]
    let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 5 / 14]
    let r : ℝ := √3770 / 14
    IsNEnclosing 2 60 c₁ r ∧ IsLatticeSphere 2 c₁ r ∧
    IsNEnclosing 2 56 c₂ r ∧ IsLatticeSphere 2 c₂ r := by
  dsimp only
  have hr : 0 < √3770 / 14 := by positivity
  have hr_sq : (√3770 / 14 : ℝ) ^ 2 = 3770 / 196 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcard1 :
      (interiorLatticePoints 2 (WithLp.toLp 2 ![3 / 14, 3 / 14]) (√3770 / 14)).card = 60 := by
    have hbij :
        (interiorLatticePoints 2 (WithLp.toLp 2 ![3 / 14, 3 / 14]) (√3770 / 14)).card =
        ((Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4).filter
          (fun p : ℤ × ℤ ↦ (14 * p.1 - 3) ^ 2 + (14 * p.2 - 3) ^ 2 < 3770)).card := by
      refine Finset.card_bij (fun z _ ↦ (z 0, z 1)) ?_ ?_ ?_
      · intro z hz
        rw [mem_interiorLatticePoints_two_iff_sq hr, hr_sq] at hz
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz
        have hsq_int : (14 * z 0 - 3) ^ 2 + (14 * z 1 - 3) ^ 2 < 3770 := by
          have hmul : (((14 * z 0 - 3) ^ 2 + (14 * z 1 - 3) ^ 2 : ℤ) : ℝ) < (3770 : ℝ) := by
            push_cast; linarith
          exact_mod_cast hmul
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, hsq_int⟩
        · nlinarith [sq_nonneg (14 * z 1 - 3)]
        · nlinarith [sq_nonneg (14 * z 1 - 3)]
        · nlinarith [sq_nonneg (14 * z 0 - 3)]
        · nlinarith [sq_nonneg (14 * z 0 - 3)]
      · intro z₁ _ z₂ _ h
        ext i; fin_cases i
        · exact congr_arg Prod.fst h
        · exact congr_arg Prod.snd h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hsq_int⟩
        refine ⟨![p.1, p.2], ?_, rfl⟩
        rw [mem_interiorLatticePoints_two_iff_sq hr, hr_sq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hmul : (((14 * p.1 - 3) ^ 2 + (14 * p.2 - 3) ^ 2 : ℤ) : ℝ) < (3770 : ℝ) := by
          exact_mod_cast hsq_int
        push_cast at hmul
        linarith
    rw [hbij]; decide
  have hcard2 :
      (interiorLatticePoints 2 (WithLp.toLp 2 ![1 / 2, 5 / 14]) (√3770 / 14)).card = 56 := by
    have hbij :
        (interiorLatticePoints 2 (WithLp.toLp 2 ![1 / 2, 5 / 14]) (√3770 / 14)).card =
        ((Finset.Icc (-4 : ℤ) 4 ×ˢ Finset.Icc (-4 : ℤ) 4).filter
          (fun p : ℤ × ℤ ↦ (14 * p.1 - 7) ^ 2 + (14 * p.2 - 5) ^ 2 < 3770)).card := by
      refine Finset.card_bij (fun z _ ↦ (z 0, z 1)) ?_ ?_ ?_
      · intro z hz
        rw [mem_interiorLatticePoints_two_iff_sq hr, hr_sq] at hz
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz
        have hsq_int : (14 * z 0 - 7) ^ 2 + (14 * z 1 - 5) ^ 2 < 3770 := by
          have hmul : (((14 * z 0 - 7) ^ 2 + (14 * z 1 - 5) ^ 2 : ℤ) : ℝ) < (3770 : ℝ) := by
            push_cast; linarith
          exact_mod_cast hmul
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
          Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, hsq_int⟩
        · nlinarith [sq_nonneg (14 * z 1 - 5)]
        · nlinarith [sq_nonneg (14 * z 1 - 5)]
        · nlinarith [sq_nonneg (14 * z 0 - 7)]
        · nlinarith [sq_nonneg (14 * z 0 - 7)]
      · intro z₁ _ z₂ _ h
        ext i; fin_cases i
        · exact congr_arg Prod.fst h
        · exact congr_arg Prod.snd h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hsq_int⟩
        refine ⟨![p.1, p.2], ?_, rfl⟩
        rw [mem_interiorLatticePoints_two_iff_sq hr, hr_sq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hmul : (((14 * p.1 - 7) ^ 2 + (14 * p.2 - 5) ^ 2 : ℤ) : ℝ) < (3770 : ℝ) := by
          exact_mod_cast hsq_int
        push_cast at hmul
        linarith
    rw [hbij]; decide
  have hdec1 : ({![4, -2], ![-2, 4], ![-4, -1], ![-1, -4]} : Finset (Fin 2 → ℤ)) ⊆
      decorations 2 (WithLp.toLp 2 ![3 / 14, 3 / 14]) (√3770 / 14) := by
    intro z hz
    rw [mem_decorations_two_iff_sq hr.le, hr_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (simp; norm_num)
  have hdec2 : ({![4, 3], ![-3, 3], ![1, -4], ![0, -4]} : Finset (Fin 2 → ℤ)) ⊆
      decorations 2 (WithLp.toLp 2 ![1 / 2, 5 / 14]) (√3770 / 14) := by
    intro z hz
    rw [mem_decorations_two_iff_sq hr.le, hr_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (simp; norm_num)
  refine ⟨⟨hr, hcard1⟩, ⟨hr, ?_⟩, ⟨hr, hcard2⟩, ⟨hr, ?_⟩⟩
  · exact le_trans (by decide) (Finset.card_le_card hdec1)
  · exact le_trans (by decide) (Finset.card_le_card hdec2)

/-- Section 6 (`n = 336`, Figure 8): the circle centered at `(1/2, 1/3)` of
radius `5 * √157 / 6` passes through the `4` decorations
`(-9, -4), (10, -4), (-1, -10), (2, -10)`, all lying strictly in the lower half-plane
`y < 1/3` (`inner ℝ (p - c) (0, 1) < 0`). -/
theorem section6_336_semicircle_witness :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 3]
    let r : ℝ := 5 * √157 / 6
    let D₃₃₆ : Finset (Fin 2 → ℤ) := {![-9, -4], ![10, -4], ![-1, -10], ![2, -10]}
    c ∈ fundamentalTriangle ∧
    D₃₃₆ ⊆ decorations 2 c r ∧
    ∀ z ∈ D₃₃₆, inner ℝ (latticePoint 2 z - c) (WithLp.toLp 2 ![0, 1]) < 0 := by
  dsimp only
  have hr : 0 ≤ 5 * √157 / 6 := by positivity
  have hr_sq : (5 * √157 / 6 : ℝ) ^ 2 = 3925 / 36 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨by rw [mem_fundamentalTriangle_iff]; norm_num, ?_, ?_⟩
  · intro z hz
    rw [mem_decorations_two_iff_sq hr, hr_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (simp; norm_num)
  · intro z hz
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, latticePoint_apply, RCLike.inner_apply, conj_trivial,
      Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl <;> (simp; norm_num)

/-- Section 7 (`d = 3, n = 16`, line 632): the `3`-sphere in `ℝ^3` centered at `(1/3, 1/3, 0)` of
radius `√26 / 3` passes through the `6` decorations
`(2, 0, 0), (0, 2, 0), (-1, 0, 1), (-1, 0, -1), (0, -1, 1), (0, -1, -1)`, witnessing sharpness of
`2 I_{16}^{(3)} + 3 + 1 = 6` (`I_{16}^{(3)} = 1`). -/
theorem section7_three_dim_16_tight_sphere :
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 3, 1 / 3, 0]
    let r : ℝ := √26 / 3
    let D₁₆ : Finset (Fin 3 → ℤ) :=
      {![2, 0, 0], ![0, 2, 0], ![-1, 0, 1], ![-1, 0, -1], ![0, -1, 1], ![0, -1, -1]}
    D₁₆ ⊆ decorations 3 c r := by
  dsimp only
  have hr : 0 ≤ √26 / 3 := by positivity
  have hr_sq : (√26 / 3 : ℝ) ^ 2 = 26 / 9 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  intro z hz
  rw [mem_decorations, mem_sphere, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hr_sq]
  simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs,
    Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp; norm_num)

/-- Section 7 (`d = 3, n = 0`): under the paper's literal definition of a lattice sphere
(`IsLatticeSphere`: at least `d + 1` lattice points on the boundary, without affine
independence), `latticeEnclosingRadii 3 0` contains the entire open interval
`(√2 / 2, √3 / 2)` (realized by centers `(1/2, 1/2, t)` for `t ∈ (0, 1/2)` with coplanar
decorations `(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)`), and is therefore infinite. -/
theorem section7_three_dim_zero_latticeEnclosingRadii_infinite :
    Set.Ioo (√2 / 2) (√3 / 2) ⊆ latticeEnclosingRadii 3 0 ∧
    (latticeEnclosingRadii 3 0).Infinite := by
  have hsub : Set.Ioo (√2 / 2) (√3 / 2) ⊆ latticeEnclosingRadii 3 0 := by
    intro r hr
    have hr_lo : √2 / 2 < r := hr.1
    have hr_hi : r < √3 / 2 := hr.2
    have hr_pos : 0 < r := lt_trans (by positivity) hr_lo
    have hr_sq_lo : 1 / 2 < r ^ 2 := by
      have h1 : (√2 / 2 : ℝ) ^ 2 < r ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_of_pos hr_pos]; exact hr_lo)
      have h2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hr_sq_hi : r ^ 2 < 3 / 4 := by
      have h1 : r ^ 2 < (√3 / 2 : ℝ) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hr_pos, abs_of_pos (by positivity)]; exact hr_hi)
      have h2 : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    let t : ℝ := √(r ^ 2 - 1 / 2)
    have ht_sq : t ^ 2 = r ^ 2 - 1 / 2 := Real.sq_sqrt (by linarith)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
    have ht_lt : t < 1 / 2 := by
      have hsq : t ^ 2 < (1 / 2 : ℝ) ^ 2 := by rw [ht_sq]; linarith
      nlinarith
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, t]
    have hc0 : c 0 = 1 / 2 := rfl
    have hc1 : c 1 = 1 / 2 := rfl
    have hc2 : c 2 = t := rfl
    refine ⟨c, ⟨hr_pos, ?_⟩, hr_pos, ?_⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_interiorLatticePoints, mem_ball, dist_eq_norm,
        ← sq_lt_sq₀ (norm_nonneg _) hr_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hz
      simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs] at hz
      rw [hc0, hc1, hc2] at hz
      have h0 : (1 / 4 : ℝ) ≤ ((z 0 : ℝ) - 1 / 2) ^ 2 := by
        rcases le_or_gt (z 0) 0 with hle | hgt
        · have hz0 : (z 0 : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
          nlinarith
        · have hz0 : (1 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          nlinarith
      have h1 : (1 / 4 : ℝ) ≤ ((z 1 : ℝ) - 1 / 2) ^ 2 := by
        rcases le_or_gt (z 1) 0 with hle | hgt
        · have hz1 : (z 1 : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
          nlinarith
        · have hz1 : (1 : ℝ) ≤ (z 1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          nlinarith
      have h2 : t ^ 2 ≤ ((z 2 : ℝ) - t) ^ 2 := by
        rcases le_or_gt (z 2) 0 with hle | hgt
        · have hz2 : (z 2 : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
          nlinarith
        · have hz2 : (1 : ℝ) ≤ (z 2 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          nlinarith
      linarith
    · let D₀ : Finset (Fin 3 → ℤ) :=
        {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0]}
      have hD₀_sub : D₀ ⊆ decorations 3 c r := by
        intro z hz
        rw [mem_decorations, mem_sphere, dist_eq_norm,
          ← sq_eq_sq₀ (norm_nonneg _) hr_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs]
        rw [hc0, hc1, hc2]
        simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> (simp; linarith [ht_sq])
      have hD₀_card : D₀.card = 4 := by decide
      linarith [Finset.card_le_card hD₀_sub]
  refine ⟨hsub, (Set.Ioo_infinite ?_).mono hsub⟩
  have hlt : (√2 / 2 : ℝ) ^ 2 < (√3 / 2 : ℝ) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]

end Papers.arxiv_2609_16081
