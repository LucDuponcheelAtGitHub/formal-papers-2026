module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Werner Schürmann, Valery Serov, "On
   hyperbolic and rational solutions of the cubically nonlinear Schrödinger equation",
   arXiv:2604.13838 (v2), https://arxiv.org/abs/2604.13838v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13838.Defs

import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Quartic Invariants, Resolvent Cubics, Root Multiplicities, and Denominator Criteria

Algebraic invariants, quartic root factorizations, Ferrari–Euler cubic resolvent, global initial
profile identity `R₂(f₀(z), z) = 0`, and denominator criteria from Sections 3 and 5 of
`Breather_solutions_26.tex`.

## Main declarations

- `Papers.arxiv_2604_13838.weierstrassG2_r1Poly_of_condC2`,
  `weierstrassG3_r1Poly_of_condC2`, `weierstrassDisc_r1Poly_of_condC2`
- `Papers.arxiv_2604_13838.weierstrassG2_r2Poly_of_condC2`,
  `weierstrassG3_r2Poly_of_condC2`, `weierstrassDisc_r2Poly_of_condC2`
- `Papers.arxiv_2604_13838.r1Poly_eq_of_condC2`, `r1Poly_multiplicities_of_condC2`,
  `r1Poly_eq_of_condC2Star`, `r1Poly_rootMultiplicity_zero_of_condC2Star`,
  `r1Poly_rootMultiplicity_triple_of_condC2Star`
- `Papers.arxiv_2604_13838.ferrariResolventCubic_r2Poly_zero_discr`,
  `r2Poly_zero_multiplicities_of_condC2_pos`, `r2Poly_zero_multiplicities_of_condC2_neg`
- `Papers.arxiv_2604_13838.r2Eval_f0Sol_eq_zero`, `kCriterionSharp_f0Sol_neg`,
  `denom_ne_zero_of_le_wp`

## Source correspondence

- Eq. (10) & Eq. (13) invariants (`Breather_solutions_26.tex:192,213`):
  `weierstrassG2_r1Poly_of_condC2`, `weierstrassG3_r1Poly_of_condC2`,
  `weierstrassDisc_r1Poly_of_condC2`, `weierstrassG2_r2Poly_of_condC2`,
  `weierstrassG3_r2Poly_of_condC2`, `weierstrassDisc_r2Poly_of_condC2`.
- Eqs. (14)–(27) root and denominator analysis (`Breather_solutions_26.tex:228-290`):
  `ferrariResolventCubic_r2Poly_zero_toPoly`, `r2Poly_zero_eq_of_condC2_pos`,
  `r2Poly_zero_eq_of_condC2_neg`, `r2Eval_f0Sol_eq_zero`, `kCriterionSharp_f0Sol_neg`,
  `denom_ne_zero_of_le_wp`.
- Section 5 root-multiplicity partition (`Breather_solutions_26.tex:500-501`):
  `r1Poly_multiplicities_of_condC2`, `r1Poly_rootMultiplicity_zero_of_condC2Star`,
  `r1Poly_rootMultiplicity_triple_of_condC2Star`.

## Formalization Notes

- Eq. (10): `g₃ₕ = -c₁⁶ / 256` fails `Δₕ = 0` (`g3hPaperErratum_disc_ne_zero`); true `-c₁⁶ / 216`.
- Eq. (19): `-4 c₁² / a` yields `discr ≠ 0` (`eq19_printed_resolvent_discr_ne_zero`);
  true `-4 c₁ / a`.
- Eq. (21): for `c₂ < 0`, `-2√2 √(c₂ / c₁)` has multiplicity `2`
  (`r2Poly_zero_rootMultiplicity_double_of_condC2_neg`); simple roots `2(√2 ± 2)√(c₂ / c₁)`.
- Eqs. (22)–(25): `√(g₂ₜ / 12) = |c₁| / 24` mis-substituted as `c₁² / 12`
  (`kCriterion_eq22_eq23_counterexamples`).
- Eq. (17): dropping `2` from Eq. (16) allows `K > 0` for large `|z|`, `c₁ < 0`
  (`kCriterion_f0Sol_pos_erratum`); `kCriterionSharp < 0` holds globally.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_13838

open Polynomial Real

/-! ### 1. Quartic invariants of `R₁` under `(C₂)` and Eq. (10) erratum -/

/-- Under `(C₂)`, the Weierstrass invariant `g₂` of `R₁` equals `g₂ₕ = c₁⁴ / 12`. -/
theorem weierstrassG2_r1Poly_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    weierstrassG2 (r1Poly a c₁ c₂ c₃) = g2h c₁ := by
  have hc₂ := condC2_c2_ne_zero hC; obtain ⟨_, hc₃, _⟩ := condC2_iff.mp hC
  rw [r1Poly_def, weierstrassG2_binomial, r1Alpha_def, r1Beta_def, r1Gamma_def, r1Delta_def,
    g2h_def, hc₃, condC2_a_eq hC]; field_simp; ring

/-- Under `(C₂)`, the Weierstrass invariant `g₃` of `R₁` equals `g₃ₕ = -c₁⁶ / 216`. -/
theorem weierstrassG3_r1Poly_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    weierstrassG3 (r1Poly a c₁ c₂ c₃) = g3h c₁ := by
  have hc₂ := condC2_c2_ne_zero hC; obtain ⟨_, hc₃, _⟩ := condC2_iff.mp hC
  rw [r1Poly_def, weierstrassG3_binomial, r1Alpha_def, r1Beta_def, r1Gamma_def, r1Delta_def,
    g3h_def, hc₃, condC2_a_eq hC]; field_simp; ring

/-- Under `(C₂)`, the Weierstrass discriminant of `R₁` vanishes. -/
theorem weierstrassDisc_r1Poly_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    weierstrassDisc (r1Poly a c₁ c₂ c₃) = 0 := by
  rw [weierstrassDisc_def, weierstrassG2_r1Poly_of_condC2 hC, weierstrassG3_r1Poly_of_condC2 hC,
    g2h_def, g3h_def]; ring

/-- Counterexample witnessing `-c₁⁶ / 256` fails `Δₕ = 0` for all `c₁ ≠ 0`. -/
theorem g3hPaperErratum_disc_ne_zero {c₁ : ℝ} (hc₁ : c₁ ≠ 0) :
    g2h c₁ ^ 3 - 27 * g3hPaperErratum c₁ ^ 2 ≠ 0 := by
  rw [g2h_def, g3hPaperErratum_def, show (c₁ ^ 4 / 12) ^ 3 - 27 * (-c₁ ^ 6 / 256) ^ 2 =
      c₁ ^ 12 * (18880 / 113246208) by ring]
  exact mul_ne_zero (pow_ne_zero 12 hc₁) (by norm_num)

/-! ### 2. Quartic invariants of `R₂` and radicand factorization -/

/-- Universal coupling identity `4 h · r2Radicand(a, c₁, c₂, c₃, h) = R₁(h)` for all real
parameters. -/
theorem four_mul_h_mul_r2Radicand_eq_r1Eval (a c₁ c₂ c₃ h : ℝ) :
    4 * h * r2Radicand a c₁ c₂ c₃ h = r1Eval a c₁ c₂ c₃ h := by
  rw [r2Radicand_def, r1Eval_def, r1Alpha_def, r1Beta_def, r1Gamma_def, r1Delta_def]; ring

/-- Under `(C₂)`, the radicand inside `δ₂` factors in terms of `(c₁ / (4 c₂)) h`. -/
theorem r2Radicand_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (h : ℝ) :
    r2Radicand a c₁ c₂ c₃ h =
      c₁ * c₂ * (1 - (c₁ / (4 * c₂)) * h) ^ 2 * (2 - (c₁ / (4 * c₂)) * h) := by
  have hc₂ := condC2_c2_ne_zero hC; obtain ⟨_, hc₃, _⟩ := condC2_iff.mp hC
  rw [r2Radicand_def, condC2_a_eq hC, hc₃]; field_simp; ring

/-- Under `(C₂)`, `r2Radicand a c₁ c₂ c₃ h ≥ 0` holds if and only if `h ≤ 8 c₂ / c₁`. -/
theorem r2Radicand_nonneg_iff_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (h : ℝ) :
    0 ≤ r2Radicand a c₁ c₂ c₃ h ↔ h ≤ 8 * c₂ / c₁ := by
  rw [r2Radicand_of_condC2 hC]
  have hmul := condC2_c1_mul_c2_pos hC; have hpos := condC2_c2_div_c1_pos hC
  have hc₁ := condC2_c1_ne_zero hC; have hc₂ := condC2_c2_ne_zero hC
  have hcdiv : 0 < c₁ / (4 * c₂) := by
    rw [show c₁ / (4 * c₂) = 1 / (4 * (c₂ / c₁)) by field_simp]; positivity
  have h2 : 0 ≤ 2 - (c₁ / (4 * c₂)) * h ↔ h ≤ 8 * c₂ / c₁ := by
    rw [show 2 - (c₁ / (4 * c₂)) * h = (c₁ / (4 * c₂)) * (8 * c₂ / c₁ - h) by field_simp; ring,
      mul_nonneg_iff_of_pos_left hcdiv, sub_nonneg]
  refine ⟨fun hr ↦ by_contra fun hlt ↦ ?_, fun hle ↦
    mul_nonneg (mul_nonneg hmul.le (sq_nonneg _)) (h2.mpr hle)⟩
  have hneg : 2 - (c₁ / (4 * c₂)) * h < 0 := lt_of_not_ge fun h0 ↦ hlt (h2.mp h0)
  have hne1 : 1 - (c₁ / (4 * c₂)) * h ≠ 0 := by linarith
  linarith [mul_neg_of_pos_of_neg (mul_pos hmul (sq_pos_of_ne_zero hne1)) hneg]

/-- Under `(C₂)`, the Weierstrass invariant `g₂` of `R₂(·, h)` equals `g₂ₜ = c₁² / 48` for every
`h : ℝ`. -/
theorem weierstrassG2_r2Poly_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (h : ℝ) :
    weierstrassG2 (r2Poly a c₁ c₂ c₃ h) = g2t c₁ := by
  obtain ⟨hc₁sq, _, _⟩ := condC2_iff.mp hC
  rw [r2Poly_def, show (0 : ℝ) = 4 * 0 by ring, weierstrassG2_binomial, r2Alpha_def,
    r2Gamma_def, r2Epsilon_def, g2t_def]
  linear_combination (1 / 16 : ℝ) * hc₁sq

/-- Under `(C₂)` on `0 ≤ r2Radicand a c₁ c₂ c₃ h` (i.e. `h ≤ 8 c₂ / c₁`), the Weierstrass
invariant `g₃` of `R₂(·, h)` equals `g₃ₜ = c₁³ / 1728`. -/
theorem weierstrassG3_r2Poly_of_condC2 {a c₁ c₂ c₃ h : ℝ}
    (hC : CondC2 a c₁ c₂ c₃) (hr : 0 ≤ r2Radicand a c₁ c₂ c₃ h) :
    weierstrassG3 (r2Poly a c₁ c₂ c₃ h) = g3t c₁ := by
  have hc₂ := condC2_c2_ne_zero hC; obtain ⟨_, hc₃, _⟩ := condC2_iff.mp hC
  rw [r2Poly_def, show (0 : ℝ) = 4 * 0 by ring, weierstrassG3_binomial, r2Alpha_def,
    r2Gamma_def, r2Delta_def, r2Epsilon_def, g3t_def,
    show (-(1 / 2 : ℝ) * Real.sqrt (r2Radicand a c₁ c₂ c₃ h)) ^ 2 =
      (1 / 4 : ℝ) * r2Radicand a c₁ c₂ c₃ h by rw [mul_pow, Real.sq_sqrt hr]; ring,
    r2Radicand_def, hc₃, condC2_a_eq hC]
  field_simp; ring

/-- Under `(C₂)` on `0 ≤ r2Radicand a c₁ c₂ c₃ h`, the Weierstrass discriminant of `R₂(·, h)`
vanishes. -/
theorem weierstrassDisc_r2Poly_of_condC2 {a c₁ c₂ c₃ h : ℝ}
    (hC : CondC2 a c₁ c₂ c₃) (hr : 0 ≤ r2Radicand a c₁ c₂ c₃ h) :
    weierstrassDisc (r2Poly a c₁ c₂ c₃ h) = 0 := by
  rw [weierstrassDisc_def, weierstrassG2_r2Poly_of_condC2 hC h,
    weierstrassG3_r2Poly_of_condC2 hC hr, g2t_def, g3t_def]; ring

/-! ### 3. Root-multiplicity factorizations of `R₁` under `(C₂)` and `(C₂^*)` -/

private lemma roots_C_mul_factor4 {a₄ : ℝ} (ha₄ : a₄ ≠ 0) (r₁ r₂ r₃ r₄ : ℝ) :
    (C a₄ * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)).roots = {r₁, r₂, r₃, r₄} := by
  have h1 := mul_ne_zero (C_ne_zero.mpr ha₄) (X_sub_C_ne_zero r₁)
  have h2 := mul_ne_zero h1 (X_sub_C_ne_zero r₂); have h3 := mul_ne_zero h2 (X_sub_C_ne_zero r₃)
  rw [roots_mul (mul_ne_zero h3 (X_sub_C_ne_zero r₄)), roots_mul h3, roots_mul h2,
    roots_mul h1, roots_C, zero_add, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C,
    roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

private lemma multiset_count_four_eq {r₁ r₂ r₃ : ℝ} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃)
    (h23 : r₂ ≠ r₃) :
    Multiset.count r₁ ({r₁, r₂, r₃, r₃} : Multiset ℝ) = 1 ∧
      Multiset.count r₂ ({r₁, r₂, r₃, r₃} : Multiset ℝ) = 1 ∧
      Multiset.count r₃ ({r₁, r₂, r₃, r₃} : Multiset ℝ) = 2 := by
  classical
  simp [Multiset.insert_eq_cons, h12, h13, h23, h12.symm, h13.symm, h23.symm]

/-- Under `(C₂)`, `R₁(h)` factors into a simple root at `0`, a double root at `4 c₂ / c₁`, and a
simple root at `8 c₂ / c₁`. -/
theorem r1Poly_eq_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    r1Poly a c₁ c₂ c₃ =
      C (r1Alpha a) * X * (X - C (4 * c₂ / c₁)) ^ 2 * (X - C (8 * c₂ / c₁)) := by
  have hc₁ := condC2_c1_ne_zero hC; have hc₂ := condC2_c2_ne_zero hC
  obtain ⟨_, hc₃, _⟩ := condC2_iff.mp hC
  rw [r1Poly_def, show C (r1Alpha a) * X * (X - C (4 * c₂ / c₁)) ^ 2 * (X - C (8 * c₂ / c₁)) =
      C (r1Alpha a) * (X - C 0) * (X - C (4 * c₂ / c₁)) * (X - C (4 * c₂ / c₁)) *
        (X - C (8 * c₂ / c₁)) by simp only [C_0, sub_zero]; ring,
    C_mul_prod_four_X_sub_C_eq, quarticPoly_eq_iff, r1Alpha_def, r1Beta_def,
    r1Gamma_def, r1Delta_def, condC2_a_eq hC, hc₃]
  refine ⟨rfl, ?_, ?_, ?_, by ring⟩ <;> (field_simp; ring)

/-- Under `(C₂)`, `0` and `8 c₂ / c₁` are simple roots and `4 c₂ / c₁` is a double root
of `R₁`. -/
theorem r1Poly_multiplicities_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    (r1Poly a c₁ c₂ c₃).rootMultiplicity 0 = 1 ∧
      (r1Poly a c₁ c₂ c₃).rootMultiplicity (8 * c₂ / c₁) = 1 ∧
      (r1Poly a c₁ c₂ c₃).rootMultiplicity (4 * c₂ / c₁) = 2 := by
  classical
  have halpha : r1Alpha a ≠ 0 := by
    rw [r1Alpha_def]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (condC2_a_ne_zero hC))
  have hroots : (r1Poly a c₁ c₂ c₃).roots = {0, 8 * c₂ / c₁, 4 * c₂ / c₁, 4 * c₂ / c₁} := by
    rw [r1Poly_eq_of_condC2 hC, show C (r1Alpha a) * X * (X - C (4 * c₂ / c₁)) ^ 2 *
        (X - C (8 * c₂ / c₁)) = C (r1Alpha a) * (X - C 0) * (X - C (8 * c₂ / c₁)) *
          (X - C (4 * c₂ / c₁)) * (X - C (4 * c₂ / c₁)) by simp only [C_0, sub_zero]; ring]
    exact roots_C_mul_factor4 halpha _ _ _ _
  have hpos := condC2_c2_div_c1_pos hC
  simp only [← Polynomial.count_roots, hroots]
  exact multiset_count_four_eq (by rw [mul_div_assoc]; linarith)
    (by rw [mul_div_assoc]; linarith) (by rw [mul_div_assoc, mul_div_assoc]; linarith)

/-- Under `(C₂)`, `0` is a simple root of `R₁`. -/
theorem r1Poly_rootMultiplicity_zero_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    (r1Poly a c₁ c₂ c₃).rootMultiplicity 0 = 1 :=
  (r1Poly_multiplicities_of_condC2 hC).1

/-- Under `(C₂)`, `8 c₂ / c₁` is a simple root of `R₁`. -/
theorem r1Poly_rootMultiplicity_upper_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    (r1Poly a c₁ c₂ c₃).rootMultiplicity (8 * c₂ / c₁) = 1 :=
  (r1Poly_multiplicities_of_condC2 hC).2.1

/-- Under `(C₂)`, `4 c₂ / c₁` is a double root of `R₁`. -/
theorem r1Poly_rootMultiplicity_double_of_condC2 {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    (r1Poly a c₁ c₂ c₃).rootMultiplicity (4 * c₂ / c₁) = 2 :=
  (r1Poly_multiplicities_of_condC2 hC).2.2

/-- Under `(C₂^*)`, `R₁(h)` factors into a simple root at `0` and a triple root at `4 c₂ / c₁`. -/
theorem r1Poly_eq_of_condC2Star {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) :
    r1Poly a c₁ c₂ c₃ = C (r1Alpha a) * X * (X - C (4 * c₂ / c₁)) ^ 3 := by
  have hc₁ := condC2Star_c1_ne_zero hC; have hc₂ := condC2Star_c2_ne_zero hC
  obtain ⟨ha, hc₃, _⟩ := condC2Star_iff.mp hC
  rw [r1Poly_def, show C (r1Alpha a) * X * (X - C (4 * c₂ / c₁)) ^ 3 =
      C (r1Alpha a) * (X - C 0) * (X - C (4 * c₂ / c₁)) * (X - C (4 * c₂ / c₁)) *
        (X - C (4 * c₂ / c₁)) by simp only [C_0, sub_zero]; ring,
    C_mul_prod_four_X_sub_C_eq, quarticPoly_eq_iff, r1Alpha_def, r1Beta_def,
    r1Gamma_def, r1Delta_def, ha, hc₃]
  refine ⟨rfl, ?_, ?_, ?_, by ring⟩ <;> (field_simp; ring)

private lemma r1Poly_roots_of_condC2Star {a c₁ c₂ c₃ : ℝ} (hC : CondC2Star a c₁ c₂ c₃) :
    (r1Poly a c₁ c₂ c₃).roots = {0, 4 * c₂ / c₁, 4 * c₂ / c₁, 4 * c₂ / c₁} := by
  have halpha : r1Alpha a ≠ 0 := by
    rw [r1Alpha_def]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (condC2Star_a_ne_zero hC))
  rw [r1Poly_eq_of_condC2Star hC, show C (r1Alpha a) * X * (X - C (4 * c₂ / c₁)) ^ 3 =
      C (r1Alpha a) * (X - C 0) * (X - C (4 * c₂ / c₁)) * (X - C (4 * c₂ / c₁)) *
        (X - C (4 * c₂ / c₁)) by simp only [C_0, sub_zero]; ring]
  exact roots_C_mul_factor4 halpha _ _ _ _

/-- Under `(C₂^*)`, `0` is a simple root of `R₁`. -/
theorem r1Poly_rootMultiplicity_zero_of_condC2Star {a c₁ c₂ c₃ : ℝ}
    (hC : CondC2Star a c₁ c₂ c₃) : (r1Poly a c₁ c₂ c₃).rootMultiplicity 0 = 1 := by
  classical
  have hne : (0 : ℝ) ≠ 4 * c₂ / c₁ := by
    rw [mul_div_assoc]; linarith [condC2Star_c2_div_c1_pos hC]
  rw [← Polynomial.count_roots, r1Poly_roots_of_condC2Star hC]
  simp [Multiset.insert_eq_cons, hne]

/-- Under `(C₂^*)`, `4 c₂ / c₁` is a triple root of `R₁`. -/
theorem r1Poly_rootMultiplicity_triple_of_condC2Star {a c₁ c₂ c₃ : ℝ}
    (hC : CondC2Star a c₁ c₂ c₃) :
    (r1Poly a c₁ c₂ c₃).rootMultiplicity (4 * c₂ / c₁) = 3 := by
  classical
  have hne : (4 * c₂ / c₁ : ℝ) ≠ 0 := by
    rw [mul_div_assoc]; linarith [condC2Star_c2_div_c1_pos hC]
  rw [← Polynomial.count_roots, r1Poly_roots_of_condC2Star hC]
  simp [Multiset.insert_eq_cons, hne]

/-! ### 4. Cubic resolvent and roots of `R₂(·, 0) = 0` -/

/-- Monicization of `R₂(·, 0)` as a depressed monic quartic when `a ≠ 0`. -/
theorem r2Poly_zero_eq_C_mul_depressed {a c₁ c₂ c₃ : ℝ} (ha : a ≠ 0) :
    r2Poly a c₁ c₂ c₃ 0 =
      C (-a / 2) * (X ^ 4 + C (-2 * c₁ / a) * X ^ 2 +
        C (4 * Real.sqrt c₃ / a) * X + C (-4 * c₂ / a)) := by
  rw [r2Poly_def, r2Alpha_def, r2Gamma_def, r2Delta_def, r2Radicand_def, r2Epsilon_def,
    show c₃ - (c₁ ^ 2 + 4 * a * c₂) * 0 + 4 * a * c₁ * 0 ^ 2 - 4 * a ^ 2 * 0 ^ 3 = c₃ by ring,
    show C (-a / 2) * (X ^ 4 + C (-2 * c₁ / a) * X ^ 2 +
        C (4 * Real.sqrt c₃ / a) * X + C (-4 * c₂ / a)) =
      quarticPoly (-a / 2) 0 ((-a / 2) * (-2 * c₁ / a))
        ((-a / 2) * (4 * Real.sqrt c₃ / a)) ((-a / 2) * (-4 * c₂ / a)) by
      simp only [quarticPoly_def, C_0, C_mul]; ring,
    quarticPoly_eq_iff]
  refine ⟨rfl, rfl, by field_simp; ring, by field_simp, by field_simp; ring⟩

/-- Exact bridge relating `weierstrassDisc (r2Poly a c₁ c₂ c₃ 0)` to the discriminant of
`Polynomial.ferrariResolventCubic`. -/
theorem weierstrassDisc_r2Poly_zero_eq_ferrari {a c₁ c₂ c₃ : ℝ} (ha : a ≠ 0) :
    weierstrassDisc (r2Poly a c₁ c₂ c₃ 0) =
      (-a / 2) ^ 6 / 256 *
        (ferrariResolventCubic (-2 * c₁ / a) (4 * Real.sqrt c₃ / a) (-4 * c₂ / a)).discr := by
  rw [weierstrassDisc_eq_quarticPolyDisc, r2Poly_zero_eq_C_mul_depressed ha,
    quarticPolyDisc_C_mul,
    show X ^ 4 + C (-2 * c₁ / a) * X ^ 2 + C (4 * Real.sqrt c₃ / a) * X + C (-4 * c₂ / a) =
        quarticPoly 1 0 (-2 * c₁ / a) (4 * Real.sqrt c₃ / a) (-4 * c₂ / a) by
      simp only [quarticPoly_def, C_1, C_0]; ring,
    quarticPolyDisc_quarticPoly, discr_ferrariResolventCubic]
  ring

/-- Under `(C₂)`, the Ferrari–Euler resolvent cubic of `R₂(·, 0)` factors into a simple root at
`32 c₂ / c₁` and a double root at `16 c₂ / c₁`. -/
theorem ferrariResolventCubic_r2Poly_zero_toPoly {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    (ferrariResolventCubic (-2 * c₁ / a) (4 * Real.sqrt c₃ / a) (-4 * c₂ / a)).toPoly =
      (X - C (32 * c₂ / c₁)) * (X - C (16 * c₂ / c₁)) ^ 2 := by
  have hc₁ := condC2_c1_ne_zero hC; have hc₂ := condC2_c2_ne_zero hC
  have ha := condC2_a_ne_zero hC; have ha_eq := condC2_a_eq hC
  obtain ⟨_, hc₃, hc₃pos⟩ := condC2_iff.mp hC
  have hb : 2 * (-2 * c₁ / a) = -(32 * c₂ / c₁ + 2 * (16 * c₂ / c₁)) := by
    rw [ha_eq]; field_simp; ring
  have hc : (-2 * c₁ / a) ^ 2 - 4 * (-4 * c₂ / a) =
      2 * (32 * c₂ / c₁) * (16 * c₂ / c₁) + (16 * c₂ / c₁) ^ 2 := by
    rw [ha_eq]; field_simp; ring
  have hd : (4 * Real.sqrt c₃ / a) ^ 2 = (32 * c₂ / c₁) * (16 * c₂ / c₁) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hc₃pos.le, hc₃, ha_eq]; field_simp; ring
  have hpoly : ∀ p q : ℝ, (X - C p) * (X - C q) ^ 2 =
      X ^ 3 + C (-(p + 2 * q)) * X ^ 2 + C (2 * p * q + q ^ 2) * X - C (p * q ^ 2) := by
    intro p q; simp only [C_neg, C_add, C_mul, C_pow, C_ofNat]; ring
  rw [toPoly_ferrariResolventCubic, hpoly, hb, hc, hd]

/-- Under `(C₂)`, the Ferrari–Euler resolvent cubic of `R₂(·, 0)` has zero discriminant. -/
theorem ferrariResolventCubic_r2Poly_zero_discr {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    (ferrariResolventCubic (-2 * c₁ / a) (4 * Real.sqrt c₃ / a) (-4 * c₂ / a)).discr = 0 := by
  have ha := condC2_a_ne_zero hC
  have h0 : weierstrassDisc (r2Poly a c₁ c₂ c₃ 0) = 0 := by
    apply weierstrassDisc_r2Poly_of_condC2 hC
    rw [r2Radicand_def]; obtain ⟨_, _, hc₃pos⟩ := condC2_iff.mp hC; linarith
  rw [weierstrassDisc_r2Poly_zero_eq_ferrari ha] at h0
  exact (mul_eq_zero.mp h0).resolve_left
    (div_ne_zero (pow_ne_zero 6 (fun h ↦ ha (by linarith))) (by norm_num))

/-- Counterexample refuting the printed coefficient `-4 c₁² / a` in the cubic resolvent:
`(1, 2, 1/4, 1)` satisfies `(C₂)` yet gives a non-zero cubic discriminant. -/
theorem eq19_printed_resolvent_discr_ne_zero :
    let a : ℝ := 1; let c₁ : ℝ := 2; let c₂ : ℝ := 1 / 4; let c₃ : ℝ := 1
    CondC2 a c₁ c₂ c₃ ∧
      (⟨1, -4 * c₁ ^ 2 / a, 4 * c₁ ^ 2 / a ^ 2 + 16 * c₂ / a,
        -16 * c₃ / a ^ 2⟩ : Cubic ℝ).discr ≠ 0 := by
  refine ⟨condC2_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  simp only [Cubic.discr]; norm_num

/-! #### Roots and multiplicities of `R₂(·, 0)` -/

private lemma condC2_c1_pos_iff_c2_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    0 < c₁ ↔ 0 < c₂ :=
  ⟨fun h ↦ pos_of_mul_pos_right (condC2_c1_mul_c2_pos hC) h.le,
   fun h ↦ pos_of_mul_pos_left (condC2_c1_mul_c2_pos hC) h.le⟩

private lemma condC2_sqrt_c3_sign {a c₁ c₂ c₃ ε : ℝ} (hC : CondC2 a c₁ c₂ c₃) (hε : ε ^ 2 = 1)
    (hnonneg : 0 ≤ ε * c₁) :
    Real.sqrt c₃ = ε * Real.sqrt 2 * c₁ * Real.sqrt (c₂ / c₁) := by
  obtain ⟨_, hc₃, _⟩ := condC2_iff.mp hC; have hc₁ := condC2_c1_ne_zero hC
  have hsq : (ε * Real.sqrt 2 * c₁ * Real.sqrt (c₂ / c₁)) ^ 2 = c₃ := by
    rw [mul_pow, mul_pow, mul_pow, hε, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (condC2_c2_div_c1_pos hC).le, hc₃]; field_simp
  rw [← hsq, show ε * Real.sqrt 2 * c₁ * Real.sqrt (c₂ / c₁) =
      Real.sqrt 2 * (ε * c₁) * Real.sqrt (c₂ / c₁) by ring,
    Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hnonneg) (Real.sqrt_nonneg _))]

private lemma r2Poly_zero_vieta_alg {c₁ c₂ u s2 ε : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hu : u ^ 2 = c₂ / c₁) (hs2 : s2 ^ 2 = 2) (hε : ε ^ 2 = 1) :
    let a := c₁ ^ 2 / (16 * c₂)
    let r₁ := -2 * ε * (s2 - 2) * u
    let r₂ := -2 * ε * (s2 + 2) * u
    let r₃ := 2 * ε * s2 * u
    ((-a / 2) * (-2 * c₁ / a) =
        (-a / 2) * (r₁ * r₂ + r₁ * r₃ + r₁ * r₃ + r₂ * r₃ + r₂ * r₃ + r₃ * r₃)) ∧
      ((-a / 2) * (4 * (ε * s2 * c₁ * u) / a) =
        -(-a / 2) * (r₁ * r₂ * r₃ + r₁ * r₂ * r₃ + r₁ * r₃ * r₃ + r₂ * r₃ * r₃)) ∧
      ((-a / 2) * (-4 * c₂ / a) = (-a / 2) * (r₁ * r₂ * r₃ * r₃)) := by
  intro a r₁ r₂ r₃
  have hs4 : s2 ^ 4 = 4 := by linear_combination (s2 ^ 2 + 2) * hs2
  have hε3 : ε ^ 3 = ε := by linear_combination ε * hε
  have hε4 : ε ^ 4 = 1 := by linear_combination (ε ^ 2 + 1) * hε
  have hu4 : u ^ 4 = (c₂ / c₁) ^ 2 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu]
  refine ⟨?_, ?_, ?_⟩
  · rw [show r₁ * r₂ + r₁ * r₃ + r₁ * r₃ + r₂ * r₃ + r₂ * r₃ + r₃ * r₃ =
        4 * ε ^ 2 * u ^ 2 * (-4 - 2 * s2 ^ 2) by dsimp [r₁, r₂, r₃]; ring,
      hε, hu, hs2]; dsimp [a]; field_simp; ring
  · rw [show r₁ * r₂ * r₃ + r₁ * r₂ * r₃ + r₁ * r₃ * r₃ + r₂ * r₃ * r₃ =
        -64 * ε ^ 3 * s2 * u ^ 3 by dsimp [r₁, r₂, r₃]; ring,
      hε3, show u ^ 3 = u ^ 2 * u by ring, hu]; dsimp [a]; field_simp; ring
  · rw [show r₁ * r₂ * r₃ * r₃ = 16 * ε ^ 4 * u ^ 4 * (s2 ^ 4 - 4 * s2 ^ 2) by
        dsimp [r₁, r₂, r₃]; ring, hε4, hu4, hs4, hs2]; dsimp [a]; field_simp; ring

private lemma r2Poly_zero_eq_aux {a c₁ c₂ c₃ ε : ℝ} (hC : CondC2 a c₁ c₂ c₃) (hε : ε ^ 2 = 1)
    (hsqrt : Real.sqrt c₃ = ε * Real.sqrt 2 * c₁ * Real.sqrt (c₂ / c₁)) :
    let u := Real.sqrt (c₂ / c₁)
    r2Poly a c₁ c₂ c₃ 0 =
      C (-a / 2) * (X - C (-2 * ε * (Real.sqrt 2 - 2) * u)) *
        (X - C (-2 * ε * (Real.sqrt 2 + 2) * u)) * (X - C (2 * ε * Real.sqrt 2 * u)) ^ 2 := by
  intro u; have ha := condC2_a_ne_zero hC
  have hv := r2Poly_zero_vieta_alg (condC2_c1_ne_zero hC) (condC2_c2_ne_zero hC)
    (Real.sq_sqrt (condC2_c2_div_c1_pos hC).le) (Real.sq_sqrt (by norm_num)) hε
  rw [show C (-a / 2) * (X - C (-2 * ε * (Real.sqrt 2 - 2) * u)) *
        (X - C (-2 * ε * (Real.sqrt 2 + 2) * u)) * (X - C (2 * ε * Real.sqrt 2 * u)) ^ 2 =
      C (-a / 2) * (X - C (-2 * ε * (Real.sqrt 2 - 2) * u)) *
        (X - C (-2 * ε * (Real.sqrt 2 + 2) * u)) *
        (X - C (2 * ε * Real.sqrt 2 * u)) * (X - C (2 * ε * Real.sqrt 2 * u)) by ring,
    C_mul_prod_four_X_sub_C_eq, r2Poly_zero_eq_C_mul_depressed ha,
    show C (-a / 2) * (X ^ 4 + C (-2 * c₁ / a) * X ^ 2 +
        C (4 * Real.sqrt c₃ / a) * X + C (-4 * c₂ / a)) =
      quarticPoly (-a / 2) 0 ((-a / 2) * (-2 * c₁ / a))
        ((-a / 2) * (4 * Real.sqrt c₃ / a)) ((-a / 2) * (-4 * c₂ / a)) by
      simp only [quarticPoly_def, C_0, C_mul]; ring,
    quarticPoly_eq_iff, hsqrt, condC2_a_eq hC]
  refine ⟨rfl, by ring, hv.1, ?_, hv.2.2⟩
  convert hv.2.1 using 2

private lemma sqrt2_roots_distinct {u ε : ℝ} (hu : 0 < u) (hε : ε ≠ 0) :
    -2 * ε * (Real.sqrt 2 - 2) * u ≠ -2 * ε * (Real.sqrt 2 + 2) * u ∧
      -2 * ε * (Real.sqrt 2 - 2) * u ≠ 2 * ε * Real.sqrt 2 * u ∧
      -2 * ε * (Real.sqrt 2 + 2) * u ≠ 2 * ε * Real.sqrt 2 * u := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1 - Real.sqrt 2 : ℝ) ≠ 0 := fun h ↦ by nlinarith
  have h2 : (1 + Real.sqrt 2 : ℝ) ≠ 0 := by linarith [Real.sqrt_nonneg 2]
  have hne : ε * u ≠ 0 := mul_ne_zero hε hu.ne'
  refine ⟨fun h ↦ hne (by linear_combination h / 8),
    fun h ↦ mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) h1) hne
      (by linear_combination h),
    fun h ↦ mul_ne_zero (mul_ne_zero (by norm_num : (-4 : ℝ) ≠ 0) h2) hne
      (by linear_combination h)⟩

private lemma r2Poly_zero_multiplicities_aux {a c₁ c₂ c₃ ε : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (hε : ε ^ 2 = 1) (hsqrt : Real.sqrt c₃ = ε * Real.sqrt 2 * c₁ * Real.sqrt (c₂ / c₁)) :
    let u := Real.sqrt (c₂ / c₁)
    (r2Poly a c₁ c₂ c₃ 0).rootMultiplicity (-2 * ε * (Real.sqrt 2 - 2) * u) = 1 ∧
      (r2Poly a c₁ c₂ c₃ 0).rootMultiplicity (-2 * ε * (Real.sqrt 2 + 2) * u) = 1 ∧
      (r2Poly a c₁ c₂ c₃ 0).rootMultiplicity (2 * ε * Real.sqrt 2 * u) = 2 := by
  classical
  intro u
  have ha : -a / 2 ≠ 0 := fun h ↦ condC2_a_ne_zero hC (by linarith)
  have hε0 : ε ≠ 0 := fun h ↦ by rw [h] at hε; norm_num at hε
  have hroots : (r2Poly a c₁ c₂ c₃ 0).roots =
      {-2 * ε * (Real.sqrt 2 - 2) * u, -2 * ε * (Real.sqrt 2 + 2) * u,
        2 * ε * Real.sqrt 2 * u, 2 * ε * Real.sqrt 2 * u} := by
    rw [r2Poly_zero_eq_aux hC hε hsqrt,
      show C (-a / 2) * (X - C (-2 * ε * (Real.sqrt 2 - 2) * u)) *
          (X - C (-2 * ε * (Real.sqrt 2 + 2) * u)) * (X - C (2 * ε * Real.sqrt 2 * u)) ^ 2 =
        C (-a / 2) * (X - C (-2 * ε * (Real.sqrt 2 - 2) * u)) *
          (X - C (-2 * ε * (Real.sqrt 2 + 2) * u)) *
          (X - C (2 * ε * Real.sqrt 2 * u)) * (X - C (2 * ε * Real.sqrt 2 * u)) by ring]
    exact roots_C_mul_factor4 ha _ _ _ _
  obtain ⟨h13, h12, h32⟩ := sqrt2_roots_distinct (Real.sqrt_pos.mpr (condC2_c2_div_c1_pos hC)) hε0
  simp only [← Polynomial.count_roots, hroots]
  exact multiset_count_four_eq h13 h12 h32

/-- Under `(C₂)` with `c₂ > 0` (`c₁ > 0`), `R₂(·, 0)` factors into two simple roots
`-2(√2 ± 2)√(c₂/c₁)` and one double root `2√2√(c₂/c₁)`. -/
theorem r2Poly_zero_eq_of_condC2_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (hc₂ : 0 < c₂) :
    let u := Real.sqrt (c₂ / c₁)
    r2Poly a c₁ c₂ c₃ 0 =
      C (-a / 2) * (X - C (-2 * (Real.sqrt 2 - 2) * u)) *
        (X - C (-2 * (Real.sqrt 2 + 2) * u)) * (X - C (2 * Real.sqrt 2 * u)) ^ 2 := by
  have hc₁ : 0 ≤ 1 * c₁ := by rw [one_mul]; exact ((condC2_c1_pos_iff_c2_pos hC).mpr hc₂).le
  simpa only [mul_one, one_mul] using
    r2Poly_zero_eq_aux hC (by norm_num : (1 : ℝ) ^ 2 = 1)
      (condC2_sqrt_c3_sign hC (by norm_num) hc₁)

/-- Characterization of roots of `R₂(f, 0) = 0` under `(C₂)` when `c₂ > 0`. -/
theorem r2Eval_zero_eq_zero_iff_of_condC2_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (hc₂ : 0 < c₂) (f : ℝ) :
    r2Eval a c₁ c₂ c₃ 0 f = 0 ↔
      f = -2 * (Real.sqrt 2 - 2) * Real.sqrt (c₂ / c₁) ∨
        f = -2 * (Real.sqrt 2 + 2) * Real.sqrt (c₂ / c₁) ∨
        f = 2 * Real.sqrt 2 * Real.sqrt (c₂ / c₁) := by
  have ha : -a / 2 ≠ 0 := fun h ↦ condC2_a_ne_zero hC (by linarith)
  rw [← r2Poly_eval, r2Poly_zero_eq_of_condC2_pos hC hc₂]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero, ha, false_or,
    sq_eq_zero_iff, sub_eq_zero, or_assoc]

/-- Root multiplicities `(1, 1, 2)` of `R₂(·, 0)` under `(C₂)` when `c₂ > 0`. -/
theorem r2Poly_zero_multiplicities_of_condC2_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (hc₂ : 0 < c₂) :
    let u := Real.sqrt (c₂ / c₁)
    (r2Poly a c₁ c₂ c₃ 0).rootMultiplicity (-2 * (Real.sqrt 2 - 2) * u) = 1 ∧
      (r2Poly a c₁ c₂ c₃ 0).rootMultiplicity (-2 * (Real.sqrt 2 + 2) * u) = 1 ∧
      (r2Poly a c₁ c₂ c₃ 0).rootMultiplicity (2 * Real.sqrt 2 * u) = 2 := by
  have hc₁ : 0 ≤ 1 * c₁ := by rw [one_mul]; exact ((condC2_c1_pos_iff_c2_pos hC).mpr hc₂).le
  simpa only [mul_one, one_mul] using
    r2Poly_zero_multiplicities_aux hC (by norm_num : (1 : ℝ) ^ 2 = 1)
      (condC2_sqrt_c3_sign hC (by norm_num) hc₁)

/-- Under `(C₂)` with `c₂ < 0` (`c₁ < 0`), `R₂(·, 0)` factors into two simple roots
`2(√2 ± 2)√(c₂/c₁)` and one double root `-2√2√(c₂/c₁)`. -/
theorem r2Poly_zero_eq_of_condC2_neg {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (hc₂ : c₂ < 0) :
    let u := Real.sqrt (c₂ / c₁)
    r2Poly a c₁ c₂ c₃ 0 =
      C (-a / 2) * (X - C (2 * (Real.sqrt 2 - 2) * u)) *
        (X - C (2 * (Real.sqrt 2 + 2) * u)) * (X - C (-2 * Real.sqrt 2 * u)) ^ 2 := by
  have hc₁ : 0 ≤ (-1) * c₁ := by linarith [(condC2_c1_pos_iff_c2_pos hC).not.mpr hc₂.not_gt]
  have h := r2Poly_zero_eq_aux hC (by norm_num : (-1 : ℝ) ^ 2 = 1)
    (condC2_sqrt_c3_sign hC (by norm_num) hc₁)
  rwa [show -2 * (-1 : ℝ) * (Real.sqrt 2 - 2) = 2 * (Real.sqrt 2 - 2) by ring,
    show -2 * (-1 : ℝ) * (Real.sqrt 2 + 2) = 2 * (Real.sqrt 2 + 2) by ring,
    show 2 * (-1 : ℝ) * Real.sqrt 2 = -2 * Real.sqrt 2 by ring] at h

/-- Characterization of roots of `R₂(f, 0) = 0` under `(C₂)` when `c₂ < 0`. -/
theorem r2Eval_zero_eq_zero_iff_of_condC2_neg {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (hc₂ : c₂ < 0) (f : ℝ) :
    r2Eval a c₁ c₂ c₃ 0 f = 0 ↔
      f = 2 * (Real.sqrt 2 - 2) * Real.sqrt (c₂ / c₁) ∨
        f = 2 * (Real.sqrt 2 + 2) * Real.sqrt (c₂ / c₁) ∨
        f = -2 * Real.sqrt 2 * Real.sqrt (c₂ / c₁) := by
  have ha : -a / 2 ≠ 0 := fun h ↦ condC2_a_ne_zero hC (by linarith)
  rw [← r2Poly_eval, r2Poly_zero_eq_of_condC2_neg hC hc₂]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero, ha, false_or,
    sq_eq_zero_iff, sub_eq_zero, or_assoc]

/-- Root multiplicities `(1, 1, 2)` of `R₂(·, 0)` under `(C₂)` when `c₂ < 0`, refuting Eq. (21)'s
claim that `-2√2 √(c₂ / c₁)` is a simple root. -/
theorem r2Poly_zero_multiplicities_of_condC2_neg {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    (hc₂ : c₂ < 0) :
    let u := Real.sqrt (c₂ / c₁)
    (r2Poly a c₁ c₂ c₃ 0).rootMultiplicity (2 * (Real.sqrt 2 - 2) * u) = 1 ∧
      (r2Poly a c₁ c₂ c₃ 0).rootMultiplicity (2 * (Real.sqrt 2 + 2) * u) = 1 ∧
      (r2Poly a c₁ c₂ c₃ 0).rootMultiplicity (-2 * Real.sqrt 2 * u) = 2 := by
  have hc₁ : 0 ≤ (-1) * c₁ := by linarith [(condC2_c1_pos_iff_c2_pos hC).not.mpr hc₂.not_gt]
  have h := r2Poly_zero_multiplicities_aux hC (by norm_num : (-1 : ℝ) ^ 2 = 1)
    (condC2_sqrt_c3_sign hC (by norm_num) hc₁)
  rwa [show -2 * (-1 : ℝ) * (Real.sqrt 2 - 2) = 2 * (Real.sqrt 2 - 2) by ring,
    show -2 * (-1 : ℝ) * (Real.sqrt 2 + 2) = 2 * (Real.sqrt 2 + 2) by ring,
    show 2 * (-1 : ℝ) * Real.sqrt 2 = -2 * Real.sqrt 2 by ring] at h

/-- Explicit refutation of Eq. (21): for `c₂ < 0` under `(C₂)`, `-2√2 √(c₂ / c₁)` has root
multiplicity `2` in `R₂(·, 0)`. -/
theorem r2Poly_zero_rootMultiplicity_double_of_condC2_neg {a c₁ c₂ c₃ : ℝ}
    (hC : CondC2 a c₁ c₂ c₃) (hc₂ : c₂ < 0) :
    (r2Poly a c₁ c₂ c₃ 0).rootMultiplicity (-2 * Real.sqrt 2 * Real.sqrt (c₂ / c₁)) = 2 :=
  (r2Poly_zero_multiplicities_of_condC2_neg hC hc₂).2.2

/-! ### 5. Global `R₂(f₀(z), z) = 0` and denominator criterion `K` -/

private lemma cosh_half (x : ℝ) : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
  have h := Real.cosh_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring, Real.cosh_sq'] at h; linarith

private lemma sqrt_one_add_cosh_half (x : ℝ) :
    Real.sqrt (1 + Real.cosh x) = Real.sqrt 2 * Real.cosh (x / 2) := by
  rw [show 1 + Real.cosh x = (Real.sqrt 2 * Real.cosh (x / 2)) ^ 2 by
      rw [cosh_half, mul_pow, Real.cosh_sq', Real.sq_sqrt (by norm_num)]; ring,
    Real.sqrt_sq (by positivity)]

/-- Exact factorization of `r2Radicand` evaluated along `hSol c₁ c₂ z` under `(C₂)`. -/
theorem r2Radicand_hSol_eq {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    r2Radicand a c₁ c₂ c₃ (hSol c₁ c₂ z) =
      2 * c₁ * c₂ * Real.cosh (c₁ * z / 2) ^ 2 / Real.cosh (c₁ * z) ^ 3 := by
  have hc₁ := condC2_c1_ne_zero hC; have hc₂ := condC2_c2_ne_zero hC
  have hC_pos := Real.cosh_pos (c₁ * z)
  rw [r2Radicand_of_condC2 hC, hSol_def]; field_simp
  rw [cosh_half (c₁ * z), Real.cosh_sq' (c₁ * z / 2)]; ring

/-- Along `hSol c₁ c₂ z` under `(C₂)`, `r2Radicand` is strictly positive for all `z : ℝ`. -/
theorem r2Radicand_hSol_pos {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    0 < r2Radicand a c₁ c₂ c₃ (hSol c₁ c₂ z) := by
  rw [r2Radicand_hSol_eq hC z, show 2 * c₁ * c₂ = 2 * (c₁ * c₂) by ring]
  have := condC2_c1_mul_c2_pos hC; positivity

private lemma sqrt_r2Radicand_hSol {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    Real.sqrt (r2Radicand a c₁ c₂ c₃ (hSol c₁ c₂ z)) =
      Real.sqrt 2 * |c₁| * Real.sqrt (c₂ / c₁) * Real.cosh (c₁ * z / 2) /
        (Real.cosh (c₁ * z) * Real.sqrt (Real.cosh (c₁ * z))) := by
  rw [r2Radicand_hSol_eq hC z]
  have hc₁ := condC2_c1_ne_zero hC; have hC_pos := Real.cosh_pos (c₁ * z)
  have hsq : (Real.sqrt 2 * |c₁| * Real.sqrt (c₂ / c₁) * Real.cosh (c₁ * z / 2) /
      (Real.cosh (c₁ * z) * Real.sqrt (Real.cosh (c₁ * z)))) ^ 2 =
      2 * c₁ * c₂ * Real.cosh (c₁ * z / 2) ^ 2 / Real.cosh (c₁ * z) ^ 3 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs,
      Real.sq_sqrt (condC2_c2_div_c1_pos hC).le, Real.sq_sqrt hC_pos.le]; field_simp
  rw [← hsq, Real.sqrt_sq (by positivity)]

private lemma r2Eval_f0Sol_alg {c₁ c₂ u s2 ch sh C W ε : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hC : C ≠ 0) (hW : W ^ 2 = C) (hu : u ^ 2 = c₂ / c₁) (hs2 : s2 ^ 2 = 2)
    (hCeq : C = 1 + 2 * sh ^ 2) (hcheq : ch ^ 2 = 1 + sh ^ 2) (hε : ε ^ 2 = 1) :
    -((c₁ ^ 2 / (16 * c₂)) / 2) * (-2 * ε * u * ((s2 * ch + 2 * ε) / W)) ^ 4 +
      6 * ((c₁ - 3 * (c₁ ^ 2 / (16 * c₂)) * ((8 * c₂ / c₁) * sh ^ 2 / C)) / 6) *
        (-2 * ε * u * ((s2 * ch + 2 * ε) / W)) ^ 2 +
      4 * (-(1 / 2 : ℝ) * (s2 * (ε * c₁) * u * ch / (C * W))) *
        (-2 * ε * u * ((s2 * ch + 2 * ε) / W)) +
      (2 * c₂ - c₁ * ((8 * c₂ / c₁) * sh ^ 2 / C) +
        3 / 2 * (c₁ ^ 2 / (16 * c₂)) * ((8 * c₂ / c₁) * sh ^ 2 / C) ^ 2) = 0 := by
  have hc₂_eq : c₂ = c₁ * u ^ 2 := by rw [hu]; field_simp
  have hu_ne : u ≠ 0 := fun h ↦ hc₂ (by rw [hc₂_eq, h]; ring)
  have hf2 : (-2 * ε * u * ((s2 * ch + 2 * ε) / W)) ^ 2 =
      4 * u ^ 2 * (2 * ch ^ 2 + 4 * ε * s2 * ch + 4) / C := by
    simp only [mul_pow, div_pow, add_sq, hε, hs2, hW]; ring
  have hf4 : (-2 * ε * u * ((s2 * ch + 2 * ε) / W)) ^ 4 = 16 * u ^ 4 *
      (4 * ch ^ 4 + 48 * ch ^ 2 + 16 + 16 * ε * s2 * ch ^ 3 + 32 * ε * s2 * ch) / C ^ 2 := by
    rw [show (-2 * ε * u * ((s2 * ch + 2 * ε) / W)) ^ 4 =
        ((-2 * ε * u * ((s2 * ch + 2 * ε) / W)) ^ 2) ^ 2 by ring, hf2]
    simp only [mul_pow, div_pow, add_sq, hε, hs2]; ring
  have hdf : 4 * (-(1 / 2 : ℝ) * (s2 * (ε * c₁) * u * ch / (C * W))) *
      (-2 * ε * u * ((s2 * ch + 2 * ε) / W)) =
      4 * c₁ * u ^ 2 * (2 * ch ^ 2 + 2 * ε * s2 * ch) / C ^ 2 := by
    rw [show 4 * (-(1 / 2 : ℝ) * (s2 * (ε * c₁) * u * ch / (C * W))) *
        (-2 * ε * u * ((s2 * ch + 2 * ε) / W)) = 4 * c₁ * u ^ 2 *
          (ε ^ 2 * s2 ^ 2 * ch ^ 2 + 2 * (ε ^ 2 * ε) * s2 * ch) / (C * W ^ 2) by ring,
      hε, hs2, hW]; ring
  have hsh : sh ^ 2 = ch ^ 2 - 1 := by linarith
  have hC' : 1 + 2 * (ch ^ 2 - 1) ≠ 0 := by rw [← hsh, ← hCeq]; exact hC
  rw [hf4, hf2, hdf, hc₂_eq, hCeq, hsh]; field_simp; ring

/-- Under `(C₂)`, `f₀(z)` solves `R₂(f₀(z), z) = 0` identically for all `z : ℝ`. -/
theorem r2Eval_f0Sol_eq_zero {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    r2Eval a c₁ c₂ c₃ (hSol c₁ c₂ z) (f0Sol c₁ c₂ z) = 0 := by
  have hc₁ := condC2_c1_ne_zero hC; have hc₂ := condC2_c2_ne_zero hC
  have hC_pos := Real.cosh_pos (c₁ * z)
  have halg := fun {ε : ℝ} (hε : ε ^ 2 = 1) ↦
    r2Eval_f0Sol_alg hc₁ hc₂ hC_pos.ne' (Real.sq_sqrt hC_pos.le)
      (Real.sq_sqrt (condC2_c2_div_c1_pos hC).le) (Real.sq_sqrt (by norm_num))
      (cosh_half (c₁ * z)) (Real.cosh_sq' _) hε
  rw [r2Eval_def, r2Alpha_def, r2Gamma_def, r2Delta_def, r2Epsilon_def,
    sqrt_r2Radicand_hSol hC z, hSol_def, f0Sol_def, sqrt_one_add_cosh_half, condC2_a_eq hC]
  by_cases hneg : c₁ < 0
  · simp only [hneg, ↓reduceIte, abs_of_neg hneg]
    convert halg (by norm_num : (-1 : ℝ) ^ 2 = 1) using 1; ring
  · have hpos : 0 < c₁ := lt_of_le_of_ne (not_lt.mp hneg) hc₁.symm
    simp only [hneg, ↓reduceIte, abs_of_pos hpos]
    convert halg (by norm_num : (1 : ℝ) ^ 2 = 1) using 1; ring

private lemma sqrt_g2t_div_twelve (c₁ : ℝ) : Real.sqrt (g2t c₁ / 12) = |c₁| / 24 := by
  rw [g2t_def, show c₁ ^ 2 / 48 / 12 = (|c₁| / 24) ^ 2 by rw [div_pow, sq_abs]; ring,
    Real.sqrt_sq (div_nonneg (abs_nonneg c₁) (by norm_num))]

private lemma kCriterion_zero_exact_aux {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (σ : ℝ)
    (hσ : σ ^ 2 = 1) :
    let f₀ : ℝ → ℝ :=
      fun _ ↦ (if c₁ < 0 then 2 else -2) * (Real.sqrt 2 + 2 * σ) * Real.sqrt (c₂ / c₁)
    kCriterion a c₁ (fun _ ↦ 0) f₀ 0 =
      if c₁ < 0 then ((-12 * σ * Real.sqrt 2 - 13) / 24) * c₁
      else ((-4 * σ * Real.sqrt 2 - 5) / 8) * c₁ := by
  have hc₁ := condC2_c1_ne_zero hC; have hc₂ := condC2_c2_ne_zero hC
  have hu := Real.sq_sqrt (condC2_c2_div_c1_pos hC).le
  have hs : (Real.sqrt 2 + 2 * σ) ^ 2 = 6 + 4 * σ * Real.sqrt 2 := by
    rw [add_sq, Real.sq_sqrt (by norm_num), mul_pow, hσ]; ring
  dsimp only; rw [kCriterion_def, r2Alpha_def, r2Gamma_def, sqrt_g2t_div_twelve, condC2_a_eq hC]
  by_cases hneg : c₁ < 0
  · simp only [hneg, ↓reduceIte, abs_of_neg hneg]; rw [mul_pow, mul_pow, hu, hs]; field_simp; ring
  · have hpos : 0 < c₁ := lt_of_le_of_ne (not_lt.mp hneg) hc₁.symm
    simp only [hneg, ↓reduceIte, abs_of_pos hpos]; rw [mul_pow, mul_pow, hu, hs]; field_simp; ring

/-- Exact evaluation of `kCriterion` at the first simple root `f₀₁(0)` under `(C₂)`. -/
theorem kCriterion_f01_zero_exact {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    let f₀₁ : ℝ → ℝ :=
      fun _ ↦ (if c₁ < 0 then 2 else -2) * (Real.sqrt 2 - 2) * Real.sqrt (c₂ / c₁)
    kCriterion a c₁ (fun _ ↦ 0) f₀₁ 0 =
      if c₁ < 0 then ((12 * Real.sqrt 2 - 13) / 24) * c₁
      else ((4 * Real.sqrt 2 - 5) / 8) * c₁ := by
  have h := kCriterion_zero_exact_aux hC (-1) (by norm_num); dsimp only at h ⊢
  rwa [show Real.sqrt 2 + 2 * (-1 : ℝ) = Real.sqrt 2 - 2 by ring,
    show (-12 * (-1 : ℝ) * Real.sqrt 2 - 13) / 24 = (12 * Real.sqrt 2 - 13) / 24 by ring,
    show (-4 * (-1 : ℝ) * Real.sqrt 2 - 5) / 8 = (4 * Real.sqrt 2 - 5) / 8 by ring] at h

/-- Under `(C₂)`, `kCriterion` at `f₀₁(0)` is strictly negative if and only if `c₁ < 0`. -/
theorem kCriterion_f01_zero_lt_iff {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    let f₀₁ : ℝ → ℝ :=
      fun _ ↦ (if c₁ < 0 then 2 else -2) * (Real.sqrt 2 - 2) * Real.sqrt (c₂ / c₁)
    kCriterion a c₁ (fun _ ↦ 0) f₀₁ 0 < 0 ↔ c₁ < 0 := by
  dsimp only; rw [kCriterion_f01_zero_exact hC]
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h12 : 0 < 12 * Real.sqrt 2 - 13 := by nlinarith [Real.sqrt_nonneg 2]
  have h4 : 0 < 4 * Real.sqrt 2 - 5 := by nlinarith [Real.sqrt_nonneg 2]
  split_ifs with hneg
  · exact ⟨fun _ ↦ hneg, fun _ ↦ mul_neg_of_pos_of_neg (div_pos h12 (by norm_num)) hneg⟩
  · have hpos : 0 < c₁ := lt_of_le_of_ne (not_lt.mp hneg) (condC2_c1_ne_zero hC).symm
    exact ⟨fun h ↦ absurd (mul_pos (div_pos h4 (by norm_num)) hpos) (not_lt.mpr h.le),
      fun h ↦ absurd h hneg⟩

/-- Exact evaluation of `kCriterion` at the true second simple root `f₀₃(0)` under `(C₂)`. -/
theorem kCriterion_f03_zero_exact {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    let f₀₃ : ℝ → ℝ :=
      fun _ ↦ (if c₁ < 0 then 2 else -2) * (Real.sqrt 2 + 2) * Real.sqrt (c₂ / c₁)
    kCriterion a c₁ (fun _ ↦ 0) f₀₃ 0 =
      if c₁ < 0 then -((12 * Real.sqrt 2 + 13) / 24) * c₁
      else -((4 * Real.sqrt 2 + 5) / 8) * c₁ := by
  have h := kCriterion_zero_exact_aux hC 1 (by norm_num); dsimp only at h ⊢
  rwa [show Real.sqrt 2 + 2 * (1 : ℝ) = Real.sqrt 2 + 2 by ring,
    show (-12 * (1 : ℝ) * Real.sqrt 2 - 13) / 24 = -((12 * Real.sqrt 2 + 13) / 24) by ring,
    show (-4 * (1 : ℝ) * Real.sqrt 2 - 5) / 8 = -((4 * Real.sqrt 2 + 5) / 8) by ring] at h

/-- Under `(C₂)`, `kCriterion` at the true second simple root `f₀₃(0)` is strictly negative if and
only if `0 < c₁`. -/
theorem kCriterion_f03_zero_lt_iff {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) :
    let f₀₃ : ℝ → ℝ :=
      fun _ ↦ (if c₁ < 0 then 2 else -2) * (Real.sqrt 2 + 2) * Real.sqrt (c₂ / c₁)
    kCriterion a c₁ (fun _ ↦ 0) f₀₃ 0 < 0 ↔ 0 < c₁ := by
  dsimp only; rw [kCriterion_f03_zero_exact hC]; have hs0 := Real.sqrt_nonneg 2
  split_ifs with hneg
  · have hpos : 0 < -((12 * Real.sqrt 2 + 13) / 24) * c₁ :=
      mul_pos_of_neg_of_neg (by linarith) hneg
    exact ⟨fun h ↦ absurd h (not_lt.mpr hpos.le), fun h ↦ absurd h (not_lt.mpr hneg.le)⟩
  · have hpos : 0 < c₁ := lt_of_le_of_ne (not_lt.mp hneg) (condC2_c1_ne_zero hC).symm
    exact ⟨fun _ ↦ hpos, fun _ ↦ mul_neg_of_neg_of_pos (by linarith) hpos⟩

/-- Counterexamples refuting the printed `c₁² / 12` formulas for `K₀₁` and `K₀₃` in
Eqs. (22)–(25), evaluated at `(1, 2, 1/4, 1)` (`c₁ > 0`) and `(-1, -2, -1/4, 1)` (`c₁ < 0`). -/
theorem kCriterion_eq22_eq23_counterexamples :
    let fpos1 : ℝ → ℝ := fun _ ↦ -2 * (Real.sqrt 2 - 2) * Real.sqrt ((1 / 4 : ℝ) / 2)
    let fpos3 : ℝ → ℝ := fun _ ↦ -2 * (Real.sqrt 2 + 2) * Real.sqrt ((1 / 4 : ℝ) / 2)
    let fneg1 : ℝ → ℝ := fun _ ↦ 2 * (Real.sqrt 2 - 2) * Real.sqrt ((-1 / 4 : ℝ) / (-2))
    let fneg3Paper : ℝ → ℝ := fun _ ↦ -2 * Real.sqrt 2 * Real.sqrt ((-1 / 4 : ℝ) / (-2))
    (kCriterion 1 2 (fun _ ↦ 0) fpos1 0 ≠ (6 * Real.sqrt 2 - 7 - 2) * 2 / 12 ∧
        0 < kCriterion 1 2 (fun _ ↦ 0) fpos1 0 ∧ (6 * Real.sqrt 2 - 7 - 2) * 2 / 12 < 0) ∧
      kCriterion 1 2 (fun _ ↦ 0) fpos3 0 ≠ -(6 * Real.sqrt 2 + 7 + 2) * 2 / 12 ∧
      kCriterion (-1) (-2) (fun _ ↦ 0) fneg1 0 ≠
        (6 * Real.sqrt 2 - 7 - (-2)) * (-2) / 12 ∧
      (kCriterion (-1) (-2) (fun _ ↦ 0) fneg3Paper 0 = 1 / 12 ∧
        -((-2 : ℝ) + 1) * (-2) / 12 = -1 / 6) := by
  have hCpos : CondC2 1 2 (1 / 4) 1 := by simp only [condC2_iff]; norm_num
  have hCneg : CondC2 (-1) (-2) (-1 / 4) 1 := by simp only [condC2_iff]; norm_num
  have hex1 := kCriterion_f01_zero_exact hCpos; have hex3 := kCriterion_f03_zero_exact hCpos
  have hexn1 := kCriterion_f01_zero_exact hCneg
  simp only [show ¬ ((2 : ℝ) < 0) by norm_num, ↓reduceIte,
    show (-2 : ℝ) < 0 by norm_num] at hex1 hex3 hexn1
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2gt : (1.41 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs2lt : Real.sqrt 2 < (1.42 : ℝ) := by nlinarith [Real.sqrt_nonneg 2]
  refine ⟨⟨by rw [hex1]; linarith, by rw [hex1]; linarith, by linarith⟩,
    by rw [hex3]; linarith, by rw [hexn1]; linarith, ?_, by norm_num⟩
  rw [kCriterion_def, r2Alpha_def, r2Gamma_def, sqrt_g2t_div_twelve]
  have hp : (-2 * Real.sqrt 2 * Real.sqrt ((-1 / 4 : ℝ) / (-2))) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  rw [hp, show (|(-2 : ℝ)|) = 2 by norm_num]; norm_num

private lemma kCriterionSharp_f0Sol_alg {c₁ c₂ u s2 ch sh C W : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hC : C ≠ 0) (hW : W ^ 2 = C) (hu : u ^ 2 = c₂ / c₁) (hs2 : s2 ^ 2 = 2)
    (hCeq : C = 1 + 2 * sh ^ 2) (hcheq : ch ^ 2 = 1 + sh ^ 2) :
    (-((c₁ ^ 2 / (16 * c₂)) / 2) * (2 * u * ((s2 * ch - 2) / W)) ^ 2 +
        (c₁ - 3 * (c₁ ^ 2 / (16 * c₂)) * ((8 * c₂ / c₁) * sh ^ 2 / C)) / 6 + c₁ / 12 =
      c₁ * (s2 * ch - 1) / (2 * C)) ∧
    (-((c₁ ^ 2 / (16 * c₂)) / 2) * (-2 * u * ((s2 * ch + 2) / W)) ^ 2 +
        (c₁ - 3 * (c₁ ^ 2 / (16 * c₂)) * ((8 * c₂ / c₁) * sh ^ 2 / C)) / 6 - c₁ / 12 =
      -c₁ * (2 * ch ^ 2 + 3 * s2 * ch + 2) / (6 * C)) := by
  have hc₂_eq : c₂ = c₁ * u ^ 2 := by rw [hu]; field_simp
  have hu_ne : u ≠ 0 := fun h ↦ hc₂ (by rw [hc₂_eq, h]; ring)
  have hsh : sh ^ 2 = ch ^ 2 - 1 := by linarith
  have hC' : 1 + 2 * (ch ^ 2 - 1) ≠ 0 := by rw [← hsh, ← hCeq]; exact hC
  have h1 : (2 * u * ((s2 * ch - 2) / W)) ^ 2 =
      4 * u ^ 2 * (2 * ch ^ 2 - 4 * s2 * ch + 4) / C := by
    simp only [mul_pow, div_pow, sub_sq, hs2, hW]; ring
  have h2 : (-2 * u * ((s2 * ch + 2) / W)) ^ 2 =
      4 * u ^ 2 * (2 * ch ^ 2 + 4 * s2 * ch + 4) / C := by
    simp only [mul_pow, div_pow, add_sq, hs2, hW]; ring
  constructor <;> [rw [h1, hc₂_eq, hCeq, hsh]; rw [h2, hc₂_eq, hCeq, hsh]] <;> (field_simp; ring)

/-- Exact closed form of `kCriterionSharp` evaluated along `(hSol, f0Sol)` under `(C₂)`. -/
theorem kCriterionSharp_f0Sol_eq {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    kCriterionSharp a c₁ (hSol c₁ c₂) (f0Sol c₁ c₂) z =
      if c₁ < 0 then
        c₁ * (Real.sqrt 2 * Real.cosh (c₁ * z / 2) - 1) / (2 * Real.cosh (c₁ * z))
      else
        -c₁ * (2 * Real.cosh (c₁ * z / 2) ^ 2 + 3 * Real.sqrt 2 * Real.cosh (c₁ * z / 2) + 2) /
          (6 * Real.cosh (c₁ * z)) := by
  have hc₁ := condC2_c1_ne_zero hC; have hC_pos := Real.cosh_pos (c₁ * z)
  have halg := kCriterionSharp_f0Sol_alg hc₁ (condC2_c2_ne_zero hC) hC_pos.ne'
    (Real.sq_sqrt hC_pos.le) (Real.sq_sqrt (condC2_c2_div_c1_pos hC).le)
    (Real.sq_sqrt (by norm_num)) (cosh_half (c₁ * z)) (Real.cosh_sq' _)
  rw [kCriterionSharp_def, r2Alpha_def, r2Gamma_def, sqrt_g2t_div_twelve, hSol_def, f0Sol_def,
    sqrt_one_add_cosh_half, condC2_a_eq hC]
  by_cases hneg : c₁ < 0
  · simp only [hneg, ↓reduceIte, abs_of_neg hneg]; convert halg.1 using 1; ring
  · have hpos : 0 < c₁ := lt_of_le_of_ne (not_lt.mp hneg) hc₁.symm
    simp only [hneg, ↓reduceIte, abs_of_pos hpos]; convert halg.2 using 1; ring

/-- Under `(C₂)`, the sharp criterion `kCriterionSharp` along `(hSol, f0Sol)` is strictly
negative for ALL `z : ℝ`. -/
theorem kCriterionSharp_f0Sol_neg {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃) (z : ℝ) :
    kCriterionSharp a c₁ (hSol c₁ c₂) (f0Sol c₁ c₂) z < 0 := by
  rw [kCriterionSharp_f0Sol_eq hC z]
  have hC_pos := Real.cosh_pos (c₁ * z)
  have h1le : 1 ≤ Real.cosh (c₁ * z / 2) := by
    rw [← Real.cosh_zero]; exact Real.cosh_le_cosh.mpr (by simp)
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2gt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  by_cases hneg : c₁ < 0
  · simp only [hneg, ↓reduceIte]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by nlinarith)) (by linarith)
  · have hpos : 0 < c₁ := lt_of_le_of_ne (not_lt.mp hneg) (condC2_c1_ne_zero hC).symm
    simp only [hneg, ↓reduceIte]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by linarith) (by positivity)) (by linarith)

/-- Non-vanishing of the Eq. (16) denominator `α₂ f₀(z)² + γ₂(z) - 2 w` for every `z : ℝ` and
every `w ≥ √(g₂ₜ / 12)`. -/
theorem denom_ne_zero_of_le_wp {a c₁ c₂ c₃ : ℝ} (hC : CondC2 a c₁ c₂ c₃)
    {w : ℝ} (hw : Real.sqrt (g2t c₁ / 12) ≤ w) (z : ℝ) :
    r2Alpha a * f0Sol c₁ c₂ z ^ 2 + r2Gamma a c₁ (hSol c₁ c₂ z) - 2 * w ≠ 0 := by
  have hsharp := kCriterionSharp_f0Sol_neg hC z; rw [kCriterionSharp_def] at hsharp; linarith

/-- Explicit counterexample to Eq. (17) (`K < 0`): at `a = -1, c₁ = -2, c₂ = -1/4, c₃ = 1` and
`z = 10`, `0 < kCriterion` even though `kCriterionSharp < 0` holds everywhere. -/
theorem kCriterion_f0Sol_pos_erratum :
    CondC2 (-1) (-2) (-1 / 4) 1 ∧
      0 < kCriterion (-1) (-2) (hSol (-2) (-1 / 4)) (f0Sol (-2) (-1 / 4)) 10 := by
  have hC : CondC2 (-1) (-2) (-1 / 4) 1 := by simp only [condC2_iff]; norm_num
  refine ⟨hC, ?_⟩
  have hk_rel : kCriterion (-1) (-2) (hSol (-2) (-1 / 4)) (f0Sol (-2) (-1 / 4)) 10 =
      kCriterionSharp (-1) (-2) (hSol (-2) (-1 / 4)) (f0Sol (-2) (-1 / 4)) 10 +
        Real.sqrt (g2t (-2) / 12) := by rw [kCriterion_def, kCriterionSharp_def]; ring
  rw [hk_rel, kCriterionSharp_f0Sol_eq hC 10, sqrt_g2t_div_twelve]
  simp only [show (-2 : ℝ) < 0 by norm_num, ↓reduceIte]
  have heq : (-2 : ℝ) * (Real.sqrt 2 * Real.cosh (-2 * 10 / 2) - 1) / (2 * Real.cosh (-2 * 10)) +
      |(-2 : ℝ)| / 24 =
      (Real.cosh 20 + 12 - 12 * Real.sqrt 2 * Real.cosh 10) / (12 * Real.cosh 20) := by
    rw [show (-2 : ℝ) * 10 / 2 = -10 by norm_num, show (-2 : ℝ) * 10 = -20 by norm_num,
      Real.cosh_neg 10, Real.cosh_neg 20, show |(-2 : ℝ)| = 2 by norm_num]
    have hC_pos := Real.cosh_pos 20; field_simp; ring
  have hC20 : Real.cosh 20 = 2 * Real.cosh 10 ^ 2 - 1 := by
    have h := Real.cosh_two_mul 10
    rw [show (2 : ℝ) * 10 = 20 by norm_num] at h; linarith [Real.cosh_sq_sub_sinh_sq 10]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp10 : (1024 : ℝ) ≤ Real.exp 10 := by
    have h := pow_le_pow_left₀ (by norm_num) hexp1 10
    rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at h; linarith
  have hch10 : 512 < Real.cosh 10 := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-10)]
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2lt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [heq]
  exact div_pos (by rw [hC20]; nlinarith [Real.cosh_pos 10])
    (mul_pos (by norm_num) (Real.cosh_pos 20))

end Papers.arxiv_2604_13838

end
end
