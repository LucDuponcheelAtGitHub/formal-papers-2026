module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Dmitrishin, Daniel Gray, Alexander
   Stokolos, "Reciprocal Polynomials with Zeros on the Unit Circle and Derivatives of Chebyshev
   Polynomials of the Second Kind", arXiv:2602.19132, https://arxiv.org/abs/2602.19132. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2602_19132.IntroQuadrinomials

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Endpoint Analysis and Root-Multiplicity Helpers for $s = 2$ Boundary Slices

This module provides the analytic, endpoint-derivative, root-multiplicity, and alternating-chain
infrastructure needed for the Section 5 $s = 2$ boundary proofs ($U_\tau$, $U_0$, and $U_\pi$) in
Dmitrishin, Gray, and Stokolos, *Reciprocal Polynomials with Zeros on the Unit Circle and
Derivatives of Chebyshev Polynomials of the Second Kind* (`arXiv:2602.19132v2`), proved in Lean with
standard axioms:

1. **Boundary sign conditions at $\pm 1$**: nonnegativity on $(-1, 1]$ and $[-1, 1)$, first- and
   second-derivative sign constraints at unit-circle roots $\pm 1$.
2. **Higher endpoint multiplicity and alternating-chain root builders**: multiplicity lifts to
   $\ge 3$ and $\ge 4$, local MVT sign extraction from double/triple zeros and nonzero derivatives,
   and strict-monotone root construction from alternating sign chains.
3. **Case $s = 2$ trigonometric derivatives and endpoint polynomial evaluations**:
   `trigSinSum_two_eq`, derivatives $S, S', S'', S'''$, unit-circle multiplicity `≥ 3` at
   `S τ = S'(τ) = S''(τ) = 0`, and closed-form evaluations of `coeffSpacePoly N 2 ![γ₁, γ₂]` and
   its derivatives up to order `3` at $0$, $1$, and $-1$.

## Main declarations

* `Papers.arxiv_2602_19132.eval_neg_one_nonneg_of_pos_zero_allRootsOnUnitCircle`,
  `Papers.arxiv_2602_19132.deriv_eval_one_nonpos_of_root`,
  `Papers.arxiv_2602_19132.deriv_eval_neg_one_nonneg_of_root`,
  `Papers.arxiv_2602_19132.second_deriv_eval_neg_one_nonneg_of_double_root`
* `Papers.arxiv_2602_19132.three_le_rootMultiplicity_of_eval_eq_zero`,
  `Papers.arxiv_2602_19132.four_le_rootMultiplicity_of_eval_eq_zero`,
  `Papers.arxiv_2602_19132.exists_pos_Ioo_right_of_double_zero`,
  `Papers.arxiv_2602_19132.exists_roots_of_alternating_chain`,
  `Papers.arxiv_2602_19132.allRootsOnUnitCircle_coeffSpacePoly_two_of_trigSinSum_roots`
* `Papers.arxiv_2602_19132.trigSinSum_two_eq`,
  `Papers.arxiv_2602_19132.s2_trig_derivs`,
  `Papers.arxiv_2602_19132.three_le_rootMultiplicity_exp_I_mul`,
  `Papers.arxiv_2602_19132.coeffSpacePoly_two_eq`,
  `Papers.arxiv_2602_19132.three_le_rootMultiplicity_one_coeffSpacePoly_two`,
  `Papers.arxiv_2602_19132.eval_double_deriv_neg_one_coeffSpacePoly_two_of_even`,
  `Papers.arxiv_2602_19132.eval_triple_deriv_neg_one_leftVertex_of_even`

## Source correspondence

* `main.tex` (`arXiv:2602.19132v2`), Section 5 (lines 549–561):
  analytic and endpoint-multiplicity prerequisites for $U_0$ and $U_\pi$ when $s = 2$.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2602_19132

noncomputable section

/-! ### Section 1: Unit-Circle Boundary Sign and Endpoint Derivative Constraints -/

/-- If `0 < Q.eval 0` and all complex zeros of `Q` lie on the unit circle, then `Q` is strictly
positive on `(-1, 1)`. -/
theorem eval_pos_on_Ioo_neg_one_one_of_allRootsOnUnitCircle {Q : ℝ[X]} (hQ0 : 0 < Q.eval 0)
    (hQ : AllRootsOnUnitCircle Q) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < Q.eval x := by
  have hne : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, Q.eval y ≠ 0 := fun y hy hev ↦ by
    have haeval : Polynomial.aeval (y : ℂ) Q = 0 := by
      rw [Polynomial.aeval_def, ← Complex.coe_algebraMap, Polynomial.eval₂_hom, hev, map_zero]
    have hnorm : |y| = 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hQ (y : ℂ) haeval
    have hlt : |y| < 1 := abs_lt.mpr ⟨hy.1, hy.2⟩
    linarith
  by_contra hle
  rw [not_lt] at hle
  have hneg : Q.eval x < 0 := lt_of_le_of_ne hle (hne x hx)
  rcases le_or_gt 0 x with hx0 | hx0
  · obtain ⟨r, hr_mem, hr_eval⟩ :=
      intermediate_value_Icc' hx0 (Polynomial.continuous Q).continuousOn ⟨hneg.le, hQ0.le⟩
    exact hne r ⟨by linarith [hr_mem.1], by linarith [hr_mem.2, hx.2]⟩ hr_eval
  · obtain ⟨r, hr_mem, hr_eval⟩ :=
      intermediate_value_Icc hx0.le (Polynomial.continuous Q).continuousOn ⟨hneg.le, hQ0.le⟩
    exact hne r ⟨by linarith [hr_mem.1, hx.1], by linarith [hr_mem.2]⟩ hr_eval

/-- If `0 < Q.eval 0` and all complex zeros of `Q` lie on the unit circle, then `0 ≤ Q.eval (-1)`.
-/
theorem eval_neg_one_nonneg_of_pos_zero_allRootsOnUnitCircle {Q : ℝ[X]} (hQ0 : 0 < Q.eval 0)
    (hQ : AllRootsOnUnitCircle Q) : 0 ≤ Q.eval (-1) := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ Q.eval x) (nhdsWithin (-1) (Set.Ioo (-1) 1))
      (nhds (Q.eval (-1))) :=
    (Polynomial.continuous Q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : (-1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]; exact ⟨le_rfl, by norm_num⟩
  have : (nhdsWithin (-1 : ℝ) (Set.Ioo (-1) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hmem
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun _ hx ↦
    (eval_pos_on_Ioo_neg_one_one_of_allRootsOnUnitCircle hQ0 hQ hx).le)

/-- If `0 < Q.eval 0`, `AllRootsOnUnitCircle Q`, and `Q.eval 1 = 0`, then `Q.derivative.eval 1 ≤ 0`.
-/
theorem deriv_eval_one_nonpos_of_root {Q : ℝ[X]} (hQ0 : 0 < Q.eval 0)
    (hQ : AllRootsOnUnitCircle Q) (h1 : Q.eval 1 = 0) :
    Q.derivative.eval 1 ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  have ht : Filter.Tendsto (fun x : ℝ ↦ (Q.eval x - Q.eval 1) / (x - 1))
      (nhdsWithin 1 {1}ᶜ) (nhds (Q.derivative.eval 1)) :=
    (hasDerivAt_iff_tendsto_slope.mp (Q.hasDerivAt 1)).congr fun x ↦ slope_def_field Q.eval 1 x
  have hmem : ∀ᶠ x in nhds 1, x ≠ 1 → 0 < (Q.eval x - Q.eval 1) / (x - 1) := by
    simpa [eventually_nhdsWithin_iff] using ht.eventually (lt_mem_nhds hpos)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hmem
  let x : ℝ := 1 - min (δ / 2) 1
  have hx1 : x < 1 := by simp only [x]; linarith [lt_min (half_pos hδ0) zero_lt_one]
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, hx1⟩
    simp only [x]
    linarith [min_le_right (δ / 2) 1]
  have hdist : dist x 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx1)]
    simp only [x]
    linarith [min_le_left (δ / 2) 1]
  have hquot := hδ hdist hx1.ne
  rw [h1, sub_zero, div_pos_iff] at hquot
  have hQx : 0 < Q.eval x := eval_pos_on_Ioo_neg_one_one_of_allRootsOnUnitCircle hQ0 hQ hx_mem
  rcases hquot with ⟨_, h2⟩ | ⟨h1', _⟩ <;> linarith

/-- If `0 < Q.eval 0`, `AllRootsOnUnitCircle Q`, and `Q.eval (-1) = 0`, then
`0 ≤ Q.derivative.eval (-1)`. -/
theorem deriv_eval_neg_one_nonneg_of_root {Q : ℝ[X]} (hQ0 : 0 < Q.eval 0)
    (hQ : AllRootsOnUnitCircle Q) (hn1 : Q.eval (-1) = 0) :
    0 ≤ Q.derivative.eval (-1) := by
  by_contra hneg
  rw [not_le] at hneg
  have ht : Filter.Tendsto (fun x : ℝ ↦ (Q.eval x - Q.eval (-1)) / (x - (-1)))
      (nhdsWithin (-1) {(-1 : ℝ)}ᶜ) (nhds (Q.derivative.eval (-1))) :=
    (hasDerivAt_iff_tendsto_slope.mp (Q.hasDerivAt (-1))).congr fun x ↦
      slope_def_field Q.eval (-1) x
  have hmem : ∀ᶠ x in nhds (-1 : ℝ), x ≠ -1 → (Q.eval x - Q.eval (-1)) / (x - (-1)) < 0 := by
    simpa [eventually_nhdsWithin_iff] using ht.eventually (gt_mem_nhds hneg)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hmem
  let x : ℝ := -1 + min (δ / 2) 1
  have hx1 : -1 < x := by simp only [x]; linarith [lt_min (half_pos hδ0) zero_lt_one]
  have hx_mem : x ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨hx1, ?_⟩
    simp only [x]
    linarith [min_le_right (δ / 2) 1]
  have hdist : dist x (-1) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx1)]
    simp only [x]
    linarith [min_le_left (δ / 2) 1]
  have hquot := hδ hdist hx1.ne'
  rw [hn1, sub_zero, div_neg_iff] at hquot
  have hQx : 0 < Q.eval x :=
    eval_pos_on_Ioo_neg_one_one_of_allRootsOnUnitCircle hQ0 hQ hx_mem
  rcases hquot with ⟨_, h2⟩ | ⟨h1', _⟩ <;> linarith

/-- If `0 < Q.eval 0`, `AllRootsOnUnitCircle Q`, `Q.eval (-1) = 0`, and
`Q.derivative.eval (-1) = 0`, then `0 ≤ Q.derivative.derivative.eval (-1)`. -/
theorem second_deriv_eval_neg_one_nonneg_of_double_root {Q : ℝ[X]} (hQ0 : 0 < Q.eval 0)
    (hQ : AllRootsOnUnitCircle Q) (hn1 : Q.eval (-1) = 0) (hdn1 : Q.derivative.eval (-1) = 0) :
    0 ≤ Q.derivative.derivative.eval (-1) := by
  by_contra hneg
  rw [not_le] at hneg
  have ht : Filter.Tendsto
      (fun x : ℝ ↦ (Q.derivative.eval x - Q.derivative.eval (-1)) / (x - (-1)))
      (nhdsWithin (-1) {(-1 : ℝ)}ᶜ) (nhds (Q.derivative.derivative.eval (-1))) :=
    (hasDerivAt_iff_tendsto_slope.mp (Q.derivative.hasDerivAt (-1))).congr fun x ↦
      slope_def_field Q.derivative.eval (-1) x
  have hmem : ∀ᶠ x in nhds (-1 : ℝ),
      x ≠ -1 → (Q.derivative.eval x - Q.derivative.eval (-1)) / (x - (-1)) < 0 := by
    simpa [eventually_nhdsWithin_iff] using ht.eventually (gt_mem_nhds hneg)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hmem
  let a : ℝ := -1 + min (δ / 2) 1
  have ha1 : -1 < a := by simp only [a]; linarith [lt_min (half_pos hδ0) zero_lt_one]
  have ha_mem : a ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨ha1, ?_⟩
    simp only [a]
    linarith [min_le_right (δ / 2) 1]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Q.eval (fun t ↦ Q.derivative.eval t)
    ha1 (Polynomial.continuous Q).continuousOn fun t _ ↦ Q.hasDerivAt t
  have hdist : dist c (-1) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    have hca : c < a := hc_mem.2
    simp only [a] at hca
    linarith [min_le_left (δ / 2) 1]
  have hquot := hδ hdist hc_mem.1.ne'
  rw [hdn1, sub_zero, div_neg_iff] at hquot
  have hc_neg : Q.derivative.eval c < 0 := by
    rcases hquot with ⟨_, h2⟩ | ⟨h1', _⟩
    · linarith [hc_mem.1]
    · exact h1'
  rw [hn1, sub_zero] at hc_eq
  have ha_pos : 0 < Q.eval a :=
    eval_pos_on_Ioo_neg_one_one_of_allRootsOnUnitCircle hQ0 hQ ha_mem
  have hlt : 0 < Q.eval a / (a - -1) := div_pos ha_pos (sub_pos.mpr ha1)
  linarith

/-! ### Section 2: Endpoint Multiplicity Lifts and Alternating-Chain Root Construction -/

private lemma deriv_mul_linear_pow_three (a : ℝ) (Q : ℝ[X]) :
    ((Polynomial.X - Polynomial.C a) ^ 3 * Q).derivative.derivative.derivative =
      Polynomial.C 6 * Q +
        Polynomial.C 18 * (Polynomial.X - Polynomial.C a) * Q.derivative +
        Polynomial.C 9 * (Polynomial.X - Polynomial.C a) ^ 2 * Q.derivative.derivative +
        (Polynomial.X - Polynomial.C a) ^ 3 * Q.derivative.derivative.derivative := by
  let L : ℝ[X] := Polynomial.X - Polynomial.C a
  have hL : L.derivative = 1 := by simp [L]
  have h1 : (L ^ 3 * Q).derivative = Polynomial.C 3 * L ^ 2 * Q + L ^ 3 * Q.derivative := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, hL]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
    ring
  have h2 : (L ^ 3 * Q).derivative.derivative =
      Polynomial.C 6 * L * Q + Polynomial.C 6 * L ^ 2 * Q.derivative +
        L ^ 3 * Q.derivative.derivative := by
    rw [h1]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_pow, hL, zero_mul, zero_add]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
    ring
  rw [h2]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_pow, hL, zero_mul, zero_add]
  simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
  ring

/-- Vanishing of `P`, `P'`, and `P''` at `a : ℝ` (`P ≠ 0`) guarantees complex root multiplicity
`≥ 3` at `(a : ℂ)`. -/
theorem three_le_rootMultiplicity_of_eval_eq_zero {P : ℝ[X]} (hP0 : P ≠ 0) (a : ℝ)
    (h0 : P.eval a = 0) (h1 : P.derivative.eval a = 0)
    (h2 : P.derivative.derivative.eval a = 0) :
    3 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity (a : ℂ) := by
  obtain ⟨Q1, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hd1 : ((Polynomial.X - Polynomial.C a) * Q1).derivative =
      Q1 + (Polynomial.X - Polynomial.C a) * Q1.derivative := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, add_comm]
  have hQ1 : Q1.eval a = 0 := by
    have := h1
    rw [hd1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, add_zero] at this
    exact this
  obtain ⟨Q2, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hQ1
  have hmul : (Polynomial.X - Polynomial.C a) * ((Polynomial.X - Polynomial.C a) * Q2) =
      (Polynomial.X - Polynomial.C a) ^ 2 * Q2 := by ring
  have hP0' : (Polynomial.X - Polynomial.C a) ^ 2 * Q2 ≠ 0 := by rwa [← hmul]
  rw [hmul] at h2
  have hd2 : ((Polynomial.X - Polynomial.C a) ^ 2 * Q2).derivative.derivative =
      Polynomial.C 2 * Q2 + Polynomial.C 4 * (Polynomial.X - Polynomial.C a) * Q2.derivative +
        (Polynomial.X - Polynomial.C a) ^ 2 * Q2.derivative.derivative := by
    have hL : (Polynomial.X - Polynomial.C a).derivative = 1 := by simp
    have hd1' : ((Polynomial.X - Polynomial.C a) ^ 2 * Q2).derivative =
        Polynomial.C 2 * (Polynomial.X - Polynomial.C a) * Q2 +
          (Polynomial.X - Polynomial.C a) ^ 2 * Q2.derivative := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, hL]
      simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    rw [hd1']
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_pow, hL, zero_mul, zero_add]
    simp only [Nat.cast_ofNat, Polynomial.C_ofNat]
    ring
  have hQ2 : Q2.eval a = 0 := by
    have := h2
    rw [hd2] at this
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, add_zero] at this
    linarith
  obtain ⟨Q3, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hQ2
  have hdvd : (Polynomial.X - Polynomial.C (a : ℂ)) ^ 3 ∣
      ((Polynomial.X - Polynomial.C a) ^ 2 * ((Polynomial.X - Polynomial.C a) * Q3)).map
        (algebraMap ℝ ℂ) := by
    have hfac : (Polynomial.X - Polynomial.C a) ^ 2 * ((Polynomial.X - Polynomial.C a) * Q3) =
        (Polynomial.X - Polynomial.C a) ^ 3 * Q3 := by ring
    rw [hfac, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Complex.coe_algebraMap]
    exact dvd_mul_right _ _
  have hPC0 : (((Polynomial.X - Polynomial.C a) ^ 2 * ((Polynomial.X - Polynomial.C a) * Q3)).map
      (algebraMap ℝ ℂ)) ≠ 0 := Polynomial.map_ne_zero hP0'
  simpa [hmul] using (Polynomial.le_rootMultiplicity_iff hPC0).mpr hdvd

/-- Vanishing of `P`, `P'`, `P''`, and `P'''` at `a : ℝ` (`P ≠ 0`) guarantees complex root
multiplicity `≥ 4` at `(a : ℂ)`. -/
theorem four_le_rootMultiplicity_of_eval_eq_zero {P : ℝ[X]} (hP0 : P ≠ 0) (a : ℝ)
    (h0 : P.eval a = 0) (h1 : P.derivative.eval a = 0)
    (h2 : P.derivative.derivative.eval a = 0)
    (h3 : P.derivative.derivative.derivative.eval a = 0) :
    4 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity (a : ℂ) := by
  have hm3 := three_le_rootMultiplicity_of_eval_eq_zero hP0 a h0 h1 h2
  have hPC0 : P.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP0
  have hdvdC : (Polynomial.X - Polynomial.C (a : ℂ)) ^ 3 ∣ P.map (algebraMap ℝ ℂ) :=
    dvd_trans (pow_dvd_pow _ hm3) (Polynomial.pow_rootMultiplicity_dvd _ _)
  have hdvdR : (Polynomial.X - Polynomial.C a) ^ 3 ∣ P := by
    refine (Polynomial.map_dvd_map (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      ((Polynomial.monic_X_sub_C a).pow 3)).mp ?_
    simpa [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hdvdC
  obtain ⟨Q3, rfl⟩ := hdvdR
  have hQ3 : Q3.eval a = 0 := by
    have := h3
    rw [deriv_mul_linear_pow_three] at this
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, mul_zero, Polynomial.eval_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, add_zero] at this
    linarith
  obtain ⟨Q4, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hQ3
  have hdvd4 : (Polynomial.X - Polynomial.C (a : ℂ)) ^ 4 ∣
      ((Polynomial.X - Polynomial.C a) ^ 3 * ((Polynomial.X - Polynomial.C a) * Q4)).map
        (algebraMap ℝ ℂ) := by
    have hfac : (Polynomial.X - Polynomial.C a) ^ 3 * ((Polynomial.X - Polynomial.C a) * Q4) =
        (Polynomial.X - Polynomial.C a) ^ 4 * Q4 := by ring
    rw [hfac, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Complex.coe_algebraMap]
    exact dvd_mul_right _ _
  exact (Polynomial.le_rootMultiplicity_iff hPC0).mpr hdvd4

/-- Repeated mean-value sign lemma: if `f 0 = f' 0 = f'' 0 = 0` and `(f'')'(0) < 0`, then `f`
takes a strictly negative value on `(0, b)`. -/
theorem exists_neg_Ioo_of_triple_zero {f f' f'' : ℝ → ℝ} {d b : ℝ} (hb : 0 < b)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (hf''0 : f'' 0 = 0)
    (hdf : ∀ t, HasDerivAt f (f' t) t) (hdf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hdf''0 : HasDerivAt f'' d 0) (hdneg : d < 0) :
    ∃ a ∈ Set.Ioo 0 b, f a < 0 := by
  have ht : Filter.Tendsto (fun t : ℝ ↦ (f'' t - f'' 0) / (t - 0))
      (nhdsWithin 0 {0}ᶜ) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hdf''0).congr fun t ↦ slope_def_field f'' 0 t
  have hmem : ∀ᶠ t in nhds (0 : ℝ), t ≠ 0 → (f'' t - f'' 0) / (t - 0) < 0 := by
    simpa [eventually_nhdsWithin_iff] using ht.eventually (gt_mem_nhds hdneg)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hmem
  let a : ℝ := min (δ / 2) (b / 2)
  have ha0 : 0 < a := lt_min (half_pos hδ0) (half_pos hb)
  have hab : a < b := (min_le_right (δ / 2) (b / 2)).trans_lt (half_lt_self hb)
  have haδ : a < δ := (min_le_left (δ / 2) (b / 2)).trans_lt (half_lt_self hδ0)
  obtain ⟨c1, hc1_mem, hc1_eq⟩ := exists_hasDerivAt_eq_slope f f' ha0
    (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt) fun t _ ↦ hdf t
  obtain ⟨c2, hc2_mem, hc2_eq⟩ := exists_hasDerivAt_eq_slope f' f'' hc1_mem.1
    (fun t _ ↦ (hdf' t).continuousAt.continuousWithinAt) fun t _ ↦ hdf' t
  have hc2_pos : 0 < c2 := hc2_mem.1
  have hc2_dist : dist c2 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc2_pos]
    exact hc2_mem.2.trans (hc1_mem.2.trans haδ)
  have hq := hδ hc2_dist hc2_pos.ne'
  rw [hf''0, sub_zero, sub_zero, div_neg_iff] at hq
  have hf''c2 : f'' c2 < 0 := by
    rcases hq with ⟨_, h2⟩ | ⟨h1', _⟩
    · linarith
    · exact h1'
  rw [hf'0, sub_zero, sub_zero] at hc2_eq
  have hf'c1 : f' c1 < 0 := by
    have heq : f' c1 = c1 * f'' c2 := by field_simp [hc1_mem.1.ne'] at hc2_eq; linarith
    have hmul := mul_neg_of_pos_of_neg hc1_mem.1 hf''c2
    linarith
  rw [hf0, sub_zero, sub_zero] at hc1_eq
  have hfa : f a < 0 := by
    have heq : f a = a * f' c1 := by field_simp [ha0.ne'] at hc1_eq; linarith
    have hmul := mul_neg_of_pos_of_neg ha0 hf'c1
    linarith
  exact ⟨a, ⟨ha0, hab⟩, hfa⟩

/-- If `f 0 = 0` and `0 < f'(0)`, then `f` takes a strictly positive value on `(0, b)`. -/
theorem exists_pos_Ioo_of_hasDerivAt_pos_zero {f : ℝ → ℝ} {d b : ℝ} (hb : 0 < b)
    (hf0 : f 0 = 0) (hd : HasDerivAt f d 0) (hdpos : 0 < d) :
    ∃ a ∈ Set.Ioo 0 b, 0 < f a := by
  have ht : Filter.Tendsto (fun t : ℝ ↦ (f t - f 0) / (t - 0)) (nhdsWithin 0 {0}ᶜ) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ slope_def_field f 0 t
  have hpos_ev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), 0 < (f t - f 0) / (t - 0) :=
    (ht.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).eventually (lt_mem_nhds hdpos)
  obtain ⟨a, ⟨ha1, ha2⟩, ha3⟩ :=
    ((hpos_ev.and (eventually_nhdsWithin_of_forall fun _ ht ↦ ht)).and
      (nhdsWithin_le_nhds (gt_mem_nhds hb))).exists
  rw [hf0, sub_zero, sub_zero, div_pos_iff_of_pos_right ha2] at ha1
  exact ⟨a, ⟨ha2, ha3⟩, ha1⟩

/-- If `f t0 = f'(t0) = 0` and `0 < f''(t0)`, then `f` takes a strictly positive value on
`(t0, b)`. -/
theorem exists_pos_Ioo_right_of_double_zero {f f' : ℝ → ℝ} {t0 d b : ℝ} (hb : t0 < b)
    (hf0 : f t0 = 0) (hf'0 : f' t0 = 0)
    (hdf : ∀ t, HasDerivAt f (f' t) t) (hdf'0 : HasDerivAt f' d t0) (hdpos : 0 < d) :
    ∃ a ∈ Set.Ioo t0 b, 0 < f a := by
  have ht : Filter.Tendsto (fun t : ℝ ↦ (f' t - f' t0) / (t - t0))
      (nhdsWithin t0 {t0}ᶜ) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hdf'0).congr fun t ↦ slope_def_field f' t0 t
  have hmem : ∀ᶠ t in nhds t0, t ≠ t0 → 0 < (f' t - f' t0) / (t - t0) := by
    simpa [eventually_nhdsWithin_iff] using ht.eventually (lt_mem_nhds hdpos)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hmem
  let a : ℝ := t0 + min (δ / 2) ((b - t0) / 2)
  have ha_gt : t0 < a := by
    dsimp only [a]; linarith [lt_min (half_pos hδ0) (half_pos (sub_pos.mpr hb))]
  have ha_lt : a < b := by
    dsimp only [a]; linarith [min_le_right (δ / 2) ((b - t0) / 2), sub_pos.mpr hb]
  have ha_δ : a - t0 < δ := by
    dsimp only [a]; linarith [min_le_left (δ / 2) ((b - t0) / 2)]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' ha_gt
    (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt) fun t _ ↦ hdf t
  have hc_dist : dist c t0 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    exact (sub_lt_sub_right hc_mem.2 t0).trans ha_δ
  have hq := hδ hc_dist (ne_of_gt hc_mem.1)
  rw [hf'0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hc_mem.1)] at hq
  rw [hf0, sub_zero] at hc_eq
  have hfa : f a = (a - t0) * f' c := by
    field_simp [(sub_pos.mpr ha_gt).ne'] at hc_eq; linarith
  exact ⟨a, ⟨ha_gt, ha_lt⟩, hfa ▸ mul_pos (sub_pos.mpr ha_gt) hq⟩

/-- If `f π = 0` and `0 < (-s) * f'(π)`, then `f` satisfies `0 < s * f c` for some `c ∈ (b, π)`.
-/
theorem exists_mul_pos_Ioo_left_pi {f : ℝ → ℝ} {d s b : ℝ} (hb : b < Real.pi)
    (hfpi : f Real.pi = 0) (hd : HasDerivAt f d Real.pi) (hs : 0 < (-s) * d) :
    ∃ c ∈ Set.Ioo b Real.pi, 0 < s * f c := by
  have ht : Filter.Tendsto (fun t : ℝ ↦ (f t - f Real.pi) / (t - Real.pi))
      (nhdsWithin Real.pi {Real.pi}ᶜ) (nhds d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ slope_def_field f Real.pi t
  have ht_mul : Filter.Tendsto (fun t : ℝ ↦ (-s) * ((f t - f Real.pi) / (t - Real.pi)))
      (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhds ((-s) * d)) :=
    (tendsto_const_nhds.mul ht).mono_left (nhdsWithin_mono Real.pi fun _ ht ↦ ne_of_lt ht)
  have hpos_ev := ht_mul.eventually (lt_mem_nhds hs)
  obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ :=
    ((hpos_ev.and (eventually_nhdsWithin_of_forall fun _ ht ↦ ht)).and
      (nhdsWithin_le_nhds (lt_mem_nhds hb))).exists
  have hcneg : 0 < Real.pi - c := sub_pos.mpr hc2
  have heq : (-s) * ((f c - f Real.pi) / (c - Real.pi)) = (s * f c) / (Real.pi - c) := by
    rw [hfpi, sub_zero]
    have hne : c - Real.pi ≠ 0 := sub_ne_zero.mpr hc2.ne
    have hne2 : Real.pi - c ≠ 0 := hcneg.ne'
    field_simp [hne, hne2]
    ring
  rw [heq, div_pos_iff_of_pos_right hcneg] at hc1
  exact ⟨c, ⟨hc3, hc2⟩, hc1⟩

/-- Intermediate-value root extraction from signed products `0 < s * f a` and `0 < (-s) * f b`. -/
theorem exists_root_Ioo_of_mul_pos {f : ℝ → ℝ} (hcont : Continuous f) {a b s : ℝ}
    (hab : a < b) (ha : 0 < s * f a) (hb : 0 < (-s) * f b) :
    ∃ u ∈ Set.Ioo a b, f u = 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at ha
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · have hfa : f a < 0 := by nlinarith
    have hfb : 0 < f b := by nlinarith
    exact intermediate_value_Ioo hab.le hcont.continuousOn ⟨hfa, hfb⟩
  · have hfa : 0 < f a := by nlinarith
    have hfb : f b < 0 := by nlinarith
    exact intermediate_value_Ioo' hab.le hcont.continuousOn ⟨hfb, hfa⟩

/-- Alternating-sign chain root builder: given strictly increasing nodes `x : Fin (n + 1) → ℝ` in
`[0, π]` where `f (x i)` alternates signs, produces `n` distinct roots of `f` in `(0, π)`. -/
theorem exists_roots_of_alternating_chain {f : ℝ → ℝ} (hcont : Continuous f) {n : ℕ}
    (x : Fin (n + 1) → ℝ) (hx_strict : StrictMono x)
    (hx_lo : 0 ≤ x 0) (hx_hi : x ⟨n, Nat.lt_succ_self n⟩ ≤ Real.pi)
    (s0 : ℝ) (hsign : ∀ i : Fin (n + 1), 0 < s0 * (-1 : ℝ) ^ i.val * f (x i)) :
    ∃ u : Fin n → ℝ, (∀ i : Fin n, u i ∈ Set.Ioo 0 Real.pi ∧ f (u i) = 0) ∧
      Function.Injective u := by
  have hstep : ∀ i : Fin n, ∃ u ∈ Set.Ioo (x i.castSucc) (x i.succ), f u = 0 := by
    intro i
    have hlt : x i.castSucc < x i.succ := hx_strict (by simp [Fin.lt_def])
    have ha : 0 < (s0 * (-1 : ℝ) ^ i.val) * f (x i.castSucc) := by
      simpa [Fin.val_castSucc] using hsign i.castSucc
    have hb : 0 < (-(s0 * (-1 : ℝ) ^ i.val)) * f (x i.succ) := by
      have h := hsign i.succ
      rw [Fin.val_succ, pow_succ] at h
      linarith
    exact exists_root_Ioo_of_mul_pos hcont hlt ha hb
  choose u hu_mem hu_eq using hstep
  have hu_strict : StrictMono u := by
    intro i j hij
    have hi : u i < x i.succ := (hu_mem i).2
    have hj : x j.castSucc < u j := (hu_mem j).1
    have hle : i.succ ≤ j.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
    exact hi.trans ((hx_strict.monotone hle).trans_lt hj)
  refine ⟨u, fun i ↦ ⟨⟨?_, ?_⟩, hu_eq i⟩, hu_strict.injective⟩
  · exact (hx_lo.trans (hx_strict.monotone (Fin.zero_le i.castSucc))).trans_lt (hu_mem i).1
  · have hle : i.succ ≤ ⟨n, Nat.lt_succ_self n⟩ := by
      simp only [Fin.le_def, Fin.val_succ]; omega
    exact (hu_mem i).2.trans_le ((hx_strict.monotone hle).trans hx_hi)

/-- Semicircle multiplicity sufficiency bridge for `coeffSpacePoly N 2 ![γ₁, γ₂]`: if endpoint
multiplicities `m1, mn1` plus `2 * n` from `n` distinct zeros of `trigSinSum` in `(0, π)` reach
degree `N + 3`, then all complex zeros lie on the unit circle. -/
theorem allRootsOnUnitCircle_coeffSpacePoly_two_of_trigSinSum_roots {N n m1 mn1 : ℕ}
    (γ₁ γ₂ : ℝ)
    (hm1 : m1 ≤ ((coeffSpacePoly N 2 ![γ₁, γ₂]).map (algebraMap ℝ ℂ)).rootMultiplicity 1)
    (hmn1 : mn1 ≤ ((coeffSpacePoly N 2 ![γ₁, γ₂]).map (algebraMap ℝ ℂ)).rootMultiplicity (-1))
    {u : Fin n → ℝ}
    (hu_mem : ∀ i : Fin n, u i ∈ Set.Ioo 0 Real.pi ∧
      trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) (u i) = 0)
    (hu_inj : Function.Injective u) (hdeg : N + 3 ≤ m1 + mn1 + 2 * n) :
    AllRootsOnUnitCircle (coeffSpacePoly N 2 ![γ₁, γ₂]) := by
  let P := coeffSpacePoly N 2 ![γ₁, γ₂]
  have hP0 : P ≠ 0 := by
    dsimp only [P]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact antisymmetricReciprocalPoly_ne_zero N 2 (coeffExt_zero 2 _)
  have hdegP : P.natDegree = N + 3 := by
    dsimp only [P]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact natDegree_antisymmetricReciprocalPoly N 2 (coeffExt_zero 2 _)
  let U : Finset ℂ := Finset.univ.image (fun i : Fin n ↦ Complex.exp (Complex.I * u i))
  have hU_sub : U ⊆ upperOpenSemicircleRoots P := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    dsimp only [P]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact (exp_I_mul_mem_upperOpenSemicircleRoots_iff N 2 (coeffExt_zero 2 _)
      (hu_mem i).1).mpr (hu_mem i).2
  have hU_card : U.card = n := by
    rw [Finset.card_image_of_injective _ fun i j hij ↦
      hu_inj (injOn_Ioo_exp_I_mul (hu_mem i).1 (hu_mem j).1 hij), Finset.card_fin]
  have hU_mult : n ≤ ∑ z ∈ U, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
    calc n = ∑ _ ∈ U, (1 : ℕ) := by simp [hU_card]
      _ ≤ ∑ z ∈ U, (P.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
          dsimp only [P]
          rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
          exact one_le_rootMultiplicity_exp_I_mul N 2 (coeffExt_zero 2 _) (hu_mem i).2
  dsimp only [P] at hm1 hmn1 hdegP hU_mult ⊢
  exact allRootsOnUnitCircle_of_semicircle_mult_le hP0 hm1 hmn1 hU_sub (by omega)

/-! ### Section 3: $s = 2$ Trigonometric Derivatives and Endpoint Polynomial Evaluations -/

/-- Exact expansion of `trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t` for `1 ≤ N`. -/
theorem trigSinSum_two_eq {N : ℕ} (hN : 1 ≤ N) (γ₁ γ₂ t : ℝ) :
    trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t =
      Real.sin ((((N + 3 : ℕ) : ℝ) / 2) * t) -
        γ₁ * Real.sin ((((N + 1 : ℕ) : ℝ) / 2) * t) +
        γ₂ * Real.sin ((((N - 1 : ℕ) : ℝ) / 2) * t) := by
  rw [trigSinSum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : coeffExt 2 ![γ₁, γ₂] 0 = 1 := rfl
  have h1 : coeffExt 2 ![γ₁, γ₂] 1 = γ₁ := rfl
  have h2 : coeffExt 2 ![γ₁, γ₂] 2 = γ₂ := rfl
  rw [h0, h1, h2]
  simp only [pow_zero, pow_one, neg_one_sq, one_mul, mul_one, neg_one_mul, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, sub_zero]
  rw [show (((N + 2 + 1 : ℕ) : ℝ) / 2) = ((N + 3 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (((N + 3 : ℕ) : ℝ) / 2 - 1) = ((N + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (((N + 3 : ℕ) : ℝ) / 2 - 2) = ((N - 1 : ℕ) : ℝ) / 2 by
      rw [Nat.cast_sub hN]; push_cast; ring]
  ring

/-- First, second, and third derivatives of `t ↦ trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t` for
`1 ≤ N`. -/
theorem s2_trig_derivs {N : ℕ} (hN : 1 ≤ N) (γ₁ γ₂ : ℝ) :
    let S := fun t ↦ trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t
    let a : ℝ := ((N + 3 : ℕ) : ℝ) / 2
    let b : ℝ := ((N + 1 : ℕ) : ℝ) / 2
    let c : ℝ := ((N - 1 : ℕ) : ℝ) / 2
    let S1 : ℝ → ℝ := fun t ↦ a * Real.cos (a * t) - γ₁ * b * Real.cos (b * t) +
      γ₂ * c * Real.cos (c * t)
    let S2 : ℝ → ℝ := fun t ↦ -(a ^ 2) * Real.sin (a * t) + γ₁ * b ^ 2 * Real.sin (b * t) -
      γ₂ * c ^ 2 * Real.sin (c * t)
    let S3 : ℝ → ℝ := fun t ↦ -(a ^ 3) * Real.cos (a * t) + γ₁ * b ^ 3 * Real.cos (b * t) -
      γ₂ * c ^ 3 * Real.cos (c * t)
    (∀ t, HasDerivAt S (S1 t) t) ∧
      (∀ t, HasDerivAt S1 (S2 t) t) ∧
      (∀ t, HasDerivAt S2 (S3 t) t) := by
  intro S a b c S1 S2 S3
  have hS_eq : ∀ t, S t = Real.sin (a * t) - γ₁ * Real.sin (b * t) + γ₂ * Real.sin (c * t) :=
    fun t ↦ trigSinSum_two_eq hN γ₁ γ₂ t
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h1 := (Real.hasDerivAt_sin (a * t)).comp t (by simpa using (hasDerivAt_id t).const_mul a)
    have h2 := ((Real.hasDerivAt_sin (b * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul b)).const_mul γ₁
    have h3 := ((Real.hasDerivAt_sin (c * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul c)).const_mul γ₂
    convert (h1.sub h2).add h3 using 1
    · ext u; exact hS_eq u
    · dsimp only [S1]; ring
  · have h1 := ((Real.hasDerivAt_cos (a * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul a)).const_mul a
    have h2 := ((Real.hasDerivAt_cos (b * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul b)).const_mul (γ₁ * b)
    have h3 := ((Real.hasDerivAt_cos (c * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul c)).const_mul (γ₂ * c)
    convert (h1.sub h2).add h3 using 1
    · ext u
      simp only [S1, Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    · dsimp only [S2]; ring
  · have h1 := ((Real.hasDerivAt_sin (a * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul a)).const_mul (-(a ^ 2))
    have h2 := ((Real.hasDerivAt_sin (b * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul b)).const_mul (γ₁ * b ^ 2)
    have h3 := ((Real.hasDerivAt_sin (c * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul c)).const_mul (γ₂ * c ^ 2)
    convert (h1.add h2).sub h3 using 1
    · ext u
      simp only [S2, Pi.sub_apply, Pi.add_apply, Function.comp_apply]
    · dsimp only [S3]; ring

/-- Simultaneous vanishing of `S τ`, `S'(τ)`, and `S''(τ)` guarantees complex root
multiplicity `≥ 3` at `exp (I * τ)` for `coeffSpacePoly N 2 ![γ₁, γ₂]` (`1 ≤ N`). -/
theorem three_le_rootMultiplicity_exp_I_mul {N : ℕ} (hN : 1 ≤ N) (γ₁ γ₂ τ : ℝ)
    (hS0 : trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) τ = 0)
    (hS1 :
      let a : ℝ := ((N + 3 : ℕ) : ℝ) / 2;
      let b : ℝ := ((N + 1 : ℕ) : ℝ) / 2;
      let c : ℝ := ((N - 1 : ℕ) : ℝ) / 2;
      a * Real.cos (a * τ) - γ₁ * b * Real.cos (b * τ) + γ₂ * c * Real.cos (c * τ) = 0)
    (hS2 :
      let a : ℝ := ((N + 3 : ℕ) : ℝ) / 2;
      let b : ℝ := ((N + 1 : ℕ) : ℝ) / 2;
      let c : ℝ := ((N - 1 : ℕ) : ℝ) / 2;
      -(a ^ 2) * Real.sin (a * τ) + γ₁ * b ^ 2 * Real.sin (b * τ) -
        γ₂ * c ^ 2 * Real.sin (c * τ) = 0) :
    3 ≤ ((coeffSpacePoly N 2 ![γ₁, γ₂]).map (algebraMap ℝ ℂ)).rootMultiplicity
      (Complex.exp (Complex.I * τ)) := by
  let P := coeffSpacePoly N 2 ![γ₁, γ₂]
  let Pℂ : ℂ[X] := P.map (algebraMap ℝ ℂ)
  let z₀ : ℂ := Complex.exp (Complex.I * τ)
  have hP0 : P ≠ 0 := by
    dsimp only [P]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact antisymmetricReciprocalPoly_ne_zero N 2 (coeffExt_zero 2 _)
  have hPC0 : Pℂ ≠ 0 := Polynomial.map_ne_zero hP0
  let S : ℝ → ℝ := fun t ↦ trigSinSum N 2 (coeffExt 2 ![γ₁, γ₂]) t
  let a : ℝ := ((N + 3 : ℕ) : ℝ) / 2
  let b : ℝ := ((N + 1 : ℕ) : ℝ) / 2
  let c : ℝ := ((N - 1 : ℕ) : ℝ) / 2
  let S1 : ℝ → ℝ := fun t ↦ a * Real.cos (a * t) - γ₁ * b * Real.cos (b * t) +
    γ₂ * c * Real.cos (c * t)
  let S2 : ℝ → ℝ := fun t ↦ -(a ^ 2) * Real.sin (a * t) + γ₁ * b ^ 2 * Real.sin (b * t) -
    γ₂ * c ^ 2 * Real.sin (c * t)
  obtain ⟨hd1, hd2, _⟩ := s2_trig_derivs hN γ₁ γ₂
  have hC0 : trigCosSum N 2 (coeffExt 2 ![γ₁, γ₂]) τ = 0 := by
    rw [trigCosSum_eq_two_div_mul_deriv, (hd1 τ).deriv]
    change (2 / ((N + 2 + 1 : ℕ) : ℝ)) * S1 τ = 0
    have h1 : S1 τ = 0 := hS1
    rw [h1, mul_zero]
  have hm2 : 2 ≤ Pℂ.rootMultiplicity z₀ := by
    simpa [Pℂ, P, z₀, coeffSpacePoly_eq_antisymmetricReciprocalPoly] using
      two_le_rootMultiplicity_exp_I_mul N 2 (coeffExt_zero 2 ![γ₁, γ₂]) hS0 hC0
  have hdvd2 : (Polynomial.X - Polynomial.C z₀) ^ 2 ∣ Pℂ :=
    dvd_trans (pow_dvd_pow _ hm2) (Polynomial.pow_rootMultiplicity_dvd _ _)
  obtain ⟨Q, hQ⟩ := hdvd2
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  have hg : ∀ t, HasDerivAt g (Complex.I * g t) t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
    have he := (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).scomp t hlin
    convert he using 1; rfl
  let cN : ℂ := ((N + 2 + 1 : ℕ) : ℂ) / 2
  let A : ℝ → ℂ := fun t ↦ -2 * Complex.I * Complex.exp (Complex.I * (cN * (t : ℂ)))
  let A' : ℝ → ℂ := fun t ↦ Complex.I * cN * A t
  let A'' : ℝ → ℂ := fun t ↦ Complex.I * cN * A' t
  have hA : ∀ t, HasDerivAt A (A' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (cN * (u : ℂ))) (Complex.I * cN) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).ofReal_comp.const_mul cN).const_mul Complex.I
    have he := ((Complex.hasDerivAt_exp (Complex.I * (cN * (t : ℂ)))).scomp t hlin).const_mul
      (-2 * Complex.I)
    convert he using 1
    · rfl
    · dsimp only [A', A]; rw [smul_eq_mul]; ring
  have hA' : ∀ t, HasDerivAt A' (A'' t) t := fun t ↦ by
    convert (hA t).const_mul (Complex.I * cN) using 1
  let h : ℝ → ℂ := fun t ↦ Pℂ.eval (g t)
  have hh_eq1 : ∀ t, h t = A t * (S t : ℂ) := fun t ↦ by
    dsimp only [h, g, Pℂ, P, A, S, cN]
    rw [Polynomial.eval_map_algebraMap, coeffSpacePoly_eq_antisymmetricReciprocalPoly,
      aeval_exp_I_mul_antisymmetricReciprocalPoly]
  have hh_eq2 : ∀ t, h t = (g t - z₀) ^ 2 * Q.eval (g t) := fun t ↦ by
    dsimp only [h]
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
  have hd_left : ∀ t, HasDerivAt h (A' t * (S t : ℂ) + A t * (S1 t : ℂ)) t := fun t ↦ by
    have hm := (hA t).mul (hd1 t).ofReal_comp
    convert hm using 1
    ext u; exact hh_eq1 u
  let W : ℝ → ℂ := fun t ↦ 2 * (Complex.I * g t) * Q.eval (g t) +
    (g t - z₀) * ((Complex.I * g t) * Q.derivative.eval (g t))
  have hd_right : ∀ t, HasDerivAt h ((g t - z₀) * W t) t := fun t ↦ by
    have hu : HasDerivAt (fun u : ℝ ↦ g u - z₀) (Complex.I * g t) t :=
      (hg t).sub_const z₀
    have hu2 : HasDerivAt (fun u : ℝ ↦ (g u - z₀) ^ 2)
        ((2 : ℕ) * (g t - z₀) ^ (2 - 1) * (Complex.I * g t)) t := hu.pow 2
    have hQg : HasDerivAt (fun u : ℝ ↦ Q.eval (g u))
        ((Complex.I * g t) * Q.derivative.eval (g t)) t := by
      convert (Q.hasDerivAt (g t)).scomp t (hg t) using 1; rfl
    convert hu2.mul hQg using 1
    · ext u; exact hh_eq2 u
    · dsimp only [W]; push_cast; ring
  have hderiv_eq : (fun t : ℝ ↦ (g t - z₀) * W t) =
      (fun t : ℝ ↦ A' t * (S t : ℂ) + A t * (S1 t : ℂ)) := by
    ext t; exact (hd_right t).unique (hd_left t)
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ A' t * (S t : ℂ) + A t * (S1 t : ℂ)) 0 τ := by
    have hs1 : HasDerivAt (fun t : ℝ ↦ A' t * (S t : ℂ))
        (A'' τ * (S τ : ℂ) + A' τ * (S1 τ : ℂ)) τ := (hA' τ).mul (hd1 τ).ofReal_comp
    have hs2 : HasDerivAt (fun t : ℝ ↦ A t * (S1 t : ℂ))
        (A' τ * (S1 τ : ℂ) + A τ * (S2 τ : ℂ)) τ := (hA τ).mul (hd2 τ).ofReal_comp
    have h0 : S τ = 0 := hS0
    have h1 : S1 τ = 0 := hS1
    have h2 : S2 τ = 0 := hS2
    convert hs1.add hs2 using 1
    simp [h0, h1, h2]
  have hQ'g : HasDerivAt (fun u : ℝ ↦ Q.derivative.eval (g u))
      ((Complex.I * g τ) * Q.derivative.derivative.eval (g τ)) τ := by
    convert (Q.derivative.hasDerivAt (g τ)).scomp τ (hg τ) using 1; rfl
  have hQg : HasDerivAt (fun u : ℝ ↦ Q.eval (g u))
      ((Complex.I * g τ) * Q.derivative.eval (g τ)) τ := by
    convert (Q.hasDerivAt (g τ)).scomp τ (hg τ) using 1; rfl
  have hW1 : HasDerivAt (fun t : ℝ ↦ 2 * (Complex.I * g t) * Q.eval (g t))
      ((2 * (Complex.I * (Complex.I * g τ))) * Q.eval (g τ) +
        (2 * (Complex.I * g τ)) * ((Complex.I * g τ) * Q.derivative.eval (g τ))) τ :=
    (((hg τ).const_mul Complex.I).const_mul 2).mul hQg
  have hW2 : HasDerivAt (fun t : ℝ ↦ (g t - z₀) * ((Complex.I * g t) * Q.derivative.eval (g t)))
      ((Complex.I * g τ) * ((Complex.I * g τ) * Q.derivative.eval (g τ)) +
        (g τ - z₀) * ((Complex.I * (Complex.I * g τ)) * Q.derivative.eval (g τ) +
          (Complex.I * g τ) * ((Complex.I * g τ) * Q.derivative.derivative.eval (g τ)))) τ :=
    ((hg τ).sub_const z₀).mul (((hg τ).const_mul Complex.I).mul hQ'g)
  have hw' := hW1.add hW2
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ (g t - z₀) * W t)
      ((Complex.I * g τ) * W τ + (g τ - z₀) * _) τ :=
    ((hg τ).sub_const z₀).mul hw'
  rw [hderiv_eq] at hd_rhs
  have heq0 := hd_rhs.unique hd_lhs
  have hgτ : g τ = z₀ := rfl
  rw [hgτ, sub_self, zero_mul, add_zero] at heq0
  have hQ0 : Q.eval z₀ = 0 := by
    have heq' : (-2 : ℂ) * z₀ ^ 2 * Q.eval z₀ = 0 := by
      have hwτ : W τ = 2 * (Complex.I * z₀) * Q.eval z₀ := by
        dsimp only [W]; rw [hgτ, sub_self, zero_mul, add_zero]
      rw [hwτ] at heq0
      calc (-2 : ℂ) * z₀ ^ 2 * Q.eval z₀
        _ = (Complex.I ^ 2) * (2 * z₀ ^ 2 * Q.eval z₀) := by rw [Complex.I_sq]; ring
        _ = Complex.I * z₀ * (2 * (Complex.I * z₀) * Q.eval z₀) := by ring
        _ = 0 := heq0
    have hcoeff_ne : (-2 : ℂ) * z₀ ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.exp_ne_zero _))
    exact (mul_eq_zero.mp heq').resolve_left hcoeff_ne
  obtain ⟨Q3, hQ3⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
  have hdvd3 : (Polynomial.X - Polynomial.C z₀) ^ 3 ∣ Pℂ := by
    refine ⟨Q3, ?_⟩
    rw [hQ, hQ3]
    ring
  exact (Polynomial.le_rootMultiplicity_iff hPC0).mpr hdvd3

/-- Closed-form polynomial expansion of `coeffSpacePoly N 2 ![γ₁, γ₂]`. -/
theorem coeffSpacePoly_two_eq (N : ℕ) (γ₁ γ₂ : ℝ) :
    coeffSpacePoly N 2 ![γ₁, γ₂] =
      (1 - Polynomial.X ^ (N + 3)) - Polynomial.C γ₁ * (Polynomial.X - Polynomial.X ^ (N + 2)) +
        Polynomial.C γ₂ * (Polynomial.X ^ 2 - Polynomial.X ^ (N + 1)) := by
  rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly, antisymmetricReciprocalPoly_def,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : coeffExt 2 ![γ₁, γ₂] 0 = 1 := rfl
  have h1 : coeffExt 2 ![γ₁, γ₂] 1 = γ₁ := rfl
  have h2 : coeffExt 2 ![γ₁, γ₂] 2 = γ₂ := rfl
  rw [h0, h1, h2]
  simp only [pow_zero, pow_one, neg_one_sq, one_mul, mul_one, Polynomial.C_1, Nat.sub_zero,
    neg_one_mul, Polynomial.C_neg, show N + 2 + 1 = N + 3 by omega,
    show N + 3 - 1 = N + 2 by omega, show N + 3 - 2 = N + 1 by omega]
  ring

/-- Constant-term evaluation `(coeffSpacePoly N 2 ![γ₁, γ₂]).eval 0 = 1`. -/
theorem eval_zero_coeffSpacePoly_two (N : ℕ) (γ₁ γ₂ : ℝ) :
    (coeffSpacePoly N 2 ![γ₁, γ₂]).eval 0 = 1 := by
  rw [coeffSpacePoly_two_eq]
  simp

/-- Closed-form first derivative at `z = 1` for `coeffSpacePoly N 2 ![γ₁, γ₂]` (`2 ≤ N`). -/
theorem eval_one_deriv_coeffSpacePoly_two {N : ℕ} (hN : 2 ≤ N) (γ₁ γ₂ : ℝ) :
    (coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.eval 1 =
      -((N + 3 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ) * γ₁ - ((N - 1 : ℕ) : ℝ) * γ₂ := by
  rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly,
    eval_one_derivative_antisymmetricReciprocalPoly (s := 2) hN (coeffExt_zero 2 _),
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
  have h1 : coeffExt 2 ![γ₁, γ₂] 1 = γ₁ := rfl
  have h2 : coeffExt 2 ![γ₁, γ₂] 2 = γ₂ := rfl
  rw [h1, h2]
  simp only [pow_one, neg_one_mul, neg_one_sq, one_mul, mul_one,
    show N + 2 + 1 - 2 * 1 = N + 1 by omega, show N + 2 + 1 - 2 * 2 = N - 1 by omega,
    show N + 2 + 1 = N + 3 by omega]
  ring

/-- Closed-form evaluation at `z = -1` for `coeffSpacePoly N 2 ![γ₁, γ₂]` when `Even N`. -/
theorem eval_neg_one_coeffSpacePoly_two_of_even {N : ℕ} (heven : Even N) (γ₁ γ₂ : ℝ) :
    (coeffSpacePoly N 2 ![γ₁, γ₂]).eval (-1) = 2 * (1 + γ₁ + γ₂) := by
  obtain ⟨m, hm⟩ := heven
  have hp3 : (-1 : ℝ) ^ (N + 3) = -1 := Odd.neg_one_pow ⟨m + 1, by omega⟩
  have hp2 : (-1 : ℝ) ^ (N + 2) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
  have hp1 : (-1 : ℝ) ^ (N + 1) = -1 := Odd.neg_one_pow ⟨m, by omega⟩
  rw [coeffSpacePoly_two_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, hp3, hp2, hp1]
  ring

/-- Closed-form first derivative at `z = -1` for `coeffSpacePoly N 2 ![γ₁, γ₂]` when `Even N` and
`2 ≤ N`. -/
theorem eval_neg_one_deriv_coeffSpacePoly_two_of_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    (γ₁ γ₂ : ℝ) :
    (coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.eval (-1) =
      -((N + 3 : ℕ) : ℝ) * (1 + γ₁ + γ₂) := by
  have hev : Even (N - 2) := by obtain ⟨m, rfl⟩ := heven; exact ⟨m - 1, by omega⟩
  rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly,
    eval_neg_one_derivative_antisymmetricReciprocalPoly_of_even hN hev (coeffExt_zero 2 _),
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
  have h1 : coeffExt 2 ![γ₁, γ₂] 1 = γ₁ := rfl
  have h2 : coeffExt 2 ![γ₁, γ₂] 2 = γ₂ := rfl
  rw [h1, h2, show N + 2 + 1 = N + 3 by omega]
  ring

/-- Closed-form first derivative at `z = -1` for `coeffSpacePoly N 2 ![γ₁, γ₂]` when `Odd N` and
`2 ≤ N`. -/
theorem eval_neg_one_deriv_coeffSpacePoly_two_of_odd {N : ℕ} (hN : 2 ≤ N) (hodd : Odd N)
    (γ₁ γ₂ : ℝ) :
    (coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.eval (-1) =
      ((N + 3 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ) * γ₁ + ((N - 1 : ℕ) : ℝ) * γ₂ := by
  have hodd' : Odd (N - 2) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m - 1, by omega⟩
  rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly,
    eval_neg_one_derivative_antisymmetricReciprocalPoly_of_odd hN hodd' (coeffExt_zero 2 _),
    show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by decide)]
  have h1 : coeffExt 2 ![γ₁, γ₂] 1 = γ₁ := rfl
  have h2 : coeffExt 2 ![γ₁, γ₂] 2 = γ₂ := rfl
  rw [h1, h2, show N + 2 + 1 = N + 3 by omega, show N + 3 - 2 * 1 = N + 1 by omega,
    show N + 3 - 2 * 2 = N - 1 by omega]
  ring

private lemma double_deriv_X_pow {n : ℕ} (_hn : 2 ≤ n) :
    (Polynomial.X ^ n : ℝ[X]).derivative.derivative =
      Polynomial.C ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * Polynomial.X ^ (n - 2) := by
  rw [Polynomial.derivative_X_pow, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Nat.sub_sub, ← mul_assoc, ← Polynomial.C_mul]

private lemma triple_deriv_X_pow {n : ℕ} (hn : 3 ≤ n) :
    (Polynomial.X ^ n : ℝ[X]).derivative.derivative.derivative =
      Polynomial.C ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ)) *
        Polynomial.X ^ (n - 3) := by
  rw [double_deriv_X_pow (by omega), Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    Nat.sub_sub, ← mul_assoc, ← Polynomial.C_mul]

/-- If `(coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.eval 1 = 0` (`2 ≤ N`), then its second
derivative at `1` also vanishes. -/
theorem eval_double_deriv_one_coeffSpacePoly_two {N : ℕ} (hN : 2 ≤ N)
    (γ₁ γ₂ : ℝ) (hP1 : (coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.eval 1 = 0) :
    (coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.derivative.eval 1 = 0 := by
  have hd1 := eval_one_deriv_coeffSpacePoly_two hN γ₁ γ₂
  have hd2_eq : (coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.derivative =
      -(Polynomial.X ^ (N + 3) : ℝ[X]).derivative.derivative -
        Polynomial.C γ₁ * (-(Polynomial.X ^ (N + 2) : ℝ[X]).derivative.derivative) +
        Polynomial.C γ₂ *
          (Polynomial.C 2 - (Polynomial.X ^ (N + 1) : ℝ[X]).derivative.derivative) := by
    rw [coeffSpacePoly_two_eq]
    have h2X : ((Polynomial.X : ℝ[X]) ^ 2).derivative.derivative = Polynomial.C 2 := by
      rw [double_deriv_X_pow (le_refl 2), Nat.sub_self, pow_zero, mul_one]; norm_num
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_neg, zero_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      h2X]
  rw [hd2_eq, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_C,
    double_deriv_X_pow (by omega : 2 ≤ N + 3), double_deriv_X_pow (by omega : 2 ≤ N + 2),
    double_deriv_X_pow (by omega : 2 ≤ N + 1)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, show N + 3 - 1 = N + 2 by omega, show N + 2 - 1 = N + 1 by omega,
    show N + 1 - 1 = N by omega]
  rw [hd1, Nat.cast_sub (by omega : 1 ≤ N)] at hP1
  push_cast at hP1 ⊢
  linear_combination ((N : ℝ) + 2) * hP1

/-- For `2 ≤ N`, vanishing of `(coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.eval 1` forces complex
root multiplicity `≥ 3` at `1`. -/
theorem three_le_rootMultiplicity_one_coeffSpacePoly_two {N : ℕ} (hN : 2 ≤ N)
    (γ₁ γ₂ : ℝ) (hP1 : (coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.eval 1 = 0) :
    3 ≤ ((coeffSpacePoly N 2 ![γ₁, γ₂]).map (algebraMap ℝ ℂ)).rootMultiplicity 1 := by
  let P := coeffSpacePoly N 2 ![γ₁, γ₂]
  have hP0 : P ≠ 0 := by
    dsimp only [P]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact antisymmetricReciprocalPoly_ne_zero N 2 (coeffExt_zero 2 _)
  have hev1 : P.eval 1 = 0 := by
    dsimp only [P]
    rw [coeffSpacePoly_eq_antisymmetricReciprocalPoly]
    exact eval_one_antisymmetricReciprocalPoly N 2 _
  have hev2 : P.derivative.derivative.eval 1 = 0 :=
    eval_double_deriv_one_coeffSpacePoly_two hN γ₁ γ₂ hP1
  simpa using three_le_rootMultiplicity_of_eval_eq_zero hP0 1 hev1 hP1 hev2

/-- Second derivative at `z = -1` on the even-$N$ $U_\pi$ line `γ₂ = -γ₁ - 1` (`2 ≤ N`, `Even N`).
-/
theorem eval_double_deriv_neg_one_coeffSpacePoly_two_of_even {N : ℕ} (hN : 2 ≤ N)
    (heven : Even N) (γ₁ : ℝ) :
    (coeffSpacePoly N 2 ![γ₁, -γ₁ - 1]).derivative.derivative.eval (-1) =
      2 * ((N : ℝ) * γ₁ + 2 * ((N + 1 : ℕ) : ℝ)) := by
  have hd2_eq : (coeffSpacePoly N 2 ![γ₁, -γ₁ - 1]).derivative.derivative =
      -(Polynomial.X ^ (N + 3) : ℝ[X]).derivative.derivative -
        Polynomial.C γ₁ * (-(Polynomial.X ^ (N + 2) : ℝ[X]).derivative.derivative) +
        Polynomial.C (-γ₁ - 1) *
          (Polynomial.C 2 - (Polynomial.X ^ (N + 1) : ℝ[X]).derivative.derivative) := by
    rw [coeffSpacePoly_two_eq]
    have h2X : ((Polynomial.X : ℝ[X]) ^ 2).derivative.derivative = Polynomial.C 2 := by
      rw [double_deriv_X_pow (le_refl 2), Nat.sub_self, pow_zero, mul_one]; norm_num
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_neg, zero_sub, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      h2X]
  obtain ⟨m, hm⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hp1 : (-1 : ℝ) ^ (N + 1) = -1 := Odd.neg_one_pow ⟨m, by omega⟩
  have hp2 : (-1 : ℝ) ^ N = 1 := Even.neg_one_pow ⟨m, hm⟩
  have hp3 : (-1 : ℝ) ^ (N - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
  rw [hd2_eq, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_C,
    double_deriv_X_pow (by omega : 2 ≤ N + 3), double_deriv_X_pow (by omega : 2 ≤ N + 2),
    double_deriv_X_pow (by omega : 2 ≤ N + 1)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    show N + 3 - 2 = N + 1 by omega, show N + 2 - 2 = N by omega,
    show N + 1 - 2 = N - 1 by omega, show N + 3 - 1 = N + 2 by omega,
    show N + 2 - 1 = N + 1 by omega, show N + 1 - 1 = N by omega, hp1, hp2, hp3]
  push_cast
  ring

/-- Third derivative at `z = -1` vanishes at the even-$N$ left vertex `(-2(N+1)/N, (N+2)/N)`
(`4 ≤ N`, `Even N`). -/
theorem eval_triple_deriv_neg_one_leftVertex_of_even {N : ℕ} (hN : 4 ≤ N) (heven : Even N) :
    let γ₁ : ℝ := -2 * ((N + 1 : ℕ) : ℝ) / (N : ℝ)
    let γ₂ : ℝ := ((N + 2 : ℕ) : ℝ) / (N : ℝ)
    (coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.derivative.derivative.eval (-1) = 0 := by
  intro γ₁ γ₂
  have hd3_eq : (coeffSpacePoly N 2 ![γ₁, γ₂]).derivative.derivative.derivative =
      -(Polynomial.X ^ (N + 3) : ℝ[X]).derivative.derivative.derivative +
        Polynomial.C γ₁ * (Polynomial.X ^ (N + 2) : ℝ[X]).derivative.derivative.derivative -
        Polynomial.C γ₂ * (Polynomial.X ^ (N + 1) : ℝ[X]).derivative.derivative.derivative := by
    rw [coeffSpacePoly_two_eq]
    have hx1 : (Polynomial.X : ℝ[X]).derivative.derivative.derivative = 0 := by simp
    have hx2 : ((Polynomial.X : ℝ[X]) ^ 2).derivative.derivative.derivative = 0 := by
      simp only [double_deriv_X_pow (le_refl 2), Nat.sub_self, pow_zero, mul_one,
        Polynomial.derivative_C]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_neg, zero_sub, Polynomial.derivative_C_mul, hx1, hx2]
    ring
  obtain ⟨m, hm⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have hp1 : (-1 : ℝ) ^ N = 1 := Even.neg_one_pow ⟨m, hm⟩
  have hp2 : (-1 : ℝ) ^ (N - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
  have hp3 : (-1 : ℝ) ^ (N - 2) = 1 := Even.neg_one_pow ⟨m - 1, by omega⟩
  rw [hd3_eq, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    triple_deriv_X_pow (by omega : 3 ≤ N + 3), triple_deriv_X_pow (by omega : 3 ≤ N + 2),
    triple_deriv_X_pow (by omega : 3 ≤ N + 1)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    show N + 3 - 3 = N by omega, show N + 2 - 3 = N - 1 by omega,
    show N + 1 - 3 = N - 2 by omega, show N + 3 - 1 = N + 2 by omega,
    show N + 3 - 2 = N + 1 by omega, show N + 2 - 1 = N + 1 by omega,
    show N + 2 - 2 = N by omega, show N + 1 - 1 = N by omega, show N + 1 - 2 = N - 1 by omega,
    hp1, hp2, hp3]
  rw [Nat.cast_sub (by omega : 1 ≤ N)]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [γ₁, γ₂]
  push_cast
  field_simp [hN0]
  ring

end

end Papers.arxiv_2602_19132
