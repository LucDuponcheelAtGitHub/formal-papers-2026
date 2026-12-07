module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie C. Blackwood, Katerina Nik, Simon
   Nik, "Dynamics of Coral-Macroalgae Interactions under Crowding", arXiv:2606.14955,
   https://arxiv.org/abs/2606.14955. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14955.Boundary

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interior Equilibria, Stability, and Classification

This module formalizes Subsections 4.1–4.3 of Blackwood, Nik, and Nik
(`arXiv:2606.14955`):

- **Subsection 4.1**: Reduction of interior equilibria in `Ω` to roots
  of `L(y) = F(K(y), y)` on `(0, y_C)` (**Lemma 4.1**), endpoint values
  Eq. (4.2), derivative formulas Eq. (4.3), equivalence of strict concavity of `L` on
  `(0, y_C]` and `[0, y_C]`, and sufficient conditions (`0 < δ ≤ 1` or `δ ≥ 2` with
  Eq. (4.4)) for `L''(y) < 0` on `(0, y_C]` and strict concavity of `L` on `(0, y_C]`
  (**Lemma 4.2**).
- **Subsection 4.2**: Trace (Eq. (4.6)), chain-rule derivative
  identity (Eq. (4.7)), determinant (Eq. (4.8)), positive discriminant, and local
  stability of an interior equilibrium `E⋆ = (K(y⋆), y⋆)` determined by the sign of `L'(y⋆)`.
- **Subsection 4.3**: Grazing-independent profile `g̃(y)`
  (Eq. (4.9)), critical saddle-node threshold `g⋆ = max_{y ∈ [0, y_C]} g̃(y) ∈ [g₁, γ - n)`
  (Eq. (4.10)), and the full classification of interior equilibria across low, intermediate,
  and high grazing regimes when `L` is strictly concave on `(0, y_C]` (**Theorem 4.3**).

Subsection 4.4 (the non-concave regime `1 < δ < 2`) is formalized
in `Papers.arxiv_2606_14955.NonConcave`.
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2606_14955

noncomputable section

/-! ### 1. The Reduced Equation and Its Derivatives (Subsection 4.1) -/

private theorem hasDerivAt_one_sub_interior (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
  have h : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - id t) (0 - 1) y :=
    (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
  simpa [zero_sub] using h

private theorem hasDerivAt_inv_one_sub {y : ℝ} (hy1 : y ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) ((1 - y) ^ 2)⁻¹ y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  convert (hasDerivAt_one_sub_interior y).fun_inv h1y using 1
  field_simp [h1y]

private theorem hasDerivAt_inv_one_sub_sq {y : ℝ} (hy1 : y ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ ((1 - t) ^ 2)⁻¹) (2 / (1 - y) ^ 3) y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hfun : (fun t : ℝ ↦ (1 - t) ^ 2) = fun t ↦ (1 - t) * (1 - t) :=
    funext fun t ↦ sq (1 - t)
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - y)) y := by
    rw [hfun]
    convert (hasDerivAt_one_sub_interior y).fun_mul (hasDerivAt_one_sub_interior y) using 1
    ring
  convert hsq.fun_inv (pow_ne_zero 2 h1y) using 1
  field_simp [h1y]

private theorem hasDerivAt_inv_one_sub_cube {y : ℝ} (hy1 : y ≠ 1) :
    HasDerivAt (fun t : ℝ ↦ ((1 - t) ^ 3)⁻¹) (3 / (1 - y) ^ 4) y := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hfun2 : (fun t : ℝ ↦ (1 - t) ^ 2) = fun t ↦ (1 - t) * (1 - t) :=
    funext fun t ↦ sq (1 - t)
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - y)) y := by
    rw [hfun2]
    convert (hasDerivAt_one_sub_interior y).fun_mul (hasDerivAt_one_sub_interior y) using 1
    ring
  have hfun3 : (fun t : ℝ ↦ (1 - t) ^ 3) = fun t ↦ (1 - t) ^ 2 * (1 - t) :=
    funext fun t ↦ by ring
  have hcube : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 3) (-3 * (1 - y) ^ 2) y := by
    rw [hfun3]
    convert hsq.fun_mul (hasDerivAt_one_sub_interior y) using 1
    ring
  convert hcube.fun_inv (pow_ne_zero 3 h1y) using 1
  field_simp [h1y]

/-- First derivative `HasDerivAt` for `L(y)` on `y > 0, y ≠ 1` (Eq. (4.3)). -/
theorem hasDerivAt_reducedL {p : ModelParams} {y : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) :
    HasDerivAt (reducedL p) (reducedLDeriv p y) y := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ p.δ) (p.δ * y ^ (p.δ - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
  have h1 :
      HasDerivAt (fun t : ℝ ↦ p.a + p.m₀ + p.b * t + p.d * t ^ p.δ)
        (p.b + p.d * (p.δ * y ^ (p.δ - 1))) y := by
    have hb : HasDerivAt (fun t : ℝ ↦ p.b * t) p.b y := by
      simpa using (hasDerivAt_id y).const_mul p.b
    have hd : HasDerivAt (fun t : ℝ ↦ p.d * t ^ p.δ) (p.d * (p.δ * y ^ (p.δ - 1))) y :=
      hrpow.const_mul p.d
    convert ((hasDerivAt_const y (p.a + p.m₀)).fun_add hb).fun_add hd using 1
    ring
  have h2 :
      HasDerivAt
        (fun t : ℝ ↦ p.γ * (p.a + p.m₀ + p.b * t + p.d * t ^ p.δ) / (p.a + p.b) - p.n)
        (p.γ * (p.b + p.d * (p.δ * y ^ (p.δ - 1))) / (p.a + p.b)) y := by
    convert ((h1.const_mul p.γ).div_const (p.a + p.b)).sub_const p.n using 1
  have h3 : HasDerivAt (fun t : ℝ ↦ (p.a - p.γ) * t) (p.a - p.γ) y := by
    simpa using (hasDerivAt_id y).const_mul (p.a - p.γ)
  have hgraz : HasDerivAt (fun t : ℝ ↦ p.g / (1 - t)) (p.g / (1 - y) ^ 2) y := by
    have hfun : (fun t : ℝ ↦ p.g / (1 - t)) = fun t ↦ p.g * (1 - t)⁻¹ :=
      funext fun t ↦ div_eq_mul_inv p.g (1 - t)
    rw [hfun]
    convert (hasDerivAt_inv_one_sub hy1).const_mul p.g using 1
    ring
  exact ((h2.fun_add h3).fun_sub hgraz).congr_deriv (by simp only [reducedLDeriv_apply]; ring)

/-- Second derivative `HasDerivAt` for `L'(y)` on `y > 0, y ≠ 1` (Eq. (4.3)). -/
theorem hasDerivAt_reducedLDeriv {p : ModelParams} {y : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) :
    HasDerivAt (reducedLDeriv p) (reducedLSecondDeriv p y) y := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (p.δ - 1)) ((p.δ - 1) * y ^ (p.δ - 1 - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
  have h1 :
      HasDerivAt
        (fun t : ℝ ↦
          p.γ * (p.b + p.δ * p.d * t ^ (p.δ - 1)) / (p.a + p.b) + (p.a - p.γ))
        (p.γ * (p.δ * p.d * ((p.δ - 1) * y ^ (p.δ - 1 - 1))) / (p.a + p.b)) y := by
    have ha :
        HasDerivAt (fun t : ℝ ↦ p.b + p.δ * p.d * t ^ (p.δ - 1))
          (p.δ * p.d * ((p.δ - 1) * y ^ (p.δ - 1 - 1))) y := by
      convert (hrpow.const_mul (p.δ * p.d)).const_add p.b using 1
    convert ((ha.const_mul p.γ).div_const (p.a + p.b)).add_const (p.a - p.γ) using 1
  have h2 : HasDerivAt (fun t : ℝ ↦ p.g / (1 - t) ^ 2) (2 * p.g / (1 - y) ^ 3) y := by
    have hfun : (fun t : ℝ ↦ p.g / (1 - t) ^ 2) = fun t ↦ p.g * ((1 - t) ^ 2)⁻¹ :=
      funext fun t ↦ div_eq_mul_inv p.g ((1 - t) ^ 2)
    rw [hfun]
    convert (hasDerivAt_inv_one_sub_sq hy1).const_mul p.g using 1
    ring
  refine (h1.fun_sub h2).congr_deriv ?_
  simp only [reducedLSecondDeriv_apply]
  have hexp : p.δ - 1 - 1 = p.δ - 2 := by ring
  rw [hexp]
  ring

/-- Third derivative `HasDerivAt` for `L''(y)` on `y > 0, y ≠ 1`. -/
theorem hasDerivAt_reducedLSecondDeriv {p : ModelParams} {y : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) :
    HasDerivAt (reducedLSecondDeriv p) (reducedLThirdDeriv p y) y := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (p.δ - 2)) ((p.δ - 2) * y ^ (p.δ - 2 - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
  have h1 :
      HasDerivAt
        (fun t : ℝ ↦ p.γ * p.δ * (p.δ - 1) * p.d * t ^ (p.δ - 2) / (p.a + p.b))
        (p.γ * p.δ * (p.δ - 1) * p.d * ((p.δ - 2) * y ^ (p.δ - 2 - 1)) / (p.a + p.b)) y :=
    (hrpow.const_mul (p.γ * p.δ * (p.δ - 1) * p.d)).div_const (p.a + p.b)
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * p.g / (1 - t) ^ 3) (6 * p.g / (1 - y) ^ 4) y := by
    have hfun : (fun t : ℝ ↦ 2 * p.g / (1 - t) ^ 3) = fun t ↦ 2 * p.g * ((1 - t) ^ 3)⁻¹ :=
      funext fun t ↦ div_eq_mul_inv (2 * p.g) ((1 - t) ^ 3)
    rw [hfun]
    convert (hasDerivAt_inv_one_sub_cube hy1).const_mul (2 * p.g) using 1
    ring
  refine (h1.fun_sub h2).congr_deriv ?_
  simp only [reducedLThirdDeriv_apply]
  have hexp : p.δ - 2 - 1 = p.δ - 3 := by ring
  rw [hexp]
  ring

/-- For `1 < δ < 2` and `0 < y < 1`, `L'''(y) < 0`. -/
theorem reducedLThirdDeriv_neg_of_Ioo_one_two {p : ModelParams} (h : GeneralAssumptions p)
    (hδ1 : 1 < p.δ) (hδ2 : p.δ < 2) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    reducedLThirdDeriv p y < 0 := by
  simp only [reducedLThirdDeriv_apply]
  have hnum_neg : p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * p.d * y ^ (p.δ - 3) < 0 := by
    have h1 : 0 < p.γ * p.δ * (p.δ - 1) :=
      mul_pos (mul_pos h.γ_pos h.δ_pos) (sub_pos.mpr hδ1)
    have h2 : p.δ - 2 < 0 := sub_neg.mpr hδ2
    have h3 : 0 < p.d * y ^ (p.δ - 3) := mul_pos h.d_pos (Real.rpow_pos_of_pos hy0 _)
    have hprod : p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * (p.d * y ^ (p.δ - 3)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
    linarith [show p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * p.d * y ^ (p.δ - 3) =
      p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * (p.d * y ^ (p.δ - 3)) by ring]
  have hterm1 :
      p.γ * p.δ * (p.δ - 1) * (p.δ - 2) * p.d * y ^ (p.δ - 3) / (p.a + p.b) < 0 :=
    div_neg_of_neg_of_pos hnum_neg h.a_add_b_pos
  have hterm2 : 0 < 6 * p.g / (1 - y) ^ 4 :=
    div_pos (mul_pos (by norm_num) h.g_pos) (pow_pos (sub_pos.mpr hy1) 4)
  linarith

/-- **Lemma 4.1**: Under `(GA)`, for every `y ∈ (0, y_C)`, the coral
nullcline point `(K(y), y)` lies in the open biologically relevant simplex `Ω`. -/
theorem mem_bioRegion_coralNullcline {p : ModelParams} (h : GeneralAssumptions p) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) (yC p)) :
    (coralNullcline p y, y) ∈ bioRegion := by
  have hx_pos : 0 < coralNullcline p y := (coralNullcline_mem_Ioo h hy).1
  have hy1 : y < 1 := lt_trans hy.2 (yC_lt_one h)
  have hxy_lt_one : coralNullcline p y + y < 1 := by
    simp only [coralNullcline_apply]
    rw [div_add' _ _ _ h.a_add_b_pos.ne', div_lt_one h.a_add_b_pos]
    have hay : p.a * y < p.a := mul_lt_of_lt_one_right h.a_pos hy1
    have hpow : 0 ≤ p.d * y ^ p.δ := mul_nonneg h.d_pos.le (Real.rpow_nonneg hy.1.le _)
    linarith [h.m₀_pos]
  exact ⟨hx_pos, hy.1, hxy_lt_one⟩

/-- Interior equilibria of Eq. (2.5) correspond bijectively to roots of `L` in `(0, y_C)`. -/
theorem isInteriorEquilibrium_iff_reducedL {p : ModelParams} (h : GeneralAssumptions p)
    (x y : ℝ) :
    IsInteriorEquilibrium p (x, y) ↔
      y ∈ Ioo (0 : ℝ) (yC p) ∧ x = coralNullcline p y ∧ reducedL p y = 0 := by
  constructor
  · rintro ⟨⟨hx, hy0, hxy1⟩, heq⟩
    rw [isEquilibrium_iff, planarField_apply, Prod.mk_eq_zero] at heq
    have hF : macroFactor p x y = 0 := (mul_eq_zero.mp heq.1).resolve_left hx.ne'
    have hG : coralFactor p x y = 0 := (mul_eq_zero.mp heq.2).resolve_left hy0.ne'
    have hx_eq : x = coralNullcline p y := (coralFactor_eq_zero_iff h x y).mp hG
    have hyC : y < yC p := by
      by_contra hge
      push Not at hge
      have hle : coralNullcline p y ≤ coralNullcline p (yC p) :=
        (strictAntiOn_coralNullcline h).antitoneOn (yC_pos h).le hy0.le hge
      rw [coralNullcline_yC_eq_zero h] at hle
      linarith
    have hy1 : y < 1 := lt_trans hyC (yC_lt_one h)
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.ne'
    have hL : reducedL p y = 0 := by
      have hFG : reducedL p y = macroFactor p (coralNullcline p y) y := by
        simp only [reducedL_apply, macroFactor_apply, coralNullcline_apply]
        field_simp [h.a_add_b_pos.ne', h1y]
        ring
      rw [hFG, ← hx_eq, hF]
    exact ⟨⟨hy0, hyC⟩, hx_eq, hL⟩
  · rintro ⟨hy, rfl, hL⟩
    refine ⟨mem_bioRegion_coralNullcline h hy, ?_⟩
    rw [isEquilibrium_iff, planarField_apply, Prod.mk_eq_zero]
    have hG : coralFactor p (coralNullcline p y) y = 0 :=
      (coralFactor_eq_zero_iff h (coralNullcline p y) y).mpr rfl
    have hy1 : y < 1 := lt_trans hy.2 (yC_lt_one h)
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.ne'
    have hF : macroFactor p (coralNullcline p y) y = 0 := by
      have hFG : macroFactor p (coralNullcline p y) y = reducedL p y := by
        simp only [macroFactor_apply, coralNullcline_apply, reducedL_apply]
        field_simp [h.a_add_b_pos.ne', h1y]
        ring
      rw [hFG, hL]
    exact ⟨mul_eq_zero_of_right _ hF, mul_eq_zero_of_right _ hG⟩

/-- Endpoint value `L(0) = g₁ - g` (Eq. (4.2)). -/
theorem reducedL_zero {p : ModelParams} (h : GeneralAssumptions p) :
    reducedL p 0 = g1 p - p.g := by
  simp only [reducedL_apply, g1_apply, Real.zero_rpow h.δ_pos.ne']
  ring

/-- Endpoint value `L(y_C) = (g₀ - g) / (1 - y_C)` (Eq. (4.2)). -/
theorem reducedL_yC {p : ModelParams} (h : GeneralAssumptions p) :
    reducedL p (yC p) = (g0 p - p.g) / (1 - yC p) := by
  have hspec : p.b * yC p + p.d * yC p ^ p.δ = p.b - p.m₀ := yC_spec h
  have hsum : p.a + p.m₀ + p.b * yC p + p.d * yC p ^ p.δ = p.a + p.b := by linarith
  have hab : p.a + p.b ≠ 0 := h.a_add_b_pos.ne'
  have h1y : 1 - yC p ≠ 0 := sub_ne_zero.mpr (yC_lt_one h).ne'
  simp only [reducedL_apply, g0_apply, hsum]
  field_simp [hab, h1y]

/-- **Lemma 4.2(i)**: For `0 < δ ≤ 1` and `y ∈ (0, y_C]`,
`L''(y) < 0`. -/
theorem reducedLSecondDeriv_neg_of_le_one {p : ModelParams} (h : GeneralAssumptions p)
    (hδ1 : p.δ ≤ 1) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (yC p)) :
    reducedLSecondDeriv p y < 0 := by
  simp only [reducedLSecondDeriv_apply]
  have hy1 : y < 1 := lt_of_le_of_lt hy.2 (yC_lt_one h)
  have hterm1 :
      p.γ * p.δ * (p.δ - 1) * p.d * y ^ (p.δ - 2) / (p.a + p.b) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ h.a_add_b_pos.le
    have hnum : p.γ * p.δ * (p.δ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.γ_pos.le h.δ_pos.le) (sub_nonpos.mpr hδ1)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hnum h.d_pos.le) (Real.rpow_nonneg hy.1.le _)
  have hterm2 : 0 < 2 * p.g / (1 - y) ^ 3 :=
    div_pos (mul_pos two_pos h.g_pos) (pow_pos (sub_pos.mpr hy1) 3)
  linarith

/-- **Lemma 4.2(ii) (Eq. (4.4))**: For `δ ≥ 2` and
`2 g ≥ γ δ (δ - 1) d / (a + b) · y_C^{δ - 2}`, `L''(y) < 0` on `(0, y_C]`. -/
theorem reducedLSecondDeriv_neg_of_ge_two {p : ModelParams} (h : GeneralAssumptions p)
    (hδ2 : 2 ≤ p.δ)
    (hbound : p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) * (yC p) ^ (p.δ - 2) ≤ 2 * p.g)
    {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (yC p)) :
    reducedLSecondDeriv p y < 0 := by
  simp only [reducedLSecondDeriv_apply]
  have hy1 : y < 1 := lt_of_le_of_lt hy.2 (yC_lt_one h)
  have hpref_pos : 0 < p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) := by
    apply div_pos _ h.a_add_b_pos
    exact mul_pos (mul_pos (mul_pos h.γ_pos h.δ_pos) (by linarith)) h.d_pos
  have hrpow_le : y ^ (p.δ - 2) ≤ (yC p) ^ (p.δ - 2) :=
    Real.rpow_le_rpow hy.1.le hy.2 (sub_nonneg.mpr hδ2)
  have hterm1 :
      p.γ * p.δ * (p.δ - 1) * p.d * y ^ (p.δ - 2) / (p.a + p.b) ≤ 2 * p.g := by
    have hmul :
        p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) * y ^ (p.δ - 2) ≤
          p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) * (yC p) ^ (p.δ - 2) :=
      mul_le_mul_of_nonneg_left hrpow_le hpref_pos.le
    have heq :
        p.γ * p.δ * (p.δ - 1) * p.d * y ^ (p.δ - 2) / (p.a + p.b) =
          p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) * y ^ (p.δ - 2) := by
      ring
    linarith
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have h1y_lt : 1 - y < 1 := sub_lt_self 1 hy.1
  have hcube_lt : (1 - y) ^ 3 < 1 := pow_lt_one₀ h1y_pos.le h1y_lt (by decide)
  have hterm2 : 2 * p.g < 2 * p.g / (1 - y) ^ 3 := by
    rw [lt_div_iff₀ (pow_pos h1y_pos 3)]
    nlinarith [h.g_pos]
  linarith

/-- **Lemma 4.2(ii) (simpler bound)**: Since `y_C^{δ - 2} ≤ 1` for
`δ ≥ 2`, the simpler condition `2 g ≥ γ δ (δ - 1) d / (a + b)` also yields `L''(y) < 0` on
`(0, y_C]`. -/
theorem reducedLSecondDeriv_neg_of_ge_two_simple {p : ModelParams} (h : GeneralAssumptions p)
    (hδ2 : 2 ≤ p.δ)
    (hbound : p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) ≤ 2 * p.g)
    {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (yC p)) :
    reducedLSecondDeriv p y < 0 := by
  have hyC := yC_mem_Ioo h
  have hrpow_le_one : (yC p) ^ (p.δ - 2) ≤ 1 :=
    Real.rpow_le_one hyC.1.le hyC.2.le (sub_nonneg.mpr hδ2)
  have hpref_nonneg : 0 ≤ p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) := by
    apply div_nonneg _ h.a_add_b_pos.le
    exact mul_nonneg (mul_nonneg (mul_nonneg h.γ_pos.le h.δ_pos.le) (by linarith)) h.d_pos.le
  have hsharp :
      p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) * (yC p) ^ (p.δ - 2) ≤ 2 * p.g := by
    nlinarith
  exact reducedLSecondDeriv_neg_of_ge_two h hδ2 hsharp hy

/-- Continuity of `L` on `[0, y_C]` under `(GA)`. -/
theorem continuousOn_reducedL_Icc {p : ModelParams} (h : GeneralAssumptions p) :
    ContinuousOn (reducedL p) (Icc 0 (yC p)) := by
  have h1y_ne : ∀ y ∈ Icc (0 : ℝ) (yC p), 1 - y ≠ 0 := by
    intro y hy
    linarith [hy.2, yC_lt_one h]
  have hrpow : ContinuousOn (fun y : ℝ ↦ y ^ p.δ) (Icc 0 (yC p)) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr h.δ_pos.le).continuousOn
  have hnum :
      ContinuousOn
        (fun y : ℝ ↦
          p.γ * (p.a + p.m₀ + p.b * y + p.d * y ^ p.δ) / (p.a + p.b) - p.n +
            (p.a - p.γ) * y)
        (Icc 0 (yC p)) :=
    (((continuousOn_const.mul
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul hrpow))).div_const _).sub continuousOn_const).add
      (continuousOn_const.mul continuousOn_id)
  have hgraz : ContinuousOn (fun y : ℝ ↦ p.g / (1 - y)) (Icc 0 (yC p)) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) h1y_ne
  exact hnum.sub hgraz

/-- Because `L` is continuous on `[0, y_C]` under `(GA)`, strict concavity of `L` on `(0, y_C]` is
equivalent to strict concavity of `L` on `[0, y_C]`. -/
theorem strictConcaveOn_reducedL_Icc_iff_Ioc {p : ModelParams} (h : GeneralAssumptions p) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) (yC p)) (reducedL p) ↔
      StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL p) := by
  constructor
  · intro hconc
    exact ⟨convex_Ioc 0 (yC p), fun x hx y hy hxy a b ha hb hab ↦
      hconc.2 (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy) hxy ha hb hab⟩
  · intro hconc
    have hcont := continuousOn_reducedL_Icc h
    have hyC_pos : 0 < yC p := yC_pos h
    have hpair : ∀ x y a b : ℝ, x ∈ Icc (0 : ℝ) (yC p) → y ∈ Icc (0 : ℝ) (yC p) →
        x < y → 0 < a → 0 < b → a + b = 1 →
        a • reducedL p x + b • reducedL p y < reducedL p (a • x + b • y) := by
      intro x y a b hx hy hlt ha hb hab
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · have hy_pos : 0 < y := hlt
        have hy_ioc : y ∈ Ioc (0 : ℝ) (yC p) := ⟨hy_pos, hy.2⟩
        have hsec : ∀ u ∈ Ioo (0 : ℝ) y,
            (1 - u / y) * reducedL p 0 + (u / y) * reducedL p y ≤ reducedL p u := by
          intro u hu
          let φ : ℝ → ℝ := fun ε ↦
            (1 - (u - ε) / (y - ε)) * reducedL p ε +
              ((u - ε) / (y - ε)) * reducedL p y
          have hφ_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ ε ≤ reducedL p u := by
            filter_upwards [Ioo_mem_nhdsGT hu.1] with ε hε
            have hye : 0 < y - ε := by linarith [hε.2, hu.2]
            have ht_pos : 0 < (u - ε) / (y - ε) := div_pos (sub_pos.mpr hε.2) hye
            have h1t_pos : 0 < 1 - (u - ε) / (y - ε) := by
              rw [sub_pos, div_lt_one hye]
              linarith [hu.2]
            have hcomb : (1 - (u - ε) / (y - ε)) • ε + ((u - ε) / (y - ε)) • y = u := by
              simp only [smul_eq_mul]
              field_simp [hye.ne']
              ring
            have hineq := hconc.2 ⟨hε.1, le_trans (le_trans hε.2.le hu.2.le) hy.2⟩ hy_ioc
              (by linarith [hε.2, hu.2]) h1t_pos ht_pos (by ring)
            rw [hcomb] at hineq
            simpa only [φ, smul_eq_mul] using hineq.le
          have ht_lim : Tendsto (fun ε : ℝ ↦ (u - ε) / (y - ε)) (𝓝[>] 0) (𝓝 (u / y)) := by
            have hcont_t : ContinuousAt (fun ε : ℝ ↦ (u - ε) / (y - ε)) 0 :=
              (continuousAt_const.sub continuousAt_id).div
                (continuousAt_const.sub continuousAt_id) (by simpa using hy_pos.ne')
            simpa using hcont_t.tendsto.mono_left nhdsWithin_le_nhds
          have hf_lim : Tendsto (reducedL p) (𝓝[>] 0) (𝓝 (reducedL p 0)) := by
            have hc0 : ContinuousWithinAt (reducedL p) (Icc 0 (yC p)) 0 :=
              hcont 0 (left_mem_Icc.mpr hyC_pos.le)
            refine hc0.tendsto.mono_left ?_
            rw [nhdsWithin_le_iff]
            filter_upwards [Ioo_mem_nhdsGT hyC_pos] with ε hε
            exact ⟨hε.1.le, hε.2.le⟩
          have hφ_lim : Tendsto φ (𝓝[>] 0)
              (𝓝 ((1 - u / y) * reducedL p 0 + (u / y) * reducedL p y)) :=
            ((tendsto_const_nhds.sub ht_lim).mul hf_lim).add (ht_lim.mul tendsto_const_nhds)
          exact le_of_tendsto hφ_lim hφ_le
        let m : ℝ := b * y
        have hm_pos : 0 < m := mul_pos hb hy_pos
        have hm_lt : m < y := by
          dsimp [m]; nlinarith [ha, hy_pos]
        let d : ℝ := m / 2
        have hd_ioo : d ∈ Ioo (0 : ℝ) y := ⟨half_pos hm_pos, lt_trans (half_lt_self hm_pos) hm_lt⟩
        have hd_ioc : d ∈ Ioc (0 : ℝ) (yC p) := ⟨hd_ioo.1, le_trans hd_ioo.2.le hy.2⟩
        have hd_lt_m : d < m := half_lt_self hm_pos
        have hyd : 0 < y - d := sub_pos.mpr hd_ioo.2
        let w : ℝ := (m - d) / (y - d)
        have hw_pos : 0 < w := div_pos (sub_pos.mpr hd_lt_m) hyd
        have h1w_pos : 0 < 1 - w := by
          rw [sub_pos, div_lt_one hyd]
          linarith
        have hcomb : (1 - w) • d + w • y = m := by
          simp only [smul_eq_mul, w]
          field_simp [hyd.ne']
          ring
        have hstrict := hconc.2 hd_ioc hy_ioc hd_ioo.2.ne h1w_pos hw_pos (by ring)
        rw [hcomb] at hstrict
        simp only [smul_eq_mul] at hstrict ⊢
        have hsec_d := hsec d hd_ioo
        have hmul_d := mul_le_mul_of_nonneg_left hsec_d h1w_pos.le
        have hident :
            (1 - w) * ((1 - d / y) * reducedL p 0 + (d / y) * reducedL p y) + w * reducedL p y =
              a * reducedL p 0 + b * reducedL p y := by
          have ha_eq : a = 1 - b := by linarith
          have h2b : 2 - b ≠ 0 := by linarith
          rw [ha_eq]
          dsimp only [w, d, m]
          field_simp [hy_pos.ne', hyd.ne', h2b]
          ring
        have hcomb0 : a * 0 + b * y = m := by dsimp [m]; ring
        rw [hcomb0]
        linarith
      · exact hconc.2 ⟨hx_pos, hx.2⟩ ⟨lt_trans hx_pos hlt, hy.2⟩ hlt.ne ha hb hab
    refine ⟨convex_Icc 0 (yC p), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hpair x y a b hx hy hlt ha hb hab
    · have hswap := hpair y x b a hy hx hgt hb ha (by linarith)
      rwa [add_comm (b • reducedL p y), add_comm (b • y)] at hswap

/-- **Lemma 4.2**: If `L''(y) < 0` for all `y ∈ (0, y_C]`, then `L` is
strictly concave on `[0, y_C]` (and hence on `(0, y_C]`). -/
theorem strictConcaveOn_reducedL_of_secondDeriv_neg {p : ModelParams} (h : GeneralAssumptions p)
    (hL'' : ∀ y ∈ Ioc (0 : ℝ) (yC p), reducedLSecondDeriv p y < 0) :
    StrictConcaveOn ℝ (Icc 0 (yC p)) (reducedL p) := by
  have hanti : StrictAntiOn (deriv (reducedL p)) (interior (Icc 0 (yC p))) := by
    rw [interior_Icc]
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (yC p)) ?_ ?_
    · intro y hy
      have hy1 : y ≠ 1 := (lt_trans hy.2 (yC_lt_one h)).ne
      have hd_eq : deriv (reducedL p) =ᶠ[𝓝 y] reducedLDeriv p := by
        filter_upwards [Ioo_mem_nhds hy.1 (lt_trans hy.2 (yC_lt_one h))] with t ht
        exact (hasDerivAt_reducedL ht.1 ht.2.ne).deriv
      exact ((hasDerivAt_reducedLDeriv hy.1 hy1).congr_of_eventuallyEq
        hd_eq).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioo] at hy
      have hy1 : y ≠ 1 := (lt_trans hy.2 (yC_lt_one h)).ne
      have hd_eq : deriv (reducedL p) =ᶠ[𝓝 y] reducedLDeriv p := by
        filter_upwards [Ioo_mem_nhds hy.1 (lt_trans hy.2 (yC_lt_one h))] with t ht
        exact (hasDerivAt_reducedL ht.1 ht.2.ne).deriv
      have hderiv2 : deriv (deriv (reducedL p)) y = reducedLSecondDeriv p y :=
        ((hasDerivAt_reducedLDeriv hy.1 hy1).congr_of_eventuallyEq hd_eq).deriv
      rw [hderiv2]
      exact hL'' y ⟨hy.1, hy.2.le⟩
  exact hanti.strictConcaveOn_of_deriv (convex_Icc 0 (yC p)) (continuousOn_reducedL_Icc h)

/-- **Lemma 4.2 (bundled statement)**: Under `(GA)`:
- **(i)** if `0 < δ ≤ 1`, then `L''(y) < 0` for all `y ∈ (0, y_C]` and `L` is strictly concave on
  `(0, y_C]`;
- **(ii)** if `δ ≥ 2` and `2 g ≥ γ δ (δ - 1) d / (a + b) · y_C^{δ - 2}`, then `L''(y) < 0` for all
  `y ∈ (0, y_C]` and `L` is strictly concave on `(0, y_C]`. -/
theorem lem_concavity {p : ModelParams} (h : GeneralAssumptions p) :
    (p.δ ≤ 1 →
      (∀ y ∈ Ioc (0 : ℝ) (yC p), reducedLSecondDeriv p y < 0) ∧
      StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL p)) ∧
    (2 ≤ p.δ →
      p.γ * p.δ * (p.δ - 1) * p.d / (p.a + p.b) * (yC p) ^ (p.δ - 2) ≤ 2 * p.g →
      (∀ y ∈ Ioc (0 : ℝ) (yC p), reducedLSecondDeriv p y < 0) ∧
      StrictConcaveOn ℝ (Ioc (0 : ℝ) (yC p)) (reducedL p)) :=
  ⟨fun hδ1 ↦ ⟨fun _ hy ↦ reducedLSecondDeriv_neg_of_le_one h hδ1 hy,
      (strictConcaveOn_reducedL_Icc_iff_Ioc h).mp
        (strictConcaveOn_reducedL_of_secondDeriv_neg h
          fun _ hy ↦ reducedLSecondDeriv_neg_of_le_one h hδ1 hy)⟩,
   fun hδ2 hb ↦ ⟨fun _ hy ↦ reducedLSecondDeriv_neg_of_ge_two h hδ2 hb hy,
      (strictConcaveOn_reducedL_Icc_iff_Ioc h).mp
        (strictConcaveOn_reducedL_of_secondDeriv_neg h
          fun _ hy ↦ reducedLSecondDeriv_neg_of_ge_two h hδ2 hb hy)⟩⟩

/-! ### 2. Stability of an Interior Equilibrium (Subsection 4.2) -/

/-- Exact trace formula Eq. (4.6) at an interior root `y⋆ ∈ (0, y_C)` of `L`. -/
theorem planarJacobian_trace_interior_eq {p : ModelParams} (h : GeneralAssumptions p)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (yC p)) (hL : reducedL p y = 0) :
    (planarJacobian p (coralNullcline p y) y).trace =
      -p.γ * coralNullcline p y - y * (p.b + p.δ * p.d * y ^ (p.δ - 1)) := by
  have hint := (isInteriorEquilibrium_iff_reducedL h (coralNullcline p y) y).mpr ⟨hy, rfl, hL⟩
  obtain ⟨⟨hx_pos, _, _⟩, heq⟩ := hint
  rw [isEquilibrium_iff, planarField_apply, Prod.mk_eq_zero] at heq
  have hF : macroFactor p (coralNullcline p y) y = 0 :=
    (mul_eq_zero.mp heq.1).resolve_left hx_pos.ne'
  have hG : coralFactor p (coralNullcline p y) y = 0 :=
    (mul_eq_zero.mp heq.2).resolve_left hy.1.ne'
  rw [planarJacobian_def, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hF, hG, zero_sub]
  ring

/-- Strict negativity Eq. (4.6) of `tr J(E⋆)` at any interior equilibrium `E⋆`. -/
theorem planarJacobian_trace_interior_neg {p : ModelParams} (h : GeneralAssumptions p)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (yC p)) (hL : reducedL p y = 0) :
    (planarJacobian p (coralNullcline p y) y).trace < 0 := by
  rw [planarJacobian_trace_interior_eq h hy hL]
  have hx_pos : 0 < coralNullcline p y := (coralNullcline_mem_Ioo h hy).1
  have hpow : 0 < y ^ (p.δ - 1) := Real.rpow_pos_of_pos hy.1 _
  have hfac : 0 < p.b + p.δ * p.d * y ^ (p.δ - 1) :=
    add_pos h.b_pos (mul_pos (mul_pos h.δ_pos h.d_pos) hpow)
  nlinarith [h.γ_pos, hx_pos, hy.1, hfac]

/-- Chain-rule formula Eq. (4.7) expressing `L'(y)` via `∂_x F · K'(y) + ∂_y F`. -/
theorem reducedLDeriv_eq_chain {p : ModelParams} (h : GeneralAssumptions p) (x : ℝ)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) :
    reducedLDeriv p y =
      deriv (fun s : ℝ ↦ macroFactor p s y) x * deriv (coralNullcline p) y +
        deriv (fun t : ℝ ↦ macroFactor p x t) y ∧
    reducedLDeriv p y =
      p.γ * (p.b + p.δ * p.d * y ^ (p.δ - 1)) / (p.a + p.b) +
        deriv (fun t : ℝ ↦ macroFactor p x t) y := by
  have hFx : HasDerivAt (fun s : ℝ ↦ macroFactor p s y) (-p.γ) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ p.γ * (1 - s)) (-p.γ) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).const_mul p.γ
    change HasDerivAt
      (fun s : ℝ ↦ p.γ * (1 - s) - p.n + (p.a - p.γ) * y - p.g / (1 - y)) _ x
    simpa using ((h1.sub_const p.n).add_const ((p.a - p.γ) * y)).sub_const (p.g / (1 - y))
  have hFy : deriv (fun t : ℝ ↦ macroFactor p x t) y = p.a - p.γ - p.g / (1 - y) ^ 2 :=
    (hasDerivAt_macroFactor_snd p x hy1).deriv
  have hK : deriv (coralNullcline p) y = -(p.b + p.δ * p.d * y ^ (p.δ - 1)) / (p.a + p.b) :=
    deriv_coralNullcline_eq h hy0
  rw [hFx.deriv, hFy, hK, reducedLDeriv_apply]
  refine ⟨?_, ?_⟩ <;> ring

/-- Determinant formula Eq. (4.8): `det J(E⋆) = (a + b) x⋆ y⋆ L'(y⋆)`. -/
theorem planarJacobian_det_interior {p : ModelParams} (h : GeneralAssumptions p)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (yC p)) (hL : reducedL p y = 0) :
    (planarJacobian p (coralNullcline p y) y).det =
      (p.a + p.b) * coralNullcline p y * y * reducedLDeriv p y := by
  have hint := (isInteriorEquilibrium_iff_reducedL h (coralNullcline p y) y).mpr ⟨hy, rfl, hL⟩
  obtain ⟨⟨hx_pos, _, _⟩, heq⟩ := hint
  rw [isEquilibrium_iff, planarField_apply, Prod.mk_eq_zero] at heq
  have hF : macroFactor p (coralNullcline p y) y = 0 :=
    (mul_eq_zero.mp heq.1).resolve_left hx_pos.ne'
  have hG : coralFactor p (coralNullcline p y) y = 0 :=
    (mul_eq_zero.mp heq.2).resolve_left hy.1.ne'
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (lt_trans hy.2 (yC_lt_one h)).ne'
  rw [planarJacobian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hF, hG, zero_sub, reducedLDeriv_apply]
  field_simp [h.a_add_b_pos.ne', h1y]
  ring

/-- Strictly positive discriminant `(tr J)^2 - 4 det J > 0` at `(K(y), y)` for `y ∈ (0, y_C)`,
guaranteeing real eigenvalues of `J(E⋆)`. -/
theorem planarJacobian_disc_interior_pos {p : ModelParams} (h : GeneralAssumptions p)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (yC p)) :
    0 < (planarJacobian p (coralNullcline p y) y).trace ^ 2 -
      4 * (planarJacobian p (coralNullcline p y) y).det := by
  set x := coralNullcline p y
  set J := planarJacobian p x y
  have hx_pos : 0 < x := (coralNullcline_mem_Ioo h hy).1
  have hy1 : y < 1 := lt_trans hy.2 (yC_lt_one h)
  have hJ01_neg : J 0 1 < 0 := by
    change x * (p.a - p.γ - p.g / (1 - y) ^ 2) < 0
    have hg : 0 < p.g / (1 - y) ^ 2 := div_pos h.g_pos (pow_pos (sub_pos.mpr hy1) 2)
    exact mul_neg_of_pos_of_neg hx_pos (by linarith [h.a_lt_γ])
  have hJ10_neg : J 1 0 < 0 := by
    change -(p.a + p.b) * y < 0
    nlinarith [h.a_add_b_pos, hy.1]
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  have hid :
      (J 0 0 + J 1 1) ^ 2 - 4 * (J 0 0 * J 1 1 - J 0 1 * J 1 0) =
        (J 0 0 - J 1 1) ^ 2 + 4 * J 0 1 * J 1 0 := by
    ring
  rw [hid]
  have hprod : 0 < 4 * J 0 1 * J 1 0 := by nlinarith
  nlinarith [sq_nonneg (J 0 0 - J 1 1)]

/-- When `L'(y⋆) > 0`, the interior equilibrium `E⋆ = (K(y⋆), y⋆)` is a stable node and locally
asymptotically stable. -/
theorem interior_stableNode_of_reducedLDeriv_pos {p : ModelParams} (h : GeneralAssumptions p)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (yC p)) (hL : reducedL p y = 0)
    (hL' : 0 < reducedLDeriv p y) :
    IsStableNode p (coralNullcline p y, y) ∧
      ODE.IsLocallyAsymptoticallyStable (planarField p) (coralNullcline p y, y) := by
  have hint := (isInteriorEquilibrium_iff_reducedL h (coralNullcline p y) y).mpr ⟨hy, rfl, hL⟩
  have hy1 : y ≠ 1 := (lt_trans hy.2 (yC_lt_one h)).ne
  have hx_pos : 0 < coralNullcline p y := (coralNullcline_mem_Ioo h hy).1
  have htr_neg : (planarJacobian p (coralNullcline p y) y).trace < 0 :=
    planarJacobian_trace_interior_neg h hy hL
  have hdet_pos : 0 < (planarJacobian p (coralNullcline p y) y).det := by
    rw [planarJacobian_det_interior h hy hL]
    exact mul_pos (mul_pos (mul_pos h.a_add_b_pos hx_pos) hy.1) hL'
  have hdisc_nonneg :
      0 ≤ (planarJacobian p (coralNullcline p y) y).trace ^ 2 -
        4 * (planarJacobian p (coralNullcline p y) y).det :=
    (planarJacobian_disc_interior_pos h hy).le
  refine ⟨⟨hint.2, htr_neg, hdet_pos, hdisc_nonneg⟩, ?_⟩
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    hint.2 (hasFDerivAt_planarField h.δ_pos hy1) htr_neg hdet_pos

/-- When `L'(y⋆) < 0`, the interior equilibrium `E⋆ = (K(y⋆), y⋆)` is a saddle and not Lyapunov
stable. -/
theorem interior_saddle_of_reducedLDeriv_neg {p : ModelParams} (h : GeneralAssumptions p)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (yC p)) (hL : reducedL p y = 0)
    (hL' : reducedLDeriv p y < 0) :
    IsSaddle p (coralNullcline p y, y) ∧
      ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p y, y) := by
  have hint := (isInteriorEquilibrium_iff_reducedL h (coralNullcline p y) y).mpr ⟨hy, rfl, hL⟩
  have hy1 : y ≠ 1 := (lt_trans hy.2 (yC_lt_one h)).ne
  have hx_pos : 0 < coralNullcline p y := (coralNullcline_mem_Ioo h hy).1
  have hdet_neg : (planarJacobian p (coralNullcline p y) y).det < 0 := by
    rw [planarJacobian_det_interior h hy hL]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos h.a_add_b_pos hx_pos) hy.1) hL'
  refine ⟨⟨hint.2, hdet_neg⟩, ?_⟩
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    hint.2 (contDiffAt_planarField h.δ_pos hy1) (hasFDerivAt_planarField h.δ_pos hy1) hdet_neg

/-- When `L'(y⋆) = 0`, the interior equilibrium `E⋆ = (K(y⋆), y⋆)` is nonhyperbolic. -/
theorem interior_nonhyperbolic_of_reducedLDeriv_eq_zero {p : ModelParams}
    (h : GeneralAssumptions p) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (yC p))
    (hL : reducedL p y = 0) (hL' : reducedLDeriv p y = 0) :
    IsNonhyperbolic p (coralNullcline p y, y) ∧
      ¬ Dynamics.IsHyperbolicSingularity (planarField p) (coralNullcline p y, y) := by
  have hint := (isInteriorEquilibrium_iff_reducedL h (coralNullcline p y) y).mpr ⟨hy, rfl, hL⟩
  have hnh : IsNonhyperbolic p (coralNullcline p y, y) := by
    rw [isNonhyperbolic_iff]
    refine ⟨hint.2, ?_⟩
    rw [planarJacobian_det_interior h hy hL, hL', mul_zero]
  exact ⟨hnh, not_isHyperbolicSingularity_of_isNonhyperbolic h.δ_pos
    (lt_trans hy.2 (yC_lt_one h)).ne hnh⟩

/-! ### 3. Classification of the Dynamics (Subsection 4.3) -/

/-- Factoring `L(y) = (g̃(y) - g) / (1 - y)` for `y ≠ 1` (Eq. (4.9)). -/
theorem reducedL_eq_tildeG_div (p : ModelParams) {y : ℝ} (hy1 : y ≠ 1) :
    reducedL p y = (tildeG p y - p.g) / (1 - y) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  simp only [reducedL_apply, tildeG_apply]
  field_simp [h1y]

/-- Polynomial identity `g̃(y) = (1 - y) L(y) + g` for `y ≠ 1`. -/
theorem tildeG_eq_one_sub_mul_reducedL_add (p : ModelParams) {y : ℝ} (hy1 : y ≠ 1) :
    tildeG p y = (1 - y) * reducedL p y + p.g := by
  rw [reducedL_eq_tildeG_div p hy1]
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  field_simp [h1y]
  ring

/-- Endpoint value `g̃(0) = g₁`. -/
theorem tildeG_zero {p : ModelParams} (h : GeneralAssumptions p) :
    tildeG p 0 = g1 p := by
  rw [tildeG_eq_one_sub_mul_reducedL_add p zero_ne_one, reducedL_zero h]
  ring

/-- Endpoint value `g̃(y_C) = g₀`. -/
theorem tildeG_yC {p : ModelParams} (h : GeneralAssumptions p) :
    tildeG p (yC p) = g0 p := by
  have h1y : 1 - yC p ≠ 0 := sub_ne_zero.mpr (yC_lt_one h).ne'
  rw [tildeG_eq_one_sub_mul_reducedL_add p (yC_lt_one h).ne, reducedL_yC h]
  field_simp [h1y]
  ring

/-- First derivative formula `g̃'(y) = (1 - y) L'(y) - L(y)` for `y > 0, y ≠ 1`. -/
theorem hasDerivAt_tildeG {p : ModelParams} {y : ℝ} (hy0 : 0 < y) (hy1 : y ≠ 1) :
    HasDerivAt (tildeG p) ((1 - y) * reducedLDeriv p y - reducedL p y) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) y := by
    simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
  have hd :
      HasDerivAt (fun t : ℝ ↦ (1 - t) * reducedL p t + p.g)
        ((1 - y) * reducedLDeriv p y - reducedL p y) y := by
    refine ((h1.fun_mul (hasDerivAt_reducedL hy0 hy1)).add_const p.g).congr_deriv ?_
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hy1] with t ht
  exact tildeG_eq_one_sub_mul_reducedL_add p ht

/-- At any root `y⋆` of `L` (`y⋆ > 0, y⋆ ≠ 1`), `L'(y⋆) = g̃'(y⋆) / (1 - y⋆)`, so `L'(y⋆)` and
`g̃'(y⋆)` have the same sign. -/
theorem reducedLDeriv_eq_deriv_tildeG_div_of_root {p : ModelParams} {y : ℝ}
    (hy0 : 0 < y) (hy1 : y ≠ 1) (hL : reducedL p y = 0) :
    reducedLDeriv p y = deriv (tildeG p) y / (1 - y) := by
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  rw [(hasDerivAt_tildeG hy0 hy1).deriv, hL, sub_zero]
  field_simp [h1y]

/-- Continuity of `g̃` on `[0, y_C]` under `(GA)`. -/
theorem continuousOn_tildeG_Icc {p : ModelParams} (h : GeneralAssumptions p) :
    ContinuousOn (tildeG p) (Icc 0 (yC p)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) * reducedL p t + p.g) (Icc 0 (yC p)) :=
    ((continuousOn_const.sub continuousOn_id).mul (continuousOn_reducedL_Icc h)).add
      continuousOn_const
  refine hcont.congr fun t ht ↦ ?_
  exact tildeG_eq_one_sub_mul_reducedL_add p (lt_of_le_of_lt ht.2 (yC_lt_one h)).ne

/-- Existence of a maximizer `ŷ ∈ [0, y_C]` attaining `g⋆ = max_{y ∈ [0, y_C]} g̃(y)`. -/
theorem exists_isMaxOn_tildeG {p : ModelParams} (h : GeneralAssumptions p) :
    ∃ yHat ∈ Icc (0 : ℝ) (yC p), IsMaxOn (tildeG p) (Icc 0 (yC p)) yHat :=
  isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr (yC_pos h).le⟩ (continuousOn_tildeG_Icc h)

theorem gStar_eq_of_isMaxOn {p : ModelParams} {yHat : ℝ}
    (hyHat : yHat ∈ Icc (0 : ℝ) (yC p)) (hmax : IsMaxOn (tildeG p) (Icc 0 (yC p)) yHat) :
    gStar p = tildeG p yHat := by
  rw [gStar_def]
  refine IsGreatest.csSup_eq ⟨⟨yHat, hyHat, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

/-- Critical grazing threshold inclusion `g⋆ ∈ [g₁, γ - n)` (Eq. (4.10)). -/
theorem gStar_mem_Ico {p : ModelParams} (h : GeneralAssumptions p) :
    gStar p ∈ Ico (g1 p) (p.γ - p.n) := by
  obtain ⟨yHat, hyHat, hmax⟩ := exists_isMaxOn_tildeG h
  have hgStar : gStar p = tildeG p yHat := gStar_eq_of_isMaxOn hyHat hmax
  refine ⟨?_, ?_⟩
  · rw [hgStar, ← tildeG_zero h]
    exact hmax (left_mem_Icc.mpr (yC_pos h).le)
  · rw [hgStar]
    rcases eq_or_lt_of_le hyHat.1 with hy0 | hypos
    · rw [← hy0, tildeG_zero h]
      exact (thresholds_ordering h).2.2
    · have hy1 : yHat < 1 := lt_of_le_of_lt hyHat.2 (yC_lt_one h)
      have h1y_pos : 0 < 1 - yHat := sub_pos.mpr hy1
      have h1y_lt : 1 - yHat < 1 := sub_lt_self 1 hypos
      have hmono := (strictAntiOn_coralNullcline h).antitoneOn hyHat.1 (yC_pos h).le hyHat.2
      have hspec := yC_spec h
      simp only [coralNullcline_apply, coralSlopeAux_apply] at hmono hspec
      have hsum_le : p.a + p.m₀ + p.b * yHat + p.d * yHat ^ p.δ ≤ p.a + p.b := by
        rw [div_le_div_iff_of_pos_right h.a_add_b_pos] at hmono
        linarith
      have hquot_le :
          p.γ / (p.a + p.b) * (p.a + p.m₀ + p.b * yHat + p.d * yHat ^ p.δ) ≤ p.γ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h.a_add_b_pos]
        nlinarith [h.γ_pos]
      have hneg_term : (p.a - p.γ) * yHat ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.a_lt_γ.le) hypos.le
      have hsec_le :
          p.γ / (p.a + p.b) * (p.a + p.m₀ + p.b * yHat + p.d * yHat ^ p.δ) - p.n +
            (p.a - p.γ) * yHat ≤ p.γ - p.n := by
        linarith
      have hγn_pos : 0 < p.γ - p.n := by
        have hord := thresholds_ordering h
        linarith
      rw [tildeG_apply]
      nlinarith

/-- **Theorem 4.3**: Under `(GA)` and strict concavity of `L` on
`(0, y_C]`, interior equilibria are classified across low (`0 < g < g₀`), intermediate
(`g₀ < g < g₁`), and high (`g₁ < g < γ - n`) grazing regimes. -/
theorem thm_classification {p : ModelParams} (h : GeneralAssumptions p)
    (hconc_ioc : StrictConcaveOn ℝ (Ioc 0 (yC p)) (reducedL p)) :
    (p.g < g0 p → ∀ q, ¬ IsInteriorEquilibrium p q) ∧
    (g0 p < p.g → p.g < g1 p →
      ∃! yStar : ℝ,
        yStar ∈ Ioo (0 : ℝ) (yC p) ∧
        IsInteriorEquilibrium p (coralNullcline p yStar, yStar) ∧
        IsSaddle p (coralNullcline p yStar, yStar) ∧
        ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p yStar, yStar) ∧
        ∀ q, IsInteriorEquilibrium p q ↔ q = (coralNullcline p yStar, yStar)) ∧
    (g1 p < p.g → p.g < p.γ - p.n →
      (gStar p = g1 p → ∀ q, ¬ IsInteriorEquilibrium p q) ∧
      (gStar p < p.g → ∀ q, ¬ IsInteriorEquilibrium p q) ∧
      (g1 p < gStar p →
        (g1 p < p.g → p.g < gStar p →
          ∃ y₁ y₂ : ℝ,
            0 < y₁ ∧ y₁ < y₂ ∧ y₂ < yC p ∧
            IsInteriorEquilibrium p (coralNullcline p y₁, y₁) ∧
            IsStableNode p (coralNullcline p y₁, y₁) ∧
            ODE.IsLocallyAsymptoticallyStable (planarField p) (coralNullcline p y₁, y₁) ∧
            IsInteriorEquilibrium p (coralNullcline p y₂, y₂) ∧
            IsSaddle p (coralNullcline p y₂, y₂) ∧
            ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p y₂, y₂) ∧
            ∀ q, IsInteriorEquilibrium p q ↔
              q = (coralNullcline p y₁, y₁) ∨ q = (coralNullcline p y₂, y₂)) ∧
        (p.g = gStar p →
          ∃! y₃ : ℝ,
            y₃ ∈ Ioo (0 : ℝ) (yC p) ∧
            IsInteriorEquilibrium p (coralNullcline p y₃, y₃) ∧
            IsNonhyperbolic p (coralNullcline p y₃, y₃) ∧
            ¬ Dynamics.IsHyperbolicSingularity (planarField p) (coralNullcline p y₃, y₃) ∧
            (planarJacobian p (coralNullcline p y₃) y₃).det = 0 ∧
            (planarJacobian p (coralNullcline p y₃) y₃).trace < 0 ∧
            ∀ q, IsInteriorEquilibrium p q ↔ q = (coralNullcline p y₃, y₃)))) := by
  have hconc : StrictConcaveOn ℝ (Icc 0 (yC p)) (reducedL p) :=
    (strictConcaveOn_reducedL_Icc_iff_Ioc h).mpr hconc_ioc
  have hyC_pos : 0 < yC p := yC_pos h
  have hyC_lt1 : yC p < 1 := yC_lt_one h
  have hord := thresholds_ordering h
  have hcont : ContinuousOn (reducedL p) (Icc 0 (yC p)) := continuousOn_reducedL_Icc h
  have hderiv_anti : StrictAntiOn (reducedLDeriv p) (Ioo 0 (yC p)) := by
    have hconc_ioo : StrictConcaveOn ℝ (Ioo 0 (yC p)) (reducedL p) :=
      ⟨convex_Ioo 0 (yC p), fun x hx y hy hxy a b ha hb hab ↦
        hconc.2 (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy ha hb hab⟩
    have h1 := hconc_ioo.strictAntiOn_deriv fun y hy ↦
      (hasDerivAt_reducedL (p := p) hy.1 (lt_trans hy.2 hyC_lt1).ne).differentiableAt
    intro y₁ hy₁ y₂ hy₂ hlt
    have hd1 := (hasDerivAt_reducedL (p := p) hy₁.1 (lt_trans hy₁.2 hyC_lt1).ne).deriv
    have hd2 := (hasDerivAt_reducedL (p := p) hy₂.1 (lt_trans hy₂.2 hyC_lt1).ne).deriv
    rw [← hd1, ← hd2]
    exact h1 hy₁ hy₂ hlt
  refine ⟨?_, ?_, ?_⟩
  · -- (i) Low grazing `0 < g < g₀`
    intro hg_low ⟨x, y⟩ hint
    obtain ⟨hy, _, hL⟩ := (isInteriorEquilibrium_iff_reducedL h x y).mp hint
    have hL0 : 0 < reducedL p 0 := by rw [reducedL_zero h]; linarith
    have hLyC : 0 < reducedL p (yC p) := by
      rw [reducedL_yC h]
      exact div_pos (sub_pos.mpr hg_low) (sub_pos.mpr hyC_lt1)
    let θ : ℝ := y / yC p
    have hθ_pos : 0 < θ := div_pos hy.1 hyC_pos
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hyC_pos).mpr hy.2)
    have hcomb : (1 - θ) * 0 + θ * yC p = y := by
      dsimp [θ]; field_simp [hyC_pos.ne']; ring
    have hineq := hconc.2 (left_mem_Icc.mpr hyC_pos.le) (right_mem_Icc.mpr hyC_pos.le)
      hyC_pos.ne h1θ_pos hθ_pos (by ring)
    simp only [smul_eq_mul] at hineq
    rw [hcomb, hL] at hineq
    nlinarith
  · -- (ii) Intermediate grazing `g₀ < g < g₁`
    intro hg0 hg1
    have hL0 : 0 < reducedL p 0 := by rw [reducedL_zero h]; linarith
    have hLyC : reducedL p (yC p) < 0 := by
      rw [reducedL_yC h]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hg0) (sub_pos.mpr hyC_lt1)
    obtain ⟨yStar, hyStar_icc, hLyStar⟩ :=
      intermediate_value_Icc' hyC_pos.le hcont ⟨hLyC.le, hL0.le⟩
    have hyStar_mem : yStar ∈ Ioo (0 : ℝ) (yC p) :=
      ⟨lt_of_le_of_ne hyStar_icc.1 (by rintro rfl; linarith),
       lt_of_le_of_ne hyStar_icc.2 (by rintro rfl; linarith)⟩
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p)
      hyStar_mem.1 (hcont.mono (Icc_subset_Icc_right hyStar_icc.2))
      (fun z hz ↦ hasDerivAt_reducedL (by linarith [hz.1]) (by linarith [hz.2, hyStar_mem.2]))
    have hc_neg : reducedLDeriv p c < 0 := by
      rw [hc_eq, hLyStar, zero_sub]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hL0) (sub_pos.mpr hyStar_mem.1)
    have hyStar_deriv_neg : reducedLDeriv p yStar < 0 :=
      lt_trans (hderiv_anti ⟨hc.1, lt_trans hc.2 hyStar_mem.2⟩ hyStar_mem hc.2) hc_neg
    obtain ⟨hsad, hnotlyap⟩ :=
      interior_saddle_of_reducedLDeriv_neg h hyStar_mem hLyStar hyStar_deriv_neg
    have hintStar : IsInteriorEquilibrium p (coralNullcline p yStar, yStar) :=
      (isInteriorEquilibrium_iff_reducedL h _ _).mpr ⟨hyStar_mem, rfl, hLyStar⟩
    have huniq_root : ∀ y' ∈ Ioo (0 : ℝ) (yC p), reducedL p y' = 0 → y' = yStar := by
      intro y' hy'_mem hLy'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let θ : ℝ := y' / yStar
        have hθ_pos : 0 < θ := div_pos hy'_mem.1 hyStar_mem.1
        have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hyStar_mem.1).mpr hlt)
        have hcomb : (1 - θ) * 0 + θ * yStar = y' := by
          dsimp [θ]; field_simp [hyStar_mem.1.ne']; ring
        have hineq := hconc.2 (left_mem_Icc.mpr hyC_pos.le) hyStar_icc
          (by linarith [hyStar_mem.1] : (0 : ℝ) ≠ yStar) h1θ_pos hθ_pos (by ring)
        simp only [smul_eq_mul] at hineq
        rw [hcomb, hLy', hLyStar] at hineq
        nlinarith
      · let θ : ℝ := yStar / y'
        have hθ_pos : 0 < θ := div_pos hyStar_mem.1 hy'_mem.1
        have h1θ_pos : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hy'_mem.1).mpr hgt)
        have hcomb : (1 - θ) * 0 + θ * y' = yStar := by
          dsimp [θ]; field_simp [hy'_mem.1.ne']; ring
        have hineq := hconc.2 (left_mem_Icc.mpr hyC_pos.le) ⟨hy'_mem.1.le, hy'_mem.2.le⟩
          (by linarith [hy'_mem.1] : (0 : ℝ) ≠ y') h1θ_pos hθ_pos (by ring)
        simp only [smul_eq_mul] at hineq
        rw [hcomb, hLy', hLyStar] at hineq
        nlinarith
    have huniq_eq : ∀ q, IsInteriorEquilibrium p q ↔ q = (coralNullcline p yStar, yStar) := by
      intro q
      constructor
      · rcases q with ⟨x, y⟩
        intro hint'
        obtain ⟨hy', rfl, hLy'⟩ := (isInteriorEquilibrium_iff_reducedL h x y).mp hint'
        rw [huniq_root y hy' hLy']
      · rintro rfl
        exact hintStar
    refine ⟨yStar, ⟨hyStar_mem, hintStar, hsad, hnotlyap, huniq_eq⟩, ?_⟩
    rintro y' ⟨hy'_mem, hint', _, _, _⟩
    obtain ⟨_, _, hLy'⟩ := (isInteriorEquilibrium_iff_reducedL h _ _).mp hint'
    exact huniq_root y' hy'_mem hLy'
  · -- (iii) High grazing `g₁ < g < γ - n`
    intro hg1 _
    have hL0 : reducedL p 0 < 0 := by rw [reducedL_zero h]; linarith
    have hLyC : reducedL p (yC p) < 0 := by
      rw [reducedL_yC h]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_trans hord.2.1 hg1)) (sub_pos.mpr hyC_lt1)
    obtain ⟨yHat, hyHat_icc, hmax⟩ := exists_isMaxOn_tildeG h
    have hgStar_eq : gStar p = tildeG p yHat := gStar_eq_of_isMaxOn hyHat_icc hmax
    refine ⟨?_, ?_, ?_⟩
    · -- (iii.1) `g⋆ = g₁`
      intro hgStar ⟨x, y⟩ hint
      obtain ⟨hy, _, hL⟩ := (isInteriorEquilibrium_iff_reducedL h x y).mp hint
      have hy1 : y ≠ 1 := (lt_trans hy.2 hyC_lt1).ne
      rw [reducedL_eq_tildeG_div p hy1, div_eq_zero_iff] at hL
      rcases hL with hnum | hden
      · have hle : tildeG p y ≤ gStar p := by
          rw [hgStar_eq]; exact hmax ⟨hy.1.le, hy.2.le⟩
        linarith [sub_eq_zero.mp hnum]
      · exact sub_ne_zero.mpr (Ne.symm hy1) hden
    · -- (iii.2) `g⋆ < g`
      intro hgStar ⟨x, y⟩ hint
      obtain ⟨hy, _, hL⟩ := (isInteriorEquilibrium_iff_reducedL h x y).mp hint
      have hy1 : y ≠ 1 := (lt_trans hy.2 hyC_lt1).ne
      rw [reducedL_eq_tildeG_div p hy1, div_eq_zero_iff] at hL
      rcases hL with hnum | hden
      · have hle : tildeG p y ≤ gStar p := by
          rw [hgStar_eq]; exact hmax ⟨hy.1.le, hy.2.le⟩
        linarith [sub_eq_zero.mp hnum]
      · exact sub_ne_zero.mpr (Ne.symm hy1) hden
    · -- (iii.3) `g₁ < g⋆`
      intro hgStar_gt
      have hyHat_mem : yHat ∈ Ioo (0 : ℝ) (yC p) := by
        refine ⟨lt_of_le_of_ne hyHat_icc.1 ?_, lt_of_le_of_ne hyHat_icc.2 ?_⟩
        · rintro rfl; rw [tildeG_zero h] at hgStar_eq; linarith
        · rintro rfl; rw [tildeG_yC h] at hgStar_eq; linarith [hord.2.1]
      have hyHat_lt1 : yHat < 1 := lt_trans hyHat_mem.2 hyC_lt1
      refine ⟨?_, ?_⟩
      · -- (iii.3a) `g₁ < g < g⋆`
        intro _ hg_lt
        have hLyHat : 0 < reducedL p yHat := by
          rw [reducedL_eq_tildeG_div p hyHat_lt1.ne, ← hgStar_eq]
          exact div_pos (sub_pos.mpr hg_lt) (sub_pos.mpr hyHat_lt1)
        obtain ⟨y₁, hy₁_icc, hLy₁⟩ :=
          intermediate_value_Icc hyHat_icc.1 (hcont.mono (Icc_subset_Icc_right hyHat_icc.2))
            ⟨hL0.le, hLyHat.le⟩
        have hy₁_mem : y₁ ∈ Ioo (0 : ℝ) yHat :=
          ⟨lt_of_le_of_ne hy₁_icc.1 (by rintro rfl; linarith),
           lt_of_le_of_ne hy₁_icc.2 (by rintro rfl; linarith)⟩
        obtain ⟨y₂, hy₂_icc, hLy₂⟩ :=
          intermediate_value_Icc' hyHat_icc.2 (hcont.mono (Icc_subset_Icc_left hyHat_icc.1))
            ⟨hLyC.le, hLyHat.le⟩
        have hy₂_mem : y₂ ∈ Ioo yHat (yC p) :=
          ⟨lt_of_le_of_ne hy₂_icc.1 (by rintro rfl; linarith),
           lt_of_le_of_ne hy₂_icc.2 (by rintro rfl; linarith)⟩
        have hy₁_ioo : y₁ ∈ Ioo (0 : ℝ) (yC p) := ⟨hy₁_mem.1, lt_trans hy₁_mem.2 hyHat_mem.2⟩
        have hy₂_ioo : y₂ ∈ Ioo (0 : ℝ) (yC p) := ⟨lt_trans hyHat_mem.1 hy₂_mem.1, hy₂_mem.2⟩
        obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p)
          hy₁_mem.2 (hcont.mono (Icc_subset_Icc hy₁_icc.1 hyHat_icc.2))
          (fun z hz ↦ hasDerivAt_reducedL (by linarith [hy₁_mem.1, hz.1])
            (by linarith [hz.2, hyHat_lt1]))
        have hc₁_pos : 0 < reducedLDeriv p c₁ := by
          rw [hc₁_eq, hLy₁, sub_zero]
          exact div_pos hLyHat (sub_pos.mpr hy₁_mem.2)
        have hy₁_deriv_pos : 0 < reducedLDeriv p y₁ :=
          lt_trans hc₁_pos (hderiv_anti hy₁_ioo ⟨lt_trans hy₁_mem.1 hc₁.1,
            lt_trans hc₁.2 hyHat_mem.2⟩ hc₁.1)
        obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (reducedL p) (reducedLDeriv p)
          hy₂_mem.1 (hcont.mono (Icc_subset_Icc hyHat_icc.1 hy₂_icc.2))
          (fun z hz ↦ hasDerivAt_reducedL (by linarith [hyHat_mem.1, hz.1])
            (by linarith [hz.2, hy₂_mem.2, hyC_lt1]))
        have hc₂_neg : reducedLDeriv p c₂ < 0 := by
          rw [hc₂_eq, hLy₂, zero_sub]
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hLyHat) (sub_pos.mpr hy₂_mem.1)
        have hy₂_deriv_neg : reducedLDeriv p y₂ < 0 :=
          lt_trans (hderiv_anti ⟨lt_trans hyHat_mem.1 hc₂.1,
            lt_trans hc₂.2 hy₂_mem.2⟩ hy₂_ioo hc₂.2) hc₂_neg
        obtain ⟨hnode₁, hlas₁⟩ :=
          interior_stableNode_of_reducedLDeriv_pos h hy₁_ioo hLy₁ hy₁_deriv_pos
        obtain ⟨hsad₂, hnotlyap₂⟩ :=
          interior_saddle_of_reducedLDeriv_neg h hy₂_ioo hLy₂ hy₂_deriv_neg
        refine ⟨y₁, y₂, hy₁_mem.1, lt_trans hy₁_mem.2 hy₂_mem.1, hy₂_mem.2,
          (isInteriorEquilibrium_iff_reducedL h _ _).mpr ⟨hy₁_ioo, rfl, hLy₁⟩, hnode₁, hlas₁,
          (isInteriorEquilibrium_iff_reducedL h _ _).mpr ⟨hy₂_ioo, rfl, hLy₂⟩, hsad₂, hnotlyap₂,
          fun ⟨x, y⟩ ↦ ?_⟩
        constructor
        · intro hint
          obtain ⟨hy, rfl, hLy⟩ := (isInteriorEquilibrium_iff_reducedL h x y).mp hint
          by_cases heq1 : y = y₁
          · exact Or.inl (by rw [heq1])
          · by_cases heq2 : y = y₂
            · exact Or.inr (by rw [heq2])
            · exfalso
              have hmid : ∀ a b c : ℝ, a ∈ Icc 0 (yC p) → c ∈ Icc 0 (yC p) →
                  a < b → b < c → reducedL p a = 0 → reducedL p b = 0 → reducedL p c = 0 →
                  False := by
                intro a b c ha hc hab hbc hLa hLb hLc
                let θ : ℝ := (b - a) / (c - a)
                have hca : 0 < c - a := sub_pos.mpr (lt_trans hab hbc)
                have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hab) hca
                have h1θ_pos : 0 < 1 - θ :=
                  sub_pos.mpr ((div_lt_one hca).mpr (sub_lt_sub_right hbc a))
                have hcomb : (1 - θ) * a + θ * c = b := by
                  dsimp [θ]; field_simp [hca.ne']; ring
                have hineq := hconc.2 ha hc (lt_trans hab hbc).ne h1θ_pos hθ_pos (by ring)
                simp only [smul_eq_mul] at hineq
                rw [hcomb, hLa, hLb, hLc] at hineq
                linarith
              have hy_icc : y ∈ Icc 0 (yC p) := ⟨hy.1.le, hy.2.le⟩
              have hy₁_icc' : y₁ ∈ Icc 0 (yC p) := ⟨hy₁_ioo.1.le, hy₁_ioo.2.le⟩
              have hy₂_icc' : y₂ ∈ Icc 0 (yC p) := ⟨hy₂_ioo.1.le, hy₂_ioo.2.le⟩
              rcases lt_or_gt_of_ne heq1 with hlt1 | hgt1
              · exact hmid y y₁ y₂ hy_icc hy₂_icc' hlt1
                  (lt_trans hy₁_mem.2 hy₂_mem.1) hLy hLy₁ hLy₂
              · rcases lt_or_gt_of_ne heq2 with hlt2 | hgt2
                · exact hmid y₁ y y₂ hy₁_icc' hy₂_icc' hgt1 hlt2 hLy₁ hLy hLy₂
                · exact hmid y₁ y₂ y hy₁_icc' hy_icc
                    (lt_trans hy₁_mem.2 hy₂_mem.1) hgt2 hLy₁ hLy₂ hLy
        · rintro (h_eq | h_eq) <;> rw [h_eq]
          · exact (isInteriorEquilibrium_iff_reducedL h _ _).mpr ⟨hy₁_ioo, rfl, hLy₁⟩
          · exact (isInteriorEquilibrium_iff_reducedL h _ _).mpr ⟨hy₂_ioo, rfl, hLy₂⟩
      · -- (iii.3b) `g = g⋆`
        intro hg_eq
        have hLyHat : reducedL p yHat = 0 := by
          rw [reducedL_eq_tildeG_div p hyHat_lt1.ne, ← hgStar_eq, hg_eq, sub_self, zero_div]
        have hL_nonpos : ∀ y ∈ Icc (0 : ℝ) (yC p), reducedL p y ≤ 0 := by
          intro y hy
          have hy1 : y ≠ 1 := (lt_of_le_of_lt hy.2 hyC_lt1).ne
          rw [reducedL_eq_tildeG_div p hy1]
          apply div_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr (lt_of_le_of_lt hy.2 hyC_lt1).le)
          have hle : tildeG p y ≤ tildeG p yHat := hmax hy
          linarith
        have hlocmax : IsLocalMax (reducedL p) yHat := by
          refine Filter.eventually_of_mem (Icc_mem_nhds hyHat_mem.1 hyHat_mem.2) fun y hy ↦ ?_
          rw [hLyHat]
          exact hL_nonpos y hy
        have hLyHat' : reducedLDeriv p yHat = 0 :=
          hlocmax.hasDerivAt_eq_zero (hasDerivAt_reducedL hyHat_mem.1 hyHat_lt1.ne)
        obtain ⟨hnh, hnotsing⟩ :=
          interior_nonhyperbolic_of_reducedLDeriv_eq_zero h hyHat_mem hLyHat hLyHat'
        have htr := planarJacobian_trace_interior_neg h hyHat_mem hLyHat
        have hintHat : IsInteriorEquilibrium p (coralNullcline p yHat, yHat) :=
          (isInteriorEquilibrium_iff_reducedL h _ _).mpr ⟨hyHat_mem, rfl, hLyHat⟩
        have huniq_root : ∀ y' ∈ Ioo (0 : ℝ) (yC p), reducedL p y' = 0 → y' = yHat := by
          intro y' hy'_mem hLy'
          by_contra hne
          have hmid_mem : (yHat + y') / 2 ∈ Icc (0 : ℝ) (yC p) :=
            ⟨by linarith [hyHat_mem.1, hy'_mem.1], by linarith [hyHat_mem.2, hy'_mem.2]⟩
          have hineq := hconc.2 hyHat_icc ⟨hy'_mem.1.le, hy'_mem.2.le⟩ (Ne.symm hne)
            (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
          have hcomb : (1 / 2 : ℝ) * yHat + (1 / 2 : ℝ) * y' = (yHat + y') / 2 := by ring
          simp only [smul_eq_mul] at hineq
          rw [hcomb, hLyHat, hLy'] at hineq
          linarith [hL_nonpos _ hmid_mem]
        have huniq_eq : ∀ q, IsInteriorEquilibrium p q ↔ q = (coralNullcline p yHat, yHat) := by
          intro q
          constructor
          · rcases q with ⟨x, y⟩
            intro hint'
            obtain ⟨hy', rfl, hLy'⟩ := (isInteriorEquilibrium_iff_reducedL h x y).mp hint'
            rw [huniq_root y hy' hLy']
          · rintro rfl
            exact hintHat
        refine ⟨yHat, ⟨hyHat_mem, hintHat, hnh, hnotsing, hnh.2, htr, huniq_eq⟩, ?_⟩
        rintro y' ⟨hy'_mem, hint', _, _, _, _, _⟩
        obtain ⟨_, _, hLy'⟩ := (isInteriorEquilibrium_iff_reducedL h _ _).mp hint'
        exact huniq_root y' hy'_mem hLy'

/-- Corollary of **Theorem 4.3** when `L''(y) < 0` on `(0, y_C]` (for example `0 < δ ≤ 1` or
`δ ≥ 2` with Eq. (4.4)). -/
theorem thm_classification_of_secondDeriv_neg {p : ModelParams} (h : GeneralAssumptions p)
    (hL'' : ∀ y ∈ Ioc (0 : ℝ) (yC p), reducedLSecondDeriv p y < 0) :
    (p.g < g0 p → ∀ q, ¬ IsInteriorEquilibrium p q) ∧
    (g0 p < p.g → p.g < g1 p →
      ∃! yStar : ℝ,
        yStar ∈ Ioo (0 : ℝ) (yC p) ∧
        IsInteriorEquilibrium p (coralNullcline p yStar, yStar) ∧
        IsSaddle p (coralNullcline p yStar, yStar) ∧
        ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p yStar, yStar) ∧
        ∀ q, IsInteriorEquilibrium p q ↔ q = (coralNullcline p yStar, yStar)) ∧
    (g1 p < p.g → p.g < p.γ - p.n →
      (gStar p = g1 p → ∀ q, ¬ IsInteriorEquilibrium p q) ∧
      (gStar p < p.g → ∀ q, ¬ IsInteriorEquilibrium p q) ∧
      (g1 p < gStar p →
        (g1 p < p.g → p.g < gStar p →
          ∃ y₁ y₂ : ℝ,
            0 < y₁ ∧ y₁ < y₂ ∧ y₂ < yC p ∧
            IsInteriorEquilibrium p (coralNullcline p y₁, y₁) ∧
            IsStableNode p (coralNullcline p y₁, y₁) ∧
            ODE.IsLocallyAsymptoticallyStable (planarField p) (coralNullcline p y₁, y₁) ∧
            IsInteriorEquilibrium p (coralNullcline p y₂, y₂) ∧
            IsSaddle p (coralNullcline p y₂, y₂) ∧
            ¬ ODE.IsLyapunovStable (planarField p) (coralNullcline p y₂, y₂) ∧
            ∀ q, IsInteriorEquilibrium p q ↔
              q = (coralNullcline p y₁, y₁) ∨ q = (coralNullcline p y₂, y₂)) ∧
        (p.g = gStar p →
          ∃! y₃ : ℝ,
            y₃ ∈ Ioo (0 : ℝ) (yC p) ∧
            IsInteriorEquilibrium p (coralNullcline p y₃, y₃) ∧
            IsNonhyperbolic p (coralNullcline p y₃, y₃) ∧
            ¬ Dynamics.IsHyperbolicSingularity (planarField p) (coralNullcline p y₃, y₃) ∧
            (planarJacobian p (coralNullcline p y₃) y₃).det = 0 ∧
            (planarJacobian p (coralNullcline p y₃) y₃).trace < 0 ∧
            ∀ q, IsInteriorEquilibrium p q ↔ q = (coralNullcline p y₃, y₃)))) :=
  thm_classification h
    ((strictConcaveOn_reducedL_Icc_iff_Ioc h).mp
      (strictConcaveOn_reducedL_of_secondDeriv_neg h hL''))

end

end Papers.arxiv_2606_14955
