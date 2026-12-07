module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2603_10483.FresnelDefs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Plane-Wave Fresnel Derivation, Monotonicity Bounds, and Level-Set Finiteness

This module formalizes Section 4.1 (*Expression of the Fresnel coefficients*), the scalar
boundedness and monotonicity theory of Section 4.2 (*Properties of the Fresnel coefficients*), the
critical $\kappa = -1$ reflection-vanishing identity and mismatched-impedance counterexample of
Section 6.3, and the polynomial level-set finiteness theorems needed for Section 6 of Feida Jiang
and Haokun Sui, *Near Field Refraction Problem With Loss of Energy in Negative Refractive Index
Material*, `arXiv:2603.10483v1`.

## Main declarations

* `Papers.«arxiv-2603.10483».planeWave_electric_from_magnetic`,
  `Papers.«arxiv-2603.10483».planeWave_poynting_eq_pos`,
  `Papers.«arxiv-2603.10483».planeWave_poynting_norm`: plane-wave transverse electromagnetic triad
  and Poynting vector / magnitude identities in positive- and negative-index media.
* `Papers.«arxiv-2603.10483».fresnel_boundary_system_iff`,
  `Papers.«arxiv-2603.10483».fresnel_amplitudes_vector_eq`,
  `Papers.«arxiv-2603.10483».fresnel_reflection_energy_eq`,
  `Papers.«arxiv-2603.10483».fresnel_energy_conservation`,
  `Papers.«arxiv-2603.10483».fresnel_reflection_zero_of_neg_one_eq_impedance`,
  `Papers.«arxiv-2603.10483».counterexample_sec6_3_neg_one_reflection`,
  `Papers.«arxiv-2603.10483».fresnelReflectionCoeff_snellRefractedVector_eq`,
  `Papers.«arxiv-2603.10483».continuousAt_fresnelReflectionCoeff_snellRefractedVector`: algebraic
  derivation of the Fresnel amplitude and energy reflection/transmission equations, conservation of
  energy, the $\kappa = -1$ matched-impedance case and mismatched-impedance counterexample, and
  continuity in $(x, \nu)$.
* `Papers.«arxiv-2603.10483».fresnelReflectionCoeff_eq_fresnelPsi`,
  `Papers.«arxiv-2603.10483».hasDerivAt_fresnelP`,
  `Papers.«arxiv-2603.10483».hasDerivAt_fresnelQ`,
  `Papers.«arxiv-2603.10483».strictMonoOn_fresnelP_of_lt_neg_one`,
  `Papers.«arxiv-2603.10483».strictMonoOn_fresnelQ_of_lt_neg_one`,
  `Papers.«arxiv-2603.10483».strictAntiOn_fresnelP_of_gt_neg_one`,
  `Papers.«arxiv-2603.10483».strictAntiOn_fresnelQ_of_gt_neg_one`,
  `Papers.«arxiv-2603.10483».fresnelUpperBound_lt_one_of_lt_neg_one`,
  `Papers.«arxiv-2603.10483».fresnelUpperBound_lt_one_of_gt_neg_one`: scalar Fresnel reduction,
  positivity of denominators, derivatives, strict monotonicity/antitonicity, and uniform reflection
  and transmission bounds.
* `Papers.«arxiv-2603.10483».finite_fresnelReflectionCoeff_eq`,
  `Papers.«arxiv-2603.10483».finite_oval_inner_refracted_eq`: finiteness of scalar Fresnel level
  sets and oval refracted-ray inner-product level sets.

## Source correspondence

* `(4.2)`, `(4.3)`, `(4.4)`: `planeWave_electric_from_magnetic`,
  `planeWave_double_cross_self`, `planeWave_poynting_eq_pos`, `planeWave_poynting_norm`.
* `(4.6)`, `(4.7)`, `(4.8)`: `fresnel_boundary_system_iff`,
  `fresnel_amplitudes_vector_eq`.
* `(4.9)`, `(4.10)`, `Remark 4.1`, `Remark 4.2`:
  `fresnel_reflection_energy_eq`, `fresnel_energy_conservation`,
  `fresnelReflectionCoeff_snellRefractedVector_eq`,
  `continuousAt_fresnelReflectionCoeff_snellRefractedVector`.
* `Section 6.3` (critical $\kappa = -1$ reflection remark):
  `fresnelReflectionCoeff_neg_one`, `fresnel_reflection_zero_of_neg_one_eq_impedance`,
  `counterexample_sec6_3_neg_one_reflection`.
* `(4.11)`, `Proposition 4.1`: `fresnelReflectionCoeff_eq_fresnelPsi`,
  `fresnelP_denom_pos_of_lt_neg_one`, `fresnelQ_denom_pos_of_lt_neg_one`,
  `fresnelP_denom_pos_of_gt_neg_one`, `fresnelQ_denom_pos_of_gt_neg_one`,
  `hasDerivAt_fresnelP`, `hasDerivAt_fresnelQ`,
  `strictMonoOn_fresnelP_of_lt_neg_one`, `strictMonoOn_fresnelQ_of_lt_neg_one`,
  `strictAntiOn_fresnelP_of_gt_neg_one`, `strictAntiOn_fresnelQ_of_gt_neg_one`,
  `fresnelUpperBound_lt_one_of_lt_neg_one`, `fresnelUpperBound_lt_one_of_gt_neg_one`.

## Formalization notes

* In Section 4.1 (unnumbered flux ratio preceding `(4.9)`), under the boundary system
  `(4.6)` and wave-impedance convention $z = \sqrt{\mu / \varepsilon}$ leading to
  `(4.7)`–`(4.9)`, energy conservation `(4.10)` holds with the prefactor
  $z_2 / z_1$ (matching the admittance convention $z = \sqrt{\varepsilon / \mu}$ of Gutiérrez and
  Sabra) rather than $\sqrt{(\varepsilon_2 \mu_1) / (\varepsilon_1 \mu_2)} = z_1 / z_2$; see
  `fresnel_energy_conservation` and `counterexample_fresnel_flux_impedance_ratio`.
* In `Proposition 4.1`, the transmission inequalities are stated as $C_\varepsilon < t_{\mathcal{R}}
  < 1$, whereas $t_{\mathcal{R}} = 1 - r_{\mathcal{R}}$ with $0 \le r_{\mathcal{R}} \le
  C_\varepsilon < 1$ yields the sharp bounds $1 - C_\varepsilon \le t_{\mathcal{R}} \le 1$ (near
  grazing incidence $C_\varepsilon > 1 / 2$ makes $C_\varepsilon < t_{\mathcal{R}}$ impossible, and
  $t_{\mathcal{R}} = 1$ occurs at normal incidence when $z_1 = z_2$ or at Brewster's angle for a
  single polarization component); see `counterexample_prop4_1_lower`,
  `counterexample_prop4_1_upper`, `fresnelUpperBound_lt_one_of_lt_neg_one`, and
  `fresnelUpperBound_lt_one_of_gt_neg_one`.
* In `Section 6.3`, $R_\parallel = R_\perp = 0$ at $\kappa = -1$ holds in the
  impedance-matched case $z_1 = z_2$ (for general $z_1, z_2 > 0$ and $\langle x, m \rangle \ne -1$,
  the reflection coefficient equals $((z_2 - z_1) / (z_2 + z_1))^2$); see
  `fresnelReflectionCoeff_neg_one`, `fresnel_reflection_zero_of_neg_one_eq_impedance`, and
  `counterexample_sec6_3_neg_one_reflection`.
-/

public section

namespace Papers.arxiv_2603_10483

open Metric Matrix Polynomial Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Section 4.1: Plane-wave Maxwell relations and Poynting flux -/

private lemma dotProduct_eq_sum_mul (u w : Fin 3 → ℝ) :
    u ⬝ᵥ w = ∑ i, u i * w i := rfl

/-- For a transverse plane electromagnetic wave propagating along a unit vector $s \in \mathbb{R}^3$
($\sum_i s_i^2 = 1$, $\sum_i E_i s_i = 0$) in a lossless medium with $\varepsilon \mu > 0$, wave
speed $v = c / \sqrt{\varepsilon \mu}$, wave vector $k = (\omega / v) s$, and magnetic field
$B = \frac{c}{\mu \omega} (k \times E)$, the electric field satisfies the reciprocal relation
$-\frac{c}{\varepsilon \omega} (k \times B) = E$. -/
theorem planeWave_electric_from_magnetic {s E : Fin 3 → ℝ}
    (hs : ∑ i, s i ^ 2 = 1) (hEs : ∑ i, E i * s i = 0)
    {c ω ε μ : ℝ} (hc : 0 < c) (hω : ω ≠ 0) (hεμ : 0 < ε * μ) :
    let v := c / Real.sqrt (ε * μ)
    let k := (ω / v) • s
    let B := (c / (μ * ω)) • crossProduct k E;
    -(c / (ε * ω)) • crossProduct k B = E := by
  intro v k B
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hεμ
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hεμ
  have hv0 : v ≠ 0 := div_ne_zero hc.ne' (Real.sqrt_pos.mpr hεμ).ne'
  have hsE_dot : s ⬝ᵥ E = 0 :=
    (Finset.sum_congr rfl fun i _ ↦ mul_comm (s i) (E i)).trans hEs
  have hss_dot : s ⬝ᵥ s = 1 :=
    (Finset.sum_congr rfl fun i _ ↦ (sq (s i)).symm).trans hs
  have hcross : crossProduct s (crossProduct s E) = -E := by
    rw [cross_cross_eq_smul_sub_smul', hsE_dot, hss_dot, zero_smul, one_smul, zero_sub]
  have hcoeff : -(-(c / (ε * ω)) * (ω / v) * (c / (μ * ω)) * (ω / v)) = 1 := by
    have hv_sq : v ^ 2 = c ^ 2 / (ε * μ) := by
      dsimp [v]
      rw [div_pow, Real.sq_sqrt hεμ.le]
    have hcalc : -(-(c / (ε * ω)) * (ω / v) * (c / (μ * ω)) * (ω / v)) =
        c ^ 2 / (ε * μ * v ^ 2) := by
      field_simp [hc.ne', hω, hε0, hμ0, hv0]
    rw [hcalc, hv_sq]
    field_simp [hc.ne', hε0, hμ0]
  dsimp [B, k]
  rw [LinearMap.map_smul₂, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_smul,
    smul_smul, smul_smul, hcross, smul_neg, ← neg_smul, hcoeff, one_smul]

/-- For a vector $E \in \mathbb{R}^3$ orthogonal to $s \in \mathbb{R}^3$ ($\sum_i E_i s_i = 0$),
the double cross product $E \times (s \times E)$ equals $(\sum_i E_i^2) s$. -/
theorem planeWave_double_cross_self {s E : Fin 3 → ℝ} (hEs : ∑ i, E i * s i = 0) :
    crossProduct E (crossProduct s E) = (∑ i, E i ^ 2) • s := by
  rw [cross_cross_eq_smul_sub_smul']
  have hsE : s ⬝ᵥ E = 0 :=
    (Finset.sum_congr rfl fun i _ ↦ mul_comm (s i) (E i)).trans hEs
  have hEE : E ⬝ᵥ E = ∑ i, E i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq (E i)).symm
  rw [hsE, hEE, zero_smul, sub_zero]

/-- In a homogeneous medium with $\varepsilon > 0$ and $\mu > 0$, the Poynting vector
$S = \frac{c}{4\pi} (E \times B)$ of a plane wave with $k = (\omega / v) s$,
$v = c / \sqrt{\varepsilon \mu}$, and $B = \frac{c}{\mu \omega} (k \times E)$ satisfies
$S = \frac{c}{4\pi} \sqrt{\frac{\varepsilon}{\mu}} \, E \times (s \times E)$. -/
theorem planeWave_poynting_eq_pos (s E : Fin 3 → ℝ)
    {c ω ε μ : ℝ} (hc : 0 < c) (hω : ω ≠ 0) (hε : 0 < ε) (hμ : 0 < μ) :
    let v := c / Real.sqrt (ε * μ)
    let k := (ω / v) • s
    let B := (c / (μ * ω)) • crossProduct k E;
    (c / (4 * Real.pi)) • crossProduct E B =
      (c / (4 * Real.pi) * Real.sqrt (ε / μ)) • crossProduct E (crossProduct s E) := by
  intro v k B
  dsimp [B, k, v]
  rw [map_smul, LinearMap.map_smul₂, map_smul, smul_smul, smul_smul]
  congr 1
  have hsqrt : Real.sqrt (ε * μ) / μ = Real.sqrt (ε / μ) := by
    rw [Real.sqrt_mul hε.le, Real.sqrt_div hε.le]
    have hμ_sq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
    have hsqrt_μ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    rw [div_eq_div_iff hμ.ne' hsqrt_μ]
    linear_combination Real.sqrt ε * hμ_sq
  have hfactor : c / (μ * ω) * (ω / (c / Real.sqrt (ε * μ))) = Real.sqrt (ε * μ) / μ := by
    have hsm : Real.sqrt (ε * μ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hε hμ)).ne'
    field_simp [hc.ne', hω, hμ.ne', hsm]
  rw [mul_assoc, hfactor, hsqrt]

/-- For any lossless medium with $\varepsilon \mu > 0$ (covering both positive-index media
$\varepsilon, \mu > 0$ and negative-index media $\varepsilon, \mu < 0$), the Euclidean magnitude of
the plane-wave Poynting vector $S = \frac{c}{4\pi} (E \times B)$ equals
$\frac{c}{4\pi} \sqrt{\frac{\varepsilon}{\mu}} \sum_i E_i^2$. -/
theorem planeWave_poynting_norm {s E : Fin 3 → ℝ}
    (hs : ∑ i, s i ^ 2 = 1) (hEs : ∑ i, E i * s i = 0)
    {c ω ε μ : ℝ} (hc : 0 < c) (hω : ω ≠ 0) (hεμ : 0 < ε * μ) :
    let v := c / Real.sqrt (ε * μ)
    let k := (ω / v) • s
    let B := (c / (μ * ω)) • crossProduct k E
    let S := (c / (4 * Real.pi)) • crossProduct E B;
    Real.sqrt (∑ i, S i ^ 2) = c / (4 * Real.pi) * Real.sqrt (ε / μ) * ∑ i, E i ^ 2 := by
  intro v k B S
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hεμ
  have hε_div_μ_nonneg : 0 ≤ ε / μ := by
    have heq : ε * μ / μ ^ 2 = ε / μ := by field_simp [hμ0]
    exact (heq ▸ div_pos hεμ (sq_pos_of_ne_zero hμ0)).le
  have hS_eq : S = (c / (4 * Real.pi) * (Real.sqrt (ε * μ) / μ) * ∑ i, E i ^ 2) • s := by
    dsimp [S, B, k, v]
    rw [map_smul, LinearMap.map_smul₂, map_smul, planeWave_double_cross_self hEs, smul_smul,
      smul_smul, smul_smul]
    congr 1
    have hsm : Real.sqrt (ε * μ) ≠ 0 := (Real.sqrt_pos.mpr hεμ).ne'
    field_simp [hc.ne', hω, hμ0, hsm]
  have hsum_sq : ∑ i, S i ^ 2 =
      (c / (4 * Real.pi) * Real.sqrt (ε / μ) * ∑ i, E i ^ 2) ^ 2 := by
    rw [hS_eq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← Finset.mul_sum, hs, mul_one]
    have hratio : (Real.sqrt (ε * μ) / μ) ^ 2 = Real.sqrt (ε / μ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hεμ.le, Real.sq_sqrt hε_div_μ_nonneg]
      field_simp [hμ0]
    linear_combination (c / (4 * Real.pi)) ^ 2 * (∑ i, E i ^ 2) ^ 2 * hratio
  have hnonneg : 0 ≤ c / (4 * Real.pi) * Real.sqrt (ε / μ) * ∑ i, E i ^ 2 := by
    have hE_nonneg : 0 ≤ ∑ i, E i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (E i)
    positivity
  rw [hsum_sq, Real.sqrt_sq hnonneg]

/-! ### Tangential continuity system, Fresnel amplitudes, and vector Snell form -/

/-- Equivalence between the tangential electromagnetic boundary continuity system across a planar
interface and the Fresnel transmission/reflection amplitude equations with wave impedances
$z_1 = \sqrt{\mu_1 / \varepsilon_1}$ and $z_2 = \sqrt{\mu_2 / \varepsilon_2}$, whenever the
impedance-weighted cosine denominators are nonzero. -/
theorem fresnel_boundary_system_iff
    {ε₁ μ₁ ε₂ μ₂ cos_i cos_t A_par A_perp T_par T_perp R_par R_perp : ℝ}
    (hpar : Real.sqrt (μ₂ / ε₂) * cos_i + Real.sqrt (μ₁ / ε₁) * cos_t ≠ 0)
    (hperp : Real.sqrt (μ₁ / ε₁) * cos_i + Real.sqrt (μ₂ / ε₂) * cos_t ≠ 0) :
    let z₁ := Real.sqrt (μ₁ / ε₁)
    let z₂ := Real.sqrt (μ₂ / ε₂);
    (A_perp + R_perp = T_perp ∧
      cos_i * (A_par - R_par) = cos_t * T_par ∧
      A_par / Real.sqrt (ε₁ / μ₁) + R_par / Real.sqrt (ε₁ / μ₁) =
        T_par / Real.sqrt (ε₂ / μ₂) ∧
      cos_i * (A_perp / Real.sqrt (ε₁ / μ₁) - R_perp / Real.sqrt (ε₁ / μ₁)) =
        cos_t * (T_perp / Real.sqrt (ε₂ / μ₂))) ↔
    (T_par = 2 * z₁ * cos_i / (z₂ * cos_i + z₁ * cos_t) * A_par ∧
      T_perp = 2 * z₁ * cos_i / (z₁ * cos_i + z₂ * cos_t) * A_perp ∧
      R_par = (z₂ * cos_i - z₁ * cos_t) / (z₂ * cos_i + z₁ * cos_t) * A_par ∧
      R_perp = (z₁ * cos_i - z₂ * cos_t) / (z₁ * cos_i + z₂ * cos_t) * A_perp) := by
  intro z₁ z₂
  have hpar' : z₂ * cos_i + z₁ * cos_t ≠ 0 := hpar
  have hperp' : z₁ * cos_i + z₂ * cos_t ≠ 0 := hperp
  have hz₁_inv : (Real.sqrt (ε₁ / μ₁))⁻¹ = z₁ := by
    dsimp [z₁]; rw [← Real.sqrt_inv, inv_div]
  have hz₂_inv : (Real.sqrt (ε₂ / μ₂))⁻¹ = z₂ := by
    dsimp [z₂]; rw [← Real.sqrt_inv, inv_div]
  simp only [div_eq_mul_inv (b := Real.sqrt (ε₁ / μ₁)),
    div_eq_mul_inv (b := Real.sqrt (ε₂ / μ₂)), hz₁_inv, hz₂_inv]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hT_par : T_par * (z₂ * cos_i + z₁ * cos_t) = 2 * z₁ * cos_i * A_par := by
      linear_combination -z₁ * h2 - cos_i * h3
    have hR_par : R_par * (z₂ * cos_i + z₁ * cos_t) = (z₂ * cos_i - z₁ * cos_t) * A_par := by
      linear_combination -z₂ * h2 + cos_t * h3
    have hT_perp : T_perp * (z₁ * cos_i + z₂ * cos_t) = 2 * z₁ * cos_i * A_perp := by
      linear_combination -z₁ * cos_i * h1 - h4
    have hR_perp : R_perp * (z₁ * cos_i + z₂ * cos_t) = (z₁ * cos_i - z₂ * cos_t) * A_perp := by
      linear_combination z₂ * cos_t * h1 - h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, eq_div_iff hpar']; exact hT_par
    · rw [div_mul_eq_mul_div, eq_div_iff hperp']; exact hT_perp
    · rw [div_mul_eq_mul_div, eq_div_iff hpar']; exact hR_par
    · rw [div_mul_eq_mul_div, eq_div_iff hperp']; exact hR_perp
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    have hc_par1 : 2 * z₁ * cos_i / (z₂ * cos_i + z₁ * cos_t) * (z₂ * cos_i + z₁ * cos_t) =
        2 * z₁ * cos_i := div_mul_cancel₀ _ hpar'
    have hc_par2 : (z₂ * cos_i - z₁ * cos_t) / (z₂ * cos_i + z₁ * cos_t) *
        (z₂ * cos_i + z₁ * cos_t) = z₂ * cos_i - z₁ * cos_t := div_mul_cancel₀ _ hpar'
    have hc_perp1 : 2 * z₁ * cos_i / (z₁ * cos_i + z₂ * cos_t) * (z₁ * cos_i + z₂ * cos_t) =
        2 * z₁ * cos_i := div_mul_cancel₀ _ hperp'
    have hc_perp2 : (z₁ * cos_i - z₂ * cos_t) / (z₁ * cos_i + z₂ * cos_t) *
        (z₁ * cos_i + z₂ * cos_t) = z₁ * cos_i - z₂ * cos_t := div_mul_cancel₀ _ hperp'
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply mul_right_cancel₀ hperp'
      linear_combination A_perp * hc_perp2 - A_perp * hc_perp1
    · apply mul_right_cancel₀ hpar'
      linear_combination -cos_i * A_par * hc_par2 - cos_t * A_par * hc_par1
    · apply mul_right_cancel₀ hpar'
      linear_combination z₁ * A_par * hc_par2 - z₂ * A_par * hc_par1
    · apply mul_right_cancel₀ hperp'
      linear_combination -cos_i * z₁ * A_perp * hc_perp2 - cos_t * z₂ * A_perp * hc_perp1

/-- Under the vector Snell relation $x - \kappa m = \lambda \nu$ with $\lambda \ne 0$, the Fresnel
amplitude formulas in terms of $\cos \theta_i = \langle x, \nu \rangle$ and
$\cos \theta_t = \langle m, \nu \rangle$ coincide with their normal-free inner-product ratios. -/
theorem fresnel_amplitudes_vector_eq {n : ℕ} {κ lam z₁ z₂ A_par A_perp : ℝ}
    {x m ν : EuclideanSpace ℝ (Fin n)} (hsnell : x - κ • m = lam • ν) (hlam : lam ≠ 0) :
    2 * z₁ * ⟪x, ν⟫_ℝ / (z₂ * ⟪x, ν⟫_ℝ + z₁ * ⟪m, ν⟫_ℝ) * A_par =
        2 * z₁ * ⟪x, x - κ • m⟫_ℝ / ⟪z₂ • x + z₁ • m, x - κ • m⟫_ℝ * A_par ∧
      2 * z₁ * ⟪x, ν⟫_ℝ / (z₁ * ⟪x, ν⟫_ℝ + z₂ * ⟪m, ν⟫_ℝ) * A_perp =
        2 * z₁ * ⟪x, x - κ • m⟫_ℝ / ⟪z₁ • x + z₂ • m, x - κ • m⟫_ℝ * A_perp ∧
      (z₂ * ⟪x, ν⟫_ℝ - z₁ * ⟪m, ν⟫_ℝ) / (z₂ * ⟪x, ν⟫_ℝ + z₁ * ⟪m, ν⟫_ℝ) * A_par =
        ⟪z₂ • x - z₁ • m, x - κ • m⟫_ℝ / ⟪z₂ • x + z₁ • m, x - κ • m⟫_ℝ * A_par ∧
      (z₁ * ⟪x, ν⟫_ℝ - z₂ * ⟪m, ν⟫_ℝ) / (z₁ * ⟪x, ν⟫_ℝ + z₂ * ⟪m, ν⟫_ℝ) * A_perp =
        ⟪z₁ • x - z₂ • m, x - κ • m⟫_ℝ / ⟪z₁ • x + z₂ • m, x - κ • m⟫_ℝ * A_perp := by
  rw [hsnell]
  simp only [inner_smul_right, inner_add_left, inner_sub_left, inner_smul_left, conj_trivial]
  have hnum : 2 * z₁ * (lam * ⟪x, ν⟫_ℝ) = lam * (2 * z₁ * ⟪x, ν⟫_ℝ) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnum, mul_div_mul_left _ _ hlam]
  · rw [hnum, mul_div_mul_left _ _ hlam]
  · rw [mul_div_mul_left _ _ hlam]
  · rw [mul_div_mul_left _ _ hlam]

/-! ### Fresnel energy reflection and transmission coefficients and conservation of energy -/

private lemma inner_self_unit {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 1) : ⟪x, x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx, one_pow]

/-- Under `IsSnellRefraction κ x m ν` with $\kappa < 0$ and $\kappa \ne -1$, the reflected-to-
incident squared-amplitude ratio $(R_\parallel^2 + R_\perp^2) / (A_\parallel^2 + A_\perp^2)$ equals
`fresnelReflectionCoeff κ z₁ z₂ A_par A_perp ⟪x, m⟫_ℝ`. -/
theorem fresnel_reflection_energy_eq {n : ℕ} {κ : ℝ} (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1)
    {x m ν : EuclideanSpace ℝ (Fin n)} (hSnell : IsSnellRefraction κ x m ν)
    (z₁ z₂ A_par A_perp : ℝ) :
    let R_par := (z₂ * ⟪x, ν⟫_ℝ - z₁ * ⟪m, ν⟫_ℝ) / (z₂ * ⟪x, ν⟫_ℝ + z₁ * ⟪m, ν⟫_ℝ) * A_par
    let R_perp := (z₁ * ⟪x, ν⟫_ℝ - z₂ * ⟪m, ν⟫_ℝ) / (z₁ * ⟪x, ν⟫_ℝ + z₂ * ⟪m, ν⟫_ℝ) * A_perp;
    (R_par ^ 2 + R_perp ^ 2) / (A_par ^ 2 + A_perp ^ 2) =
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp ⟪x, m⟫_ℝ := by
  intro R_par R_perp
  have hx := hSnell.incident_mem_sphere
  have hm := hSnell.refracted_mem_sphere
  have hlam_pos : 0 < snellPhi κ ⟪x, ν⟫_ℝ := by
    rw [← hSnell.norm_sub_smul]
    exact norm_sub_smul_pos hκ₀ hκ₁ hx hm
  have hvec := fresnel_amplitudes_vector_eq
    (z₁ := z₁) (z₂ := z₂) (A_par := A_par) (A_perp := A_perp) hSnell.sub_smul_eq hlam_pos.ne'
  have hR_par_eq : R_par =
      (z₂ + κ * z₁ - (z₁ + κ * z₂) * ⟪x, m⟫_ℝ) /
        (z₂ - κ * z₁ + (z₁ - κ * z₂) * ⟪x, m⟫_ℝ) * A_par := by
    dsimp [R_par]
    rw [hvec.2.2.1]
    congr 1
    simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, inner_self_unit hx, inner_self_unit hm, real_inner_comm m x]
    congr 1 <;> ring
  have hR_perp_eq : R_perp =
      (z₁ + κ * z₂ - (z₂ + κ * z₁) * ⟪x, m⟫_ℝ) /
        (z₁ - κ * z₂ + (z₂ - κ * z₁) * ⟪x, m⟫_ℝ) * A_perp := by
    dsimp [R_perp]
    rw [hvec.2.2.2]
    congr 1
    simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, inner_self_unit hx, inner_self_unit hm, real_inner_comm m x]
    congr 1 <;> ring
  rw [hR_par_eq, hR_perp_eq, fresnelReflectionCoeff_def, mul_pow, mul_pow, add_div,
    mul_div_assoc, mul_div_assoc]

private lemma fresnel_single_pol_identity {a b z₁ z₂ ci ct : ℝ}
    (hab : a * b = z₁ * z₂) (hz₁ : z₁ ≠ 0) (hci : ci ≠ 0) (hd : a * ci + b * ct ≠ 0) :
    ((a * ci - b * ct) / (a * ci + b * ct)) ^ 2 +
      (z₂ / z₁) * (ct / ci) * (2 * z₁ * ci / (a * ci + b * ct)) ^ 2 = 1 := by
  have hterm : (z₂ / z₁) * (ct / ci) * (2 * z₁ * ci) ^ 2 = 4 * a * b * ci * ct := by
    have hz : z₂ / z₁ * z₁ = z₂ := div_mul_cancel₀ z₂ hz₁
    have hc : ct / ci * ci = ct := div_mul_cancel₀ ct hci
    linear_combination 4 * z₁ * ci * (ct / ci * ci) * hz + 4 * z₁ * z₂ * ci * hc - 4 * ci * ct * hab
  rw [div_pow, div_pow, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hd), hterm]
  ring

/-- Conservation of electromagnetic energy across a refracting interface: under
`IsSnellRefraction κ x m ν` with $\kappa < 0$, $\kappa \ne -1$, $z_1, z_2 > 0$,
$\langle x, \nu \rangle > 0$, and $A_\parallel^2 + A_\perp^2 > 0$, the reflected and transmitted
flux ratios sum to $1$, and the transmitted normal flux ratio equals
`fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp ⟪x, m⟫_ℝ`. -/
theorem fresnel_energy_conservation {n : ℕ} {κ z₁ z₂ A_par A_perp : ℝ}
    (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    {x m ν : EuclideanSpace ℝ (Fin n)} (hSnell : IsSnellRefraction κ x m ν)
    (hxν : 0 < ⟪x, ν⟫_ℝ) :
    let cos_i := ⟪x, ν⟫_ℝ
    let cos_t := ⟪m, ν⟫_ℝ
    let T_par := 2 * z₁ * cos_i / (z₂ * cos_i + z₁ * cos_t) * A_par
    let T_perp := 2 * z₁ * cos_i / (z₁ * cos_i + z₂ * cos_t) * A_perp
    let R_par := (z₂ * cos_i - z₁ * cos_t) / (z₂ * cos_i + z₁ * cos_t) * A_par
    let R_perp := (z₁ * cos_i - z₂ * cos_t) / (z₁ * cos_i + z₂ * cos_t) * A_perp;
    (R_par ^ 2 + R_perp ^ 2) / (A_par ^ 2 + A_perp ^ 2) +
        (z₂ / z₁) * (cos_t / cos_i) *
          ((T_par ^ 2 + T_perp ^ 2) / (A_par ^ 2 + A_perp ^ 2)) = 1 ∧
      (z₂ / z₁) * (cos_t / cos_i) *
          ((T_par ^ 2 + T_perp ^ 2) / (A_par ^ 2 + A_perp ^ 2)) =
        fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp ⟪x, m⟫_ℝ := by
  intro cos_i cos_t T_par T_perp R_par R_perp
  have hci : 0 < cos_i := hxν
  have hmν : 0 ≤ cos_t := hSnell.inner_refracted_nonneg
  have hd_par : 0 < z₂ * cos_i + z₁ * cos_t :=
    add_pos_of_pos_of_nonneg (mul_pos hz₂ hci) (mul_nonneg hz₁.le hmν)
  have hd_perp : 0 < z₁ * cos_i + z₂ * cos_t :=
    add_pos_of_pos_of_nonneg (mul_pos hz₁ hci) (mul_nonneg hz₂.le hmν)
  have h1 := fresnel_single_pol_identity (mul_comm z₂ z₁) hz₁.ne' hci.ne' hd_par.ne'
  have h2 := fresnel_single_pol_identity rfl hz₁.ne' hci.ne' hd_perp.ne'
  have hsum : (R_par ^ 2 + R_perp ^ 2) / (A_par ^ 2 + A_perp ^ 2) +
      (z₂ / z₁) * (cos_t / cos_i) *
        ((T_par ^ 2 + T_perp ^ 2) / (A_par ^ 2 + A_perp ^ 2)) = 1 := by
    dsimp only [T_par, T_perp, R_par, R_perp]
    rw [← mul_div_assoc, ← add_div, div_eq_one_iff_eq hA.ne']
    linear_combination A_par ^ 2 * h1 + A_perp ^ 2 * h2
  refine ⟨hsum, ?_⟩
  rw [fresnelTransmissionCoeff_def,
    ← fresnel_reflection_energy_eq hκ₀ hκ₁ hSnell z₁ z₂ A_par A_perp]
  dsimp [R_par, R_perp, cos_i, cos_t] at hsum ⊢
  linarith

/-- Concrete normal-incidence counterexample on $S^2$ showing that for $z_1 \ne z_2$, weighting the
squared Fresnel transmission amplitudes by $z_1 / z_2$ instead of $z_2 / z_1$ violates unit energy
conservation. -/
theorem counterexample_fresnel_flux_impedance_ratio :
    ∃ (x m ν : EuclideanSpace ℝ (Fin 3)),
      IsSnellRefraction (-2) x m ν ∧ 0 < ⟪x, ν⟫_ℝ ∧
        let z₁ : ℝ := 1
        let z₂ : ℝ := 2
        let A_par : ℝ := 1
        let A_perp : ℝ := 0
        let cos_i := ⟪x, ν⟫_ℝ
        let cos_t := ⟪m, ν⟫_ℝ
        let T_par := 2 * z₁ * cos_i / (z₂ * cos_i + z₁ * cos_t) * A_par
        let T_perp := 2 * z₁ * cos_i / (z₁ * cos_i + z₂ * cos_t) * A_perp
        let R_par := (z₂ * cos_i - z₁ * cos_t) / (z₂ * cos_i + z₁ * cos_t) * A_par
        let R_perp := (z₁ * cos_i - z₂ * cos_t) / (z₁ * cos_i + z₂ * cos_t) * A_perp;
        (R_par ^ 2 + R_perp ^ 2) / (A_par ^ 2 + A_perp ^ 2) +
          (z₁ / z₂) * (cos_t / cos_i) *
            ((T_par ^ 2 + T_perp ^ 2) / (A_par ^ 2 + A_perp ^ 2)) ≠ 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr he₀_norm
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := inner_self_unit he₀_mem
  refine ⟨e₀, e₀, e₀, ?_, by linarith, ?_⟩
  · rw [isSnellRefraction_def]
    refine ⟨he₀_mem, he₀_mem, he₀_mem, by linarith, by linarith, ?_⟩
    rw [he₀_inner, snellPhi_one_right]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    norm_num
    ring
  · dsimp only
    rw [he₀_inner]
    norm_num

/-! ### Critical case $\kappa = -1$ and dependence on $(x, \nu)$ -/

private lemma fresnelReflectionCoeff_one {κ z₁ z₂ A_par A_perp : ℝ}
    (hκ : κ ≠ 1) (hA : 0 < A_par ^ 2 + A_perp ^ 2) :
    fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 = ((z₂ - z₁) / (z₂ + z₁)) ^ 2 := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ.symm
  rw [fresnelReflectionCoeff_def]
  have hp : (z₂ + κ * z₁ - (z₁ + κ * z₂) * 1) / (z₂ - κ * z₁ + (z₁ - κ * z₂) * 1) =
      (z₂ - z₁) / (z₂ + z₁) := by
    have hnum : z₂ + κ * z₁ - (z₁ + κ * z₂) * 1 = (1 - κ) * (z₂ - z₁) := by ring
    have hden : z₂ - κ * z₁ + (z₁ - κ * z₂) * 1 = (1 - κ) * (z₂ + z₁) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ h1]
  have hq : (z₁ + κ * z₂ - (z₂ + κ * z₁) * 1) / (z₁ - κ * z₂ + (z₂ - κ * z₁) * 1) =
      -(z₂ - z₁) / (z₂ + z₁) := by
    have hnum : z₁ + κ * z₂ - (z₂ + κ * z₁) * 1 = (1 - κ) * -(z₂ - z₁) := by ring
    have hden : z₁ - κ * z₂ + (z₂ - κ * z₁) * 1 = (1 - κ) * (z₂ + z₁) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ h1]
  rw [hp, hq, neg_div, neg_sq, ← mul_add, ← add_div, div_self hA.ne', mul_one]

/-- At the critical refractive index $\kappa = -1$, whenever $A_\parallel^2 + A_\perp^2 > 0$ and
$t \ne -1$, the Fresnel reflection coefficient is constant and equals
$((z_2 - z_1) / (z_2 + z_1))^2$. -/
theorem fresnelReflectionCoeff_neg_one {z₁ z₂ A_par A_perp t : ℝ}
    (hA : 0 < A_par ^ 2 + A_perp ^ 2) (ht : t ≠ -1) :
    fresnelReflectionCoeff (-1) z₁ z₂ A_par A_perp t = ((z₂ - z₁) / (z₂ + z₁)) ^ 2 := by
  have ht1 : 1 + t ≠ 0 := fun h ↦ ht (by linarith)
  rw [fresnelReflectionCoeff_def]
  have hp : (z₂ + -1 * z₁ - (z₁ + -1 * z₂) * t) / (z₂ - -1 * z₁ + (z₁ - -1 * z₂) * t) =
      (z₂ - z₁) / (z₂ + z₁) := by
    have hnum : z₂ + -1 * z₁ - (z₁ + -1 * z₂) * t = (1 + t) * (z₂ - z₁) := by ring
    have hden : z₂ - -1 * z₁ + (z₁ - -1 * z₂) * t = (1 + t) * (z₂ + z₁) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ ht1]
  have hq : (z₁ + -1 * z₂ - (z₂ + -1 * z₁) * t) / (z₁ - -1 * z₂ + (z₂ - -1 * z₁) * t) =
      -(z₂ - z₁) / (z₂ + z₁) := by
    have hnum : z₁ + -1 * z₂ - (z₂ + -1 * z₁) * t = (1 + t) * -(z₂ - z₁) := by ring
    have hden : z₁ - -1 * z₂ + (z₂ - -1 * z₁) * t = (1 + t) * (z₂ + z₁) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ ht1]
  rw [hp, hq, neg_div, neg_sq, ← mul_add, ← add_div, div_self hA.ne', mul_one]

/-- In the impedance-matched critical case $\kappa = -1$ and $z_1 = z_2 = z > 0$, for any unit
directions $x, m \in S^{n-1}$, inner product $t \ne -1$, and $A_\parallel^2 + A_\perp^2 > 0$, the
vector numerators of $R_\parallel$ and $R_\perp$ vanish identically, and the scalar Fresnel
reflection and transmission coefficients equal $0$ and $1$ respectively. -/
theorem fresnel_reflection_zero_of_neg_one_eq_impedance {n : ℕ}
    {x m : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 1) (hm : m ∈ Metric.sphere 0 1)
    (z A_par A_perp t : ℝ) (hz : 0 < z) (ht : t ≠ -1) (hA : 0 < A_par ^ 2 + A_perp ^ 2) :
    ⟪z • x - z • m, x - (-1 : ℝ) • m⟫_ℝ = 0 ∧
      fresnelReflectionCoeff (-1) z z A_par A_perp t = 0 ∧
      fresnelTransmissionCoeff (-1) z z A_par A_perp t = 1 := by
  have hr : fresnelReflectionCoeff (-1) z z A_par A_perp t = 0 := by
    have hdiv : (z - z) / (z + z) = 0 := (div_eq_iff (add_pos hz hz).ne').mpr (by ring)
    rw [fresnelReflectionCoeff_neg_one hA ht, hdiv, zero_pow two_ne_zero]
  refine ⟨?_, hr, ?_⟩
  · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      inner_self_unit hx, inner_self_unit hm, real_inner_comm m x]
    ring
  · rw [fresnelTransmissionCoeff_def, hr, sub_zero]

/-- Concrete counterexample in $\mathbb{R}^2$ refuting the unconditioned Section 6.3 claim
(`Section 6.3`) that $R_\parallel = R_\perp = 0$ and $r_{\mathcal{R}} = 0$ at
$\kappa = -1$ without impedance matching: for $x = m = \nu = e_0$, $z_1 = 1$, $z_2 = 2$, and
$A_\parallel = A_\perp = 1$, both vector numerators of `(4.8)` are nonzero,
$r_{\mathcal{R}} = 1 / 9 > 0$, and $t_{\mathcal{R}} = 8 / 9 < 1$. -/
theorem counterexample_sec6_3_neg_one_reflection :
    ∃ (x m ν : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ A_par A_perp : ℝ),
      x ∈ Metric.sphere 0 1 ∧
        m ∈ Metric.sphere 0 1 ∧
        ν ∈ Metric.sphere 0 1 ∧
        IsSnellRefraction (-1) x m ν ∧
        0 < ⟪x, ν⟫_ℝ ∧
        0 < z₁ ∧
        0 < z₂ ∧
        z₁ ≠ z₂ ∧
        0 < A_par ^ 2 + A_perp ^ 2 ∧
        ⟪z₂ • x - z₁ • m, x - (-1 : ℝ) • m⟫_ℝ ≠ 0 ∧
        ⟪z₁ • x - z₂ • m, x - (-1 : ℝ) • m⟫_ℝ ≠ 0 ∧
        0 < fresnelReflectionCoeff (-1) z₁ z₂ A_par A_perp ⟪x, m⟫_ℝ ∧
        fresnelTransmissionCoeff (-1) z₁ z₂ A_par A_perp ⟪x, m⟫_ℝ < 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ Metric.sphere 0 1 := mem_sphere_zero_iff_norm.mpr he₀_norm
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := inner_self_unit he₀_mem
  have hSnell : IsSnellRefraction (-1) e₀ e₀ e₀ := by
    rw [isSnellRefraction_def]
    refine ⟨he₀_mem, he₀_mem, he₀_mem, by linarith, by linarith, ?_⟩
    rw [he₀_inner, snellPhi_one_right]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    norm_num
    ring
  refine ⟨e₀, e₀, e₀, 1, 2, 1, 1, he₀_mem, he₀_mem, he₀_mem, hSnell, by linarith,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      he₀_inner]
    norm_num
  · simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      he₀_inner]
    norm_num
  · rw [he₀_inner, fresnelReflectionCoeff_neg_one (by norm_num) (by norm_num)]
    norm_num
  · rw [fresnelTransmissionCoeff_def, he₀_inner,
      fresnelReflectionCoeff_neg_one (by norm_num) (by norm_num)]
    norm_num

/-- Under `IsSnellRefraction κ x m ν` with $\kappa \ne 0$, the Fresnel reflection and transmission
coefficients depend only on $(x, \nu)$ via `snellRefractedVector κ x ν`. -/
theorem fresnelReflectionCoeff_snellRefractedVector_eq {n : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    {x m ν : EuclideanSpace ℝ (Fin n)} (hSnell : IsSnellRefraction κ x m ν)
    (z₁ z₂ A_par A_perp : ℝ) :
    fresnelReflectionCoeff κ z₁ z₂ A_par A_perp ⟪x, m⟫_ℝ =
        fresnelReflectionCoeff κ z₁ z₂ A_par A_perp ⟪x, snellRefractedVector κ x ν⟫_ℝ ∧
      fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp ⟪x, m⟫_ℝ =
        fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp ⟪x, snellRefractedVector κ x ν⟫_ℝ := by
  have hm : m = snellRefractedVector κ x ν := by
    rw [snellRefractedVector_def]
    exact hSnell.refracted_eq hκ
  rw [hm]
  exact ⟨rfl, rfl⟩

/-- The refracted vector map $(x, \nu) \mapsto \mathrm{snellRefractedVector}\;\kappa\;x\;\nu$ is
jointly continuous on $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem continuous_snellRefractedVector {n : ℕ} (κ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      snellRefractedVector κ p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      snellRefractedVector κ p.1 p.2) =
      fun p ↦ κ⁻¹ • (p.1 - snellPhi κ ⟪p.1, p.2⟫_ℝ • p.2) := by
    ext p; rw [snellRefractedVector_def]
  rw [heq]
  have hinner : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ⟪p.1, p.2⟫_ℝ) := continuous_fst.inner continuous_snd
  exact (continuous_fst.sub
    (((continuous_snellPhi κ).comp hinner).smul continuous_snd)).const_smul κ⁻¹

/-- The scalar Fresnel reflection coefficient is continuous at every $t \in \mathbb{R}$ where both
polarization denominators are nonzero. -/
theorem continuousAt_fresnelReflectionCoeff {κ z₁ z₂ A_par A_perp t : ℝ}
    (hd₁ : z₂ - κ * z₁ + (z₁ - κ * z₂) * t ≠ 0)
    (hd₂ : z₁ - κ * z₂ + (z₂ - κ * z₁) * t ≠ 0) :
    ContinuousAt (fresnelReflectionCoeff κ z₁ z₂ A_par A_perp) t := by
  have heq : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp =
      fun s ↦
        ((z₂ + κ * z₁ - (z₁ + κ * z₂) * s) / (z₂ - κ * z₁ + (z₁ - κ * z₂) * s)) ^ 2 *
            (A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2)) +
          ((z₁ + κ * z₂ - (z₂ + κ * z₁) * s) / (z₁ - κ * z₂ + (z₂ - κ * z₁) * s)) ^ 2 *
            (A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2)) := by
    ext s; exact fresnelReflectionCoeff_def κ z₁ z₂ A_par A_perp s
  rw [heq]
  fun_prop (disch := assumption)

/-- Considered as functions of $(x, \nu) \in \mathbb{R}^n \times \mathbb{R}^n$ via Snell's law, both
the Fresnel reflection and transmission coefficients are jointly continuous at $(x, \nu)$ whenever
the two polarization denominators at $t = \langle x, \mathrm{snellRefractedVector}\;\kappa\;x\;\nu
\rangle$ are nonzero. -/
theorem continuousAt_fresnelReflectionCoeff_snellRefractedVector {n : ℕ}
    {κ z₁ z₂ A_par A_perp : ℝ} {x ν : EuclideanSpace ℝ (Fin n)}
    (hd₁ : z₂ - κ * z₁ + (z₁ - κ * z₂) * ⟪x, snellRefractedVector κ x ν⟫_ℝ ≠ 0)
    (hd₂ : z₁ - κ * z₂ + (z₂ - κ * z₁) * ⟪x, snellRefractedVector κ x ν⟫_ℝ ≠ 0) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fresnelReflectionCoeff κ z₁ z₂ A_par A_perp ⟪p.1, snellRefractedVector κ p.1 p.2⟫_ℝ)
        (x, ν) ∧
      ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp ⟪p.1, snellRefractedVector κ p.1 p.2⟫_ℝ)
        (x, ν) := by
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ ⟪p.1, snellRefractedVector κ p.1 p.2⟫_ℝ
  have hg : Continuous g := continuous_fst.inner (continuous_snellRefractedVector κ)
  have hr : ContinuousAt ((fresnelReflectionCoeff κ z₁ z₂ A_par A_perp) ∘ g) (x, ν) :=
    ContinuousAt.comp (continuousAt_fresnelReflectionCoeff hd₁ hd₂) hg.continuousAt
  refine ⟨hr, ?_⟩
  have htrans : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp (g p)) =
      fun p ↦ 1 - fresnelReflectionCoeff κ z₁ z₂ A_par A_perp (g p) := by
    ext p; exact fresnelTransmissionCoeff_def κ z₁ z₂ A_par A_perp (g p)
  rw [show (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp ⟪p.1, snellRefractedVector κ p.1 p.2⟫_ℝ) =
      (fun p ↦ fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp (g p)) from rfl, htrans]
  exact continuousAt_const.sub hr

/-! ### Section 4.2: Scalar Fresnel functions, derivatives, monotonicity, and bounds -/

/-- Whenever $z_1 \ne 0$, `fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t` equals the normalized
scalar Fresnel function `fresnelPsi` with impedance ratio $\sigma = z_2 / z_1$ and polarization
weights $\alpha = A_\parallel^2 / (A_\parallel^2 + A_\perp^2)$,
$\beta = A_\perp^2 / (A_\parallel^2 + A_\perp^2)$. -/
theorem fresnelReflectionCoeff_eq_fresnelPsi {κ z₁ z₂ A_par A_perp : ℝ} (hz₁ : z₁ ≠ 0) (t : ℝ) :
    fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t =
      fresnelPsi κ (z₂ / z₁) (A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2))
        (A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2)) t := by
  rw [fresnelReflectionCoeff_def, fresnelPsi_def, fresnelP_def, fresnelQ_def]
  have hz : z₁ * (z₂ / z₁) = z₂ := mul_div_cancel₀ z₂ hz₁
  have hp_num : z₂ + κ * z₁ - (z₁ + κ * z₂) * t =
      z₁ * (z₂ / z₁ + κ - (1 + κ * (z₂ / z₁)) * t) := by linear_combination (1 - κ * t) * hz.symm
  have hp_den : z₂ - κ * z₁ + (z₁ - κ * z₂) * t =
      z₁ * (z₂ / z₁ - κ + (1 - κ * (z₂ / z₁)) * t) := by linear_combination (1 - κ * t) * hz.symm
  have hq_num : z₁ + κ * z₂ - (z₂ + κ * z₁) * t =
      z₁ * (1 + κ * (z₂ / z₁) - (z₂ / z₁ + κ) * t) := by linear_combination (κ - t) * hz.symm
  have hq_den : z₁ - κ * z₂ + (z₂ - κ * z₁) * t =
      z₁ * (1 - κ * (z₂ / z₁) + (z₂ / z₁ - κ) * t) := by linear_combination (-κ + t) * hz.symm
  rw [hp_num, hp_den, hq_num, hq_den, mul_div_mul_left _ _ hz₁, mul_div_mul_left _ _ hz₁]

private lemma inv_sub_self_eq {κ : ℝ} (hκ : κ ≠ 0) : κ⁻¹ - κ = (1 - κ ^ 2) * κ⁻¹ := by
  linear_combination κ * mul_inv_cancel₀ hκ

/-- Strict positivity of the denominator of `fresnelP κ σ` on $[\kappa^{-1}, 1]$ when $\sigma > 0$
and $\kappa < -1$. -/
theorem fresnelP_denom_pos_of_lt_neg_one {κ σ t : ℝ} (hσ : 0 < σ) (hκ : κ < -1)
    (ht : t ∈ Set.Icc κ⁻¹ 1) :
    0 < σ - κ + (1 - κ * σ) * t := by
  have hκ0 : κ < 0 := by linarith
  have hbase : 0 < (1 - κ ^ 2) * κ⁻¹ :=
    mul_pos_of_neg_of_neg (by nlinarith) (inv_lt_zero.mpr hκ0)
  have hslope : 0 ≤ (1 - κ * σ) * (t - κ⁻¹) := mul_nonneg (by nlinarith) (sub_nonneg.mpr ht.1)
  have hdecomp : σ - κ + (1 - κ * σ) * t = (κ⁻¹ - κ) + (1 - κ * σ) * (t - κ⁻¹) := by
    linear_combination -σ * mul_inv_cancel₀ hκ0.ne
  rw [hdecomp, inv_sub_self_eq hκ0.ne]
  linarith

/-- Strict positivity of the denominator of `fresnelQ κ σ` on $[\kappa^{-1}, 1]$ when $\sigma > 0$
and $\kappa < -1$. -/
theorem fresnelQ_denom_pos_of_lt_neg_one {κ σ t : ℝ} (hσ : 0 < σ) (hκ : κ < -1)
    (ht : t ∈ Set.Icc κ⁻¹ 1) :
    0 < 1 - κ * σ + (σ - κ) * t := by
  have hκ0 : κ < 0 := by linarith
  have hbase : 0 < σ * ((1 - κ ^ 2) * κ⁻¹) :=
    mul_pos hσ (mul_pos_of_neg_of_neg (by nlinarith) (inv_lt_zero.mpr hκ0))
  have hslope : 0 ≤ (σ - κ) * (t - κ⁻¹) := mul_nonneg (by linarith) (sub_nonneg.mpr ht.1)
  have hdecomp : 1 - κ * σ + (σ - κ) * t = σ * (κ⁻¹ - κ) + (σ - κ) * (t - κ⁻¹) := by
    linear_combination -mul_inv_cancel₀ hκ0.ne
  rw [hdecomp, inv_sub_self_eq hκ0.ne]
  linarith

/-- Strict positivity of the denominator of `fresnelP κ σ` on $[\kappa, 1]$ when $\sigma > 0$ and
$-1 < \kappa < 0$. -/
theorem fresnelP_denom_pos_of_gt_neg_one {κ σ t : ℝ} (hσ : 0 < σ) (hκ₁ : -1 < κ) (hκ₀ : κ < 0)
    (ht : t ∈ Set.Icc κ 1) :
    0 < σ - κ + (1 - κ * σ) * t := by
  have hbase : 0 < σ * (1 - κ ^ 2) := mul_pos hσ (by nlinarith)
  have hslope : 0 ≤ (1 - κ * σ) * (t - κ) := mul_nonneg (by nlinarith) (sub_nonneg.mpr ht.1)
  have hdecomp : σ - κ + (1 - κ * σ) * t = σ * (1 - κ ^ 2) + (1 - κ * σ) * (t - κ) := by ring
  linarith

/-- Strict positivity of the denominator of `fresnelQ κ σ` on $[\kappa, 1]$ when $\sigma > 0$ and
$-1 < \kappa < 0$. -/
theorem fresnelQ_denom_pos_of_gt_neg_one {κ σ t : ℝ} (hσ : 0 < σ) (hκ₁ : -1 < κ) (hκ₀ : κ < 0)
    (ht : t ∈ Set.Icc κ 1) :
    0 < 1 - κ * σ + (σ - κ) * t := by
  have hbase : 0 < 1 - κ ^ 2 := by nlinarith
  have hslope : 0 ≤ (σ - κ) * (t - κ) := mul_nonneg (by linarith) (sub_nonneg.mpr ht.1)
  have hdecomp : 1 - κ * σ + (σ - κ) * t = (1 - κ ^ 2) + (σ - κ) * (t - κ) := by ring
  linarith

private lemma hasDerivAt_affine (a b t : ℝ) : HasDerivAt (fun s ↦ a + b * s) b t := by
  have h := (hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)
  rw [zero_add, mul_one] at h
  exact h

/-- Derivative of `fresnelP κ σ` at any $t \in \mathbb{R}$ where its denominator is nonzero:
$p_{\kappa,\sigma}'(t) =
  \frac{2 \sigma (\kappa^2 - 1)}{(\sigma - \kappa + (1 - \kappa \sigma) t)^2}$. -/
theorem hasDerivAt_fresnelP {κ σ t : ℝ} (hd : σ - κ + (1 - κ * σ) * t ≠ 0) :
    HasDerivAt (fresnelP κ σ) (2 * σ * (κ ^ 2 - 1) / (σ - κ + (1 - κ * σ) * t) ^ 2) t := by
  have hfn : fresnelP κ σ =
      fun s ↦ ((σ + κ) + -(1 + κ * σ) * s) / ((σ - κ) + (1 - κ * σ) * s) := by
    ext s; rw [fresnelP_def]; ring
  rw [hfn]
  have hdiv := (hasDerivAt_affine (σ + κ) (-(1 + κ * σ)) t).div
    (hasDerivAt_affine (σ - κ) (1 - κ * σ) t) hd
  convert hdiv using 1
  congr 1; ring

/-- Derivative of `fresnelQ κ σ` at any $t \in \mathbb{R}$ where its denominator is nonzero:
$q_{\kappa,\sigma}'(t) =
  \frac{2 \sigma (\kappa^2 - 1)}{(1 - \kappa \sigma + (\sigma - \kappa) t)^2}$. -/
theorem hasDerivAt_fresnelQ {κ σ t : ℝ} (hd : 1 - κ * σ + (σ - κ) * t ≠ 0) :
    HasDerivAt (fresnelQ κ σ) (2 * σ * (κ ^ 2 - 1) / (1 - κ * σ + (σ - κ) * t) ^ 2) t := by
  have hfn : fresnelQ κ σ =
      fun s ↦ ((1 + κ * σ) + -(σ + κ) * s) / ((1 - κ * σ) + (σ - κ) * s) := by
    ext s; rw [fresnelQ_def]; ring
  rw [hfn]
  have hdiv := (hasDerivAt_affine (1 + κ * σ) (-(σ + κ)) t).div
    (hasDerivAt_affine (1 - κ * σ) (σ - κ) t) hd
  convert hdiv using 1
  congr 1; ring

private lemma fresnelP_sub_fresnelP {κ σ x y : ℝ}
    (hx : σ - κ + (1 - κ * σ) * x ≠ 0) (hy : σ - κ + (1 - κ * σ) * y ≠ 0) :
    fresnelP κ σ y - fresnelP κ σ x =
      2 * σ * (κ ^ 2 - 1) * (y - x) /
        ((σ - κ + (1 - κ * σ) * y) * (σ - κ + (1 - κ * σ) * x)) := by
  rw [fresnelP_def, fresnelP_def, div_sub_div _ _ hy hx]
  congr 1; ring

private lemma fresnelQ_sub_fresnelQ {κ σ x y : ℝ}
    (hx : 1 - κ * σ + (σ - κ) * x ≠ 0) (hy : 1 - κ * σ + (σ - κ) * y ≠ 0) :
    fresnelQ κ σ y - fresnelQ κ σ x =
      2 * σ * (κ ^ 2 - 1) * (y - x) /
        ((1 - κ * σ + (σ - κ) * y) * (1 - κ * σ + (σ - κ) * x)) := by
  rw [fresnelQ_def, fresnelQ_def, div_sub_div _ _ hy hx]
  congr 1; ring

/-- For $\sigma > 0$ and $\kappa < -1$, `fresnelP κ σ` is strictly increasing on $[\kappa^{-1}, 1]$.
-/
theorem strictMonoOn_fresnelP_of_lt_neg_one {κ σ : ℝ} (hσ : 0 < σ) (hκ : κ < -1) :
    StrictMonoOn (fresnelP κ σ) (Set.Icc κ⁻¹ 1) := by
  intro x hx y hy hxy
  have hdx := fresnelP_denom_pos_of_lt_neg_one hσ hκ hx
  have hdy := fresnelP_denom_pos_of_lt_neg_one hσ hκ hy
  rw [← sub_pos, fresnelP_sub_fresnelP hdx.ne' hdy.ne']
  exact div_pos (mul_pos (mul_pos (by linarith) (by nlinarith)) (sub_pos.mpr hxy)) (mul_pos hdy hdx)

/-- For $\sigma > 0$ and $\kappa < -1$, `fresnelQ κ σ` is strictly increasing on $[\kappa^{-1}, 1]$.
-/
theorem strictMonoOn_fresnelQ_of_lt_neg_one {κ σ : ℝ} (hσ : 0 < σ) (hκ : κ < -1) :
    StrictMonoOn (fresnelQ κ σ) (Set.Icc κ⁻¹ 1) := by
  intro x hx y hy hxy
  have hdx := fresnelQ_denom_pos_of_lt_neg_one hσ hκ hx
  have hdy := fresnelQ_denom_pos_of_lt_neg_one hσ hκ hy
  rw [← sub_pos, fresnelQ_sub_fresnelQ hdx.ne' hdy.ne']
  exact div_pos (mul_pos (mul_pos (by linarith) (by nlinarith)) (sub_pos.mpr hxy)) (mul_pos hdy hdx)

/-- For $\sigma > 0$ and $-1 < \kappa < 0$, `fresnelP κ σ` is strictly decreasing on $[\kappa, 1]$.
-/
theorem strictAntiOn_fresnelP_of_gt_neg_one {κ σ : ℝ} (hσ : 0 < σ) (hκ₁ : -1 < κ) (hκ₀ : κ < 0) :
    StrictAntiOn (fresnelP κ σ) (Set.Icc κ 1) := by
  intro x hx y hy hxy
  have hdx := fresnelP_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ hx
  have hdy := fresnelP_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ hy
  have hneg : fresnelP κ σ y - fresnelP κ σ x < 0 := by
    rw [fresnelP_sub_fresnelP hdx.ne' hdy.ne']
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by nlinarith)) (sub_pos.mpr hxy))
      (mul_pos hdy hdx)
  linarith

/-- For $\sigma > 0$ and $-1 < \kappa < 0$, `fresnelQ κ σ` is strictly decreasing on $[\kappa, 1]$.
-/
theorem strictAntiOn_fresnelQ_of_gt_neg_one {κ σ : ℝ} (hσ : 0 < σ) (hκ₁ : -1 < κ) (hκ₀ : κ < 0) :
    StrictAntiOn (fresnelQ κ σ) (Set.Icc κ 1) := by
  intro x hx y hy hxy
  have hdx := fresnelQ_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ hx
  have hdy := fresnelQ_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ hy
  have hneg : fresnelQ κ σ y - fresnelQ κ σ x < 0 := by
    rw [fresnelQ_sub_fresnelQ hdx.ne' hdy.ne']
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by nlinarith)) (sub_pos.mpr hxy))
      (mul_pos hdy hdx)
  linarith

private lemma fresnel_denoms_pos_of_pq {κ z₁ z₂ t : ℝ} (hz₁ : 0 < z₁)
    (hp : 0 < z₂ / z₁ - κ + (1 - κ * (z₂ / z₁)) * t)
    (hq : 0 < 1 - κ * (z₂ / z₁) + (z₂ / z₁ - κ) * t) :
    0 < z₂ - κ * z₁ + (z₁ - κ * z₂) * t ∧ 0 < z₁ - κ * z₂ + (z₂ - κ * z₁) * t := by
  have hz : z₁ * (z₂ / z₁) = z₂ := mul_div_cancel₀ z₂ hz₁.ne'
  have heq₁ : z₂ - κ * z₁ + (z₁ - κ * z₂) * t =
      z₁ * (z₂ / z₁ - κ + (1 - κ * (z₂ / z₁)) * t) := by linear_combination (1 - κ * t) * hz.symm
  have heq₂ : z₁ - κ * z₂ + (z₂ - κ * z₁) * t =
      z₁ * (1 - κ * (z₂ / z₁) + (z₂ / z₁ - κ) * t) := by linear_combination (-κ + t) * hz.symm
  exact ⟨heq₁ ▸ mul_pos hz₁ hp, heq₂ ▸ mul_pos hz₁ hq⟩

/-- Continuity of `fresnelReflectionCoeff` on $[\kappa^{-1}, 1]$ when $\kappa < -1$ and
$z_1, z_2 > 0$. -/
theorem continuousOn_fresnelReflectionCoeff_of_lt_neg_one {κ z₁ z₂ A_par A_perp : ℝ}
    (hκ : κ < -1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ContinuousOn (fresnelReflectionCoeff κ z₁ z₂ A_par A_perp) (Set.Icc κ⁻¹ 1) := by
  intro t ht
  obtain ⟨hd₁, hd₂⟩ := fresnel_denoms_pos_of_pq hz₁
    (fresnelP_denom_pos_of_lt_neg_one (div_pos hz₂ hz₁) hκ ht)
    (fresnelQ_denom_pos_of_lt_neg_one (div_pos hz₂ hz₁) hκ ht)
  exact (continuousAt_fresnelReflectionCoeff hd₁.ne' hd₂.ne').continuousWithinAt

/-- Continuity of `fresnelReflectionCoeff` on $[\kappa, 1]$ when $-1 < \kappa < 0$ and
$z_1, z_2 > 0$. -/
theorem continuousOn_fresnelReflectionCoeff_of_gt_neg_one {κ z₁ z₂ A_par A_perp : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ContinuousOn (fresnelReflectionCoeff κ z₁ z₂ A_par A_perp) (Set.Icc κ 1) := by
  intro t ht
  obtain ⟨hd₁, hd₂⟩ := fresnel_denoms_pos_of_pq hz₁
    (fresnelP_denom_pos_of_gt_neg_one (div_pos hz₂ hz₁) hκ₁ hκ₀ ht)
    (fresnelQ_denom_pos_of_gt_neg_one (div_pos hz₂ hz₁) hκ₁ hκ₀ ht)
  exact (continuousAt_fresnelReflectionCoeff hd₁.ne' hd₂.ne').continuousWithinAt

/-! ### Endpoint evaluations, uniform Fresnel bounds, and sharpness counterexamples -/

private lemma fresnelP_one {κ σ : ℝ} (hκ : κ ≠ 1) : fresnelP κ σ 1 = (σ - 1) / (σ + 1) := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ.symm
  rw [fresnelP_def]
  have hnum : σ + κ - (1 + κ * σ) * 1 = (1 - κ) * (σ - 1) := by ring
  have hden : σ - κ + (1 - κ * σ) * 1 = (1 - κ) * (σ + 1) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ h1]

private lemma fresnelQ_one {κ σ : ℝ} (hκ : κ ≠ 1) : fresnelQ κ σ 1 = -(σ - 1) / (σ + 1) := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ.symm
  rw [fresnelQ_def]
  have hnum : 1 + κ * σ - (σ + κ) * 1 = (1 - κ) * -(σ - 1) := by ring
  have hden : 1 - κ * σ + (σ - κ) * 1 = (1 - κ) * (σ + 1) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ h1]

private lemma fresnelP_inv_kappa {κ σ : ℝ} (hκ : κ < -1) : fresnelP κ σ κ⁻¹ = -1 := by
  have hκ0 : κ < 0 := by linarith
  have hpos : 0 < κ⁻¹ - κ := by
    rw [inv_sub_self_eq hκ0.ne]
    exact mul_pos_of_neg_of_neg (by nlinarith) (inv_lt_zero.mpr hκ0)
  rw [fresnelP_def]
  have hnum : σ + κ - (1 + κ * σ) * κ⁻¹ = -(κ⁻¹ - κ) := by
    linear_combination -σ * mul_inv_cancel₀ hκ0.ne
  have hden : σ - κ + (1 - κ * σ) * κ⁻¹ = κ⁻¹ - κ := by
    linear_combination -σ * mul_inv_cancel₀ hκ0.ne
  rw [hnum, hden, neg_div, div_self hpos.ne']

private lemma fresnelQ_inv_kappa {κ σ : ℝ} (hσ : 0 < σ) (hκ : κ < -1) :
    fresnelQ κ σ κ⁻¹ = -1 := by
  have hκ0 : κ < 0 := by linarith
  have hpos : 0 < σ * (κ⁻¹ - κ) := by
    rw [inv_sub_self_eq hκ0.ne]
    exact mul_pos hσ (mul_pos_of_neg_of_neg (by nlinarith) (inv_lt_zero.mpr hκ0))
  rw [fresnelQ_def]
  have hnum : 1 + κ * σ - (σ + κ) * κ⁻¹ = -(σ * (κ⁻¹ - κ)) := by
    linear_combination -mul_inv_cancel₀ hκ0.ne
  have hden : 1 - κ * σ + (σ - κ) * κ⁻¹ = σ * (κ⁻¹ - κ) := by
    linear_combination -mul_inv_cancel₀ hκ0.ne
  rw [hnum, hden, neg_div, div_self hpos.ne']

private lemma fresnelP_kappa {κ σ : ℝ} (hσ : 0 < σ) (hκ₁ : -1 < κ) (hκ₀ : κ < 0) :
    fresnelP κ σ κ = 1 := by
  have hpos : 0 < σ * (1 - κ ^ 2) := mul_pos hσ (by nlinarith)
  rw [fresnelP_def]
  have hnum : σ + κ - (1 + κ * σ) * κ = σ * (1 - κ ^ 2) := by ring
  have hden : σ - κ + (1 - κ * σ) * κ = σ * (1 - κ ^ 2) := by ring
  rw [hnum, hden, div_self hpos.ne']

private lemma fresnelQ_kappa {κ σ : ℝ} (hκ₁ : -1 < κ) (hκ₀ : κ < 0) : fresnelQ κ σ κ = 1 := by
  have hpos : 0 < 1 - κ ^ 2 := by nlinarith
  rw [fresnelQ_def]
  have hnum : 1 + κ * σ - (σ + κ) * κ = 1 - κ ^ 2 := by ring
  have hden : 1 - κ * σ + (σ - κ) * κ = 1 - κ ^ 2 := by ring
  rw [hnum, hden, div_self hpos.ne']

private lemma sq_sub_one_div_add_one_lt_one {σ : ℝ} (hσ : 0 < σ) :
    ((σ - 1) / (σ + 1)) ^ 2 < 1 := by
  have hpos : 0 < σ + 1 := by linarith
  rw [div_pow, div_lt_one (sq_pos_of_pos hpos)]; nlinarith

private lemma sq_le_max_sq_of_mem_Icc {a b x : ℝ} (hx : a ≤ x ∧ x ≤ b) :
    x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  rcases le_or_gt 0 x with hx0 | hx0
  · exact le_trans (by nlinarith [hx.2]) (le_max_right _ _)
  · exact le_trans (by nlinarith [hx.1]) (le_max_left _ _)

private lemma convex_comb_lt_one {m₁ m₂ α β : ℝ} (hm₁ : m₁ < 1) (hm₂ : m₂ < 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) : m₁ * α + m₂ * β < 1 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hβ1 : β = 1 := by linarith
    rw [hβ1]; linarith
  · have h1 : m₁ * α < 1 * α := mul_lt_mul_of_pos_right hm₁ hα_pos
    have h2 : m₂ * β ≤ 1 * β := mul_le_mul_of_nonneg_right hm₂.le hβ
    linarith

/-- Uniform Fresnel reflection and transmission bounds for $\kappa < -1$: for $z_1, z_2 > 0$,
$A_\parallel^2 + A_\perp^2 > 0$, and $\varepsilon > 0$ with $\kappa^{-1} + \varepsilon \le 1$, the
explicit constant $C_\varepsilon = \mathrm{fresnelUpperBound}\;\kappa\;z_1\;z_2\;A_\parallel\;
A_\perp\;(\kappa^{-1} + \varepsilon)$ satisfies $0 \le C_\varepsilon < 1$, and for all
$t \in [\kappa^{-1} + \varepsilon, 1]$, $0 \le r(t) \le C_\varepsilon$ and
$1 - C_\varepsilon \le t(t) \le 1$. -/
theorem fresnelUpperBound_lt_one_of_lt_neg_one {κ z₁ z₂ A_par A_perp ε : ℝ}
    (hκ : κ < -1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (hε : 0 < ε) (hε₁ : κ⁻¹ + ε ≤ 1) :
    let C_ε := fresnelUpperBound κ z₁ z₂ A_par A_perp (κ⁻¹ + ε);
    0 ≤ C_ε ∧ C_ε < 1 ∧
      ∀ t ∈ Set.Icc (κ⁻¹ + ε) 1,
        0 ≤ fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t ∧
          fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t ≤ C_ε ∧
          1 - C_ε ≤ fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t ∧
          fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t ≤ 1 := by
  intro C_ε
  set σ := z₂ / z₁
  set t₀ := κ⁻¹ + ε
  set α := A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2)
  set β := A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2)
  have hσ : 0 < σ := div_pos hz₂ hz₁
  have hα : 0 ≤ α := div_nonneg (sq_nonneg A_par) hA.le
  have hβ : 0 ≤ β := div_nonneg (sq_nonneg A_perp) hA.le
  have hαβ : α + β = 1 := by dsimp [α, β]; rw [← add_div, div_self hA.ne']
  have hinv_le : κ⁻¹ ≤ 1 := by linarith
  have ht₀_mem : t₀ ∈ Set.Icc κ⁻¹ 1 := ⟨by dsimp [t₀]; linarith, hε₁⟩
  have hp_mono := strictMonoOn_fresnelP_of_lt_neg_one hσ hκ
  have hq_mono := strictMonoOn_fresnelQ_of_lt_neg_one hσ hκ
  have hp1_sq : fresnelP κ σ 1 ^ 2 < 1 := by
    rw [fresnelP_one (by linarith)]; exact sq_sub_one_div_add_one_lt_one hσ
  have hq1_sq : fresnelQ κ σ 1 ^ 2 < 1 := by
    rw [fresnelQ_one (by linarith), neg_div, neg_sq]; exact sq_sub_one_div_add_one_lt_one hσ
  have hp0_gt : -1 < fresnelP κ σ t₀ := by
    rw [← fresnelP_inv_kappa (σ := σ) hκ]
    exact hp_mono ⟨le_rfl, hinv_le⟩ ht₀_mem (by dsimp [t₀]; linarith)
  have hp0_le : fresnelP κ σ t₀ ≤ fresnelP κ σ 1 :=
    hp_mono.monotoneOn ht₀_mem ⟨hinv_le, le_rfl⟩ hε₁
  have hq0_gt : -1 < fresnelQ κ σ t₀ := by
    rw [← fresnelQ_inv_kappa hσ hκ]
    exact hq_mono ⟨le_rfl, hinv_le⟩ ht₀_mem (by dsimp [t₀]; linarith)
  have hq0_le : fresnelQ κ σ t₀ ≤ fresnelQ κ σ 1 :=
    hq_mono.monotoneOn ht₀_mem ⟨hinv_le, le_rfl⟩ hε₁
  have hp1_lt : fresnelP κ σ 1 < 1 := by nlinarith [hp1_sq]
  have hq1_lt : fresnelQ κ σ 1 < 1 := by nlinarith [hq1_sq]
  have hC_def : C_ε = max (fresnelP κ σ t₀ ^ 2) (fresnelP κ σ 1 ^ 2) * α +
      max (fresnelQ κ σ t₀ ^ 2) (fresnelQ κ σ 1 ^ 2) * β :=
    fresnelUpperBound_def κ z₁ z₂ A_par A_perp t₀
  have hC_nonneg : 0 ≤ C_ε := by
    rw [hC_def]
    have hp_nn : 0 ≤ max (fresnelP κ σ t₀ ^ 2) (fresnelP κ σ 1 ^ 2) :=
      le_trans (sq_nonneg _) (le_max_left _ _)
    have hq_nn : 0 ≤ max (fresnelQ κ σ t₀ ^ 2) (fresnelQ κ σ 1 ^ 2) :=
      le_trans (sq_nonneg _) (le_max_left _ _)
    positivity
  have hC_lt_one : C_ε < 1 := by
    rw [hC_def]
    exact convex_comb_lt_one (max_lt (by nlinarith) hp1_sq) (max_lt (by nlinarith) hq1_sq) hα hβ hαβ
  refine ⟨hC_nonneg, hC_lt_one, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Set.Icc κ⁻¹ 1 := ⟨by linarith [ht.1], ht.2⟩
  have hr_eq : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t =
      fresnelP κ σ t ^ 2 * α + fresnelQ κ σ t ^ 2 * β := by
    rw [fresnelReflectionCoeff_eq_fresnelPsi hz₁.ne' t, fresnelPsi_def]
  have hr_nonneg : 0 ≤ fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t := by rw [hr_eq]; positivity
  have hp_sq_le := sq_le_max_sq_of_mem_Icc ⟨hp_mono.monotoneOn ht₀_mem ht_mem ht.1,
    hp_mono.monotoneOn ht_mem ⟨hinv_le, le_rfl⟩ ht.2⟩
  have hq_sq_le := sq_le_max_sq_of_mem_Icc ⟨hq_mono.monotoneOn ht₀_mem ht_mem ht.1,
    hq_mono.monotoneOn ht_mem ⟨hinv_le, le_rfl⟩ ht.2⟩
  have hr_le : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t ≤ C_ε := by
    rw [hr_eq, hC_def]
    exact add_le_add (mul_le_mul_of_nonneg_right hp_sq_le hα)
      (mul_le_mul_of_nonneg_right hq_sq_le hβ)
  rw [fresnelTransmissionCoeff_def]
  exact ⟨hr_nonneg, hr_le, by linarith, by linarith⟩

/-- Uniform Fresnel reflection and transmission bounds for $-1 < \kappa < 0$: for $z_1, z_2 > 0$,
$A_\parallel^2 + A_\perp^2 > 0$, and $\varepsilon > 0$ with $\kappa + \varepsilon \le 1$, the
explicit constant $C_\varepsilon = \mathrm{fresnelUpperBound}\;\kappa\;z_1\;z_2\;A_\parallel\;
A_\perp\;(\kappa + \varepsilon)$ satisfies $0 \le C_\varepsilon < 1$, and for all
$t \in [\kappa + \varepsilon, 1]$, $0 \le r(t) \le C_\varepsilon$ and
$1 - C_\varepsilon \le t(t) \le 1$. -/
theorem fresnelUpperBound_lt_one_of_gt_neg_one {κ z₁ z₂ A_par A_perp ε : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hA : 0 < A_par ^ 2 + A_perp ^ 2) (hε : 0 < ε) (hε₁ : κ + ε ≤ 1) :
    let C_ε := fresnelUpperBound κ z₁ z₂ A_par A_perp (κ + ε);
    0 ≤ C_ε ∧ C_ε < 1 ∧
      ∀ t ∈ Set.Icc (κ + ε) 1,
        0 ≤ fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t ∧
          fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t ≤ C_ε ∧
          1 - C_ε ≤ fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t ∧
          fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t ≤ 1 := by
  intro C_ε
  set σ := z₂ / z₁
  set t₀ := κ + ε
  set α := A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2)
  set β := A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2)
  have hσ : 0 < σ := div_pos hz₂ hz₁
  have hα : 0 ≤ α := div_nonneg (sq_nonneg A_par) hA.le
  have hβ : 0 ≤ β := div_nonneg (sq_nonneg A_perp) hA.le
  have hαβ : α + β = 1 := by dsimp [α, β]; rw [← add_div, div_self hA.ne']
  have hκ_le : κ ≤ 1 := by linarith
  have ht₀_mem : t₀ ∈ Set.Icc κ 1 := ⟨by dsimp [t₀]; linarith, hε₁⟩
  have hp_anti := strictAntiOn_fresnelP_of_gt_neg_one hσ hκ₁ hκ₀
  have hq_anti := strictAntiOn_fresnelQ_of_gt_neg_one hσ hκ₁ hκ₀
  have hp1_sq : fresnelP κ σ 1 ^ 2 < 1 := by
    rw [fresnelP_one (by linarith)]; exact sq_sub_one_div_add_one_lt_one hσ
  have hq1_sq : fresnelQ κ σ 1 ^ 2 < 1 := by
    rw [fresnelQ_one (by linarith), neg_div, neg_sq]; exact sq_sub_one_div_add_one_lt_one hσ
  have hp0_lt : fresnelP κ σ t₀ < 1 := by
    rw [← fresnelP_kappa hσ hκ₁ hκ₀]
    exact hp_anti ⟨le_rfl, hκ_le⟩ ht₀_mem (by dsimp [t₀]; linarith)
  have hp1_le : fresnelP κ σ 1 ≤ fresnelP κ σ t₀ :=
    hp_anti.antitoneOn ht₀_mem ⟨hκ_le, le_rfl⟩ hε₁
  have hq0_lt : fresnelQ κ σ t₀ < 1 := by
    rw [← fresnelQ_kappa (σ := σ) hκ₁ hκ₀]
    exact hq_anti ⟨le_rfl, hκ_le⟩ ht₀_mem (by dsimp [t₀]; linarith)
  have hq1_le : fresnelQ κ σ 1 ≤ fresnelQ κ σ t₀ :=
    hq_anti.antitoneOn ht₀_mem ⟨hκ_le, le_rfl⟩ hε₁
  have hp1_gt : -1 < fresnelP κ σ 1 := by nlinarith [hp1_sq]
  have hq1_gt : -1 < fresnelQ κ σ 1 := by nlinarith [hq1_sq]
  have hC_def : C_ε = max (fresnelP κ σ t₀ ^ 2) (fresnelP κ σ 1 ^ 2) * α +
      max (fresnelQ κ σ t₀ ^ 2) (fresnelQ κ σ 1 ^ 2) * β :=
    fresnelUpperBound_def κ z₁ z₂ A_par A_perp t₀
  have hC_nonneg : 0 ≤ C_ε := by
    rw [hC_def]
    have hp_nn : 0 ≤ max (fresnelP κ σ t₀ ^ 2) (fresnelP κ σ 1 ^ 2) :=
      le_trans (sq_nonneg _) (le_max_left _ _)
    have hq_nn : 0 ≤ max (fresnelQ κ σ t₀ ^ 2) (fresnelQ κ σ 1 ^ 2) :=
      le_trans (sq_nonneg _) (le_max_left _ _)
    positivity
  have hC_lt_one : C_ε < 1 := by
    rw [hC_def]
    exact convex_comb_lt_one (max_lt (by nlinarith) hp1_sq) (max_lt (by nlinarith) hq1_sq) hα hβ hαβ
  refine ⟨hC_nonneg, hC_lt_one, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Set.Icc κ 1 := ⟨by linarith [ht.1], ht.2⟩
  have hr_eq : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t =
      fresnelP κ σ t ^ 2 * α + fresnelQ κ σ t ^ 2 * β := by
    rw [fresnelReflectionCoeff_eq_fresnelPsi hz₁.ne' t, fresnelPsi_def]
  have hr_nonneg : 0 ≤ fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t := by rw [hr_eq]; positivity
  have hp_sq_le := sq_le_max_sq_of_mem_Icc ⟨hp_anti.antitoneOn ht_mem ⟨hκ_le, le_rfl⟩ ht.2,
    hp_anti.antitoneOn ht₀_mem ht_mem ht.1⟩
  have hq_sq_le := sq_le_max_sq_of_mem_Icc ⟨hq_anti.antitoneOn ht_mem ⟨hκ_le, le_rfl⟩ ht.2,
    hq_anti.antitoneOn ht₀_mem ht_mem ht.1⟩
  rw [max_comm] at hp_sq_le hq_sq_le
  have hr_le : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t ≤ C_ε := by
    rw [hr_eq, hC_def]
    exact add_le_add (mul_le_mul_of_nonneg_right hp_sq_le hα)
      (mul_le_mul_of_nonneg_right hq_sq_le hβ)
  rw [fresnelTransmissionCoeff_def]
  exact ⟨hr_nonneg, hr_le, by linarith, by linarith⟩

/-- When $z_1 \ne z_2$ and both polarization components $A_\parallel, A_\perp$ are nonzero, the
Fresnel transmission coefficient is strictly less than $1$ across the entire admissible interval
$[\kappa^{-1}, 1]$ (for $\kappa < -1$) or $[\kappa, 1]$ (for $-1 < \kappa < 0$). -/
theorem fresnelTransmissionCoeff_lt_one_of_ne_impedance {κ z₁ z₂ A_par A_perp t : ℝ}
    (hκ₀ : κ < 0) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hz_ne : z₁ ≠ z₂)
    (hApar : A_par ≠ 0) (hAperp : A_perp ≠ 0)
    (ht : κ < -1 ∧ t ∈ Set.Icc κ⁻¹ 1 ∨ -1 < κ ∧ t ∈ Set.Icc κ 1) :
    fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t < 1 := by
  set σ := z₂ / z₁
  have hσ : 0 < σ := div_pos hz₂ hz₁
  have hσ1 : σ ≠ 1 := fun h ↦ hz_ne ((div_eq_one_iff_eq hz₁.ne').mp h).symm
  have hA : 0 < A_par ^ 2 + A_perp ^ 2 :=
    add_pos (sq_pos_of_ne_zero hApar) (sq_pos_of_ne_zero hAperp)
  have hα : 0 < A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2) := div_pos (sq_pos_of_ne_zero hApar) hA
  have hβ : 0 < A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2) := div_pos (sq_pos_of_ne_zero hAperp) hA
  rw [fresnelTransmissionCoeff_def, sub_lt_self_iff,
    fresnelReflectionCoeff_eq_fresnelPsi hz₁.ne' t, fresnelPsi_def]
  rcases ht with ⟨hκ, ht⟩ | ⟨hκ, ht⟩
  · have hinv_le : κ⁻¹ ≤ 1 := ht.1.trans ht.2
    rcases lt_or_gt_of_ne hσ1 with hσ_lt | hσ_gt
    · have hp_neg : fresnelP κ σ t < 0 :=
        calc fresnelP κ σ t
          _ ≤ fresnelP κ σ 1 := (strictMonoOn_fresnelP_of_lt_neg_one hσ hκ).monotoneOn
              ht ⟨hinv_le, le_rfl⟩ ht.2
          _ = (σ - 1) / (σ + 1) := fresnelP_one (by linarith)
          _ < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hp_neg.ne) hα)
        (mul_nonneg (sq_nonneg _) hβ.le)
    · have hq_neg : fresnelQ κ σ t < 0 :=
        calc fresnelQ κ σ t
          _ ≤ fresnelQ κ σ 1 := (strictMonoOn_fresnelQ_of_lt_neg_one hσ hκ).monotoneOn
              ht ⟨hinv_le, le_rfl⟩ ht.2
          _ = -(σ - 1) / (σ + 1) := fresnelQ_one (by linarith)
          _ < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hα.le)
        (mul_pos (sq_pos_of_ne_zero hq_neg.ne) hβ)
  · rcases lt_or_gt_of_ne hσ1 with hσ_lt | hσ_gt
    · have hq_pos : 0 < fresnelQ κ σ t :=
        calc (0 : ℝ)
          _ < -(σ - 1) / (σ + 1) := div_pos (by linarith) (by linarith)
          _ = fresnelQ κ σ 1 := (fresnelQ_one (by linarith)).symm
          _ ≤ fresnelQ κ σ t := (strictAntiOn_fresnelQ_of_gt_neg_one hσ hκ hκ₀).antitoneOn
              ht ⟨by linarith, le_rfl⟩ ht.2
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hα.le)
        (mul_pos (sq_pos_of_pos hq_pos) hβ)
    · have hp_pos : 0 < fresnelP κ σ t :=
        calc (0 : ℝ)
          _ < (σ - 1) / (σ + 1) := div_pos (by linarith) (by linarith)
          _ = fresnelP κ σ 1 := (fresnelP_one (by linarith)).symm
          _ ≤ fresnelP κ σ t := (strictAntiOn_fresnelP_of_gt_neg_one hσ hκ hκ₀).antitoneOn
              ht ⟨by linarith, le_rfl⟩ ht.2
      exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hp_pos) hα)
        (mul_nonneg (sq_nonneg _) hβ.le)

/-- Disproof of the unamended lower inequality $C_\varepsilon < t_{\mathcal{R}}$: near grazing
incidence ($\kappa = -2$, $z_1 = z_2 = 1$, $A_\parallel = 1$, $A_\perp = 0$,
$\varepsilon = 1 / 10$), $r(\kappa^{-1} + \varepsilon) = 49 / 81 > 1 / 2$, so no constant $C$ can
simultaneously satisfy $r(t) \le C$ and $C < t(t) = 1 - r(t)$ at $t = \kappa^{-1} + \varepsilon$.
-/
theorem counterexample_prop4_1_lower :
    let κ : ℝ := -2
    let z₁ : ℝ := 1
    let z₂ : ℝ := 1
    let A_par : ℝ := 1
    let A_perp : ℝ := 0
    let ε : ℝ := 1 / 10
    let t₀ : ℝ := κ⁻¹ + ε;
    κ < -1 ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < A_par ^ 2 + A_perp ^ 2 ∧ 0 < ε ∧ t₀ ≤ 1 ∧
      ¬ (fresnelUpperBound κ z₁ z₂ A_par A_perp t₀ <
          fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t₀) ∧
      ¬ ∃ C : ℝ, fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t₀ ≤ C ∧
          C < fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t₀ := by
  dsimp only
  rw [fresnelUpperBound_def, fresnelTransmissionCoeff_def, fresnelReflectionCoeff_def,
    fresnelP_def, fresnelQ_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  rintro ⟨C, h1, h2⟩; linarith

/-- Disproof of the strict upper inequality $t_{\mathcal{R}} < 1$: at normal incidence $t = 1$ with
matched impedances $z_1 = z_2 = 1$ (and also at Brewster's angle $t = 0 \in [\kappa^{-1} + 1 / 4,
1]$ for $\kappa = -2$, $z_1 = 1$, $z_2 = 2$, $A_\parallel = 1$, $A_\perp = 0$), the Fresnel
transmission coefficient equals $1$. -/
theorem counterexample_prop4_1_upper :
    fresnelTransmissionCoeff (-2) 1 1 1 1 1 = 1 ∧
      fresnelTransmissionCoeff (-2) 1 2 1 0 0 = 1 := by
  rw [fresnelTransmissionCoeff_def, fresnelReflectionCoeff_def,
    fresnelTransmissionCoeff_def, fresnelReflectionCoeff_def]
  norm_num

/-! ### Level-set finiteness for Fresnel reflection and refracting ovals -/

private lemma clear_fresnel_denom {n₁ d₁ n₂ d₂ a b c s : ℝ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hs : s ≠ 0) :
    n₁ ^ 2 * d₂ ^ 2 * a + n₂ ^ 2 * d₁ ^ 2 * b - c * s * d₁ ^ 2 * d₂ ^ 2 =
      ((n₁ / d₁) ^ 2 * (a / s) + (n₂ / d₂) ^ 2 * (b / s) - c) * s * d₁ ^ 2 * d₂ ^ 2 := by
  calc n₁ ^ 2 * d₂ ^ 2 * a + n₂ ^ 2 * d₁ ^ 2 * b - c * s * d₁ ^ 2 * d₂ ^ 2
    _ = (n₁ / d₁ * d₁) ^ 2 * d₂ ^ 2 * (a / s * s) +
          (n₂ / d₂ * d₂) ^ 2 * d₁ ^ 2 * (b / s * s) - c * s * d₁ ^ 2 * d₂ ^ 2 := by
        rw [div_mul_cancel₀ _ hd₁, div_mul_cancel₀ _ hd₂, div_mul_cancel₀ _ hs,
          div_mul_cancel₀ _ hs]
    _ = ((n₁ / d₁) ^ 2 * (a / s) + (n₂ / d₂) ^ 2 * (b / s) - c) * s * d₁ ^ 2 * d₂ ^ 2 := by ring

private lemma finite_fresnelReflectionCoeff_eq_on_Icc {κ z₁ z₂ A_par A_perp t_min : ℝ}
    (hκ : κ ≠ 1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2)
    (ht_le : t_min ≤ 1)
    (hd_pos : ∀ t ∈ Set.Icc t_min 1,
      0 < z₂ - κ * z₁ + (z₁ - κ * z₂) * t ∧ 0 < z₁ - κ * z₂ + (z₂ - κ * z₁) * t)
    (hr_tmin : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t_min = 1) (c : ℝ) :
    {t ∈ Set.Icc t_min 1 | fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t = c}.Finite := by
  have hr_one_lt : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 < 1 := by
    rw [fresnelReflectionCoeff_one hκ hA]
    have hpos : 0 < z₂ + z₁ := by linarith
    rw [div_pow, div_lt_one (sq_pos_of_pos hpos)]; nlinarith
  set S := A_par ^ 2 + A_perp ^ 2
  let pN₁ : ℝ[X] := C (z₂ + κ * z₁) - C (z₁ + κ * z₂) * X
  let pD₁ : ℝ[X] := C (z₂ - κ * z₁) + C (z₁ - κ * z₂) * X
  let pN₂ : ℝ[X] := C (z₁ + κ * z₂) - C (z₂ + κ * z₁) * X
  let pD₂ : ℝ[X] := C (z₁ - κ * z₂) + C (z₂ - κ * z₁) * X
  let P : ℝ[X] :=
    pN₁ ^ 2 * pD₂ ^ 2 * C (A_par ^ 2) + pN₂ ^ 2 * pD₁ ^ 2 * C (A_perp ^ 2) -
      C (c * S) * pD₁ ^ 2 * pD₂ ^ 2
  have heval : ∀ t ∈ Set.Icc t_min 1,
      P.eval t = (fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t - c) * S *
        (z₂ - κ * z₁ + (z₁ - κ * z₂) * t) ^ 2 * (z₁ - κ * z₂ + (z₂ - κ * z₁) * t) ^ 2 := by
    intro t ht
    obtain ⟨hd₁, hd₂⟩ := hd_pos t ht
    simp only [P, pN₁, pD₁, pN₂, pD₂, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    rw [fresnelReflectionCoeff_def]
    exact clear_fresnel_denom hd₁.ne' hd₂.ne' hA.ne'
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hm_min : t_min ∈ Set.Icc t_min 1 := ⟨le_rfl, ht_le⟩
    have hm_one : (1 : ℝ) ∈ Set.Icc t_min 1 := ⟨ht_le, le_rfl⟩
    have he1 : P.eval t_min = 0 := by simp [hP0]
    have he2 : P.eval 1 = 0 := by simp [hP0]
    rw [heval t_min hm_min, hr_tmin] at he1
    rw [heval 1 hm_one] at he2
    obtain ⟨hd₁_min, hd₂_min⟩ := hd_pos t_min hm_min
    obtain ⟨hd₁_one, hd₂_one⟩ := hd_pos 1 hm_one
    have hfac1 : S * (z₂ - κ * z₁ + (z₁ - κ * z₂) * t_min) ^ 2 *
        (z₁ - κ * z₂ + (z₂ - κ * z₁) * t_min) ^ 2 ≠ 0 := by positivity
    have hfac2 : S * (z₂ - κ * z₁ + (z₁ - κ * z₂) * 1) ^ 2 *
        (z₁ - κ * z₂ + (z₂ - κ * z₁) * 1) ^ 2 ≠ 0 := by positivity
    have hmul1 : (1 - c) * (S * (z₂ - κ * z₁ + (z₁ - κ * z₂) * t_min) ^ 2 *
        (z₁ - κ * z₂ + (z₂ - κ * z₁) * t_min) ^ 2) = 0 := by
      linear_combination he1
    have hmul2 : (fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 - c) *
        (S * (z₂ - κ * z₁ + (z₁ - κ * z₂) * 1) ^ 2 *
        (z₁ - κ * z₂ + (z₂ - κ * z₁) * 1) ^ 2) = 0 := by
      linear_combination he2
    have hc1 : 1 = c := sub_eq_zero.mp ((mul_eq_zero.mp hmul1).resolve_right hfac1)
    have hc2 : fresnelReflectionCoeff κ z₁ z₂ A_par A_perp 1 = c :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_right hfac2)
    rw [hc2, ← hc1] at hr_one_lt
    exact lt_irrefl (1 : ℝ) hr_one_lt
  refine (Polynomial.finite_setOfPred_isRoot hP_ne).subset ?_
  rintro t ⟨ht, htc⟩
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, heval t ht, htc, sub_self]
  ring

/-- For $\kappa < -1$, $z_1, z_2 > 0$, $A_\parallel^2 + A_\perp^2 > 0$, and any level $c \in
\mathbb{R}$, there are only finitely many $t \in [\kappa^{-1}, 1]$ satisfying
`fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t = c`. -/
theorem finite_fresnelReflectionCoeff_eq_of_lt_neg_one {κ z₁ z₂ A_par A_perp : ℝ}
    (hκ : κ < -1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hA : 0 < A_par ^ 2 + A_perp ^ 2) (c : ℝ) :
    {t ∈ Set.Icc κ⁻¹ 1 | fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t = c}.Finite := by
  have hσ : 0 < z₂ / z₁ := div_pos hz₂ hz₁
  have hinv_le : κ⁻¹ ≤ 1 := by
    have hneg : κ⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
    linarith
  refine finite_fresnelReflectionCoeff_eq_on_Icc (by linarith) hz₁ hz₂ hA hinv_le
    (fun t ht ↦ fresnel_denoms_pos_of_pq hz₁
      (fresnelP_denom_pos_of_lt_neg_one hσ hκ ht)
      (fresnelQ_denom_pos_of_lt_neg_one hσ hκ ht)) ?_ c
  rw [fresnelReflectionCoeff_eq_fresnelPsi hz₁.ne', fresnelPsi_def,
    fresnelP_inv_kappa hκ, fresnelQ_inv_kappa hσ hκ, neg_one_sq, one_mul, one_mul,
    ← add_div, div_self hA.ne']

/-- For $-1 < \kappa < 0$, $z_1, z_2 > 0$, $A_\parallel^2 + A_\perp^2 > 0$, and any level $c \in
\mathbb{R}$, there are only finitely many $t \in [\kappa, 1]$ satisfying
`fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t = c`. -/
theorem finite_fresnelReflectionCoeff_eq_of_gt_neg_one {κ z₁ z₂ A_par A_perp : ℝ}
    (hκ₁ : -1 < κ) (hκ₀ : κ < 0) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hA : 0 < A_par ^ 2 + A_perp ^ 2) (c : ℝ) :
    {t ∈ Set.Icc κ 1 | fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t = c}.Finite := by
  have hσ : 0 < z₂ / z₁ := div_pos hz₂ hz₁
  refine finite_fresnelReflectionCoeff_eq_on_Icc (by linarith) hz₁ hz₂ hA (by linarith)
    (fun t ht ↦ fresnel_denoms_pos_of_pq hz₁
      (fresnelP_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ ht)
      (fresnelQ_denom_pos_of_gt_neg_one hσ hκ₁ hκ₀ ht)) ?_ c
  rw [fresnelReflectionCoeff_eq_fresnelPsi hz₁.ne', fresnelPsi_def,
    fresnelP_kappa hσ hκ₁ hκ₀, fresnelQ_kappa hκ₁ hκ₀, one_pow, one_mul, one_mul,
    ← add_div, div_self hA.ne']

/-- Combined level-set finiteness for `fresnelReflectionCoeff`: for any $\kappa < 0$ with
$\kappa \ne -1$, $z_1, z_2 > 0$, $A_\parallel^2 + A_\perp^2 > 0$, and $c \in \mathbb{R}$, the set
of admissible inner products $t$ where `fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t = c` is
finite. -/
theorem finite_fresnelReflectionCoeff_eq {κ z₁ z₂ A_par A_perp : ℝ}
    (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hA : 0 < A_par ^ 2 + A_perp ^ 2) (c : ℝ) :
    {t : ℝ | (κ < -1 ∧ t ∈ Set.Icc κ⁻¹ 1 ∨ -1 < κ ∧ t ∈ Set.Icc κ 1) ∧
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t = c}.Finite := by
  rcases lt_or_gt_of_ne hκ₁ with hlt | hgt
  · refine (finite_fresnelReflectionCoeff_eq_of_lt_neg_one hlt hz₁ hz₂ hA c).subset ?_
    rintro t ⟨⟨-, ht⟩ | ⟨hgt, -⟩, hc⟩
    · exact ⟨ht, hc⟩
    · linarith
  · refine (finite_fresnelReflectionCoeff_eq_of_gt_neg_one hgt hκ₀ hz₁ hz₂ hA c).subset ?_
    rintro t ⟨⟨hlt, -⟩ | ⟨-, ht⟩, hc⟩
    · linarith
    · exact ⟨ht, hc⟩

/-- Combined level-set finiteness for `fresnelTransmissionCoeff`: for any $\kappa < 0$ with
$\kappa \ne -1$, $z_1, z_2 > 0$, $A_\parallel^2 + A_\perp^2 > 0$, and $c \in \mathbb{R}$, the set
of admissible inner products $t$ where `fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t = c` is
finite. -/
theorem finite_fresnelTransmissionCoeff_eq {κ z₁ z₂ A_par A_perp : ℝ}
    (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hA : 0 < A_par ^ 2 + A_perp ^ 2) (c : ℝ) :
    {t : ℝ | (κ < -1 ∧ t ∈ Set.Icc κ⁻¹ 1 ∨ -1 < κ ∧ t ∈ Set.Icc κ 1) ∧
      fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t = c}.Finite := by
  refine (finite_fresnelReflectionCoeff_eq hκ₀ hκ₁ hz₁ hz₂ hA (1 - c)).subset ?_
  rintro t ⟨hdom, htc⟩
  rw [fresnelTransmissionCoeff_def] at htc
  exact ⟨hdom, by linarith⟩

/-- Finiteness of refracted-ray inner-product level sets along a refracting oval: for $\kappa < 0$
with $\kappa \ne -1$, $P \ne 0$, $b < \|P\|$, and any $s_0 \in \mathbb{R}$, there are only finitely
many $u \in [-1, 1]$ for which some $h > 0$ satisfies the Cartesian oval equation
$h + \kappa \sqrt{\|P\|^2 - 2 h u \|P\| + h^2} = b$ with $b \ne h$ and refracted inner product
$\frac{\kappa (u \|P\| - h)}{b - h} = s_0$. -/
theorem finite_oval_inner_refracted_eq {n : ℕ} {κ : ℝ} (hκ₀ : κ < 0) (hκ₁ : κ ≠ -1)
    {P : EuclideanSpace ℝ (Fin n)} (hP : P ≠ 0) {b : ℝ} (hb : b < ‖P‖) (s₀ : ℝ) :
    {u ∈ Set.Icc (-1 : ℝ) 1 | ∃ h > 0,
      h + κ * Real.sqrt (‖P‖ ^ 2 - 2 * h * u * ‖P‖ + h ^ 2) = b ∧ b ≠ h ∧
      κ * (u * ‖P‖ - h) / (b - h) = s₀}.Finite := by
  set r := ‖P‖
  have hr : 0 < r := norm_pos_iff.mpr hP
  by_cases hκs : κ - s₀ = 0
  · refine (Set.finite_singleton (b / r)).subset ?_
    rintro u ⟨-, h, -, -, hbh, hs₀_eq⟩
    have hlin : (κ - s₀) * h = κ * r * u - s₀ * b := by
      have hmul := (div_eq_iff (sub_ne_zero.mpr hbh)).mp hs₀_eq
      linarith
    rw [hκs, zero_mul] at hlin
    have hs₀_val : s₀ = κ := by linarith
    rw [hs₀_val] at hlin
    have hru : r * u = b := by
      have h0 : κ * (r * u - b) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hκ₀.ne)
    rw [Set.mem_singleton_iff, eq_div_iff hr.ne', mul_comm]
    exact hru
  · let A₂ : ℝ := (2 * κ * s₀ - κ ^ 2 - 1) * r ^ 2
    let A₁ : ℝ := 2 * b * r * (1 - s₀ ^ 2)
    let A₀ : ℝ := (κ - s₀) ^ 2 * r ^ 2 - (1 - s₀ ^ 2) * b ^ 2
    let Q : ℝ[X] := C A₂ * X ^ 2 + C A₁ * X + C A₀
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have heval1 : Q.eval 1 = 0 := by simp [hQ0]
      have hcoeff2 : Q.coeff 2 = 0 := by simp [hQ0]
      simp only [Q, eval_add, eval_mul, eval_pow, eval_C, eval_X] at heval1
      have heval1_eq : A₂ * 1 ^ 2 + A₁ * 1 + A₀ = -(1 - s₀ ^ 2) * (r - b) ^ 2 := by
        dsimp [A₂, A₁, A₀]; ring
      rw [heval1_eq] at heval1
      have hrb_ne : (r - b) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hb.ne')
      have hs₀_sq : 1 - s₀ ^ 2 = 0 := by
        rcases mul_eq_zero.mp heval1 with h1 | h2
        · linarith
        · exact absurd h2 hrb_ne
      have hA₂_eq : Q.coeff 2 = A₂ := by simp [Q]
      rw [hA₂_eq] at hcoeff2
      have h2κ : 2 * κ * s₀ - κ ^ 2 - 1 = 0 :=
        (mul_eq_zero.mp hcoeff2).resolve_right (pow_ne_zero 2 hr.ne')
      have hκ_sq : (κ ^ 2 - 1) ^ 2 = 0 := by
        linear_combination -(2 * κ * s₀ + κ ^ 2 + 1) * h2κ - 4 * κ ^ 2 * hs₀_sq
      have hκ1_eq : κ ^ 2 = 1 := by nlinarith
      rcases sq_eq_one_iff.mp hκ1_eq with rfl | rfl
      · linarith
      · exact hκ₁ rfl
    refine (Polynomial.finite_setOfPred_isRoot hQ_ne).subset ?_
    rintro u ⟨hu, h, hh_pos, hoval, hbh, hs₀_eq⟩
    have hrad_nonneg : 0 ≤ r ^ 2 - 2 * h * u * r + h ^ 2 := by
      have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      have h2 : 0 ≤ 2 * h * r * (1 - u) := by positivity
      nlinarith [sq_nonneg (r - h)]
    have hsq_oval : (b - h) ^ 2 = κ ^ 2 * (r ^ 2 - 2 * h * u * r + h ^ 2) := by
      have hsub : b - h = κ * Real.sqrt (r ^ 2 - 2 * h * u * r + h ^ 2) := by linarith
      rw [hsub, mul_pow, Real.sq_sqrt hrad_nonneg]
    have hlin : (κ - s₀) * h = κ * r * u - s₀ * b := by
      have hmul := (div_eq_iff (sub_ne_zero.mpr hbh)).mp hs₀_eq
      linarith
    have hbh_mul : (κ - s₀) * (b - h) = κ * (b - r * u) := by linear_combination -hlin
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    simp only [Q, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    have hκ_mul : κ ^ 2 * (A₂ * u ^ 2 + A₁ * u + A₀) = 0 := by
      calc κ ^ 2 * (A₂ * u ^ 2 + A₁ * u + A₀)
        _ = κ ^ 2 * ((κ - s₀) ^ 2 * r ^ 2 - 2 * (κ - s₀) * r * u * (κ * r * u - s₀ * b) +
              (κ * r * u - s₀ * b) ^ 2) - (κ * (b - r * u)) ^ 2 := by
            dsimp [A₂, A₁, A₀]; ring
        _ = κ ^ 2 * ((κ - s₀) ^ 2 * r ^ 2 - 2 * (κ - s₀) * r * u * ((κ - s₀) * h) +
              ((κ - s₀) * h) ^ 2) - ((κ - s₀) * (b - h)) ^ 2 := by
            rw [← hlin, ← hbh_mul]
        _ = 0 := by linear_combination -(κ - s₀) ^ 2 * hsq_oval
    exact (mul_eq_zero.mp hκ_mul).resolve_left (pow_ne_zero 2 hκ₀.ne)

end Papers.arxiv_2603_10483
