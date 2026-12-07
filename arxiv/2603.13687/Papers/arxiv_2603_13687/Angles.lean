module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Marchesi, "Beyond Murray's Law:
   Non-Universal Branching Exponents from Vessel-Wall Metabolic Costs", arXiv:2603.13687 (v3),
   https://arxiv.org/abs/2603.13687v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2603_13687.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Optimal Local Cost and Bifurcation Angle Geometry

This module formalizes Section 4 (`sec:angles`) of `arXiv:2603.13687v3`:

1. **Optimal local cost (`lem:cost_opt`, `eq:phi_star`)**: Evaluation of the metabolic cost
   functional at the optimal vessel radius `r*(Q)` yields
   `Φ*(r) = (3 / 2) B r² + ((5 + p) / 4) C r^{1 + p}`.
2. **Fermat–Torricelli stationarity and asymmetric law of cosines (`thm:angles`)**:
   Fréchet differentiation of the junction objective `H(x) = ∑ wᵢ ‖xᵢ - x‖` and static vector
   force balance `w₀ • e₀ + w₁ • e₁ + w₂ • e₂ = 0` yield the asymmetric bifurcation cosines.
3. **Symmetric bifurcation angle bounds (`thm:angles`)**: For `a, B, C > 0`, `p ∈ (0, 1)`, and
   `Q > 0`, `2^((p - 3) / (5 + p)) < cos θ* < 2^(-1 / 3)`, corresponding to
   `74.9° < 2θ* < 80.2°` at `p = 0.77`.

## Source correspondence

- `optimalLocalCost`, `costPhi_at_optimalRadius`: Section 4, Lemma `lem:cost_opt` (`eq:phi_star`).
- `force_balance_law_of_cosines`, `optimal_branching_law_of_cosines`,
  `hasFDerivAt_fermatTorricelli`, `fermat_torricelli_gradient`, `symmetricAngleCos`,
  `symmetric_angle_cos_bounds`, `symmetric_angle_deg_bounds_p077`: Section 4, Theorem `thm:angles`.

## Formalization Notes

None for this section.
-/

public section

namespace Papers.arxiv_2603_13687

open Filter Set Topology

/-- Optimal local cost per unit length `Φ*(r) = (3 / 2) B r² + ((5 + p) / 4) C r^{1 + p}`
(`eq:phi_star`). -/
@[expose] noncomputable def optimalLocalCost (B C p r : ℝ) : ℝ :=
  (3 / 2) * B * r ^ (2 : ℝ) + ((5 + p) / 4) * C * r ^ (1 + p)

theorem optimalLocalCost_def (B C p r : ℝ) :
    optimalLocalCost B C p r = (3 / 2) * B * r ^ (2 : ℝ) + ((5 + p) / 4) * C * r ^ (1 + p) :=
  rfl

/-- Positivity of `optimalLocalCost B C p r` for `B, C ≥ 0` (`B + C > 0`), `p > 0`, `r > 0`. -/
theorem optimalLocalCost_pos {B C p r : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hr : 0 < r) :
    0 < optimalLocalCost B C p r := by
  rw [optimalLocalCost_def]
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hCpos : 0 < C := by linarith
    have : 0 < r ^ (1 + p) := Real.rpow_pos_of_pos hr _
    positivity
  · have h1 : 0 < (3 / 2) * B * r ^ (2 : ℝ) := by positivity
    have h2 : 0 ≤ ((5 + p) / 4) * C * r ^ (1 + p) := by positivity
    linarith

/-- **Lemma 10 (`lem:cost_opt`)**: Evaluating `compactCostPhi` at `optimalRadius` eliminates `A`
and yields `optimalLocalCost B C p (optimalRadius a B C p Q)`. -/
theorem costPhi_at_optimalRadius {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p) (hQ : 0 < Q) :
    compactCostPhi a B C p Q (optimalRadius a B C p Q) =
      optimalLocalCost B C p (optimalRadius a B C p Q) := by
  set r := optimalRadius a B C p Q
  have hr : 0 < r := optimalRadius_pos ha hB hC hBC hp hQ
  have hchar : maintenanceMarginal B C p r = 4 * a * Q ^ 2 :=
    optimalRadius_char ha hB hC hBC hp hQ
  rw [maintenanceMarginal_def] at hchar
  have hr4_pos : 0 < r ^ (4 : ℝ) := Real.rpow_pos_of_pos hr 4
  have hneg4 : r ^ (-4 : ℝ) = (r ^ (4 : ℝ))⁻¹ := Real.rpow_neg hr.le 4
  have hr6 : r ^ (6 : ℝ) = r ^ (2 : ℝ) * r ^ (4 : ℝ) := by
    rw [← Real.rpow_add hr]; norm_num
  have hr5p : r ^ (5 + p) = r ^ (1 + p) * r ^ (4 : ℝ) := by
    rw [← Real.rpow_add hr]; ring_nf
  have hAq : a * Q ^ 2 * r ^ (-4 : ℝ) =
      (1 / 2) * B * r ^ (2 : ℝ) + ((1 + p) / 4) * C * r ^ (1 + p) := by
    rw [hneg4, ← div_eq_mul_inv, div_eq_iff hr4_pos.ne']
    have hmul : a * Q ^ 2 = (1 / 4) * (2 * B * r ^ (6 : ℝ) + (1 + p) * C * r ^ (5 + p)) := by
      linarith
    rw [hmul, hr6, hr5p]
    ring
  rw [compactCostPhi_apply, costPhi_def, optimalLocalCost_def, hAq]
  ring

private lemma force_balance_cos_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w₀ w₁ w₂ : ℝ} {e₀ e₁ e₂ : E}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hbal : w₀ • e₀ + w₁ • e₁ + w₂ • e₂ = 0) :
    inner ℝ e₁ (-e₀) = (w₀ ^ 2 + w₁ ^ 2 - w₂ ^ 2) / (2 * w₀ * w₁) := by
  have heq : w₂ • e₂ = -(w₀ • e₀ + w₁ • e₁) := eq_neg_of_add_eq_zero_right hbal
  have hnorm2 : ‖w₂ • e₂‖ ^ 2 = w₂ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hw₂.le, he₂, mul_one]
  have hnorm0 : ‖w₀ • e₀‖ = w₀ := by
    rw [norm_smul, Real.norm_of_nonneg hw₀.le, he₀, mul_one]
  have hnorm1 : ‖w₁ • e₁‖ = w₁ := by
    rw [norm_smul, Real.norm_of_nonneg hw₁.le, he₁, mul_one]
  have hsq : w₂ ^ 2 = w₀ ^ 2 + 2 * inner ℝ (w₀ • e₀) (w₁ • e₁) + w₁ ^ 2 := by
    calc w₂ ^ 2 = ‖w₂ • e₂‖ ^ 2 := hnorm2.symm
      _ = ‖-(w₀ • e₀ + w₁ • e₁)‖ ^ 2 := by rw [heq]
      _ = ‖w₀ • e₀ + w₁ • e₁‖ ^ 2 := by rw [norm_neg]
      _ = ‖w₀ • e₀‖ ^ 2 + 2 * inner ℝ (w₀ • e₀) (w₁ • e₁) + ‖w₁ • e₁‖ ^ 2 :=
          norm_add_sq_real _ _
      _ = w₀ ^ 2 + 2 * inner ℝ (w₀ • e₀) (w₁ • e₁) + w₁ ^ 2 := by rw [hnorm0, hnorm1]
  have hinner : inner ℝ (w₀ • e₀) (w₁ • e₁) = -(w₀ * w₁ * inner ℝ e₁ (-e₀)) := by
    rw [inner_smul_left, inner_smul_right, inner_neg_right, real_inner_comm]
    simp only [RCLike.conj_to_real]
    ring
  rw [hinner] at hsq
  have hden : 2 * w₀ * w₁ ≠ 0 := by positivity
  field_simp [hden]
  linarith

/-- **Theorem 11 (`thm:angles`, asymmetric law of cosines)**: Static force balance
`w₀ • e₀ + w₁ • e₁ + w₂ • e₂ = 0` for unit vectors yields the cosines of the daughter angles
with the parent direction `-e₀`. -/
theorem force_balance_law_of_cosines {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w₀ w₁ w₂ : ℝ} {e₀ e₁ e₂ : E}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hbal : w₀ • e₀ + w₁ • e₁ + w₂ • e₂ = 0) :
    inner ℝ e₁ (-e₀) = (w₀ ^ 2 + w₁ ^ 2 - w₂ ^ 2) / (2 * w₀ * w₁) ∧
      inner ℝ e₂ (-e₀) = (w₀ ^ 2 + w₂ ^ 2 - w₁ ^ 2) / (2 * w₀ * w₂) := by
  refine ⟨force_balance_cos_one hw₀ hw₁ hw₂ he₀ he₁ he₂ hbal, ?_⟩
  have hbal' : w₀ • e₀ + w₂ • e₂ + w₁ • e₁ = 0 := by
    calc w₀ • e₀ + w₂ • e₂ + w₁ • e₁ = w₀ • e₀ + w₁ • e₁ + w₂ • e₂ := by abel
      _ = 0 := hbal
  exact force_balance_cos_one hw₀ hw₂ hw₁ he₀ he₂ he₁ hbal'

/-- **Theorem 11 (`thm:angles`, symmetric force balance)**: When the two daughter branches carry
equal weights `w₁ = w₂ > 0`, static force balance yields `cos θ₁ = cos θ₂ = w₀ / (2 w₁)`. -/
theorem symmetric_force_balance_cos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w₀ w₁ : ℝ} {e₀ e₁ e₂ : E}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hbal : w₀ • e₀ + w₁ • e₁ + w₁ • e₂ = 0) :
    inner ℝ e₁ (-e₀) = w₀ / (2 * w₁) ∧ inner ℝ e₂ (-e₀) = w₀ / (2 * w₁) := by
  obtain ⟨h1, h2⟩ := force_balance_law_of_cosines hw₀ hw₁ hw₁ he₀ he₁ he₂ hbal
  have hdiv : (w₀ ^ 2 + w₁ ^ 2 - w₁ ^ 2) / (2 * w₀ * w₁) = w₀ / (2 * w₁) := by
    have hnum : w₀ ^ 2 + w₁ ^ 2 - w₁ ^ 2 = w₀ * w₀ := by ring
    rw [hnum, show 2 * w₀ * w₁ = w₀ * (2 * w₁) by ring, mul_div_mul_left _ _ hw₀.ne']
  exact ⟨h1.trans hdiv, h2.trans hdiv⟩

/-- **Theorem 11 (`thm:angles`, specialization to optimal vessel radii)**: At a bifurcation with
optimal radii `r₀, r₁, r₂ > 0` and weights `Φ*(rᵢ) = optimalLocalCost B C p rᵢ`, geometric force
balance determines `cos θ₁` and `cos θ₂` in terms of `Φ*(r₀), Φ*(r₁), Φ*(r₂)`. -/
theorem optimal_branching_law_of_cosines {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B C p r₀ r₁ r₂ : ℝ} {e₀ e₁ e₂ : E}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hbal : optimalLocalCost B C p r₀ • e₀ + optimalLocalCost B C p r₁ • e₁ +
      optimalLocalCost B C p r₂ • e₂ = 0) :
    inner ℝ e₁ (-e₀) =
        (optimalLocalCost B C p r₀ ^ 2 + optimalLocalCost B C p r₁ ^ 2 -
          optimalLocalCost B C p r₂ ^ 2) /
          (2 * optimalLocalCost B C p r₀ * optimalLocalCost B C p r₁) ∧
      inner ℝ e₂ (-e₀) =
        (optimalLocalCost B C p r₀ ^ 2 + optimalLocalCost B C p r₂ ^ 2 -
          optimalLocalCost B C p r₁ ^ 2) /
          (2 * optimalLocalCost B C p r₀ * optimalLocalCost B C p r₂) :=
  force_balance_law_of_cosines
    (optimalLocalCost_pos hB hC hBC hp hr₀)
    (optimalLocalCost_pos hB hC hBC hp hr₁)
    (optimalLocalCost_pos hB hC hBC hp hr₂)
    he₀ he₁ he₂ hbal

private lemma hasFDerivAt_weighted_dist {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (xᵢ : E) (wᵢ : ℝ) {x : E} (hxᵢ : x ≠ xᵢ) :
    HasFDerivAt (fun y : E ↦ wᵢ * ‖xᵢ - y‖) (-innerSL ℝ (wᵢ • (‖xᵢ - x‖⁻¹ • (xᵢ - x)))) x := by
  have hne : xᵢ - x ≠ 0 := sub_ne_zero.mpr hxᵢ.symm
  have hnorm : HasFDerivAt (fun u : E ↦ ‖u‖) (‖xᵢ - x‖⁻¹ • innerSL ℝ (xᵢ - x)) (xᵢ - x) :=
    TauCeti.hasFDerivAt_norm_of_ne hne
  have hsub : HasFDerivAt (fun y : E ↦ xᵢ - y) (-ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).const_sub xᵢ
  have hcomp : HasFDerivAt (fun y : E ↦ ‖xᵢ - y‖)
      ((‖xᵢ - x‖⁻¹ • innerSL ℝ (xᵢ - x)).comp (-ContinuousLinearMap.id ℝ E)) x :=
    HasFDerivAt.comp x hnorm hsub
  have hmul : HasFDerivAt (fun y : E ↦ wᵢ * ‖xᵢ - y‖)
      (wᵢ • ((‖xᵢ - x‖⁻¹ • innerSL ℝ (xᵢ - x)).comp (-ContinuousLinearMap.id ℝ E))) x :=
    hcomp.const_mul wᵢ
  convert hmul using 1
  ext v
  simp only [neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    inner_smul_left, inner_neg_right, RCLike.conj_to_real, smul_eq_mul]
  ring

/-- Fréchet derivative of the Fermat–Torricelli junction objective
`H(y) = w₀ ‖x₀ - y‖ + w₁ ‖x₁ - y‖ + w₂ ‖x₂ - y‖` away from the three endpoints. -/
theorem hasFDerivAt_fermatTorricelli {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₀ x₁ x₂ : E) (w₀ w₁ w₂ : ℝ) {x : E}
    (hx₀ : x ≠ x₀) (hx₁ : x ≠ x₁) (hx₂ : x ≠ x₂) :
    HasFDerivAt (fun y : E ↦ w₀ * ‖x₀ - y‖ + w₁ * ‖x₁ - y‖ + w₂ * ‖x₂ - y‖)
      (-innerSL ℝ (w₀ • (‖x₀ - x‖⁻¹ • (x₀ - x)) + w₁ • (‖x₁ - x‖⁻¹ • (x₁ - x)) +
        w₂ • (‖x₂ - x‖⁻¹ • (x₂ - x)))) x := by
  have hd₀ := hasFDerivAt_weighted_dist x₀ w₀ hx₀
  have hd₁ := hasFDerivAt_weighted_dist x₁ w₁ hx₁
  have hd₂ := hasFDerivAt_weighted_dist x₂ w₂ hx₂
  convert (hd₀.add hd₁).add hd₂ using 1
  ext v
  simp only [neg_apply, add_apply, innerSL_apply_apply, inner_add_left]
  ring

/-- Stationarity of the Fermat–Torricelli junction objective (`fderiv ℝ H x = 0`) implies the
geometric force balance `∑ wᵢ • ((xᵢ - x) / ‖xᵢ - x‖) = 0`. -/
theorem fermat_torricelli_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x₀ x₁ x₂ : E} {w₀ w₁ w₂ : ℝ} {x : E}
    (hx₀ : x ≠ x₀) (hx₁ : x ≠ x₁) (hx₂ : x ≠ x₂)
    (hcrit : fderiv ℝ (fun y : E ↦ w₀ * ‖x₀ - y‖ + w₁ * ‖x₁ - y‖ + w₂ * ‖x₂ - y‖) x = 0) :
    w₀ • (‖x₀ - x‖⁻¹ • (x₀ - x)) + w₁ • (‖x₁ - x‖⁻¹ • (x₁ - x)) +
      w₂ • (‖x₂ - x‖⁻¹ • (x₂ - x)) = 0 := by
  set F := w₀ • (‖x₀ - x‖⁻¹ • (x₀ - x)) + w₁ • (‖x₁ - x‖⁻¹ • (x₁ - x)) +
    w₂ • (‖x₂ - x‖⁻¹ • (x₂ - x))
  have hfd := (hasFDerivAt_fermatTorricelli x₀ x₁ x₂ w₀ w₁ w₂ hx₀ hx₁ hx₂).fderiv
  rw [hcrit] at hfd
  have hinner : inner ℝ F F = 0 := by
    have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L F) hfd
    simp only [zero_apply, neg_apply, innerSL_apply_apply] at hv
    exact neg_eq_zero.mp hv.symm
  exact inner_self_eq_zero.mp hinner

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hn]

/-- **Theorem 11 (`thm:angles`, end-to-end Fermat–Torricelli law of cosines)**: If `x` globally
minimizes the weighted junction objective `∑ᵢ Φ*(rᵢ) ‖xᵢ - y‖` on `E` away from the endpoints
`x₀, x₁, x₂`, then the unit branch directions `eᵢ = ‖xᵢ - x‖⁻¹ • (xᵢ - x)` satisfy the
asymmetric bifurcation law of cosines. -/
theorem fermat_torricelli_min_law_of_cosines {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B C p r₀ r₁ r₂ : ℝ} {x₀ x₁ x₂ x : E}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B + C) (hp : 0 < p)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hx₀ : x ≠ x₀) (hx₁ : x ≠ x₁) (hx₂ : x ≠ x₂)
    (hmin : IsMinOn
      (fun y : E ↦ optimalLocalCost B C p r₀ * ‖x₀ - y‖ + optimalLocalCost B C p r₁ * ‖x₁ - y‖ +
        optimalLocalCost B C p r₂ * ‖x₂ - y‖)
      univ x) :
    let e₀ := ‖x₀ - x‖⁻¹ • (x₀ - x)
    let e₁ := ‖x₁ - x‖⁻¹ • (x₁ - x)
    let e₂ := ‖x₂ - x‖⁻¹ • (x₂ - x)
    inner ℝ e₁ (-e₀) =
        (optimalLocalCost B C p r₀ ^ 2 + optimalLocalCost B C p r₁ ^ 2 -
          optimalLocalCost B C p r₂ ^ 2) /
          (2 * optimalLocalCost B C p r₀ * optimalLocalCost B C p r₁) ∧
      inner ℝ e₂ (-e₀) =
        (optimalLocalCost B C p r₀ ^ 2 + optimalLocalCost B C p r₂ ^ 2 -
          optimalLocalCost B C p r₁ ^ 2) /
          (2 * optimalLocalCost B C p r₀ * optimalLocalCost B C p r₂) := by
  have hcrit : fderiv ℝ
      (fun y : E ↦ optimalLocalCost B C p r₀ * ‖x₀ - y‖ + optimalLocalCost B C p r₁ * ‖x₁ - y‖ +
        optimalLocalCost B C p r₂ * ‖x₂ - y‖) x = 0 :=
    (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hbal := fermat_torricelli_gradient hx₀ hx₁ hx₂ hcrit
  exact optimal_branching_law_of_cosines hB hC hBC hp hr₀ hr₁ hr₂
    (norm_inv_norm_smul (sub_ne_zero.mpr hx₀.symm))
    (norm_inv_norm_smul (sub_ne_zero.mpr hx₁.symm))
    (norm_inv_norm_smul (sub_ne_zero.mpr hx₂.symm))
    hbal

/-- Cosine of the symmetric half-bifurcation angle `cos θ* = Φ*(r*(Q)) / (2 Φ*(r*(Q / 2)))`. -/
@[expose] noncomputable def symmetricAngleCos (a B C p Q : ℝ) : ℝ :=
  optimalLocalCost B C p (optimalRadius a B C p Q) /
    (2 * optimalLocalCost B C p (optimalRadius a B C p (Q / 2)))

private lemma radius_ratio_bounds_angles {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) :
    let ρ := optimalRadius a B C p (Q / 2) / optimalRadius a B C p Q
    2 ^ (-2 / (5 + p)) < ρ ∧ ρ < 2 ^ (-1 / 3 : ℝ) := by
  intro ρ
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have hBC : 0 < B + C := by linarith
  set r₀ := optimalRadius a B C p Q
  set r₁ := optimalRadius a B C p (Q / 2)
  have hr₀ : 0 < r₀ := optimalRadius_pos ha hB.le hC.le hBC hp0 hQ
  have hr₁ : 0 < r₁ := optimalRadius_pos ha hB.le hC.le hBC hp0 (half_pos hQ)
  have hρ_pos : 0 < ρ := div_pos hr₁ hr₀
  have hρ_lt_one : ρ < 1 := by
    rw [div_lt_one hr₀]
    exact strictMonoOn_optimalRadius ha hB.le hC.le hBC hp0 (half_pos hQ) hQ (half_lt_self hQ)
  have hr₁_eq : r₁ = ρ * r₀ := (div_mul_cancel₀ r₁ hr₀.ne').symm
  have hc₀ := optimalRadius_char ha hB.le hC.le hBC hp0 hQ
  have hc₁ := optimalRadius_char ha hB.le hC.le hBC hp0 (half_pos hQ)
  rw [maintenanceMarginal_def] at hc₀ hc₁
  have h6 : r₁ ^ (6 : ℝ) = ρ ^ (6 : ℝ) * r₀ ^ (6 : ℝ) := by
    rw [hr₁_eq, Real.mul_rpow hρ_pos.le hr₀.le]
  have h5p : r₁ ^ (5 + p) = ρ ^ (5 + p) * r₀ ^ (5 + p) := by
    rw [hr₁_eq, Real.mul_rpow hρ_pos.le hr₀.le]
  have h4q : 4 * (4 * a * (Q / 2) ^ 2) = 4 * a * Q ^ 2 := by ring
  have hrel : 2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p) =
      4 * ρ ^ (6 : ℝ) * (2 * B * r₀ ^ (6 : ℝ)) +
        4 * ρ ^ (5 + p) * ((1 + p) * C * r₀ ^ (5 + p)) := by
    calc 2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p)
        = 4 * a * Q ^ 2 := hc₀
      _ = 4 * (4 * a * (Q / 2) ^ 2) := h4q.symm
      _ = 4 * (2 * B * r₁ ^ (6 : ℝ) + (1 + p) * C * r₁ ^ (5 + p)) := by rw [hc₁]
      _ = 4 * ρ ^ (6 : ℝ) * (2 * B * r₀ ^ (6 : ℝ)) +
            4 * ρ ^ (5 + p) * ((1 + p) * C * r₀ ^ (5 + p)) := by rw [h6, h5p]; ring
  have hρ_pow : ρ ^ (6 : ℝ) < ρ ^ (5 + p) :=
    Real.rpow_lt_rpow_of_exponent_gt hρ_pos hρ_lt_one (by linarith)
  have hT1 : 0 < 2 * B * r₀ ^ (6 : ℝ) := by positivity
  have hT2 : 0 < (1 + p) * C * r₀ ^ (5 + p) := by positivity
  have hS_pos : 0 < 2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p) := by linarith
  have h4ρ6 : 4 * ρ ^ (6 : ℝ) < 1 := by
    have hlt : 4 * ρ ^ (6 : ℝ) * (2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p)) <
        2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p) := by nlinarith
    nlinarith
  have h4ρ5p : 1 < 4 * ρ ^ (5 + p) := by
    have hlt : 2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p) <
        4 * ρ ^ (5 + p) * (2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p)) := by nlinarith
    nlinarith
  constructor
  · have hstep : (2 ^ (-2 / (5 + p))) ^ (5 + p) < ρ ^ (5 + p) := by
      rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ (by linarith : (5 + p) ≠ 0)]
      have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
          Real.rpow_natCast]
        norm_num
      rw [h2m2]
      linarith [h4ρ5p]
    exact (Real.rpow_lt_rpow_iff (by positivity) hρ_pos.le (by linarith : (0 : ℝ) < 5 + p)).mp hstep
  · have hstep : ρ ^ (6 : ℝ) < (2 ^ (-1 / 3 : ℝ)) ^ (6 : ℝ) := by
      rw [← Real.rpow_mul zero_le_two]
      have h2m2 : (2 : ℝ) ^ (-1 / 3 * 6 : ℝ) = 1 / 4 := by
        rw [show (-1 / 3 * 6 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
          Real.rpow_natCast]
        norm_num
      rw [h2m2]
      linarith [h4ρ6]
    exact (Real.rpow_lt_rpow_iff hρ_pos.le (by positivity) (by norm_num : (0 : ℝ) < 6)).mp hstep

private lemma symmetric_angle_cos_gt_aux {X Y ρ p : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hρ : 0 < ρ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hρ_lo : 2 ^ (-2 / (5 + p)) < ρ) (hρ_hi : ρ < 2 ^ (-1 / 3 : ℝ))
    (hbal : (1 / 3 : ℝ) * (1 - 4 * ρ ^ (6 : ℝ)) * X =
      ((1 + p) / (5 + p)) * (4 * ρ ^ (5 + p) - 1) * Y) :
    2 ^ ((p - 3) / (5 + p)) < (X + Y) / (2 * (ρ ^ (2 : ℝ) * X + ρ ^ (1 + p) * Y)) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have hsp : (5 + p) ≠ 0 := by linarith
  have hp1' : (1 + p) ≠ 0 := by linarith
  let k : ℝ := 2 ^ (2 * (1 + p) / (5 + p))
  have hk_pos : 0 < k := Real.rpow_pos_of_pos zero_lt_two _
  have hk_half : k / 2 = 2 ^ ((p - 3) / (5 + p)) := by
    calc k / 2 = 2 ^ (2 * (1 + p) / (5 + p)) * 2 ^ (-1 : ℝ) := by
          rw [div_eq_mul_inv]
          congr 1
          rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
            Real.rpow_natCast]
          norm_num
      _ = 2 ^ (2 * (1 + p) / (5 + p) + -1) := (Real.rpow_add zero_lt_two _ _).symm
      _ = 2 ^ ((p - 3) / (5 + p)) := by
          congr 1; field_simp [hsp]; ring
  let u : ℝ := k * ρ ^ (2 : ℝ)
  let v : ℝ := k * ρ ^ (1 + p)
  let q : ℝ := (5 + p) / (1 + p)
  have hq_gt_one : 1 < q := by
    change 1 < (5 + p) / (1 + p)
    rw [one_lt_div (by linarith)]
    linarith
  have hv_gt_one : 1 < v := by
    have hpow : (2 ^ (-2 / (5 + p))) ^ (1 + p) < ρ ^ (1 + p) :=
      Real.rpow_lt_rpow (by positivity) hρ_lo (by linarith)
    have hprod : k * (2 ^ (-2 / (5 + p))) ^ (1 + p) = 1 := by
      change 2 ^ (2 * (1 + p) / (5 + p)) * (2 ^ (-2 / (5 + p))) ^ (1 + p) = 1
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      have hexp : 2 * (1 + p) / (5 + p) + -2 / (5 + p) * (1 + p) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    change 1 < k * ρ ^ (1 + p)
    exact lt_of_eq_of_lt hprod.symm (mul_lt_mul_of_pos_left hpow hk_pos)
  have hu_pos : 0 < u := by
    change 0 < k * ρ ^ (2 : ℝ)
    positivity
  have hu_lt_one : u < 1 := by
    have hpow : ρ ^ (2 : ℝ) < (2 ^ (-1 / 3 : ℝ)) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow hρ.le hρ_hi zero_lt_two
    have hlt1 : k * (2 ^ (-1 / 3 : ℝ)) ^ (2 : ℝ) < 1 := by
      change 2 ^ (2 * (1 + p) / (5 + p)) * (2 ^ (-1 / 3 : ℝ)) ^ (2 : ℝ) < 1
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      have hexp : 2 * (1 + p) / (5 + p) + -1 / 3 * 2 < 0 := by
        have hnum : 2 * (1 + p) * 3 + (-2) * (5 + p) < 0 := by linarith
        calc 2 * (1 + p) / (5 + p) + -1 / 3 * 2
            = (2 * (1 + p) * 3 + (-2) * (5 + p)) / (3 * (5 + p)) := by field_simp [hsp]
          _ < 0 := div_neg_of_neg_of_pos hnum (by positivity)
      exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp
    change k * ρ ^ (2 : ℝ) < 1
    exact lt_trans (mul_lt_mul_of_pos_left hpow hk_pos) hlt1
  have hvq : v ^ q = 4 * ρ ^ (5 + p) := by
    change (k * ρ ^ (1 + p)) ^ ((5 + p) / (1 + p)) = 4 * ρ ^ (5 + p)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul hρ.le]
    have he1 : 2 * (1 + p) / (5 + p) * ((5 + p) / (1 + p)) = 2 := by field_simp [hsp, hp1']
    have he2 : (1 + p) * ((5 + p) / (1 + p)) = 5 + p := by field_simp [hp1']
    rw [he1, he2]
    norm_num
  have huvq : u * v ^ (q - 1) = 4 * ρ ^ (6 : ℝ) := by
    change (k * ρ ^ (2 : ℝ)) * (k * ρ ^ (1 + p)) ^ ((5 + p) / (1 + p) - 1) = 4 * ρ ^ (6 : ℝ)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul hρ.le]
    have hq1 : (5 + p) / (1 + p) - 1 = 4 / (1 + p) := by field_simp [hp1']; ring
    rw [hq1]
    have he1 : 2 * (1 + p) / (5 + p) + 2 * (1 + p) / (5 + p) * (4 / (1 + p)) = 2 := by
      field_simp [hsp, hp1']; ring
    have he2 : (2 : ℝ) + (1 + p) * (4 / (1 + p)) = 6 := by field_simp [hp1']; ring
    calc 2 ^ (2 * (1 + p) / (5 + p)) * ρ ^ (2 : ℝ) *
          (2 ^ (2 * (1 + p) / (5 + p) * (4 / (1 + p))) * ρ ^ ((1 + p) * (4 / (1 + p))))
        = (2 ^ (2 * (1 + p) / (5 + p)) * 2 ^ (2 * (1 + p) / (5 + p) * (4 / (1 + p)))) *
            (ρ ^ (2 : ℝ) * ρ ^ ((1 + p) * (4 / (1 + p)))) := by ring
      _ = 2 ^ (2 : ℝ) * ρ ^ (6 : ℝ) := by
            rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hρ, he1, he2]
      _ = 4 * ρ ^ (6 : ℝ) := by norm_num
  have hbern : 1 + q * (v - 1) < v ^ q := by
    have hs : -1 ≤ v - 1 := by linarith
    have hs' : v - 1 ≠ 0 := by linarith
    simpa [add_sub_cancel] using one_add_mul_self_lt_rpow_one_add hs hs' hq_gt_one
  have hc_ratio : (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * q = 3 := by
    change (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * ((5 + p) / (1 + p)) = 3
    field_simp [hsp, hp1']
  have hnum_gt : v - 1 < (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * (4 * ρ ^ (5 + p) - 1) := by
    rw [← hvq]
    have h1 : q * (v - 1) < v ^ q - 1 := by linarith
    have h2 : (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * (q * (v - 1)) <
        (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * (v ^ q - 1) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have h3 : (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * (q * (v - 1)) = 3 * (v - 1) := by
      calc (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * (q * (v - 1))
          = ((((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * q) * (v - 1) := by ring
        _ = 3 * (v - 1) := by rw [hc_ratio]
    linarith
  have hvq1_gt : 1 < v ^ (q - 1) := Real.one_lt_rpow hv_gt_one (by linarith)
  have hden_pos : 0 < 1 - 4 * ρ ^ (6 : ℝ) := by rw [← huvq]; nlinarith
  have hden_lt : 1 - 4 * ρ ^ (6 : ℝ) < 1 - u := by rw [← huvq]; nlinarith
  have hcross : (v - 1) * (1 - 4 * ρ ^ (6 : ℝ)) <
      ((((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * (4 * ρ ^ (5 + p) - 1)) * (1 - u) :=
    mul_lt_mul'' hnum_gt hden_lt (by linarith) hden_pos.le
  have hXY : (v - 1) * Y < (1 - u) * X := by
    have hmul := mul_lt_mul_of_pos_right hcross (show 0 < (1 / 3 : ℝ) * X by positivity)
    have hL : (v - 1) * (1 - 4 * ρ ^ (6 : ℝ)) * ((1 / 3 : ℝ) * X) =
        (v - 1) * ((1 / 3 : ℝ) * (1 - 4 * ρ ^ (6 : ℝ)) * X) := by ring
    have hR : (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * (4 * ρ ^ (5 + p) - 1) * (1 - u) *
        ((1 / 3 : ℝ) * X) = (1 - u) * X * (((1 + p) / (5 + p)) * (4 * ρ ^ (5 + p) - 1)) := by
      ring
    rw [hL, hbal, hR] at hmul
    have hpos : 0 < ((1 + p) / (5 + p)) * (4 * ρ ^ (5 + p) - 1) := by
      have : 0 < (1 / 3 : ℝ) * (1 - 4 * ρ ^ (6 : ℝ)) * X := by positivity
      nlinarith
    nlinarith
  have hk_bound : k * (ρ ^ (2 : ℝ) * X + ρ ^ (1 + p) * Y) < X + Y := by
    have : u * X + v * Y < X + Y := by linarith
    change (k * ρ ^ (2 : ℝ)) * X + (k * ρ ^ (1 + p)) * Y < X + Y at this
    linarith
  rw [← hk_half, div_lt_div_iff₀ zero_lt_two (by positivity)]
  linarith

private lemma symmetric_angle_cos_lt_aux {X Y ρ p : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hρ : 0 < ρ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hρ_lo : 2 ^ (-2 / (5 + p)) < ρ) (hρ_hi : ρ < 2 ^ (-1 / 3 : ℝ))
    (hbal : (1 / 3 : ℝ) * (1 - 4 * ρ ^ (6 : ℝ)) * X =
      ((1 + p) / (5 + p)) * (4 * ρ ^ (5 + p) - 1) * Y) :
    (X + Y) / (2 * (ρ ^ (2 : ℝ) * X + ρ ^ (1 + p) * Y)) < 2 ^ (-1 / 3 : ℝ) := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have hsp : (5 + p) ≠ 0 := by linarith
  let u : ℝ := 2 ^ (2 / 3 : ℝ) * ρ ^ (2 : ℝ)
  let v : ℝ := 2 ^ (2 / 3 : ℝ) * ρ ^ (1 + p)
  have hu_pos : 0 < u := by change 0 < 2 ^ (2 / 3 : ℝ) * ρ ^ (2 : ℝ); positivity
  have hu_lt_one : u < 1 := by
    have hpow : ρ ^ (2 : ℝ) < (2 ^ (-1 / 3 : ℝ)) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow hρ.le hρ_hi zero_lt_two
    have hprod : (2 : ℝ) ^ (2 / 3 : ℝ) * (2 ^ (-1 / 3 : ℝ)) ^ (2 : ℝ) = 1 := by
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      norm_num
    change 2 ^ (2 / 3 : ℝ) * ρ ^ (2 : ℝ) < 1
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left hpow (by positivity)) hprod
  have hv_gt_one : 1 < v := by
    have hpow : (2 ^ (-2 / (5 + p))) ^ (1 + p) < ρ ^ (1 + p) :=
      Real.rpow_lt_rpow (by positivity) hρ_lo (by linarith)
    have hgt1 : 1 < (2 : ℝ) ^ (2 / 3 : ℝ) * (2 ^ (-2 / (5 + p))) ^ (1 + p) := by
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      have hexp : 0 < 2 / 3 + -2 / (5 + p) * (1 + p) := by
        have hnum : 0 < 2 * (5 + p) + (-6) * (1 + p) := by linarith
        calc 0 < (2 * (5 + p) + (-6) * (1 + p)) / (3 * (5 + p)) :=
              div_pos hnum (by positivity)
          _ = 2 / 3 + -2 / (5 + p) * (1 + p) := by field_simp [hsp]; ring
      exact Real.one_lt_rpow one_lt_two hexp
    change 1 < 2 ^ (2 / 3 : ℝ) * ρ ^ (1 + p)
    exact lt_trans hgt1 (mul_lt_mul_of_pos_left hpow (by positivity))
  have hu3 : u ^ 3 = 4 * ρ ^ (6 : ℝ) := by
    change (2 ^ (2 / 3 : ℝ) * ρ ^ (2 : ℝ)) ^ 3 = 4 * ρ ^ (6 : ℝ)
    rw [mul_pow, ← Real.rpow_natCast (2 ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (ρ ^ (2 : ℝ)) 3, ← Real.rpow_mul hρ.le]
    norm_num
  have hu2v : u ^ 2 * v = 4 * ρ ^ (5 + p) := by
    change (2 ^ (2 / 3 : ℝ) * ρ ^ (2 : ℝ)) ^ 2 * (2 ^ (2 / 3 : ℝ) * ρ ^ (1 + p)) = 4 * ρ ^ (5 + p)
    rw [mul_pow, ← Real.rpow_natCast (2 ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (ρ ^ (2 : ℝ)) 2, ← Real.rpow_mul hρ.le]
    have he1 : (2 / 3 : ℝ) * 2 + 2 / 3 = 2 := by norm_num
    have he2 : (2 : ℝ) * 2 + (1 + p) = 5 + p := by ring
    calc 2 ^ ((2 / 3 : ℝ) * 2) * ρ ^ ((2 : ℝ) * 2) * (2 ^ (2 / 3 : ℝ) * ρ ^ (1 + p))
        = (2 ^ ((2 / 3 : ℝ) * 2) * 2 ^ (2 / 3 : ℝ)) *
            (ρ ^ ((2 : ℝ) * 2) * ρ ^ (1 + p)) := by ring
      _ = 2 ^ (2 : ℝ) * ρ ^ (5 + p) := by
            rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hρ, he1, he2]
      _ = 4 * ρ ^ (5 + p) := by norm_num
  have h4ρ5p : 1 < 4 * ρ ^ (5 + p) := by
    have hstep : (2 ^ (-2 / (5 + p))) ^ (5 + p) < ρ ^ (5 + p) :=
      Real.rpow_lt_rpow (by positivity) hρ_lo (by linarith)
    rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hsp] at hstep
    have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]
      norm_num
    rw [h2m2] at hstep
    linarith
  have hu2v_gt1 : 1 < u ^ 2 * v := by rw [hu2v]; exact h4ρ5p
  have hpoly : u ^ 2 * v - 1 < (v - 1) * (1 + u + u ^ 2) := by
    have hid : (v - 1) * (1 + u + u ^ 2) - (u ^ 2 * v - 1) = (1 + u) * (v - u) := by ring
    have hpos : 0 < (1 + u) * (v - u) := by
      have : 0 < 1 + u := by linarith
      have : 0 < v - u := by linarith
      positivity
    linarith
  have hc_lt : ((1 + p) / (5 + p)) / (1 / 3 : ℝ) < 1 := by
    rw [div_lt_one (by norm_num), div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hnum_lt : (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * (4 * ρ ^ (5 + p) - 1) <
      (v - 1) * (1 + u + u ^ 2) := by
    rw [← hu2v]
    have h1 : (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * (u ^ 2 * v - 1) < 1 * (u ^ 2 * v - 1) :=
      mul_lt_mul_of_pos_right hc_lt (by linarith)
    linarith
  have hden_eq : 1 - 4 * ρ ^ (6 : ℝ) = (1 - u) * (1 + u + u ^ 2) := by
    rw [← hu3]; ring
  have hXY : (1 - u) * X < (v - 1) * Y := by
    have hmul := mul_lt_mul_of_pos_right hnum_lt (show 0 < (1 / 3 : ℝ) * X by positivity)
    have hL : (((1 + p) / (5 + p)) / (1 / 3 : ℝ)) * (4 * ρ ^ (5 + p) - 1) * ((1 / 3 : ℝ) * X) =
        ((1 + p) / (5 + p)) * (4 * ρ ^ (5 + p) - 1) * X := by ring
    rw [hL] at hmul
    have hbal' : ((1 + p) / (5 + p)) * (4 * ρ ^ (5 + p) - 1) * X * Y =
        (1 - u) * (1 + u + u ^ 2) * (1 / 3 : ℝ) * X * X := by
      calc ((1 + p) / (5 + p)) * (4 * ρ ^ (5 + p) - 1) * X * Y
          = (((1 + p) / (5 + p)) * (4 * ρ ^ (5 + p) - 1) * Y) * X := by ring
        _ = ((1 / 3 : ℝ) * (1 - 4 * ρ ^ (6 : ℝ)) * X) * X := by rw [hbal]
        _ = (1 - u) * (1 + u + u ^ 2) * (1 / 3 : ℝ) * X * X := by rw [hden_eq]; ring
    have hmulY := mul_lt_mul_of_pos_right hmul hY
    rw [hbal'] at hmulY
    have hfac : 0 < (1 + u + u ^ 2) * (1 / 3 : ℝ) * X := by positivity
    have hcancel : (1 - u) * X * ((1 + u + u ^ 2) * (1 / 3 : ℝ) * X) <
        (v - 1) * Y * ((1 + u + u ^ 2) * (1 / 3 : ℝ) * X) := by linarith
    exact lt_of_mul_lt_mul_right hcancel hfac.le
  have hsum : X + Y < u * X + v * Y := by linarith
  have h2 : 2 * (2 : ℝ) ^ (-1 / 3 : ℝ) = 2 ^ (2 / 3 : ℝ) := by
    calc 2 * (2 : ℝ) ^ (-1 / 3 : ℝ) = 2 ^ (1 : ℝ) * 2 ^ (-1 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = 2 ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add zero_lt_two]; norm_num
  rw [div_lt_iff₀ (by positivity)]
  calc X + Y < u * X + v * Y := hsum
    _ = 2 ^ (-1 / 3 : ℝ) * (2 * (ρ ^ (2 : ℝ) * X + ρ ^ (1 + p) * Y)) := by
        dsimp [u, v]
        rw [← h2]; ring

/-- **Theorem 11 (`thm:angles`, symmetric cosine bounds)**: For `a, B, C > 0`, `p ∈ (0, 1)`, and
`Q > 0`, the symmetric bifurcation cosine lies strictly between the wall-dominated limit
`2^((p - 3) / (5 + p))` and the Murray limit `2^(-1 / 3)`. -/
theorem symmetric_angle_cos_bounds {a B C p Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hp : p ∈ Ioo (0 : ℝ) 1) (hQ : 0 < Q) :
    2 ^ ((p - 3) / (5 + p)) < symmetricAngleCos a B C p Q ∧
      symmetricAngleCos a B C p Q < 2 ^ (-1 / 3 : ℝ) ∧
      symmetricAngleCos a B C p Q ∈ Ioo (-1 : ℝ) 1 := by
  have hp0 : 0 < p := hp.1
  have hBC : 0 < B + C := by linarith
  set r₀ := optimalRadius a B C p Q
  set r₁ := optimalRadius a B C p (Q / 2)
  set ρ := r₁ / r₀
  have hr₀ : 0 < r₀ := optimalRadius_pos ha hB.le hC.le hBC hp0 hQ
  have hr₁ : 0 < r₁ := optimalRadius_pos ha hB.le hC.le hBC hp0 (half_pos hQ)
  have hρ_pos : 0 < ρ := div_pos hr₁ hr₀
  have hr₁_eq : r₁ = ρ * r₀ := (div_mul_cancel₀ r₁ hr₀.ne').symm
  obtain ⟨hρ_lo, hρ_hi⟩ := radius_ratio_bounds_angles ha hB hC hp hQ
  set X := (3 / 2) * B * r₀ ^ (2 : ℝ)
  set Y := ((5 + p) / 4) * C * r₀ ^ (1 + p)
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hΦ₀ : optimalLocalCost B C p r₀ = X + Y := rfl
  have hΦ₁ : optimalLocalCost B C p r₁ = ρ ^ (2 : ℝ) * X + ρ ^ (1 + p) * Y := by
    rw [optimalLocalCost_def, hr₁_eq, Real.mul_rpow hρ_pos.le hr₀.le,
      Real.mul_rpow hρ_pos.le hr₀.le]
    dsimp [X, Y]
    ring
  have hc₀ := optimalRadius_char ha hB.le hC.le hBC hp0 hQ
  have hc₁ := optimalRadius_char ha hB.le hC.le hBC hp0 (half_pos hQ)
  rw [maintenanceMarginal_def] at hc₀ hc₁
  have hr4_pos : 0 < r₀ ^ (4 : ℝ) := Real.rpow_pos_of_pos hr₀ 4
  have hr6 : r₀ ^ (6 : ℝ) = r₀ ^ (2 : ℝ) * r₀ ^ (4 : ℝ) := by
    rw [← Real.rpow_add hr₀]; norm_num
  have hr5p : r₀ ^ (5 + p) = r₀ ^ (1 + p) * r₀ ^ (4 : ℝ) := by
    rw [← Real.rpow_add hr₀]; ring_nf
  have hbalXY : (1 / 3 : ℝ) * (1 - 4 * ρ ^ (6 : ℝ)) * X =
      ((1 + p) / (5 + p)) * (4 * ρ ^ (5 + p) - 1) * Y := by
    have h6' : r₁ ^ (6 : ℝ) = ρ ^ (6 : ℝ) * r₀ ^ (6 : ℝ) := by
      rw [hr₁_eq, Real.mul_rpow hρ_pos.le hr₀.le]
    have h5p' : r₁ ^ (5 + p) = ρ ^ (5 + p) * r₀ ^ (5 + p) := by
      rw [hr₁_eq, Real.mul_rpow hρ_pos.le hr₀.le]
    have h4q : 4 * (4 * a * (Q / 2) ^ 2) = 4 * a * Q ^ 2 := by ring
    have hrel : 2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p) =
        4 * ρ ^ (6 : ℝ) * (2 * B * r₀ ^ (6 : ℝ)) +
          4 * ρ ^ (5 + p) * ((1 + p) * C * r₀ ^ (5 + p)) := by
      calc 2 * B * r₀ ^ (6 : ℝ) + (1 + p) * C * r₀ ^ (5 + p)
          = 4 * a * Q ^ 2 := hc₀
        _ = 4 * (4 * a * (Q / 2) ^ 2) := h4q.symm
        _ = 4 * (2 * B * r₁ ^ (6 : ℝ) + (1 + p) * C * r₁ ^ (5 + p)) := by rw [hc₁]
        _ = 4 * ρ ^ (6 : ℝ) * (2 * B * r₀ ^ (6 : ℝ)) +
              4 * ρ ^ (5 + p) * ((1 + p) * C * r₀ ^ (5 + p)) := by rw [h6', h5p']; ring
    rw [hr6, hr5p] at hrel
    have hsp : (5 + p) ≠ 0 := by linarith
    have hcancel : (4 * ((1 / 3 : ℝ) * (1 - 4 * ρ ^ (6 : ℝ)) * X -
        ((1 + p) / (5 + p)) * (4 * ρ ^ (5 + p) - 1) * Y)) * r₀ ^ (4 : ℝ) = 0 := by
      dsimp [X, Y]
      calc (4 * (1 / 3 * (1 - 4 * ρ ^ (6 : ℝ)) * (3 / 2 * B * r₀ ^ (2 : ℝ)) -
              (1 + p) / (5 + p) * (4 * ρ ^ (5 + p) - 1) * ((5 + p) / 4 * C * r₀ ^ (1 + p)))) *
            r₀ ^ (4 : ℝ)
          = (2 * B * (r₀ ^ (2 : ℝ) * r₀ ^ (4 : ℝ)) +
              (1 + p) * C * (r₀ ^ (1 + p) * r₀ ^ (4 : ℝ))) -
            (4 * ρ ^ (6 : ℝ) * (2 * B * (r₀ ^ (2 : ℝ) * r₀ ^ (4 : ℝ))) +
              4 * ρ ^ (5 + p) * ((1 + p) * C * (r₀ ^ (1 + p) * r₀ ^ (4 : ℝ)))) := by
            field_simp [hsp]
            ring
        _ = 0 := sub_eq_zero.mpr hrel
    have hzero := (mul_eq_zero.mp hcancel).resolve_right hr4_pos.ne'
    linarith
  have hcos_eq : symmetricAngleCos a B C p Q =
      (X + Y) / (2 * (ρ ^ (2 : ℝ) * X + ρ ^ (1 + p) * Y)) := by
    rw [symmetricAngleCos, hΦ₀, hΦ₁]
  rw [hcos_eq]
  have hlo := symmetric_angle_cos_gt_aux hX_pos hY_pos hρ_pos hp hρ_lo hρ_hi hbalXY
  have hhi := symmetric_angle_cos_lt_aux hX_pos hY_pos hρ_pos hp hρ_lo hρ_hi hbalXY
  refine ⟨hlo, hhi, ?_, ?_⟩
  · have hpos : (0 : ℝ) < 2 ^ ((p - 3) / (5 + p)) := Real.rpow_pos_of_pos zero_lt_two _
    linarith
  · have hlt1 : (2 : ℝ) ^ (-1 / 3 : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    linarith

private lemma sin_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hanti : AntitoneOn (fun t : ℝ ↦ t - t ^ 3 / 6 - Real.sin t) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ ↦ ?_
    have hd :
        HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 - Real.sin s) (1 - t ^ 2 / 2 - Real.cos t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const 6) using 1; ring
      exact (h1.sub h2).sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have h0 := hanti (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self,
    Real.sin_zero] at h0
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
        (Real.sin t - (t - t ^ 3 / 6)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2 / 2) (-t) t := by
        convert ((hasDerivAt_pow 2 t).div_const 2).const_sub 1 using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t := by
        convert ((hasDerivAt_pow 4 t).div_const 24) using 1; ring
      convert (h1.add h2).sub (Real.hasDerivAt_cos t) using 1; ring
    rw [hd.deriv]
    linarith [sin_ge_taylor3 ht.le]
  have h0 := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at h0
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        convert (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6) using 1
        · ext s; simp
        · ring
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (t ^ 4 / 24) t := by
        convert ((hasDerivAt_pow 5 t).div_const 120) using 1; ring
      exact (h1.add h2).sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    linarith [cos_le_taylor4 ht.le]
  have h0 := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self,
    add_zero, Real.sin_zero] at h0
  linarith

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have hanti : AntitoneOn
      (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 - Real.cos t) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 - Real.cos s)
        (Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2 / 2 + s ^ 4 / 24)
          (-t + t ^ 3 / 6) t := by
        have ha := ((hasDerivAt_pow 2 t).div_const 2).const_sub 1
        have hb := (hasDerivAt_pow 4 t).div_const 24
        convert ha.add hb using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 6 / 720) (t ^ 5 / 120) t := by
        convert ((hasDerivAt_pow 6 t).div_const 720) using 1; ring
      convert (h1.sub h2).sub (Real.hasDerivAt_cos t) using 1; ring
    rw [hd.deriv]
    linarith [sin_le_taylor5 ht.le]
  have h0 := hanti (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at h0
  linarith

private lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have hanti : AntitoneOn
      (fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 - Real.sin t) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 - Real.sin s)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 - Real.cos t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
          (1 - t ^ 2 / 2 + t ^ 4 / 24) t := by
        have ha := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
        have hb := (hasDerivAt_pow 5 t).div_const 120
        convert ha.add hb using 1
        · ext s; simp
        · ring
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 7 / 5040) (t ^ 6 / 720) t := by
        convert ((hasDerivAt_pow 7 t).div_const 5040) using 1; ring
      exact (h1.sub h2).sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    linarith [cos_ge_taylor6 ht.le]
  have h0 := hanti (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self,
    add_zero, Real.sin_zero] at h0
  linarith

private lemma cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hmono : MonotoneOn
      (fun t : ℝ ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
      (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt
        (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320 - Real.cos s)
        (Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
          (-t + t ^ 3 / 6 - t ^ 5 / 120) t := by
        have ha := ((hasDerivAt_pow 2 t).div_const 2).const_sub 1
        have hb := (hasDerivAt_pow 4 t).div_const 24
        have hc := (hasDerivAt_pow 6 t).div_const 720
        convert (ha.add hb).sub hc using 1; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 8 / 40320) (t ^ 7 / 5040) t := by
        convert ((hasDerivAt_pow 8 t).div_const 40320) using 1; ring
      convert (h1.add h2).sub (Real.hasDerivAt_cos t) using 1; ring
    rw [hd.deriv]
    linarith [sin_ge_taylor7 ht.le]
  have h0 := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at h0
  linarith

private lemma murray_cos_lt_cos_749 :
    (2 : ℝ) ^ (-1 / 3 : ℝ) < Real.cos (74.9 * Real.pi / 360) := by
  have hpi_lo : 3.1415 < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3.1416 := by linarith [Real.pi_lt_d6]
  have h2 : (2 : ℝ) ^ (-1 / 3 : ℝ) < 79371 / 100000 := by
    have hpow : ((2 : ℝ) ^ (-1 / 3 : ℝ)) ^ (3 : ℕ) < (79371 / 100000 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 3 : ℝ)) 3, ← Real.rpow_mul zero_le_two]
      have h2m1 : (2 : ℝ) ^ (-1 / 3 * (3 : ℕ) : ℝ) = 1 / 2 := by
        rw [show (-1 / 3 * (3 : ℕ) : ℝ) = -((1 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg zero_le_two, Real.rpow_natCast]
        norm_num
      rw [h2m1]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
  have hx₁_pos : 0 ≤ 74.9 * Real.pi / 360 := by positivity
  have hx₁_lo : 74.9 * 3.1415 / 360 < 74.9 * Real.pi / 360 := by linarith
  have hx₁_hi : 74.9 * Real.pi / 360 < 74.9 * 3.1416 / 360 := by linarith
  have htay := cos_ge_taylor6 hx₁_pos
  have hnum : (79371 / 100000 : ℝ) <
      1 - (74.9 * 3.1416 / 360) ^ 2 / 2 + (74.9 * 3.1415 / 360) ^ 4 / 24 -
        (74.9 * 3.1416 / 360) ^ 6 / 720 := by norm_num
  have hsq : (74.9 * Real.pi / 360) ^ 2 < (74.9 * 3.1416 / 360) ^ 2 := by nlinarith
  have h4 : (74.9 * 3.1415 / 360) ^ 4 < (74.9 * Real.pi / 360) ^ 4 := by
    have hsq' : (74.9 * 3.1415 / 360) ^ 2 < (74.9 * Real.pi / 360) ^ 2 := by nlinarith
    nlinarith
  have h6 : (74.9 * Real.pi / 360) ^ 6 < (74.9 * 3.1416 / 360) ^ 6 := by
    have h4' : (74.9 * Real.pi / 360) ^ 4 < (74.9 * 3.1416 / 360) ^ 4 := by nlinarith
    nlinarith
  linarith

private lemma cos_802_lt_wall_cos_p077 :
    Real.cos (80.2 * Real.pi / 360) < (2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77)) := by
  have hpi_lo : 3.1415 < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3.1416 := by linarith [Real.pi_lt_d6]
  have h2 : (76495 / 100000 : ℝ) < (2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77)) := by
    have hstep1 : (76495 / 100000 : ℝ) < (2 : ℝ) ^ (-46 / 119 : ℝ) := by
      have hpow : (76495 / 100000 : ℝ) ^ (119 : ℕ) <
          ((2 : ℝ) ^ (-46 / 119 : ℝ)) ^ (119 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-46 / 119 : ℝ)) 119, ← Real.rpow_mul zero_le_two]
        have h2m : (2 : ℝ) ^ (-46 / 119 * (119 : ℕ) : ℝ) = ((2 : ℝ) ^ (46 : ℕ))⁻¹ := by
          rw [show (-46 / 119 * (119 : ℕ) : ℝ) = -((46 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg zero_le_two, Real.rpow_natCast]
        rw [h2m]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 119 (by positivity) hpow
    have hstep2 : (2 : ℝ) ^ (-46 / 119 : ℝ) < (2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    linarith
  have hx₂_pos : 0 ≤ 80.2 * Real.pi / 360 := by positivity
  have hx₂_lo : 80.2 * 3.1415 / 360 < 80.2 * Real.pi / 360 := by linarith
  have hx₂_hi : 80.2 * Real.pi / 360 < 80.2 * 3.1416 / 360 := by linarith
  have htay := cos_le_taylor8 hx₂_pos
  have hsq : (80.2 * 3.1415 / 360) ^ 2 < (80.2 * Real.pi / 360) ^ 2 := by nlinarith
  have h4 : (80.2 * Real.pi / 360) ^ 4 < (80.2 * 3.1416 / 360) ^ 4 := by
    have hsq' : (80.2 * Real.pi / 360) ^ 2 < (80.2 * 3.1416 / 360) ^ 2 := by nlinarith
    nlinarith
  have h6 : (80.2 * 3.1415 / 360) ^ 6 < (80.2 * Real.pi / 360) ^ 6 := by
    have h4' : (80.2 * 3.1415 / 360) ^ 4 < (80.2 * Real.pi / 360) ^ 4 := by nlinarith
    nlinarith
  have h8 : (80.2 * Real.pi / 360) ^ 8 < (80.2 * 3.1416 / 360) ^ 8 := by
    have h6' : (80.2 * Real.pi / 360) ^ 6 < (80.2 * 3.1416 / 360) ^ 6 := by nlinarith
    nlinarith
  have hx_gt : (699 / 1000 : ℝ) < 80.2 * 3.1415 / 360 := by norm_num
  have hx_lt : 80.2 * 3.1416 / 360 < (7 / 10 : ℝ) := by norm_num
  have hnum_sq : (244899 / 1000000 : ℝ) < (80.2 * 3.1415 / 360) ^ 2 / 2 := by norm_num
  have hnum_4 : (80.2 * 3.1416 / 360) ^ 4 / 24 < (10005 / 1000000 : ℝ) := by
    have hx4 : (80.2 * 3.1416 / 360) ^ 4 < (7 / 10 : ℝ) ^ 4 := by gcongr
    linarith [show (7 / 10 : ℝ) ^ 4 / 24 < (10005 / 1000000 : ℝ) by norm_num]
  have hnum_6 : (162 / 1000000 : ℝ) < (80.2 * 3.1415 / 360) ^ 6 / 720 := by
    have hx6 : (699 / 1000 : ℝ) ^ 6 < (80.2 * 3.1415 / 360) ^ 6 := by gcongr
    linarith [show (162 / 1000000 : ℝ) < (699 / 1000 : ℝ) ^ 6 / 720 by norm_num]
  have hnum_8 : (80.2 * 3.1416 / 360) ^ 8 / 40320 < (2 / 1000000 : ℝ) := by
    have hx8 : (80.2 * 3.1416 / 360) ^ 8 < (7 / 10 : ℝ) ^ 8 := by gcongr
    linarith [show (7 / 10 : ℝ) ^ 8 / 40320 < (2 / 1000000 : ℝ) by norm_num]
  linarith

/-- **Theorem 11 (`thm:angles`, numerical angle bounds at `p = 0.77`)**: The total symmetric
bifurcation angle `2θ*` (in degrees) lies strictly between `74.9°` and `80.2°`. -/
theorem symmetric_angle_deg_bounds_p077 {a B C Q : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hC : 0 < C) (hQ : 0 < Q) :
    74.9 < 2 * Real.arccos (symmetricAngleCos a B C 0.77 Q) * (180 / Real.pi) ∧
      2 * Real.arccos (symmetricAngleCos a B C 0.77 Q) * (180 / Real.pi) < 80.2 := by
  have hp : (0.77 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hcos_lo, hcos_hi, hcos_mem⟩ := symmetric_angle_cos_bounds ha hB hC hp hQ
  have hpi_hi : Real.pi < 3.1416 := by linarith [Real.pi_lt_d6]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx₁_le_pi : 74.9 * Real.pi / 360 ≤ Real.pi := by linarith
  have hx₂_le_pi : 80.2 * Real.pi / 360 ≤ Real.pi := by linarith
  have h1 : 74.9 * Real.pi / 360 < Real.arccos (symmetricAngleCos a B C 0.77 Q) := by
    rw [← Real.arccos_cos (by positivity) hx₁_le_pi]
    exact Real.arccos_lt_arccos hcos_mem.1.le (lt_trans hcos_hi murray_cos_lt_cos_749)
      (Real.cos_le_one _)
  have h2 : Real.arccos (symmetricAngleCos a B C 0.77 Q) < 80.2 * Real.pi / 360 := by
    rw [← Real.arccos_cos (by positivity) hx₂_le_pi]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) (lt_trans cos_802_lt_wall_cos_p077 hcos_lo)
      hcos_mem.2.le
  constructor
  · have hmul := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 360)).mp h1
    rw [← mul_div_assoc, lt_div_iff₀ hpi_pos]
    linarith
  · have hmul := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 360)).mp h2
    rw [← mul_div_assoc, div_lt_iff₀ hpi_pos]
    linarith

/-- **Theorem 11 (`thm:angles`, Murray and wall-dominated limiting angles at `p = 0.77`)**:
The Murray limiting total branching angle `2 arccos(2^(-1/3))` lies in `(74.9°, 75.0°)` and the
wall-dominated limiting angle `2 arccos(2^((0.77 - 3)/(5 + 0.77)))` lies in `(80.1°, 80.2°)`. -/
theorem limiting_angles_p077 :
    (74.9 < 2 * Real.arccos ((2 : ℝ) ^ (-1 / 3 : ℝ)) * (180 / Real.pi) ∧
      2 * Real.arccos ((2 : ℝ) ^ (-1 / 3 : ℝ)) * (180 / Real.pi) < 75.0) ∧
    (80.1 < 2 * Real.arccos ((2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77))) * (180 / Real.pi) ∧
      2 * Real.arccos ((2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77))) * (180 / Real.pi) < 80.2) := by
  have hpi_lo : 3.1415 < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3.1416 := by linarith [Real.pi_lt_d6]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hm_pos : (0 : ℝ) < 2 ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have hm_lt1 : (2 : ℝ) ^ (-1 / 3 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hw_pos : (0 : ℝ) < 2 ^ (((0.77 : ℝ) - 3) / (5 + 0.77)) := Real.rpow_pos_of_pos zero_lt_two _
  have hw_lt1 : (2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hcos_750 : Real.cos (75.0 * Real.pi / 360) < (2 : ℝ) ^ (-1 / 3 : ℝ) := by
    have h2 : (7937 / 10000 : ℝ) < (2 : ℝ) ^ (-1 / 3 : ℝ) := by
      have hpow : (7937 / 10000 : ℝ) ^ (3 : ℕ) < ((2 : ℝ) ^ (-1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 3 : ℝ)) 3, ← Real.rpow_mul zero_le_two]
        have h2m1 : (2 : ℝ) ^ (-1 / 3 * (3 : ℕ) : ℝ) = 1 / 2 := by
          rw [show (-1 / 3 * (3 : ℕ) : ℝ) = -((1 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg zero_le_two, Real.rpow_natCast]
          norm_num
        rw [h2m1]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow
    have hx_pos : 0 ≤ 75.0 * Real.pi / 360 := by positivity
    have hx_lo : 75.0 * 3.1415 / 360 < 75.0 * Real.pi / 360 := by linarith
    have hx_hi : 75.0 * Real.pi / 360 < 75.0 * 3.1416 / 360 := by linarith
    have htay := cos_le_taylor4 hx_pos
    have hsq : (75.0 * 3.1415 / 360) ^ 2 < (75.0 * Real.pi / 360) ^ 2 := by nlinarith
    have h4 : (75.0 * Real.pi / 360) ^ 4 < (75.0 * 3.1416 / 360) ^ 4 := by
      have hsq' : (75.0 * Real.pi / 360) ^ 2 < (75.0 * 3.1416 / 360) ^ 2 := by nlinarith
      nlinarith
    have hnum : 1 - (75.0 * 3.1415 / 360) ^ 2 / 2 + (75.0 * 3.1416 / 360) ^ 4 / 24 <
        (7937 / 10000 : ℝ) := by norm_num
    linarith
  have hcos_801 : (2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77)) < Real.cos (80.1 * Real.pi / 360) := by
    have h2 : (2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77)) < 7651 / 10000 := by
      have hstep1 : (2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77)) < (2 : ℝ) ^ (-17 / 44 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
      have hstep2 : (2 : ℝ) ^ (-17 / 44 : ℝ) < 7651 / 10000 := by
        have hpow : ((2 : ℝ) ^ (-17 / 44 : ℝ)) ^ (44 : ℕ) < (7651 / 10000 : ℝ) ^ (44 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-17 / 44 : ℝ)) 44, ← Real.rpow_mul zero_le_two]
          have h2m : (2 : ℝ) ^ (-17 / 44 * (44 : ℕ) : ℝ) = ((2 : ℝ) ^ (17 : ℕ))⁻¹ := by
            rw [show (-17 / 44 * (44 : ℕ) : ℝ) = -((17 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg zero_le_two, Real.rpow_natCast]
          rw [h2m]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 44 (by positivity) hpow
      linarith
    have hx_pos : 0 ≤ 80.1 * Real.pi / 360 := by positivity
    have hx_lo : 80.1 * 3.1415 / 360 < 80.1 * Real.pi / 360 := by linarith
    have hx_hi : 80.1 * Real.pi / 360 < 80.1 * 3.1416 / 360 := by linarith
    have htay := cos_ge_taylor6 hx_pos
    have hsq : (80.1 * Real.pi / 360) ^ 2 < (80.1 * 3.1416 / 360) ^ 2 := by nlinarith
    have h4 : (80.1 * 3.1415 / 360) ^ 4 < (80.1 * Real.pi / 360) ^ 4 := by
      have hsq' : (80.1 * 3.1415 / 360) ^ 2 < (80.1 * Real.pi / 360) ^ 2 := by nlinarith
      nlinarith
    have h6 : (80.1 * Real.pi / 360) ^ 6 < (80.1 * 3.1416 / 360) ^ 6 := by
      have h4' : (80.1 * Real.pi / 360) ^ 4 < (80.1 * 3.1416 / 360) ^ 4 := by nlinarith
      nlinarith
    have hnum : (7651 / 10000 : ℝ) <
        1 - (80.1 * 3.1416 / 360) ^ 2 / 2 + (80.1 * 3.1415 / 360) ^ 4 / 24 -
          (80.1 * 3.1416 / 360) ^ 6 / 720 := by norm_num
    linarith
  have h1 : 74.9 * Real.pi / 360 < Real.arccos ((2 : ℝ) ^ (-1 / 3 : ℝ)) := by
    rw [← Real.arccos_cos (x := 74.9 * Real.pi / 360) (by positivity) (by linarith)]
    exact Real.arccos_lt_arccos (by linarith) murray_cos_lt_cos_749 (Real.cos_le_one _)
  have h2 : Real.arccos ((2 : ℝ) ^ (-1 / 3 : ℝ)) < 75.0 * Real.pi / 360 := by
    rw [← Real.arccos_cos (x := 75.0 * Real.pi / 360) (by positivity) (by linarith)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos_750 hm_lt1.le
  have h3 : 80.1 * Real.pi / 360 < Real.arccos ((2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77))) := by
    rw [← Real.arccos_cos (x := 80.1 * Real.pi / 360) (by positivity) (by linarith)]
    exact Real.arccos_lt_arccos (by linarith) hcos_801 (Real.cos_le_one _)
  have h4 : Real.arccos ((2 : ℝ) ^ (((0.77 : ℝ) - 3) / (5 + 0.77))) < 80.2 * Real.pi / 360 := by
    rw [← Real.arccos_cos (x := 80.2 * Real.pi / 360) (by positivity) (by linarith)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) cos_802_lt_wall_cos_p077 hw_lt1.le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hmul := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 360)).mp h1
    rw [← mul_div_assoc, lt_div_iff₀ hpi_pos]
    linarith
  · have hmul := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 360)).mp h2
    rw [← mul_div_assoc, div_lt_iff₀ hpi_pos]
    linarith
  · have hmul := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 360)).mp h3
    rw [← mul_div_assoc, lt_div_iff₀ hpi_pos]
    linarith
  · have hmul := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 360)).mp h4
    rw [← mul_div_assoc, div_lt_iff₀ hpi_pos]
    linarith

end Papers.arxiv_2603_13687
