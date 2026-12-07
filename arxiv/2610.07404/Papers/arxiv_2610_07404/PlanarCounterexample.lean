module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2610_07404.ProjectedOrders

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Pinelis's Triangle Counterexample and Boundary-Support Criterion

This module formalizes Section 2.1 of Olivier Guéant, *Convex Order Beyond Dimension One:
Projection Tests, Counterexamples and Gaussian Mixtures* (`arXiv:2610.07404`) (Section 2.2 on
planar angular representations and homogeneous tests lives in
`Papers/arxiv_2610_07404/PlanarAngularTests.lean`):

1. **Boundary-support criterion** (`gauge_boundary_support_criterion`,
   `not_convexOrderRV_of_gauge_boundary_interior`): for an open convex set `C` containing `0` and
   `L¹` random vectors `X ≲_cx Y` with `ℙ(X ∈ frontier C) = 1` and `ℙ(Y ∈ closure C) = 1`,
   necessarily `ℙ(Y ∈ frontier C) = 1`, via the gauge `gauge C`.
2. **Pinelis's triangle counterexample** (`popoviciu_inequality`,
   `pinelis_triangle_counterexample`, `pinelis_counterexample_in_dim`): for any non-collinear
   points `A, B, C` in `ℝ²` with centroid `O`, comparing the uniform law on the edge midpoints
   against `1/6 (δ_A + δ_B + δ_C) + 1/2 δ_O` satisfies `ProjectedConvexOrderRV` (via Popoviciu's
   inequality) while failing `ConvexOrderRV` (via `not_convexOrderRV_of_gauge_boundary_interior` on
   the interior of the triangle); embedding into `EuclideanSpace ℝ (Fin d)` extends this
   separation to every dimension `d ≥ 2`.

## Main declarations

* `Papers.arxiv_2610_07404.gauge_boundary_support_criterion` and
  `Papers.arxiv_2610_07404.not_convexOrderRV_of_gauge_boundary_interior`: boundary-support
  criterion using `gauge C`.
* `Papers.arxiv_2610_07404.popoviciu_inequality`: Popoviciu's inequality for convex functions
  on `ℝ`.
* `Papers.arxiv_2610_07404.pinelis_triangle_counterexample`: finite-support separation in `ℝ²`
  for any non-collinear triangle.
* `Papers.arxiv_2610_07404.pinelis_counterexample_in_dim`: separation in
  `EuclideanSpace ℝ (Fin d)` for every `d ≥ 2`.

## Source correspondence

* Section 2.1, Lemma 1: `gauge_boundary_support_criterion`,
  `not_convexOrderRV_of_gauge_boundary_interior`.
* Section 2.1, Theorem 1 and Remark 5 (for `d ≥ 2`):
  `popoviciu_inequality`, `pinelis_triangle_counterexample`, `pinelis_counterexample_in_dim`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators

namespace Papers.arxiv_2610_07404

/-! ### 1. Boundary-support criterion via the Minkowski gauge -/

section BoundarySupport

/-- **Boundary-support criterion (Lemma 1)**: let `C ⊆ E` be an open convex
set with `0 ∈ C` in a real inner product space `E`. If `X ≲_cx Y`
(`ConvexOrderRV`), `X ∈ frontier C` almost surely, and `Y ∈ closure C` almost surely, then
`Y ∈ frontier C` almost surely. -/
theorem gauge_boundary_support_criterion {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E}
    {C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hC_zero : (0 : E) ∈ C)
    (hXY : ConvexOrderRV ℙ₁ X ℙ₂ Y)
    (hX_bdry : ∀ᵐ ω ∂ℙ₁, X ω ∈ frontier C)
    (hY_cl : ∀ᵐ ω ∂ℙ₂, Y ω ∈ closure C) :
    ∀ᵐ ω ∂ℙ₂, Y ω ∈ frontier C := by
  have hC_nhds : C ∈ 𝓝 (0 : E) := hC_open.mem_nhds hC_zero
  have hC_abs : Absorbent ℝ C := absorbent_nhds_zero hC_nhds
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hC_open 0 hC_zero
  have hgauge_conv : ConvexOn ℝ Set.univ (gauge C) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
      (gauge_add_le hC_conv hC_abs (a • x) (b • y)).trans (by
        rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb])⟩
  have hgauge_cont : Continuous (gauge C) := continuous_gauge hC_conv hC_nhds
  have hgauge_le_norm (x : E) : gauge C x ≤ 2 * ‖x‖ / r := by
    by_cases hx : x = 0
    · simp [hx, gauge_zero]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set t : ℝ := 2 * ‖x‖ / r
      have ht_pos : 0 < t := by positivity
      have ht_mem : t⁻¹ • x ∈ C := by
        refine hr_ball ?_
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
        dsimp [t]
        rw [inv_div, mul_comm (r / (2 * ‖x‖)) _, ← mul_div_assoc]
        have h1 : ‖x‖ * r / (2 * ‖x‖) = r / 2 := by
          field_simp [hx_pos.ne']
        rw [h1]
        linarith
      have hle : gauge C (t⁻¹ • x) ≤ 1 := gauge_le_one_of_mem ht_mem
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht_pos.le), smul_eq_mul,
        inv_mul_le_iff₀ ht_pos, mul_one] at hle
      exact hle
  have hgauge_int_X : Integrable (fun ω ↦ gauge C (X ω)) ℙ₁ := by
    refine Integrable.mono' (hXY.integrable_left.norm.const_mul (2 / r))
      (hgauge_cont.comp_aestronglyMeasurable hXY.integrable_left.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (gauge_nonneg _)]
    calc gauge C (X ω) ≤ 2 * ‖X ω‖ / r := hgauge_le_norm (X ω)
      _ = (2 / r) * ‖X ω‖ := by ring
  have hgauge_int_Y : Integrable (fun ω ↦ gauge C (Y ω)) ℙ₂ := by
    refine Integrable.mono' (hXY.integrable_right.norm.const_mul (2 / r))
      (hgauge_cont.comp_aestronglyMeasurable hXY.integrable_right.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (gauge_nonneg _)]
    calc gauge C (Y ω) ≤ 2 * ‖Y ω‖ / r := hgauge_le_norm (Y ω)
      _ = (2 / r) * ‖Y ω‖ := by ring
  have hX_ae_one : ∀ᵐ ω ∂ℙ₁, gauge C (X ω) = 1 := by
    filter_upwards [hX_bdry] with ω hω
    have hcl : X ω ∈ closure C := hω.1
    have hnint : X ω ∉ interior C := hω.2
    have hle1 : gauge C (X ω) ≤ 1 := (gauge_le_one_iff_mem_closure hC_conv hC_nhds).mpr hcl
    have hge1 : 1 ≤ gauge C (X ω) := by
      by_contra hlt
      push Not at hlt
      exact hnint ((gauge_lt_one_iff_mem_interior hC_conv hC_nhds).mp hlt)
    exact le_antisymm hle1 hge1
  have hY_ae_le : ∀ᵐ ω ∂ℙ₂, gauge C (Y ω) ≤ 1 := by
    filter_upwards [hY_cl] with ω hω
    exact (gauge_le_one_iff_mem_closure hC_conv hC_nhds).mpr hω
  have hint_X_eq : ∫ ω, gauge C (X ω) ∂ℙ₁ = 1 := by
    rw [integral_congr_ae hX_ae_one, integral_const, probReal_univ, one_smul]
  have hint_Y_le : ∫ ω, gauge C (Y ω) ∂ℙ₂ ≤ 1 := by
    calc ∫ ω, gauge C (Y ω) ∂ℙ₂
        ≤ ∫ _ : Ω₂, (1 : ℝ) ∂ℙ₂ :=
          integral_mono_ae hgauge_int_Y (integrable_const 1) hY_ae_le
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hint_XY : ∫ ω, gauge C (X ω) ∂ℙ₁ ≤ ∫ ω, gauge C (Y ω) ∂ℙ₂ :=
    hXY.integral_convexOn_le hgauge_conv hgauge_int_X hgauge_int_Y
  have hint_Y_eq : ∫ ω, gauge C (Y ω) ∂ℙ₂ = 1 := le_antisymm hint_Y_le (hint_X_eq ▸ hint_XY)
  have hdiff_int : Integrable (fun ω ↦ 1 - gauge C (Y ω)) ℙ₂ :=
    (integrable_const 1).sub hgauge_int_Y
  have hdiff_zero : ∫ ω, (1 - gauge C (Y ω)) ∂ℙ₂ = 0 := by
    rw [integral_sub (integrable_const 1) hgauge_int_Y, integral_const, probReal_univ, one_smul,
      hint_Y_eq, sub_self]
  have hdiff_ae : ∀ᵐ ω ∂ℙ₂, 1 - gauge C (Y ω) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hY_ae_le.mono fun ω hω ↦ sub_nonneg.mpr hω)
      hdiff_int).mp hdiff_zero
  filter_upwards [hY_cl, hdiff_ae] with ω hcl hzero
  have hgauge_one : gauge C (Y ω) = 1 := by linarith
  refine ⟨hcl, fun hint ↦ ?_⟩
  have hlt := (gauge_lt_one_iff_mem_interior hC_conv hC_nhds).mpr hint
  linarith

/-- Contrapositive of `gauge_boundary_support_criterion`: if `ℙ(X ∈ frontier C) = 1`,
`ℙ(Y ∈ closure C) = 1`, and `ℙ(Y ∈ C) > 0`, then `¬ ConvexOrderRV ℙ₁ X ℙ₂ Y`. -/
theorem not_convexOrderRV_of_gauge_boundary_interior {Ω₁ Ω₂ E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℙ₁ : Measure Ω₁} [IsProbabilityMeasure ℙ₁] {X : Ω₁ → E}
    {ℙ₂ : Measure Ω₂} [IsProbabilityMeasure ℙ₂] {Y : Ω₂ → E}
    {C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hC_zero : (0 : E) ∈ C)
    (hX_bdry : ∀ᵐ ω ∂ℙ₁, X ω ∈ frontier C)
    (hY_cl : ∀ᵐ ω ∂ℙ₂, Y ω ∈ closure C)
    (hY_int : 0 < ℙ₂ {ω | Y ω ∈ C}) :
    ¬ ConvexOrderRV ℙ₁ X ℙ₂ Y := by
  intro hXY
  have hY_bdry := gauge_boundary_support_criterion hC_open hC_conv hC_zero hXY hX_bdry hY_cl
  have hnull : ℙ₂ {ω | Y ω ∈ C} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hY_bdry)
    intro hbdry
    exact hbdry.2 (hC_open.interior_eq.symm ▸ hω)
  exact hY_int.ne' hnull

end BoundarySupport

/-! ### 2. Popoviciu's inequality and Pinelis's triangle counterexample -/

section Pinelis

/-- **Popoviciu's inequality**: for every convex function `φ : ℝ → ℝ` and any `a, b, c : ℝ`,
`φ((a + b) / 2) + φ((b + c) / 2) + φ((c + a) / 2)` is bounded above by
`(φ a + φ b + φ c) / 2 + (3 / 2) * φ((a + b + c) / 3)`, equivalently
`(1 / 3) * (φ((a + b) / 2) + φ((b + c) / 2) + φ((c + a) / 2)) ≤`
`(1 / 6) * (φ a + φ b + φ c) + (1 / 2) * φ((a + b + c) / 3)`. -/
theorem popoviciu_inequality {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (a b c : ℝ) :
    (1 / 3 : ℝ) * (φ ((a + b) / 2) + φ ((b + c) / 2) + φ ((c + a) / 2)) ≤
      (1 / 6 : ℝ) * (φ a + φ b + φ c) + (1 / 2 : ℝ) * φ ((a + b + c) / 3) := by
  suffices hord : ∀ x y z : ℝ, x ≤ y → y ≤ z →
      (1 / 3 : ℝ) * (φ ((x + y) / 2) + φ ((y + z) / 2) + φ ((z + x) / 2)) ≤
        (1 / 6 : ℝ) * (φ x + φ y + φ z) + (1 / 2 : ℝ) * φ ((x + y + z) / 3) by
    have hperm : ∀ x y z : ℝ, x ≤ y → y ≤ z →
        (1 / 3 : ℝ) * (φ ((x + y) / 2) + φ ((y + z) / 2) + φ ((z + x) / 2)) ≤
          (1 / 6 : ℝ) * (φ x + φ y + φ z) + (1 / 2 : ℝ) * φ ((x + y + z) / 3) := hord
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · exact hperm a b c hab hbc
      · rcases le_total a c with hac | hca
        · have h := hperm a c b hac hcb
          have hs1 : (c + a) / 2 = (a + c) / 2 := by ring
          have hs2 : (b + c) / 2 = (c + b) / 2 := by ring
          have hs3 : (a + b) / 2 = (b + a) / 2 := by ring
          have hs4 : (a + b + c) / 3 = (a + c + b) / 3 := by ring
          rw [hs1, hs2, hs3, hs4]; linarith [h]
        · have h := hperm c a b hca hab
          have hs2 : (a + b + c) / 3 = (c + a + b) / 3 := by ring
          rw [hs2]; linarith [h]
    · rcases le_total a c with hac | hca
      · have h := hperm b a c hba hac
        have hs1 : (a + b) / 2 = (b + a) / 2 := by ring
        have hs2 : (b + c) / 2 = (c + b) / 2 := by ring
        have hs3 : (c + a) / 2 = (a + c) / 2 := by ring
        have hs4 : (a + b + c) / 3 = (b + a + c) / 3 := by ring
        rw [hs1, hs2, hs3, hs4]; linarith [h]
      · rcases le_total b c with hbc | hcb
        · have h := hperm b c a hbc hca
          have hs2 : (a + b + c) / 3 = (b + c + a) / 3 := by ring
          rw [hs2]; linarith [h]
        · have h := hperm c b a hcb hba
          have hs1 : (a + b) / 2 = (b + a) / 2 := by ring
          have hs2 : (b + c) / 2 = (c + b) / 2 := by ring
          have hs3 : (c + a) / 2 = (a + c) / 2 := by ring
          have hs4 : (a + b + c) / 3 = (c + b + a) / 3 := by ring
          rw [hs1, hs2, hs3, hs4]; linarith [h]
  intro x y z hxy hyz
  set m := (x + y + z) / 3
  rcases le_or_gt y m with hym | hmy
  · by_cases hmz : z = m
    · have hm_eq : 3 * m = x + y + z := by dsimp [m]; ring
      have hmz' : 2 * z = x + y := by linarith
      have hx_eq : x = z := by linarith
      have hy_eq : y = z := by linarith
      rw [hx_eq, hy_eq]
      have hmid : (z + z) / 2 = z := by ring
      have hthird : (z + z + z) / 3 = z := by ring
      dsimp [m]
      rw [hx_eq, hy_eq, hmid, hthird]
      linarith
    · have hmz_pos : 0 < z - m := by
        dsimp [m] at hmz ⊢
        have hle : (x + y + z) / 3 ≤ z := by linarith
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact (hmz heq.symm).elim
        · linarith
      set t₁ := ((y + z) / 2 - m) / (z - m)
      set t₂ := ((z + x) / 2 - m) / (z - m)
      have ht₁_nn : 0 ≤ t₁ := by
        refine div_nonneg ?_ hmz_pos.le
        dsimp [m]; linarith
      have ht₂_nn : 0 ≤ t₂ := by
        refine div_nonneg ?_ hmz_pos.le
        dsimp [m] at hym ⊢; linarith
      have ht₁_le : t₁ ≤ 1 := by
        rw [div_le_one hmz_pos]
        dsimp [m]; linarith
      have ht₂_le : t₂ ≤ 1 := by
        rw [div_le_one hmz_pos]
        dsimp [m]; linarith
      have hcomb₁ : (y + z) / 2 = (1 - t₁) * m + t₁ * z := by
        have hne : z - m ≠ 0 := hmz_pos.ne'
        dsimp [t₁]; field_simp [hne]; ring
      have hcomb₂ : (z + x) / 2 = (1 - t₂) * m + t₂ * z := by
        have hne : z - m ≠ 0 := hmz_pos.ne'
        dsimp [t₂]; field_simp [hne]; ring
      have hsum_t : t₁ + t₂ = 1 / 2 := by
        dsimp [t₁, t₂, m]
        have hne : z - (x + y + z) / 3 ≠ 0 := hmz_pos.ne'
        rw [← add_div, div_eq_iff hne]
        linarith
      have h1 : φ ((y + z) / 2) ≤ (1 - t₁) * φ m + t₁ * φ z := by
        rw [hcomb₁]
        exact hφ.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr ht₁_le) ht₁_nn (by ring)
      have h2 : φ ((z + x) / 2) ≤ (1 - t₂) * φ m + t₂ * φ z := by
        rw [hcomb₂]
        exact hφ.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr ht₂_le) ht₂_nn (by ring)
      have h3 : φ ((x + y) / 2) ≤ (1 / 2 : ℝ) * φ x + (1 / 2 : ℝ) * φ y := by
        have hmid : (x + y) / 2 = (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y := by ring
        rw [hmid]
        exact hφ.2 (mem_univ _) (mem_univ _) (by norm_num) (by norm_num) (by norm_num)
      have hsum_phi : φ ((y + z) / 2) + φ ((z + x) / 2) ≤
          (2 - (t₁ + t₂)) * φ m + (t₁ + t₂) * φ z := by linarith
      rw [hsum_t] at hsum_phi
      linarith [hsum_phi, h3]
  · have hxm_pos : 0 < m - x := by
      dsimp [m] at hmy ⊢; linarith
    set s₁ := (m - (x + y) / 2) / (m - x)
    set s₂ := (m - (z + x) / 2) / (m - x)
    have hs₁_nn : 0 ≤ s₁ := by
      refine div_nonneg ?_ hxm_pos.le
      dsimp [m]; linarith
    have hs₂_nn : 0 ≤ s₂ := by
      refine div_nonneg ?_ hxm_pos.le
      dsimp [m] at hmy ⊢; linarith
    have hs₁_le : s₁ ≤ 1 := by
      rw [div_le_one hxm_pos]
      dsimp [m]; linarith
    have hs₂_le : s₂ ≤ 1 := by
      rw [div_le_one hxm_pos]
      dsimp [m]; linarith
    have hcomb₁ : (x + y) / 2 = s₁ * x + (1 - s₁) * m := by
      have hne : m - x ≠ 0 := hxm_pos.ne'
      dsimp [s₁]; field_simp [hne]; ring
    have hcomb₂ : (z + x) / 2 = s₂ * x + (1 - s₂) * m := by
      have hne : m - x ≠ 0 := hxm_pos.ne'
      dsimp [s₂]; field_simp [hne]; ring
    have hsum_s : s₁ + s₂ = 1 / 2 := by
      dsimp [s₁, s₂, m]
      have hne : (x + y + z) / 3 - x ≠ 0 := hxm_pos.ne'
      rw [← add_div, div_eq_iff hne]
      linarith
    have h1 : φ ((x + y) / 2) ≤ s₁ * φ x + (1 - s₁) * φ m := by
      rw [hcomb₁]
      exact hφ.2 (mem_univ _) (mem_univ _) hs₁_nn (sub_nonneg.mpr hs₁_le) (by ring)
    have h2 : φ ((z + x) / 2) ≤ s₂ * φ x + (1 - s₂) * φ m := by
      rw [hcomb₂]
      exact hφ.2 (mem_univ _) (mem_univ _) hs₂_nn (sub_nonneg.mpr hs₂_le) (by ring)
    have h3 : φ ((y + z) / 2) ≤ (1 / 2 : ℝ) * φ y + (1 / 2 : ℝ) * φ z := by
      have hmid : (y + z) / 2 = (1 / 2 : ℝ) * y + (1 / 2 : ℝ) * z := by ring
      rw [hmid]
      exact hφ.2 (mem_univ _) (mem_univ _) (by norm_num) (by norm_num) (by norm_num)
    have hsum_phi : φ ((x + y) / 2) + φ ((z + x) / 2) ≤
        (s₁ + s₂) * φ x + (2 - (s₁ + s₂)) * φ m := by linarith
    rw [hsum_s] at hsum_phi
    linarith [hsum_phi, h3]

/-- **Pinelis's triangle counterexample (Theorem 1)**: for any three
non-collinear (affinely independent) points `A, B, C` in `ℝ²` with centroid `O = (1/3)(A + B + C)`
and edge midpoints `D = (A + B)/2`, `E = (B + C)/2`, `F = (C + A)/2`, the discrete law
`μ_X = (1/3)(δ_D + δ_E + δ_F)` and `μ_Y = (1/6)(δ_A + δ_B + δ_C) + (1/2) δ_O` satisfies
`ProjectedConvexOrder μ_X μ_Y` while failing `ProbabilityTheory.ConvexOrder μ_X μ_Y`
(and the same holds for the canonical identity random vectors under `μ_X` and `μ_Y`). -/
theorem pinelis_triangle_counterexample
    {A B C : EuclideanSpace ℝ (Fin 2)}
    (haff : AffineIndependent ℝ ![A, B, C]) :
    let O : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • (A + B + C)
    let D : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (A + B)
    let E : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (B + C)
    let F : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (C + A)
    let μX : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 3 : ℝ≥0∞) • (Measure.dirac D + Measure.dirac E + Measure.dirac F)
    let μY : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 6 : ℝ≥0∞) • (Measure.dirac A + Measure.dirac B + Measure.dirac C) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac O
    IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      ProjectedConvexOrderRV μX id μY id ∧ ¬ ConvexOrderRV μX id μY id := by
  intro O D E F μX μY
  have hμX_univ : μX Set.univ = 1 := by
    simp only [μX, smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,
      one_div]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hμY_univ : μY Set.univ = 1 := by
    simp only [μY, smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,
      one_div]
    have h6 : (6 : ℝ≥0∞)⁻¹ * (1 + 1 + 1) = (2 : ℝ≥0∞)⁻¹ := by
      rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num,
        show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
          (Or.inl (by norm_num)), mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
        mul_one]
    rw [mul_one, h6, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have : IsProbabilityMeasure μX := ⟨hμX_univ⟩
  have : IsProbabilityMeasure μY := ⟨hμY_univ⟩
  have hX_int : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) μX := by
    have h1 : Integrable id (Measure.dirac D + Measure.dirac E + Measure.dirac F) :=
      ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
        (integrable_dirac (by simp))
    exact h1.smul_measure (by norm_num)
  have hY_int : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) μY := by
    have h1 : Integrable id (Measure.dirac A + Measure.dirac B + Measure.dirac C) :=
      ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
        (integrable_dirac (by simp))
    exact (h1.smul_measure (by norm_num)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
  have hproj : ProjectedConvexOrderRV μX id μY id := by
    rw [projectedConvexOrderRV_iff]
    refine ⟨hX_int, hY_int, fun ξ ↦ ?_⟩
    have hξX : Integrable (fun x ↦ ⟪ξ, x⟫) μX := (innerSL ℝ ξ).integrable_comp hX_int
    have hξY : Integrable (fun y ↦ ⟪ξ, y⟫) μY := (innerSL ℝ ξ).integrable_comp hY_int
    rw [convexOrderRV_iff]
    refine ⟨hξX, hξY, fun φ hφ ↦ ?_⟩
    have hdD : Integrable (fun x ↦ φ ⟪ξ, x⟫) (Measure.dirac D) :=
      integrable_dirac (by simp)
    have hdE : Integrable (fun x ↦ φ ⟪ξ, x⟫) (Measure.dirac E) :=
      integrable_dirac (by simp)
    have hdF : Integrable (fun x ↦ φ ⟪ξ, x⟫) (Measure.dirac F) :=
      integrable_dirac (by simp)
    have hdA : Integrable (fun y ↦ φ ⟪ξ, y⟫) (Measure.dirac A) :=
      integrable_dirac (by simp)
    have hdB : Integrable (fun y ↦ φ ⟪ξ, y⟫) (Measure.dirac B) :=
      integrable_dirac (by simp)
    have hdC : Integrable (fun y ↦ φ ⟪ξ, y⟫) (Measure.dirac C) :=
      integrable_dirac (by simp)
    have hdO : Integrable (fun y ↦ φ ⟪ξ, y⟫) (Measure.dirac O) :=
      integrable_dirac (by simp)
    have hφX : Integrable (fun x ↦ φ ⟪ξ, x⟫) μX :=
      ((hdD.add_measure hdE).add_measure hdF).smul_measure (by norm_num)
    have hφY : Integrable (fun y ↦ φ ⟪ξ, y⟫) μY :=
      (((hdA.add_measure hdB).add_measure hdC).smul_measure (by norm_num)).add_measure
        (hdO.smul_measure (by norm_num))
    change extendedExpectation μX (fun x ↦ φ ⟪ξ, x⟫) ≤
      extendedExpectation μY (fun y ↦ φ ⟪ξ, y⟫)
    rw [extendedExpectation_comp_eq_coe_integral hφX,
      extendedExpectation_comp_eq_coe_integral hφY, EReal.coe_le_coe_iff]
    have hintX : ∫ x, φ ⟪ξ, x⟫ ∂μX =
        (1 / 3 : ℝ) * (φ ⟪ξ, D⟫ + φ ⟪ξ, E⟫ + φ ⟪ξ, F⟫) := by
      simp only [μX]
      rw [integral_smul_measure, integral_add_measure (hdD.add_measure hdE) hdF,
        integral_add_measure hdD hdE, integral_dirac, integral_dirac, integral_dirac]
      norm_num [smul_eq_mul]
    have hintY : ∫ y, φ ⟪ξ, y⟫ ∂μY =
        (1 / 6 : ℝ) * (φ ⟪ξ, A⟫ + φ ⟪ξ, B⟫ + φ ⟪ξ, C⟫) + (1 / 2 : ℝ) * φ ⟪ξ, O⟫ := by
      have hi1 : Integrable (fun y ↦ φ ⟪ξ, y⟫)
          ((1 / 6 : ℝ≥0∞) • (Measure.dirac A + Measure.dirac B + Measure.dirac C)) :=
        ((hdA.add_measure hdB).add_measure hdC).smul_measure (by norm_num)
      have hi2 : Integrable (fun y ↦ φ ⟪ξ, y⟫) ((1 / 2 : ℝ≥0∞) • Measure.dirac O) :=
        hdO.smul_measure (by norm_num)
      simp only [μY]
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
        integral_add_measure (hdA.add_measure hdB) hdC, integral_add_measure hdA hdB,
        integral_dirac, integral_dirac, integral_dirac, integral_dirac]
      norm_num [smul_eq_mul]
    rw [hintX, hintY]
    have hD : ⟪ξ, D⟫ = (⟪ξ, A⟫ + ⟪ξ, B⟫) / 2 := by
      simp only [D, real_inner_smul_right, inner_add_right]; ring
    have hE : ⟪ξ, E⟫ = (⟪ξ, B⟫ + ⟪ξ, C⟫) / 2 := by
      simp only [E, real_inner_smul_right, inner_add_right]; ring
    have hF : ⟪ξ, F⟫ = (⟪ξ, C⟫ + ⟪ξ, A⟫) / 2 := by
      simp only [F, real_inner_smul_right, inner_add_right]; ring
    have hO : ⟪ξ, O⟫ = (⟪ξ, A⟫ + ⟪ξ, B⟫ + ⟪ξ, C⟫) / 3 := by
      simp only [O, real_inner_smul_right, inner_add_right]; ring
    rw [hD, hE, hF, hO]
    exact popoviciu_inequality hφ ⟪ξ, A⟫ ⟪ξ, B⟫ ⟪ξ, C⟫
  -- Shift by `-O` so that the centroid lies at `0` while applying
  -- `gauge_boundary_support_criterion`.
  have hnot_cx : ¬ ConvexOrderRV μX id μY id := by
    intro hcx
    let A' : EuclideanSpace ℝ (Fin 2) := A - O
    let B' : EuclideanSpace ℝ (Fin 2) := B - O
    let C' : EuclideanSpace ℝ (Fin 2) := C - O
    let D' : EuclideanSpace ℝ (Fin 2) := D - O
    let E' : EuclideanSpace ℝ (Fin 2) := E - O
    let F' : EuclideanSpace ℝ (Fin 2) := F - O
    have haff' : AffineIndependent ℝ ![A', B', C'] := by
      have heq : ![A', B', C'] =
          (AffineEquiv.vaddConst ℝ (-O) ∘ ![A, B, C] : Fin 3 → EuclideanSpace ℝ (Fin 2)) := by
        ext i j; fin_cases i <;> simp [A', B', C', sub_eq_neg_add, add_comm]
      rw [heq]
      exact (AffineEquiv.vaddConst ℝ (-O)).affineIndependent_iff.mpr haff
    set b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ⟨![A', B', C'], haff', by
        have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by
          simp
        exact haff'.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard⟩
    set T : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (Set.range b)
    set Cset : Set (EuclideanSpace ℝ (Fin 2)) := interior T
    have hT_conv : Convex ℝ T := convex_convexHull ℝ _
    have hC_open : IsOpen Cset := isOpen_interior
    have hC_conv : Convex ℝ Cset := hT_conv.interior
    have h0_eq : (0 : EuclideanSpace ℝ (Fin 2)) = Finset.univ.centroid ℝ b := by
      rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
        (by simp [Finset.card_univ])]
      ext j
      simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
        Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      have hb0 : b 0 = A' := rfl
      have hb1 : b 1 = B' := rfl
      have hb2 : b 2 = C' := rfl
      rw [hb0, hb1, hb2]
      simp only [A', B', C', O, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have h0_mem_C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Cset := by
      rw [h0_eq]
      exact b.centroid_mem_interior_convexHull
    have hmid_mem_T {i j : Fin 3} : (1 / 2 : ℝ) • (b i + b j) ∈ T := by
      have hconv : (1 / 2 : ℝ) • b i + (1 / 2 : ℝ) • b j ∈ T :=
        hT_conv (subset_convexHull ℝ _ (Set.mem_range_self i))
          (subset_convexHull ℝ _ (Set.mem_range_self j)) (by norm_num) (by norm_num) (by norm_num)
      rwa [← smul_add] at hconv
    have hmid_not_int {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) :
        (1 / 2 : ℝ) • (b i + b j) ∉ Cset := by
      dsimp only [Cset, T]
      rw [b.interior_convexHull, Set.mem_ofPred_eq, not_forall]
      refine ⟨k, ?_⟩
      have hmid_aff : (1 / 2 : ℝ) • (b i + b j) =
          AffineMap.lineMap (b i) (b j) (1 / 2 : ℝ) := by
        rw [AffineMap.lineMap_apply_module]
        ext r; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hmid_aff]
      have hc : (b.coord k) ((AffineMap.lineMap (b i) (b j)) (1 / 2 : ℝ)) = 0 := by
        rw [AffineMap.apply_lineMap, b.coord_apply_ne hki, b.coord_apply_ne hkj]
        simp
      rw [hc]
      exact lt_irrefl _
    have hcl_T : ∀ p ∈ T, p ∈ closure Cset := by
      intro p hp
      have hseg : openSegment ℝ 0 p ⊆ Cset :=
        hT_conv.openSegment_interior_closure_subset_interior h0_mem_C (subset_closure hp)
      rw [Metric.mem_closure_iff]
      intro ε hε
      by_cases hp0 : p = 0
      · refine ⟨0, h0_mem_C, by simp [hp0, hε]⟩
      · set θ : ℝ := max (1 / 2 : ℝ) (1 - ε / (2 * ‖p‖))
        have hθ_gt : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hθ_lt : θ < 1 := by
          rw [max_lt_iff]
          refine ⟨by norm_num, ?_⟩
          have hpnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
          linarith [div_pos hε (mul_pos two_pos hpnorm)]
        have hmem_seg : AffineMap.lineMap 0 p θ ∈ openSegment ℝ 0 p := by
          refine ⟨1 - θ, θ, sub_pos.mpr hθ_lt, hθ_gt, by ring, ?_⟩
          rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
        refine ⟨AffineMap.lineMap 0 p θ, hseg hmem_seg, ?_⟩
        rw [dist_eq_norm, AffineMap.lineMap_apply_module]
        have heq : p - ((1 - θ) • (0 : EuclideanSpace ℝ (Fin 2)) + θ • p) = (1 - θ) • p := by
          rw [smul_zero, zero_add, sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ_lt.le)]
        have hle : 1 - θ ≤ ε / (2 * ‖p‖) := by
          have h1 : 1 - ε / (2 * ‖p‖) ≤ θ := le_max_right _ _
          linarith
        have hpnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
        calc (1 - θ) * ‖p‖ ≤ (ε / (2 * ‖p‖)) * ‖p‖ :=
              mul_le_mul_of_nonneg_right hle hpnorm.le
          _ = ε / 2 := by field_simp [hpnorm.ne']
          _ < ε := half_lt_self hε
    have hD'_eq : D' = (1 / 2 : ℝ) • (b 0 + b 1) := by
      have hb0 : b 0 = A' := rfl
      have hb1 : b 1 = B' := rfl
      rw [hb0, hb1]
      ext r
      simp only [D', D, A', B', PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have hE'_eq : E' = (1 / 2 : ℝ) • (b 1 + b 2) := by
      have hb1 : b 1 = B' := rfl
      have hb2 : b 2 = C' := rfl
      rw [hb1, hb2]
      ext r
      simp only [E', E, B', C', PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have hF'_eq : F' = (1 / 2 : ℝ) • (b 2 + b 0) := by
      have hb2 : b 2 = C' := rfl
      have hb0 : b 0 = A' := rfl
      rw [hb2, hb0]
      ext r
      simp only [F', F, C', A', PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    have hD'_bdry : D' ∈ frontier Cset := by
      refine ⟨hcl_T D' (hD'_eq ▸ hmid_mem_T), ?_⟩
      rw [interior_interior]
      exact hD'_eq ▸ hmid_not_int (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    have hE'_bdry : E' ∈ frontier Cset := by
      refine ⟨hcl_T E' (hE'_eq ▸ hmid_mem_T), ?_⟩
      rw [interior_interior]
      exact hE'_eq ▸ hmid_not_int (i := 1) (j := 2) (k := 0) (by decide) (by decide)
    have hF'_bdry : F' ∈ frontier Cset := by
      refine ⟨hcl_T F' (hF'_eq ▸ hmid_mem_T), ?_⟩
      rw [interior_interior]
      exact hF'_eq ▸ hmid_not_int (i := 2) (j := 0) (k := 1) (by decide) (by decide)
    have hcx_shift : ConvexOrderRV μX (fun x ↦ x - O) μY (fun y ↦ y - O) := by
      have h := hcx.map_affine (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (-O)
      have heq : (fun ω : EuclideanSpace ℝ (Fin 2) ↦ (ContinuousLinearMap.id ℝ _) (id ω) + (-O)) =
          fun x ↦ x - O := by
        ext x; simp [sub_eq_add_neg]
      rwa [heq] at h
    have hX_ae_bdry : ∀ᵐ x ∂μX, x - O ∈ frontier Cset := by
      rw [ae_iff]
      have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ¬ x - O ∈ frontier Cset} :=
        (measurableSet_frontier.preimage (measurable_id.sub_const O)).compl
      simp only [μX, smul_apply, add_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
      have hD'n : ¬ ¬ (D - O ∈ frontier Cset) := not_not.mpr hD'_bdry
      have hE'n : ¬ ¬ (E - O ∈ frontier Cset) := not_not.mpr hE'_bdry
      have hF'n : ¬ ¬ (F - O ∈ frontier Cset) := not_not.mpr hF'_bdry
      simp [Set.indicator_of_notMem, hD'n, hE'n, hF'n]
    have hY_ae_cl : ∀ᵐ y ∂μY, y - O ∈ closure Cset := by
      rw [ae_iff]
      have hm : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | ¬ y - O ∈ closure Cset} :=
        (measurableSet_closure.preimage (measurable_id.sub_const O)).compl
      have hA_cl : A' ∈ closure Cset :=
        hcl_T A' (subset_convexHull ℝ _ (Set.mem_range_self 0))
      have hB_cl : B' ∈ closure Cset :=
        hcl_T B' (subset_convexHull ℝ _ (Set.mem_range_self 1))
      have hC_cl : C' ∈ closure Cset :=
        hcl_T C' (subset_convexHull ℝ _ (Set.mem_range_self 2))
      have hO_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure Cset := subset_closure h0_mem_C
      simp only [μY, smul_apply, add_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
      have hA'n : ¬ ¬ (A - O ∈ closure Cset) := not_not.mpr hA_cl
      have hB'n : ¬ ¬ (B - O ∈ closure Cset) := not_not.mpr hB_cl
      have hC'n : ¬ ¬ (C - O ∈ closure Cset) := not_not.mpr hC_cl
      have hO'n : ¬ ¬ (O - O ∈ closure Cset) := by rw [sub_self]; exact not_not.mpr hO_cl
      simp only [Set.indicator_of_notMem, Set.mem_ofPred_eq, hA'n, hB'n, hC'n, hO'n,
        not_false_eq_true, mul_zero, add_zero]
    have hY_pos : 0 < μY {y | y - O ∈ Cset} := by
      have hsub : ({O} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {y | y - O ∈ Cset} := by
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [Set.mem_ofPred_eq, hy, sub_self]
        exact h0_mem_C
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      simp only [μY, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton O),
        smul_eq_mul]
      have hpos_term : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) * 1 := ENNReal.mul_pos (by norm_num) one_ne_zero
      exact lt_of_lt_of_le hpos_term (le_add_self)
    exact not_convexOrderRV_of_gauge_boundary_interior hC_open hC_conv h0_mem_C
      hX_ae_bdry hY_ae_cl hY_pos hcx_shift
  exact ⟨inferInstance, inferInstance, hproj, hnot_cx⟩

/-- **Strict weakness of projected convex order in every dimension `d ≥ 2`**
(Section 2.1, Remark 5): embedding Pinelis's triangle distributions into the first two
coordinates of `EuclideanSpace ℝ (Fin d)` gives finitely supported probability laws ordered in
`ProjectedConvexOrderRV` but not in `ConvexOrderRV`. -/
theorem pinelis_counterexample_in_dim {d : ℕ} (hd : 2 ≤ d) :
    ∃ (μX μY : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      (∃ SX : Finset (EuclideanSpace ℝ (Fin d)), μX (SX : Set _)ᶜ = 0) ∧
      (∃ SY : Finset (EuclideanSpace ℝ (Fin d)), μY (SY : Set _)ᶜ = 0) ∧
      ProjectedConvexOrderRV μX id μY id ∧ ¬ ConvexOrderRV μX id μY id := by
  let A₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  let B₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let C₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  have haff₀ : AffineIndependent ℝ ![A₀, B₀, C₀] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![A₀, B₀, C₀] 0]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [PiLp.zero_apply] at h0 h1
    have hsum_eq : ∑ k : { x : Fin 3 // x ≠ 0 }, g k • (![A₀, B₀, C₀] k -ᵥ ![A₀, B₀, C₀] 0) =
        g ⟨1, by decide⟩ • (B₀ - A₀) + g ⟨2, by decide⟩ • (C₀ - A₀) := by
      have hk12 : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [hk12, Finset.sum_pair (by decide)]
      rfl
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum_eq
    have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum_eq
    rw [hg, PiLp.zero_apply] at h0' h1'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, A₀, B₀, C₀,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0' h1'
    have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
    have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact (hi rfl).elim
    · exact hg1
    · exact hg2
  obtain ⟨hP₁, hP₂, hproj₂, hnot₂⟩ := pinelis_triangle_counterexample haff₀
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun j : Fin d ↦
        if hj : (j : ℕ) < 2 then v ⟨j, hj⟩ else 0
      map_add' := fun u v ↦ by
        ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext j; dsimp; split_ifs <;> simp
      cont := by
        refine Continuous.comp (PiLp.continuous_toLp 2 _) ?_
        refine continuous_pi fun j ↦ ?_
        split_ifs
        · exact (PiLp.continuous_apply 2 _ _).comp continuous_id
        · exact continuous_const }
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun k : Fin 2 ↦ w ⟨k, lt_of_lt_of_le k.isLt hd⟩
      map_add' := fun u v ↦ by ext k; simp
      map_smul' := fun c u ↦ by ext k; simp
      cont := by
        refine Continuous.comp (PiLp.continuous_toLp 2 _) ?_
        exact continuous_pi fun k ↦ (PiLp.continuous_apply 2 _ _).comp continuous_id }
  have hπι : ∀ v : EuclideanSpace ℝ (Fin 2), π (ι v) = v := fun v ↦ by
    ext k
    have hk : ((⟨(k : ℕ), lt_of_lt_of_le k.isLt hd⟩ : Fin d) : ℕ) < 2 := k.isLt
    change (if hk' : ((⟨(k : ℕ), lt_of_lt_of_le k.isLt hd⟩ : Fin d) : ℕ) < 2 then
        v ⟨(⟨(k : ℕ), lt_of_lt_of_le k.isLt hd⟩ : Fin d), hk'⟩ else 0) = v k
    split_ifs
    rfl
  have hι_adj (ξ : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 2)) :
      ⟪ξ, ι v⟫ = ⟪π ξ, v⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
    let j₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hd⟩
    let j₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hd⟩
    have hj01 : j₀ ≠ j₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      change (0 : ℕ) = 1 at hv
      omega
    have hsum : ∑ i : Fin d, ⟪ξ i, ι v i⟫ = ⟪ξ j₀, ι v j₀⟫ + ⟪ξ j₁, ι v j₁⟫ := by
      rw [← Finset.sum_subset (s₁ := {j₀, j₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hj01]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj2 : ¬ (j : ℕ) < 2 := by
          intro hlt
          interval_cases hv : (j : ℕ)
          · exact hj.1 (Fin.ext hv)
          · exact hj.2 (Fin.ext hv)
        have hval : (ι v).ofLp j = 0 := by
          change (if hj' : (j : ℕ) < 2 then v.ofLp ⟨j, hj'⟩ else 0) = 0
          split_ifs
          rfl
        change ⟪ξ.ofLp j, (ι v).ofLp j⟫ = 0
        rw [hval, inner_zero_right]
    rw [hsum]
    have h0' : (j₀ : ℕ) < 2 := by change (0 : ℕ) < 2; decide
    have h1' : (j₁ : ℕ) < 2 := by change (1 : ℕ) < 2; decide
    have hv0 : (ι v).ofLp j₀ = v.ofLp 0 := by
      change (if hj' : (j₀ : ℕ) < 2 then v.ofLp ⟨j₀, hj'⟩ else 0) = v.ofLp 0
      split_ifs
      rfl
    have hv1 : (ι v).ofLp j₁ = v.ofLp 1 := by
      change (if hj' : (j₁ : ℕ) < 2 then v.ofLp ⟨j₁, hj'⟩ else 0) = v.ofLp 1
      split_ifs
      rfl
    change ⟪ξ.ofLp j₀, (ι v).ofLp j₀⟫ + ⟪ξ.ofLp j₁, (ι v).ofLp j₁⟫ =
        ⟪(π ξ).ofLp 0, v.ofLp 0⟫ + ⟪(π ξ).ofLp 1, v.ofLp 1⟫
    rw [hv0, hv1]
    rfl
  let O₀ : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • (A₀ + B₀ + C₀)
  let D₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (A₀ + B₀)
  let E₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (B₀ + C₀)
  let F₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (C₀ + A₀)
  let μX₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 3 : ℝ≥0∞) • (Measure.dirac D₀ + Measure.dirac E₀ + Measure.dirac F₀)
  let μY₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 6 : ℝ≥0∞) • (Measure.dirac A₀ + Measure.dirac B₀ + Measure.dirac C₀) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac O₀
  refine ⟨μX₂.map ι, μY₂.map ι,
    (Measure.isProbabilityMeasure_map_iff ι.continuous.measurable.aemeasurable).mpr hP₁,
    (Measure.isProbabilityMeasure_map_iff ι.continuous.measurable.aemeasurable).mpr hP₂,
    ⟨{ι D₀, ι E₀, ι F₀}, ?_⟩, ⟨{ι A₀, ι B₀, ι C₀, ι O₀}, ?_⟩, ?_, ?_⟩
  · rw [Measure.map_apply ι.continuous.measurable (Finset.measurableSet _).compl]
    have hpre : MeasurableSet (ι ⁻¹' (({ι D₀, ι E₀, ι F₀} : Finset _) : Set _)ᶜ) :=
      (Finset.measurableSet _).compl.preimage ι.continuous.measurable
    simp only [μX₂, smul_apply, add_apply, Measure.dirac_apply' _ hpre, smul_eq_mul]
    simp [Set.indicator_of_notMem]
  · rw [Measure.map_apply ι.continuous.measurable (Finset.measurableSet _).compl]
    have hpre : MeasurableSet (ι ⁻¹' (({ι A₀, ι B₀, ι C₀, ι O₀} : Finset _) : Set _)ᶜ) :=
      (Finset.measurableSet _).compl.preimage ι.continuous.measurable
    simp only [μY₂, smul_apply, add_apply, Measure.dirac_apply' _ hpre, smul_eq_mul]
    simp [Set.indicator_of_notMem]
  · have hX₂ : Integrable id μX₂ := (projectedConvexOrderRV_iff.mp hproj₂).1
    have hY₂ : Integrable id μY₂ := (projectedConvexOrderRV_iff.mp hproj₂).2.1
    have hX_map : Integrable id (μX₂.map ι) :=
      (integrable_map_measure aestronglyMeasurable_id ι.continuous.measurable.aemeasurable).mpr
        (ι.integrable_comp hX₂)
    have hY_map : Integrable id (μY₂.map ι) :=
      (integrable_map_measure aestronglyMeasurable_id ι.continuous.measurable.aemeasurable).mpr
        (ι.integrable_comp hY₂)
    rw [projectedConvexOrderRV_iff]
    refine ⟨hX_map, hY_map, fun ξ ↦ ?_⟩
    have hidX :
        ProbabilityTheory.IdentDistrib (fun x ↦ ⟪ξ, x⟫) (fun v ↦ ⟪π ξ, v⟫) (μX₂.map ι) μX₂ :=
      ⟨(innerSL ℝ ξ).continuous.measurable.aemeasurable,
        (innerSL ℝ (π ξ)).continuous.measurable.aemeasurable, by
          change Measure.map (⇑(innerSL ℝ ξ)) (μX₂.map ι) =
            Measure.map (⇑(innerSL ℝ (π ξ))) μX₂
          rw [Measure.map_map (innerSL ℝ ξ).continuous.measurable ι.continuous.measurable]
          congr 1; ext v; exact hι_adj ξ v⟩
    have hidY :
        ProbabilityTheory.IdentDistrib (fun y ↦ ⟪ξ, y⟫) (fun v ↦ ⟪π ξ, v⟫) (μY₂.map ι) μY₂ :=
      ⟨(innerSL ℝ ξ).continuous.measurable.aemeasurable,
        (innerSL ℝ (π ξ)).continuous.measurable.aemeasurable, by
          change Measure.map (⇑(innerSL ℝ ξ)) (μY₂.map ι) =
            Measure.map (⇑(innerSL ℝ (π ξ))) μY₂
          rw [Measure.map_map (innerSL ℝ ξ).continuous.measurable ι.continuous.measurable]
          congr 1; ext v; exact hι_adj ξ v⟩
    have hrew := (IdentDistrib.convexOrderRV_iff hidX hidY).mpr (hproj₂.convexOrderRV_inner (π ξ))
    simpa [id] using hrew
  · intro hcx
    have hproj_pi := hcx.map_affine π 0
    let fπ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 2) := fun x ↦ π x + 0
    have hfπ_meas : Measurable fπ := (π.continuous.add continuous_const).measurable
    have hidX : ProbabilityTheory.IdentDistrib (fun x ↦ π (id x) + 0) id (μX₂.map ι) μX₂ :=
      ⟨hfπ_meas.aemeasurable, measurable_id.aemeasurable, by
        change Measure.map fπ (μX₂.map ι) = Measure.map id μX₂
        rw [Measure.map_map hfπ_meas ι.continuous.measurable]
        simp [fπ, Function.comp_def, hπι]⟩
    have hidY : ProbabilityTheory.IdentDistrib (fun y ↦ π (id y) + 0) id (μY₂.map ι) μY₂ :=
      ⟨hfπ_meas.aemeasurable, measurable_id.aemeasurable, by
        change Measure.map fπ (μY₂.map ι) = Measure.map id μY₂
        rw [Measure.map_map hfπ_meas ι.continuous.measurable]
        simp [fπ, Function.comp_def, hπι]⟩
    rw [IdentDistrib.convexOrderRV_iff hidX hidY] at hproj_pi
    exact hnot₂ hproj_pi

end Pinelis

end Papers.arxiv_2610_07404
