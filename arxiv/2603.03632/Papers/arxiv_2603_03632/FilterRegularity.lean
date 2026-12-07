/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emiliano Dall'Anese,
   "Local Safety Filters for Networked Systems via Two-Time-Scale Design",
   arXiv:2603.03632 (v3), https://arxiv.org/abs/2603.03632. Original paper
   copyright (c) 2026 Emiliano Dall'Anese, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2603_03632.StaticFilter

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Regularity and Safe-Set Forward Invariance of the Static Safety Filter

Proves the regularity and forward-invariance properties of the static safety filter and filtered
closed-loop system in Section 2 of
*Local Safety Filters for Networked Systems via Two-Time-Scale Design* (`arXiv:2603.03632v3`,
lines 320–329):

1. **Continuity and smoothness of gradients and control directions**:
   `Papers.arxiv_2603_03632.continuous_rieGrad`,
   `Papers.arxiv_2603_03632.continuousAt_normalizedControlDir` (under `C¹` `hᵢ`),
   `Papers.arxiv_2603_03632.contDiff_rieGrad` (`C¹` smoothness of `∇hᵢ` for `C²` `hᵢ`), and
   `Papers.arxiv_2603_03632.contDiffAt_normalizedControlDir` (`C¹` smoothness of `dᵢ(xᵢ)` on the
   nonvanishing actuation locus `Bᵢ* ∇hᵢ(xᵢ) ≠ 0`).
2. **Continuity, local Lipschitz, and compact Lipschitz regularity (`eq:filtered_system`)**:
   `Papers.arxiv_2603_03632.continuousOn_staticFilter`,
   `Papers.arxiv_2603_03632.continuousOn_filteredVectorField`,
   `Papers.arxiv_2603_03632.exists_lipschitzOnWith_staticFilterSub`,
   `Papers.arxiv_2603_03632.locallyLipschitzOn_staticFilter`,
   `Papers.arxiv_2603_03632.locallyLipschitzOn_nominalField`,
   `Papers.arxiv_2603_03632.locallyLipschitzOn_filteredVectorField`, and
   `Papers.arxiv_2603_03632.exists_lipschitzOnWith_staticFilter_of_isCompact`.
3. **Forward invariance of the network safe set (`eq:local_safe_set`, `eq:filtered_system`)**:
   `Papers.arxiv_2603_03632.networkSafeSet_forward_invariant`.

## Main declarations

* `Papers.arxiv_2603_03632.continuous_rieGrad`,
  `Papers.arxiv_2603_03632.continuousAt_normalizedControlDir`,
  `Papers.arxiv_2603_03632.contDiff_rieGrad`,
  `Papers.arxiv_2603_03632.contDiffAt_normalizedControlDir`.
* `Papers.arxiv_2603_03632.continuousOn_staticFilter`,
  `Papers.arxiv_2603_03632.continuousOn_filteredVectorField`,
  `Papers.arxiv_2603_03632.exists_lipschitzOnWith_staticFilterSub`,
  `Papers.arxiv_2603_03632.locallyLipschitzOn_staticFilter`,
  `Papers.arxiv_2603_03632.locallyLipschitzOn_nominalField`,
  `Papers.arxiv_2603_03632.locallyLipschitzOn_filteredVectorField`,
  `Papers.arxiv_2603_03632.exists_lipschitzOnWith_staticFilter_of_isCompact`.
* `Papers.arxiv_2603_03632.networkSafeSet_forward_invariant`.

## Source correspondence

* `main_final_long.tex` (`arXiv:2603.03632v3`), Section 2
  (lines 320–329): continuity and local Lipschitz continuity of `s(x)` and `N(x)` and forward
  invariance of `S` under `ẋ = N(x)`.

## Formalization Notes

* Interior singularities `Bᵢ* ∇hᵢ(xᵢ) = 0` inside `Sᵢ` permitted by literal Assumption 2
  (`Papers.arxiv_2603_03632.IsLiteralWellPosedFilter`) are excluded via
  `Papers.arxiv_2603_03632.IsStrongWellPosedFilter`, while local Lipschitzness of `s(x)` and
  `N(x)` additionally requires `C²` barriers `hᵢ` and locally Lipschitz `αᵢ`; see
  `Papers/arxiv_2603_03632/Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Function MeasureTheory Metric NormedSpace ODE Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_03632

section RegularityAndInvariance

/-- Continuity of `rieGrad φ` when `φ` is `C¹`. -/
theorem continuous_rieGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (rieGrad φ) :=
  (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

/-- Continuity of `normalizedControlDir Bᵢ hᵢ` at every point `xᵢ` where `hᵢ` is `C¹` and
`Bᵢ* ∇hᵢ(xᵢ) ≠ 0`. -/
theorem continuousAt_normalizedControlDir {Eᵢ Uᵢ : Type*}
    [NormedAddCommGroup Eᵢ] [InnerProductSpace ℝ Eᵢ] [FiniteDimensional ℝ Eᵢ]
    [NormedAddCommGroup Uᵢ] [InnerProductSpace ℝ Uᵢ] [FiniteDimensional ℝ Uᵢ]
    (Bᵢ : Uᵢ →L[ℝ] Eᵢ) {hᵢ : Eᵢ → ℝ} (hh : ContDiff ℝ 1 hᵢ) {xi : Eᵢ}
    (ha : controlLieVec Bᵢ hᵢ xi ≠ 0) :
    ContinuousAt (normalizedControlDir Bᵢ hᵢ) xi := by
  have ha_cont : Continuous (controlLieVec Bᵢ hᵢ) :=
    Bᵢ.adjoint.continuous.comp (continuous_rieGrad hh)
  have hne : ‖controlLieVec Bᵢ hᵢ xi‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hinv_cont : ContinuousAt (fun v : Uᵢ ↦ (‖v‖ ^ 2)⁻¹ • v) (controlLieVec Bᵢ hᵢ xi) :=
    ((continuous_norm.pow 2).continuousAt.inv₀ hne).smul continuousAt_id
  exact hinv_cont.comp ha_cont.continuousAt

/-- Smoothness (`C¹`) of `rieGrad hᵢ` when `hᵢ` is `C²`. -/
theorem contDiff_rieGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {φ : H → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (rieGrad φ) := by
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ φ) := by
    simpa using (contDiff_succ_iff_fderiv (n := 1)).mp hφ |>.2
  exact
    (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      hfderiv

/-- Continuous differentiability (`C¹`) of `normalizedControlDir Bᵢ hᵢ` at every point `xᵢ` where
`hᵢ` is `C²` and `Bᵢ* ∇hᵢ(xᵢ) ≠ 0`. -/
theorem contDiffAt_normalizedControlDir {Eᵢ Uᵢ : Type*}
    [NormedAddCommGroup Eᵢ] [InnerProductSpace ℝ Eᵢ] [FiniteDimensional ℝ Eᵢ]
    [NormedAddCommGroup Uᵢ] [InnerProductSpace ℝ Uᵢ] [FiniteDimensional ℝ Uᵢ]
    (Bᵢ : Uᵢ →L[ℝ] Eᵢ) {hᵢ : Eᵢ → ℝ} (hh : ContDiff ℝ 2 hᵢ) {xi : Eᵢ}
    (ha : controlLieVec Bᵢ hᵢ xi ≠ 0) :
    ContDiffAt ℝ 1 (normalizedControlDir Bᵢ hᵢ) xi := by
  have ha_c1 : ContDiff ℝ 1 (controlLieVec Bᵢ hᵢ) :=
    Bᵢ.adjoint.contDiff.comp (contDiff_rieGrad hh)
  have hnorm_sq : (fun v : Uᵢ ↦ (‖v‖ ^ 2)⁻¹ • v) =
      fun v : Uᵢ ↦ (⟪v, v⟫_ℝ)⁻¹ • v := by
    ext v
    rw [real_inner_self_eq_norm_sq]
  have hinv_c1 : ContDiffAt ℝ 1 (fun v : Uᵢ ↦ (‖v‖ ^ 2)⁻¹ • v) (controlLieVec Bᵢ hᵢ xi) := by
    rw [hnorm_sq]
    have hne : ⟪controlLieVec Bᵢ hᵢ xi, controlLieVec Bᵢ hᵢ xi⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    let dualMap : Uᵢ →L[ℝ] (Uᵢ →L[ℝ] ℝ) :=
      (InnerProductSpace.toDual ℝ Uᵢ).toContinuousLinearEquiv.toContinuousLinearMap
    have hquad : ContDiff ℝ 1 (fun v : Uᵢ ↦ ⟪v, v⟫_ℝ) := by
      have heq : (fun v : Uᵢ ↦ ⟪v, v⟫_ℝ) = fun v : Uᵢ ↦ dualMap v v := by
        ext v
        have hsym :=
          InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Uᵢ)
            (x := v) (y := (InnerProductSpace.toDual ℝ Uᵢ) v)
        rw [LinearIsometryEquiv.symm_apply_apply] at hsym
        exact hsym
      rw [heq]
      exact dualMap.contDiff.clm_apply contDiff_id
    exact (hquad.contDiffAt.inv hne).smul contDiffAt_id
  exact hinv_c1.comp xi ha_c1.contDiffAt

private lemma exists_lipschitzOnWith_inner {X H : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : X → H} {x₀ : X}
    (hu : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀, LipschitzOnWith C u s)
    (hv : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀, LipschitzOnWith C v s) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀, LipschitzOnWith C (fun x ↦ ⟪u x, v x⟫_ℝ) s := by
  obtain ⟨Cu, su, hsu, hlu⟩ := hu
  obtain ⟨Cv, sv, hsv, hlv⟩ := hv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hsu hsv)
  let rnn : ℝ≥0 := ⟨r, hr.le⟩
  refine ⟨Cu * (‖v x₀‖₊ + Cv * rnn) + (‖u x₀‖₊ + Cu * rnn) * Cv,
    Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hxu : x ∈ su := (hball hx).1
  have hyu : y ∈ su := (hball hy).1
  have hxv : x ∈ sv := (hball hx).2
  have hyv : y ∈ sv := (hball hy).2
  have hx0u : x₀ ∈ su := (hball (Metric.mem_ball_self hr)).1
  have hx0v : x₀ ∈ sv := (hball (Metric.mem_ball_self hr)).2
  have hux : ‖u x - u y‖ ≤ (Cu : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hlu.dist_le_mul x hxu y hyu
  have hvx : ‖v x - v y‖ ≤ (Cv : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hlv.dist_le_mul x hxv y hyv
  have hbu : ‖u y‖ ≤ ‖u x₀‖ + (Cu : ℝ) * r := by
    have h1 : ‖u y - u x₀‖ ≤ (Cu : ℝ) * ‖y - x₀‖ := by
      simpa only [dist_eq_norm] using hlu.dist_le_mul y hyu x₀ hx0u
    have h2 : ‖y - x₀‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hy).le
    calc ‖u y‖ = ‖u x₀ + (u y - u x₀)‖ := by abel_nf
      _ ≤ ‖u x₀‖ + ‖u y - u x₀‖ := norm_add_le _ _
      _ ≤ ‖u x₀‖ + (Cu : ℝ) * r := add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left h2 Cu.2))
  have hbv : ‖v x‖ ≤ ‖v x₀‖ + (Cv : ℝ) * r := by
    have h1 : ‖v x - v x₀‖ ≤ (Cv : ℝ) * ‖x - x₀‖ := by
      simpa only [dist_eq_norm] using hlv.dist_le_mul x hxv x₀ hx0v
    have h2 : ‖x - x₀‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hx).le
    calc ‖v x‖ = ‖v x₀ + (v x - v x₀)‖ := by abel_nf
      _ ≤ ‖v x₀‖ + ‖v x - v x₀‖ := norm_add_le _ _
      _ ≤ ‖v x₀‖ + (Cv : ℝ) * r := add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left h2 Cv.2))
  rw [Real.dist_eq, dist_eq_norm]
  have hdiff : ⟪u x, v x⟫_ℝ - ⟪u y, v y⟫_ℝ = ⟪u x - u y, v x⟫_ℝ + ⟪u y, v x - v y⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [hdiff]
  calc |⟪u x - u y, v x⟫_ℝ + ⟪u y, v x - v y⟫_ℝ|
    _ ≤ |⟪u x - u y, v x⟫_ℝ| + |⟪u y, v x - v y⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖u x - u y‖ * ‖v x‖ + ‖u y‖ * ‖v x - v y‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ((Cu : ℝ) * ‖x - y‖) * (‖v x₀‖ + (Cv : ℝ) * r) +
          (‖u x₀‖ + (Cu : ℝ) * r) * ((Cv : ℝ) * ‖x - y‖) := by
        gcongr
    _ = ((Cu * (‖v x₀‖₊ + Cv * rnn) + (‖u x₀‖₊ + Cu * rnn) * Cv : ℝ≥0) : ℝ) * ‖x - y‖ := by
        simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm]
        have hrnn : (rnn : ℝ) = r := rfl
        rw [hrnn]
        ring

private lemma exists_lipschitzOnWith_smul {X H : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : X → ℝ} {d : X → H} {x₀ : X}
    (hφ : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀, LipschitzOnWith C φ s)
    (hd : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀, LipschitzOnWith C d s) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀, LipschitzOnWith C (fun x ↦ φ x • d x) s := by
  obtain ⟨Cφ, sφ, hsφ, hlφ⟩ := hφ
  obtain ⟨Cd, sd, hsd, hld⟩ := hd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hsφ hsd)
  let rnn : ℝ≥0 := ⟨r, hr.le⟩
  refine ⟨Cφ * (‖d x₀‖₊ + Cd * rnn) + (‖φ x₀‖₊ + Cφ * rnn) * Cd,
    Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hxφ : x ∈ sφ := (hball hx).1
  have hyφ : y ∈ sφ := (hball hy).1
  have hxd : x ∈ sd := (hball hx).2
  have hyd : y ∈ sd := (hball hy).2
  have hx0φ : x₀ ∈ sφ := (hball (Metric.mem_ball_self hr)).1
  have hx0d : x₀ ∈ sd := (hball (Metric.mem_ball_self hr)).2
  have hφx : |φ x - φ y| ≤ (Cφ : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hlφ.dist_le_mul x hxφ y hyφ
  have hdx : ‖d x - d y‖ ≤ (Cd : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hld.dist_le_mul x hxd y hyd
  have hbφ : |φ y| ≤ |φ x₀| + (Cφ : ℝ) * r := by
    have h1 : |φ y - φ x₀| ≤ (Cφ : ℝ) * ‖y - x₀‖ := by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hlφ.dist_le_mul y hyφ x₀ hx0φ
    have h2 : ‖y - x₀‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hy).le
    calc |φ y| = |φ x₀ + (φ y - φ x₀)| := by ring_nf
      _ ≤ |φ x₀| + |φ y - φ x₀| := abs_add_le _ _
      _ ≤ |φ x₀| + (Cφ : ℝ) * r := add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left h2 Cφ.2))
  have hbd : ‖d x‖ ≤ ‖d x₀‖ + (Cd : ℝ) * r := by
    have h1 : ‖d x - d x₀‖ ≤ (Cd : ℝ) * ‖x - x₀‖ := by
      simpa only [dist_eq_norm] using hld.dist_le_mul x hxd x₀ hx0d
    have h2 : ‖x - x₀‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hx).le
    calc ‖d x‖ = ‖d x₀ + (d x - d x₀)‖ := by abel_nf
      _ ≤ ‖d x₀‖ + ‖d x - d x₀‖ := norm_add_le _ _
      _ ≤ ‖d x₀‖ + (Cd : ℝ) * r := add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left h2 Cd.2))
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : φ x • d x - φ y • d y = (φ x - φ y) • d x + φ y • (d x - d y) := by
    rw [sub_smul, smul_sub]
    abel
  rw [hdiff]
  calc ‖(φ x - φ y) • d x + φ y • (d x - d y)‖
    _ ≤ ‖(φ x - φ y) • d x‖ + ‖φ y • (d x - d y)‖ := norm_add_le _ _
    _ = |φ x - φ y| * ‖d x‖ + |φ y| * ‖d x - d y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ((Cφ : ℝ) * ‖x - y‖) * (‖d x₀‖ + (Cd : ℝ) * r) +
          (|φ x₀| + (Cφ : ℝ) * r) * ((Cd : ℝ) * ‖x - y‖) := by
        gcongr
    _ = ((Cφ * (‖d x₀‖₊ + Cd * rnn) + (‖φ x₀‖₊ + Cφ * rnn) * Cd : ℝ≥0) : ℝ) * ‖x - y‖ := by
        simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
        have hrnn : (rnn : ℝ) = r := rfl
        rw [hrnn]
        ring

private lemma lipschitzWith_max_zero_neg : LipschitzWith 1 (fun r : ℝ ↦ max 0 (-r)) := by
  refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hle : ∀ a b : ℝ, max 0 (-a) - max 0 (-b) ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 (-a) with ha | ha <;> rcases le_total 0 (-b) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
      linarith [neg_le_abs (a - b)]
    · rw [max_eq_right ha, max_eq_left hb]
      linarith [neg_le_abs (a - b)]
    · rw [max_eq_left ha, max_eq_right hb]
      linarith [abs_nonneg (a - b)]
    · rw [max_eq_left ha, max_eq_left hb, sub_self]
      exact abs_nonneg _
  exact abs_sub_le_iff.mpr ⟨hle r₁ r₂, by rw [abs_sub_comm]; exact hle r₂ r₁⟩

private lemma exists_lipschitzOnWith_proj {N : ℕ} {E : Fin N → Type*} {Y : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [NormedAddCommGroup Y]
    (νE : Seminorm ℝ (∀ i, E i)) [IsDefiniteSeminorm νE]
    {x₀ : WithNorm (∀ j, E j) νE} {i : Fin N} (φ : E i → Y)
    (hφ : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 (x₀.val i), LipschitzOnWith C φ s) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ φ (y.val i)) s := by
  obtain ⟨Cφ, sφ, hsφ, hlφ⟩ := hφ
  let L : WithNorm (∀ j, E j) νE →L[ℝ] E i :=
    let lm : WithNorm (∀ j, E j) νE →ₗ[ℝ] E i :=
      { toFun := fun y ↦ y.val i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
  refine ⟨Cφ * ‖L‖₊, (fun y : WithNorm (∀ j, E j) νE ↦ y.val i) ⁻¹' sφ,
    L.continuous.continuousAt.preimage_mem_nhds hsφ,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have h1 := hlφ.dist_le_mul (y.val i) hy (z.val i) hz
  have h2 := L.lipschitzWith.dist_le_mul y z
  calc dist (φ (y.val i)) (φ (z.val i))
    _ ≤ (Cφ : ℝ) * dist (L y) (L z) := h1
    _ ≤ (Cφ : ℝ) * ((‖L‖₊ : ℝ) * dist y z) := mul_le_mul_of_nonneg_left h2 Cφ.2
    _ = ((Cφ * ‖L‖₊ : ℝ≥0) : ℝ) * dist y z := by push_cast; ring

/-- Local Lipschitz continuity of `staticFilterSub νE f B κ w h α i` at every point `x₀ ∈ D`
under `IsStrongWellPosedFilter`, `C²` barrier functions, and locally Lipschitz `f`, `κ`, `α`. -/
theorem exists_lipschitzOnWith_staticFilterSub {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D : Set (WithNorm (∀ i, E i) νE)}
    (hf : ∀ i : Fin N, ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) s)
    (hκ : ∀ i : Fin N, ∀ xi : E i, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 xi, LipschitzOnWith C (κ i) s)
    (hh : ∀ i : Fin N, ContDiff ℝ 2 (h i))
    (hα : ∀ i : Fin N, ∀ r : ℝ, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 r, LipschitzOnWith C (α i) s)
    (hstrong : IsStrongWellPosedFilter νE f B κ w h α D)
    {x₀ : WithNorm (∀ i, E i) νE} (hx₀ : x₀ ∈ D) (i : Fin N) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀, LipschitzOnWith C (staticFilterSub νE f B κ w h α i) s := by
  let proj : WithNorm (∀ j, E j) νE → E i := fun y ↦ y.val i
  have hproj_cont : Continuous proj := by
    let lm : WithNorm (∀ j, E j) νE →ₗ[ℝ] E i :=
      { toFun := proj, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact lm.continuous_of_finiteDimensional
  have hgrad : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ rieGrad (h i) (proj y)) s :=
    exists_lipschitzOnWith_proj νE (rieGrad (h i))
      (contDiff_rieGrad (hh i)).contDiffAt.exists_lipschitzOnWith
  have hdir : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C
        (fun y : WithNorm (∀ j, E j) νE ↦ normalizedControlDir (B i) (h i) (proj y)) s :=
    exists_lipschitzOnWith_proj νE (normalizedControlDir (B i) (h i))
      (contDiffAt_normalizedControlDir (B i) (hh i)
        (hstrong.2 x₀ hx₀ i)).exists_lipschitzOnWith
  have hκ_loc : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ κ i (proj y)) s :=
    exists_lipschitzOnWith_proj νE (κ i) (hκ i (x₀.val i))
  have hBκ_loc : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ B i (κ i (proj y))) s := by
    obtain ⟨Cκ, sκ, hsκ, hlκ⟩ := hκ_loc
    exact ⟨‖B i‖₊ * Cκ, sκ, hsκ, (B i).lipschitzWith.lipschitzOnWith.comp hlκ (mapsTo_image _ _)⟩
  have hdrift_loc : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C
        (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val + B i (κ i (y.val i)) + w i) s := by
    obtain ⟨Cf, sf, hsf, hlf⟩ := hf i x₀ hx₀
    obtain ⟨CBκ, sBκ, hsBκ, hlBκ⟩ := hBκ_loc
    refine ⟨Cf + CBκ, sf ∩ sBκ, Filter.inter_mem hsf hsBκ,
      LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    have h1 := hlf.dist_le_mul y hy.1 z hz.1
    have h2 := hlBκ.dist_le_mul y hy.2 z hz.2
    rw [dist_eq_norm, dist_eq_norm] at h1 h2 ⊢
    have hsub : (f i y.val + B i (κ i (y.val i)) + w i) -
        (f i z.val + B i (κ i (z.val i)) + w i) =
        (f i y.val - f i z.val) + (B i (κ i (y.val i)) - B i (κ i (z.val i))) := by abel
    rw [hsub]
    calc ‖(f i y.val - f i z.val) + (B i (κ i (y.val i)) - B i (κ i (z.val i)))‖
      _ ≤ ‖f i y.val - f i z.val‖ + ‖B i (κ i (y.val i)) - B i (κ i (z.val i))‖ :=
          norm_add_le _ _
      _ ≤ (Cf : ℝ) * ‖y - z‖ + (CBκ : ℝ) * ‖y - z‖ := add_le_add h1 h2
      _ = ((Cf + CBκ : ℝ≥0) : ℝ) * ‖y - z‖ := by push_cast; ring
  have hinner_loc := exists_lipschitzOnWith_inner hgrad hdrift_loc
  have hh_loc : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ h i (proj y)) s :=
    exists_lipschitzOnWith_proj νE (h i)
      ((hh i).of_le (by norm_num)).contDiffAt.exists_lipschitzOnWith
  have hαh_loc : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ α i (h i (proj y))) s := by
    obtain ⟨Ch, sh, hsh, hlh⟩ := hh_loc
    obtain ⟨Cα, sα, hsα, hlα⟩ := hα i (h i (x₀.val i))
    have hh_cont : ContinuousAt (fun y : WithNorm (∀ j, E j) νE ↦ h i (proj y)) x₀ :=
      ((hh i).continuous.comp hproj_cont).continuousAt
    refine ⟨Cα * Ch, sh ∩ (fun y ↦ h i (proj y)) ⁻¹' sα,
      Filter.inter_mem hsh (hh_cont.preimage_mem_nhds hsα),
      LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    have h1 := hlα.dist_le_mul (h i (proj y)) hy.2 (h i (proj z)) hz.2
    have h2 := hlh.dist_le_mul y hy.1 z hz.1
    calc dist (α i (h i (proj y))) (α i (h i (proj z)))
      _ ≤ (Cα : ℝ) * dist (h i (proj y)) (h i (proj z)) := h1
      _ ≤ (Cα : ℝ) * ((Ch : ℝ) * dist y z) := mul_le_mul_of_nonneg_left h2 Cα.2
      _ = ((Cα * Ch : ℝ≥0) : ℝ) * dist y z := by push_cast; ring
  have hη_loc : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (cbfResidual νE f B κ w h α i) s := by
    obtain ⟨C1, s1, hs1, hl1⟩ := hinner_loc
    obtain ⟨C2, s2, hs2, hl2⟩ := hαh_loc
    refine ⟨C1 + C2, s1 ∩ s2, Filter.inter_mem hs1 hs2,
      LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
    have h1 := hl1.dist_le_mul y hy.1 z hz.1
    have h2 := hl2.dist_le_mul y hy.2 z hz.2
    rw [Real.dist_eq, dist_eq_norm] at h1 h2 ⊢
    simp only [cbfResidual_apply]
    calc |(⟪rieGrad (h i) (y.val i), f i y.val + B i (κ i (y.val i)) + w i⟫_ℝ +
            α i (h i (y.val i))) -
          (⟪rieGrad (h i) (z.val i), f i z.val + B i (κ i (z.val i)) + w i⟫_ℝ +
            α i (h i (z.val i)))|
      _ ≤ |⟪rieGrad (h i) (y.val i), f i y.val + B i (κ i (y.val i)) + w i⟫_ℝ -
            ⟪rieGrad (h i) (z.val i), f i z.val + B i (κ i (z.val i)) + w i⟫_ℝ| +
          |α i (h i (y.val i)) - α i (h i (z.val i))| := by
          rw [show (⟪rieGrad (h i) (y.val i), f i y.val + B i (κ i (y.val i)) + w i⟫_ℝ +
              α i (h i (y.val i))) -
            (⟪rieGrad (h i) (z.val i), f i z.val + B i (κ i (z.val i)) + w i⟫_ℝ +
              α i (h i (z.val i))) =
            (⟪rieGrad (h i) (y.val i), f i y.val + B i (κ i (y.val i)) + w i⟫_ℝ -
              ⟪rieGrad (h i) (z.val i), f i z.val + B i (κ i (z.val i)) + w i⟫_ℝ) +
            (α i (h i (y.val i)) - α i (h i (z.val i))) by ring]
          exact abs_add_le _ _
      _ ≤ (C1 : ℝ) * ‖y - z‖ + (C2 : ℝ) * ‖y - z‖ := add_le_add h1 h2
      _ = ((C1 + C2 : ℝ≥0) : ℝ) * ‖y - z‖ := by push_cast; ring
  have hrelu_loc : ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦
        max 0 (-cbfResidual νE f B κ w h α i y)) s := by
    obtain ⟨Cη, sη, hsη, hlη⟩ := hη_loc
    exact ⟨1 * Cη, sη, hsη,
      lipschitzWith_max_zero_neg.lipschitzOnWith.comp hlη (mapsTo_image _ _)⟩
  exact exists_lipschitzOnWith_smul hrelu_loc hdir

private lemma exists_lipschitzOnWith_pi_to_withNorm {N : ℕ} {U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {X : Type*} [NormedAddCommGroup X]
    {φ : X → WithNorm (∀ i, U i) νU} {x₀ : X}
    (hcomp : ∀ i : Fin N, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (fun x ↦ (φ x).val i) s) :
    ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀, LipschitzOnWith C φ s := by
  choose C s hs hl using hcomp
  let e := WithNorm.equivCLE (∀ i, U i) νU
  let esymm : (∀ i, U i) →L[ℝ] WithNorm (∀ i, U i) νU :=
    (e.symm : (∀ i, U i) →L[ℝ] WithNorm (∀ i, U i) νU)
  refine ⟨‖esymm‖₊ * (Finset.univ.sup C),
    ⋂ i : Fin N, s i, Filter.iInter_mem.mpr hs,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hpi : dist (e (φ x)) (e (φ y)) ≤ ((Finset.univ.sup C : ℝ≥0) : ℝ) * dist x y := by
    rw [dist_eq_norm (e (φ x)) (e (φ y)), Pi.norm_def, ← coe_nndist x y, ← NNReal.coe_mul,
      NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    have hxi : x ∈ s i := Set.mem_iInter.mp hx i
    have hyi : y ∈ s i := Set.mem_iInter.mp hy i
    have hi : dist ((φ x).val i) ((φ y).val i) ≤ (C i : ℝ) * dist x y :=
      (hl i).dist_le_mul x hxi y hyi
    have hi_nn : ‖(φ x).val i - (φ y).val i‖₊ ≤ C i * nndist x y := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, ← dist_eq_norm, NNReal.coe_mul, coe_nndist]
      exact hi
    exact hi_nn.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup (Finset.mem_univ i)) (zero_le : (0 : ℝ≥0) ≤ _))
  have hes : ∀ z : WithNorm (∀ i, U i) νU, esymm (e z) = z :=
    fun z ↦ e.symm_apply_apply z
  calc dist (φ x) (φ y)
    _ = dist (esymm (e (φ x))) (esymm (e (φ y))) := by rw [hes (φ x), hes (φ y)]
    _ ≤ ‖esymm‖ * dist (e (φ x)) (e (φ y)) := esymm.lipschitzWith.dist_le_mul _ _
    _ ≤ ‖esymm‖ * (((Finset.univ.sup C : ℝ≥0) : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left hpi (norm_nonneg _)
    _ = ((‖esymm‖₊ * (Finset.univ.sup C) : ℝ≥0) : ℝ) * dist x y := by
        rw [NNReal.coe_mul, coe_nnNorm]
        ring

/-- **Continuity of `staticFilter` on `D`** under `IsStrongWellPosedFilter`, `C¹` barrier
functions, and continuous `f`, `κ`, `α`. -/
theorem continuousOn_staticFilter {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D : Set (WithNorm (∀ i, E i) νE)}
    (hf : ∀ i : Fin N, ContinuousOn (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) D)
    (hκ : ∀ i : Fin N, Continuous (κ i))
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hα : ∀ i : Fin N, Continuous (α i))
    (hstrong : IsStrongWellPosedFilter νE f B κ w h α D) :
    ContinuousOn (staticFilter νE νU f B κ w h α) D := by
  let eU := WithNorm.equivCLE (∀ i, U i) νU
  let esymm : (∀ i, U i) →L[ℝ] WithNorm (∀ i, U i) νU :=
    (eU.symm : (∀ i, U i) →L[ℝ] WithNorm (∀ i, U i) νU)
  have heq : staticFilter νE νU f B κ w h α =
      fun y ↦ esymm (fun i ↦ staticFilterSub νE f B κ w h α i y) := by
    ext y i
    rfl
  rw [heq]
  refine esymm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i x₀ hx₀ ↦ ?_)
  let proj : WithNorm (∀ j, E j) νE →L[ℝ] E i :=
    let lm : WithNorm (∀ j, E j) νE →ₗ[ℝ] E i :=
      { toFun := fun y ↦ y.val i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
  have hgrad_c : ContinuousWithinAt
      (fun y : WithNorm (∀ j, E j) νE ↦ rieGrad (h i) (proj y)) D x₀ :=
    ((continuous_rieGrad (hh i)).comp proj.continuous).continuousWithinAt
  have hdrift_c : ContinuousWithinAt
      (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val + B i (κ i (proj y)) + w i) D x₀ :=
    ((hf i x₀ hx₀).add
      ((B i).continuous.comp ((hκ i).comp proj.continuous)).continuousWithinAt).add
      continuousWithinAt_const
  have hres_c : ContinuousWithinAt (cbfResidual νE f B κ w h α i) D x₀ :=
    (hgrad_c.inner hdrift_c).add
      (((hα i).comp ((hh i).continuous.comp proj.continuous)).continuousWithinAt)
  have hdir_c : ContinuousWithinAt
      (fun y : WithNorm (∀ j, E j) νE ↦ normalizedControlDir (B i) (h i) (proj y)) D x₀ :=
    ContinuousAt.comp_continuousWithinAt (g := normalizedControlDir (B i) (h i)) (f := proj)
      (continuousAt_normalizedControlDir (B i) (hh i) (hstrong.2 x₀ hx₀ i))
      proj.continuous.continuousWithinAt
  exact (continuousWithinAt_const.max hres_c.neg).smul hdir_c

/-- **Continuity of the filtered vector field `filteredVectorField` on `D`** under
`IsStrongWellPosedFilter`, `C¹` barrier functions, and continuous `f`, `κ`, `α`. -/
theorem continuousOn_filteredVectorField {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D : Set (WithNorm (∀ i, E i) νE)}
    (hf : ∀ i : Fin N, ContinuousOn (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) D)
    (hκ : ∀ i : Fin N, Continuous (κ i))
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hα : ∀ i : Fin N, Continuous (α i))
    (hstrong : IsStrongWellPosedFilter νE f B κ w h α D) :
    ContinuousOn (filteredVectorField νE νU f B κ w h α) D := by
  let eE := WithNorm.equivCLE (∀ i, E i) νE
  let esymmE : (∀ i, E i) →L[ℝ] WithNorm (∀ i, E i) νE :=
    (eE.symm : (∀ i, E i) →L[ℝ] WithNorm (∀ i, E i) νE)
  have hnom_eq : nominalField νE f (fun i ↦ (B i).toLinearMap) κ =
      fun y ↦ esymmE (fun i ↦ f i y.val + B i (κ i (y.val i))) := by
    ext y i
    rfl
  have hnom_c : ContinuousOn (nominalField νE f (fun i ↦ (B i).toLinearMap) κ) D := by
    rw [hnom_eq]
    refine esymmE.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
    let proj : WithNorm (∀ j, E j) νE →L[ℝ] E i :=
      let lm : WithNorm (∀ j, E j) νE →ₗ[ℝ] E i :=
        { toFun := fun y ↦ y.val i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
    exact (hf i).add ((B i).continuous.comp ((hκ i).comp proj.continuous)).continuousOn
  have hs_c := continuousOn_staticFilter νU hf hκ hh hα hstrong
  have heq : filteredVectorField νE νU f B κ w h α =
      fun y ↦ nominalField νE f (fun i ↦ (B i).toLinearMap) κ y +
        blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α y) + ⟨w⟩ := rfl
  rw [heq]
  exact (hnom_c.add ((blockDiagCLM νU νE B).continuous.comp_continuousOn hs_c)).add
    continuousOn_const

/-- **Local Lipschitz continuity of `staticFilter` on `D`**: under `IsStrongWellPosedFilter`,
`C²` barrier functions, and locally Lipschitz `f`, `κ`, `α`, `staticFilter` is locally Lipschitz
around every `x₀ ∈ D`. -/
theorem locallyLipschitzOn_staticFilter {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D : Set (WithNorm (∀ i, E i) νE)}
    (hf : ∀ i : Fin N, ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) s)
    (hκ : ∀ i : Fin N, ∀ xi : E i, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 xi, LipschitzOnWith C (κ i) s)
    (hh : ∀ i : Fin N, ContDiff ℝ 2 (h i))
    (hα : ∀ i : Fin N, ∀ r : ℝ, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 r, LipschitzOnWith C (α i) s)
    (hstrong : IsStrongWellPosedFilter νE f B κ w h α D) :
    ∀ x₀ ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (staticFilter νE νU f B κ w h α) s := by
  intro x₀ hx₀
  exact exists_lipschitzOnWith_pi_to_withNorm νU
    (exists_lipschitzOnWith_staticFilterSub hf hκ hh hα hstrong hx₀)

/-- Local Lipschitz continuity of the nominal closed-loop vector field
`nominalField νE f (fun i ↦ (B i).toLinearMap) κ` on `D`. -/
theorem locallyLipschitzOn_nominalField {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) [IsDefiniteSeminorm νE]
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (D : Set (WithNorm (∀ i, E i) νE))
    (hf : ∀ i : Fin N, ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) s)
    (hκ : ∀ i : Fin N, ∀ xi : E i, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 xi, LipschitzOnWith C (κ i) s) :
    ∀ x₀ ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (nominalField νE f (fun i ↦ (B i).toLinearMap) κ) s := by
  intro x₀ hx₀
  refine exists_lipschitzOnWith_pi_to_withNorm νE fun i ↦ ?_
  let proj : WithNorm (∀ j, E j) νE → E i := fun y ↦ y.val i
  let L : WithNorm (∀ j, E j) νE →L[ℝ] E i :=
    let lm : WithNorm (∀ j, E j) νE →ₗ[ℝ] E i :=
      { toFun := proj, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
  obtain ⟨Cf, sf, hsf, hlf⟩ := hf i x₀ hx₀
  obtain ⟨Cκ, sκ, hsκ, hlκ⟩ := hκ i (x₀.val i)
  refine ⟨Cf + ‖B i‖₊ * (Cκ * ‖L‖₊), sf ∩ proj ⁻¹' sκ,
    Filter.inter_mem hsf (L.continuous.continuousAt.preimage_mem_nhds hsκ),
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have h1 := hlf.dist_le_mul y hy.1 z hz.1
  have h2 : ‖B i (κ i (y.val i)) - B i (κ i (z.val i))‖ ≤
      ((‖B i‖₊ * (Cκ * ‖L‖₊) : ℝ≥0) : ℝ) * ‖y - z‖ := by
    have hκ_yz := hlκ.dist_le_mul (proj y) hy.2 (proj z) hz.2
    have hL_yz := L.lipschitzWith.dist_le_mul y z
    rw [dist_eq_norm, dist_eq_norm] at hκ_yz
    rw [dist_eq_norm, dist_eq_norm, coe_nnNorm] at hL_yz
    calc ‖B i (κ i (y.val i)) - B i (κ i (z.val i))‖
      _ = ‖B i (κ i (proj y) - κ i (proj z))‖ := by rw [map_sub]
      _ ≤ ‖B i‖ * ‖κ i (proj y) - κ i (proj z)‖ := (B i).le_opNorm _
      _ ≤ ‖B i‖ * ((Cκ : ℝ) * ‖proj y - proj z‖) :=
          mul_le_mul_of_nonneg_left hκ_yz (norm_nonneg _)
      _ ≤ ‖B i‖ * ((Cκ : ℝ) * (‖L‖ * ‖y - z‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_yz Cκ.2) (norm_nonneg _)
      _ = ((‖B i‖₊ * (Cκ * ‖L‖₊) : ℝ≥0) : ℝ) * ‖y - z‖ := by
          rw [NNReal.coe_mul, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
          ring
  rw [dist_eq_norm] at h1 ⊢
  simp only [nominalField_apply]
  have hsub : (f i y.val + (B i).toLinearMap (κ i (y.val i))) -
      (f i z.val + (B i).toLinearMap (κ i (z.val i))) =
      (f i y.val - f i z.val) + (B i (κ i (y.val i)) - B i (κ i (z.val i))) := by
    simp; abel
  rw [hsub]
  calc ‖(f i y.val - f i z.val) + (B i (κ i (y.val i)) - B i (κ i (z.val i)))‖
    _ ≤ ‖f i y.val - f i z.val‖ + ‖B i (κ i (y.val i)) - B i (κ i (z.val i))‖ :=
        norm_add_le _ _
    _ ≤ (Cf : ℝ) * ‖y - z‖ + ((‖B i‖₊ * (Cκ * ‖L‖₊) : ℝ≥0) : ℝ) * ‖y - z‖ :=
        add_le_add h1 h2
    _ = ((Cf + ‖B i‖₊ * (Cκ * ‖L‖₊) : ℝ≥0) : ℝ) * ‖y - z‖ := by
        rw [NNReal.coe_add]
        ring

/-- **Local Lipschitz continuity of the filtered vector field `filteredVectorField` on `D`**. -/
theorem locallyLipschitzOn_filteredVectorField {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D : Set (WithNorm (∀ i, E i) νE)}
    (hf : ∀ i : Fin N, ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) s)
    (hκ : ∀ i : Fin N, ∀ xi : E i, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 xi, LipschitzOnWith C (κ i) s)
    (hh : ∀ i : Fin N, ContDiff ℝ 2 (h i))
    (hα : ∀ i : Fin N, ∀ r : ℝ, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 r, LipschitzOnWith C (α i) s)
    (hstrong : IsStrongWellPosedFilter νE f B κ w h α D) :
    ∀ x₀ ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith C (filteredVectorField νE νU f B κ w h α) s := by
  intro x₀ hx₀
  obtain ⟨Cs, ss, hss, hls⟩ := locallyLipschitzOn_staticFilter νU hf hκ hh hα hstrong x₀ hx₀
  obtain ⟨Cn, sn, hsn, hln⟩ := locallyLipschitzOn_nominalField νE f B κ D hf hκ x₀ hx₀
  refine ⟨Cn + ‖blockDiagCLM νU νE B‖₊ * Cs, sn ∩ ss, Filter.inter_mem hsn hss,
    LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have h1 := hln.dist_le_mul y hy.1 z hz.1
  have h2 := ((blockDiagCLM νU νE B).lipschitzWith.lipschitzOnWith.comp hls
    (mapsTo_image _ _)).dist_le_mul y hy.2 z hz.2
  rw [dist_eq_norm] at h1 h2 ⊢
  simp only [filteredVectorField_def, Function.comp_apply] at h2 ⊢
  have hsub : (nominalField νE f (fun i ↦ (B i).toLinearMap) κ y +
      blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α y) + ⟨w⟩) -
      (nominalField νE f (fun i ↦ (B i).toLinearMap) κ z +
      blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α z) + ⟨w⟩) =
      (nominalField νE f (fun i ↦ (B i).toLinearMap) κ y -
      nominalField νE f (fun i ↦ (B i).toLinearMap) κ z) +
      (blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α y) -
      blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α z)) := by abel
  rw [hsub]
  calc ‖(nominalField νE f (fun i ↦ (B i).toLinearMap) κ y -
        nominalField νE f (fun i ↦ (B i).toLinearMap) κ z) +
        (blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α y) -
        blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α z))‖
    _ ≤ ‖nominalField νE f (fun i ↦ (B i).toLinearMap) κ y -
          nominalField νE f (fun i ↦ (B i).toLinearMap) κ z‖ +
        ‖blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α y) -
          blockDiagCLM νU νE B (staticFilter νE νU f B κ w h α z)‖ := norm_add_le _ _
    _ ≤ (Cn : ℝ) * ‖y - z‖ + ((‖blockDiagCLM νU νE B‖₊ * Cs : ℝ≥0) : ℝ) * ‖y - z‖ :=
        add_le_add h1 h2
    _ = ((Cn + ‖blockDiagCLM νU νE B‖₊ * Cs : ℝ≥0) : ℝ) * ‖y - z‖ := by push_cast; ring

/-- On every compact subset `X ⊆ D`, `staticFilter` is globally `LipschitzOnWith l_sx ... X`
for some finite Lipschitz constant `l_sx : ℝ≥0`. -/
theorem exists_lipschitzOnWith_staticFilter_of_isCompact {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    {D X : Set (WithNorm (∀ i, E i) νE)} (hXD : X ⊆ D) (hX : IsCompact X)
    (hf : ∀ i : Fin N, ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x,
      LipschitzOnWith C (fun y : WithNorm (∀ j, E j) νE ↦ f i y.val) s)
    (hκ : ∀ i : Fin N, ∀ xi : E i, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 xi, LipschitzOnWith C (κ i) s)
    (hh : ∀ i : Fin N, ContDiff ℝ 2 (h i))
    (hα : ∀ i : Fin N, ∀ r : ℝ, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 r, LipschitzOnWith C (α i) s)
    (hstrong : IsStrongWellPosedFilter νE f B κ w h α D) :
    ∃ l_sx : ℝ≥0, LipschitzOnWith l_sx (staticFilter νE νU f B κ w h α) X := by
  have hloc : LocallyLipschitzOn X (staticFilter νE νU f B κ w h α) := by
    intro x hx
    obtain ⟨C, s, hs, hlip⟩ := locallyLipschitzOn_staticFilter νU hf hκ hh hα hstrong x (hXD hx)
    exact ⟨C, s, mem_nhdsWithin_of_mem_nhds hs, hlip⟩
  exact hloc.exists_lipschitzOnWith_of_compact hX

/-- **Forward invariance of the network safe set `networkSafeSet` under
`\eqref{eq:filtered_system}`**: for any extended class-$\mathcal{K}_\infty$ functions `αᵢ`, if the
QP is feasible on `D`, `hᵢ` are `C¹`, and `x : ℝ → WithNorm (∀ i, E i) νE` is an absolutely
continuous solution to `x'(t) = filteredVectorField (x t)` in `D` on `[t₀, t₁]` starting in
`networkSafeSet`, then `x t ∈ networkSafeSet` for all `t ∈ [t₀, t₁]`. -/
theorem networkSafeSet_forward_invariant {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    {νE : Seminorm ℝ (∀ i, E i)} [IsDefiniteSeminorm νE]
    (νU : Seminorm ℝ (∀ i, U i)) [IsDefiniteSeminorm νU]
    {f : ∀ i, (∀ j, E j) → E i} {B : ∀ i, U i →L[ℝ] E i} {κ : ∀ i, E i → U i}
    {w : ∀ i, E i} {h : ∀ i, E i → ℝ} {α : Fin N → ℝ → ℝ}
    (hα : ∀ i : Fin N, IsExtendedClassKInf (α i))
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    {D : Set (WithNorm (∀ i, E i) νE)}
    (hfeas : ∀ x ∈ D, IsQPFeasible νE f B κ w h α x)
    {x : ℝ → WithNorm (∀ i, E i) νE} {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hx_ac : AbsolutelyContinuousOnInterval x t₀ t₁)
    (hx_memD : ∀ t ∈ Icc t₀ t₁, x t ∈ D)
    (hx_ode : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      HasDerivAt x (filteredVectorField νE νU f B κ w h α (x t)) t)
    (hx₀ : x t₀ ∈ networkSafeSet νE D h) :
    ∀ t ∈ Icc t₀ t₁, x t ∈ networkSafeSet νE D h := by
  intro t ht
  refine ⟨hx_memD t ht, fun i ↦ ?_⟩
  rw [mem_localSafeSet]
  by_contra hnot
  have hneg : h i ((x t).val i) < 0 := lt_of_not_ge hnot
  let y : ℝ → ℝ := fun s ↦ h i ((x s).val i)
  have hy₀ : 0 ≤ y t₀ := (mem_networkSafeSet.mp hx₀).2 i
  have ht₀_lt_t : t₀ < t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact False.elim (lt_irrefl (0 : ℝ) (hy₀.trans_lt hneg))
    · exact hlt
  let proj : WithNorm (∀ j, E j) νE →L[ℝ] E i :=
    let lm : WithNorm (∀ j, E j) νE →ₗ[ℝ] E i :=
      { toFun := fun z ↦ z.val i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
  have hy_ac : AbsolutelyContinuousOnInterval y t₀ t₁ :=
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt
      (proj.lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac)
      fun _ _ ↦ (hh i).contDiffAt
  have hy_cont : ContinuousOn y (Icc t₀ t₁) := by
    rw [← uIcc_of_le ht₀₁]
    exact hy_ac.continuousOn
  let S₀ : Set ℝ := {s ∈ Icc t₀ t | 0 ≤ y s}
  have hS₀_ne : S₀.Nonempty := ⟨t₀, ⟨le_rfl, ht.1⟩, hy₀⟩
  have hS₀_bdd : BddAbove S₀ := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS₀_closed : IsClosed S₀ := by
    have hsub : S₀ = Icc t₀ t ∩ {s ∈ Icc t₀ t₁ | 0 ≤ y s} := by
      ext s
      simp only [S₀, mem_inter_iff, Set.mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨hs1, hs2⟩, hys⟩
        exact ⟨⟨hs1, hs2⟩, ⟨hs1, hs2.trans ht.2⟩, hys⟩
      · rintro ⟨⟨hs1, hs2⟩, _, hys⟩
        exact ⟨⟨hs1, hs2⟩, hys⟩
    rw [hsub]
    exact isClosed_Icc.inter (hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  let tstar : ℝ := sSup S₀
  have htstar_mem : tstar ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
  have htstar_lt_t : tstar < t := by
    rcases eq_or_lt_of_le htstar_mem.1.2 with heq | hlt
    · have hyt : 0 ≤ y t := heq ▸ htstar_mem.2
      exact False.elim (hneg.not_ge hyt)
    · exact hlt
  have hy_neg_on : ∀ s ∈ Ioc tstar t, y s < 0 := by
    intro s hs
    by_contra hnot_lt
    have hge : 0 ≤ y s := le_of_not_gt hnot_lt
    have hs_mem : s ∈ S₀ := ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩
    exact hs.1.not_ge (le_csSup hS₀_bdd hs_mem)
  have hsub_uicc : uIcc tstar t ⊆ uIcc t₀ t₁ := by
    rw [uIcc_of_le htstar_lt_t.le, uIcc_of_le ht₀₁]
    exact Icc_subset_Icc htstar_mem.1.1 ht.2
  have hy_sub_ac : AbsolutelyContinuousOnInterval y tstar t := hy_ac.mono hsub_uicc
  have hae_pos : ∀ᵐ s ∂volume.restrict (Ioo tstar t), 0 < deriv y s := by
    have hsub_icc : Ioo tstar t ⊆ Icc t₀ t₁ :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc htstar_mem.1.1 ht.2)
    have hae_ode_sub : ∀ᵐ s ∂volume.restrict (Ioo tstar t),
        HasDerivAt x (filteredVectorField νE νU f B κ w h α (x s)) s :=
      ae_restrict_of_ae_restrict_of_subset hsub_icc hx_ode
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_ode_sub] with s hs_ode hst
    have hs_icc : s ∈ Icc t₀ t₁ := hsub_icc hst
    have hcomp : HasDerivAt y
        (fderiv ℝ (h i) ((x s).val i) ((filteredVectorField νE νU f B κ w h α (x s)).val i)) s :=
      (hh i).differentiable one_ne_zero ((x s).val i) |>.hasFDerivAt.comp_hasDerivAt s
        (proj.hasFDerivAt.comp_hasDerivAt s (hs_ode hst))
    rw [hcomp.deriv, ← inner_rieGrad]
    have hcons := isQPConstraintSatisfied_iff.mp
      (staticFilter_feasible νU (hfeas (x s) (hx_memD s hs_icc))) i
    simp only [filteredVectorField_apply, staticFilter_apply, cbfResidual_apply,
      controlLieVec_apply, ContinuousLinearMap.adjoint_inner_left] at hcons ⊢
    have hα_neg : α i (y s) < 0 := (hα i).neg_of_neg (hy_neg_on s ⟨hst.1, hst.2.le⟩)
    have hinner_eq : ⟪rieGrad (h i) ((x s).val i),
        f i (x s).val + B i (κ i ((x s).val i)) +
          B i (staticFilterSub νE f B κ w h α i (x s)) + w i⟫_ℝ =
        ⟪rieGrad (h i) ((x s).val i), f i (x s).val + B i (κ i ((x s).val i)) + w i⟫_ℝ +
          ⟪rieGrad (h i) ((x s).val i), B i (staticFilterSub νE f B κ w h α i (x s))⟫_ℝ := by
      have hvec : f i (x s).val + B i (κ i ((x s).val i)) +
          B i (staticFilterSub νE f B κ w h α i (x s)) + w i =
          (f i (x s).val + B i (κ i ((x s).val i)) + w i) +
            B i (staticFilterSub νE f B κ w h α i (x s)) := by abel
      rw [hvec, inner_add_right]
    rw [hinner_eq]
    linarith
  have hint_ioo : IntegrableOn (deriv y) (Ioo tstar t) :=
    hy_sub_ac.intervalIntegrable_deriv.1.mono_set Ioo_subset_Ioc_self
  have hnonneg_ioo : 0 ≤ᵐ[volume.restrict (Ioo tstar t)] deriv y :=
    hae_pos.mono fun _ h ↦ h.le
  have hsupp_pos : 0 < volume (Function.support (deriv y) ∩ Ioo tstar t) := by
    by_contra h0
    have hzero : volume (Function.support (deriv y) ∩ Ioo tstar t) = 0 :=
      le_antisymm (not_lt.mp h0) bot_le
    have hae_zero : ∀ᵐ s ∂volume.restrict (Ioo tstar t), deriv y s = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      have hnull : ∀ᵐ s ∂volume, s ∉ Function.support (deriv y) ∩ Ioo tstar t := by
        rw [ae_iff]
        convert hzero using 2
        ext s
        simp
      filter_upwards [hnull] with s hs_not hst
      by_contra hne
      exact hs_not ⟨hne, hst⟩
    have hae_false : ∀ᵐ s ∂volume.restrict (Ioo tstar t), False := by
      filter_upwards [hae_pos, hae_zero] with s hp hz
      exact hp.ne' hz
    have hvol0 : volume (Ioo tstar t) = 0 := by
      simpa using ae_iff.mp hae_false
    have hvol_pos : 0 < volume (Ioo tstar t) := by simp [htstar_lt_t]
    exact hvol_pos.ne' hvol0
  have hint_pos : 0 < ∫ s in Ioo tstar t, deriv y s :=
    (setIntegral_pos_iff_support_of_nonneg_ae hnonneg_ioo hint_ioo).mpr hsupp_pos
  have hint_eq : ∫ s in tstar..t, deriv y s = ∫ s in Ioo tstar t, deriv y s := by
    rw [intervalIntegral.integral_of_le htstar_lt_t.le, integral_Ioc_eq_integral_Ioo]
  have hdiff : y t - y tstar = ∫ s in tstar..t, deriv y s := hy_sub_ac.integral_deriv_eq_sub.symm
  linarith [htstar_mem.2]

end RegularityAndInvariance

end Papers.arxiv_2603_03632
