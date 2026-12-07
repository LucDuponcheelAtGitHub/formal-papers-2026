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

public import Papers.arxiv_2603_03632.FilterRegularity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Regularity Counterexamples for `C¹` Barriers and Non-Lipschitz Comparison Functions

Provides two concrete, `sorry`-free counterexamples on genuine canonical carriers showing why
local Lipschitz continuity of the static safety filter `s(x)` (invoked via `[mestres2025regularity]`
in `main_final_long.tex`, lines 325–326) requires stronger
regularity than the paper's stated `hᵢ ∈ C¹` (line 279) and continuous extended
class-$\mathcal{K}_\infty$ `αᵢ` (line 231):

1. `Papers.arxiv_2603_03632.erratum_c1_barrier_non_lipschitz_counterexample`:
   With `C¹` (non-`C^{1,1}`) barrier `h₀(x₁, x₂) = x₁ + x₂ + (2/3) x₂ √|x₂|` and linear
   `α₀(r) = r`, the system satisfies `IsContractiveOn`, `IsStrongWellPosedFilter`, and
   `IsNetworkCBFWithAlpha`, yet `staticFilter` fails to be locally Lipschitz at
   `0 ∈ networkSafeSet`.
2. `Papers.arxiv_2603_03632.erratum_non_lipschitz_alpha_counterexample`:
   With `C^∞` linear barrier `h₀(x₀) = x₀` and continuous extended class-$\mathcal{K}_\infty$
   `α₀(r) = sign(r) √|r|`, the system satisfies `IsContractiveOn`, `IsStrongWellPosedFilter`, and
   `IsNetworkCBFWithAlpha`, yet `staticFilter` fails to be locally Lipschitz at
   `0 ∈ networkSafeSet`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric NormedSpace ODE Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_03632

section RegularityCounterexamples

private lemma norm_toLp_fin1_reg {E : Fin 1 → Type*} [∀ i, NormedAddCommGroup (E i)]
    (v : ∀ i, E i) : ‖WithLp.toLp (2 : ℝ≥0∞) v‖ = ‖v 0‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private lemma hasDerivAt_twoThirds_mul_sqrt_abs (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s * Real.sqrt |s|) (Real.sqrt |y|) y := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hev : (fun s : ℝ ↦ (2 / 3 : ℝ) * s * Real.sqrt |s|) =ᶠ[𝓝 y]
        fun s : ℝ ↦ (2 / 3 : ℝ) * s * Real.sqrt (-s) := by
      filter_upwards [Iio_mem_nhds hy_neg] with s hs
      rw [abs_of_neg hs]
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s) (2 / 3 : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (2 / 3 : ℝ)
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (-s))
        (-1 / (2 * Real.sqrt (-y))) y :=
      (hasDerivAt_id y).neg.sqrt (by linarith : -y ≠ 0)
    have hprod := hlin.mul hsqrt
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq hev
    have hpos : 0 < -y := by linarith
    have hsq : Real.sqrt (-y) * Real.sqrt (-y) = -y := Real.mul_self_sqrt hpos.le
    have hne : Real.sqrt (-y) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [abs_of_neg hy_neg]
    field_simp [hne]
    nlinarith
  · simp only [abs_zero, Real.sqrt_zero]
    rw [hasDerivAt_iff_tendsto]
    have htend0 : Tendsto (fun s : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |s|) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |s|) :=
        continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
      simpa using hc.tendsto (0 : ℝ)
    refine squeeze_zero (fun s ↦ by positivity) (fun s ↦ ?_) htend0
    by_cases hs : s = 0
    · subst hs; simp
    · have h1 : ‖s - 0‖⁻¹ *
          ‖(2 / 3 : ℝ) * s * Real.sqrt |s| - (2 / 3 : ℝ) * 0 * Real.sqrt |0| -
            (s - 0) • (0 : ℝ)‖ = |s|⁻¹ * ((2 / 3 : ℝ) * |s| * Real.sqrt |s|) := by
        simp [abs_of_nonneg (Real.sqrt_nonneg |s|)]
      have h2 : |s|⁻¹ * ((2 / 3 : ℝ) * |s| * Real.sqrt |s|) = (2 / 3 : ℝ) * Real.sqrt |s| := by
        field_simp [hs]
      linarith
  · have hev : (fun s : ℝ ↦ (2 / 3 : ℝ) * s * Real.sqrt |s|) =ᶠ[𝓝 y]
        fun s : ℝ ↦ (2 / 3 : ℝ) * s * Real.sqrt s := by
      filter_upwards [Ioi_mem_nhds hy_pos] with s hs
      rw [abs_of_pos hs]
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s) (2 / 3 : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (2 / 3 : ℝ)
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y :=
      (hasDerivAt_id y).sqrt hy_pos.ne'
    have hprod := hlin.mul hsqrt
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq hev
    have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
    have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
    rw [abs_of_pos hy_pos]
    field_simp [hne]
    nlinarith

private lemma contDiff_twoThirds_mul_sqrt_abs :
    ContDiff ℝ 1 (fun s : ℝ ↦ (2 / 3 : ℝ) * s * Real.sqrt |s|) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_twoThirds_mul_sqrt_abs y).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ (2 / 3 : ℝ) * s * Real.sqrt |s|) =
      fun y ↦ Real.sqrt |y| :=
    funext fun y ↦ (hasDerivAt_twoThirds_mul_sqrt_abs y).deriv
  rw [hderiv]
  exact Real.continuous_sqrt.comp continuous_abs

private lemma isExtendedClassKInf_signedSqrt :
    IsExtendedClassKInf (fun r : ℝ ↦ if 0 ≤ r then Real.sqrt r else -Real.sqrt (-r)) := by
  refine ⟨?_, by simp, ?_, ?_, ?_⟩
  · refine Continuous.if (fun r hr ↦ ?_) Real.continuous_sqrt
      (Real.continuous_sqrt.comp continuous_neg).neg
    change r ∈ frontier (Ici (0 : ℝ)) at hr
    rw [frontier_Ici] at hr
    have hr0 : r = 0 := mem_singleton_iff.mp hr
    subst hr0
    simp
  · intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := le_trans ha hab.le
      simp only [ha, hb, ↓reduceIte]
      exact Real.sqrt_lt_sqrt ha hab
    · push Not at ha
      by_cases hb : 0 ≤ b
      · simp only [not_le.mpr ha, hb, ↓reduceIte]
        have hpos : 0 < Real.sqrt (-a) := Real.sqrt_pos.mpr (by linarith)
        have hnn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
        linarith
      · push Not at hb
        simp only [not_le.mpr ha, not_le.mpr hb, ↓reduceIte]
        have hlt : Real.sqrt (-b) < Real.sqrt (-a) :=
          Real.sqrt_lt_sqrt (by linarith) (by linarith)
        linarith
  · refine Real.tendsto_sqrt_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    simp [hr]
  · refine (Filter.tendsto_neg_atTop_atBot.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop)).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with r hr
    simp [not_le.mpr hr]

/-- **Counterexample 4a (`C¹` non-`C^{1,1}` barrier `hᵢ` breaks local Lipschitzness of `s(x)`)**:
On `E₀ = EuclideanSpace ℝ (Fin 2)`, `U₀ = ℝ`, `D = univ`, with `B₀ u = (u, 0)`,
`f₀(x₁, x₂) = (-x₁, -x₂)`, `κ₀ = 0`, `w₀ = (0, -1)`, `α₀(r) = r`, and
`h₀(x₁, x₂) = x₁ + x₂ + (2/3) x₂ √|x₂|`:
1. `h₀` is `C¹` (`ContDiff ℝ 1 (h 0)`), `IsContractiveOn` holds with `c_F = -1`,
   `IsStrongWellPosedFilter` holds (`B₀* ∇h₀(x₀) = 1 ≠ 0` everywhere), `IsNetworkCBFWithAlpha`
   holds on `univ`, and `0 ∈ networkSafeSet`;
2. Yet `staticFilter` fails to be locally Lipschitz at `0` on `networkSafeSet`: for every `L : ℝ`
   and `r > 0`, there exists `q ∈ Metric.closedBall 0 r ∩ networkSafeSet νE univ h` with
   `L * ‖q - 0‖ < ‖staticFilter ... q - staticFilter ... 0‖`. -/
theorem erratum_c1_barrier_non_lipschitz_counterexample :
    let E : Fin 1 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
    let U : Fin 1 → Type := fun _ ↦ ℝ
    let νE : Seminorm ℝ (∀ i, E i) := lpBlockSeminorm E 2 (by norm_num)
    let νU : Seminorm ℝ (∀ i, U i) := lpBlockSeminorm U 2 (by norm_num)
    let bvec : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let B : ∀ _ : Fin 1, ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) bvec
    let f : ∀ _ : Fin 1, (∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-x 0 0, -x 0 1]
    let κ : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let w : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -1]
    let α : Fin 1 → ℝ → ℝ := fun _ r ↦ r
    let h : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ x 0 + x 1 + (2 / 3 : ℝ) * x 1 * Real.sqrt |x 1|
    (∀ i, ContDiff ℝ 1 (h i)) ∧
    IsContractiveOn univ (nominalField νE f (fun i ↦ (B i).toLinearMap) κ) (-1) ∧
    IsStrongWellPosedFilter νE f B κ w h α univ ∧
    IsNetworkCBFWithAlpha νE univ f B w h α ∧
    ((0 : WithNorm (∀ i, E i) νE) ∈ networkSafeSet νE univ h) ∧
    ∀ (L : ℝ) {r : ℝ}, 0 < r →
      ∃ q ∈ Metric.closedBall (0 : WithNorm (∀ i, E i) νE) r ∩ networkSafeSet νE univ h,
        L * ‖q - 0‖ < ‖staticFilter νE νU f B κ w h α q - staticFilter νE νU f B κ w h α 0‖ := by
  intro E U νE νU bvec B f κ w α h
  have hrie_inner : ∀ (xi v : EuclideanSpace ℝ (Fin 2)),
      ⟪rieGrad (h 0) xi, v⟫_ℝ = v 0 + (1 + Real.sqrt |xi 1|) * v 1 := fun xi v ↦ by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hfd1 := (hasDerivAt_twoThirds_mul_sqrt_abs (xi 1)).hasFDerivAt.comp xi p1.hasFDerivAt
    have hfd : HasFDerivAt (h 0)
        ((1 : ℝ) • p0 + (1 + Real.sqrt |xi 1|) • p1) xi := by
      have hsum := (p0.hasFDerivAt.add p1.hasFDerivAt).add hfd1
      refine hsum.congr_fderiv ?_
      ext z
      simp [p0, p1]
      ring
    rw [inner_rieGrad, hfd.fderiv]
    simp [p0, p1]
  have hinner_bvec : ∀ xi : EuclideanSpace ℝ (Fin 2),
      ⟪rieGrad (h 0) xi, bvec⟫_ℝ = 1 := fun xi ↦ by
    rw [hrie_inner]
    simp [bvec]
  have hdir_eq : ∀ xi : EuclideanSpace ℝ (Fin 2),
      normalizedControlDir (B 0) (h 0) xi = 1 := fun xi ↦ by
    have hadj : (B 0).adjoint (rieGrad (h 0) xi) = 1 := by
      apply ext_inner_right ℝ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [B, ContinuousLinearMap.smulRight_apply, inner_smul_right, hinner_bvec xi]
    rw [normalizedControlDir_apply, controlLieVec_apply, hadj]
    norm_num
  have hwell : IsStrongWellPosedFilter νE f B κ w h α univ := by
    let u0 : WithNorm (∀ i, E i) νE → ℝ := fun y ↦
      -(h 0 (y.val 0) + ⟪rieGrad (h 0) (y.val 0), f 0 y.val + B 0 (κ 0 (y.val 0)) + w 0⟫_ℝ)
    refine ⟨fun y _ ↦ ⟨fun _ ↦ u0 y, fun i ↦ ?_⟩, fun y _ i ↦ ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have hBi : B 0 (u0 y) = (u0 y) • bvec := by simp [B]
      simp only [nominalField_apply, hBi, inner_add_right, inner_smul_right, hinner_bvec]
      simp only [u0, α, inner_add_right, ContinuousLinearMap.coe_coe]
      linarith
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have hadj : (B 0).adjoint (rieGrad (h 0) (y.val 0)) = 1 := by
        apply ext_inner_right ℝ fun u ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [B, ContinuousLinearMap.smulRight_apply, inner_smul_right, hinner_bvec]
      rw [controlLieVec_apply, hadj]
      norm_num
  have hα_k : ∀ i, IsExtendedClassKInf (α i) := fun _ ↦ by
    simpa [α] using isExtendedClassKInf_mul_left zero_lt_one
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, fun L {r} hr ↦ ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    exact (p0.contDiff.add p1.contDiff).add (contDiff_twoThirds_mul_sqrt_abs.comp p1.contDiff)
  · refine ⟨by norm_num, Eventually.of_forall fun y ↦ ?_⟩
    have hF_eq : nominalField νE f (fun i ↦ (B i).toLinearMap) κ =
        fun y' : WithNorm (∀ i, E i) νE ↦ (-1 : ℝ) • y' := by
      ext y' i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [nominalField_apply, WithNorm.val_smul, Pi.smul_apply]
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
      rcases hj with rfl | rfl <;>
        · simp [f, B, κ]
          rfl
    rw [hF_eq]
    have hfd : fderiv ℝ (fun y' : WithNorm (∀ i, E i) νE ↦ (-1 : ℝ) • y') y =
        (-1 : ℝ) • (1 : WithNorm (∀ i, E i) νE →L[ℝ] WithNorm (∀ i, E i) νE) :=
      ((hasFDerivAt_id y).const_smul (-1 : ℝ)).fderiv
    let x1 : WithNorm (∀ i, E i) νE := ⟨fun _ ↦ bvec⟩
    let _ : Nontrivial (WithNorm (∀ i, E i) νE) := ⟨⟨0, x1, fun h0 ↦ by
      have hi := congrArg (fun v : WithNorm (∀ i, E i) νE ↦ (v.val 0) 0) h0
      simp [x1, bvec] at hi⟩⟩
    rw [hfd, ContinuousLinearMap.logNorm_smul_one]
  · exact hwell
  · exact (isNetworkCBFWithAlpha_iff_nominal κ).mpr ⟨hα_k, hwell.1⟩
  · refine ⟨mem_univ _, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [h]
  · set M : ℝ := max L 0 + 1
    have hM_pos : 0 < M := by linarith [le_max_right L 0]
    set δ : ℝ := min (r / 2) (1 / (4 * M ^ 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    let q : WithNorm (∀ i, E i) νE :=
      ⟨fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, δ]⟩
    have hq0 : (q.val 0) 0 = 0 := rfl
    have hq1 : (q.val 0) 1 = δ := rfl
    have hq_norm : ‖q - 0‖ = δ := by
      rw [sub_zero, WithNorm.norm_eq, lpBlockSeminorm_apply, norm_toLp_fin1_reg,
        EuclideanSpace.norm_eq, Fin.sum_univ_two, hq0, hq1]
      simp [Real.sqrt_sq hδ_pos.le]
    have hq_mem : q ∈ Metric.closedBall (0 : WithNorm (∀ i, E i) νE) r ∩
        networkSafeSet νE univ h := by
      refine ⟨?_, mem_univ _, fun i ↦ ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, hq_norm]
        exact (min_le_left _ _).trans (by linarith)
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        change 0 ≤ h 0 (q.val 0)
        simp only [h, hq0, hq1, zero_add]
        have hterm : 0 ≤ (2 / 3 : ℝ) * δ * Real.sqrt |δ| := by positivity
        linarith
    have hs0 : staticFilter νE νU f B κ w h α 0 = ⟨fun _ ↦ 1⟩ := by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hres : cbfResidual νE f B κ w h α 0 0 = -1 := by
        rw [cbfResidual_apply, hrie_inner]
        simp only [Fin.isValue, WithNorm.val_zero, Pi.zero_apply, PiLp.zero_apply, abs_zero,
          Real.sqrt_zero, add_zero, one_mul, f, B, κ, w, h, α, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, neg_zero, mul_zero, zero_smul]
        change (![0, 0] + ![0, -1] : Fin 2 → ℝ) 0 +
          (![0, 0] + ![0, -1] : Fin 2 → ℝ) 1 = -1
        norm_num
      have hmax : max 0 (-cbfResidual νE f B κ w h α 0 0) = 1 := by
        rw [hres]; norm_num
      rw [staticFilter_apply, staticFilterSub_def, hmax, hdir_eq, smul_eq_mul, mul_one]
    have hsq : staticFilter νE νU f B κ w h α q =
        ⟨fun _ ↦ 1 + Real.sqrt δ + (1 / 3 : ℝ) * δ * Real.sqrt δ⟩ := by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hh_q : h 0 (q.val 0) = δ + (2 / 3 : ℝ) * δ * Real.sqrt δ := by
        simp [h, hq0, hq1, abs_of_pos hδ_pos]
      have hf0_q : (f 0 q.val + B 0 (κ 0 (q.val 0)) + w 0) 0 = 0 := by
        simp [f, B, κ, w, hq0]
      have hf1_q : (f 0 q.val + B 0 (κ 0 (q.val 0)) + w 0) 1 = -δ - 1 := by
        simp [f, B, κ, w, hq1]
        ring
      have hres : cbfResidual νE f B κ w h α 0 q =
          -(1 + Real.sqrt δ + (1 / 3 : ℝ) * δ * Real.sqrt δ) := by
        rw [cbfResidual_apply, hrie_inner]
        simp only [α, hh_q, hf0_q, hf1_q, hq1, abs_of_pos hδ_pos]
        ring
      have hmax : max 0 (-cbfResidual νE f B κ w h α 0 q) =
          1 + Real.sqrt δ + (1 / 3 : ℝ) * δ * Real.sqrt δ := by
        rw [hres, neg_neg]
        exact max_eq_right (by positivity)
      rw [staticFilter_apply, staticFilterSub_def, hmax, hdir_eq, smul_eq_mul, mul_one]
    have hs_diff : ‖staticFilter νE νU f B κ w h α q - staticFilter νE νU f B κ w h α 0‖ =
        Real.sqrt δ + (1 / 3 : ℝ) * δ * Real.sqrt δ := by
      rw [hsq, hs0, WithNorm.norm_eq, lpBlockSeminorm_apply, norm_toLp_fin1_reg]
      simp only [WithNorm.val_sub, Pi.sub_apply]
      have hsub : 1 + Real.sqrt δ + (1 / 3 : ℝ) * δ * Real.sqrt δ - 1 =
          Real.sqrt δ + (1 / 3 : ℝ) * δ * Real.sqrt δ := by ring
      rw [Real.norm_eq_abs, hsub, abs_of_pos (by positivity)]
    have hsqrt_le : Real.sqrt δ ≤ 1 / (2 * M) := by
      have hle : δ ≤ (1 / (2 * M)) ^ 2 := by
        have h1 : δ ≤ 1 / (4 * M ^ 2) := min_le_right _ _
        have h2 : (1 / (2 * M)) ^ 2 = 1 / (4 * M ^ 2) := by field_simp; ring
        linarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    have hL_lt : L * δ < Real.sqrt δ := by
      have hsq_eq : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ_pos.le).symm
      have h1 : L * δ ≤ M * δ :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left L 0]) hδ_pos.le
      have h2 : M * δ = (M * Real.sqrt δ) * Real.sqrt δ :=
        (congrArg (fun t ↦ M * t) hsq_eq).trans (mul_assoc M (Real.sqrt δ) (Real.sqrt δ)).symm
      have h3 : M * Real.sqrt δ ≤ 1 / 2 := by
        calc M * Real.sqrt δ ≤ M * (1 / (2 * M)) :=
              mul_le_mul_of_nonneg_left hsqrt_le hM_pos.le
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      have h4 : (M * Real.sqrt δ) * Real.sqrt δ ≤ (1 / 2) * Real.sqrt δ :=
        mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg δ)
      have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
      linarith
    refine ⟨q, hq_mem, ?_⟩
    rw [hq_norm, hs_diff]
    have hterm : 0 < (1 / 3 : ℝ) * δ * Real.sqrt δ := by positivity
    linarith

/-- **Counterexample 4b (Non-Lipschitz extended class-$\mathcal{K}_\infty$ `αᵢ` breaks local
Lipschitzness of `s(x)`)**:
On `E₀ = ℝ`, `U₀ = ℝ`, `D = univ`, with `B₀ = id`, `f₀(x₀) = -x₀`, `κ₀ = 0`, `w₀ = 0`,
`C^∞` barrier `h₀(x₀) = x₀`, and continuous extended class-$\mathcal{K}_\infty$ comparison function
`α₀(r) = sign(r) √|r|`:
1. `hᵢ` is `C^∞` (`ContDiff ℝ 2 (h 0)`), `IsContractiveOn` holds with `c_F = -1`,
   `IsStrongWellPosedFilter` holds, `IsNetworkCBFWithAlpha` holds on `univ`, and
   `0 ∈ networkSafeSet`;
2. Yet `staticFilter` fails to be locally Lipschitz at `0`: for every `L : ℝ` and `r > 0`, there
   exists `q ∈ Metric.closedBall 0 r` with
   `L * ‖q - 0‖ < ‖staticFilter ... q - staticFilter ... 0‖`. -/
theorem erratum_non_lipschitz_alpha_counterexample :
    let E : Fin 1 → Type := fun _ ↦ ℝ
    let U : Fin 1 → Type := fun _ ↦ ℝ
    let νE : Seminorm ℝ (∀ i, E i) := lpBlockSeminorm E 2 (by norm_num)
    let νU : Seminorm ℝ (∀ i, U i) := lpBlockSeminorm U 2 (by norm_num)
    let B : ∀ _ : Fin 1, ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let f : ∀ _ : Fin 1, (∀ _ : Fin 1, ℝ) → ℝ := fun _ x ↦ -(x 0)
    let κ : ∀ _ : Fin 1, ℝ → ℝ := fun _ _ ↦ 0
    let w : ∀ _ : Fin 1, ℝ := fun _ ↦ 0
    let h : ∀ _ : Fin 1, ℝ → ℝ := fun _ xi ↦ xi
    let α : Fin 1 → ℝ → ℝ := fun _ r ↦ if 0 ≤ r then Real.sqrt r else -Real.sqrt (-r)
    (∀ i, ContDiff ℝ 2 (h i)) ∧
    (∀ i, IsExtendedClassKInf (α i)) ∧
    IsContractiveOn univ (nominalField νE f (fun i ↦ (B i).toLinearMap) κ) (-1) ∧
    IsStrongWellPosedFilter νE f B κ w h α univ ∧
    IsNetworkCBFWithAlpha νE univ f B w h α ∧
    ((0 : WithNorm (∀ i, E i) νE) ∈ networkSafeSet νE univ h) ∧
    ∀ (L : ℝ) {r : ℝ}, 0 < r →
      ∃ q ∈ Metric.closedBall (0 : WithNorm (∀ i, E i) νE) r,
        L * ‖q - 0‖ < ‖staticFilter νE νU f B κ w h α q - staticFilter νE νU f B κ w h α 0‖ := by
  intro E U νE νU B f κ w h α
  have hgrad : ∀ xi : ℝ, rieGrad (h 0) xi = 1 := fun xi ↦ by
    have hfd : HasFDerivAt (h 0) (1 : ℝ →L[ℝ] ℝ) xi := hasFDerivAt_id xi
    apply ext_inner_right ℝ fun v ↦ ?_
    rw [inner_rieGrad, hfd.fderiv]
    simp
  have hdir : ∀ xi : ℝ, normalizedControlDir (B 0) (h 0) xi = 1 := fun xi ↦ by
    have hadj : (B 0).adjoint (1 : ℝ) = 1 := by
      apply ext_inner_right ℝ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [B]
    rw [normalizedControlDir_apply, controlLieVec_apply, hgrad, hadj]
    norm_num
  have hwell : IsStrongWellPosedFilter νE f B κ w h α univ := by
    refine ⟨fun y _ ↦ ⟨fun _ ↦ -(f 0 y.val + α 0 (y.val 0)), fun i ↦ ?_⟩, fun y _ i ↦ ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [nominalField_apply, hgrad, f, B, κ, w, h]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have hadj : (B 0).adjoint (rieGrad (h 0) (y.val 0)) = 1 := by
        rw [hgrad]
        apply ext_inner_right ℝ fun u ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [B]
      rw [controlLieVec_apply, hadj]
      norm_num
  have hα_k : ∀ i, IsExtendedClassKInf (α i) := fun _ ↦ isExtendedClassKInf_signedSqrt
  refine ⟨fun _ ↦ contDiff_id, hα_k, ?_, ?_, ?_, ?_, fun L {r} hr ↦ ?_⟩
  · refine ⟨by norm_num, Eventually.of_forall fun y ↦ ?_⟩
    have hF_eq : nominalField νE f (fun i ↦ (B i).toLinearMap) κ =
        fun y' : WithNorm (∀ i, E i) νE ↦ (-1 : ℝ) • y' := by
      ext y' i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [nominalField_apply, f, B, κ]
    rw [hF_eq]
    have hfd : fderiv ℝ (fun y' : WithNorm (∀ i, E i) νE ↦ (-1 : ℝ) • y') y =
        (-1 : ℝ) • (1 : WithNorm (∀ i, E i) νE →L[ℝ] WithNorm (∀ i, E i) νE) :=
      ((hasFDerivAt_id y).const_smul (-1 : ℝ)).fderiv
    let _ : Nontrivial (WithNorm (∀ i, E i) νE) := ⟨⟨0, ⟨fun _ ↦ 1⟩, fun h0 ↦ by
      have hi := congrArg (fun v : WithNorm (∀ i, E i) νE ↦ v.val 0) h0
      simp at hi⟩⟩
    rw [hfd, ContinuousLinearMap.logNorm_smul_one]
  · exact hwell
  · exact (isNetworkCBFWithAlpha_iff_nominal κ).mpr ⟨hα_k, hwell.1⟩
  · refine ⟨mem_univ _, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [h]
  · set M : ℝ := max L 0 + 2
    have hM_pos : 0 < M := by linarith [le_max_right L 0]
    set δ : ℝ := min (r / 2) (1 / (4 * M ^ 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_lt_one : δ < 1 := by
      have h1 : δ ≤ 1 / (4 * M ^ 2) := min_le_right _ _
      have h2 : (1 : ℝ) < 4 * M ^ 2 := by nlinarith [le_max_right L 0]
      have h3 : 1 / (4 * M ^ 2) < 1 := (div_lt_one (by positivity)).mpr h2
      linarith
    let q : WithNorm (∀ i, E i) νE := ⟨fun _ ↦ -δ⟩
    have hq_norm : ‖q - 0‖ = δ := by
      rw [sub_zero, WithNorm.norm_eq, lpBlockSeminorm_apply, norm_toLp_fin1_reg,
        Real.norm_eq_abs]
      simp [q, abs_of_pos hδ_pos]
    have hs0 : staticFilter νE νU f B κ w h α 0 = 0 := by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hres : cbfResidual νE f B κ w h α 0 0 = 0 := by
        simp [cbfResidual_apply, hgrad, f, B, κ, w, h, α]
      rw [staticFilter_apply, staticFilterSub_def, hres]
      simp
    have hsq : staticFilter νE νU f B κ w h α q = ⟨fun _ ↦ Real.sqrt δ - δ⟩ := by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hres : cbfResidual νE f B κ w h α 0 q = δ - Real.sqrt δ := by
        have hnot : ¬ (0 : ℝ) ≤ -δ := by linarith
        simp [cbfResidual_apply, hgrad, f, B, κ, w, h, α, q, hnot]
        ring
      have hsqrt_gt : δ < Real.sqrt δ := by
        have h1 : Real.sqrt (δ ^ 2) < Real.sqrt δ :=
          Real.sqrt_lt_sqrt (sq_nonneg δ) (by nlinarith)
        simpa [Real.sqrt_sq hδ_pos.le] using h1
      have hmax : max 0 (-cbfResidual νE f B κ w h α 0 q) = Real.sqrt δ - δ := by
        rw [hres, show -(δ - Real.sqrt δ) = Real.sqrt δ - δ by ring]
        exact max_eq_right (by linarith)
      rw [staticFilter_apply, staticFilterSub_def, hmax, hdir, smul_eq_mul, mul_one]
    have hs_diff : ‖staticFilter νE νU f B κ w h α q - staticFilter νE νU f B κ w h α 0‖ =
        Real.sqrt δ - δ := by
      have hsqrt_gt : δ < Real.sqrt δ := by
        have h1 : Real.sqrt (δ ^ 2) < Real.sqrt δ :=
          Real.sqrt_lt_sqrt (sq_nonneg δ) (by nlinarith)
        simpa [Real.sqrt_sq hδ_pos.le] using h1
      rw [hsq, hs0, sub_zero, WithNorm.norm_eq, lpBlockSeminorm_apply, norm_toLp_fin1_reg,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hsqrt_le : Real.sqrt δ ≤ 1 / (2 * M) := by
      have hle : δ ≤ (1 / (2 * M)) ^ 2 := by
        have h1 : δ ≤ 1 / (4 * M ^ 2) := min_le_right _ _
        have h2 : (1 / (2 * M)) ^ 2 = 1 / (4 * M ^ 2) := by field_simp; ring
        linarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    have hL_lt : (L + 1) * δ < Real.sqrt δ := by
      have hsq_eq : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ_pos.le).symm
      have h1 : (L + 1) * δ ≤ M * δ :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left L 0]) hδ_pos.le
      have h2 : M * δ = (M * Real.sqrt δ) * Real.sqrt δ :=
        (congrArg (fun t ↦ M * t) hsq_eq).trans (mul_assoc M (Real.sqrt δ) (Real.sqrt δ)).symm
      have h3 : M * Real.sqrt δ ≤ 1 / 2 := by
        calc M * Real.sqrt δ ≤ M * (1 / (2 * M)) :=
              mul_le_mul_of_nonneg_left hsqrt_le hM_pos.le
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      have h4 : (M * Real.sqrt δ) * Real.sqrt δ ≤ (1 / 2) * Real.sqrt δ :=
        mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg δ)
      have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
      linarith
    refine ⟨q, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, hq_norm]
      exact (min_le_left _ _).trans (by linarith)
    · rw [hq_norm, hs_diff]
      linarith

end RegularityCounterexamples

end Papers.arxiv_2603_03632
