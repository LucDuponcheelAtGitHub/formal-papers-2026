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

public import Papers.arxiv_2603_03632.TrackingError

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Formal Counterexamples for Unstated Structural Hypotheses

Provides concrete, `sorry`-free counterexamples on genuine canonical carriers documenting three
structural hypotheses required for the regularity and tracking-error results of
*Local Safety Filters for Networked Systems via Two-Time-Scale Design* (`arXiv:2603.03632v3`):

1. **Block-monotonicity of the input norm (`Papers.arxiv_2603_03632.IsBlockMonotone`)**:
   `Papers.arxiv_2603_03632.erratum_non_block_monotone_norm_counterexample` exhibits a
   definite seminorm `ν(v) = |v₀ - v₁| + (1/10)|v₀ + v₁|` on `Fin 2 → ℝ` failing
   `IsBlockMonotone`, together with a globally `(-1)`-contractive, strongly well-posed linear
   2-subsystem network whose static filter is globally constant (`l_{s,x} = 0` on `univ`) yet
   both Eq. (16) and Proposition 1 (Eq. (13)) fail strictly.
2. **Interior non-singularity of the actuation vector
   (`Papers.arxiv_2603_03632.IsStrongWellPosedFilter`)**:
   `Papers.arxiv_2603_03632.erratum_off_surface_singular_gain_counterexample` exhibits a
   `(-1)`-contractive 2D planar system satisfying `IsNetworkCBFWithAlpha` and literal Assumption 2
   (`Papers.arxiv_2603_03632.IsLiteralWellPosedFilter`, requiring `B₀* ∇h₀(x₀) ≠ 0` only on
   `{h₀(x₀) = 0}`), yet admitting an interior safe point `p = (1, 1/2)` (`h₀(p) = 1/4 > 0`) where
   `staticFilter` is discontinuous on `networkSafeSet` and `‖filterActuationGain‖` blows up.
3. **Time-invariance of the exogenous disturbance `w`**:
   `Papers.arxiv_2603_03632.timeVaryingStaticFilter` and
   `Papers.arxiv_2603_03632.erratum_time_varying_disturbance_counterexample` exhibit a smooth
   scalar linear contractive system with `w(t) = -t - 1`, exact derivative estimates (`e ≡ 0`), and
   `l_{s,x} = 0`, where Eq. (13) fails due to the omitted time-derivative term
   `∂_t s(x, t)`.

## Main declarations

* `Papers.arxiv_2603_03632.erratum_non_block_monotone_norm_counterexample`.
* `Papers.arxiv_2603_03632.erratum_off_surface_singular_gain_counterexample`.
* `Papers.arxiv_2603_03632.timeVaryingStaticFilter`,
  `Papers.arxiv_2603_03632.erratum_time_varying_disturbance_counterexample`.

## Source correspondence

* `main_final_long.tex` (`arXiv:2603.03632v3`):
  Assumption 2 (lines 314–318), Eq. (11) (lines 458–462),
  Eq. (16) (lines 600–605), and Proposition 1 (lines 494–506).
-/

@[expose] public section

open Filter Function MeasureTheory Metric NormedSpace ODE Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_03632

section Counterexamples

private lemma norm_toLp_fin1 {E : Fin 1 → Type*} [∀ i, NormedAddCommGroup (E i)]
    (v : ∀ i, E i) : ‖WithLp.toLp (2 : ℝ≥0∞) v‖ = ‖v 0‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private lemma logNorm_le_neg_one_of_norm_add_smul_le {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H] (T : H →L[ℝ] H)
    (hbd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : H, ‖v + t • T v‖ ≤ (1 - t + t ^ 2) * ‖v‖) :
    T.logNorm ≤ -1 := by
  have htend : Tendsto (fun t : ℝ ↦ (-1 : ℝ) + t) (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (-1 : ℝ) + t) (𝓝 (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
      simpa using Filter.Tendsto.const_add (-1 : ℝ) (continuous_id.tendsto (0 : ℝ))
    exact h1.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto T.tendsto_div_norm_one_add_smul_sub_one_nhdsGT htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hop : ‖(1 : H →L[ℝ] H) + t • T‖ ≤ 1 - t + t ^ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by nlinarith [ht.1, ht.2, sq_nonneg t]) fun v ↦ by
      simpa using hbd t ht v
  rw [div_le_iff₀ ht.1]
  linarith

private lemma rieGrad_affine_real (c : ℝ) (xi : ℝ) :
    rieGrad (fun s : ℝ ↦ s + c) xi = 1 := by
  have hfd : HasFDerivAt (fun s : ℝ ↦ s + c) (1 : ℝ →L[ℝ] ℝ) xi :=
    (hasFDerivAt_id xi).add_const c
  apply ext_inner_right ℝ fun v ↦ ?_
  rw [inner_rieGrad, hfd.fderiv]
  simp

private lemma normalizedControlDir_id_real (h : ℝ → ℝ) (xi : ℝ) (hgrad : rieGrad h xi = 1) :
    normalizedControlDir (ContinuousLinearMap.id ℝ ℝ) h xi = 1 := by
  have hadj : (ContinuousLinearMap.id ℝ ℝ).adjoint (1 : ℝ) = 1 := by
    apply ext_inner_right ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp
  rw [normalizedControlDir_apply, controlLieVec_apply, hgrad, hadj]
  norm_num

/-- **Counterexample 1 (Non-block-monotone input norm in `\eqref{eq:G_diff_bound}` and
Proposition 1)**:
On `Fin 2 → ℝ` equipped with the explicit definite norm
`ν(v) = weightedSumFinTwoSeminorm v = |v₀ - v₁| + (1/10) |v₀ + v₁|`, `ν` is not block-monotone
(`¬ IsBlockMonotone ν`), and on a 2-subsystem globally `(-1)`-contractive, strongly well-posed,
forward-invariant linear network with `B = I₂` whose static filter `s(x)` is globally constant
`![0, 1]` on `univ` (`l_{s,x} = 0` everywhere):
1. The pointwise bound `\eqref{eq:G_diff_bound}` fails strictly:
   `‖filterActuationGain ν ν B h (x 0)‖ * ‖e 0‖ <`
   `  ‖perturbedStaticFilter ... (x 0) (e 0) - staticFilter ... (x 0)‖`;
2. Along an explicit constant `C^∞` two-time-scale trajectory `(x, z)` with `ε = 1/10` and constant
   estimation error `e`, Proposition 1 (`\eqref{eq:z_bound}`) fails strictly at `t = 1`. -/
theorem erratum_non_block_monotone_norm_counterexample :
    let ν : Seminorm ℝ (Fin 2 → ℝ) := weightedSumFinTwoSeminorm
    let f : ∀ _ : Fin 2, (Fin 2 → ℝ) → ℝ := fun i v ↦ -(v i) + 1
    let B : ∀ _ : Fin 2, ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let κ : ∀ _ : Fin 2, ℝ → ℝ := fun _ _ ↦ 0
    let w : Fin 2 → ℝ := 0
    let h : ∀ _ : Fin 2, ℝ → ℝ := fun i xi ↦ xi + (![1, -2] : Fin 2 → ℝ) i
    let α : Fin 2 → ℝ → ℝ := fun _ r ↦ r
    let x : ℝ → WithNorm (Fin 2 → ℝ) ν := fun _ ↦ ⟨![1, 1]⟩
    let z : ℝ → WithNorm (Fin 2 → ℝ) ν := fun _ ↦ 0
    let xHatDot : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    IsDefiniteSeminorm ν ∧
    ¬ IsBlockMonotone ν ∧
    IsContractiveOn univ (nominalField ν f (fun i ↦ (B i).toLinearMap) κ) (-1) ∧
    IsStrongWellPosedFilter ν f B κ w h α univ ∧
    IsNetworkCBFWithAlpha ν univ f B w h α ∧
    (∀ i, IsExtendedClassKInf (α i)) ∧
    (∀ i, ContDiff ℝ 2 (h i)) ∧
    (∀ i, LocallyLipschitz (f i)) ∧
    (∀ i, LocallyLipschitz (κ i)) ∧
    (∀ i, LocallyLipschitz (α i)) ∧
    IsTwoTimeScaleTraj ν ν f B κ w h α univ (1 / 10) 0 1 x z xHatDot ∧
    (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Metric.closedBall (x 0) (1 / 4)) ∧
    AEStronglyMeasurable (estimationError ν x xHatDot) (volume.restrict (Icc 0 1)) ∧
    MeasureTheory.eLpNorm (estimationError ν x xHatDot) ⊤ (volume.restrict (Icc 0 1)) ≠ ⊤ ∧
    (∀ a b : WithNorm (Fin 2 → ℝ) ν,
      ‖staticFilter ν ν f B κ w h α a - staticFilter ν ν f B κ w h α b‖ ≤ 0 * ‖a - b‖) ∧
    ‖filterActuationGain ν ν B h (x 0)‖ * ‖estimationError ν x xHatDot 0‖ <
      ‖perturbedStaticFilter ν ν f B κ w h α (x 0) (estimationError ν x xHatDot 0) -
        staticFilter ν ν f B κ w h α (x 0)‖ ∧
    Real.exp (-((1 / 10 : ℝ)⁻¹ * (1 - 0))) *
        ‖z 0 - staticFilter ν ν f B κ w h α (x 0)‖ +
      dynamicFilterErrorBound (1 / 10) 0 ‖blockDiagCLM ν ν B‖
        (filteredFieldSupOn ν ν f B κ w h α x 0 1)
        (filterGainSup ν ν B h (Metric.closedBall (x 0) (1 / 4)))
        (essSupNormOn (estimationError ν x xHatDot) (Icc 0 1)) <
      ‖z 1 - staticFilter ν ν f B κ w h α (x 1)‖ := by
  intro ν f B κ w h α x z xHatDot
  let x₀ : WithNorm (Fin 2 → ℝ) ν := ⟨![1, 1]⟩
  have hgrad : ∀ (i : Fin 2) (xi : ℝ), rieGrad (h i) xi = 1 := fun i xi ↦
    rieGrad_affine_real ((![1, -2] : Fin 2 → ℝ) i) xi
  have hdir : ∀ (i : Fin 2) (xi : ℝ), normalizedControlDir (B i) (h i) xi = 1 := fun i xi ↦
    normalizedControlDir_id_real (h i) xi (hgrad i xi)
  have hs_const : ∀ y : WithNorm (Fin 2 → ℝ) ν,
      staticFilter ν ν f B κ w h α y = ⟨![0, 1]⟩ := fun y ↦ by
    ext i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl | rfl
    · have hres0 : cbfResidual ν f B κ w h α 0 y = 2 := by
        rw [cbfResidual_apply, hgrad]
        simp [f, B, κ, w, h, α]
        ring
      have hmax0 : max 0 (-cbfResidual ν f B κ w h α 0 y) = 0 := by
        rw [hres0]
        norm_num
      rw [staticFilter_apply, staticFilterSub_def, hmax0, zero_smul]
      rfl
    · have hres1 : cbfResidual ν f B κ w h α 1 y = -1 := by
        rw [cbfResidual_apply, hgrad]
        simp [f, B, κ, w, h, α]
        ring
      have hmax1 : max 0 (-cbfResidual ν f B κ w h α 1 y) = 1 := by
        rw [hres1]
        norm_num
      rw [staticFilter_apply, staticFilterSub_def, hmax1, hdir, one_smul]
      rfl
  have hgain_id : ∀ y : WithNorm (Fin 2 → ℝ) ν,
      filterActuationGain ν ν B h y =
        (1 : WithNorm (Fin 2 → ℝ) ν →L[ℝ] WithNorm (Fin 2 → ℝ) ν) := fun y ↦ by
    ext u i
    rw [filterActuationGain_apply, hdir, hgrad]
    simp
  have hwell : IsStrongWellPosedFilter ν f B κ w h α univ := by
    refine ⟨fun y _ ↦ ⟨fun i ↦ -(f i y.val + B i (κ i (y.val i)) + w i + α i (h i (y.val i))),
        fun i ↦ ?_⟩, fun y _ i ↦ ?_⟩
    · simp [nominalField_apply, hgrad, B, κ]
      linarith
    · have hadj : (B i).adjoint (rieGrad (h i) (y.val i)) = 1 := by
        rw [hgrad]
        apply ext_inner_right ℝ fun u ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [B]
      rw [controlLieVec_apply, hadj]
      norm_num
  have hα_k : ∀ i, IsExtendedClassKInf (α i) := fun _ ↦ by
    simpa [α] using isExtendedClassKInf_mul_left zero_lt_one
  have herr_eq : estimationError ν x xHatDot = fun _ ↦ ⟨![1, 1]⟩ := by
    ext t i
    have hdx : deriv x t = 0 := deriv_const t x₀
    fin_cases i <;> simp [estimationError_apply, hdx, xHatDot]
  refine ⟨inferInstance, ?_, ?_, hwell, (isNetworkCBFWithAlpha_iff_nominal κ).mpr ⟨hα_k, hwell.1⟩,
    hα_k, fun _ ↦ contDiff_id.add contDiff_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbm
    have hle := hbm ![1, 1] ![1, -1] fun i ↦ by fin_cases i <;> simp
    have h1 : ν (fun i ↦ (![1, -1] : Fin 2 → ℝ) i • (![1, 1] : Fin 2 → ℝ) i) = 2 := by
      change weightedSumFinTwoSeminorm
        (fun i ↦ (![1, -1] : Fin 2 → ℝ) i • (![1, 1] : Fin 2 → ℝ) i) = 2
      rw [weightedSumFinTwoSeminorm_apply]
      norm_num
    have h2 : ν ![1, 1] = 1 / 5 := weightedSumFinTwoSeminorm_diag_one
    linarith
  · refine ⟨by norm_num, Eventually.of_forall fun y ↦ ?_⟩
    let cVec : WithNorm (Fin 2 → ℝ) ν := ⟨fun _ ↦ 1⟩
    have hF_eq : nominalField ν f (fun i ↦ (B i).toLinearMap) κ =
        fun y' : WithNorm (Fin 2 → ℝ) ν ↦ (-1 : ℝ) • y' + cVec := by
      ext y' i
      simp [nominalField_apply, f, B, κ, cVec]
    rw [hF_eq]
    have hfd : fderiv ℝ (fun y' : WithNorm (Fin 2 → ℝ) ν ↦ (-1 : ℝ) • y' + cVec) y =
        (-1 : ℝ) • (1 : WithNorm (Fin 2 → ℝ) ν →L[ℝ] WithNorm (Fin 2 → ℝ) ν) :=
      ((hasFDerivAt_id y).const_smul (-1 : ℝ)).add_const cVec |>.fderiv
    let _ : Nontrivial (WithNorm (Fin 2 → ℝ) ν) := ⟨⟨0, x₀, fun h0 ↦ by
      have hi := congrArg (fun v : WithNorm (Fin 2 → ℝ) ν ↦ v.val 0) h0
      simp [x₀] at hi⟩⟩
    rw [hfd, ContinuousLinearMap.logNorm_smul_one]
  · intro i
    exact (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      have hsub : (-(u i) + 1) - (-(v i) + 1) = -((u - v) i) := by simp; ring
      rw [hsub, abs_neg, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (u - v) i).locallyLipschitz
  · intro _
    exact (LipschitzWith.const (0 : ℝ)).locallyLipschitz
  · intro _
    exact LipschitzWith.id.locallyLipschitz
  · have hdyn0 : dynamicFilterMap ν ν B h α x₀ 0 (xHatDot 0) = 0 := by
      ext i
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
      rcases hi with rfl | rfl
      · have heta0 :
            etaHat ν B h α 0 x₀ ((0 : WithNorm (Fin 2 → ℝ) ν).val 0) (xHatDot 0 0) = 3 := by
          rw [etaHat_apply, hgrad]
          simp [B, h, α, x₀, xHatDot]
          norm_num
        have hmax0 : max 0 (-etaHat ν B h α 0 x₀ ((0 : WithNorm (Fin 2 → ℝ) ν).val 0)
            (xHatDot 0 0)) = 0 := by
          rw [heta0]
          norm_num
        rw [dynamicFilterMap_apply, dynamicFilterSub_def, hmax0, zero_smul]
        simp
      · have heta1 :
            etaHat ν B h α 1 x₀ ((0 : WithNorm (Fin 2 → ℝ) ν).val 1) (xHatDot 0 1) = 0 := by
          rw [etaHat_apply, hgrad]
          simp [B, h, α, x₀, xHatDot]
          norm_num
        have hmax1 : max 0 (-etaHat ν B h α 1 x₀ ((0 : WithNorm (Fin 2 → ℝ) ν).val 1)
            (xHatDot 0 1)) = 0 := by
          rw [heta1]
          norm_num
        rw [dynamicFilterMap_apply, dynamicFilterSub_def, hmax1, zero_smul]
        simp
    refine ⟨by norm_num, by norm_num,
      (LipschitzOnWith.of_dist_le_mul (K := 0) fun _ _ _ _ ↦ by
        change dist x₀ x₀ ≤ ((0 : ℝ≥0) : ℝ) * dist _ _
        rw [dist_self, NNReal.coe_zero, zero_mul]).absolutelyContinuousOnInterval,
      (LipschitzOnWith.of_dist_le_mul (K := 0) fun _ _ _ _ ↦ by
        change dist (0 : WithNorm (Fin 2 → ℝ) ν) 0 ≤ ((0 : ℝ≥0) : ℝ) * dist _ _
        rw [dist_self, NNReal.coe_zero, zero_mul]).absolutelyContinuousOnInterval,
      fun _ _ ↦ mem_univ _, Eventually.of_forall fun τ ↦ ?_, Eventually.of_forall fun τ ↦ ?_⟩
    · have heq : nominalField ν f (fun i ↦ (B i).toLinearMap) κ x₀ +
          blockDiagCLM ν ν B (0 : WithNorm (Fin 2 → ℝ) ν) + ⟨w⟩ = 0 := by
        ext i
        fin_cases i <;> simp [nominalField_apply, f, B, κ, w, x₀]
      rw [heq]
      exact hasDerivAt_const τ x₀
    · have heq : dynamicFastFilterField ν ν B h α (1 / 10) x₀ 0 (xHatDot τ) = 0 := by
        have hxt : xHatDot τ = xHatDot 0 := rfl
        rw [dynamicFastFilterField_def, hxt, hdyn0]
        simp
      rw [heq]
      exact hasDerivAt_const τ (0 : WithNorm (Fin 2 → ℝ) ν)
  · intro _ _
    exact Metric.mem_closedBall_self (by norm_num)
  · rw [herr_eq]
    exact aestronglyMeasurable_const
  · have hpos_vol : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := by
      intro hzero
      have h1 : (volume.restrict (Icc (0 : ℝ) 1)) univ = 0 := by simp [hzero]
      rw [Measure.restrict_apply_univ, Real.volume_Icc] at h1
      simp at h1
    rw [herr_eq, MeasureTheory.eLpNorm_const _ (by norm_num) hpos_vol]
    simp
  · intro a b
    rw [hs_const a, hs_const b, sub_self, norm_zero, zero_mul]
  · have herr0 : estimationError ν x xHatDot 0 = ⟨![1, 1]⟩ := by rw [herr_eq]
    have hpert0 : perturbedStaticFilter ν ν f B κ w h α x₀ ⟨![1, 1]⟩ = 0 := by
        ext i
        have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
        rcases hi with rfl | rfl
        · have hres : cbfResidual ν f B κ w h α 0 x₀ = 2 := by
            rw [cbfResidual_apply, hgrad]
            simp [f, B, κ, w, h, α, x₀]
            norm_num
          have hmax : max 0 (-cbfResidual ν f B κ w h α 0 x₀ -
              ⟪rieGrad (h 0) (x₀.val 0), (![1, 1] : Fin 2 → ℝ) 0⟫_ℝ) = 0 := by
            rw [hres, hgrad]
            simp
            norm_num
          rw [perturbedStaticFilter_apply, perturbedStaticFilterSub_def, hmax, zero_smul]
          simp
        · have hres : cbfResidual ν f B κ w h α 1 x₀ = -1 := by
            rw [cbfResidual_apply, hgrad]
            simp [f, B, κ, w, h, α, x₀]
            norm_num
          have hmax : max 0 (-cbfResidual ν f B κ w h α 1 x₀ -
              ⟪rieGrad (h 1) (x₀.val 1), (![1, 1] : Fin 2 → ℝ) 1⟫_ℝ) = 0 := by
            rw [hres, hgrad]
            simp
          rw [perturbedStaticFilter_apply, perturbedStaticFilterSub_def, hmax, zero_smul]
          simp
    have hgain_norm : ‖filterActuationGain ν ν B h (x 0)‖ ≤ 1 := by
      change ‖filterActuationGain ν ν B h x₀‖ ≤ 1
      rw [hgain_id x₀]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have herr_norm : ‖estimationError ν x xHatDot 0‖ = 1 / 5 := by
      rw [herr0, WithNorm.norm_eq]
      exact weightedSumFinTwoSeminorm_diag_one
    have hdiff_norm : ‖perturbedStaticFilter ν ν f B κ w h α (x 0)
          (estimationError ν x xHatDot 0) - staticFilter ν ν f B κ w h α (x 0)‖ = 11 / 10 := by
      change ‖perturbedStaticFilter ν ν f B κ w h α x₀ (estimationError ν x xHatDot 0) -
        staticFilter ν ν f B κ w h α x₀‖ = 11 / 10
      rw [herr0, hpert0, hs_const x₀, zero_sub, norm_neg, WithNorm.norm_eq]
      change weightedSumFinTwoSeminorm ![0, 1] = 11 / 10
      rw [weightedSumFinTwoSeminorm_apply]
      norm_num
    rw [hdiff_norm, herr_norm]
    nlinarith
  · have hz_diff :
        ‖(0 : WithNorm (Fin 2 → ℝ) ν) - staticFilter ν ν f B κ w h α x₀‖ = 11 / 10 := by
      rw [hs_const x₀, zero_sub, norm_neg, WithNorm.norm_eq]
      change |(![0, 1] : Fin 2 → ℝ) 0 - (![0, 1] : Fin 2 → ℝ) 1| +
        (1 / 10 : ℝ) * |(![0, 1] : Fin 2 → ℝ) 0 + (![0, 1] : Fin 2 → ℝ) 1| = 11 / 10
      norm_num
    let Xball : Set (WithNorm (Fin 2 → ℝ) ν) := Metric.closedBall x₀ (1 / 4)
    have hlse_le : filterGainSup ν ν B h Xball ≤ 1 := by
      have himg : (fun y ↦ ‖filterActuationGain ν ν B h y‖) '' Xball =
          {‖(1 : WithNorm (Fin 2 → ℝ) ν →L[ℝ] WithNorm (Fin 2 → ℝ) ν)‖} := by
        ext r
        simp only [mem_image, mem_singleton_iff, hgain_id]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm,
          fun hr ↦ ⟨x₀, Metric.mem_closedBall_self (by norm_num), hr.symm⟩⟩
      rw [filterGainSup_def, himg, csSup_singleton]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have hebar_le : essSupNormOn (estimationError ν x xHatDot) (Icc 0 1) ≤ 1 / 5 := by
      have hc : (‖(⟨![1, 1]⟩ : WithNorm (Fin 2 → ℝ) ν)‖ : ℝ) = 1 / 5 := by
        rw [WithNorm.norm_eq]
        exact weightedSumFinTwoSeminorm_diag_one
      have hpos_vol : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := by
        intro hzero
        have h1 : (volume.restrict (Icc (0 : ℝ) 1)) univ = 0 := by simp [hzero]
        rw [Measure.restrict_apply_univ, Real.volume_Icc] at h1
        simp at h1
      rw [essSupNormOn_def, herr_eq, MeasureTheory.eLpNorm_const _ (by norm_num) hpos_vol]
      simp [hc]
    have hexp_lt : Real.exp (-((1 / 10 : ℝ)⁻¹ * (1 - 0))) < 1 / 2 := by
      have hneg10 : -((1 / 10 : ℝ)⁻¹ * (1 - 0)) = -10 := by norm_num
      rw [hneg10]
      have hexp1 : Real.exp 1 > 2 := by
        have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      have hexp10 : (1 / 2 : ℝ)⁻¹ < Real.exp 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        have hpow : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := by gcongr
        linarith [show (1 / 2 : ℝ)⁻¹ < 2 ^ 10 by norm_num]
      rw [Real.exp_neg]
      simpa using (inv_lt_comm₀ (Real.exp_pos 10) (by norm_num)).mpr hexp10
    rw [dynamicFilterErrorBound_def]
    simp only [mul_zero, zero_mul, sub_zero, div_one, zero_add]
    have hlse_nn : 0 ≤ filterGainSup ν ν B h Xball := by
      have himg : (fun y ↦ ‖filterActuationGain ν ν B h y‖) '' Xball =
          {‖(1 : WithNorm (Fin 2 → ℝ) ν →L[ℝ] WithNorm (Fin 2 → ℝ) ν)‖} := by
        ext r
        simp only [mem_image, mem_singleton_iff, hgain_id]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm,
          fun hr ↦ ⟨x₀, Metric.mem_closedBall_self (by norm_num), hr.symm⟩⟩
      rw [filterGainSup_def, himg, csSup_singleton]
      exact norm_nonneg _
    have hterm1 : Real.exp (-((1 / 10 : ℝ)⁻¹ * (1 - 0))) *
          ‖z 0 - staticFilter ν ν f B κ w h α (x 0)‖ ≤
        (1 / 2 : ℝ) * (11 / 10) := by
      change Real.exp (-((1 / 10 : ℝ)⁻¹ * (1 - 0))) *
          ‖(0 : WithNorm (Fin 2 → ℝ) ν) - staticFilter ν ν f B κ w h α x₀‖ ≤
        (1 / 2 : ℝ) * (11 / 10)
      rw [hz_diff]
      exact mul_le_mul_of_nonneg_right hexp_lt.le (by norm_num)
    have hterm2 : filterGainSup ν ν B h Xball *
          essSupNormOn (estimationError ν x xHatDot) (Icc 0 1) ≤
        1 * (1 / 5) :=
      mul_le_mul hlse_le hebar_le (essSupNormOn_nonneg _ _) zero_le_one
    have hrhs : ‖z 1 - staticFilter ν ν f B κ w h α (x 1)‖ = 11 / 10 := by
      change ‖(0 : WithNorm (Fin 2 → ℝ) ν) - staticFilter ν ν f B κ w h α x₀‖ = 11 / 10
      exact hz_diff
    linarith

/-- **Counterexample 2 (Off-surface singularity `B₀* ∇h₀(x₀) = 0` inside `S₀` under literal
Assumption 2)**:
On `E₀ = EuclideanSpace ℝ (Fin 2)`, `U₀ = ℝ`, `D = univ`, with `B₀ u = (0, u)`,
`h₀(x₁, x₂) = 1/4 + (x₁ - 1) x₂`, `F₀(x₁, x₂) = (-x₁ + x₂, -x₁ - x₂)`, `w₀ = 0`, `α₀(r) = r`:
1. `F₀` is `(-1)`-contractive on `univ`, each `hᵢ` is `C^∞`, `IsNetworkCBFWithAlpha` holds on
   `univ`, and literal Assumption 2 (`IsLiteralWellPosedFilter`, requiring `B₀* ∇h₀(x₀) ≠ 0`
   whenever `h₀(x₀) = 0`) holds on `univ`;
2. Yet at the interior safe point `p = (1, 1/2)` (`h₀(p) = 1/4 > 0`), `s(p) = 0`, while for every
   `δ > 0`, `q(δ) = (1 + δ, 1/2)` satisfies `h₀(q(δ)) = 1/4 + δ/2 > 0` (`q(δ) ∈ networkSafeSet`)
   and `s₀(q(δ)) = 3/2 + δ`, so `staticFilter` is discontinuous at `p` on `networkSafeSet` and
   `‖filterActuationGain νE νU B h (q(δ))‖` is unbounded on every closed ball around `p` inside
   `networkSafeSet`. -/
theorem erratum_off_surface_singular_gain_counterexample :
    let E : Fin 1 → Type := fun _ ↦ EuclideanSpace ℝ (Fin 2)
    let U : Fin 1 → Type := fun _ ↦ ℝ
    let νE : Seminorm ℝ (∀ i, E i) := lpBlockSeminorm E 2 (by norm_num)
    let νU : Seminorm ℝ (∀ i, U i) := lpBlockSeminorm U 2 (by norm_num)
    let bvec : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    let B : ∀ _ : Fin 1, ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) bvec
    let h : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ (1 / 4 : ℝ) + (x 0 - 1) * x 1
    let f : ∀ _ : Fin 1, (∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun _ x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-x 0 0 + x 0 1, -x 0 0 - x 0 1]
    let κ : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let w : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let α : Fin 1 → ℝ → ℝ := fun _ r ↦ r
    let p : WithNorm (∀ i, E i) νE :=
      ⟨fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1 / 2]⟩
    (∀ i : Fin 1, ContDiff ℝ 2 (h i)) ∧
    IsContractiveOn univ (nominalField νE f (fun i ↦ (B i).toLinearMap) κ) (-1) ∧
    IsNetworkCBFWithAlpha νE univ f B w h α ∧
    IsLiteralWellPosedFilter νE f B κ w h α univ ∧
    p ∈ networkSafeSet νE univ h ∧
    (∀ r > (0 : ℝ), ∃ q ∈ Metric.closedBall p r ∩ networkSafeSet νE univ h,
      1 < ‖staticFilter νE νU f B κ w h α q - staticFilter νE νU f B κ w h α p‖) ∧
    ∀ r > (0 : ℝ), ∀ M : ℝ, ∃ q ∈ Metric.closedBall p r ∩ networkSafeSet νE univ h,
      M < ‖filterActuationGain νE νU B h q‖ := by
  intro E U νE νU bvec B h f κ w α p
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    let lm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ z 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    let lm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ z 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
  have hfderiv_h : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (h 0) ((y 0 - 1) • p1 + y 1 • p0) y := fun y ↦ by
    have hfun : h 0 = fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 4 : ℝ) + (p0 z - 1) * p1 z := rfl
    rw [hfun]
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p0 z - 1) p0 y :=
      p0.hasFDerivAt.sub_const 1
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p1 z) p1 y := p1.hasFDerivAt
    exact (h1.mul h2).const_add (1 / 4)
  have hrie_inner : ∀ y v : EuclideanSpace ℝ (Fin 2),
      ⟪rieGrad (h 0) y, v⟫_ℝ = (y 0 - 1) * v 1 + y 1 * v 0 := fun y v ↦ by
    rw [inner_rieGrad, (hfderiv_h y).fderiv]
    have hp0v : p0 v = v 0 := rfl
    have hp1v : p1 v = v 1 := rfl
    simp only [add_apply, smul_apply, smul_eq_mul, hp0v, hp1v]
  have hlie_eq : ∀ y : EuclideanSpace ℝ (Fin 2), controlLieVec (B 0) (h 0) y = y 0 - 1 := fun y ↦ by
    have hinner : ∀ u : ℝ, ⟪controlLieVec (B 0) (h 0) y, u⟫_ℝ = ⟪y 0 - 1, u⟫_ℝ := fun u ↦ by
      rw [controlLieVec_apply, ContinuousLinearMap.adjoint_inner_left, hrie_inner y (B 0 u)]
      have hb0 : (B 0 u) 0 = 0 := by simp [B, bvec]
      have hb1 : (B 0 u) 1 = u := by simp [B, bvec]
      rw [hb0, hb1]
      simp [mul_comm]
    exact ext_inner_right ℝ hinner
  have hdir_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      normalizedControlDir (B 0) (h 0) y = (y 0 - 1)⁻¹ := fun y ↦ by
    rw [normalizedControlDir_apply, hlie_eq y, Real.norm_eq_abs, sq_abs]
    by_cases hy : y 0 - 1 = 0
    · simp [hy]
    · rw [smul_eq_mul]
      field_simp [hy]
  have hp_mem : p ∈ networkSafeSet νE univ h := by
    refine ⟨mem_univ _, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [mem_localSafeSet, h, p]
  have hp_static : staticFilter νE νU f B κ w h α p = 0 := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hres : cbfResidual νE f B κ w h α 0 p = 0 := by
      simp only [cbfResidual_apply, κ, ContinuousLinearMap.map_zero, add_zero, w]
      rw [hrie_inner]
      have hp0 : (p.val 0) 0 = 1 := rfl
      have hp1 : (p.val 0) 1 = 1 / 2 := rfl
      have hf0 : (f 0 p.val) 0 = -1 + 1 / 2 := by
        change -((p.val 0) 0) + (p.val 0) 1 = -1 + 1 / 2
        rw [hp0, hp1]
      have hf1 : (f 0 p.val) 1 = -1 - 1 / 2 := by
        change -((p.val 0) 0) - (p.val 0) 1 = -1 - 1 / 2
        rw [hp0, hp1]
      simp only [h, α, hp0, hp1, hf0, hf1]
      norm_num
    have hmax : max 0 (-cbfResidual νE f B κ w h α 0 p) = 0 := by
      rw [hres]
      norm_num
    rw [staticFilter_apply, staticFilterSub_def, hmax, zero_smul]
    simp
  have hcbf : IsNetworkCBFWithAlpha νE univ f B w h α := by
    refine ⟨fun _ ↦ by simpa [α] using isExtendedClassKInf_mul_left zero_lt_one, fun y _ ↦ ?_⟩
    by_cases hy0 : y.val 0 0 - 1 = 0
    · refine ⟨fun _ ↦ 0, fun i ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hy0' : y.val 0 0 = 1 := sub_eq_zero.mp hy0
      rw [ContinuousLinearMap.map_zero, add_zero, hrie_inner]
      have hf0 : (f 0 y.val) 0 = -1 + y.val 0 1 := by
        change -(y.val 0 0) + y.val 0 1 = -1 + y.val 0 1
        rw [hy0']
      have hf1 : (f 0 y.val) 1 = -1 - y.val 0 1 := by
        change -(y.val 0 0) - y.val 0 1 = -1 - y.val 0 1
        rw [hy0']
      simp only [add_zero, h, hy0', sub_self, zero_mul, α, hf0, hf1]
      nlinarith [sq_nonneg (y.val 0 1 - 1 / 2)]
    · let u0 : ℝ := -(⟪rieGrad (h 0) (y.val 0), f 0 y.val + w 0⟫_ℝ + α 0 (h 0 (y.val 0))) /
        (y.val 0 0 - 1)
      refine ⟨fun _ ↦ u0, fun i ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hb_inner : ⟪rieGrad (h 0) (y.val 0), B 0 u0⟫_ℝ = (y.val 0 0 - 1) * u0 := by
        rw [hrie_inner]
        have hb0 : (B 0 u0) 0 = 0 := by simp [B, bvec]
        have hb1 : (B 0 u0) 1 = u0 := by simp [B, bvec]
        rw [hb0, hb1]
        ring
      have hadd : f 0 y.val + B 0 u0 + w 0 = (f 0 y.val + w 0) + B 0 u0 := by abel
      rw [hadd, inner_add_right, hb_inner]
      dsimp [u0]
      field_simp [hy0]
      linarith
  refine ⟨fun i ↦ ?_, ?_, hcbf, ?_, hp_mem, ?_, ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    have hfun : h 0 = fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 4 : ℝ) + (p0 z - 1) * p1 z := rfl
    rw [hfun]
    exact contDiff_const.add ((p0.contDiff.sub contDiff_const).mul p1.contDiff)
  · refine ⟨by norm_num, Eventually.of_forall fun y ↦ ?_⟩
    have hnf : ∀ z : WithNorm (∀ i, E i) νE,
        (nominalField νE f (fun i ↦ (B i).toLinearMap) κ z).val 0 = f 0 z.val := fun z ↦ by
      simp [nominalField_apply, κ]
    let Fclm : WithNorm (∀ i, E i) νE →L[ℝ] WithNorm (∀ i, E i) νE :=
      let lm : WithNorm (∀ i, E i) νE →ₗ[ℝ] WithNorm (∀ i, E i) νE :=
        { toFun := fun z ↦ nominalField νE f (fun i ↦ (B i).toLinearMap) κ z
          map_add' := fun u v ↦ by
            have hadd : ∀ (a b : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
                (a + b).ofLp k = a.ofLp k + b.ofLp k := fun _ _ _ ↦ rfl
            ext i j
            obtain rfl : i = 0 := Subsingleton.elim i 0
            rw [WithNorm.val_add, Pi.add_apply, hnf (u + v), hnf u, hnf v, PiLp.add_apply,
              WithNorm.val_add]
            have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
            rcases hj with rfl | rfl <;>
              · simp [f, Pi.add_apply, hadd]
                ring
          map_smul' := fun c u ↦ by
            have hsmul : ∀ (r : ℝ) (a : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
                (r • a).ofLp k = r * a.ofLp k := fun _ _ _ ↦ rfl
            ext i j
            obtain rfl : i = 0 := Subsingleton.elim i 0
            rw [RingHom.id_apply, WithNorm.val_smul, Pi.smul_apply, hnf (c • u), hnf u,
              PiLp.smul_apply, WithNorm.val_smul]
            have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
            rcases hj with rfl | rfl <;>
              · simp [f, Pi.smul_apply, hsmul]
                ring }
      { toLinearMap := lm, cont := lm.continuous_of_finiteDimensional }
    have hFeq : nominalField νE f (fun i ↦ (B i).toLinearMap) κ = Fclm := rfl
    rw [hFeq, Fclm.hasFDerivAt.fderiv]
    let _ : Nontrivial (WithNorm (∀ i, E i) νE) := ⟨⟨0, ⟨fun _ ↦ bvec⟩, fun h0 ↦ by
      have hi := congrArg (fun z : WithNorm (∀ i, E i) νE ↦ z.val 0 1) h0
      simp [bvec] at hi⟩⟩
    refine logNorm_le_neg_one_of_norm_add_smul_le Fclm fun t ht v ↦ ?_
    have hnorm_v_sq : (v.val 0 0) ^ 2 + (v.val 0 1) ^ 2 = ‖v‖ ^ 2 := by
      have hν : ‖v‖ = ‖v.val 0‖ := by
        rw [WithNorm.norm_eq, lpBlockSeminorm_apply]
        exact norm_toLp_fin1 v.val
      rw [hν, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hnorm_sum_sq : ‖v + t • Fclm v‖ ^ 2 =
        ((v + t • Fclm v).val 0 0) ^ 2 + ((v + t • Fclm v).val 0 1) ^ 2 := by
      have hν : ‖v + t • Fclm v‖ = ‖(v + t • Fclm v).val 0‖ := by
        rw [WithNorm.norm_eq, lpBlockSeminorm_apply]
        exact norm_toLp_fin1 (v + t • Fclm v).val
      rw [hν, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hpoly : ∀ a b : ℝ,
        (a + t * (-a + b)) ^ 2 + (b + t * (-a - b)) ^ 2 =
          ((1 - t) ^ 2 + t ^ 2) * (a ^ 2 + b ^ 2) := fun a b ↦ by ring
    have hsq_eq : ‖v + t • Fclm v‖ ^ 2 = ((1 - t) ^ 2 + t ^ 2) * ‖v‖ ^ 2 := by
      rw [hnorm_sum_sq, ← hnorm_v_sq]
      have hv0 : ∀ j, (v + t • Fclm v).val 0 j = v.val 0 j + t * (Fclm v).val 0 j := fun _ ↦ rfl
      have hF0 : (Fclm v).val 0 0 = -(v.val 0 0) + v.val 0 1 := by
        change (f 0 v.val + B 0 (κ 0 (v.val 0))) 0 = _
        simp [κ]
        rfl
      have hF1 : (Fclm v).val 0 1 = -(v.val 0 0) - v.val 0 1 := by
        change (f 0 v.val + B 0 (κ 0 (v.val 0))) 1 = _
        simp [κ]
        rfl
      rw [hv0 0, hv0 1, hF0, hF1]
      exact hpoly (v.val 0 0) (v.val 0 1)
    have hle_sq : ‖v + t • Fclm v‖ ^ 2 ≤ ((1 - t + t ^ 2) * ‖v‖) ^ 2 := by
      rw [hsq_eq]
      have hident : (t * (1 - t)) ^ 2 = (1 - t + t ^ 2) ^ 2 - ((1 - t) ^ 2 + t ^ 2) := by ring
      have hcoef : (1 - t) ^ 2 + t ^ 2 ≤ (1 - t + t ^ 2) ^ 2 := by
        linarith [sq_nonneg (t * (1 - t))]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖v‖)
    exact le_of_sq_le_sq hle_sq
      (mul_nonneg (by nlinarith [ht.1, ht.2, sq_nonneg t]) (norm_nonneg v))
  · refine ⟨fun y hy ↦ isQPFeasible_of_isNetworkCBFWithAlpha hcbf κ hy, fun i y _ hy0 ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hlie_eq]
    intro hzero
    simp only [h, hzero, zero_mul, add_zero] at hy0
    norm_num at hy0
  · intro r hr
    let δ : ℝ := min (r / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hr) zero_lt_one
    let q : WithNorm (∀ i, E i) νE :=
      ⟨fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 + δ, 1 / 2]⟩
    have hq0 : (q.val 0) 0 = 1 + δ := rfl
    have hq1 : (q.val 0) 1 = 1 / 2 := rfl
    have hp0 : (p.val 0) 0 = 1 := rfl
    have hp1 : (p.val 0) 1 = 1 / 2 := rfl
    have hdist_q : dist q p ≤ r := by
      rw [dist_eq_norm, WithNorm.norm_eq, lpBlockSeminorm_apply]
      have hnorm_sub : ‖WithLp.toLp (2 : ℝ≥0∞) (q - p).val‖ = ‖(q - p).val 0‖ :=
        norm_toLp_fin1 (q - p).val
      have hnorm0 : ‖(q - p).val 0‖ = δ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hc0 : (q - p).val 0 0 = δ := by
          change (q.val 0) 0 - (p.val 0) 0 = δ
          rw [hq0, hp0]
          ring
        have hc1 : (q - p).val 0 1 = 0 := by
          change (q.val 0) 1 - (p.val 0) 1 = 0
          rw [hq1, hp1]
          ring
        rw [hc0, hc1]
        simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact Real.sqrt_sq hδ_pos.le
      rw [hnorm_sub, hnorm0]
      exact (min_le_left _ _).trans (by linarith)
    have hq_mem : q ∈ networkSafeSet νE univ h := by
      refine ⟨mem_univ _, fun i ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [mem_localSafeSet, h, q]
      norm_num
      linarith
    have hq_static : (staticFilter νE νU f B κ w h α q).val 0 = 3 / 2 + δ := by
      have hres : cbfResidual νE f B κ w h α 0 q = -(δ * (3 / 2 + δ)) := by
        simp only [cbfResidual_apply, κ, ContinuousLinearMap.map_zero, add_zero, w]
        rw [hrie_inner]
        have hf0 : (f 0 q.val) 0 = -(1 + δ) + 1 / 2 := by
          change -(q.val 0 0) + q.val 0 1 = -(1 + δ) + 1 / 2
          rw [hq0, hq1]
        have hf1 : (f 0 q.val) 1 = -(1 + δ) - 1 / 2 := by
          change -(q.val 0 0) - q.val 0 1 = -(1 + δ) - 1 / 2
          rw [hq0, hq1]
        simp only [h, α, hq0, hq1, hf0, hf1]
        ring
      have hmax : max 0 (-cbfResidual νE f B κ w h α 0 q) = δ * (3 / 2 + δ) := by
        rw [hres, neg_neg]
        exact max_eq_right (by positivity)
      have hdir : normalizedControlDir (B 0) (h 0) (q.val 0) = δ⁻¹ := by
        rw [hdir_eq, hq0]
        ring_nf
      rw [staticFilter_apply, staticFilterSub_def, hmax, hdir, smul_eq_mul]
      field_simp [hδ_pos.ne']
    refine ⟨q, ⟨hdist_q, hq_mem⟩, ?_⟩
    rw [hp_static, sub_zero, WithNorm.norm_eq, lpBlockSeminorm_apply]
    have hnorm0 : ‖WithLp.toLp (2 : ℝ≥0∞) (staticFilter νE νU f B κ w h α q).val‖ =
        ‖(staticFilter νE νU f B κ w h α q).val 0‖ :=
      norm_toLp_fin1 (staticFilter νE νU f B κ w h α q).val
    rw [hnorm0, hq_static, Real.norm_of_nonneg (by positivity)]
    linarith
  · intro r hr M
    let δ : ℝ := min (r / 2) (1 / (4 * (max M 0 + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (by positivity)
    let q : WithNorm (∀ i, E i) νE :=
      ⟨fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 + δ, 1 / 2]⟩
    have hq0 : (q.val 0) 0 = 1 + δ := rfl
    have hq1 : (q.val 0) 1 = 1 / 2 := rfl
    have hp0 : (p.val 0) 0 = 1 := rfl
    have hp1 : (p.val 0) 1 = 1 / 2 := rfl
    have hdist_q : dist q p ≤ r := by
      rw [dist_eq_norm, WithNorm.norm_eq, lpBlockSeminorm_apply]
      have hnorm_sub : ‖WithLp.toLp (2 : ℝ≥0∞) (q - p).val‖ = ‖(q - p).val 0‖ :=
        norm_toLp_fin1 (q - p).val
      have hnorm0 : ‖(q - p).val 0‖ = δ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hc0 : (q - p).val 0 0 = δ := by
          change (q.val 0) 0 - (p.val 0) 0 = δ
          rw [hq0, hp0]
          ring
        have hc1 : (q - p).val 0 1 = 0 := by
          change (q.val 0) 1 - (p.val 0) 1 = 0
          rw [hq1, hp1]
          ring
        rw [hc0, hc1]
        simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact Real.sqrt_sq hδ_pos.le
      rw [hnorm_sub, hnorm0]
      exact (min_le_left _ _).trans (by linarith)
    have hq_mem : q ∈ networkSafeSet νE univ h := by
      refine ⟨mem_univ _, fun i ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [mem_localSafeSet, h, q]
      norm_num
      linarith
    let e0 : WithNorm (∀ i, E i) νE :=
      ⟨fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]⟩
    have he00 : (e0.val 0) 0 = 1 := rfl
    have he01 : (e0.val 0) 1 = 0 := rfl
    have he0_norm : ‖e0‖ = 1 := by
      rw [WithNorm.norm_eq, lpBlockSeminorm_apply]
      have hnorm0 : ‖WithLp.toLp (2 : ℝ≥0∞) e0.val‖ = ‖e0.val 0‖ := norm_toLp_fin1 e0.val
      rw [hnorm0, EuclideanSpace.norm_eq, Fin.sum_univ_two, he00, he01]
      simp
    have hgain_q : ‖filterActuationGain νE νU B h q‖ ≥ (2 * δ)⁻¹ := by
      have hle : ‖filterActuationGain νE νU B h q e0‖ ≤
          ‖filterActuationGain νE νU B h q‖ * ‖e0‖ :=
        (filterActuationGain νE νU B h q).le_opNorm e0
      rw [he0_norm, mul_one] at hle
      have hge : (2 * δ)⁻¹ ≤ ‖filterActuationGain νE νU B h q e0‖ := by
        rw [WithNorm.norm_eq, lpBlockSeminorm_apply]
        have hnorm0 : ‖WithLp.toLp (2 : ℝ≥0∞) (filterActuationGain νE νU B h q e0).val‖ =
            ‖(filterActuationGain νE νU B h q e0).val 0‖ :=
          norm_toLp_fin1 (filterActuationGain νE νU B h q e0).val
        have hval0 : (filterActuationGain νE νU B h q e0).val 0 = (2 * δ)⁻¹ := by
          rw [filterActuationGain_apply, hrie_inner, hdir_eq, hq0, hq1, he00, he01,
            smul_eq_mul, add_sub_cancel_left]
          field_simp [hδ_pos.ne']
          ring
        rw [hnorm0, hval0, Real.norm_of_nonneg (by positivity)]
      exact hge.trans hle
    have hM_lt : M < (2 * δ)⁻¹ := by
      have hle1 : δ ≤ 1 / (4 * (max M 0 + 1)) := min_le_right _ _
      have hdiv : 2 * (1 / (4 * (max M 0 + 1))) = (2 * (max M 0 + 1))⁻¹ := by
        field_simp
        ring
      have h1 : 2 * δ ≤ (2 * (max M 0 + 1))⁻¹ := by linarith
      have h2 : 2 * (max M 0 + 1) ≤ (2 * δ)⁻¹ :=
        (le_inv_comm₀ (by positivity : (0 : ℝ) < 2 * δ)
          (by positivity : (0 : ℝ) < 2 * (max M 0 + 1))).mp h1
      have h3 : M < 2 * (max M 0 + 1) := by
        linarith [le_max_left M 0, le_max_right M 0]
      exact h3.trans_le h2
    exact ⟨q, ⟨hdist_q, hq_mem⟩, hM_lt.trans_le hgain_q⟩

/-- **Counterexample 3 (Time-varying exogenous disturbance `t ↦ w(t)` in `\eqref{eq:z_bound}`)**:
Time-varying static safety filter `s_tv(x, t)` evaluating `\eqref{eq:qp_solutionReLU}` at a
time-dependent disturbance `w(t)`. -/
noncomputable def timeVaryingStaticFilter {N : ℕ} {E U : Fin N → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
    [∀ i, FiniteDimensional ℝ (U i)]
    (νE : Seminorm ℝ (∀ i, E i)) (νU : Seminorm ℝ (∀ i, U i))
    (f : ∀ i, (∀ j, E j) → E i) (B : ∀ i, U i →L[ℝ] E i) (κ : ∀ i, E i → U i)
    (w : ℝ → (∀ i, E i)) (h : ∀ i, E i → ℝ) (α : Fin N → ℝ → ℝ)
    (x : WithNorm (∀ i, E i) νE) (t : ℝ) : WithNorm (∀ i, U i) νU :=
  staticFilter νE νU f B κ (w t) h α x

/-- On the scalar linear contractive system `ẋ = -x + z + w(t)` (`c_F = -1`), `B = 1`, `h(x) = x`,
`α(r) = r`, with smooth bounded time-varying disturbance `w(t) = -t - 1`, `ε = 1`, exact derivative
measurements `e(t) ≡ 0`, and smooth closed-loop solution `(x(t), z(t))` on `[0, 1]`, the
time-varying static filter `s_tv(x, t) = t + 1` is independent of `x` (`l_{s,x} = 0`), yet
`\eqref{eq:z_bound}` evaluates to `0 < 1 - exp (-1) = ‖z(1) - s_tv(x(1), 1)‖`, refuting literal
Proposition 1 when `t ↦ w(t)` varies in time. -/
theorem erratum_time_varying_disturbance_counterexample :
    let E : Fin 1 → Type := fun _ ↦ ℝ
    let U : Fin 1 → Type := fun _ ↦ ℝ
    let νE : Seminorm ℝ (∀ i, E i) := lpBlockSeminorm E 2 (by norm_num)
    let νU : Seminorm ℝ (∀ i, U i) := lpBlockSeminorm U 2 (by norm_num)
    let B : ∀ _ : Fin 1, ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let f : ∀ _ : Fin 1, (∀ _ : Fin 1, ℝ) → ℝ := fun _ x ↦ -(x 0)
    let κ : ∀ _ : Fin 1, ℝ → ℝ := fun _ _ ↦ 0
    let h : ∀ _ : Fin 1, ℝ → ℝ := fun _ xi ↦ xi
    let α : Fin 1 → ℝ → ℝ := fun _ r ↦ r
    let w : ℝ → (∀ _ : Fin 1, ℝ) := fun t _ ↦ -t - 1
    let x : ℝ → WithNorm (∀ i, E i) νE := fun t ↦ ⟨fun _ ↦ (t + 1) * Real.exp (-t) - 1⟩
    let z : ℝ → WithNorm (∀ i, U i) νU := fun t ↦ ⟨fun _ ↦ t + Real.exp (-t)⟩
    let xHatDot : ℝ → (∀ _ : Fin 1, ℝ) := fun t _ ↦ -t * Real.exp (-t)
    IsContractiveOn univ (nominalField νE f (fun i ↦ (B i).toLinearMap) κ) (-1) ∧
    (∀ t : ℝ, IsStrongWellPosedFilter νE f B κ (w t) h α univ) ∧
    (∀ t : ℝ, IsNetworkCBFWithAlpha νE univ f B (w t) h α) ∧
    (∀ i, IsExtendedClassKInf (α i)) ∧
    IsBlockMonotone νU ∧
    (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Metric.closedBall 0 2) ∧
    (∀ t : ℝ, HasDerivAt x
      (nominalField νE f (fun i ↦ (B i).toLinearMap) κ (x t) +
        blockDiagCLM νU νE B (z t) + ⟨w t⟩) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z
      (dynamicFastFilterField νE νU B h α 1 (x t) (z t) (xHatDot t)) t) ∧
    (∀ t : ℝ, estimationError νE x xHatDot t = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ a b : WithNorm (∀ i, E i) νE,
      ‖timeVaryingStaticFilter νE νU f B κ w h α a t -
        timeVaryingStaticFilter νE νU f B κ w h α b t‖ ≤ 0 * ‖a - b‖) ∧
    Real.exp (-((1 : ℝ)⁻¹ * (1 - 0))) *
        ‖z 0 - timeVaryingStaticFilter νE νU f B κ w h α (x 0) 0‖ +
      0 <
      ‖z 1 - timeVaryingStaticFilter νE νU f B κ w h α (x 1) 1‖ := by
  intro E U νE νU B f κ h α w x z xHatDot
  have hgrad : ∀ xi : ℝ, rieGrad (h 0) xi = 1 := fun xi ↦ by
    simpa [h] using rieGrad_affine_real 0 xi
  have hdir : ∀ xi : ℝ, normalizedControlDir (B 0) (h 0) xi = 1 := fun xi ↦
    normalizedControlDir_id_real (h 0) xi (hgrad xi)
  have hwell : ∀ t : ℝ, IsStrongWellPosedFilter νE f B κ (w t) h α univ := fun t ↦ by
    refine ⟨fun y _ ↦ ⟨fun _ ↦ -(w t 0), fun i ↦ ?_⟩, fun y _ i ↦ ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [nominalField_apply, hgrad, f, B, κ, h, α]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have hadj : (B 0).adjoint (rieGrad (h 0) (y.val 0)) = 1 := by
        rw [hgrad]
        apply ext_inner_right ℝ fun u ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [B]
      rw [controlLieVec_apply, hadj]
      norm_num
  have hα_k : ∀ i, IsExtendedClassKInf (α i) := fun _ ↦ by
    simpa [α] using isExtendedClassKInf_mul_left zero_lt_one
  have hscalar_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ ↦ (τ + 1) * Real.exp (-τ) - 1) (-t * Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hprod := (h1.mul h2).sub_const 1
    refine hprod.congr_deriv ?_
    ring
  have hx_hasDeriv : ∀ t : ℝ,
      HasDerivAt x (⟨fun _ ↦ -t * Real.exp (-t)⟩ : WithNorm (∀ i, E i) νE) t := fun t ↦ by
    let e0 : WithNorm (∀ i, E i) νE := ⟨fun _ ↦ 1⟩
    have hx_eq : x = fun τ : ℝ ↦ ((τ + 1) * Real.exp (-τ) - 1) • e0 := by
      ext τ i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [x, e0, smul_eq_mul]
    rw [hx_eq]
    convert (hscalar_deriv t).smul_const e0 using 1
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [e0, smul_eq_mul]
  have hz_scalar_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ ↦ τ + Real.exp (-τ)) (1 - Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert h1.add h2 using 1
  have hz_hasDeriv : ∀ t : ℝ,
      HasDerivAt z (⟨fun _ ↦ 1 - Real.exp (-t)⟩ : WithNorm (∀ i, U i) νU) t := fun t ↦ by
    let u0 : WithNorm (∀ i, U i) νU := ⟨fun _ ↦ 1⟩
    have hz_eq : z = fun τ : ℝ ↦ (τ + Real.exp (-τ)) • u0 := by
      ext τ i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [z, u0, smul_eq_mul]
    rw [hz_eq]
    convert (hz_scalar_deriv t).smul_const u0 using 1
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [u0, smul_eq_mul]
  have hs_at : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : WithNorm (∀ i, E i) νE,
      timeVaryingStaticFilter νE νU f B κ w h α y t = ⟨fun _ ↦ t + 1⟩ := fun t ht y ↦ by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hres : cbfResidual νE f B κ (w t) h α 0 y = -t - 1 := by
      simp [cbfResidual_apply, hgrad, f, B, κ, w, h, α]
    have hmax : max 0 (-cbfResidual νE f B κ (w t) h α 0 y) = t + 1 := by
      rw [hres, show -(-t - 1) = t + 1 by ring]
      exact max_eq_right (by linarith [ht.1])
    rw [timeVaryingStaticFilter, staticFilter_apply, staticFilterSub_def, hmax, hdir, smul_eq_mul,
      mul_one]
  refine ⟨?_, hwell, fun t ↦ (isNetworkCBFWithAlpha_iff_nominal κ).mpr ⟨hα_k, (hwell t).1⟩, hα_k,
    isBlockMonotone_lpBlockSeminorm U 2 (by norm_num), ?_,
    fun t ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_, fun t ht a b ↦ ?_, ?_⟩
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
  · intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, WithNorm.norm_eq, lpBlockSeminorm_apply,
      norm_toLp_fin1, Real.norm_eq_abs]
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hlo : -2 ≤ (t + 1) * Real.exp (-t) - 1 := by nlinarith [ht.1]
    have hhi : (t + 1) * Real.exp (-t) - 1 ≤ 2 := by nlinarith [ht.2]
    exact abs_le.mpr ⟨hlo, hhi⟩
  · have hrhs : nominalField νE f (fun i ↦ (B i).toLinearMap) κ (x t) +
        blockDiagCLM νU νE B (z t) + ⟨w t⟩ = ⟨fun _ ↦ -t * Real.exp (-t)⟩ := by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [WithNorm.val_add, f, B, κ, x, z, w]
      change -((t + 1) * Real.exp (-t) - 1) + 0 + (t + Real.exp (-t)) + (-t - 1) =
        -t * Real.exp (-t)
      ring
    rw [hrhs]
    exact hx_hasDeriv t
  · have hrhs : dynamicFastFilterField νE νU B h α 1 (x t) (z t) (xHatDot t) =
        ⟨fun _ ↦ 1 - Real.exp (-t)⟩ := by
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have h_eta : etaHat νE B h α 0 (x t) ((z t).val 0) (xHatDot t 0) = -t - 1 := by
        rw [etaHat_apply, hgrad, show ⟪(1 : ℝ), xHatDot t 0 - B 0 ((z t).val 0)⟫_ℝ =
          xHatDot t 0 - B 0 ((z t).val 0) from mul_one _]
        simp only [B, ContinuousLinearMap.id_apply, xHatDot, h, x, α]
        have hzt : (z t).val 0 = t + Real.exp (-t) := rfl
        rw [hzt]
        ring
      have hmax : max 0 (-etaHat νE B h α 0 (x t) ((z t).val 0) (xHatDot t 0)) = t + 1 := by
        rw [h_eta, show -(-t - 1) = t + 1 by ring]
        exact max_eq_right (by linarith [ht.1])
      rw [dynamicFastFilterField_apply, dynamicFilterSub_apply, hmax, hdir]
      simp only [inv_one, smul_eq_mul, mul_one, one_mul]
      have hzt : (z t).val 0 = t + Real.exp (-t) := rfl
      rw [hzt]
      ring
    rw [hrhs]
    exact hz_hasDeriv t
  · ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [estimationError_apply, (hx_hasDeriv t).deriv]
    simp [xHatDot]
  · rw [hs_at t ht a, hs_at t ht b, sub_self, norm_zero, zero_mul]
  · have hz0_eq : z 0 - timeVaryingStaticFilter νE νU f B κ w h α (x 0) 0 = 0 := by
      rw [hs_at 0 ⟨le_rfl, zero_le_one⟩ (x 0)]
      ext i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp [z]
    have hz1_pos : 0 < ‖z 1 - timeVaryingStaticFilter νE νU f B κ w h α (x 1) 1‖ := by
      rw [hs_at 1 ⟨zero_le_one, le_rfl⟩ (x 1), norm_pos_iff]
      intro hzero
      have hi := congrArg (fun v : WithNorm (∀ i, U i) νU ↦ v.val 0) hzero
      simp [z] at hi
      have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    rw [hz0_eq, norm_zero, mul_zero, zero_add]
    exact hz1_pos

end Counterexamples

end Papers.arxiv_2603_03632
