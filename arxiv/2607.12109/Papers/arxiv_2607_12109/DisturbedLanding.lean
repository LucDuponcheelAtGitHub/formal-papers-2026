module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Upadhyay, Siddhartha Ganguly,
   Debasish Chatterjee, "Exact Solutions to a Class of Constrained Optimal Control Problems via
   Lossless Convexification for Digital Control", arXiv:2607.12109v1,
   https://arxiv.org/abs/2607.12109, DOI: https://doi.org/10.1016/j.automatica.2026.113169.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12109.CSIPFormulation
public import Papers.arxiv_2607_12109.PlanetaryLanding
public import Papers.arxiv_2607_12109.ProblemSetup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Case IV: Disturbed Fuel-Optimal Planetary Landing Infeasibility

Formalizes the sinusoidal-disturbance Case IV benchmark from `Numerics.tex` Section 4.4 of
`arXiv:2607.12109v1`:

1. **Disturbed LTI dynamics**: sinusoidal disturbance `landingDisturbance`
   (`w(t) = (0, 0, 0, sin t, 0, cos t)`) and disturbed state trajectory `landingDisturbedState`
   starting from `landingX0CaseI`.
2. **Continuous-time piecewise-constant infeasibility**: explicit Rolle-theorem proof at
   `t = 0, 0.1, 0.2` for `N = 100, T = 21` (`landingCaseIV_continuous_infeasible`), general
   infeasibility on any nonempty subinterval of `[0, π/2]` where `u` is constant
   (`landingCaseIV_constOn_infeasible`), and arbitrary-grid uniform piecewise-constant
   infeasibility (`landingCaseIV_param_infeasible`).
3. **Smooth cancellation witness**: `landingCaseIV_continuous_cancel_witness` exhibits a smooth
   control `u(t) = (0, 3.71 + sin t, 0)` satisfying `‖u(t)‖ ∈ [2, 10]` and
   `landingDisturbedState u t ∈ landingSubspace` for all `t ∈ [0, 21]`.
4. **Finite-sample infeasibility on `𝒯'`**: exact representation of the 100-point sample
   `landingCaseIVSample` from `Numerics.tex:145` and an alternating telescoping proof that no
   `w : ParamSpace 3 100` hits `(0, 0)` at `T = 21` while remaining in `landingSubspace` on
   `landingCaseIVSample` (`landingCaseIV_sample_infeasible`).

## Main declarations

- `Papers.arxiv_2607_12109.landingDisturbance`, `Papers.arxiv_2607_12109.landingDisturbedState`.
- `Papers.arxiv_2607_12109.landingCaseIV_continuous_infeasible`,
  `Papers.arxiv_2607_12109.landingCaseIV_constOn_infeasible`,
  `Papers.arxiv_2607_12109.landingCaseIV_param_infeasible`.
- `Papers.arxiv_2607_12109.landingCaseIV_continuous_cancel_witness`.
- `Papers.arxiv_2607_12109.landingCaseIVSample`,
  `Papers.arxiv_2607_12109.landingCaseIVSample_mem_Icc`,
  `Papers.arxiv_2607_12109.gridPoint_mem_range_landingCaseIVSample`,
  `Papers.arxiv_2607_12109.landingCaseIV_sample_infeasible`.

## Source correspondence

Anchored to `Numerics.tex` (`arXiv:2607.12109v1`):
- Section 4.4, Eq. (56)–Eq. (58), and
  `\mathcal{T}'` (`Numerics.tex:145-155`): `landingDisturbance`, `landingDisturbedState`,
  `landingCaseIV_continuous_infeasible`, `landingCaseIV_constOn_infeasible`,
  `landingCaseIV_param_infeasible`, `landingCaseIVSample`, `landingCaseIV_sample_infeasible`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2607_12109

section CaseIVInfeasibility

private lemma norm_sq_euclideanFin3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma intervalIntegrable_proj {n : ℕ} {f : ℝ → Fin n → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin n) :
    IntervalIntegrable (fun s ↦ f s i) volume a b :=
  let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma integral_sub_id_const (t a b c : ℝ) :
    ∫ s in a..b, (t - s) * c = c * (t * (b - a) - (b ^ 2 - a ^ 2) / 2) := by
  have h1 : (fun s : ℝ ↦ (t - s) * c) = fun s ↦ t * c - c * s := by funext s; ring
  have h2 : IntervalIntegrable (fun s : ℝ ↦ c * s) volume a b :=
    (continuous_id.intervalIntegrable a b).const_mul c
  rw [h1, intervalIntegral.integral_sub intervalIntegrable_const h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]; ring

/-- Known sinusoidal disturbance `w(t) = (0, 0, 0, sin t, 0, cos t) ∈ ℝ⁶` for Case IV. -/
@[expose]
noncomputable def landingDisturbance (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![0, 0, 0, Real.sin t, 0, Real.cos t]

theorem landingDisturbance_def (t : ℝ) :
    landingDisturbance t = WithLp.toLp 2 ![0, 0, 0, Real.sin t, 0, Real.cos t] := rfl

@[simp]
theorem landingDisturbance_ofLp (t : ℝ) :
    (landingDisturbance t).ofLp = ![0, 0, 0, Real.sin t, 0, Real.cos t] := rfl

/-- Disturbed Case IV state trajectory `x(t; x₀, u, w)` starting from `landingX0CaseI`. -/
@[expose]
noncomputable def landingDisturbedState (u : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (Matrix.linearVariationOfConstants landingA
    (fun τ ↦ landingB *ᵥ (u τ).ofLp + landingGravity.ofLp + (landingDisturbance τ).ofLp)
    0 landingX0CaseI.ofLp t)

theorem landingDisturbedState_def (u : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    landingDisturbedState u t = WithLp.toLp 2 (Matrix.linearVariationOfConstants landingA
      (fun τ ↦ landingB *ᵥ (u τ).ofLp + landingGravity.ofLp + (landingDisturbance τ).ofLp)
      0 landingX0CaseI.ofLp t) := rfl

private noncomputable def disturbedForcing (u : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    Fin 6 → ℝ :=
  landingB *ᵥ (u τ).ofLp + landingGravity.ofLp + (landingDisturbance τ).ofLp

private lemma disturbedForcing_zero_pos (u : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    disturbedForcing u τ 0 = 0 ∧ disturbedForcing u τ 1 = 0 ∧ disturbedForcing u τ 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [disturbedForcing, Matrix.mulVec, dotProduct]

private lemma disturbedForcing_vel_diff (u : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    disturbedForcing u τ 3 - disturbedForcing u τ 4 =
      (u τ).ofLp 0 - (u τ).ofLp 1 + 3.71 + Real.sin τ := by
  simp only [disturbedForcing, Pi.add_apply, Matrix.mulVec, dotProduct, landingGravity_ofLp,
    landingDisturbance_ofLp, Fin.sum_univ_three, Fin.isValue, landingB_apply]
  norm_num; ring

private lemma intervalIntegrable_disturbance (a b : ℝ) :
    IntervalIntegrable (fun τ ↦ (landingDisturbance τ).ofLp) volume a b := by
  refine Continuous.intervalIntegrable (continuous_pi fun i ↦ ?_) a b
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact Real.continuous_sin
  · exact continuous_const
  · exact Real.continuous_cos

private lemma intervalIntegrable_disturbedForcing {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsPiecewiseContinuousOn u 0 21) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 21)
    (hb : b ∈ Icc (0 : ℝ) 21) :
    IntervalIntegrable (disturbedForcing u) volume a b := by
  have hu_int : IntervalIntegrable u volume 0 21 := hu.intervalIntegrable (by norm_num)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 6 → ℝ) :=
    landingB.mulVecLin.toContinuousLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hB : IntervalIntegrable (fun τ ↦ landingB *ᵥ (u τ).ofLp + landingGravity.ofLp)
      volume 0 21 :=
    ⟨(L.integrable_comp hu_int.1).add (integrable_const _),
      (L.integrable_comp hu_int.2).add (integrable_const _)⟩
  exact (hB.add (intervalIntegrable_disturbance 0 21)).mono_set (uIcc_subset_uIcc
    (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 21)] using ha)
    (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 21)] using hb))

private lemma intervalIntegrable_disturbedForcing_param {N : ℕ} (hN : 0 < N)
    (α : Fin N → EuclideanSpace ℝ (Fin 3)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 21) (hb : b ∈ Icc (0 : ℝ) 21) :
    IntervalIntegrable (disturbedForcing (paramControlFun 21 N α)) volume a b :=
  (intervalIntegrable_landingForcing (by norm_num) hN α ha hb).add
    (intervalIntegrable_disturbance a b)

private noncomputable def landingDiscrepancy (u : ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : ℝ :=
  (u τ).ofLp 0 - (u τ).ofLp 1 + 3.71 + Real.sin τ

private lemma intervalIntegrable_landingDiscrepancy_of_forcing
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (hf : IntervalIntegrable (disturbedForcing u) volume a b) :
    IntervalIntegrable (landingDiscrepancy u) volume a b := by
  let L : (Fin 6 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 3 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 4
  have hL : IntervalIntegrable (fun τ ↦ L (disturbedForcing u τ)) volume a b :=
    ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
  exact hL.congr fun τ _ ↦ disturbedForcing_vel_diff u τ

private lemma landingDisturbedState_pos_diff {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hf : IntervalIntegrable (disturbedForcing u) volume 0 t) :
    (landingDisturbedState u t).ofLp 0 - (landingDisturbedState u t).ofLp 1 =
      ∫ τ in (0 : ℝ)..t, (t - τ) * landingDiscrepancy u τ := by
  have h0 : Matrix.linearVariationOfConstants landingA (disturbedForcing u) 0
      landingX0CaseI.ofLp t 0 = 400 + t * -10 +
      ∫ s in (0 : ℝ)..t, (t - s) * disturbedForcing u s 3 :=
    linearVariationOfConstants_landingA_pos (disturbedForcing u)
      (disturbedForcing_zero_pos u) (x0 := landingX0CaseI.ofLp) hf 0
  have h1 : Matrix.linearVariationOfConstants landingA (disturbedForcing u) 0
      landingX0CaseI.ofLp t 1 = 400 + t * -10 +
      ∫ s in (0 : ℝ)..t, (t - s) * disturbedForcing u s 4 :=
    linearVariationOfConstants_landingA_pos (disturbedForcing u)
      (disturbedForcing_zero_pos u) (x0 := landingX0CaseI.ofLp) hf 1
  have hint3 : IntervalIntegrable (fun τ ↦ (t - τ) * disturbedForcing u τ 3) volume 0 t :=
    (intervalIntegrable_proj hf 3).continuousOn_smul
      ((continuous_const (y := t)).sub continuous_id).continuousOn
  have hint4 : IntervalIntegrable (fun τ ↦ (t - τ) * disturbedForcing u τ 4) volume 0 t :=
    (intervalIntegrable_proj hf 4).continuousOn_smul
      ((continuous_const (y := t)).sub continuous_id).continuousOn
  rw [landingDisturbedState_def, WithLp.ofLp_toLp]
  change Matrix.linearVariationOfConstants landingA (disturbedForcing u) 0 landingX0CaseI.ofLp t 0 -
    Matrix.linearVariationOfConstants landingA (disturbedForcing u) 0 landingX0CaseI.ofLp t 1 = _
  rw [h0, h1, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint3 hint4]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [← mul_sub, disturbedForcing_vel_diff]; rfl

private lemma landingDisturbedState_vel_diff {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hf : IntervalIntegrable (disturbedForcing u) volume 0 t) :
    (landingDisturbedState u t).ofLp 3 - (landingDisturbedState u t).ofLp 4 =
      ∫ τ in (0 : ℝ)..t, landingDiscrepancy u τ := by
  have h3 : Matrix.linearVariationOfConstants landingA (disturbedForcing u) 0
      landingX0CaseI.ofLp t 3 = -10 + ∫ s in (0 : ℝ)..t, disturbedForcing u s 3 :=
    linearVariationOfConstants_landingA_vel (disturbedForcing u)
      (x0 := landingX0CaseI.ofLp) hf 0
  have h4 : Matrix.linearVariationOfConstants landingA (disturbedForcing u) 0
      landingX0CaseI.ofLp t 4 = -10 + ∫ s in (0 : ℝ)..t, disturbedForcing u s 4 :=
    linearVariationOfConstants_landingA_vel (disturbedForcing u)
      (x0 := landingX0CaseI.ofLp) hf 1
  rw [landingDisturbedState_def, WithLp.ofLp_toLp]
  change Matrix.linearVariationOfConstants landingA (disturbedForcing u) 0 landingX0CaseI.ofLp t 3 -
    Matrix.linearVariationOfConstants landingA (disturbedForcing u) 0 landingX0CaseI.ofLp t 4 = _
  rw [h3, h4, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (intervalIntegrable_proj hf 3) (intervalIntegrable_proj hf 4)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [disturbedForcing_vel_diff]; rfl

private lemma integral_sub_mul_sin (a b : ℝ) :
    ∫ τ in a..b, (b - τ) * Real.sin τ = (b - a) * Real.cos a - (Real.sin b - Real.sin a) := by
  let F : ℝ → ℝ := fun τ ↦ -(b - τ) * Real.cos τ - Real.sin τ
  have hderiv : ∀ τ ∈ uIcc a b, HasDerivAt F ((b - τ) * Real.sin τ) τ := by
    intro τ _
    have hlin : HasDerivAt (fun x ↦ -(b - x)) 1 τ :=
      (((hasDerivAt_const τ b).sub (hasDerivAt_id τ)).neg).congr_deriv (by ring)
    exact ((hlin.mul (Real.hasDerivAt_cos τ)).sub (Real.hasDerivAt_sin τ)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul Real.continuous_sin)
      a b)]
  simp only [F, sub_self, neg_zero, zero_mul, zero_sub]; ring

private lemma integral_sub_const_add_sin (a b c : ℝ) :
    ∫ τ in a..b, (b - τ) * (c + Real.sin τ) =
      c * (b - a) ^ 2 / 2 + (b - a) * Real.cos a - (Real.sin b - Real.sin a) := by
  have heq : (fun τ ↦ (b - τ) * (c + Real.sin τ)) = fun τ ↦ (b - τ) * c + (b - τ) * Real.sin τ := by
    funext τ; ring
  have h1 : IntervalIntegrable (fun τ ↦ (b - τ) * c) volume a b :=
    Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul continuous_const) a b
  have h2 : IntervalIntegrable (fun τ ↦ (b - τ) * Real.sin τ) volume a b :=
    Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul Real.continuous_sin) a b
  rw [heq, intervalIntegral.integral_add h1 h2, integral_sub_id_const, integral_sub_mul_sin]
  ring

/-- Continuous-time infeasibility of Case IV for `N = 100, T = 21`:
evaluating `r₁(t) - r₂(t) = 0` at `t = 0, 0.1, 0.2` (inside `[0, 0.21)`) contradicts
`Real.strictMonoOn_sin`. -/
theorem landingCaseIV_continuous_infeasible (α : Fin 100 → EuclideanSpace ℝ (Fin 3)) :
    ¬ (∀ t ∈ Icc (0 : ℝ) 21,
      landingDisturbedState (paramControlFun 21 100 α) t ∈ landingSubspace) := by
  intro hsub
  let u := paramControlFun 21 100 α
  let c : ℝ := (α 0).ofLp 0 - (α 0).ofLp 1 + 3.71
  let g : ℝ → ℝ := fun t ↦ c * (t ^ 2 / 2) + (t - Real.sin t)
  have h_eval : ∀ t ∈ Ico (0 : ℝ) 0.21,
      (landingDisturbedState u t).ofLp 0 - (landingDisturbedState u t).ofLp 1 = g t := by
    intro t ht
    rw [landingDisturbedState_pos_diff (intervalIntegrable_disturbedForcing_param (by norm_num) α
      ⟨le_rfl, by norm_num⟩ ⟨ht.1, by linarith [ht.2]⟩)]
    have hcongr : ∫ τ in (0 : ℝ)..t, (t - τ) * landingDiscrepancy u τ =
        ∫ τ in (0 : ℝ)..t, (t - τ) * (c + Real.sin τ) := by
      refine intervalIntegral.integral_congr_uIoo fun τ hτ ↦ ?_
      rw [uIoo_of_le ht.1] at hτ
      have hτ_ico : τ ∈ Ico (Dynamics.timeGridNode 0 21 100 0)
          (Dynamics.timeGridNode 0 21 100 (0 + 1)) := by
        simp only [Dynamics.timeGridNode_apply, Dynamics.timeGridStep_apply]
        constructor <;> linarith [hτ.1, hτ.2, ht.2]
      have hu_eq : u τ = α 0 :=
        paramControlFun_eq_of_mem_Ico (by norm_num) (by norm_num) (by norm_num) α hτ_ico
      simp only [landingDiscrepancy, u, hu_eq, c]
    rw [hcongr, integral_sub_const_add_sin]
    simp only [g, sub_zero, Real.cos_zero, Real.sin_zero]; ring
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 0.1 = 0 := by
    have hm := hsub 0.1 ⟨by norm_num, by norm_num⟩; rw [mem_landingSubspace_iff] at hm
    rw [← h_eval 0.1 ⟨by norm_num, by norm_num⟩]; exact sub_eq_zero.mpr hm
  have hg2 : g 0.2 = 0 := by
    have hm := hsub 0.2 ⟨by norm_num, by norm_num⟩; rw [mem_landingSubspace_iff] at hm
    rw [← h_eval 0.2 ⟨by norm_num, by norm_num⟩]; exact sub_eq_zero.mpr hm
  let g' : ℝ → ℝ := fun t ↦ c * t + (1 - Real.cos t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
    (((hasDerivAt_pow 2 t).div_const 2).const_mul c).fun_add
      ((hasDerivAt_id t).fun_sub (Real.hasDerivAt_sin t)) |>.congr_deriv (by dsimp [g']; ring)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (c + Real.sin t) t := fun t ↦
    (((hasDerivAt_id t).const_mul c).fun_add
      ((hasDerivAt_const t 1).fun_sub (Real.hasDerivAt_cos t))).congr_deriv (by ring)
  obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_zero (by norm_num : (0 : ℝ) < 0.1)
    (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
    (hg0.trans hg1.symm) (fun t _ ↦ hg_deriv t)
  obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_hasDerivAt_eq_zero (by norm_num : (0.1 : ℝ) < 0.2)
    (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
    (hg1.trans hg2.symm) (fun t _ ↦ hg_deriv t)
  obtain ⟨η₁, hη₁, hη₁_eq⟩ := exists_hasDerivAt_eq_zero hξ₁.1
    (continuous_iff_continuousAt.mpr fun t ↦ (hg'_deriv t).continuousAt).continuousOn
    ((by simp [g'] : g' 0 = 0).trans hξ₁_eq.symm) (fun t _ ↦ hg'_deriv t)
  obtain ⟨η₂, hη₂, hη₂_eq⟩ := exists_hasDerivAt_eq_zero (hξ₁.2.trans hξ₂.1)
    (continuous_iff_continuousAt.mpr fun t ↦ (hg'_deriv t).continuousAt).continuousOn
    (hξ₁_eq.trans hξ₂_eq.symm) (fun t _ ↦ hg'_deriv t)
  have hpi : (0.2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin_lt := Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos, hη₁.1], by linarith [hη₁.2, hξ₁.2, hpi]⟩
    ⟨by linarith [Real.pi_pos, hξ₁.1, hη₂.1], by linarith [hη₂.2, hξ₂.2, hpi]⟩
    (hη₁.2.trans hη₂.1)
  linarith [hη₁_eq, hη₂_eq, hsin_lt]

/-- General continuous-time infeasibility for any piecewise-continuous control `u` on `[0, 21]`
that is constant on some nonempty open subinterval `(a, b) ⊆ [0, π/2]`. -/
theorem landingCaseIV_constOn_infeasible {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsPiecewiseContinuousOn u 0 21) {a b : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ Icc 0 (Real.pi / 2)) {c : EuclideanSpace ℝ (Fin 3)}
    (hconst : EqOn u (fun _ ↦ c) (Ioo a b)) :
    ¬ (∀ t ∈ Ioo a b, landingDisturbedState u t ∈ landingSubspace) := by
  intro hall
  have hpi21 : Real.pi / 2 ≤ 21 := by linarith [Real.pi_lt_d2]
  have hab_Icc : ∀ t ∈ Ioo a b, t ∈ Icc (0 : ℝ) 21 := fun t ht ↦
    ⟨(hsub ht).1, (hsub ht).2.trans hpi21⟩
  let g := landingDiscrepancy u
  let F : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, g τ
  let G : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, τ * g τ
  have hg_cont : ContinuousOn g (Ioo a b) := by
    have heq : EqOn g (fun t ↦ c.ofLp 0 - c.ofLp 1 + 3.71 + Real.sin t) (Ioo a b) :=
      fun t ht ↦ by simp only [g, landingDiscrepancy, hconst ht]
    exact (continuous_const.add Real.continuous_sin).continuousOn.congr heq
  have hF_deriv : ∀ t ∈ Ioo a b, HasDerivAt F (g t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_landingDiscrepancy_of_forcing
        (intervalIntegrable_disturbedForcing hu ⟨le_rfl, by norm_num⟩ (hab_Icc t ht)))
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hG_deriv : ∀ t ∈ Ioo a b, HasDerivAt G (t * g t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_landingDiscrepancy_of_forcing
        (intervalIntegrable_disturbedForcing hu ⟨le_rfl, by norm_num⟩
          (hab_Icc t ht))).continuousOn_smul continuous_id.continuousOn)
      ((continuous_id.continuousOn.mul hg_cont).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      ((continuous_id.continuousOn.mul hg_cont).continuousAt (isOpen_Ioo.mem_nhds ht))
  have hy_zero : ∀ t ∈ Ioo a b, t * F t - G t = 0 := fun t ht ↦ by
    have hf := intervalIntegrable_disturbedForcing hu ⟨le_rfl, by norm_num⟩ (hab_Icc t ht)
    have hdiff := landingDisturbedState_pos_diff hf
    have hmem := hall t ht; rw [mem_landingSubspace_iff] at hmem
    rw [sub_eq_zero.mpr hmem] at hdiff
    have hg_int := intervalIntegrable_landingDiscrepancy_of_forcing hf
    have h1 : IntervalIntegrable (fun τ ↦ t * g τ) volume 0 t := hg_int.const_mul t
    have h2 : IntervalIntegrable (fun τ ↦ τ * g τ) volume 0 t :=
      hg_int.continuousOn_smul continuous_id.continuousOn
    have hsplit : (∫ τ in (0 : ℝ)..t, (t - τ) * g τ) = t * F t - G t := by
      have heq : (fun τ ↦ (t - τ) * g τ) = fun τ ↦ t * g τ - τ * g τ := by funext τ; ring
      rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
    linarith [hdiff, hsplit]
  have hF_zero : ∀ t ∈ Ioo a b, F t = 0 := fun t ht ↦ by
    have hconst_der : HasDerivAt (fun s ↦ s * F s - G s) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hy_zero s hs)
    simpa using (((hasDerivAt_id t).mul (hF_deriv t ht)).sub (hG_deriv t ht)).unique hconst_der
  have hg_zero : ∀ t ∈ Ioo a b, g t = 0 := fun t ht ↦
    (hF_deriv t ht).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hF_zero s hs))
  let t₁ := (2 * a + b) / 3
  let t₂ := (a + 2 * b) / 3
  have ht₁ : t₁ ∈ Ioo a b := by dsimp only [t₁]; exact ⟨by linarith, by linarith⟩
  have ht₂ : t₂ ∈ Ioo a b := by dsimp only [t₂]; exact ⟨by linarith, by linarith⟩
  have h1 := hg_zero t₁ ht₁; simp only [g, landingDiscrepancy, hconst ht₁] at h1
  have h2 := hg_zero t₂ ht₂; simp only [g, landingDiscrepancy, hconst ht₂] at h2
  have hsin_lt := Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos, (hsub ht₁).1], (hsub ht₁).2⟩
    ⟨by linarith [Real.pi_pos, (hsub ht₂).1], (hsub ht₂).2⟩
    (by dsimp only [t₁, t₂]; linarith)
  linarith

/-- Continuous-time infeasibility for any uniform piecewise-constant control
`paramControlFun 21 N α` with arbitrary `0 < N`. -/
theorem landingCaseIV_param_infeasible {N : ℕ} (hN : 0 < N)
    (α : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ¬ (∀ t ∈ Icc (0 : ℝ) 21,
      landingDisturbedState (paramControlFun 21 N α) t ∈ landingSubspace) := by
  intro hall
  let b : ℝ := min (21 / (N : ℝ)) (Real.pi / 2)
  have hb_pos : 0 < b :=
    lt_min (div_pos (by norm_num) (Nat.cast_pos.mpr hN)) (by linarith [Real.pi_pos])
  have hconst : EqOn (paramControlFun 21 N α) (fun _ ↦ α ⟨0, hN⟩) (Ioo 0 b) := fun t ht ↦
    paramControlFun_eq_of_mem_Ico (by norm_num) hN hN α (by
      simp only [Dynamics.timeGridNode_apply, Dynamics.timeGridStep_apply, sub_zero, zero_add,
        Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, mem_Ico]
      exact ⟨ht.1.le, ht.2.trans_le (min_le_left _ _)⟩)
  have hsub : Ioo 0 b ⊆ Icc 0 (Real.pi / 2) := fun _ ht ↦
    ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
  have hpi21 : Real.pi / 2 ≤ 21 := by linarith [Real.pi_lt_d2]
  exact landingCaseIV_constOn_infeasible
    (isPiecewiseContinuousOn_paramControlFun (by norm_num) hN α)
    hb_pos hsub hconst fun t ht ↦ hall t ⟨(hsub ht).1, (hsub ht).2.trans hpi21⟩

/-- Continuous cancellation witness for Case IV: the smooth control `u(t) = (0, 3.71 + sin t, 0)`
remains in the thrust annulus `[2, 10]` and keeps `landingDisturbedState u t ∈ landingSubspace`
for all `t ∈ [0, 21]`, demonstrating that piecewise-constancy is essential for Case IV
infeasibility. -/
theorem landingCaseIV_continuous_cancel_witness :
    let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![0, 3.71 + Real.sin t, 0]
    IsPiecewiseContinuousOn u 0 21 ∧
      (∀ t ∈ Icc (0 : ℝ) 21, 2 ≤ ‖u t‖ ∧ ‖u t‖ ≤ 10) ∧
      (∀ t ∈ Icc (0 : ℝ) 21, landingDisturbedState u t ∈ landingSubspace) := by
  intro u
  have hu_cont : Continuous u := (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact continuous_const.add Real.continuous_sin
      · exact continuous_const)
  have hpc : IsPiecewiseContinuousOn u 0 21 := .of_continuousOn hu_cont.continuousOn
  refine ⟨hpc, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · have hsq : ‖u t‖ ^ 2 = (3.71 + Real.sin t) ^ 2 := by
      rw [norm_sq_euclideanFin3]; simp [u]
    have hs_lo : 2 ≤ 3.71 + Real.sin t := by linarith [Real.neg_one_le_sin t]
    have hs_hi : 3.71 + Real.sin t ≤ 10 := by linarith [Real.sin_le_one t]
    have hnorm : ‖u t‖ = 3.71 + Real.sin t := by nlinarith [norm_nonneg (u t)]
    exact ⟨hnorm ▸ hs_lo, hnorm ▸ hs_hi⟩
  · rw [mem_landingSubspace_iff, ← sub_eq_zero]
    change (landingDisturbedState u t).ofLp 0 - (landingDisturbedState u t).ofLp 1 = 0
    rw [landingDisturbedState_pos_diff (intervalIntegrable_disturbedForcing hpc
      ⟨le_rfl, by norm_num⟩ ht)]
    refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans intervalIntegral.integral_zero
    simp [landingDiscrepancy, u]

/-- The 100-point sample sequence `𝒯'` from `Numerics.tex:145`, consisting of the 99 interior
uniform grid nodes `0.21, 0.42, ..., 20.79` together with `17.3422225093121`. -/
@[expose]
noncomputable def landingCaseIVSample : Fin 100 → ℝ := fun i ↦
  if i.1 < 82 then (0.21 : ℝ) * ((i.1 : ℝ) + 1)
  else if i.1 = 82 then 17.3422225093121
  else (0.21 : ℝ) * (i.1 : ℝ)

theorem landingCaseIVSample_def :
    landingCaseIVSample = (fun i : Fin 100 ↦
      if i.1 < 82 then (0.21 : ℝ) * ((i.1 : ℝ) + 1)
      else if i.1 = 82 then 17.3422225093121
      else (0.21 : ℝ) * (i.1 : ℝ)) := rfl

/-- Every point of `landingCaseIVSample` lies in `[0, 21]`. -/
theorem landingCaseIVSample_mem_Icc (i : Fin 100) :
    landingCaseIVSample i ∈ Icc (0 : ℝ) 21 := by
  simp only [landingCaseIVSample]
  split_ifs with h1 h2
  · have hi_le : (i.1 : ℝ) ≤ 81 := by exact_mod_cast Nat.le_pred_of_lt h1
    exact ⟨by positivity, by linarith⟩
  · norm_num
  · have hi_ge : (83 : ℝ) ≤ i.1 := by exact_mod_cast (by omega : 83 ≤ i.1)
    have hi_le : (i.1 : ℝ) ≤ 99 := by exact_mod_cast (by omega : i.1 ≤ 99)
    exact ⟨by linarith, by linarith⟩

/-- Every interior grid point `0.21 * (k + 1)` (`k : Fin 99`) belongs to
`Set.range landingCaseIVSample`. -/
theorem gridPoint_mem_range_landingCaseIVSample (k : Fin 99) :
    (0.21 : ℝ) * ((k.1 : ℝ) + 1) ∈ Set.range landingCaseIVSample := by
  by_cases hk : k.1 < 82
  · refine ⟨⟨k.1, by omega⟩, ?_⟩; simp [landingCaseIVSample, hk]
  · refine ⟨⟨k.1 + 1, by omega⟩, ?_⟩
    have hk1 : ¬ (k.1 + 1 < 82) := by omega
    have hk2 : ¬ (k.1 + 1 = 82) := by omega
    simp only [landingCaseIVSample, hk1, hk2, ↓reduceIte, Nat.cast_add, Nat.cast_one]

private lemma alternating_telescope_sum (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), (-1 : ℝ) ^ k * (f (k + 1) + f k) = f 0 - f (2 * M) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have hpow1 : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    have hpow2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [hpow1, hpow2]; ring

private lemma caseIV_step_identity (α : Fin 100 → EuclideanSpace ℝ (Fin 3)) (k : Fin 100)
    (hy0 : (landingDisturbedState (paramControlFun 21 100 α) ((k.1 : ℝ) * 0.21)).ofLp 0 -
      (landingDisturbedState (paramControlFun 21 100 α) ((k.1 : ℝ) * 0.21)).ofLp 1 = 0)
    (hy1 : (landingDisturbedState (paramControlFun 21 100 α) (((k.1 + 1 : ℕ) : ℝ) * 0.21)).ofLp 0 -
      (landingDisturbedState (paramControlFun 21 100 α) (((k.1 + 1 : ℕ) : ℝ) * 0.21)).ofLp 1 = 0) :
    let u := paramControlFun 21 100 α
    let z : ℝ → ℝ := fun t ↦
      (landingDisturbedState u t).ofLp 3 - (landingDisturbedState u t).ofLp 4
    let h : ℝ := 0.21
    z (((k.1 + 1 : ℕ) : ℝ) * h) + z ((k.1 : ℝ) * h) =
      ((2 / h) * Real.tan (h / 2) - 1) *
        (Real.cos ((k.1 : ℝ) * h) + Real.cos (((k.1 + 1 : ℕ) : ℝ) * h)) := by
  intro u z h
  let a : ℝ := (k.1 : ℝ) * h
  let b : ℝ := ((k.1 + 1 : ℕ) : ℝ) * h
  have hba : b - a = h := by dsimp only [a, b]; push_cast; ring
  have hab_le : a ≤ b := by dsimp only [a, b, h]; push_cast; linarith
  have ha_mem : a ∈ Icc (0 : ℝ) 21 := by
    have hk99 : (k.1 : ℝ) ≤ 99 := by exact_mod_cast Nat.le_pred_of_lt k.2
    dsimp only [a, h]; exact ⟨by positivity, by linarith⟩
  have hb_mem : b ∈ Icc (0 : ℝ) 21 := by
    have hk100 : ((k.1 + 1 : ℕ) : ℝ) ≤ 100 := by exact_mod_cast k.2
    dsimp only [b, h]; exact ⟨by positivity, by linarith⟩
  let c : ℝ := (α k).ofLp 0 - (α k).ofLp 1 + 3.71
  have hfa := intervalIntegrable_disturbedForcing_param (by norm_num) α ⟨le_rfl, by norm_num⟩ ha_mem
  have hfb := intervalIntegrable_disturbedForcing_param (by norm_num) α ⟨le_rfl, by norm_num⟩ hb_mem
  have hga := intervalIntegrable_landingDiscrepancy_of_forcing hfa
  have hgab := intervalIntegrable_landingDiscrepancy_of_forcing
    (intervalIntegrable_disturbedForcing_param (by norm_num) α ha_mem hb_mem)
  have hu_step : ∀ τ ∈ uIoo a b, landingDiscrepancy u τ = c + Real.sin τ := fun τ hτ ↦ by
    rw [uIoo_of_le hab_le] at hτ; dsimp only [a, b, h] at hτ
    have hτ_ico : τ ∈ Ico (Dynamics.timeGridNode 0 21 100 k.1)
        (Dynamics.timeGridNode 0 21 100 (k.1 + 1)) := by
      simp only [Dynamics.timeGridNode_apply, Dynamics.timeGridStep_apply, sub_zero, zero_add,
        mem_Ico]
      constructor <;> linarith [hτ.1, hτ.2]
    have hu_eq : u τ = α k :=
      paramControlFun_eq_of_mem_Ico (by norm_num) (by norm_num) k.2 α hτ_ico
    simp only [landingDiscrepancy, u, hu_eq, c]
  have hz_step : z b - z a = c * h + Real.cos a - Real.cos b := by
    rw [show z b = (landingDisturbedState u b).ofLp 3 - (landingDisturbedState u b).ofLp 4 from rfl,
      show z a = (landingDisturbedState u a).ofLp 3 - (landingDisturbedState u a).ofLp 4 from rfl,
      landingDisturbedState_vel_diff hfb, landingDisturbedState_vel_diff hfa,
      ← intervalIntegral.integral_add_adjacent_intervals hga hgab, add_sub_cancel_left,
      intervalIntegral.integral_congr_uIoo hu_step,
      intervalIntegral.integral_add intervalIntegrable_const
        (Real.continuous_sin.intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul, _root_.integral_sin, hba]
    ring
  have hy_step : 0 = h * z a + c * h ^ 2 / 2 + h * Real.cos a - (Real.sin b - Real.sin a) := by
    have hyb0 := hy1; have hya0 := hy0
    rw [landingDisturbedState_pos_diff hfb] at hyb0; rw [landingDisturbedState_pos_diff hfa] at hya0
    have hdiff_y : (∫ τ in (0 : ℝ)..b, (b - τ) * landingDiscrepancy u τ) -
        (∫ τ in (0 : ℝ)..a, (a - τ) * landingDiscrepancy u τ) = 0 := by linarith
    have h0a_b : IntervalIntegrable (fun τ ↦ (b - τ) * landingDiscrepancy u τ) volume 0 a :=
      hga.continuousOn_smul ((continuous_const (y := b)).sub continuous_id).continuousOn
    have hab_b : IntervalIntegrable (fun τ ↦ (b - τ) * landingDiscrepancy u τ) volume a b :=
      hgab.continuousOn_smul ((continuous_const (y := b)).sub continuous_id).continuousOn
    have h0a_a : IntervalIntegrable (fun τ ↦ (a - τ) * landingDiscrepancy u τ) volume 0 a :=
      hga.continuousOn_smul ((continuous_const (y := a)).sub continuous_id).continuousOn
    have h0a_diff : (∫ τ in (0 : ℝ)..a, (b - τ) * landingDiscrepancy u τ) -
        (∫ τ in (0 : ℝ)..a, (a - τ) * landingDiscrepancy u τ) = h * z a := by
      rw [← intervalIntegral.integral_sub h0a_b h0a_a]
      have hcongr0 : ∫ τ in (0 : ℝ)..a, ((b - τ) * landingDiscrepancy u τ -
          (a - τ) * landingDiscrepancy u τ) = ∫ τ in (0 : ℝ)..a, h * landingDiscrepancy u τ :=
        intervalIntegral.integral_congr fun τ _ ↦ by
          calc (b - τ) * landingDiscrepancy u τ - (a - τ) * landingDiscrepancy u τ =
              (b - a) * landingDiscrepancy u τ := by ring
            _ = h * landingDiscrepancy u τ := by rw [hba]
      rw [hcongr0, intervalIntegral.integral_const_mul,
        show z a = (landingDisturbedState u a).ofLp 3 - (landingDisturbedState u a).ofLp 4 from rfl,
        landingDisturbedState_vel_diff hfa]
    have hab_eval : ∫ τ in a..b, (b - τ) * landingDiscrepancy u τ =
        c * h ^ 2 / 2 + h * Real.cos a - (Real.sin b - Real.sin a) := by
      have hcongr : ∫ τ in a..b, (b - τ) * landingDiscrepancy u τ =
          ∫ τ in a..b, (b - τ) * (c + Real.sin τ) :=
        intervalIntegral.integral_congr_uIoo fun τ hτ ↦ by rw [hu_step τ hτ]
      rw [hcongr, integral_sub_const_add_sin, hba]
    rw [← intervalIntegral.integral_add_adjacent_intervals h0a_b hab_b, hab_eval,
      add_sub_right_comm, h0a_diff] at hdiff_y
    linarith [hdiff_y]
  have hz_sum : z b + z a = (2 / h) * (Real.sin b - Real.sin a) - (Real.cos b + Real.cos a) := by
    have hh0 : h ≠ 0 := by norm_num [h]
    have hch : c * h = -2 * z a - 2 * Real.cos a + (2 / h) * (Real.sin b - Real.sin a) := by
      have hy_scaled : (2 / h) * (h * z a + c * h ^ 2 / 2 + h * Real.cos a -
          (Real.sin b - Real.sin a)) = 0 := by rw [← hy_step, mul_zero]
      field_simp [hh0] at hy_scaled ⊢; linarith
    rw [hch] at hz_step; linarith
  have hcos_pos : 0 < Real.cos (h / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by have := Real.pi_pos; norm_num [h]; linarith,
     by have := Real.pi_gt_three; norm_num [h]; linarith⟩
  have htrig : Real.sin b - Real.sin a = Real.tan (h / 2) * (Real.cos a + Real.cos b) := by
    rw [Real.sin_sub_sin, Real.cos_add_cos, Real.tan_eq_sin_div_cos,
      show (b - a) / 2 = h / 2 by rw [hba],
      show (a - b) / 2 = -((b - a) / 2) by ring, hba,
      show (b + a) / 2 = (a + b) / 2 by ring, Real.cos_neg]
    field_simp [hcos_pos.ne']
  rw [hz_sum, htrig, show Real.cos b + Real.cos a = Real.cos a + Real.cos b by ring]; ring

/-- Finite-sample infeasibility of Case IV on the 100-point sample `landingCaseIVSample` (`𝒯'`)
from `Numerics.tex:145-155`: no `w : ParamSpace 3 100` satisfies both the terminal condition
`x(21) = 0` and the sampled planar constraints `x(t_i) ∈ landingSubspace` for all `i : Fin 100`. -/
theorem landingCaseIV_sample_infeasible :
    ¬ ∃ w : ParamSpace 3 100,
      landingDisturbedState (paramControlFun 21 100 w.1) 21 = 0 ∧
      ∀ i : Fin 100, landingDisturbedState (paramControlFun 21 100 w.1)
        (landingCaseIVSample i) ∈ landingSubspace := by
  rintro ⟨w, hterm, hsample⟩
  let u := paramControlFun 21 100 w.1
  let y : ℝ → ℝ := fun t ↦ (landingDisturbedState u t).ofLp 0 - (landingDisturbedState u t).ofLp 1
  let z : ℝ → ℝ := fun t ↦ (landingDisturbedState u t).ofLp 3 - (landingDisturbedState u t).ofLp 4
  have hy_grid : ∀ k : ℕ, k ≤ 100 → y ((k : ℝ) * 0.21) = 0 := fun k hk ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · have hf0 := intervalIntegrable_disturbedForcing_param (by norm_num) w.1
        ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩
      simp only [y, Nat.cast_zero, zero_mul]
      rw [landingDisturbedState_pos_diff hf0, intervalIntegral.integral_same]
    · rcases eq_or_lt_of_le hk with rfl | hk_lt
      · rw [show ((100 : ℕ) : ℝ) * 0.21 = 21 by norm_num]
        change (landingDisturbedState u 21).ofLp 0 - (landingDisturbedState u 21).ofLp 1 = 0
        rw [hterm]; simp
      · obtain ⟨i, hi⟩ := gridPoint_mem_range_landingCaseIVSample ⟨k - 1, by omega⟩
        have hk_eq : (k : ℝ) * 0.21 = landingCaseIVSample i := by
          rw [hi, show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by
            rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring]; ring
        have hmem := hsample i; rw [mem_landingSubspace_iff, ← hk_eq] at hmem
        exact sub_eq_zero.mpr hmem
  have hsum_eq :
      ∑ k ∈ Finset.range 100, (-1 : ℝ) ^ k * (z (((k + 1 : ℕ) : ℝ) * 0.21) + z ((k : ℝ) * 0.21)) =
      ((2 / 0.21) * Real.tan (0.21 / 2) - 1) *
        ∑ k ∈ Finset.range 100,
          (-1 : ℝ) ^ k * (Real.cos (((k + 1 : ℕ) : ℝ) * 0.21) + Real.cos ((k : ℝ) * 0.21)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk100 : k < 100 := Finset.mem_range.mp hk
    have hstep := caseIV_step_identity w.1 ⟨k, hk100⟩
      (hy_grid k (by omega)) (hy_grid (k + 1) (by omega))
    dsimp only at hstep; rw [hstep]; ring
  have hlhs : ∑ k ∈ Finset.range 100,
      (-1 : ℝ) ^ k * (z (((k + 1 : ℕ) : ℝ) * 0.21) + z ((k : ℝ) * 0.21)) = z 0 - z 21 := by
    have ht := alternating_telescope_sum (fun k ↦ z ((k : ℝ) * 0.21)) 50
    have h21 : ((2 * 50 : ℕ) : ℝ) * 0.21 = 21 := by norm_num
    rw [show 2 * 50 = 100 by norm_num] at ht h21
    rw [Nat.cast_zero, zero_mul, h21] at ht; exact ht
  have hrhs : ∑ k ∈ Finset.range 100,
      (-1 : ℝ) ^ k * (Real.cos (((k + 1 : ℕ) : ℝ) * 0.21) + Real.cos ((k : ℝ) * 0.21)) =
      1 - Real.cos 21 := by
    have ht := alternating_telescope_sum (fun k ↦ Real.cos ((k : ℝ) * 0.21)) 50
    have h21 : ((2 * 50 : ℕ) : ℝ) * 0.21 = 21 := by norm_num
    rw [show 2 * 50 = 100 by norm_num] at ht h21
    rw [Nat.cast_zero, zero_mul, Real.cos_zero, h21] at ht; exact ht
  have hz0 : z 0 = 0 := by
    have hf0 := intervalIntegrable_disturbedForcing_param (by norm_num) w.1
      ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩
    change (landingDisturbedState u 0).ofLp 3 - (landingDisturbedState u 0).ofLp 4 = 0
    rw [landingDisturbedState_vel_diff hf0, intervalIntegral.integral_same]
  have hz21 : z 21 = 0 := by
    change (landingDisturbedState u 21).ofLp 3 - (landingDisturbedState u 21).ofLp 4 = 0
    rw [hterm]; simp
  rw [hlhs, hrhs, hz0, hz21, sub_zero] at hsum_eq
  have htan_gt : 0 < (2 / (0.21 : ℝ)) * Real.tan (0.21 / 2) - 1 := by
    linarith [Real.lt_tan (by norm_num : (0 : ℝ) < 0.21 / 2) (by linarith [Real.pi_gt_three])]
  have hcos_ne : Real.cos 21 ≠ 1 := by
    intro h1; obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff 21).mp h1
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
    rcases le_or_gt n 3 with hn3 | hn4
    · have : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
      nlinarith
    · have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      nlinarith
  exact (mul_pos htan_gt (sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one 21) hcos_ne))).ne'
    hsum_eq.symm

end CaseIVInfeasibility

end Papers.arxiv_2607_12109
