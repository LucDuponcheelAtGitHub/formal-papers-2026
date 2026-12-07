module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.ForwardVariational

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backward Variational Regularity and $C^1$ Dependence in $\omega$ (Lemma 4.1 Part (3))

Uniform continuity in $\omega$, the backward first-order variational ODE, Fr\'echet
differentiability in $\omega$, and joint $C^1([0, T] \times \tilde{\Omega}; \mathbb{R}^n)$
regularity of the adjoint trajectory $p(t, \omega)$ for problem $(\mathbf{PS})$, proved under
standard Lean axioms.

## Main declarations

* `tendsto_ssmAdjointSol_uniform_omega`, `continuousOn_ssmAdjointSol_prod`: uniform continuity in
  $\omega$ and joint continuity of $p(t, \omega)$.
* `ssmVarAdjointField_caratheodory`, `ssmVarAdjointSol`, `hasDerivWithinAt_ssmVarAdjointSol`,
  `hasFDerivAt_omega_ssmAdjointSol`, `continuousOn_ssmVarAdjointSol_prod`,
  `contDiffOn_ssmAdjointSol`: backward variational ODE and $C^1$ regularity of $p(t, \omega)$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):
Lemma 4.1 Part (3), Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section BackwardVariational

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

private lemma adjoint_admissible_bound (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    (Measurable ((Icc 0 S.T).domRestrict u) ∧ ∀ t ∈ Icc 0 S.T, u t ∈ S.U) ∧
      ∃ M_p : ℝ, ∀ t ∈ Icc 0 S.T, ‖ssmAdjointSol S h u hu ω t‖ ≤ M_p := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  exact ⟨hu', isCompact_Icc.exists_bound_of_continuousOn (continuousOn_ssmAdjointSol S h hu hω)⟩

private lemma uniform_omega_ssmAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    (∀ ε > 0, ∃ δ > 0, ∀ ω' ∈ S.ΩTilde, ‖ω' - ω‖ < δ → ∀ t ∈ Icc 0 S.T,
        ‖ssmAdjointSol S h u hu ω' t - ssmAdjointSol S h u hu ω t‖ < ε) ∧
      Tendsto (fun ω' ↦ sSup ((fun t ↦
        ‖ssmAdjointSol S h u hu ω' t - ssmAdjointSol S h u hu ω t‖) '' Icc 0 S.T))
        (𝓝[S.ΩTilde] ω) (𝓝 0) := by
  obtain ⟨hu', M_p, hM_p⟩ := adjoint_admissible_bound S h hu hω
  let M_p' := max M_p 0
  let sx : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    sSup ((fun t ↦ ‖ssmForwardSol S h u hu ω' t - ssmForwardSol S h u hu ω t‖) '' Icc 0 S.T)
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    (M_p' * (∫ s in (0 : ℝ)..S.T, ‖S.A s ω' (u s) - S.A s ω (u s)‖) +
      2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * sx ω' + ‖S.FTarget ω' - S.FTarget ω‖)) *
        Real.exp (S.T * M_A)
  have hA_t := tendsto_integral_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω
  have hsx_t := tendsto_ssmForwardSol_uniform_omega S h hu hω
  have hF_t : Tendsto (fun ω' ↦ ‖S.FTarget ω' - S.FTarget ω‖) (𝓝[S.ΩTilde] ω) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun ω' ↦ ‖S.FTarget ω' - S.FTarget ω‖) S.ΩTilde ω :=
      ((h.contDiff_F.continuousOn ω hω).sub (continuousWithinAt_const (b := S.FTarget ω))).norm
    simpa only [sub_self, norm_zero] using hc.tendsto
  have hR : Tendsto R (𝓝[S.ΩTilde] ω) (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      ((hA_t.const_mul M_p').add
        (((hsx_t.const_mul ‖S.C‖).add hF_t).const_mul (2 * S.α * S.T * ‖S.C‖))).mul_const
        (Real.exp (S.T * M_A))
  refine tendsto_uniform_and_sup_of_bound (S := S) hR ?_
  filter_upwards [self_mem_nhdsWithin] with ω' hω' t ht
  have hf_int := (ssmAdjointField_caratheodory S h hu hω
    (continuousOn_ssmForwardSol S h hu hω)).integrableOn_comp
    (continuousOn_ssmAdjointSol S h hu hω)
  have hgr := norm_sub_le_backward_full (f₂ := fun s _ ↦
      -matVec (S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω s) -
          ssmTargetAt S ω s)) h.hM_A_pos.le
    (ssmAdjointField_caratheodory S h hu hω' (continuousOn_ssmForwardSol S h hu hω'))
    (continuousOn_ssmAdjointSol S h hu hω') (continuousOn_ssmAdjointSol S h hu hω) hf_int
    (fun r hr ↦ by
      rw [ssmAdjointSol_terminal S h hu hω', zero_sub]
      exact ssmAdjointSol_eq_sub_intervalIntegral S h hu hω' r hr)
    (fun r hr ↦ by
      rw [ssmAdjointSol_terminal S h hu hω, zero_sub]
      exact ssmAdjointSol_eq_sub_intervalIntegral S h hu hω r hr) t ht
  rw [ssmAdjointSol_terminal S h hu hω', ssmAdjointSol_terminal S h hu hω,
    sub_self, norm_zero, zero_add] at hgr
  refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s ω' (u s) - S.A s ω (u s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω hω')
  have hint_f : IntervalIntegrable (fun s ↦
      ‖(-matVec (S.A s ω' (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω' s) -
            ssmTargetAt S ω' s)) -
        (-matVec (S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω s) -
            ssmTargetAt S ω s))‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmAdjointField_caratheodory S h hu hω'
        (continuousOn_ssmForwardSol S h hu hω')).integrableOn_comp
        (continuousOn_ssmAdjointSol S h hu hω)).sub hf_int).norm)
  let c_src : ℝ := 2 * S.α * ‖S.C‖ * (‖S.C‖ * sx ω' + ‖S.FTarget ω' - S.FTarget ω‖)
  have hmono := intervalIntegral.integral_mono_on S.hT.le hint_f
    ((hint_A.const_mul M_p').add (intervalIntegrable_const (c := c_src))) fun s hs ↦ by
      have heq : (-matVec (S.A s ω' (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω' s) -
              ssmTargetAt S ω' s)) -
          (-matVec (S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω s) -
              ssmTargetAt S ω s)) =
          -matVec (S.A s ω' (u s) - S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω' s -
              ssmForwardSol S h u hu ω s) - (ssmTargetAt S ω' s - ssmTargetAt S ω s)) := by
        simp only [Matrix.transpose_sub, matVec_sub_left, matVec_sub_right, smul_sub]
        abel
      rw [heq]
      have h1 : ‖-matVec (S.A s ω' (u s) - S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s)‖ ≤
          M_p' * ‖S.A s ω' (u s) - S.A s ω (u s)‖ := by
        rw [norm_neg]; refine (norm_matVec_le _ _).trans ?_
        rw [norm_transpose_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_p s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : ‖(2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω' s -
            ssmForwardSol S h u hu ω s) - (ssmTargetAt S ω' s - ssmTargetAt S ω s))‖ ≤
          c_src := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα])]
        dsimp only [c_src]
        rw [mul_assoc (2 * S.α)]
        refine mul_le_mul_of_nonneg_left ((norm_matVec_le _ _).trans ?_) (by linarith [S.hα])
        rw [norm_transpose_eq]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
          (norm_nonneg _)
        · refine (norm_matVec_le _ _).trans (mul_le_mul_of_nonneg_left
            (norm_sub_le_sSup_Icc (continuousOn_ssmForwardSol S h hu hω')
              (continuousOn_ssmForwardSol S h hu hω) hs) (norm_nonneg _))
        · rw [ssmTargetAt_def, ssmTargetAt_def, ← evalTargetAt_apply, ← evalTargetAt_apply,
            ← map_sub]
          exact ((evalTargetAt S s).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_evalTargetAt_le S s))
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [intervalIntegral.integral_add (hint_A.const_mul M_p')
      (intervalIntegrable_const (c := c_src)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hmono
  linarith

/-- Uniform-in-$t$ continuity of `ssmAdjointSol S h u hu · t` in $\omega \in \tilde{\Omega}$. -/
theorem tendsto_ssmAdjointSol_uniform_omega (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    Tendsto (fun ω' ↦ sSup ((fun t ↦
      ‖ssmAdjointSol S h u hu ω' t - ssmAdjointSol S h u hu ω t‖) '' Icc 0 S.T))
      (𝓝[S.ΩTilde] ω) (𝓝 0) :=
  (uniform_omega_ssmAdjointSol S h hu hω).2

/-- Joint continuity of `(t, ω) ↦ ssmAdjointSol S h u hu ω t` on `[0, T] × S.ΩTilde`. -/
theorem continuousOn_ssmAdjointSol_prod (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmAdjointSol S h u hu p.2 p.1) (Icc 0 S.T ×ˢ S.ΩTilde) :=
  continuousOn_prod_of_uniform_omega
    (fun _ hω ↦ continuousOn_ssmAdjointSol S h hu hω)
    (fun _ hω ↦ (uniform_omega_ssmAdjointSol S h hu hω).1)

private lemma ssmVarAdjointDirField_caratheodory (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t (w : EuclideanSpace ℝ (Fin n)) ↦
        -matVec (S.A t ω (u t))ᵀ w +
          (-matVec (fderiv ℝ (fun η ↦ S.A t η (u t)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω t) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmVarForwardSol S h u hu ω t h_dir) -
              evalTargetAt S t (fderiv ℝ S.FTarget ω h_dir))))
      0 S.T (fun _ ↦ M_A) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  have htr_dA : ContinuousOn
      (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
        (fderiv ℝ (fun η ↦ S.A p.1 η p.2.2) p.2.1 h_dir)ᵀ)
      (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U) := by
    simpa only [Function.comp_def, transposeCLM_apply] using
      transposeCLM.continuous.comp_continuousOn (h.continuous_domega_apply_A h_dir)
  have hg₁ := (integrableOn_matVec_fderiv_apply h
    (continuousOn_ssmAdjointSol S h hu hω) htr_dA hu'.1 hu'.2 hω).neg
  have hF_t : ContinuousOn (fun t ↦ evalTargetAt S t (fderiv ℝ S.FTarget ω h_dir))
      (Icc 0 S.T) :=
    ((fderiv ℝ S.FTarget ω h_dir).continuous.comp
      (continuous_projIcc (h := S.hT.le))).continuousOn.congr fun t _ ↦
        evalTargetAt_apply S t (fderiv ℝ S.FTarget ω h_dir)
  have hz_t : ContinuousOn (fun t ↦ ssmVarForwardSol S h u hu ω t h_dir) (Icc 0 S.T) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir).continuous.comp_continuousOn
      (continuousOn_ssmVarForwardSol S h hu hω)
  have hg₂_cont : ContinuousOn (fun t ↦ (2 * S.α) • matVec S.Cᵀ
      (matVec S.C (ssmVarForwardSol S h u hu ω t h_dir) -
        evalTargetAt S t (fderiv ℝ S.FTarget ω h_dir))) (Icc 0 S.T) :=
    (continuousOn_const (c := (2 * S.α : ℝ))).smul (continuous_matVec.comp_continuousOn
      ((continuousOn_const (c := S.Cᵀ)).prodMk ((continuous_matVec.comp_continuousOn
        ((continuousOn_const (c := S.C)).prodMk hz_t)).sub hF_t)))
  simpa only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, transposeCLM_apply, neg_apply,
    matVecLI_apply] using
    isCaratheodoryLipschitzOn_linear_bound S.hT.le h.hM_A_pos.le
    ((matVecLI.continuous.comp transposeCLM.continuous).neg.comp_aestronglyMeasurable
      (aesm_domRestrict (continuousOn_slice_Icc_U h.continuous_A hω) hu'.1 hu'.2))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp only [Function.comp_apply, Pi.neg_apply, transposeCLM_apply, norm_neg,
          matVecLI.norm_map, norm_transpose_eq]
        exact h.bound_A t ht ω hω (u t) (hu'.2 t ht))
    (hg₁.add hg₂_cont.integrableOn_Icc)

private noncomputable def ssmVarAdjointDirSol (h : SSMRepairedAssumption S M_out M_A M_B)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControl S.toEnsembleProblem u)
    (ω h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  @dite _ (ω ∈ S.ΩTilde) (Classical.propDecidable _)
    (fun hω ↦ (ssmVarAdjointDirField_caratheodory S h hu hω h_dir).backwardSol 0 t)
    (fun _ ↦ 0)

private lemma ssmVarAdjointDirSol_eq_backwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ssmVarAdjointDirSol S h u hu ω h_dir =
      (ssmVarAdjointDirField_caratheodory S h hu hω h_dir).backwardSol 0 := by
  ext t; dsimp only [ssmVarAdjointDirSol]; rw [dite_eq_left hω]

private lemma ssmVarAdjointDirSol_add (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    (h₁ h₂ : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ∀ t ∈ Icc 0 S.T,
      ssmVarAdjointDirSol S h u hu ω h₁ t + ssmVarAdjointDirSol S h u hu ω h₂ t =
        ssmVarAdjointDirSol S h u hu ω (h₁ + h₂) t := by
  have hf₁ := ssmVarAdjointDirField_caratheodory S h hu hω h₁
  have hf₂ := ssmVarAdjointDirField_caratheodory S h hu hω h₂
  have hf₁₂ := ssmVarAdjointDirField_caratheodory S h hu hω (h₁ + h₂)
  have hc₁ : ContinuousOn (ssmVarAdjointDirSol S h u hu ω h₁) (Icc 0 S.T) :=
    (ssmVarAdjointDirSol_eq_backwardSol S h hu hω h₁).symm ▸ hf₁.continuousOn_backwardSol _
  have hc₂ : ContinuousOn (ssmVarAdjointDirSol S h u hu ω h₂) (Icc 0 S.T) :=
    (ssmVarAdjointDirSol_eq_backwardSol S h hu hω h₂).symm ▸ hf₂.continuousOn_backwardSol _
  have hint₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    (hf₁.integrableOn_comp hc₁)
  have hint₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    (hf₂.integrableOn_comp hc₂)
  rw [ssmVarAdjointDirSol_eq_backwardSol S h hu hω (h₁ + h₂)]
  refine hf₁₂.eqOn_backwardSol_of_eq_sub_intervalIntegral (hc₁.add hc₂) fun t ht ↦ ?_
  have hs₁ := (ssmVarAdjointDirSol_eq_backwardSol S h hu hω h₁) ▸
    hf₁.backwardSol_eq_sub_intervalIntegral 0 t ht
  have hs₂ := (ssmVarAdjointDirSol_eq_backwardSol S h hu hω h₂) ▸
    hf₂.backwardSol_eq_sub_intervalIntegral 0 t ht
  have hsub := uIcc_subset_uIcc_right (uIcc_of_le S.hT.le ▸ ht)
  rw [hs₁, hs₂, sub_add_sub_comm, zero_add, zero_sub, zero_sub,
    ← intervalIntegral.integral_add (hint₁.mono_set hsub) (hint₂.mono_set hsub), neg_inj]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [map_add, Matrix.transpose_add, matVec_add_left, matVec_add_right,
    add_sub_add_comm, smul_add]
  abel

private lemma ssmVarAdjointDirSol_smul (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    (c : ℝ) (h₁ : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ∀ t ∈ Icc 0 S.T,
      c • ssmVarAdjointDirSol S h u hu ω h₁ t =
        ssmVarAdjointDirSol S h u hu ω (c • h₁) t := by
  have hf₁ := ssmVarAdjointDirField_caratheodory S h hu hω h₁
  have hf_c := ssmVarAdjointDirField_caratheodory S h hu hω (c • h₁)
  have hc₁ : ContinuousOn (ssmVarAdjointDirSol S h u hu ω h₁) (Icc 0 S.T) :=
    (ssmVarAdjointDirSol_eq_backwardSol S h hu hω h₁).symm ▸ hf₁.continuousOn_backwardSol _
  rw [ssmVarAdjointDirSol_eq_backwardSol S h hu hω (c • h₁)]
  refine hf_c.eqOn_backwardSol_of_eq_sub_intervalIntegral
    ((continuousOn_const (c := c)).smul hc₁) fun t ht ↦ ?_
  have hs₁ := (ssmVarAdjointDirSol_eq_backwardSol S h hu hω h₁) ▸
    hf₁.backwardSol_eq_sub_intervalIntegral 0 t ht
  rw [hs₁, smul_sub, smul_zero, zero_sub, zero_sub, ← intervalIntegral.integral_smul, neg_inj]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [map_smul, Matrix.transpose_smul, matVec_smul_left, matVec_smul_right,
    smul_neg, smul_add, smul_comm c (2 * S.α)]
  rw [← smul_sub, matVec_smul_right, smul_comm (2 * S.α) c]

private lemma norm_ssmVarAdjointDirSol_le_of_bounds (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {M_p M_z M_dF C_dA : ℝ}
    (hp : ∀ s ∈ Icc 0 S.T, ‖ssmAdjointSol S h u hu ω s‖ ≤ M_p)
    (hMp : 0 ≤ M_p)
    (hz : ∀ s ∈ Icc 0 S.T, ‖ssmVarForwardSol S h u hu ω s‖ ≤ M_z)
    (_hMz : 0 ≤ M_z)
    (hdF : ‖fderiv ℝ S.FTarget ω‖ ≤ M_dF)
    (hdA : ∀ s ∈ Icc 0 S.T, ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖ ≤ C_dA)
    (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ∀ t ∈ Icc 0 S.T, ‖ssmVarAdjointDirSol S h u hu ω h_dir t‖ ≤
      S.T * (M_p * C_dA + 2 * S.α * ‖S.C‖ * (‖S.C‖ * M_z + M_dF)) *
        Real.exp (S.T * M_A) * ‖h_dir‖ := by
  have hf := ssmVarAdjointDirField_caratheodory S h hu hω h_dir
  have hc : ContinuousOn (ssmVarAdjointDirSol S h u hu ω h_dir) (Icc 0 S.T) :=
    (ssmVarAdjointDirSol_eq_backwardSol S h hu hω h_dir).symm ▸ hf.continuousOn_backwardSol _
  have hgr := norm_le_of_backward_gronwall S.hT.le h.hM_A_pos.le hf hc
    (fun r hr ↦ by
      rw [ssmVarAdjointDirSol_eq_backwardSol S h hu hω h_dir] at hc ⊢
      simpa only [zero_sub] using hf.backwardSol_eq_sub_intervalIntegral 0 r hr)
    (K := (M_p * C_dA + 2 * S.α * ‖S.C‖ * (‖S.C‖ * M_z + M_dF)) * ‖h_dir‖)
    (fun s hs ↦ by
      rw [matVec_zero_right, neg_zero, zero_add]
      have h1 : ‖-matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ
          (ssmAdjointSol S h u hu ω s)‖ ≤ M_p * C_dA * ‖h_dir‖ := by
        rw [norm_neg]; refine (norm_matVec_le _ _).trans ?_
        rw [norm_transpose_eq, mul_comm]
        calc ‖ssmAdjointSol S h u hu ω s‖ * ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖
          _ ≤ M_p * (C_dA * ‖h_dir‖) := mul_le_mul (hp s hs)
              ((ContinuousLinearMap.le_opNorm _ h_dir).trans
                (mul_le_mul_of_nonneg_right (hdA s hs) (norm_nonneg _)))
              (norm_nonneg _) hMp
          _ = _ := by ring
      have h2 : ‖(2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmVarForwardSol S h u hu ω s h_dir) -
          evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir))‖ ≤
          2 * S.α * ‖S.C‖ * (‖S.C‖ * M_z + M_dF) * ‖h_dir‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα])]
        have ha : ‖matVec S.C (ssmVarForwardSol S h u hu ω s h_dir)‖ ≤ ‖S.C‖ * (M_z * ‖h_dir‖) :=
          (norm_matVec_le _ _).trans (mul_le_mul_of_nonneg_left
            (((ssmVarForwardSol S h u hu ω s).le_opNorm h_dir).trans
              (mul_le_mul_of_nonneg_right (hz s hs) (norm_nonneg _)))
            (norm_nonneg _))
        have hb : ‖evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir)‖ ≤ M_dF * ‖h_dir‖ :=
          ((evalTargetAt S s).le_opNorm _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) (norm_evalTargetAt_le S s)).trans
              ((ContinuousLinearMap.le_opNorm _ h_dir).trans
                (mul_le_mul_of_nonneg_right hdF (norm_nonneg _))))
        have hsub : ‖matVec S.C (ssmVarForwardSol S h u hu ω s h_dir) -
            evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir)‖ ≤
            (‖S.C‖ * M_z + M_dF) * ‖h_dir‖ :=
          ((norm_sub_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)
        calc 2 * S.α * ‖matVec S.Cᵀ _‖
          _ ≤ 2 * S.α * (‖S.C‖ * ((‖S.C‖ * M_z + M_dF) * ‖h_dir‖)) := by
              refine mul_le_mul_of_nonneg_left ((norm_matVec_le _ _).trans ?_) (by linarith [S.hα])
              rw [norm_transpose_eq]
              exact mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
          _ = _ := by ring
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring))
  intro t ht
  exact (hgr t ht).trans_eq (by ring)

private lemma exists_bound_ssmVarAdjointDirSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ∃ C_ω ≥ 0, ∀ t ∈ Icc 0 S.T,
      ∀ h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)),
        ‖ssmVarAdjointDirSol S h u hu ω h_dir t‖ ≤ C_ω * ‖h_dir‖ := by
  obtain ⟨hu', M_p, hM_p⟩ := adjoint_admissible_bound S h hu hω
  obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmVarForwardSol S h hu hω)
  obtain ⟨δA, hδA_pos, _, C_dA, hC_dA, hbdA⟩ := h.locally_bdd_domega_A ω hω
  let M_p' := max M_p 0
  let M_z' := max M_z 0
  let C_ω := S.T * (M_p' * C_dA + 2 * S.α * ‖S.C‖ * (‖S.C‖ * M_z' + ‖fderiv ℝ S.FTarget ω‖)) *
    Real.exp (S.T * M_A)
  have hC_ω : 0 ≤ C_ω := by
    have := S.hT.le; have := S.hα.le
    have := le_max_right M_p 0; have := le_max_right M_z 0; positivity
  refine ⟨C_ω, hC_ω, fun t ht h_dir ↦ norm_ssmVarAdjointDirSol_le_of_bounds S h hu hω
    (fun s hs ↦ (hM_p s hs).trans (le_max_left _ _)) (le_max_right _ _)
    (fun s hs ↦ (hM_z s hs).trans (le_max_left _ _)) (le_max_right _ _)
    le_rfl (fun s hs ↦ hbdA s hs ω (Metric.mem_ball_self hδA_pos) (u s) (hu'.2 s hs)) h_dir t ht⟩

/-- Unique Carath\'eodory solution of the backward first-order variational ODE on `[0, T]` with
terminal value `0` at `T` (extended by `0` off `S.ΩTilde`). Assembled directionally so it applies
to point-evaluation models satisfying `SSMRepairedAssumption`. -/
noncomputable def ssmVarAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControl S.toEnsembleProblem u)
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  @dite _ (ω ∈ S.ΩTilde) (Classical.propDecidable _)
    (fun hω ↦
      let t' : ℝ := Set.projIcc 0 S.T S.hT.le t
      let ht' : t' ∈ Icc 0 S.T := (Set.projIcc 0 S.T S.hT.le t).prop
      LinearMap.mkContinuous
        { toFun := fun h_dir ↦ ssmVarAdjointDirSol S h u hu ω h_dir t'
          map_add' := fun h₁ h₂ ↦ (ssmVarAdjointDirSol_add S h hu hω h₁ h₂ t' ht').symm
          map_smul' := fun c h₁ ↦ (ssmVarAdjointDirSol_smul S h hu hω c h₁ t' ht').symm }
        (Classical.choose (exists_bound_ssmVarAdjointDirSol S h hu hω))
        (fun h_dir ↦ (Classical.choose_spec
          (exists_bound_ssmVarAdjointDirSol S h hu hω)).2 t' ht' h_dir))
    (fun _ ↦ 0)

private lemma ssmVarAdjointSol_apply (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ssmVarAdjointSol S h u hu ω t h_dir = ssmVarAdjointDirSol S h u hu ω h_dir t := by
  dsimp only [ssmVarAdjointSol]
  rw [dite_eq_left hω]
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Set.projIcc_of_mem S.hT.le ht]

/-- Terminal value `ssmVarAdjointSol S h u hu ω S.T = 0` for `ω ∈ S.ΩTilde`. -/
@[simp]
theorem ssmVarAdjointSol_terminal (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ssmVarAdjointSol S h u hu ω S.T = 0 := by
  refine ContinuousLinearMap.ext fun h_dir ↦ ?_
  rw [ssmVarAdjointSol_apply S h hu hω (right_mem_Icc.mpr S.hT.le) h_dir,
    ssmVarAdjointDirSol_eq_backwardSol S h hu hω h_dir,
    ODE.IsCaratheodoryLipschitzOn.backwardSol_terminal, zero_apply]

private lemma ssmVarAdjointSol_apply_eq_sub_intervalIntegral
    (h : SSMRepairedAssumption S M_out M_A M_B) {u} (hu : IsAdmissibleControl S.toEnsembleProblem u)
    {ω} (hω : ω ∈ S.ΩTilde) (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ∀ t ∈ Icc 0 S.T, ssmVarAdjointSol S h u hu ω t h_dir =
      -∫ s in t..S.T,
        (-matVec (S.A s ω (u s))ᵀ (ssmVarAdjointSol S h u hu ω s h_dir) +
          (-matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmVarForwardSol S h u hu ω s h_dir) -
              evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir)))) := by
  intro t ht
  rw [ssmVarAdjointSol_apply S h hu hω ht h_dir]
  have heq :=
    (ssmVarAdjointDirField_caratheodory S h hu hω h_dir).backwardSol_eq_sub_intervalIntegral
      0 t ht
  rw [← ssmVarAdjointDirSol_eq_backwardSol S h hu hω h_dir, zero_sub] at heq
  rw [heq, neg_inj]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_I : s ∈ Icc 0 S.T := uIcc_subset_Icc ht (right_mem_Icc.mpr S.hT.le) hs
  rw [ssmVarAdjointSol_apply S h hu hω hs_I h_dir]

/-- Control- and point-wise norm bound on `ssmVarAdjointSol` from explicit bounds on `[0, T]`. -/
theorem norm_ssmVarAdjointSol_le_of_bounds (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {M_p M_z M_dF C_dA : ℝ}
    (hp : ∀ s ∈ Icc 0 S.T, ‖ssmAdjointSol S h u hu ω s‖ ≤ M_p)
    (hMp : 0 ≤ M_p)
    (hz : ∀ s ∈ Icc 0 S.T, ‖ssmVarForwardSol S h u hu ω s‖ ≤ M_z)
    (hMz : 0 ≤ M_z)
    (hdF : ‖fderiv ℝ S.FTarget ω‖ ≤ M_dF)
    (hdA : ∀ s ∈ Icc 0 S.T, ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖ ≤ C_dA) :
    ∀ t ∈ Icc 0 S.T, ‖ssmVarAdjointSol S h u hu ω t‖ ≤
      S.T * (M_p * C_dA + 2 * S.α * ‖S.C‖ * (‖S.C‖ * M_z + M_dF)) * Real.exp (S.T * M_A) := by
  intro t ht
  have hMdF_nn : 0 ≤ M_dF := (norm_nonneg _).trans hdF
  have hCdA_nn : 0 ≤ C_dA := (norm_nonneg _).trans (hdA 0 (left_mem_Icc.mpr S.hT.le))
  have hT_nn := S.hT.le; have hα_nn := S.hα.le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h_dir ↦ ?_
  rw [ssmVarAdjointSol_apply S h hu hω ht h_dir]
  exact norm_ssmVarAdjointDirSol_le_of_bounds S h hu hω hp hMp hz hMz hdF hdA h_dir t ht

/-- Continuity in `t ∈ [0, T]` of `ssmVarAdjointSol S h u hu ω` (in operator norm). -/
theorem continuousOn_ssmVarAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ContinuousOn (ssmVarAdjointSol S h u hu ω) (Icc 0 S.T) := by
  obtain ⟨hu', M_p, hM_p⟩ := adjoint_admissible_bound S h hu hω
  obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmVarForwardSol S h hu hω)
  obtain ⟨δA, hδA_pos, _, C_dA, hC_dA, hbdA⟩ := h.locally_bdd_domega_A ω hω
  let M_p' := max M_p 0
  let M_z' := max M_z 0
  let M_w := S.T * (M_p' * C_dA + 2 * S.α * ‖S.C‖ * (‖S.C‖ * M_z' + ‖fderiv ℝ S.FTarget ω‖)) *
    Real.exp (S.T * M_A)
  have hMw : ∀ s ∈ Icc 0 S.T, ‖ssmVarAdjointSol S h u hu ω s‖ ≤ M_w :=
    norm_ssmVarAdjointSol_le_of_bounds S h hu hω
      (fun s hs ↦ (hM_p s hs).trans (le_max_left _ _)) (le_max_right _ _)
      (fun s hs ↦ (hM_z s hs).trans (le_max_left _ _)) (le_max_right _ _)
      le_rfl (fun s hs ↦ hbdA s hs ω (Metric.mem_ball_self hδA_pos) (u s) (hu'.2 s hs))
  let L := M_A * M_w + M_p' * C_dA + 2 * S.α * ‖S.C‖ * (‖S.C‖ * M_z' + ‖fderiv ℝ S.FTarget ω‖)
  have hMw_nn : 0 ≤ M_w := (norm_nonneg _).trans (hMw 0 (left_mem_Icc.mpr S.hT.le))
  have hL_nn : 0 ≤ L := by
    have := h.hM_A_pos.le; have := S.hα.le
    have := le_max_right M_p 0; have := le_max_right M_z 0; positivity
  have hlip : ∀ s ∈ Icc 0 S.T, ∀ t ∈ Icc 0 S.T,
      ‖ssmVarAdjointSol S h u hu ω t - ssmVarAdjointSol S h u hu ω s‖ ≤ L * |t - s| := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [norm_sub_rev, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_nn (abs_nonneg _)) fun h_dir ↦ ?_
    have hf := ssmVarAdjointDirField_caratheodory S h hu hω h_dir
    have hc : ContinuousOn (ssmVarAdjointDirSol S h u hu ω h_dir) (Icc 0 S.T) :=
      (ssmVarAdjointDirSol_eq_backwardSol S h hu hω h_dir).symm ▸ hf.continuousOn_backwardSol _
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (hf.integrableOn_comp hc)
    have hsub : (ssmVarAdjointSol S h u hu ω t - ssmVarAdjointSol S h u hu ω s) h_dir =
        ∫ τ in s..t, (-matVec (S.A τ ω (u τ))ᵀ (ssmVarAdjointDirSol S h u hu ω h_dir τ) +
          (-matVec (fderiv ℝ (fun η ↦ S.A τ η (u τ)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω τ) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmVarForwardSol S h u hu ω τ h_dir) -
              evalTargetAt S τ (fderiv ℝ S.FTarget ω h_dir)))) := by
      rw [sub_apply,
        ssmVarAdjointSol_apply S h hu hω ht h_dir,
        ssmVarAdjointSol_apply S h hu hω hs h_dir]
      have h1 := (ssmVarAdjointDirSol_eq_backwardSol S h hu hω h_dir) ▸
        hf.backwardSol_eq_sub_intervalIntegral 0 t ht
      have h2 := (ssmVarAdjointDirSol_eq_backwardSol S h hu hω h_dir) ▸
        hf.backwardSol_eq_sub_intervalIntegral 0 s hs
      rw [h1, h2, sub_sub_sub_cancel_left]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (uIcc_of_le S.hT.le ▸ uIcc_subset_Icc hs ht))
        (hint.mono_set (uIcc_subset_uIcc_right (uIcc_of_le S.hT.le ▸ ht)))
      rw [← hadd, add_sub_cancel_right]
    rw [hsub, abs_of_nonneg (sub_nonneg.mpr hst)]
    calc ‖∫ τ in s..t, _‖
      _ ≤ ∫ _ in s..t, (L * ‖h_dir‖) := intervalIntegral.norm_integral_le_of_norm_le hst
          (Eventually.of_forall fun τ hτ ↦ by
            have hτ_I : τ ∈ Icc 0 S.T := ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
            have hwτ : ‖ssmVarAdjointDirSol S h u hu ω h_dir τ‖ ≤ M_w * ‖h_dir‖ := by
              rw [← ssmVarAdjointSol_apply S h hu hω hτ_I h_dir]
              exact ((ssmVarAdjointSol S h u hu ω τ).le_opNorm h_dir).trans
                (mul_le_mul_of_nonneg_right (hMw τ hτ_I) (norm_nonneg _))
            have hAτ : ‖-matVec (S.A τ ω (u τ))ᵀ (ssmVarAdjointDirSol S h u hu ω h_dir τ)‖ ≤
                M_A * M_w * ‖h_dir‖ := by
              rw [norm_neg]; refine (norm_matVec_le _ _).trans ?_; rw [norm_transpose_eq]
              calc ‖S.A τ ω (u τ)‖ * ‖ssmVarAdjointDirSol S h u hu ω h_dir τ‖
                _ ≤ M_A * (M_w * ‖h_dir‖) := mul_le_mul
                    (h.bound_A τ hτ_I ω hω (u τ) (hu'.2 τ hτ_I)) hwτ (norm_nonneg _) h.hM_A_pos.le
                _ = _ := by ring
            have hdAτ : ‖-matVec (fderiv ℝ (fun η ↦ S.A τ η (u τ)) ω h_dir)ᵀ
                (ssmAdjointSol S h u hu ω τ)‖ ≤ M_p' * C_dA * ‖h_dir‖ := by
              rw [norm_neg]; refine (norm_matVec_le _ _).trans ?_
              rw [norm_transpose_eq, mul_comm]
              calc ‖ssmAdjointSol S h u hu ω τ‖ * ‖fderiv ℝ (fun η ↦ S.A τ η (u τ)) ω h_dir‖
                _ ≤ M_p' * (C_dA * ‖h_dir‖) := mul_le_mul
                    ((hM_p τ hτ_I).trans (le_max_left _ _))
                    ((ContinuousLinearMap.le_opNorm _ h_dir).trans (mul_le_mul_of_nonneg_right
                      (hbdA τ hτ_I ω (Metric.mem_ball_self hδA_pos) (u τ) (hu'.2 τ hτ_I))
                      (norm_nonneg _)))
                    (norm_nonneg _) (le_max_right _ _)
                _ = _ := by ring
            have hsrcτ : ‖(2 * S.α) • matVec S.Cᵀ (matVec S.C
                (ssmVarForwardSol S h u hu ω τ h_dir) -
                evalTargetAt S τ (fderiv ℝ S.FTarget ω h_dir))‖ ≤
                2 * S.α * ‖S.C‖ * (‖S.C‖ * M_z' + ‖fderiv ℝ S.FTarget ω‖) * ‖h_dir‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα])]
              have ha : ‖matVec S.C (ssmVarForwardSol S h u hu ω τ h_dir)‖ ≤
                  ‖S.C‖ * (M_z' * ‖h_dir‖) :=
                (norm_matVec_le _ _).trans (mul_le_mul_of_nonneg_left
                  (((ssmVarForwardSol S h u hu ω τ).le_opNorm h_dir).trans
                    (mul_le_mul_of_nonneg_right ((hM_z τ hτ_I).trans (le_max_left _ _))
                      (norm_nonneg _)))
                  (norm_nonneg _))
              have hb : ‖evalTargetAt S τ (fderiv ℝ S.FTarget ω h_dir)‖ ≤
                  ‖fderiv ℝ S.FTarget ω‖ * ‖h_dir‖ :=
                ((evalTargetAt S τ).le_opNorm _).trans
                  ((mul_le_of_le_one_left (norm_nonneg _) (norm_evalTargetAt_le S τ)).trans
                    (ContinuousLinearMap.le_opNorm _ h_dir))
              have hsub2 : ‖matVec S.C (ssmVarForwardSol S h u hu ω τ h_dir) -
                  evalTargetAt S τ (fderiv ℝ S.FTarget ω h_dir)‖ ≤
                  (‖S.C‖ * M_z' + ‖fderiv ℝ S.FTarget ω‖) * ‖h_dir‖ :=
                ((norm_sub_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)
              calc 2 * S.α * ‖matVec S.Cᵀ _‖
                _ ≤ 2 * S.α * (‖S.C‖ * ((‖S.C‖ * M_z' + ‖fderiv ℝ S.FTarget ω‖) * ‖h_dir‖)) := by
                    refine mul_le_mul_of_nonneg_left ((norm_matVec_le _ _).trans ?_)
                      (by linarith [S.hα])
                    rw [norm_transpose_eq]
                    exact mul_le_mul_of_nonneg_left hsub2 (norm_nonneg _)
                _ = _ := by ring
            exact ((norm_add_le _ _).trans
              (add_le_add hAτ ((norm_add_le _ _).trans (add_le_add hdAτ hsrcτ)))).trans_eq
                (by dsimp only [L]; ring))
          intervalIntegrable_const
      _ = L * ‖h_dir‖ * (t - s) := by simp [smul_eq_mul]; ring
      _ = L * (t - s) * ‖h_dir‖ := by ring
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨ε / (L + 1), div_pos hε (by positivity), fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have habs : |t - s| < ε / (L + 1) := by simpa only [Real.norm_eq_abs] using hdist
  calc ‖ssmVarAdjointSol S h u hu ω t - ssmVarAdjointSol S h u hu ω s‖
    _ ≤ L * |t - s| := hlip s hs t ht
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left habs.le hL_nn
    _ < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- For every admissible control `u`, `ω ∈ S.ΩTilde`, and `t ∈ [0, T]`, `ssmAdjointSol` is
Fr\'echet differentiable with respect to `ω` with derivative `ssmVarAdjointSol S h u hu ω t`
under `SSMRepairedAssumption`. -/
theorem hasFDerivAt_omega_ssmAdjointSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    HasFDerivAt (fun ω' ↦ ssmAdjointSol S h u hu ω' t) (ssmVarAdjointSol S h u hu ω t) ω := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp h.isOpen_tilde ω hω
  obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmAdjointSol S h hu hω)
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmVarAdjointSol S h hu hω)
  let M_p' := max M_p 0
  let M_w' := max M_w 0
  let rx : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun h_dir ↦
    sSup ((fun s ↦ ‖ssmForwardSol S h u hu (ω + h_dir) s - ssmForwardSol S h u hu ω s -
      ssmVarForwardSol S h u hu ω s h_dir‖ / ‖h_dir‖) '' Icc 0 S.T)
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun h_dir ↦
    (M_p' * (∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
        fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ / ‖h_dir‖) +
      M_w' * (∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖) +
      2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * rx h_dir +
        ‖S.FTarget (ω + h_dir) - S.FTarget ω - fderiv ℝ S.FTarget ω h_dir‖ / ‖h_dir‖)) *
      Real.exp (S.T * M_A)
  have hrx_t : Tendsto rx (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := (hasFDerivAt_uniform_ssmForwardSol S h hu hω).1 (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun h_dir hh0 hh_d ↦ ?_⟩
    have hpos := norm_pos_iff.mpr hh0
    have hle : rx h_dir ≤ ε / 2 := csSup_le ((nonempty_Icc.mpr S.hT.le).image _) (by
      rintro _ ⟨s, hs, rfl⟩
      rw [div_le_iff₀ hpos]
      exact hball h_dir (dist_zero_right h_dir ▸ hh_d) s hs)
    have hnn : 0 ≤ rx h_dir :=
      (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans
        (le_csSup ⟨ε / 2, by
          rintro _ ⟨s, hs, rfl⟩; rw [div_le_iff₀ hpos]
          exact hball h_dir (dist_zero_right h_dir ▸ hh_d) s hs⟩
          ⟨0, left_mem_Icc.mpr S.hT.le, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  have hF_diff : HasFDerivAt S.FTarget (fderiv ℝ S.FTarget ω) ω :=
    ((h.contDiff_F.differentiableOn one_ne_zero ω hω).differentiableAt
      (h.isOpen_tilde.mem_nhds hω)).hasFDerivAt
  have hadd_nhds : Tendsto
      (fun h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦ ω + h_dir)
      (𝓝[≠] 0) (𝓝[S.ΩTilde] ω) := by
    rw [nhdsWithin_eq_nhds.mpr (h.isOpen_tilde.mem_nhds hω)]
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := ω)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds
        (a := (0 : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))) (s := ({0}ᶜ : Set _))))
  have hR_A := tendsto_norm_fderiv_diff_div h h.differentiable_omega_A h.continuous_domega_apply_A
    hω (h.locally_bdd_domega_A ω hω) hu'.1 hu'.2 h.continuous_A
  have hR_dA := (tendsto_integral_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω).comp
    hadd_nhds
  have hR_F := tendsto_fderiv_rem_div hF_diff
  have hR : Tendsto R (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero, mul_zero, zero_mul] using
      (((hR_A.const_mul M_p').add (hR_dA.const_mul M_w')).add
        (((hrx_t.const_mul ‖S.C‖).add hR_F).const_mul (2 * S.α * S.T * ‖S.C‖))).mul_const
        (Real.exp (S.T * M_A))
  refine (hasFDerivAt_uniform_of_bound (S := S) hr₀ hR fun h_dir hpos hh r hr ↦ ?_).2 t ht
  have hωh : ω + h_dir ∈ S.ΩTilde := hr₀_sub (by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hh)
  let p₁ := ssmAdjointSol S h u hu (ω + h_dir)
  let p₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    ssmAdjointSol S h u hu ω s + ssmVarAdjointSol S h u hu ω s h_dir
  let f₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s p ↦
    -matVec (S.A s (ω + h_dir) (u s))ᵀ p +
      (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu (ω + h_dir) s) -
        ssmTargetAt S (ω + h_dir) s)
  let f₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s _ ↦
    (-matVec (S.A s ω (u s))ᵀ (ssmAdjointSol S h u hu ω s) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu ω s) - ssmTargetAt S ω s)) +
      (-matVec (S.A s ω (u s))ᵀ (ssmVarAdjointSol S h u hu ω s h_dir) +
        (-matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmVarForwardSol S h u hu ω s h_dir) -
            evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir))))
  have hf_int := (ssmAdjointField_caratheodory S h hu hω
    (continuousOn_ssmForwardSol S h hu hω)).integrableOn_comp
    (continuousOn_ssmAdjointSol S h hu hω)
  have hw_int : IntegrableOn (fun s ↦
      -matVec (S.A s ω (u s))ᵀ (ssmVarAdjointSol S h u hu ω s h_dir) +
        (-matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmVarForwardSol S h u hu ω s h_dir) -
            evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir)))) (Icc 0 S.T) := by
    have hdir_int := (ssmVarAdjointDirField_caratheodory S h hu hω h_dir).integrableOn_comp
      ((ssmVarAdjointDirSol_eq_backwardSol S h hu hω h_dir).symm ▸
        (ssmVarAdjointDirField_caratheodory S h hu hω h_dir).continuousOn_backwardSol _)
    refine hdir_int.congr_fun ?_ measurableSet_Icc
    intro s hs
    dsimp only
    rw [ssmVarAdjointSol_apply S h hu hω hs h_dir]
  have hp₂_cont : ContinuousOn p₂ (Icc 0 S.T) :=
    (continuousOn_ssmAdjointSol S h hu hω).add
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir).continuous.comp_continuousOn
        (continuousOn_ssmVarAdjointSol S h hu hω))
  have h₂ : ∀ s ∈ Icc 0 S.T, p₂ s = p₂ S.T - ∫ τ in s..S.T, f₂ τ (p₂ τ) := fun s hs ↦ by
    have hi₁ := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr hf_int).mono_set
      (uIcc_subset_uIcc_right (uIcc_of_le S.hT.le ▸ hs))
    have hi₂ := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr hw_int).mono_set
      (uIcc_subset_uIcc_right (uIcc_of_le S.hT.le ▸ hs))
    dsimp only [p₂]
    rw [ssmAdjointSol_eq_sub_intervalIntegral S h hu hω s hs,
      ssmVarAdjointSol_apply_eq_sub_intervalIntegral S h hu hω h_dir s hs,
      ssmAdjointSol_terminal S h hu hω, ssmVarAdjointSol_terminal S h hu hω,
      zero_apply, add_zero, zero_sub,
      intervalIntegral.integral_add hi₁ hi₂]
    abel
  have hgr := norm_sub_le_backward_full (f₂ := f₂) h.hM_A_pos.le
    (ssmAdjointField_caratheodory S h hu hωh (continuousOn_ssmForwardSol S h hu hωh))
    (continuousOn_ssmAdjointSol S h hu hωh) hp₂_cont (hf_int.add hw_int)
    (fun s hs ↦ by
      rw [ssmAdjointSol_terminal S h hu hωh, zero_sub]
      exact ssmAdjointSol_eq_sub_intervalIntegral S h hu hωh s hs) h₂ r hr
  have hterm : p₁ S.T - p₂ S.T = 0 := by
    dsimp only [p₁, p₂]
    rw [ssmAdjointSol_terminal S h hu hωh, ssmAdjointSol_terminal S h hu hω,
      ssmVarAdjointSol_terminal S h hu hω, zero_apply, add_zero, sub_self]
  rw [hterm, norm_zero, zero_add] at hgr
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
      fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ / ‖h_dir‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_fderiv_diff_div h h.continuous_A (h.continuous_domega_apply_A h_dir)
        hu'.1 hu'.2 hω hωh)
  have hint_dA : IntervalIntegrable (fun s ↦ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖)
      volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω hωh)
  have hint_f : IntervalIntegrable (fun s ↦ ‖f₁ s (p₂ s) - f₂ s (p₂ s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmAdjointField_caratheodory S h hu hωh
        (continuousOn_ssmForwardSol S h hu hωh)).integrableOn_comp hp₂_cont).sub
        (hf_int.add hw_int)).norm)
  have hrx_bdd : BddAbove ((fun s ↦ ‖ssmForwardSol S h u hu (ω + h_dir) s -
      ssmForwardSol S h u hu ω s - ssmVarForwardSol S h u hu ω s h_dir‖ / ‖h_dir‖) ''
      Icc 0 S.T) :=
    (isCompact_Icc.image_of_continuousOn
      ((((continuousOn_ssmForwardSol S h hu hωh).sub (continuousOn_ssmForwardSol S h hu hω)).sub
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
          h_dir).continuous.comp_continuousOn
          (continuousOn_ssmVarForwardSol S h hu hω))).norm.div_const _)).bddAbove
  let c_rem : ℝ := 2 * S.α * ‖S.C‖ * (‖S.C‖ * rx h_dir +
    ‖S.FTarget (ω + h_dir) - S.FTarget ω - fderiv ℝ S.FTarget ω h_dir‖ / ‖h_dir‖)
  have hmono := intervalIntegral.integral_mono_on S.hT.le (hint_f.div_const ‖h_dir‖)
    (((hint_A.const_mul M_p').add (hint_dA.const_mul M_w')).add
      (intervalIntegrable_const (c := c_rem)))
    fun s hs ↦ by
      have hdiff : f₁ s (p₂ s) - f₂ s (p₂ s) =
          -matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
          (-matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))ᵀ
            (ssmVarAdjointSol S h u hu ω s h_dir)) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu (ω + h_dir) s -
              ssmForwardSol S h u hu ω s - ssmVarForwardSol S h u hu ω s h_dir) -
            (ssmTargetAt S (ω + h_dir) s - ssmTargetAt S ω s -
              evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir))) := by
        dsimp only [f₁, f₂, p₂]
        simp only [Matrix.transpose_sub, matVec_add_right, matVec_sub_left, matVec_sub_right,
          smul_sub]
        abel
      rw [hdiff, div_le_iff₀ hpos]
      have h1 : ‖-matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s)‖ ≤
          M_p' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ := by
        rw [norm_neg]; refine (norm_matVec_le _ _).trans ?_
        rw [norm_transpose_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_p s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : ‖-matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))ᵀ
            (ssmVarAdjointSol S h u hu ω s h_dir)‖ ≤
          M_w' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖h_dir‖ := by
        rw [norm_neg]; refine (norm_matVec_le _ _).trans ?_; rw [norm_transpose_eq]
        have hwh : ‖ssmVarAdjointSol S h u hu ω s h_dir‖ ≤ M_w' * ‖h_dir‖ :=
          ((ssmVarAdjointSol S h u hu ω s).le_opNorm h_dir).trans
            (mul_le_mul_of_nonneg_right ((hM_w s hs).trans (le_max_left _ _)) hpos.le)
        calc ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖ssmVarAdjointSol S h u hu ω s h_dir‖
          _ ≤ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * (M_w' * ‖h_dir‖) :=
              mul_le_mul_of_nonneg_left hwh (norm_nonneg _)
          _ = _ := by ring
      have h3 : ‖(2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu (ω + h_dir) s -
              ssmForwardSol S h u hu ω s - ssmVarForwardSol S h u hu ω s h_dir) -
            (ssmTargetAt S (ω + h_dir) s - ssmTargetAt S ω s -
              evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir)))‖ ≤
          c_rem * ‖h_dir‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα])]
        have hsub_le : ‖matVec S.C (ssmForwardSol S h u hu (ω + h_dir) s -
              ssmForwardSol S h u hu ω s - ssmVarForwardSol S h u hu ω s h_dir) -
            (ssmTargetAt S (ω + h_dir) s - ssmTargetAt S ω s -
              evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir))‖ ≤
            (‖S.C‖ * rx h_dir + ‖S.FTarget (ω + h_dir) - S.FTarget ω -
              fderiv ℝ S.FTarget ω h_dir‖ / ‖h_dir‖) * ‖h_dir‖ := by
          refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_mul _ _ _).symm)
          · refine (norm_matVec_le _ _).trans ?_
            have hrx_s := (le_csSup hrx_bdd ⟨s, hs, rfl⟩)
            rw [div_le_iff₀ hpos] at hrx_s
            calc ‖S.C‖ * ‖ssmForwardSol S h u hu (ω + h_dir) s - ssmForwardSol S h u hu ω s -
                  ssmVarForwardSol S h u hu ω s h_dir‖
              _ ≤ ‖S.C‖ * (rx h_dir * ‖h_dir‖) := mul_le_mul_of_nonneg_left hrx_s (norm_nonneg _)
              _ = ‖S.C‖ * rx h_dir * ‖h_dir‖ := by ring
          · rw [ssmTargetAt_def, ssmTargetAt_def, ← evalTargetAt_apply, ← evalTargetAt_apply,
              ← map_sub, ← map_sub, div_mul_cancel₀ _ hpos.ne']
            exact ((evalTargetAt S s).le_opNorm _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (norm_evalTargetAt_le S s))
        calc 2 * S.α * ‖matVec S.Cᵀ _‖
          _ ≤ 2 * S.α * (‖S.C‖ * ((‖S.C‖ * rx h_dir +
                ‖S.FTarget (ω + h_dir) - S.FTarget ω -
                  fderiv ℝ S.FTarget ω h_dir‖ / ‖h_dir‖) * ‖h_dir‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith [S.hα])
              refine (norm_matVec_le _ _).trans ?_; rw [norm_transpose_eq]
              exact mul_le_mul_of_nonneg_left hsub_le (norm_nonneg _)
          _ = c_rem * ‖h_dir‖ := by dsimp [c_rem]; ring
      have htri : ‖-matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
              fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ (ssmAdjointSol S h u hu ω s) +
            (-matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))ᵀ
              (ssmVarAdjointSol S h u hu ω s h_dir)) +
            (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h u hu (ω + h_dir) s -
                ssmForwardSol S h u hu ω s - ssmVarForwardSol S h u hu ω s h_dir) -
              (ssmTargetAt S (ω + h_dir) s - ssmTargetAt S ω s -
                evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir)))‖ ≤
          M_p' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
              fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ +
            M_w' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖h_dir‖ +
            c_rem * ‖h_dir‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
      refine htri.trans_eq ?_
      field_simp [hpos.ne']
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((hint_A.const_mul M_p').add (hint_dA.const_mul M_w'))
      (intervalIntegrable_const (c := c_rem)),
    intervalIntegral.integral_add (hint_A.const_mul M_p') (hint_dA.const_mul M_w'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hdiv : ‖p₁ r - p₂ r‖ / ‖h_dir‖ ≤ R h_dir := by
    have h1 := div_le_div_of_nonneg_right hgr hpos.le
    rw [mul_div_right_comm] at h1
    dsimp [R, c_rem] at hmono ⊢
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  simpa only [p₁, p₂, sub_add_eq_sub_sub] using (div_le_iff₀ hpos).mp hdiv

/-- Under literal `SSMMainAssumption`, the backward variational ODE vector field in operator norm
is $L^1$-Carath\'eodory-Lipschitz on `[0, T]` with constant weight `M_A`. -/
theorem ssmVarAdjointField_caratheodory (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t (z : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ]
          EuclideanSpace ℝ (Fin n)) ↦
        -((matVecLI (S.A t ω (u t))ᵀ).comp z) +
          (-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω t)).comp
            (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A t η (u t)) ω))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω t) -
                (evalTargetAt S t).comp (fderiv ℝ S.FTarget ω))))
      0 S.T (fun _ ↦ M_A) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  let E_var := C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin n)
  let compOp := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let compOp_d'n := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin d')) (EuclideanSpace ℝ (Fin n))
  let compOp_nd' := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d'))
  let compTr := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)
  have htr_dA : ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin m) ↦ transposeCLM.comp (fderiv ℝ (fun η ↦ S.A p.1 η p.2.2) p.2.1))
      (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U) :=
    (compTr transposeCLM).continuous.comp_continuousOn h.continuous_domega_A
  have hg₁ := (integrableOn_matVecApplyCLM_comp h.toRepaired
    (continuousOn_ssmAdjointSol S h.toRepaired hu hω) htr_dA hu'.1 hu'.2 hω).neg
  have hF_t : ContinuousOn (fun t ↦ (evalTargetAt S t).comp (fderiv ℝ S.FTarget ω))
      (Icc 0 S.T) :=
    (continuousOn_evalTargetAt_comp_fderiv_F h.toRepaired).comp
      (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hω⟩
  have hg₂_cont : ContinuousOn (fun t ↦ (2 * S.α) • (matVecLI S.Cᵀ).comp
      ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω t) -
        (evalTargetAt S t).comp (fderiv ℝ S.FTarget ω))) (Icc 0 S.T) :=
    (continuousOn_const (c := (2 * S.α : ℝ))).smul
      ((compOp_d'n (matVecLI S.Cᵀ)).continuous.comp_continuousOn
        (((compOp_nd' (matVecLI S.C)).continuous.comp_continuousOn
          (continuousOn_ssmVarForwardSol S h.toRepaired hu hω)).sub hF_t))
  change ODE.IsCaratheodoryLipschitzOn
    (fun t z ↦ (-(compOp (matVecLI (S.A t ω (u t))ᵀ))) z +
      (-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω t)).comp
        (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A t η (u t)) ω))) +
        (2 * S.α) • (matVecLI S.Cᵀ).comp
          ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω t) -
            (evalTargetAt S t).comp (fderiv ℝ S.FTarget ω))))
    0 S.T (fun _ ↦ M_A)
  simpa only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, neg_apply, transposeCLM_apply] using
    isCaratheodoryLipschitzOn_linear_bound S.hT.le h.hM_A_pos.le
    ((compOp.continuous.comp
      (matVecLI.continuous.comp transposeCLM.continuous)).neg.comp_aestronglyMeasurable
      (aesm_domRestrict (continuousOn_slice_Icc_U h.continuous_A hω) hu'.1 hu'.2))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp only [Function.comp_apply, Pi.neg_apply, norm_neg]
        exact (norm_compL_apply_le _).trans (by
          rw [matVecLI.norm_map, transposeCLM_apply, norm_transpose_eq]
          exact h.bound_A t ht ω hω (u t) (hu'.2 t ht)))
    (hg₁.add hg₂_cont.integrableOn_Icc)

/-- On `S.ΩTilde`, under `SSMMainAssumption`, `ssmVarAdjointSol` equals the operator-norm
Carath\'eodory `backwardSol` of `ssmVarAdjointField_caratheodory` on `[0, T]`. -/
theorem ssmVarAdjointSol_eq_backwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    EqOn (ssmVarAdjointSol S h.toRepaired u hu ω)
      ((ssmVarAdjointField_caratheodory S h hu hω).backwardSol 0) (Icc 0 S.T) := by
  intro t ht
  refine ContinuousLinearMap.ext fun h_dir ↦ ?_
  let W := (ssmVarAdjointField_caratheodory S h hu hω).backwardSol 0
  have hW_cont : ContinuousOn (fun s ↦ W s h_dir) (Icc 0 S.T) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir).continuous.comp_continuousOn
      ((ssmVarAdjointField_caratheodory S h hu hω).continuousOn_backwardSol 0)
  have hint := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    ((ssmVarAdjointField_caratheodory S h hu hω).integrableOn_comp
      ((ssmVarAdjointField_caratheodory S h hu hω).continuousOn_backwardSol 0)))
  have hW_sol : ∀ r ∈ Icc 0 S.T, W r h_dir = 0 - ∫ s in r..S.T,
      (-matVec (S.A s ω (u s))ᵀ (W s h_dir) +
        (-matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)ᵀ
          (ssmAdjointSol S h.toRepaired u hu ω s) +
          (2 * S.α) • matVec S.Cᵀ
            (matVec S.C (ssmVarForwardSol S h.toRepaired u hu ω s h_dir) -
              evalTargetAt S s (fderiv ℝ S.FTarget ω h_dir)))) := fun r hr ↦ by
    have heq := congrArg (fun T ↦ T h_dir)
      ((ssmVarAdjointField_caratheodory S h hu hω).backwardSol_eq_sub_intervalIntegral 0 r hr)
    rw [sub_apply, zero_apply,
      ContinuousLinearMap.intervalIntegral_apply
        (hint.mono_set (uIcc_subset_uIcc_right (uIcc_of_le S.hT.le ▸ hr))) h_dir] at heq
    simpa only [add_apply, neg_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, matVecLI_apply, matVecApplyCLM_apply,
      transposeCLM_apply] using heq
  rw [ssmVarAdjointSol_apply S h.toRepaired hu hω ht h_dir,
    ssmVarAdjointDirSol_eq_backwardSol S h.toRepaired hu hω h_dir]
  have hf_dir := ssmVarAdjointDirField_caratheodory S h.toRepaired hu hω h_dir
  exact (hf_dir.eqOn_backwardSol_of_eq_sub_intervalIntegral hW_cont hW_sol ht).symm

/-- Integral characterization of `ssmVarAdjointSol` on `[0, T]` under `SSMMainAssumption`. -/
theorem ssmVarAdjointSol_eq_sub_intervalIntegral (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ∀ t ∈ Icc 0 S.T, ssmVarAdjointSol S h.toRepaired u hu ω t =
      -∫ s in t..S.T,
        (-((matVecLI (S.A s ω (u s))ᵀ).comp (ssmVarAdjointSol S h.toRepaired u hu ω s)) +
          (-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω s)).comp
            (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A s η (u s)) ω))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω s) -
                (evalTargetAt S s).comp (fderiv ℝ S.FTarget ω)))) := fun t ht ↦ by
  rw [ssmVarAdjointSol_eq_backwardSol S h hu hω ht]
  have heq := (ssmVarAdjointField_caratheodory S h hu hω).backwardSol_eq_sub_intervalIntegral 0 t ht
  rw [zero_sub] at heq
  rw [heq, neg_inj]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_I : s ∈ Icc 0 S.T := uIcc_subset_Icc ht (right_mem_Icc.mpr S.hT.le) hs
  rw [ssmVarAdjointSol_eq_backwardSol S h hu hω hs_I]

/-- When `u` is continuous on `[0, T]`, `ssmVarAdjointSol` satisfies the backward variational ODE
everywhere on `[0, T]` as a derivative within `[0, T]` under `SSMMainAssumption`. -/
theorem hasDerivWithinAt_ssmVarAdjointSol (h : SSMMainAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) {ω} (hω : ω ∈ S.ΩTilde) :
    ∀ t ∈ Icc 0 S.T, HasDerivWithinAt (ssmVarAdjointSol S h.toRepaired u
      (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω)
      (-((matVecLI (S.A t ω (u t))ᵀ).comp (ssmVarAdjointSol S h.toRepaired u
          (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t)) +
        (-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u
          (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t)).comp
          (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A t η (u t)) ω))) +
          (2 * S.α) • (matVecLI S.Cᵀ).comp
            ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u
              (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t) -
              (evalTargetAt S t).comp (fderiv ℝ S.FTarget ω)))) (Icc 0 S.T) t := by
  let hu := isAdmissibleControl_of_continuousOn hu_cont hu_U
  let compOp := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let compOp_d'n := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin d')) (EuclideanSpace ℝ (Fin n))
  let compOp_nd' := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d'))
  let compA := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (Matrix (Fin n) (Fin n) ℝ) (EuclideanSpace ℝ (Fin n))
  let compTr := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)
  have hrhs_raw := (compOp.continuous₂.comp_continuousOn
      ((matVecLI.continuous.comp_continuousOn (transposeCLM.continuous.comp_continuousOn
        ((continuousOn_slice_Icc_U h.continuous_A hω).comp (continuousOn_id.prodMk hu_cont)
          fun t ht ↦ ⟨ht, hu_U t ht⟩))).prodMk
        (continuousOn_ssmVarAdjointSol S h.toRepaired hu hω))).neg.add
      (((compA.continuous₂.comp_continuousOn
        ((matVecApplyCLM.continuous.comp_continuousOn
          (continuousOn_ssmAdjointSol S h.toRepaired hu hω)).prodMk
          ((compTr transposeCLM).continuous.comp_continuousOn
            ((continuousOn_slice_Icc_U h.continuous_domega_A hω).comp
              (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, hu_U t ht⟩)))).neg).add
        ((continuousOn_const (c := (2 * S.α : ℝ))).smul
          ((compOp_d'n (matVecLI S.Cᵀ)).continuous.comp_continuousOn
            (((compOp_nd' (matVecLI S.C)).continuous.comp_continuousOn
              (continuousOn_ssmVarForwardSol S h.toRepaired hu hω)).sub
              ((continuousOn_evalTargetAt_comp_fderiv_F h.toRepaired).comp
                (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hω⟩)))))
  have hrhs : ContinuousOn (fun t ↦
      -((matVecLI (S.A t ω (u t))ᵀ).comp (ssmVarAdjointSol S h.toRepaired u hu ω t)) +
        (-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω t)).comp
          (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A t η (u t)) ω))) +
          (2 * S.α) • (matVecLI S.Cᵀ).comp
            ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω t) -
              (evalTargetAt S t).comp (fderiv ℝ S.FTarget ω)))) (Icc 0 S.T) :=
    hrhs_raw.congr fun t _ ↦ by
      dsimp only [compOp, compOp_d'n, compOp_nd', compA, compTr, id]
      simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply', Pi.sub_apply,
        uncurry_apply_pair, ContinuousLinearMap.compL_apply, transposeCLM_apply]
  exact fun t ht ↦ (hasDerivWithinAt_intervalIntegral_left_Icc S.hT hrhs 0 t ht).congr
    (fun r hr ↦ by rw [zero_sub]; exact ssmVarAdjointSol_eq_sub_intervalIntegral S h hu hω r hr)
    (by rw [zero_sub]; exact ssmVarAdjointSol_eq_sub_intervalIntegral S h hu hω t ht)

private lemma uniform_omega_ssmVarAdjointSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    (∀ ε > 0, ∃ δ > 0, ∀ ω' ∈ S.ΩTilde, ‖ω' - ω‖ < δ → ∀ t ∈ Icc 0 S.T,
        ‖ssmVarAdjointSol S h.toRepaired u hu ω' t -
          ssmVarAdjointSol S h.toRepaired u hu ω t‖ < ε) ∧
      Tendsto (fun ω' ↦ sSup ((fun t ↦
        ‖ssmVarAdjointSol S h.toRepaired u hu ω' t -
          ssmVarAdjointSol S h.toRepaired u hu ω t‖) '' Icc 0 S.T))
        (𝓝[S.ΩTilde] ω) (𝓝 0) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  let tr_dA : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ) :=
    fun p ↦ transposeCLM.comp (fderiv ℝ (fun η ↦ S.A p.1 η p.2.2) p.2.1)
  have htr_dA : ContinuousOn tr_dA (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U) :=
    (ContinuousLinearMap.compL ℝ (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin n) (Fin n) ℝ) (Matrix (Fin n) (Fin n) ℝ)
      transposeCLM).continuous.comp_continuousOn h.continuous_domega_A
  obtain ⟨δ_b, hδ_b_pos, hδ_b_sub, C_dA, hC_dA_pos, hbound_dA⟩ :=
    exists_ball_bound_on_Icc_U h.toRepaired htr_dA hω
  obtain ⟨M_p, hM_p⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmAdjointSol S h.toRepaired hu hω)
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmVarAdjointSol S h.toRepaired hu hω)
  let M_p' := max M_p 0
  let M_w' := max M_w 0
  let sp : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    sSup ((fun t ↦ ‖ssmAdjointSol S h.toRepaired u hu ω' t -
      ssmAdjointSol S h.toRepaired u hu ω t‖) '' Icc 0 S.T)
  let sz : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    sSup ((fun t ↦ ‖ssmVarForwardSol S h.toRepaired u hu ω' t -
      ssmVarForwardSol S h.toRepaired u hu ω t‖) '' Icc 0 S.T)
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    (M_w' * (∫ s in (0 : ℝ)..S.T, ‖S.A s ω' (u s) - S.A s ω (u s)‖) +
      S.T * C_dA * sp ω' +
      M_p' * (∫ s in (0 : ℝ)..S.T, ‖tr_dA (s, ω', u s) - tr_dA (s, ω, u s)‖) +
      2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * sz ω' + ‖fderiv ℝ S.FTarget ω' - fderiv ℝ S.FTarget ω‖)) *
      Real.exp (S.T * M_A)
  have hA_t := tendsto_integral_norm_diff_of_continuousOn h.toRepaired h.continuous_A hu'.1 hu'.2 hω
  have hsp_t := tendsto_ssmAdjointSol_uniform_omega S h.toRepaired hu hω
  have hdA_t := tendsto_integral_norm_diff_of_continuousOn h.toRepaired htr_dA hu'.1 hu'.2 hω
  have hsz_t := (uniform_omega_ssmVarForwardSol S h hu hω).2
  have hdF_t : Tendsto (fun ω' ↦ ‖fderiv ℝ S.FTarget ω' - fderiv ℝ S.FTarget ω‖)
      (𝓝[S.ΩTilde] ω) (𝓝 0) := by
    have hc : ContinuousWithinAt
        (fun ω' ↦ ‖fderiv ℝ S.FTarget ω' - fderiv ℝ S.FTarget ω‖) S.ΩTilde ω :=
      ((h.contDiff_F.continuousOn_fderiv_of_isOpen h.isOpen_tilde le_rfl ω hω).sub
        (continuousWithinAt_const (b := fderiv ℝ S.FTarget ω))).norm
    simpa only [sub_self, norm_zero] using hc.tendsto
  have hR : Tendsto R (𝓝[S.ΩTilde] ω) (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      ((((hA_t.const_mul M_w').add (hsp_t.const_mul (S.T * C_dA))).add
        (hdA_t.const_mul M_p')).add
        (((hsz_t.const_mul ‖S.C‖).add hdF_t).const_mul (2 * S.α * S.T * ‖S.C‖))).mul_const
        (Real.exp (S.T * M_A))
  refine tendsto_uniform_and_sup_of_bound (S := S) hR ?_
  have hmem : Metric.ball ω δ_b ∈ 𝓝[S.ΩTilde] ω :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ω hδ_b_pos)
  filter_upwards [hmem] with ω' hω'_ball t ht
  have hω' : ω' ∈ S.ΩTilde := hδ_b_sub hω'_ball
  have hf_int := (ssmVarAdjointField_caratheodory S h hu hω).integrableOn_comp
    (continuousOn_ssmVarAdjointSol S h.toRepaired hu hω)
  have hgr := norm_sub_le_backward_full (f₂ := fun s _ ↦
      -((matVecLI (S.A s ω (u s))ᵀ).comp (ssmVarAdjointSol S h.toRepaired u hu ω s)) +
        (-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω s)).comp
          (transposeCLM.comp (fderiv ℝ (fun η ↦ S.A s η (u s)) ω))) +
          (2 * S.α) • (matVecLI S.Cᵀ).comp
            ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω s) -
              (evalTargetAt S s).comp (fderiv ℝ S.FTarget ω)))) h.hM_A_pos.le
    (ssmVarAdjointField_caratheodory S h hu hω')
    (continuousOn_ssmVarAdjointSol S h.toRepaired hu hω')
    (continuousOn_ssmVarAdjointSol S h.toRepaired hu hω) hf_int
    (fun r hr ↦ by
      rw [ssmVarAdjointSol_terminal S h.toRepaired hu hω', zero_sub]
      exact ssmVarAdjointSol_eq_sub_intervalIntegral S h hu hω' r hr)
    (fun r hr ↦ by
      rw [ssmVarAdjointSol_terminal S h.toRepaired hu hω, zero_sub]
      exact ssmVarAdjointSol_eq_sub_intervalIntegral S h hu hω r hr) t ht
  rw [ssmVarAdjointSol_terminal S h.toRepaired hu hω',
    ssmVarAdjointSol_terminal S h.toRepaired hu hω, sub_self, norm_zero, zero_add] at hgr
  refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s ω' (u s) - S.A s ω (u s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h.toRepaired h.continuous_A hu'.1 hu'.2 hω hω')
  have hint_dA : IntervalIntegrable (fun s ↦ ‖tr_dA (s, ω', u s) - tr_dA (s, ω, u s)‖)
      volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h.toRepaired htr_dA hu'.1 hu'.2 hω hω')
  have hint_f : IntervalIntegrable (fun s ↦
      ‖(-((matVecLI (S.A s ω' (u s))ᵀ).comp (ssmVarAdjointSol S h.toRepaired u hu ω s)) +
          (-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω' s)).comp (tr_dA (s, ω', u s))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω' s) -
                (evalTargetAt S s).comp (fderiv ℝ S.FTarget ω')))) -
        (-((matVecLI (S.A s ω (u s))ᵀ).comp (ssmVarAdjointSol S h.toRepaired u hu ω s)) +
          (-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω s)).comp (tr_dA (s, ω, u s))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω s) -
                (evalTargetAt S s).comp (fderiv ℝ S.FTarget ω))))‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmVarAdjointField_caratheodory S h hu hω').integrableOn_comp
        (continuousOn_ssmVarAdjointSol S h.toRepaired hu hω)).sub hf_int).norm)
  let c_sp : ℝ := C_dA * sp ω'
  let c_src : ℝ := 2 * S.α * ‖S.C‖ *
    (‖S.C‖ * sz ω' + ‖fderiv ℝ S.FTarget ω' - fderiv ℝ S.FTarget ω‖)
  have hmono := intervalIntegral.integral_mono_on S.hT.le hint_f
    ((((hint_A.const_mul M_w').add (intervalIntegrable_const (c := c_sp))).add
      (hint_dA.const_mul M_p')).add (intervalIntegrable_const (c := c_src))) fun s hs ↦ by
      have heq : (-((matVecLI (S.A s ω' (u s))ᵀ).comp
              (ssmVarAdjointSol S h.toRepaired u hu ω s)) +
            (-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω' s)).comp
                (tr_dA (s, ω', u s))) +
              (2 * S.α) • (matVecLI S.Cᵀ).comp
                ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω' s) -
                  (evalTargetAt S s).comp (fderiv ℝ S.FTarget ω')))) -
          (-((matVecLI (S.A s ω (u s))ᵀ).comp (ssmVarAdjointSol S h.toRepaired u hu ω s)) +
            (-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω s)).comp
                (tr_dA (s, ω, u s))) +
              (2 * S.α) • (matVecLI S.Cᵀ).comp
                ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω s) -
                  (evalTargetAt S s).comp (fderiv ℝ S.FTarget ω)))) =
          -(matVecLI (S.A s ω' (u s) - S.A s ω (u s))ᵀ).comp
              (ssmVarAdjointSol S h.toRepaired u hu ω s) +
            -((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω' s)).comp
                (tr_dA (s, ω', u s)) -
              (matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω s)).comp
                (tr_dA (s, ω, u s))) +
            (2 * S.α) • (matVecLI S.Cᵀ).comp
              ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω' s -
                  ssmVarForwardSol S h.toRepaired u hu ω s) -
                (evalTargetAt S s).comp (fderiv ℝ S.FTarget ω' - fderiv ℝ S.FTarget ω)) := by
        ext h_dir
        simp only [add_apply, neg_apply, smul_apply, sub_apply,
          ContinuousLinearMap.comp_apply, matVecLI_apply, Matrix.transpose_sub, map_sub, smul_sub]
        abel_nf
      rw [heq]
      have h1 : ‖-(matVecLI (S.A s ω' (u s) - S.A s ω (u s))ᵀ).comp
            (ssmVarAdjointSol S h.toRepaired u hu ω s)‖ ≤
          M_w' * ‖S.A s ω' (u s) - S.A s ω (u s)‖ := by
        rw [norm_neg]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [matVecLI.norm_map, norm_transpose_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_w s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : ‖-((matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω' s)).comp
              (tr_dA (s, ω', u s)) -
            (matVecApplyCLM (ssmAdjointSol S h.toRepaired u hu ω s)).comp
              (tr_dA (s, ω, u s)))‖ ≤
          c_sp + M_p' * ‖tr_dA (s, ω', u s) - tr_dA (s, ω, u s)‖ := by
        rw [norm_neg]; refine norm_matVecApplyCLM_comp_sub_le.trans (add_le_add ?_ ?_)
        · rw [mul_comm]
          exact mul_le_mul (hbound_dA s hs ω' hω'_ball (u s) (hu'.2 s hs))
            (norm_sub_le_sSup_Icc (continuousOn_ssmAdjointSol S h.toRepaired hu hω')
              (continuousOn_ssmAdjointSol S h.toRepaired hu hω) hs)
            (norm_nonneg _) hC_dA_pos.le
        · exact mul_le_mul_of_nonneg_right ((hM_p s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h3 : ‖(2 * S.α) • (matVecLI S.Cᵀ).comp
            ((matVecLI S.C).comp (ssmVarForwardSol S h.toRepaired u hu ω' s -
                ssmVarForwardSol S h.toRepaired u hu ω s) -
              (evalTargetAt S s).comp (fderiv ℝ S.FTarget ω' - fderiv ℝ S.FTarget ω))‖ ≤
          c_src := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [S.hα])]
        dsimp only [c_src]
        rw [mul_assoc (2 * S.α)]
        refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
          (by linarith [S.hα])
        rw [matVecLI.norm_map, norm_transpose_eq]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
          (norm_nonneg _)
        · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [matVecLI.norm_map]
          exact mul_le_mul_of_nonneg_left
            (norm_sub_le_sSup_Icc (continuousOn_ssmVarForwardSol S h.toRepaired hu hω')
              (continuousOn_ssmVarForwardSol S h.toRepaired hu hω) hs) (norm_nonneg _)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_left (norm_nonneg _) (norm_evalTargetAt_le S s))
      exact ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by ring)
  rw [intervalIntegral.integral_add
      (((hint_A.const_mul M_w').add (intervalIntegrable_const (c := c_sp))).add
        (hint_dA.const_mul M_p')) (intervalIntegrable_const (c := c_src)),
    intervalIntegral.integral_add
      ((hint_A.const_mul M_w').add (intervalIntegrable_const (c := c_sp)))
      (hint_dA.const_mul M_p'),
    intervalIntegral.integral_add (hint_A.const_mul M_w') (intervalIntegrable_const (c := c_sp)),
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  dsimp [R, c_sp, c_src] at hmono ⊢
  have h_assoc1 : S.T * (C_dA * sp ω') = S.T * C_dA * sp ω' := by ring
  have h_assoc2 : S.T * (2 * S.α * ‖S.C‖ * (‖S.C‖ * sz ω' +
      ‖fderiv ℝ S.FTarget ω' - fderiv ℝ S.FTarget ω‖)) =
    2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * sz ω' +
      ‖fderiv ℝ S.FTarget ω' - fderiv ℝ S.FTarget ω‖) := by ring
  linarith

/-- Joint continuity of `(t, ω) ↦ ssmVarAdjointSol S h.toRepaired u hu ω t` on
`[0, T] × S.ΩTilde` under `SSMMainAssumption`. -/
theorem continuousOn_ssmVarAdjointSol_prod (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmVarAdjointSol S h.toRepaired u hu p.2 p.1) (Icc 0 S.T ×ˢ S.ΩTilde) :=
  continuousOn_prod_of_uniform_omega
    (fun _ hω ↦ continuousOn_ssmVarAdjointSol S h.toRepaired hu hω)
    (fun _ hω ↦ (uniform_omega_ssmVarAdjointSol S h hu hω).1)

/-- When `u` is continuous on `[0, T]`, under literal `SSMMainAssumption` the adjoint trajectory
`(t, ω) ↦ ssmAdjointSol ... ω t` is jointly $C^1$ on `[0, T] × S.ΩTilde`. -/
theorem contDiffOn_ssmAdjointSol (h : SSMMainAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) :
    ContDiffOn ℝ 1 (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmAdjointSol S h.toRepaired u (isAdmissibleControl_of_continuousOn hu_cont hu_U) q.2 q.1)
      (Icc 0 S.T ×ˢ S.ΩTilde) := by
  let hu := isAdmissibleControl_of_continuousOn hu_cont hu_U
  have hu_prod : ContinuousOn (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      (q.1, q.2, u q.1)) (Icc 0 S.T ×ˢ S.ΩTilde) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk
      (hu_cont.comp continuousOn_fst fun _ hq ↦ hq.1))
  have hmaps : MapsTo (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      (q.1, q.2, u q.1)) (Icc 0 S.T ×ˢ S.ΩTilde) (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U) :=
    fun q hq ↦ ⟨hq.1, hq.2, hu_U q.1 hq.1⟩
  have hcont_t_raw := (continuous_matVec.comp_continuousOn
      ((transposeCLM.continuous.comp_continuousOn (h.continuous_A.comp hu_prod hmaps)).prodMk
        (continuousOn_ssmAdjointSol_prod S h.toRepaired hu))).neg.add
      ((continuousOn_const (c := (2 * S.α : ℝ))).smul (continuous_matVec.comp_continuousOn
        ((continuousOn_const (c := S.Cᵀ)).prodMk
          ((continuous_matVec.comp_continuousOn ((continuousOn_const (c := S.C)).prodMk
            (continuousOn_ssmForwardSol_prod S h.toRepaired hu))).sub
            (continuousOn_ssmTargetAt_prod h.toRepaired)))))
  have hcont_t : ContinuousOn (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      -matVec (S.A q.1 q.2 (u q.1))ᵀ (ssmAdjointSol S h.toRepaired u hu q.2 q.1) +
        (2 * S.α) • matVec S.Cᵀ (matVec S.C (ssmForwardSol S h.toRepaired u hu q.2 q.1) -
          ssmTargetAt S q.2 q.1)) (Icc 0 S.T ×ˢ S.ΩTilde) :=
    hcont_t_raw.congr fun q _ ↦ by
      simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply', Pi.sub_apply,
        transposeCLM_apply]
  exact contDiffOn_one_prod_Icc_of_partial S.hT h.isOpen_tilde
    (fun t ht ω hω ↦ hasDerivWithinAt_ssmAdjointSol S h.toRepaired hu_cont hu_U hω t ht)
    (fun t ht ω hω ↦ hasFDerivAt_omega_ssmAdjointSol S h.toRepaired hu hω ht)
    hcont_t (continuousOn_ssmVarAdjointSol_prod S h hu)

end BackwardVariational

end Papers.arxiv_2603_13587
