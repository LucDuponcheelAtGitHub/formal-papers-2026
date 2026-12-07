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

public import Papers.arxiv_2603_13587.VariationalHelpers

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward Variational Regularity and $C^1$ Dependence in $\omega$ (Lemma 4.1 Part (2))

Uniform continuity in $\omega$, the forward first-order variational ODE Eq. (4.1),
Fr\'echet differentiability in $\omega$, and joint $C^1([0, T] \times \tilde{\Omega}; \mathbb{R}^n)$
regularity of the forward state trajectory $x(t, \omega)$ for problem $(\mathbf{PS})$, proved under
standard Lean axioms.

## Main declarations

* `tendsto_ssmForwardSol_uniform_omega`, `continuousOn_ssmForwardSol_prod`: uniform continuity in
  $\omega$ and joint continuity of $x(t, \omega)$.
* `ssmVarForwardField_caratheodory`, `ssmVarForwardSol`, `hasDerivWithinAt_ssmVarForwardSol`,
  `hasFDerivAt_omega_ssmForwardSol`, `continuousOn_ssmVarForwardSol_prod`,
  `contDiffOn_ssmForwardSol`: forward variational ODE Eq. (4.1) and $C^1$ regularity.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):
Lemma 4.1 Part (2), Eq. (4.1), Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section ForwardVariational

variable {n m d d' : ℕ} (S : SSMProblem n m d d') {M_out M_A M_B : ℝ}

private lemma uniform_omega_ssmForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    (∀ ε > 0, ∃ δ > 0, ∀ ω' ∈ S.ΩTilde, ‖ω' - ω‖ < δ → ∀ t ∈ Icc 0 S.T,
        ‖ssmForwardSol S h u hu ω' t - ssmForwardSol S h u hu ω t‖ < ε) ∧
      Tendsto (fun ω' ↦ sSup ((fun t ↦
        ‖ssmForwardSol S h u hu ω' t - ssmForwardSol S h u hu ω t‖) '' Icc 0 S.T))
        (𝓝[S.ΩTilde] ω) (𝓝 0) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  let M_x := (‖S.x₀ ω‖ + S.T * M_B) * Real.exp (S.T * M_A)
  have hMx : ∀ s ∈ Icc 0 S.T, ‖ssmForwardSol S h u hu ω s‖ ≤ M_x :=
    norm_ssmForwardSol_le_tilde S h hu hω
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    (‖S.x₀ ω' - S.x₀ ω‖ +
      (∫ s in (0 : ℝ)..S.T, ‖S.B s ω' (u s) - S.B s ω (u s)‖) +
      M_x * ∫ s in (0 : ℝ)..S.T, ‖S.A s ω' (u s) - S.A s ω (u s)‖) *
        Real.exp (S.T * M_A)
  have hx0_cont : ContinuousWithinAt (fun ω' ↦ ‖S.x₀ ω' - S.x₀ ω‖) S.ΩTilde ω :=
    ((h.contDiff_x0.continuousOn ω hω).sub continuousWithinAt_const).norm
  have hx0_t : Tendsto (fun ω' ↦ ‖S.x₀ ω' - S.x₀ ω‖) (𝓝[S.ΩTilde] ω) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using hx0_cont.tendsto
  have hB_t := tendsto_integral_norm_diff_of_continuousOn h h.continuous_B hu'.1 hu'.2 hω
  have hA_t := tendsto_integral_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω
  have hR : Tendsto R (𝓝[S.ΩTilde] ω) (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      ((hx0_t.add hB_t).add (hA_t.const_mul M_x)).mul_const (Real.exp (S.T * M_A))
  refine tendsto_uniform_and_sup_of_bound (S := S) hR ?_
  filter_upwards [self_mem_nhdsWithin] with ω' hω' t ht
  have hf_int : IntegrableOn (fun s ↦ matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) +
      S.B s ω (u s)) (Icc 0 S.T) :=
    (ssmForwardField_caratheodory S h hu hω).integrableOn_comp
      (continuousOn_ssmForwardSol S h hu hω)
  have hgr := norm_sub_le_forward_full (f₂ := fun s _ ↦
      matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω (u s)) h.hM_A_pos.le
    (ssmForwardField_caratheodory S h hu hω') (continuousOn_ssmForwardSol S h hu hω')
    (continuousOn_ssmForwardSol S h hu hω) hf_int
    (fun r hr ↦ by
      rw [ssmForwardSol_initial S h hu hω']
      exact ssmForwardSol_eq_add_intervalIntegral S h hu hω' r hr)
    (fun r hr ↦ by
      rw [ssmForwardSol_initial S h hu hω]
      exact ssmForwardSol_eq_add_intervalIntegral S h hu hω r hr) t ht
  rw [ssmForwardSol_initial S h hu hω', ssmForwardSol_initial S h hu hω] at hgr
  refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s ω' (u s) - S.A s ω (u s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω hω')
  have hint_B : IntervalIntegrable (fun s ↦ ‖S.B s ω' (u s) - S.B s ω (u s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_B hu'.1 hu'.2 hω hω')
  have hint_f : IntervalIntegrable (fun s ↦
      ‖(matVec (S.A s ω' (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω' (u s)) -
        (matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω (u s))‖)
      volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmForwardField_caratheodory S h hu hω').integrableOn_comp
        (continuousOn_ssmForwardSol S h hu hω)).sub hf_int).norm)
  have hmono := intervalIntegral.integral_mono_on S.hT.le hint_f (hint_B.add (hint_A.const_mul M_x))
    fun s hs ↦ by
      have heq : (matVec (S.A s ω' (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω' (u s)) -
          (matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω (u s)) =
          (S.B s ω' (u s) - S.B s ω (u s)) +
            matVec (S.A s ω' (u s) - S.A s ω (u s)) (ssmForwardSol S h u hu ω s) := by
        rw [matVec_sub_left]; abel
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_matVec_le _ _).trans ?_))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hMx s hs) (norm_nonneg _)
  rw [intervalIntegral.integral_add hint_B (hint_A.const_mul M_x),
    intervalIntegral.integral_const_mul] at hmono
  linarith

/-- Uniform-in-$t$ continuity of `ssmForwardSol S h u hu · t` in $\omega \in \tilde{\Omega}$. -/
theorem tendsto_ssmForwardSol_uniform_omega (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    Tendsto (fun ω' ↦ sSup ((fun t ↦
      ‖ssmForwardSol S h u hu ω' t - ssmForwardSol S h u hu ω t‖) '' Icc 0 S.T))
      (𝓝[S.ΩTilde] ω) (𝓝 0) :=
  (uniform_omega_ssmForwardSol S h hu hω).2

/-- Joint continuity of `(t, ω) ↦ ssmForwardSol S h u hu ω t` on `[0, T] × S.ΩTilde`. -/
theorem continuousOn_ssmForwardSol_prod (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmForwardSol S h u hu p.2 p.1) (Icc 0 S.T ×ˢ S.ΩTilde) :=
  continuousOn_prod_of_uniform_omega
    (fun _ hω ↦ continuousOn_ssmForwardSol S h hu hω)
    (fun _ hω ↦ (uniform_omega_ssmForwardSol S h hu hω).1)

private lemma ssmVarForwardDirField_caratheodory (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t (z : EuclideanSpace ℝ (Fin n)) ↦
        matVec (S.A t ω (u t)) z +
          (matVec (fderiv ℝ (fun η ↦ S.A t η (u t)) ω h_dir) (ssmForwardSol S h u hu ω t) +
            fderiv ℝ (fun η ↦ S.B t η (u t)) ω h_dir))
      0 S.T (fun _ ↦ M_A) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  obtain ⟨M_dB, hM_dB⟩ := (isCompact_Icc.prod h.isCompact_U).exists_bound_of_continuousOn
    (continuousOn_slice_Icc_U (h.continuous_domega_apply_B h_dir) hω)
  have hg₁ := integrableOn_matVec_fderiv_apply h (continuousOn_ssmForwardSol S h hu hω)
    (h.continuous_domega_apply_A h_dir) hu'.1 hu'.2 hω
  have hg₂ := integrableOn_domRestrict_of_bound
    (continuousOn_slice_Icc_U (h.continuous_domega_apply_B h_dir) hω) hu'.1 hu'.2
    fun t ht ↦ hM_dB (t, u t) ⟨ht, hu'.2 t ht⟩
  simpa only [matVecLI_apply, Pi.add_apply] using
    isCaratheodoryLipschitzOn_linear_bound S.hT.le h.hM_A_pos.le
    (matVecLI.continuous.comp_aestronglyMeasurable
      (aesm_domRestrict (continuousOn_slice_Icc_U h.continuous_A hω) hu'.1 hu'.2))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [matVecLI.norm_map]; exact h.bound_A t ht ω hω (u t) (hu'.2 t ht))
    (hg₁.add hg₂)

private noncomputable def ssmVarForwardDirSol (h : SSMRepairedAssumption S M_out M_A M_B)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControl S.toEnsembleProblem u)
    (ω h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  @dite _ (ω ∈ S.ΩTilde) (Classical.propDecidable _)
    (fun hω ↦ (ssmVarForwardDirField_caratheodory S h hu hω h_dir).forwardSol
      (fderiv ℝ S.x₀ ω h_dir) t)
    (fun _ ↦ 0)

private lemma ssmVarForwardDirSol_eq_forwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ssmVarForwardDirSol S h u hu ω h_dir =
      (ssmVarForwardDirField_caratheodory S h hu hω h_dir).forwardSol (fderiv ℝ S.x₀ ω h_dir) := by
  ext t; dsimp only [ssmVarForwardDirSol]; rw [dite_eq_left hω]

private lemma ssmVarForwardDirSol_add (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    (h₁ h₂ : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ∀ t ∈ Icc 0 S.T,
      ssmVarForwardDirSol S h u hu ω h₁ t + ssmVarForwardDirSol S h u hu ω h₂ t =
        ssmVarForwardDirSol S h u hu ω (h₁ + h₂) t := by
  have hf₁ := ssmVarForwardDirField_caratheodory S h hu hω h₁
  have hf₂ := ssmVarForwardDirField_caratheodory S h hu hω h₂
  have hf₁₂ := ssmVarForwardDirField_caratheodory S h hu hω (h₁ + h₂)
  have hc₁ : ContinuousOn (ssmVarForwardDirSol S h u hu ω h₁) (Icc 0 S.T) :=
    (ssmVarForwardDirSol_eq_forwardSol S h hu hω h₁).symm ▸ hf₁.continuousOn_forwardSol _
  have hc₂ : ContinuousOn (ssmVarForwardDirSol S h u hu ω h₂) (Icc 0 S.T) :=
    (ssmVarForwardDirSol_eq_forwardSol S h hu hω h₂).symm ▸ hf₂.continuousOn_forwardSol _
  have hint₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    (hf₁.integrableOn_comp hc₁)
  have hint₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    (hf₂.integrableOn_comp hc₂)
  rw [ssmVarForwardDirSol_eq_forwardSol S h hu hω (h₁ + h₂)]
  refine hf₁₂.eqOn_forwardSol_of_eq_add_intervalIntegral (hc₁.add hc₂) fun t ht ↦ ?_
  have hs₁ := (ssmVarForwardDirSol_eq_forwardSol S h hu hω h₁) ▸
    hf₁.forwardSol_eq_add_intervalIntegral (fderiv ℝ S.x₀ ω h₁) t ht
  have hs₂ := (ssmVarForwardDirSol_eq_forwardSol S h hu hω h₂) ▸
    hf₂.forwardSol_eq_add_intervalIntegral (fderiv ℝ S.x₀ ω h₂) t ht
  have hsub := uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ ht)
  rw [hs₁, hs₂, map_add, add_add_add_comm,
    ← intervalIntegral.integral_add (hint₁.mono_set hsub) (hint₂.mono_set hsub)]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [map_add, matVec_add_left, matVec_add_right]
  abel

private lemma ssmVarForwardDirSol_smul (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    (c : ℝ) (h₁ : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ∀ t ∈ Icc 0 S.T,
      c • ssmVarForwardDirSol S h u hu ω h₁ t =
        ssmVarForwardDirSol S h u hu ω (c • h₁) t := by
  have hf₁ := ssmVarForwardDirField_caratheodory S h hu hω h₁
  have hf_c := ssmVarForwardDirField_caratheodory S h hu hω (c • h₁)
  have hc₁ : ContinuousOn (ssmVarForwardDirSol S h u hu ω h₁) (Icc 0 S.T) :=
    (ssmVarForwardDirSol_eq_forwardSol S h hu hω h₁).symm ▸ hf₁.continuousOn_forwardSol _
  rw [ssmVarForwardDirSol_eq_forwardSol S h hu hω (c • h₁)]
  refine hf_c.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((continuousOn_const (c := c)).smul hc₁) fun t ht ↦ ?_
  have hs₁ := (ssmVarForwardDirSol_eq_forwardSol S h hu hω h₁) ▸
    hf₁.forwardSol_eq_add_intervalIntegral (fderiv ℝ S.x₀ ω h₁) t ht
  rw [hs₁, map_smul, smul_add, ← intervalIntegral.integral_smul]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [map_smul, matVec_smul_left, matVec_smul_right, smul_add]

private lemma norm_ssmVarForwardDirSol_le_of_bounds (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {M_dx0 M_x C_dA C_dB : ℝ}
    (hdx0 : ‖fderiv ℝ S.x₀ ω‖ ≤ M_dx0)
    (hx : ∀ s ∈ Icc 0 S.T, ‖ssmForwardSol S h u hu ω s‖ ≤ M_x)
    (hMx : 0 ≤ M_x)
    (hdA : ∀ s ∈ Icc 0 S.T, ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖ ≤ C_dA)
    (hdB : ∀ s ∈ Icc 0 S.T, ‖fderiv ℝ (fun η ↦ S.B s η (u s)) ω‖ ≤ C_dB)
    (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ∀ t ∈ Icc 0 S.T, ‖ssmVarForwardDirSol S h u hu ω h_dir t‖ ≤
      (M_dx0 + S.T * (M_x * C_dA + C_dB)) * Real.exp (S.T * M_A) * ‖h_dir‖ := by
  have hf := ssmVarForwardDirField_caratheodory S h hu hω h_dir
  have hc : ContinuousOn (ssmVarForwardDirSol S h u hu ω h_dir) (Icc 0 S.T) :=
    (ssmVarForwardDirSol_eq_forwardSol S h hu hω h_dir).symm ▸ hf.continuousOn_forwardSol _
  have hgr := norm_le_of_forward_gronwall S.hT.le h.hM_A_pos.le hf hc
    (fun r hr ↦ by
      rw [ssmVarForwardDirSol_eq_forwardSol S h hu hω h_dir] at hc ⊢
      rw [ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]
      exact hf.forwardSol_eq_add_intervalIntegral _ r hr)
    (K := (M_x * C_dA + C_dB) * ‖h_dir‖)
    (fun s hs ↦ by
      rw [matVec_zero_right, zero_add]
      have h1 : ‖matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)
          (ssmForwardSol S h u hu ω s)‖ ≤ M_x * C_dA * ‖h_dir‖ := by
        refine (norm_matVec_le _ _).trans ?_
        rw [mul_comm]
        exact (mul_le_mul (hx s hs) ((ContinuousLinearMap.le_opNorm _ h_dir).trans
          (mul_le_mul_of_nonneg_right (hdA s hs) (norm_nonneg _)))
          (norm_nonneg _) hMx).trans_eq (by ring)
      have h2 : ‖fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir‖ ≤ C_dB * ‖h_dir‖ :=
        (ContinuousLinearMap.le_opNorm _ h_dir).trans
          (mul_le_mul_of_nonneg_right (hdB s hs) (norm_nonneg _))
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring))
  intro t ht
  have hinit : ssmVarForwardDirSol S h u hu ω h_dir 0 = fderiv ℝ S.x₀ ω h_dir := by
    rw [ssmVarForwardDirSol_eq_forwardSol S h hu hω h_dir,
      ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]
  have hgr_t := hgr t ht
  rw [hinit] at hgr_t
  have hdx0_h : ‖fderiv ℝ S.x₀ ω h_dir‖ ≤ M_dx0 * ‖h_dir‖ :=
    (ContinuousLinearMap.le_opNorm _ h_dir).trans
      (mul_le_mul_of_nonneg_right hdx0 (norm_nonneg _))
  have hsum : ‖fderiv ℝ S.x₀ ω h_dir‖ + S.T * ((M_x * C_dA + C_dB) * ‖h_dir‖) ≤
      (M_dx0 + S.T * (M_x * C_dA + C_dB)) * ‖h_dir‖ := by
    nlinarith [norm_nonneg h_dir]
  exact hgr_t.trans ((mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg _)).trans_eq (by ring))

private lemma exists_bound_ssmVarForwardDirSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ∃ C_ω ≥ 0, ∀ t ∈ Icc 0 S.T,
      ∀ h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)),
        ‖ssmVarForwardDirSol S h u hu ω h_dir t‖ ≤ C_ω * ‖h_dir‖ := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmForwardSol S h hu hω)
  obtain ⟨δA, hδA_pos, _, C_dA, hC_dA, hbdA⟩ := h.locally_bdd_domega_A ω hω
  obtain ⟨δB, hδB_pos, _, C_dB, hC_dB, hbdB⟩ := h.locally_bdd_domega_B ω hω
  let M_x' := max M_x 0
  let C_ω := (‖fderiv ℝ S.x₀ ω‖ + S.T * (M_x' * C_dA + C_dB)) * Real.exp (S.T * M_A)
  have hC_ω : 0 ≤ C_ω := by
    have := S.hT.le; have := le_max_right M_x 0; positivity
  refine ⟨C_ω, hC_ω, fun t ht h_dir ↦ norm_ssmVarForwardDirSol_le_of_bounds S h hu hω
    le_rfl (fun s hs ↦ (hM_x s hs).trans (le_max_left _ _)) (le_max_right _ _)
    (fun s hs ↦ hbdA s hs ω (Metric.mem_ball_self hδA_pos) (u s) (hu'.2 s hs))
    (fun s hs ↦ hbdB s hs ω (Metric.mem_ball_self hδB_pos) (u s) (hu'.2 s hs)) h_dir t ht⟩

/-- Unique Carath\'eodory solution `z(·, ω)` of the forward first-order variational ODE
Eq. (4.1) on `[0, T]` with initial value `∂_ω x₀(ω)` (extended by `0` off
`S.ΩTilde`). Assembled directionally so it applies to point-evaluation models satisfying
`SSMRepairedAssumption`. -/
noncomputable def ssmVarForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : IsAdmissibleControl S.toEnsembleProblem u)
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  @dite _ (ω ∈ S.ΩTilde) (Classical.propDecidable _)
    (fun hω ↦
      let t' : ℝ := Set.projIcc 0 S.T S.hT.le t
      let ht' : t' ∈ Icc 0 S.T := (Set.projIcc 0 S.T S.hT.le t).prop
      LinearMap.mkContinuous
        { toFun := fun h_dir ↦ ssmVarForwardDirSol S h u hu ω h_dir t'
          map_add' := fun h₁ h₂ ↦ (ssmVarForwardDirSol_add S h hu hω h₁ h₂ t' ht').symm
          map_smul' := fun c h₁ ↦ (ssmVarForwardDirSol_smul S h hu hω c h₁ t' ht').symm }
        (Classical.choose (exists_bound_ssmVarForwardDirSol S h hu hω))
        (fun h_dir ↦ (Classical.choose_spec
          (exists_bound_ssmVarForwardDirSol S h hu hω)).2 t' ht' h_dir))
    (fun _ ↦ 0)

private lemma ssmVarForwardSol_apply (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ssmVarForwardSol S h u hu ω t h_dir = ssmVarForwardDirSol S h u hu ω h_dir t := by
  dsimp only [ssmVarForwardSol]
  rw [dite_eq_left hω]
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Set.projIcc_of_mem S.hT.le ht]

/-- Initial value `ssmVarForwardSol S h u hu ω 0 = ∂_ω x₀(ω)` for `ω ∈ S.ΩTilde`. -/
@[simp]
theorem ssmVarForwardSol_initial (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ssmVarForwardSol S h u hu ω 0 = fderiv ℝ S.x₀ ω := by
  refine ContinuousLinearMap.ext fun h_dir ↦ ?_
  rw [ssmVarForwardSol_apply S h hu hω (left_mem_Icc.mpr S.hT.le) h_dir,
    ssmVarForwardDirSol_eq_forwardSol S h hu hω h_dir,
    ODE.IsCaratheodoryLipschitzOn.forwardSol_initial]

private lemma ssmVarForwardSol_apply_eq_add_intervalIntegral
    (h : SSMRepairedAssumption S M_out M_A M_B) {u} (hu : IsAdmissibleControl S.toEnsembleProblem u)
    {ω} (hω : ω ∈ S.ΩTilde) (h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ∀ t ∈ Icc 0 S.T, ssmVarForwardSol S h u hu ω t h_dir =
      fderiv ℝ S.x₀ ω h_dir + ∫ s in (0 : ℝ)..t,
        (matVec (S.A s ω (u s)) (ssmVarForwardSol S h u hu ω s h_dir) +
          (matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s) +
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir)) := by
  intro t ht
  rw [ssmVarForwardSol_apply S h hu hω ht h_dir]
  have heq :=
    (ssmVarForwardDirField_caratheodory S h hu hω h_dir).forwardSol_eq_add_intervalIntegral
      (fderiv ℝ S.x₀ ω h_dir) t ht
  rw [← ssmVarForwardDirSol_eq_forwardSol S h hu hω h_dir] at heq
  rw [heq]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_I : s ∈ Icc 0 S.T := uIcc_subset_Icc (left_mem_Icc.mpr S.hT.le) ht hs
  rw [ssmVarForwardSol_apply S h hu hω hs_I h_dir]

/-- Control- and point-wise norm bound on `ssmVarForwardSol` from explicit derivative and state
bounds on `[0, T]`. -/
theorem norm_ssmVarForwardSol_le_of_bounds (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {M_dx0 M_x C_dA C_dB : ℝ}
    (hdx0 : ‖fderiv ℝ S.x₀ ω‖ ≤ M_dx0)
    (hx : ∀ s ∈ Icc 0 S.T, ‖ssmForwardSol S h u hu ω s‖ ≤ M_x)
    (hMx : 0 ≤ M_x)
    (hdA : ∀ s ∈ Icc 0 S.T, ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖ ≤ C_dA)
    (hdB : ∀ s ∈ Icc 0 S.T, ‖fderiv ℝ (fun η ↦ S.B s η (u s)) ω‖ ≤ C_dB) :
    ∀ t ∈ Icc 0 S.T, ‖ssmVarForwardSol S h u hu ω t‖ ≤
      (M_dx0 + S.T * (M_x * C_dA + C_dB)) * Real.exp (S.T * M_A) := by
  intro t ht
  have hMdx0_nn : 0 ≤ M_dx0 := (norm_nonneg _).trans hdx0
  obtain ⟨u₀, hu₀⟩ := h.nonempty_U
  have hCdA_nn : 0 ≤ C_dA :=
    (norm_nonneg _).trans (hdA 0 (left_mem_Icc.mpr S.hT.le))
  have hCdB_nn : 0 ≤ C_dB :=
    (norm_nonneg _).trans (hdB 0 (left_mem_Icc.mpr S.hT.le))
  have hT_nn := S.hT.le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h_dir ↦ ?_
  rw [ssmVarForwardSol_apply S h hu hω ht h_dir]
  exact norm_ssmVarForwardDirSol_le_of_bounds S h hu hω hdx0 hx hMx hdA hdB h_dir t ht

/-- Continuity in `t ∈ [0, T]` of `ssmVarForwardSol S h u hu ω` (in operator norm). -/
theorem continuousOn_ssmVarForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ContinuousOn (ssmVarForwardSol S h u hu ω) (Icc 0 S.T) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmForwardSol S h hu hω)
  obtain ⟨δA, hδA_pos, _, C_dA, hC_dA, hbdA⟩ := h.locally_bdd_domega_A ω hω
  obtain ⟨δB, hδB_pos, _, C_dB, hC_dB, hbdB⟩ := h.locally_bdd_domega_B ω hω
  let M_x' := max M_x 0
  let M_z := (‖fderiv ℝ S.x₀ ω‖ + S.T * (M_x' * C_dA + C_dB)) * Real.exp (S.T * M_A)
  have hMz : ∀ s ∈ Icc 0 S.T, ‖ssmVarForwardSol S h u hu ω s‖ ≤ M_z :=
    norm_ssmVarForwardSol_le_of_bounds S h hu hω le_rfl
      (fun s hs ↦ (hM_x s hs).trans (le_max_left _ _)) (le_max_right _ _)
      (fun s hs ↦ hbdA s hs ω (Metric.mem_ball_self hδA_pos) (u s) (hu'.2 s hs))
      (fun s hs ↦ hbdB s hs ω (Metric.mem_ball_self hδB_pos) (u s) (hu'.2 s hs))
  let L := M_A * M_z + M_x' * C_dA + C_dB
  have hMz_nn : 0 ≤ M_z :=
    (norm_nonneg _).trans (hMz 0 (left_mem_Icc.mpr S.hT.le))
  have hL_nn : 0 ≤ L := by
    have := h.hM_A_pos.le; have := le_max_right M_x 0; positivity
  have hlip : ∀ s ∈ Icc 0 S.T, ∀ t ∈ Icc 0 S.T,
      ‖ssmVarForwardSol S h u hu ω t - ssmVarForwardSol S h u hu ω s‖ ≤ L * |t - s| := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · rw [norm_sub_rev, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_nn (abs_nonneg _)) fun h_dir ↦ ?_
    have hf := ssmVarForwardDirField_caratheodory S h hu hω h_dir
    have hc : ContinuousOn (ssmVarForwardDirSol S h u hu ω h_dir) (Icc 0 S.T) :=
      (ssmVarForwardDirSol_eq_forwardSol S h hu hω h_dir).symm ▸ hf.continuousOn_forwardSol _
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (hf.integrableOn_comp hc)
    have hsub : (ssmVarForwardSol S h u hu ω t - ssmVarForwardSol S h u hu ω s) h_dir =
        ∫ τ in s..t, (matVec (S.A τ ω (u τ)) (ssmVarForwardDirSol S h u hu ω h_dir τ) +
          (matVec (fderiv ℝ (fun η ↦ S.A τ η (u τ)) ω h_dir) (ssmForwardSol S h u hu ω τ) +
            fderiv ℝ (fun η ↦ S.B τ η (u τ)) ω h_dir)) := by
      rw [sub_apply,
        ssmVarForwardSol_apply S h hu hω ht h_dir,
        ssmVarForwardSol_apply S h hu hω hs h_dir]
      have h1 := (ssmVarForwardDirSol_eq_forwardSol S h hu hω h_dir) ▸
        hf.forwardSol_eq_add_intervalIntegral (fderiv ℝ S.x₀ ω h_dir) t ht
      have h2 := (ssmVarForwardDirSol_eq_forwardSol S h hu hω h_dir) ▸
        hf.forwardSol_eq_add_intervalIntegral (fderiv ℝ S.x₀ ω h_dir) s hs
      rw [h1, h2, add_sub_add_left_eq_sub]
      exact intervalIntegral.integral_interval_sub_left
        (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ ht)))
        (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ hs)))
    rw [hsub, abs_of_nonneg (sub_nonneg.mpr hst)]
    calc ‖∫ τ in s..t, (matVec (S.A τ ω (u τ)) (ssmVarForwardDirSol S h u hu ω h_dir τ) +
            (matVec (fderiv ℝ (fun η ↦ S.A τ η (u τ)) ω h_dir) (ssmForwardSol S h u hu ω τ) +
              fderiv ℝ (fun η ↦ S.B τ η (u τ)) ω h_dir))‖
      _ ≤ ∫ _ in s..t, (L * ‖h_dir‖) := intervalIntegral.norm_integral_le_of_norm_le hst
          (Eventually.of_forall fun τ hτ ↦ by
            have hτ_I : τ ∈ Icc 0 S.T := ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
            have hzτ : ‖ssmVarForwardDirSol S h u hu ω h_dir τ‖ ≤ M_z * ‖h_dir‖ := by
              rw [← ssmVarForwardSol_apply S h hu hω hτ_I h_dir]
              exact ((ssmVarForwardSol S h u hu ω τ).le_opNorm h_dir).trans
                (mul_le_mul_of_nonneg_right (hMz τ hτ_I) (norm_nonneg _))
            have hAτ : ‖matVec (S.A τ ω (u τ)) (ssmVarForwardDirSol S h u hu ω h_dir τ)‖ ≤
                M_A * M_z * ‖h_dir‖ := by
              refine (norm_matVec_le _ _).trans ?_
              calc ‖S.A τ ω (u τ)‖ * ‖ssmVarForwardDirSol S h u hu ω h_dir τ‖
                _ ≤ M_A * (M_z * ‖h_dir‖) := mul_le_mul
                    (h.bound_A τ hτ_I ω hω (u τ) (hu'.2 τ hτ_I)) hzτ (norm_nonneg _) h.hM_A_pos.le
                _ = _ := by ring
            have hdAτ : ‖matVec (fderiv ℝ (fun η ↦ S.A τ η (u τ)) ω h_dir)
                (ssmForwardSol S h u hu ω τ)‖ ≤ M_x' * C_dA * ‖h_dir‖ := by
              refine (norm_matVec_le _ _).trans ?_
              calc ‖fderiv ℝ (fun η ↦ S.A τ η (u τ)) ω h_dir‖ * ‖ssmForwardSol S h u hu ω τ‖
                _ ≤ (C_dA * ‖h_dir‖) * M_x' := mul_le_mul
                    ((ContinuousLinearMap.le_opNorm _ h_dir).trans (mul_le_mul_of_nonneg_right
                      (hbdA τ hτ_I ω (Metric.mem_ball_self hδA_pos) (u τ) (hu'.2 τ hτ_I))
                      (norm_nonneg _)))
                    ((hM_x τ hτ_I).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
                _ = _ := by ring
            have hdBτ : ‖fderiv ℝ (fun η ↦ S.B τ η (u τ)) ω h_dir‖ ≤ C_dB * ‖h_dir‖ :=
              (ContinuousLinearMap.le_opNorm _ h_dir).trans (mul_le_mul_of_nonneg_right
                (hbdB τ hτ_I ω (Metric.mem_ball_self hδB_pos) (u τ) (hu'.2 τ hτ_I))
                (norm_nonneg _))
            exact ((norm_add_le _ _).trans
              (add_le_add hAτ ((norm_add_le _ _).trans (add_le_add hdAτ hdBτ)))).trans_eq
                (by dsimp only [L]; ring))
          intervalIntegrable_const
      _ = L * ‖h_dir‖ * (t - s) := by simp [smul_eq_mul]; ring
      _ = L * (t - s) * ‖h_dir‖ := by ring
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨ε / (L + 1), div_pos hε (by positivity), fun t ht hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have habs : |t - s| < ε / (L + 1) := by simpa only [Real.norm_eq_abs] using hdist
  calc ‖ssmVarForwardSol S h u hu ω t - ssmVarForwardSol S h u hu ω s‖
    _ ≤ L * |t - s| := hlip s hs t ht
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left habs.le hL_nn
    _ < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Uniform-in-`t ∈ [0, T]` Fr\'echet differentiability of `ω' ↦ ssmForwardSol S h u hu ω' t`
at `ω ∈ S.ΩTilde` under `SSMRepairedAssumption`. -/
theorem hasFDerivAt_uniform_ssmForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    (∀ ε > 0, ∃ δ > 0, ∀ h_dir, ‖h_dir‖ < δ → ∀ t ∈ Icc 0 S.T,
      ‖ssmForwardSol S h u hu (ω + h_dir) t - ssmForwardSol S h u hu ω t -
        ssmVarForwardSol S h u hu ω t h_dir‖ ≤ ε * ‖h_dir‖) ∧
      (∀ t ∈ Icc 0 S.T, HasFDerivAt (fun ω' ↦ ssmForwardSol S h u hu ω' t)
        (ssmVarForwardSol S h u hu ω t) ω) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp h.isOpen_tilde ω hω
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmForwardSol S h hu hω)
  obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmVarForwardSol S h hu hω)
  let M_x' := max M_x 0
  let M_z' := max M_z 0
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun h_dir ↦
    (‖S.x₀ (ω + h_dir) - S.x₀ ω - fderiv ℝ S.x₀ ω h_dir‖ / ‖h_dir‖ +
      (∫ s in (0 : ℝ)..S.T, ‖S.B s (ω + h_dir) (u s) - S.B s ω (u s) -
        fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir‖ / ‖h_dir‖) +
      M_x' * (∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
        fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ / ‖h_dir‖) +
      M_z' * ∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖) *
        Real.exp (S.T * M_A)
  have hx0_diff : HasFDerivAt S.x₀ (fderiv ℝ S.x₀ ω) ω :=
    ((h.contDiff_x0.differentiableOn one_ne_zero ω hω).differentiableAt
      (h.isOpen_tilde.mem_nhds hω)).hasFDerivAt
  have hadd_nhds : Tendsto
      (fun h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦ ω + h_dir)
      (𝓝[≠] 0) (𝓝[S.ΩTilde] ω) := by
    rw [nhdsWithin_eq_nhds.mpr (h.isOpen_tilde.mem_nhds hω)]
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := ω)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds
        (a := (0 : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))) (s := ({0}ᶜ : Set _))))
  have hR_x0 := tendsto_fderiv_rem_div hx0_diff
  have hR_B := tendsto_norm_fderiv_diff_div h h.differentiable_omega_B h.continuous_domega_apply_B
    hω (h.locally_bdd_domega_B ω hω) hu'.1 hu'.2 h.continuous_B
  have hR_A := tendsto_norm_fderiv_diff_div h h.differentiable_omega_A h.continuous_domega_apply_A
    hω (h.locally_bdd_domega_A ω hω) hu'.1 hu'.2 h.continuous_A
  have hR_dA := (tendsto_integral_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω).comp
    hadd_nhds
  have hR : Tendsto R (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero, mul_zero, zero_mul] using
      (((hR_x0.add hR_B).add (hR_A.const_mul M_x')).add (hR_dA.const_mul M_z')).mul_const
        (Real.exp (S.T * M_A))
  refine hasFDerivAt_uniform_of_bound (S := S) hr₀ hR fun h_dir hpos hh t ht ↦ ?_
  have hωh : ω + h_dir ∈ S.ΩTilde := hr₀_sub (by
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hh)
  let x₁ := ssmForwardSol S h u hu (ω + h_dir)
  let x₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    ssmForwardSol S h u hu ω s + ssmVarForwardSol S h u hu ω s h_dir
  let f₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s x ↦
    matVec (S.A s (ω + h_dir) (u s)) x + S.B s (ω + h_dir) (u s)
  let f₂ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s _ ↦
    (matVec (S.A s ω (u s)) (ssmForwardSol S h u hu ω s) + S.B s ω (u s)) +
      (matVec (S.A s ω (u s)) (ssmVarForwardSol S h u hu ω s h_dir) +
        (matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s) +
          fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir))
  have hf_int := (ssmForwardField_caratheodory S h hu hω).integrableOn_comp
    (continuousOn_ssmForwardSol S h hu hω)
  have hz_int : IntegrableOn (fun s ↦
      matVec (S.A s ω (u s)) (ssmVarForwardSol S h u hu ω s h_dir) +
        (matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s) +
          fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir)) (Icc 0 S.T) := by
    have hdir_int := (ssmVarForwardDirField_caratheodory S h hu hω h_dir).integrableOn_comp
      ((ssmVarForwardDirSol_eq_forwardSol S h hu hω h_dir).symm ▸
        (ssmVarForwardDirField_caratheodory S h hu hω h_dir).continuousOn_forwardSol _)
    refine hdir_int.congr_fun ?_ measurableSet_Icc
    intro s hs
    dsimp only
    rw [ssmVarForwardSol_apply S h hu hω hs h_dir]
  have hx₂_cont : ContinuousOn x₂ (Icc 0 S.T) :=
    (continuousOn_ssmForwardSol S h hu hω).add
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir).continuous.comp_continuousOn
        (continuousOn_ssmVarForwardSol S h hu hω))
  have h₂ : ∀ r ∈ Icc 0 S.T, x₂ r = x₂ 0 + ∫ s in (0 : ℝ)..r, f₂ s (x₂ s) := fun r hr ↦ by
    have hi₁ := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr hf_int).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ hr))
    have hi₂ := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr hz_int).mono_set
      (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ hr))
    dsimp only [x₂]
    rw [ssmForwardSol_eq_add_intervalIntegral S h hu hω r hr,
      ssmVarForwardSol_apply_eq_add_intervalIntegral S h hu hω h_dir r hr,
      ssmForwardSol_initial S h hu hω, ssmVarForwardSol_initial S h hu hω,
      intervalIntegral.integral_add hi₁ hi₂]
    abel
  have hgr := norm_sub_le_forward_full (f₂ := f₂) h.hM_A_pos.le
    (ssmForwardField_caratheodory S h hu hωh) (continuousOn_ssmForwardSol S h hu hωh)
    hx₂_cont (hf_int.add hz_int)
    (fun r hr ↦ by
      rw [ssmForwardSol_initial S h hu hωh]
      exact ssmForwardSol_eq_add_intervalIntegral S h hu hωh r hr) h₂ t ht
  have hinit : x₁ 0 - x₂ 0 = S.x₀ (ω + h_dir) - S.x₀ ω - fderiv ℝ S.x₀ ω h_dir := by
    dsimp only [x₁, x₂]
    rw [ssmForwardSol_initial S h hu hωh, ssmForwardSol_initial S h hu hω,
      ssmVarForwardSol_initial S h hu hω]
    abel
  rw [hinit] at hgr
  have hint_B : IntervalIntegrable (fun s ↦ ‖S.B s (ω + h_dir) (u s) - S.B s ω (u s) -
      fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir‖ / ‖h_dir‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_fderiv_diff_div h h.continuous_B (h.continuous_domega_apply_B h_dir)
        hu'.1 hu'.2 hω hωh)
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
      fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ / ‖h_dir‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_fderiv_diff_div h h.continuous_A (h.continuous_domega_apply_A h_dir)
        hu'.1 hu'.2 hω hωh)
  have hint_dA : IntervalIntegrable (fun s ↦ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖)
      volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h h.continuous_A hu'.1 hu'.2 hω hωh)
  have hint_f : IntervalIntegrable (fun s ↦ ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmForwardField_caratheodory S h hu hωh).integrableOn_comp hx₂_cont).sub
        (hf_int.add hz_int)).norm)
  have hmono := intervalIntegral.integral_mono_on S.hT.le (hint_f.div_const ‖h_dir‖)
    ((hint_B.add (hint_A.const_mul M_x')).add (hint_dA.const_mul M_z')) fun s hs ↦ by
      have hdiff : f₁ s (x₂ s) - f₂ s (x₂ s) =
          (S.B s (ω + h_dir) (u s) - S.B s ω (u s) - fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir) +
          matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s) +
          matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))
            (ssmVarForwardSol S h u hu ω s h_dir) := by
        dsimp only [f₁, f₂, x₂]
        rw [matVec_add_right, matVec_sub_left, matVec_sub_left, matVec_sub_left]; abel
      rw [hdiff, div_le_iff₀ hpos]
      have h1 : ‖matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
          fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s)‖ ≤
          M_x' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ := by
        refine (norm_matVec_le _ _).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_x s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : ‖matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))
          (ssmVarForwardSol S h u hu ω s h_dir)‖ ≤
          M_z' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖h_dir‖ := by
        refine (norm_matVec_le _ _).trans ?_
        have hzh : ‖ssmVarForwardSol S h u hu ω s h_dir‖ ≤ M_z' * ‖h_dir‖ :=
          ((ssmVarForwardSol S h u hu ω s).le_opNorm h_dir).trans
            (mul_le_mul_of_nonneg_right ((hM_z s hs).trans (le_max_left _ _)) hpos.le)
        calc ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖ssmVarForwardSol S h u hu ω s h_dir‖
          _ ≤ ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * (M_z' * ‖h_dir‖) :=
              mul_le_mul_of_nonneg_left hzh (norm_nonneg _)
          _ = _ := by ring
      have htri : ‖(S.B s (ω + h_dir) (u s) - S.B s ω (u s) -
          fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir) +
          matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir) (ssmForwardSol S h u hu ω s) +
          matVec (S.A s (ω + h_dir) (u s) - S.A s ω (u s))
            (ssmVarForwardSol S h u hu ω s h_dir)‖ ≤
          ‖S.B s (ω + h_dir) (u s) - S.B s ω (u s) -
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir‖ +
          M_x' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ +
          M_z' * ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖ * ‖h_dir‖ :=
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h1)) h2))
      refine htri.trans_eq ?_
      field_simp [hpos.ne']
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hint_B.add (hint_A.const_mul M_x')) (hint_dA.const_mul M_z'),
    intervalIntegral.integral_add hint_B (hint_A.const_mul M_x'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hdiv : ‖x₁ t - x₂ t‖ / ‖h_dir‖ ≤ R h_dir := by
    have h1 := div_le_div_of_nonneg_right hgr hpos.le
    rw [mul_div_right_comm, add_div] at h1
    have h2 : ‖S.x₀ (ω + h_dir) - S.x₀ ω - fderiv ℝ S.x₀ ω h_dir‖ / ‖h_dir‖ +
        (∫ s in (0 : ℝ)..S.T, ‖f₁ s (x₂ s) - f₂ s (x₂ s)‖) / ‖h_dir‖ ≤
        (‖S.x₀ (ω + h_dir) - S.x₀ ω - fderiv ℝ S.x₀ ω h_dir‖ / ‖h_dir‖ +
          (∫ s in (0 : ℝ)..S.T, ‖S.B s (ω + h_dir) (u s) - S.B s ω (u s) -
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir‖ / ‖h_dir‖) +
          M_x' * (∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s) -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir‖ / ‖h_dir‖) +
          M_z' * ∫ s in (0 : ℝ)..S.T, ‖S.A s (ω + h_dir) (u s) - S.A s ω (u s)‖) := by
      linarith [hmono]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))
  simpa only [x₁, x₂, sub_add_eq_sub_sub] using (div_le_iff₀ hpos).mp hdiv

/-- For every admissible control `u`, `ω ∈ S.ΩTilde`, and `t ∈ [0, T]`, `ssmForwardSol` is
Fr\'echet differentiable with respect to `ω` with derivative `ssmVarForwardSol S h u hu ω t`. -/
theorem hasFDerivAt_omega_ssmForwardSol (h : SSMRepairedAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde)
    {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    HasFDerivAt (fun ω' ↦ ssmForwardSol S h u hu ω' t) (ssmVarForwardSol S h u hu ω t) ω :=
  (hasFDerivAt_uniform_ssmForwardSol S h hu hω).2 t ht

/-- Under literal `SSMMainAssumption`, the forward variational ODE vector field in operator norm
is $L^1$-Carath\'eodory-Lipschitz on `[0, T]` with constant weight `M_A`. -/
theorem ssmVarForwardField_caratheodory (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t (z : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ]
          EuclideanSpace ℝ (Fin n)) ↦
        (matVecLI (S.A t ω (u t))).comp z +
          ((matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω t)).comp
            (fderiv ℝ (fun η ↦ S.A t η (u t)) ω) +
            fderiv ℝ (fun η ↦ S.B t η (u t)) ω))
      0 S.T (fun _ ↦ M_A) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  let E_var := C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin n)
  let compOp : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (E_var →L[ℝ] E_var) :=
    ContinuousLinearMap.compL ℝ (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  obtain ⟨M_dB, hM_dB⟩ := (isCompact_Icc.prod h.isCompact_U).exists_bound_of_continuousOn
    (continuousOn_slice_Icc_U h.continuous_domega_B hω)
  have hg₁ := integrableOn_matVecApplyCLM_comp h.toRepaired
    (continuousOn_ssmForwardSol S h.toRepaired hu hω) h.continuous_domega_A hu'.1 hu'.2 hω
  have hg₂ := integrableOn_domRestrict_of_bound
    (continuousOn_slice_Icc_U h.continuous_domega_B hω) hu'.1 hu'.2
    fun t ht ↦ hM_dB (t, u t) ⟨ht, hu'.2 t ht⟩
  change ODE.IsCaratheodoryLipschitzOn
    (fun t z ↦ compOp (matVecLI (S.A t ω (u t))) z +
      ((matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω t)).comp
        (fderiv ℝ (fun η ↦ S.A t η (u t)) ω) +
        fderiv ℝ (fun η ↦ S.B t η (u t)) ω))
    0 S.T (fun _ ↦ M_A)
  exact isCaratheodoryLipschitzOn_linear_bound S.hT.le h.hM_A_pos.le
    ((compOp.continuous.comp matVecLI.continuous).comp_aestronglyMeasurable
      (aesm_domRestrict (continuousOn_slice_Icc_U h.continuous_A hω) hu'.1 hu'.2))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (norm_compL_apply_le _).trans (by
          rw [matVecLI.norm_map]; exact h.bound_A t ht ω hω (u t) (hu'.2 t ht)))
    (hg₁.add hg₂)

/-- On `S.ΩTilde`, under `SSMMainAssumption`, `ssmVarForwardSol` equals the operator-norm
Carath\'eodory `forwardSol` of `ssmVarForwardField_caratheodory` on `[0, T]`. -/
theorem ssmVarForwardSol_eq_forwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    EqOn (ssmVarForwardSol S h.toRepaired u hu ω)
      ((ssmVarForwardField_caratheodory S h hu hω).forwardSol (fderiv ℝ S.x₀ ω)) (Icc 0 S.T) := by
  intro t ht
  refine ContinuousLinearMap.ext fun h_dir ↦ ?_
  let Z := (ssmVarForwardField_caratheodory S h hu hω).forwardSol (fderiv ℝ S.x₀ ω)
  have hZ_cont : ContinuousOn (fun s ↦ Z s h_dir) (Icc 0 S.T) :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h_dir).continuous.comp_continuousOn
      ((ssmVarForwardField_caratheodory S h hu hω).continuousOn_forwardSol (fderiv ℝ S.x₀ ω))
  have hint := ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
    ((ssmVarForwardField_caratheodory S h hu hω).integrableOn_comp
      ((ssmVarForwardField_caratheodory S h hu hω).continuousOn_forwardSol
        (fderiv ℝ S.x₀ ω))))
  have hZ_sol : ∀ r ∈ Icc 0 S.T, Z r h_dir = fderiv ℝ S.x₀ ω h_dir + ∫ s in (0 : ℝ)..r,
      (matVec (S.A s ω (u s)) (Z s h_dir) +
        (matVec (fderiv ℝ (fun η ↦ S.A s η (u s)) ω h_dir)
          (ssmForwardSol S h.toRepaired u hu ω s) +
          fderiv ℝ (fun η ↦ S.B s η (u s)) ω h_dir)) := fun r hr ↦ by
    have heq := congrArg (fun T ↦ T h_dir)
      ((ssmVarForwardField_caratheodory S h hu hω).forwardSol_eq_add_intervalIntegral
        (fderiv ℝ S.x₀ ω) r hr)
    rw [add_apply, ContinuousLinearMap.intervalIntegral_apply
      (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le S.hT.le ▸ hr))) h_dir] at heq
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      matVecLI_apply, matVecApplyCLM_apply] using heq
  rw [ssmVarForwardSol_apply S h.toRepaired hu hω ht h_dir,
    ssmVarForwardDirSol_eq_forwardSol S h.toRepaired hu hω h_dir]
  have hf_dir := ssmVarForwardDirField_caratheodory S h.toRepaired hu hω h_dir
  exact (hf_dir.eqOn_forwardSol_of_eq_add_intervalIntegral hZ_cont hZ_sol ht).symm

/-- Integral characterization of `ssmVarForwardSol` on `[0, T]` under `SSMMainAssumption`. -/
theorem ssmVarForwardSol_eq_add_intervalIntegral (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    ∀ t ∈ Icc 0 S.T, ssmVarForwardSol S h.toRepaired u hu ω t =
      fderiv ℝ S.x₀ ω + ∫ s in (0 : ℝ)..t,
        ((matVecLI (S.A s ω (u s))).comp (ssmVarForwardSol S h.toRepaired u hu ω s) +
          ((matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω s)).comp
            (fderiv ℝ (fun η ↦ S.A s η (u s)) ω) +
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω)) := by
  intro t ht
  rw [ssmVarForwardSol_eq_forwardSol S h hu hω ht,
    (ssmVarForwardField_caratheodory S h hu hω).forwardSol_eq_add_intervalIntegral
      (fderiv ℝ S.x₀ ω) t ht]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_I : s ∈ Icc 0 S.T := uIcc_subset_Icc (left_mem_Icc.mpr S.hT.le) ht hs
  rw [ssmVarForwardSol_eq_forwardSol S h hu hω hs_I]

/-- When `u` is continuous on `[0, T]`, `ssmVarForwardSol` satisfies Eq. (4.1)
everywhere on `[0, T]` as a derivative within `[0, T]` under `SSMMainAssumption`. -/
theorem hasDerivWithinAt_ssmVarForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) {ω} (hω : ω ∈ S.ΩTilde) :
    ∀ t ∈ Icc 0 S.T, HasDerivWithinAt (ssmVarForwardSol S h.toRepaired u
      (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω)
      ((matVecLI (S.A t ω (u t))).comp (ssmVarForwardSol S h.toRepaired u
          (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t) +
        ((matVecApplyCLM (ssmForwardSol S h.toRepaired u
          (isAdmissibleControl_of_continuousOn hu_cont hu_U) ω t)).comp
          (fderiv ℝ (fun η ↦ S.A t η (u t)) ω) +
          fderiv ℝ (fun η ↦ S.B t η (u t)) ω)) (Icc 0 S.T) t := by
  let hu := isAdmissibleControl_of_continuousOn hu_cont hu_U
  let compOp := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let compA := ContinuousLinearMap.compL ℝ
    (C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (Matrix (Fin n) (Fin n) ℝ) (EuclideanSpace ℝ (Fin n))
  have hrhs : ContinuousOn (fun t ↦
      (matVecLI (S.A t ω (u t))).comp (ssmVarForwardSol S h.toRepaired u hu ω t) +
        ((matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω t)).comp
          (fderiv ℝ (fun η ↦ S.A t η (u t)) ω) +
          fderiv ℝ (fun η ↦ S.B t η (u t)) ω)) (Icc 0 S.T) :=
    ((compOp.continuous₂.comp_continuousOn
      ((matVecLI.continuous.comp_continuousOn ((continuousOn_slice_Icc_U h.continuous_A hω).comp
        (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, hu_U t ht⟩)).prodMk
        (continuousOn_ssmVarForwardSol S h.toRepaired hu hω)))).add
      ((compA.continuous₂.comp_continuousOn
        ((matVecApplyCLM.continuous.comp_continuousOn
          (continuousOn_ssmForwardSol S h.toRepaired hu hω)).prodMk
          ((continuousOn_slice_Icc_U h.continuous_domega_A hω).comp
            (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, hu_U t ht⟩))).add
        ((continuousOn_slice_Icc_U h.continuous_domega_B hω).comp
          (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, hu_U t ht⟩))
  exact fun t ht ↦ (hasDerivWithinAt_intervalIntegral_right_Icc S.hT hrhs
    (fderiv ℝ S.x₀ ω) t ht).congr
    (ssmVarForwardSol_eq_add_intervalIntegral S h hu hω)
    (ssmVarForwardSol_eq_add_intervalIntegral S h hu hω t ht)

/-- Uniform-in-`t ∈ [0, T]` continuity and sup-norm convergence in `ω ∈ S.ΩTilde` of
`ssmVarForwardSol` under `SSMMainAssumption`. -/
theorem uniform_omega_ssmVarForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) {ω} (hω : ω ∈ S.ΩTilde) :
    (∀ ε > 0, ∃ δ > 0, ∀ ω' ∈ S.ΩTilde, ‖ω' - ω‖ < δ → ∀ t ∈ Icc 0 S.T,
        ‖ssmVarForwardSol S h.toRepaired u hu ω' t -
          ssmVarForwardSol S h.toRepaired u hu ω t‖ < ε) ∧
      Tendsto (fun ω' ↦ sSup ((fun t ↦
        ‖ssmVarForwardSol S h.toRepaired u hu ω' t -
          ssmVarForwardSol S h.toRepaired u hu ω t‖) '' Icc 0 S.T))
        (𝓝[S.ΩTilde] ω) (𝓝 0) := by
  have hu' := hu
  rw [isAdmissibleControl_iff, SSMProblem.toEnsembleProblem_T,
    SSMProblem.toEnsembleProblem_U] at hu'
  obtain ⟨δ_b, hδ_b_pos, hδ_b_sub, C_dA, _, hbound_dA⟩ :=
    exists_ball_bound_on_Icc_U h.toRepaired h.continuous_domega_A hω
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmForwardSol S h.toRepaired hu hω)
  obtain ⟨M_z, hM_z⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_ssmVarForwardSol S h.toRepaired hu hω)
  let M_x' := max M_x 0
  let M_z' := max M_z 0
  let sx : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    sSup ((fun t ↦ ‖ssmForwardSol S h.toRepaired u hu ω' t -
      ssmForwardSol S h.toRepaired u hu ω t‖) '' Icc 0 S.T)
  let R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ := fun ω' ↦
    (‖fderiv ℝ S.x₀ ω' - fderiv ℝ S.x₀ ω‖ +
      M_z' * (∫ s in (0 : ℝ)..S.T, ‖S.A s ω' (u s) - S.A s ω (u s)‖) +
      S.T * C_dA * sx ω' +
      M_x' * (∫ s in (0 : ℝ)..S.T, ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω' -
        fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖) +
      ∫ s in (0 : ℝ)..S.T, ‖fderiv ℝ (fun η ↦ S.B s η (u s)) ω' -
        fderiv ℝ (fun η ↦ S.B s η (u s)) ω‖) * Real.exp (S.T * M_A)
  have hdx0_t : Tendsto (fun ω' ↦ ‖fderiv ℝ S.x₀ ω' - fderiv ℝ S.x₀ ω‖)
      (𝓝[S.ΩTilde] ω) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun ω' ↦ ‖fderiv ℝ S.x₀ ω' - fderiv ℝ S.x₀ ω‖) S.ΩTilde ω :=
      ((h.contDiff_x0.continuousOn_fderiv_of_isOpen h.isOpen_tilde le_rfl ω hω).sub
        continuousWithinAt_const).norm
    simpa only [sub_self, norm_zero] using hc.tendsto
  have hA_t := tendsto_integral_norm_diff_of_continuousOn h.toRepaired h.continuous_A hu'.1 hu'.2 hω
  have hsx_t := tendsto_ssmForwardSol_uniform_omega S h.toRepaired hu hω
  have hdA_t := tendsto_integral_norm_diff_of_continuousOn h.toRepaired h.continuous_domega_A
    hu'.1 hu'.2 hω
  have hdB_t := tendsto_integral_norm_diff_of_continuousOn h.toRepaired h.continuous_domega_B
    hu'.1 hu'.2 hω
  have hR : Tendsto R (𝓝[S.ΩTilde] ω) (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_mul] using
      ((((hdx0_t.add (hA_t.const_mul M_z')).add (hsx_t.const_mul (S.T * C_dA))).add
        (hdA_t.const_mul M_x')).add hdB_t).mul_const (Real.exp (S.T * M_A))
  refine tendsto_uniform_and_sup_of_bound (S := S) hR ?_
  have hmem : Metric.ball ω δ_b ∈ 𝓝[S.ΩTilde] ω :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ω hδ_b_pos)
  filter_upwards [hmem] with ω' hω'_ball t ht
  have hω' : ω' ∈ S.ΩTilde := hδ_b_sub hω'_ball
  have hf_int := (ssmVarForwardField_caratheodory S h hu hω).integrableOn_comp
    (continuousOn_ssmVarForwardSol S h.toRepaired hu hω)
  have hgr := norm_sub_le_forward_full (f₂ := fun s _ ↦
      (matVecLI (S.A s ω (u s))).comp (ssmVarForwardSol S h.toRepaired u hu ω s) +
        ((matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω s)).comp
          (fderiv ℝ (fun η ↦ S.A s η (u s)) ω) +
          fderiv ℝ (fun η ↦ S.B s η (u s)) ω)) h.hM_A_pos.le
    (ssmVarForwardField_caratheodory S h hu hω')
    (continuousOn_ssmVarForwardSol S h.toRepaired hu hω')
    (continuousOn_ssmVarForwardSol S h.toRepaired hu hω) hf_int
    (fun r hr ↦ by
      rw [ssmVarForwardSol_initial S h.toRepaired hu hω']
      exact ssmVarForwardSol_eq_add_intervalIntegral S h hu hω' r hr)
    (fun r hr ↦ by
      rw [ssmVarForwardSol_initial S h.toRepaired hu hω]
      exact ssmVarForwardSol_eq_add_intervalIntegral S h hu hω r hr) t ht
  rw [ssmVarForwardSol_initial S h.toRepaired hu hω',
    ssmVarForwardSol_initial S h.toRepaired hu hω] at hgr
  refine hgr.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  have hint_A : IntervalIntegrable (fun s ↦ ‖S.A s ω' (u s) - S.A s ω (u s)‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h.toRepaired h.continuous_A hu'.1 hu'.2 hω hω')
  have hint_dA : IntervalIntegrable (fun s ↦ ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω' -
      fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h.toRepaired h.continuous_domega_A
        hu'.1 hu'.2 hω hω')
  have hint_dB : IntervalIntegrable (fun s ↦ ‖fderiv ℝ (fun η ↦ S.B s η (u s)) ω' -
      fderiv ℝ (fun η ↦ S.B s η (u s)) ω‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      (integrableOn_norm_diff_of_continuousOn h.toRepaired h.continuous_domega_B
        hu'.1 hu'.2 hω hω')
  have hint_f : IntervalIntegrable (fun s ↦
      ‖((matVecLI (S.A s ω' (u s))).comp (ssmVarForwardSol S h.toRepaired u hu ω s) +
          ((matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω' s)).comp
            (fderiv ℝ (fun η ↦ S.A s η (u s)) ω') +
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω')) -
        ((matVecLI (S.A s ω (u s))).comp (ssmVarForwardSol S h.toRepaired u hu ω s) +
          ((matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω s)).comp
            (fderiv ℝ (fun η ↦ S.A s η (u s)) ω) +
            fderiv ℝ (fun η ↦ S.B s η (u s)) ω))‖) volume 0 S.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hT.le).mpr
      ((((ssmVarForwardField_caratheodory S h hu hω').integrableOn_comp
        (continuousOn_ssmVarForwardSol S h.toRepaired hu hω)).sub hf_int).norm)
  have hmono := intervalIntegral.integral_mono_on S.hT.le hint_f
    ((((hint_A.const_mul M_z').add (intervalIntegrable_const (c := C_dA * sx ω'))).add
      (hint_dA.const_mul M_x')).add hint_dB) fun s hs ↦ by
      have heq : ((matVecLI (S.A s ω' (u s))).comp (ssmVarForwardSol S h.toRepaired u hu ω s) +
            ((matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω' s)).comp
              (fderiv ℝ (fun η ↦ S.A s η (u s)) ω') +
              fderiv ℝ (fun η ↦ S.B s η (u s)) ω')) -
          ((matVecLI (S.A s ω (u s))).comp (ssmVarForwardSol S h.toRepaired u hu ω s) +
            ((matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω s)).comp
              (fderiv ℝ (fun η ↦ S.A s η (u s)) ω) +
              fderiv ℝ (fun η ↦ S.B s η (u s)) ω)) =
          (matVecLI (S.A s ω' (u s) - S.A s ω (u s))).comp
            (ssmVarForwardSol S h.toRepaired u hu ω s) +
            ((matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω' s)).comp
              (fderiv ℝ (fun η ↦ S.A s η (u s)) ω') -
              (matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω s)).comp
                (fderiv ℝ (fun η ↦ S.A s η (u s)) ω)) +
            (fderiv ℝ (fun η ↦ S.B s η (u s)) ω' - fderiv ℝ (fun η ↦ S.B s η (u s)) ω) := by
        ext h_dir
        simp only [add_apply, sub_apply,
          ContinuousLinearMap.comp_apply, matVecLI_apply, matVec_sub_left]
        abel
      rw [heq]
      have h1 : ‖(matVecLI (S.A s ω' (u s) - S.A s ω (u s))).comp
          (ssmVarForwardSol S h.toRepaired u hu ω s)‖ ≤
          M_z' * ‖S.A s ω' (u s) - S.A s ω (u s)‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [matVecLI.norm_map, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_z s hs).trans (le_max_left _ _)) (norm_nonneg _)
      have h2 : ‖(matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω' s)).comp
            (fderiv ℝ (fun η ↦ S.A s η (u s)) ω') -
          (matVecApplyCLM (ssmForwardSol S h.toRepaired u hu ω s)).comp
            (fderiv ℝ (fun η ↦ S.A s η (u s)) ω)‖ ≤
          C_dA * sx ω' + M_x' * ‖fderiv ℝ (fun η ↦ S.A s η (u s)) ω' -
            fderiv ℝ (fun η ↦ S.A s η (u s)) ω‖ := by
        refine norm_matVecApplyCLM_comp_sub_le.trans (add_le_add ?_ ?_)
        · rw [mul_comm]
          exact mul_le_mul (hbound_dA s hs ω' hω'_ball (u s) (hu'.2 s hs))
            (norm_sub_le_sSup_Icc (continuousOn_ssmForwardSol S h.toRepaired hu hω')
              (continuousOn_ssmForwardSol S h.toRepaired hu hω) hs)
            (norm_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_right ((hM_x s hs).trans (le_max_left _ _)) (norm_nonneg _)
      exact ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) le_rfl)).trans_eq (by ring)
  rw [intervalIntegral.integral_add
      (((hint_A.const_mul M_z').add (intervalIntegrable_const (c := C_dA * sx ω'))).add
        (hint_dA.const_mul M_x')) hint_dB,
    intervalIntegral.integral_add
      ((hint_A.const_mul M_z').add (intervalIntegrable_const (c := C_dA * sx ω')))
      (hint_dA.const_mul M_x'),
    intervalIntegral.integral_add (hint_A.const_mul M_z')
      (intervalIntegrable_const (c := C_dA * sx ω')),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have h_assoc : S.T * (C_dA * sx ω') = S.T * C_dA * sx ω' := by ring
  linarith

/-- Joint continuity of `(t, ω) ↦ ssmVarForwardSol S h.toRepaired u hu ω t` on
`[0, T] × S.ΩTilde` under `SSMMainAssumption`. -/
theorem continuousOn_ssmVarForwardSol_prod (h : SSMMainAssumption S M_out M_A M_B)
    {u} (hu : IsAdmissibleControl S.toEnsembleProblem u) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmVarForwardSol S h.toRepaired u hu p.2 p.1) (Icc 0 S.T ×ˢ S.ΩTilde) :=
  continuousOn_prod_of_uniform_omega
    (fun _ hω ↦ continuousOn_ssmVarForwardSol S h.toRepaired hu hω)
    (fun _ hω ↦ (uniform_omega_ssmVarForwardSol S h hu hω).1)

/-- When `u` is continuous on `[0, T]`, under literal `SSMMainAssumption` the state trajectory
`(t, ω) ↦ ssmForwardSol ... ω t` is jointly $C^1$ on `[0, T] × S.ΩTilde`. -/
theorem contDiffOn_ssmForwardSol (h : SSMMainAssumption S M_out M_A M_B)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_cont : ContinuousOn u (Icc 0 S.T))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) :
    ContDiffOn ℝ 1 (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmForwardSol S h.toRepaired u (isAdmissibleControl_of_continuousOn hu_cont hu_U) q.2 q.1)
      (Icc 0 S.T ×ˢ S.ΩTilde) := by
  let hu := isAdmissibleControl_of_continuousOn hu_cont hu_U
  have hu_prod : ContinuousOn (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      (q.1, q.2, u q.1)) (Icc 0 S.T ×ˢ S.ΩTilde) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk
      (hu_cont.comp continuousOn_fst fun _ hq ↦ hq.1))
  have hmaps : MapsTo (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      (q.1, q.2, u q.1)) (Icc 0 S.T ×ˢ S.ΩTilde) (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U) :=
    fun q hq ↦ ⟨hq.1, hq.2, hu_U q.1 hq.1⟩
  have hcont_t : ContinuousOn (fun q : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      matVec (S.A q.1 q.2 (u q.1)) (ssmForwardSol S h.toRepaired u hu q.2 q.1) +
        S.B q.1 q.2 (u q.1)) (Icc 0 S.T ×ˢ S.ΩTilde) :=
    (continuous_matVec.comp_continuousOn ((h.continuous_A.comp hu_prod hmaps).prodMk
      (continuousOn_ssmForwardSol_prod S h.toRepaired hu))).add (h.continuous_B.comp hu_prod hmaps)
  exact contDiffOn_one_prod_Icc_of_partial S.hT h.isOpen_tilde
    (fun t ht ω hω ↦ hasDerivWithinAt_ssmForwardSol S h.toRepaired hu_cont hu_U hω t ht)
    (fun t ht ω hω ↦ hasFDerivAt_omega_ssmForwardSol S h.toRepaired hu hω ht)
    hcont_t (continuousOn_ssmVarForwardSol_prod S h hu)

end ForwardVariational

end Papers.arxiv_2603_13587
