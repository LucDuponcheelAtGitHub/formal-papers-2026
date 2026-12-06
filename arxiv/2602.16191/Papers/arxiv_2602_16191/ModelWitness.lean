module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16191.BanachOsborn
public import Papers.arxiv_2602_16191.CollocationRates

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Section 5 Model Green's Kernel, Non-Vacuity Witnesses, and Errata Counterexamples

Formalizes the concrete Section 5 Green's kernel example (`SKS-GR-ASR_v3.tex`, lines 962--975),
joint intended-domain non-vacuity checks, and counterexamples on genuine carriers for the compiled
source discrepancies:

* `modelKappa1`, `modelKappa2`, `isGreensKernel_modelKappa`: the Dirichlet Green's kernel
  `κ(s, t) = min(s, t) * (1 - max(s, t))` is `IsGreensKernel r` for every `r : ℕ`.
* `modelEigenfun`, `modelEigenval`, `fredholmContOp_modelEigenfun`,
  `fredholmLInfOp_modelEigenfun`, `complexify_fredholmLInfOp_modelEigenfun`: exact eigenpair
  `(1 / π², sin(π ·))` via the fundamental theorem of calculus.
* `eq_smul_modelEigenfun_of_fredholmContOp`, `finrank_range_rieszProjection_modelKappa_eq_one`,
  `exists_isSpectralCycle_modelEigenval`: Wronskian uniqueness on `(0, 1)` and symmetry of `K`
  establish that `1 / π²` is a simple eigenvalue with Riesz projection rank `1`.
* `erratum_alpha_gt_r_insufficient`: `C^1` piecewise regularity (`α = 1 > r = 0`) does not imply
  `IsGreensKernel 0` (`C^2` on `Ω₁`).
* `erratum_eq004_constant_counterexample`: `|(K x)''(1/2)| = 2 > 1 = C_κ ‖x‖∞`, refuting the
  missing factor `3` in (4).
* `erratum_third_deriv_jump_counterexample`: `(K x)'''(1/2) = -1 ≠ -2`, refuting the jump formula
  in Section 2 (lines 231--232).
* `erratum_oblique_projection_norm_counterexample`: `‖u - E u‖ = 2 > 1 = dist(u, range E)` on
  `(Fin 2 → ℂ, ‖·‖∞)`, refuting the omitted `‖1 - E‖` factor in (18) and
  (21).
* `erratum_r0_c2_insufficient_for_oh4`: a `C^2` Green's kernel (`IsGreensKernel 0`) for which
  `‖K (I - Q_n) K (I - Q_n) x‖ ≤ C h^4` fails for all `C : ℝ`, proving that piecewise-`C^1`
  regularity of `\partial_{ss} \kappa_i` is genuinely needed at `r = 0`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology TauCeti.Contour
open scoped BigOperators ContDiff Interval Real

namespace Papers.arxiv_2602_16191

/-! ## 1. Section 5 Model Green's Kernel and Eigenpair -/

/-- Lower-triangle piece `κ₁(s, t) = t(1 - s)` for `0 ≤ t ≤ s ≤ 1` (`Section 5`, line 970). -/
@[expose, nolint defsWithUnderscore] def modelKappa1 (p : ℝ × ℝ) : ℝ := p.2 * (1 - p.1)

/-- Upper-triangle piece `κ₂(s, t) = s(1 - t)` for `0 ≤ s ≤ t ≤ 1` (`Section 5`, line 971). -/
@[expose, nolint defsWithUnderscore] def modelKappa2 (p : ℝ × ℝ) : ℝ := p.1 * (1 - p.2)

theorem modelKappa1_def (p : ℝ × ℝ) : modelKappa1 p = p.2 * (1 - p.1) := rfl
theorem modelKappa2_def (p : ℝ × ℝ) : modelKappa2 p = p.1 * (1 - p.2) := rfl

private theorem contDiff_modelKappa1 : ContDiff ℝ ⊤ modelKappa1 :=
  contDiff_snd.mul (contDiff_const.sub contDiff_fst)

private theorem contDiff_modelKappa2 : ContDiff ℝ ⊤ modelKappa2 :=
  contDiff_fst.mul (contDiff_const.sub contDiff_snd)

/-- The model Dirichlet Green's kernel belongs to the `C^{2r+2}` Green's kernel class for every
`r : ℕ`. -/
theorem isGreensKernel_modelKappa (r : ℕ) : IsGreensKernel r modelKappa1 modelKappa2 :=
  ⟨(contDiff_modelKappa1.contDiffOn).of_le le_top,
    (contDiff_modelKappa2.contDiffOn).of_le le_top,
    fun s _ ↦ by simp [modelKappa1, modelKappa2]⟩

/-- Principal eigenfunction `φ(s) = sin(π s)` in `C([0, 1], ℝ)` (`Section 5`, line 974). -/
@[expose, nolint defsWithUnderscore] def modelEigenfun : C(unitIcc, ℝ) where
  toFun s := Real.sin (Real.pi * s.1)
  continuous_toFun := Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)

/-- Principal eigenvalue `λ = 1 / π²` (`Section 5`, line 974). -/
@[expose, nolint defsWithUnderscore] def modelEigenval : ℝ := 1 / Real.pi ^ 2

theorem modelEigenfun_apply (s : unitIcc) : modelEigenfun s = Real.sin (Real.pi * s.1) := rfl
theorem modelEigenval_def : modelEigenval = 1 / Real.pi ^ 2 := rfl

theorem modelEigenval_ne_zero : modelEigenval ≠ 0 := by
  dsimp [modelEigenval]; positivity

theorem modelEigenval_pos : 0 < modelEigenval := by
  dsimp [modelEigenval]; positivity

theorem modelEigenfun_ne_zero : modelEigenfun ≠ 0 := by
  intro h
  have hhalf : modelEigenfun ⟨1 / 2, by norm_num⟩ = 0 := by simp [h]
  rw [modelEigenfun_apply, show Real.pi * ((1 : ℝ) / 2) = Real.pi / 2 by ring,
    Real.sin_pi_div_two] at hhalf
  exact one_ne_zero hhalf

private theorem hasDerivAt_sin_pi (t : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (Real.pi * u)) (Real.pi * Real.cos (Real.pi * t)) t :=
  ((Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)).congr_deriv
    (by ring)

private theorem hasDerivAt_cos_pi (t : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (Real.pi * u)) (-Real.pi * Real.sin (Real.pi * t)) t :=
  ((Real.hasDerivAt_cos (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)).congr_deriv
    (by ring)

private theorem hasDerivAt_antideriv_lower (t : ℝ) :
    HasDerivAt (fun u ↦ (Real.sin (Real.pi * u) - Real.pi * u * Real.cos (Real.pi * u)) /
        Real.pi ^ 2)
      (t * Real.sin (Real.pi * t)) t := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul : HasDerivAt (fun u ↦ Real.pi * u) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  refine (((hasDerivAt_sin_pi t).fun_sub (hmul.fun_mul (hasDerivAt_cos_pi t))).div_const
    (Real.pi ^ 2)).congr_deriv ?_
  field_simp [hpi]; ring

private theorem hasDerivAt_antideriv_upper (t : ℝ) :
    HasDerivAt (fun u ↦ (-Real.sin (Real.pi * u) - Real.pi * (1 - u) * Real.cos (Real.pi * u)) /
        Real.pi ^ 2)
      ((1 - t) * Real.sin (Real.pi * t)) t := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlin : HasDerivAt (fun u ↦ Real.pi * (1 - u)) (Real.pi * (0 - 1)) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).const_mul Real.pi
  refine ((((hasDerivAt_sin_pi t).fun_neg).fun_sub
    (hlin.fun_mul (hasDerivAt_cos_pi t))).div_const (Real.pi ^ 2)).congr_deriv ?_
  field_simp [hpi]; ring

/-- `fredholmContOp (isGreensKernel_modelKappa r) modelEigenfun = modelEigenval • modelEigenfun`
(`Section 5`, line 974). -/
theorem fredholmContOp_modelEigenfun (r : ℕ) :
    fredholmContOp (isGreensKernel_modelKappa r) modelEigenfun = modelEigenval • modelEigenfun := by
  ext s
  rw [fredholmContOp_apply, ContinuousMap.smul_apply, smul_eq_mul, modelEigenfun_apply]
  let hκ := isGreensKernel_modelKappa r
  have hint : IntervalIntegrable
      (fun t ↦ greensPiecewiseKernel modelKappa1 modelKappa2 s.1 t *
        modelEigenfun (Set.projIcc 0 1 zero_le_one t)) volume 0 1 :=
    (((continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; exact ⟨s.2, ht⟩).mul
      (modelEigenfun.continuous.comp continuous_projIcc).continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl s.2))))
    (hint.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl s.2)) right_mem_uIcc))]
  have hL : (∫ t in (0 : ℝ)..s.1, greensPiecewiseKernel modelKappa1 modelKappa2 s.1 t *
      modelEigenfun (Set.projIcc 0 1 zero_le_one t)) =
      (1 - s.1) * ((Real.sin (Real.pi * s.1) - Real.pi * s.1 * Real.cos (Real.pi * s.1)) /
        Real.pi ^ 2) := by
    have hcongr : (∫ t in (0 : ℝ)..s.1, greensPiecewiseKernel modelKappa1 modelKappa2 s.1 t *
        modelEigenfun (Set.projIcc 0 1 zero_le_one t)) =
        (1 - s.1) * ∫ t in (0 : ℝ)..s.1, t * Real.sin (Real.pi * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le s.2.1] at ht
      rw [greensPiecewiseKernel_of_le _ _ ht.2, modelKappa1_def,
        Set.projIcc_of_mem zero_le_one ⟨ht.1, ht.2.trans s.2.2⟩, modelEigenfun_apply]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_antideriv_lower t)
      ((continuous_id.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 s.1)]
    simp
  have hU : (∫ t in s.1..1, greensPiecewiseKernel modelKappa1 modelKappa2 s.1 t *
      modelEigenfun (Set.projIcc 0 1 zero_le_one t)) =
      s.1 * ((Real.sin (Real.pi * s.1) + Real.pi * (1 - s.1) * Real.cos (Real.pi * s.1)) /
        Real.pi ^ 2) := by
    have hcongr : (∫ t in s.1..1, greensPiecewiseKernel modelKappa1 modelKappa2 s.1 t *
        modelEigenfun (Set.projIcc 0 1 zero_le_one t)) =
        s.1 * ∫ t in s.1..1, (1 - t) * Real.sin (Real.pi * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le s.2.2] at ht
      have hmem : t ∈ unitIcc := ⟨s.2.1.trans ht.1, ht.2⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · simp [greensPiecewiseKernel_diag, modelKappa1_def,
          Set.projIcc_of_mem zero_le_one hmem, modelEigenfun_apply]; ring
      · rw [greensPiecewiseKernel_of_gt _ _ hlt, modelKappa2_def,
          Set.projIcc_of_mem zero_le_one hmem, modelEigenfun_apply]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_antideriv_upper t)
      (((continuous_const.sub continuous_id).mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable s.1 1)]
    simp; ring
  rw [hL, hU, modelEigenval_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Lift of the eigenpair `(1 / π², sin(π ·))` to `fredholmLInfOp`. -/
theorem fredholmLInfOp_modelEigenfun (r : ℕ) :
    fredholmLInfOp (isGreensKernel_modelKappa r) (unitContToLInf modelEigenfun) =
      modelEigenval • unitContToLInf modelEigenfun := by
  rw [fredholmLInfOp_unitContToLInf, fredholmContOp_modelEigenfun, map_smul]

/-- Lift of the eigenpair `(1 / π², sin(π ·))` to the complexified operator on
`TauCeti.Complexification UnitLInf`. -/
theorem complexify_fredholmLInfOp_modelEigenfun (r : ℕ) :
    (fredholmLInfOp (isGreensKernel_modelKappa r)).complexify
        (TauCeti.Complexification.ofReal (unitContToLInf modelEigenfun)) =
      (modelEigenval : ℂ) •
        TauCeti.Complexification.ofReal (unitContToLInf modelEigenfun) := by
  rw [ContinuousLinearMap.complexify_ofReal, fredholmLInfOp_modelEigenfun]
  ext <;> simp [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.ofReal_im]

/-! ## 2. Simplicity of the Principal Eigenvalue `1 / π²` -/

private theorem partialDerivWithin2D_one_zero {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hs : UniqueDiffOn ℝ S) {p : ℝ × ℝ} (hp : p ∈ S)
    {df : ℝ × ℝ →L[ℝ] ℝ} (hf : HasFDerivAt f df p) :
    partialDerivWithin2D 1 0 f S p = df (1, 0) := by
  rw [partialDerivWithin2D_def, iteratedFDerivWithin_one_apply]
  · exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0))
      ((hf.hasFDerivWithinAt (s := S)).fderivWithin (hs p hp))
  · exact hs p hp

private theorem partialDerivWithin2D_two_zero {f g : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hs : UniqueDiffOn ℝ S) (hf_cd : ContDiffOn ℝ 2 f S) {p : ℝ × ℝ} (hp : p ∈ S)
    (h1 : EqOn (partialDerivWithin2D 1 0 f S) g S)
    {dg : ℝ × ℝ →L[ℝ] ℝ} (hg : HasFDerivAt g dg p) :
    partialDerivWithin2D 2 0 f S p = dg (1, 0) := by
  let eval : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ × ℝ) ℝ (fun _ ↦ (1, 0))
  have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ 1 f S) S p :=
    hf_cd.differentiableOn_iteratedFDerivWithin (by norm_num) hs p hp
  have hfderiv : HasFDerivWithinAt (partialDerivWithin2D 1 0 f S)
      (eval.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ 1 f S) S p)) S p := by
    have h10 : (Fin.append (fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ)))
        (fun _ : Fin 0 ↦ ((0 : ℝ), (1 : ℝ)))) = fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ)) := by
      funext i; fin_cases i; rfl
    have hfn : partialDerivWithin2D 1 0 f S = ⇑eval ∘ iteratedFDerivWithin ℝ 1 f S := by
      funext q; rw [partialDerivWithin2D_def]
      exact congrArg (⇑(iteratedFDerivWithin ℝ 1 f S q)) h10
    rw [hfn]
    exact eval.hasFDerivAt.comp_hasFDerivWithinAt p hdiff.hasFDerivWithinAt
  have hval := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0))
    ((hfderiv.fderivWithin (hs p hp)).symm.trans
      ((fderivWithin_congr h1 (h1 hp)).trans
        ((hg.hasFDerivWithinAt (s := S)).fderivWithin (hs p hp))))
  have harg : (Fin.append (fun _ : Fin 2 ↦ ((1 : ℝ), (0 : ℝ)))
      (fun _ : Fin 0 ↦ ((0 : ℝ), (1 : ℝ)))) = fun _ : Fin (1 + 1) ↦ ((1 : ℝ), (0 : ℝ)) := by
    funext i; fin_cases i <;> rfl
  rw [partialDerivWithin2D_def, harg, iteratedFDerivWithin_succ_apply_left]
  exact hval

private theorem partialDerivWithin2D_one_zero_modelKappa1 {p : ℝ × ℝ} (hp : p ∈ omegaLower) :
    partialDerivWithin2D 1 0 modelKappa1 omegaLower p = -p.2 := by
  have hf : HasFDerivAt modelKappa1
      (p.2 • (0 - ContinuousLinearMap.fst ℝ ℝ ℝ) + (1 - p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd.fun_mul ((hasFDerivAt_const (1 : ℝ) p).fun_sub hasFDerivAt_fst)
  rw [partialDerivWithin2D_one_zero uniqueDiffOn_omegaLower hp hf]; simp

private theorem partialDerivWithin2D_one_zero_modelKappa2 {p : ℝ × ℝ} (hp : p ∈ omegaUpper) :
    partialDerivWithin2D 1 0 modelKappa2 omegaUpper p = 1 - p.2 := by
  have hf : HasFDerivAt modelKappa2
      (p.1 • (0 - ContinuousLinearMap.snd ℝ ℝ ℝ) + (1 - p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst.fun_mul ((hasFDerivAt_const (1 : ℝ) p).fun_sub hasFDerivAt_snd)
  rw [partialDerivWithin2D_one_zero uniqueDiffOn_omegaUpper hp hf]; simp

private theorem partialDerivWithin2D_two_zero_modelKappa1 {p : ℝ × ℝ} (hp : p ∈ omegaLower) :
    partialDerivWithin2D 2 0 modelKappa1 omegaLower p = 0 := by
  rw [partialDerivWithin2D_two_zero uniqueDiffOn_omegaLower
    ((contDiff_modelKappa1.contDiffOn).of_le le_top) hp
    (fun _ hq ↦ partialDerivWithin2D_one_zero_modelKappa1 hq) hasFDerivAt_snd.fun_neg]; simp

private theorem partialDerivWithin2D_two_zero_modelKappa2 {p : ℝ × ℝ} (hp : p ∈ omegaUpper) :
    partialDerivWithin2D 2 0 modelKappa2 omegaUpper p = 0 := by
  rw [partialDerivWithin2D_two_zero uniqueDiffOn_omegaUpper
    ((contDiff_modelKappa2.contDiffOn).of_le le_top) hp
    (fun _ hq ↦ partialDerivWithin2D_one_zero_modelKappa2 hq)
    ((hasFDerivAt_const (1 : ℝ) p).fun_sub hasFDerivAt_snd)]; simp

private theorem iteratedDerivWithin_two_fredholmContOp_modelKappa (r : ℕ) (u : C(unitIcc, ℝ))
    {s : ℝ} (hs : s ∈ unitIcc) :
    iteratedDerivWithin 2
        (fun v ↦ fredholmContOp (isGreensKernel_modelKappa r) u (Set.projIcc 0 1 zero_le_one v))
        unitIcc s =
      -u (Set.projIcc 0 1 zero_le_one s) := by
  rw [iteratedDerivWithin_two_fredholmContOp (isGreensKernel_modelKappa r) u hs]
  have h1 : (∫ t in (0 : ℝ)..s,
      partialDerivWithin2D 2 0 modelKappa1 omegaLower (s, t) *
        u (Set.projIcc 0 1 zero_le_one t)) = 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le hs.1] at ht
    rw [partialDerivWithin2D_two_zero_modelKappa1 ⟨ht.1, ht.2, hs.2⟩, zero_mul]
  have h2 : (∫ t in s..1,
      partialDerivWithin2D 2 0 modelKappa2 omegaUpper (s, t) *
        u (Set.projIcc 0 1 zero_le_one t)) = 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le hs.2] at ht
    rw [partialDerivWithin2D_two_zero_modelKappa2 ⟨hs.1, ht.1, ht.2⟩, zero_mul]
  rw [h1, h2, add_zero, add_zero,
    partialDerivWithin2D_one_zero_modelKappa1 ⟨hs.1, le_rfl, hs.2⟩,
    partialDerivWithin2D_one_zero_modelKappa2 ⟨hs.1, le_rfl, hs.2⟩]
  ring

private theorem boundary_zero_of_fredholmContOp_modelKappa (r : ℕ) {u : C(unitIcc, ℝ)}
    (hu : fredholmContOp (isGreensKernel_modelKappa r) u = modelEigenval • u) :
    u ⟨0, by norm_num⟩ = 0 ∧ u ⟨1, by norm_num⟩ = 0 := by
  constructor
  · have h0 := congrArg (fun f : C(unitIcc, ℝ) ↦ f ⟨0, by norm_num⟩) hu
    rw [fredholmContOp_apply, ContinuousMap.smul_apply, smul_eq_mul] at h0
    have hint : (∫ t in (0 : ℝ)..1,
        greensPiecewiseKernel modelKappa1 modelKappa2 0 t *
          u (Set.projIcc 0 1 zero_le_one t)) = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le zero_le_one] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · simp [greensPiecewiseKernel_diag, modelKappa1]
      · simp [greensPiecewiseKernel_of_gt _ _ hpos, modelKappa2]
    rw [hint] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left modelEigenval_ne_zero
  · have h1 := congrArg (fun f : C(unitIcc, ℝ) ↦ f ⟨1, by norm_num⟩) hu
    rw [fredholmContOp_apply, ContinuousMap.smul_apply, smul_eq_mul] at h1
    have hint : (∫ t in (0 : ℝ)..1,
        greensPiecewiseKernel modelKappa1 modelKappa2 1 t *
          u (Set.projIcc 0 1 zero_le_one t)) = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le zero_le_one] at ht
      simp [greensPiecewiseKernel_of_le _ _ ht.2, modelKappa1]
    rw [hint] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left modelEigenval_ne_zero

/-- Uniqueness of real eigenfunctions for `modelEigenval = 1 / π²` via the Wronskian identity on
`(0, 1)`. -/
theorem eq_smul_modelEigenfun_of_fredholmContOp (r : ℕ) {u : C(unitIcc, ℝ)}
    (hu : fredholmContOp (isGreensKernel_modelKappa r) u = modelEigenval • u) :
    ∃ c : ℝ, u = c • modelEigenfun := by
  let U : ℝ → ℝ := fun s ↦ u (Set.projIcc 0 1 zero_le_one s)
  let Ku : ℝ → ℝ :=
    fun s ↦ fredholmContOp (isGreensKernel_modelKappa r) u (Set.projIcc 0 1 zero_le_one s)
  have hUKu : U = fun s ↦ modelEigenval⁻¹ * Ku s := funext fun s ↦ by
    have hs := congrArg (fun f : C(unitIcc, ℝ) ↦ f (Set.projIcc 0 1 zero_le_one s)) hu
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at hs
    dsimp only [U, Ku]; rw [hs, inv_mul_cancel_left₀ modelEigenval_ne_zero]
  have hcd_Ku : ContDiffOn ℝ 2 Ku unitIcc :=
    contDiffOn_two_fredholmContOp (isGreensKernel_modelKappa r) u
  have hcd_U : ContDiffOn ℝ 2 U unitIcc := by
    rw [hUKu]; exact contDiffOn_const.mul hcd_Ku
  have hU_ode : ∀ s ∈ unitIcc, iteratedDerivWithin 2 U unitIcc s = -(Real.pi ^ 2) * U s := by
    have hd1 : EqOn (iteratedDerivWithin 1 U unitIcc)
        (fun s ↦ modelEigenval⁻¹ * iteratedDerivWithin 1 Ku unitIcc s) unitIcc := fun x hx ↦ by
      rw [hUKu, iteratedDerivWithin_one, iteratedDerivWithin_one,
        derivWithin_const_mul _ ((hcd_Ku.differentiableOn (by norm_num)) x hx)]
    intro s hs
    have h2 : iteratedDerivWithin 2 U unitIcc s =
        modelEigenval⁻¹ * iteratedDerivWithin 2 Ku unitIcc s := by
      have hdiff1 : DifferentiableWithinAt ℝ (iteratedDerivWithin 1 Ku unitIcc) unitIcc s :=
        (hcd_Ku.differentiableOn_iteratedDerivWithin (by norm_num) uniqueDiffOn_unitIcc) s hs
      rw [iteratedDerivWithin_succ, derivWithin_congr hd1 (hd1 hs),
        derivWithin_const_mul _ hdiff1, ← iteratedDerivWithin_succ]
    rw [h2, iteratedDerivWithin_two_fredholmContOp_modelKappa r u hs, modelEigenval_def,
      one_div, inv_inv]
    dsimp only [U]; ring
  let U' : ℝ → ℝ := iteratedDerivWithin 1 U unitIcc
  have hU_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt U (U' s) s := fun s hs ↦ by
    have h := hcd_U.hasDerivAt_iteratedDerivWithin (k := 0) (by norm_num) (Icc_mem_nhds hs.1 hs.2)
    simpa [U', iteratedDerivWithin_zero, iteratedDerivWithin_one] using h
  have hU'_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt U' (-(Real.pi ^ 2) * U s) s := fun s hs ↦ by
    have h := hcd_U.hasDerivAt_iteratedDerivWithin (k := 1) (by norm_num) (Icc_mem_nhds hs.1 hs.2)
    rwa [hU_ode s (Ioo_subset_Icc_self hs)] at h
  let W : ℝ → ℝ :=
    fun s ↦ U s * (Real.pi * Real.cos (Real.pi * s)) - U' s * Real.sin (Real.pi * s)
  have hW_cont : ContinuousOn W unitIcc :=
    ((u.continuous.comp continuous_projIcc).continuousOn.mul
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).continuousOn).sub
      ((hcd_U.continuousOn_iteratedDerivWithin (by norm_num) uniqueDiffOn_unitIcc).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
  have hW_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt W 0 s := fun s hs ↦ by
    have hcos : HasDerivAt (fun x ↦ Real.pi * Real.cos (Real.pi * x))
        (-(Real.pi ^ 2) * Real.sin (Real.pi * s)) s :=
      ((hasDerivAt_cos_pi s).const_mul Real.pi).congr_deriv (by ring)
    refine (((hU_deriv s hs).fun_mul hcos).fun_sub
      ((hU'_deriv s hs).fun_mul (hasDerivAt_sin_pi s))).congr_deriv (by ring)
  have hW_const_oo : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, W x = W y := fun x hx y hy ↦
    (convex_Ioo (0 : ℝ) 1 : Convex ℝ (Ioo (0 : ℝ) 1)).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hW_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦
        (((hW_deriv s hs).hasFDerivAt.hasFDerivWithinAt (s := Ioo 0 1)).fderivWithin
          (uniqueDiffOn_Ioo (0 : ℝ) 1 s hs)).trans (by simp))
      hx hy
  obtain ⟨hu0, _⟩ := boundary_zero_of_fredholmContOp_modelKappa r hu
  have hW0 : W 0 = 0 := by
    have hU0 : U 0 = 0 := by
      simpa [U, Set.projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)] using hu0
    simp [W, hU0]
  have hclos : unitIcc ⊆ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
  have hW_eq_zero : ∀ s ∈ unitIcc, W s = 0 := by
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hEq_oo : EqOn W (fun _ ↦ W (1 / 2)) (Ioo (0 : ℝ) 1) :=
      fun s hs ↦ hW_const_oo s hs (1 / 2) hhalf
    have hEq_icc : EqOn W (fun _ ↦ W (1 / 2)) unitIcc :=
      hEq_oo.of_subset_closure hW_cont continuousOn_const Ioo_subset_Icc_self hclos
    have hWhalf : W (1 / 2) = 0 := (hEq_icc (left_mem_Icc.mpr zero_le_one)).symm.trans hW0
    intro s hs; exact (hEq_icc hs).trans hWhalf
  let Q : ℝ → ℝ := fun s ↦ U s / Real.sin (Real.pi * s)
  have hsin_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (Real.pi * s) := fun s hs ↦
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1) (by nlinarith [Real.pi_pos, hs.2])
  have hQ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt Q 0 s := fun s hs ↦ by
    refine ((hU_deriv s hs).fun_div (hasDerivAt_sin_pi s) (hsin_pos s hs).ne').congr_deriv ?_
    have hWs : W s = 0 := hW_eq_zero s (Ioo_subset_Icc_self hs)
    have hnum : U' s * Real.sin (Real.pi * s) - U s * (Real.pi * Real.cos (Real.pi * s)) = 0 := by
      dsimp [W] at hWs; linarith
    rw [hnum, zero_div]
  let c : ℝ := Q (1 / 2)
  have hU_oo : EqOn U (fun s ↦ c * Real.sin (Real.pi * s)) (Ioo (0 : ℝ) 1) := fun s hs ↦ by
    have h := (convex_Ioo (0 : ℝ) 1 : Convex ℝ (Ioo (0 : ℝ) 1)).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hQ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦
        (((hQ_deriv x hx).hasFDerivAt.hasFDerivWithinAt (s := Ioo 0 1)).fderivWithin
          (uniqueDiffOn_Ioo (0 : ℝ) 1 x hx)).trans (by simp))
      hs (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
    exact (div_eq_iff (hsin_pos s hs).ne').mp h
  have hU_icc : EqOn U (fun s ↦ c * Real.sin (Real.pi * s)) unitIcc :=
    hU_oo.of_subset_closure (u.continuous.comp continuous_projIcc).continuousOn
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).continuousOn Ioo_subset_Icc_self hclos
  refine ⟨c, ?_⟩
  ext s
  have h := hU_icc s.2
  dsimp only [U] at h
  rw [Set.projIcc_of_mem zero_le_one s.2] at h
  simpa [ContinuousMap.smul_apply, smul_eq_mul, modelEigenfun_apply] using h

private theorem exists_cont_eigenvector_of_fredholmLInfOp {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {μ : ℝ} (hμ : μ ≠ 0) {v : UnitLInf}
    (hv : fredholmLInfOp hκ v = μ • v) :
    ∃ u : C(unitIcc, ℝ), unitContToLInf u = v ∧ fredholmContOp hκ u = μ • u := by
  refine ⟨μ⁻¹ • fredholmLInfToCont hκ v, ?_, ?_⟩
  · rw [map_smul, show unitContToLInf (fredholmLInfToCont hκ v) = fredholmLInfOp hκ v from rfl,
      hv, inv_smul_smul₀ hμ]
  · rw [map_smul, show fredholmContOp hκ (fredholmLInfToCont hκ v) =
        fredholmLInfToCont hκ (fredholmLInfOp hκ v) from rfl,
      hv, map_smul, inv_smul_smul₀ hμ, smul_inv_smul₀ hμ]

private theorem ae_abs_le_norm_Ioc (u : UnitLInf) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), |u t| ≤ ‖u‖ := by
  have hfin : eLpNormEssSup u unitMeasure ≠ ⊤ := by
    have hlt := Lp.eLpNorm_lt_top u
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at hlt; exact hlt.ne
  have hae : ∀ᵐ t ∂unitMeasure, |u t| ≤ ‖u‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := unitMeasure)] with t ht
    rw [Real.eNorm_eq_ofReal_abs] at ht
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (ht.trans (ENNReal.ofReal_toReal hfin).ge)
  exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae

private theorem greensPiecewiseKernel_modelKappa_symm (s t : ℝ) :
    greensPiecewiseKernel modelKappa1 modelKappa2 s t =
      greensPiecewiseKernel modelKappa1 modelKappa2 t s := by
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · rw [greensPiecewiseKernel_of_le _ _ hlt.le, greensPiecewiseKernel_of_gt _ _ hlt]
    simp [modelKappa1, modelKappa2]
  · rfl
  · rw [greensPiecewiseKernel_of_gt _ _ hgt, greensPiecewiseKernel_of_le _ _ hgt.le]
    simp [modelKappa1, modelKappa2]

private theorem integral_fredholmLInfOp_modelKappa_symm (r : ℕ) (u v : UnitLInf) :
    ∫ s in (0 : ℝ)..1, fredholmLInfOp (isGreensKernel_modelKappa r) u s * v s =
      ∫ s in (0 : ℝ)..1, u s * fredholmLInfOp (isGreensKernel_modelKappa r) v s := by
  let hκ := isGreensKernel_modelKappa r
  let μ₀ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hK_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ greensPiecewiseKernel modelKappa1 modelKappa2 p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ
  have hu_meas : AEStronglyMeasurable u μ₀ :=
    (Lp.aestronglyMeasurable u).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hv_meas : AEStronglyMeasurable v μ₀ :=
    (Lp.aestronglyMeasurable v).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hK_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ greensPiecewiseKernel modelKappa1 modelKappa2 p.1 p.2) (μ₀.prod μ₀) := by
    dsimp only [μ₀]; rw [Measure.prod_restrict]
    exact (hK_cont.mono
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_Ioc)
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ greensPiecewiseKernel modelKappa1 modelKappa2 p.1 p.2 * u p.2 * v p.1)
      (μ₀.prod μ₀) := by
    refine Integrable.mono'
      (integrable_const (greensKernelConst r modelKappa1 modelKappa2 * ‖u‖ * ‖v‖))
      ((hK_meas.mul hu_meas.comp_snd).mul hv_meas.comp_fst) ?_
    have hae_s : ∀ᵐ s ∂μ₀, s ∈ Ioc (0 : ℝ) 1 ∧ |v s| ≤ ‖v‖ :=
      (ae_restrict_mem measurableSet_Ioc).and (ae_abs_le_norm_Ioc v)
    have hae_t : ∀ᵐ t ∂μ₀, t ∈ Ioc (0 : ℝ) 1 ∧ |u t| ≤ ‖u‖ :=
      (ae_restrict_mem measurableSet_Ioc).and (ae_abs_le_norm_Ioc u)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_s,
      Measure.quasiMeasurePreserving_snd.ae hae_t] with p hs ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hK_bd : |greensPiecewiseKernel modelKappa1 modelKappa2 p.1 p.2| ≤
        greensKernelConst r modelKappa1 modelKappa2 := by
      have hbd := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 0) (by omega)
      rcases le_total p.2 p.1 with hts | hst
      · rw [greensPiecewiseKernel_of_le _ _ hts]
        simpa [partialDerivWithin2D_def] using hbd.1 p ⟨ht.1.1.le, hts, hs.1.2⟩
      · rcases eq_or_lt_of_le hst with heq | hlt
        · rw [← Prod.mk.eta (p := p), ← heq, greensPiecewiseKernel_diag]
          simpa [partialDerivWithin2D_def] using hbd.1 (p.1, p.1) ⟨hs.1.1.le, le_rfl, hs.1.2⟩
        · rw [greensPiecewiseKernel_of_gt _ _ hlt]
          simpa [partialDerivWithin2D_def] using hbd.2 p ⟨hs.1.1.le, hst, ht.1.2⟩
    exact mul_le_mul (mul_le_mul hK_bd ht.2 (abs_nonneg _)
      (greensKernelConst_nonneg r modelKappa1 modelKappa2)) hs.2 (abs_nonneg _)
      (mul_nonneg (greensKernelConst_nonneg r modelKappa1 modelKappa2) (norm_nonneg u))
  have hLHS : (∫ s in (0 : ℝ)..1, fredholmLInfOp hκ u s * v s) =
      ∫ s, (∫ t, greensPiecewiseKernel modelKappa1 modelKappa2 s t * u t * v s ∂μ₀) ∂μ₀ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        (unitContToLInf_ae_eq (fredholmLInfToCont hκ u))] with s hs hKu
    change unitContToLInf (fredholmLInfToCont hκ u) s * v s = _
    rw [hKu, Set.projIcc_of_mem zero_le_one (Ioc_subset_Icc_self hs), fredholmLInfToCont_apply,
      intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
  have hRHS : (∫ s in (0 : ℝ)..1, u s * fredholmLInfOp hκ v s) =
      ∫ t, (∫ s, greensPiecewiseKernel modelKappa1 modelKappa2 s t * u t * v s ∂μ₀) ∂μ₀ := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        (unitContToLInf_ae_eq (fredholmLInfToCont hκ v))] with t ht hKv
    change u t * unitContToLInf (fredholmLInfToCont hκ v) t = _
    rw [hKv, Set.projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht), fredholmLInfToCont_apply,
      intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only; rw [greensPiecewiseKernel_modelKappa_symm s t]; ring
  rw [hLHS, hRHS, integral_integral_swap hprod_int]

private theorem eq_zero_of_sq_sub_smul_modelKappa (r : ℕ) (μ : ℝ)
    {z : TauCeti.Complexification UnitLInf}
    (hz :
      (shiftedCLM (fredholmLInfOp (isGreensKernel_modelKappa r)).complexify (μ : ℂ) ^ 2) z = 0) :
    shiftedCLM (fredholmLInfOp (isGreensKernel_modelKappa r)).complexify (μ : ℂ) z = 0 := by
  let K₀ := fredholmLInfOp (isGreensKernel_modelKappa r)
  let K := K₀.complexify
  let w := shiftedCLM K (μ : ℂ) z
  have hw0 : shiftedCLM K (μ : ℂ) w = 0 := by
    have h := hz; rw [sq, mul_apply_eq_comp] at h; exact h
  have hw_re : K₀ w.re = μ • w.re := by
    have h := congrArg TauCeti.Complexification.re hw0
    rw [shiftedCLM_apply, TauCeti.Complexification.sub_re,
      TauCeti.Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, sub_zero, complexify_apply_re, TauCeti.Complexification.zero_re] at h
    exact (sub_eq_zero.mp h).symm
  have hw_im : K₀ w.im = μ • w.im := by
    have h := congrArg TauCeti.Complexification.im hw0
    rw [shiftedCLM_apply, TauCeti.Complexification.sub_im,
      TauCeti.Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, zero_add, complexify_apply_im, TauCeti.Complexification.zero_im] at h
    exact (sub_eq_zero.mp h).symm
  have hvanish : ∀ (x y : UnitLInf), K₀ y = μ • y → y = μ • x - K₀ x → y = 0 := by
    intro x y hy hyx
    let μ₀ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    have hμ₀_fin : IsFiniteMeasure μ₀ := ⟨by simp [μ₀]⟩
    have hmeas : ∀ u : UnitLInf, AEStronglyMeasurable u μ₀ := fun u ↦
      (Lp.aestronglyMeasurable u).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have hint_y : IntervalIntegrable (fun s ↦ y s * y s) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.mono' (integrable_const (‖y‖ * ‖y‖)) ((hmeas y).mul (hmeas y)) ?_
      filter_upwards [ae_abs_le_norm_Ioc y] with s hs
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hs hs (abs_nonneg _) (norm_nonneg y)
    have hint_xy : IntervalIntegrable (fun s ↦ x s * y s) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.mono' (integrable_const (‖x‖ * ‖y‖)) ((hmeas x).mul (hmeas y)) ?_
      filter_upwards [ae_abs_le_norm_Ioc x, ae_abs_le_norm_Ioc y] with s hsx hsy
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hsx hsy (abs_nonneg _) (norm_nonneg x)
    have hint_Kxy : IntervalIntegrable (fun s ↦ K₀ x s * y s) volume 0 1 := by
      have hae : (fun s ↦ K₀ x s * y s) =ᵐ[μ₀]
          fun s ↦ fredholmLInfToCont (isGreensKernel_modelKappa r) x
            (Set.projIcc 0 1 zero_le_one s) * y s :=
        Filter.Eventually.mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
          (unitContToLInf_ae_eq (fredholmLInfToCont (isGreensKernel_modelKappa r) x)))
          fun s hs ↦ by
            change unitContToLInf (fredholmLInfToCont (isGreensKernel_modelKappa r) x) s * y s = _
            rw [hs]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.congr (Integrable.mono'
        (integrable_const (‖fredholmLInfToCont (isGreensKernel_modelKappa r) x‖ * ‖y‖))
        ((((fredholmLInfToCont (isGreensKernel_modelKappa r) x).continuous.comp
          continuous_projIcc).aestronglyMeasurable).mul (hmeas y)) ?_) hae.symm
      filter_upwards [ae_abs_le_norm_Ioc y] with s hsy
      simp only [Function.comp_def, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ hsy (abs_nonneg _) (norm_nonneg _)
      simpa only [Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (fredholmLInfToCont (isGreensKernel_modelKappa r) x) _
    have hzero_int : (∫ s in (0 : ℝ)..1, y s * y s) = 0 := by
      have h1 : (∫ s in (0 : ℝ)..1, y s * y s) =
          ∫ s in (0 : ℝ)..1, (μ * (x s * y s) - K₀ x s * y s) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        refine integral_congr_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
          (Lp.coeFn_sub (μ • x) (K₀ x)),
          ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
            (Lp.coeFn_smul μ x)] with s hsub hsmul
        have hyxs : y s = (μ • x - K₀ x) s := congrArg (fun u : UnitLInf ↦ u s) hyx
        rw [hyxs, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]; ring
      have h2 : (∫ s in (0 : ℝ)..1, K₀ y s * x s) =
          μ * ∫ s in (0 : ℝ)..1, x s * y s := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        refine integral_congr_ae ?_
        filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
          (Lp.coeFn_smul μ y)] with s hsmul
        have hys : K₀ y s = (μ • y) s := congrArg (fun u : UnitLInf ↦ u s) hy
        rw [hys, hsmul, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, intervalIntegral.integral_sub (hint_xy.const_mul μ) hint_Kxy,
        intervalIntegral.integral_const_mul]
      change (μ * ∫ s in (0 : ℝ)..1, x s * y s) -
        ∫ s in (0 : ℝ)..1, fredholmLInfOp (isGreensKernel_modelKappa r) x s * y s = 0
      rw [integral_fredholmLInfOp_modelKappa_symm r x y,
        show (∫ s in (0 : ℝ)..1, x s * fredholmLInfOp (isGreensKernel_modelKappa r) y s) =
          ∫ s in (0 : ℝ)..1, fredholmLInfOp (isGreensKernel_modelKappa r) y s * x s from
          intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _]
      change (μ * ∫ s in (0 : ℝ)..1, x s * y s) - ∫ s in (0 : ℝ)..1, K₀ y s * x s = 0
      rw [h2, sub_self]
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun s ↦ mul_self_nonneg (y s))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_y)] at hzero_int
    have hIoc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), y s = 0 :=
      hzero_int.mono fun s hs ↦ mul_self_eq_zero.mp hs
    have hIcc : ∀ᵐ s ∂unitMeasure, y s = 0 := by
      have hcongr : volume.restrict (Ioc (0 : ℝ) 1) = unitMeasure := by
        rw [unitMeasure_def, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      rwa [hcongr] at hIoc
    ext1
    filter_upwards [hIcc, Lp.coeFn_zero ℝ ⊤ unitMeasure] with s hs h0
    rw [hs, h0, Pi.zero_apply]
  have hw_re_eq : w.re = μ • z.re - K₀ z.re := by
    have h : w.re = (shiftedCLM K (μ : ℂ) z).re := rfl
    rw [shiftedCLM_apply, TauCeti.Complexification.sub_re,
      TauCeti.Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, sub_zero, complexify_apply_re] at h
    exact h
  have hw_im_eq : w.im = μ • z.im - K₀ z.im := by
    have h : w.im = (shiftedCLM K (μ : ℂ) z).im := rfl
    rw [shiftedCLM_apply, TauCeti.Complexification.sub_im,
      TauCeti.Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, zero_add, complexify_apply_im] at h
    exact h
  refine TauCeti.Complexification.ext ?_ ?_
  · exact hvanish z.re w.re hw_re hw_re_eq
  · exact hvanish z.im w.im hw_im hw_im_eq

private theorem isCompactOperator_complexify_modelKappa (r : ℕ) :
    IsCompactOperator (fredholmLInfOp (isGreensKernel_modelKappa r)).complexify := by
  let K₀ := fredholmLInfOp (isGreensKernel_modelKappa r)
  have h1 : ContinuousLinearMap.IsCollectivelyCompact ({K₀} : Set (UnitLInf →L[ℝ] UnitLInf)) :=
    (ContinuousLinearMap.isCollectivelyCompact_singleton_iff K₀).mpr
      (isCompactOperator_fredholmLInfOp (isGreensKernel_modelKappa r))
  exact h1.complexify.isCompactOperator (Set.mem_image_of_mem _ (mem_singleton K₀))

private theorem ofReal_modelEigenfun_ne_zero :
    TauCeti.Complexification.ofReal (unitContToLInf modelEigenfun) ≠ 0 := by
  intro h
  have hre := congrArg TauCeti.Complexification.re h
  rw [TauCeti.Complexification.ofReal_re, TauCeti.Complexification.zero_re] at hre
  exact modelEigenfun_ne_zero
    (norm_eq_zero.mp ((norm_unitContToLInf modelEigenfun).symm.trans (by rw [hre, norm_zero])))

/-- `(modelEigenval : ℂ) = 1 / π²` is a **simple** eigenvalue of the complexified model
Fredholm integral operator (`Section 5`, line 974): for any spectral cycle `C` isolating
`{(modelEigenval : ℂ)}`, the Riesz spectral subspace has complex dimension `1`. -/
theorem finrank_range_rieszProjection_modelKappa_eq_one (r : ℕ) {C : Cycle}
    (hC : ((fredholmLInfOp (isGreensKernel_modelKappa r)).complexify.toLinearMap.toPMap
      ⊤).IsSpectralCycle {(modelEigenval : ℂ)} C)
    (_h0tr : (0 : ℂ) ∉ Cycle.trace C) (_h0w : Cycle.windingNumber 0 C = 0) :
    Module.finrank ℂ (LinearMap.range
      (((fredholmLInfOp (isGreensKernel_modelKappa r)).complexify.toLinearMap.toPMap
        ⊤).rieszProjection C).toLinearMap) = 1 := by
  let K₀ := fredholmLInfOp (isGreensKernel_modelKappa r)
  let K := K₀.complexify
  let μ₀ : ℂ := (modelEigenval : ℂ)
  let e₀ : TauCeti.Complexification UnitLInf :=
    TauCeti.Complexification.ofReal (unitContToLInf modelEigenfun)
  have he₀_mem : e₀ ∈ iteratedKernel K μ₀ 1 := by
    rw [mem_iteratedKernel_iff, pow_one, shiftedCLM_apply,
      complexify_fredholmLInfOp_modelEigenfun r, sub_self]
  have hasc : HasAscent K μ₀ 1 := by
    rw [hasAscent_def]
    refine ⟨le_antisymm (fun z hz ↦ ?_) (iteratedKernel_mono K μ₀ (Nat.le_succ 1)), ?_⟩
    · rw [mem_iteratedKernel_iff] at hz ⊢
      exact eq_zero_of_sq_sub_smul_modelKappa r modelEigenval hz
    · intro k hk
      obtain rfl : k = 0 := by omega
      rw [iteratedKernel_zero, bot_lt_iff_ne_bot]
      intro hbot
      rw [hbot] at he₀_mem
      exact ofReal_modelEigenfun_ne_zero ((Submodule.mem_bot ℂ).mp he₀_mem)
  have hμ₀_ne : μ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr modelEigenval_ne_zero
  have hμ₀_spec : μ₀ ∈ spectrum ℂ K := by
    rw [← spectrum_toPMap_top]; exact hC.subset_spectrum (mem_singleton μ₀)
  have hW_eq : ({(modelEigenval : ℂ)} : Set ℂ) = spectrum ℂ K ∩ {μ₀} := by
    ext z; simp only [mem_singleton_iff, mem_inter_iff, μ₀]
    exact ⟨fun h ↦ ⟨h ▸ hμ₀_spec, h⟩, And.right⟩
  rw [range_rieszProjection_eq_generalizedEigenspace (isCompactOperator_complexify_modelKappa r)
    hμ₀_ne hasc hW_eq hC, generalizedEigenspace_def]
  have hker_eq : iteratedKernel K μ₀ 1 = Submodule.span ℂ ({e₀} : Set _) := by
    refine le_antisymm (fun z hz ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr he₀_mem)
    rw [mem_iteratedKernel_iff, pow_one, shiftedCLM_apply, sub_eq_zero] at hz
    have hz_re : K₀ z.re = modelEigenval • z.re := by
      have h := congrArg TauCeti.Complexification.re hz
      simpa [K, complexify_apply_re, μ₀, TauCeti.Complexification.real_smul_re] using h.symm
    have hz_im : K₀ z.im = modelEigenval • z.im := by
      have h := congrArg TauCeti.Complexification.im hz
      simpa [K, complexify_apply_im, μ₀, TauCeti.Complexification.real_smul_im] using h.symm
    obtain ⟨u_re, hu_re_eq, hu_re_eig⟩ :=
      exists_cont_eigenvector_of_fredholmLInfOp (isGreensKernel_modelKappa r)
        modelEigenval_ne_zero hz_re
    obtain ⟨u_im, hu_im_eq, hu_im_eig⟩ :=
      exists_cont_eigenvector_of_fredholmLInfOp (isGreensKernel_modelKappa r)
        modelEigenval_ne_zero hz_im
    obtain ⟨a, rfl⟩ := eq_smul_modelEigenfun_of_fredholmContOp r hu_re_eig
    obtain ⟨b, rfl⟩ := eq_smul_modelEigenfun_of_fredholmContOp r hu_im_eig
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · rw [TauCeti.Complexification.smul_re, TauCeti.Complexification.ofReal_re,
        TauCeti.Complexification.ofReal_im, smul_zero, sub_zero, ← hu_re_eq, map_smul]
    · rw [TauCeti.Complexification.smul_im, TauCeti.Complexification.ofReal_re,
        TauCeti.Complexification.ofReal_im, smul_zero, add_zero, ← hu_im_eq, map_smul]
  rw [hker_eq, finrank_span_singleton ofReal_modelEigenfun_ne_zero]

/-- Joint intended-domain non-vacuity witness: there exists an isolating spectral cycle `C`
around `(modelEigenval : ℂ)` avoiding `0` with zero winding number around `0`, on which the Riesz
subspace has complex dimension `1`. -/
theorem exists_isSpectralCycle_modelEigenval (r : ℕ) :
    ∃ C : Cycle,
      ((fredholmLInfOp (isGreensKernel_modelKappa r)).complexify.toLinearMap.toPMap
        ⊤).IsSpectralCycle {(modelEigenval : ℂ)} C ∧
      (0 : ℂ) ∉ Cycle.trace C ∧ Cycle.windingNumber 0 C = 0 ∧
      Module.finrank ℂ (LinearMap.range
        (((fredholmLInfOp (isGreensKernel_modelKappa r)).complexify.toLinearMap.toPMap
          ⊤).rieszProjection C).toLinearMap) = 1 := by
  let K := (fredholmLInfOp (isGreensKernel_modelKappa r)).complexify
  let μ₀ : ℂ := (modelEigenval : ℂ)
  have hμ₀_ne : μ₀ ≠ 0 := Complex.ofReal_ne_zero.mpr modelEigenval_ne_zero
  have hμ₀_spec : μ₀ ∈ spectrum ℂ K := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    let e₀ := TauCeti.Complexification.ofReal (unitContToLInf modelEigenfun)
    have h0 := DFunLike.congr_fun hunit.val_inv_mul e₀
    change (↑(hunit.unit⁻¹) :
      TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf)
      ((μ₀ • (1 : TauCeti.Complexification UnitLInf →L[ℂ] TauCeti.Complexification UnitLInf) - K)
        e₀) = e₀ at h0
    rw [sub_apply, smul_apply, one_apply_eq_self,
      complexify_fredholmLInfOp_modelEigenfun r, sub_self, map_zero] at h0
    exact ofReal_modelEigenfun_ne_zero h0.symm
  have hnot_acc : ¬ AccPt μ₀ (𝓟 (spectrum ℂ K)) := fun hacc ↦
    hμ₀_ne ((isCompactOperator_complexify_modelKappa r).eq_zero_of_accPt_spectrum hacc)
  rw [accPt_iff_frequently_nhdsNE, not_frequently] at hnot_acc
  obtain ⟨rad, hrad, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnot_acc)
  let ρ := min (rad / 2) (‖μ₀‖ / 2)
  have hρ0 : 0 < ρ := lt_min (half_pos hrad) (half_pos (norm_pos_iff.mpr hμ₀_ne))
  have hρr : ρ < rad := (min_le_left _ _).trans_lt (half_lt_self hrad)
  have hiso : Metric.ball μ₀ rad ∩ (K.toLinearMap.toPMap ⊤).spectrum = {μ₀} := by
    rw [spectrum_toPMap_top]; ext z; simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
    exact ⟨fun ⟨hzb, hzs⟩ ↦ by_contra fun hne ↦ hball (mem_ball.mpr hzb) hne hzs,
      fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hrad, hμ₀_spec⟩⟩
  have hC := LinearPMap.isSpectralCycle_circleCycle hiso hρ0 hρr
  have h0tr : (0 : ℂ) ∉ Cycle.trace (circleCycle μ₀ ρ) := by
    rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere, dist_zero_left]
    linarith [min_le_right (rad / 2) (‖μ₀‖ / 2)]
  have h0w : Cycle.windingNumber 0 (circleCycle μ₀ ρ) = 0 :=
    Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le
      (by rw [dist_comm, dist_zero_right]; linarith [min_le_right (rad / 2) (‖μ₀‖ / 2)])
  exact ⟨circleCycle μ₀ ρ, hC, h0tr, h0w,
    finrank_range_rieszProjection_modelKappa_eq_one r hC h0tr h0w⟩

/-! ## 3. Compiling Counterexamples for the Source Discrepancies -/

/-- **Erratum 1 (`Section 2`, lines 126--137):** For `r = 0`, piecewise `C^α` regularity with
`α = 1 > r` does not imply `IsGreensKernel 0` (`C^2` on `Ω₁`). Here
`κ₁(s, t) = (2/3)(s - t)^{3/2}` and `κ₂(s, t) = 0` are `C^1` on `Ω₁` and `Ω₂` and agree on the
diagonal, yet `∂²κ₁/∂s² = (1/2)(s - t)^{-1/2}` blows up as `s ↓ t`. -/
theorem erratum_alpha_gt_r_insufficient :
    let κ₁ : ℝ × ℝ → ℝ := fun p ↦ (2 / 3) * (p.1 - p.2) * Real.sqrt (p.1 - p.2)
    let κ₂ : ℝ × ℝ → ℝ := fun _ ↦ 0
    ContDiffOn ℝ 1 κ₁ omegaLower ∧ ContDiffOn ℝ 1 κ₂ omegaUpper ∧
      (∀ s ∈ unitIcc, κ₁ (s, s) = κ₂ (s, s)) ∧ ¬ IsGreensKernel 0 κ₁ κ₂ := by
  intro κ₁ κ₂
  let g : ℝ → ℝ := fun u ↦ (2 / 3) * u * Real.sqrt u
  have hg_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (Real.sqrt u) (Set.Ici 0) u := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hpos
    · rw [hasDerivWithinAt_iff_tendsto_slope, Real.sqrt_zero]
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨(3 * ε / 2) ^ 2, by positivity, ?_⟩
      intro x hx hdist
      have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx.2)
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      rw [slope_def_field, Real.dist_eq]
      have hsl : (g x - g 0) / (x - 0) - 0 = (2 / 3) * Real.sqrt x := by
        dsimp [g]; simp only [mul_zero, Real.sqrt_zero, sub_zero]; field_simp [hx0.ne']
      rw [hsl, abs_of_nonneg (by positivity)]
      have hsq : Real.sqrt x < 3 * ε / 2 := by
        rw [Real.sqrt_lt' (by positivity)]; exact hdist.2
      linarith
    · have hd1 : HasDerivAt (fun x ↦ (2 / 3) * x) (2 / 3) u := by
        simpa using (hasDerivAt_id u).const_mul ((2 : ℝ) / 3)
      have hd2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hpos.ne'
      refine (hd1.fun_mul hd2).congr_deriv (by
        have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hpos.le
        have hne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hne]; linarith) |>.hasDerivWithinAt
  have hg_cd : ContDiffOn ℝ 1 g (Set.Ici (0 : ℝ)) := by
    have hud := uniqueDiffOn_Ici (0 : ℝ)
    rw [show (1 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) from rfl,
      contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hud]
    have hderiv_eq : EqOn (iteratedDerivWithin 1 g (Set.Ici 0)) Real.sqrt (Set.Ici 0) :=
      fun u hu ↦ by
        rw [iteratedDerivWithin_one]; exact (hg_deriv u hu).derivWithin (hud u hu)
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · rw [iteratedDerivWithin_zero]
        exact ((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousOn
      · exact Real.continuous_sqrt.continuousOn.congr hderiv_eq
    · obtain rfl : j = 0 := by omega
      rw [iteratedDerivWithin_zero]
      exact fun u hu ↦ (hg_deriv u hu).differentiableWithinAt
  have hκ₁_cd : ContDiffOn ℝ 1 κ₁ omegaLower := by
    have heq : κ₁ = g ∘ fun p : ℝ × ℝ ↦ p.1 - p.2 := funext fun _ ↦ rfl
    rw [heq]
    exact hg_cd.comp (contDiff_fst.sub contDiff_snd).contDiffOn fun _ hp ↦ sub_nonneg.mpr hp.2.1
  refine ⟨hκ₁_cd, contDiffOn_const, fun s _ ↦ by simp [κ₁, κ₂], fun hκ ↦ ?_⟩
  have h1 : ∀ s ∈ Ioo (0 : ℝ) 1,
      partialDerivWithin2D 1 0 κ₁ omegaLower (s, 0) = Real.sqrt s := fun s hs ↦ by
    have hd_within :=
      hasDerivAt_partialDerivWithin2D_lower hκ (j := 0) (k := 0) (by omega) le_rfl hs
    simp only [partialDerivWithin2D_def, Nat.zero_add] at hd_within
    have hd_direct : HasDerivAt (fun x ↦ κ₁ (x, 0)) (Real.sqrt s) s := by
      have h := (hg_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      simpa [g, κ₁] using h
    exact hd_within.unique hd_direct
  have h2 : ∀ s ∈ Ioo (0 : ℝ) 1,
      partialDerivWithin2D 2 0 κ₁ omegaLower (s, 0) = 1 / (2 * Real.sqrt s) := fun s hs ↦ by
    have hd_within :=
      hasDerivAt_partialDerivWithin2D_lower hκ (j := 1) (k := 0) (by omega) le_rfl hs
    have hd_congr : HasDerivAt Real.sqrt (partialDerivWithin2D 2 0 κ₁ omegaLower (s, 0)) s :=
      hd_within.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx; exact (h1 x hx).symm)
    exact hd_congr.unique (Real.hasDerivAt_sqrt hs.1.ne')
  obtain ⟨M, _, hbd⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ omegaLower, |partialDerivWithin2D 2 0 κ₁ omegaLower p| ≤ M := by
    have hc := partialDerivWithin2D_continuousOn (j := 2) (k := 0) uniqueDiffOn_omegaLower hκ.1
      (by norm_num)
    exact ⟨max 0 (sSup ((fun p ↦ |partialDerivWithin2D 2 0 κ₁ omegaLower p|) '' omegaLower)),
      le_max_left 0 _, fun p hp ↦
        (le_csSup (isCompact_omegaLower.image_of_continuousOn hc.abs).bddAbove ⟨p, hp, rfl⟩).trans
          (le_max_right 0 _)⟩
  let s₀ : ℝ := min (1 / 2) ((2 * (M + 1))⁻¹ ^ 2)
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hle_M : 1 / (2 * Real.sqrt s₀) ≤ M := by
    have h := hbd (s₀, 0) ⟨le_rfl, hs₀.1.le, hs₀.2.le⟩
    rw [h2 s₀ hs₀, abs_of_nonneg (by positivity)] at h; exact h
  have hsqrt_le : 2 * Real.sqrt s₀ ≤ (M + 1)⁻¹ := by
    have h1 := Real.sqrt_le_sqrt (min_le_right (1 / 2) ((2 * (M + 1))⁻¹ ^ 2))
    rw [Real.sqrt_sq (by positivity)] at h1
    linarith [show 2 * (2 * (M + 1))⁻¹ = (M + 1)⁻¹ by field_simp]
  have hgt_M : M + 1 ≤ 1 / (2 * Real.sqrt s₀) := by
    rw [one_div, ← inv_inv (M + 1)]
    exact inv_anti₀ (by positivity) hsqrt_le
  linarith

private theorem iteratedFDerivWithin_clm_eq_zero {L : (ℝ × ℝ) →L[ℝ] ℝ} {S : Set (ℝ × ℝ)}
    (hs : UniqueDiffOn ℝ S) {p : ℝ × ℝ} (hp : p ∈ S) :
    ∀ n : ℕ, 2 ≤ n → iteratedFDerivWithin ℝ n L S p = 0
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    have h1 : EqOn (iteratedFDerivWithin ℝ 1 L S)
        (fun _ ↦ (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).symm L) S := fun q hq ↦ by
      ext m
      rw [iteratedFDerivWithin_one_apply (hs q hq)]
      exact congrArg (fun M : (ℝ × ℝ) →L[ℝ] ℝ ↦ M (m 0))
        ((L.hasFDerivAt.hasFDerivWithinAt (s := S)).fderivWithin (hs q hq))
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    simp [fderivWithin_congr h1 (h1 hp), fderivWithin_const_apply]
  | n + 3, _ => by
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    have hprev : EqOn (iteratedFDerivWithin ℝ (n + 2) L S) (fun _ ↦ 0) S := fun q hq ↦
      iteratedFDerivWithin_clm_eq_zero hs hq (n + 2) (by omega)
    simp [fderivWithin_congr hprev (hprev hp), fderivWithin_const_apply]

/-- **Erratum 2a ((4), Section 2, line 226):** For `r = 0`, `κ₁(s, t) = s - t`,
`κ₂(s, t) = t - s`, and `x = 1`, we have `C_κ = 1` and `‖x‖∞ = 1`, yet `|(K x)''(1/2)| = 2 > 1`,
showing the missing factor `3` in (4) (repaired in
`abs_iteratedDerivWithin_fredholmContOp_le_three`). -/
theorem erratum_eq004_constant_counterexample :
    let L₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ
    let L₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
    let x : C(unitIcc, ℝ) := 1
    ∃ hκ : IsGreensKernel 0 L₁ L₂,
      greensKernelConst 0 L₁ L₂ = 1 ∧ ‖x‖ = 1 ∧
      |iteratedDerivWithin 2
        (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u)) unitIcc (1 / 2)| = 2 := by
  intro L₁ L₂ x
  have hκ : IsGreensKernel 0 L₁ L₂ :=
    ⟨L₁.contDiff.contDiffOn, L₂.contDiff.contDiffOn, fun s _ ↦ by simp [L₁, L₂]⟩
  have hbd_clm : ∀ (L : (ℝ × ℝ) →L[ℝ] ℝ) {S : Set (ℝ × ℝ)}, UniqueDiffOn ℝ S →
      (∀ p ∈ S, |L p| ≤ 1) → |L (1, 0)| ≤ 1 → |L (0, 1)| ≤ 1 →
      ∀ {j k : ℕ}, j + k ≤ 2 →
        sSup ((fun p ↦ |partialDerivWithin2D j k L S p|) '' S) ≤ 1 := by
    intro L S hs h0 h10 h01 j k hjk
    refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨p, hp, rfl⟩
    dsimp only
    by_cases h2 : 2 ≤ j + k
    · rw [partialDerivWithin2D_def, iteratedFDerivWithin_clm_eq_zero hs hp (j + k) h2]; simp
    · rcases j with _ | _ | j <;> rcases k with _ | _ | k
      · simpa [partialDerivWithin2D_def] using h0 p hp
      · rw [partialDerivWithin2D_def, iteratedFDerivWithin_one_apply (hs p hp)]
        change |(fderivWithin ℝ (⇑L) S p) (0, 1)| ≤ 1
        rw [congrArg (fun M : (ℝ × ℝ) →L[ℝ] ℝ ↦ M (0, 1))
          ((L.hasFDerivAt.hasFDerivWithinAt (s := S)).fderivWithin (hs p hp))]
        exact h01
      · omega
      · rw [partialDerivWithin2D_one_zero hs hp L.hasFDerivAt]; exact h10
      · omega
      · omega
      · omega
      · omega
      · omega
  have hC_le : greensKernelConst 0 L₁ L₂ ≤ 1 := by
    change max 0 (((Finset.range (2 * 0 + 3) ×ˢ Finset.range (2 * 0 + 3)).filter
        (fun jk ↦ jk.1 + jk.2 ≤ 2 * 0 + 2)).sup'
      ⟨(0, 0), by simp⟩ fun jk ↦
        max (sSup ((fun p ↦ |partialDerivWithin2D jk.1 jk.2 L₁ omegaLower p|) '' omegaLower))
          (sSup ((fun p ↦ |partialDerivWithin2D jk.1 jk.2 L₂ omegaUpper p|) '' omegaUpper))) ≤ 1
    refine max_le zero_le_one (Finset.sup'_le _ _ fun jk hjk ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjk
    refine max_le
      (hbd_clm L₁ uniqueDiffOn_omegaLower
        (fun p hp ↦ by simp [L₁, abs_of_nonneg (sub_nonneg.mpr hp.2.1)]; linarith [hp.1, hp.2.2])
        (by simp [L₁]) (by simp [L₁]) hjk.2)
      (hbd_clm L₂ uniqueDiffOn_omegaUpper
        (fun p hp ↦ by simp [L₂, abs_of_nonneg (sub_nonneg.mpr hp.2.1)]; linarith [hp.1, hp.2.2])
        (by simp [L₂]) (by simp [L₂]) hjk.2)
  have hC_ge : 1 ≤ greensKernelConst 0 L₁ L₂ := by
    have h := (abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 0) (k := 0) (by norm_num)).1
      (1, 0) ⟨le_rfl, zero_le_one, le_rfl⟩
    simpa [partialDerivWithin2D_def, L₁] using h
  have hhalf : (1 / 2 : ℝ) ∈ unitIcc := by norm_num
  have hd2 : iteratedDerivWithin 2
      (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u)) unitIcc (1 / 2) = 2 := by
    rw [iteratedDerivWithin_two_fredholmContOp hκ x hhalf,
      partialDerivWithin2D_one_zero uniqueDiffOn_omegaLower ⟨by norm_num, le_rfl, by norm_num⟩
        L₁.hasFDerivAt,
      partialDerivWithin2D_one_zero uniqueDiffOn_omegaUpper ⟨by norm_num, le_rfl, by norm_num⟩
        L₂.hasFDerivAt]
    have hlow0 : (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        partialDerivWithin2D 2 0 L₁ omegaLower (1 / 2, t) *
          x (Set.projIcc 0 1 zero_le_one t)) = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      rw [partialDerivWithin2D_def,
        iteratedFDerivWithin_clm_eq_zero uniqueDiffOn_omegaLower ⟨ht.1, ht.2, by norm_num⟩ 2
          (by norm_num)]
      simp
    have hupp0 : (∫ t in (1 / 2 : ℝ)..1,
        partialDerivWithin2D 2 0 L₂ omegaUpper (1 / 2, t) *
          x (Set.projIcc 0 1 zero_le_one t)) = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      rw [partialDerivWithin2D_def,
        iteratedFDerivWithin_clm_eq_zero uniqueDiffOn_omegaUpper ⟨by norm_num, ht.1, ht.2⟩ 2
          (by norm_num)]
      simp
    rw [hlow0, hupp0]; simp [L₁, L₂, x]; norm_num
  exact ⟨hκ, le_antisymm hC_le hC_ge, norm_one, by rw [hd2]; norm_num⟩

/-- **Erratum 2b (`Section 2`, lines 231--232):** For `r = 1`, `κ₁(s, t) = s t`,
`κ₂(s, t) = (s² + t²) / 2`, and `x = 1`, we have `(K x)(s) = s² / 2 - s³ / 6 + 1 / 6` so
`(K x)'''(1/2) = -1`, whereas the compiled jump formula
`2 * (∂²κ₁/∂s² - ∂²κ₂/∂s²)(1/2, 1/2) * x(1/2)` evaluates to `-2`. -/
theorem erratum_third_deriv_jump_counterexample :
    let κ₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
    let κ₂ : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2 ^ 2) / 2
    let x : C(unitIcc, ℝ) := 1
    ∃ hκ : IsGreensKernel 1 κ₁ κ₂,
      iteratedDerivWithin 3
          (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u)) unitIcc (1 / 2) = -1 ∧
        2 * (partialDerivWithin2D 2 0 κ₁ omegaLower (1 / 2, 1 / 2) -
          partialDerivWithin2D 2 0 κ₂ omegaUpper (1 / 2, 1 / 2)) *
          x ⟨1 / 2, by norm_num⟩ = -2 := by
  intro κ₁ κ₂ x
  have hκ : IsGreensKernel 1 κ₁ κ₂ :=
    ⟨(contDiff_fst.mul contDiff_snd).contDiffOn,
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const 2 |>.contDiffOn,
      fun s _ ↦ by simp only [κ₁, κ₂]; ring⟩
  have hval : EqOn (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u))
      (fun u : ℝ ↦ u ^ 2 / 2 - u ^ 3 / 6 + 1 / 6) unitIcc := by
    intro u hu
    dsimp only
    rw [Set.projIcc_of_mem zero_le_one hu, fredholmContOp_apply]
    have hint : IntervalIntegrable
        (fun t ↦ greensPiecewiseKernel κ₁ κ₂ u t * x (Set.projIcc 0 1 zero_le_one t)) volume 0 1 :=
      (((continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht; exact ⟨hu, ht⟩).mul
        (x.continuous.comp continuous_projIcc).continuousOn).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl hu))))
      (hint.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hu)) right_mem_uIcc))]
    have hL : (∫ t in (0 : ℝ)..u,
        greensPiecewiseKernel κ₁ κ₂ u t * x (Set.projIcc 0 1 zero_le_one t)) =
        u * (u ^ 2 / 2) := by
      have hcongr : (∫ t in (0 : ℝ)..u,
          greensPiecewiseKernel κ₁ κ₂ u t * x (Set.projIcc 0 1 zero_le_one t)) =
          u * ∫ t in (0 : ℝ)..u, t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hu.1] at ht; rw [greensPiecewiseKernel_of_le _ _ ht.2]; simp [κ₁, x]
      rw [hcongr, integral_id]; ring
    have hU : (∫ t in u..1,
        greensPiecewiseKernel κ₁ κ₂ u t * x (Set.projIcc 0 1 zero_le_one t)) =
        (u ^ 2 * (1 - u) + (1 - u ^ 3) / 3) / 2 := by
      have hcongr : (∫ t in u..1,
          greensPiecewiseKernel κ₁ κ₂ u t * x (Set.projIcc 0 1 zero_le_one t)) =
          (∫ _ in u..1, u ^ 2 / 2) + (∫ t in u..1, t ^ 2) / 2 := by
        rw [← intervalIntegral.integral_div,
          ← intervalIntegral.integral_add intervalIntegrable_const
            ((continuous_pow 2).intervalIntegrable u 1 |>.div_const 2)]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hu.2] at ht
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · simp [greensPiecewiseKernel_diag, κ₁, x]; ring
        · rw [greensPiecewiseKernel_of_gt _ _ hlt]; simp [κ₂, x]; ring
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, integral_pow]
      norm_num; ring
    rw [hL, hU]; ring
  have hd3 : iteratedDerivWithin 3
      (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u)) unitIcc (1 / 2) = -1 := by
    have hhalf : (1 / 2 : ℝ) ∈ unitIcc := by norm_num
    rw [iteratedDerivWithin_congr hval hhalf]
    have hd1 : ∀ s ∈ unitIcc,
        iteratedDerivWithin 1 (fun u : ℝ ↦ u ^ 2 / 2 - u ^ 3 / 6 + 1 / 6) unitIcc s =
          s - s ^ 2 / 2 := fun s hs ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - u ^ 3 / 6 + 1 / 6) (s - s ^ 2 / 2) s :=
        ((((hasDerivAt_pow 2 s).div_const 2).fun_sub
          ((hasDerivAt_pow 3 s).div_const 6)).add_const (1 / 6)).congr_deriv (by ring)
      rw [iteratedDerivWithin_one, hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_unitIcc s hs)]
    have hd2 : ∀ s ∈ unitIcc,
        iteratedDerivWithin 2 (fun u : ℝ ↦ u ^ 2 / 2 - u ^ 3 / 6 + 1 / 6) unitIcc s = 1 - s :=
      fun s hs ↦ by
        rw [iteratedDerivWithin_succ, derivWithin_congr hd1 (hd1 s hs)]
        have hd : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - s) s :=
          ((hasDerivAt_id s).fun_sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)
        exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_unitIcc s hs)
    rw [iteratedDerivWithin_succ, derivWithin_congr hd2 (hd2 _ hhalf)]
    have hd : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) (1 / 2 : ℝ) :=
      (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_unitIcc _ hhalf)]; norm_num
  have hp_low : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ omegaLower := ⟨by norm_num, le_rfl, by norm_num⟩
  have hp_upp : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ omegaUpper := ⟨by norm_num, le_rfl, by norm_num⟩
  have h20_1 : partialDerivWithin2D 2 0 κ₁ omegaLower (1 / 2, 1 / 2) = 0 := by
    rw [partialDerivWithin2D_two_zero uniqueDiffOn_omegaLower (hκ.1.of_le (by norm_num)) hp_low
      (fun p hp ↦ by
        have hf : HasFDerivAt κ₁
            (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
          hasFDerivAt_fst.fun_mul hasFDerivAt_snd
        rw [partialDerivWithin2D_one_zero uniqueDiffOn_omegaLower hp hf]; simp)
      hasFDerivAt_snd]; simp
  have h20_2 : partialDerivWithin2D 2 0 κ₂ omegaUpper (1 / 2, 1 / 2) = 1 := by
    rw [partialDerivWithin2D_two_zero uniqueDiffOn_omegaUpper (hκ.2.1.of_le (by norm_num)) hp_upp
      (fun p hp ↦ by
        have hsq1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
            ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
          simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
        have hsq2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
            ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
          simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
        have hf : HasFDerivAt κ₂
            (p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
          refine (((hsq1.fun_add hsq2).const_mul ((2 : ℝ)⁻¹)).congr_of_eventuallyEq
            (Eventually.of_forall fun y ↦ by simp [κ₂]; ring)).congr_fderiv ?_
          ext <;> simp
        rw [partialDerivWithin2D_one_zero uniqueDiffOn_omegaUpper hp hf]; simp)
      hasFDerivAt_fst]
    simp
  refine ⟨hκ, hd3, ?_⟩
  rw [h20_1, h20_2]; simp [x]

/-- **Erratum 3 ((18)--(22), lines 398, 401, 412, 415):** On
`(Fin 2 → ℂ, ‖·‖∞)`, the oblique projection `E(v) = (v₀ + 2 v₁, 0)` is idempotent with
`‖u - E u‖ = 2 > 1 = dist(u, range E)` at `u = (0, 1)`, showing that `‖1 - E‖` (together with
`‖φ_n‖` for non-unit eigenvectors and reversed `directedGap` in
(19)/(22)) cannot be omitted (repaired in
`norm_sub_proj_le_mul_directedGap` and `BanachOsborn.lean`). -/
theorem erratum_oblique_projection_norm_counterexample :
    ∃ (E : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) (u : Fin 2 → ℂ),
      IsIdempotentElem E ∧
      ‖u - E u‖ = 2 ∧
      pointSubspaceDist u (LinearMap.range E.toLinearMap) = 1 ∧
      pointSubspaceDist u (LinearMap.range E.toLinearMap) < ‖u - E u‖ := by
  let E : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 +
      (2 : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).smulRight
      (Pi.single (0 : Fin 2) (1 : ℂ))
  let u : Fin 2 → ℂ := Pi.single (1 : Fin 2) (1 : ℂ)
  have hE_apply : ∀ v : Fin 2 → ℂ, E v = Pi.single (0 : Fin 2) (v 0 + 2 * v 1) := fun v ↦ by
    ext i; fin_cases i <;> simp [E]
  have hE_idem : IsIdempotentElem E := by
    rw [IsIdempotentElem]; ext v i
    rw [mul_apply_eq_comp, hE_apply v, hE_apply]; simp
  have hEu : E u = Pi.single (0 : Fin 2) (2 : ℂ) := by rw [hE_apply]; simp [u]
  have hdiff_norm : ‖u - E u‖ = 2 := by
    rw [Pi.norm_def]
    have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ‖(u - E u) i‖₊) = (2 : NNReal) := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
      · fin_cases i <;> simp [hEu, u]
      · exact (Finset.le_sup (f := fun i : Fin 2 ↦ ‖(u - E u) i‖₊)
          (Finset.mem_univ (0 : Fin 2))).trans_eq' (by simp [hEu, u])
    rw [hsup]; norm_num
  have hdist : pointSubspaceDist u (LinearMap.range E.toLinearMap) = 1 := by
    rw [pointSubspaceDist_def]
    refine le_antisymm ?_ ?_
    · refine (Metric.infDist_le_dist_of_mem
          (LinearMap.range E.toLinearMap).zero_mem).trans_eq ?_
      rw [dist_zero_right, Pi.norm_def]
      have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ‖u i‖₊) = (1 : NNReal) := by
        refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
        · fin_cases i <;> simp [u]
        · exact (Finset.le_sup (f := fun i : Fin 2 ↦ ‖u i‖₊)
            (Finset.mem_univ (1 : Fin 2))).trans_eq' (by simp [u])
      rw [hsup]; norm_num
    · refine (Metric.le_infDist ⟨0, (LinearMap.range E.toLinearMap).zero_mem⟩).mpr ?_
      rintro y ⟨v, rfl⟩
      rw [dist_eq_norm]
      have hy1 : (E.toLinearMap v) 1 = 0 := by
        change (E v) 1 = 0; rw [hE_apply]; simp
      have h1 : (1 : ℝ) ≤ ‖(u - E.toLinearMap v) 1‖ := by
        rw [Pi.sub_apply, hy1, sub_zero]; simp [u]
      exact h1.trans (norm_le_pi_norm (u - E.toLinearMap v) 1)
  exact ⟨E, u, hE_idem, hdiff_norm, hdist, by linarith⟩

/-! ## 3. Insufficiency of `IsGreensKernel 0` (`C^2`) for `O(h^4)` at `r = 0` -/

/-- **Formalization note (Lemma 4.8 / Theorem 4.10, `SKS-GR-ASR_v3.tex`, lines 903--952,
`r = 0`):** There exist a `C^2` Green's kernel (`IsGreensKernel 0 κ₁ κ₂`) and a smooth
`x ∈ C^∞([0, 1])` such that no constant `C` satisfies `‖K (I - Q_n) K (I - Q_n) x‖ ≤ C h⁴` for all
`n ≥ 1`, proving that piecewise-`C^1` regularity of `∂_{ss} κ_i` (Kulkarni--Nidhin
Proposition 3.7) is genuinely required at `r = 0`. -/
theorem erratum_r0_c2_insufficient_for_oh4 :
    ∃ (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreensKernel 0 κ₁ κ₂) (x : C(unitIcc, ℝ)),
      ContDiffOn ℝ ⊤ (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc ∧
      ¬ ∃ C : ℝ, ∀ (n : ℕ) (hn : 1 ≤ n),
        ‖(fredholmLInfOp hκ)
          ((1 - interpProjUnitLInf n 0 hn)
            (unitContToLInf (fredholmLInfToCont hκ
              ((1 - interpProjUnitLInf n 0 hn) (unitContToLInf x)))))‖ ≤
          C * (meshStep n) ^ 4 := by
  obtain ⟨κ₁, κ₂, hκ, x, hx_cd, hlb⟩ := r0Counterexample_lower_bound
  refine ⟨κ₁, κ₂, hκ, x, hx_cd, ?_⟩
  rintro ⟨C, hC⟩
  have hpow_cubic : ∀ m : ℕ, (m : ℝ) ^ 3 ≤ 100 * (2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => norm_num
    | succ k ih =>
      by_cases hk : k ≤ 4
      · interval_cases k <;> norm_num
      · have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast Nat.lt_of_not_le hk
        have hstep : ((k : ℝ) + 1) ^ 3 ≤ 2 * (k : ℝ) ^ 3 := by
          have hk4 : 0 ≤ (k : ℝ) - 4 := by linarith
          nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk4 (sq_nonneg (k : ℝ)),
            mul_nonneg hk4 (by positivity : (0 : ℝ) ≤ k)]
        push_cast
        rw [pow_succ' (2 : ℝ) k]
        linarith
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨q, hq⟩ := exists_nat_gt (100 * M * (2 * Real.pi) ^ 3 / 800)
  let n : ℕ := 2 ^ (q + 1)
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (by norm_num)
  have h1 := (hlb q).trans (hC n hn)
  have hh : 0 < meshStep n := meshStep_pos hn
  have hh_pow : (meshStep n) ^ 3 ≠ 0 := (pow_pos hh 3).ne'
  have hpi : 0 < (2 * Real.pi) ^ 3 := by positivity
  have hq1 : (0 : ℝ) < q + 1 := by positivity
  have h2 : 800 * (meshStep n) ^ 3 / ((q + 1 : ℝ) ^ 2 * (2 * Real.pi) ^ 3) ≤
      (M * meshStep n) * (meshStep n) ^ 3 := by
    refine h1.trans ?_
    rw [mul_assoc, show meshStep n * (meshStep n) ^ 3 = (meshStep n) ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hh.le 4)
  have h3 : 800 / ((q + 1 : ℝ) ^ 2 * (2 * Real.pi) ^ 3) ≤ M * meshStep n := by
    have hdiv := div_le_div_of_nonneg_right h2 (pow_nonneg hh.le 3)
    have hL : (800 * (meshStep n) ^ 3 / ((q + 1 : ℝ) ^ 2 * (2 * Real.pi) ^ 3)) /
        (meshStep n) ^ 3 = 800 / ((q + 1 : ℝ) ^ 2 * (2 * Real.pi) ^ 3) := by
      field_simp [hh_pow]
    have hR : ((M * meshStep n) * (meshStep n) ^ 3) / (meshStep n) ^ 3 = M * meshStep n := by
      field_simp [hh_pow]
    linarith
  have h4 : 800 ≤ M * (2 * Real.pi) ^ 3 * ((q + 1 : ℝ) ^ 2 / (2 : ℝ) ^ (q + 1)) := by
    have hm_eq : meshStep n = ((2 : ℝ) ^ (q + 1))⁻¹ := by
      rw [meshStep_def]; dsimp [n]; push_cast; rw [one_div]
    rw [hm_eq] at h3
    have hden : 0 < (q + 1 : ℝ) ^ 2 * (2 * Real.pi) ^ 3 := by positivity
    rw [div_le_iff₀ hden] at h3
    nlinarith [div_eq_mul_inv ((q + 1 : ℝ) ^ 2) ((2 : ℝ) ^ (q + 1))]
  have hcub := hpow_cubic (q + 1)
  have hfrac : (q + 1 : ℝ) ^ 2 / (2 : ℝ) ^ (q + 1) ≤ 100 / (q + 1 : ℝ) := by
    push_cast at hcub ⊢
    rw [div_le_div_iff₀ (by positivity) hq1]
    nlinarith
  have h5 : 800 ≤ M * (2 * Real.pi) ^ 3 * (100 / (q + 1 : ℝ)) :=
    h4.trans (mul_le_mul_of_nonneg_left hfrac (by positivity))
  have h6 : 800 * (q + 1 : ℝ) ≤ 100 * M * (2 * Real.pi) ^ 3 := by
    have := (mul_le_mul_of_nonneg_right h5 hq1.le)
    field_simp [hq1.ne'] at this
    linarith
  have h7 : 100 * M * (2 * Real.pi) ^ 3 < 800 * (q + 1 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 800)] at hq
    linarith
  linarith

end Papers.arxiv_2602_16191
