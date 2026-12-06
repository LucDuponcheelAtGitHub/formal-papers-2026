module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li,
   Yunxiao Chen, Chengchun Shi, "Learning Perturbations to Extrapolate Your LLM",
   arXiv:2605.13284 (v1), https://arxiv.org/abs/2605.13284. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13284.Model
public import Papers.arxiv_2605_13284.FisherConsistency
public import Papers.arxiv_2605_13284.IdentifiableAsymptotics
public import Papers.arxiv_2605_13284.OverparametrizedConsistency
public import Papers.arxiv_2605_13284.ErrataModels
public import Papers.arxiv_2605_13284.GaussianModel
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Counterexample to Unguarded Envelope / EVT Regularity Assumptions (`arXiv:2605.13284v1`)

This module formalizes `erratum_regularity_envelope_counterexample`, showing on
`EuclideanSpace ℝ (Fin 1)` with compact `Γ = Metric.closedBall 0 1`,
open `Γ₀ = Metric.ball 0 (1 / 2)`, normalized product-Gaussian `ContinuousPerturbModel`
(`d = 1, L = 2, K = 1, r = 1`), and i.i.d. observation process `(gpmP 1, gpmZ 1, gpmMu 1)`
satisfying `HasPerturbedDGP` at `γ₀ = 0`:

1. `AssCompact`, `AssIdentify` (`Γ* = {0}`), `AssFiniVar` (`Σ(0) = !![2]`), full-rank
   `popHessian envModel (gpmMu 1) 0 = -id`, and pointwise $C^1$ differentiability, measurability,
   and `L²(μ)` integrability of both `ψ(γ; ·)` and `ψ'(γ; ·)` at every `γ` all hold.
2. Nevertheless, unamended `ass: reg_psi` (`arxiv_main.tex:1335-1341`), `ass: smooth`
   (`arxiv_main.tex:1352-1358`), and `ass: smooth_J` (`arxiv_main.tex:493-499`) — which omit the
   `%`-commented uniform dominating integrable envelopes and invoke the extreme value theorem at
   `arxiv_main.tex:1507-1508, 1575` — do not yield dominated expectations, continuity or
   differentiability of `∇J`, or the uniform law of large numbers
   `sup_{γ ∈ Γ} ‖Ψ_n(γ) - ∇J(γ)‖ →p 0`: here `‖∇J(γ_k)‖ → ∞` along `γ_k → 0` inside `Γ₀`,
   all three repaired assumptions `AssRegPsi`, `AssSmooth`, and `AssSmoothJ` fail (even for
   arbitrary `Γ₀, ψ', D, D'`), and `P({ω | ∃ γ ∈ Γ, ε ≤ ‖Ψ_n(γ) - ∇J(γ)‖}) = 1` for all `n ≥ 1`
   and `ε > 0`.

## Source correspondence

* `ass: smooth_J` (`arxiv_main.tex:493-499`), `ass: reg_psi` (`arxiv_main.tex:1335-1341`),
  `ass: smooth` (`arxiv_main.tex:1352-1358`), `thm: consistency` (`arxiv_main.tex:1507-1512`),
  `thm: normality` (`arxiv_main.tex:1575`), `thm: consistency_2` (`arxiv_main.tex:1618-1623`) ↦
  `erratum_regularity_envelope_counterexample` (repaired in `AssRegPsi`, `AssSmooth`, `AssSmoothJ`)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology InnerProductSpace

namespace Papers.arxiv_2605_13284

section EnvelopeCounterexample

private def e₀1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

private def p₀1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).toContinuousLinearMap

private lemma p₀1_apply (v : EuclideanSpace ℝ (Fin 1)) : p₀1 v = v 0 := by rfl

private lemma toLp1_eq_smul (a : ℝ) : WithLp.toLp 2 ![a] = a • e₀1 := by
  ext i; fin_cases i; simp [e₀1]

private lemma norm_smul_e₀1 (a : ℝ) : ‖a • e₀1‖ = |a| := by
  have he : ‖e₀1‖ = 1 := by simp [e₀1, EuclideanSpace.norm_eq]
  rw [norm_smul, Real.norm_eq_abs, he, mul_one]

private lemma toDual_smul_e₀1 (a : ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (a • e₀1) = a • p₀1 := by
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, PiLp.smul_apply, smul_eq_mul, e₀1,
    Matrix.cons_val_zero, mul_one, RCLike.inner_apply, conj_trivial, smul_apply, p₀1_apply]
  ring

private def envMean (θ u : ℝ) : ℝ := θ + Real.arctan (θ ^ 3 * Real.exp (4 * u ^ 2))

private def envMeanDeriv (θ u : ℝ) : ℝ :=
  1 + 3 * θ ^ 2 * Real.exp (4 * u ^ 2) / (1 + (θ ^ 3 * Real.exp (4 * u ^ 2)) ^ 2)

private def envMeanDeriv2 (θ u : ℝ) : ℝ :=
  6 * θ * Real.exp (4 * u ^ 2) * (1 - 2 * (θ ^ 3 * Real.exp (4 * u ^ 2)) ^ 2) /
    (1 + (θ ^ 3 * Real.exp (4 * u ^ 2)) ^ 2) ^ 2

private lemma envMean_hasDerivAt (θ u : ℝ) :
    HasDerivAt (fun x ↦ envMean x u) (envMeanDeriv θ u) θ := by
  have hg : HasDerivAt (fun x : ℝ ↦ x ^ 3 * Real.exp (4 * u ^ 2))
      (3 * θ ^ 2 * Real.exp (4 * u ^ 2)) θ := by
    simpa using (hasDerivAt_pow 3 θ).mul_const (Real.exp (4 * u ^ 2))
  have ha := (Real.hasDerivAt_arctan (θ ^ 3 * Real.exp (4 * u ^ 2))).comp θ hg
  refine ((hasDerivAt_id θ).add ha).congr_deriv ?_
  dsimp only [envMeanDeriv]; ring

private lemma envMeanDeriv_hasDerivAt (θ u : ℝ) :
    HasDerivAt (fun x ↦ envMeanDeriv x u) (envMeanDeriv2 θ u) θ := by
  let E := Real.exp (4 * u ^ 2)
  have hnum : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 * E) (6 * θ * E) θ := by
    have h2 := ((hasDerivAt_pow 2 θ).const_mul (3 : ℝ)).mul_const E
    refine h2.congr_deriv ?_; ring
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + (x ^ 3 * E) ^ 2) (6 * θ ^ 5 * E ^ 2) θ := by
    have hg : HasDerivAt (fun x : ℝ ↦ x ^ 3 * E) (3 * θ ^ 2 * E) θ := by
      simpa using (hasDerivAt_pow 3 θ).mul_const E
    have hsq := (hg.pow 2).const_add 1
    refine hsq.congr_deriv ?_; ring
  have hdiv := hnum.div hden (by positivity)
  refine ((hasDerivAt_const θ (1 : ℝ)).add hdiv).congr_deriv ?_
  dsimp only [envMeanDeriv2, E]; simp only [zero_add]
  have hp : 1 + (θ ^ 3 * Real.exp (4 * u ^ 2)) ^ 2 ≠ 0 := by positivity
  field_simp [hp]; ring

private lemma envMean_abs_le (θ u : ℝ) : |envMean θ u| ≤ |θ| + 2 := by
  have ha : |Real.arctan (θ ^ 3 * Real.exp (4 * u ^ 2))| ≤ 2 := by
    rw [abs_le]
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (θ ^ 3 * Real.exp (4 * u ^ 2))],
      (Real.arctan_lt_pi_div_two _).le.trans hpi⟩
  exact (abs_add_le _ _).trans (add_le_add le_rfl ha)

private lemma envMeanDeriv_one_le (θ u : ℝ) : 1 ≤ envMeanDeriv θ u := by
  dsimp only [envMeanDeriv]
  have hnn : 0 ≤ 3 * θ ^ 2 * Real.exp (4 * u ^ 2) / (1 + (θ ^ 3 * Real.exp (4 * u ^ 2)) ^ 2) := by
    positivity
  linarith

private lemma envMeanDeriv_abs_le (θ u : ℝ) :
    |envMeanDeriv θ u| ≤ if θ = 0 then 1 else 1 + 3 / (2 * |θ|) := by
  by_cases hθ : θ = 0
  · subst hθ; simp [envMeanDeriv]
  · simp only [hθ, ↓reduceIte]
    have hnn := envMeanDeriv_one_le θ u
    rw [abs_of_nonneg (by linarith)]
    let E := Real.exp (4 * u ^ 2)
    let g := |θ| ^ 3 * E
    have hE : 0 < E := Real.exp_pos _
    have hg : 0 ≤ g := by positivity
    have h2g : 2 * g ≤ 1 + g ^ 2 := by nlinarith [sq_nonneg (g - 1)]
    have hden : 1 + g ^ 2 = 1 + (θ ^ 3 * E) ^ 2 := by
      dsimp only [g]; rw [mul_pow, ← abs_pow, sq_abs]; ring
    have hnum : 3 * θ ^ 2 * E = (3 / |θ|) * g := by
      dsimp only [g]; rw [← sq_abs θ, pow_succ |θ| 2]
      have ha : |θ| ≠ 0 := abs_ne_zero.mpr hθ
      field_simp [ha]
    dsimp only [envMeanDeriv]
    rw [hnum, ← hden]
    have hle : (3 / |θ|) * g / (1 + g ^ 2) ≤ (3 / |θ|) * (1 / 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by linarith))
        (by positivity)
    have hdiv : (3 / |θ|) * (1 / 2 : ℝ) = 3 / (2 * |θ|) := by ring
    linarith

private lemma envMeanDeriv2_abs_le (θ u : ℝ) :
    |envMeanDeriv2 θ u| ≤ if θ = 0 then 0 else 6 / θ ^ 2 := by
  by_cases hθ : θ = 0
  · subst hθ; simp [envMeanDeriv2]
  · simp only [hθ, ↓reduceIte]
    let E := Real.exp (4 * u ^ 2)
    let g := |θ| ^ 3 * E
    have hE : 0 < E := Real.exp_pos _
    have hg : 0 ≤ g := by positivity
    have h2g : 2 * g ≤ 1 + g ^ 2 := by nlinarith [sq_nonneg (g - 1)]
    have hden : 1 + g ^ 2 = 1 + (θ ^ 3 * E) ^ 2 := by
      dsimp only [g]; rw [mul_pow, ← abs_pow, sq_abs]; ring
    have hnum : |6 * θ * E| = (6 / θ ^ 2) * g := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_pos hE]
      dsimp only [g]; rw [← sq_abs θ, pow_succ |θ| 2]
      have ha : |θ| ≠ 0 := abs_ne_zero.mpr hθ
      field_simp [ha]
    have hfac : |1 - 2 * (θ ^ 3 * E) ^ 2| ≤ 2 * (1 + g ^ 2) := by
      rw [hden]
      have hsq : 0 ≤ (θ ^ 3 * E) ^ 2 := sq_nonneg _
      exact (abs_sub _ _).trans (by rw [abs_one, abs_of_nonneg (by positivity)]; linarith)
    dsimp only [envMeanDeriv2]
    have hden_abs : |(1 + (θ ^ 3 * Real.exp (4 * u ^ 2)) ^ 2) ^ 2| =
        (1 + (θ ^ 3 * Real.exp (4 * u ^ 2)) ^ 2) ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_div, hden_abs, abs_mul, hnum]
    calc (6 / θ ^ 2) * g * |1 - 2 * (θ ^ 3 * E) ^ 2| / (1 + (θ ^ 3 * E) ^ 2) ^ 2
      _ ≤ (6 / θ ^ 2) * ((1 + g ^ 2) / 2) * (2 * (1 + g ^ 2)) / (1 + g ^ 2) ^ 2 := by
          rw [← hden]
          refine div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith)
            (by positivity)) hfac (abs_nonneg _) (by positivity)) (by positivity)
      _ = 6 / θ ^ 2 := by
          have hp : 1 + g ^ 2 ≠ 0 := by positivity
          field_simp [hp]

private def envModel : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 1)) ℝ Unit 1 2 1 1 where
  paramTheta γ := γ 0
  paramBeta _ := ()
  tokenRefMeasure := volume
  latentRefMeasure := volume
  noiseMeasure := gpPi 1
  noiseMeasure_isProb := inferInstance
  baseCondDensity θ t x ctx :=
    if h : 0 < t.1 then ∏ j : Fin 1, gaussianPDFReal (envMean θ (ctx ⟨0, h⟩ 0)) 1 (x j)
    else ∏ j : Fin 1, gaussianPDFReal 0 1 (x j)
  baseCondDensity_nonneg _ _ _ _ := by
    split_ifs <;> exact Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg _ _ _
  baseCondDensity_measurable _ _ _ := by
    split_ifs <;> exact Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j)
  integral_baseCondDensity θ t ctx := by
    split_ifs with h
    · exact integral_pi_gaussianPDFReal 1 (fun _ ↦ envMean θ (ctx ⟨0, h⟩ 0))
    · exact integral_pi_gaussianPDFReal 1 0
  perturbMap _ _ _ _ := 0
  latentDensity w := gaussianPDFReal 0 1 (w 0)
  latentDensity_nonneg _ := gaussianPDFReal_nonneg _ _ _
  latentDensity_measurable := (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply 0)
  integral_latentDensity := integral_latentDensity_1
  synthToken θ t ctx ε j := (if h : 0 < t.1 then envMean θ (ctx ⟨0, h⟩ 0) else 0) + ε j
  synthToken_measurable _ _ _ :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
  synthToken_map θ t ctx := by
    by_cases h : 0 < t.1
    · simp only [h, ↓reduceDIte]
      exact map_pi_gaussianReal_add 1 (fun _ ↦ envMean θ (ctx ⟨0, h⟩ 0))
    · simp only [h, ↓reduceDIte]
      exact map_pi_gaussianReal_add 1 0

private lemma env_scoreFn_eq (γ : EuclideanSpace ℝ (Fin 1)) (t : Fin 2)
    (x : TokenEmb 1) (ctx : PrefixEmb 1 t.1) (w : LatentVec 1) :
    scoreFn envModel γ t x ctx w =
      if h : 0 < t.1 then
        ((x 0 - envMean (γ 0) (ctx ⟨0, h⟩ 0)) * envMeanDeriv (γ 0) (ctx ⟨0, h⟩ 0)) • e₀1
      else 0 := by
  fin_cases t
  · simp only [Fin.zero_eta, lt_self_iff_false, ↓reduceDIte]
    have heq : (fun γ' : EuclideanSpace ℝ (Fin 1) ↦
        perturbedLogLik envModel γ' 0 x ctx w) =
        fun _ ↦ Real.log (gaussianPDFReal 0 1 (x 0)) := by
      ext γ'; simp [perturbedLogLik_def, envModel]
    rw [scoreFn_def, gradVec_def, heq, (hasFDerivAt_const _ γ).fderiv]; simp
  · simp only [Fin.mk_one, Fin.val_one, Nat.zero_lt_one, ↓reduceDIte]
    have heq : (fun γ' : EuclideanSpace ℝ (Fin 1) ↦
        perturbedLogLik envModel γ' 1 x ctx w) =
        fun γ' ↦ Real.log (gaussianPDFReal (envMean (γ' 0) (ctx ⟨0, Nat.zero_lt_one⟩ 0)) 1
          (x 0)) := by
      ext γ'
      simp [perturbedLogLik_def, envModel, perturbedPrefix_def]
    have hmean_fd : HasFDerivAt (fun γ' : EuclideanSpace ℝ (Fin 1) ↦
        envMean (γ' 0) (ctx ⟨0, Nat.zero_lt_one⟩ 0))
        (envMeanDeriv (γ 0) (ctx ⟨0, Nat.zero_lt_one⟩ 0) • p₀1) γ := by
      have hc := (envMean_hasDerivAt (γ 0) (ctx ⟨0, Nat.zero_lt_one⟩ 0)).comp_hasFDerivAt γ
        (p₀1.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (p₀1_apply z).symm))
      exact hc
    have hfd := (hasDerivAt_log_gaussianPDFReal (x 0)
      (envMean (γ 0) (ctx ⟨0, Nat.zero_lt_one⟩ 0))).comp_hasFDerivAt γ hmean_fd
    have hfd' : HasFDerivAt (fun γ' : EuclideanSpace ℝ (Fin 1) ↦
        Real.log (gaussianPDFReal (envMean (γ' 0) (ctx ⟨0, Nat.zero_lt_one⟩ 0)) 1 (x 0)))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
          (((x 0 - envMean (γ 0) (ctx ⟨0, Nat.zero_lt_one⟩ 0)) *
            envMeanDeriv (γ 0) (ctx ⟨0, Nat.zero_lt_one⟩ 0)) • e₀1)) γ := by
      refine hfd.congr_fderiv ?_
      rw [toDual_smul_e₀1, smul_smul]
    rw [scoreFn_def, gradVec_def, heq, hfd'.fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma env_sampleScoreDiff_eq (γ : EuclideanSpace ℝ (Fin 1))
    (obs : PerturbTrainingObs 1 2 1 1) :
    sampleScoreDiff envModel γ obs =
      ((obsD obs 0 - envMean (γ 0) (obs.seq 0 0)) * envMeanDeriv (γ 0) (obs.seq 0 0)) • e₀1 := by
  rw [sampleScoreDiff_def, Fin.sum_univ_one, Fin.sum_univ_two,
    env_scoreFn_eq, env_scoreFn_eq, env_scoreFn_eq, env_scoreFn_eq]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_one, Nat.zero_lt_one, sub_self,
    zero_add]
  have hsyn : synthObsToken envModel γ obs 0 1 0 =
      envMean (γ 0) (obs.seq 0 0) + obs.tildeNoise 0 1 0 := by
    simp [synthObsToken_def, envModel, perturbedPrefix_def, prefixEmb_apply]
  have hctx : prefixEmb obs.seq 1 ⟨0, Nat.zero_lt_one⟩ 0 = obs.seq 0 0 := by
    simp [prefixEmb_apply]
  rw [hctx, hsyn, ← sub_smul]; congr 1; rw [obsD_def]; ring

private def envPsi' (γ : EuclideanSpace ℝ (Fin 1)) (obs : PerturbTrainingObs 1 2 1 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (-(envMeanDeriv (γ 0) (obs.seq 0 0)) ^ 2 +
    (obsD obs 0 - envMean (γ 0) (obs.seq 0 0)) * envMeanDeriv2 (γ 0) (obs.seq 0 0)) •
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

private lemma env_sampleScoreDiff_hasFDerivAt (γ : EuclideanSpace ℝ (Fin 1))
    (obs : PerturbTrainingObs 1 2 1 1) :
    HasFDerivAt (fun x ↦ sampleScoreDiff envModel x obs) (envPsi' γ obs) γ := by
  simp_rw [env_sampleScoreDiff_eq]
  let d := obsD obs 0; let u := obs.seq 0 0
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) p₀1 γ :=
    p₀1.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (p₀1_apply z).symm)
  have hm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ envMean (x 0) u)
      (envMeanDeriv (γ 0) u • p₀1) γ := by
    have h := (envMean_hasDerivAt (γ 0) u).comp_hasFDerivAt γ hp₀
    exact h
  have hm' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ envMeanDeriv (x 0) u)
      (envMeanDeriv2 (γ 0) u • p₀1) γ := by
    have h := (envMeanDeriv_hasDerivAt (γ 0) u).comp_hasFDerivAt γ hp₀
    exact h
  have hprod : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (d - envMean (x 0) u) * envMeanDeriv (x 0) u)
      ((-(envMeanDeriv (γ 0) u) ^ 2 + (d - envMean (γ 0) u) * envMeanDeriv2 (γ 0) u) • p₀1) γ := by
    refine ((hm.const_sub d).mul hm').congr_fderiv ?_
    ext v; simp; ring
  refine (hprod.smul_const e₀1).congr_fderiv ?_
  ext v i; fin_cases i; dsimp only [d, u]; simp [envPsi', p₀1_apply, e₀1]

private lemma env_continuous_psi' (obs : PerturbTrainingObs 1 2 1 1) :
    Continuous (fun γ ↦ envPsi' γ obs) := by
  have hc0 : Continuous (fun γ : EuclideanSpace ℝ (Fin 1) ↦ γ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hE : Continuous (fun _ : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (4 * (obs.seq 0 0) ^ 2)) :=
    continuous_const
  have hden : Continuous (fun γ : EuclideanSpace ℝ (Fin 1) ↦
      1 + ((γ 0) ^ 3 * Real.exp (4 * (obs.seq 0 0) ^ 2)) ^ 2) :=
    continuous_const.add (((hc0.pow 3).mul hE).pow 2)
  have hm : Continuous (fun γ : EuclideanSpace ℝ (Fin 1) ↦ envMean (γ 0) (obs.seq 0 0)) :=
    hc0.add (Real.continuous_arctan.comp ((hc0.pow 3).mul hE))
  have hm' : Continuous (fun γ : EuclideanSpace ℝ (Fin 1) ↦ envMeanDeriv (γ 0) (obs.seq 0 0)) :=
    continuous_const.add ((((continuous_const.mul (hc0.pow 2)).mul hE).div hden
      fun _ ↦ by positivity))
  have hm'' : Continuous (fun γ : EuclideanSpace ℝ (Fin 1) ↦ envMeanDeriv2 (γ 0) (obs.seq 0 0)) :=
    ((((continuous_const.mul hc0).mul hE).mul (continuous_const.sub
      (continuous_const.mul (((hc0.pow 3).mul hE).pow 2)))).div (hden.pow 2)
      fun _ ↦ by positivity)
  exact ((hm'.pow 2).neg.add ((continuous_const.sub hm).mul hm'')).smul continuous_const

private lemma env_measurable_score (γ : EuclideanSpace ℝ (Fin 1)) :
    Measurable (sampleScoreDiff envModel γ) := by
  have hd := measurable_obsD (d := 1) 0
  have hu := measurable_obs_seq (d := 1) (L := 2) (K := 1) (r := 1) 0 0
  have hE : Measurable (fun obs : PerturbTrainingObs 1 2 1 1 ↦ Real.exp (4 * (obs.seq 0 0) ^ 2)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hu.pow_const 2))
  have hm : Measurable (fun obs : PerturbTrainingObs 1 2 1 1 ↦ envMean (γ 0) (obs.seq 0 0)) :=
    measurable_const.add (Real.continuous_arctan.measurable.comp (measurable_const.mul hE))
  have hm' : Measurable (fun obs : PerturbTrainingObs 1 2 1 1 ↦
      envMeanDeriv (γ 0) (obs.seq 0 0)) :=
    measurable_const.add ((measurable_const.mul hE).div
      (measurable_const.add ((measurable_const.mul hE).pow_const 2)))
  rw [show sampleScoreDiff envModel γ = fun obs ↦
      ((obsD obs 0 - envMean (γ 0) (obs.seq 0 0)) * envMeanDeriv (γ 0) (obs.seq 0 0)) • e₀1 from
    funext fun obs ↦ env_sampleScoreDiff_eq γ obs]
  exact ((hd.sub hm).mul hm').smul_const e₀1

private lemma env_measurable_psi' (γ : EuclideanSpace ℝ (Fin 1)) :
    Measurable (envPsi' γ) := by
  have hd := measurable_obsD (d := 1) 0
  have hu := measurable_obs_seq (d := 1) (L := 2) (K := 1) (r := 1) 0 0
  have hE : Measurable (fun obs : PerturbTrainingObs 1 2 1 1 ↦ Real.exp (4 * (obs.seq 0 0) ^ 2)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hu.pow_const 2))
  have hm : Measurable (fun obs : PerturbTrainingObs 1 2 1 1 ↦ envMean (γ 0) (obs.seq 0 0)) :=
    measurable_const.add (Real.continuous_arctan.measurable.comp (measurable_const.mul hE))
  have hm' : Measurable (fun obs : PerturbTrainingObs 1 2 1 1 ↦
      envMeanDeriv (γ 0) (obs.seq 0 0)) :=
    measurable_const.add ((measurable_const.mul hE).div
      (measurable_const.add ((measurable_const.mul hE).pow_const 2)))
  have hm'' : Measurable (fun obs : PerturbTrainingObs 1 2 1 1 ↦
      envMeanDeriv2 (γ 0) (obs.seq 0 0)) :=
    (((measurable_const.mul hE).mul (measurable_const.sub (measurable_const.mul
      ((measurable_const.mul hE).pow_const 2)))).div
      ((measurable_const.add ((measurable_const.mul hE).pow_const 2)).pow_const 2))
  exact ((hm'.pow_const 2).neg.add ((hd.sub hm).mul hm'')).smul_const
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))

private lemma env_memLp_score (γ : EuclideanSpace ℝ (Fin 1)) :
    MemLp (sampleScoreDiff envModel γ) 2 (gpmMu 1) := by
  let M₁ : ℝ := if γ 0 = 0 then 1 else 1 + 3 / (2 * |γ 0|)
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; split_ifs <;> positivity
  have hdom : MemLp (fun obs : PerturbTrainingObs 1 2 1 1 ↦
      (|obsD obs 0| + (|γ 0| + 2)) * M₁) 2 (gpmMu 1) :=
    (((gpm_obsD_memLp 1 0).norm.add (memLp_const (|γ 0| + 2))).mul_const M₁)
  refine hdom.mono' (env_measurable_score γ).aestronglyMeasurable (ae_of_all _ fun obs ↦ ?_)
  rw [env_sampleScoreDiff_eq, norm_smul_e₀1, abs_mul]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (envMean_abs_le (γ 0) (obs.seq 0 0))))
    (envMeanDeriv_abs_le (γ 0) (obs.seq 0 0)) (abs_nonneg _) (by positivity)

private lemma env_memLp_psi' (γ : EuclideanSpace ℝ (Fin 1)) :
    MemLp (envPsi' γ) 2 (gpmMu 1) := by
  let M₁ : ℝ := if γ 0 = 0 then 1 else 1 + 3 / (2 * |γ 0|)
  let M₂ : ℝ := if γ 0 = 0 then 0 else 6 / (γ 0) ^ 2
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; split_ifs <;> positivity
  have hM₂ : 0 ≤ M₂ := by dsimp only [M₂]; split_ifs <;> positivity
  have hdom : MemLp (fun obs : PerturbTrainingObs 1 2 1 1 ↦
      M₁ ^ 2 + (|obsD obs 0| + (|γ 0| + 2)) * M₂) 2 (gpmMu 1) :=
    (memLp_const (M₁ ^ 2)).add
      (((gpm_obsD_memLp 1 0).norm.add (memLp_const (|γ 0| + 2))).mul_const M₂)
  refine hdom.mono' (env_measurable_psi' γ).aestronglyMeasurable (ae_of_all _ fun obs ↦ ?_)
  dsimp only [envPsi']
  refine (norm_smul_le _ _).trans ?_
  have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hsc : ‖-(envMeanDeriv (γ 0) (obs.seq 0 0)) ^ 2 +
      (obsD obs 0 - envMean (γ 0) (obs.seq 0 0)) * envMeanDeriv2 (γ 0) (obs.seq 0 0)‖ ≤
      M₁ ^ 2 + (|obsD obs 0| + (|γ 0| + 2)) * M₂ := by
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (envMeanDeriv_abs_le (γ 0) (obs.seq 0 0)) 2
    · rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (envMean_abs_le _ _)))
        (envMeanDeriv2_abs_le _ _) (abs_nonneg _) (by positivity)
  calc ‖-(envMeanDeriv (γ 0) (obs.seq 0 0)) ^ 2 +
        (obsD obs 0 - envMean (γ 0) (obs.seq 0 0)) * envMeanDeriv2 (γ 0) (obs.seq 0 0)‖ *
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖
    _ ≤ (M₁ ^ 2 + (|obsD obs 0| + (|γ 0| + 2)) * M₂) * 1 :=
        mul_le_mul hsc hid (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

private lemma env_popGrad_eq (γ : EuclideanSpace ℝ (Fin 1)) :
    popGrad envModel (gpmMu 1) γ =
      (-∫ u : ℝ, envMean (γ 0) u * envMeanDeriv (γ 0) u ∂gaussianReal 0 1) • e₀1 := by
  let θ := γ 0
  let M₁ : ℝ := if θ = 0 then 1 else 1 + 3 / (2 * |θ|)
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; split_ifs <;> positivity
  have hm_cont : Continuous (fun u ↦ envMean θ u) :=
    continuous_const.add (Real.continuous_arctan.comp (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))))
  have hm'_cont : Continuous (fun u ↦ envMeanDeriv θ u) :=
    continuous_const.add ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).div
      (continuous_const.add ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).pow 2)) fun _ ↦ by positivity)
  have hm'_int : Integrable (fun u ↦ envMeanDeriv θ u) (gaussianReal 0 1) :=
    Integrable.of_bound hm'_cont.aestronglyMeasurable M₁ (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]; exact envMeanDeriv_abs_le θ u)
  have hprod_int : Integrable (fun u ↦ envMean θ u * envMeanDeriv θ u) (gaussianReal 0 1) :=
    Integrable.of_bound (hm_cont.mul hm'_cont).aestronglyMeasurable ((|θ| + 2) * M₁)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (envMean_abs_le θ u) (envMeanDeriv_abs_le θ u) (abs_nonneg _)
          (by positivity))
  have hobs1_int : Integrable (fun obs : PerturbTrainingObs 1 2 1 1 ↦
      obsD obs 0 * envMeanDeriv θ (obs.seq 0 0)) (gpmMu 1) := by
    refine ((gpm_obsD_memLp 1 0).integrable one_le_two).norm.const_mul M₁ |>.mono' ?_
      (ae_of_all _ fun obs ↦ ?_)
    · exact ((measurable_obsD 0).mul (hm'_cont.measurable.comp
        (measurable_obs_seq 0 0))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
      exact mul_le_mul_of_nonneg_left (envMeanDeriv_abs_le θ (obs.seq 0 0)) (abs_nonneg _)
  have hobs2_int : Integrable (fun obs : PerturbTrainingObs 1 2 1 1 ↦
      envMean θ (obs.seq 0 0) * envMeanDeriv θ (obs.seq 0 0)) (gpmMu 1) := by
    have hlaw := gpm_seq0_hasLaw 1 0
    exact (integrable_map_measure (by rw [hlaw.map_eq]; exact hprod_int.aestronglyMeasurable)
      hlaw.aemeasurable).mp (by rwa [hlaw.map_eq])
  have hcross : ∫ obs : PerturbTrainingObs 1 2 1 1,
      obsD obs 0 * envMeanDeriv θ (obs.seq 0 0) ∂(gpmMu 1) = 0 :=
    integral_gpmMu_obsD_mul_seq0 1 0 0 hm'_int
  have hseq : ∫ obs : PerturbTrainingObs 1 2 1 1,
      envMean θ (obs.seq 0 0) * envMeanDeriv θ (obs.seq 0 0) ∂(gpmMu 1) =
      ∫ u : ℝ, envMean θ u * envMeanDeriv θ u ∂gaussianReal 0 1 := by
    have hlaw := gpm_seq0_hasLaw 1 0
    have heq := integral_map hlaw.aemeasurable
      (hm_cont.mul hm'_cont).aestronglyMeasurable
    simpa [hlaw.map_eq] using heq.symm
  rw [popGrad_def]
  simp_rw [env_sampleScoreDiff_eq, sub_mul]
  rw [integral_smul_const, integral_sub hobs1_int hobs2_int, hcross, hseq, zero_sub]

private lemma env_assIdentify_and_compact :
    let Γ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    stationarySet envModel (gpmMu 1) Γ = {0} ∧
    AssIdentify envModel (gpmMu 1) Γ 0 ∧
    AssCompact envModel (gpmMu 1) Γ := by
  intro Γ
  have hzero_iff (γ : EuclideanSpace ℝ (Fin 1)) : popGrad envModel (gpmMu 1) γ = 0 ↔ γ = 0 := by
    rw [env_popGrad_eq]
    constructor
    · intro h0
      have hsc : ∫ u : ℝ, envMean (γ 0) u * envMeanDeriv (γ 0) u ∂gaussianReal 0 1 = 0 := by
        have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
        simpa [e₀1] using h00
      have hm_cont : Continuous (fun u ↦ envMean (γ 0) u * envMeanDeriv (γ 0) u) :=
        (continuous_const.add (Real.continuous_arctan.comp (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))))).mul
          (continuous_const.add ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2)))).div
            (continuous_const.add ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_pow 2)))).pow 2)) fun _ ↦ by positivity))
      let M₁ : ℝ := if γ 0 = 0 then 1 else 1 + 3 / (2 * |γ 0|)
      have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; split_ifs <;> positivity
      have hint : Integrable (fun u ↦ envMean (γ 0) u * envMeanDeriv (γ 0) u) (gaussianReal 0 1) :=
        Integrable.of_bound hm_cont.aestronglyMeasurable ((|γ 0| + 2) * M₁)
          (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (envMean_abs_le _ _) (envMeanDeriv_abs_le _ _) (abs_nonneg _)
              (by positivity))
      have hθ0 : γ 0 = 0 := by
        rcases lt_trichotomy (γ 0) 0 with hlt | heq | hgt
        · have hle : ∫ u : ℝ, envMean (γ 0) u * envMeanDeriv (γ 0) u ∂gaussianReal 0 1 ≤ γ 0 := by
            have hpt : ∀ u : ℝ, envMean (γ 0) u * envMeanDeriv (γ 0) u ≤ γ 0 := fun u ↦ by
              have harg : (γ 0) ^ 3 * Real.exp (4 * u ^ 2) < 0 := by
                have h3 : (γ 0) ^ 3 < 0 := by
                  rw [show (γ 0) ^ 3 = (γ 0) ^ 2 * γ 0 by ring]
                  exact mul_neg_of_pos_of_neg (sq_pos_of_neg hlt) hlt
                exact mul_neg_of_neg_of_pos h3 (Real.exp_pos _)
              have ha : Real.arctan ((γ 0) ^ 3 * Real.exp (4 * u ^ 2)) < 0 := by
                simpa using Real.arctan_strictMono harg
              have hm_neg : envMean (γ 0) u ≤ γ 0 := by dsimp only [envMean]; linarith
              have hd1 : 1 ≤ envMeanDeriv (γ 0) u := envMeanDeriv_one_le (γ 0) u
              nlinarith
            calc ∫ u : ℝ, envMean (γ 0) u * envMeanDeriv (γ 0) u ∂gaussianReal 0 1
              _ ≤ ∫ _ : ℝ, γ 0 ∂gaussianReal 0 1 :=
                  integral_mono hint (integrable_const _) hpt
              _ = γ 0 := by simp
          linarith
        · exact heq
        · have hge : γ 0 ≤ ∫ u : ℝ, envMean (γ 0) u * envMeanDeriv (γ 0) u ∂gaussianReal 0 1 := by
            have hpt : ∀ u : ℝ, γ 0 ≤ envMean (γ 0) u * envMeanDeriv (γ 0) u := fun u ↦ by
              have harg : 0 < (γ 0) ^ 3 * Real.exp (4 * u ^ 2) :=
                mul_pos (pow_pos hgt 3) (Real.exp_pos _)
              have ha : 0 < Real.arctan ((γ 0) ^ 3 * Real.exp (4 * u ^ 2)) := by
                simpa using Real.arctan_strictMono harg
              have hm_pos : γ 0 ≤ envMean (γ 0) u := by dsimp only [envMean]; linarith
              have hd1 : 1 ≤ envMeanDeriv (γ 0) u := envMeanDeriv_one_le (γ 0) u
              nlinarith
            calc γ 0 = ∫ _ : ℝ, γ 0 ∂gaussianReal 0 1 := by simp
              _ ≤ ∫ u : ℝ, envMean (γ 0) u * envMeanDeriv (γ 0) u ∂gaussianReal 0 1 :=
                  integral_mono (integrable_const _) hint hpt
          linarith
      ext i; fin_cases i; exact hθ0
    · rintro rfl; simp [envMean, Real.arctan_zero]
  have hstat : stationarySet envModel (gpmMu 1) Γ = {0} := by
    ext γ; rw [mem_stationarySet_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, h0⟩; exact (hzero_iff γ).mp h0
    · rintro rfl; exact ⟨Metric.mem_closedBall_self zero_le_one, (hzero_iff 0).mpr rfl⟩
  refine ⟨hstat, ?_, ?_⟩
  · rw [assIdentify_iff]
    exact ⟨Metric.mem_closedBall_self zero_le_one, fun γ _ ↦ hzero_iff γ⟩
  · rw [assCompact_iff, hstat]
    refine ⟨isCompact_closedBall 0 1, ?_⟩
    rw [singleton_subset_iff]
    exact mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩

private lemma env_assFiniVar_and_hess0 :
    AssFiniVar envModel (gpmMu 1) 0 ∧
    popHessian envModel (gpmMu 1) 0 = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) ∧
    IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian envModel (gpmMu 1) 0)).det := by
  have hcov : TauCeti.covMatrix ((gpmMu 1).map (sampleScoreDiff envModel 0)) = !![2] := by
    ext i j; fin_cases i; fin_cases j
    change TauCeti.covMatrix ((gpmMu 1).map (sampleScoreDiff envModel 0)) 0 0 =
      (!![(2 : ℝ)]) 0 0
    rw [TauCeti.covMatrix_apply]
    let proj0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v.ofLp 0
    have hp0 : AEStronglyMeasurable proj0 ((gpmMu 1).map (sampleScoreDiff envModel 0)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.aestronglyMeasurable
    rw [covariance_map hp0 hp0 (env_measurable_score 0).aemeasurable]
    let g : PerturbTrainingObs 1 2 1 1 → ℝ := fun obs ↦ (sampleScoreDiff envModel 0 obs) 0
    have hg_meas : Measurable g :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp (env_measurable_score 0)
    have hg_eq : g = fun obs ↦ √2 * (obsD obs 0 / √2) := by
      ext obs; dsimp only [g]
      have he0 : e₀1 0 = 1 := by simp [e₀1]
      have hm0 : envMean ((0 : EuclideanSpace ℝ (Fin 1)) 0) (obs.seq 0 0) = 0 := by
        simp [envMean]
      have hd0 : envMeanDeriv ((0 : EuclideanSpace ℝ (Fin 1)) 0) (obs.seq 0 0) = 1 := by
        simp [envMeanDeriv]
      rw [env_sampleScoreDiff_eq, PiLp.smul_apply, smul_eq_mul, he0, mul_one, hm0, hd0,
        sub_zero, mul_one]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    have hlaw_g : HasLaw g (gaussianReal 0 2) (gpmMu 1) := by
      rw [hg_eq]
      have hmul := gaussianReal_const_mul (hasLaw_obsD_div_sqrt2 1 0) √2
      convert hmul using 2
      · rw [mul_zero]
      · ext; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    change cov[g, g; gpmMu 1] = 2
    rw [covariance_self hg_meas.aemeasurable]
    change Var[id ∘ g; gpmMu 1] = 2
    rw [← variance_map aemeasurable_id hlaw_g.aemeasurable, hlaw_g.map_eq, variance_id_gaussianReal]
    norm_num
  have hpop : popHessian envModel (gpmMu 1) 0 =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [popHessian_def]
    simp_rw [fun obs ↦ (env_sampleScoreDiff_hasFDerivAt 0 obs).fderiv]
    have heq : ∀ obs, envPsi' 0 obs = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      fun obs ↦ by
      simp [envPsi', envMean, envMeanDeriv, envMeanDeriv2]
    simp_rw [heq]; simp
  have hmat_eq : -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1] := by
    ext v i; fin_cases i
    simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
  have hmat : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian envModel (gpmMu 1) 0) =
      !![-1] := by
    rw [hpop, hmat_eq, (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply]
  refine ⟨?_, hpop, ?_⟩
  · rw [assFiniVar_iff, hcov]; exact ⟨env_memLp_score 0, posDef_two_mat⟩
  · rw [hmat, Matrix.det_fin_one]; simp

private lemma env_hasPerturbedDGP (n : ℕ) :
    HasPerturbedDGP envModel 0 (gpmP 1) (fun i : Fin n ↦ gpmZ 1 i.1) := by
  have hs21 : Measurable (fun s : GPMStep 1 ↦ s.2.1) := measurable_fst.comp measurable_snd
  have hs22 : Measurable (fun s : GPMStep 1 ↦ s.2.2) := measurable_snd.comp measurable_snd
  have hgp0 : (gpPi 1).map (fun x : TokenEmb 1 ↦ x 0) = gaussianReal 0 1 := by
    rw [gpPi_def]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
  refine gpm_hasPerturbedDGP envModel 0 rfl rfl rfl rfl ?_ ?_ ?_
    (fun _ _ ↦ rfl) (fun x _ _ ↦ by
      simp only [envModel, Fin.val_one, Nat.zero_lt_one, ↓reduceDIte, PiLp.zero_apply, envMean,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Real.arctan_zero,
        add_zero]) ?_ ?_ n
  · intro t
    have hsc : (fun q : TokenEmb 1 × PrefixEmb 1 t.1 × LatentVec 1 ↦
        scoreFn envModel 0 t q.1 q.2.1 q.2.2) =
        fun q ↦ if t = 0 then 0 else (q.1 0) • e₀1 := by
      ext q v; rw [env_scoreFn_eq]
      fin_cases t
      · simp
      · simp [envMean, envMeanDeriv]
    rw [hsc]
    by_cases ht : t = 0 <;> simp only [ht, ↓reduceIte]
    · exact stronglyMeasurable_const
    · exact ((measurable_pi_apply 0).comp measurable_fst).stronglyMeasurable.smul_const e₀1
  · intro t; change Measurable (fun _ : PrefixEmb 1 t.1 × LatentVec 1 ↦ (0 : PrefixEmb 1 t.1))
    exact measurable_const
  · intro t
    have heq : (fun q : PrefixEmb 1 t.1 × TokenEmb 1 ↦
        envModel.synthToken (envModel.paramTheta 0) t q.1 q.2) = Prod.snd := by
      ext q j; dsimp [envModel]
      split_ifs <;> simp [envMean, Real.arctan_zero]
    rw [heq]; exact measurable_snd
  · have hstep1 : (gpmStepNur 1).map (fun s : GPMStep 1 ↦ s.2.1) = gpPi 1 := by
      have hfst : (fun s : GPMStep 1 ↦ s.2.1) = Prod.fst ∘ Prod.snd := rfl
      rw [hfst, ← Measure.map_map measurable_fst measurable_snd, gpmStepNur_def,
        Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    intro k; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · have h0 : (fun q : GPMOmega 1 ↦ scoreFn envModel 0 0 ((gpmToObs 1 q).seq 0)
          (prefixEmb (gpmToObs 1 q).seq 0) ((gpmToObs 1 q).latent k 0)) = 0 := by
        ext q : 1; rw [env_scoreFn_eq]; simp
      rw [h0]; exact integrable_zero _ _ _
    · have heq : (fun q : GPMOmega 1 ↦ scoreFn envModel 0 1 ((gpmToObs 1 q).seq 1)
          (prefixEmb (gpmToObs 1 q).seq 1) ((gpmToObs 1 q).latent k 1)) =
          fun q ↦ (q.2.2.1 0) • e₀1 := by
        ext q : 1; rw [env_scoreFn_eq]
        simp [envMean, envMeanDeriv, gpmToObs_def]
      rw [heq]; refine Integrable.smul_const ?_ e₀1
      have hm : Measurable (fun q : GPMOmega 1 ↦ q.2.2.1 0) :=
        (measurable_pi_apply 0).comp (hs21.comp measurable_snd)
      have hmap : (gpmNur 1).map (fun q : GPMOmega 1 ↦ q.2.2.1 0) = gaussianReal 0 1 := by
        have hc : (fun q : GPMOmega 1 ↦ q.2.2.1 0) =
            ((fun x : TokenEmb 1 ↦ x 0) ∘ (fun s : GPMStep 1 ↦ s.2.1)) ∘ Prod.snd := rfl
        rw [hc, ← Measure.map_map ((measurable_pi_apply 0).comp hs21) measurable_snd, gpmNur_def,
          Measure.map_snd_prod, measure_univ, one_smul,
          ← Measure.map_map (measurable_pi_apply 0) hs21, hstep1, hgp0]
      have hid : Integrable id ((gpmNur 1).map (fun q : GPMOmega 1 ↦ q.2.2.1 0)) := by
        rw [hmap]; exact (memLp_id_gaussianReal 1).integrable le_rfl
      exact (integrable_map_measure hid.aestronglyMeasurable hm.aemeasurable).mp hid
  · have hstep2 : (gpmStepNur 1).map (fun s : GPMStep 1 ↦ s.2.2) = gpPi 1 := by
      have hsnd : (fun s : GPMStep 1 ↦ s.2.2) = Prod.snd ∘ Prod.snd := rfl
      rw [hsnd, ← Measure.map_map measurable_snd measurable_snd, gpmStepNur_def,
        Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
    intro k; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · have h0 : (fun q : GPMOmega 1 ↦ scoreFn envModel 0 0
          (synthObsToken envModel 0 (gpmToObs 1 q) k 0)
          (prefixEmb (gpmToObs 1 q).seq 0) ((gpmToObs 1 q).latent k 0)) = 0 := by
        ext q : 1; rw [env_scoreFn_eq]; simp
      rw [h0]; exact integrable_zero _ _ _
    · have heq : (fun q : GPMOmega 1 ↦ scoreFn envModel 0 1
          (synthObsToken envModel 0 (gpmToObs 1 q) k 1)
          (prefixEmb (gpmToObs 1 q).seq 1) ((gpmToObs 1 q).latent k 1)) =
          fun q ↦ (q.2.2.2 0) • e₀1 := by
        ext q : 1; rw [env_scoreFn_eq]
        simp [synthObsToken_def, envModel, perturbedPrefix_def, envMean, envMeanDeriv,
          gpmToObs_def]
      rw [heq]; refine Integrable.smul_const ?_ e₀1
      have hm : Measurable (fun q : GPMOmega 1 ↦ q.2.2.2 0) :=
        (measurable_pi_apply 0).comp (hs22.comp measurable_snd)
      have hmap : (gpmNur 1).map (fun q : GPMOmega 1 ↦ q.2.2.2 0) = gaussianReal 0 1 := by
        have hc : (fun q : GPMOmega 1 ↦ q.2.2.2 0) =
            ((fun x : TokenEmb 1 ↦ x 0) ∘ (fun s : GPMStep 1 ↦ s.2.2)) ∘ Prod.snd := rfl
        rw [hc, ← Measure.map_map ((measurable_pi_apply 0).comp hs22) measurable_snd, gpmNur_def,
          Measure.map_snd_prod, measure_univ, one_smul,
          ← Measure.map_map (measurable_pi_apply 0) hs22, hstep2, hgp0]
      have hid : Integrable id ((gpmNur 1).map (fun q : GPMOmega 1 ↦ q.2.2.2 0)) := by
        rw [hmap]; exact (memLp_id_gaussianReal 1).integrable le_rfl
      exact (integrable_map_measure hid.aestronglyMeasurable hm.aemeasurable).mp hid

private lemma env_popGrad_seq_blowup :
    ∃ (γseq : ℕ → EuclideanSpace ℝ (Fin 1)),
      Tendsto γseq atTop (𝓝 0) ∧
      (∀ k : ℕ, ‖γseq k‖ < 1 / 2) ∧
      Tendsto (fun k ↦ ‖popGrad envModel (gpmMu 1) (γseq k)‖) atTop atTop := by
  let γseq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ Real.exp (-4 * ((k : ℝ) + 1)) • e₀1
  have hnorm (k : ℕ) : ‖γseq k‖ = Real.exp (-4 * ((k : ℝ) + 1)) := by
    rw [norm_smul_e₀1, abs_of_pos (Real.exp_pos _)]
  have hlt (k : ℕ) : ‖γseq k‖ < 1 / 2 := by
    rw [hnorm]
    have h4 : 4 ≤ 4 * ((k : ℝ) + 1) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have hexp : 2 < Real.exp (4 * ((k : ℝ) + 1)) := by
      linarith [Real.add_one_lt_exp (by linarith : 4 * ((k : ℝ) + 1) ≠ 0)]
    rw [show (-4 * ((k : ℝ) + 1)) = -(4 * ((k : ℝ) + 1)) by ring, Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp
  have htend0 : Tendsto γseq atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm]
    have hlin : Tendsto (fun k : ℕ ↦ -4 * ((k : ℝ) + 1)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact Real.tendsto_exp_atBot.comp hlin
  let cg : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-1 / 8)
  have hcg : 0 < cg := by positivity
  have hlower (k : ℕ) :
      ((3 * cg) / 320) * ((25 / 16 : ℝ) * ((k : ℝ) + 1)) ≤
        ‖popGrad envModel (gpmMu 1) (γseq k)‖ := by
    let m : ℝ := (k : ℝ) + 1
    let θ : ℝ := Real.exp (-4 * m)
    have hm1 : 1 ≤ m := by dsimp only [m]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hθ_pos : 0 < θ := Real.exp_pos _
    have hγ0 : γseq k 0 = θ := by simp [γseq, e₀1, θ, m]
    rw [env_popGrad_eq, norm_smul_e₀1, abs_neg, hγ0]
    let a : ℝ := √(3 * m)
    let b : ℝ := √(3 * m + 1 / 4)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    let f : ℝ → ℝ := fun u ↦ envMean θ u * envMeanDeriv θ u
    have hf_cont : Continuous f :=
      (continuous_const.add (Real.continuous_arctan.comp (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))))).mul
        (continuous_const.add ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2)))).div
          (continuous_const.add ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2)))).pow 2)) fun _ ↦ by positivity))
    let M₁ : ℝ := if θ = 0 then 1 else 1 + 3 / (2 * |θ|)
    have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; split_ifs <;> positivity
    have hf_int : Integrable f (gaussianReal 0 1) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable ((|θ| + 2) * M₁)
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (envMean_abs_le _ _) (envMeanDeriv_abs_le _ _) (abs_nonneg _)
            (by positivity))
    have hf_nn : ∀ u : ℝ, 0 ≤ f u := fun u ↦ by
      have harg : 0 < θ ^ 3 * Real.exp (4 * u ^ 2) := mul_pos (pow_pos hθ_pos 3) (Real.exp_pos _)
      have ha_pos' : 0 < Real.arctan (θ ^ 3 * Real.exp (4 * u ^ 2)) := by
        simpa using Real.arctan_strictMono harg
      have hm_nn : 0 ≤ envMean θ u := by dsimp only [envMean]; linarith
      have hd1 : 1 ≤ envMeanDeriv θ u := envMeanDeriv_one_le θ u
      exact mul_nonneg hm_nn (by linarith)
    have hint_nn : 0 ≤ ∫ u : ℝ, f u ∂gaussianReal 0 1 := integral_nonneg hf_nn
    rw [abs_of_nonneg hint_nn]
    have hset_le : ∫ u in Set.Icc a b, f u ∂gaussianReal 0 1 ≤ ∫ u : ℝ, f u ∂gaussianReal 0 1 :=
      setIntegral_le_integral hf_int (ae_of_all _ hf_nn)
    have hf_on_Icc : ∀ u ∈ Set.Icc a b, (3 / 20 : ℝ) * Real.exp (4 * m) ≤ f u := by
      rintro u ⟨hua, hub⟩
      have hu_lo : 3 * m ≤ u ^ 2 := by
        calc 3 * m = a ^ 2 := (Real.sq_sqrt (by linarith)).symm
          _ ≤ u ^ 2 := pow_le_pow_left₀ ha_pos.le hua 2
      have hu_hi : u ^ 2 ≤ 3 * m + 1 / 4 := by
        calc u ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (ha_pos.le.trans hua) hub 2
          _ = 3 * m + 1 / 4 := Real.sq_sqrt (by linarith)
      let g := θ ^ 3 * Real.exp (4 * u ^ 2)
      have hg_eq : g = Real.exp (4 * u ^ 2 - 12 * m) := by
        dsimp only [g, θ]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      have hg_ge1 : 1 ≤ g := by
        rw [hg_eq, Real.one_le_exp_iff]; linarith
      have hg_le3 : g ≤ 3 := by
        rw [hg_eq]
        have h1 : Real.exp (4 * u ^ 2 - 12 * m) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        exact h1.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      have hm_ge : (1 / 2 : ℝ) ≤ envMean θ u := by
        have harc : (1 / 2 : ℝ) ≤ Real.arctan g := by
          have h4 : (1 / 2 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_gt_three]
          calc (1 / 2 : ℝ) ≤ Real.pi / 4 := h4
            _ = Real.arctan 1 := Real.arctan_one.symm
            _ ≤ Real.arctan g := Real.arctan_mono hg_ge1
        dsimp only [envMean]; linarith
      have hd_ge : (3 / 10 : ℝ) * Real.exp (4 * m) ≤ envMeanDeriv θ u := by
        have hden : 1 + g ^ 2 ≤ 10 := by nlinarith
        have hnum : 3 * Real.exp (4 * m) ≤ 3 * θ ^ 2 * Real.exp (4 * u ^ 2) := by
          have hmul : θ ^ 2 * Real.exp (4 * u ^ 2) = Real.exp (4 * u ^ 2 - 8 * m) := by
            dsimp only [θ]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          rw [mul_assoc, hmul]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        have hdiv : 3 * θ ^ 2 * Real.exp (4 * u ^ 2) / (1 + g ^ 2) ≥
            3 * Real.exp (4 * m) / 10 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        dsimp only [envMeanDeriv, g]; linarith
      calc (3 / 20 : ℝ) * Real.exp (4 * m)
        _ = (1 / 2 : ℝ) * ((3 / 10 : ℝ) * Real.exp (4 * m)) := by ring
        _ ≤ envMean θ u * envMeanDeriv θ u := mul_le_mul hm_ge hd_ge (by positivity) (by positivity)
    have hint_Icc : (3 / 20 : ℝ) * Real.exp (4 * m) * (gaussianReal 0 1).real (Set.Icc a b) ≤
        ∫ u in Set.Icc a b, f u ∂gaussianReal 0 1 := by
      have hc := setIntegral_mono_on
        (integrable_const ((3 / 20 : ℝ) * Real.exp (4 * m))).integrableOn
        hf_int.integrableOn measurableSet_Icc hf_on_Icc
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at hc
    have hprob_Icc : cg * Real.exp (-(3 / 2) * m) * (1 / (16 * m)) ≤
        (gaussianReal 0 1).real (Set.Icc a b) := by
      have hpdf_lo : ∀ x ∈ Set.Icc a b,
          ENNReal.ofReal (cg * Real.exp (-(3 / 2) * m)) ≤ gaussianPDF 0 1 x := fun x hx ↦ by
        rw [gaussianPDF_def, gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx2 : x ^ 2 ≤ 3 * m + 1 / 4 :=
          (pow_le_pow_left₀ (ha_pos.le.trans hx.1) hx.2 2).trans_eq (Real.sq_sqrt (by linarith))
        have hexp : Real.exp (-1 / 8) * Real.exp (-(3 / 2) * m) ≤ Real.exp (-x ^ 2 / 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        dsimp only [cg]
        calc (√(2 * Real.pi))⁻¹ * Real.exp (-1 / 8) * Real.exp (-(3 / 2) * m)
          _ = (√(2 * Real.pi))⁻¹ * (Real.exp (-1 / 8) * Real.exp (-(3 / 2) * m)) := by ring
          _ ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
      have hl_ge : ENNReal.ofReal (cg * Real.exp (-(3 / 2) * m)) * ENNReal.ofReal (b - a) ≤
          gaussianReal 0 1 (Set.Icc a b) := by
        rw [gaussianReal_apply 0 one_ne_zero (Set.Icc a b), ← Real.volume_Icc (a := a) (b := b),
          ← setLIntegral_const (μ := volume) (s := Set.Icc a b)]
        exact setLIntegral_mono' measurableSet_Icc hpdf_lo
      have hreal_ge : cg * Real.exp (-(3 / 2) * m) * (b - a) ≤
          (gaussianReal 0 1).real (Set.Icc a b) := by
        have htoReal := ENNReal.toReal_mono (measure_ne_top (gaussianReal 0 1) (Set.Icc a b)) hl_ge
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at htoReal
        exact htoReal
      have hba_ge : 1 / (16 * m) ≤ b - a := by
        have hsum_le : b + a ≤ 4 * m := by
          have hb2 : b ≤ 2 * m := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
          have ha2 : a ≤ 2 * m := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
          linarith
        have hprod_eq : (b - a) * (b + a) = 1 / 4 := by
          calc (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
            _ = (3 * m + 1 / 4) - (3 * m) := by
                rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
            _ = 1 / 4 := by ring
        rw [div_le_iff₀ (by positivity)]
        have hsum_pos : 0 < b + a := add_pos hb_pos ha_pos
        calc 1 = 4 * ((b - a) * (b + a)) := by rw [hprod_eq]; norm_num
          _ ≤ 4 * ((b - a) * (4 * m)) := by gcongr
          _ = (b - a) * (16 * m) := by ring
      calc cg * Real.exp (-(3 / 2) * m) * (1 / (16 * m))
        _ ≤ cg * Real.exp (-(3 / 2) * m) * (b - a) := by gcongr
        _ ≤ (gaussianReal 0 1).real (Set.Icc a b) := hreal_ge
    have hexp_sq : (25 / 16 : ℝ) * m ≤ Real.exp ((5 / 2) * m) / m := by
      have h1 : (5 / 4 : ℝ) * m + 1 ≤ Real.exp ((5 / 4) * m) := Real.add_one_le_exp _
      have h2 : (5 / 4 : ℝ) * m ≤ Real.exp ((5 / 4) * m) := by linarith
      have hsq : ((5 / 4 : ℝ) * m) ^ 2 ≤ Real.exp ((5 / 2) * m) := by
        calc ((5 / 4 : ℝ) * m) ^ 2 ≤ (Real.exp ((5 / 4) * m)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2 2
          _ = Real.exp (2 * ((5 / 4) * m)) := (Real.exp_nat_mul _ 2).symm
          _ = Real.exp ((5 / 2) * m) := by congr 1; ring
      rw [le_div_iff₀ (by linarith)]
      calc (25 / 16 : ℝ) * m * m = ((5 / 4 : ℝ) * m) ^ 2 := by ring
        _ ≤ Real.exp ((5 / 2) * m) := hsq
    have hprod_exp : Real.exp (4 * m) * Real.exp (-(3 / 2) * m) = Real.exp ((5 / 2) * m) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ((3 * cg) / 320) * ((25 / 16 : ℝ) * m)
      _ ≤ ((3 * cg) / 320) * (Real.exp ((5 / 2) * m) / m) := by gcongr
      _ = (3 / 20 : ℝ) * Real.exp (4 * m) * (cg * Real.exp (-(3 / 2) * m) * (1 / (16 * m))) := by
          rw [← hprod_exp]
          have hm0 : m ≠ 0 := by linarith
          field_simp [hm0]; ring
      _ ≤ (3 / 20 : ℝ) * Real.exp (4 * m) * (gaussianReal 0 1).real (Set.Icc a b) := by gcongr
      _ ≤ ∫ u in Set.Icc a b, f u ∂gaussianReal 0 1 := hint_Icc
      _ ≤ ∫ u : ℝ, f u ∂gaussianReal 0 1 := hset_le
  have hlim_rhs : Tendsto (fun k : ℕ ↦ ((3 * cg) / 320) * ((25 / 16 : ℝ) * ((k : ℝ) + 1)))
      atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact ⟨γseq, htend0, hlt, tendsto_atTop_mono hlower hlim_rhs⟩

/-- **Counterexample to unamended envelope/regularity assumptions (`ass: reg_psi`, `ass: smooth`,
`ass: smooth_J`, and the extreme-value-theorem steps at `arxiv_main.tex:1507-1508, 1575`)**:
On `EuclideanSpace ℝ (Fin 1)` with compact `Γ = Metric.closedBall 0 1` and open
`Γ₀ = Metric.ball 0 (1 / 2)`, constructs a normalized product-Gaussian `ContinuousPerturbModel`
and i.i.d. observation process `(gpmP 1, gpmZ 1, gpmMu 1)` satisfying `HasPerturbedDGP` at `γ₀ = 0`,
`AssCompact`, `AssIdentify` (`Γ* = {0}`), `AssFiniVar` (`Σ(0) = !![2]`), invertible
`V₀ = popHessian M μ 0 = -id`, and pointwise $C^1$ differentiability, measurability, and
`L²(μ)`-integrability of both `ψ(γ; ·)` and `ψ'(γ; ·)` at every `γ`, yet:
* `popGrad M μ` is discontinuous on `Γ` and at `0`, and non-differentiable at `0`;
* `AssRegPsi M μ Γ`, `AssSmooth M μ Γ 0 Γ₀`, and `AssSmoothJ M μ Γ Γ₀` all fail (and no
  integrable dominating envelopes exist on any open neighborhood of `0` or on `Γ`);
* For every `n ≥ 1`, every `ω`, and every `ε > 0`, `∃ γ ∈ Γ, ε ≤ ‖Ψ_n(γ) - ∇J(γ)‖`, so the ULLN
  `P({ω | ∃ γ ∈ Γ, ε ≤ ‖Ψ_n(γ) - ∇J(γ)‖}) → 0` fails with constant probability `1`. -/
theorem erratum_regularity_envelope_counterexample :
    ∃ (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 1)) ℝ Unit 1 2 1 1)
      (μ : Measure (PerturbTrainingObs 1 2 1 1))
      (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin 1)))
      (ψ' : EuclideanSpace ℝ (Fin 1) → PerturbTrainingObs 1 2 1 1 →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
      (P : Measure (ℕ → GPMOmega 1)) (Z : ℕ → (ℕ → GPMOmega 1) → PerturbTrainingObs 1 2 1 1),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧
      iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧ P.map (Z 0) = μ ∧
      (∀ n : ℕ, HasPerturbedDGP M 0 P (fun i : Fin n ↦ Z i.1)) ∧
      stationarySet M μ Γ = {0} ∧
      AssCompact M μ Γ ∧ AssIdentify M μ Γ 0 ∧ AssFiniVar M μ 0 ∧
      IsOpen Γ₀ ∧ Γ₀ ⊆ Γ ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ Γ₀ ∧
      stationarySet M μ Γ ⊆ Γ₀ ∧
      IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian M μ 0)).det ∧
      (∀ z, Continuous (fun γ ↦ sampleScoreDiff M γ z)) ∧
      (∀ γ, Measurable (sampleScoreDiff M γ)) ∧
      (∀ γ, MemLp (sampleScoreDiff M γ) 2 μ) ∧
      (∀ γ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ) ∧
      (∀ z, Continuous (fun γ ↦ ψ' γ z)) ∧
      (∀ γ, Measurable (ψ' γ)) ∧
      (∀ γ, MemLp (ψ' γ) 2 μ) ∧
      ¬ ContinuousAt (popGrad M μ) 0 ∧
      ¬ ContinuousOn (popGrad M μ) Γ ∧
      ¬ DifferentiableAt ℝ (popGrad M μ) 0 ∧
      ¬ AssRegPsi M μ Γ ∧
      ¬ AssSmooth M μ Γ 0 Γ₀ ∧
      ¬ AssSmoothJ M μ Γ Γ₀ ∧
      (¬ ∃ D : PerturbTrainingObs 1 2 1 1 → ℝ,
        Integrable D μ ∧ ∀ γ ∈ Γ, ∀ z, ‖sampleScoreDiff M γ z‖ ≤ D z) ∧
      (¬ ∃ (U : Set (EuclideanSpace ℝ (Fin 1)))
          (g' : EuclideanSpace ℝ (Fin 1) → PerturbTrainingObs 1 2 1 1 →
            (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
          (D' : PerturbTrainingObs 1 2 1 1 → ℝ),
        IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ U ∧
        (∀ γ ∈ U, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (g' γ z) γ) ∧
        Integrable D' μ ∧ ∀ γ ∈ U, ∀ z, ‖g' γ z‖ ≤ D' z) ∧
      (∀ n ≥ 1, ∀ ω, ∀ ε > 0, ∃ γ ∈ Γ,
        ε ≤ ‖empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω) - popGrad M μ γ‖) ∧
      (∀ ε > 0, ¬ Tendsto (fun n : ℕ ↦ P.real {ω | ∃ γ ∈ Γ,
        ε ≤ ‖empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω) - popGrad M μ γ‖})
        atTop (𝓝 0)) := by
  let Γ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let Γ₀ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 (1 / 2)
  obtain ⟨hstat, hId, hComp⟩ := env_assIdentify_and_compact
  obtain ⟨hFini, _, hdet⟩ := env_assFiniVar_and_hess0
  obtain ⟨γseq, hγseq_0, hγseq_ball, hγseq_blow⟩ := env_popGrad_seq_blowup
  have hΓ₀_sub : Γ₀ ⊆ Γ := Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by norm_num))
  have hno_env : ¬ ∃ D : PerturbTrainingObs 1 2 1 1 → ℝ,
      Integrable D (gpmMu 1) ∧ ∀ γ ∈ Γ, ∀ z, ‖sampleScoreDiff envModel γ z‖ ≤ D z := by
    rintro ⟨D, hD_int, hD_bd⟩
    have hbd : ∀ k : ℕ, ‖popGrad envModel (gpmMu 1) (γseq k)‖ ≤
        ∫ z, D z ∂(gpmMu 1) := fun k ↦ by
      have hmem : γseq k ∈ Γ :=
        hΓ₀_sub (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hγseq_ball k))
      rw [popGrad_def]
      exact (norm_integral_le_integral_norm _).trans (integral_mono
        ((env_memLp_score (γseq k)).integrable one_le_two).norm hD_int
        fun z ↦ hD_bd (γseq k) hmem z)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hγseq_blow.eventually_gt_atTop (∫ z, D z ∂(gpmMu 1)))
    linarith [hbd K, hK K le_rfl]
  have hno_env' : ¬ ∃ (U : Set (EuclideanSpace ℝ (Fin 1)))
      (g' : EuclideanSpace ℝ (Fin 1) → PerturbTrainingObs 1 2 1 1 →
        (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
      (D' : PerturbTrainingObs 1 2 1 1 → ℝ),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ U ∧
      (∀ γ ∈ U, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff envModel x z) (g' γ z) γ) ∧
      Integrable D' (gpmMu 1) ∧ ∀ γ ∈ U, ∀ z, ‖g' γ z‖ ≤ D' z := by
    rintro ⟨U, g', D', hU_open, h0_mem, hg'_fd, hD'_int, hD'_bd⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
    have hg'_eq : ∀ γ ∈ U, ∀ z, g' γ z = envPsi' γ z := fun γ hγ z ↦
      (hg'_fd γ hγ z).unique (env_sampleScoreDiff_hasFDerivAt γ z)
    have hbd_ball : ∀ γ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ, ∀ z,
        ‖sampleScoreDiff envModel γ z‖ ≤ ‖sampleScoreDiff envModel 0 z‖ + δ * D' z := by
      intro γ hγ z
      have hsub : sampleScoreDiff envModel γ z - sampleScoreDiff envModel 0 z =
          (∫ t in (0 : ℝ)..1, envPsi' (0 + t • (γ - 0)) z) (γ - 0) :=
        sub_eq_integral_fderiv_smul (convex_ball 0 δ)
          (fun x hx ↦ env_sampleScoreDiff_hasFDerivAt x z)
          (env_continuous_psi' z).continuousOn hγ (Metric.mem_ball_self hδ_pos)
      have hint_le : ‖∫ t in (0 : ℝ)..1, envPsi' (0 + t • (γ - 0)) z‖ ≤ D' z := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D' z)
          fun t ht ↦ ?_).trans_eq (by simp)
        have ht01 := Set.uIoc_subset_uIcc ht
        rw [Set.uIcc_of_le zero_le_one] at ht01
        have hmem_ball : (0 + t • (γ - 0) : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball 0 δ := by
          rw [Metric.mem_ball, dist_zero_right, zero_add, sub_zero, norm_smul,
            Real.norm_of_nonneg ht01.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht01.2).trans_lt
            (by simpa [dist_zero_right] using Metric.mem_ball.mp hγ)
        rw [← hg'_eq _ (hball hmem_ball) z]
        exact hD'_bd _ (hball hmem_ball) z
      have hdiff_le : ‖sampleScoreDiff envModel γ z - sampleScoreDiff envModel 0 z‖ ≤ δ * D' z := by
        rw [hsub, sub_zero]
        have hint_le' : ‖∫ t in (0 : ℝ)..1, envPsi' (0 + t • γ) z‖ ≤ D' z := by
          simpa only [sub_zero] using hint_le
        have hDnn : 0 ≤ D' z := (norm_nonneg _).trans (hD'_bd 0 h0_mem z)
        calc ‖(∫ t in (0 : ℝ)..1, envPsi' (0 + t • γ) z) γ‖
          _ ≤ ‖∫ t in (0 : ℝ)..1, envPsi' (0 + t • γ) z‖ * ‖γ‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ D' z * δ :=
              mul_le_mul hint_le' (by simpa [dist_zero_right] using (Metric.mem_ball.mp hγ).le)
                (norm_nonneg _) hDnn
          _ = δ * D' z := mul_comm _ _
      calc ‖sampleScoreDiff envModel γ z‖
        _ = ‖sampleScoreDiff envModel 0 z +
              (sampleScoreDiff envModel γ z - sampleScoreDiff envModel 0 z)‖ :=
            congrArg norm (by abel)
        _ ≤ ‖sampleScoreDiff envModel 0 z‖ +
              ‖sampleScoreDiff envModel γ z - sampleScoreDiff envModel 0 z‖ := norm_add_le _ _
        _ ≤ ‖sampleScoreDiff envModel 0 z‖ + δ * D' z := by gcongr
    let B : ℝ := ∫ z, (‖sampleScoreDiff envModel 0 z‖ + δ * D' z) ∂(gpmMu 1)
    have hB_int : Integrable (fun z ↦ ‖sampleScoreDiff envModel 0 z‖ + δ * D' z) (gpmMu 1) :=
      ((env_memLp_score 0).integrable one_le_two).norm.add (hD'_int.const_mul δ)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hγseq_0.eventually (Metric.ball_mem_nhds 0 hδ_pos))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hγseq_blow.eventually_gt_atTop B)
    let K := max K₁ K₂
    have hball_K : γseq K ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) δ := hK₁ K (le_max_left _ _)
    have hbd_K : ‖popGrad envModel (gpmMu 1) (γseq K)‖ ≤ B := by
      rw [popGrad_def]
      exact (norm_integral_le_integral_norm _).trans (integral_mono
        ((env_memLp_score (γseq K)).integrable one_le_two).norm hB_int
        fun z ↦ hbd_ball (γseq K) hball_K z)
    linarith [hbd_K, hK₂ K (le_max_right _ _)]
  have hdiscont0 : ¬ ContinuousAt (popGrad envModel (gpmMu 1)) 0 := by
    intro hc
    have htend : Tendsto (fun k ↦ ‖popGrad envModel (gpmMu 1) (γseq k)‖) atTop
        (𝓝 ‖popGrad envModel (gpmMu 1) 0‖) := hc.norm.tendsto.comp hγseq_0
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds
      (by linarith [norm_nonneg (popGrad envModel (gpmMu 1) 0)] :
        ‖popGrad envModel (gpmMu 1) 0‖ < ‖popGrad envModel (gpmMu 1) 0‖ + 1)))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
      (hγseq_blow.eventually_gt_atTop (‖popGrad envModel (gpmMu 1) 0‖ + 1))
    linarith [hK₁ (max K₁ K₂) (le_max_left _ _), hK₂ (max K₁ K₂) (le_max_right _ _)]
  have hulln_all : ∀ n ≥ 1, ∀ ω, ∀ ε > 0, ∃ γ ∈ Γ,
      ε ≤ ‖empiricalEstimatingEq envModel γ (fun i : Fin n ↦ gpmZ 1 i.1 ω) -
        popGrad envModel (gpmMu 1) γ‖ := by
    intro n _ ω ε hε
    have hemp_cont : Continuous (fun γ : EuclideanSpace ℝ (Fin 1) ↦
        ‖empiricalEstimatingEq envModel γ (fun i : Fin n ↦ gpmZ 1 i.1 ω)‖) := by
      simp_rw [empiricalEstimatingEq_def]
      exact ((continuous_finsetSum Finset.univ fun i _ ↦
        continuous_iff_continuousAt.mpr fun γ ↦
          (env_sampleScoreDiff_hasFDerivAt γ (gpmZ 1 i.1 ω)).continuousAt).const_smul
        (n : ℝ)⁻¹).norm
    obtain ⟨γ_max, _, hmax⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hemp_cont.continuousOn
    let Mω := ‖empiricalEstimatingEq envModel γ_max (fun i : Fin n ↦ gpmZ 1 i.1 ω)‖
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hγseq_blow.eventually_gt_atTop (Mω + ε))
    have hK_mem : γseq K ∈ Γ :=
      hΓ₀_sub (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hγseq_ball K))
    refine ⟨γseq K, hK_mem, ?_⟩
    have htri := norm_add_le
      (popGrad envModel (gpmMu 1) (γseq K) -
        empiricalEstimatingEq envModel (γseq K) (fun i : Fin n ↦ gpmZ 1 i.1 ω))
      (empiricalEstimatingEq envModel (γseq K) (fun i : Fin n ↦ gpmZ 1 i.1 ω))
    rw [sub_add_cancel] at htri
    have hle_max : ‖empiricalEstimatingEq envModel (γseq K) (fun i : Fin n ↦ gpmZ 1 i.1 ω)‖ ≤
        Mω := hmax hK_mem
    rw [norm_sub_rev]
    linarith [hK K le_rfl]
  refine ⟨envModel, gpmMu 1, Γ, Γ₀, envPsi', gpmP 1, gpmZ 1, inferInstance, inferInstance,
    gpmZ_indep 1, gpmZ_ident 1, gpmZ_map 1 0, env_hasPerturbedDGP, hstat, hComp, hId, hFini,
    Metric.isOpen_ball, hΓ₀_sub, Metric.mem_ball_self (by norm_num),
    by rw [hstat, singleton_subset_iff]; exact Metric.mem_ball_self (by norm_num), hdet,
    fun z ↦ continuous_iff_continuousAt.mpr fun γ ↦
      (env_sampleScoreDiff_hasFDerivAt γ z).continuousAt,
    env_measurable_score, env_memLp_score, fun γ z ↦ env_sampleScoreDiff_hasFDerivAt γ z,
    env_continuous_psi', env_measurable_psi', env_memLp_psi', hdiscont0, ?_, ?_, ?_, ?_, ?_,
    hno_env, hno_env', hulln_all, ?_⟩
  · intro hcont
    exact hdiscont0 (hcont.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one))
  · intro hdiff; exact hdiscont0 hdiff.continuousAt
  · intro hreg; obtain ⟨_, _, hD⟩ := assRegPsi_iff.mp hreg; exact hno_env hD
  · intro hsm
    obtain ⟨hopen, _, h0, g', hg', _, _, ⟨D', hD'_int, hD'_bd⟩, _⟩ := assSmooth_iff.mp hsm
    exact hno_env' ⟨Γ₀, g', D', hopen, h0, hg', hD'_int, hD'_bd⟩
  · intro hsmJ
    obtain ⟨_, _, _, _, hD, _⟩ := assSmoothJ_iff.mp hsmJ
    exact hno_env hD
  · intro ε hε htend
    have hev : ∀ᶠ n : ℕ in atTop, (gpmP 1).real {ω | ∃ γ ∈ Γ,
        ε ≤ ‖empiricalEstimatingEq envModel γ (fun i : Fin n ↦ gpmZ 1 i.1 ω) -
          popGrad envModel (gpmMu 1) γ‖} = 1 :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ by
        rw [show {ω | ∃ γ ∈ Γ, ε ≤ ‖empiricalEstimatingEq envModel γ
            (fun i : Fin n ↦ gpmZ 1 i.1 ω) - popGrad envModel (gpmMu 1) γ‖} = Set.univ from
          Set.eq_univ_iff_forall.mpr fun ω ↦ hulln_all n hn ω ε hε, probReal_univ]⟩
    have h1 := htend.congr' hev
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
    norm_num at h01

end EnvelopeCounterexample

end Papers.arxiv_2605_13284
