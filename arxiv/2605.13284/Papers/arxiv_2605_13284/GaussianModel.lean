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
public import Papers.arxiv_2605_13284.ErrataModels
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Normalized Product-Gaussian Perturbation Models and Disintegration Infrastructure

Provides normalized product-Gaussian probability infrastructure and generic `HasPerturbedDGP`
builders shared across the active 2D witness (`OverparametrizedWitness.lean`), envelope/regularity
errata (`EnvelopeErrata.lean`), and over-parameterized counterexamples (`Errata.lean`,
`RateErratum.lean`, `NormalityErratum.lean`):

* `gpPi`, `integral_pi_gaussianPDFReal`, `map_pi_gaussianReal_add`, `integral_latentDensity_1`,
  `latentMeasure_one_eq`: normalized product-Gaussian token/latent densities and pushforward laws.
* `gaussianPerturbModel`, `gp_scoreFn_eq`, `gp_sampleScoreDiff_eq`: two-step normalized Gaussian
  `ContinuousPerturbModel` on `ℝ²` and exact score / score-difference formulas.
* `GPMStep`, `gpmStepNur`, `GPMOmega`, `gpmNur`, `gpmToObs`, `gpmMu`, `gpmP`, `gpmZ`,
  `gpmZ_def`, `gpmB`, `gpmB_def`: canonical infinite i.i.d. product probability space with laws
  `hasLaw_obsD_div_sqrt2`, `hasLaw_gpmB`, `gpm_map_obsD_pair`, `gpm_seq0_hasLaw`, and
  `integral_gpmMu_obsD_mul_seq0`.
* `gpm_hasPerturbedDGP`, `gp_hasPerturbedDGP`: general two-step `HasPerturbedDGP` constructors.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology InnerProductSpace

namespace Papers.arxiv_2605_13284

section NormalizedGaussianModel

/-- Derivative `d/dt log (gaussianPDFReal t 1 x) = x - t`. -/
theorem hasDerivAt_log_gaussianPDFReal (x μ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (gaussianPDFReal t 1 x)) (x - μ) μ := by
  have heq : (fun t : ℝ ↦ Real.log (gaussianPDFReal t 1 x)) =
      fun t ↦ -Real.log √(2 * Real.pi) - (x - t) ^ 2 / 2 := by
    ext t; rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
    have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ (x - t) ^ 2) (2 * (x - μ) * (-1)) μ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (x - t) ^ 2) (2 * (x - μ) ^ (2 - 1) * (-1)) μ :=
      ((hasDerivAt_id μ).const_sub x).pow 2
    simpa using h1
  refine ((hasDerivAt_const μ (-Real.log √(2 * Real.pi))).sub (hd.div_const 2)).congr_deriv ?_
  ring

/-- Standard product Gaussian probability measure `𝒩(0, I_d)` on `TokenEmb d`. -/
def gpPi (d : ℕ) : Measure (TokenEmb d) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1

theorem gpPi_def (d : ℕ) : gpPi d = Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by rfl

instance instIsProbGpPi (d : ℕ) : IsProbabilityMeasure (gpPi d) := by
  rw [gpPi_def]; infer_instance

private lemma lintegral_fin_nat_prod_volume_eq_prod :
    ∀ {d : ℕ} (f : Fin d → ℝ → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ x : Fin d → ℝ, ∏ j : Fin d, f j (x j) ∂volume =
        ∏ j : Fin d, ∫⁻ x : ℝ, f j x ∂volume
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const,
      MeasureTheory.volume_pi, Measure.pi_empty_univ, one_mul]
  | d + 1, f, hf => by
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    let g : ℝ × (Fin d → ℝ) → ℝ≥0∞ :=
      fun p ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)
    have hcomp : ∀ p : ℝ × (Fin d → ℝ),
        (∏ j : Fin (d + 1),
          f j ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm p j)) =
          g p := fun p ↦ by
      rw [Fin.prod_univ_succ]; simp [g, Fin.insertNthEquiv]
    rw [← hmp.lintegral_comp' (f := fun x : Fin (d + 1) → ℝ ↦ ∏ j, f j (x j))
      ((Finset.measurable_prod Finset.univ fun j _ ↦
        (hf j).comp (measurable_pi_apply j)).aemeasurable)]
    simp_rw [hcomp]
    rw [Measure.volume_eq_prod]; dsimp only [g]
    rw [lintegral_prod_mul (f := fun x : ℝ ↦ f 0 x)
        (g := fun p : Fin d → ℝ ↦ ∏ j : Fin d, f j.succ (p j)) (hf 0).aemeasurable
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (hf j.succ).comp (measurable_pi_apply j)).aemeasurable,
      lintegral_fin_nat_prod_volume_eq_prod (fun j ↦ f j.succ) fun j ↦ hf j.succ,
      Fin.prod_univ_succ]

/-- Unit-integral normalization of the product Gaussian density `∏ j, gaussianPDFReal (m j) 1`. -/
theorem integral_pi_gaussianPDFReal (d : ℕ) (m : Fin d → ℝ) :
    ∫ x : TokenEmb d, (∏ j : Fin d, gaussianPDFReal (m j) 1 (x j)) ∂volume = 1 := by
  rw [integral_fin_nat_prod_volume_eq_prod fun j y ↦ gaussianPDFReal (m j) 1 y]
  simp_rw [integral_gaussianPDFReal_eq_one _ one_ne_zero, Finset.prod_const_one]

/-- Pushforward of `gpPi d` by translation `ε ↦ (j ↦ m j + ε j)` equals `volume.withDensity`. -/
theorem map_pi_gaussianReal_add (d : ℕ) (m : Fin d → ℝ) :
    (gpPi d).map (fun ε j ↦ m j + ε j) =
      (volume : Measure (TokenEmb d)).withDensity (fun x ↦
        ENNReal.ofReal (∏ j : Fin d, gaussianPDFReal (m j) 1 (x j))) := by
  have hm_pi : (gpPi d).map (fun ε j ↦ m j + ε j) =
      Measure.pi fun j : Fin d ↦ gaussianReal (m j) 1 := by
    rw [gpPi_def, Measure.pi_map_pi fun j ↦ (measurable_const_add (m j)).aemeasurable]
    refine congrArg Measure.pi (funext fun j ↦ ?_)
    rw [gaussianReal_map_const_add, zero_add]
  rw [hm_pi]; refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas : Measurable (fun x : TokenEmb d ↦
      ENNReal.ofReal (∏ j : Fin d, gaussianPDFReal (m j) 1 (x j))) :=
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j)).ennreal_ofReal
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have hind (x : TokenEmb d) :
      ((Set.univ.pi s).indicator (fun y : TokenEmb d ↦
        ENNReal.ofReal (∏ j : Fin d, gaussianPDFReal (m j) 1 (y j))) x) =
        ∏ j : Fin d, (s j).indicator (gaussianPDF (m j) 1) (x j) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        gaussianPDFReal_nonneg _ _ _]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Set.indicator_of_mem (hx j trivial), gaussianPDF]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨j₀, hj₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
  simp_rw [hind]
  rw [lintegral_fin_nat_prod_volume_eq_prod
    (fun j y ↦ (s j).indicator (gaussianPDF (m j) 1) y)
    (fun j ↦ (measurable_gaussianPDF _ _).indicator (hs j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [lintegral_indicator (hs j), gaussianReal_apply (m j) one_ne_zero (s j)]

/-- Unit-integral normalization of the standard 1D Gaussian latent density on `LatentVec 1`. -/
theorem integral_latentDensity_1 :
    ∫ w : LatentVec 1, gaussianPDFReal 0 1 (w 0) ∂volume = 1 := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  exact (hmp.integral_comp' (fun y : ℝ ↦ gaussianPDFReal 0 1 y)).trans
    (integral_gaussianPDFReal_eq_one 0 one_ne_zero)

/-- Equivalence between the 1D latent `withDensity` measure and `(gaussianReal 0 1).map eL`. -/
theorem latentMeasure_one_eq :
    (volume : Measure (LatentVec 1)).withDensity (fun w ↦
        ENNReal.ofReal (gaussianPDFReal 0 1 (w 0))) =
      (gaussianReal 0 1).map (fun (r : ℝ) (_ : Fin 1) ↦ r) := by
  ext s hs
  have hm_map : Measurable (fun (r : ℝ) (_ : Fin 1) ↦ r) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  rw [withDensity_apply _ hs, Measure.map_apply hm_map hs, gaussianReal_apply 0 one_ne_zero]
  have hvol := volume_preserving_funUnique (Fin 1) ℝ
  have hlin := hvol.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun r ↦ ENNReal.ofReal (gaussianPDFReal 0 1 r)) ((fun (r : ℝ) (_ : Fin 1) ↦ r) ⁻¹' s)
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹'
      ((fun (r : ℝ) (_ : Fin 1) ↦ r) ⁻¹' s) = s := by
    ext w
    have heq : (fun (_ : Fin 1) ↦ w 0) = w := by ext j; fin_cases j; rfl
    simp [heq]
  rwa [hpre] at hlin

/-- Normalized two-token Gaussian `ContinuousPerturbModel` on `ℝ²` (`γ = (θ, β)`) with
conditional mean `m θ β` at step `t = 1` and `0` at `t = 0`, standard product-Gaussian noise
`gpPi d`, and perturbation `T_β(w | ctx) = const β - ctx`. -/
def gaussianPerturbModel {d : ℕ} [NeZero d] (m : ℝ → ℝ → TokenEmb d) :
    ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ d 2 1 1 where
  paramTheta γ := γ 0
  paramBeta γ := γ 1
  tokenRefMeasure := volume
  latentRefMeasure := volume
  noiseMeasure := gpPi d
  noiseMeasure_isProb := inferInstance
  baseCondDensity θ t x ctx :=
    if h : 0 < t.1 then ∏ j : Fin d, gaussianPDFReal (m θ (ctx ⟨0, h⟩ 0) j) 1 (x j)
    else ∏ j : Fin d, gaussianPDFReal 0 1 (x j)
  baseCondDensity_nonneg _ _ _ _ := by
    split_ifs <;> exact Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg _ _ _
  baseCondDensity_measurable _ _ _ := by
    split_ifs <;> exact Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j)
  integral_baseCondDensity θ t ctx := by
    split_ifs with h
    · exact integral_pi_gaussianPDFReal d (fun j ↦ m θ (ctx ⟨0, h⟩ 0) j)
    · exact integral_pi_gaussianPDFReal d 0
  perturbMap β _ _ ctx := (fun _ _ ↦ β) - ctx
  latentDensity w := gaussianPDFReal 0 1 (w 0)
  latentDensity_nonneg _ := gaussianPDFReal_nonneg _ _ _
  latentDensity_measurable := (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply 0)
  integral_latentDensity := integral_latentDensity_1
  synthToken θ t ctx ε j := (if h : 0 < t.1 then m θ (ctx ⟨0, h⟩ 0) j else 0) + ε j
  synthToken_measurable _ _ _ :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
  synthToken_map θ t ctx := by
    by_cases h : 0 < t.1
    · simp only [h, ↓reduceDIte]
      exact map_pi_gaussianReal_add d (fun j ↦ m θ (ctx ⟨0, h⟩ 0) j)
    · simp only [h, ↓reduceDIte]
      exact map_pi_gaussianReal_add d 0

/-- Exact score formula for `gaussianPerturbModel m` from coordinate derivatives `dmVec`. -/
theorem gp_scoreFn_eq {d : ℕ} [NeZero d] {m : ℝ → ℝ → TokenEmb d}
    {dmVec : EuclideanSpace ℝ (Fin 2) → Fin d → EuclideanSpace ℝ (Fin 2)}
    (hm_fderiv : ∀ γ j, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ m (x 0) (x 1) j)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (dmVec γ j)) γ)
    (γ : EuclideanSpace ℝ (Fin 2)) (t : Fin 2) (x : TokenEmb d)
    (ctx : PrefixEmb d t.1) (w : LatentVec 1) :
    scoreFn (gaussianPerturbModel m) γ t x ctx w =
      if t = 0 then 0 else ∑ j : Fin d, (x j - m (γ 0) (γ 1) j) • dmVec γ j := by
  fin_cases t
  · simp only [Fin.zero_eta, ↓reduceIte]
    have heq : (fun γ' : EuclideanSpace ℝ (Fin 2) ↦
        perturbedLogLik (gaussianPerturbModel m) γ' 0 x ctx w) =
        fun _ ↦ Real.log (∏ j : Fin d, gaussianPDFReal 0 1 (x j)) := by
      ext γ'; simp [perturbedLogLik_def, gaussianPerturbModel]
    rw [scoreFn_def, gradVec_def, heq, (hasFDerivAt_const _ γ).fderiv]; simp
  · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]
    have heq : (fun γ' : EuclideanSpace ℝ (Fin 2) ↦
        perturbedLogLik (gaussianPerturbModel m) γ' 1 x ctx w) =
        fun γ' ↦ ∑ j : Fin d, Real.log (gaussianPDFReal (m (γ' 0) (γ' 1) j) 1 (x j)) := by
      ext γ'
      simp only [perturbedLogLik_def, gaussianPerturbModel, Fin.val_one, Nat.zero_lt_one,
        ↓reduceDIte, perturbedPrefix_def, add_sub_cancel]
      exact Real.log_prod fun j _ ↦ (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
    have hterm (j : Fin d) :
        HasFDerivAt (fun γ' : EuclideanSpace ℝ (Fin 2) ↦
            Real.log (gaussianPDFReal (m (γ' 0) (γ' 1) j) 1 (x j)))
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
            ((x j - m (γ 0) (γ 1) j) • dmVec γ j)) γ := by
      have h1 := (hasDerivAt_log_gaussianPDFReal (x j) (m (γ 0) (γ 1) j)).comp_hasFDerivAt γ
        (hm_fderiv γ j)
      refine h1.congr_fderiv ?_
      rw [map_smul]
    have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    rw [scoreFn_def, gradVec_def, heq, hsum.fderiv, ← map_sum,
      LinearIsometryEquiv.symm_apply_apply]

/-- Exact per-sample estimating function `ψ(γ; obs)` for `gaussianPerturbModel m`. -/
theorem gp_sampleScoreDiff_eq {d : ℕ} [NeZero d] {m : ℝ → ℝ → TokenEmb d}
    {dmVec : EuclideanSpace ℝ (Fin 2) → Fin d → EuclideanSpace ℝ (Fin 2)}
    (hm_fderiv : ∀ γ j, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ m (x 0) (x 1) j)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (dmVec γ j)) γ)
    (γ : EuclideanSpace ℝ (Fin 2)) (obs : PerturbTrainingObs d 2 1 1) :
    sampleScoreDiff (gaussianPerturbModel m) γ obs =
      ∑ j : Fin d, (obsD obs j - m (γ 0) (γ 1) j) • dmVec γ j := by
  rw [sampleScoreDiff_def, Fin.sum_univ_one, Fin.sum_univ_two,
    gp_scoreFn_eq hm_fderiv, gp_scoreFn_eq hm_fderiv,
    gp_scoreFn_eq hm_fderiv, gp_scoreFn_eq hm_fderiv]
  simp only [↓reduceIte, sub_self, Fin.reduceEq, zero_add]
  have hsyn (j : Fin d) : synthObsToken (gaussianPerturbModel m) γ obs 0 1 j =
      m (γ 0) (γ 1) j + obs.tildeNoise 0 1 j := by
    simp [synthObsToken_def, gaussianPerturbModel, perturbedPrefix_def]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsyn j, ← sub_smul]; congr 1; rw [obsD_def]; ring

/-- Per-step underlying noise atom `(w_t, w*_t, w̃_t, (X_t, ε̃_t))` for two-step DGP models. -/
abbrev GPMStep (d : ℕ) : Type := (ℝ × ℝ × ℝ) × (TokenEmb d × TokenEmb d)

/-- Canonical probability measure for a single two-step DGP noise tuple. -/
def gpmStepNur (d : ℕ) : Measure (GPMStep d) :=
  ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).prod
    ((gpPi d).prod (gpPi d))

theorem gpmStepNur_def (d : ℕ) :
    gpmStepNur d = ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).prod
      ((gpPi d).prod (gpPi d)) := by rfl

instance instIsProbGpmStepNur (d : ℕ) : IsProbabilityMeasure (gpmStepNur d) := by
  dsimp only [gpmStepNur]; infer_instance

private lemma gpmStepNur_map_snd_fst (d : ℕ) :
    (gpmStepNur d).map (fun s : GPMStep d ↦ s.2.1) = gpPi d := by
  have heq : (fun s : GPMStep d ↦ s.2.1) = Prod.fst ∘ Prod.snd := rfl
  rw [heq, ← Measure.map_map measurable_fst measurable_snd, gpmStepNur, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

private lemma gpmStepNur_map_snd_snd (d : ℕ) :
    (gpmStepNur d).map (fun s : GPMStep d ↦ s.2.2) = gpPi d := by
  have heq : (fun s : GPMStep d ↦ s.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [heq, ← Measure.map_map measurable_snd measurable_snd, gpmStepNur, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

/-- Underlying per-observation product outcome space for two-step `PerturbTrainingObs d 2 1 1`. -/
abbrev GPMOmega (d : ℕ) : Type := GPMStep d × GPMStep d

/-- Joint probability measure `gpmStepNur d × gpmStepNur d` on `GPMOmega d`. -/
def gpmNur (d : ℕ) : Measure (GPMOmega d) := (gpmStepNur d).prod (gpmStepNur d)

theorem gpmNur_def (d : ℕ) : gpmNur d = (gpmStepNur d).prod (gpmStepNur d) := by rfl

instance instIsProbGpmNur (d : ℕ) : IsProbabilityMeasure (gpmNur d) := by
  dsimp only [gpmNur]; infer_instance

/-- Extract a two-step `PerturbTrainingObs d 2 1 1` realization from `GPMOmega d`. -/
def gpmToObs (d : ℕ) (q : GPMOmega d) : PerturbTrainingObs d 2 1 1 where
  seq t := if t.1 = 0 then q.1.2.1 else q.2.2.1
  latent _ t _ := if t.1 = 0 then q.1.1.1 else q.2.1.1
  tildeLatent _ t _ := if t.1 = 0 then q.1.1.2.2 else q.2.1.2.2
  tildeNoise _ t := if t.1 = 0 then q.1.2.2 else q.2.2.2

theorem gpmToObs_def (d : ℕ) (q : GPMOmega d) :
    gpmToObs d q =
      { seq := fun t ↦ if t.1 = 0 then q.1.2.1 else q.2.2.1
        latent := fun _ t _ ↦ if t.1 = 0 then q.1.1.1 else q.2.1.1
        tildeLatent := fun _ t _ ↦ if t.1 = 0 then q.1.1.2.2 else q.2.1.2.2
        tildeNoise := fun _ t ↦ if t.1 = 0 then q.1.2.2 else q.2.2.2 } := by rfl

/-- Measurability of `gpmToObs d`. -/
theorem measurable_gpmToObs (d : ℕ) : Measurable (gpmToObs d) := by
  refine measurable_perturbObs ?_ ?_ ?_ ?_
  · intro t j; fin_cases t <;> dsimp [gpmToObs]
    · exact (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    · exact (measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · intro _ t _; fin_cases t <;> dsimp [gpmToObs]
    · exact measurable_fst.comp (measurable_fst.comp measurable_fst)
    · exact measurable_fst.comp (measurable_fst.comp measurable_snd)
  · intro _ t _; fin_cases t <;> dsimp [gpmToObs]
    · exact measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
    · exact measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  · intro _ t j; fin_cases t <;> dsimp [gpmToObs]
    · exact (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
    · exact (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- Canonical pushforward observation distribution `gpmMu d` on `PerturbTrainingObs d 2 1 1`. -/
def gpmMu (d : ℕ) : Measure (PerturbTrainingObs d 2 1 1) := (gpmNur d).map (gpmToObs d)

instance instIsProbGpmMu (d : ℕ) : IsProbabilityMeasure (gpmMu d) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_gpmToObs d).aemeasurable).mpr inferInstance

/-- Canonical infinite i.i.d. product measure `gpmP d` on `ℕ → GPMOmega d`. -/
def gpmP (d : ℕ) : Measure (ℕ → GPMOmega d) := Measure.infinitePi fun _ ↦ gpmNur d

instance instIsProbGpmP (d : ℕ) : IsProbabilityMeasure (gpmP d) := by
  dsimp only [gpmP]; infer_instance

/-- Canonical i.i.d. observation process `gpmZ d i ω := gpmToObs d (ω i)`. -/
def gpmZ (d : ℕ) (i : ℕ) (ω : ℕ → GPMOmega d) : PerturbTrainingObs d 2 1 1 :=
  gpmToObs d (ω i)

theorem gpmZ_def (d : ℕ) (i : ℕ) (ω : ℕ → GPMOmega d) :
    gpmZ d i ω = gpmToObs d (ω i) := by rfl

/-- Standardized Gaussian coordinate variable `obsD (gpmZ d i ω) j / √2 ~ 𝒩(0, 1)`. -/
def gpmB (d : ℕ) (j : Fin d) (i : ℕ) (ω : ℕ → GPMOmega d) : ℝ :=
  obsD (gpmZ d i ω) j / √2

theorem gpmB_def (d : ℕ) (j : Fin d) (i : ℕ) (ω : ℕ → GPMOmega d) :
    gpmB d j i ω = obsD (gpmZ d i ω) j / √2 := by rfl

theorem gpmZ_map (d : ℕ) (i : ℕ) : (gpmP d).map (gpmZ d i) = gpmMu d := by
  change (gpmP d).map (gpmToObs d ∘ fun ω : ℕ → GPMOmega d ↦ ω i) = (gpmNur d).map (gpmToObs d)
  rw [← Measure.map_map (measurable_gpmToObs d) (measurable_pi_apply i), gpmP,
    Measure.infinitePi_map_eval]

theorem measurable_gpmZ (d : ℕ) (i : ℕ) : Measurable (gpmZ d i) :=
  (measurable_gpmToObs d).comp (measurable_pi_apply i)

theorem gpmZ_indep (d : ℕ) : iIndepFun (gpmZ d) (gpmP d) :=
  (iIndepFun_infinitePi fun _ ↦ measurable_id).comp (fun _ ↦ gpmToObs d)
    fun _ ↦ measurable_gpmToObs d

theorem gpmZ_ident (d : ℕ) (i : ℕ) : IdentDistrib (gpmZ d i) (gpmZ d 0) (gpmP d) (gpmP d) :=
  ⟨(measurable_gpmZ d i).aemeasurable, (measurable_gpmZ d 0).aemeasurable,
    (gpmZ_map d i).trans (gpmZ_map d 0).symm⟩

theorem measurable_gpmB (d : ℕ) (j : Fin d) (i : ℕ) : Measurable (gpmB d j i) :=
  ((measurable_obsD j).comp (measurable_gpmZ d i)).div_const _

theorem iIndepFun_gpmB (d : ℕ) (j : Fin d) : iIndepFun (gpmB d j) (gpmP d) :=
  (iIndepFun_infinitePi fun _ ↦ measurable_id).comp
    (fun _ q ↦ obsD (gpmToObs d q) j / √2)
    fun _ ↦ ((measurable_obsD j).comp (measurable_gpmToObs d)).div_const _

private lemma gpPi_coord_hasLaw (d : ℕ) (j : Fin d) :
    HasLaw (fun x : TokenEmb d ↦ x j) (gaussianReal 0 1) (gpPi d) :=
  ⟨(measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j).map_eq⟩

private lemma gpmStepNur_snd_pair_hasLaw (d : ℕ) (j : Fin d) :
    HasLaw (fun s : GPMStep d ↦ (s.2.1 j, s.2.2 j))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gpmStepNur d) := by
  let f : TokenEmb d × TokenEmb d → ℝ × ℝ := Prod.map (fun x ↦ x j) (fun x ↦ x j)
  have hf : Measurable f := (measurable_pi_apply j).prodMap (measurable_pi_apply j)
  refine ⟨(hf.comp measurable_snd).aemeasurable, ?_⟩
  change (gpmStepNur d).map (f ∘ Prod.snd) = _
  rw [← Measure.map_map hf measurable_snd, gpmStepNur, Measure.map_snd_prod,
    measure_univ, one_smul,
    ← Measure.map_prod_map _ _ (measurable_pi_apply j) (measurable_pi_apply j),
    (gpPi_coord_hasLaw d j).map_eq]

private lemma prod_diffDiv_map_eq :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ (p.1 - p.2) / √2) =
      gaussianReal 0 1 := by
  let ν₀ := gaussianReal 0 1
  have hind_fst_snd : IndepFun (fun p : ℝ × ℝ ↦ p.1) (fun p : ℝ × ℝ ↦ p.2) (ν₀.prod ν₀) :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by
        simp [show (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id from rfl,
          Measure.map_fst_prod, Measure.map_snd_prod])
  have hind : IndepFun (fun p : ℝ × ℝ ↦ p.1) (fun p : ℝ × ℝ ↦ -p.2) (ν₀.prod ν₀) :=
    hind_fst_snd.comp measurable_id measurable_neg
  have h1 : HasLaw (fun p : ℝ × ℝ ↦ p.1) ν₀ (ν₀.prod ν₀) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have h2 : HasLaw (fun p : ℝ × ℝ ↦ -p.2) ν₀ (ν₀.prod ν₀) :=
    ⟨(measurable_neg.comp measurable_snd).aemeasurable, by
      change Measure.map (Neg.neg ∘ Prod.snd) (ν₀.prod ν₀) = ν₀
      rw [← Measure.map_map measurable_neg measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, gaussianReal_map_neg, neg_zero]⟩
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have hsum_law : HasLaw (fun p : ℝ × ℝ ↦ p.1 + -p.2) (gaussianReal (0 + 0) (1 + 1)) (ν₀.prod ν₀) :=
    ⟨(measurable_fst.add (measurable_neg.comp measurable_snd)).aemeasurable, hsum⟩
  have hdiv := gaussianReal_const_mul hsum_law (√2)⁻¹
  have hdiv_eq : (ν₀.prod ν₀).map (fun p : ℝ × ℝ ↦ (√2)⁻¹ * (p.1 + -p.2)) = gaussianReal 0 1 := by
    convert hdiv.map_eq using 2
    · ring
    · ext; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have heq : (fun p : ℝ × ℝ ↦ (p.1 - p.2) / √2) = fun p ↦ (√2)⁻¹ * (p.1 + -p.2) := by
    ext p; ring
  rw [heq]; exact hdiv_eq

/-- Normalized standard Gaussian law `𝒩(0, 1)` of `(obsD obs j) / √2` under `gpmMu d`. -/
theorem hasLaw_obsD_div_sqrt2 (d : ℕ) (j : Fin d) :
    HasLaw (fun obs : PerturbTrainingObs d 2 1 1 ↦ obsD obs j / √2)
      (gaussianReal 0 1) (gpmMu d) := by
  let g : PerturbTrainingObs d 2 1 1 → ℝ := fun obs ↦ obsD obs j / √2
  have hg : Measurable g := (measurable_obsD j).div_const _
  refine ⟨hg.aemeasurable, ?_⟩
  rw [gpmMu, Measure.map_map hg (measurable_gpmToObs d)]
  have hcomp : g ∘ gpmToObs d = (fun p : ℝ × ℝ ↦ (p.1 - p.2) / √2) ∘
      (fun q : GPMOmega d ↦ (q.2.2.1 j, q.2.2.2 j)) := by
    ext q; simp [g, obsD_def, gpmToObs]
  have hp : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) / √2) :=
    (measurable_fst.sub measurable_snd).div_const _
  have hq : Measurable (fun q : GPMOmega d ↦ (q.2.2.1 j, q.2.2.2 j)) :=
    ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd) |>.prodMk
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))).comp measurable_snd
  have hs : Measurable (fun s : GPMStep d ↦ (s.2.1 j, s.2.2 j)) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd) |>.prodMk
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have hpair : (gpmNur d).map (fun q : GPMOmega d ↦ (q.2.2.1 j, q.2.2.2 j)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have heq : (fun q : GPMOmega d ↦ (q.2.2.1 j, q.2.2.2 j)) =
        (fun s : GPMStep d ↦ (s.2.1 j, s.2.2 j)) ∘ Prod.snd := rfl
    rw [heq, ← Measure.map_map hs measurable_snd, gpmNur, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact (gpmStepNur_snd_pair_hasLaw d j).map_eq
  rw [hcomp, ← Measure.map_map hp hq, hpair, prod_diffDiv_map_eq]

/-- Exact standard Gaussian law `𝒩(0, 1)` of `gpmB d j i` under `gpmP d`. -/
theorem hasLaw_gpmB (d : ℕ) (j : Fin d) (i : ℕ) :
    HasLaw (gpmB d j i) (gaussianReal 0 1) (gpmP d) := by
  refine ⟨(measurable_gpmB d j i).aemeasurable, ?_⟩
  have heq : gpmB d j i = (fun obs ↦ obsD obs j / √2) ∘ gpmZ d i := by
    ext ω; rfl
  rw [heq, ← Measure.map_map ((measurable_obsD j).div_const _) (measurable_gpmZ d i),
    gpmZ_map, (hasLaw_obsD_div_sqrt2 d j).map_eq]

/-- Square integrability `MemLp (obsD · j) 2 (gpmMu d)` for any coordinate `j : Fin d`. -/
theorem gpm_obsD_memLp (d : ℕ) (j : Fin d) :
    MemLp (fun obs : PerturbTrainingObs d 2 1 1 ↦ obsD obs j) 2 (gpmMu d) := by
  have hB_lp : MemLp (fun obs : PerturbTrainingObs d 2 1 1 ↦ obsD obs j / √2) 2 (gpmMu d) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hasLaw_obsD_div_sqrt2 d j).aemeasurable).mp
      (by rw [(hasLaw_obsD_div_sqrt2 d j).map_eq]; exact memLp_id_gaussianReal 2)
  simpa [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))] using
    hB_lp.const_mul √2

/-- Zero expectation `∫ obs, obsD obs j ∂(gpmMu d) = 0`. -/
theorem gpm_integral_obsD_eq_zero (d : ℕ) (j : Fin d) :
    ∫ obs : PerturbTrainingObs d 2 1 1, obsD obs j ∂(gpmMu d) = 0 := by
  have h1 : ∫ obs : PerturbTrainingObs d 2 1 1, obsD obs j / √2 ∂(gpmMu d) = 0 := by
    calc ∫ obs : PerturbTrainingObs d 2 1 1, obsD obs j / √2 ∂(gpmMu d)
      _ = ∫ y : ℝ, id y ∂((gpmMu d).map fun obs ↦ obsD obs j / √2) :=
          (integral_map (hasLaw_obsD_div_sqrt2 d j).aemeasurable
            measurable_id.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, id y ∂gaussianReal 0 1 := by rw [(hasLaw_obsD_div_sqrt2 d j).map_eq]
      _ = 0 := by simp [id_eq]
  have h2 : ∫ obs : PerturbTrainingObs d 2 1 1, obsD obs j ∂(gpmMu d) =
      √2 * ∫ obs : PerturbTrainingObs d 2 1 1, obsD obs j / √2 ∂(gpmMu d) := by
    rw [← integral_const_mul]
    congr 1; ext obs; field_simp [(Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
  rw [h2, h1, mul_zero]

/-- Standard Gaussian law `𝒩(0, 1)` of the step-0 token entry `obs.seq 0 j` under `gpmMu d`. -/
theorem gpm_seq0_hasLaw (d : ℕ) (j : Fin d) :
    HasLaw (fun obs : PerturbTrainingObs d 2 1 1 ↦ obs.seq 0 j) (gaussianReal 0 1) (gpmMu d) := by
  refine ⟨((measurable_obs_seq (d := d) (L := 2) (K := 1) (r := 1) 0 j)).aemeasurable, ?_⟩
  rw [gpmMu, Measure.map_map (measurable_obs_seq 0 j) (measurable_gpmToObs d)]
  have hs21 : Measurable (fun s : GPMStep d ↦ s.2.1) := measurable_fst.comp measurable_snd
  have heq : ((fun obs : PerturbTrainingObs d 2 1 1 ↦ obs.seq 0 j) ∘ gpmToObs d) =
      ((fun x : TokenEmb d ↦ x j) ∘ (fun s : GPMStep d ↦ s.2.1)) ∘ Prod.fst := rfl
  rw [heq, ← Measure.map_map ((measurable_pi_apply j).comp hs21) measurable_fst, gpmNur,
    Measure.map_fst_prod, measure_univ, one_smul, ← Measure.map_map (measurable_pi_apply j) hs21,
    gpmStepNur_map_snd_fst, (gpPi_coord_hasLaw d j).map_eq]

/-- Independence factorization `∫ obs, obsD obs j * f (obs.seq 0 k) ∂(gpmMu d) = 0`. -/
theorem integral_gpmMu_obsD_mul_seq0 (d : ℕ) (j k : Fin d) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    ∫ obs : PerturbTrainingObs d 2 1 1, obsD obs j * f (obs.seq 0 k) ∂(gpmMu d) = 0 := by
  have hs21 : Measurable (fun s : GPMStep d ↦ s.2.1) := measurable_fst.comp measurable_snd
  have hf_step : Integrable (fun s : GPMStep d ↦ f (s.2.1 k)) (gpmStepNur d) := by
    have hm : (gpmStepNur d).map (fun s : GPMStep d ↦ s.2.1 k) = gaussianReal 0 1 := by
      have heq : (fun s : GPMStep d ↦ s.2.1 k) =
          (fun x : TokenEmb d ↦ x k) ∘ fun s : GPMStep d ↦ s.2.1 := rfl
      rw [heq, ← Measure.map_map (measurable_pi_apply k) hs21, gpmStepNur_map_snd_fst,
        (gpPi_coord_hasLaw d k).map_eq]
    have hms : Measurable (fun s : GPMStep d ↦ s.2.1 k) := (measurable_pi_apply k).comp hs21
    exact (integrable_map_measure (by rw [hm]; exact hf.aestronglyMeasurable) hms.aemeasurable).mp
      (by rwa [hm])
  have hobs_int : Integrable (fun s : GPMStep d ↦ s.2.1 j - s.2.2 j) (gpmStepNur d) := by
    have h2 : Integrable (fun q : GPMOmega d ↦ obsD (gpmToObs d q) j) (gpmNur d) :=
      (integrable_map_measure ((gpm_obsD_memLp d j).integrable one_le_two).aestronglyMeasurable
        (measurable_gpmToObs d).aemeasurable).mp ((gpm_obsD_memLp d j).integrable one_le_two)
    simp only [obsD_def] at h2
    have h2s : Integrable (fun q : GPMStep d × GPMStep d ↦ q.2.2.1 j - q.2.2.2 j)
        ((gpmStepNur d).prod (gpmStepNur d)) := h2
    obtain ⟨_, h2'⟩ := h2s.prod_right_ae.exists
    exact h2'
  have hobs_zero : ∫ s : GPMStep d, (s.2.1 j - s.2.2 j) ∂(gpmStepNur d) = 0 := by
    have heq := gpm_integral_obsD_eq_zero d j
    rw [gpmMu, integral_map (measurable_gpmToObs d).aemeasurable
      ((gpm_obsD_memLp d j).integrable one_le_two).aestronglyMeasurable] at heq
    simp_rw [obsD_def] at heq
    have heq' : ∫ q : GPMStep d × GPMStep d, (q.2.2.1 j - q.2.2.2 j)
        ∂((gpmStepNur d).prod (gpmStepNur d)) = 0 := heq
    rw [integral_prod_symm _ (hobs_int.comp_snd (μ := gpmStepNur d))] at heq'
    dsimp only at heq'
    simp_rw [integral_const, probReal_univ, one_smul] at heq'
    exact heq'
  have haes : AEStronglyMeasurable
      (fun obs : PerturbTrainingObs d 2 1 1 ↦ obsD obs j * f (obs.seq 0 k)) (gpmMu d) := by
    have hf_aes : AEStronglyMeasurable (fun x : ℝ ↦ f x) ((gpmMu d).map (fun obs ↦ obs.seq 0 k)) :=
      by rw [(gpm_seq0_hasLaw d k).map_eq]; exact hf.aestronglyMeasurable
    exact (measurable_obsD j).aestronglyMeasurable.mul
      (hf_aes.comp_aemeasurable (gpm_seq0_hasLaw d k).aemeasurable)
  rw [gpmMu, integral_map (measurable_gpmToObs d).aemeasurable haes]
  have hcomp : (fun q : GPMOmega d ↦
      obsD (gpmToObs d q) j * f ((gpmToObs d q).seq 0 k)) =
      fun q ↦ f (q.1.2.1 k) * (q.2.2.1 j - q.2.2.2 j) := by
    ext q; simp [obsD_def, gpmToObs, mul_comm]
  rw [hcomp, gpmNur, integral_prod_mul (f := fun s : GPMStep d ↦ f (s.2.1 k))
    (g := fun s : GPMStep d ↦ s.2.1 j - s.2.2 j), hobs_zero, mul_zero]

private lemma measurePreserving_prodAssoc {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μA : Measure A) (μB : Measure B) (μC : Measure C)
    [SFinite μA] [SFinite μB] [SFinite μC] :
    MeasurePreserving MeasurableEquiv.prodAssoc ((μA.prod μB).prod μC) (μA.prod (μB.prod μC)) :=
  ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩

private lemma measurePreserving_prodProdProdComm {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] :
    MeasurePreserving (fun p : (A × B) × (C × D) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h1 := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h2 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μB μC μD).symm
  have h3 := (MeasurePreserving.id μA).prod
    ((Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD))
  have h4 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μC μB μD)
  have h5 := (measurePreserving_prodAssoc μA μC (μB.prod μD)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private lemma gpPi_map_pair {d : ℕ} {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂) :
    (gpPi d).map (fun x : TokenEmb d ↦ (x j₁, x j₂)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hm : Measurable (fun x : TokenEmb d ↦ (x j₁, x j₂)) :=
    (measurable_pi_apply j₁).prodMk (measurable_pi_apply j₂)
  refine (Measure.prod_eq fun s₁ s₂ hs₁ hs₂ ↦ ?_).symm
  rw [Measure.map_apply hm (hs₁.prod hs₂)]
  let t : Fin d → Set ℝ := fun j ↦ if j = j₁ then s₁ else if j = j₂ then s₂ else Set.univ
  have hpre : (fun x : TokenEmb d ↦ (x j₁, x j₂)) ⁻¹' (s₁ ×ˢ s₂) = Set.univ.pi t := by
    ext x; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, t]; constructor
    · rintro ⟨h1, h2⟩ j; split_ifs with h_1 h_2
      · rwa [h_1]
      · rwa [h_2]
      · trivial
    · intro h; refine ⟨?_, ?_⟩
      · simpa using h j₁
      · simpa [hne.symm] using h j₂
  rw [hpre, gpPi_def, Measure.pi_pi _]
  have hprod : ∏ j : Fin d, gaussianReal 0 1 (t j) =
      gaussianReal 0 1 s₁ * gaussianReal 0 1 s₂ := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
      ← Finset.mul_prod_erase (Finset.univ.erase j₁) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
    have h1 : gaussianReal 0 1 (t j₁) = gaussianReal 0 1 s₁ := by simp [t]
    have h2 : gaussianReal 0 1 (t j₂) = gaussianReal 0 1 s₂ := by simp [t, hne.symm]
    have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂, gaussianReal 0 1 (t j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [t, hj1, hj2]
    rw [h1, h2, hrest, mul_one]
  exact hprod

/-- Joint i.i.d. standard Gaussian law of `(obsD obs j₁ / √2, obsD obs j₂ / √2)` for `j₁ ≠ j₂`. -/
theorem gpm_map_obsD_pair {d : ℕ} {j₁ j₂ : Fin d} (hne : j₁ ≠ j₂) :
    HasLaw (fun obs : PerturbTrainingObs d 2 1 1 ↦ (obsD obs j₁ / √2, obsD obs j₂ / √2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gpmMu d) := by
  let ν₀ := gaussianReal 0 1
  let g : PerturbTrainingObs d 2 1 1 → ℝ × ℝ := fun obs ↦ (obsD obs j₁ / √2, obsD obs j₂ / √2)
  have hg : Measurable g :=
    ((measurable_obsD j₁).div_const _).prodMk ((measurable_obsD j₂).div_const _)
  refine ⟨hg.aemeasurable, ?_⟩
  rw [gpmMu, Measure.map_map hg (measurable_gpmToObs d)]
  let eToken : TokenEmb d → ℝ × ℝ := fun x ↦ (x j₁, x j₂)
  have heToken : Measurable eToken := (measurable_pi_apply j₁).prodMk (measurable_pi_apply j₂)
  let hPair : TokenEmb d × TokenEmb d → (ℝ × ℝ) × (ℝ × ℝ) := Prod.map eToken eToken
  have hhPair : Measurable hPair := heToken.prodMap heToken
  let fMid : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun u ↦ ((u.1.1, u.2.1), (u.1.2, u.2.2))
  have hfMid : Measurable fMid :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  let diffDiv : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) / √2
  have hdiffDiv : Measurable diffDiv := (measurable_fst.sub measurable_snd).div_const _
  have hcomp : g ∘ gpmToObs d = ((Prod.map diffDiv diffDiv ∘ fMid) ∘ hPair) ∘
      (Prod.snd ∘ Prod.snd) := by
    ext q <;> simp [g, obsD_def, gpmToObs, diffDiv, fMid, hPair, eToken]
  rw [hcomp, ← Measure.map_map (((hdiffDiv.prodMap hdiffDiv).comp hfMid).comp hhPair)
      (measurable_snd.comp measurable_snd),
    ← Measure.map_map measurable_snd measurable_snd, gpmNur, Measure.map_snd_prod,
    measure_univ, one_smul, gpmStepNur, Measure.map_snd_prod, measure_univ, one_smul,
    ← Measure.map_map ((hdiffDiv.prodMap hdiffDiv).comp hfMid) hhPair,
    show ((gpPi d).prod (gpPi d)).map hPair = (ν₀.prod ν₀).prod (ν₀.prod ν₀) from by
      rw [← Measure.map_prod_map (gpPi d) (gpPi d) heToken heToken, gpPi_map_pair hne],
    ← Measure.map_map (hdiffDiv.prodMap hdiffDiv) hfMid,
    (measurePreserving_prodProdProdComm ν₀ ν₀ ν₀ ν₀).map_eq,
    ← Measure.map_prod_map (ν₀.prod ν₀) (ν₀.prod ν₀) hdiffDiv hdiffDiv, prod_diffDiv_map_eq]

private lemma infinitePi_eval_disintegrate {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀)
    [IsProbabilityMeasure ν] (i : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (H : Ω₀ → F)
    (hint : Integrable (fun ω ↦ H (ω i)) (Measure.infinitePi fun _ ↦ ν)) :
    Integrable H ν ∧
      ∫ ω, H (ω i) ∂(Measure.infinitePi fun _ ↦ ν) = ∫ q, H q ∂ν := by
  let P : Measure (ℕ → Ω₀) := Measure.infinitePi fun _ ↦ ν
  let eSwap : (ℕ → Ω₀) ≃ᵐ (ℕ → Ω₀) := MeasurableEquiv.piCongrLeft (fun _ ↦ Ω₀) (Equiv.swap 0 i)
  have heSwap_mp : MeasurePreserving eSwap P P :=
    ⟨eSwap.measurable, by simpa [eSwap, P] using
      Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ ν) (Equiv.swap 0 i)⟩
  let eShift : (ℕ → Ω₀) ≃ᵐ Ω₀ × (ℕ → Ω₀) :=
    { toFun := fun ω ↦ (ω 0, fun k ↦ ω (k + 1))
      invFun := fun p k ↦ match k with | 0 => p.1 | m + 1 => p.2 m
      left_inv := fun ω ↦ by ext k; cases k <;> rfl
      right_inv := fun p ↦ by ext <;> [rfl; rfl]
      measurable_toFun :=
        (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
      measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
        cases k with
        | zero => exact measurable_fst
        | succ m => exact (measurable_pi_apply m).comp measurable_snd }
  have heShift_symm_mp : MeasurePreserving eShift.symm (ν.prod P) P := by
    refine ⟨eShift.symm.measurable, Measure.eq_infinitePi (fun _ ↦ ν) fun s t ht ↦ ?_⟩
    rw [Measure.map_apply eShift.symm.measurable
      (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
    let s₀ : Finset ℕ := s.preimage Nat.succ (fun _ _ _ _ h ↦ Nat.succ.inj h)
    have hpre : eShift.symm ⁻¹' ((s : Set ℕ).pi t) =
        (if 0 ∈ s then t 0 else Set.univ) ×ˢ ((s₀ : Set ℕ).pi fun m ↦ t (m + 1)) := by
      ext p; constructor
      · intro hp
        refine ⟨?_, fun m hm ↦ ?_⟩
        · by_cases h0 : 0 ∈ s
          · simpa [h0, eShift] using hp 0 h0
          · simp [h0]
        · have hms : Nat.succ m ∈ s := Finset.mem_preimage.mp hm
          simpa [eShift, Nat.succ_eq_add_one] using hp (Nat.succ m) hms
      · rintro ⟨h0p, hmp⟩ k hk
        cases k with
        | zero =>
          simp only [show 0 ∈ s from hk, ite_true] at h0p
          simpa [eShift] using h0p
        | succ m =>
          have hm : m ∈ s₀ := Finset.mem_preimage.mpr hk
          simpa [eShift, Nat.succ_eq_add_one] using hmp m hm
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun m _ ↦ ht (m + 1)]
    have himg : s₀.image Nat.succ = s.erase 0 := by
      ext k; simp only [Finset.mem_image, Finset.mem_erase, s₀]
      cases k with
      | zero => simp
      | succ m => exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨Nat.succ_ne_zero m, h ▸ Finset.mem_preimage.mp ha⟩,
          fun ⟨_, hm⟩ ↦ ⟨m, Finset.mem_preimage.mpr hm, rfl⟩⟩
    have hprod_s₀ : ∏ m ∈ s₀, ν (t (m + 1)) = ∏ k ∈ s.erase 0, ν (t k) := by
      rw [← himg, Finset.prod_image fun _ _ _ _ h ↦ Nat.succ.inj h]
    rw [hprod_s₀]; by_cases h0 : 0 ∈ s
    · simp only [h0, ite_true]; exact Finset.mul_prod_erase s (fun k ↦ ν (t k)) h0
    · simp only [h0, ite_false, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]
  have hmp : MeasurePreserving (eSwap.trans eShift) P (ν.prod P) :=
    heShift_symm_mp.symm.comp heSwap_mp
  have hfst : ∀ ω, ((eSwap.trans eShift) ω).1 = ω i := fun ω ↦ by
    change Equiv.piCongrLeft (fun _ ↦ Ω₀) (Equiv.swap 0 i) ω 0 = ω i
    have h0eq : (0 : ℕ) = Equiv.swap 0 i i := (Equiv.swap_apply_right 0 i).symm
    rw [show Equiv.piCongrLeft (fun _ ↦ Ω₀) (Equiv.swap 0 i) ω 0 =
        Equiv.piCongrLeft (fun _ ↦ Ω₀) (Equiv.swap 0 i) ω (Equiv.swap 0 i i) from
      congrArg _ h0eq, Equiv.piCongrLeft_apply_apply]
  have hint_prod : Integrable (fun p : Ω₀ × (ℕ → Ω₀) ↦ H p.1) (ν.prod P) :=
    (hmp.integrable_comp_emb (eSwap.trans eShift).measurableEmbedding
      (g := fun p : Ω₀ × (ℕ → Ω₀) ↦ H p.1)).mp
      (by simpa only [Function.comp_def, hfst] using hint)
  obtain ⟨_, hy⟩ := hint_prod.prod_left_ae.exists
  refine ⟨hy, ?_⟩
  rw [show (fun ω ↦ H (ω i)) = fun ω ↦ (fun p : Ω₀ × (ℕ → Ω₀) ↦ H p.1) ((eSwap.trans eShift) ω)
    from funext fun ω ↦ (congrArg H (hfst ω)).symm,
    hmp.integral_comp' (fun p : Ω₀ × (ℕ → Ω₀) ↦ H p.1), integral_prod_symm _ hint_prod]
  simp [integral_const, probReal_univ]

/-- General `HasPerturbedDGP` assembler on `(gpmP d, gpmZ d)` for any two-step model whose
conditional densities at `γStar` equal standard `gpPi d` product Gaussian densities. -/
theorem gpm_hasPerturbedDGP {E Θ B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {d : ℕ} (M : ContinuousPerturbModel E Θ B d 2 1 1) (γStar : E)
    (htok : M.tokenRefMeasure = volume) (hlat : M.latentRefMeasure = volume)
    (hnoise : M.noiseMeasure = gpPi d)
    (hlatDens : M.latentDensity = fun w ↦ gaussianPDFReal 0 1 (w 0))
    (hscore : ∀ t : Fin 2, StronglyMeasurable
      (fun q : TokenEmb d × PrefixEmb d t.1 × LatentVec 1 ↦ scoreFn M γStar t q.1 q.2.1 q.2.2))
    (hpmap : ∀ t : Fin 2, Measurable
      (fun q : PrefixEmb d t.1 × LatentVec 1 ↦ M.perturbMap (M.paramBeta γStar) t q.2 q.1))
    (hsynth : ∀ t : Fin 2, Measurable
      (fun q : PrefixEmb d t.1 × TokenEmb d ↦ M.synthToken (M.paramTheta γStar) t q.1 q.2))
    (hdens0 : ∀ x ctx,
      M.baseCondDensity (M.paramTheta γStar) 0 x ctx = ∏ j : Fin d, gaussianPDFReal 0 1 (x j))
    (hdens1 : ∀ x w ctx,
      M.baseCondDensity (M.paramTheta γStar) 1 x
        (ctx + M.perturbMap (M.paramBeta γStar) 1 w ctx) =
          ∏ j : Fin d, gaussianPDFReal 0 1 (x j))
    (hint_obs : ∀ (k : Fin 1) (t : Fin 2), Integrable
      (fun q : GPMOmega d ↦ scoreFn M γStar t ((gpmToObs d q).seq t)
        (prefixEmb (gpmToObs d q).seq t) ((gpmToObs d q).latent k t)) (gpmNur d))
    (hint_syn : ∀ (k : Fin 1) (t : Fin 2), Integrable
      (fun q : GPMOmega d ↦ scoreFn M γStar t (synthObsToken M γStar (gpmToObs d q) k t)
        (prefixEmb (gpmToObs d q).seq t) ((gpmToObs d q).latent k t)) (gpmNur d))
    (n : ℕ) :
    HasPerturbedDGP M γStar (gpmP d) (fun i : Fin n ↦ gpmZ d i.1) := by
  let ν₀ : Measure ℝ := gaussianReal 0 1
  let eL : ℝ → LatentVec 1 := fun r _ ↦ r
  have heL : Measurable eL := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hlat_eq : M.latentMeasure = ν₀.map eL := by
    rw [ContinuousPerturbModel.latentMeasure_def, hlat, hlatDens]; exact latentMeasure_one_eq
  have hZ_meas : ∀ i : Fin n, Measurable (gpmZ d i.1) := fun i ↦ measurable_gpmZ d i.1
  have h_eval (i : Fin n) : (gpmP d).map (fun ω ↦ ω i.1) = gpmNur d :=
    Measure.infinitePi_map_eval (μ := fun _ ↦ gpmNur d) i.1
  let wStar : Fin n → Fin 1 → Fin 2 → (ℕ → GPMOmega d) → LatentVec 1 :=
    fun i _ t ω ↦ eL (if t.1 = 0 then (ω i.1).1.1.2.1 else (ω i.1).2.1.2.1)
  have hstep_lat3 :
      (gpmStepNur d).map (fun s : GPMStep d ↦ (s.1.1, s.1.2.2)) = ν₀.prod ν₀ := by
    have hm : Measurable (fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have heq : (fun s : GPMStep d ↦ (s.1.1, s.1.2.2)) =
        (fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.2)) ∘ Prod.fst := rfl
    rw [heq, ← Measure.map_map hm measurable_fst, gpmStepNur, Measure.map_fst_prod, measure_univ,
      one_smul, show (fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.2)) = Prod.map id Prod.snd from rfl,
      ← Measure.map_prod_map ν₀ (ν₀.prod ν₀) measurable_id measurable_snd, Measure.map_id,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hstep_lat2 :
      (gpmStepNur d).map (fun s : GPMStep d ↦ (s.1.1, s.1.2.1)) = ν₀.prod ν₀ := by
    have hm : Measurable (fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have heq : (fun s : GPMStep d ↦ (s.1.1, s.1.2.1)) =
        (fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.1)) ∘ Prod.fst := rfl
    rw [heq, ← Measure.map_map hm measurable_fst, gpmStepNur, Measure.map_fst_prod, measure_univ,
      one_smul, show (fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.1)) = Prod.map id Prod.fst from rfl,
      ← Measure.map_prod_map ν₀ (ν₀.prod ν₀) measurable_id measurable_fst, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hstep_X : (gpmStepNur d).map (fun s : GPMStep d ↦ s.2.1) = gpPi d := gpmStepNur_map_snd_fst d
  have hstep_lat_eps (sel : ℝ × ℝ × ℝ → ℝ × ℝ) (hsel_m : Measurable sel)
      (hsel_map : (gpmStepNur d).map (fun s : GPMStep d ↦ sel s.1) = ν₀.prod ν₀) :
      (gpmStepNur d).map (fun s : GPMStep d ↦ (sel s.1, s.2.2)) =
        (ν₀.prod ν₀).prod (gpPi d) := by
    have hm_map : (gpmStepNur d).map (Prod.map sel Prod.snd) =
        ((ν₀.prod (ν₀.prod ν₀)).map sel).prod (((gpPi d).prod (gpPi d)).map Prod.snd) := by
      rw [gpmStepNur, ← Measure.map_prod_map _ _ hsel_m measurable_snd]
    have hfst : (ν₀.prod (ν₀.prod ν₀)).map sel = ν₀.prod ν₀ := by
      calc (ν₀.prod (ν₀.prod ν₀)).map sel
        _ = ((gpmStepNur d).map Prod.fst).map sel := by
            rw [gpmStepNur, Measure.map_fst_prod, measure_univ, one_smul]
        _ = (gpmStepNur d).map (sel ∘ Prod.fst) := Measure.map_map hsel_m measurable_fst
        _ = ν₀.prod ν₀ := hsel_map
    rw [hfst, Measure.map_snd_prod, measure_univ, one_smul] at hm_map
    exact hm_map
  have hm_dens : Measurable (fun x : TokenEmb d ↦
      ENNReal.ofReal (∏ j : Fin d, gaussianPDFReal 0 1 (x j))) :=
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j)).ennreal_ofReal
  have hgpPi_dens : gpPi d =
      (volume : Measure (TokenEmb d)).withDensity (fun x ↦
        ENNReal.ofReal (∏ j : Fin d, gaussianPDFReal 0 1 (x j))) := by
    have h := map_pi_gaussianReal_add d 0
    rwa [show (fun (ε : TokenEmb d) (j : Fin d) ↦ (0 : TokenEmb d) j + ε j) = id from by
      ext ε j; simp, Measure.map_id] at h
  rw [hasPerturbedDGP_iff]
  refine ⟨inferInstance, fun i ↦ (hZ_meas i).aemeasurable, hscore, hpmap, hsynth,
    ?_, ?_, ⟨wStar, ?_, ?_⟩, ?_, ?_⟩
  · intro i k; obtain rfl : k = 0 := Subsingleton.elim k 0; rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have hpf : (gpmP d).map (fun ω ↦ prefixEmb (gpmZ d i.1 ω).seq 0) =
          Measure.dirac (0 : PrefixEmb d (0 : Fin 2).1) := by
        rw [show (fun ω : ℕ → GPMOmega d ↦ prefixEmb (gpmZ d i.1 ω).seq 0) = fun _ ↦ 0 from
          funext fun _ ↦ funext fun s ↦ Fin.elim0 s, Measure.map_const, measure_univ, one_smul]
      let f0 : GPMOmega d → PrefixEmb d (0 : Fin 2).1 × LatentVec 1 × LatentVec 1 :=
        fun q ↦ (0, eL q.1.1.1, eL q.1.1.2.2)
      have hf0 : Measurable f0 :=
        measurable_const.prodMk ((heL.comp (measurable_fst.comp (measurable_fst.comp
          measurable_fst))).prodMk (heL.comp (measurable_snd.comp (measurable_snd.comp
            (measurable_fst.comp measurable_fst)))))
      have heq : (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 0, (gpmZ d i.1 ω).latent 0 0,
          (gpmZ d i.1 ω).tildeLatent 0 0)) = f0 ∘ fun ω ↦ ω i.1 := by
        ext ω : 1; refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
      have hstep : (gpmNur d).map f0 =
          (Measure.dirac (0 : PrefixEmb d (0 : Fin 2).1)).prod
            ((ν₀.map eL).prod (ν₀.map eL)) := by
        let g : ℝ × ℝ → PrefixEmb d (0 : Fin 2).1 × LatentVec 1 × LatentVec 1 :=
          fun p ↦ (0, eL p.1, eL p.2)
        have hg : Measurable g :=
          measurable_const.prodMk ((heL.comp measurable_fst).prodMk (heL.comp measurable_snd))
        have hcomp : f0 = g ∘ (fun s : GPMStep d ↦ (s.1.1, s.1.2.2)) ∘ Prod.fst := rfl
        have hmp1 : Measurable (fun s : GPMStep d ↦ (s.1.1, s.1.2.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst))
        rw [hcomp, ← Measure.map_map hg (hmp1.comp measurable_fst),
          ← Measure.map_map hmp1 measurable_fst, gpmNur, Measure.map_fst_prod, measure_univ,
          one_smul, hstep_lat3]
        have hconst_p : Measurable (fun q : LatentVec 1 × LatentVec 1 ↦
            ((0 : PrefixEmb d (0 : Fin 2).1), q)) := measurable_const.prodMk measurable_id
        rw [show g = (fun q : LatentVec 1 × LatentVec 1 ↦
              ((0 : PrefixEmb d (0 : Fin 2).1), q)) ∘ Prod.map eL eL from rfl,
          ← Measure.map_map hconst_p (heL.prodMap heL),
          ← Measure.map_prod_map ν₀ ν₀ heL heL]
        ext s hs; rw [Measure.map_apply hconst_p hs, Measure.prod_apply hs, lintegral_dirac]
      rw [heq, ← Measure.map_map hf0 (measurable_pi_apply i.1), h_eval i, hstep, hpf, hlat_eq]
    · let mkPfx : TokenEmb d → PrefixEmb d (1 : Fin 2).1 := fun x _ ↦ x
      have hmkPfx : Measurable mkPfx := measurable_pi_iff.mpr fun _ ↦ measurable_id
      have hpf : (gpmP d).map (fun ω ↦ prefixEmb (gpmZ d i.1 ω).seq 1) = (gpPi d).map mkPfx := by
        have hm1 : Measurable (fun s : GPMStep d ↦ s.2.1) := measurable_fst.comp measurable_snd
        have heq : (fun ω : ℕ → GPMOmega d ↦ prefixEmb (gpmZ d i.1 ω).seq 1) =
            (mkPfx ∘ (fun s : GPMStep d ↦ s.2.1) ∘ Prod.fst) ∘ fun ω ↦ ω i.1 := by
          ext ω s j; simp [prefixEmb_apply, gpmZ, gpmToObs, mkPfx]
        rw [heq, ← Measure.map_map (hmkPfx.comp (hm1.comp measurable_fst))
            (measurable_pi_apply i.1), h_eval i,
          ← Measure.map_map hmkPfx (hm1.comp measurable_fst),
          ← Measure.map_map hm1 measurable_fst, gpmNur, Measure.map_fst_prod, measure_univ,
          one_smul, hstep_X]
      let g₁ : GPMStep d → PrefixEmb d (1 : Fin 2).1 := fun s ↦ mkPfx s.2.1
      let g₂ : GPMStep d → LatentVec 1 × LatentVec 1 := fun s ↦ (eL s.1.1, eL s.1.2.2)
      have hg₁ : Measurable g₁ := hmkPfx.comp (measurable_fst.comp measurable_snd)
      have hg₂ : Measurable g₂ := (heL.prodMap heL).comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      have heq : (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 1, (gpmZ d i.1 ω).latent 0 1,
          (gpmZ d i.1 ω).tildeLatent 0 1)) = Prod.map g₁ g₂ ∘ fun ω ↦ ω i.1 := by
        ext ω : 1
        refine Prod.ext (funext fun s ↦ by
          simp [prefixEmb_apply, gpmZ, gpmToObs, g₁, mkPfx])
          (Prod.ext rfl rfl)
      have hs21 : Measurable (fun s : GPMStep d ↦ s.2.1) := measurable_fst.comp measurable_snd
      have hm_lat3 : Measurable (fun s : GPMStep d ↦ (s.1.1, s.1.2.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
      have hm₁ : (gpmStepNur d).map g₁ = (gpPi d).map mkPfx := by
        have heq1 : g₁ = mkPfx ∘ fun s : GPMStep d ↦ s.2.1 := rfl
        rw [heq1, ← Measure.map_map hmkPfx hs21, hstep_X]
      have hm₂ : (gpmStepNur d).map g₂ = (ν₀.map eL).prod (ν₀.map eL) := by
        have heq2 : g₂ = Prod.map eL eL ∘ fun s : GPMStep d ↦ (s.1.1, s.1.2.2) := rfl
        rw [heq2, ← Measure.map_map (heL.prodMap heL) hm_lat3,
          hstep_lat3, ← Measure.map_prod_map ν₀ ν₀ heL heL]
      rw [heq, ← Measure.map_map (hg₁.prodMap hg₂) (measurable_pi_apply i.1), h_eval i, gpmNur,
        ← Measure.map_prod_map _ _ hg₁ hg₂, hm₁, hm₂, hpf, hlat_eq]
  · intro i k; obtain rfl : k = 0 := Subsingleton.elim k 0; rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · let g0 : GPMStep d → PrefixEmb d (0 : Fin 2).1 × LatentVec 1 × LatentVec 1 :=
        fun s ↦ (0, eL s.1.1, eL s.1.2.2)
      have hg0 : Measurable g0 :=
        measurable_const.prodMk ((heL.comp (measurable_fst.comp measurable_fst)).prodMk
          (heL.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
      have heq_base : (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 0, (gpmZ d i.1 ω).latent 0 0,
          (gpmZ d i.1 ω).tildeLatent 0 0)) = (g0 ∘ Prod.fst) ∘ fun ω ↦ ω i.1 := by
        ext ω : 1; refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
      have hmap_base : (gpmP d).map (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 0,
          (gpmZ d i.1 ω).latent 0 0, (gpmZ d i.1 ω).tildeLatent 0 0)) =
          (gpmStepNur d).map g0 := by
        rw [heq_base, ← Measure.map_map (hg0.comp measurable_fst) (measurable_pi_apply i.1),
          h_eval i, ← Measure.map_map hg0 measurable_fst, gpmNur, Measure.map_fst_prod,
          measure_univ, one_smul]
      let lift0 : (ℝ × ℝ) × TokenEmb d →
          (PrefixEmb d (0 : Fin 2).1 × LatentVec 1 × LatentVec 1) × TokenEmb d :=
        fun u ↦ ((0, eL u.1.1, eL u.1.2), u.2)
      have hlift0 : Measurable lift0 :=
        (measurable_const.prodMk ((heL.comp (measurable_fst.comp measurable_fst)).prodMk
          (heL.comp (measurable_snd.comp measurable_fst)))).prodMk measurable_snd
      have hstep : Measurable (fun s : GPMStep d ↦ (g0 s, s.2.2)) :=
        hg0.prodMk (measurable_snd.comp measurable_snd)
      have heq_joint : (fun ω ↦ ((prefixEmb (gpmZ d i.1 ω).seq 0, (gpmZ d i.1 ω).latent 0 0,
          (gpmZ d i.1 ω).tildeLatent 0 0), (gpmZ d i.1 ω).tildeNoise 0 0)) =
          ((fun s : GPMStep d ↦ (g0 s, s.2.2)) ∘ Prod.fst) ∘ fun ω ↦ ω i.1 := by
        ext ω : 1
        refine Prod.ext (Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)) rfl
      have hgs : (fun s : GPMStep d ↦ (g0 s, s.2.2)) =
          lift0 ∘ fun s : GPMStep d ↦ ((s.1.1, s.1.2.2), s.2.2) := rfl
      have hm_mid : Measurable (fun s : GPMStep d ↦ ((s.1.1, s.1.2.2), s.2.2)) :=
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_snd.comp measurable_snd)
      have hm_lat3 : Measurable (fun s : GPMStep d ↦ (s.1.1, s.1.2.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
      have hstep_joint : (gpmStepNur d).map (fun s : GPMStep d ↦ (g0 s, s.2.2)) =
          ((gpmStepNur d).map g0).prod (gpPi d) := by
        rw [hgs, ← Measure.map_map hlift0 hm_mid, hstep_lat_eps (fun a ↦ (a.1, a.2.2))
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hstep_lat3]
        have hmL : Measurable
            (fun p : ℝ × ℝ ↦ ((0 : PrefixEmb d (0 : Fin 2).1), eL p.1, eL p.2)) :=
          measurable_const.prodMk ((heL.comp measurable_fst).prodMk (heL.comp measurable_snd))
        rw [show lift0 = Prod.map
              (fun p : ℝ × ℝ ↦ ((0 : PrefixEmb d (0 : Fin 2).1), eL p.1, eL p.2)) id from rfl,
          ← Measure.map_prod_map (ν₀.prod ν₀) (gpPi d) hmL measurable_id, Measure.map_id,
          ← hstep_lat3, Measure.map_map hmL hm_lat3]
        rfl
      rw [heq_joint, ← Measure.map_map (hstep.comp measurable_fst) (measurable_pi_apply i.1),
        h_eval i, ← Measure.map_map hstep measurable_fst, gpmNur, Measure.map_fst_prod,
        measure_univ, one_smul, hstep_joint, hmap_base, hnoise]
    · let mkPfx : TokenEmb d → PrefixEmb d (1 : Fin 2).1 := fun x _ ↦ x
      have hmkPfx : Measurable mkPfx := measurable_pi_iff.mpr fun _ ↦ measurable_id
      let g₁ : GPMStep d → PrefixEmb d (1 : Fin 2).1 := fun s ↦ mkPfx s.2.1
      have hg₁ : Measurable g₁ := hmkPfx.comp (measurable_fst.comp measurable_snd)
      let g₂ : GPMStep d → LatentVec 1 × LatentVec 1 := fun s ↦ (eL s.1.1, eL s.1.2.2)
      have hg₂ : Measurable g₂ := (heL.prodMap heL).comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      have heq_base : (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 1, (gpmZ d i.1 ω).latent 0 1,
          (gpmZ d i.1 ω).tildeLatent 0 1)) = Prod.map g₁ g₂ ∘ fun ω ↦ ω i.1 := by
        ext ω : 1
        refine Prod.ext (funext fun s ↦ by
          simp [prefixEmb_apply, gpmZ, gpmToObs, g₁, mkPfx])
          (Prod.ext rfl rfl)
      have hmap_base : (gpmP d).map (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 1,
          (gpmZ d i.1 ω).latent 0 1, (gpmZ d i.1 ω).tildeLatent 0 1)) =
          ((gpmStepNur d).map g₁).prod ((gpmStepNur d).map g₂) := by
        rw [heq_base, ← Measure.map_map (hg₁.prodMap hg₂) (measurable_pi_apply i.1), h_eval i,
          gpmNur, ← Measure.map_prod_map _ _ hg₁ hg₂]
      let h₂ : GPMStep d → (LatentVec 1 × LatentVec 1) × TokenEmb d := fun s ↦ (g₂ s, s.2.2)
      have hh₂ : Measurable h₂ := hg₂.prodMk (measurable_snd.comp measurable_snd)
      let lift2 : (ℝ × ℝ) × TokenEmb d → (LatentVec 1 × LatentVec 1) × TokenEmb d :=
        Prod.map (Prod.map eL eL) id
      have hlift2 : Measurable lift2 := (heL.prodMap heL).prodMap measurable_id
      have hm_lat3 : Measurable (fun s : GPMStep d ↦ (s.1.1, s.1.2.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
      have hm_step2 : (gpmStepNur d).map h₂ = ((gpmStepNur d).map g₂).prod (gpPi d) := by
        have hm2_mid : Measurable (fun s : GPMStep d ↦ ((s.1.1, s.1.2.2), s.2.2)) :=
          hm_lat3.prodMk (measurable_snd.comp measurable_snd)
        rw [show h₂ = lift2 ∘ fun s : GPMStep d ↦ ((s.1.1, s.1.2.2), s.2.2) from rfl,
          ← Measure.map_map hlift2 hm2_mid, hstep_lat_eps (fun a ↦ (a.1, a.2.2))
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hstep_lat3,
          ← Measure.map_prod_map (ν₀.prod ν₀) (gpPi d) (heL.prodMap heL) measurable_id,
          Measure.map_id, ← hstep_lat3, Measure.map_map (heL.prodMap heL) hm_lat3]
        rfl
      let eSwap2 : PrefixEmb d (1 : Fin 2).1 × ((LatentVec 1 × LatentVec 1) × TokenEmb d) ≃ᵐ
          (PrefixEmb d (1 : Fin 2).1 × (LatentVec 1 × LatentVec 1)) × TokenEmb d :=
        MeasurableEquiv.prodAssoc.symm
      have heq_joint : (fun ω ↦ ((prefixEmb (gpmZ d i.1 ω).seq 1, (gpmZ d i.1 ω).latent 0 1,
          (gpmZ d i.1 ω).tildeLatent 0 1), (gpmZ d i.1 ω).tildeNoise 0 1)) =
          (eSwap2 ∘ Prod.map g₁ h₂) ∘ fun ω ↦ ω i.1 := by
        ext ω : 1
        have hpfx : prefixEmb (gpmZ d i.1 ω).seq 1 = (eSwap2 (Prod.map g₁ h₂ (ω i.1))).1.1 := by
          ext s j
          rw [prefixEmb_apply, gpmZ, gpmToObs]
          simp only [Nat.lt_one_iff.mp s.2, ↓reduceIte]; rfl
        refine Prod.ext (Prod.ext hpfx rfl) rfl
      rw [heq_joint, ← Measure.map_map (eSwap2.measurable.comp (hg₁.prodMap hh₂))
          (measurable_pi_apply i.1), h_eval i,
        ← Measure.map_map eSwap2.measurable (hg₁.prodMap hh₂), gpmNur,
        ← Measure.map_prod_map _ _ hg₁ hh₂, hm_step2, hmap_base,
        (measurePreserving_prodAssoc ((gpmStepNur d).map g₁) ((gpmStepNur d).map g₂)
          (gpPi d)).symm.map_eq, hnoise]
  · intro i k; obtain rfl : k = 0 := Subsingleton.elim k 0; rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · let fL : GPMStep d → PrefixEmb d (0 : Fin 2).1 × LatentVec 1 × LatentVec 1 :=
        fun s ↦ (0, eL s.1.1, eL s.1.2.1)
      let fR : GPMStep d → PrefixEmb d (0 : Fin 2).1 × LatentVec 1 × LatentVec 1 :=
        fun s ↦ (0, eL s.1.1, eL s.1.2.2)
      have hfL : Measurable fL :=
        measurable_const.prodMk ((heL.comp (measurable_fst.comp measurable_fst)).prodMk
          (heL.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))))
      have hfR : Measurable fR :=
        measurable_const.prodMk ((heL.comp (measurable_fst.comp measurable_fst)).prodMk
          (heL.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
      have heqL : (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 0, (gpmZ d i.1 ω).latent 0 0,
          wStar i 0 0 ω)) = (fL ∘ Prod.fst) ∘ fun ω ↦ ω i.1 := by
        ext ω : 1; refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
      have heqR : (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 0, (gpmZ d i.1 ω).latent 0 0,
          (gpmZ d i.1 ω).tildeLatent 0 0)) = (fR ∘ Prod.fst) ∘ fun ω ↦ ω i.1 := by
        ext ω : 1; refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
      rw [heqL, heqR, ← Measure.map_map (hfL.comp measurable_fst) (measurable_pi_apply i.1),
        ← Measure.map_map (hfR.comp measurable_fst) (measurable_pi_apply i.1), h_eval i,
        ← Measure.map_map hfL measurable_fst, ← Measure.map_map hfR measurable_fst,
        gpmNur, Measure.map_fst_prod, measure_univ, one_smul]
      have hm_lat2 : Measurable (fun s : GPMStep d ↦ (s.1.1, s.1.2.1)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst))
      have hm_lat3 : Measurable (fun s : GPMStep d ↦ (s.1.1, s.1.2.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
      have hm_lift : Measurable
          (fun p : ℝ × ℝ ↦ ((0 : PrefixEmb d (0 : Fin 2).1), eL p.1, eL p.2)) :=
        measurable_const.prodMk ((heL.comp measurable_fst).prodMk (heL.comp measurable_snd))
      have hL : (gpmStepNur d).map fL =
          (ν₀.prod ν₀).map
            (fun p : ℝ × ℝ ↦ ((0 : PrefixEmb d (0 : Fin 2).1), eL p.1, eL p.2)) := by
        rw [← hstep_lat2, Measure.map_map hm_lift hm_lat2]; rfl
      have hR : (gpmStepNur d).map fR =
          (ν₀.prod ν₀).map
            (fun p : ℝ × ℝ ↦ ((0 : PrefixEmb d (0 : Fin 2).1), eL p.1, eL p.2)) := by
        rw [← hstep_lat3, Measure.map_map hm_lift hm_lat3]; rfl
      rw [hL, hR]
    · let mkPfx : TokenEmb d → PrefixEmb d (1 : Fin 2).1 := fun x _ ↦ x
      have hmkPfx : Measurable mkPfx := measurable_pi_iff.mpr fun _ ↦ measurable_id
      let g₁ : GPMStep d → PrefixEmb d (1 : Fin 2).1 := fun s ↦ mkPfx s.2.1
      have hg₁ : Measurable g₁ := hmkPfx.comp (measurable_fst.comp measurable_snd)
      let gL : GPMStep d → LatentVec 1 × LatentVec 1 := fun s ↦ (eL s.1.1, eL s.1.2.1)
      let gR : GPMStep d → LatentVec 1 × LatentVec 1 := fun s ↦ (eL s.1.1, eL s.1.2.2)
      have hgL : Measurable gL := (heL.prodMap heL).comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst)))
      have hgR : Measurable gR := (heL.prodMap heL).comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      have heqL : (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 1, (gpmZ d i.1 ω).latent 0 1,
          wStar i 0 1 ω)) = Prod.map g₁ gL ∘ fun ω ↦ ω i.1 := by
        ext ω : 1
        refine Prod.ext (funext fun s ↦ by
          simp [prefixEmb_apply, gpmZ, gpmToObs, g₁, mkPfx])
          (Prod.ext rfl rfl)
      have heqR : (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 1, (gpmZ d i.1 ω).latent 0 1,
          (gpmZ d i.1 ω).tildeLatent 0 1)) = Prod.map g₁ gR ∘ fun ω ↦ ω i.1 := by
        ext ω : 1
        refine Prod.ext (funext fun s ↦ by
          simp [prefixEmb_apply, gpmZ, gpmToObs, g₁, mkPfx])
          (Prod.ext rfl rfl)
      rw [heqL, heqR, ← Measure.map_map (hg₁.prodMap hgL) (measurable_pi_apply i.1),
        ← Measure.map_map (hg₁.prodMap hgR) (measurable_pi_apply i.1), h_eval i, gpmNur,
        ← Measure.map_prod_map _ _ hg₁ hgL, ← Measure.map_prod_map _ _ hg₁ hgR]
      have hm_lat2 : Measurable (fun s : GPMStep d ↦ (s.1.1, s.1.2.1)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst))
      have hm_lat3 : Measurable (fun s : GPMStep d ↦ (s.1.1, s.1.2.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
      have hmL : (gpmStepNur d).map gL = (ν₀.prod ν₀).map (Prod.map eL eL) := by
        rw [← hstep_lat2, Measure.map_map (heL.prodMap heL) hm_lat2]; rfl
      have hmR : (gpmStepNur d).map gR = (ν₀.prod ν₀).map (Prod.map eL eL) := by
        rw [← hstep_lat3, Measure.map_map (heL.prodMap heL) hm_lat3]; rfl
      rw [hmL, hmR]
  · intro i k; obtain rfl : k = 0 := Subsingleton.elim k 0; rw [Fin.forall_fin_two]
    refine ⟨fun φ hint ↦ ?_, fun φ hint ↦ ?_⟩
    · let eL3 : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ := MeasurableEquiv.prodAssoc.symm
      let eStep : GPMStep d ≃ᵐ (ℝ × ℝ) × (ℝ × (TokenEmb d × TokenEmb d)) :=
        (eL3.prodCongr (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc
      have heStep : MeasurePreserving eStep (gpmStepNur d)
          ((ν₀.prod ν₀).prod (ν₀.prod ((gpPi d).prod (gpPi d)))) :=
        (measurePreserving_prodAssoc (ν₀.prod ν₀) ν₀ ((gpPi d).prod (gpPi d))).comp
          (((measurePreserving_prodAssoc ν₀ ν₀ ν₀).symm).prod (MeasurePreserving.id _))
      let eOm : GPMOmega d ≃ᵐ (ℝ × ℝ) × ((ℝ × (TokenEmb d × TokenEmb d)) × GPMStep d) :=
        (eStep.prodCongr (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc
      have heOm : MeasurePreserving eOm (gpmNur d)
          ((ν₀.prod ν₀).prod ((ν₀.prod ((gpPi d).prod (gpPi d))).prod (gpmStepNur d))) :=
        (measurePreserving_prodAssoc (ν₀.prod ν₀) (ν₀.prod ((gpPi d).prod (gpPi d)))
          (gpmStepNur d)).comp (heStep.prod (MeasurePreserving.id _))
      let H : (ℝ × ℝ) × ((ℝ × (TokenEmb d × TokenEmb d)) × GPMStep d) → E :=
        fun r ↦ φ r.2.1.2.1 (0 : PrefixEmb d (0 : Fin 2).1) (eL r.1.1) (eL r.1.2)
      have hint_H : Integrable (fun ω ↦ H (eOm (ω i.1))) (gpmP d) := by
        convert hint using 1; ext ω : 1
        dsimp [H, eOm, eStep, eL3, gpmZ, gpmToObs, wStar]; congr 1
        ext s; exact Fin.elim0 s
      obtain ⟨hint_nur, hint_eq⟩ :=
        infinitePi_eval_disintegrate (gpmNur d) i.1 (fun q ↦ H (eOm q)) hint_H
      have hint_prod : Integrable H
          ((ν₀.prod ν₀).prod ((ν₀.prod ((gpPi d).prod (gpPi d))).prod (gpmStepNur d))) :=
        (heOm.integrable_comp_emb eOm.measurableEmbedding).mp hint_nur
      have hlhs : ∫ ω, φ ((gpmZ d i.1 ω).seq 0) (prefixEmb (gpmZ d i.1 ω).seq 0)
          ((gpmZ d i.1 ω).latent 0 0) (wStar i 0 0 ω) ∂(gpmP d) =
          ∫ r, H r ∂((ν₀.prod ν₀).prod ((ν₀.prod ((gpPi d).prod (gpPi d))).prod
            (gpmStepNur d))) := by
        rw [← heOm.integral_comp' H, ← hint_eq]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp [H, eOm, eStep, eL3, gpmZ, gpmToObs, wStar]; congr 1
        ext s; exact Fin.elim0 s
      let K : PrefixEmb d (0 : Fin 2).1 × LatentVec 1 × LatentVec 1 → E :=
        fun u ↦ ∫ x : TokenEmb d, M.baseCondDensity (M.paramTheta γStar) 0 x
          (u.1 + M.perturbMap (M.paramBeta γStar) 0 u.2.2 u.1) • φ x u.1 u.2.1 u.2.2 ∂volume
      have hinner_eq : ∀ᵐ p ∂(ν₀.prod ν₀),
          (∫ q₂, H (p, q₂) ∂((ν₀.prod ((gpPi d).prod (gpPi d))).prod (gpmStepNur d))) =
            K ((0 : PrefixEmb d (0 : Fin 2).1), eL p.1, eL p.2) := by
        filter_upwards [hint_prod.prod_right_ae] with p hp
        obtain ⟨_, h₁⟩ := hp.prod_left_ae.exists
        obtain ⟨_, h₂⟩ := h₁.prod_right_ae.exists
        dsimp only [H] at hp h₁ h₂ ⊢
        rw [integral_prod _ hp]
        simp_rw [integral_const, probReal_univ, one_smul]
        rw [integral_prod_symm _ h₁]
        simp_rw [integral_const, probReal_univ, one_smul]
        rw [integral_prod _ h₂]
        simp_rw [integral_const, probReal_univ, one_smul]
        rw [hgpPi_dens, integral_withDensity_eq_integral_toReal_smul hm_dens
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [K]
        rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg _ _ _),
          ← hdens0 x _]
      let uLift : ℝ × ℝ → PrefixEmb d (0 : Fin 2).1 × LatentVec 1 × LatentVec 1 :=
        fun p ↦ ((0 : PrefixEmb d (0 : Fin 2).1), eL p.1, eL p.2)
      let uInv : PrefixEmb d (0 : Fin 2).1 × LatentVec 1 × LatentVec 1 → ℝ × ℝ :=
        fun u ↦ (u.2.1 0, u.2.2 0)
      have huLift : Measurable uLift :=
        measurable_const.prodMk ((heL.comp measurable_fst).prodMk (heL.comp measurable_snd))
      have huInv : Measurable uInv :=
        ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))
      let eU : (ℝ × ℝ) ≃ᵐ PrefixEmb d (0 : Fin 2).1 × LatentVec 1 × LatentVec 1 :=
        { toFun := uLift, invFun := uInv, left_inv := fun _ ↦ by ext <;> rfl
          right_inv := fun u ↦ Prod.ext (funext fun s ↦ Fin.elim0 s)
            (Prod.ext (funext fun j ↦ by fin_cases j; rfl) (funext fun j ↦ by fin_cases j; rfl))
          measurable_toFun := huLift, measurable_invFun := huInv }
      have hmap_u : (gpmP d).map (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 0,
          (gpmZ d i.1 ω).latent 0 0, wStar i 0 0 ω)) = (ν₀.prod ν₀).map uLift := by
        have hm₁ : Measurable (fun s : GPMStep d ↦ (s.1.1, s.1.2.1)) :=
          (measurable_fst.comp measurable_fst).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_fst))
        have hcomp : (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 0,
            (gpmZ d i.1 ω).latent 0 0, wStar i 0 0 ω)) =
            ((uLift ∘ fun s : GPMStep d ↦ (s.1.1, s.1.2.1)) ∘ Prod.fst) ∘ fun ω ↦ ω i.1 := by
          ext ω : 1; refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
        rw [hcomp, ← Measure.map_map ((huLift.comp hm₁).comp measurable_fst)
            (measurable_pi_apply i.1), h_eval i,
          ← Measure.map_map (huLift.comp hm₁) measurable_fst, gpmNur, Measure.map_fst_prod,
          measure_univ, one_smul, ← Measure.map_map huLift hm₁, hstep_lat2]
      have hK_aem : AEStronglyMeasurable K ((ν₀.prod ν₀).map uLift) := by
        change AEStronglyMeasurable K ((ν₀.prod ν₀).map eU)
        rw [eU.measurableEmbedding.aestronglyMeasurable_map_iff]
        exact hint_prod.integral_prod_left.aestronglyMeasurable.congr hinner_eq
      rw [hlhs, hmap_u, htok]
      change _ = ∫ u, K u ∂((ν₀.prod ν₀).map uLift)
      rw [integral_map huLift.aemeasurable hK_aem, integral_prod _ hint_prod]
      exact integral_congr_ae hinner_eq
    · let mkPfx : TokenEmb d → PrefixEmb d (1 : Fin 2).1 := fun x _ ↦ x
      have hmkPfx : Measurable mkPfx := measurable_pi_iff.mpr fun _ ↦ measurable_id
      let μR3 := ν₀.prod (ν₀.prod ν₀)
      let μU₀ := μR3.prod (gpPi d)
      let μU₁ := ν₀.prod (gpPi d)
      let eStep₀ : GPMStep d ≃ᵐ TokenEmb d × ((ℝ × ℝ × ℝ) × TokenEmb d) :=
        { toFun := fun s ↦ (s.2.1, (s.1, s.2.2))
          invFun := fun p ↦ (p.2.1, (p.1, p.2.2))
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl
          measurable_toFun := (measurable_fst.comp measurable_snd).prodMk
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
          measurable_invFun := (measurable_fst.comp measurable_snd).prodMk
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) }
      have heStep₀ : MeasurePreserving eStep₀ (gpmStepNur d) ((gpPi d).prod μU₀) := by
        have h1 := Measure.measurePreserving_swap (μ := μR3) (ν := (gpPi d).prod (gpPi d))
        have h2 := measurePreserving_prodAssoc (gpPi d) (gpPi d) μR3
        have h3 := (MeasurePreserving.id (gpPi d)).prod
          (Measure.measurePreserving_swap (μ := gpPi d) (ν := μR3))
        exact h3.comp (h2.comp h1)
      let eL3 : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ := MeasurableEquiv.prodAssoc.symm
      let eP4 : ((ℝ × ℝ) × ℝ) × (TokenEmb d × TokenEmb d) ≃ᵐ
          ((ℝ × ℝ) × TokenEmb d) × (ℝ × TokenEmb d) :=
        { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          measurable_toFun :=
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
          measurable_invFun :=
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
      let eStep₁ : GPMStep d ≃ᵐ ((ℝ × ℝ) × TokenEmb d) × (ℝ × TokenEmb d) :=
        (eL3.prodCongr (MeasurableEquiv.refl _)).trans eP4
      have heStep₁ : MeasurePreserving eStep₁ (gpmStepNur d)
          (((ν₀.prod ν₀).prod (gpPi d)).prod μU₁) :=
        (measurePreserving_prodProdProdComm (ν₀.prod ν₀) ν₀ (gpPi d) (gpPi d)).comp
          (((measurePreserving_prodAssoc ν₀ ν₀ ν₀).symm).prod (MeasurePreserving.id _))
      let eMid :
          (TokenEmb d × ((ℝ × ℝ × ℝ) × TokenEmb d)) ×
            (((ℝ × ℝ) × TokenEmb d) × (ℝ × TokenEmb d)) ≃ᵐ
          (TokenEmb d × ((ℝ × ℝ) × TokenEmb d)) ×
            (((ℝ × ℝ × ℝ) × TokenEmb d) × (ℝ × TokenEmb d)) :=
        { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          measurable_toFun :=
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
          measurable_invFun :=
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd)).prodMk
              ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
      let eLeft : TokenEmb d × ((ℝ × ℝ) × TokenEmb d) ≃ᵐ (TokenEmb d × (ℝ × ℝ)) × TokenEmb d :=
        MeasurableEquiv.prodAssoc.symm
      let eAll :
          ((TokenEmb d × (ℝ × ℝ)) × TokenEmb d) ×
            (((ℝ × ℝ × ℝ) × TokenEmb d) × (ℝ × TokenEmb d)) ≃ᵐ
          (TokenEmb d × (ℝ × ℝ)) ×
            (TokenEmb d × (((ℝ × ℝ × ℝ) × TokenEmb d) × (ℝ × TokenEmb d))) :=
        MeasurableEquiv.prodAssoc
      let eOm : GPMOmega d ≃ᵐ (TokenEmb d × (ℝ × ℝ)) ×
          (TokenEmb d × (((ℝ × ℝ × ℝ) × TokenEmb d) × (ℝ × TokenEmb d))) :=
        (((eStep₀.prodCongr eStep₁).trans eMid).trans
          (eLeft.prodCongr (MeasurableEquiv.refl _))).trans eAll
      have heMid : MeasurePreserving eMid
          (((gpPi d).prod μU₀).prod (((ν₀.prod ν₀).prod (gpPi d)).prod μU₁))
          (((gpPi d).prod ((ν₀.prod ν₀).prod (gpPi d))).prod (μU₀.prod μU₁)) :=
        measurePreserving_prodProdProdComm (gpPi d) μU₀ ((ν₀.prod ν₀).prod (gpPi d)) μU₁
      have heLeft : MeasurePreserving eLeft
          ((gpPi d).prod ((ν₀.prod ν₀).prod (gpPi d)))
          (((gpPi d).prod (ν₀.prod ν₀)).prod (gpPi d)) :=
        (measurePreserving_prodAssoc (gpPi d) (ν₀.prod ν₀) (gpPi d)).symm
      have heOm : MeasurePreserving eOm (gpmNur d)
          (((gpPi d).prod (ν₀.prod ν₀)).prod ((gpPi d).prod (μU₀.prod μU₁))) :=
        (measurePreserving_prodAssoc ((gpPi d).prod (ν₀.prod ν₀)) (gpPi d)
          (μU₀.prod μU₁)).comp ((heLeft.prod (MeasurePreserving.id _)).comp
          (heMid.comp (heStep₀.prod heStep₁)))
      let H : (TokenEmb d × (ℝ × ℝ)) ×
          (TokenEmb d × (((ℝ × ℝ × ℝ) × TokenEmb d) × (ℝ × TokenEmb d))) → E :=
        fun r ↦ φ r.2.1 (mkPfx r.1.1) (eL r.1.2.1) (eL r.1.2.2)
      have hHeq (ω : ℕ → GPMOmega d) :
          H (eOm (ω i.1)) = φ ((gpmZ d i.1 ω).seq 1) (prefixEmb (gpmZ d i.1 ω).seq 1)
            ((gpmZ d i.1 ω).latent 0 1) (wStar i 0 1 ω) := by
        have hpfx : mkPfx (eOm (ω i.1)).1.1 = prefixEmb (gpmZ d i.1 ω).seq 1 := by
          ext s j
          rw [prefixEmb_apply, gpmZ, gpmToObs]
          simp only [Nat.lt_one_iff.mp s.2, ↓reduceIte]; rfl
        change φ (eOm (ω i.1)).2.1 (mkPfx (eOm (ω i.1)).1.1)
            (eL (eOm (ω i.1)).1.2.1) (eL (eOm (ω i.1)).1.2.2) = _
        rw [hpfx]; rfl
      have hint_H : Integrable (fun ω ↦ H (eOm (ω i.1))) (gpmP d) := by
        simp_rw [hHeq]; exact hint
      obtain ⟨hint_nur, hint_eq⟩ :=
        infinitePi_eval_disintegrate (gpmNur d) i.1 (fun q ↦ H (eOm q)) hint_H
      have hint_prod : Integrable H
          (((gpPi d).prod (ν₀.prod ν₀)).prod ((gpPi d).prod (μU₀.prod μU₁))) :=
        (heOm.integrable_comp_emb eOm.measurableEmbedding).mp hint_nur
      have hlhs : ∫ ω, φ ((gpmZ d i.1 ω).seq 1) (prefixEmb (gpmZ d i.1 ω).seq 1)
          ((gpmZ d i.1 ω).latent 0 1) (wStar i 0 1 ω) ∂(gpmP d) =
          ∫ r, H r ∂(((gpPi d).prod (ν₀.prod ν₀)).prod ((gpPi d).prod (μU₀.prod μU₁))) := by
        rw [← heOm.integral_comp' H, ← hint_eq]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ (hHeq ω).symm)
      let K : PrefixEmb d (1 : Fin 2).1 × LatentVec 1 × LatentVec 1 → E :=
        fun u ↦ ∫ x : TokenEmb d, M.baseCondDensity (M.paramTheta γStar) 1 x
          (u.1 + M.perturbMap (M.paramBeta γStar) 1 u.2.2 u.1) • φ x u.1 u.2.1 u.2.2 ∂volume
      have hinner_eq : ∀ᵐ p ∂((gpPi d).prod (ν₀.prod ν₀)),
          (∫ q₂, H (p, q₂) ∂((gpPi d).prod (μU₀.prod μU₁))) =
            K (mkPfx p.1, eL p.2.1, eL p.2.2) := by
        filter_upwards [hint_prod.prod_right_ae] with p hp
        rw [integral_prod _ hp]; dsimp only [H]
        simp_rw [integral_const, probReal_univ, one_smul]
        rw [hgpPi_dens, integral_withDensity_eq_integral_toReal_smul hm_dens
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [K]
        rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg _ _ _),
          ← hdens1 x (eL p.2.2) (mkPfx p.1)]
      let uLift : TokenEmb d × (ℝ × ℝ) → PrefixEmb d (1 : Fin 2).1 × LatentVec 1 × LatentVec 1 :=
        fun p ↦ (mkPfx p.1, eL p.2.1, eL p.2.2)
      let uInv : PrefixEmb d (1 : Fin 2).1 × LatentVec 1 × LatentVec 1 → TokenEmb d × (ℝ × ℝ) :=
        fun u ↦ (u.1 ⟨0, Nat.zero_lt_one⟩, (u.2.1 0, u.2.2 0))
      have huLift : Measurable uLift :=
        (hmkPfx.comp measurable_fst).prodMk
          ((heL.comp (measurable_fst.comp measurable_snd)).prodMk
            (heL.comp (measurable_snd.comp measurable_snd)))
      have huInv : Measurable uInv := by
        dsimp only [uInv]
        exact ((measurable_pi_apply (⟨0, Nat.zero_lt_one⟩ : Fin (1 : Fin 2).1)).comp
          measurable_fst).prodMk
          (((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))
      let eU : (TokenEmb d × (ℝ × ℝ)) ≃ᵐ PrefixEmb d (1 : Fin 2).1 × LatentVec 1 × LatentVec 1 :=
        { toFun := uLift, invFun := uInv
          left_inv := fun _ ↦ Prod.ext rfl (Prod.ext rfl rfl)
          right_inv := fun u ↦ Prod.ext
            (funext fun s ↦ congrArg u.1 (Fin.ext (Nat.lt_one_iff.mp s.2).symm))
            (Prod.ext (funext fun j ↦ by fin_cases j; rfl) (funext fun j ↦ by fin_cases j; rfl))
          measurable_toFun := huLift, measurable_invFun := huInv }
      have hmap_u : (gpmP d).map (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 1,
          (gpmZ d i.1 ω).latent 0 1, wStar i 0 1 ω)) =
          ((gpPi d).prod (ν₀.prod ν₀)).map uLift := by
        let g₁ : GPMStep d → TokenEmb d := fun s ↦ s.2.1
        let g₂ : GPMStep d → ℝ × ℝ := fun s ↦ (s.1.1, s.1.2.1)
        have hg₁ : Measurable g₁ := measurable_fst.comp measurable_snd
        have hg₂ : Measurable g₂ := (measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst))
        have hcomp : (fun ω ↦ (prefixEmb (gpmZ d i.1 ω).seq 1, (gpmZ d i.1 ω).latent 0 1,
            wStar i 0 1 ω)) = (uLift ∘ Prod.map g₁ g₂) ∘ fun ω ↦ ω i.1 := by
          ext ω : 1
          refine Prod.ext (funext fun s ↦ by
            simp [prefixEmb_apply, gpmZ, gpmToObs, uLift, g₁, mkPfx])
            (Prod.ext rfl rfl)
        rw [hcomp, ← Measure.map_map (huLift.comp (hg₁.prodMap hg₂)) (measurable_pi_apply i.1),
          h_eval i, ← Measure.map_map huLift (hg₁.prodMap hg₂), gpmNur,
          ← Measure.map_prod_map (gpmStepNur d) (gpmStepNur d) hg₁ hg₂, hstep_X, hstep_lat2]
      have hK_aem : AEStronglyMeasurable K (((gpPi d).prod (ν₀.prod ν₀)).map uLift) := by
        change AEStronglyMeasurable K (((gpPi d).prod (ν₀.prod ν₀)).map eU)
        rw [eU.measurableEmbedding.aestronglyMeasurable_map_iff]
        exact hint_prod.integral_prod_left.aestronglyMeasurable.congr hinner_eq
      rw [hlhs, hmap_u, htok]
      change _ = ∫ u, K u ∂(((gpPi d).prod (ν₀.prod ν₀)).map uLift)
      rw [integral_map huLift.aemeasurable hK_aem, integral_prod _ hint_prod]
      exact integral_congr_ae hinner_eq
  · intro i k t
    exact (integrable_map_measure (by rw [h_eval i]; exact (hint_obs k t).aestronglyMeasurable)
      (measurable_pi_apply i.1).aemeasurable).mp (by rw [h_eval i]; exact hint_obs k t)
  · intro i k t
    exact (integrable_map_measure (by rw [h_eval i]; exact (hint_syn k t).aestronglyMeasurable)
      (measurable_pi_apply i.1).aemeasurable).mp (by rw [h_eval i]; exact hint_syn k t)

/-- `HasPerturbedDGP` assembler for `gaussianPerturbModel m` at any `γStar` with `m γStar = 0`. -/
theorem gp_hasPerturbedDGP {d : ℕ} [NeZero d] {m : ℝ → ℝ → TokenEmb d}
    {dmVec : EuclideanSpace ℝ (Fin 2) → Fin d → EuclideanSpace ℝ (Fin 2)}
    (hm_fderiv : ∀ γ j, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ m (x 0) (x 1) j)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (dmVec γ j)) γ)
    (hm_cont : ∀ θ j, Continuous (fun β : ℝ ↦ m θ β j))
    (γStar : EuclideanSpace ℝ (Fin 2)) (hm_zero : ∀ j, m (γStar 0) (γStar 1) j = 0)
    (n : ℕ) :
    HasPerturbedDGP (gaussianPerturbModel m) γStar (gpmP d) (fun i : Fin n ↦ gpmZ d i.1) := by
  have hs21 : Measurable (fun s : GPMStep d ↦ s.2.1) := measurable_fst.comp measurable_snd
  have hs22 : Measurable (fun s : GPMStep d ↦ s.2.2) := measurable_snd.comp measurable_snd
  refine gpm_hasPerturbedDGP (gaussianPerturbModel m) γStar rfl rfl rfl rfl ?_ ?_ ?_
    (fun _ _ ↦ rfl) (fun x _ ctx ↦ by
      simp only [gaussianPerturbModel, Fin.val_one, Nat.zero_lt_one, ↓reduceDIte, add_sub_cancel]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hm_zero j]) ?_ ?_ n
  · intro t
    have hsc : (fun q : TokenEmb d × PrefixEmb d t.1 × LatentVec 1 ↦
        scoreFn (gaussianPerturbModel m) γStar t q.1 q.2.1 q.2.2) =
        fun q ↦ if t = 0 then 0 else
          ∑ j : Fin d, (q.1 j - m (γStar 0) (γStar 1) j) • dmVec γStar j := by
      ext q v; rw [gp_scoreFn_eq hm_fderiv]
    rw [hsc]
    by_cases ht : t = 0 <;> simp only [ht, ↓reduceIte]
    · exact stronglyMeasurable_const
    · have hj (j : Fin d) : StronglyMeasurable (fun q : TokenEmb d × PrefixEmb d t.1 ×
          LatentVec 1 ↦ (q.1 j - m (γStar 0) (γStar 1) j) • dmVec γStar j) :=
        (((measurable_pi_apply j).comp measurable_fst).sub_const
          _).stronglyMeasurable.smul_const _
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hj j
  · intro t
    change Measurable (fun q : PrefixEmb d t.1 × LatentVec 1 ↦
      (fun (_ : Fin t.1) (_ : Fin d) ↦ γStar 1) - q.1)
    exact measurable_const.sub measurable_fst
  · intro t
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases h : 0 < t.1
    · simp only [gaussianPerturbModel, h, ↓reduceDIte]
      have h1 : Measurable (fun q : PrefixEmb d t.1 × TokenEmb d ↦
          m (γStar 0) (q.1 ⟨0, h⟩ 0) j) :=
        (hm_cont (γStar 0) j).measurable.comp ((measurable_pi_apply (0 : Fin d)).comp
          ((measurable_pi_apply (⟨0, h⟩ : Fin t.1)).comp measurable_fst))
      exact h1.add ((measurable_pi_apply j).comp measurable_snd)
    · simp only [gaussianPerturbModel, h, ↓reduceDIte, zero_add]
      exact (measurable_pi_apply j).comp measurable_snd
  · intro k; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · have h0 : (fun q : GPMOmega d ↦ scoreFn (gaussianPerturbModel m) γStar 0
          ((gpmToObs d q).seq 0) (prefixEmb (gpmToObs d q).seq 0)
          ((gpmToObs d q).latent k 0)) = 0 := by
        ext q : 1; rw [gp_scoreFn_eq hm_fderiv]; simp
      rw [h0]; exact integrable_zero _ _ _
    · have heq : (fun q : GPMOmega d ↦ scoreFn (gaussianPerturbModel m) γStar 1
          ((gpmToObs d q).seq 1) (prefixEmb (gpmToObs d q).seq 1)
          ((gpmToObs d q).latent k 1)) =
          fun q ↦ ∑ j : Fin d, ((gpmToObs d q).seq 1 j - m (γStar 0) (γStar 1) j) •
            dmVec γStar j := by
        ext q : 1; rw [gp_scoreFn_eq hm_fderiv]; simp
      rw [heq]; refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.smul_const ?_ _
      have hm_j : Measurable (fun q : GPMOmega d ↦ (gpmToObs d q).seq 1 j) :=
        (measurable_obs_seq 1 j).comp (measurable_gpmToObs d)
      have hmap_j : (gpmNur d).map (fun q : GPMOmega d ↦ (gpmToObs d q).seq 1 j) =
          gaussianReal 0 1 := by
        have hcomp : (fun q : GPMOmega d ↦ (gpmToObs d q).seq 1 j) =
            ((fun x : TokenEmb d ↦ x j) ∘ (fun s : GPMStep d ↦ s.2.1)) ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map ((measurable_pi_apply j).comp hs21) measurable_snd, gpmNur,
          Measure.map_snd_prod, measure_univ, one_smul, ← Measure.map_map (measurable_pi_apply j)
          hs21, gpmStepNur_map_snd_fst, (gpPi_coord_hasLaw d j).map_eq]
      have hid : Integrable id
          ((gpmNur d).map (fun q : GPMOmega d ↦ (gpmToObs d q).seq 1 j)) := by
        rw [hmap_j]; exact (memLp_id_gaussianReal 1).integrable le_rfl
      exact ((integrable_map_measure hid.aestronglyMeasurable hm_j.aemeasurable).mp hid).sub
        (integrable_const _)
  · intro k; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · have h0 : (fun q : GPMOmega d ↦ scoreFn (gaussianPerturbModel m) γStar 0
          (synthObsToken (gaussianPerturbModel m) γStar (gpmToObs d q) k 0)
          (prefixEmb (gpmToObs d q).seq 0) ((gpmToObs d q).latent k 0)) = 0 := by
        ext q : 1; rw [gp_scoreFn_eq hm_fderiv]; simp
      rw [h0]; exact integrable_zero _ _ _
    · have heq : (fun q : GPMOmega d ↦ scoreFn (gaussianPerturbModel m) γStar 1
          (synthObsToken (gaussianPerturbModel m) γStar (gpmToObs d q) k 1)
          (prefixEmb (gpmToObs d q).seq 1) ((gpmToObs d q).latent k 1)) =
          fun q ↦ ∑ j : Fin d, (q.2.2.2 j) • dmVec γStar j := by
        ext q : 1; rw [gp_scoreFn_eq hm_fderiv]; simp only [Fin.reduceEq, ↓reduceIte]
        congr 1; funext j; congr 1
        simp [synthObsToken_def, gaussianPerturbModel, perturbedPrefix_def, gpmToObs]
      rw [heq]; refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.smul_const ?_ _
      have hm_j : Measurable (fun q : GPMOmega d ↦ q.2.2.2 j) :=
        (measurable_pi_apply j).comp (hs22.comp measurable_snd)
      have hmap_j : (gpmNur d).map (fun q : GPMOmega d ↦ q.2.2.2 j) = gaussianReal 0 1 := by
        have hcomp : (fun q : GPMOmega d ↦ q.2.2.2 j) =
            ((fun x : TokenEmb d ↦ x j) ∘ (fun s : GPMStep d ↦ s.2.2)) ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map ((measurable_pi_apply j).comp hs22) measurable_snd, gpmNur,
          Measure.map_snd_prod, measure_univ, one_smul, ← Measure.map_map (measurable_pi_apply j)
          hs22, gpmStepNur_map_snd_snd, (gpPi_coord_hasLaw d j).map_eq]
      have hid : Integrable id ((gpmNur d).map (fun q : GPMOmega d ↦ q.2.2.2 j)) := by
        rw [hmap_j]; exact (memLp_id_gaussianReal 1).integrable le_rfl
      exact (integrable_map_measure hid.aestronglyMeasurable hm_j.aemeasurable).mp hid

end NormalizedGaussianModel

end Papers.arxiv_2605_13284
