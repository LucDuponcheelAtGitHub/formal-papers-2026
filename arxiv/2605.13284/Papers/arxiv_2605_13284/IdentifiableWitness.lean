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

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Active 2D Non-Vacuity Witness for Identifiable Asymptotics

Formalizes `exists_identifiable_asymptotics_witness`, constructing a concrete normalized 2D
Gaussian-location `ContinuousPerturbModel` (`d = 2, L = 1, K = 1, r = 1`, normalized densities wrt
Lebesgue volume, standard Gaussian latent/noise measures), an i.i.d. observation process `Z`
satisfying `HasPerturbedDGP` at `γ₀ = (1, 1) ≠ 0`, non-trivial score and `popGrad`, and jointly
satisfying `AssCompact`, `AssIdentify`, `AssRegPsi`, `AssFiniVar` (`Σ(γ₀) = 2 I₂`), and
`AssSmooth`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology InnerProductSpace

namespace Papers.arxiv_2605_13284

section IdentifiableWitness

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
  have hint_ν : Integrable H ν := hy
  refine ⟨hint_ν, ?_⟩
  rw [show (fun ω ↦ H (ω i)) = fun ω ↦ (fun p : Ω₀ × (ℕ → Ω₀) ↦ H p.1) ((eSwap.trans eShift) ω)
    from funext fun ω ↦ (congrArg H (hfst ω)).symm,
    hmp.integral_comp' (fun p : Ω₀ × (ℕ → Ω₀) ↦ H p.1), integral_prod_symm _ hint_prod]
  simp [integral_const, probReal_univ]

private abbrev witness2DPi : Measure (TokenEmb 2) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1

private lemma integral_pi_gaussianPDFReal_2 (m : Fin 2 → ℝ) :
    ∫ x : TokenEmb 2, gaussianPDFReal (m 0) 1 (x 0) * gaussianPDFReal (m 1) 1 (x 1) ∂volume =
      1 := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
  let g : ℝ × ℝ → ℝ := fun p ↦ gaussianPDFReal (m 0) 1 p.1 * gaussianPDFReal (m 1) 1 p.2
  change (∫ x : TokenEmb 2, g (e x) ∂volume) = 1
  rw [hmp.integral_comp' g]
  change ∫ p : ℝ × ℝ, gaussianPDFReal (m 0) 1 p.1 * gaussianPDFReal (m 1) 1 p.2 ∂volume = 1
  rw [Measure.volume_eq_prod, integral_prod_mul, integral_gaussianPDFReal_eq_one (m 0) one_ne_zero,
    integral_gaussianPDFReal_eq_one (m 1) one_ne_zero, mul_one]

private lemma map_pi_gaussianReal_add_2 (m : Fin 2 → ℝ) :
    witness2DPi.map (fun ε j ↦ m j + ε j) =
      (volume : Measure (TokenEmb 2)).withDensity (fun x ↦
        ENNReal.ofReal (gaussianPDFReal (m 0) 1 (x 0) * gaussianPDFReal (m 1) 1 (x 1))) := by
  have hm_pi : witness2DPi.map (fun ε j ↦ m j + ε j) =
      Measure.pi fun j : Fin 2 ↦ gaussianReal (m j) 1 := by
    rw [witness2DPi, Measure.pi_map_pi fun j ↦ (measurable_const_add (m j)).aemeasurable]
    refine congrArg Measure.pi (funext fun j ↦ ?_)
    rw [gaussianReal_map_const_add, zero_add]
  rw [hm_pi]; refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas : Measurable (fun x : TokenEmb 2 ↦
      ENNReal.ofReal (gaussianPDFReal (m 0) 1 (x 0) * gaussianPDFReal (m 1) 1 (x 1))) :=
    ((measurable_gaussianPDFReal _ _).comp (measurable_pi_apply 0)).mul
      ((measurable_gaussianPDFReal _ _).comp (measurable_pi_apply 1)) |>.ennreal_ofReal
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have hind (x : TokenEmb 2) :
      ((Set.univ.pi s).indicator (fun y : TokenEmb 2 ↦
        ENNReal.ofReal (gaussianPDFReal (m 0) 1 (y 0) * gaussianPDFReal (m 1) 1 (y 1))) x) =
        ((s 0).indicator (gaussianPDF (m 0) 1) (x 0)) *
          ((s 1).indicator (gaussianPDF (m 1) 1) (x 1)) := by
    by_cases hx0 : x 0 ∈ s 0 <;> by_cases hx1 : x 1 ∈ s 1
    · have hmem : x ∈ Set.univ.pi s := fun j _ ↦ by fin_cases j <;> assumption
      simp [hmem, hx0, hx1, gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    · have hnot : x ∉ Set.univ.pi s := fun h ↦ hx1 (h 1 trivial)
      simp [hnot, hx1]
    · have hnot : x ∉ Set.univ.pi s := fun h ↦ hx0 (h 0 trivial)
      simp [hnot, hx0]
    · have hnot : x ∉ Set.univ.pi s := fun h ↦ hx0 (h 0 trivial)
      simp [hnot, hx0]
  simp_rw [hind]
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ((s 0).indicator (gaussianPDF (m 0) 1) p.1) * ((s 1).indicator (gaussianPDF (m 1) 1) p.2)
  have hg : AEMeasurable g volume :=
    ((((measurable_gaussianPDF _ _).indicator (hs 0)).comp measurable_fst).mul
      (((measurable_gaussianPDF _ _).indicator (hs 1)).comp measurable_snd)).aemeasurable
  change (∫⁻ x : TokenEmb 2, g (e x) ∂volume) = _
  rw [hmp.lintegral_comp' hg]
  change (∫⁻ p : ℝ × ℝ,
    ((s 0).indicator (gaussianPDF (m 0) 1) p.1) * ((s 1).indicator (gaussianPDF (m 1) 1) p.2)
    ∂volume) = _
  rw [Measure.volume_eq_prod, lintegral_prod_mul
    ((measurable_gaussianPDF _ _).indicator (hs 0)).aemeasurable
    ((measurable_gaussianPDF _ _).indicator (hs 1)).aemeasurable,
    lintegral_indicator (hs 0), lintegral_indicator (hs 1),
    ← gaussianReal_apply (m 0) one_ne_zero (s 0),
    ← gaussianReal_apply (m 1) one_ne_zero (s 1), Fin.prod_univ_two]

private lemma integral_latentDensity_1 :
    ∫ w : LatentVec 1, gaussianPDFReal 0 1 (w 0) ∂volume = 1 := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have h1 := hmp.integral_comp' (fun y : ℝ ↦ gaussianPDFReal 0 1 y)
  exact h1.trans (integral_gaussianPDFReal_eq_one 0 one_ne_zero)

private def witness2DModel :
    ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 2 1 1 1 where
  paramTheta γ := γ
  paramBeta _ := 0
  tokenRefMeasure := volume
  latentRefMeasure := volume
  noiseMeasure := witness2DPi
  noiseMeasure_isProb := inferInstance
  baseCondDensity θ _ x _ := gaussianPDFReal (θ 0) 1 (x 0) * gaussianPDFReal (θ 1) 1 (x 1)
  baseCondDensity_nonneg _ _ _ _ :=
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  baseCondDensity_measurable _ _ _ :=
    ((measurable_gaussianPDFReal _ _).comp (measurable_pi_apply 0)).mul
      ((measurable_gaussianPDFReal _ _).comp (measurable_pi_apply 1))
  integral_baseCondDensity θ _ _ := integral_pi_gaussianPDFReal_2 θ.ofLp
  perturbMap _ _ _ _ := 0
  latentDensity w := gaussianPDFReal 0 1 (w 0)
  latentDensity_nonneg _ := gaussianPDFReal_nonneg _ _ _
  latentDensity_measurable := (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply 0)
  integral_latentDensity := integral_latentDensity_1
  synthToken θ _ _ ε j := θ j + ε j
  synthToken_measurable _ _ _ :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
  synthToken_map θ _ _ := map_pi_gaussianReal_add_2 θ.ofLp

private lemma witness2D_latentMeasure_eq :
    witness2DModel.latentMeasure =
      (gaussianReal 0 1).map (fun (r : ℝ) (_ : Fin 1) ↦ r) := by
  rw [ContinuousPerturbModel.latentMeasure_def]
  change (volume : Measure (Fin 1 → ℝ)).withDensity
      (fun w ↦ ENNReal.ofReal (gaussianPDFReal 0 1 (w 0))) = _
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
  rw [hpre] at hlin
  exact hlin

private lemma hasDerivAt_log_gaussianPDFReal (x μ : ℝ) :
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

private lemma witness2D_scoreFn (γ : EuclideanSpace ℝ (Fin 2)) (x : TokenEmb 2)
    (ctx : PrefixEmb 2 0) (w : LatentVec 1) :
    scoreFn witness2DModel γ 0 x ctx w = WithLp.toLp 2 ![x 0 - γ 0, x 1 - γ 1] := by
  have heq : (fun γ' : EuclideanSpace ℝ (Fin 2) ↦
      perturbedLogLik witness2DModel γ' 0 x ctx w) =
      fun γ' ↦ Real.log (gaussianPDFReal (γ' 0) 1 (x 0)) +
        Real.log (gaussianPDFReal (γ' 1) 1 (x 1)) := by
    ext γ'; simp only [perturbedLogLik_def, witness2DModel]
    exact Real.log_mul (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
      (gaussianPDFReal_pos _ _ _ one_ne_zero).ne'
  have h0 (j : Fin 2) : HasFDerivAt
      (fun γ' : EuclideanSpace ℝ (Fin 2) ↦ Real.log (gaussianPDFReal (γ' j) 1 (x j)))
      ((x j - γ j) • (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap) γ := by
    refine ((hasDerivAt_log_gaussianPDFReal (x j) (γ j)).comp_hasFDerivAt γ
      (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap.hasFDerivAt).congr_fderiv ?_
    ext v; simp
  have hd := (h0 0).fun_add (h0 1)
  rw [scoreFn_def, gradVec_def, heq, hd.fderiv]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext v; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

private lemma witness2D_sampleScoreDiff (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 2 1 1 1) :
    sampleScoreDiff witness2DModel γ obs =
      WithLp.toLp 2 ![(obs.seq 0 0 - obs.tildeNoise 0 0 0) - γ 0,
        (obs.seq 0 1 - obs.tildeNoise 0 0 1) - γ 1] := by
  rw [sampleScoreDiff_def, Fin.sum_univ_one, Fin.sum_univ_one, witness2D_scoreFn, witness2D_scoreFn]
  ext j; fin_cases j <;> simp [synthObsToken_def, witness2DModel] <;> ring

private abbrev Witness2DOmega : Type :=
  (ℝ × ℝ × ℝ) × (TokenEmb 2 × TokenEmb 2)

private abbrev witness2DPi2 : Measure (TokenEmb 2 × TokenEmb 2) :=
  witness2DPi.prod witness2DPi

private abbrev witness2DNur : Measure Witness2DOmega :=
  ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).prod witness2DPi2

private def witness2DToObs (q : Witness2DOmega) : PerturbTrainingObs 2 1 1 1 where
  seq _ j := 1 + q.2.1 j
  latent _ _ _ := q.1.1
  tildeLatent _ _ _ := q.1.2.2
  tildeNoise _ _ := q.2.2

private lemma measurable_witness2DToObs : Measurable witness2DToObs := by
  have hm2 : Measurable (fun q : Witness2DOmega ↦ fun (_ : Fin 1) (j : Fin 2) ↦ 1 + q.2.1 j) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun j ↦
      measurable_const.add ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
  have heq : @PerturbTrainingObs.toProd 2 1 1 1 ∘ witness2DToObs =
      fun q : Witness2DOmega ↦ ((fun (_ : Fin 1) (j : Fin 2) ↦ 1 + q.2.1 j),
        (fun (_ _ _ : Fin 1) ↦ q.1.1), (fun (_ _ _ : Fin 1) ↦ q.1.2.2),
        (fun _ _ ↦ q.2.2)) :=
    funext fun q ↦ PerturbTrainingObs.toProd_def _
  have h1 : Measurable (@PerturbTrainingObs.toProd 2 1 1 1 ∘ witness2DToObs) := by
    rw [heq]
    exact hm2.prodMk
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_pi_iff.mpr fun _ ↦
          measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
        measurable_snd.comp measurable_snd)))
  rintro s ⟨t, ht, rfl⟩; exact h1 ht

private lemma witness2DPi_coord_hasLaw (j : Fin 2) :
    HasLaw (fun ε : TokenEmb 2 ↦ ε j) (gaussianReal 0 1) witness2DPi :=
  ⟨(measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) j).map_eq⟩

private lemma witness2DPi_coord_memLp (j : Fin 2) :
    MemLp (fun ε : TokenEmb 2 ↦ ε j) 2 witness2DPi :=
  (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply j).aemeasurable).mp
    (by rw [(witness2DPi_coord_hasLaw j).map_eq]; exact memLp_id_gaussianReal 2)

private lemma witness2DNur_fst :
    witness2DNur.map Prod.fst =
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [witness2DNur, Measure.map_fst_prod, measure_univ, one_smul]

private lemma witness2DNur_snd : witness2DNur.map Prod.snd = witness2DPi2 := by
  rw [witness2DNur, Measure.map_snd_prod, measure_univ, one_smul]

private lemma witness2DNur_eps_hasLaw (sel : TokenEmb 2 × TokenEmb 2 → TokenEmb 2)
    (hsel_m : Measurable sel) (hsel_map : witness2DPi2.map sel = witness2DPi) (j : Fin 2) :
    HasLaw (fun q : Witness2DOmega ↦ sel q.2 j) (gaussianReal 0 1) witness2DNur :=
  ⟨((measurable_pi_apply j).comp (hsel_m.comp measurable_snd)).aemeasurable, by
    rw [show (fun q : Witness2DOmega ↦ sel q.2 j) =
        (fun ε : TokenEmb 2 ↦ ε j) ∘ sel ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j) (hsel_m.comp measurable_snd),
      ← Measure.map_map hsel_m measurable_snd, witness2DNur_snd, hsel_map]
    exact (witness2DPi_coord_hasLaw j).map_eq⟩

private lemma witness2DNur_eps1_hasLaw (j : Fin 2) :
    HasLaw (fun q : Witness2DOmega ↦ q.2.1 j) (gaussianReal 0 1) witness2DNur :=
  witness2DNur_eps_hasLaw Prod.fst measurable_fst
    (by rw [witness2DPi2, Measure.map_fst_prod, measure_univ, one_smul]) j

private lemma witness2DNur_eps2_hasLaw (j : Fin 2) :
    HasLaw (fun q : Witness2DOmega ↦ q.2.2 j) (gaussianReal 0 1) witness2DNur :=
  witness2DNur_eps_hasLaw Prod.snd measurable_snd
    (by rw [witness2DPi2, Measure.map_snd_prod, measure_univ, one_smul]) j

private lemma witness2D_hasPerturbedDGP (γ₀ : EuclideanSpace ℝ (Fin 2))
    (hγ₀ : γ₀ = WithLp.toLp 2 ![1, 1]) (n : ℕ) :
    HasPerturbedDGP witness2DModel γ₀ (Measure.infinitePi fun _ ↦ witness2DNur)
      (fun (i : Fin n) ω ↦ witness2DToObs (ω i.1)) := by
  subst hγ₀
  let γ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let P : Measure (ℕ → Witness2DOmega) := Measure.infinitePi fun _ ↦ witness2DNur
  let Z : Fin n → (ℕ → Witness2DOmega) → PerturbTrainingObs 2 1 1 1 :=
    fun i ω ↦ witness2DToObs (ω i.1)
  have _ : IsProbabilityMeasure P := inferInstance
  let ν₀ : Measure ℝ := gaussianReal 0 1
  let eL : ℝ → LatentVec 1 := fun r _ ↦ r
  have heL : Measurable eL := measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := fun i ↦
    measurable_witness2DToObs.comp (measurable_pi_apply i.1)
  have h_eval (i : Fin n) : P.map (fun ω ↦ ω i.1) = witness2DNur :=
    Measure.infinitePi_map_eval (μ := fun _ ↦ witness2DNur) i.1
  rw [hasPerturbedDGP_iff]
  refine ⟨inferInstance, fun i ↦ (hZ_meas i).aemeasurable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.forall_fin_one.mpr ?_
    simp_rw [witness2D_scoreFn]
    have h0 : Measurable (fun q : TokenEmb 2 × PrefixEmb 2 0 × LatentVec 1 ↦
        WithLp.toLp 2 ![q.1 0 - (1 : ℝ), q.1 1 - (1 : ℝ)]) :=
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable).comp
        (measurable_pi_iff.mpr fun j ↦ by
          fin_cases j <;> exact ((measurable_pi_apply _).comp measurable_fst).sub_const 1)
    exact h0.stronglyMeasurable
  · refine Fin.forall_fin_one.mpr ?_
    change Measurable (fun (_ : PrefixEmb 2 0 × LatentVec 1) ↦ (0 : PrefixEmb 2 0))
    exact measurable_const
  · refine Fin.forall_fin_one.mpr ?_
    change Measurable (fun q : PrefixEmb 2 0 × TokenEmb 2 ↦ fun j : Fin 2 ↦ γ₀ j + q.2 j)
    exact measurable_pi_iff.mpr fun j ↦
      measurable_const.add ((measurable_pi_apply j).comp measurable_snd)
  · intro i k t
    obtain rfl : k = 0 := Subsingleton.elim k 0
    obtain rfl : t = 0 := Subsingleton.elim t 0
    have hlat : witness2DModel.latentMeasure = ν₀.map eL := witness2D_latentMeasure_eq
    have hmp1 : Measurable (fun q : Witness2DOmega ↦ (q.1.1, q.1.2.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
    have hmap_pair : witness2DNur.map (fun q : Witness2DOmega ↦ (q.1.1, q.1.2.2)) = ν₀.prod ν₀ := by
      rw [show (fun q : Witness2DOmega ↦ (q.1.1, q.1.2.2)) =
          (Prod.map id Prod.snd) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_id.prodMap measurable_snd) measurable_fst, witness2DNur_fst,
        ← Measure.map_prod_map ν₀ (ν₀.prod ν₀) measurable_id measurable_snd, Measure.map_id,
        Measure.map_snd_prod, measure_univ, one_smul]
    let gU : ℝ × ℝ → PrefixEmb 2 0 × LatentVec 1 × LatentVec 1 := fun p ↦ (0, eL p.1, eL p.2)
    have hgU_m : Measurable gU :=
      measurable_const.prodMk ((heL.comp measurable_fst).prodMk (heL.comp measurable_snd))
    let qU : Witness2DOmega → PrefixEmb 2 0 × LatentVec 1 × LatentVec 1 :=
      fun q ↦ ((0 : PrefixEmb 2 0), eL q.1.1, eL q.1.2.2)
    have hqU_eq : qU = gU ∘ fun q : Witness2DOmega ↦ (q.1.1, q.1.2.2) := rfl
    have hm_u : Measurable qU := by rw [hqU_eq]; exact hgU_m.comp hmp1
    have hmp_gU : witness2DNur.map qU = (witness2DNur.map (fun q ↦ (q.1.1, q.1.2.2))).map gU := by
      rw [hqU_eq, ← Measure.map_map hgU_m hmp1]
    have heq : (fun ω : ℕ → Witness2DOmega ↦
        (prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, (Z i ω).tildeLatent 0 0)) =
        qU ∘ fun ω ↦ ω i.1 := by
      ext ω : 1; refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
    have hlhs : Measure.map (fun ω ↦
        (prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, (Z i ω).tildeLatent 0 0)) P =
        (Measure.dirac (0 : PrefixEmb 2 0)).prod ((ν₀.map eL).prod (ν₀.map eL)) := by
      rw [heq, ← Measure.map_map hm_u (measurable_pi_apply i.1), h_eval i, hmp_gU, hmap_pair]
      have hgU_eq : gU = (fun q : LatentVec 1 × LatentVec 1 ↦ ((0 : PrefixEmb 2 0), q)) ∘
          Prod.map eL eL := rfl
      have hconst_p : Measurable (fun q : LatentVec 1 × LatentVec 1 ↦ ((0 : PrefixEmb 2 0), q)) :=
        measurable_const.prodMk measurable_id
      rw [hgU_eq, ← Measure.map_map hconst_p (heL.prodMap heL),
        ← Measure.map_prod_map ν₀ ν₀ heL heL]
      ext s hs
      rw [Measure.map_apply hconst_p hs, Measure.prod_apply hs, lintegral_dirac]
    have hpf : P.map (fun ω ↦ prefixEmb (Z i ω).seq 0) = Measure.dirac (0 : PrefixEmb 2 0) := by
      rw [show (fun ω : ℕ → Witness2DOmega ↦ prefixEmb (Z i ω).seq 0) =
          fun _ ↦ (0 : PrefixEmb 2 0) from funext fun _ ↦ funext fun s ↦ Fin.elim0 s,
        Measure.map_const, measure_univ, one_smul]
    rw [hlhs, hpf, hlat]
  · intro i k t
    obtain rfl : k = 0 := Subsingleton.elim k 0
    obtain rfl : t = 0 := Subsingleton.elim t 0
    let mkU : ℝ × ℝ × ℝ → PrefixEmb 2 0 × LatentVec 1 × LatentVec 1 :=
      fun a ↦ ((0 : PrefixEmb 2 0), eL a.1, eL a.2.2)
    have hmA : Measurable mkU :=
      measurable_const.prodMk ((heL.comp measurable_fst).prodMk
        (heL.comp (measurable_snd.comp measurable_snd)))
    let fPair : Witness2DOmega →
        (PrefixEmb 2 0 × LatentVec 1 × LatentVec 1) × TokenEmb 2 := Prod.map mkU Prod.snd
    have hfPair : Measurable fPair := hmA.prodMap measurable_snd
    have heq : (fun ω : ℕ → Witness2DOmega ↦
        ((prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, (Z i ω).tildeLatent 0 0),
          (Z i ω).tildeNoise 0 0)) =
        fPair ∘ fun ω ↦ ω i.1 := by
      ext ω : 1; refine Prod.ext (Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)) rfl
    rw [heq, ← Measure.map_map hfPair (measurable_pi_apply i.1), h_eval i]
    change Measure.map (Prod.map mkU Prod.snd)
        ((ν₀.prod (ν₀.prod ν₀)).prod witness2DPi2) = _
    rw [← Measure.map_prod_map _ _ hmA measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    congr 1
    have hcomp1 : (fun ω : ℕ → Witness2DOmega ↦
        (prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, (Z i ω).tildeLatent 0 0)) =
        (mkU ∘ Prod.fst) ∘ fun ω ↦ ω i.1 := by
      ext ω : 1; refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
    have hrhs : Measure.map (fun ω ↦
        (prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, (Z i ω).tildeLatent 0 0)) P =
        (ν₀.prod (ν₀.prod ν₀)).map mkU := by
      rw [hcomp1, ← Measure.map_map (hmA.comp measurable_fst) (measurable_pi_apply i.1), h_eval i,
        ← Measure.map_map hmA measurable_fst, witness2DNur_fst]
    exact hrhs.symm
  · let wStar : Fin n → Fin 1 → Fin 1 → (ℕ → Witness2DOmega) → LatentVec 1 :=
      fun i _ _ ω ↦ eL (ω i.1).1.2.1
    refine ⟨wStar, fun i k t ↦ ?_, fun i k t φ hint ↦ ?_⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      obtain rfl : t = 0 := Subsingleton.elim t 0
      have hmA : Measurable (fun a : ℝ × ℝ × ℝ ↦
          ((fun _ : Fin (0 : Fin 1).1 ↦ (0 : TokenEmb 2)), eL a.1, eL a.2.1)) :=
        measurable_const.prodMk ((heL.comp measurable_fst).prodMk
          (heL.comp (measurable_fst.comp measurable_snd)))
      have hmB : Measurable (fun a : ℝ × ℝ × ℝ ↦
          ((fun _ : Fin (0 : Fin 1).1 ↦ (0 : TokenEmb 2)), eL a.1, eL a.2.2)) :=
        measurable_const.prodMk ((heL.comp measurable_fst).prodMk
          (heL.comp (measurable_snd.comp measurable_snd)))
      have hfst : P.map (fun ω ↦ (ω i.1).1) = ν₀.prod (ν₀.prod ν₀) := by
        have hm_eval : Measurable (fun ω : ℕ → Witness2DOmega ↦ ω i.1) := measurable_pi_apply i.1
        rw [show (fun ω : ℕ → Witness2DOmega ↦ (ω i.1).1) = Prod.fst ∘ fun ω ↦ ω i.1 from rfl,
          ← Measure.map_map measurable_fst hm_eval, h_eval i, witness2DNur_fst]
      have hm_fst_eval : Measurable (fun ω : ℕ → Witness2DOmega ↦ (ω i.1).1) :=
        measurable_fst.comp (measurable_pi_apply i.1)
      have hl : Measure.map (fun ω ↦
          (prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, wStar i 0 0 ω)) P =
          (ν₀.prod (ν₀.prod ν₀)).map (fun a ↦
            ((fun _ : Fin (0 : Fin 1).1 ↦ (0 : TokenEmb 2)), eL a.1, eL a.2.1)) := by
        have hcomp_l : (fun ω ↦
            (prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, wStar i 0 0 ω)) =
            (fun a : ℝ × ℝ × ℝ ↦
              ((fun _ : Fin (0 : Fin 1).1 ↦ (0 : TokenEmb 2)), eL a.1, eL a.2.1)) ∘
              fun ω ↦ (ω i.1).1 := by
          ext ω : 1; refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
        rw [hcomp_l, ← Measure.map_map hmA hm_fst_eval, hfst]
      have hr : Measure.map (fun ω ↦
          (prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, (Z i ω).tildeLatent 0 0)) P =
          (ν₀.prod (ν₀.prod ν₀)).map (fun a ↦
            ((fun _ : Fin (0 : Fin 1).1 ↦ (0 : TokenEmb 2)), eL a.1, eL a.2.2)) := by
        have hcomp_r : (fun ω ↦
            (prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, (Z i ω).tildeLatent 0 0)) =
            (fun a : ℝ × ℝ × ℝ ↦
              ((fun _ : Fin (0 : Fin 1).1 ↦ (0 : TokenEmb 2)), eL a.1, eL a.2.2)) ∘
              fun ω ↦ (ω i.1).1 := by
          ext ω : 1; refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
        rw [hcomp_r, ← Measure.map_map hmB hm_fst_eval, hfst]
      rw [hl, hr]
      have hswap : (ν₀.prod (ν₀.prod ν₀)).map (Prod.map id Prod.swap) =
          ν₀.prod (ν₀.prod ν₀) := by
        rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id,
          Measure.prod_swap]
      conv_rhs => rw [← hswap, Measure.map_map hmB (measurable_id.prodMap measurable_swap)]
      rfl
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      obtain rfl : t = 0 := Subsingleton.elim t 0
      let eAdd : TokenEmb 2 ≃ᵐ TokenEmb 2 :=
        { toFun := fun ε j ↦ (1 : ℝ) + ε j
          invFun := fun x j ↦ x j - 1
          left_inv := fun ε ↦ funext fun j ↦ by ring
          right_inv := fun x ↦ funext fun j ↦ by ring
          measurable_toFun :=
            measurable_pi_iff.mpr fun j ↦ measurable_const.add (measurable_pi_apply j)
          measurable_invFun :=
            measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).sub_const 1 }
      let Q₂ := ℝ × (TokenEmb 2 × TokenEmb 2)
      let μQ₂ : Measure Q₂ := ν₀.prod witness2DPi2
      have _ : IsProbabilityMeasure μQ₂ := inferInstance
      let e₁ := (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
      let e₂ := MeasurableEquiv.prodAssoc (α := ℝ × ℝ) (β := ℝ) (γ := TokenEmb 2 × TokenEmb 2)
      let eSplit : Witness2DOmega ≃ᵐ (ℝ × ℝ) × Q₂ :=
        (e₁.prodCongr (MeasurableEquiv.refl (TokenEmb 2 × TokenEmb 2))).trans e₂
      have he₁ : MeasurePreserving e₁ (ν₀.prod (ν₀.prod ν₀)) ((ν₀.prod ν₀).prod ν₀) :=
        (⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩ :
          MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ))
            ((ν₀.prod ν₀).prod ν₀) (ν₀.prod (ν₀.prod ν₀))).symm
      have heSplit_mp : MeasurePreserving eSplit witness2DNur ((ν₀.prod ν₀).prod μQ₂) :=
        (⟨e₂.measurable, Measure.prodAssoc_prod⟩ : MeasurePreserving e₂
          (((ν₀.prod ν₀).prod ν₀).prod witness2DPi2) ((ν₀.prod ν₀).prod μQ₂)).comp
          (he₁.prod (MeasurePreserving.id _))
      let H : (ℝ × ℝ) × Q₂ → EuclideanSpace ℝ (Fin 2) := fun r ↦
        φ (eAdd r.2.2.1) (fun _ ↦ 0) (eL r.1.1) (eL r.1.2)
      have hint_H : Integrable (fun ω ↦ H (eSplit (ω i.1))) P := by
        convert hint using 1; ext ω : 1
        dsimp [H, eSplit, e₁, e₂, Z, wStar, witness2DToObs, eAdd]; congr 1
        ext s; exact Fin.elim0 s
      obtain ⟨hint_nur, hint_eq⟩ :=
        infinitePi_eval_disintegrate witness2DNur i.1 (fun q ↦ H (eSplit q)) hint_H
      have hint_prod : Integrable H ((ν₀.prod ν₀).prod μQ₂) :=
        (heSplit_mp.integrable_comp_emb eSplit.measurableEmbedding).mp hint_nur
      have hlhs : ∫ ω, φ ((Z i ω).seq 0) (prefixEmb (Z i ω).seq 0)
          ((Z i ω).latent 0 0) (wStar i 0 0 ω) ∂P =
          ∫ r, H r ∂((ν₀.prod ν₀).prod μQ₂) := by
        rw [← heSplit_mp.integral_comp' H, ← hint_eq]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp [H, eSplit, e₁, e₂, Z, wStar, witness2DToObs, eAdd]; congr 1
        ext s; exact Fin.elim0 s
      have hm_dens : Measurable (fun x : TokenEmb 2 ↦
          ENNReal.ofReal (gaussianPDFReal 1 1 (x 0) * gaussianPDFReal 1 1 (x 1))) :=
        (((measurable_gaussianPDFReal _ _).comp (measurable_pi_apply 0)).mul
          ((measurable_gaussianPDFReal _ _).comp (measurable_pi_apply 1))).ennreal_ofReal
      let K : PrefixEmb 2 (0 : Fin 1).1 × LatentVec 1 × LatentVec 1 → EuclideanSpace ℝ (Fin 2) :=
        fun u ↦ ∫ x : TokenEmb 2, witness2DModel.baseCondDensity (witness2DModel.paramTheta γ₀) 0 x
          (u.1 + witness2DModel.perturbMap (witness2DModel.paramBeta γ₀) 0 u.2.2 u.1) •
            φ x u.1 u.2.1 u.2.2 ∂volume
      have hinner_eq : ∀ᵐ p ∂(ν₀.prod ν₀),
          (∫ q₂ : Q₂, H (p, q₂) ∂μQ₂) = K ((0 : PrefixEmb 2 (0 : Fin 1).1), eL p.1, eL p.2) := by
        filter_upwards [hint_prod.prod_right_ae] with p hp
        obtain ⟨r₃₀, hε⟩ := hp.prod_right_ae.exists
        rw [integral_prod _ hp]
        have hconst : (fun r₃ : ℝ ↦
            ∫ ε : TokenEmb 2 × TokenEmb 2, H (p, (r₃, ε)) ∂witness2DPi2) = fun _ ↦
            ∫ ε : TokenEmb 2 × TokenEmb 2, φ (eAdd ε.1) (fun _ ↦ 0) (eL p.1) (eL p.2)
              ∂witness2DPi2 := funext fun _ ↦ rfl
        have hε' : Integrable (fun ε : TokenEmb 2 × TokenEmb 2 ↦
            φ (eAdd ε.1) (fun _ ↦ 0) (eL p.1) (eL p.2)) witness2DPi2 := hε
        rw [hconst, integral_const, probReal_univ, one_smul, integral_prod _ hε']
        simp_rw [integral_const, probReal_univ, one_smul]
        rw [← integral_map_equiv eAdd (fun x ↦ φ x (fun _ ↦ 0) (eL p.1) (eL p.2)),
          show (⇑eAdd : TokenEmb 2 → TokenEmb 2) = fun ε j ↦ ![1, 1] j + ε j from
            funext fun ε ↦ funext fun j ↦ by fin_cases j <;> rfl,
          map_pi_gaussianReal_add_2 ![1, 1]]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [integral_withDensity_eq_integral_toReal_smul hm_dens
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [K]
        simp only [witness2DModel, γ₀, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [ENNReal.toReal_ofReal
          (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))]
        rfl
      let uLift : ℝ × ℝ → PrefixEmb 2 (0 : Fin 1).1 × LatentVec 1 × LatentVec 1 :=
        fun p ↦ ((0 : PrefixEmb 2 (0 : Fin 1).1), eL p.1, eL p.2)
      let uInv : PrefixEmb 2 (0 : Fin 1).1 × LatentVec 1 × LatentVec 1 → ℝ × ℝ :=
        fun u ↦ (u.2.1 0, u.2.2 0)
      have huLift : Measurable uLift :=
        measurable_const.prodMk ((heL.comp measurable_fst).prodMk (heL.comp measurable_snd))
      have huInv : Measurable uInv :=
        ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))
      let eU : (ℝ × ℝ) ≃ᵐ PrefixEmb 2 (0 : Fin 1).1 × LatentVec 1 × LatentVec 1 :=
        { toFun := uLift
          invFun := uInv
          left_inv := fun _ ↦ by ext <;> rfl
          right_inv := fun u ↦ Prod.ext (funext fun s ↦ Fin.elim0 s)
            (Prod.ext (funext fun j ↦ by fin_cases j; rfl) (funext fun j ↦ by fin_cases j; rfl))
          measurable_toFun := huLift
          measurable_invFun := huInv }
      have hmap_u : Measure.map (fun ω ↦
          (prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, wStar i 0 0 ω)) P =
          (ν₀.prod ν₀).map uLift := by
        have hm₁ : Measurable (fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.1)) :=
          measurable_fst.prodMk (measurable_fst.comp measurable_snd)
        have hm_eval : Measurable (fun ω : ℕ → Witness2DOmega ↦ ω i.1) :=
          measurable_pi_apply i.1
        have hpair : witness2DNur.map (fun q : Witness2DOmega ↦ (q.1.1, q.1.2.1)) = ν₀.prod ν₀ := by
          rw [show (fun q : Witness2DOmega ↦ (q.1.1, q.1.2.1)) =
              (fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.1)) ∘ Prod.fst from rfl,
            ← Measure.map_map hm₁ measurable_fst, witness2DNur_fst,
            show (fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.1)) = Prod.fst ∘ e₁ from rfl,
            ← Measure.map_map measurable_fst e₁.measurable, he₁.map_eq,
            Measure.map_fst_prod, measure_univ, one_smul]
        have hcomp_u : (fun ω ↦
            (prefixEmb (Z i ω).seq 0, (Z i ω).latent 0 0, wStar i 0 0 ω)) =
            (uLift ∘ (fun a : ℝ × ℝ × ℝ ↦ (a.1, a.2.1)) ∘ Prod.fst) ∘ fun ω ↦ ω i.1 := by
          ext ω : 1; refine Prod.ext (funext fun s ↦ Fin.elim0 s) (Prod.ext rfl rfl)
        have hmp_pair : Measure.map (uLift ∘ fun q : Witness2DOmega ↦ (q.1.1, q.1.2.1))
            witness2DNur = (witness2DNur.map (fun q : Witness2DOmega ↦ (q.1.1, q.1.2.1))).map
              uLift := (Measure.map_map huLift (hm₁.comp measurable_fst)).symm
        rw [hcomp_u, ← Measure.map_map (huLift.comp (hm₁.comp measurable_fst)) hm_eval, h_eval i]
        change Measure.map (uLift ∘ fun q : Witness2DOmega ↦ (q.1.1, q.1.2.1)) witness2DNur = _
        rw [hmp_pair, hpair]
      have hK_aem : AEStronglyMeasurable K ((ν₀.prod ν₀).map uLift) := by
        change AEStronglyMeasurable K ((ν₀.prod ν₀).map eU)
        rw [eU.measurableEmbedding.aestronglyMeasurable_map_iff]
        exact hint_prod.integral_prod_left.aestronglyMeasurable.congr hinner_eq
      rw [hlhs, hmap_u]
      change ∫ r, H r ∂((ν₀.prod ν₀).prod μQ₂) = ∫ u, K u ∂((ν₀.prod ν₀).map uLift)
      rw [integral_map huLift.aemeasurable hK_aem, integral_prod _ hint_prod]
      exact integral_congr_ae hinner_eq
  · intro i k t
    obtain rfl : k = 0 := Subsingleton.elim k 0
    obtain rfl : t = 0 := Subsingleton.elim t 0
    have hsc : (fun ω : ℕ → Witness2DOmega ↦ scoreFn witness2DModel γ₀ 0 ((Z i ω).seq 0)
        (prefixEmb (Z i ω).seq 0) ((Z i ω).latent 0 0)) =
        fun ω ↦ ∑ j : Fin 2, (ω i.1).2.1 j • EuclideanSpace.single j (1 : ℝ) := by
      ext ω : 1; rw [witness2D_scoreFn]
      ext v; fin_cases v <;> simp [Z, witness2DToObs, γ₀, Fin.sum_univ_two, EuclideanSpace.single]
    rw [hsc]
    refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.smul_const ?_ _
    let g₁ : Witness2DOmega → ℝ := fun q ↦ q.2.1 j
    have hg₁ : Measurable g₁ :=
      (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    have hm_eval : Measurable (fun ω : ℕ → Witness2DOmega ↦ ω i.1) := measurable_pi_apply i.1
    have hm : Measurable (fun ω : ℕ → Witness2DOmega ↦ (ω i.1).2.1 j) := hg₁.comp hm_eval
    have hmap : P.map (fun ω : ℕ → Witness2DOmega ↦ (ω i.1).2.1 j) = gaussianReal 0 1 := by
      change P.map (g₁ ∘ fun ω : ℕ → Witness2DOmega ↦ ω i.1) = gaussianReal 0 1
      rw [← Measure.map_map hg₁ hm_eval, h_eval i, (witness2DNur_eps1_hasLaw j).map_eq]
    have hid : Integrable id (P.map (fun ω : ℕ → Witness2DOmega ↦ (ω i.1).2.1 j)) := by
      rw [hmap]; exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact (integrable_map_measure hid.aestronglyMeasurable hm.aemeasurable).mp hid
  · intro i k t
    obtain rfl : k = 0 := Subsingleton.elim k 0
    obtain rfl : t = 0 := Subsingleton.elim t 0
    have hsc : (fun ω : ℕ → Witness2DOmega ↦ scoreFn witness2DModel γ₀ 0
        (synthObsToken witness2DModel γ₀ (Z i ω) 0 0)
        (prefixEmb (Z i ω).seq 0) ((Z i ω).latent 0 0)) =
        fun ω ↦ ∑ j : Fin 2, (ω i.1).2.2 j • EuclideanSpace.single j (1 : ℝ) := by
      ext ω : 1; rw [witness2D_scoreFn]
      ext v; fin_cases v <;>
        simp [synthObsToken_def, witness2DModel, Z, witness2DToObs, γ₀, Fin.sum_univ_two,
          EuclideanSpace.single]
    rw [hsc]
    refine integrable_finsetSum Finset.univ fun j _ ↦ Integrable.smul_const ?_ _
    let g₂ : Witness2DOmega → ℝ := fun q ↦ q.2.2 j
    have hg₂ : Measurable g₂ :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    have hm_eval : Measurable (fun ω : ℕ → Witness2DOmega ↦ ω i.1) := measurable_pi_apply i.1
    have hm : Measurable (fun ω : ℕ → Witness2DOmega ↦ (ω i.1).2.2 j) := hg₂.comp hm_eval
    have hmap : P.map (fun ω : ℕ → Witness2DOmega ↦ (ω i.1).2.2 j) = gaussianReal 0 1 := by
      change P.map (g₂ ∘ fun ω : ℕ → Witness2DOmega ↦ ω i.1) = gaussianReal 0 1
      rw [← Measure.map_map hg₂ hm_eval, h_eval i, (witness2DNur_eps2_hasLaw j).map_eq]
    have hid : Integrable id (P.map (fun ω : ℕ → Witness2DOmega ↦ (ω i.1).2.2 j)) := by
      rw [hmap]; exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact (integrable_map_measure hid.aestronglyMeasurable hm.aemeasurable).mp hid

/-- **Active 2D non-vacuity witness**: concrete normalized `ContinuousPerturbModel` on `ℝ²`,
i.i.d. observations `Z` satisfying `HasPerturbedDGP` at `γ₀ = (1, 1) ≠ 0`, non-trivial score and
`popGrad`, and jointly satisfying `AssCompact`, `AssIdentify`, `AssRegPsi`, `AssFiniVar`, and
`AssSmooth`. -/
theorem exists_identifiable_asymptotics_witness :
    ∃ (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 2 1 1 1)
      (μ : Measure (PerturbTrainingObs 2 1 1 1))
      (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin 2))) (γ₀ : EuclideanSpace ℝ (Fin 2))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : ℕ → Ω → PerturbTrainingObs 2 1 1 1),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ γ₀ ≠ 0 ∧
        (∀ n : ℕ, HasPerturbedDGP M γ₀ P (fun i : Fin n ↦ Z i.1)) ∧
        (∀ (x : TokenEmb 2) (ctx : PrefixEmb 2 0) (w : LatentVec 1),
          x ≠ γ₀.ofLp → scoreFn M γ₀ 0 x ctx w ≠ 0) ∧
        (∃ γ : EuclideanSpace ℝ (Fin 2), popGrad M μ γ ≠ 0) ∧
        AssCompact M μ Γ ∧ AssIdentify M μ Γ γ₀ ∧ AssRegPsi M μ Γ ∧
        AssFiniVar M μ γ₀ ∧ AssSmooth M μ Γ γ₀ Γ₀ ∧
        iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧ P.map (Z 0) = μ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let γ₀ : E := WithLp.toLp 2 ![1, 1]
  let Γ : Set E := Metric.closedBall γ₀ 1
  let Γ₀ : Set E := Metric.ball γ₀ 1
  let μ : Measure (PerturbTrainingObs 2 1 1 1) := witness2DNur.map witness2DToObs
  let P : Measure (ℕ → Witness2DOmega) := Measure.infinitePi fun _ ↦ witness2DNur
  let Z : ℕ → (ℕ → Witness2DOmega) → PerturbTrainingObs 2 1 1 1 :=
    fun i ω ↦ witness2DToObs (ω i)
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_witness2DToObs.aemeasurable).mpr inferInstance
  have hlp1 (j : Fin 2) : MemLp (fun q : Witness2DOmega ↦ q.2.1 j) 2 witness2DNur :=
    (memLp_map_measure_iff aestronglyMeasurable_id (witness2DNur_eps1_hasLaw j).aemeasurable).mp
      (by rw [(witness2DNur_eps1_hasLaw j).map_eq]; exact memLp_id_gaussianReal 2)
  have hlp2 (j : Fin 2) : MemLp (fun q : Witness2DOmega ↦ q.2.2 j) 2 witness2DNur :=
    (memLp_map_measure_iff aestronglyMeasurable_id (witness2DNur_eps2_hasLaw j).aemeasurable).mp
      (by rw [(witness2DNur_eps2_hasLaw j).map_eq]; exact memLp_id_gaussianReal 2)
  have hint1 (j : Fin 2) : Integrable (fun q : Witness2DOmega ↦ q.2.1 j) witness2DNur :=
    (hlp1 j).integrable one_le_two
  have hint2 (j : Fin 2) : Integrable (fun q : Witness2DOmega ↦ q.2.2 j) witness2DNur :=
    (hlp2 j).integrable one_le_two
  have he1 (j : Fin 2) : ∫ q : Witness2DOmega, q.2.1 j ∂witness2DNur = 0 := by
    change ∫ q, id (q.2.1 j) ∂witness2DNur = 0
    rw [← integral_map (witness2DNur_eps1_hasLaw j).aemeasurable measurable_id.aestronglyMeasurable,
      (witness2DNur_eps1_hasLaw j).map_eq]
    simp [integral_id_gaussianReal]
  have he2 (j : Fin 2) : ∫ q : Witness2DOmega, q.2.2 j ∂witness2DNur = 0 := by
    change ∫ q, id (q.2.2 j) ∂witness2DNur = 0
    rw [← integral_map (witness2DNur_eps2_hasLaw j).aemeasurable measurable_id.aestronglyMeasurable,
      (witness2DNur_eps2_hasLaw j).map_eq]
    simp [integral_id_gaussianReal]
  have hdiff_m (j : Fin 2) : Measurable (fun obs : PerturbTrainingObs 2 1 1 1 ↦
      obs.seq 0 j - obs.tildeNoise 0 0 j) := by
    have _ : Measurable (@PerturbTrainingObs.toProd 2 1 1 1) := comap_measurable _
    have hseq : Measurable (fun obs : PerturbTrainingObs 2 1 1 1 ↦ obs.seq 0 j) := by
      have : (fun obs : PerturbTrainingObs 2 1 1 1 ↦ obs.seq 0 j) =
          fun obs ↦ obs.toProd.1 0 j := funext fun obs ↦ by rw [PerturbTrainingObs.toProd_def]
      rw [this]; fun_prop
    have htn : Measurable (fun obs : PerturbTrainingObs 2 1 1 1 ↦ obs.tildeNoise 0 0 j) := by
      have : (fun obs : PerturbTrainingObs 2 1 1 1 ↦ obs.tildeNoise 0 0 j) =
          fun obs ↦ obs.toProd.2.2.2 0 0 j := funext fun obs ↦ by rw [PerturbTrainingObs.toProd_def]
      rw [this]; fun_prop
    exact hseq.sub htn
  have hψ_meas (γ : E) : Measurable (fun obs ↦ sampleScoreDiff witness2DModel γ obs) := by
    rw [show (fun obs ↦ sampleScoreDiff witness2DModel γ obs) = fun obs ↦
        ∑ j : Fin 2, ((obs.seq 0 j - obs.tildeNoise 0 0 j) - γ j) •
          EuclideanSpace.single j (1 : ℝ) from funext fun obs ↦ by
      rw [witness2D_sampleScoreDiff]; ext k; fin_cases k <;> simp [EuclideanSpace.single]]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ ((hdiff_m j).sub_const _).smul_const _
  have hpopGrad (γ : E) : popGrad witness2DModel μ γ = γ₀ - γ := by
    rw [popGrad_def, integral_map measurable_witness2DToObs.aemeasurable
      (hψ_meas γ).aestronglyMeasurable]
    have hcomp : (fun q : Witness2DOmega ↦ sampleScoreDiff witness2DModel γ (witness2DToObs q)) =
        fun q ↦ ((1 - γ 0 + (q.2.1 0 - q.2.2 0)) • EuclideanSpace.single 0 (1 : ℝ)) +
          ((1 - γ 1 + (q.2.1 1 - q.2.2 1)) • EuclideanSpace.single 1 (1 : ℝ)) := by
      ext q k; rw [witness2D_sampleScoreDiff]
      fin_cases k <;> simp [witness2DToObs, EuclideanSpace.single] <;> ring
    have ht_int (j : Fin 2) : Integrable (fun q : Witness2DOmega ↦
        (1 - γ j + (q.2.1 j - q.2.2 j)) • EuclideanSpace.single j (1 : ℝ)) witness2DNur :=
      ((integrable_const _).add ((hint1 j).sub (hint2 j))).smul_const _
    have hint_c (j : Fin 2) :
        ∫ q : Witness2DOmega, (1 - γ j + (q.2.1 j - q.2.2 j)) ∂witness2DNur = 1 - γ j := by
      rw [integral_add (f := fun _ : Witness2DOmega ↦ 1 - γ j)
          (g := fun q : Witness2DOmega ↦ q.2.1 j - q.2.2 j)
          (integrable_const _) ((hint1 j).sub (hint2 j)),
        integral_sub (f := fun q : Witness2DOmega ↦ q.2.1 j)
          (g := fun q : Witness2DOmega ↦ q.2.2 j) (hint1 j) (hint2 j),
        he1, he2, sub_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hterm (j : Fin 2) : ∫ q : Witness2DOmega,
        ((1 - γ j + (q.2.1 j - q.2.2 j)) • EuclideanSpace.single j (1 : ℝ)) ∂witness2DNur =
        (1 - γ j) • EuclideanSpace.single j (1 : ℝ) := by
      rw [integral_smul_const, hint_c j]
    rw [hcomp, integral_add (ht_int 0) (ht_int 1), hterm 0, hterm 1]
    ext k; fin_cases k <;> simp [γ₀] <;> rfl
  have hId : AssIdentify witness2DModel μ Γ γ₀ := by
    rw [assIdentify_iff]
    refine ⟨Metric.mem_closedBall_self zero_le_one, fun γ _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · rw [hpopGrad, sub_eq_zero] at h; exact h.symm
    · rw [hpopGrad, h, sub_self]
  have hComp : AssCompact witness2DModel μ Γ := by
    rw [assCompact_iff]
    refine ⟨isCompact_closedBall γ₀ 1, fun γ hγ ↦ ?_⟩
    obtain ⟨hγΓ, hγ0⟩ := mem_stationarySet_iff.mp hγ
    rw [((assIdentify_iff.mp hId).2 γ hγΓ).mp hγ0]
    exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)
  have hψ_fderiv (γ : E) (obs : PerturbTrainingObs 2 1 1 1) :
      HasFDerivAt (fun x ↦ sampleScoreDiff witness2DModel x obs)
        (-ContinuousLinearMap.id ℝ E) γ := by
    let c₀ : E := WithLp.toLp 2 ![obs.seq 0 0 - obs.tildeNoise 0 0 0,
      obs.seq 0 1 - obs.tildeNoise 0 0 1]
    have heq : (fun x ↦ sampleScoreDiff witness2DModel x obs) = fun x ↦ c₀ - x := by
      ext x j; rw [witness2D_sampleScoreDiff]
      rw [show (c₀ - x).ofLp j = c₀.ofLp j - x.ofLp j from rfl]
      fin_cases j <;> simp [c₀]
    rw [heq]; exact (hasFDerivAt_const c₀ γ).sub (hasFDerivAt_id γ) |>.congr_fderiv (by simp)
  have hReg : AssRegPsi witness2DModel μ Γ := by
    rw [assRegPsi_iff]
    refine ⟨fun obs ↦ (continuous_iff_continuousAt.mpr fun γ ↦
        (hψ_fderiv γ obs).continuousAt).continuousOn, fun γ _ ↦ hψ_meas γ, ?_⟩
    let D : PerturbTrainingObs 2 1 1 1 → ℝ := fun obs ↦
      ∑ j : Fin 2, ‖obs.seq 0 j - obs.tildeNoise 0 0 j‖ + 4
    have hD_meas : Measurable D :=
      (Finset.measurable_sum Finset.univ fun j _ ↦ (hdiff_m j).norm).add_const 4
    refine ⟨D, (integrable_map_measure hD_meas.aestronglyMeasurable
        measurable_witness2DToObs.aemeasurable).mpr ?_, fun γ hγ obs ↦ ?_⟩
    · simp only [Function.comp_def, D, witness2DToObs]
      exact (integrable_finsetSum _ fun j _ ↦
        (((integrable_const (1 : ℝ)).add (hint1 j)).sub (hint2 j)).norm).add (integrable_const _)
    · have hc (j : Fin 2) : |γ j| ≤ 2 := by
        have hdist : ‖γ - γ₀‖ ≤ 1 := by
          simpa [Γ, Metric.mem_closedBall, dist_eq_norm] using hγ
        have h1 : |γ j - 1| ≤ 1 := by
          have hnorm := (PiLp.norm_apply_le (γ - γ₀) j).trans hdist
          rw [Real.norm_eq_abs] at hnorm
          fin_cases j
          · change |γ 0 - γ₀ 0| ≤ 1 at hnorm; simpa [γ₀] using hnorm
          · change |γ 1 - γ₀ 1| ≤ 1 at hnorm; simpa [γ₀] using hnorm
        have htri : |γ j| ≤ |γ j - 1| + |(1 : ℝ)| := by simpa using abs_add_le (γ j - 1) 1
        linarith [show |(1 : ℝ)| = 1 by norm_num]
      rw [show sampleScoreDiff witness2DModel γ obs = ∑ j : Fin 2,
          ((obs.seq 0 j - obs.tildeNoise 0 0 j) - γ j) • EuclideanSpace.single j (1 : ℝ) from by
        ext k; rw [witness2D_sampleScoreDiff]; fin_cases k <;> simp [EuclideanSpace.single]]
      refine (norm_sum_le _ _).trans ?_
      have hterm (j : Fin 2) : ‖((obs.seq 0 j - obs.tildeNoise 0 0 j) - γ j) •
          EuclideanSpace.single j (1 : ℝ)‖ ≤ ‖obs.seq 0 j - obs.tildeNoise 0 0 j‖ + 2 := by
        rw [norm_smul, Real.norm_eq_abs, show ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 by
          simp [EuclideanSpace.single], mul_one, ← Real.norm_eq_abs]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (by simpa [Real.norm_eq_abs] using hc j))
      calc ∑ j : Fin 2, ‖((obs.seq 0 j - obs.tildeNoise 0 0 j) - γ j) •
            EuclideanSpace.single j (1 : ℝ)‖
        _ ≤ ∑ j : Fin 2, (‖obs.seq 0 j - obs.tildeNoise 0 0 j‖ + 2) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = D obs := by simp [D, Fin.sum_univ_two]; ring
  have hpi2_prod (a b : Fin 2) : ∫ ε : TokenEmb 2, ε a * ε b ∂witness2DPi =
      if a = b then 1 else 0 := by
    let e₂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
    have hmp₂ : MeasurePreserving e₂ witness2DPi ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
      measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)
    have h1d_sq : ∫ x : ℝ, x * x ∂(gaussianReal 0 1) = 1 := by
      have hv := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
      simp only [sq, Pi.pow_apply, id_eq] at hv
      rw [integral_id_gaussianReal] at hv; norm_num at hv; exact hv
    have hmul_prod : ∫ p : ℝ × ℝ, p.1 * p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
      rw [integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
        integral_id_gaussianReal, mul_zero]
    fin_cases a <;> fin_cases b <;> simp only [↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    · have hi := integral_map (μ := witness2DPi) (φ := fun ε : TokenEmb 2 ↦ ε 0)
        (measurable_pi_apply 0).aemeasurable (f := fun x : ℝ ↦ x ^ 2)
        (continuous_pow 2).aestronglyMeasurable
      rw [(witness2DPi_coord_hasLaw 0).map_eq] at hi
      simp_rw [← sq]
      exact hi.symm.trans (by simpa [sq] using h1d_sq)
    · exact (hmp₂.integral_comp' (fun p : ℝ × ℝ ↦ p.1 * p.2)).trans hmul_prod
    · exact (hmp₂.integral_comp' (fun p : ℝ × ℝ ↦ p.2 * p.1)).trans
        (by simpa [mul_comm] using hmul_prod)
    · have hi := integral_map (μ := witness2DPi) (φ := fun ε : TokenEmb 2 ↦ ε 1)
        (measurable_pi_apply 1).aemeasurable (f := fun x : ℝ ↦ x ^ 2)
        (continuous_pow 2).aestronglyMeasurable
      rw [(witness2DPi_coord_hasLaw 1).map_eq] at hi
      simp_rw [← sq]
      exact hi.symm.trans (by simpa [sq] using h1d_sq)
  have hFini : AssFiniVar witness2DModel μ γ₀ := by
    have hlp_obs : MemLp (sampleScoreDiff witness2DModel γ₀) 2 μ := by
      rw [memLp_map_measure_iff (hψ_meas γ₀).aestronglyMeasurable
        measurable_witness2DToObs.aemeasurable]
      have hcomp : sampleScoreDiff witness2DModel γ₀ ∘ witness2DToObs = fun q ↦
          (q.2.1 0 - q.2.2 0) • EuclideanSpace.single 0 (1 : ℝ) +
          (q.2.1 1 - q.2.2 1) • EuclideanSpace.single 1 (1 : ℝ) := by
        ext q k; rw [Function.comp_apply, witness2D_sampleScoreDiff]
        fin_cases k <;> simp [witness2DToObs, γ₀, EuclideanSpace.single] <;> ring
      rw [hcomp]
      have hterm (j : Fin 2) : MemLp (fun q : Witness2DOmega ↦
          (q.2.1 j - q.2.2 j) • EuclideanSpace.single j (1 : ℝ)) 2 witness2DNur :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))).comp_memLp'
          ((hlp1 j).sub (hlp2 j))
      exact (hterm 0).add (hterm 1)
    rw [assFiniVar_iff]
    refine ⟨hlp_obs, ?_⟩
    have hmean : ∫ z, sampleScoreDiff witness2DModel γ₀ z ∂μ = 0 := by
      rw [← popGrad_def, hpopGrad, sub_self]
    have hcov_eq : TauCeti.covMatrix (μ.map (sampleScoreDiff witness2DModel γ₀)) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext a b
      rw [covMatrix_map_eq_secondMoment_of_integral_eq_zero hlp_obs hmean a b]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hm_ab : AEStronglyMeasurable (fun z : PerturbTrainingObs 2 1 1 1 ↦
          sampleScoreDiff witness2DModel γ₀ z a * sampleScoreDiff witness2DModel γ₀ z b) μ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp (hψ_meas γ₀) |>.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.comp
            (hψ_meas γ₀))).aestronglyMeasurable
      rw [integral_map measurable_witness2DToObs.aemeasurable hm_ab]
      have hcomp : (fun q : Witness2DOmega ↦
          sampleScoreDiff witness2DModel γ₀ (witness2DToObs q) a *
          sampleScoreDiff witness2DModel γ₀ (witness2DToObs q) b) =
          fun q : Witness2DOmega ↦ (q.2.1 a - q.2.2 a) * (q.2.1 b - q.2.2 b) := by
        ext q; rw [witness2D_sampleScoreDiff]
        fin_cases a <;> fin_cases b <;> simp [witness2DToObs, γ₀] <;> ring
      have hm_p : AEStronglyMeasurable
          (fun p : TokenEmb 2 × TokenEmb 2 ↦ (p.1 a - p.2 a) * (p.1 b - p.2 b))
          (witness2DNur.map Prod.snd) := by
        rw [witness2DNur_snd]
        exact ((((measurable_pi_apply a).comp measurable_fst).sub
          ((measurable_pi_apply a).comp measurable_snd)).mul
          (((measurable_pi_apply b).comp measurable_fst).sub
          ((measurable_pi_apply b).comp measurable_snd))).aestronglyMeasurable
      rw [hcomp, ← integral_map measurable_snd.aemeasurable hm_p, witness2DNur_snd]
      have hint_sq (c d : Fin 2) : Integrable (fun ε : TokenEmb 2 ↦ ε c * ε d) witness2DPi :=
        (witness2DPi_coord_memLp c).integrable_mul (witness2DPi_coord_memLp d)
      have hint_1 (k : Fin 2) : Integrable (fun ε : TokenEmb 2 ↦ ε k) witness2DPi :=
        (witness2DPi_coord_memLp k).integrable one_le_two
      have he_1 (k : Fin 2) : ∫ ε : TokenEmb 2, ε k ∂witness2DPi = 0 := by
        have hi := integral_map (μ := witness2DPi) (φ := fun ε : TokenEmb 2 ↦ ε k)
          (measurable_pi_apply k).aemeasurable (f := fun x : ℝ ↦ x)
          measurable_id.aestronglyMeasurable
        rw [(witness2DPi_coord_hasLaw k).map_eq, integral_id_gaussianReal] at hi
        exact hi.symm
      have hcross (c d : Fin 2) :
          ∫ p : TokenEmb 2 × TokenEmb 2, p.1 c * p.2 d ∂witness2DPi2 = 0 := by
        dsimp only [witness2DPi2]
        rw [integral_prod_mul (f := fun x : TokenEmb 2 ↦ x c) (g := fun y : TokenEmb 2 ↦ y d),
          he_1 c, zero_mul]
      have hfst (c d : Fin 2) :
          ∫ p : TokenEmb 2 × TokenEmb 2, p.1 c * p.1 d ∂witness2DPi2 =
            if c = d then 1 else 0 := by
        dsimp only [witness2DPi2]
        rw [integral_prod _ ((hint_sq c d).comp_fst (ν := witness2DPi))]
        simp_rw [integral_const, probReal_univ, one_smul]; exact hpi2_prod c d
      have hsnd (c d : Fin 2) :
          ∫ p : TokenEmb 2 × TokenEmb 2, p.2 c * p.2 d ∂witness2DPi2 =
            if c = d then 1 else 0 := by
        dsimp only [witness2DPi2]
        rw [integral_prod_symm _ ((hint_sq c d).comp_snd (μ := witness2DPi))]
        simp_rw [integral_const, probReal_univ, one_smul]; exact hpi2_prod c d
      have hexp : (fun p : TokenEmb 2 × TokenEmb 2 ↦ (p.1 a - p.2 a) * (p.1 b - p.2 b)) =
          fun p ↦ (p.1 a * p.1 b - p.1 a * p.2 b) - (p.2 a * p.1 b - p.2 a * p.2 b) := by
        ext p; ring
      have ha_a : Integrable (fun p : TokenEmb 2 × TokenEmb 2 ↦ p.1 a * p.1 b) witness2DPi2 :=
        (hint_sq a b).comp_fst (ν := witness2DPi)
      have hb_b : Integrable (fun p : TokenEmb 2 × TokenEmb 2 ↦ p.2 a * p.2 b) witness2DPi2 :=
        (hint_sq a b).comp_snd (μ := witness2DPi)
      have ha_b : Integrable (fun p : TokenEmb 2 × TokenEmb 2 ↦ p.1 a * p.2 b) witness2DPi2 := by
        dsimp only [witness2DPi2]
        exact MeasureTheory.Integrable.mul_prod (hint_1 a) (hint_1 b)
      have hb_a : Integrable (fun p : TokenEmb 2 × TokenEmb 2 ↦ p.2 a * p.1 b) witness2DPi2 := by
        dsimp only [witness2DPi2]
        simpa [mul_comm] using MeasureTheory.Integrable.mul_prod (hint_1 b) (hint_1 a)
      have h12 : Integrable (fun p : TokenEmb 2 × TokenEmb 2 ↦ p.1 a * p.1 b - p.1 a * p.2 b)
          witness2DPi2 := ha_a.sub ha_b
      have h34 : Integrable (fun p : TokenEmb 2 × TokenEmb 2 ↦ p.2 a * p.1 b - p.2 a * p.2 b)
          witness2DPi2 := hb_a.sub hb_b
      rw [hexp, integral_sub h12 h34, integral_sub ha_a ha_b, integral_sub hb_a hb_b,
        hfst a b, hcross a b, hsnd a b, show ∫ p : TokenEmb 2 × TokenEmb 2, p.2 a * p.1 b
          ∂witness2DPi2 = 0 from by simpa [mul_comm] using hcross b a]
      by_cases hab : a = b <;> simp [hab]; norm_num
    rw [hcov_eq]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hSmooth : AssSmooth witness2DModel μ Γ γ₀ Γ₀ := by
    let ψ' : E → PerturbTrainingObs 2 1 1 1 → (E →L[ℝ] E) :=
      fun _ _ ↦ -ContinuousLinearMap.id ℝ E
    have hH_eq : popHessian witness2DModel μ γ₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) (-1) := by
      rw [popHessian_def]; simp_rw [fun z ↦ (hψ_fderiv γ₀ z).fderiv]
      rw [integral_const, probReal_univ, one_smul, map_neg, map_one]; rfl
    rw [assSmooth_iff]
    refine ⟨Metric.isOpen_ball, Metric.ball_subset_closedBall, Metric.mem_ball_self zero_lt_one, ψ',
      fun γ _ z ↦ hψ_fderiv γ z, fun _ ↦ continuousOn_const, fun _ _ ↦ measurable_const,
      ⟨fun _ ↦ ‖(-ContinuousLinearMap.id ℝ E)‖, integrable_const _, fun _ _ _ ↦ le_rfl⟩, ?_⟩
    rw [hH_eq, StarAlgEquiv.symm_apply_apply, isUnit_iff_ne_zero, Matrix.det_neg, Matrix.det_one]
    norm_num
  have hZ_map (i : ℕ) : P.map (Z i) = μ := by
    change (Measure.infinitePi fun _ ↦ witness2DNur).map
      (witness2DToObs ∘ fun ω : ℕ → Witness2DOmega ↦ ω i) = _
    rw [← Measure.map_map measurable_witness2DToObs (measurable_pi_apply i),
      Measure.infinitePi_map_eval]
  refine ⟨witness2DModel, μ, Γ, Γ₀, γ₀, ℕ → Witness2DOmega, inferInstance, P, Z, inferInstance,
    inferInstance, fun h ↦ one_ne_zero (congrArg (fun v : E ↦ v 0) h),
    fun n ↦ witness2D_hasPerturbedDGP γ₀ rfl n, ?_, ⟨0, ?_⟩, hComp, hId, hReg, hFini, hSmooth,
    (iIndepFun_infinitePi fun _ ↦ measurable_id).comp (fun _ ↦ witness2DToObs)
      fun _ ↦ measurable_witness2DToObs,
    fun i ↦ ⟨(measurable_witness2DToObs.comp (measurable_pi_apply i)).aemeasurable,
      (measurable_witness2DToObs.comp (measurable_pi_apply 0)).aemeasurable,
      (hZ_map i).trans (hZ_map 0).symm⟩, hZ_map 0⟩
  · intro x ctx w hx hzero; rw [witness2D_scoreFn] at hzero
    apply hx; ext j; fin_cases j
    · have h0 := congrArg (fun v : E ↦ v 0) hzero
      simp only [γ₀, Matrix.cons_val_zero] at h0; exact sub_eq_zero.mp h0
    · have h1 := congrArg (fun v : E ↦ v 1) hzero
      simp only [γ₀, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      exact sub_eq_zero.mp h1
  · rw [hpopGrad, sub_zero]; exact fun h ↦ one_ne_zero (congrArg (fun v : E ↦ v 0) h)

end IdentifiableWitness

end Papers.arxiv_2605_13284
