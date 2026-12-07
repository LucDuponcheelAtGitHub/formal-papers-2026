module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.FourthMomentRates
public import Papers.arxiv_2604_23436.KaczmarzSketching
public import Papers.arxiv_2604_23436.LocalConvergenceRates
public import Papers.arxiv_2604_23436.SampleRealization

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Streaming Linear Regression with Randomized Kaczmarz Sketching: Joint Verification

Verifies all standing and specialized model assumptions of `arXiv:2604.23436v2` jointly on the
`d = 2, s = 1` Kaczmarz regression model from `KaczmarzSketching.lean` (`main.tex:552`,
`appendix.tex:1986–2002`) under standard Lean axioms: `IsSampleRealizationModel`,
`GradNoiseMomentBound` ($q_g \ge 1$), `HessNoiseMomentBound` ($q_H \ge 1$), `SketchAssumption`
($q_S \ge 0$), initial $L^q$ integrability, $\Sigma^\star \succ 0$, and the concrete
$\varphi_t = 1/(t+1)^{0.501}$ fourth-moment rate $O(\varphi_t^2)$ and a.s. convergence.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

section JointAssumptionsAndCovariance

private lemma measurable_comp_fun_local {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : β → γ} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f (g x)) := by simpa only [Function.comp_def] using hf.comp hg

private lemma kaczmarzSampleStream_eq (τ t : ℕ) :
    kaczmarzSampleStream τ t = fun ω ↦ ω (Sum.inl t) :=
  funext (kaczmarzSampleStream_def τ t)

private lemma kaczmarzSketchStream_eq (τ t : ℕ) (j : Fin τ) :
    kaczmarzSketchStream τ t j = fun ω ↦ ω (Sum.inr (t, j)) :=
  funext (kaczmarzSketchStream_def τ t j)

private lemma measurable_uncurry_sampleGrad :
    Measurable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 2)) (z : KaczmarzSample) ↦
      gradient (fun u ↦ kaczmarzSampleObj u z) y) := by
  have h_eq : (Function.uncurry fun (y : EuclideanSpace ℝ (Fin 2)) (z : KaczmarzSample) ↦
      gradient (fun u ↦ kaczmarzSampleObj u z) y) =
      fun p : EuclideanSpace ℝ (Fin 2) × KaczmarzSample ↦
        sampleScale p.2 • kaczmarzDesignMat.toEuclideanLin p.1 - sampleNoiseVec p.2 := by
    funext ⟨y, z⟩
    rw [Function.uncurry_apply_pair, gradient_kaczmarzSampleObj, map_smul, LinearMap.smul_apply]
  rw [h_eq]
  exact ((((continuous_of_discreteTopology : Continuous sampleScale).comp continuous_snd).smul
    (kaczmarzDesignMat.toEuclideanLin.toContinuousLinearMap.continuous.comp
      continuous_fst)).sub
    ((continuous_of_discreteTopology : Continuous sampleNoiseVec).comp continuous_snd)).measurable

private lemma measurable_uncurry_sampleHess : Measurable (Function.uncurry kaczmarzSampleHess) := by
  have h_eq : Function.uncurry kaczmarzSampleHess =
      fun p : EuclideanSpace ℝ (Fin 2) × KaczmarzSample ↦ sampleScale p.2 • kaczmarzDesignMat := by
    funext ⟨_, z⟩; simp only [Function.uncurry_apply_pair, kaczmarzSampleHess_def]
  rw [h_eq]
  exact Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (((continuous_of_discreteTopology : Continuous sampleScale).comp continuous_snd).mul
      (continuous_const (y := kaczmarzDesignMat i j))).measurable

private lemma integral_sampleGrad_eq_popGrad (y : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z ↦ gradient (fun u ↦ kaczmarzSampleObj u z) y) kaczmarzSampleLaw ∧
      gradient kaczmarzPopObj y =
        ∫ z, gradient (fun u ↦ kaczmarzSampleObj u z) y ∂kaczmarzSampleLaw := by
  refine ⟨Integrable.of_finite, ?_⟩
  rw [integral_kaczmarzSampleLaw, gradient_kaczmarzPopObj]; simp only [gradient_kaczmarzSampleObj]
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
    (change (kaczmarzDesignMat *ᵥ y.ofLp) _ = _; simp [sampleScale_def, sampleNoiseVec_def,
      rademacherSign_def, mulVec, dotProduct, Fin.sum_univ_two, kaczmarzDesignMat_def]; ring)

private lemma integral_sampleHess_eq_popHess (y : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z ↦ kaczmarzSampleHess y z) kaczmarzSampleLaw ∧
      kaczmarzPopHess y = ∫ z, kaczmarzSampleHess y z ∂kaczmarzSampleLaw := by
  refine ⟨Integrable.of_finite, ?_⟩
  rw [integral_kaczmarzSampleLaw, kaczmarzPopHess_def]; ext i j; fin_cases i <;> fin_cases j <;>
    (simp [kaczmarzSampleHess_def, sampleScale_def, rademacherSign_def, kaczmarzDesignMat_def];
      norm_num)

private lemma kaczmarzSampleStream_props (τ t : ℕ) :
    Measurable[kaczmarzFiltration τ (t + 1)] (kaczmarzSampleStream τ t) ∧
      (kaczmarzProbMeasure τ).map (kaczmarzSampleStream τ t) = kaczmarzSampleLaw ∧
      Indep (MeasurableSpace.comap (kaczmarzSampleStream τ t) inferInstance)
        (kaczmarzFiltration τ t) (kaczmarzProbMeasure τ) := by
  rw [kaczmarzFiltration_apply, kaczmarzFiltration_apply, kaczmarzSampleStream_eq]
  refine ⟨measurable_coord_of_mem (mem_kaczmarzHistFinset_inl.mpr (Nat.lt_succ_self t)),
    by rw [kaczmarzProbMeasure_def]
       exact Measure.infinitePi_map_eval (μ := kaczmarzCoordLaw τ) (Sum.inl t), ?_⟩
  have hdisj : Disjoint ({Sum.inl t} : Finset (KaczmarzIndex τ)) (kaczmarzHistFinset τ t) := by
    rw [Finset.disjoint_singleton_left, mem_kaczmarzHistFinset_inl]; exact Nat.lt_irrefl t
  exact indep_of_indep_of_le_left (indep_piFinset_of_disjoint τ hdisj)
    (measurable_iff_comap_le.mp (@measurable_coord_of_mem τ {Sum.inl t} (Sum.inl t)
      (Finset.mem_singleton_self _)))

private lemma kaczmarzSketchStream_indep_half (τ t : ℕ) :
    let S_tup := fun (ω : KaczmarzProbSpace τ) (j : Fin τ) ↦ kaczmarzSketchStream τ t j ω
    Indep (MeasurableSpace.comap S_tup inferInstance)
      (Filtration.piFinset (insert (Sum.inl t) (kaczmarzHistFinset τ t)))
      (kaczmarzProbMeasure τ) := by
  intro S_tup
  rw [show S_tup = fun ω j ↦ ω (Sum.inr (t, j)) from
    funext fun ω ↦ funext fun j ↦ kaczmarzSketchStream_def τ t j ω]
  let A : Finset (KaczmarzIndex τ) := (Finset.univ : Finset (Fin τ)).map
    ⟨fun j ↦ Sum.inr (t, j), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩
  let B : Finset (KaczmarzIndex τ) := insert (Sum.inl t) (kaczmarzHistFinset τ t)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun idx hA hB ↦ by
    rcases Finset.mem_map.mp hA with ⟨j, _, rfl⟩
    rcases Finset.mem_insert.mp hB with h_eq | h_hist
    · cases h_eq
    · exact Nat.lt_irrefl t (mem_kaczmarzHistFinset_inr.mp h_hist)
  refine indep_of_indep_of_le_left (indep_piFinset_of_disjoint τ hAB) (measurable_iff_comap_le.mp
    (@Measurable.of_eval _ _ _ (Filtration.piFinset A) _ _ fun j ↦
      @measurable_coord_of_mem τ A (Sum.inr (t, j))
        (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)))

/-- Verification of `IsSampleRealizationModel` for the `d = 2` streaming regression model. -/
theorem isSampleRealizationModel_kaczmarz (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsSampleRealizationModel (kaczmarzProbMeasure kaczmarzInnerSteps)
      (kaczmarzFiltration kaczmarzInnerSteps) kaczmarzSampleLaw kaczmarzPopObj kaczmarzPopHess
      kaczmarzSampleObj kaczmarzSampleHess 1 6 0
      (kaczmarzSampleStream kaczmarzInnerSteps) (kaczmarzIterates C_φ φ x₀)
      (kaczmarzGradEst C_φ φ x₀) (kaczmarzHessEst C_φ φ x₀)
      (kaczmarzSketchStream kaczmarzInnerSteps) := by
  refine ⟨inferInstance, isStochasticObjective_kaczmarz, measurable_uncurry_sampleGrad,
    measurable_uncurry_sampleHess, integral_sampleGrad_eq_popGrad, integral_sampleHess_eq_popHess,
    fun t ↦ ?_⟩
  obtain ⟨hξ_m, hξ_law, hξ_ind⟩ := kaczmarzSampleStream_props kaczmarzInnerSteps t
  let B := insert (Sum.inl t) (kaczmarzHistFinset kaczmarzInnerSteps t)
  refine ⟨hξ_m, hξ_law, hξ_ind, indep_of_indep_of_le_right
      (kaczmarzSketchStream_indep_half kaczmarzInnerSteps t)
      (sup_le ?_ (measurable_iff_comap_le.mp ?_)),
    kaczmarzGradEst_def C_φ φ x₀ t, kaczmarzHessEst_def C_φ φ x₀ t⟩
  · rw [kaczmarzFiltration_apply]; exact Filtration.piFinset.mono (Finset.subset_insert _ _)
  · rw [kaczmarzSampleStream_eq]
    exact @measurable_coord_of_mem kaczmarzInnerSteps B (Sum.inl t) (Finset.mem_insert_self _ _)

private lemma adapted_and_bounded_kaczmarzIterates (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∀ t : ℕ, Measurable[kaczmarzFiltration kaczmarzInnerSteps t] (kaczmarzIterates C_φ φ x₀ t) ∧
      ∃ R ≥ 0, ∀ ω, ‖kaczmarzIterates C_φ φ x₀ t ω‖ ≤ R := by
  have hmodel := isSampleRealizationModel_kaczmarz C_φ φ x₀
  have htraj := isOnlineNewtonTrajectory_kaczmarz C_φ φ x₀
  have hH_meas : ∀ i, Measurable[kaczmarzFiltration kaczmarzInnerSteps (i + 1)]
      (kaczmarzHessEst C_φ φ x₀ i) := fun i ↦ by
    rw [show kaczmarzHessEst C_φ φ x₀ i =
        fun ω ↦ sampleScale (kaczmarzSampleStream kaczmarzInnerSteps i ω) • kaczmarzDesignMat from
      funext fun ω ↦ by rw [kaczmarzHessEst_def, kaczmarzSampleHess_def]]
    exact @Measurable.of_eval _ _ _ (kaczmarzFiltration kaczmarzInnerSteps (i + 1)) _ _ fun r ↦
      @Measurable.of_eval _ _ _ (kaczmarzFiltration kaczmarzInnerSteps (i + 1)) _ _ fun c ↦
      (@measurable_comp_fun_local _ _ _ (kaczmarzFiltration kaczmarzInnerSteps (i + 1)) _ _
        sampleScale _ (continuous_of_discreteTopology : Continuous sampleScale).measurable
        (kaczmarzSampleStream_props kaczmarzInnerSteps i).1).mul
        (measurable_const : Measurable[kaczmarzFiltration kaczmarzInnerSteps (i + 1)]
          fun _ ↦ kaczmarzDesignMat r c)
  have hB_meas := htraj.measurable_hessianAvg hH_meas
  have hS_meas : ∀ i (j : Fin kaczmarzInnerSteps),
      Measurable[kaczmarzFiltration kaczmarzInnerSteps (i + 1)]
        (kaczmarzSketchStream kaczmarzInnerSteps i j) := fun i j ↦ by
    rw [kaczmarzFiltration_apply, kaczmarzSketchStream_eq]
    exact @measurable_coord_of_mem kaczmarzInnerSteps _ (Sum.inr (i, j))
      (mem_kaczmarzHistFinset_inr.mpr (Nat.lt_succ_self i))
  intro t; induction t with
  | zero => exact ⟨funext (kaczmarzIterates_zero C_φ φ x₀) ▸ measurable_const,
      ‖x₀‖, norm_nonneg x₀, fun _ ↦ by simp only [kaczmarzIterates_zero, le_rfl]⟩
  | succ k ih =>
    rcases ih with ⟨hx_k, R_k, hR_nn, hR_bd⟩
    have hg_k := hmodel.measurable_gradEst_at hx_k
    have hx_succ : Measurable[kaczmarzFiltration kaczmarzInnerSteps (k + 1)]
        (kaczmarzIterates C_φ φ x₀ (k + 1)) := by
      rw [show kaczmarzIterates C_φ φ x₀ (k + 1) = fun ω ↦ kaczmarzIterates C_φ φ x₀ k ω +
          stepSize C_φ φ k • onlineNewtonDir kaczmarzLaw kaczmarzInnerSteps
            (kaczmarzHessAvg kaczmarzInnerSteps k ω) (kaczmarzGradEst C_φ φ x₀ k ω)
            (fun j ↦ kaczmarzSketchStream kaczmarzInnerSteps k j ω) from
        funext (kaczmarzIterates_succ C_φ φ x₀ k)]
      exact (hx_k.mono ((kaczmarzFiltration kaczmarzInnerSteps).mono (Nat.le_succ k)) le_rfl).add
        ((@measurable_comp_fun_local _ _ _ (kaczmarzFiltration kaczmarzInnerSteps (k + 1)) _ _ _ _
          (measurable_onlineNewtonDir kaczmarzLaw kaczmarzInnerSteps)
          ((((hB_meas k).mono ((kaczmarzFiltration kaczmarzInnerSteps).mono (Nat.le_succ k))
            le_rfl).prodMk hg_k).prodMk
            (@Measurable.of_eval _ _ _ (kaczmarzFiltration kaczmarzInnerSteps (k + 1)) _ _
              fun j ↦ hS_meas k j))).const_smul (stepSize C_φ φ k))
    set c_dir : ℝ := 1 + Real.sqrt 2 * (2 + 1 / Real.sqrt (1 / 5 : ℝ)) ^ kaczmarzInnerSteps
    set R_next : ℝ := R_k + |stepSize C_φ φ k| * (c_dir * (8 * R_k + 2))
    refine ⟨hx_succ, R_next, by positivity, fun ω ↦ ?_⟩
    set B_t := kaczmarzHessAvg kaczmarzInnerSteps k ω
    set g_t := kaczmarzGradEst C_φ φ x₀ k ω
    set S_t : Fin kaczmarzInnerSteps → Matrix (Fin 2) (Fin 1) ℝ :=
      fun j ↦ kaczmarzSketchStream kaczmarzInnerSteps k j ω
    obtain ⟨hB_eq, hκ_lo, hκ_hi⟩ := kaczmarzHessAvg_eq_smul_and_bounds kaczmarzInnerSteps k ω
    have hBs : B_t.IsSymm := by dsimp only [B_t]; rw [hB_eq]; exact isSymm_kaczmarzDesignMat.smul _
    have hBlo : (1 : ℝ) • 1 ≤ B_t := by
      dsimp only [B_t]; rw [hB_eq]; exact (smul_kaczmarzDesignMat_loewner_bounds hκ_lo hκ_hi).1
    have hZlo : (1 / 5 : ℝ) • 1 ≤ expectedSketchProj kaczmarzLaw B_t id := by
      dsimp only [B_t]; rw [hB_eq]
      exact expectedSketchProj_smul_kaczmarzDesignMat_lo (by linarith)
    have hg_bd : ‖g_t‖ ≤ 8 * R_k + 2 := by
      dsimp only [g_t]; rw [kaczmarzGradEst_def, gradient_kaczmarzSampleObj, map_smul,
        LinearMap.smul_apply]
      set z := kaczmarzSampleStream kaczmarzInnerSteps k ω
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(sampleScale_bounds z).1])]
      have hBu : ‖kaczmarzDesignMat.toEuclideanLin (kaczmarzIterates C_φ φ x₀ k ω)‖ ≤ 6 * R_k :=
        (kaczmarzDesignMat.l2_opNorm_mulVec _).trans
          (mul_le_mul norm_kaczmarzDesignMat_le (hR_bd ω) (norm_nonneg _) (by norm_num))
      have h1 := mul_le_mul (sampleScale_bounds z).2.1 hBu (norm_nonneg _) (by norm_num)
      linarith [norm_sampleNoiseVec_le_two z]
    have hna := naSketch_eq_neg_one_sub_sketchMarginalOp_mulVec
      (posDef_of_smul_one_le one_pos hBlo).isUnit g_t.ofLp (sketchParamAlpha kaczmarzLaw B_t)
      (sketchParamBeta kaczmarzLaw B_t) (sketchParamGamma kaczmarzLaw B_t)
      (fun j ↦ if h : j < kaczmarzInnerSteps then S_t ⟨j, h⟩ else 0) kaczmarzInnerSteps
    rw [show (fun j ↦ sketchProj B_t (if h : j < kaczmarzInnerSteps then S_t ⟨j, h⟩ else 0)) =
      (fun j ↦ if h : j < kaczmarzInnerSteps then sketchProj B_t (S_t ⟨j, h⟩) else 0) by
      ext j; split_ifs <;> simp] at hna
    have hod : onlineNewtonDir kaczmarzLaw kaczmarzInnerSteps B_t g_t S_t =
      -(((1 : Matrix (Fin 2) (Fin 2) ℝ) - sketchMarginalOpOfTuple kaczmarzLaw kaczmarzInnerSteps
          B_t S_t).toEuclideanLin (B_t⁻¹.toEuclideanLin g_t)) := WithLp.ofLp_injective 2 hna
    have hc_dir_nn : 0 ≤ c_dir := add_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _)
      (pow_nonneg (add_nonneg zero_le_two (div_nonneg zero_le_one (Real.sqrt_nonneg _))) _))
    have hdir_bd :
        ‖onlineNewtonDir kaczmarzLaw kaczmarzInnerSteps B_t g_t S_t‖ ≤ c_dir * ‖g_t‖ := by
      rw [hod, norm_neg]
      have h1K : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) -
          sketchMarginalOpOfTuple kaczmarzLaw kaczmarzInnerSteps B_t S_t‖ ≤ c_dir :=
        (norm_sub_le _ _).trans (add_le_add (Matrix.l2_opNorm_one_le :
          ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1)
          (norm_sketchMarginalOpOfTuple_le hBs (by norm_num) hZlo kaczmarzInnerSteps S_t))
      have hinv : ‖B_t⁻¹‖ ≤ 1 := by simpa using norm_inv_le_of_smul_one_le one_pos hBlo
      have hBinv : ‖B_t⁻¹.toEuclideanLin g_t‖ ≤ ‖g_t‖ :=
        (B_t⁻¹.l2_opNorm_mulVec g_t).trans
          ((mul_le_mul_of_nonneg_right hinv (norm_nonneg _)).trans_eq (one_mul _))
      exact (Matrix.l2_opNorm_mulVec ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        sketchMarginalOpOfTuple kaczmarzLaw kaczmarzInnerSteps B_t S_t)
        (B_t⁻¹.toEuclideanLin g_t)).trans (mul_le_mul h1K hBinv (norm_nonneg _) hc_dir_nn)
    rw [kaczmarzIterates_succ]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
    have hstep := mul_le_mul_of_nonneg_left
      (hdir_bd.trans (mul_le_mul_of_nonneg_left hg_bd hc_dir_nn))
      (abs_nonneg (stepSize C_φ φ k))
    dsimp [R_next]; linarith [hR_bd ω]

/-- Initial iterate integrability `Integrable (fun ω ↦ ‖x 0 ω - 0‖ ^ q) P` for every `q : ℝ`. -/
theorem integrable_kaczmarzIterates_zero_rpow (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (q : ℝ) :
    Integrable (fun ω ↦ ‖kaczmarzIterates C_φ φ x₀ 0 ω - 0‖ ^ q)
      (kaczmarzProbMeasure kaczmarzInnerSteps) := by
  simp only [kaczmarzIterates_zero]; exact integrable_const (‖x₀ - 0‖ ^ q)

/-- Natural-number power initial iterate integrability `Integrable (fun ω ↦ ‖x 0 ω - 0‖ ^ n) P`. -/
theorem integrable_kaczmarzIterates_zero_pow (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (n : ℕ) :
    Integrable (fun ω ↦ ‖kaczmarzIterates C_φ φ x₀ 0 ω - 0‖ ^ n)
      (kaczmarzProbMeasure kaczmarzInnerSteps) := by
  simp only [kaczmarzIterates_zero]; exact integrable_const (‖x₀ - 0‖ ^ n)

private lemma condExp_rpow_le_of_adapted_bound {t : ℕ} {C_φ φ q C₁ C₂ R_t : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {W : KaczmarzProbSpace kaczmarzInnerSteps → ℝ}
    (hq : 0 ≤ q) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hx_m : Measurable[kaczmarzFiltration kaczmarzInnerSteps t] (kaczmarzIterates C_φ φ x₀ t))
    (hR_bd : ∀ ω, ‖kaczmarzIterates C_φ φ x₀ t ω‖ ≤ R_t)
    (hW_m : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω)
    (hpt : ∀ ω, W ω ≤ C₁ * ‖kaczmarzIterates C_φ φ x₀ t ω - 0‖ ^ q + C₂) :
    Integrable W (kaczmarzProbMeasure kaczmarzInnerSteps) ∧
      (kaczmarzProbMeasure kaczmarzInnerSteps)[W | kaczmarzFiltration kaczmarzInnerSteps t]
        ≤ᵐ[kaczmarzProbMeasure kaczmarzInnerSteps]
        fun ω ↦ C₁ * ‖kaczmarzIterates C_φ φ x₀ t ω - 0‖ ^ q + C₂ := by
  let Z := fun ω ↦ C₁ * ‖kaczmarzIterates C_φ φ x₀ t ω - 0‖ ^ q + C₂
  have hx_sub : Measurable[kaczmarzFiltration kaczmarzInnerSteps t]
      (fun ω ↦ kaczmarzIterates C_φ φ x₀ t ω - 0) := by simpa only [sub_zero] using hx_m
  have hg_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ C₁ * ‖x‖ ^ q + C₂) :=
    (continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr hq)).add continuous_const
  have hZ_sm : StronglyMeasurable[kaczmarzFiltration kaczmarzInnerSteps t] Z :=
    (hg_cont.measurable.comp hx_sub).stronglyMeasurable
  have hZ_int : Integrable Z (kaczmarzProbMeasure kaczmarzInnerSteps) :=
    Integrable.of_bound (hZ_sm.mono ((kaczmarzFiltration kaczmarzInnerSteps).le t)
      ).aestronglyMeasurable (C₁ * R_t ^ q + C₂) (Eventually.of_forall fun ω ↦ by
      dsimp only [Z]; rw [sub_zero, Real.norm_of_nonneg (by positivity)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hR_bd ω) hq) hC₁) C₂)
  have hW_int : Integrable W (kaczmarzProbMeasure kaczmarzInnerSteps) :=
    hZ_int.mono' hW_m.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hW_nn ω)]; exact hpt ω)
  refine ⟨hW_int, (condExp_mono hW_int hZ_int (Eventually.of_forall hpt)).trans_eq ?_⟩
  exact Eventually.of_forall (congrFun
    (condExp_of_stronglyMeasurable ((kaczmarzFiltration kaczmarzInnerSteps).le t) hZ_sm hZ_int))

/-- Verification of Assumption 3.2 (`GradNoiseMomentBound`) for every `q_g ≥ 1`
(covering `q_g = 4`, `q_g = 3`, and `q_g = 2`). -/
theorem gradNoiseMomentBound_kaczmarz (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {q_g : ℝ} (hq_g : 1 ≤ q_g) :
    GradNoiseMomentBound (kaczmarzProbMeasure kaczmarzInnerSteps)
      (kaczmarzFiltration kaczmarzInnerSteps) kaczmarzPopObj 0
      (kaczmarzIterates C_φ φ x₀) (kaczmarzGradEst C_φ φ x₀) q_g
      (2 ^ (q_g - 1) * (3 / 2 : ℝ) ^ q_g) (2 ^ (q_g - 1) * (2 : ℝ) ^ q_g) := by
  have hmodel := isSampleRealizationModel_kaczmarz C_φ φ x₀
  set C₁ : ℝ := 2 ^ (q_g - 1) * (3 / 2 : ℝ) ^ q_g
  set C₂ : ℝ := 2 ^ (q_g - 1) * (2 : ℝ) ^ q_g
  refine ⟨hq_g, by positivity, by positivity, fun t ↦ ?_⟩
  obtain ⟨hx_m, R_t, _, hR_bd⟩ := adapted_and_bounded_kaczmarzIterates C_φ φ x₀ t
  obtain ⟨hξ_m, hξ_law, hξ_ind⟩ := kaczmarzSampleStream_props kaczmarzInnerSteps t
  have hg_m := hmodel.measurable_gradEst_at hx_m
  have hg_m0 := hg_m.mono ((kaczmarzFiltration kaczmarzInnerSteps).le (t + 1)) le_rfl
  have hg_int : Integrable (kaczmarzGradEst C_φ φ x₀ t)
      (kaczmarzProbMeasure kaczmarzInnerSteps) :=
    Integrable.of_bound hg_m0.aestronglyMeasurable (8 * R_t + 2) (Eventually.of_forall fun ω ↦ by
      rw [kaczmarzGradEst_def, gradient_kaczmarzSampleObj]
      set z := kaczmarzSampleStream kaczmarzInnerSteps t ω
      refine (norm_sub_le _ _).trans ?_
      rw [map_smul, LinearMap.smul_apply, norm_smul,
        Real.norm_of_nonneg (by linarith [(sampleScale_bounds z).1])]
      have hBu : ‖kaczmarzDesignMat.toEuclideanLin (kaczmarzIterates C_φ φ x₀ t ω)‖ ≤ 6 * R_t :=
        (kaczmarzDesignMat.l2_opNorm_mulVec _).trans
          (mul_le_mul norm_kaczmarzDesignMat_le (hR_bd ω) (norm_nonneg _) (by norm_num))
      have h1 := mul_le_mul (sampleScale_bounds z).2.1 hBu (norm_nonneg _) (by norm_num)
      linarith [norm_sampleNoiseVec_le_two z])
  have hpt : ∀ ω, ‖kaczmarzGradEst C_φ φ x₀ t ω -
      gradient kaczmarzPopObj (kaczmarzIterates C_φ φ x₀ t ω)‖ ^ q_g ≤
      C₁ * ‖kaczmarzIterates C_φ φ x₀ t ω - 0‖ ^ q_g + C₂ := fun ω ↦ by
    set u := kaczmarzIterates C_φ φ x₀ t ω; set z := kaczmarzSampleStream kaczmarzInnerSteps t ω
    have hnorm : ‖kaczmarzGradEst C_φ φ x₀ t ω - gradient kaczmarzPopObj u‖ ≤
        (3 / 2) * ‖u - 0‖ + 2 := by
      rw [show kaczmarzGradEst C_φ φ x₀ t ω - gradient kaczmarzPopObj u =
          (sampleScale z - 1) • kaczmarzDesignMat.toEuclideanLin u - sampleNoiseVec z by
        rw [kaczmarzGradEst_def, gradient_kaczmarzSampleObj, gradient_kaczmarzPopObj, map_smul,
          LinearMap.smul_apply, sub_smul, one_smul]; dsimp only [u, z]; abel_nf]
      rw [sub_zero]; refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_sampleNoiseVec_le_two z))
      rw [norm_smul, Real.norm_eq_abs, (sampleScale_bounds z).2.2]
      have hB : ‖kaczmarzDesignMat.toEuclideanLin u‖ ≤ 6 * ‖u‖ :=
        (kaczmarzDesignMat.l2_opNorm_mulVec u).trans
          (mul_le_mul_of_nonneg_right norm_kaczmarzDesignMat_le (norm_nonneg u))
      linarith
    have hc := (convexOn_rpow hq_g).2 (Set.mem_Ici.mpr (by positivity : 0 ≤ (3 / 2) * ‖u - 0‖))
      (Set.mem_Ici.mpr zero_le_two) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    rw [show (1 / 2 : ℝ) * ((3 / 2) * ‖u - 0‖) + (1 / 2) * 2 = ((3 / 2) * ‖u - 0‖ + 2) / 2 by
      ring, Real.div_rpow (by positivity) zero_le_two] at hc
    have hm := mul_le_mul_of_nonneg_left hc (Real.rpow_pos_of_pos zero_lt_two q_g).le
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos zero_lt_two q_g).ne'] at hm
    refine ((Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)).trans hm).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _), show (1 / 2 : ℝ) * ((3 / 2) ^ q_g *
        ‖u - 0‖ ^ q_g) + (1 / 2) * 2 ^ q_g = (2 : ℝ) ^ (-1 : ℝ) * ((3 / 2) ^ q_g * ‖u - 0‖ ^ q_g +
        2 ^ q_g) by rw [Real.rpow_neg_one]; ring,
      ← mul_assoc, ← Real.rpow_add zero_lt_two, sub_eq_add_neg]; dsimp [C₁, C₂]; ring_nf
  obtain ⟨hdiff_int, hce_mom⟩ := condExp_rpow_le_of_adapted_bound (by linarith) (by positivity)
    (by positivity) hx_m hR_bd
    ((hg_m0.sub (isStochasticObjective_kaczmarz.1.2.2.2.1.continuous_gradient.measurable.comp
      (hx_m.mono ((kaczmarzFiltration kaczmarzInnerSteps).le t) le_rfl))).norm.pow_const q_g)
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hpt
  have hg_eq : kaczmarzGradEst C_φ φ x₀ t = fun ω ↦
      gradient (fun u ↦ kaczmarzSampleObj u (kaczmarzSampleStream kaczmarzInnerSteps t ω))
        (kaczmarzIterates C_φ φ x₀ t ω) := funext (kaczmarzGradEst_def C_φ φ x₀ t)
  have hce := condExp_comp_indep_eq_integral ((kaczmarzFiltration kaczmarzInnerSteps).le t) hx_m
    (hξ_m.mono ((kaczmarzFiltration kaczmarzInnerSteps).le (t + 1)) le_rfl) hξ_ind
    measurable_uncurry_sampleGrad.stronglyMeasurable (hg_eq ▸ hg_int)
  refine ⟨hg_int, hg_m.stronglyMeasurable, hdiff_int, ?_, hce_mom⟩
  filter_upwards [hce] with ω hω
  rw [hg_eq, hω, hξ_law, ← (integral_sampleGrad_eq_popGrad _).2]

/-- Verification of Assumption 3.3 (`HessNoiseMomentBound`) for every `q_H ≥ 1`
(covering `q_H = 4` and `q_H = 2`). -/
theorem hessNoiseMomentBound_kaczmarz (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {q_H : ℝ} (hq_H : 1 ≤ q_H) :
    HessNoiseMomentBound (kaczmarzProbMeasure kaczmarzInnerSteps)
      (kaczmarzFiltration kaczmarzInnerSteps) kaczmarzPopHess 0
      (kaczmarzIterates C_φ φ x₀) (kaczmarzHessEst C_φ φ x₀) q_H 1 ((2 : ℝ) ^ q_H) := by
  have hmodel := isSampleRealizationModel_kaczmarz C_φ φ x₀
  refine ⟨hq_H, one_pos, by positivity, fun t ↦ ?_⟩
  obtain ⟨hx_m, R_t, _, hR_bd⟩ := adapted_and_bounded_kaczmarzIterates C_φ φ x₀ t
  obtain ⟨hξ_m, hξ_law, hξ_ind⟩ := kaczmarzSampleStream_props kaczmarzInnerSteps t
  have hH_m := hmodel.measurable_hessianEst_at hx_m
  have hH_m0 := hH_m.mono ((kaczmarzFiltration kaczmarzInnerSteps).le (t + 1)) le_rfl
  have hH_int : Integrable (kaczmarzHessEst C_φ φ x₀ t)
      (kaczmarzProbMeasure kaczmarzInnerSteps) :=
    Integrable.of_bound hH_m0.aestronglyMeasurable 8 (Eventually.of_forall fun ω ↦ by
      rw [kaczmarzHessEst_def, kaczmarzSampleHess_def, norm_smul,
        Real.norm_of_nonneg (by linarith [(sampleScale_bounds (kaczmarzSampleStream _ t ω)).1])]
      nlinarith [(sampleScale_bounds (kaczmarzSampleStream kaczmarzInnerSteps t ω)).2.1,
        norm_kaczmarzDesignMat_le, norm_nonneg kaczmarzDesignMat])
  have hpt : ∀ ω, ‖kaczmarzHessEst C_φ φ x₀ t ω -
      kaczmarzPopHess (kaczmarzIterates C_φ φ x₀ t ω)‖ ^ q_H ≤
      1 * ‖kaczmarzIterates C_φ φ x₀ t ω - 0‖ ^ q_H + (2 : ℝ) ^ q_H := fun ω ↦ by
    set z := kaczmarzSampleStream kaczmarzInnerSteps t ω
    have hle2 : ‖kaczmarzHessEst C_φ φ x₀ t ω -
        kaczmarzPopHess (kaczmarzIterates C_φ φ x₀ t ω)‖ ≤ 2 := by
      rw [kaczmarzHessEst_def, kaczmarzSampleHess_def, kaczmarzPopHess_def,
        show sampleScale z • kaczmarzDesignMat - kaczmarzDesignMat =
          (sampleScale z - 1) • kaczmarzDesignMat by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, (sampleScale_bounds z).2.2]
      linarith [norm_kaczmarzDesignMat_le]
    have hr := Real.rpow_le_rpow (norm_nonneg _) hle2 (by linarith : 0 ≤ q_H)
    linarith [Real.rpow_nonneg (norm_nonneg (kaczmarzIterates C_φ φ x₀ t ω - 0)) q_H]
  have hdiff_mat : Measurable (fun ω ↦
      kaczmarzHessEst C_φ φ x₀ t ω - kaczmarzPopHess (kaczmarzIterates C_φ φ x₀ t ω)) := by
    simp_rw [kaczmarzPopHess_def]
    exact Measurable.of_eval fun r ↦ Measurable.of_eval fun c ↦
      ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp hH_m0)).sub
        (measurable_const (a := kaczmarzDesignMat r c))
  obtain ⟨hdiff_int, hce_mom⟩ := condExp_rpow_le_of_adapted_bound (by linarith) zero_le_one
    (by positivity) hx_m hR_bd (hdiff_mat.norm.pow_const q_H)
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hpt
  have hH_eq : kaczmarzHessEst C_φ φ x₀ t = fun ω ↦
      kaczmarzSampleHess (kaczmarzIterates C_φ φ x₀ t ω)
        (kaczmarzSampleStream kaczmarzInnerSteps t ω) := funext (kaczmarzHessEst_def C_φ φ x₀ t)
  have hce := condExp_comp_indep_eq_integral ((kaczmarzFiltration kaczmarzInnerSteps).le t) hx_m
    (hξ_m.mono ((kaczmarzFiltration kaczmarzInnerSteps).le (t + 1)) le_rfl) hξ_ind
    measurable_uncurry_sampleHess.stronglyMeasurable (hH_eq ▸ hH_int)
  refine ⟨hH_int, hH_m.stronglyMeasurable, hdiff_int, ?_, hce_mom⟩
  filter_upwards [hce] with ω hω
  rw [hH_eq, hω, hξ_law, ← (integral_sampleHess_eq_popHess _).2]

/-- Verification of Assumption 3.4 (`SketchAssumption`) for every `q_S ≥ 0`
(covering `q_S = 2` and `q_S = 1`) with `(γ_S, Υ_S) = (1 / 5, 2)`. -/
theorem sketchAssumption_kaczmarz (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    {q_S : ℝ} (hq_S : 0 ≤ q_S) :
    SketchAssumption (kaczmarzProbMeasure kaczmarzInnerSteps)
      (kaczmarzFiltration kaczmarzInnerSteps) (kaczmarzGradEst C_φ φ x₀)
      (kaczmarzHessEst C_φ φ x₀) (kaczmarzHessAvg kaczmarzInnerSteps)
      (kaczmarzSketchStream kaczmarzInnerSteps) kaczmarzLaw (1 / 5) 2 q_S := by
  refine ⟨inferInstance, by norm_num, zero_lt_two, hq_S, integrable_kaczmarzLaw _, ?_, fun t ↦ ?_⟩
  · rw [integral_kaczmarzLaw]
    simp only [norm_kaczmarzAtom, norm_pinv_kaczmarzAtom, mul_one, Real.one_rpow, smul_eq_mul]
    norm_num
  · have hlaw : ∀ j : Fin kaczmarzInnerSteps, (kaczmarzProbMeasure kaczmarzInnerSteps).map
        (kaczmarzSketchStream kaczmarzInnerSteps t j) = kaczmarzLaw := fun j ↦ by
      rw [kaczmarzProbMeasure_def, kaczmarzSketchStream_eq]
      exact Measure.infinitePi_map_eval (μ := kaczmarzCoordLaw kaczmarzInnerSteps) (Sum.inr (t, j))
    have hS_m : ∀ j : Fin kaczmarzInnerSteps,
        Measurable[kaczmarzFiltration kaczmarzInnerSteps (t + 1)]
          (kaczmarzSketchStream kaczmarzInnerSteps t j) := fun j ↦ by
      rw [kaczmarzFiltration_apply, kaczmarzSketchStream_eq]
      exact @measurable_coord_of_mem kaczmarzInnerSteps _ (Sum.inr (t, j))
        (mem_kaczmarzHistFinset_inr.mpr (Nat.lt_succ_self t))
    have hiind : iIndepFun (kaczmarzSketchStream kaczmarzInnerSteps t)
        (kaczmarzProbMeasure kaczmarzInnerSteps) := by
      refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
        ((hS_m j).mono ((kaczmarzFiltration kaczmarzInnerSteps).le (t + 1))
          le_rfl).aemeasurable).mpr ?_
      have hinj : Function.Injective
          (fun j : Fin kaczmarzInnerSteps ↦ (Sum.inr (t, j) : KaczmarzIndex kaczmarzInnerSteps)) :=
        fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
      have _ : ∀ j : Fin kaczmarzInnerSteps,
          IsProbabilityMeasure (kaczmarzCoordLaw kaczmarzInnerSteps (Sum.inr (t, j))) :=
        fun _ ↦ isProbabilityMeasure_kaczmarzCoordLaw _ _
      rw [kaczmarzProbMeasure_def,
        show (fun ω (j : Fin kaczmarzInnerSteps) ↦
            kaczmarzSketchStream kaczmarzInnerSteps t j ω) =
          fun ω j ↦ ω (Sum.inr (t, j)) from
          funext fun ω ↦ funext fun j ↦ kaczmarzSketchStream_def _ _ j ω,
        Measure.map_infinitePi_infinitePi_of_inj hinj, Measure.infinitePi_eq_pi]
      congr 1; funext j; rw [← kaczmarzProbMeasure_def]; exact (hlaw j).symm
    let B := insert (Sum.inl t) (kaczmarzHistFinset kaczmarzInnerSteps t)
    have hx_B : Measurable[Filtration.piFinset B] (kaczmarzIterates C_φ φ x₀ t) :=
      (kaczmarzFiltration_apply kaczmarzInnerSteps t ▸
        (adapted_and_bounded_kaczmarzIterates C_φ φ x₀ t).1).mono
        (Filtration.piFinset.mono (Finset.subset_insert (Sum.inl t) _)) le_rfl
    have hξ_B : Measurable[Filtration.piFinset B] (kaczmarzSampleStream kaczmarzInnerSteps t) := by
      rw [kaczmarzSampleStream_eq]
      exact @measurable_coord_of_mem kaczmarzInnerSteps B (Sum.inl t) (Finset.mem_insert_self _ _)
    have hg_B : Measurable[Filtration.piFinset B] (kaczmarzGradEst C_φ φ x₀ t) :=
      funext (kaczmarzGradEst_def C_φ φ x₀ t) ▸
        measurable_uncurry_sampleGrad.comp (hx_B.prodMk hξ_B)
    have hH_B : Measurable[Filtration.piFinset B] (kaczmarzHessEst C_φ φ x₀ t) :=
      funext (kaczmarzHessEst_def C_φ φ x₀ t) ▸
        measurable_uncurry_sampleHess.comp (hx_B.prodMk hξ_B)
    refine ⟨hiind, hlaw, hS_m, indep_of_indep_of_le_right
      (kaczmarzSketchStream_indep_half kaczmarzInnerSteps t)
      (sup_le ?_ (measurable_iff_comap_le.mp (hg_B.prodMk hH_B))), Eventually.of_forall fun ω ↦ ?_⟩
    · rw [kaczmarzFiltration_apply]; exact Filtration.piFinset.mono (Finset.subset_insert _ _)
    · obtain ⟨hB_eq, hκ_lo, _⟩ := kaczmarzHessAvg_eq_smul_and_bounds kaczmarzInnerSteps t ω
      rw [hB_eq]; exact expectedSketchProj_smul_kaczmarzDesignMat_lo (by linarith)

private lemma loewner_lo_avgSgdCov_kaczmarz :
    (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      avgSgdCov kaczmarzSampleLaw kaczmarzPopHess kaczmarzSampleObj 0 := by
  have hint_id : (∫ z, Matrix.vecMulVec (gradient (fun u ↦ kaczmarzSampleObj u z) 0).ofLp
      (gradient (fun u ↦ kaczmarzSampleObj u z) 0).ofLp ∂kaczmarzSampleLaw) = 1 := by
    rw [integral_kaczmarzSampleLaw]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [gradient_kaczmarzSampleObj, sampleNoiseVec_def, rademacherSign_def] <;> norm_num
  have hΩ_eq : avgSgdCov kaczmarzSampleLaw kaczmarzPopHess kaczmarzSampleObj 0 =
      !![5 / 32, -3 / 32; -3 / 32, 5 / 32] := by
    rw [avgSgdCov_def, kaczmarzPopHess_def, hint_id, Matrix.mul_one, inv_kaczmarzDesignMat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hΩ_eq, Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp)) fun v ↦ ?_
  have hv : dotProduct v (!![5 / 32, -3 / 32; -3 / 32, 5 / 32] *ᵥ v) -
      (1 / 16) * dotProduct v v = (3 / 32) * (v 0 - v 1) ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hv]; positivity

private lemma loewner_lo_R_omega_R {R Ωs : Matrix (Fin 2) (Fin 2) ℝ} (hR_symm : R.IsSymm)
    (hR_half : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ R)
    (hΩ : (1 / 16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Ωs) :
    (1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ R * Ωs * R := by
  have hR_sq : (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ R * R := by
    rw [Matrix.le_iff]
    have halg : R * R - (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (R - (1 / 2 : ℝ) • 1) * (R - (1 / 2 : ℝ) • 1)ᴴ + (R - (1 / 2 : ℝ) • 1) := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, hR_symm.eq, transpose_smul,
        transpose_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [halg]; exact (posSemidef_self_mul_conjTranspose _).add (Matrix.le_iff.mp hR_half)
  have h1 : (1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (1 / 16 : ℝ) • (R * R) := by
    rw [Matrix.le_iff, show (1 / 16 : ℝ) • (R * R) - (1 / 64 : ℝ) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 / 16 : ℝ) • (R * R - (1 / 4 : ℝ) • 1) by
      ext i j; simp; ring]
    exact (Matrix.le_iff.mp hR_sq).smul (by norm_num)
  have h2 : (1 / 16 : ℝ) • (R * R) ≤ R * Ωs * R := by
    rw [Matrix.le_iff, show R * Ωs * R - (1 / 16 : ℝ) • (R * R) =
        R * (Ωs - (1 / 16 : ℝ) • 1) * Rᴴ by
      rw [conjTranspose_eq_transpose_of_trivial, hR_symm.eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring]
    exact (Matrix.le_iff.mp hΩ).mul_mul_conjTranspose_same R
  exact h1.trans h2

private lemma posSemidef_integral_sandwich_kaczmarz {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → Matrix (Fin 2) (Fin 2) ℝ} (hInt : Integrable A μ)
    (hpsd : ∀ x, (A x).PosSemidef) : (∫ x, A x ∂μ).PosSemidef := by
  let evalCLM (p q : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsymm : (∫ x, A x ∂μ).IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, show (∫ x, A x ∂μ) j i = evalCLM j i (∫ x, A x ∂μ) from rfl,
      show (∫ x, A x ∂μ) i j = evalCLM i j (∫ x, A x ∂μ) from rfl,
      ← (evalCLM j i).integral_comp_comm hInt, ← (evalCLM i j).integral_comp_comm hInt]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      congrFun (congrFun (hpsd x).isHermitian.isSymm.eq i) j)
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  let qCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ (M *ᵥ v)
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  change 0 ≤ qCLM (∫ x, A x ∂μ); rw [← qCLM.integral_comp_comm hInt]
  exact integral_nonneg fun x ↦ (hpsd x).dotProduct_mulVec_nonneg v

private lemma posSemidef_centered_sandwich {τ : ℕ} {μ_S : Measure (Matrix (Fin 2) (Fin 1) ℝ)}
    [IsProbabilityMeasure μ_S] {B Ks Ωs : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsSymm)
    (hZ : (1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ expectedSketchProj μ_S B id)
    (hΩ_psd : Ωs.PosSemidef)
    (hKs_bd : ‖Ks‖ ≤ 1 + Real.sqrt 2 * (2 + 1 / Real.sqrt (1 / 5 : ℝ)) ^ τ) :
    (∫ S_t, (sketchMarginalOpOfTuple μ_S τ B S_t - Ks) * Ωs *
      (sketchMarginalOpOfTuple μ_S τ B S_t - Ks)ᵀ
      ∂(Measure.pi fun _ : Fin τ ↦ μ_S)).PosSemidef := by
  have hK_m : Measurable (fun S_t : Fin τ → Matrix (Fin 2) (Fin 1) ℝ ↦
      sketchMarginalOpOfTuple μ_S τ B S_t) :=
    @measurable_comp_fun_local _ _ _ _ _ _ _ (fun S_t ↦ (B, S_t))
      (measurable_sketchMarginalOpOfTuple μ_S τ) (measurable_const.prodMk measurable_id)
  have hD_m : Measurable (fun S_t ↦ sketchMarginalOpOfTuple μ_S τ B S_t - Ks) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hK_m)).sub
        (measurable_const (a := Ks i j))
  have hint_m : Measurable (fun S_t ↦ (sketchMarginalOpOfTuple μ_S τ B S_t - Ks) * Ωs *
      (sketchMarginalOpOfTuple μ_S τ B S_t - Ks)ᵀ) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦
      Finset.measurable_sum Finset.univ fun m _ ↦ (Finset.measurable_sum Finset.univ fun l _ ↦
        ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hD_m)).mul
          (measurable_const (a := Ωs l m))).mul
        ((measurable_pi_apply m).comp ((measurable_pi_apply k).comp hD_m))
  set C_bd : ℝ := 2 * (1 + Real.sqrt 2 * (2 + 1 / Real.sqrt (1 / 5 : ℝ)) ^ τ)
  have hint_cent : Integrable (fun S_t ↦ (sketchMarginalOpOfTuple μ_S τ B S_t - Ks) * Ωs *
      (sketchMarginalOpOfTuple μ_S τ B S_t - Ks)ᵀ) (Measure.pi fun _ : Fin τ ↦ μ_S) :=
    Integrable.of_bound hint_m.aestronglyMeasurable (C_bd * ‖Ωs‖ * C_bd)
      (Eventually.of_forall fun S_t ↦ by
        have hd : ‖sketchMarginalOpOfTuple μ_S τ B S_t - Ks‖ ≤ C_bd := by
          have h1 := norm_sketchMarginalOpOfTuple_le hB (by norm_num) hZ τ S_t
          exact (norm_sub_le _ _).trans (by dsimp [C_bd]; linarith)
        have htr : ‖(sketchMarginalOpOfTuple μ_S τ B S_t - Ks)ᵀ‖ ≤ C_bd := by
          simpa [conjTranspose_eq_transpose_of_trivial] using
            (Matrix.l2_opNorm_conjTranspose _).le.trans hd
        exact ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul hd le_rfl (norm_nonneg _) (by dsimp [C_bd]; positivity))) htr
          (norm_nonneg _) (by dsimp [C_bd]; positivity))).trans_eq (by ring))
  refine posSemidef_integral_sandwich_kaczmarz hint_cent fun S_t ↦ ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using hΩ_psd.mul_mul_conjTranspose_same _

private lemma norm_sketchExpectedMarginalOp_kaczmarz_le :
    ‖sketchExpectedMarginalOp kaczmarzLaw kaczmarzInnerSteps kaczmarzDesignMat‖ ≤
      (1 : ℝ) / (2 * 6) := by
  refine norm_sketchExpectedMarginalOp_le_of_tau_cond isSymm_kaczmarzDesignMat (by norm_num)
    one_pos (by norm_num) expectedSketchProj_kaczmarzDesignMat_lo two_le_kaczmarzInnerSteps ?_
  rw [sketchParamMu_kaczmarzDesignMat, sketchParamNu_kaczmarzDesignMat]
  exact kaczmarz_tau_contraction_arith

private lemma loewner_lo_sketchedNoiseCov_kaczmarz :
    (1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      sketchedNoiseCov kaczmarzSampleLaw kaczmarzLaw kaczmarzInnerSteps
        kaczmarzPopHess kaczmarzSampleObj 0 := by
  obtain ⟨hR_symm, hlam_gt, _, hR_lo, _⟩ := resOp_bounds_of_norm_le isSymm_kaczmarzDesignMat
    one_pos (by norm_num) kaczmarzInnerSteps norm_sketchExpectedMarginalOp_kaczmarz_le
  have hPop_symm : (kaczmarzPopHess 0).IsSymm := kaczmarzPopHess_def 0 ▸ isSymm_kaczmarzDesignMat
  have hZ0 : (1 / 5 : ℝ) • 1 ≤ expectedSketchProj kaczmarzLaw (kaczmarzPopHess 0) id :=
    kaczmarzPopHess_def 0 ▸ expectedSketchProj_kaczmarzDesignMat_lo
  rw [sketchedNoiseCov_eq_add_centered hPop_symm (by norm_num : (0 : ℝ) < 1 / 5) hZ0,
    kaczmarzPopHess_def]
  set Ks := sketchExpectedMarginalOp kaczmarzLaw kaczmarzInnerSteps kaczmarzDesignMat
  set Ωs := avgSgdCov kaczmarzSampleLaw kaczmarzPopHess kaczmarzSampleObj 0
  have hR_half : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 1 - Ks :=
    le_trans (by rw [Matrix.le_iff, ← sub_smul]; exact PosSemidef.one.smul (by linarith)) hR_lo
  have hRΩR : (1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ (1 - Ks) * Ωs * (1 - Ks) :=
    loewner_lo_R_omega_R hR_symm hR_half loewner_lo_avgSgdCov_kaczmarz
  refine hRΩR.trans ?_; rw [Matrix.le_iff, add_sub_cancel_left]
  exact posSemidef_centered_sandwich isSymm_kaczmarzDesignMat
    expectedSketchProj_kaczmarzDesignMat_lo
    (posDef_of_smul_one_le (by norm_num) loewner_lo_avgSgdCov_kaczmarz).posSemidef
    ((norm_sketchExpectedMarginalOp_le isSymm_kaczmarzDesignMat (by norm_num)
      expectedSketchProj_kaczmarzDesignMat_lo kaczmarzInnerSteps).trans
      (le_add_of_nonneg_left zero_le_one))

/-- **Strict positive definiteness of $\Sigma^\star$** whenever `0 < C_φ` and the harmonic
threshold holds when `φ = 1`. -/
theorem posDef_newtonAsymptoticCov_kaczmarz {C_φ φ : ℝ} (hCφ : 0 < C_φ)
    (hC_harm : φ = 1 →
      1 / (2 * limitingResidualMinEig kaczmarzLaw kaczmarzInnerSteps kaczmarzDesignMat) < C_φ) :
    (newtonAsymptoticCov kaczmarzSampleLaw kaczmarzLaw kaczmarzInnerSteps
      kaczmarzPopHess kaczmarzSampleObj 0 C_φ φ).PosDef := by
  obtain ⟨_, hlam_gt, _, hR_lo, hR_hi⟩ := resOp_bounds_of_norm_le isSymm_kaczmarzDesignMat
    one_pos (by norm_num) kaczmarzInnerSteps norm_sketchExpectedMarginalOp_kaczmarz_le
  set R := (1 : Matrix (Fin 2) (Fin 2) ℝ) -
    sketchExpectedMarginalOp kaczmarzLaw kaczmarzInnerSteps kaczmarzDesignMat
  set S := R - lyapunovZeta C_φ φ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  set Γs := sketchedNoiseCov kaczmarzSampleLaw kaczmarzLaw kaczmarzInnerSteps
    kaczmarzPopHess kaczmarzSampleObj 0
  have hS_pd : S.PosDef := posDef_resOp_sub_lyapunovZeta hCφ (by linarith) hR_lo hC_harm
  have hS_le : S ≤ (3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    le_trans (Matrix.le_iff.mpr <| by
      rw [show R - S = lyapunovZeta C_φ φ • 1 from by dsimp [S]; abel]
      exact PosSemidef.one.smul (lyapunovZeta_nonneg hCφ.le)) hR_hi
  have hΓ_sub_psd : (Γs - (1 / 96 : ℝ) • S).PosSemidef := by
    rw [← Matrix.le_iff]; refine (Matrix.le_iff.mpr ?_).trans loewner_lo_sketchedNoiseCov_kaczmarz
    rw [show (1 / 64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 96 : ℝ) • S =
        (1 / 96 : ℝ) • ((3 / 2 : ℝ) • 1 - S) by ext i j; simp; ring]
    exact (Matrix.le_iff.mp hS_le).smul (by norm_num)
  have hsolve_eq : Matrix.lyapunovSolve S Γs - (1 / 192 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.lyapunovSolve S (Γs - (1 / 96 : ℝ) • S) := by
    refine (hS_pd.lyapunovSolve_eq_of_eq ?_).symm
    have hEq := hS_pd.mul_lyapunovSolve_add Γs; ext i j
    have hij := congrFun (congrFun hEq i) j
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith
  refine posDef_of_smul_one_le (by norm_num : (0 : ℝ) < 1 / 192) ?_
  rw [newtonAsymptoticCov_def, lyapunovCov_def, kaczmarzPopHess_def, Matrix.le_iff, hsolve_eq]
  exact posSemidef_lyapunovSolve hS_pd hΓ_sub_psd

/-- Quadratic-form positivity `0 < w.ofLp ⬝ᵥ (Σ⋆ *ᵥ w.ofLp)` for every nonzero `w ≠ 0`. -/
theorem dotProduct_newtonAsymptoticCov_kaczmarz_pos {C_φ φ : ℝ} (hCφ : 0 < C_φ)
    (hC_harm : φ = 1 →
      1 / (2 * limitingResidualMinEig kaczmarzLaw kaczmarzInnerSteps kaczmarzDesignMat) < C_φ)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    0 < dotProduct w.ofLp
      (newtonAsymptoticCov kaczmarzSampleLaw kaczmarzLaw kaczmarzInnerSteps
        kaczmarzPopHess kaczmarzSampleObj 0 C_φ φ *ᵥ w.ofLp) := by
  have hw' : w.ofLp ≠ 0 := fun h0 ↦ hw (WithLp.ofLp_injective 2 h0)
  simpa only [star_trivial] using
    (posDef_newtonAsymptoticCov_kaczmarz hCφ hC_harm).dotProduct_mulVec_pos hw'

/-- **Master joint non-vacuity and model verification theorem**:
all standing and specialized assumptions of Theorems 3.8, 4.3, 4.6, Lemmas 4.1, 4.2, 4.5, and
online confidence-interval inference hold jointly on `kaczmarzIterates`, with strict Nesterov
acceleration $\gamma^\star = \sqrt{5/2} > 1$, non-zero random gradient and Hessian noise, and
strictly positive definite asymptotic covariance $\Sigma^\star \succ 0$. -/
theorem kaczmarzRegressionModel_joint_assumptions {C_φ φ : ℝ} (hCφ : 0 < C_φ)
    (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hC_harm : φ = 1 →
      1 / (2 * limitingResidualMinEig kaczmarzLaw kaczmarzInnerSteps kaczmarzDesignMat) < C_φ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (kaczmarzProbMeasure kaczmarzInnerSteps) ∧
      sketchParamGamma kaczmarzLaw kaczmarzDesignMat = Real.sqrt (5 / 2) ∧
      1 < sketchParamGamma kaczmarzLaw kaczmarzDesignMat ∧
      (∃ z, gradient (fun u ↦ kaczmarzSampleObj u z) 0 ≠ 0) ∧
      (∃ z, kaczmarzSampleHess 0 z ≠ kaczmarzPopHess 0) ∧
      IsSampleRealizationModel (kaczmarzProbMeasure kaczmarzInnerSteps)
        (kaczmarzFiltration kaczmarzInnerSteps) kaczmarzSampleLaw kaczmarzPopObj kaczmarzPopHess
        kaczmarzSampleObj kaczmarzSampleHess 1 6 0
        (kaczmarzSampleStream kaczmarzInnerSteps) (kaczmarzIterates C_φ φ x₀)
        (kaczmarzGradEst C_φ φ x₀) (kaczmarzHessEst C_φ φ x₀)
        (kaczmarzSketchStream kaczmarzInnerSteps) ∧
      IsOnlineNewtonTrajectory (kaczmarzFiltration kaczmarzInnerSteps) kaczmarzLaw
        kaczmarzDesignMat (stepSize C_φ φ) (kaczmarzIterates C_φ φ x₀) (kaczmarzGradEst C_φ φ x₀)
        (kaczmarzHessEst C_φ φ x₀) (kaczmarzHessAvg kaczmarzInnerSteps)
        (kaczmarzSketchStream kaczmarzInnerSteps) ∧
      (∃ C_g1 C_g2, GradNoiseMomentBound (kaczmarzProbMeasure kaczmarzInnerSteps)
        (kaczmarzFiltration kaczmarzInnerSteps) kaczmarzPopObj 0
        (kaczmarzIterates C_φ φ x₀) (kaczmarzGradEst C_φ φ x₀) 4 C_g1 C_g2) ∧
      (∃ C_g1 C_g2, GradNoiseMomentBound (kaczmarzProbMeasure kaczmarzInnerSteps)
        (kaczmarzFiltration kaczmarzInnerSteps) kaczmarzPopObj 0
        (kaczmarzIterates C_φ φ x₀) (kaczmarzGradEst C_φ φ x₀) 3 C_g1 C_g2) ∧
      (∃ C_H1 C_H2, HessNoiseMomentBound (kaczmarzProbMeasure kaczmarzInnerSteps)
        (kaczmarzFiltration kaczmarzInnerSteps) kaczmarzPopHess 0
        (kaczmarzIterates C_φ φ x₀) (kaczmarzHessEst C_φ φ x₀) 4 C_H1 C_H2) ∧
      (∃ C_H1 C_H2, HessNoiseMomentBound (kaczmarzProbMeasure kaczmarzInnerSteps)
        (kaczmarzFiltration kaczmarzInnerSteps) kaczmarzPopHess 0
        (kaczmarzIterates C_φ φ x₀) (kaczmarzHessEst C_φ φ x₀) 2 C_H1 C_H2) ∧
      SketchAssumption (kaczmarzProbMeasure kaczmarzInnerSteps)
        (kaczmarzFiltration kaczmarzInnerSteps) (kaczmarzGradEst C_φ φ x₀)
        (kaczmarzHessEst C_φ φ x₀) (kaczmarzHessAvg kaczmarzInnerSteps)
        (kaczmarzSketchStream kaczmarzInnerSteps) kaczmarzLaw (1 / 5) 2 2 ∧
      SketchAssumption (kaczmarzProbMeasure kaczmarzInnerSteps)
        (kaczmarzFiltration kaczmarzInnerSteps) (kaczmarzGradEst C_φ φ x₀)
        (kaczmarzHessEst C_φ φ x₀) (kaczmarzHessAvg kaczmarzInnerSteps)
        (kaczmarzSketchStream kaczmarzInnerSteps) kaczmarzLaw (1 / 5) 2 1 ∧
      (1 / 5 : ℝ) • 1 ≤ expectedSketchProj kaczmarzLaw (kaczmarzPopHess 0) id ∧
      (∀ t, ∀ᵐ ω ∂(kaczmarzProbMeasure kaczmarzInnerSteps),
        (kaczmarzInnerSteps : ℝ) *
          (1 - Real.sqrt (sketchParamMu kaczmarzLaw (kaczmarzHessAvg kaczmarzInnerSteps t ω) /
            sketchParamNu kaczmarzLaw (kaczmarzHessAvg kaczmarzInnerSteps t ω))) ^
            (kaczmarzInnerSteps - 2) ≤ (1 : ℝ) / (4 * 6)) ∧
      (∀ q : ℝ, Integrable (fun ω ↦ ‖kaczmarzIterates C_φ φ x₀ 0 ω - 0‖ ^ q)
        (kaczmarzProbMeasure kaczmarzInnerSteps)) ∧
      (newtonAsymptoticCov kaczmarzSampleLaw kaczmarzLaw kaczmarzInnerSteps
        kaczmarzPopHess kaczmarzSampleObj 0 C_φ φ).PosDef ∧
      (∀ᵐ ω ∂(kaczmarzProbMeasure kaczmarzInnerSteps),
        Tendsto (fun t ↦ kaczmarzIterates C_φ φ x₀ t ω) atTop (𝓝 0)) := by
  have hmodel := isSampleRealizationModel_kaczmarz C_φ φ x₀
  have htraj := isOnlineNewtonTrajectory_kaczmarz C_φ φ x₀
  have hsketch1 := sketchAssumption_kaczmarz C_φ φ x₀ (q_S := 1) zero_le_one
  have hH_meas : ∀ t, Measurable[kaczmarzFiltration kaczmarzInnerSteps (t + 1)]
      (kaczmarzHessEst C_φ φ x₀ t) :=
    fun t ↦ hmodel.measurable_hessianEst_at (adapted_and_bounded_kaczmarzIterates C_φ φ x₀ t).1
  have hae := (tendsto_iterate_ae_of_onlineNewton isStochasticObjective_kaczmarz.1
    gradient_kaczmarzPopObj_zero (gradNoiseMomentBound_kaczmarz C_φ φ x₀ (q_g := 2) one_le_two)
    hsketch1 htraj isSymm_kaczmarzDesignMat kaczmarzDesignMat_loewner_bounds hH_meas
    hmodel.hessianEst_bounds hCφ hφ1 hφ2
    (by simp only [kaczmarzIterates_zero]
        exact integrable_const (kaczmarzPopObj x₀ - kaczmarzPopObj 0))
    two_le_kaczmarzInnerSteps kaczmarz_tau_cond_ae).2
  exact ⟨inferInstance, sketchParamGamma_kaczmarzDesignMat,
    one_lt_sketchParamGamma_kaczmarzDesignMat, exists_kaczmarz_grad_noise_ne_zero,
    exists_kaczmarz_hess_noise_ne_zero, hmodel, htraj,
    ⟨_, _, gradNoiseMomentBound_kaczmarz C_φ φ x₀ (by norm_num)⟩,
    ⟨_, _, gradNoiseMomentBound_kaczmarz C_φ φ x₀ (by norm_num)⟩,
    ⟨_, _, hessNoiseMomentBound_kaczmarz C_φ φ x₀ (by norm_num)⟩,
    ⟨_, _, hessNoiseMomentBound_kaczmarz C_φ φ x₀ (by norm_num)⟩,
    sketchAssumption_kaczmarz C_φ φ x₀ zero_le_two, hsketch1,
    (kaczmarzPopHess_def 0 ▸ expectedSketchProj_kaczmarzDesignMat_lo), kaczmarz_tau_cond_ae,
    integrable_kaczmarzIterates_zero_rpow C_φ φ x₀,
    posDef_newtonAsymptoticCov_kaczmarz hCφ hC_harm, hae⟩

/-- **Unconditional concrete instantiation (`appendix.tex:2000`, $\varphi_t = 1/(t+1)^{0.501}$)**:
at `C_φ = 1`, `φ = 501 / 1000`, and `x₀ = WithLp.toLp 2 ![1, -1]`, strict positive definiteness
$\Sigma^\star \succ 0$, almost-sure convergence $x_t \to 0$, and the Lemma 4.5 fourth-moment rate
$O(\varphi_t^2)$ hold simultaneously without external hypotheses. -/
theorem kaczmarzRegressionModel_concrete_witness :
    let C_φ : ℝ := 1
    let φ : ℝ := 501 / 1000
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    (newtonAsymptoticCov kaczmarzSampleLaw kaczmarzLaw kaczmarzInnerSteps
      kaczmarzPopHess kaczmarzSampleObj 0 C_φ φ).PosDef ∧
      (∀ᵐ ω ∂(kaczmarzProbMeasure kaczmarzInnerSteps),
        Tendsto (fun t ↦ kaczmarzIterates C_φ φ x₀ t ω) atTop (𝓝 0)) ∧
      ∃ M > 0, ∀ t : ℕ,
        max (∫ ω, ‖kaczmarzIterates C_φ φ x₀ t ω - 0‖ ^ 4
            ∂(kaczmarzProbMeasure kaczmarzInnerSteps))
          (∫ ω, ‖kaczmarzHessAvg kaczmarzInnerSteps t ω - kaczmarzPopHess 0‖ ^ 4
            ∂(kaczmarzProbMeasure kaczmarzInnerSteps)) ≤
          M * (stepSize C_φ φ t) ^ 2 := by
  intro C_φ φ x₀
  have hjoint := kaczmarzRegressionModel_joint_assumptions (C_φ := C_φ) (φ := φ) one_pos
    (by norm_num) (by norm_num) (fun h ↦ by norm_num at h) x₀
  have hmodel := isSampleRealizationModel_kaczmarz C_φ φ x₀
  exact ⟨hjoint.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hjoint.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    lemma_fourth_moment_rates isStochasticObjective_kaczmarz.1 gradient_kaczmarzPopObj_zero
      (gradNoiseMomentBound_kaczmarz C_φ φ x₀ (q_g := 4) (by norm_num))
      (hessNoiseMomentBound_kaczmarz C_φ φ x₀ (q_H := 4) (by norm_num))
      (sketchAssumption_kaczmarz C_φ φ x₀ (q_S := 2) zero_le_two)
      (isOnlineNewtonTrajectory_kaczmarz C_φ φ x₀) kaczmarzDesignMat_loewner_bounds
      (fun t ω ↦ (hmodel.hessianEst_bounds t ω).2) one_pos (by norm_num) (by norm_num)
      (integrable_kaczmarzIterates_zero_pow C_φ φ x₀ 4) two_le_kaczmarzInnerSteps
      kaczmarz_tau_cond_ae⟩

end JointAssumptionsAndCovariance

end Papers.arxiv_2604_23436
