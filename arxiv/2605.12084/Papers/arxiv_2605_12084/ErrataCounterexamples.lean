module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youwei Yu, Jionghao Wang, Zhengming Yu,
   Wenping Wang, Lantao Liu, "Learning What Matters: Adaptive Information-Theoretic Objectives
   for Robot Exploration", arXiv:2605.12084 (v1), https://arxiv.org/abs/2605.12084v1, DOI:
   https://doi.org/10.15607/RSS.2026.XXII.137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2605_12084.PoincareSubspace
public import Papers.arxiv_2605_12084.QuasiOptimality
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic

/-!
# Genuine-Carrier Counterexamples for Unamended Statement Discrepancies
Non-degenerate counterexamples under standard Lean axioms (`README.md#formalization-notes`)
for `arXiv:2605.12084v1`: Proposition 2 (Appendix E, `k = Finset.univ`) and Theorem 2
(Appendix F) without conditional Poincaré (`shearMap`, `shearDensity`, `oddStep`, `cutoffStep`,
`counterexampleFunc`).
-/

public section
noncomputable section
namespace Papers.arxiv_2605_12084

open Filter InnerProductSpace MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ContDiff ENNReal Matrix

/-! ### Counterexample to Unamended Agnostic Suboptimality When `k = Finset.univ` -/

/-- When $\mathbf{k} = \mathrm{Finset.univ}$, `agnosticObjective` equals `boedObjective`. -/
theorem agnosticObjective_univ_eq_boedObjective {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) :
    agnosticObjective F Finset.univ = boedObjective F := by
  rw [agnosticObjective_univ, boedObjective_eq_trace]

/-- For $\mathbf{k} = \mathrm{Finset.univ}$, every maximizer of `agnosticObjective` achieves
$1 \cdot \mathrm{tr}(\mathcal{F}^{\pi^\star})$ across any policy class. -/
theorem agnostic_univ_quasi_optimal {Pol : Type*} {m : ℕ} (polSet : Set Pol)
    (F : Pol → Matrix (Fin m) (Fin m) ℝ) {π_hat π_star : Pol}
    (h_hat : π_hat ∈ polSet ∧
      ∀ π ∈ polSet, agnosticObjective (F π) Finset.univ ≤ agnosticObjective (F π_hat) Finset.univ)
    (h_star : π_star ∈ polSet) :
    1 * (F π_star).trace ≤ (F π_hat).trace ∧ boedObjective (F π_star) ≤ boedObjective (F π_hat) :=
  let hle := h_hat.2 π_star h_star
  ⟨by rw [agnosticObjective_univ, agnosticObjective_univ] at hle; linarith,
   by simpa only [agnosticObjective_univ, boedObjective_eq_trace] using hle⟩

/-- Trajectory-FIM specialization of `agnostic_univ_quasi_optimal` on any `HiddenParamMDP`. -/
theorem HiddenParamMDP.agnostic_univ_quasi_optimal_trajFIM {d_s d_a m : ℕ}
    (M : HiddenParamMDP d_s d_a m) (t : ℕ) (φ : ParamSpace m)
    (polSet : Set (StochasticPolicy d_s d_a)) {π_hat π_star : StochasticPolicy d_s d_a}
    (h_hat : π_hat ∈ polSet ∧ ∀ π ∈ polSet, agnosticObjective (M.trajFIM t π φ) Finset.univ ≤
      agnosticObjective (M.trajFIM t π_hat φ) Finset.univ)
    (h_star : π_star ∈ polSet) :
    1 * (M.trajFIM t π_star φ).trace ≤ (M.trajFIM t π_hat φ).trace :=
  (agnostic_univ_quasi_optimal polSet (fun π ↦ M.trajFIM t π φ) h_hat h_star).1

/-- Disproof of unamended Proposition 2 (Appendix E) at $m = 2$,
$\mathbf{k} = \mathrm{Finset.univ}$: $\rho = 1$ holds universally (including `trajFIM`), no
two-policy PSD/positive-trace instance has ratio $< \rho \in (0, 1)$, and a `HiddenParamMDP 2 1 2`
witnesses distinct FIM traces. -/
theorem counterexample_prop_naive_not_quasiopt_univ.{u} :
    let k : Finset (Fin 2) := Finset.univ
    k.Nonempty ∧
    (∃ ρ : ℝ, 0 < ρ ∧
      (∀ (Pol : Type u) (polSet : Set Pol) (F : Pol → Matrix (Fin 2) (Fin 2) ℝ) (π_hat π_s : Pol),
        π_hat ∈ polSet →
        (∀ π ∈ polSet, agnosticObjective (F π) k ≤ agnosticObjective (F π_hat) k) →
        π_s ∈ polSet → ρ * (F π_s).trace ≤ (F π_hat).trace) ∧
      (∀ (d_s d_a : ℕ) (M : HiddenParamMDP d_s d_a 2) (t : ℕ) (φ : ParamSpace 2)
          (polSet : Set (StochasticPolicy d_s d_a)) (π_hat π_s : StochasticPolicy d_s d_a),
        π_hat ∈ polSet → (∀ π ∈ polSet,
          agnosticObjective (M.trajFIM t π φ) k ≤ agnosticObjective (M.trajFIM t π_hat φ) k) →
        π_s ∈ polSet → ρ * (M.trajFIM t π_s φ).trace ≤ (M.trajFIM t π_hat φ).trace)) ∧
    (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ¬ ∃ (F : Bool → Matrix (Fin 2) (Fin 2) ℝ) (b_hat : Bool),
      (∀ b : Bool, (F b).PosSemidef) ∧
      (∀ b : Bool, agnosticObjective (F b) k ≤ agnosticObjective (F b_hat) k) ∧
      (F b_hat).trace < ρ * max (F true).trace (F false).trace) ∧
    (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ¬ ∃ (F : Bool → Matrix (Fin 2) (Fin 2) ℝ) (b_hat : Bool),
      0 < (F b_hat).trace ∧
      (∀ b : Bool, agnosticObjective (F b) k ≤ agnosticObjective (F b_hat) k) ∧
      (F b_hat).trace / max (F true).trace (F false).trace < ρ) ∧
    (∃ (M : HiddenParamMDP 2 1 2) (φ : ParamSpace 2) (polSet : Set (StochasticPolicy 2 1))
        (π_sub π_opt : StochasticPolicy 2 1),
      φ ∈ M.paramSet ∧ π_sub ∈ polSet ∧ π_opt ∈ polSet ∧ π_sub ≠ π_opt ∧
      (∀ π ∈ polSet, IsProbabilityMeasure (M.trajMeasure 1 π φ)) ∧
      (M.trajFIM 1 π_sub φ).trace < (M.trajFIM 1 π_opt φ).trace ∧
      (∀ π ∈ polSet, agnosticObjective (M.trajFIM 1 π φ) k ≤
        agnosticObjective (M.trajFIM 1 π_opt φ) k) ∧
      1 * (M.trajFIM 1 π_sub φ).trace ≤ (M.trajFIM 1 π_opt φ).trace) := by
  refine ⟨Finset.univ_nonempty, ⟨1, zero_lt_one,
    fun Pol polSet F π_hat π_s hm hx hs ↦ (agnostic_univ_quasi_optimal polSet F ⟨hm, hx⟩ hs).1,
    fun d_s d_a M t φ polSet π_hat π_s hm hx hs ↦
      M.agnostic_univ_quasi_optimal_trajFIM t φ polSet ⟨hm, hx⟩ hs⟩, ?_, ?_, ?_⟩
  · rintro ρ ⟨_, _⟩ ⟨F, b_hat, hpsd, hmax, hlt⟩
    have ht := hmax true; have hf := hmax false
    rw [agnosticObjective_univ, agnosticObjective_univ] at ht hf
    nlinarith [max_le ht hf, le_trans (hpsd true).trace_nonneg (le_max_left _ (F false).trace)]
  · rintro ρ ⟨_, _⟩ ⟨F, b_hat, hpos, hmax, hlt⟩
    have ht := hmax true; have hf := hmax false
    rw [agnosticObjective_univ, agnosticObjective_univ] at ht hf
    have hge : (F b_hat).trace ≤ max (F true).trace (F false).trace := by
      cases b_hat <;> [exact le_max_right _ _; exact le_max_left _ _]
    rw [le_antisymm (max_le ht hf) hge, div_self hpos.ne'] at hlt; linarith
  · obtain ⟨M, φ, π, hφ, hprob, hlp, _, _, htr_lt⟩ := agnostic_not_quasi_optimal_mdp
      (Finset.singleton_nonempty (0 : Fin 2)) ⟨1, by decide⟩ (ρ := 1 / 2) (by norm_num)
      (by norm_num)
    have hstrict : (M.trajFIM 1 (π true) φ).trace < (M.trajFIM 1 (π false) φ).trace := by
      have := M.trajFIM_def 1 (π true) φ ▸ (posSemidef_scoreOuterMatrix (hlp true)).trace_nonneg
      linarith
    refine ⟨M, φ, {π true, π false}, π true, π false, hφ, Set.mem_insert _ _,
      Set.mem_insert_of_mem _ rfl, fun h ↦ (h ▸ hstrict).false,
      fun p hp ↦ by rcases hp with rfl | rfl <;> exact hprob _, hstrict, fun p hp ↦ by
        rw [agnosticObjective_univ, agnosticObjective_univ]
        rcases hp with rfl | rfl <;> linarith,
      by linarith⟩

/-! ### Smooth Unit-Jacobian Shear Diffeomorphism and Poincaré Density on `ParamSpace 2` -/

/-- Smooth shear diffeomorphism $(u, v) \mapsto (u + 2\sqrt{v^2 + 1}, v)$ on $\mathbb{R}^2$. -/
def shearMap : ParamSpace 2 ≃ ParamSpace 2 where
  toFun w := w + (2 * Real.sqrt (w 1 ^ 2 + 1)) • EuclideanSpace.single 0 1
  invFun φ := φ - (2 * Real.sqrt (φ 1 ^ 2 + 1)) • EuclideanSpace.single 0 1
  left_inv w := by ext i; fin_cases i <;> simp [EuclideanSpace.single]
  right_inv φ := by ext i; fin_cases i <;> simp [EuclideanSpace.single]

theorem shearMap_def (w : ParamSpace 2) :
    shearMap w = w + (2 * Real.sqrt (w 1 ^ 2 + 1)) • EuclideanSpace.single 0 1 := by rfl
theorem shearMap_symm_def (φ : ParamSpace 2) :
    shearMap.symm φ = φ - (2 * Real.sqrt (φ 1 ^ 2 + 1)) • EuclideanSpace.single 0 1 := by rfl
@[simp] theorem shearMap_apply_zero (w : ParamSpace 2) :
    shearMap w 0 = w 0 + 2 * Real.sqrt (w 1 ^ 2 + 1) := by
  simp [shearMap_def, EuclideanSpace.single]
@[simp] theorem shearMap_apply_one (w : ParamSpace 2) : shearMap w 1 = w 1 := by
  simp [shearMap_def, EuclideanSpace.single]
@[simp] theorem shearMap_symm_apply_zero (φ : ParamSpace 2) :
    shearMap.symm φ 0 = φ 0 - 2 * Real.sqrt (φ 1 ^ 2 + 1) := by
  simp [shearMap_symm_def, EuclideanSpace.single]
@[simp] theorem shearMap_symm_apply_one (φ : ParamSpace 2) : shearMap.symm φ 1 = φ 1 := by
  simp [shearMap_symm_def, EuclideanSpace.single]
private lemma contDiff_shearProfile : ContDiff ℝ ∞ (fun v : ℝ ↦ 2 * Real.sqrt (v ^ 2 + 1)) :=
  contDiff_const.mul (((contDiff_id.pow 2).add contDiff_const).sqrt fun _ ↦ by positivity)
theorem contDiff_shearMap : ContDiff ℝ ∞ shearMap := contDiff_id.add
  ((contDiff_shearProfile.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).smul
    contDiff_const)
theorem contDiff_shearMap_symm : ContDiff ℝ ∞ shearMap.symm := contDiff_id.sub
  ((contDiff_shearProfile.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).smul
    contDiff_const)

private lemma hasFDerivAt_shearMap (w : ParamSpace 2) :
    HasFDerivAt shearMap ((Matrix.toEuclideanLin
      !![(1 : ℝ), 2 * w 1 / Real.sqrt (w 1 ^ 2 + 1); 0, 1]).toContinuousLinearMap) w := by
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hdrv : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (t ^ 2 + 1))
      (2 * w 1 / Real.sqrt (w 1 ^ 2 + 1)) (π₁ w) := by
    refine (((((hasDerivAt_pow 2 (π₁ w)).add_const 1).sqrt
      (by positivity : (π₁ w) ^ 2 + 1 ≠ 0)).const_mul 2)).congr_deriv ?_
    simp only [π₁, PiLp.proj_apply]; norm_num
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < w 1 ^ 2 + 1)).ne']
  refine ((hasFDerivAt_id w).add ((hdrv.comp_hasFDerivAt w π₁.hasFDerivAt).smul_const
    (EuclideanSpace.single 0 1))).congr_fderiv ?_
  ext h i; fin_cases i <;>
    simp [π₁, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, EuclideanSpace.single]

private lemma norm_fderiv_shearMap_le (w : ParamSpace 2) :
    ‖fderiv ℝ shearMap w‖ ≤ Real.sqrt 10 := by
  rw [(hasFDerivAt_shearMap w).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 10) fun h ↦ ?_
  let c : ℝ := 2 * w 1 / Real.sqrt (w 1 ^ 2 + 1)
  have hc_sq : c ^ 2 ≤ 4 := by
    dsimp only [c]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith)
  have hlhs : ‖(Matrix.toEuclideanLin !![(1 : ℝ), c; 0, 1]).toContinuousLinearMap h‖ ^ 2 =
      (h 0 + c * h 1) ^ 2 + h 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hrhs : (Real.sqrt 10 * ‖h‖) ^ 2 = 10 * (h 0 ^ 2 + h 1 ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [mul_pow c (h 1) 2 ▸ mul_le_mul_of_nonneg_right hc_sq (sq_nonneg (h 1)),
    sq_nonneg (h 0 - c * h 1), sq_nonneg (h 0), sq_nonneg (h 1),
    norm_nonneg ((Matrix.toEuclideanLin !![(1 : ℝ), c; 0, 1]).toContinuousLinearMap h),
    mul_nonneg (Real.sqrt_nonneg 10) (norm_nonneg h)]

/-- Strictly positive $C^\infty$ shear probability density on $\mathbb{R}^2$. -/
def shearDensity (φ : ParamSpace 2) : ℝ := multivariateGaussianPDFReal 0 1 (shearMap.symm φ)
theorem shearDensity_def (φ : ParamSpace 2) :
    shearDensity φ = multivariateGaussianPDFReal 0 1 (shearMap.symm φ) := by rfl
theorem shearDensity_eq_exp (φ : ParamSpace 2) : shearDensity φ =
    (2 * Real.pi)⁻¹ * Real.exp (-((φ 0 - 2 * Real.sqrt (φ 1 ^ 2 + 1)) ^ 2 + φ 1 ^ 2) / 2) := by
  rw [shearDensity_def, congr_fun (multivariateGaussianPDFReal_def 0 1) (shearMap.symm φ),
    Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one, inv_one, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply, sub_zero, real_inner_self_eq_norm_sq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    show (-(↑(2 : ℕ) : ℝ) / 2) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  simp [Real.norm_eq_abs, sq_abs]
theorem shearDensity_pos (φ : ParamSpace 2) : 0 < shearDensity φ :=
  multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 (shearMap.symm φ)
theorem contDiff_shearDensity : ContDiff ℝ ∞ shearDensity := by
  rw [funext shearDensity_eq_exp]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)
  exact contDiff_const.mul (Real.contDiff_exp.comp
    (((((h0.sub (contDiff_shearProfile.comp h1)).pow 2).add (h1.pow 2)).neg).div_const 2))

/-- Unit-Jacobian identity `densityMeasure shearDensity = (stdGaussian _).map shearMap`. -/
theorem densityMeasure_shearDensity_eq_map :
    densityMeasure shearDensity = (stdGaussian (ParamSpace 2)).map shearMap := by
  have hmeas : Measurable shearMap := contDiff_shearMap.continuous.measurable; ext A hA
  rw [Measure.map_apply hmeas hA, ← ProbabilityTheory.multivariateGaussian_zero_one,
    multivariateGaussian_eq_withDensity Matrix.PosDef.one 0, multivariateGaussianPDF_def,
    withDensity_apply _ (hmeas hA), densityMeasure_def, withDensity_apply _ hA]
  conv_lhs => rw [(Set.image_preimage_eq A shearMap.surjective).symm,
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hmeas hA)
      (fun w _ ↦ (contDiff_shearMap.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      shearMap.injective.injOn]
  refine setLIntegral_congr_fun (hmeas hA) fun w _ ↦ ?_
  have hdet : (fderiv ℝ shearMap w).det = 1 := by
    rw [(hasFDerivAt_shearMap w).fderiv, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin]
    change Matrix.det !![(1 : ℝ), 2 * w 1 / Real.sqrt (w 1 ^ 2 + 1); 0, 1] = 1
    rw [Matrix.det_fin_two_of]; ring
  rw [hdet, abs_one, ENNReal.ofReal_one, one_mul, shearDensity_def, shearMap.symm_apply_apply]

instance isProbabilityMeasure_densityMeasure_shearDensity :
    IsProbabilityMeasure (densityMeasure shearDensity) :=
  densityMeasure_shearDensity_eq_map ▸
    (Measure.isProbabilityMeasure_map_iff contDiff_shearMap.continuous.aemeasurable).mpr
      inferInstance

/-- Smooth shear pushforward `densityMeasure shearDensity` satisfies `PoincareInequality 10`. -/
theorem poincareInequality_densityMeasure_shearDensity :
    (densityMeasure shearDensity).PoincareInequality 10 := by
  rw [densityMeasure_shearDensity_eq_map, MeasureTheory.Measure.PoincareInequality_def]
  intro f hf hfL hdf
  have hφ : MeasurableEmbedding shearMap := Homeomorph.measurableEmbedding
    { toEquiv := shearMap, continuous_toFun := contDiff_shearMap.continuous,
      continuous_invFun := contDiff_shearMap_symm.continuous }
  have hchain (w : ParamSpace 2) :
      ‖fderiv ℝ (f ∘ shearMap) w‖ ≤ Real.sqrt 10 * ‖fderiv ℝ f (shearMap w)‖ := by
    rw [fderiv_comp w (hf.differentiable (by simp) (shearMap w))
      (contDiff_shearMap.differentiable (by simp) w)]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (norm_fderiv_shearMap_le w) (norm_nonneg _)
  have hdg : MemLp (fun w ↦ ‖fderiv ℝ (f ∘ shearMap) w‖) 2 (stdGaussian (ParamSpace 2)) :=
    ((hφ.memLp_map_measure_iff.mp hdf).const_mul (Real.sqrt 10)).mono'
      ((hf.comp contDiff_shearMap).continuous_fderiv (by simp)).norm.aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hchain w)
  have hP := (MeasureTheory.Measure.PoincareInequality_def _ 1).mp
    (TauCeti.Probability.poincareInequality_stdGaussian (ParamSpace 2)) _
    (hf.comp contDiff_shearMap) (hφ.memLp_map_measure_iff.mp hfL) hdg
  rw [ProbabilityTheory.variance_map hfL.aemeasurable hφ.measurable.aemeasurable, hφ.integral_map]
  refine hP.trans ?_; rw [one_mul, ← integral_const_mul]
  refine integral_mono hdg.integrable_sq
    (((hφ.memLp_map_measure_iff.mp hdf).integrable_sq).const_mul 10) fun w ↦ ?_
  have hsq : (Real.sqrt 10 * ‖fderiv ℝ f (shearMap w)‖) ^ 2 =
      10 * ‖fderiv ℝ f (shearMap w)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [hchain w, norm_nonneg (fderiv ℝ (f ∘ shearMap) w),
    mul_nonneg (Real.sqrt_nonneg 10) (norm_nonneg (fderiv ℝ f (shearMap w)))]

/-! ### Smooth Odd-Step Test Function, Reflection Symmetry, and Quantitative Separation -/

private lemma deriv_smoothTransition_le (x : ℝ) :
    |deriv Real.smoothTransition x| ≤ 4 * Real.exp 2 := by
  rw [abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
  have hinv (t : ℝ) : t⁻¹ ^ 2 * expNegInvGlue t ≤ 2 := by
    rcases le_or_gt t 0 with ht | ht
    · rw [expNegInvGlue.zero_of_nonpos ht, mul_zero]; norm_num
    · have hsum := Real.sum_le_exp_of_nonneg (inv_nonneg.mpr ht.le) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one] at hsum
      rw [show expNegInvGlue t = (Real.exp t⁻¹)⁻¹ by simp [expNegInvGlue, not_le.mpr ht,
        Real.exp_neg], ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [inv_nonneg.mpr ht.le]
  let a := expNegInvGlue x; let b := expNegInvGlue (1 - x)
  have hdb : HasDerivAt (fun t ↦ expNegInvGlue (1 - t)) (-((1 - x)⁻¹ ^ 2 * b)) x :=
    ((expNegInvGlue.hasDerivAt (1 - x)).comp x
      ((hasDerivAt_const x 1).fun_sub (hasDerivAt_id x))).congr_deriv (by dsimp [b]; ring)
  have hd_quot := (expNegInvGlue.hasDerivAt x).div ((expNegInvGlue.hasDerivAt x).fun_add hdb)
    (Real.smoothTransition.pos_denom x).ne'
  change HasDerivAt Real.smoothTransition
    ((x⁻¹ ^ 2 * a * (a + b) - a * (x⁻¹ ^ 2 * a + -((1 - x)⁻¹ ^ 2 * b))) / (a + b) ^ 2) x
    at hd_quot
  have hab_ge : Real.exp (-2) ≤ a + b := by
    rw [← (by norm_num [expNegInvGlue] : expNegInvGlue (1 / 2) = Real.exp (-2))]
    rcases le_total x (1 / 2) with hxh | hxh <;>
      [linarith [expNegInvGlue.monotone (by linarith : (1 / 2 : ℝ) ≤ 1 - x),
         expNegInvGlue.nonneg x];
       linarith [expNegInvGlue.monotone hxh, expNegInvGlue.nonneg (1 - x)]]
  have hab_pos : 0 < a + b := Real.smoothTransition.pos_denom x
  rw [hd_quot.deriv, show (x⁻¹ ^ 2 * a * (a + b) - a * (x⁻¹ ^ 2 * a + -((1 - x)⁻¹ ^ 2 * b))) =
      x⁻¹ ^ 2 * a * b + a * ((1 - x)⁻¹ ^ 2 * b) by ring, div_le_iff₀ (sq_pos_of_pos hab_pos)]
  calc x⁻¹ ^ 2 * a * b + a * ((1 - x)⁻¹ ^ 2 * b) ≤ 4 * (a + b) := by
        nlinarith [hinv x, hinv (1 - x), expNegInvGlue.nonneg x, expNegInvGlue.nonneg (1 - x)]
    _ = (4 * (a + b)⁻¹) * (a + b) ^ 2 := by field_simp [hab_pos.ne']
    _ ≤ (4 * Real.exp 2) * (a + b) ^ 2 := by
        gcongr; rw [inv_le_comm₀ hab_pos (Real.exp_pos 2), ← Real.exp_neg]; exact hab_ge

/-- Smooth odd step $\psi(v) = \sigma((v + 1)/2) - \sigma((1 - v)/2) \in [-1, 1]$. -/
def oddStep (v : ℝ) : ℝ :=
  Real.smoothTransition ((v + 1) / 2) - Real.smoothTransition ((1 - v) / 2)
theorem oddStep_def : oddStep = fun v ↦
    Real.smoothTransition ((v + 1) / 2) - Real.smoothTransition ((1 - v) / 2) := by rfl
@[simp] theorem oddStep_apply (v : ℝ) : oddStep v =
    Real.smoothTransition ((v + 1) / 2) - Real.smoothTransition ((1 - v) / 2) := by rfl
theorem oddStep_neg (v : ℝ) : oddStep (-v) = -oddStep v := by
  simp only [oddStep_apply]
  rw [show (-v + 1) / 2 = (1 - v) / 2 by ring, show (1 - -v) / 2 = (v + 1) / 2 by ring]; ring
theorem contDiff_oddStep : ContDiff ℝ ∞ oddStep :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 2))
private lemma abs_oddStep_le_one (v : ℝ) : |oddStep v| ≤ 1 := by
  rw [oddStep_apply]; refine abs_le.mpr ⟨?_, ?_⟩ <;>
    linarith [Real.smoothTransition.nonneg ((v + 1) / 2),
      Real.smoothTransition.le_one ((v + 1) / 2), Real.smoothTransition.nonneg ((1 - v) / 2),
      Real.smoothTransition.le_one ((1 - v) / 2)]
private lemma oddStep_eq_one_of_le {v : ℝ} (hv : 1 ≤ v) : oddStep v = 1 := by
  rw [oddStep_apply, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
private lemma hasDerivAt_oddStep (v : ℝ) : HasDerivAt oddStep
    ((deriv Real.smoothTransition ((v + 1) / 2) + deriv Real.smoothTransition ((1 - v) / 2)) / 2)
    v := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (2 : ℝ)⁻¹ v :=
    (((hasDerivAt_id v).add_const 1).div_const 2).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-(2 : ℝ)⁻¹) v :=
    (((hasDerivAt_const v 1).fun_sub (hasDerivAt_id v)).div_const 2).congr_deriv (by norm_num)
  exact (h1.smoothTransition.fun_sub h2.smoothTransition).congr_deriv (by ring)

/-- Smooth cutoff $\chi(y) = \sigma(y - 20)$ ($0$ on $(-\infty, 20]$, $1$ on $[21, \infty)$). -/
def cutoffStep (y : ℝ) : ℝ := Real.smoothTransition (y - 20)
theorem cutoffStep_def : cutoffStep = fun y ↦ Real.smoothTransition (y - 20) := by rfl
@[simp] theorem cutoffStep_apply (y : ℝ) : cutoffStep y = Real.smoothTransition (y - 20) := by rfl
theorem contDiff_cutoffStep : ContDiff ℝ ∞ cutoffStep :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- Smooth reflection-odd function $f(\phi) = \chi(\phi_0) \psi(\phi_1)$ on $\mathbb{R}^2$. -/
def counterexampleFunc (φ : ParamSpace 2) : ℝ := cutoffStep (φ 0) * oddStep (φ 1)
theorem counterexampleFunc_def :
    counterexampleFunc = fun φ ↦ cutoffStep (φ 0) * oddStep (φ 1) := by rfl
@[simp] theorem counterexampleFunc_apply (φ : ParamSpace 2) :
    counterexampleFunc φ = cutoffStep (φ 0) * oddStep (φ 1) := by rfl
theorem contDiff_counterexampleFunc : ContDiff ℝ ∞ counterexampleFunc :=
  (contDiff_cutoffStep.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (contDiff_oddStep.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma gradient_counterexampleFunc (φ : ParamSpace 2) :
    gradient counterexampleFunc φ 0 = deriv Real.smoothTransition (φ 0 - 20) * oddStep (φ 1) ∧
      gradient counterexampleFunc φ 1 = cutoffStep (φ 0) * deriv oddStep (φ 1) := by
  let g : ParamSpace 2 := WithLp.toLp 2 ![deriv Real.smoothTransition (φ 0 - 20) * oddStep (φ 1),
    cutoffStep (φ 0) * deriv oddStep (φ 1)]
  have hg : gradient counterexampleFunc φ = g := by
    refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr ?_)
    let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    refine (((((hasDerivAt_id (π₀ φ)).sub_const (20 : ℝ)).smoothTransition.congr_deriv
      (mul_one _)).comp_hasFDerivAt φ π₀.hasFDerivAt).mul
      (((contDiff_oddStep.differentiable (by simp) (π₁ φ)).hasDerivAt).comp_hasFDerivAt
        φ π₁.hasFDerivAt)).congr_fderiv ?_
    ext h; simp [g, π₀, π₁, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two]; ring
  rw [hg]; exact ⟨rfl, rfl⟩

private lemma abs_deriv_oddStep_le (v : ℝ) : |deriv oddStep v| ≤ 4 * Real.exp 2 := by
  rw [(hasDerivAt_oddStep v).deriv, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith [deriv_smoothTransition_le ((v + 1) / 2), deriv_smoothTransition_le ((1 - v) / 2),
    abs_add_le (deriv Real.smoothTransition ((v + 1) / 2))
      (deriv Real.smoothTransition ((1 - v) / 2))]

private lemma memLp_counterexampleFunc (μ : Measure (ParamSpace 2)) [IsFiniteMeasure μ] :
    MemLp counterexampleFunc 2 μ ∧ MemLp (gradient counterexampleFunc) 2 μ := by
  refine ⟨MemLp.of_bound contDiff_counterexampleFunc.continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun φ ↦ by
      rw [Real.norm_eq_abs, counterexampleFunc_apply, cutoffStep_apply, abs_mul]
      nlinarith [Real.smoothTransition.abs_le_one (φ 0 - 20), abs_oddStep_le_one (φ 1),
        abs_nonneg (Real.smoothTransition (φ 0 - 20)), abs_nonneg (oddStep (φ 1))]), ?_⟩
  refine MemLp.of_bound ((toDual ℝ (ParamSpace 2)).symm.continuous.comp
    (contDiff_counterexampleFunc.continuous_fderiv (by simp))).aestronglyMeasurable
    (8 * Real.exp 2) (Eventually.of_forall fun φ ↦ ?_)
  have hsq : ‖gradient counterexampleFunc φ‖ ^ 2 ≤ (8 * Real.exp 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, (gradient_counterexampleFunc φ).1,
      (gradient_counterexampleFunc φ).2]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, cutoffStep_apply]
    have h1 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (abs_oddStep_le_one (φ 1))
    have h2 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr
      (Real.smoothTransition.abs_le_one (φ 0 - 20))
    have h3 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
      (deriv_smoothTransition_le (φ 0 - 20))
    have h4 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (abs_deriv_oddStep_le (φ 1))
    simp only [sq_abs] at h1 h2 h3 h4
    nlinarith [sq_nonneg (deriv Real.smoothTransition (φ 0 - 20)),
      sq_nonneg (deriv oddStep (φ 1))]
  nlinarith [norm_nonneg (gradient counterexampleFunc φ), Real.exp_pos 2]

private def reflectCoord1 : ParamSpace 2 ≃ₗᵢ[ℝ] ParamSpace 2 where
  toFun φ := WithLp.toLp 2 ![φ 0, -φ 1]; invFun φ := WithLp.toLp 2 ![φ 0, -φ 1]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv φ := by ext i; fin_cases i <;> simp
  right_inv φ := by ext i; fin_cases i <;> simp
  norm_map' φ := by
    change ‖(WithLp.toLp 2 ![φ 0, -φ 1] : ParamSpace 2)‖ = ‖φ‖
    have hsq : ‖(WithLp.toLp 2 ![φ 0, -φ 1] : ParamSpace 2)‖ ^ 2 = ‖φ‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![φ 0, -φ 1] : ParamSpace 2), norm_nonneg φ]

private lemma integral_odd_reflectCoord1 {g : ParamSpace 2 → ℝ}
    (hodd : ∀ φ, g (reflectCoord1 φ) = -g φ) : ∫ φ, g φ ∂(densityMeasure shearDensity) = 0 := by
  have hcomm : (reflectCoord1 : ParamSpace 2 → ParamSpace 2) ∘ shearMap =
      shearMap ∘ reflectCoord1 := by ext w i; fin_cases i <;> simp [reflectCoord1]
  have hmp : MeasurePreserving reflectCoord1.toMeasurableEquiv
      (densityMeasure shearDensity) (densityMeasure shearDensity) :=
    ⟨reflectCoord1.toMeasurableEquiv.measurable, by
      change (densityMeasure shearDensity).map reflectCoord1 = densityMeasure shearDensity
      rw [densityMeasure_shearDensity_eq_map, Measure.map_map reflectCoord1.continuous.measurable
        contDiff_shearMap.continuous.measurable, hcomm, ← Measure.map_map
        contDiff_shearMap.continuous.measurable reflectCoord1.continuous.measurable,
        ProbabilityTheory.stdGaussian_map reflectCoord1]⟩
  have heq := hmp.integral_comp' g
  change ∫ φ, g (reflectCoord1 φ) ∂(densityMeasure shearDensity) = _ at heq
  simp_rw [hodd, integral_neg] at heq; linarith

private lemma gradOuterMatrix_counterexampleFunc_offDiag :
    gradOuterMatrix (densityMeasure shearDensity) counterexampleFunc 0 1 = 0 ∧
      gradOuterMatrix (densityMeasure shearDensity) counterexampleFunc 1 0 = 0 := by
  have h01 : gradOuterMatrix (densityMeasure shearDensity) counterexampleFunc 0 1 = 0 := by
    rw [gradOuterMatrix_apply]; refine integral_odd_reflectCoord1 fun φ ↦ ?_
    rw [(gradient_counterexampleFunc (reflectCoord1 φ)).1,
      (gradient_counterexampleFunc (reflectCoord1 φ)).2,
      (gradient_counterexampleFunc φ).1, (gradient_counterexampleFunc φ).2]
    have hde : deriv oddStep (-φ 1) = deriv oddStep (φ 1) := by
      rw [(hasDerivAt_oddStep (-φ 1)).deriv, (hasDerivAt_oddStep (φ 1)).deriv,
        show (-φ 1 + 1) / 2 = (1 - φ 1) / 2 by ring,
        show (1 - -φ 1) / 2 = (φ 1 + 1) / 2 by ring]; ring
    change deriv Real.smoothTransition (φ 0 - 20) * oddStep (-φ 1) *
        (cutoffStep (φ 0) * deriv oddStep (-φ 1)) = _
    rw [oddStep_neg, hde]; ring
  exact ⟨h01, by
    rw [gradOuterMatrix_apply, show (fun φ ↦ gradient counterexampleFunc φ 1 *
        gradient counterexampleFunc φ 0) = fun φ ↦ gradient counterexampleFunc φ 0 *
        gradient counterexampleFunc φ 1 from funext fun _ ↦ mul_comm _ _,
      ← gradOuterMatrix_apply]; exact h01⟩

/-- By reflection symmetry in $\phi_1$, the conditional ridge approximation vanishes a.e., so the
MSE of `counterexampleFunc` equals $\mathbb{E}[f(\phi)^2]$. -/
theorem mse_counterexampleFunc_eq_integral_sq :
    let μ := densityMeasure shearDensity; let hn : 1 ≤ 2 := by decide
    ∫ φ, (counterexampleFunc φ -
        ridgeApprox μ 1 hn counterexampleFunc (activeProj 1 hn φ)) ^ 2 ∂μ =
      ∫ φ, counterexampleFunc φ ^ 2 ∂μ := by
  intro μ hn; let f := counterexampleFunc
  let X := activeProj (1 : Matrix (Fin 2) (Fin 2) ℝ) hn
  let Y := inactiveProj (1 : Matrix (Fin 2) (Fin 2) ℝ) hn
  let G : ParamSpace 1 × ParamSpace (2 - 1) → ℝ :=
    fun p ↦ f (reconstructFromSubspaces 1 hn p.1 p.2)
  have hG_cont : Continuous G := contDiff_counterexampleFunc.continuous.comp <| by
    simp_rw [reconstructFromSubspaces_def 1 hn]
    exact ((Matrix.toEuclideanLin (𝕜 := ℝ) (activeBasisMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
      hn)).toContinuousLinearMap.continuous.comp continuous_fst).add
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (inactiveBasisMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)
        hn)).toContinuousLinearMap.continuous.comp continuous_snd)
  have hGX : (fun φ ↦ G (X φ, Y φ)) = f := funext fun φ ↦ congrArg f
    ((reconstructFromSubspaces_proj hn (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1)).1 φ)
  have hf_int : Integrable f μ := (memLp_counterexampleFunc μ).1.integrable one_le_two
  have hc_ae : μ[f | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun φ ↦ ridgeApprox μ 1 hn f (X φ) := by
    simpa only [hGX, ridgeCondKernel_def, ridgeApprox_def] using
      ProbabilityTheory.condExp_prod_ae_eq_integral_condDistrib (μ := μ) X.measurable
        Y.measurable.aemeasurable hG_cont.stronglyMeasurable (by rw [hGX]; exact hf_int)
  have h0_ae : (0 : ParamSpace 2 → ℝ) =ᵐ[μ] μ[f | MeasurableSpace.comap X inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq X.measurable.comap_le hf_int
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable
    rcases hs with ⟨t, ht, rfl⟩
    rw [show ∫ x in X ⁻¹' t, (0 : ParamSpace 2 → ℝ) x ∂μ = 0 from integral_zero _ _,
      ← integral_indicator (X.measurable ht)]
    refine (integral_odd_reflectCoord1 fun φ ↦ ?_).symm
    have hX_refl : X (reflectCoord1 φ) = X φ := by
      ext i; fin_cases i; simp [X, reflectCoord1, Fin.sum_univ_two]
    have hf_refl : f (reflectCoord1 φ) = -f φ := by
      change cutoffStep (φ 0) * oddStep (-φ 1) = -(cutoffStep (φ 0) * oddStep (φ 1))
      rw [oddStep_neg]; ring
    by_cases hφ : φ ∈ X ⁻¹' t <;> [rw [Set.indicator_of_mem (by simpa [hX_refl] using hφ),
      Set.indicator_of_mem hφ, hf_refl];
      rw [Set.indicator_of_notMem (by simpa [hX_refl] using hφ), Set.indicator_of_notMem hφ,
        neg_zero]]
  refine integral_congr_ae ((h0_ae.trans hc_ae).symm.mono fun φ hφ ↦ ?_)
  dsimp only at hφ; change (f φ - ridgeApprox μ 1 hn f (X φ)) ^ 2 = f φ ^ 2; rw [hφ]; simp

private lemma two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k :=
  (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) k).trans_eq
    (by rw [← Real.exp_nat_mul, mul_one])

private lemma tail_eigenvalue_counterexampleFunc_le :
    gradOuterMatrix (densityMeasure shearDensity) counterexampleFunc 1 1 ≤
      Real.exp (-273 / 2) := by
  let μ := densityMeasure shearDensity; let ν := gaussianReal 0 1
  let shearME : ParamSpace 2 ≃ᵐ ParamSpace 2 :=
    { toEquiv := shearMap, measurable_toFun := contDiff_shearMap.continuous.measurable,
      measurable_invFun := contDiff_shearMap_symm.continuous.measurable }
  let e : ℝ × ℝ ≃ᵐ ParamSpace 2 :=
    (MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans shearME
  have hmp : MeasurePreserving e (ν.prod ν) μ :=
    (⟨contDiff_shearMap.continuous.measurable, densityMeasure_shearDensity_eq_map.symm⟩ :
      MeasurePreserving shearME (stdGaussian (ParamSpace 2)) μ).comp
      ((⟨(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable,
          ProbabilityTheory.map_pi_eq_stdGaussian⟩ :
        MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
          (Measure.pi fun _ : Fin 2 ↦ ν) (stdGaussian (ParamSpace 2))).comp
        (MeasureTheory.measurePreserving_finTwoArrow ν).symm)
  have hc1 : MemLp (fun φ ↦ gradient counterexampleFunc φ 1) 2 μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp'
      (memLp_counterexampleFunc μ).2).ae_eq (Eventually.of_forall fun _ ↦ rfl)
  let u_fn : ℝ → ℝ := fun u ↦ 16 * Real.exp 4 * (Real.exp (-289) * Real.exp (17 * u))
  have hp_bound (p : ℝ × ℝ) : (gradient counterexampleFunc (e p) 1) ^ 2 ≤ u_fn p.1 * 1 := by
    have he0 : e p 0 = p.1 + 2 * Real.sqrt (p.2 ^ 2 + 1) := by
      change shearMap (WithLp.toLp 2 ![p.1, p.2]) 0 = _; simp
    have he1 : e p 1 = p.2 := by change shearMap (WithLp.toLp 2 ![p.1, p.2]) 1 = _; simp
    rw [(gradient_counterexampleFunc _).2, he0, he1]
    have hnn : 0 ≤ u_fn p.1 * 1 := by dsimp only [u_fn]; positivity
    rcases lt_or_ge 1 |p.2| with hv | hv
    · have hdz : deriv oddStep p.2 = 0 := by
        rw [(hasDerivAt_oddStep p.2).deriv]; rcases lt_abs.mp hv with h1 | h1 <;>
          [rw [Real.smoothTransition.deriv_of_one_lt (by linarith),
            Real.smoothTransition.deriv_of_neg (by linarith)];
           rw [Real.smoothTransition.deriv_of_neg (by linarith),
            Real.smoothTransition.deriv_of_one_lt (by linarith)]] <;> norm_num
      rw [hdz, mul_zero]; simpa using hnn
    · rcases le_or_gt p.1 17 with hu | hu
      · have hle : Real.sqrt (p.2 ^ 2 + 1) ≤ 3 / 2 := Real.sqrt_le_iff.mpr
          ⟨by norm_num, by nlinarith [(abs_le.mp hv).1, (abs_le.mp hv).2]⟩
        rw [cutoffStep_apply, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
        simpa using hnn
      · have hexp1 : 1 ≤ Real.exp (-289) * Real.exp (17 * p.1) :=
          (Real.exp_add _ _).symm ▸ Real.one_le_exp (by linarith)
        have hcut : (cutoffStep (p.1 + 2 * Real.sqrt (p.2 ^ 2 + 1))) ^ 2 ≤ 1 := by
          rw [cutoffStep_apply, ← sq_abs]; simpa using
            (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (Real.smoothTransition.abs_le_one _)
        have hodd : (deriv oddStep p.2) ^ 2 ≤ 16 * Real.exp 4 := by
          rw [← sq_abs (deriv oddStep p.2)]; exact ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
            (abs_deriv_oddStep_le p.2)).trans_eq (by rw [mul_pow, ← Real.exp_nat_mul]; norm_num)
        rw [mul_pow, mul_one]; dsimp only [u_fn]
        nlinarith [sq_nonneg (deriv oddStep p.2), Real.exp_pos 4]
  have hu_int : Integrable u_fn ν :=
    ((ProbabilityTheory.integrable_exp_mul_gaussianReal 17).const_mul _).const_mul _
  have hu_prod : Integrable (fun p : ℝ × ℝ ↦ u_fn p.1 * 1) (ν.prod ν) := by
    simpa only [Function.comp_def, mul_one] using
      (MeasurePreserving.integrable_comp (μ := ν.prod ν) (ν := ν) (f := Prod.fst)
        ⟨measurable_fst, Measure.fst_prod⟩ hu_int.aestronglyMeasurable).mpr hu_int
  have hmgf : ∫ u : ℝ, Real.exp (17 * u) ∂ν = Real.exp (17 ^ 2 / 2) := by
    simpa [ProbabilityTheory.mgf] using
      congr_fun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 17
  rw [gradOuterMatrix_apply, show (fun φ ↦ gradient counterexampleFunc φ 1 *
      gradient counterexampleFunc φ 1) = fun φ ↦ (gradient counterexampleFunc φ 1) ^ 2 from
    funext fun _ ↦ (sq _).symm, ← hmp.integral_comp']
  refine (integral_mono ((hmp.integrable_comp hc1.integrable_sq.aestronglyMeasurable).mpr
    hc1.integrable_sq) hu_prod hp_bound).trans ?_
  rw [MeasureTheory.integral_prod_mul u_fn (fun _ ↦ (1 : ℝ)), integral_const, probReal_univ,
    one_smul, mul_one]; dsimp only [u_fn]
  rw [integral_const_mul, integral_const_mul, hmgf, ← Real.exp_add]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    simpa [show ((4 : ℕ) : ℝ) = 4 by norm_num] using
      (by norm_num : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ)) ▸ two_pow_le_exp 4
  calc 16 * Real.exp 4 * Real.exp (-289 + 17 ^ 2 / 2)
      ≤ Real.exp 4 * Real.exp 4 * Real.exp (-289 + 17 ^ 2 / 2) := by gcongr
    _ = Real.exp (-273 / 2) := by simp only [← Real.exp_add]; congr 1; norm_num

private lemma integral_shearDensity_ge_box {g : ParamSpace 2 → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ φ, 0 ≤ g φ) (hg_int : Integrable g (densityMeasure shearDensity))
    {y₀ : ℝ} {g₁ : ℝ → ℝ} (hg₁_cont : Continuous g₁)
    (hbox : ∀ p ∈ Set.Icc y₀ (y₀ + 1) ×ˢ Set.Icc (9 : ℝ) 10, Real.exp (-61) * g₁ p.1 ≤
      shearDensity (WithLp.toLp 2 ![p.1, p.2]) * g (WithLp.toLp 2 ![p.1, p.2])) :
    Real.exp (-61) * (∫ y in Set.Icc y₀ (y₀ + 1), g₁ y) ≤
      ∫ φ, g φ ∂(densityMeasure shearDensity) := by
  let e : ℝ × ℝ ≃ᵐ ParamSpace 2 :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hvol : MeasurePreserving e (volume.prod volume) volume := (PiLp.volume_preserving_toLp
    (Fin 2)).comp (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  let w : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (shearDensity (e p))
  have hmp : MeasurePreserving e ((volume.prod volume).withDensity w)
      (densityMeasure shearDensity) := ⟨e.measurable, by
    rw [MeasurableEquiv.map_withDensity, hvol.map_eq, densityMeasure_def]
    exact withDensity_congr_ae (Eventually.of_forall fun φ ↦ by simp [w])⟩
  let S : Set (ℝ × ℝ) := Set.Icc y₀ (y₀ + 1) ×ˢ Set.Icc (9 : ℝ) 10
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have he : Continuous e := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  calc Real.exp (-61) * (∫ y in Set.Icc y₀ (y₀ + 1), g₁ y)
      = (∫ y in Set.Icc y₀ (y₀ + 1), Real.exp (-61) * g₁ y) *
          (∫ _ in Set.Icc (9 : ℝ) 10, (1 : ℝ)) := by
        rw [integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
        norm_num
    _ = ∫ p in S, (Real.exp (-61) * g₁ p.1) * (1 : ℝ) ∂(volume.prod volume) :=
        (MeasureTheory.setIntegral_prod_mul (fun y ↦ Real.exp (-61) * g₁ y) (fun _ ↦ (1 : ℝ))
          (Set.Icc y₀ (y₀ + 1)) (Set.Icc 9 10)).symm
    _ ≤ ∫ p in S, (w p).toReal • g (e p) ∂(volume.prod volume) :=
        setIntegral_mono_on ((((hg₁_cont.comp continuous_fst).const_mul _).mul
            continuous_const).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc))
          ((((contDiff_shearDensity.continuous.comp he).mul
            (hg_cont.comp he)).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).congr_fun (fun p _ ↦ by
              simp only [w, smul_eq_mul, ENNReal.toReal_ofReal (shearDensity_pos _).le]; rfl) hS)
          hS fun p hp ↦ by
            simp only [w, mul_one, smul_eq_mul, ENNReal.toReal_ofReal (shearDensity_pos _).le]
            exact hbox p hp
    _ = ∫ p in S, g (e p) ∂((volume.prod volume).withDensity w) :=
        (setIntegral_withDensity_eq_setIntegral_toReal_smul
          ((contDiff_shearDensity.continuous.comp he).measurable.ennreal_ofReal)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (g ∘ e) hS).symm
    _ ≤ ∫ p, g (e p) ∂((volume.prod volume).withDensity w) :=
        setIntegral_le_integral ((hmp.integrable_comp hg_int.aestronglyMeasurable).mpr hg_int)
          (Eventually.of_forall fun p ↦ hg_nn (e p))
    _ = ∫ φ, g φ ∂(densityMeasure shearDensity) := hmp.integral_comp' g

private lemma shearDensity_strip_ge {y v : ℝ} (hy : y ∈ Set.Icc (20 : ℝ) 22)
    (hv : v ∈ Set.Icc (9 : ℝ) 10) : Real.exp (-61) ≤ shearDensity (WithLp.toLp 2 ![y, v]) := by
  have hexp3 : Real.exp (-3) ≤ (2 * Real.pi)⁻¹ := by
    rw [Real.exp_neg]; refine (inv_le_inv₀ (Real.exp_pos 3) Real.two_pi_pos).mpr ?_
    calc 2 * Real.pi ≤ (2 : ℝ) ^ (3 : ℕ) := by linarith [Real.pi_le_four]
      _ ≤ Real.exp (3 : ℕ) := two_pow_le_exp 3
      _ = Real.exp 3 := by norm_num
  have hrt_lo : 18 ≤ 2 * Real.sqrt (v ^ 2 + 1) := by
    linarith [Real.le_sqrt_of_sq_le (by nlinarith [hv.1] : (9 : ℝ) ^ 2 ≤ v ^ 2 + 1)]
  have hrt_hi : 2 * Real.sqrt (v ^ 2 + 1) ≤ 21 := by
    linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [hv.1, hv.2]⟩ :
      Real.sqrt (v ^ 2 + 1) ≤ 21 / 2)]
  rw [shearDensity_eq_exp]
  change Real.exp (-61) ≤
    (2 * Real.pi)⁻¹ * Real.exp (-((y - 2 * Real.sqrt (v ^ 2 + 1)) ^ 2 + v ^ 2) / 2)
  calc Real.exp (-61) = Real.exp (-3) * Real.exp (-58) := by rw [← Real.exp_add]; norm_num
    _ ≤ (2 * Real.pi)⁻¹ * Real.exp (-((y - 2 * Real.sqrt (v ^ 2 + 1)) ^ 2 + v ^ 2) / 2) :=
        mul_le_mul hexp3 (Real.exp_le_exp.mpr (by nlinarith [hy.1, hy.2, hv.1, hv.2]))
          (by positivity) (by positivity)

private lemma first_eigenvalue_and_mse_ge :
    Real.exp (-61) ≤ gradOuterMatrix (densityMeasure shearDensity) counterexampleFunc 0 0 ∧
      Real.exp (-61) ≤ ∫ φ, counterexampleFunc φ ^ 2 ∂(densityMeasure shearDensity) := by
  let μ := densityMeasure shearDensity; have hmem := memLp_counterexampleFunc μ; refine ⟨?_, ?_⟩
  · rw [gradOuterMatrix_apply]
    have hc0 : MemLp (fun φ ↦ gradient counterexampleFunc φ 0) 2 μ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' hmem.2).ae_eq
        (Eventually.of_forall fun _ ↦ rfl)
    have hg0 : Continuous fun φ ↦ gradient counterexampleFunc φ 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        ((toDual ℝ (ParamSpace 2)).symm.continuous.comp
          (contDiff_counterexampleFunc.continuous_fderiv (by simp)))
    let d : ℝ → ℝ := fun y ↦ deriv Real.smoothTransition (y - 20)
    have hd : Continuous d := ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv
      le_rfl).comp (continuous_id.sub continuous_const)
    have hbox := integral_shearDensity_ge_box (g := fun φ ↦ gradient counterexampleFunc φ 0 *
        gradient counterexampleFunc φ 0) (hg0.mul hg0) (fun _ ↦ mul_self_nonneg _)
      (by simpa only [sq] using hc0.integrable_sq) (y₀ := 20) (g₁ := fun y ↦ (d y) ^ 2)
      (hd.pow 2) fun p hp ↦ by
        dsimp only; rw [(gradient_counterexampleFunc _).1]
        change Real.exp (-61) * (d p.1) ^ 2 ≤ shearDensity (WithLp.toLp 2 ![p.1, p.2]) *
          ((d p.1 * oddStep p.2) * (d p.1 * oddStep p.2))
        rw [oddStep_eq_one_of_le (by linarith [hp.2.1]), mul_one, ← sq]
        exact mul_le_mul_of_nonneg_right
          (shearDensity_strip_ge ⟨hp.1.1, by linarith [hp.1.2]⟩ hp.2) (sq_nonneg _)
    have hi1 : ∫ y in Set.Icc (20 : ℝ) (20 + 1), d y = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        rcases not_and_or.mp hy with h | h <;>
          [exact Real.smoothTransition.deriv_of_neg (by linarith : y - 20 < 0);
           exact Real.smoothTransition.deriv_of_one_lt (by linarith : 1 < y - 20)]]
      simpa [d] using (MeasureTheory.integral_sub_right_eq_self
        (deriv Real.smoothTransition) 20).trans Real.smoothTransition.integral_deriv
    have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (20 : ℝ) (20 + 1)) :=
      continuous_const.integrableOn_Icc
    have hmono := setIntegral_mono ((hd.integrableOn_Icc.const_mul 2).sub h1_int)
      (hd.pow 2).integrableOn_Icc (f := fun y ↦ 2 * d y - 1) (g := fun y ↦ (d y) ^ 2)
      fun y ↦ by dsimp only; nlinarith [sq_nonneg (d y - 1)]
    have hlhs : ∫ y in Set.Icc (20 : ℝ) (20 + 1), (2 * d y - 1) = 1 := by
      rw [integral_sub (hd.integrableOn_Icc.const_mul 2) h1_int, integral_const_mul, hi1,
        setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    exact (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)).trans hbox
  · have hbox := integral_shearDensity_ge_box (g := fun φ ↦ counterexampleFunc φ ^ 2)
      (contDiff_counterexampleFunc.continuous.pow 2) (fun _ ↦ sq_nonneg _) hmem.1.integrable_sq
      (y₀ := 21) (g₁ := fun _ ↦ 1) continuous_const fun p hp ↦ by
        dsimp only; rw [mul_one, counterexampleFunc_apply]
        change Real.exp (-61) ≤ shearDensity (WithLp.toLp 2 ![p.1, p.2]) *
          (cutoffStep p.1 * oddStep p.2) ^ 2
        rw [cutoffStep_apply, Real.smoothTransition.one_of_one_le (by linarith [hp.1.1]),
          oddStep_eq_one_of_le (by linarith [hp.2.1]), mul_one, one_pow, mul_one]
        exact shearDensity_strip_ge ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ hp.2
    simpa [Real.volume_real_Icc_of_le (by norm_num : (21 : ℝ) ≤ 21 + 1)] using hbox

/-! ### Main Counterexample Theorem for Unamended Subspace Approximation Bound -/

/-- Disproof of unamended Theorem 2 (Appendix F) on $m = 2, n = 1$ without conditional
Poincaré: `shearDensity` violates $\mathrm{MSE} \le \delta_\rho \sum_{i>n}\lambda_i$. -/
theorem counterexample_subspace_approx_bound_without_cond_poincare :
    ∃ (ρ : ParamSpace 2 → ℝ) (δ_ρ : ℝ) (hprob : IsProbabilityMeasure (densityMeasure ρ))
      (f : ParamSpace 2 → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      let μ := densityMeasure ρ; let hn : 1 ≤ 2 := by decide
      0 < δ_ρ ∧ (∀ φ, 0 < ρ φ) ∧ ContDiff ℝ ∞ ρ ∧ μ.PoincareInequality δ_ρ ∧
      ContDiff ℝ ∞ f ∧ ContDiff ℝ 1 f ∧ MemLp f 2 μ ∧ MemLp (gradient f) 2 μ ∧
      IsSortedEigenDecomp (gradOuterMatrix μ f) W lam ∧
      (¬ ∀ᵐ y ∂(μ.map (activeProj W hn)), (ridgeCondKernel μ W hn y).PoincareInequality δ_ρ) ∧
      δ_ρ * ∑ k : Fin (2 - 1), lam ⟨1 + k.1, by omega⟩ <
        ∫ φ, (f φ - ridgeApprox μ W hn f (activeProj W hn φ)) ^ 2 ∂μ := by
  let μ := densityMeasure shearDensity; let F := gradOuterMatrix μ counterexampleFunc
  let hn : 1 ≤ 2 := by decide
  obtain ⟨hf_lp, hgrad_lp⟩ := memLp_counterexampleFunc μ
  have hoff := gradOuterMatrix_counterexampleFunc_offDiag
  obtain ⟨hF0, hmse_ge⟩ := first_eigenvalue_and_mse_ge
  have hF1 : F 1 1 ≤ Real.exp (-273 / 2) := tail_eigenvalue_counterexampleFunc_le
  have heig : IsSortedEigenDecomp F 1 ![F 0 0, F 1 1] := by
    have hlt : F 1 1 < F 0 0 :=
      lt_of_le_of_lt hF1 (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num)) hF0)
    rw [isSortedEigenDecomp_iff]; refine ⟨by simp, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [hlt.le] at hij ⊢
    · rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> [rfl; exact hoff.1; exact hoff.2; rfl]
  have hviol : 10 * ∑ k : Fin (2 - 1), (![F 0 0, F 1 1] : Fin 2 → ℝ) ⟨1 + k.1, by omega⟩ <
      ∫ φ, (counterexampleFunc φ -
        ridgeApprox μ 1 hn counterexampleFunc (activeProj 1 hn φ)) ^ 2 ∂μ := by
    rw [Fin.sum_univ_one, mse_counterexampleFunc_eq_integral_sq]; change 10 * F 1 1 < _
    have hF1_nn : 0 ≤ F 1 1 := by
      dsimp only [F]; rw [gradOuterMatrix_apply]; exact integral_nonneg fun _ ↦ mul_self_nonneg _
    calc 10 * F 1 1 ≤ Real.exp 10 * Real.exp (-273 / 2) :=
          mul_le_mul (by linarith [Real.add_one_lt_exp (by norm_num : (10 : ℝ) ≠ 0)])
            hF1 hF1_nn (Real.exp_pos 10).le
      _ = Real.exp (-253 / 2) := by rw [← Real.exp_add]; norm_num
      _ < Real.exp (-61) := Real.exp_lt_exp.mpr (by norm_num)
      _ ≤ ∫ φ, counterexampleFunc φ ^ 2 ∂μ := hmse_ge
  exact ⟨shearDensity, 10, isProbabilityMeasure_densityMeasure_shearDensity, counterexampleFunc,
    1, ![F 0 0, F 1 1], by norm_num, shearDensity_pos, contDiff_shearDensity,
    poincareInequality_densityMeasure_shearDensity, contDiff_counterexampleFunc,
    contDiff_counterexampleFunc.of_le (by simp), hf_lp, hgrad_lp, heig, fun hcond ↦
      (not_le_of_gt hviol) (subspace_approx_bound_densityMeasure (by norm_num : (0 : ℝ) < 10)
        poincareInequality_densityMeasure_shearDensity hn (contDiff_counterexampleFunc.of_le
        (by simp)) hgrad_lp heig hcond), hviol⟩

end Papers.arxiv_2605_12084
end
