module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Integral
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Probability.StochasticDifferentialEquation.MultivariateLipschitz.Uniqueness
public import Papers.arxiv_2606_19681.DetFlow
public import Papers.arxiv_2606_19681.FokkerPlanck
public import Papers.arxiv_2606_19681.MomentCovariance

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Moments.Covariance

/-!
# Eulerian Covariance Transport, Moment-Based vFTLE, Deformation Bounds, and Sensitivity

Formalization of Section 3.1 (Remark 3.2), Section 3.2, Section 3.3, Section 3.4, and Section 3.6
of Shingyu Leung's preprint *A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov
Exponent Computation in Stochastic Flows* (`arXiv:2606.19681v1`):

1. **Exact covariance for linear velocity and spatially independent diffusion** (Section 3.1,
   Remark 3.2): `linearVelocity`, Jacobian/Lipschitz/regularity lemmas, and exact mean and
   covariance recovery (`integral_linear_sde_eq_detFlow`, `covMatrix_linear_sde_eq_charCovSol`).
2. **Eulerian covariance transport PDE, pullback, and 2D component system** (Section 3.2):
   `eulerianCovField`, `charCovPullback`, `forwardInitialCovField`, `IsEulerianCovPDESolution`,
   method-of-characteristics solution identification (`eulerianCovPDESolution_eq_charCovSol`),
   symmetry and PSD preservation, `IsEulerianCov2DSolution` equivalence, and Sylvester PSD
   characterization in 2D (`posSemidef_fin_two_iff`).
3. **Moment-based vFTLE and dominant spreading direction** (Section 3.3): `momentVFTLE`,
   `normalizedMomentVFTLE`, additive log-scaling (`momentVFTLE_eq_normalizedMomentVFTLE_add`), and
   unit eigenvector realization (`exists_dominantSpreading_eigenvector`).
4. **Connection with deterministic deformation and diffusion monotonicity** (Section 3.4):
   `charCovSol_zero_diff_isotropic_init`,
   `normalizedMomentVFTLE_zero_diff_isotropic_eq_detFTLE_add`, `charCovSol_loewner_sandwich`,
   `charCovSol_mono_diffusion`, and `eigenvalues₀_zero_charCovSol_mono`.
5. **Relation with stochastic sensitivity** (Section 3.6): `projectedDisplacementVar`,
   `projectedDisplacementVar_eq_rayleigh`, `scalarSensitivitySq`,
   `scalarSensitivitySq_eq_eigenvalues₀_zero`, `sSup_projectedDisplacementVar_eq_eigenvalues₀_zero`,
   and `normalizedMomentVFTLE_eq_scalarSensitivitySq`.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 3.1 Remark 3.2 (lines 301–303),
  Section 3.2 (Eqs. (3.5), (3.6), (3.7), and (3.8), lines 307–401),
  Section 3.3 (Eqs. (3.9) and (3.10), lines 404–437),
  Section 3.4 (Proposition 3.6, Eqs. (3.11), (3.12), and (3.14), Proposition 3.7, lines 440–517),
  and Section 3.6 (lines 558–588).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder NNReal

namespace Papers.arxiv_2606_19681

/-! ### 1. Exact Covariance for Linear Velocity and Spatially Independent Diffusion -/

section LinearSDE

variable {d m : ℕ}

/-- Linear-in-space velocity field `u(x, τ) = A(τ) x + a(τ)` (Section 3.1, Remark 3.2). -/
noncomputable def linearVelocity (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (A τ).toEuclideanLin x + a τ

/-- Unfolded definition of `linearVelocity`. -/
theorem linearVelocity_def (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    linearVelocity A a x τ = (A τ).toEuclideanLin x + a τ := by
  rw [linearVelocity]

/-- Coordinate evaluation of `linearVelocity`. -/
@[simp, grind =]
theorem linearVelocity_apply (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (i : Fin d) :
    linearVelocity A a x τ i = (∑ j : Fin d, A τ i j * x j) + a τ i := by
  simp only [linearVelocity_def, PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]

/-- Spatial Jacobian of `linearVelocity A a · τ` equals `A τ`. -/
@[simp]
theorem jacMatrix_linearVelocity (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    jacMatrix (fun y ↦ linearVelocity A a y τ) x = A τ := by
  have hfn : (fun y ↦ linearVelocity A a y τ) = fun y ↦ a τ + (A τ).toEuclideanLin y :=
    funext fun y ↦ add_comm _ _
  rw [hfn, jacMatrix_const_add, jacMatrix_toEuclideanLin]

/-- Joint continuity of `linearVelocity A a` on `ℝᵈ × [c, b]` from continuity of `A, a`. -/
theorem continuousOn_uncurry_linearVelocity
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {a : ℝ → EuclideanSpace ℝ (Fin d)} {c b : ℝ}
    (hA : ContinuousOn A (Icc c b)) (ha : ContinuousOn a (Icc c b)) :
    ContinuousOn (uncurry (linearVelocity A a)) (univ ×ˢ Icc c b) := by
  have hfun : uncurry (linearVelocity A a) =
      fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A p.2)) p.1 + a p.2 := by
    ext p i; simp [uncurry, linearVelocity_def, Matrix.toEuclideanCLM_apply]
  rw [hfun]
  have hA_clm : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A p.2)) (univ ×ˢ Icc c b) :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn
      (hA.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
  exact (hA_clm.clm_apply continuous_fst.continuousOn).add
    (ha.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)

/-- For every fixed `τ`, `x ↦ linearVelocity A a x τ` is `C¹` (in fact affine). -/
theorem contDiff_linearVelocity (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ContDiff ℝ 1 (fun x ↦ linearVelocity A a x τ) := by
  have hfun : (fun x ↦ linearVelocity A a x τ) =
      fun x ↦ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A τ)) x + a τ := by
    ext x i; simp [linearVelocity_def, Matrix.toEuclideanCLM_apply]
  rw [hfun]
  exact ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A τ)).contDiff.add contDiff_const)

/-- Spatial Fréchet derivative of `linearVelocity A a` is jointly continuous on `[c, b] × ℝᵈ`. -/
theorem continuousOn_fderiv_linearVelocity
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (a : ℝ → EuclideanSpace ℝ (Fin d)) {c b : ℝ}
    (hA : ContinuousOn A (Icc c b)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ linearVelocity A a x p.1) p.2) (Icc c b ×ˢ univ) := by
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ linearVelocity A a x p.1) p.2) =
      fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A p.1) := by
    ext p x; rw [← jacMatrix_mulVec, jacMatrix_linearVelocity, Matrix.toEuclideanCLM_apply]
  rw [hfun]
  exact Matrix.continuous_toEuclideanCLM.comp_continuousOn
    (hA.comp continuous_fst.continuousOn fun _ hp ↦ hp.1)

/-- Uniform spatial Lipschitz constant for `linearVelocity A a` on `[c, b]`. -/
theorem exists_lipschitz_linearVelocity
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} (a : ℝ → EuclideanSpace ℝ (Fin d)) {c b : ℝ}
    (hA : ContinuousOn A (Icc c b)) :
    ∃ K : ℝ, ∀ τ ∈ Icc c b, ∀ x y,
      ‖linearVelocity A a x τ - linearVelocity A a y τ‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn hA :
      ContinuousOn (fun τ ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A τ)) (Icc c b))
  refine ⟨K, fun τ hτ x y ↦ ?_⟩
  have hsub : linearVelocity A a x τ - linearVelocity A a y τ =
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A τ)) (x - y) := by
    rw [linearVelocity_def, linearVelocity_def, Matrix.toEuclideanCLM_apply,
      add_sub_add_right_eq_sub, ← map_sub]
  rw [hsub]
  exact ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A τ)).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right (hK τ hτ) (norm_nonneg _))

private noncomputable def clampedLinearVel
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ) (a : ℝ → EuclideanSpace ℝ (Fin d))
    (b : ℝ) (hb : 0 ≤ b) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  linearVelocity A a x (Set.projIcc 0 b hb τ)

private lemma clampedLinear_eq_integral_and_flow
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {a : ℝ → EuclideanSpace ℝ (Fin d)}
    {b : ℝ} (hb : 0 ≤ b) (hA : ContinuousOn A (Icc 0 b)) (ha : ContinuousOn a (Icc 0 b))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
      ODE.nonautFlowGlobal (clampedLinearVel A a b hb) 0 x₀
    Continuous γ ∧
    (∀ t : ℝ, γ t = x₀ + ∫ s in (0 : ℝ)..t, clampedLinearVel A a b hb s (γ s)) ∧
    (∀ t ∈ Icc 0 b, γ t = detFlow (linearVelocity A a) 0 b 0 x₀ t) := by
  intro γ
  have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc 0 b hb τ : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hA_cl : Continuous (fun τ : ℝ ↦ A (Set.projIcc 0 b hb τ)) :=
    hA.comp_continuous hproj fun τ ↦ (Set.projIcc 0 b hb τ).2
  have ha_cl : Continuous (fun τ : ℝ ↦ a (Set.projIcc 0 b hb τ)) :=
    ha.comp_continuous hproj fun τ ↦ (Set.projIcc 0 b hb τ).2
  have hu_cl_cont : Continuous (uncurry (clampedLinearVel A a b hb)) := by
    have hfun : uncurry (clampedLinearVel A a b hb) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A (Set.projIcc 0 b hb p.1))) p.2 +
            a (Set.projIcc 0 b hb p.1) := by
      ext p i; simp [uncurry, clampedLinearVel, linearVelocity_def, Matrix.toEuclideanCLM_apply]
    rw [hfun]
    exact ((Matrix.continuous_toEuclideanCLM.comp hA_cl).comp continuous_fst).clm_apply
      continuous_snd |>.add (ha_cl.comp continuous_fst)
  obtain ⟨K, hK⟩ := exists_lipschitz_linearVelocity a hA
  have hu_cl_lip : ∀ τ : ℝ, ∀ x y,
      ‖clampedLinearVel A a b hb τ x - clampedLinearVel A a b hb τ y‖ ≤ K * ‖x - y‖ :=
    fun τ x y ↦ hK (Set.projIcc 0 b hb τ) (Set.projIcc 0 b hb τ).2 x y
  have hderiv : ∀ t : ℝ, HasDerivAt γ (clampedLinearVel A a b hb t (γ t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hu_cl_cont hu_cl_lip 0 x₀
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  refine ⟨hcont, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have hgc : Continuous (fun s ↦ clampedLinearVel A a b hb s (γ s)) := by
      have hsub : (fun s : ℝ ↦ clampedLinearVel A a b hb s (γ s)) = fun s : ℝ ↦
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A (Set.projIcc 0 b hb s))) (γ s) +
            a (Set.projIcc 0 b hb s) := by
        ext s i; simp [clampedLinearVel, linearVelocity_def, Matrix.toEuclideanCLM_apply]
      rw [hsub]
      exact ((Matrix.continuous_toEuclideanCLM.comp hA_cl).clm_apply hcont).add ha_cl
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) (hgc.intervalIntegrable 0 t)
    dsimp only [γ] at hint
    rw [ODE.nonautFlowGlobal_init] at hint
    exact eq_add_of_sub_eq' hint.symm
  · have ht₀ : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
    dsimp only [γ]
    rw [ODE.nonautFlowGlobal_eq_nonautFlow ht₀ ht hu_cl_cont.continuousOn
      (fun τ _ ↦ hu_cl_lip τ) x₀]
    refine eq_detFlow_of_hasDerivAt ht₀ (continuousOn_uncurry_linearVelocity hA ha)
      hK (ODE.continuousOn_nonautFlow ht₀ hu_cl_cont.continuousOn (fun τ _ ↦ hu_cl_lip τ) x₀)
      (ODE.nonautFlow_init _ ht₀ x₀) (fun r hr ↦ ?_) ht
    simpa only [clampedLinearVel, Set.projIcc_of_mem hb (Ioo_subset_Icc_self hr)] using
      ODE.hasDerivAt_nonautFlow ht₀ hu_cl_cont.continuousOn (fun τ _ ↦ hu_cl_lip τ) x₀ hr

private lemma isStronglyPredictable_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H K : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) (hK : IsStronglyPredictable ℱ K) :
    IsStronglyPredictable ℱ (fun t ω ↦ H t ω - K t ω) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hH.add (hK.const_mul (-1))

private lemma brownianIntegrable_deterministic_cont {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    BrownianIntegrable ℱ P (fun t _ ↦ f t) := by
  have ha : StronglyAdapted ℱ (fun t (_ : Ω) ↦ f t) := fun _ ↦ stronglyMeasurable_const
  have hpred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ f t) :=
    ha.isStronglyPredictable_of_continuous fun _ ↦ hf
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) T) hf.continuousOn
  have hm : AEStronglyMeasurable (Function.uncurry fun t (_ : Ω) ↦ f t)
      ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hzero : timeMeasure T (Set.Ioc 0 T)ᶜ = 0 := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' (Set.Ioc (0 : ℝ) T)ᶜ = (Set.Ioc 0 T)ᶜ := by ext x; simp
    rw [← hpre, ← Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Ioc.compl,
      map_coe_timeMeasure, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty]
  have hnull : ((timeMeasure T).prod P) ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, hzero, zero_mul]
  refine MemLp.of_bound hm (max C 0) ?_
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  have hp1 : p.1 ∈ Set.Ioc 0 T := by simpa using hp
  exact (hC p.1 ⟨hp1.1.le, hp1.2⟩).trans (le_max_left C 0)

private lemma isLinearizedDisplacement_sub_detFlow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {hW : IsFilteredIndepPreBrownian ℱ W P}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {a : ℝ → EuclideanSpace ℝ (Fin d)}
    {B₀ : ℝ → Matrix (Fin d) (Fin m) ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hA : ContinuousOn A (Icc 0 b)) (ha : ContinuousOn a (Icc 0 b))
    {x₀ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsMultiSDESolution ℱ W P hW x₀
      (fun τ x ↦ linearVelocity A a x (Set.projIcc 0 b hb τ))
      (fun τ _ ↦ B₀ (Set.projIcc 0 b hb τ)) X) :
    let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
      ODE.nonautFlowGlobal (clampedLinearVel A a b hb) 0 x₀
    IsLinearizedDisplacement ℱ W P hW (linearVelocity A a) (fun _ τ ↦ B₀ τ) 0 b hb 0 x₀
      (fun t ω ↦ X t ω - γ t) := by
  have := hW.isProbabilityMeasure
  intro γ
  obtain ⟨hγ_cont, hγ_int, _⟩ := clampedLinear_eq_integral_and_flow hb hA ha x₀
  have hγ_nn : Continuous (fun t : ℝ≥0 ↦ γ t) := hγ_cont.comp NNReal.continuous_coe
  have hproj : Continuous (fun τ : ℝ ↦ (Set.projIcc 0 b hb τ : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hA_cl : Continuous (fun τ : ℝ ↦ A (Set.projIcc 0 b hb τ)) :=
    hA.comp_continuous hproj fun τ ↦ (Set.projIcc 0 b hb τ).2
  have ha_cl : Continuous (fun τ : ℝ ↦ a (Set.projIcc 0 b hb τ)) :=
    ha.comp_continuous hproj fun τ ↦ (Set.projIcc 0 b hb τ).2
  have hcont_i : ∀ i : Fin d, Continuous fun s : ℝ≥0 ↦ clampedLinearVel A a b hb s (γ s) i :=
    fun i ↦ by
      have hsub : (fun s : ℝ≥0 ↦ clampedLinearVel A a b hb s (γ s) i) = fun s : ℝ≥0 ↦
          (∑ j : Fin d, A (Set.projIcc 0 b hb s) i j * γ s j) +
            a (Set.projIcc 0 b hb s) i := by
        ext s; simp only [clampedLinearVel, linearVelocity_apply]
      rw [hsub]
      exact (continuous_finsetSum Finset.univ fun j _ ↦
        ((hA_cl.comp NNReal.continuous_coe).matrix_elem i j).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp hγ_nn)).add
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp (ha_cl.comp NNReal.continuous_coe))
  have hdrift_eq : ∀ (s : ℝ≥0) (ω : Ω) (i : Fin d),
      linearizedDrift (linearVelocity A a) 0 b hb 0 x₀ s (X s ω - γ s) i =
      linearVelocity A a (X s ω) (Set.projIcc 0 b hb s) i -
        clampedLinearVel A a b hb s (γ s) i := fun s ω i ↦ by
    rw [linearizedDrift_def, variationalGen_def, jacMatrix_linearVelocity, map_sub,
      PiLp.sub_apply, clampedLinearVel, linearVelocity_def, linearVelocity_def, PiLp.add_apply,
      PiLp.add_apply]
    ring
  rw [isLinearizedDisplacement_iff, isMultiSDESolution_iff]
  refine ⟨fun i ↦ ?_, ?_, fun t ↦ ?_, fun i ↦ ?_, fun i k ↦ ?_, fun t i ↦ ?_⟩
  · have hγa : StronglyAdapted ℱ (fun t (_ : Ω) ↦ γ t i) := fun _ ↦ stronglyMeasurable_const
    have hγi := hγa.isStronglyPredictable_of_continuous fun _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hγ_nn
    simpa only [PiLp.sub_apply] using
      isStronglyPredictable_sub (hX.isStronglyPredictable_coord i) hγi
  · filter_upwards [hX.ae_continuous] with ω hω
    exact hω.sub hγ_nn
  · exact (hX.memLp t).sub (memLp_const _)
  · have hfn : (fun s ω ↦
        linearizedDrift (linearVelocity A a) 0 b hb 0 x₀ s (X s ω - γ s) i) =
        fun s ω ↦ linearVelocity A a (X s ω) (Set.projIcc 0 b hb s) i -
          clampedLinearVel A a b hb s (γ s) i := by
      ext s ω; exact hdrift_eq s ω i
    rw [hfn]
    have hdet : BrownianIntegrable ℱ P (fun s _ ↦ clampedLinearVel A a b hb s (γ s) i) :=
      brownianIntegrable_deterministic_cont (hcont_i i)
    exact ((hX.brownianIntegrable_drift i).add (hdet.const_mul (-1))).congr
      (isStronglyPredictable_sub (hX.brownianIntegrable_drift i).isStronglyPredictable
        hdet.isStronglyPredictable)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by simp [sub_eq_add_neg])
  · simpa only [linearizedDiff_def] using hX.brownianIntegrable_diff i k
  · have hγt : γ t i =
        x₀ i + ∫ s in Set.Ioc 0 t, clampedLinearVel A a b hb s (γ s) i ∂nnvolume := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hγ_int t)
      rw [PiLp.add_apply] at h1
      have hgc : Continuous fun s : ℝ ↦ clampedLinearVel A a b hb s (γ s) := by
        have hsub : (fun s : ℝ ↦ clampedLinearVel A a b hb s (γ s)) = fun s : ℝ ↦
            (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A (Set.projIcc 0 b hb s))) (γ s) +
              a (Set.projIcc 0 b hb s) := by
          ext s k; simp [clampedLinearVel, linearVelocity_def, Matrix.toEuclideanCLM_apply]
        rw [hsub]
        exact (Matrix.continuous_toEuclideanCLM.comp hA_cl).clm_apply hγ_cont |>.add ha_cl
      have hint_comm : (∫ s in (0 : ℝ)..(t : ℝ), clampedLinearVel A a b hb s (γ s)) i =
          ∫ s in (0 : ℝ)..(t : ℝ), clampedLinearVel A a b hb s (γ s) i :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
          (hgc.intervalIntegrable 0 t)).symm
      have hnn_eq : ∫ s in (0 : ℝ)..(t : ℝ), clampedLinearVel A a b hb s (γ s) i =
          ∫ s in Set.Ioc 0 t, clampedLinearVel A a b hb s (γ s) i ∂nnvolume := by
        rw [intervalIntegral.integral_of_le t.coe_nonneg, ← map_coe_timeMeasure t,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
        simp only [timeMeasure_def, nnvolume_def]
      rw [hint_comm, hnn_eq] at h1
      exact h1
    filter_upwards [hX.ae_eq t i, ae_integrableOn_and_continuous_integral_Ioc_general
      (hX.brownianIntegrable_drift i)] with ω hω hω_int
    have hsub_int : (∫ s in Set.Ioc 0 t,
        linearizedDrift (linearVelocity A a) 0 b hb 0 x₀ s (X s ω - γ s) i ∂nnvolume) =
        (∫ s in Set.Ioc 0 t, linearVelocity A a (X s ω) (Set.projIcc 0 b hb s) i ∂nnvolume) -
          ∫ s in Set.Ioc 0 t, clampedLinearVel A a b hb s (γ s) i ∂nnvolume := by
      simp_rw [hdrift_eq]
      exact integral_sub (hω_int.1 t)
        ((hcont_i i).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    simp only [PiLp.sub_apply, PiLp.zero_apply, zero_add, linearizedDiff_def]
    rw [hω, hγt, hsub_int]; ring

/-- **Exact mean for a linear SDE** (Section 3.1, Remark 3.2): for `u(x, t) = A(t) x + a(t)` and
spatially independent diffusion `B₀(t)`, the expected value of any strong SDE solution `X_T`
equals the deterministic flow `detFlow (linearVelocity A a) 0 b 0 x₀ T` on `[0, b]`. -/
theorem integral_linear_sde_eq_detFlow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {a : ℝ → EuclideanSpace ℝ (Fin d)}
    {B₀ : ℝ → Matrix (Fin d) (Fin m) ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hA : ContinuousOn A (Icc 0 b)) (ha : ContinuousOn a (Icc 0 b))
    (x₀ : EuclideanSpace ℝ (Fin d)) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsMultiSDESolution ℱ W P hW x₀
      (fun τ x ↦ linearVelocity A a x (Set.projIcc 0 b hb τ))
      (fun τ _ ↦ B₀ (Set.projIcc 0 b hb τ)) X)
    {T : ℝ≥0} (hT : (T : ℝ) ≤ b) :
    ∫ ω, X T ω ∂P = detFlow (linearVelocity A a) 0 b 0 x₀ T := by
  have := hW.isProbabilityMeasure
  let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
    ODE.nonautFlowGlobal (clampedLinearVel A a b hb) 0 x₀
  obtain ⟨_, _, hγ_flow⟩ := clampedLinear_eq_integral_and_flow hb hA ha x₀
  obtain ⟨K, hK⟩ := exists_lipschitz_linearVelocity a hA
  have hη := isLinearizedDisplacement_sub_detFlow hb hA ha hX
  have hmean := integral_linearizedDisplacement_eq_zero hW_cont ⟨le_rfl, hb⟩
    (continuousOn_uncurry_linearVelocity hA ha) (continuousOn_fderiv_linearVelocity a hA) hK hη T
  have hsub : ∫ ω, (X T ω - γ T) ∂P = (∫ ω, X T ω ∂P) - γ T := by
    rw [integral_sub ((hX.memLp T).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  rw [hsub, sub_eq_zero] at hmean
  exact hmean.trans (hγ_flow (T : ℝ) ⟨T.coe_nonneg, hT⟩)

/-- **Exact covariance for a linear SDE** (Section 3.1, Remark 3.2): for `u(x, t) = A(t) x + a(t)`
and spatially independent diffusion `B₀(t)`, the covariance matrix of any strong SDE solution `X_T`
equals `charCovSol (linearVelocity A a) (fun _ τ ↦ B₀ τ) 0 b hb 0 0 x₀ T`. -/
theorem covMatrix_linear_sde_eq_charCovSol
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {a : ℝ → EuclideanSpace ℝ (Fin d)}
    {B₀ : ℝ → Matrix (Fin d) (Fin m) ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hA : ContinuousOn A (Icc 0 b)) (ha : ContinuousOn a (Icc 0 b))
    (hB₀ : ContinuousOn B₀ (Icc 0 b))
    (x₀ : EuclideanSpace ℝ (Fin d)) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsMultiSDESolution ℱ W P hW x₀
      (fun τ x ↦ linearVelocity A a x (Set.projIcc 0 b hb τ))
      (fun τ _ ↦ B₀ (Set.projIcc 0 b hb τ)) X)
    {T : ℝ≥0} (hT : (T : ℝ) ≤ b) :
    TauCeti.covMatrix (P.map (X T)) =
      charCovSol (linearVelocity A a) (fun _ τ ↦ B₀ τ) 0 b hb 0 0 x₀ T := by
  have := hW.isProbabilityMeasure
  let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
    ODE.nonautFlowGlobal (clampedLinearVel A a b hb) 0 x₀
  obtain ⟨K, hK⟩ := exists_lipschitz_linearVelocity a hA
  have hB_cont : ContinuousOn (uncurry fun (_ : EuclideanSpace ℝ (Fin d)) τ ↦ B₀ τ)
      (univ ×ˢ Icc 0 b) :=
    hB₀.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hcov := covMatrix_linearizedDisplacement_eq_charCovSol hW_cont hb
    (continuousOn_uncurry_linearVelocity hA ha) (continuousOn_fderiv_linearVelocity a hA) hK
    hB_cont (isLinearizedDisplacement_sub_detFlow hb hA ha hX) hT
  have htrans : TauCeti.covMatrix (P.map (fun ω ↦ X T ω - γ T)) =
      TauCeti.covMatrix (P.map (X T)) := by
    have hX_meas := (hX.memLp T).aestronglyMeasurable.aemeasurable
    have hproj : ∀ {μ : Measure (EuclideanSpace ℝ (Fin d))} (i : Fin d),
        AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) μ := fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).aestronglyMeasurable
    ext i j
    rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
      covariance_map (hproj i) (hproj j) (hX_meas.sub_const _),
      covariance_map (hproj i) (hproj j) hX_meas]
    simp only [Function.comp_def, PiLp.sub_apply]
    rw [covariance_sub_const_left ((hX.memLp_coord T i).integrable one_le_two),
      covariance_sub_const_right ((hX.memLp_coord T j).integrable one_le_two)]
  exact htrans.symm.trans hcov

end LinearSDE

/-! ### 2. Eulerian Covariance Transport PDE, Pullback, and 2D Components -/

section EulerianTransportPDE

variable {d m : ℕ}

/-- Eulerian arrival-coordinate covariance field `Q(x, t) = C(t; Ψ(x, t))` defined via the
backward Liouville label `backwardLabel u a b t₀ t x` (Eq. (3.5)). -/
noncomputable def eulerianCovField
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ)
    (C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  charCovSol u B a b hab t₀ (C₀fn (backwardLabel u a b t₀ t x))
    (backwardLabel u a b t₀ t x) t

/-- Unfolded definition of `eulerianCovField`. -/
theorem eulerianCovField_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ)
    (C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    eulerianCovField u B a b hab t₀ C₀fn x t =
      charCovSol u B a b hab t₀ (C₀fn (backwardLabel u a b t₀ t x))
        (backwardLabel u a b t₀ t x) t := by
  rw [eulerianCovField]

/-- At initial time `t = t₀`, `eulerianCovField` evaluates to `C₀fn x`. -/
theorem eulerianCovField_init
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eulerianCovField u B a b (ht₀.1.trans ht₀.2) t₀ C₀fn x t₀ = C₀fn x := by
  rw [eulerianCovField_def, backwardLabel_init u ht₀ x,
    charCovSol_init ht₀ hu_cont hFu_cont hu_lip B (C₀fn x) x]

/-- Symmetry of `eulerianCovField` whenever `C₀fn` is pointwise symmetric. -/
theorem isSymm_eulerianCovField
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ)
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hC₀ : ∀ y, (C₀fn y).IsSymm) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (eulerianCovField u B a b hab t₀ C₀fn x t).IsSymm :=
  isSymm_charCovSol u B a b hab t₀ (hC₀ _) _ t

/-- Hermitian symmetry of `eulerianCovField` whenever `C₀fn` is pointwise symmetric. -/
theorem isHermitian_eulerianCovField
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ)
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hC₀ : ∀ y, (C₀fn y).IsSymm) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (eulerianCovField u B a b hab t₀ C₀fn x t).IsHermitian :=
  isHermitian_charCovSol u B a b hab t₀ (hC₀ _) _ t

/-- Positive semidefiniteness of `eulerianCovField` for `t₀ ≤ t` whenever `C₀fn` is pointwise
positive semidefinite. -/
theorem posSemidef_eulerianCovField
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b : ℝ) (hab : a ≤ b) {t₀ t : ℝ} (ht₀t : t₀ ≤ t)
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hC₀ : ∀ y, (C₀fn y).PosSemidef) (x : EuclideanSpace ℝ (Fin d)) :
    (eulerianCovField u B a b hab t₀ C₀fn x t).PosSemidef :=
  posSemidef_charCovSol u B a b hab ht₀t (hC₀ _) _

/-- Evaluation of `eulerianCovField` along the forward flow map (Eq. (3.5)):
`Q(Φ_{t₀}^t(x₀), t) = C(t; x₀)`. -/
theorem eulerianCovField_detFlow
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    {a b K t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    eulerianCovField u B a b (ht₀.1.trans ht₀.2) t₀ C₀fn (detFlow u a b t₀ x₀ t) t =
      charCovSol u B a b (ht₀.1.trans ht₀.2) t₀ (C₀fn x₀) x₀ t := by
  rw [eulerianCovField_def, backwardLabel_def, detFlow_inv ht₀ hu_cont hu_lip ht x₀]

/-- Pullback of the Eulerian covariance field to initial coordinates:
`C_T(x₀) = Q(Φ_{t₀}^T(x₀), T)` (Eq. (3.7)). -/
noncomputable def charCovPullback
    (Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Q (detFlow u a b t₀ x₀ T) T

/-- Unfolded definition of `charCovPullback`. -/
theorem charCovPullback_def
    (Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    charCovPullback Q u a b t₀ T x₀ = Q (detFlow u a b t₀ x₀ T) T := by
  rw [charCovPullback]

/-- Entrywise evaluation of `charCovPullback`. -/
@[simp, grind =]
theorem charCovPullback_apply
    (Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    charCovPullback Q u a b t₀ T x₀ i j = Q (detFlow u a b t₀ x₀ T) T i j := by
  rw [charCovPullback_def]

/-- Pullback of `eulerianCovField` recovers `charCovSol`. -/
theorem charCovPullback_eulerianCovField
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    {a b K t₀ T : ℝ} (ht₀ : t₀ ∈ Icc a b) (hT : T ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    charCovPullback (eulerianCovField u B a b (ht₀.1.trans ht₀.2) t₀ C₀fn) u a b t₀ T x₀ =
      charCovSol u B a b (ht₀.1.trans ht₀.2) t₀ (C₀fn x₀) x₀ T :=
  eulerianCovField_detFlow B ht₀ hT hu_cont hu_lip C₀fn x₀

/-- Forward-viewpoint initial-coordinate covariance field `\tilde{Q}(x₀, t) = Q(Φ_{t₀}^t(x₀), t)`
(Section 3.2, Remark 3.3: Forward and backward viewpoints, lines 348–350). -/
noncomputable def forwardInitialCovField
    (Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Q (detFlow u a b t₀ x₀ t) t

/-- Unfolded definition of `forwardInitialCovField`. -/
theorem forwardInitialCovField_def
    (Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    forwardInitialCovField Q u a b t₀ x₀ t = Q (detFlow u a b t₀ x₀ t) t := by
  rw [forwardInitialCovField]

/-- `forwardInitialCovField` agrees with `charCovPullback` at `t = T`. -/
theorem forwardInitialCovField_eq_charCovPullback
    (Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    forwardInitialCovField Q u a b t₀ x₀ T = charCovPullback Q u a b t₀ T x₀ := by
  rw [forwardInitialCovField_def, charCovPullback_def]

/-- Classical solution predicate for the Eulerian covariance transport PDE (Eq. (3.6)):
`∂_t Q + (u · ∇_x) Q = (∇_x u) Q + Q (∇_x u)ᵀ + D` on `ℝᵈ × (a, b)` with `Q(x, t₀) = C₀fn x`. -/
structure IsEulerianCovPDESolution
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (a b t₀ : ℝ) (C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- Continuity of `(x, t) ↦ Q x t` on `univ × [a, b]`. -/
  continuousOn : ContinuousOn (uncurry Q) (univ ×ˢ Icc a b)
  /-- Initial covariance condition `Q(x, t₀) = C₀fn x`. -/
  init : ∀ x, Q x t₀ = C₀fn x
  /-- Joint Fréchet differentiability and Eulerian covariance PDE on `univ × (a, b)`. -/
  hasFDerivAt : ∀ x, ∀ t ∈ Ioo a b,
    ∃ (DQ_x : EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
      (DQ_t : ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ),
      HasFDerivAt (uncurry Q) (DQ_x.coprod DQ_t) (x, t) ∧
      DQ_t 1 + DQ_x (u x t) =
        jacMatrix (fun y ↦ u y t) x * Q x t +
        Q x t * (jacMatrix (fun y ↦ u y t) x)ᵀ +
        diffusionTensor B x t

private lemma clm_comp_hasFDerivAt {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    (L : F →L[𝕜] G) {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ L (f y)) (L.comp f') x := by
  refine HasFDerivAt.of_isLittleOTVS ?_
  calc (fun x' : E ↦ L (f x') - L (f x) - (L.comp f') (x' - x))
      = fun x' ↦ L (f x' - f x - f' (x' - x)) := by
          funext x'; simp only [ContinuousLinearMap.comp_apply, map_sub]
    _ =O[𝕜; nhds x] fun x' ↦ f x' - f x - f' (x' - x) := L.isBigOTVS_comp
    _ =o[𝕜; nhds x] fun x' ↦ x' - x := hf.isLittleOTVS

private lemma hasFDerivAt_fun_add_tvs {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    {f g : E → F} {f' g' : E →L[𝕜] F} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y + g y) (f' + g') x := by
  refine HasFDerivAt.of_isLittleOTVS ?_
  calc (fun x' : E ↦ (f x' + g x') - (f x + g x) - (f' + g') (x' - x))
      = fun x' ↦ (f x' - f x - f' (x' - x)) + (g x' - g x - g' (x' - x)) := by
          funext x'; simp only [add_apply]; abel
    _ =o[𝕜; nhds x] fun x' ↦ x' - x := hf.isLittleOTVS.add hg.isLittleOTVS

private def entryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_elem i j

@[simp]
private lemma entryCLM_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    entryCLM i j M = M i j := rfl

section CovBridge

open scoped Matrix.Norms.L2Operator

private lemma hasDerivAt_l2Op_of_entries {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hij : ∀ i j, HasDerivAt (fun τ ↦ f τ i j) (f' i j) t) :
    HasDerivAt f f' t := by
  have hsum : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ)) = M := fun M ↦ by
    ext i' j'; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hd : HasDerivAt
      (fun τ ↦ ∑ i : Fin n, ∑ j : Fin n, f τ i j • Matrix.single i j (1 : ℝ))
      (∑ i : Fin n, ∑ j : Fin n, f' i j • Matrix.single i j (1 : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hij i j).smul_const (Matrix.single i j (1 : ℝ))
  simpa only [hsum] using hd

private lemma isCharacteristicCovSolution_of_entries {d m : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b : ℝ} {hab : a ≤ b} {t₀ : ℝ} {C₀ : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {C : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hcont : ∀ i j : Fin d, ContinuousOn (fun τ ↦ C τ i j) (Icc a b))
    (hinit : C t₀ = C₀)
    (hderiv : ∀ τ ∈ Ioo a b, ∀ i j : Fin d, HasDerivAt (fun s ↦ C s i j)
      ((variationalGen u a b hab t₀ x₀ τ * C τ +
        C τ * (variationalGen u a b hab t₀ x₀ τ)ᵀ +
        diffusionTensor B (detFlow u a b t₀ x₀ τ) τ) i j) τ) :
    IsCharacteristicCovSolution u B a b hab t₀ C₀ x₀ C :=
  ⟨continuousOn_iff_continuous_domRestrict.mpr
    (continuous_matrix fun i j ↦ continuousOn_iff_continuous_domRestrict.mp (hcont i j)),
    hinit, fun τ hτ ↦ hasDerivAt_l2Op_of_entries (hderiv τ hτ)⟩

end CovBridge

/-- **Characteristic identification for the Eulerian covariance transport PDE**: every solution
`Q` of `IsEulerianCovPDESolution` agrees along characteristics `detFlow u a b t₀ x₀ t` with
`charCovSol u B a b hab t₀ (C₀fn x₀) x₀ t`. -/
theorem eulerianCovPDESolution_eq_charCovSol
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc a b))
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsEulerianCovPDESolution u B a b t₀ C₀fn Q)
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc a b) :
    Q (detFlow u a b t₀ x₀ t) t =
      charCovSol u B a b (ht₀.1.trans ht₀.2) t₀ (C₀fn x₀) x₀ t := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let x : ℝ → EuclideanSpace ℝ (Fin d) := detFlow u a b t₀ x₀
  let C : ℝ → Matrix (Fin d) (Fin d) ℝ := fun τ ↦ Q (x τ) τ
  have hC_sol : IsCharacteristicCovSolution u B a b hab t₀ (C₀fn x₀) x₀ C := by
    refine isCharacteristicCovSolution_of_entries (fun i j ↦ ?_) ?_ (fun τ hτ i j ↦ ?_)
    · have hpair : ContinuousOn (fun τ ↦ (x τ, τ)) (Icc a b) :=
        (continuousOn_detFlow ht₀ hu_cont hu_lip x₀).prodMk continuousOn_id
      exact (entryCLM i j).continuous.comp_continuousOn
        (hQ.continuousOn.comp hpair fun τ hτ ↦ ⟨mem_univ _, hτ⟩)
    · simp only [C, x, detFlow_init u ht₀ x₀, hQ.init x₀]
    · obtain ⟨DQ_x, DQ_t, hQf, hQpde⟩ := hQ.hasFDerivAt (x τ) τ hτ
      have hQij : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Q p.1 p.2 i j)
          ((entryCLM i j).comp (DQ_x.coprod DQ_t)) (x τ, τ) :=
        clm_comp_hasFDerivAt (entryCLM i j) hQf
      have hpair : HasDerivAt (fun s ↦ (x s, s)) (u (x τ) τ, (1 : ℝ)) τ :=
        (hasDerivAt_detFlow ht₀ hu_cont hu_lip x₀ hτ).prodMk (hasDerivAt_id τ)
      have hd := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (x s, s)) τ hQij hpair
      have heval : ((entryCLM i j).comp (DQ_x.coprod DQ_t)) (u (x τ) τ, (1 : ℝ)) =
          (DQ_t 1 + DQ_x (u (x τ) τ)) i j := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply, add_comm]
        rfl
      rw [heval, hQpde] at hd
      dsimp only [x] at hd
      rwa [← variationalGen_of_mem u hab t₀ x₀ (Ioo_subset_Icc_self hτ)] at hd
  exact eq_charCovSol_of_isCharacteristicCovSolution ht₀ hu_cont hFu_cont hu_lip hB_cont
    hC_sol ht

/-- Pullback of any `IsEulerianCovPDESolution` recovers `charCovSol` (Eq. (3.7)). -/
theorem eulerianCovPDESolution_charCovPullback
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ T : ℝ} (ht₀ : t₀ ∈ Icc a b) (hT : T ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc a b))
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsEulerianCovPDESolution u B a b t₀ C₀fn Q) (x₀ : EuclideanSpace ℝ (Fin d)) :
    charCovPullback Q u a b t₀ T x₀ =
      charCovSol u B a b (ht₀.1.trans ht₀.2) t₀ (C₀fn x₀) x₀ T :=
  eulerianCovPDESolution_eq_charCovSol ht₀ hu_cont hFu_cont hu_lip hB_cont hQ x₀ hT

/-- Every `IsEulerianCovPDESolution` agrees everywhere on `ℝᵈ × [a, b]` with `eulerianCovField`
(uniqueness of classical solutions to Eq. (3.6)). -/
theorem eulerianCovPDESolution_eq_eulerianCovField
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc a b))
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsEulerianCovPDESolution u B a b t₀ C₀fn Q)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc a b) :
    Q x t = eulerianCovField u B a b (ht₀.1.trans ht₀.2) t₀ C₀fn x t := by
  let x₀ := backwardLabel u a b t₀ t x
  have hinv : detFlow u a b t₀ x₀ t = x := by
    simpa only [x₀, backwardLabel_def] using detFlow_inv ht hu_cont hu_lip ht₀ x
  have hmain := eulerianCovPDESolution_eq_charCovSol ht₀ hu_cont hFu_cont hu_lip hB_cont hQ x₀ ht
  rw [hinv] at hmain
  exact hmain

/-- Symmetry preservation for solutions of the Eulerian covariance transport PDE (lines 333–334). -/
theorem isSymm_of_isEulerianCovPDESolution
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc a b))
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hC₀ : ∀ y, (C₀fn y).IsSymm)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsEulerianCovPDESolution u B a b t₀ C₀fn Q)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc a b) :
    (Q x t).IsSymm := by
  rw [eulerianCovPDESolution_eq_eulerianCovField ht₀ hu_cont hFu_cont hu_lip hB_cont hQ x ht]
  exact isSymm_eulerianCovField u B a b _ t₀ hC₀ x t

/-- Positive semidefiniteness preservation for forward evolution (`t₀ ≤ t`) of solutions of the
Eulerian covariance transport PDE (lines 333–334). -/
theorem posSemidef_of_isEulerianCovPDESolution
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc a b))
    {C₀fn : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hC₀ : ∀ y, (C₀fn y).PosSemidef)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hQ : IsEulerianCovPDESolution u B a b t₀ C₀fn Q)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc a b) (ht₀t : t₀ ≤ t) :
    (Q x t).PosSemidef := by
  rw [eulerianCovPDESolution_eq_eulerianCovField ht₀ hu_cont hFu_cont hu_lip hB_cont hQ x ht]
  exact posSemidef_eulerianCovField u B a b _ ht₀t hC₀ x

/-- Two-dimensional scalar component form of the Eulerian covariance transport PDE (`d = 2`,
Eq. (3.8), lines 358–397). -/
structure IsEulerianCov2DSolution
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin m) ℝ)
    (a b t₀ : ℝ)
    (c₁₁ c₁₂ c₂₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q₁₁ q₁₂ q₂₂ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop where
  /-- Continuity of `(x, t) ↦ q₁₁ x t` on `univ × [a, b]`. -/
  continuousOn_11 : ContinuousOn (uncurry q₁₁) (univ ×ˢ Icc a b)
  /-- Continuity of `(x, t) ↦ q₁₂ x t` on `univ × [a, b]`. -/
  continuousOn_12 : ContinuousOn (uncurry q₁₂) (univ ×ˢ Icc a b)
  /-- Continuity of `(x, t) ↦ q₂₂ x t` on `univ × [a, b]`. -/
  continuousOn_22 : ContinuousOn (uncurry q₂₂) (univ ×ˢ Icc a b)
  /-- Initial `(0, 0)` component `q₁₁(x, t₀) = c₁₁ x`. -/
  init_11 : ∀ x, q₁₁ x t₀ = c₁₁ x
  /-- Initial `(0, 1)` component `q₁₂(x, t₀) = c₁₂ x`. -/
  init_12 : ∀ x, q₁₂ x t₀ = c₁₂ x
  /-- Initial `(1, 1)` component `q₂₂(x, t₀) = c₂₂ x`. -/
  init_22 : ∀ x, q₂₂ x t₀ = c₂₂ x
  /-- Three coupled scalar transport–reaction PDEs on `univ × (a, b)`. -/
  pde : ∀ x, ∀ t ∈ Ioo a b,
    ∃ (dq₁₁_x dq₁₂_x dq₂₂_x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (dq₁₁_t dq₁₂_t dq₂₂_t : ℝ →L[ℝ] ℝ),
      HasFDerivAt (uncurry q₁₁) (dq₁₁_x.coprod dq₁₁_t) (x, t) ∧
      HasFDerivAt (uncurry q₁₂) (dq₁₂_x.coprod dq₁₂_t) (x, t) ∧
      HasFDerivAt (uncurry q₂₂) (dq₂₂_x.coprod dq₂₂_t) (x, t) ∧
      let J := jacMatrix (fun y ↦ u y t) x
      let D := diffusionTensor B x t
      dq₁₁_t 1 + dq₁₁_x (u x t) = 2 * J 0 0 * q₁₁ x t + 2 * J 0 1 * q₁₂ x t + D 0 0 ∧
      dq₁₂_t 1 + dq₁₂_x (u x t) =
        J 1 0 * q₁₁ x t + (J 0 0 + J 1 1) * q₁₂ x t + J 0 1 * q₂₂ x t + D 0 1 ∧
      dq₂₂_t 1 + dq₂₂_x (u x t) = 2 * J 1 0 * q₁₂ x t + 2 * J 1 1 * q₂₂ x t + D 1 1

private def singleCLM2 (i j : Fin 2) : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun c := Matrix.single i j c
  map_add' _ _ := by ext i' j'; by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  map_smul' _ _ := by ext i' j'; by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  cont := continuous_matrix fun i' j' ↦ by
    by_cases hi : i = i' <;> by_cases hj : j = j' <;>
      simp only [Matrix.single_apply, hi, hj, and_self, and_false, false_and, ↓reduceIte]
    exacts [continuous_id, continuous_const, continuous_const, continuous_const]

@[simp]
private lemma singleCLM2_apply (i j : Fin 2) (c : ℝ) :
    singleCLM2 i j c = Matrix.single i j c := rfl

/-- **2D equivalence theorem** (Section 3.2, Eq. (3.8)): for symmetric `Q` and `C₀fn` on `Fin 2`,
`IsEulerianCovPDESolution` is equivalent to the 3-component scalar system
`IsEulerianCov2DSolution`. -/
theorem isEulerianCovPDESolution_fin_two_iff
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (B : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin m) ℝ)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {C₀fn : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hC₀_symm : ∀ x, (C₀fn x).IsSymm)
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hQ_symm : ∀ x, ∀ t ∈ Icc a b, (Q x t).IsSymm) :
    IsEulerianCovPDESolution u B a b t₀ C₀fn Q ↔
      IsEulerianCov2DSolution u B a b t₀
        (fun x ↦ C₀fn x 0 0) (fun x ↦ C₀fn x 0 1) (fun x ↦ C₀fn x 1 1)
        (fun x t ↦ Q x t 0 0) (fun x t ↦ Q x t 0 1) (fun x t ↦ Q x t 1 1) := by
  constructor
  · intro hQ
    refine ⟨(entryCLM 0 0).continuous.comp_continuousOn hQ.continuousOn,
      (entryCLM 0 1).continuous.comp_continuousOn hQ.continuousOn,
      (entryCLM 1 1).continuous.comp_continuousOn hQ.continuousOn,
      fun x ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hQ.init x),
      fun x ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (hQ.init x),
      fun x ↦ congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) (hQ.init x),
      fun x t ht ↦ ?_⟩
    obtain ⟨DQ_x, DQ_t, hQf, hQpde⟩ := hQ.hasFDerivAt x t ht
    have hcomp (i j : Fin 2) : HasFDerivAt (uncurry fun x t ↦ Q x t i j)
        (((entryCLM i j).comp DQ_x).coprod ((entryCLM i j).comp DQ_t)) (x, t) := by
      have h := clm_comp_hasFDerivAt (entryCLM i j) hQf
      rwa [ContinuousLinearMap.comp_coprod] at h
    refine ⟨(entryCLM 0 0).comp DQ_x, (entryCLM 0 1).comp DQ_x, (entryCLM 1 1).comp DQ_x,
      (entryCLM 0 0).comp DQ_t, (entryCLM 0 1).comp DQ_t, (entryCLM 1 1).comp DQ_t,
      hcomp 0 0, hcomp 0 1, hcomp 1 1, ?_⟩
    have hsym := (hQ_symm x t (Ioo_subset_Icc_self ht)).apply
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hQpde
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hQpde
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hQpde
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two] at h00 h01 h11
    simp only [ContinuousLinearMap.comp_apply, entryCLM_apply]
    rw [(hsym 1 0).symm] at h00 h11
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro h2D
    have hQ_decom : ∀ x, ∀ t ∈ Icc a b, Q x t =
        Matrix.single 0 0 (Q x t 0 0) + Matrix.single 0 1 (Q x t 0 1) +
        Matrix.single 1 0 (Q x t 0 1) + Matrix.single 1 1 (Q x t 1 1) := fun x t ht ↦ by
      have h10 : Q x t 1 0 = Q x t 0 1 := ((hQ_symm x t ht).apply 1 0).symm
      ext i j; fin_cases i <;> fin_cases j <;> simp [h10]
    refine ⟨?_, fun x ↦ ?_, fun x t ht ↦ ?_⟩
    · have hc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          singleCLM2 0 0 (Q p.1 p.2 0 0) + singleCLM2 0 1 (Q p.1 p.2 0 1) +
          singleCLM2 1 0 (Q p.1 p.2 0 1) + singleCLM2 1 1 (Q p.1 p.2 1 1)) (univ ×ˢ Icc a b) :=
        (((singleCLM2 0 0).continuous.comp_continuousOn h2D.continuousOn_11).add
          ((singleCLM2 0 1).continuous.comp_continuousOn h2D.continuousOn_12)).add
          ((singleCLM2 1 0).continuous.comp_continuousOn h2D.continuousOn_12) |>.add
          ((singleCLM2 1 1).continuous.comp_continuousOn h2D.continuousOn_22)
      exact hc.congr fun p hp ↦ hQ_decom p.1 p.2 hp.2
    · have h10 : Q x t₀ 1 0 = Q x t₀ 0 1 := ((hQ_symm x t₀ ht₀).apply 1 0).symm
      have hc10 : C₀fn x 1 0 = C₀fn x 0 1 := ((hC₀_symm x).apply 1 0).symm
      ext i j; fin_cases i <;> fin_cases j
      · exact h2D.init_11 x
      · exact h2D.init_12 x
      · change Q x t₀ 1 0 = C₀fn x 1 0; rw [h10, hc10]; exact h2D.init_12 x
      · exact h2D.init_22 x
    · obtain ⟨dq₁₁_x, dq₁₂_x, dq₂₂_x, dq₁₁_t, dq₁₂_t, dq₂₂_t, h11, h12, h22,
        hp11, hp12, hp22⟩ := h2D.pde x t ht
      let DQ_x : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
        (singleCLM2 0 0).comp dq₁₁_x + (singleCLM2 0 1).comp dq₁₂_x +
        (singleCLM2 1 0).comp dq₁₂_x + (singleCLM2 1 1).comp dq₂₂_x
      let DQ_t : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
        (singleCLM2 0 0).comp dq₁₁_t + (singleCLM2 0 1).comp dq₁₂_t +
        (singleCLM2 1 0).comp dq₁₂_t + (singleCLM2 1 1).comp dq₂₂_t
      have hcomb : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          singleCLM2 0 0 (Q p.1 p.2 0 0) + singleCLM2 0 1 (Q p.1 p.2 0 1) +
          singleCLM2 1 0 (Q p.1 p.2 0 1) + singleCLM2 1 1 (Q p.1 p.2 1 1))
          (DQ_x.coprod DQ_t) (x, t) := by
        have hsum := hasFDerivAt_fun_add_tvs (hasFDerivAt_fun_add_tvs (hasFDerivAt_fun_add_tvs
          (clm_comp_hasFDerivAt (singleCLM2 0 0) h11) (clm_comp_hasFDerivAt (singleCLM2 0 1) h12))
          (clm_comp_hasFDerivAt (singleCLM2 1 0) h12)) (clm_comp_hasFDerivAt (singleCLM2 1 1) h22)
        refine hsum.congr_fderiv (ContinuousLinearMap.ext fun ⟨v, s⟩ ↦ Matrix.ext fun i j ↦ ?_)
        simp only [DQ_x, DQ_t, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coprod_apply, map_add, Matrix.add_apply]
        abel
      have hnhds : (univ ×ˢ Icc a b : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) ∈ 𝓝 (x, t) :=
        Filter.mem_of_superset (prod_mem_nhds univ_mem (Icc_mem_nhds ht.1 ht.2)) subset_rfl
      have hQf : HasFDerivAt (uncurry Q) (DQ_x.coprod DQ_t) (x, t) :=
        hcomb.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun p hp ↦
          hQ_decom p.1 p.2 hp.2)
      refine ⟨DQ_x, DQ_t, hQf, ?_⟩
      have h10 : Q x t 1 0 = Q x t 0 1 := ((hQ_symm x t (Ioo_subset_Icc_self ht)).apply 1 0).symm
      have hD10 : diffusionTensor B x t 1 0 = diffusionTensor B x t 0 1 :=
        ((isSymm_diffusionTensor B x t).apply 1 0).symm
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [DQ_x, DQ_t, add_apply, ContinuousLinearMap.comp_apply, singleCLM2_apply,
          Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply,
          Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one,
          and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add]
      · rw [h10]; linarith [hp11]
      · linarith [hp12]
      · rw [h10, hD10]; linarith [hp12]
      · rw [h10]; linarith [hp22]

/-- **Sylvester PSD criterion in 2D** (Section 3.2, line 398): a real `2 × 2` matrix `Q` is
positive semidefinite if and only if `Q.IsSymm`, `0 ≤ Q 0 0`, `0 ≤ Q 1 1`, and
`0 ≤ Q 0 0 * Q 1 1 - Q 0 1 ^ 2`. -/
theorem posSemidef_fin_two_iff (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Q.PosSemidef ↔ Q.IsSymm ∧ 0 ≤ Q 0 0 ∧ 0 ≤ Q 1 1 ∧ 0 ≤ Q 0 0 * Q 1 1 - Q 0 1 ^ 2 := by
  constructor
  · intro hQ
    have hsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
    have h00 : 0 ≤ Q 0 0 := by
      have h := hQ.dotProduct_mulVec_nonneg (Pi.single 0 1)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
    have h11 : 0 ≤ Q 1 1 := by
      have h := hQ.dotProduct_mulVec_nonneg (Pi.single 1 1)
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
    have hdet : 0 ≤ Q 0 0 * Q 1 1 - Q 0 1 ^ 2 := by
      have h := hQ.det_nonneg
      rw [Matrix.det_fin_two, (hsymm.apply 1 0).symm] at h
      nlinarith [sq (Q 0 1)]
    exact ⟨hsymm, h00, h11, hdet⟩
  · rintro ⟨hsymm, h00, h11, hdet⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun x ↦ ?_⟩
    have h10 : Q 1 0 = Q 0 1 := (hsymm.apply 1 0).symm
    have hquad : star x ⬝ᵥ Q *ᵥ x =
        Q 0 0 * x 0 ^ 2 + 2 * Q 0 1 * x 0 * x 1 + Q 1 1 * x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, h10]
      ring
    rw [hquad]
    rcases eq_or_lt_of_le h00 with h00_eq | h00_pos
    · have h01_sq : Q 0 1 ^ 2 ≤ 0 := by rw [← h00_eq] at hdet; linarith
      have h01 : Q 0 1 = 0 := sq_eq_zero_iff.mp (le_antisymm h01_sq (sq_nonneg _))
      rw [← h00_eq, h01]
      nlinarith [sq_nonneg (x 1)]
    · have hmul : 0 ≤ Q 0 0 * (Q 0 0 * x 0 ^ 2 + 2 * Q 0 1 * x 0 * x 1 + Q 1 1 * x 1 ^ 2) := by
        have hid : Q 0 0 * (Q 0 0 * x 0 ^ 2 + 2 * Q 0 1 * x 0 * x 1 + Q 1 1 * x 1 ^ 2) =
            (Q 0 0 * x 0 + Q 0 1 * x 1) ^ 2 + (Q 0 0 * Q 1 1 - Q 0 1 ^ 2) * x 1 ^ 2 := by ring
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hmul h00_pos

end EulerianTransportPDE

/-! ### 3. Moment-Based vFTLE and Dominant Spreading Direction -/

section MomentVFTLE

variable {d : ℕ}

/-- Moment-based variance FTLE `μ_0^T = |T|⁻¹ log √(λ_max(ε² C_T))` (Eq. (3.9)). -/
noncomputable def momentVFTLE [NeZero d] (ε : ℝ) (C_T : Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) : ℝ :=
  covMatrixVFTLE ((ε ^ 2) • C_T) T

/-- Unfolded definition of `momentVFTLE`. -/
theorem momentVFTLE_def [NeZero d] (ε : ℝ) (C_T : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) :
    momentVFTLE ε C_T T = covMatrixVFTLE ((ε ^ 2) • C_T) T := by
  rw [momentVFTLE]

/-- Normalized moment-based vFTLE `\hat{μ}_0^T = |T|⁻¹ log √(λ_max(C_T))` (Eq. (3.10)). -/
noncomputable def normalizedMomentVFTLE [NeZero d] (C_T : Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) : ℝ :=
  covMatrixVFTLE C_T T

/-- Unfolded definition of `normalizedMomentVFTLE`. -/
theorem normalizedMomentVFTLE_def [NeZero d] (C_T : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) :
    normalizedMomentVFTLE C_T T = covMatrixVFTLE C_T T := by
  rw [normalizedMomentVFTLE]

/-- Existence of a unit eigenvector associated with the largest eigenvalue `λ_max(C_T)`
(Section 3.3, line 437). -/
theorem exists_dominantSpreading_eigenvector [NeZero d]
    {C_T : Matrix (Fin d) (Fin d) ℝ} (hC : C_T.IsHermitian) :
    ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
      C_T.toEuclideanLin e = (hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩) • e := by
  let k₀ : Fin (Fintype.card (Fin d)) := ⟨0, Fintype.card_pos⟩
  let j₀ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))) k₀
  refine ⟨hC.eigenvectorBasis j₀, hC.eigenvectorBasis.orthonormal.1 j₀, ?_⟩
  have heig := hC.mulVec_eigenvectorBasis j₀
  rw [hC.eigenvalues_apply_equivOfCardEq k₀] at heig
  ext i
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply] using
    congrFun heig i

/-- Positive scaling of the largest eigenvalue `λ_max(c • S) = c * λ_max(S)` for `0 ≤ c`. -/
theorem eigenvalues₀_zero_smul_of_nonneg [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hSc : (c • S).IsHermitian) :
    hSc.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = c * hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  obtain ⟨e, he_norm, he_eig⟩ := exists_dominantSpreading_eigenvector hS
  obtain ⟨ec, hec_norm, hec_eig⟩ := exists_dominantSpreading_eigenvector hSc
  have htoLin : (c • S).toEuclideanLin = c • S.toEuclideanLin := by
    ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
  have hlo : c * hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      hSc.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    simpa only [htoLin, LinearMap.smul_apply, real_inner_smul_right, he_eig,
      real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one] using
      hSc.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq e
  have hup : hSc.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      c * hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hray := hS.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq ec
    have hdot : c * ⟪ec, S.toEuclideanLin ec⟫_ℝ = hSc.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [← real_inner_smul_right, ← LinearMap.smul_apply, ← htoLin, hec_eig,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hec_norm, one_pow, mul_one]
    rw [← hdot]
    simpa only [hec_norm, one_pow, mul_one] using mul_le_mul_of_nonneg_left hray hc
  exact le_antisymm hup hlo

/-- Scaling law for `covMatrixVFTLE` under positive scalar multiplication `c • S` (`0 < c`,
`0 < λ_max(S)`). -/
theorem covMatrixVFTLE_smul_pos [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (hS_pos : 0 < hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩)
    {c : ℝ} (hc : 0 < c) (T : ℝ) :
    covMatrixVFTLE (c • S) T = covMatrixVFTLE S T + (|T|)⁻¹ * Real.log (Real.sqrt c) := by
  have hSc : (c • S).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
      (Matrix.isHermitian_iff_isSymm.mp hS).eq]
  rw [covMatrixVFTLE_eq_of_isHermitian hSc T, covMatrixVFTLE_eq_of_isHermitian hS T,
    eigenvalues₀_zero_smul_of_nonneg hS hc.le hSc, Real.sqrt_mul hc.le,
    Real.log_mul (Real.sqrt_pos.mpr hc).ne' (Real.sqrt_pos.mpr hS_pos).ne']
  ring

/-- **Noise-amplitude log shift** (Section 3.3, line 433): for `0 < ε`, symmetric `C_T`, and
`0 < λ_max(C_T)`, `momentVFTLE ε C_T T = normalizedMomentVFTLE C_T T + (|T|)⁻¹ * log ε`. -/
theorem momentVFTLE_eq_normalizedMomentVFTLE_add [NeZero d]
    {C_T : Matrix (Fin d) (Fin d) ℝ} (hC : C_T.IsHermitian)
    (hC_pos : 0 < hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩)
    {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    momentVFTLE ε C_T T = normalizedMomentVFTLE C_T T + (|T|)⁻¹ * Real.log ε := by
  rw [momentVFTLE_def, normalizedMomentVFTLE_def,
    covMatrixVFTLE_smul_pos hC hC_pos (sq_pos_of_pos hε) T, Real.sqrt_sq hε.le]

end MomentVFTLE

/-! ### 4. Connection with Deterministic Deformation and Diffusion Monotonicity -/

section LinftyOpBridge

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_entry_of_linftyOp {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    ∀ i j : Fin n, HasDerivAt (fun τ ↦ f τ i j) (f' i j) t := fun i j ↦
  ({ toFun := fun M ↦ M i j
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     cont := continuous_id.matrix_elem i j } :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf

end LinftyOpBridge

section DeformationConnection

open scoped Matrix.Norms.L2Operator

variable {d m : ℕ}

/-- **Initial-covariance recovery** (Eq. (3.11)): when diffusion is identically zero (`B = 0`)
and `C₀ = α • 1`, `charCovSol` equals `α • (F * Fᵀ)` where `F` is the flow deformation gradient
`jacMatrix (fun x ↦ detFlow u a b t₀ x t₁) x₀`. -/
theorem charCovSol_zero_diff_isotropic_init
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b K t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ 1 (fun x ↦ u x τ))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    charCovSol u (0 : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
        a b (ht₀.1.trans ht₀.2) t₀ (α • (1 : Matrix (Fin d) (Fin d) ℝ)) x₀ t₁ =
      α • (jacMatrix (fun x ↦ detFlow u a b t₀ x t₁) x₀ *
        (jacMatrix (fun x ↦ detFlow u a b t₀ x t₁) x₀)ᵀ) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hD0 : ∀ y s, diffusionTensor
      (0 : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ) y s = 0 := fun y s ↦ by
    simp [diffusionTensor_def]
  rw [charCovSol_def]
  simp_rw [hD0, Matrix.mul_zero, Matrix.zero_mul, intervalIntegral.integral_zero, add_zero]
  rw [variationalMat_eq_jacMatrix_detFlow ht₀ ht₁ hu_cont hu_smooth hFu_cont hu_lip x₀]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

private lemma eigenvalues₀_zero_mul_transpose_self_eq [NeZero d]
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : IsUnit F) :
    ∃ hFFt : (F * Fᵀ).IsHermitian,
      0 < hFFt.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∧
      hFFt.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        (posSemidef_cauchyGreenTensor F).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hFFt : (F * Fᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have heq : hFFt.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (posSemidef_cauchyGreenTensor F).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have h1 : hFFt.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = ‖Fᵀ‖ ^ 2 := by
      convert (Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self Fᵀ).symm using 2
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have h2 : (posSemidef_cauchyGreenTensor F).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        ‖F‖ ^ 2 := by
      convert (Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self F).symm using 2
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, cauchyGreenTensor_def]
    have hn : ‖Fᵀ‖ = ‖F‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
        ContinuousLinearMap.adjoint.norm_map]
    rw [h1, hn, ← h2]
  exact ⟨hFFt, heq ▸ eigenvalues₀_cauchyGreenTensor_pos hF ⟨0, Fintype.card_pos⟩, heq⟩

/-- **Recovery of deterministic FTLE from isotropic initial covariance** (Proposition 3.6,
Eq. (3.12)): for zero diffusion, `C₀ = α • 1` (`0 < α`), and `t₀, t₁ ∈ [a, b]`,
`normalizedMomentVFTLE (charCovSol u 0 ... t₁) (t₁ - t₀) = detFTLE u ... x₀ + |t₁ - t₀|⁻¹ log √α`.
-/
theorem normalizedMomentVFTLE_zero_diff_isotropic_eq_detFTLE_add [NeZero d]
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b K t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hu_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ 1 (fun x ↦ u x τ))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    {α : ℝ} (hα : 0 < α) (x₀ : EuclideanSpace ℝ (Fin d)) :
    normalizedMomentVFTLE
        (charCovSol u (0 : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
          a b (ht₀.1.trans ht₀.2) t₀ (α • (1 : Matrix (Fin d) (Fin d) ℝ)) x₀ t₁)
        (t₁ - t₀) =
      detFTLE u a b t₀ t₁ x₀ + (|t₁ - t₀|)⁻¹ * Real.log (Real.sqrt α) := by
  let F := jacMatrix (fun x ↦ detFlow u a b t₀ x t₁) x₀
  have hF_unit : IsUnit F := by
    dsimp only [F]
    rw [← variationalMat_eq_jacMatrix_detFlow ht₀ ht₁ hu_cont hu_smooth hFu_cont hu_lip x₀]
    exact isUnit_variationalMat ht₀ hu_cont hFu_cont hu_lip x₀ t₁ t₀
  obtain ⟨hFFt, hFFt_pos, hFFt_eq⟩ := eigenvalues₀_zero_mul_transpose_self_eq F hF_unit
  rw [charCovSol_zero_diff_isotropic_init ht₀ ht₁ hu_cont hu_smooth hFu_cont hu_lip α x₀,
    normalizedMomentVFTLE_def, covMatrixVFTLE_smul_pos hFFt hFFt_pos hα (t₁ - t₀),
    covMatrixVFTLE_eq_of_isHermitian hFFt (t₁ - t₀), hFFt_eq, detFTLE_def]

private lemma continuous_variationalMat_right
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₁ : ℝ) :
    Continuous (fun s ↦ variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_l2Op_of_entries <|
    hasDerivAt_entry_of_linftyOp
      (hasDerivAt_variationalMat_right ht₀ hu_cont hFu_cont hu_lip x₀ t₁ s)).continuousAt

private lemma intervalIntegrable_variationalMat_mul_transpose
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a b K t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₁ r₁ r₂ : ℝ) :
    IntervalIntegrable (fun s ↦
      variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s *
        (variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s)ᵀ) volume r₁ r₂ := by
  have hV_cont := continuous_variationalMat_right ht₀ hu_cont hFu_cont hu_lip x₀ t₁
  rw [Matrix.intervalIntegrable_iff_forall_intervalIntegrable_apply]
  intro i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact (continuous_finsetSum Finset.univ fun k _ ↦
    (hV_cont.matrix_elem i k).mul (hV_cont.matrix_elem j k)).intervalIntegrable r₁ r₂

private lemma intervalIntegrable_variationalMat_mul_diff_mul_transpose
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc a b))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun s ↦
      variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s *
        diffusionTensor B (detFlow u a b t₀ x₀ s) s *
        (variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s)ᵀ) volume t₀ t₁ := by
  have hV_cont := continuous_variationalMat_right ht₀ hu_cont hFu_cont hu_lip x₀ t₁
  have hB_uIcc : ContinuousOn (fun s ↦ B (detFlow u a b t₀ x₀ s) s) (uIcc t₀ t₁) :=
    (hB_cont.comp ((continuousOn_detFlow ht₀ hu_cont hu_lip x₀).prodMk continuousOn_id)
      fun _ hs ↦ ⟨mem_univ _, hs⟩).mono (uIcc_subset_Icc ht₀ ht₁)
  rw [Matrix.intervalIntegrable_iff_forall_intervalIntegrable_apply]
  intro i j
  have hcont_ij : ContinuousOn (fun s ↦
      (variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s *
        diffusionTensor B (detFlow u a b t₀ x₀ s) s *
        (variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s)ᵀ) i j) (uIcc t₀ t₁) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, diffusionTensor_apply]
    refine continuousOn_finsetSum Finset.univ fun l _ ↦
      (continuousOn_finsetSum Finset.univ fun r _ ↦ ?_).mul
        (hV_cont.matrix_elem j l).continuousOn
    exact (hV_cont.matrix_elem i r).continuousOn.mul
      (continuousOn_finsetSum Finset.univ fun p _ ↦
        (continuousOn_pi.mp (continuousOn_pi.mp hB_uIcc r) p).mul
          (continuousOn_pi.mp (continuousOn_pi.mp hB_uIcc l) p))
  exact hcont_ij.intervalIntegrable

/-- **Time-integrated deformation Loewner sandwich** (Eq. (3.14)): for zero initial covariance
(`C₀ = 0`), `t₀ ≤ t₁`, and uniform Loewner bounds `dLo • 1 ≤ D(x(s), s) ≤ dHi • 1` on `[t₀, t₁]`,
`charCovSol` is sandwiched between `dLo • ∫ s in t₀..t₁, F(t₁, s) F(t₁, s)ᵀ` and
`dHi • ∫ s in t₀..t₁, F(t₁, s) F(t₁, s)ᵀ`. -/
theorem charCovSol_loewner_sandwich
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ t₁ dLo dHi : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) (ht₀t₁ : t₀ ≤ t₁)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc a b))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hD_bounds : ∀ s ∈ Icc t₀ t₁,
      dLo • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ diffusionTensor B (detFlow u a b t₀ x₀ s) s ∧
      diffusionTensor B (detFlow u a b t₀ x₀ s) s ≤ dHi • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    dLo • (∫ s in t₀..t₁,
        variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s *
          (variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s)ᵀ) ≤
      charCovSol u B a b (ht₀.1.trans ht₀.2) t₀ 0 x₀ t₁ ∧
    charCovSol u B a b (ht₀.1.trans ht₀.2) t₀ 0 x₀ t₁ ≤
      dHi • (∫ s in t₀..t₁,
        variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s *
          (variationalMat u a b (ht₀.1.trans ht₀.2) t₀ x₀ t₁ s)ᵀ) := by
  simp_rw [charCovSol_def, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  exact Matrix.smul_intervalIntegral_mul_transpose_le_and_le_smul ht₀t₁
    (intervalIntegrable_variationalMat_mul_transpose ht₀ hu_cont hFu_cont hu_lip x₀ t₁ t₀ t₁)
    (intervalIntegrable_variationalMat_mul_diff_mul_transpose ht₀ ht₁ hu_cont hFu_cont hu_lip
      hB_cont x₀)
    hD_bounds

/-- **Monotonicity with respect to diffusion (Loewner order)** (Proposition 3.7): if
`D₁(x(s), s) ≤ D₂(x(s), s)` for `s ∈ [t₀, t₁]`, then
`charCovSol u B₁ ... 0 x₀ t₁ ≤ charCovSol u B₂ ... 0 x₀ t₁`. -/
theorem charCovSol_mono_diffusion
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B₁ B₂ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) (ht₀t₁ : t₀ ≤ t₁)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB₁_cont : ContinuousOn (uncurry B₁) (univ ×ˢ Icc a b))
    (hB₂_cont : ContinuousOn (uncurry B₂) (univ ×ˢ Icc a b))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hD : ∀ s ∈ Icc t₀ t₁,
      diffusionTensor B₁ (detFlow u a b t₀ x₀ s) s ≤
        diffusionTensor B₂ (detFlow u a b t₀ x₀ s) s) :
    charCovSol u B₁ a b (ht₀.1.trans ht₀.2) t₀ 0 x₀ t₁ ≤
      charCovSol u B₂ a b (ht₀.1.trans ht₀.2) t₀ 0 x₀ t₁ := by
  simp_rw [charCovSol_def, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  exact Matrix.intervalIntegral_mul_mul_transpose_mono_loewner ht₀t₁ _
    (intervalIntegrable_variationalMat_mul_diff_mul_transpose ht₀ ht₁ hu_cont hFu_cont hu_lip
      hB₁_cont x₀)
    (intervalIntegrable_variationalMat_mul_diff_mul_transpose ht₀ ht₁ hu_cont hFu_cont hu_lip
      hB₂_cont x₀)
    hD

/-- **Monotonicity with respect to diffusion (largest eigenvalue)** (Proposition 3.7): if
`D₁(x(s), s) ≤ D₂(x(s), s)` for `s ∈ [t₀, t₁]`, then `λ_max(C₁(t₁; x₀)) ≤ λ_max(C₂(t₁; x₀))`. -/
theorem eigenvalues₀_zero_charCovSol_mono [NeZero d]
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B₁ B₂ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) (ht₀t₁ : t₀ ≤ t₁)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB₁_cont : ContinuousOn (uncurry B₁) (univ ×ˢ Icc a b))
    (hB₂_cont : ContinuousOn (uncurry B₂) (univ ×ˢ Icc a b))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hD : ∀ s ∈ Icc t₀ t₁,
      diffusionTensor B₁ (detFlow u a b t₀ x₀ s) s ≤
        diffusionTensor B₂ (detFlow u a b t₀ x₀ s) s) :
    (isHermitian_charCovSol u B₁ a b (ht₀.1.trans ht₀.2) t₀ Matrix.isSymm_zero x₀ t₁).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤
      (isHermitian_charCovSol u B₂ a b (ht₀.1.trans ht₀.2) t₀ Matrix.isSymm_zero x₀ t₁).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ :=
  (isHermitian_charCovSol u B₁ a b _ t₀ Matrix.isSymm_zero x₀ t₁).eigenvalues₀_le_eigenvalues₀
    (isHermitian_charCovSol u B₂ a b _ t₀ Matrix.isSymm_zero x₀ t₁)
    (charCovSol_mono_diffusion ht₀ ht₁ ht₀t₁ hu_cont hFu_cont hu_lip hB₁_cont hB₂_cont x₀ hD)
    ⟨0, Fintype.card_pos⟩

/-- **Monotonicity of normalized moment-vFTLE with respect to diffusion** (for `0 < λ_max(C₁)`). -/
theorem normalizedMomentVFTLE_charCovSol_mono_diffusion [NeZero d]
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B₁ B₂ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {a b K t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht₁ : t₁ ∈ Icc a b) (ht₀t₁ : t₀ ≤ t₁)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc a b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc a b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB₁_cont : ContinuousOn (uncurry B₁) (univ ×ˢ Icc a b))
    (hB₂_cont : ContinuousOn (uncurry B₂) (univ ×ˢ Icc a b))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hD : ∀ s ∈ Icc t₀ t₁,
      diffusionTensor B₁ (detFlow u a b t₀ x₀ s) s ≤
        diffusionTensor B₂ (detFlow u a b t₀ x₀ s) s)
    (hpos : 0 < (isHermitian_charCovSol u B₁ a b (ht₀.1.trans ht₀.2) t₀
      Matrix.isSymm_zero x₀ t₁).eigenvalues₀ ⟨0, Fintype.card_pos⟩) (T : ℝ) :
    normalizedMomentVFTLE (charCovSol u B₁ a b (ht₀.1.trans ht₀.2) t₀ 0 x₀ t₁) T ≤
      normalizedMomentVFTLE (charCovSol u B₂ a b (ht₀.1.trans ht₀.2) t₀ 0 x₀ t₁) T := by
  have h1 := isHermitian_charCovSol u B₁ a b (ht₀.1.trans ht₀.2) t₀ Matrix.isSymm_zero x₀ t₁
  have h2 := isHermitian_charCovSol u B₂ a b (ht₀.1.trans ht₀.2) t₀ Matrix.isSymm_zero x₀ t₁
  rw [normalizedMomentVFTLE_def, covMatrixVFTLE_eq_of_isHermitian h1 T,
    normalizedMomentVFTLE_def, covMatrixVFTLE_eq_of_isHermitian h2 T]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (Real.sqrt_pos.mpr hpos)
    (Real.sqrt_le_sqrt (eigenvalues₀_zero_charCovSol_mono ht₀ ht₁ ht₀t₁ hu_cont hFu_cont hu_lip
      hB₁_cont hB₂_cont x₀ hD))) (inv_nonneg.mpr (abs_nonneg T))

end DeformationConnection

/-! ### 5. Relation with Stochastic Sensitivity -/

section StochasticSensitivity

variable {d m : ℕ}

/-- Directional variance `Var(n · η_T)` of a random displacement `η_T` along `n ∈ ℝᵈ`. -/
noncomputable def projectedDisplacementVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η_T : Ω → EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Var[fun ω ↦ ⟪n, η_T ω⟫_ℝ; P]

/-- Unfolded definition of `projectedDisplacementVar`. -/
theorem projectedDisplacementVar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η_T : Ω → EuclideanSpace ℝ (Fin d)) (n : EuclideanSpace ℝ (Fin d)) :
    projectedDisplacementVar P η_T n = Var[fun ω ↦ ⟪n, η_T ω⟫_ℝ; P] := by
  rw [projectedDisplacementVar]

/-- **Directional variance equals Rayleigh quotient of the covariance matrix** (Section 3.6,
line 560): `Var(n · η_T) = ⟨n, Cov(η_T) n⟩`. -/
theorem projectedDisplacementVar_eq_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η_T : Ω → EuclideanSpace ℝ (Fin d)} (hη : MemLp η_T 2 P)
    (n : EuclideanSpace ℝ (Fin d)) :
    projectedDisplacementVar P η_T n =
      ⟪n, (TauCeti.covMatrix (P.map η_T)).toEuclideanLin n⟫_ℝ := by
  have hmeas : AEMeasurable η_T P := hη.aestronglyMeasurable.aemeasurable
  have hmap_mem : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (P.map η_T) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas).mpr hη
  have hfin : IsFiniteMeasure (P.map η_T) := inferInstance
  have hbilin := TauCeti.covarianceBilin_eq_covMatrix (P.map η_T) hmap_mem n n
  rw [← hbilin, covarianceBilin_apply_eq_cov hmap_mem n n]
  have hinner_meas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪n, z⟫_ℝ) (P.map η_T) :=
    (innerSL ℝ n).continuous.aestronglyMeasurable
  have hcomp_meas : AEMeasurable (fun ω ↦ ⟪n, η_T ω⟫_ℝ) P :=
    (innerSL ℝ n).continuous.measurable.comp_aemeasurable hmeas
  rw [projectedDisplacementVar_def, covariance_map hinner_meas hinner_meas hmeas]
  exact (covariance_self hcomp_meas).symm

/-- Scalar stochastic sensitivity squared `S² = sup_{‖n‖ = 1} ⟨n, C_T n⟩` (Section 3.6,
lines 561–573). -/
noncomputable def scalarSensitivitySq (C_T : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup ((fun n : EuclideanSpace ℝ (Fin d) ↦ ⟪n, C_T.toEuclideanLin n⟫_ℝ) '' Metric.sphere 0 1)

/-- Unfolded definition of `scalarSensitivitySq`. -/
theorem scalarSensitivitySq_def (C_T : Matrix (Fin d) (Fin d) ℝ) :
    scalarSensitivitySq C_T =
      sSup ((fun n : EuclideanSpace ℝ (Fin d) ↦ ⟪n, C_T.toEuclideanLin n⟫_ℝ) ''
        Metric.sphere 0 1) := by
  rw [scalarSensitivitySq]

/-- **Scalar sensitivity equals largest eigenvalue** (Section 3.6, Proposition lines 572–580):
for `[NeZero d]` and symmetric `C_T`, `S² = λ_max(C_T)`. -/
theorem scalarSensitivitySq_eq_eigenvalues₀_zero [NeZero d]
    {C_T : Matrix (Fin d) (Fin d) ℝ} (hC : C_T.IsHermitian) :
    scalarSensitivitySq C_T = hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  obtain ⟨e, he_norm, he_eig⟩ := exists_dominantSpreading_eigenvector hC
  have he_val : ⟪e, C_T.toEuclideanLin e⟫_ℝ = hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rw [he_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
  have hmem : hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ∈
      (fun n : EuclideanSpace ℝ (Fin d) ↦ ⟪n, C_T.toEuclideanLin n⟫_ℝ) '' Metric.sphere 0 1 :=
    ⟨e, mem_sphere_zero_iff_norm.mpr he_norm, he_val⟩
  have hle : ∀ r ∈ (fun n : EuclideanSpace ℝ (Fin d) ↦ ⟪n, C_T.toEuclideanLin n⟫_ℝ) ''
      Metric.sphere 0 1, r ≤ hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    rintro _ ⟨n, hn, rfl⟩
    simpa only [mem_sphere_zero_iff_norm.mp hn, one_pow, mul_one] using
      hC.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq n
  rw [scalarSensitivitySq_def]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem)

/-- **Supremum of projected displacement variance for a linearized displacement** (Section 3.6,
lines 560–580): `sup_{‖n‖ = 1} Var(n · η_T) = λ_max(C_T)` on `[0, b]`. -/
theorem sSup_projectedDisplacementVar_eq_eigenvalues₀_zero [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {b K : ℝ} (hb : 0 ≤ b)
    (hu_cont : ContinuousOn (uncurry u) (univ ×ˢ Icc 0 b))
    (hFu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ u x p.1) p.2) (Icc 0 b ×ˢ univ))
    (hu_lip : ∀ τ ∈ Icc 0 b, ∀ x y, ‖u x τ - u y τ‖ ≤ K * ‖x - y‖)
    (hB_cont : ContinuousOn (uncurry B) (univ ×ˢ Icc 0 b))
    {x₀ : EuclideanSpace ℝ (Fin d)} {η : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : IsLinearizedDisplacement ℱ W P hW u B 0 b hb 0 x₀ η)
    {T : ℝ≥0} (hT : (T : ℝ) ≤ b) :
    sSup ((fun n : EuclideanSpace ℝ (Fin d) ↦ projectedDisplacementVar P (η T) n) ''
        Metric.sphere 0 1) =
      (isHermitian_charCovSol u B 0 b hb 0 Matrix.isSymm_zero x₀ T).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  have := hW.isProbabilityMeasure
  have hcov := covMatrix_linearizedDisplacement_eq_charCovSol hW_cont hb hu_cont hFu_cont hu_lip
    hB_cont hη hT
  have himg : ((fun n : EuclideanSpace ℝ (Fin d) ↦ projectedDisplacementVar P (η T) n) ''
      Metric.sphere 0 1) =
      (fun n : EuclideanSpace ℝ (Fin d) ↦
        ⟪n, (charCovSol u B 0 b hb 0 0 x₀ T).toEuclideanLin n⟫_ℝ) '' Metric.sphere 0 1 :=
    Set.image_congr fun n _ ↦ by rw [projectedDisplacementVar_eq_rayleigh (hη.memLp T) n, hcov]
  rw [himg]
  exact scalarSensitivitySq_eq_eigenvalues₀_zero
    (isHermitian_charCovSol u B 0 b hb 0 Matrix.isSymm_zero x₀ T)

/-- **Normalized moment-vFTLE in terms of scalar stochastic sensitivity** (Section 3.6,
Proposition lines 572–580): `\hat{μ}_0^T = |T|⁻¹ log √(S²)`. -/
theorem normalizedMomentVFTLE_eq_scalarSensitivitySq [NeZero d]
    {C_T : Matrix (Fin d) (Fin d) ℝ} (hC : C_T.IsHermitian) (T : ℝ) :
    normalizedMomentVFTLE C_T T = (|T|)⁻¹ * Real.log (Real.sqrt (scalarSensitivitySq C_T)) := by
  rw [normalizedMomentVFTLE_def, covMatrixVFTLE_eq_of_isHermitian hC T,
    scalarSensitivitySq_eq_eigenvalues₀_zero hC]

end StochasticSensitivity

end Papers.arxiv_2606_19681
