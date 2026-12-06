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

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Statistics.Asymptotic.MEstimator
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Papers.arxiv_2605_13284.FisherConsistency
public import Papers.arxiv_2605_13284.Model
public import Papers.arxiv_2605_13284.UniformConvergence
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Consistency and Asymptotic Normality Under Parameter Identifiability

Formalizes Appendix B.3 (`sec:thm_identifiablity`, lines 1322–1398; proofs lines 1505–1609) of
Cen et al. (`arXiv:2605.13284v1`) under `Γ* = {γ₀}`: `AssIdentify`, `AssRegPsi`, `AssFiniVar`,
`AssSmooth`, `covMatrix_map_eq_secondMoment_of_integral_eq_zero`,
`continuousOn_popHessian_of_assSmooth`, `hasFDerivAt_popGrad_of_assSmooth`,
`consistency_identifiable`, `consistency_identifiable_of_tendsto_norm`,
`asymptotic_normality_identifiable`, and `asymptotic_normality_identifiable_of_fast_opt` (see
`IdentifiableWitness.lean` for `exists_identifiable_asymptotics_witness`).

## Formalization notes

* Assumptions `ass: reg_psi` (`arxiv_main.tex:1335-1341`, domination clause `%`-commented at lines
  1339–1340) and `ass: smooth` (`arxiv_main.tex:1352-1358`, domination clause `%`-commented at
  line 1356) omit measurability in `obs` and uniform integrable dominating envelopes (`D`, `D'`)
  invoked via the extreme value theorem in the proofs (`arxiv_main.tex:1507-1508, 1575`). Both
  `AssRegPsi` and `AssSmooth` repair these Case-1 omissions; see `EnvelopeErrata.lean` and
  `README.md#formalization-notes`.
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2605_13284

/-! ### 1. Regularity Assumptions and Differentiation Under the Integral -/

section GenAssumptions
variable {E Θ B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {d L K r : ℕ}

/-- **Assumption `ass: identify` (Identifiability, lines 1330–1332)**:
`γ₀ ∈ Γ` is the unique zero of `popGrad M μ` on `Γ`. -/
def AssIdentify (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set E) (γ₀ : E) : Prop :=
  γ₀ ∈ Γ ∧ ∀ γ ∈ Γ, popGrad M μ γ = 0 ↔ γ = γ₀
theorem assIdentify_def (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set E) (γ₀ : E) :
    AssIdentify M μ Γ γ₀ = (γ₀ ∈ Γ ∧ ∀ γ ∈ Γ, popGrad M μ γ = 0 ↔ γ = γ₀) := by rfl
@[simp] theorem assIdentify_iff {M : ContinuousPerturbModel E Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set E} {γ₀ : E} :
    AssIdentify M μ Γ γ₀ ↔ γ₀ ∈ Γ ∧ ∀ γ ∈ Γ, popGrad M μ γ = 0 ↔ γ = γ₀ := by rfl

/-- **Assumption `ass: reg_psi` (Regularity on `ψ`, lines 1335–1341)**:
`sampleScoreDiff M · z` is continuous on `Γ`, measurable in `z`, and uniformly dominated. -/
def AssRegPsi [MeasurableSpace E] (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set E) : Prop :=
  (∀ z, ContinuousOn (fun γ ↦ sampleScoreDiff M γ z) Γ) ∧ (∀ γ ∈ Γ, Measurable
    (fun z ↦ sampleScoreDiff M γ z)) ∧ (∃ D : PerturbTrainingObs d L K r → ℝ,
      Integrable D μ ∧ ∀ γ ∈ Γ, ∀ z, ‖sampleScoreDiff M γ z‖ ≤ D z)
theorem assRegPsi_def [MeasurableSpace E] (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set E) : AssRegPsi M μ Γ =
      ((∀ z, ContinuousOn (fun γ ↦ sampleScoreDiff M γ z) Γ) ∧ (∀ γ ∈ Γ, Measurable
        (fun z ↦ sampleScoreDiff M γ z)) ∧ (∃ D : PerturbTrainingObs d L K r → ℝ,
          Integrable D μ ∧ ∀ γ ∈ Γ, ∀ z, ‖sampleScoreDiff M γ z‖ ≤ D z)) := by rfl
@[simp] theorem assRegPsi_iff [MeasurableSpace E] {M : ContinuousPerturbModel E Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set E} : AssRegPsi M μ Γ ↔
      (∀ z, ContinuousOn (fun γ ↦ sampleScoreDiff M γ z) Γ) ∧ (∀ γ ∈ Γ, Measurable
        (fun z ↦ sampleScoreDiff M γ z)) ∧ (∃ D : PerturbTrainingObs d L K r → ℝ,
          Integrable D μ ∧ ∀ γ ∈ Γ, ∀ z, ‖sampleScoreDiff M γ z‖ ≤ D z) := by rfl
end GenAssumptions

section EucAssumptions
variable {Θ B : Type*} {p d L K r : ℕ}

/-- **Assumption `ass: fini_var` (Finite variance, lines 1345–1347)**:
at `γ₀`, `sampleScoreDiff M γ₀` is in `L²(μ)` with positive-definite covariance matrix. -/
def AssFiniVar (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ₀ : EuclideanSpace ℝ (Fin p)) : Prop :=
  MemLp (sampleScoreDiff M γ₀) 2 μ ∧ (TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀))).PosDef
theorem assFiniVar_def (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ₀ : EuclideanSpace ℝ (Fin p)) :
    AssFiniVar M μ γ₀ = (MemLp (sampleScoreDiff M γ₀) 2 μ ∧
      (TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀))).PosDef) := by rfl
@[simp] theorem assFiniVar_iff {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {γ₀ : EuclideanSpace ℝ (Fin p)} :
    AssFiniVar M μ γ₀ ↔ MemLp (sampleScoreDiff M γ₀) 2 μ ∧
      (TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀))).PosDef := by rfl

/-- Entrywise covariance identification `Σ(γ₀) = 𝔼[ψ(γ₀; ·) ψ(γ₀; ·)ᵀ]` when `𝔼[ψ(γ₀; ·)] = 0`. -/
theorem covMatrix_map_eq_secondMoment_of_integral_eq_zero
    {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} [IsProbabilityMeasure μ]
    {γ₀ : EuclideanSpace ℝ (Fin p)} (hLp : MemLp (sampleScoreDiff M γ₀) 2 μ)
    (hmean : ∫ z, sampleScoreDiff M γ₀ z ∂μ = 0) (a b : Fin p) :
    TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀)) a b =
      ∫ z, sampleScoreDiff M γ₀ z a * sampleScoreDiff M γ₀ z b ∂μ := by
  have hproj (j : Fin p) := (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hLp
  have h0 (j : Fin p) : ∫ z, sampleScoreDiff M γ₀ z j ∂μ = 0 := by
    simpa [hmean] using (EuclideanSpace.proj j).integral_comp_comm (hLp.integrable one_le_two)
  rw [covMatrix_map_apply hLp a b]; change cov[(EuclideanSpace.proj (𝕜 := ℝ) a) ∘
    sampleScoreDiff M γ₀, (EuclideanSpace.proj (𝕜 := ℝ) b) ∘ sampleScoreDiff M γ₀; μ] = _
  rw [covariance_eq_sub (hproj a) (hproj b)]; change (∫ z, sampleScoreDiff M γ₀ z a *
    sampleScoreDiff M γ₀ z b ∂μ) - (∫ z, sampleScoreDiff M γ₀ z a ∂μ) * (∫ z,
    sampleScoreDiff M γ₀ z b ∂μ) = _; rw [h0 a, h0 b, mul_zero, sub_zero]

/-- **Assumption `ass: smooth` (Smoothness, lines 1352–1358)**:
open neighborhood `Γ₀ ⊆ Γ` of `γ₀` where `sampleScoreDiff M · z` has a continuous, measurable,
integrable-dominated Fréchet derivative `ψ'`, and `popHessian M μ γ₀` has invertible matrix. -/
def AssSmooth (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set (EuclideanSpace ℝ (Fin p)))
    (γ₀ : EuclideanSpace ℝ (Fin p)) (Γ₀ : Set (EuclideanSpace ℝ (Fin p))) : Prop :=
  IsOpen Γ₀ ∧ Γ₀ ⊆ Γ ∧ γ₀ ∈ Γ₀ ∧ ∃ ψ' : EuclideanSpace ℝ (Fin p) → PerturbTrainingObs d L K r →
    (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)),
    (∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ) ∧
    (∀ z, ContinuousOn (fun γ ↦ ψ' γ z) Γ₀) ∧ (∀ γ ∈ Γ₀, Measurable (fun z ↦ ψ' γ z)) ∧
    (∃ D' : PerturbTrainingObs d L K r → ℝ, Integrable D' μ ∧ ∀ γ ∈ Γ₀, ∀ z, ‖ψ' γ z‖ ≤ D' z) ∧
    IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian M μ γ₀)).det
theorem assSmooth_def (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set (EuclideanSpace ℝ (Fin p)))
    (γ₀ : EuclideanSpace ℝ (Fin p)) (Γ₀ : Set (EuclideanSpace ℝ (Fin p))) :
    AssSmooth M μ Γ γ₀ Γ₀ = (IsOpen Γ₀ ∧ Γ₀ ⊆ Γ ∧ γ₀ ∈ Γ₀ ∧ ∃ ψ' : EuclideanSpace ℝ (Fin p) →
      PerturbTrainingObs d L K r → (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)),
      (∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ) ∧
      (∀ z, ContinuousOn (fun γ ↦ ψ' γ z) Γ₀) ∧ (∀ γ ∈ Γ₀, Measurable (fun z ↦ ψ' γ z)) ∧
      (∃ D' : PerturbTrainingObs d L K r → ℝ, Integrable D' μ ∧ ∀ γ ∈ Γ₀, ∀ z, ‖ψ' γ z‖ ≤ D' z) ∧
      IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian M μ γ₀)).det) := by rfl
@[simp] theorem assSmooth_iff {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set (EuclideanSpace ℝ (Fin p))}
    {γ₀ : EuclideanSpace ℝ (Fin p)} {Γ₀ : Set (EuclideanSpace ℝ (Fin p))} :
    AssSmooth M μ Γ γ₀ Γ₀ ↔ IsOpen Γ₀ ∧ Γ₀ ⊆ Γ ∧ γ₀ ∈ Γ₀ ∧ ∃ ψ' : EuclideanSpace ℝ (Fin p) →
      PerturbTrainingObs d L K r → (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)),
      (∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ) ∧
      (∀ z, ContinuousOn (fun γ ↦ ψ' γ z) Γ₀) ∧ (∀ γ ∈ Γ₀, Measurable (fun z ↦ ψ' γ z)) ∧
      (∃ D' : PerturbTrainingObs d L K r → ℝ, Integrable D' μ ∧ ∀ γ ∈ Γ₀, ∀ z, ‖ψ' γ z‖ ≤ D' z) ∧
      IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian M μ γ₀)).det := by rfl

/-- Under `AssSmooth`, `popHessian M μ` is continuous on `Γ₀`. -/
theorem continuousOn_popHessian_of_assSmooth
    {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p))}
    {γ₀ : EuclideanSpace ℝ (Fin p)} (hSmooth : AssSmooth M μ Γ γ₀ Γ₀) :
    ContinuousOn (popHessian M μ) Γ₀ := by
  obtain ⟨_, _, _, ψ', hψ'_diff, hψ'_cont, hψ'_meas, ⟨D', hD'_int, hψ'_bd⟩, _⟩ :=
    assSmooth_iff.mp hSmooth
  refine (MeasureTheory.continuousOn_of_dominated (fun γ hγ ↦ (hψ'_meas γ hγ).aestronglyMeasurable)
    (fun γ hγ ↦ ae_of_all μ fun z ↦ hψ'_bd γ hγ z) hD'_int (ae_of_all μ hψ'_cont)).congr
    fun γ hγ ↦ ?_
  rw [popHessian_def]; exact integral_congr_ae (ae_of_all μ fun z ↦ (hψ'_diff γ hγ z).fderiv)

/-- Under `AssRegPsi` and `AssSmooth`, `popGrad M μ` has Fréchet derivative `popHessian M μ γ`
on `Γ₀`. -/
theorem hasFDerivAt_popGrad_of_assSmooth
    {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p))}
    {γ₀ : EuclideanSpace ℝ (Fin p)} (hReg : AssRegPsi M μ Γ)
    (hSmooth : AssSmooth M μ Γ γ₀ Γ₀) {γ : EuclideanSpace ℝ (Fin p)} (hγ : γ ∈ Γ₀) :
    HasFDerivAt (popGrad M μ) (popHessian M μ γ) γ := by
  obtain ⟨_, hψ_meas, ⟨D, hD_int, hψ_bd⟩⟩ := assRegPsi_iff.mp hReg
  obtain ⟨hΓ₀_open, hΓ₀_sub, _, ψ', hψ'_diff, _, hψ'_meas, ⟨D', hD'_int, hψ'_bd⟩, _⟩ :=
    assSmooth_iff.mp hSmooth
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le (hΓ₀_open.mem_nhds hγ)
    (Eventually.mono (hΓ₀_open.mem_nhds hγ) fun x hx ↦
      (hψ_meas x (hΓ₀_sub hx)).aestronglyMeasurable) (hD_int.mono' (hψ_meas γ
    (hΓ₀_sub hγ)).aestronglyMeasurable (ae_of_all μ fun z ↦ hψ_bd γ (hΓ₀_sub hγ) z))
    (hψ'_meas γ hγ).aestronglyMeasurable (ae_of_all μ fun z x hx ↦ hψ'_bd x hx z) hD'_int
    (ae_of_all μ fun z x hx ↦ hψ'_diff x hx z)
  rwa [show popGrad M μ = fun x ↦ ∫ z, sampleScoreDiff M x z ∂μ from funext fun _ ↦
    popGrad_def _ _ _, show popHessian M μ γ = ∫ z, ψ' γ z ∂μ from by
    rw [popHessian_def]; exact integral_congr_ae (ae_of_all μ fun z ↦ (hψ'_diff γ hγ z).fderiv)]
end EucAssumptions

/-! ### 2. Consistency Under Identifiability (`thm: consistency`) -/

section Consistency
private lemma bddAbove_empDiff_image {Ω 𝓏 Θ F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω} {K : Set Θ} {Z : ℕ → Ω → 𝓏}
    {g : Θ → 𝓏 → F} {D : 𝓏 → ℝ} (hD_ω : Integrable (fun ω' ↦ D (Z 0 ω')) P)
    (hg_bd : ∀ γ ∈ K, ∀ z, ‖g γ z‖ ≤ D z) (n : ℕ) (ω : Ω) : BddAbove ((fun γ ↦
      ‖(n : ℝ)⁻¹ • (∑ i : Fin n, g γ (Z i.1 ω)) - ∫ ω', g γ (Z 0 ω') ∂P‖) '' K) := by
  refine ⟨(n : ℝ)⁻¹ * (∑ i : Fin n, D (Z i.1 ω)) + ∫ ω', D (Z 0 ω') ∂P, fun _ ⟨γ, hγ, h⟩ ↦ h ▸ ?_⟩
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _) hD_ω (ae_of_all P fun ω' ↦
      hg_bd γ hγ (Z 0 ω')))))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ hg_bd γ hγ (Z i.1 ω))) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- **Theorem `thm: consistency` (Consistency under identifiability, lines 1382–1385;
proof lines 1506–1544)**: under `AssCompact`, `AssIdentify`, `AssRegPsi`, an approximate
`Z`-estimator `γ_hat` in `Γ` for i.i.d. `Z` with law `μ` converges in probability to `γ₀`. -/
theorem consistency_identifiable {Θ B Ω : Type*} {p d L K r : ℕ} [MeasurableSpace Ω]
    {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set (EuclideanSpace ℝ (Fin p))}
    {γ₀ : EuclideanSpace ℝ (Fin p)} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → PerturbTrainingObs d L K r} {γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hComp : AssCompact M μ Γ) (hId : AssIdentify M μ Γ γ₀) (hReg : AssRegPsi M μ Γ)
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hmap : P.map (Z 0) = μ) (hγ_mem : ∀ n ω, γ_hat n ω ∈ Γ)
    (hZ_est : IsApproxZEstimator atTop (fun _ ↦ P)
      (fun (n : ℕ) ω γ ↦ empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω)) γ_hat) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (γ_hat n ω) γ₀}) atTop (𝓝 0) := by
  obtain ⟨hΓ_comp, _⟩ := assCompact_iff.mp hComp
  obtain ⟨hγ₀_mem, huniq⟩ := assIdentify_iff.mp hId
  obtain ⟨hψ_cont, hψ_meas, ⟨D, hD_int, hψ_bd⟩⟩ := assRegPsi_iff.mp hReg
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have hD_ω : Integrable (fun ω' ↦ D (Z 0 ω')) P :=
    (integrable_map_measure (hmap ▸ hD_int).aestronglyMeasurable hZ0).mp (hmap ▸ hD_int)
  have hpop_eq {γ : EuclideanSpace ℝ (Fin p)} (hγ : γ ∈ Γ) : popGrad M μ γ =
      ∫ ω, sampleScoreDiff M γ (Z 0 ω) ∂P := by
    rw [popGrad_def, ← hmap, integral_map hZ0 (hψ_meas γ hγ).aestronglyMeasurable]
  have _ : CompactSpace ↥Γ := isCompact_iff_compactSpace.mp hΓ_comp
  let Ψ_sub : ↥Γ → EuclideanSpace ℝ (Fin p) := fun γ ↦ popGrad M μ γ.1
  have hid_zero : HasIdentifiableZero Ψ_sub ⟨γ₀, hγ₀_mem⟩ := hasIdentifiableZero_of_compact
    (continuousOn_iff_continuous_domRestrict.mp ((continuousOn_expect_of_dominated hZ0 hψ_cont
      hψ_meas (hmap ▸ hD_int) hψ_bd).congr fun _ hγ ↦ hpop_eq hγ)) ((huniq γ₀ hγ₀_mem).mpr rfl)
    fun γ hne h0 ↦ hne (Subtype.ext ((huniq γ.1 γ.2).mp h0))
  have hZ_sub : IsApproxZEstimator atTop (fun _ ↦ P) (fun (n : ℕ) ω (γ : ↥Γ) ↦
      empiricalEstimatingEq M γ.1 (fun i : Fin n ↦ Z i.1 ω))
      (fun n ω ↦ ⟨γ_hat n ω, hγ_mem n ω⟩) := by
    rw [isApproxZEstimator_iff] at hZ_est ⊢; exact hZ_est
  have hU_bd : ∀ n ω (γ : ↥Γ), ‖empiricalEstimatingEq M γ.1 (fun i : Fin n ↦ Z i.1 ω) -
      Ψ_sub γ‖ ≤ sSup ((fun γ ↦ ‖(n : ℝ)⁻¹ • (∑ i : Fin n, sampleScoreDiff M γ (Z i.1 ω)) -
        ∫ ω', sampleScoreDiff M γ (Z 0 ω') ∂P‖) '' Γ) := fun n ω γ ↦ by
    simpa only [Ψ_sub, empiricalEstimatingEq_def, ← hpop_eq γ.2] using
      le_csSup (bddAbove_empDiff_image hD_ω hψ_bd n ω) ⟨γ.1, γ.2, rfl⟩
  intro ε hε; simpa only [Subtype.dist_eq] using tendsto_measureReal_dist_ge_of_isApproxZEstimator
    hid_zero hZ_sub hU_bd (ulln_tendstoInMeasure_euclidean_fin hΓ_comp
      (fun _ _ hij ↦ hindep.indepFun hij) hident hψ_cont hψ_meas (hmap ▸ hD_int) hψ_bd) hε

/-- Measurable-residual corollary of `consistency_identifiable` via tail convergence of
`‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖`. -/
theorem consistency_identifiable_of_tendsto_norm {Θ B Ω : Type*} {p d L K r : ℕ} [MeasurableSpace Ω]
    {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set (EuclideanSpace ℝ (Fin p))}
    {γ₀ : EuclideanSpace ℝ (Fin p)} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → PerturbTrainingObs d L K r} {γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hComp : AssCompact M μ Γ) (hId : AssIdentify M μ Γ γ₀) (hReg : AssRegPsi M μ Γ)
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hmap : P.map (Z 0) = μ)
    (hγ_mem : ∀ n ω, γ_hat n ω ∈ Γ) (hmeas : ∀ n : ℕ, Measurable
      (fun ω ↦ ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖))
    (hres : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ ↦ P.real {ω | c ≤
      ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (γ_hat n ω) γ₀}) atTop (𝓝 0) :=
  consistency_identifiable hComp hId hReg hindep hident hmap hγ_mem
    ((isApproxZEstimator_iff_tendsto_of_measurable hmeas).mpr hres)
end Consistency

/-! ### 3. Asymptotic Normality Under Identifiability (`thm: normality`) -/

section AsymptoticNormality
private abbrev Euc (p : ℕ) := EuclideanSpace ℝ (Fin p)
private abbrev Obs := PerturbTrainingObs

private lemma eventually_det_symm_ne_zero {p : ℕ} {H₀ : Euc p →L[ℝ] Euc p}
    (hdet : ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm H₀).det ≠ 0) :
    ∀ᶠ T in 𝓝 H₀, ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T).det ≠ 0 :=
  ((Continuous.matrix_det continuous_id).continuousAt.comp
    Matrix.continuous_toEuclideanCLM_symm.continuousAt).eventually (isOpen_ne.mem_nhds hdet)

private lemma aemeasurable_uncurry_comp {α β γ δ : Type*} [MeasurableSpace α] [MetricSpace β]
    [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [MeasurableSpace γ]
    [TopologicalSpace δ] [TopologicalSpace.PseudoMetrizableSpace δ] [MeasurableSpace δ]
    [BorelSpace δ] {P : Measure α} {s : Set β} (g : β → γ → δ)
    (hg_cont : ∀ z, ContinuousOn (fun x ↦ g x z) s)
    (hg_meas : ∀ x ∈ s, Measurable (fun z ↦ g x z)) {f : α → β} {z : α → γ}
    (hf_mem : ∀ a, f a ∈ s) (hf : AEMeasurable f P) (hz : AEMeasurable z P) :
    AEMeasurable (fun a ↦ g (f a) (z a)) P :=
  (measurable_uncurry_of_continuous_of_measurable
    (fun c ↦ continuousOn_iff_continuous_domRestrict.mp (hg_cont c))
    fun (x : ↥s) ↦ hg_meas x.1 x.2).comp_aemeasurable ((hf.subtype_mk (hfs := hf_mem)).prodMk hz)

private lemma aemeasurable_empEstEq {Θ B Ω : Type*} {p d L K r : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ContinuousPerturbModel (Euc p) Θ B d L K r} {Γ : Set (Euc p)}
    (hψ_cont : ∀ z, ContinuousOn (sampleScoreDiff M · z) Γ)
    (hψ_meas : ∀ γ ∈ Γ, Measurable (sampleScoreDiff M γ)) {Z : ℕ → Ω → Obs d L K r}
    {γ_hat : ℕ → Ω → Euc p} (hZ : ∀ i, AEMeasurable (Z i) P) (hγ_mem : ∀ n ω, γ_hat n ω ∈ Γ)
    (hγ_meas : ∀ n, AEMeasurable (γ_hat n) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)) P :=
  ((Finset.aemeasurable_fun_sum Finset.univ fun (i : Fin n) _ ↦ aemeasurable_uncurry_comp
    (sampleScoreDiff M) hψ_cont hψ_meas (hγ_mem n) (hγ_meas n) (hZ i.1)).const_smul
    (n : ℝ)⁻¹).congr (ae_of_all P fun ω ↦ by simp [empiricalEstimatingEq_def])

private lemma aemeasurable_avgHessian_ball {Θ B Ω : Type*} {p d L K r : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ContinuousPerturbModel (Euc p) Θ B d L K r}
    {Γ₀ : Set (Euc p)} {γ₀ : Euc p} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hball : Metric.closedBall γ₀ δ₀ ⊆ Γ₀)
    (ψ' : Euc p → Obs d L K r → (Euc p →L[ℝ] Euc p)) (hψ'_cont : ∀ z, ContinuousOn (ψ' · z) Γ₀)
    (hψ'_meas : ∀ γ ∈ Γ₀, Measurable (ψ' γ)) {Z : ℕ → Ω → Obs d L K r} {γ_hat : ℕ → Ω → Euc p}
    (hZ : ∀ i, AEMeasurable (Z i) P) (hγ_meas : ∀ n, AEMeasurable (γ_hat n) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ if dist (γ_hat n ω) γ₀ < δ₀ then ∫ t in (0 : ℝ)..1,
      (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' (γ₀ + t • (γ_hat n ω - γ₀)) (Z i.1 ω)
      else popHessian M (P.map (Z 0)) γ₀) P := by
  let u : ↥Γ₀ → _ := fun γ z ↦ ψ' γ.1 z
  have hunc : Measurable (Function.uncurry u) := measurable_uncurry_of_continuous_of_measurable
    (fun z ↦ continuousOn_iff_continuous_domRestrict.mp (hψ'_cont z)) (fun γ ↦ hψ'_meas γ.1 γ.2)
  let pt_raw : ℝ × Euc p → Euc p :=
    fun q ↦ if dist q.2 γ₀ < δ₀ ∧ q.1 ∈ Icc (0 : ℝ) 1 then γ₀ + q.1 • (q.2 - γ₀) else γ₀
  have hpt_mem (q : ℝ × Euc p) : pt_raw q ∈ Γ₀ := by
    dsimp only [pt_raw]; split_ifs with h
    · refine hball (Metric.mem_closedBall.mpr ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.2.2).trans
        (by simpa [dist_eq_norm] using h.1.le)
    · exact hball (Metric.mem_closedBall_self hδ₀.le)
  let pt : ℝ × Euc p → ↥Γ₀ := fun q ↦ ⟨pt_raw q, hpt_mem q⟩
  have hpt_meas : Measurable pt := (Measurable.ite ((measurableSet_lt (continuous_snd.dist
    continuous_const).measurable measurable_const).inter (measurableSet_Icc.preimage
    measurable_fst)) (measurable_const.add (measurable_fst.smul (measurable_snd.sub
    measurable_const))) measurable_const).subtype_mk
  let γt := (hγ_meas n).mk (γ_hat n)
  let Ft : Ω × ℝ → (Euc p →L[ℝ] Euc p) :=
    fun q ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, u (pt (q.2, γt q.1)) ((hZ i.1).mk (Z i.1) q.1)
  have hFt_meas : Measurable Ft := (Finset.measurable_sum Finset.univ fun i _ ↦ hunc.comp
    ((hpt_meas.comp (measurable_snd.prodMk ((hγ_meas n).measurable_mk.comp measurable_fst))).prodMk
    ((hZ i.1).measurable_mk.comp measurable_fst))).const_smul (n : ℝ)⁻¹
  have hs : MeasurableSet {ω | dist (γt ω) γ₀ < δ₀} :=
    measurableSet_lt ((hγ_meas n).measurable_mk.dist measurable_const) measurable_const
  refine (AEStronglyMeasurable.piecewise hs.nullMeasurableSet (((hFt_meas.stronglyMeasurable
    |>.aestronglyMeasurable (μ := P.prod (volume.restrict (Ioc (0 : ℝ) 1)))).integral_prod_right')
    |>.mono_measure Measure.restrict_le_self) (aestronglyMeasurable_const (b := popHessian M
    (P.map (Z 0)) γ₀))).aemeasurable.congr ?_
  filter_upwards [(hγ_meas n).ae_eq_mk, ae_all_iff.mpr fun i : Fin n ↦ (hZ i.1).ae_eq_mk]
    with ω hγω hZω
  have hiff : dist (γ_hat n ω) γ₀ < δ₀ ↔ dist (γt ω) γ₀ < δ₀ := by dsimp only [γt]; rw [hγω]
  by_cases hdist : dist (γt ω) γ₀ < δ₀
  · simp only [piecewise, mem_ofPred_eq, hdist, hiff.mpr hdist, ↓reduceIte,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hraw : pt_raw (t, γt ω) = γ₀ + t • (γ_hat n ω - γ₀) := by
      dsimp only [pt_raw]; split_ifs with h
      · rw [hγω]
      · exact absurd ⟨hdist, ht.1.le, ht.2⟩ h
    dsimp only [Ft, u]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show pt (t, γt ω) = ⟨_, hraw ▸ hpt_mem _⟩ from Subtype.ext hraw, hZω i]
  · simp only [piecewise, mem_ofPred_eq, hdist, hiff.not.mpr hdist, ↓reduceIte]

private lemma tendsto_probReal_avgHessian {Θ B Ω : Type*} {p d L K r : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ContinuousPerturbModel (Euc p) Θ B d L K r}
    {μ : Measure (Obs d L K r)} {Γ₀ : Set (Euc p)} {γ₀ : Euc p} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hΓ₀_open : IsOpen Γ₀) (hball : Metric.closedBall γ₀ δ₀ ⊆ Γ₀)
    (ψ' : Euc p → Obs d L K r → (Euc p →L[ℝ] Euc p))
    (hψ'_diff : ∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ)
    (hψ'_cont : ∀ z, ContinuousOn (ψ' · z) Γ₀) (hψ'_meas : ∀ γ ∈ Γ₀, Measurable (ψ' γ))
    {D' : Obs d L K r → ℝ} (hD'_int : Integrable D' μ) (hψ'_bd : ∀ γ ∈ Γ₀, ∀ z, ‖ψ' γ z‖ ≤ D' z)
    (hH_cont : ContinuousOn (popHessian M μ) Γ₀) {Z : ℕ → Ω → Obs d L K r}
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hmap : P.map (Z 0) = μ)
    {γ_hat : ℕ → Ω → Euc p}
    (hγ_cons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ dist (γ_hat n ω) γ₀}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖(if dist (γ_hat n ω) γ₀ < δ₀ then
        ∫ t in (0 : ℝ)..1, (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' (γ₀ + t • (γ_hat n ω - γ₀)) (Z i.1 ω)
      else popHessian M μ γ₀) - popHessian M μ γ₀‖}) atTop (𝓝 0) := by
  let K := Metric.closedBall γ₀ δ₀; have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have hU_tend := ulln_tendstoInMeasure_clm_fin (isCompact_closedBall γ₀ δ₀)
    (fun _ _ hij ↦ hindep.indepFun hij) hident (fun z ↦ (hψ'_cont z).mono hball)
    (fun γ hγ ↦ hψ'_meas γ (hball hγ)) (hmap ▸ hD'_int) (fun γ hγ z ↦ hψ'_bd γ (hball hγ) z)
  have hD'_ω : Integrable (fun ω' ↦ D' (Z 0 ω')) P :=
    (integrable_map_measure (hmap ▸ hD'_int).aestronglyMeasurable hZ0).mp (hmap ▸ hD'_int)
  have hpop_eq : ∀ γ ∈ K, popHessian M μ γ = ∫ ω', ψ' γ (Z 0 ω') ∂P := fun γ hγ ↦ by
    rw [popHessian_def, integral_congr_ae (ae_of_all _ fun z ↦ (hψ'_diff γ (hball hγ) z).fderiv),
      ← hmap, integral_map hZ0 (hψ'_meas γ (hball hγ)).aestronglyMeasurable]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt
    (hΓ₀_open.mem_nhds (hball (Metric.mem_closedBall_self hδ₀.le)))) (ε / 2) (half_pos hε)
  let δ := min δ₀ δ₁; let U : ℕ → Ω → ℝ := fun n ω ↦ sSup ((fun γ ↦
    ‖(n : ℝ)⁻¹ • (∑ i : Fin n, ψ' γ (Z i.1 ω)) - ∫ ω', ψ' γ (Z 0 ω') ∂P‖) '' K)
  have hsub (n : ℕ) : {ω | ε ≤ ‖(if dist (γ_hat n ω) γ₀ < δ₀ then ∫ t in (0 : ℝ)..1,
        (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' (γ₀ + t • (γ_hat n ω - γ₀)) (Z i.1 ω)
      else popHessian M μ γ₀) - popHessian M μ γ₀‖} ⊆
      {ω | δ ≤ dist (γ_hat n ω) γ₀} ∪ {ω | ε / 2 ≤ U n ω} := by
    intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra! hnot; obtain ⟨hdist_lt, hU_lt⟩ := hnot
    have hdist_δ₀ : dist (γ_hat n ω) γ₀ < δ₀ := hdist_lt.trans_le (min_le_left _ _)
    simp only [hdist_δ₀, ↓reduceIte] at hω
    let seg : ℝ → Euc p := fun t ↦ γ₀ + t • (γ_hat n ω - γ₀)
    have hseg_c : Continuous seg := continuous_const.add (continuous_id.smul continuous_const)
    have hseg_d (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : dist (seg t) γ₀ ≤ dist (γ_hat n ω) γ₀ := by
      rw [uIcc_of_le zero_le_one] at ht
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, dist_eq_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hseg_K (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : seg t ∈ K :=
      Metric.mem_closedBall.mpr ((hseg_d t ht).trans hdist_δ₀.le)
    let H_emp : Euc p → (Euc p →L[ℝ] Euc p) := fun γ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' γ (Z i.1 ω)
    have hH_emp_cont : ContinuousOn H_emp Γ₀ :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦ hψ'_cont (Z i.1 ω)).const_smul (n : ℝ)⁻¹
    have h_int1 : IntervalIntegrable (fun t ↦ H_emp (seg t)) volume 0 1 :=
      (hH_emp_cont.comp hseg_c.continuousOn fun t ht ↦ hball (hseg_K t ht)).intervalIntegrable
    have h_int2 : IntervalIntegrable (fun t ↦ popHessian M μ (seg t)) volume 0 1 :=
      (hH_cont.comp hseg_c.continuousOn fun t ht ↦ hball (hseg_K t ht)).intervalIntegrable
    have hle : ‖(∫ t in (0 : ℝ)..1, H_emp (seg t)) - popHessian M μ γ₀‖ < ε := by
      rw [show (∫ t in (0 : ℝ)..1, H_emp (seg t)) - popHessian M μ γ₀ =
          (∫ t in (0 : ℝ)..1, (H_emp (seg t) - popHessian M μ (seg t))) +
          (∫ t in (0 : ℝ)..1, (popHessian M μ (seg t) - popHessian M μ γ₀)) from by
        rw [intervalIntegral.integral_sub h_int1 h_int2, intervalIntegral.integral_sub h_int2
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul]; abel]
      have h1 : ‖∫ t in (0 : ℝ)..1, (H_emp (seg t) - popHessian M μ (seg t))‖ ≤ U n ω :=
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := U n ω) fun t ht ↦ by
          rw [hpop_eq (seg t) (hseg_K t (uIoc_subset_uIcc ht))]; exact le_csSup
            (bddAbove_empDiff_image hD'_ω (fun γ hγ z ↦ hψ'_bd γ (hball hγ) z) n ω)
            ⟨seg t, hseg_K t (uIoc_subset_uIcc ht), rfl⟩).trans_eq (by simp)
      have h2 : ‖∫ t in (0 : ℝ)..1, (popHessian M μ (seg t) - popHessian M μ γ₀)‖ ≤ ε / 2 :=
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun t ht ↦ by
          have hd := hδ₁ ((hseg_d t (uIoc_subset_uIcc ht)).trans_lt
            (hdist_lt.trans_le (min_le_right _ _)))
          rw [dist_eq_norm] at hd; exact hd.le).trans_eq (by simp)
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact not_le_of_gt hle hω
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)) ?_
  simpa only [add_zero] using (hγ_cons δ (lt_min hδ₀ hδ₁_pos)).add (hU_tend (ε / 2) (half_pos hε))

private lemma tendstoInDistribution_S_n {Θ B Ω : Type*} {p d L K r : ℕ} [MeasurableSpace Ω]
    {M : ContinuousPerturbModel (Euc p) Θ B d L K r} {μ : Measure (Obs d L K r)} {γ₀ : Euc p}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → Obs d L K r}
    (hψ_meas : Measurable (sampleScoreDiff M γ₀)) (hψ₀_Lp : MemLp (sampleScoreDiff M γ₀) 2 μ)
    (hmean : popGrad M μ γ₀ = 0) (hindep : iIndepFun Z P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hmap : P.map (Z 0) = μ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • empiricalEstimatingEq M γ₀
        (fun i : Fin n ↦ Z i.1 ω)) atTop (id : Euc p → Euc p) (fun _ ↦ P)
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀)))) := by
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have hmean_Z0 : ∫ ω', sampleScoreDiff M γ₀ (Z 0 ω') ∂P = 0 := by
    rw [← integral_map hZ0 hψ_meas.aestronglyMeasurable, hmap, ← popGrad_def]; exact hmean
  have hS_eq : (fun (n : ℕ) ω ↦ √(n : ℝ) • empiricalEstimatingEq M γ₀ (fun i : Fin n ↦ Z i.1 ω)) =
      fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, sampleScoreDiff M γ₀ (Z k ω) -
        (n : ℝ) • ∫ ω', sampleScoreDiff M γ₀ (Z 0 ω') ∂P) := by
    ext n ω i; refine congrFun (congrArg WithLp.ofLp ?_) i
    rw [hmean_Z0, smul_zero, sub_zero, empiricalEstimatingEq_def, smul_smul,
      Fin.sum_univ_eq_sum_range (fun k ↦ sampleScoreDiff M γ₀ (Z k ω)) n]
    rcases eq_or_ne n 0 with rfl | hn; · simp
    · have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); congr 1
      exact eq_inv_of_mul_eq_one_left (by rw [mul_right_comm, Real.mul_self_sqrt hp.le,
        mul_inv_cancel₀ hp.ne'])
  have hcov : TauCeti.covMatrix (P.map (fun ω ↦ sampleScoreDiff M γ₀ (Z 0 ω))) =
      TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀)) := by
    change TauCeti.covMatrix (P.map ((sampleScoreDiff M γ₀) ∘ Z 0)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hZ0, hmap]
  rw [hS_eq]; exact tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (hindep.comp (fun _ ↦ sampleScoreDiff M γ₀) (fun _ ↦ hψ_meas)) (fun k ↦ (hident k).comp hψ_meas)
    ((memLp_map_measure_iff hψ_meas.aestronglyMeasurable hZ0).mp (hmap ▸ hψ₀_Lp)) (hcov ▸ HasLaw.id)

private lemma ident_taylor_ball {Θ B : Type*} {p d L K r : ℕ}
    {M : ContinuousPerturbModel (Euc p) Θ B d L K r} {Γ₀ : Set (Euc p)} {γ₀ : Euc p} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hball : Metric.closedBall γ₀ δ₀ ⊆ Γ₀)
    {ψ' : Euc p → Obs d L K r → (Euc p →L[ℝ] Euc p)}
    (hψ'_diff : ∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ)
    (hψ'_cont : ∀ z, ContinuousOn (ψ' · z) Γ₀) {n : ℕ} (z : Fin n → Obs d L K r)
    {γh : Euc p} (hdist : dist γh γ₀ < δ₀) (V₀ : Matrix (Fin p) (Fin p) ℝ) :
    let Vbar : Matrix (Fin p) (Fin p) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      (∫ t in (0 : ℝ)..1, (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' (γ₀ + t • (γh - γ₀)) (z i))
    IsUnit Vbar.det → √(n : ℝ) • (γh - γ₀) =
      -(Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹) (√(n : ℝ) • empiricalEstimatingEq M γ₀ z) +
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Vbar⁻¹) (√(n : ℝ) • empiricalEstimatingEq M γh z) +
      -(Matrix.toEuclideanCLM (𝕜 := ℝ) (Vbar⁻¹ - V₀⁻¹))
        (√(n : ℝ) • empiricalEstimatingEq M γ₀ z) := by
  intro Vbar hVbar_unit
  have hball_open : Metric.ball γ₀ δ₀ ⊆ Γ₀ := Metric.ball_subset_closedBall.trans hball
  have hH_emp_cont : ContinuousOn (fun γ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' γ (z i))
      (Metric.ball γ₀ δ₀) := ((continuousOn_finsetSum Finset.univ
    fun i _ ↦ hψ'_cont (z i)).const_smul (n : ℝ)⁻¹).mono hball_open
  have htaylor := sub_eq_integral_fderiv_smul (convex_ball γ₀ δ₀)
    (fun γ hγ ↦ (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hψ'_diff γ (hball_open hγ) (z i)).const_smul (n : ℝ)⁻¹)
    hH_emp_cont (Metric.mem_ball.mpr hdist) (Metric.mem_ball_self hδ₀)
  have hVbar_apply : (Matrix.toEuclideanCLM (𝕜 := ℝ) Vbar) (γh - γ₀) =
      empiricalEstimatingEq M γh z - empiricalEstimatingEq M γ₀ z := by
    dsimp only [Vbar]
    rw [(Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply _,
      empiricalEstimatingEq_def, empiricalEstimatingEq_def]
    exact htaylor.symm
  have hinv_id : Matrix.toEuclideanCLM (𝕜 := ℝ) Vbar⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) Vbar = 1 :=
    by rw [← map_mul, Matrix.nonsing_inv_mul _ hVbar_unit, map_one]
  calc √(n : ℝ) • (γh - γ₀)
      = (Matrix.toEuclideanCLM (𝕜 := ℝ) Vbar⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) Vbar)
          (√(n : ℝ) • (γh - γ₀)) := by rw [hinv_id]; rfl
    _ = (Matrix.toEuclideanCLM (𝕜 := ℝ) Vbar⁻¹) (√(n : ℝ) • empiricalEstimatingEq M γh z -
          √(n : ℝ) • empiricalEstimatingEq M γ₀ z) := by
        change (Matrix.toEuclideanCLM (𝕜 := ℝ) Vbar⁻¹) ((Matrix.toEuclideanCLM (𝕜 := ℝ) Vbar) _) = _
        rw [map_smul, hVbar_apply, smul_sub]
    _ = _ := by rw [map_sub]; simp only [map_sub, sub_apply]; abel

private lemma ident_opt_and_rem_bounds {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ₀ : Euc p} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {H₀ : Euc p →L[ℝ] Euc p}
    (hdet : ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm H₀).det ≠ 0) {γ_hat : ℕ → Ω → Euc p}
    {Vbar_clm : ℕ → Ω → (Euc p →L[ℝ] Euc p)} {ψ_hat S_n R_opt R_rem : ℕ → Ω → Euc p}
    (hγ_cons : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ dist (γ_hat n ω) γ₀}) atTop (𝓝 0))
    (hV_tend : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ ‖Vbar_clm n ω - H₀‖}) atTop (𝓝 0))
    (hS_tight : ∀ η > 0, ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, P.real {ω | K ≤ ‖S_n n ω‖} < η)
    (hOpt : ∀ n ω, dist (γ_hat n ω) γ₀ < δ₀ →
      IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Vbar_clm n ω)).det → R_opt n ω =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Vbar_clm n ω))⁻¹)
        (√(n : ℝ) • ψ_hat n ω))
    (hRem : ∀ n ω, dist (γ_hat n ω) γ₀ < δ₀ →
      IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Vbar_clm n ω)).det → R_rem n ω =
      -(Matrix.toEuclideanCLM (𝕜 := ℝ) (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Vbar_clm n ω))⁻¹ -
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm H₀)⁻¹)) (S_n n ω)) :
    (∃ C > 0, ∀ η > 0, ∀ᶠ n : ℕ in atTop, P.real {ω |
      C * (√(n : ℝ) * ‖ψ_hat n ω‖) < ‖R_opt n ω‖} < η) ∧
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖R_rem n ω‖}) atTop (𝓝 0)) := by
  let V₀ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm H₀
  let Φ (T : Euc p →L[ℝ] Euc p) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T)⁻¹)
  let ΔΦ (T : Euc p →L[ℝ] Euc p) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T)⁻¹ - V₀⁻¹)
  have hinv_cont : ContinuousAt (fun T : Euc p →L[ℝ] Euc p ↦
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T)⁻¹) H₀ :=
    (inv_det_continuousAt hdet).comp Matrix.continuous_toEuclideanCLM_symm.continuousAt
  refine ⟨?_, ?_⟩
  · let C : ℝ := ‖Φ H₀‖ + 1; have hlt : ‖Φ H₀‖ < C := by dsimp [C]; linarith
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.eventually_nhds_iff.mp (((continuous_norm.continuousAt.comp
      (Matrix.continuous_toEuclideanCLM.continuousAt.comp hinv_cont)).eventually
      (gt_mem_nhds hlt)).and (eventually_det_symm_ne_zero hdet))
    refine ⟨C, by positivity, fun η hη ↦ ?_⟩
    filter_upwards [(hγ_cons δ₀ hδ₀).eventually (gt_mem_nhds (half_pos hη)),
      (hV_tend ε₁ hε₁_pos).eventually (gt_mem_nhds (half_pos hη))] with n hnγ hnV
    have hsub : {ω | C * (√(n : ℝ) * ‖ψ_hat n ω‖) < ‖R_opt n ω‖} ⊆
        {ω | δ₀ ≤ dist (γ_hat n ω) γ₀} ∪ {ω | ε₁ ≤ ‖Vbar_clm n ω - H₀‖} := by
      intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢; by_contra! hgood
      have hprop := hε₁ (y := Vbar_clm n ω) (by rw [dist_eq_norm]; exact hgood.2)
      have hle := (Φ (Vbar_clm n ω)).le_opNorm (√(n : ℝ) • ψ_hat n ω)
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n)] at hle
      exact not_le_of_gt hω (by
        rw [hOpt n ω hgood.1 (isUnit_iff_ne_zero.mpr hprop.2)]
        exact hle.trans (mul_le_mul_of_nonneg_right hprop.1.le
          (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg _))))
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  · intro ε hε; rw [Metric.tendsto_nhds]; intro η hη; have hη3 : 0 < η / 3 := by positivity
    obtain ⟨K, hK1, hev_S⟩ := hS_tight (η / 3) hη3; have hK_pos : 0 < K := zero_lt_one.trans_le hK1
    have hzero : ‖ΔΦ H₀‖ < ε / (2 * K) := by
      rw [show ΔΦ H₀ = 0 from by dsimp [ΔΦ, V₀]; rw [sub_self, map_zero], norm_zero]; positivity
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.eventually_nhds_iff.mp (((continuous_norm.continuousAt.comp
      (Matrix.continuous_toEuclideanCLM.continuousAt.comp (hinv_cont.sub
      continuousAt_const))).eventually (gt_mem_nhds hzero)).and (eventually_det_symm_ne_zero hdet))
    filter_upwards [(hγ_cons δ₀ hδ₀).eventually (gt_mem_nhds hη3),
      (hV_tend ε₂ hε₂_pos).eventually (gt_mem_nhds hη3), hev_S] with n hnγ hnV hnS
    have hsub : {ω | ε ≤ ‖R_rem n ω‖} ⊆ ({ω | δ₀ ≤ dist (γ_hat n ω) γ₀} ∪
        {ω | ε₂ ≤ ‖Vbar_clm n ω - H₀‖}) ∪ {ω | K ≤ ‖S_n n ω‖} := by
      intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢
      by_contra! hgood; obtain ⟨⟨hdist_lt, hV_lt⟩, hS_lt⟩ := hgood
      have hprop := hε₂ (y := Vbar_clm n ω) (by rw [dist_eq_norm]; exact hV_lt)
      refine not_le_of_gt ?_ hω
      rw [hRem n ω hdist_lt (isUnit_iff_ne_zero.mpr hprop.2), norm_neg]
      exact ((ΔΦ (Vbar_clm n ω)).le_opNorm (S_n n ω)).trans_lt (((mul_le_mul hprop.1.le hS_lt.le
        (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hK_pos.ne'])).trans_lt
        (half_lt_self hε))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))).trans_lt (by linarith)

/-- **Theorem `thm: normality` (Asymptotic normality under identifiability, lines 1389–1398;
proof lines 1550–1609)**: under `AssCompact`, `AssIdentify`, `AssRegPsi`, `AssFiniVar`,
`AssSmooth`, any a.e.-measurable approximate `Z`-estimator `γ_hat` in `Γ` admits the Bahadur
decomposition `√n • (γ_hat n ω - γ₀) = Z_lin n ω + R_opt n ω + R_rem n ω` with
`Z_lin →_d 𝒩(0, V₀⁻¹ Cov₀ V₀⁻¹ᵀ)`, `R_opt = O_P(√n ‖Ψ_n(γ_hat)‖)`, and `R_rem = o_P(1)`. -/
theorem asymptotic_normality_identifiable {Θ B Ω : Type*} {p d L K r : ℕ} [MeasurableSpace Ω]
    {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set (EuclideanSpace ℝ (Fin p))}
    {γ₀ : EuclideanSpace ℝ (Fin p)} {Γ₀ : Set (EuclideanSpace ℝ (Fin p))}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → PerturbTrainingObs d L K r}
    {γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hComp : AssCompact M μ Γ)
    (hId : AssIdentify M μ Γ γ₀) (hReg : AssRegPsi M μ Γ) (hFini : AssFiniVar M μ γ₀)
    (hSmooth : AssSmooth M μ Γ γ₀ Γ₀) (hindep : iIndepFun Z P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hmap : P.map (Z 0) = μ)
    (hγ_mem : ∀ n ω, γ_hat n ω ∈ Γ) (hγ_meas : ∀ n, AEMeasurable (γ_hat n) P)
    (hZ_est : IsApproxZEstimator atTop (fun _ ↦ P)
      (fun (n : ℕ) ω γ ↦ empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω)) γ_hat) :
    let V₀ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian M μ γ₀)
    let Cov₀ := TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀))
    ∃ Z_lin R_opt R_rem : ℕ → Ω → EuclideanSpace ℝ (Fin p),
      (∀ n, AEMeasurable (Z_lin n) P) ∧ (∀ n, AEMeasurable (R_opt n) P) ∧
      (∀ n, AEMeasurable (R_rem n) P) ∧
      (∀ (n : ℕ) ω, √(n : ℝ) • (γ_hat n ω - γ₀) = Z_lin n ω + R_opt n ω + R_rem n ω) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {W : Ω' → EuclideanSpace ℝ (Fin p)},
        HasLaw W (multivariateGaussian 0 (V₀⁻¹ * Cov₀ * V₀⁻¹.transpose)) P' →
        TendstoInDistribution Z_lin atTop W (fun _ ↦ P) P') ∧
      (∃ C > 0, ∀ η > 0, ∀ᶠ n : ℕ in atTop, P.real {ω |
        C * (√(n : ℝ) * ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) <
          ‖R_opt n ω‖} < η) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ ‖R_rem n ω‖}) atTop (𝓝 0)) := by
  classical
  dsimp only; let E := Euc p
  let V₀ : Matrix (Fin p) (Fin p) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian M μ γ₀)
  obtain ⟨hγ₀_Γ, huniq⟩ := assIdentify_iff.mp hId
  obtain ⟨hψ_cont, hψ_meas, _⟩ := assRegPsi_iff.mp hReg
  obtain ⟨hψ₀_Lp, hCov₀_pd⟩ := assFiniVar_iff.mp hFini
  obtain ⟨hΓ₀_open, _, hγ₀_Γ₀, ψ', hψ'_diff, hψ'_cont, hψ'_meas, ⟨D', hD'_int, hψ'_bd⟩,
    hV₀_unit⟩ := assSmooth_iff.mp hSmooth
  have hZ_aem : ∀ i, AEMeasurable (Z i) P := fun i ↦ (hident i).aemeasurable_fst
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hΓ₀_open γ₀ hγ₀_Γ₀
  let δ₀ : ℝ := r₁ / 2; have hδ₀_pos : 0 < δ₀ := half_pos hr₁_pos
  have hball_closed : Metric.closedBall γ₀ δ₀ ⊆ Γ₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁_pos)).trans hr₁_sub
  let Vbar_clm : ℕ → Ω → (E →L[ℝ] E) := fun n ω ↦ if dist (γ_hat n ω) γ₀ < δ₀ then
    ∫ t in (0 : ℝ)..1, (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' (γ₀ + t • (γ_hat n ω - γ₀)) (Z i.1 ω)
    else popHessian M μ γ₀
  let Vbar := fun n ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Vbar_clm n ω)
  let G : ℕ → Ω → Prop := fun n ω ↦ dist (γ_hat n ω) γ₀ < δ₀ ∧ IsUnit (Vbar n ω).det
  let S_n : ℕ → Ω → E := fun n ω ↦ √(n : ℝ) • empiricalEstimatingEq M γ₀ (fun i : Fin n ↦ Z i.1 ω)
  let Z_lin : ℕ → Ω → E := fun n ω ↦ -(Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹) (S_n n ω)
  let R_opt : ℕ → Ω → E := fun n ω ↦ if G n ω then (Matrix.toEuclideanCLM (𝕜 := ℝ) (Vbar n ω)⁻¹)
    (√(n : ℝ) • empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)) else 0
  let R_rem : ℕ → Ω → E := fun n ω ↦ if G n ω then
    -(Matrix.toEuclideanCLM (𝕜 := ℝ) ((Vbar n ω)⁻¹ - V₀⁻¹)) (S_n n ω)
    else √(n : ℝ) • (γ_hat n ω - γ₀) - Z_lin n ω
  have hVbar_aem : ∀ n, AEMeasurable (Vbar n) P := fun n ↦
    Matrix.continuous_toEuclideanCLM_symm.measurable.comp_aemeasurable <| by
      simpa only [hmap] using
        aemeasurable_avgHessian_ball hδ₀_pos hball_closed ψ' hψ'_cont hψ'_meas hZ_aem hγ_meas n
  have hS_aem : ∀ n, AEMeasurable (S_n n) P := fun n ↦ ((Finset.aemeasurable_fun_sum Finset.univ
    fun (i : Fin n) _ ↦ (hψ_meas γ₀ hγ₀_Γ).comp_aemeasurable (hZ_aem i.1)).const_smul
    (√(n : ℝ) * (n : ℝ)⁻¹)).congr (ae_of_all P fun ω ↦ by
    simp [S_n, empiricalEstimatingEq_def, smul_smul])
  have hZ_lin_aem : ∀ n, AEMeasurable (Z_lin n) P := fun n ↦
    (-(Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹)).continuous.measurable.comp_aemeasurable (hS_aem n)
  have hG_null : ∀ n, NullMeasurableSet {ω | G n ω} P := fun n ↦ by
    rw [show {ω | G n ω} = {ω | dist (γ_hat n ω) γ₀ < δ₀} ∩ {ω | 0 < |(Vbar n ω).det|} by
      ext ω; simp [G, isUnit_iff_ne_zero]]
    exact (nullMeasurableSet_lt ((hγ_meas n).dist aemeasurable_const) aemeasurable_const).inter
      (nullMeasurableSet_lt aemeasurable_const
        ((Continuous.matrix_det continuous_id).abs.measurable.comp_aemeasurable (hVbar_aem n)))
  have hclm_eval_cont : Continuous (fun q : Matrix (Fin p) (Fin p) ℝ × E ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) q.1) q.2) :=
    (Matrix.continuous_toEuclideanCLM.comp continuous_fst).clm_apply continuous_snd
  have hPsi_hat_aem := aemeasurable_empEstEq hψ_cont hψ_meas hZ_aem hγ_mem hγ_meas
  have hR_opt_aem : ∀ n, AEMeasurable (R_opt n) P := fun n ↦ (AEStronglyMeasurable.piecewise
    (hG_null n) ((hclm_eval_cont.measurable.comp_aemeasurable ((TauCeti.measurable_matrix_inv
    |>.comp_aemeasurable (hVbar_aem n)).prodMk ((continuous_const_smul (√(n : ℝ))).measurable
    |>.comp_aemeasurable (hPsi_hat_aem n)))).aestronglyMeasurable.mono_measure
    Measure.restrict_le_self) aestronglyMeasurable_const).aemeasurable
  have hR_rem_aem : ∀ n, AEMeasurable (R_rem n) P := fun n ↦ (AEStronglyMeasurable.piecewise
    (hG_null n) ((hclm_eval_cont.measurable.comp_aemeasurable (((TauCeti.measurable_matrix_inv
    |>.comp_aemeasurable (hVbar_aem n)).sub_const V₀⁻¹).prodMk (hS_aem n))).neg.aestronglyMeasurable
    |>.mono_measure Measure.restrict_le_self) ((((hγ_meas n).sub_const γ₀).const_smul (√(n : ℝ))
    |>.sub (hZ_lin_aem n)).aestronglyMeasurable.mono_measure Measure.restrict_le_self)).aemeasurable
  have hS_clt := tendstoInDistribution_S_n (hψ_meas γ₀ hγ₀_Γ) hψ₀_Lp ((huniq γ₀ hγ₀_Γ).mpr rfl)
    hindep hident hmap
  have hγ_cons := consistency_identifiable hComp hId hReg hindep hident hmap hγ_mem hZ_est
  have hV_tend := tendsto_probReal_avgHessian hδ₀_pos hΓ₀_open hball_closed ψ' hψ'_diff
    hψ'_cont hψ'_meas hD'_int hψ'_bd (continuousOn_popHessian_of_assSmooth hSmooth)
    hindep hident hmap hγ_cons
  obtain ⟨hopt_bd, hrem_bd⟩ := ident_opt_and_rem_bounds hδ₀_pos (isUnit_iff_ne_zero.mp hV₀_unit)
    hγ_cons hV_tend (fun η hη ↦ hS_clt.exists_eventually_measureReal_norm_ge_lt hη)
    (ψ_hat := fun n ω ↦ empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω))
    (R_opt := R_opt) (R_rem := R_rem)
    (fun n ω hd hu ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hd, hu⟩ hnot)
    (fun n ω hd hu ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hd, hu⟩ hnot)
  refine ⟨Z_lin, R_opt, R_rem, hZ_lin_aem, hR_opt_aem, hR_rem_aem, ?_, ?_, hopt_bd, hrem_bd⟩
  · intro n ω; by_cases hGω : G n ω
    · simp only [R_opt, R_rem, hGω, ↓reduceIte]
      have hid := ident_taylor_ball hδ₀_pos hball_closed hψ'_diff hψ'_cont
        (fun i : Fin n ↦ Z i.1 ω) hGω.1 V₀
      have hVbar_eq : (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (∫ t in (0 : ℝ)..1,
          (n : ℝ)⁻¹ • ∑ i : Fin n, ψ' (γ₀ + t • (γ_hat n ω - γ₀)) (Z i.1 ω)) = Vbar n ω := by
        dsimp only [Vbar, Vbar_clm]; simp only [hGω.1, ↓reduceIte]
      rw [hVbar_eq] at hid; exact hid hGω.2
    · simp only [R_opt, R_rem, hGω, ↓reduceIte]; abel
  · intro Ω' _ P' _ W hW
    have hZ_eq : (fun n ω ↦ -(Matrix.toEuclideanCLM (𝕜 := ℝ) V₀⁻¹) (S_n n ω)) =
        fun n ↦ (-V₀⁻¹).toEuclideanLin.toContinuousLinearMap ∘ S_n n := by
      ext n ω i; simp [Matrix.toEuclideanCLM_apply]
    have hmap_g := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : E) hCov₀_pd.posSemidef (-V₀⁻¹) 0
    simp only [add_zero, map_zero, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg] at hmap_g
    have hlaw := hS_clt.continuous_comp (-V₀⁻¹).toEuclideanLin.toContinuousLinearMap.continuous
    rw [← hZ_eq] at hlaw
    have hpm : (⟨(multivariateGaussian 0 (TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀)))).map
        (fun x ↦ (-V₀⁻¹).toEuclideanLin x), inferInstance⟩ : ProbabilityMeasure E) =
        ⟨P'.map W, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hmap_g.trans hW.map_eq.symm)
    exact ⟨hlaw.forall_aemeasurable, hW.aemeasurable, hpm ▸ hlaw.tendsto⟩

/-- Corollary of `asymptotic_normality_identifiable` when `√n ‖Ψ_n(γ_hat)‖ → 0` in probability:
`√n • (γ_hat n - γ₀)` converges in distribution to `𝒩(0, V₀⁻¹ Cov₀ V₀⁻¹ᵀ)`. -/
theorem asymptotic_normality_identifiable_of_fast_opt {Θ B Ω Ω' : Type*} {p d L K r : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set (EuclideanSpace ℝ (Fin p))}
    {γ₀ : EuclideanSpace ℝ (Fin p)} {Γ₀ : Set (EuclideanSpace ℝ (Fin p))}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → PerturbTrainingObs d L K r} {γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hComp : AssCompact M μ Γ) (hId : AssIdentify M μ Γ γ₀)
    (hReg : AssRegPsi M μ Γ) (hFini : AssFiniVar M μ γ₀) (hSmooth : AssSmooth M μ Γ γ₀ Γ₀)
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hmap : P.map (Z 0) = μ)
    (hγ_mem : ∀ n ω, γ_hat n ω ∈ Γ) (hγ_meas : ∀ n, AEMeasurable (γ_hat n) P)
    (hZ_est : IsApproxZEstimator atTop (fun _ ↦ P)
      (fun (n : ℕ) ω γ ↦ empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω)) γ_hat)
    (hfast : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      √(n : ℝ) * ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖}) atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian M μ γ₀))⁻¹ *
        TauCeti.covMatrix (μ.map (sampleScoreDiff M γ₀)) *
        (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian M μ γ₀))⁻¹).transpose)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (γ_hat n ω - γ₀)) atTop W (fun _ ↦ P)
      P' := by
  obtain ⟨Z_lin, R_opt, R_rem, _, _, _, hdecomp, hdist, ⟨C, hC_pos, hopt⟩, hrem⟩ :=
    asymptotic_normality_identifiable hComp hId hReg hFini hSmooth hindep hident hmap
      hγ_mem hγ_meas hZ_est
  have hopt_zero : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖R_opt n ω‖}) atTop (𝓝 0) := by
    intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    filter_upwards [hopt (η / 2) (half_pos hη),
      (hfast (ε / C) (div_pos hε hC_pos)).eventually (gt_mem_nhds (half_pos hη))] with n hn1 hn2
    have hsub : {ω | ε ≤ ‖R_opt n ω‖} ⊆ {ω | C * (√(n : ℝ) * ‖empiricalEstimatingEq M
        (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) < ‖R_opt n ω‖} ∪ {ω | ε / C ≤ √(n : ℝ) *
        ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖} := by
      intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢; by_contra! hnot
      have h1 := mul_lt_mul_of_pos_left hnot.2 hC_pos
      rw [mul_div_cancel₀ _ hC_pos.ne'] at h1; linarith [hnot.1, hω]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge (hdist hW)
    (fun n ↦ ((hγ_meas n).sub_const γ₀).const_smul (√(n : ℝ))) fun ε hε ↦ ?_
  have hsub (n : ℕ) : {ω | ε ≤ dist (√(n : ℝ) • (γ_hat n ω - γ₀)) (Z_lin n ω)} ⊆
      {ω | ε / 2 ≤ ‖R_opt n ω‖} ∪ {ω | ε / 2 ≤ ‖R_rem n ω‖} := by
    intro ω hω; simp only [mem_ofPred_eq, mem_union] at hω ⊢; by_contra! hnot
    rw [dist_eq_norm, hdecomp n ω, show Z_lin n ω + R_opt n ω + R_rem n ω - Z_lin n ω =
      R_opt n ω + R_rem n ω by abel] at hω
    linarith [norm_add_le (R_opt n ω) (R_rem n ω), hnot.1, hnot.2]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _)) ?_
  simpa only [add_zero] using (hopt_zero (ε / 2) (half_pos hε)).add (hrem (ε / 2) (half_pos hε))
end AsymptoticNormality

end Papers.arxiv_2605_13284
