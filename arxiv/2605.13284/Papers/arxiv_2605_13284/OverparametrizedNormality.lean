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
public import Papers.arxiv_2605_13284.StochasticEquicontinuity
public import Papers.arxiv_2605_13284.OverparametrizedConsistency
public import Papers.arxiv_2605_13284.OverparametrizedRate
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Affine

import PaperLib.Statistics.Asymptotic.MEstimator
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Over-Parameterized Asymptotic Normality (`thm: normality_2`)

Formalizes `thm: normality_2` (Appendix B.2, lines 1288–1298; proof in Appendix C, lines
1717–1804) of Cen et al. (`arXiv:2605.13284v1`):

* `overparametrized_asymptotic_normality`: Bahadur expansion `√n • (Qᵀ γ̂_n - g*) =
  Z_lin + R_opt + R_rem` with `Z_lin →_d 𝒩(0, H*⁻¹ Σ̃ H*⁻¹ᵀ)`, `R_opt = O_P(√n ‖Ψ_n(γ̂_n)‖)`,
  and `R_rem = o_P(1)` under projection stabilization `Π_{Γ*}(γ̂_n) →p γ*₀`.
* `overparametrized_asymptotic_normality_of_score_invariant`: removes projection stabilization
  when `Qᵀ ψ(γ*; obs)` is invariant over `γ* ∈ Γ*`.
* `overparametrized_asymptotic_normality_of_fast_opt`: distributional limit
  `√n • (Qᵀ γ̂_n - g*) →_d 𝒩(0, H*⁻¹ Σ̃ H*⁻¹ᵀ)` when `√n ‖Ψ_n(γ̂_n)‖ →p 0`.

See `README.md#formalization-notes` for Lemma 1, dimensional, and stabilization repairs.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology InnerProductSpace

namespace Papers.arxiv_2605_13284

section AsymptoticNormality

private structure TubularNbhd {Θ B : Type*} {p d L K r : ℕ}
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p))) where
  δ₀ : ℝ
  hδ₀_pos : 0 < δ₀
  hstat_int : stationarySet M μ Γ ⊆ interior Γ
  hK₀_comp : IsCompact {γ | paramSetDist γ (stationarySet M μ Γ) ≤ δ₀}
  hS_conv : Convex ℝ {γ | paramSetDist γ (stationarySet M μ Γ) < 2 * δ₀}
  hK₀_Γ₀ : {γ | paramSetDist γ (stationarySet M μ Γ) ≤ δ₀} ⊆ Γ₀
  hK₀_Γ : {γ | paramSetDist γ (stationarySet M μ Γ) ≤ δ₀} ⊆ Γ
  hS_Γ₀ : {γ | paramSetDist γ (stationarySet M μ Γ) < 2 * δ₀} ⊆ Γ₀
  hstat_S : stationarySet M μ Γ ⊆ {γ | paramSetDist γ (stationarySet M μ Γ) < 2 * δ₀}
  hstat_K₀ : stationarySet M μ Γ ⊆ {γ | paramSetDist γ (stationarySet M μ Γ) ≤ δ₀}
  hψ_meas : ∀ γ ∈ Γ, Measurable (fun z ↦ sampleScoreDiff M γ z)
  D : PerturbTrainingObs d L K r → ℝ
  hD_int : Integrable D μ
  hψ_bd : ∀ γ ∈ Γ, ∀ z, ‖sampleScoreDiff M γ z‖ ≤ D z
  hψ_lp : ∀ γ ∈ Γ, MemLp (sampleScoreDiff M γ) 2 μ
  ψ' : EuclideanSpace ℝ (Fin p) → PerturbTrainingObs d L K r →
    (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))
  hψ'_diff : ∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ
  hψ'_cont : ∀ z, ContinuousOn (fun γ ↦ ψ' γ z) Γ₀
  hψ'_meas : ∀ γ ∈ Γ₀, Measurable (fun z ↦ ψ' γ z)
  D' : PerturbTrainingObs d L K r → ℝ
  hD'_lp : MemLp D' 2 μ
  hψ'_bd : ∀ γ ∈ Γ₀, ∀ z, ‖ψ' γ z‖ ≤ D' z
  hψ_cont_K₀ : ∀ z, ContinuousOn (fun γ ↦ sampleScoreDiff M γ z)
    {γ | paramSetDist γ (stationarySet M μ Γ) ≤ δ₀}
  hψ_lip_K₀ : ∀ γ₁ ∈ {γ | paramSetDist γ (stationarySet M μ Γ) ≤ δ₀},
    ∀ γ₂ ∈ {γ | paramSetDist γ (stationarySet M μ Γ) ≤ δ₀}, ∀ z,
    ‖sampleScoreDiff M γ₁ z - sampleScoreDiff M γ₂ z‖ ≤ D' z * dist γ₁ γ₂
  hH_cont : ContinuousOn (popHessian M μ) Γ₀

private lemma nonempty_tubularNbhd {Θ B : Type*} {p d L K r : ℕ}
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) [IsFiniteMeasure μ]
    (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p))) (hComp : AssCompact M μ Γ)
    (hSmooth : AssSmoothJ M μ Γ Γ₀) (hne : (stationarySet M μ Γ).Nonempty)
    (hclosed : IsClosed (stationarySet M μ Γ)) (hconv : Convex ℝ (stationarySet M μ Γ)) :
    Nonempty (TubularNbhd M μ Γ Γ₀) := by
  obtain ⟨hΓ_comp, hstat_int⟩ := assCompact_iff.mp hComp
  obtain ⟨hΓ₀_open, hstat_Γ₀, _, hψ_meas, ⟨D, hD_int, hψ_bd⟩, hψ_lp,
    ⟨ψ', hψ'_diff, hψ'_cont, hψ'_meas, ⟨D', hD'_lp, hψ'_bd⟩⟩⟩ := assSmoothJ_iff.mp hSmooth
  obtain ⟨δ₀, hδ₀_pos, hK₀_comp, hK₀_conv, _, hS_conv, hS_sub⟩ :=
    exists_tubularNbhd_subset hΓ_comp hΓ₀_open hne hclosed hconv hstat_Γ₀ hstat_int
  have hK₀_S : {γ | paramSetDist γ (stationarySet M μ Γ) ≤ δ₀} ⊆
      {γ | paramSetDist γ (stationarySet M μ Γ) < 2 * δ₀} := fun γ hγ ↦ by
    change paramSetDist γ (stationarySet M μ Γ) < 2 * δ₀
    linarith [show paramSetDist γ (stationarySet M μ Γ) ≤ δ₀ from hγ]
  have hK₀_Γ₀ := hK₀_S.trans (hS_sub.trans Set.inter_subset_left)
  exact ⟨⟨δ₀, hδ₀_pos, hstat_int, hK₀_comp, hS_conv, hK₀_Γ₀,
    hK₀_S.trans (hS_sub.trans (Set.inter_subset_right.trans interior_subset)),
    hS_sub.trans Set.inter_subset_left,
    fun γ hγ ↦ by
      change paramSetDist γ _ < 2 * δ₀; rw [paramSetDist_eq_zero_of_mem hγ]; positivity,
    fun γ hγ ↦ by
      change paramSetDist γ _ ≤ δ₀; rw [paramSetDist_eq_zero_of_mem hγ]; exact hδ₀_pos.le,
    hψ_meas, D, hD_int, hψ_bd, hψ_lp, ψ', hψ'_diff, hψ'_cont, hψ'_meas, D', hD'_lp, hψ'_bd,
    fun z γ hγ ↦ (hψ'_diff γ (hK₀_Γ₀ hγ) z).continuousAt.continuousWithinAt,
    fun γ₁ h₁ γ₂ h₂ z ↦ lipschitz_of_hasFDerivAt_on_convex hK₀_conv hK₀_Γ₀
      (fun γ hγ ↦ hψ'_diff γ hγ z) (fun γ hγ ↦ hψ'_bd γ hγ z) γ₁ h₁ γ₂ h₂,
    continuousOn_popHessian_of_assSmoothJ M hSmooth⟩⟩

private structure BahadurSetup (Θ B : Type*) (p r₀ d L K r : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) where
  M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r
  μ : Measure (PerturbTrainingObs d L K r)
  [hμ : IsProbabilityMeasure μ]
  Γ : Set (EuclideanSpace ℝ (Fin p))
  Γ₀ : Set (EuclideanSpace ℝ (Fin p))
  Q : Matrix (Fin p) (Fin r₀) ℝ
  HStar : Matrix (Fin r₀) (Fin r₀) ℝ
  SigmaTilde : Matrix (Fin r₀) (Fin r₀) ℝ
  gStar : Fin r₀ → ℝ
  hne : (stationarySet M μ Γ).Nonempty
  hclosed : IsClosed (stationarySet M μ Γ)
  hconv : Convex ℝ (stationarySet M μ Γ)
  hQ_orth : Qᵀ * Q = 1
  hHStar_det : HStar.det ≠ 0
  hconstH : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ γStar * Q = HStar
  hgStar : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ *ᵥ γStar.ofLp = gStar
  Z : ℕ → Ω → PerturbTrainingObs d L K r
  hindep : iIndepFun Z P
  hident : ∀ i, IdentDistrib (Z i) (Z 0) P P
  hmap : P.map (Z 0) = μ
  γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)
  hγ_meas : ∀ n, AEMeasurable (γ_hat n) P
  hcons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
    ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0)
  hproj_range : Tendsto (fun n : ℕ ↦ P.real {ω |
    γ_hat n ω - Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω) ∉
      LinearMap.range Q.toEuclideanLin}) atTop (𝓝 0)
  γStar₀ : EuclideanSpace ℝ (Fin p)
  hγStar₀ : γStar₀ ∈ stationarySet M μ Γ
  hψ₀_Lp : MemLp (sampleScoreDiff M γStar₀) 2 μ
  hCov₀_eq : Qᵀ * TauCeti.covMatrix (μ.map (sampleScoreDiff M γStar₀)) * Q = SigmaTilde
  td : TubularNbhd M μ Γ Γ₀

namespace BahadurSetup

section

variable {Θ B Ω : Type*} {p r₀ d L K r : ℕ} [MeasurableSpace Ω] {P : Measure Ω}

private noncomputable def QT (ctx : BahadurSetup Θ B p r₀ d L K r P) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin r₀) :=
  ctx.Qᵀ.toEuclideanLin.toContinuousLinearMap

private noncomputable def proj (ctx : BahadurSetup Θ B p r₀ d L K r P)
    (γ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  Optimization.convexProj (stationarySet ctx.M ctx.μ ctx.Γ) γ

private noncomputable def Hbar (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  avgHessianTubular ctx.M ctx.μ (stationarySet ctx.M ctx.μ ctx.Γ)
    ctx.td.δ₀ ctx.td.ψ' ctx.Z ctx.γ_hat n ω

private noncomputable def HbarRed (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) (ω : Ω) :
    Matrix (Fin r₀) (Fin r₀) ℝ :=
  ctx.Qᵀ * (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (ctx.Hbar n ω) * ctx.Q

private noncomputable def HbarRedCLM (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin r₀) →L[ℝ] EuclideanSpace ℝ (Fin r₀) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (ctx.HbarRed n ω)

private def Good (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) (ω : Ω) : Prop :=
  paramSetDist (ctx.γ_hat n ω) (stationarySet ctx.M ctx.μ ctx.Γ) < ctx.td.δ₀ ∧
    ctx.γ_hat n ω - ctx.proj (ctx.γ_hat n ω) ∈ LinearMap.range ctx.Q.toEuclideanLin ∧
    IsUnit (ctx.HbarRed n ω).det

private noncomputable def Sn (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  √(n : ℝ) • empiricalEstimatingEq ctx.M ctx.γStar₀ (fun i : Fin n ↦ ctx.Z i.1 ω)

private noncomputable def Zlin (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin r₀) :=
  ((-ctx.HStar⁻¹) * ctx.Qᵀ).toEuclideanLin (ctx.Sn n ω)

private noncomputable def γClamp (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  if paramSetDist (ctx.γ_hat n ω) (stationarySet ctx.M ctx.μ ctx.Γ) < ctx.td.δ₀ then
    ctx.γ_hat n ω
  else ctx.γStar₀

private noncomputable def ROpt (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin r₀) :=
  @ite _ (ω ∈ {ω | ctx.Good n ω}) (Classical.propDecidable _)
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (ctx.HbarRed n ω)⁻¹)
      (ctx.QT (√(n : ℝ) • empiricalEstimatingEq ctx.M (ctx.γClamp n ω)
        (fun i : Fin n ↦ ctx.Z i.1 ω)))) 0

private noncomputable def RRem (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin r₀) :=
  √(n : ℝ) • (ctx.QT (ctx.γ_hat n ω) - WithLp.toLp 2 ctx.gStar) - ctx.Zlin n ω - ctx.ROpt n ω

private lemma aemeasurable_HbarRed
    (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) : AEMeasurable (ctx.HbarRed n) P :=
  ((continuous_const.matrix_mul Matrix.continuous_toEuclideanCLM_symm).matrix_mul
    continuous_const).measurable.comp_aemeasurable (aemeasurable_avgHessianTubular ctx.hne
    ctx.hclosed ctx.hconv ctx.td.hδ₀_pos ctx.td.hK₀_Γ₀ ctx.td.hH_cont ctx.td.ψ' ctx.td.hψ'_cont
    ctx.td.hψ'_meas (fun i ↦ (ctx.hident i).aemeasurable_fst) ctx.hγ_meas n)

private lemma aemeasurable_Sn
    (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) : AEMeasurable (ctx.Sn n) P := by
  have hsum : AEMeasurable (fun ω ↦ ∑ i : Fin n, sampleScoreDiff ctx.M ctx.γStar₀
      (ctx.Z i.1 ω)) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (ctx.td.hψ_meas ctx.γStar₀ (interior_subset (ctx.td.hstat_int ctx.hγStar₀))).comp_aemeasurable
        (ctx.hident i.1).aemeasurable_fst
  exact (hsum.const_smul (√(n : ℝ) * (n : ℝ)⁻¹)).congr (ae_of_all P fun ω ↦ by
    simp [Sn, empiricalEstimatingEq_def, smul_smul])

private lemma aemeasurable_Zlin
    (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) : AEMeasurable (ctx.Zlin n) P :=
  ((-ctx.HStar⁻¹ * ctx.Qᵀ).toEuclideanLin.toContinuousLinearMap.continuous.measurable
    ).comp_aemeasurable (ctx.aemeasurable_Sn n)

private lemma aemeasurable_ROpt
    (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) : AEMeasurable (ctx.ROpt n) P := by
  classical
  let E := EuclideanSpace ℝ (Fin p); let F := EuclideanSpace ℝ (Fin r₀)
  let K₀ : Set E := {γ | paramSetDist γ (stationarySet ctx.M ctx.μ ctx.Γ) ≤ ctx.td.δ₀}
  have hdist_cont : Continuous (fun γ : E ↦ paramSetDist γ (stationarySet ctx.M ctx.μ ctx.Γ)) := by
    simpa only [paramSetDist_def] using Metric.continuous_infDist_pt _
  have hdist_null : NullMeasurableSet
      {ω | paramSetDist (ctx.γ_hat n ω) (stationarySet ctx.M ctx.μ ctx.Γ) < ctx.td.δ₀} P :=
    nullMeasurableSet_lt (hdist_cont.measurable.comp_aemeasurable (ctx.hγ_meas n))
      aemeasurable_const
  have hrange_null : NullMeasurableSet
      {ω | ctx.γ_hat n ω - ctx.proj (ctx.γ_hat n ω) ∈ LinearMap.range ctx.Q.toEuclideanLin} P :=
    (ctx.hγ_meas n).nullMeasurableSet_preimage ((Submodule.isClosed_of_finiteDimensional
      (LinearMap.range ctx.Q.toEuclideanLin)).measurableSet.preimage
      (continuous_id.sub (Optimization.continuous_convexProj ctx.hne ctx.hclosed
        ctx.hconv)).measurable)
  have hdet_null : NullMeasurableSet {ω | 0 < |(ctx.HbarRed n ω).det|} P :=
    nullMeasurableSet_lt aemeasurable_const ((Continuous.matrix_det
      continuous_id).abs.measurable.comp_aemeasurable (ctx.aemeasurable_HbarRed n))
  have hG_null : NullMeasurableSet {ω | ctx.Good n ω} P := by
    rw [show {ω | ctx.Good n ω} =
        ({ω | paramSetDist (ctx.γ_hat n ω) (stationarySet ctx.M ctx.μ ctx.Γ) < ctx.td.δ₀} ∩
          {ω | ctx.γ_hat n ω - ctx.proj (ctx.γ_hat n ω) ∈ LinearMap.range ctx.Q.toEuclideanLin}) ∩
        {ω | 0 < |(ctx.HbarRed n ω).det|} by
      ext ω; simp only [Good, isUnit_iff_ne_zero, and_assoc, Set.mem_inter_iff,
        Set.mem_ofPred_eq, abs_pos, ne_eq]]
    exact (hdist_null.inter hrange_null).inter hdet_null
  have hγ_clamp_mem : ∀ ω, ctx.γClamp n ω ∈ K₀ := fun ω ↦ by
    dsimp only [γClamp, K₀]; split_ifs with h; exacts [h.le, ctx.td.hstat_K₀ ctx.hγStar₀]
  have hγ_clamp_aem : AEMeasurable (ctx.γClamp n) P :=
    (aemeasurable_ite_of_null hdist_null (ctx.hγ_meas n)
      (aemeasurable_const (b := ctx.γStar₀))).congr (ae_of_all P fun ω ↦ by
        by_cases h : paramSetDist (ctx.γ_hat n ω) (stationarySet ctx.M ctx.μ ctx.Γ) < ctx.td.δ₀
        <;> simp [γClamp, h])
  have hPsi_clamp_aem : AEMeasurable (fun ω ↦
      empiricalEstimatingEq ctx.M (ctx.γClamp n ω) (fun i : Fin n ↦ ctx.Z i.1 ω)) P :=
    (aemeasurable_empAvg_compact (fun i ↦ (ctx.hident i).aemeasurable_fst) ctx.td.hψ_cont_K₀
      (fun γ hγ ↦ ctx.td.hψ_meas γ (ctx.td.hK₀_Γ hγ)) hγ_clamp_mem hγ_clamp_aem n).congr
      (ae_of_all P fun ω ↦ by simp only [empiricalEstimatingEq_def])
  have hPsi_scaled : AEMeasurable (fun ω ↦ ctx.QT (√(n : ℝ) •
      empiricalEstimatingEq ctx.M (ctx.γClamp n ω) (fun i : Fin n ↦ ctx.Z i.1 ω))) P :=
    (ctx.QT.continuous.measurable.comp_aemeasurable
      ((hPsi_clamp_aem.const_smul (√(n : ℝ))).congr (ae_of_all P fun ω ↦ rfl))).congr
      (ae_of_all P fun ω ↦ rfl)
  have hinv_aem : AEMeasurable (fun ω ↦ (ctx.HbarRed n ω)⁻¹) P :=
    (TauCeti.measurable_matrix_inv.comp_aemeasurable (ctx.aemeasurable_HbarRed n)).congr
      (ae_of_all P fun ω ↦ rfl)
  have hclm_eval : Measurable (fun q : Matrix (Fin r₀) (Fin r₀) ℝ × F ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) q.1) q.2) :=
    ((Matrix.continuous_toEuclideanCLM.comp continuous_fst).clm_apply continuous_snd).measurable
  have h1 : AEMeasurable (fun ω ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (ctx.HbarRed n ω)⁻¹)
      (ctx.QT (√(n : ℝ) • empiricalEstimatingEq ctx.M (ctx.γClamp n ω)
        (fun i : Fin n ↦ ctx.Z i.1 ω)))) P :=
    (hclm_eval.comp_aemeasurable (hinv_aem.prodMk hPsi_scaled)).congr (ae_of_all P fun ω ↦ rfl)
  exact (aemeasurable_ite_of_null hG_null h1 (aemeasurable_const (b := (0 : F)))).congr
    (ae_of_all P fun ω ↦ by by_cases h : ω ∈ {ω | ctx.Good n ω} <;> simp [ROpt, h])

private lemma aemeasurable_RRem
    (ctx : BahadurSetup Θ B p r₀ d L K r P) (n : ℕ) : AEMeasurable (ctx.RRem n) P :=
  ((((ctx.QT.continuous.measurable.comp_aemeasurable (ctx.hγ_meas n)).sub_const
    (WithLp.toLp 2 ctx.gStar)).const_smul (√(n : ℝ))).sub (ctx.aemeasurable_Zlin n)).sub
    (ctx.aemeasurable_ROpt n)

private lemma tendsto_HbarRedCLM [IsProbabilityMeasure P]
    (ctx : BahadurSetup Θ B p r₀ d L K r P) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
      ε ≤ ‖ctx.HbarRedCLM n ω - Matrix.toEuclideanCLM (𝕜 := ℝ) ctx.HStar‖}) atTop (𝓝 0) := by
  have := ctx.hμ
  let QCLM : EuclideanSpace ℝ (Fin r₀) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    ctx.Q.toEuclideanLin.toContinuousLinearMap
  let C_red : ℝ := ‖ctx.QT‖ * ‖QCLM‖ + 1; have hC_red_pos : 0 < C_red := by positivity
  have hHbar_tend := tendsto_probReal_avgHessianTubular ctx.hne ctx.hclosed ctx.hconv
    ctx.td.hδ₀_pos ctx.td.hK₀_comp ctx.td.hK₀_Γ₀ ctx.td.ψ' ctx.td.hψ'_diff ctx.td.hψ'_cont
    ctx.td.hψ'_meas (ctx.td.hD'_lp.integrable one_le_two) ctx.td.hψ'_bd ctx.td.hH_cont
    ctx.hindep ctx.hident ctx.hmap ctx.hcons
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
    (hHbar_tend (ε / C_red) (div_pos hε hC_red_pos))
  change ε / C_red ≤ ‖ctx.Hbar n ω - popHessian ctx.M ctx.μ (ctx.proj (ctx.γ_hat n ω))‖
  have hH_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) ctx.HStar =
      ctx.QT.comp ((popHessian ctx.M ctx.μ (ctx.proj (ctx.γ_hat n ω))).comp QCLM) := by
    dsimp only [QT, QCLM]
    rw [← toEuclideanCLM_conj, ← ctx.hconstH (ctx.proj (ctx.γ_hat n ω))
      (Optimization.convexProj_mem ctx.hne ctx.hclosed ctx.hconv _), hessMat_def]
  have hdiff_eq : ctx.HbarRedCLM n ω - Matrix.toEuclideanCLM (𝕜 := ℝ) ctx.HStar =
      ctx.QT.comp ((ctx.Hbar n ω - popHessian ctx.M ctx.μ (ctx.proj (ctx.γ_hat n ω))).comp
        QCLM) := by
    rw [HbarRedCLM, HbarRed, toEuclideanCLM_conj, hH_eq]; ext u i; simp [QT, QCLM]
  have hle : ‖ctx.HbarRedCLM n ω - Matrix.toEuclideanCLM (𝕜 := ℝ) ctx.HStar‖ ≤
      C_red * ‖ctx.Hbar n ω - popHessian ctx.M ctx.μ (ctx.proj (ctx.γ_hat n ω))‖ := by
    rw [hdiff_eq]
    refine ((ctx.QT.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans ?_
    nlinarith [norm_nonneg (ctx.Hbar n ω - popHessian ctx.M ctx.μ (ctx.proj (ctx.γ_hat n ω))),
      show ‖ctx.QT‖ * ‖QCLM‖ ≤ C_red by dsimp [C_red]; linarith]
  rw [div_le_iff₀' hC_red_pos]
  exact (show ε ≤ ‖ctx.HbarRedCLM n ω - Matrix.toEuclideanCLM (𝕜 := ℝ) ctx.HStar‖ from hω).trans hle

private lemma tendstoInDistribution_Sn [IsProbabilityMeasure P]
    (ctx : BahadurSetup Θ B p r₀ d L K r P) :
    TendstoInDistribution ctx.Sn atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (fun _ ↦ P) (multivariateGaussian 0 (TauCeti.covMatrix (ctx.μ.map
        (sampleScoreDiff ctx.M ctx.γStar₀)))) :=
  tendstoInDistribution_scoreAvg
    (ctx.td.hψ_meas ctx.γStar₀ (interior_subset (ctx.td.hstat_int ctx.hγStar₀)))
    ctx.hψ₀_Lp (mem_stationarySet_iff.mp ctx.hγStar₀).2 ctx.hindep ctx.hident ctx.hmap

private lemma tendstoInDistribution_Zlin [IsProbabilityMeasure P]
    (ctx : BahadurSetup Θ B p r₀ d L K r P) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → EuclideanSpace ℝ (Fin r₀)}
    (hW : HasLaw W (multivariateGaussian 0
      (ctx.HStar⁻¹ * ctx.SigmaTilde * ctx.HStar⁻¹.transpose)) P') :
    TendstoInDistribution ctx.Zlin atTop W (fun _ ↦ P) P' := by
  have := ctx.hμ
  let Cov₀ := TauCeti.covMatrix (ctx.μ.map (sampleScoreDiff ctx.M ctx.γStar₀))
  have hcov_id : (-ctx.HStar⁻¹ * ctx.Qᵀ) * Cov₀ * (-ctx.HStar⁻¹ * ctx.Qᵀ).transpose =
      ctx.HStar⁻¹ * ctx.SigmaTilde * ctx.HStar⁻¹.transpose := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    calc ctx.HStar⁻¹ * ctx.Qᵀ * Cov₀ * (ctx.Q * ctx.HStar⁻¹.transpose)
      _ = ctx.HStar⁻¹ * (ctx.Qᵀ * Cov₀ * ctx.Q) * ctx.HStar⁻¹.transpose := by
            simp only [Matrix.mul_assoc]
      _ = ctx.HStar⁻¹ * ctx.SigmaTilde * ctx.HStar⁻¹.transpose := by rw [ctx.hCov₀_eq]
  have hmap_gauss : (multivariateGaussian 0 Cov₀).map
      (fun x ↦ (-ctx.HStar⁻¹ * ctx.Qᵀ).toEuclideanLin x) =
      multivariateGaussian 0 (ctx.HStar⁻¹ * ctx.SigmaTilde * ctx.HStar⁻¹.transpose) := by
    simpa only [Cov₀, add_zero, map_zero, hcov_id] using
      TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin p)) (posSemidef_covMatrix_map ctx.hψ₀_Lp)
        (-ctx.HStar⁻¹ * ctx.Qᵀ) 0
  have hZ_lin_law := (ctx.tendstoInDistribution_Sn).continuous_comp
    (-ctx.HStar⁻¹ * ctx.Qᵀ).toEuclideanLin.toContinuousLinearMap.continuous
  have hpm : (⟨(multivariateGaussian 0 Cov₀).map
      (fun x ↦ (-ctx.HStar⁻¹ * ctx.Qᵀ).toEuclideanLin x), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin r₀))) = ⟨P'.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap_gauss.trans hW.map_eq.symm)
  exact ⟨ctx.aemeasurable_Zlin, hW.aemeasurable, hpm ▸ hZ_lin_law.tendsto⟩

private lemma ROpt_tight [IsProbabilityMeasure P]
    (ctx : BahadurSetup Θ B p r₀ d L K r P) :
    ∃ C > 0, ∀ η > 0, ∀ᶠ n : ℕ in atTop, P.real {ω |
      C * (√(n : ℝ) * ‖empiricalEstimatingEq ctx.M (ctx.γ_hat n ω)
        (fun i : Fin n ↦ ctx.Z i.1 ω)‖) < ‖ctx.ROpt n ω‖} < η := by
  classical
  let F := EuclideanSpace ℝ (Fin r₀); let HStarCLM := Matrix.toEuclideanCLM (𝕜 := ℝ) ctx.HStar
  let Φ : (F →L[ℝ] F) → (F →L[ℝ] F) :=
    fun B ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm B)⁻¹)
  have hΦ_cont : ContinuousAt Φ HStarCLM :=
    Matrix.continuous_toEuclideanCLM.continuousAt.comp ((inv_det_continuousAt
      (by simpa [HStarCLM] using ctx.hHStar_det)).comp
        Matrix.continuous_toEuclideanCLM_symm.continuousAt)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.eventually_nhds_iff.mp
    ((continuous_norm.continuousAt.comp hΦ_cont).eventually
      (gt_mem_nhds (show ‖Φ HStarCLM‖ < ‖Φ HStarCLM‖ + 1 by linarith)))
  let C : ℝ := (‖Φ HStarCLM‖ + 1) * (‖ctx.QT‖ + 1)
  refine ⟨C, by positivity, fun η hη ↦ ?_⟩
  filter_upwards [(ctx.tendsto_HbarRedCLM ε₁ hε₁_pos).eventually (gt_mem_nhds hη)] with n hnH
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)).trans_lt hnH
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
  dsimp only [ROpt] at hω ⊢; split_ifs at hω ⊢ with hGω
  · simp only [Set.mem_ofPred_eq] at hGω
    have hprop : ‖Φ (ctx.HbarRedCLM n ω)‖ < ‖Φ HStarCLM‖ + 1 := hε₁ (by rwa [dist_eq_norm])
    have hclamp : ctx.γClamp n ω = ctx.γ_hat n ω := by simp [γClamp, hGω.1]
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℝ) (ctx.HbarRed n ω)⁻¹).le_opNorm (ctx.QT (√(n : ℝ) •
      empiricalEstimatingEq ctx.M (ctx.γClamp n ω) (fun i : Fin n ↦ ctx.Z i.1 ω)))
    have hqt := ctx.QT.le_opNorm
      (√(n : ℝ) • empiricalEstimatingEq ctx.M (ctx.γClamp n ω) (fun i : Fin n ↦ ctx.Z i.1 ω))
    rw [hclamp] at hle hqt hω; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n)] at hqt
    have hPhi : Matrix.toEuclideanCLM (𝕜 := ℝ) (ctx.HbarRed n ω)⁻¹ = Φ (ctx.HbarRedCLM n ω) := by
      simp [Φ, HbarRedCLM]
    have hnorm : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (ctx.HbarRed n ω)⁻¹) (ctx.QT (√(n : ℝ) •
        empiricalEstimatingEq ctx.M (ctx.γ_hat n ω) (fun i : Fin n ↦ ctx.Z i.1 ω)))‖ ≤
        C * (√(n : ℝ) * ‖empiricalEstimatingEq ctx.M (ctx.γ_hat n ω)
          (fun i : Fin n ↦ ctx.Z i.1 ω)‖) := by
      rw [hPhi] at hle ⊢
      calc ‖Φ (ctx.HbarRedCLM n ω) (ctx.QT (√(n : ℝ) •
              empiricalEstimatingEq ctx.M (ctx.γ_hat n ω) (fun i : Fin n ↦ ctx.Z i.1 ω)))‖
        _ ≤ ‖Φ (ctx.HbarRedCLM n ω)‖ * (‖ctx.QT‖ * (√(n : ℝ) *
              ‖empiricalEstimatingEq ctx.M (ctx.γ_hat n ω) (fun i : Fin n ↦ ctx.Z i.1 ω)‖)) :=
            hle.trans (mul_le_mul_of_nonneg_left hqt (norm_nonneg _))
        _ ≤ (‖Φ HStarCLM‖ + 1) * ((‖ctx.QT‖ + 1) * (√(n : ℝ) *
              ‖empiricalEstimatingEq ctx.M (ctx.γ_hat n ω) (fun i : Fin n ↦ ctx.Z i.1 ω)‖)) :=
            mul_le_mul hprop.le (mul_le_mul_of_nonneg_right
              (show ‖ctx.QT‖ ≤ ‖ctx.QT‖ + 1 by linarith) (by positivity))
              (by positivity) (by positivity)
        _ = C * (√(n : ℝ) * ‖empiricalEstimatingEq ctx.M (ctx.γ_hat n ω)
              (fun i : Fin n ↦ ctx.Z i.1 ω)‖) := by dsimp only [C]; ring
    exact not_le_of_gt hω hnorm
  · rw [norm_zero] at hω; exact not_le_of_gt hω (by positivity)

private lemma RRem_tendsto_zero [IsProbabilityMeasure P]
    (ctx : BahadurSetup Θ B p r₀ d L K r P)
    (hscore_diff : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      ‖ctx.QT (√(n : ℝ) • empiricalEstimatingEq ctx.M (ctx.proj (ctx.γ_hat n ω))
          (fun i : Fin n ↦ ctx.Z i.1 ω)) -
        ctx.QT (ctx.Sn n ω)‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖ctx.RRem n ω‖}) atTop (𝓝 0) := by
  classical
  let F := EuclideanSpace ℝ (Fin r₀); let ΓStar := stationarySet ctx.M ctx.μ ctx.Γ
  let HStarCLM := Matrix.toEuclideanCLM (𝕜 := ℝ) ctx.HStar
  let Φ : (F →L[ℝ] F) → (F →L[ℝ] F) :=
    fun B ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm B)⁻¹)
  let ΔΦ : (F →L[ℝ] F) → (F →L[ℝ] F) := fun B ↦ Φ B - Φ HStarCLM
  have hΦ_cont : ContinuousAt Φ HStarCLM :=
    Matrix.continuous_toEuclideanCLM.continuousAt.comp
      ((inv_det_continuousAt (by simpa [HStarCLM] using ctx.hHStar_det)).comp
        Matrix.continuous_toEuclideanCLM_symm.continuousAt)
  have hdet_nhd : ∀ᶠ B in 𝓝 HStarCLM, ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm B).det ≠ 0 :=
    ((Continuous.matrix_det continuous_id).comp
      Matrix.continuous_toEuclideanCLM_symm).continuousAt.eventually
      (isOpen_ne.mem_nhds (by simpa [HStarCLM] using ctx.hHStar_det))
  have hΦ_nhd : ∀ᶠ B in 𝓝 HStarCLM, ‖Φ B‖ < ‖Φ HStarCLM‖ + 1 :=
    (continuous_norm.continuousAt.comp hΦ_cont).eventually (gt_mem_nhds (by dsimp; linarith))
  let C_inv : ℝ := ‖Φ HStarCLM‖ + 1; have hC_inv_pos : 0 < C_inv := by positivity
  let M_QT : ℝ := ‖ctx.QT‖ + 1; have hM_QT_pos : 0 < M_QT := by positivity
  intro ε hε; rw [Metric.tendsto_nhds]; intro η hη; have hη4 : 0 < η / 4 := by positivity
  obtain ⟨K, hK1, hev_S⟩ :=
    (ctx.tendstoInDistribution_Sn).exists_eventually_measureReal_norm_ge_lt hη4
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hΔΦ_nhd : ∀ᶠ B in 𝓝 HStarCLM, ‖ΔΦ B‖ < ε / (2 * M_QT * K) :=
    (continuous_norm.continuousAt.comp (hΦ_cont.sub continuousAt_const)).eventually
      (gt_mem_nhds (by dsimp; rw [sub_self, norm_zero]; positivity))
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.eventually_nhds_iff.mp ((hΔΦ_nhd.and hΦ_nhd).and hdet_nhd)
  let ε₃ : ℝ := ε / (2 * C_inv); have hε₃_pos : 0 < ε₃ := by positivity
  filter_upwards [(ctx.tendsto_HbarRedCLM ε₂ hε₂_pos).eventually (gt_mem_nhds hη4), hev_S,
    (hscore_diff ε₃ hε₃_pos).eventually (gt_mem_nhds hη4),
    (ctx.hcons ctx.td.δ₀ ctx.td.hδ₀_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 8)),
    ctx.hproj_range.eventually (gt_mem_nhds (by positivity : 0 < η / 8))]
    with n hnH hnS hnsc hncons hnpr
  have hsub : {ω | ε ≤ ‖ctx.RRem n ω‖} ⊆
      (({ω | ctx.td.δ₀ ≤ paramSetDist (ctx.γ_hat n ω) ΓStar} ∪
        {ω | ctx.γ_hat n ω - ctx.proj (ctx.γ_hat n ω) ∉ LinearMap.range ctx.Q.toEuclideanLin}) ∪
        {ω | ε₂ ≤ ‖ctx.HbarRedCLM n ω - HStarCLM‖}) ∪
      ({ω | K ≤ ‖ctx.Sn n ω‖} ∪ {ω | ε₃ ≤ ‖ctx.QT (√(n : ℝ) • empiricalEstimatingEq ctx.M
        (ctx.proj (ctx.γ_hat n ω)) (fun i : Fin n ↦ ctx.Z i.1 ω)) - ctx.QT (ctx.Sn n ω)‖}) := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hnot; obtain ⟨⟨⟨hdist_lt, hrange⟩, hH_lt⟩, hS_lt, hsc_lt⟩ := hnot
    have hprop := hε₂ (by rwa [dist_eq_norm])
    have hGω : ctx.Good n ω := ⟨hdist_lt, hrange, isUnit_iff_ne_zero.mpr (by
      simpa [HbarRedCLM] using hprop.2)⟩
    have hmem_S : ctx.γ_hat n ω ∈ {γ | paramSetDist γ ΓStar < 2 * ctx.td.δ₀} := by
      change paramSetDist (ctx.γ_hat n ω) ΓStar < 2 * ctx.td.δ₀; linarith [ctx.td.hδ₀_pos]
    have htaylor := empAvg_taylor_on_tubular ctx.M ctx.μ ctx.hne ctx.hclosed ctx.hconv
      ctx.td.hS_conv ctx.td.hS_Γ₀ ctx.td.hstat_S ctx.td.ψ' ctx.td.hψ'_diff
      ctx.td.hψ'_cont (Z := ctx.Z) hdist_lt hmem_S
    let p₀ := ctx.proj (ctx.γ_hat n ω)
    have hp₀_mem : p₀ ∈ ΓStar :=
      Optimization.convexProj_mem ctx.hne ctx.hclosed ctx.hconv (ctx.γ_hat n ω)
    have hg_eq : ctx.QT (ctx.γ_hat n ω) - WithLp.toLp 2 ctx.gStar =
        ctx.QT (ctx.γ_hat n ω - p₀) := by
      rw [map_sub, show ctx.QT p₀ = WithLp.toLp 2 ctx.gStar from
        by ext i; exact congrFun (ctx.hgStar p₀ hp₀_mem) i]
    have h_lin_eq : ctx.HbarRedCLM n ω (ctx.QT (ctx.γ_hat n ω - p₀)) =
        ctx.QT (empiricalEstimatingEq ctx.M (ctx.γ_hat n ω) (fun i : Fin n ↦ ctx.Z i.1 ω)) -
        ctx.QT (empiricalEstimatingEq ctx.M p₀ (fun i : Fin n ↦ ctx.Z i.1 ω)) := by
      have h1 := range_Q_eq_Q_mul_transpose ctx.Q ctx.hQ_orth hrange
      dsimp only [p₀, proj] at h1 ⊢; rw [← map_sub ctx.QT, htaylor]
      rw [show ctx.HbarRedCLM n ω = ctx.QT.comp
          ((ctx.Hbar n ω).comp ctx.Q.toEuclideanLin.toContinuousLinearMap) from by
        rw [HbarRedCLM, HbarRed, toEuclideanCLM_conj]; rfl]
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
      dsimp only [QT]; simp only [LinearMap.coe_toContinuousLinearMap']; rw [h1]; rfl
    have hinv_id : Φ (ctx.HbarRedCLM n ω) * ctx.HbarRedCLM n ω = 1 := by
      dsimp only [Φ, HbarRedCLM]
      rw [StarAlgEquiv.symm_apply_apply, ← map_mul, Matrix.nonsing_inv_mul _ hGω.2.2, map_one]
    have hclamp : ctx.γClamp n ω = ctx.γ_hat n ω := by simp [γClamp, hGω.1]
    have hR_opt_eq : ctx.ROpt n ω = Φ (ctx.HbarRedCLM n ω) (ctx.QT (√(n : ℝ) •
        empiricalEstimatingEq ctx.M (ctx.γ_hat n ω) (fun i : Fin n ↦ ctx.Z i.1 ω))) := by
      dsimp only [ROpt]
      have hGω' : ω ∈ {ω | ctx.Good n ω} := hGω
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hGω' hnot]
      simp only [Φ, HbarRedCLM, StarAlgEquiv.symm_apply_apply, hclamp]
    have hZ_lin_eq : ctx.Zlin n ω = -Φ HStarCLM (ctx.QT (ctx.Sn n ω)) := by
      dsimp only [Φ, HStarCLM]; rw [StarAlgEquiv.symm_apply_apply]; ext i
      simp only [Zlin, QT, Matrix.toLpLin_apply, LinearMap.coe_toContinuousLinearMap']
      change ((-ctx.HStar⁻¹ * ctx.Qᵀ) *ᵥ (ctx.Sn n ω).ofLp) i =
        -(ctx.HStar⁻¹ *ᵥ (ctx.Qᵀ *ᵥ (ctx.Sn n ω).ofLp)) i
      rw [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Pi.neg_apply]
    let Ψ_p_red : F := ctx.QT (√(n : ℝ) • empiricalEstimatingEq ctx.M p₀
      (fun i : Fin n ↦ ctx.Z i.1 ω))
    have hLHS : √(n : ℝ) • (ctx.QT (ctx.γ_hat n ω) - WithLp.toLp 2 ctx.gStar) =
        ctx.ROpt n ω - Φ (ctx.HbarRedCLM n ω) Ψ_p_red := by
      calc √(n : ℝ) • (ctx.QT (ctx.γ_hat n ω) - WithLp.toLp 2 ctx.gStar)
        _ = Φ (ctx.HbarRedCLM n ω) (ctx.HbarRedCLM n ω
              (√(n : ℝ) • ctx.QT (ctx.γ_hat n ω - p₀))) := by
            rw [hg_eq, ← mul_apply_eq_comp, hinv_id, one_apply_eq_self]
        _ = Φ (ctx.HbarRedCLM n ω) (ctx.QT (√(n : ℝ) • empiricalEstimatingEq ctx.M (ctx.γ_hat n ω)
              (fun i : Fin n ↦ ctx.Z i.1 ω)) - Ψ_p_red) := by
            congr 1; rw [map_smul, h_lin_eq, smul_sub, map_smul]
            dsimp only [Ψ_p_red]; rw [map_smul]
        _ = ctx.ROpt n ω - Φ (ctx.HbarRedCLM n ω) Ψ_p_red := by rw [map_sub, hR_opt_eq]
    have hR_rem_eq : ctx.RRem n ω = -(Φ (ctx.HbarRedCLM n ω) (Ψ_p_red - ctx.QT (ctx.Sn n ω))) -
        ΔΦ (ctx.HbarRedCLM n ω) (ctx.QT (ctx.Sn n ω)) := by
      dsimp only [RRem, ΔΦ]; rw [hLHS, hZ_lin_eq, sub_apply, map_sub]; abel
    have hbound1 : ‖Φ (ctx.HbarRedCLM n ω) (Ψ_p_red - ctx.QT (ctx.Sn n ω))‖ < ε / 2 :=
      ((Φ _).le_opNorm _).trans_lt ((mul_lt_mul' hprop.1.2.le hsc_lt (norm_nonneg _)
        hC_inv_pos).trans_eq (by dsimp only [ε₃, C_inv]; field_simp [hC_inv_pos.ne']))
    have hbound2 : ‖ΔΦ (ctx.HbarRedCLM n ω) (ctx.QT (ctx.Sn n ω))‖ < ε / 2 := by
      have hSred : ‖ctx.QT (ctx.Sn n ω)‖ ≤ M_QT * K := (ctx.QT.le_opNorm _).trans
        (mul_le_mul (by dsimp [M_QT]; linarith) hS_lt.le (norm_nonneg _) hM_QT_pos.le)
      exact ((ΔΦ _).le_opNorm _).trans_lt
        (((mul_le_mul_of_nonneg_left hSred (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hprop.1.1 (by positivity))).trans_eq
        (by field_simp [hM_QT_pos.ne', hK_pos.ne']))
    have hlt : ‖ctx.RRem n ω‖ < ε := by
      rw [hR_rem_eq]; exact (norm_sub_le _ _).trans_lt (by rw [norm_neg]; linarith)
    exact not_le_of_gt hlt hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_sub_union5_le hsub).trans_lt (by dsimp only [ΓStar, proj] at *; linarith)

end

end BahadurSetup

private noncomputable def mkBahadurSetup {Θ B Ω : Type*} {p r₀ d L K r : ℕ} [MeasurableSpace Ω]
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (HStar SigmaTilde : Matrix (Fin r₀) (Fin r₀) ℝ)
    (gStar : Fin r₀ → ℝ) (hHess : AssHessian M μ Γ Q) (hVar : AssVariance M μ Γ Q SigmaTilde)
    (hne : (stationarySet M μ Γ).Nonempty)
    (hconstH : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ γStar * Q = HStar)
    (hgStar : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ *ᵥ γStar.ofLp = gStar)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → PerturbTrainingObs d L K r}
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hmap : P.map (Z 0) = μ) (γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (hγ_meas : ∀ n, AEMeasurable (γ_hat n) P)
    (hcons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
      ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0))
    (hproj_range : Tendsto (fun n : ℕ ↦ P.real {ω |
      γ_hat n ω - Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω) ∉
        LinearMap.range Q.toEuclideanLin})
      atTop (𝓝 0))
    (γStar₀ : EuclideanSpace ℝ (Fin p)) (hγStar₀ : γStar₀ ∈ stationarySet M μ Γ)
    (td : TubularNbhd M μ Γ Γ₀) : BahadurSetup Θ B p r₀ d L K r P :=
  let hHess' := assHessian_iff.mp hHess
  let hVar' := (assVariance_iff.mp hVar).2 γStar₀ hγStar₀
  let hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  let _ : IsProbabilityMeasure μ :=
    hmap ▸ (Measure.isProbabilityMeasure_map_iff hZ0).mpr inferInstance
  { M, μ, Γ, Γ₀, Q, HStar, SigmaTilde, gStar, hne,
    hclosed := hHess'.1, hconv := hHess'.2.1, hQ_orth := hHess'.2.2.2.2.1,
    hHStar_det := det_ne_zero_of_neg_posDef
      (by simpa only [hconstH γStar₀ hγStar₀] using hHess'.2.2.2.2.2 γStar₀ hγStar₀),
    hconstH, hgStar, Z, hindep, hident, hmap, γ_hat, hγ_meas, hcons, hproj_range,
    γStar₀, hγStar₀, hψ₀_Lp := hVar'.1, hCov₀_eq := hVar'.2, td }

/-- **Repaired Theorem `thm: normality_2` (Over-parameterized asymptotic normality under
projection stabilization, Appendix B.2, lines 1288–1298; proof in Appendix C, lines 1717–1804)**:
`√n • (Qᵀ γ̂_n - g*) = Z_lin + R_opt + R_rem` with `Z_lin →_d 𝒩(0, H*⁻¹ Σ̃ H*⁻¹ᵀ)`,
`R_opt = O_P(√n ‖Ψ_n(γ̂_n)‖)`, and `R_rem = o_P(1)`. -/
theorem overparametrized_asymptotic_normality
    {Θ B Ω : Type*} {p r₀ d L K r : ℕ} [MeasurableSpace Ω]
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (HStar SigmaTilde : Matrix (Fin r₀) (Fin r₀) ℝ)
    (gStar : Fin r₀ → ℝ) (hComp : AssCompact M μ Γ) (hSmooth : AssSmoothJ M μ Γ Γ₀)
    (hHess : AssHessian M μ Γ Q) (hVar : AssVariance M μ Γ Q SigmaTilde)
    (hne : (stationarySet M μ Γ).Nonempty)
    (hconstH : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ γStar * Q = HStar)
    (hgStar : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ *ᵥ γStar.ofLp = gStar)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → PerturbTrainingObs d L K r}
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hmap : P.map (Z 0) = μ) (γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (hγ_meas : ∀ n, AEMeasurable (γ_hat n) P)
    (hcons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
      ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0))
    (hproj_range : Tendsto (fun n : ℕ ↦ P.real {ω |
      γ_hat n ω - Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω) ∉
        LinearMap.range Q.toEuclideanLin})
      atTop (𝓝 0))
    (hstab : ∃ γStar₀ ∈ stationarySet M μ Γ, ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
      ε ≤ dist (Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω)) γStar₀})
      atTop (𝓝 0)) :
    let V_lim := HStar⁻¹ * SigmaTilde * HStar⁻¹.transpose
    ∃ Z_lin R_opt R_rem : ℕ → Ω → EuclideanSpace ℝ (Fin r₀),
      (∀ n, AEMeasurable (Z_lin n) P) ∧ (∀ n, AEMeasurable (R_opt n) P) ∧
      (∀ n, AEMeasurable (R_rem n) P) ∧
      (∀ (n : ℕ) ω, √(n : ℝ) • (Qᵀ.toEuclideanLin (γ_hat n ω) - WithLp.toLp 2 gStar) =
        Z_lin n ω + R_opt n ω + R_rem n ω) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {W : Ω' → EuclideanSpace ℝ (Fin r₀)}, HasLaw W (multivariateGaussian 0 V_lim) P' →
        TendstoInDistribution Z_lin atTop W (fun _ ↦ P) P') ∧
      (∃ C > 0, ∀ η > 0, ∀ᶠ n : ℕ in atTop, P.real {ω |
        C * (√(n : ℝ) * ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) <
          ‖R_opt n ω‖} < η) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖R_rem n ω‖}) atTop (𝓝 0)) := by
  classical
  obtain ⟨γStar₀, hγStar₀, hγStar₀_lim⟩ := hstab
  let E := EuclideanSpace ℝ (Fin p); let ΓStar := stationarySet M μ Γ
  obtain ⟨hclosed, hconv, _⟩ := assHessian_iff.mp hHess
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure μ :=
    hmap ▸ (Measure.isProbabilityMeasure_map_iff hZ0).mpr inferInstance
  obtain ⟨td⟩ := nonempty_tubularNbhd M μ Γ Γ₀ hComp hSmooth hne hclosed hconv
  let ctx := mkBahadurSetup M μ Γ Γ₀ Q HStar SigmaTilde gStar hHess hVar hne hconstH hgStar
    hindep hident hmap γ_hat hγ_meas hcons hproj_range γStar₀ hγStar₀ td
  refine ⟨ctx.Zlin, ctx.ROpt, ctx.RRem, ctx.aemeasurable_Zlin, ctx.aemeasurable_ROpt,
    ctx.aemeasurable_RRem, fun n ω ↦ by dsimp only [BahadurSetup.RRem]; abel,
    fun hW ↦ ctx.tendstoInDistribution_Zlin hW, ctx.ROpt_tight, ctx.RRem_tendsto_zero ?_⟩
  let K₀ : Set E := {γ : E | paramSetDist γ ΓStar ≤ td.δ₀}
  have hequi := empiricalProcess_equicontinuous_in_prob td.hK₀_comp hindep hident td.hψ_cont_K₀
    (fun γ hγ ↦ td.hψ_meas γ (td.hK₀_Γ hγ)) (hmap ▸ td.hD'_lp) td.hψ_lip_K₀
    (td.hstat_K₀ hγStar₀) (hmap ▸ td.hψ_lp γStar₀ (interior_subset (td.hstat_int hγStar₀)))
  have hpop_eq : ∀ γ ∈ K₀, popGrad M μ γ = ∫ ω', sampleScoreDiff M γ (Z 0 ω') ∂P := fun γ hγ ↦ by
    rw [popGrad_def, ← hmap, integral_map hZ0 (td.hψ_meas γ (td.hK₀_Γ hγ)).aestronglyMeasurable]
  have hD_map : Integrable td.D (P.map (Z 0)) := hmap ▸ td.hD_int
  have hD_ω : Integrable (fun ω' ↦ td.D (Z 0 ω')) P :=
    (integrable_map_measure hD_map.aestronglyMeasurable hZ0).mp hD_map
  let QT_clm : E →L[ℝ] EuclideanSpace ℝ (Fin r₀) := Qᵀ.toEuclideanLin.toContinuousLinearMap
  let M_QT : ℝ := ‖QT_clm‖ + 1; have hM_QT_pos : 0 < M_QT := by positivity
  intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨δ_eq, hδ_eq_pos, hev_eq⟩ := hequi (ε / M_QT) (div_pos hε hM_QT_pos) (η / 2) (half_pos hη)
  filter_upwards [hev_eq, (hγStar₀_lim δ_eq hδ_eq_pos).eventually (gt_mem_nhds (half_pos hη))]
    with n hn_eq hn_st
  let empProc : E → Ω → E := fun γ ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ •
    (∑ i ∈ Finset.range n, sampleScoreDiff M γ (Z i ω)) - ∫ ω', sampleScoreDiff M γ (Z 0 ω') ∂P)
  let modSet : Ω → Set ℝ := fun ω ↦
    {‖empProc γ₁ ω - empProc γ₂ ω‖ | (γ₁ ∈ K₀) (γ₂ ∈ K₀) (_hdist : dist γ₁ γ₂ ≤ δ_eq)}
  have hsub : {ω | ε ≤ ‖ctx.QT (√(n : ℝ) • empiricalEstimatingEq M
      (ctx.proj (γ_hat n ω)) (fun i : Fin n ↦ Z i.1 ω)) -
      ctx.QT (ctx.Sn n ω)‖} ⊆
      {ω | δ_eq ≤ dist (Optimization.convexProj ΓStar (γ_hat n ω)) γStar₀} ∪
      {ω | ε / M_QT ≤ sSup (modSet ω)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hnot; obtain ⟨hdist_lt, hsup_lt⟩ := hnot
    let p₀ := Optimization.convexProj ΓStar (γ_hat n ω)
    have hp₀_mem : p₀ ∈ ΓStar := Optimization.convexProj_mem hne hclosed hconv (γ_hat n ω)
    have hproc_eq (γ : E) (hγ_stat : γ ∈ ΓStar) :
        √(n : ℝ) • empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω) = empProc γ ω := by
      have hzero : ∫ ω', sampleScoreDiff M γ (Z 0 ω') ∂P = 0 := by
        rw [← hpop_eq γ (td.hstat_K₀ hγ_stat)]; exact (mem_stationarySet_iff.mp hγ_stat).2
      dsimp only [empProc]; rw [hzero, sub_zero, empiricalEstimatingEq_def,
        Fin.sum_univ_eq_sum_range (fun i ↦ sampleScoreDiff M γ (Z i ω)) n]
    have hbdd_mod : BddAbove (modSet ω) := by
      let B : ℝ := √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, td.D (Z i ω) +
        ∫ ω', td.D (Z 0 ω') ∂P)
      refine ⟨2 * B, ?_⟩; rintro _ ⟨γ₁, hγ₁, γ₂, hγ₂, _, rfl⟩
      have hbd (γ : E) (hγK : γ ∈ K₀) : ‖empProc γ ω‖ ≤ B := by
        dsimp only [empProc, B]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n)]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
          (Real.sqrt_nonneg n)
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ td.hψ_bd γ (td.hK₀_Γ hγK) (Z i ω)))
            (inv_nonneg.mpr (Nat.cast_nonneg n))
        · exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
            (ae_of_all P fun _ ↦ norm_nonneg _) hD_ω
            (ae_of_all P fun ω' ↦ td.hψ_bd γ (td.hK₀_Γ hγK) (Z 0 ω')))
      exact (norm_sub_le _ _).trans (by linarith [hbd γ₁ hγ₁, hbd γ₂ hγ₂])
    have hdiff_le : ‖empProc p₀ ω - empProc γStar₀ ω‖ ≤ sSup (modSet ω) :=
      le_csSup hbdd_mod ⟨p₀, td.hstat_K₀ hp₀_mem, γStar₀, td.hstat_K₀ hγStar₀, hdist_lt.le, rfl⟩
    have hnorm_lt : ‖QT_clm (√(n : ℝ) • empiricalEstimatingEq M p₀ (fun i : Fin n ↦ Z i.1 ω)) -
        QT_clm (√(n : ℝ) • empiricalEstimatingEq M γStar₀ (fun i : Fin n ↦ Z i.1 ω))‖ < ε := by
      rw [← map_sub, hproc_eq p₀ hp₀_mem, hproc_eq γStar₀ hγStar₀]
      exact (QT_clm.le_opNorm _).trans_lt ((mul_lt_mul' (by dsimp [M_QT]; linarith)
        (hdiff_le.trans_lt hsup_lt) (norm_nonneg _) hM_QT_pos).trans_eq
        (by field_simp [hM_QT_pos.ne']))
    exact not_le_of_gt hnorm_lt hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_sub_union2_le hsub).trans_lt (by
    linarith [show P.real {ω | ε / M_QT ≤ sSup (modSet ω)} < η / 2 from hn_eq,
      show P.real {ω | δ_eq ≤ dist (Optimization.convexProj ΓStar (γ_hat n ω)) γStar₀} < η / 2
        from hn_st])

/-- **Score-invariant companion to `overparametrized_asymptotic_normality`**: when
`Qᵀ ψ(γ*; obs)` is constant over `γ* ∈ Γ*`, the Bahadur expansion `√n • (Qᵀ γ̂_n - g*) =
Z_lin + R_opt + R_rem` holds without requiring `Π_{Γ*}(γ̂_n)` to converge in probability. -/
theorem overparametrized_asymptotic_normality_of_score_invariant
    {Θ B Ω : Type*} {p r₀ d L K r : ℕ} [MeasurableSpace Ω]
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (HStar SigmaTilde : Matrix (Fin r₀) (Fin r₀) ℝ)
    (gStar : Fin r₀ → ℝ) (hComp : AssCompact M μ Γ) (hSmooth : AssSmoothJ M μ Γ Γ₀)
    (hHess : AssHessian M μ Γ Q) (hVar : AssVariance M μ Γ Q SigmaTilde)
    (hne : (stationarySet M μ Γ).Nonempty)
    (hconstH : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ γStar * Q = HStar)
    (hgStar : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ *ᵥ γStar.ofLp = gStar)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → PerturbTrainingObs d L K r}
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hmap : P.map (Z 0) = μ) (γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (hγ_meas : ∀ n, AEMeasurable (γ_hat n) P)
    (hcons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
      ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0))
    (hproj_range : Tendsto (fun n : ℕ ↦ P.real {ω |
      γ_hat n ω - Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω) ∉
        LinearMap.range Q.toEuclideanLin})
      atTop (𝓝 0))
    (hinv : ∀ γ₁ ∈ stationarySet M μ Γ, ∀ γ₂ ∈ stationarySet M μ Γ, ∀ obs,
      Qᵀ *ᵥ (sampleScoreDiff M γ₁ obs).ofLp = Qᵀ *ᵥ (sampleScoreDiff M γ₂ obs).ofLp) :
    let V_lim := HStar⁻¹ * SigmaTilde * HStar⁻¹.transpose
    ∃ Z_lin R_opt R_rem : ℕ → Ω → EuclideanSpace ℝ (Fin r₀),
      (∀ n, AEMeasurable (Z_lin n) P) ∧ (∀ n, AEMeasurable (R_opt n) P) ∧
      (∀ n, AEMeasurable (R_rem n) P) ∧
      (∀ (n : ℕ) ω, √(n : ℝ) • (Qᵀ.toEuclideanLin (γ_hat n ω) - WithLp.toLp 2 gStar) =
        Z_lin n ω + R_opt n ω + R_rem n ω) ∧
      (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {W : Ω' → EuclideanSpace ℝ (Fin r₀)}, HasLaw W (multivariateGaussian 0 V_lim) P' →
        TendstoInDistribution Z_lin atTop W (fun _ ↦ P) P') ∧
      (∃ C > 0, ∀ η > 0, ∀ᶠ n : ℕ in atTop, P.real {ω |
        C * (√(n : ℝ) * ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) <
          ‖R_opt n ω‖} < η) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖R_rem n ω‖}) atTop (𝓝 0)) := by
  classical
  have ⟨γStar₀, hγStar₀⟩ := hne
  obtain ⟨hclosed, hconv, _⟩ := assHessian_iff.mp hHess
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have : IsProbabilityMeasure μ :=
    hmap ▸ (Measure.isProbabilityMeasure_map_iff hZ0).mpr inferInstance
  obtain ⟨td⟩ := nonempty_tubularNbhd M μ Γ Γ₀ hComp hSmooth hne hclosed hconv
  let ctx := mkBahadurSetup M μ Γ Γ₀ Q HStar SigmaTilde gStar hHess hVar hne hconstH hgStar
    hindep hident hmap γ_hat hγ_meas hcons hproj_range γStar₀ hγStar₀ td
  refine ⟨ctx.Zlin, ctx.ROpt, ctx.RRem, ctx.aemeasurable_Zlin, ctx.aemeasurable_ROpt,
    ctx.aemeasurable_RRem, fun n ω ↦ by dsimp only [BahadurSetup.RRem]; abel,
    fun hW ↦ ctx.tendstoInDistribution_Zlin hW, ctx.ROpt_tight, ctx.RRem_tendsto_zero ?_⟩
  intro ε hε
  have hset : ∀ n : ℕ, {ω | ε ≤ ‖ctx.QT (√(n : ℝ) • empiricalEstimatingEq ctx.M
      (ctx.proj (ctx.γ_hat n ω)) (fun i : Fin n ↦ ctx.Z i.1 ω)) -
      ctx.QT (ctx.Sn n ω)‖} = ∅ := fun n ↦
    Set.eq_empty_of_forall_notMem fun ω (h : ε ≤ _) ↦ by
      have hp := Optimization.convexProj_mem hne hclosed hconv (γ_hat n ω)
      have heq : ctx.QT (√(n : ℝ) • empiricalEstimatingEq ctx.M
          (ctx.proj (ctx.γ_hat n ω)) (fun i : Fin n ↦ ctx.Z i.1 ω)) -
          ctx.QT (ctx.Sn n ω) = 0 := by
        change Qᵀ.toEuclideanLin (√(n : ℝ) • empiricalEstimatingEq M
            (Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω))
            (fun i : Fin n ↦ Z i.1 ω)) -
          Qᵀ.toEuclideanLin (√(n : ℝ) • empiricalEstimatingEq M γStar₀
            (fun i : Fin n ↦ Z i.1 ω)) = 0
        rw [sub_eq_zero, map_smul, map_smul, empiricalEstimatingEq_def, empiricalEstimatingEq_def,
          map_smul, map_smul, map_sum, map_sum,
          Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ ?_]
        ext i; exact congrFun (hinv _ hp γStar₀ hγStar₀ (Z k.1 ω)) i
      rw [heq, norm_zero] at h; linarith
  simp_rw [hset, measureReal_empty]; exact tendsto_const_nhds

/-- Corollary of `overparametrized_asymptotic_normality` when `√n ‖Ψ_n(γ̂_n)‖ →p 0`:
`√n • (Qᵀ γ̂_n - g*)` converges in distribution to `𝒩(0, H*⁻¹ Σ̃ H*⁻¹ᵀ)`. -/
theorem overparametrized_asymptotic_normality_of_fast_opt
    {Θ B Ω Ω' : Type*} {p r₀ d L K r : ℕ} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (HStar SigmaTilde : Matrix (Fin r₀) (Fin r₀) ℝ)
    (gStar : Fin r₀ → ℝ) {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ → Ω → PerturbTrainingObs d L K r}
    {γ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {W : Ω' → EuclideanSpace ℝ (Fin r₀)}
    (hComp : AssCompact M μ Γ) (hSmooth : AssSmoothJ M μ Γ Γ₀) (hHess : AssHessian M μ Γ Q)
    (hVar : AssVariance M μ Γ Q SigmaTilde) (hne : (stationarySet M μ Γ).Nonempty)
    (hconstH : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ γStar * Q = HStar)
    (hgStar : ∀ γStar ∈ stationarySet M μ Γ, Qᵀ *ᵥ γStar.ofLp = gStar)
    (hindep : iIndepFun Z P) (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hmap : P.map (Z 0) = μ) (hγ_meas : ∀ n, AEMeasurable (γ_hat n) P)
    (hcons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
      ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0))
    (hproj_range : Tendsto (fun n : ℕ ↦ P.real {ω |
      γ_hat n ω - Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω) ∉
        LinearMap.range Q.toEuclideanLin})
      atTop (𝓝 0))
    (hstab : ∃ γStar₀ ∈ stationarySet M μ Γ, ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
      ε ≤ dist (Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω)) γStar₀})
      atTop (𝓝 0))
    (hfast : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
      √(n : ℝ) * ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖})
      atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0 (HStar⁻¹ * SigmaTilde * HStar⁻¹.transpose)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        √(n : ℝ) • (Qᵀ.toEuclideanLin (γ_hat n ω) - WithLp.toLp 2 gStar))
      atTop W (fun _ ↦ P) P' := by
  obtain ⟨Z_lin, R_opt, R_rem, _, _, _, hdecomp, hdist, ⟨C, hC_pos, hopt⟩, hrem⟩ :=
    overparametrized_asymptotic_normality M μ Γ Γ₀ Q HStar SigmaTilde gStar
      hComp hSmooth hHess hVar hne hconstH hgStar hindep hident hmap γ_hat hγ_meas
      hcons hproj_range hstab
  have hopt_zero : ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖R_opt n ω‖}) atTop (𝓝 0) := by
    intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    filter_upwards [hopt (η / 2) (half_pos hη),
      (hfast (ε / C) (div_pos hε hC_pos)).eventually (gt_mem_nhds (half_pos hη))] with n hn1 hn2
    have hsub : {ω | ε ≤ ‖R_opt n ω‖} ⊆ {ω | C * (√(n : ℝ) * ‖empiricalEstimatingEq M
        (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) < ‖R_opt n ω‖} ∪ {ω | ε / C ≤ √(n : ℝ) *
        ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hnot
      have h1 := mul_lt_mul_of_pos_left hnot.2 hC_pos; rw [mul_div_cancel₀ _ hC_pos.ne'] at h1
      linarith [hnot.1, hω]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_sub_union2_le hsub).trans_lt (by linarith)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge (hdist hW)
    (fun n ↦ ((Qᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp_aemeasurable
      (hγ_meas n)).sub_const (WithLp.toLp 2 gStar)).const_smul (√(n : ℝ))) fun ε hε ↦ ?_
  refine tendsto_probReal_of_sub_union2 (fun n ω hω ↦ ?_)
    (hopt_zero (ε / 2) (half_pos hε)) (hrem (ε / 2) (half_pos hε))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hnot
  rw [dist_eq_norm, hdecomp n ω, show Z_lin n ω + R_opt n ω + R_rem n ω - Z_lin n ω =
    R_opt n ω + R_rem n ω by abel] at hω
  linarith [norm_add_le (R_opt n ω) (R_rem n ω), hnot.1, hnot.2]

end AsymptoticNormality

end Papers.arxiv_2605_13284
