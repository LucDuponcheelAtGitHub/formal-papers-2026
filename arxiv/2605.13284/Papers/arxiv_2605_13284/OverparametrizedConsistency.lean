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
public import Papers.arxiv_2605_13284.UniformConvergence
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Moments.Covariance
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Over-Parameterized Consistency, Convex Projection, and Identifiable Components

This module formalizes Section 3, Appendix B.2, and Appendix C (lines 1414–1457 & 1616–1636) of
Cen et al. (`arXiv:2605.13284v1`) in the over-parameterized setting:

* `AssSmoothJ`, `hessMat`, `AssHessian`, `AssVariance`: smoothness, Hessian rank/definiteness,
  and invariant reduced covariance assumptions, with parametric differentiation (`∇_γ (∇J) = H`)
  and finite-sample covariance identity `covMatrix_sqrt_nsmul_empiricalEstimatingEq_eq`.
* `overparametrized_consistency` (`thm: consistency_2`): `d(γ̂_n, Γ*) →p 0`.
* `dist_convexProj_eq_paramSetDist`, `measurable_convexProj`: metric-distance and measurability
  bridges for `Optimization.convexProj` (`PaperLib.Optimization.FirstOrder.ConvexProjection`).
* `unique_identifiable_component_part1`, `subsingleton_proj_stationarySet`,
  `existsUnique_proj_stationarySet`, `unique_identifiable_component_part2`,
  `unique_identifiable_component_part2_of_rel_interior`: repaired Lemma 1 (`lem: unique_iden`).

## Source correspondence

* `ass: smooth_J` (`arxiv_main.tex:493-499`) ↦ `AssSmoothJ`
* `ass: Hessian` (`arxiv_main.tex:538-544`) ↦ `AssHessian`
* `ass: variance` (`arxiv_main.tex:1267-1273`) ↦ `AssVariance`
* `thm: consistency_2` (`arxiv_main.tex:525-530`, `1616-1636`) ↦ `overparametrized_consistency`
* `lem: unique_iden` (`arxiv_main.tex:1414-1457`) ↦ `unique_identifiable_component_part1`,
  `unique_identifiable_component_part2`, `unique_identifiable_component_part2_of_rel_interior`

## Formalization notes

* Assumption `ass: smooth_J` (`arxiv_main.tex:493-499`) omits measurability in `z` and uniform
  integrable/`L²` dominating envelopes (`D`, `D'`); `AssSmoothJ` repairs these omissions. See
  `Papers/arxiv-2605.13284/EnvelopeErrata.lean` and `README.md#formalization-notes`.
* Lemma 1 (`lem: unique_iden`, Appendix C, lines 1414–1457) omits necessary alignment and
  relative-interior hypotheses; see `Papers/arxiv-2605.13284/Errata.lean` and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology InnerProductSpace

namespace Papers.arxiv_2605_13284

/-! ### 1. Regularity Assumptions and Parametric Differentiation -/

section Assumptions

variable {E Θ B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] {d L K r : ℕ}

/-- **Assumption `ass: smooth_J` (Smoothness, Section 3, lines 493–499)**:
There exists an open neighborhood `Γ₀` of `Γ*` such that `ψ(·; z)` is continuously Fréchet
differentiable on `Γ₀` with measurable, `L²(μ)`-dominated derivative `ψ'`, while `ψ` is
continuous, measurable, dominated by an integrable envelope `D`, and `L²(μ)`-integrable on `Γ`. -/
def AssSmoothJ (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ Γ₀ : Set E) : Prop :=
  IsOpen Γ₀ ∧ stationarySet M μ Γ ⊆ Γ₀ ∧
    (∀ z, ContinuousOn (fun γ ↦ sampleScoreDiff M γ z) Γ) ∧
    (∀ γ ∈ Γ, Measurable (fun z ↦ sampleScoreDiff M γ z)) ∧
    (∃ D : PerturbTrainingObs d L K r → ℝ,
      Integrable D μ ∧ ∀ γ ∈ Γ, ∀ z, ‖sampleScoreDiff M γ z‖ ≤ D z) ∧
    (∀ γ ∈ Γ, MemLp (sampleScoreDiff M γ) 2 μ) ∧
    ∃ ψ' : E → PerturbTrainingObs d L K r → (E →L[ℝ] E),
      (∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ) ∧
      (∀ z, ContinuousOn (fun γ ↦ ψ' γ z) Γ₀) ∧ (∀ γ ∈ Γ₀, Measurable (fun z ↦ ψ' γ z)) ∧
      ∃ D' : PerturbTrainingObs d L K r → ℝ, MemLp D' 2 μ ∧ ∀ γ ∈ Γ₀, ∀ z, ‖ψ' γ z‖ ≤ D' z

theorem assSmoothJ_def (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ Γ₀ : Set E) :
    AssSmoothJ M μ Γ Γ₀ = (IsOpen Γ₀ ∧ stationarySet M μ Γ ⊆ Γ₀ ∧
      (∀ z, ContinuousOn (fun γ ↦ sampleScoreDiff M γ z) Γ) ∧
      (∀ γ ∈ Γ, Measurable (fun z ↦ sampleScoreDiff M γ z)) ∧
      (∃ D : PerturbTrainingObs d L K r → ℝ,
        Integrable D μ ∧ ∀ γ ∈ Γ, ∀ z, ‖sampleScoreDiff M γ z‖ ≤ D z) ∧
      (∀ γ ∈ Γ, MemLp (sampleScoreDiff M γ) 2 μ) ∧
      ∃ ψ' : E → PerturbTrainingObs d L K r → (E →L[ℝ] E),
        (∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ) ∧
        (∀ z, ContinuousOn (fun γ ↦ ψ' γ z) Γ₀) ∧ (∀ γ ∈ Γ₀, Measurable (fun z ↦ ψ' γ z)) ∧
        ∃ D' : PerturbTrainingObs d L K r → ℝ, MemLp D' 2 μ ∧ ∀ γ ∈ Γ₀, ∀ z, ‖ψ' γ z‖ ≤ D' z) := by
  rfl

@[simp]
theorem assSmoothJ_iff {M : ContinuousPerturbModel E Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ Γ₀ : Set E} :
    AssSmoothJ M μ Γ Γ₀ ↔ IsOpen Γ₀ ∧ stationarySet M μ Γ ⊆ Γ₀ ∧
      (∀ z, ContinuousOn (fun γ ↦ sampleScoreDiff M γ z) Γ) ∧
      (∀ γ ∈ Γ, Measurable (fun z ↦ sampleScoreDiff M γ z)) ∧
      (∃ D : PerturbTrainingObs d L K r → ℝ,
        Integrable D μ ∧ ∀ γ ∈ Γ, ∀ z, ‖sampleScoreDiff M γ z‖ ≤ D z) ∧
      (∀ γ ∈ Γ, MemLp (sampleScoreDiff M γ) 2 μ) ∧
      ∃ ψ' : E → PerturbTrainingObs d L K r → (E →L[ℝ] E),
        (∀ γ ∈ Γ₀, ∀ z, HasFDerivAt (fun x ↦ sampleScoreDiff M x z) (ψ' γ z) γ) ∧
        (∀ z, ContinuousOn (fun γ ↦ ψ' γ z) Γ₀) ∧ (∀ γ ∈ Γ₀, Measurable (fun z ↦ ψ' γ z)) ∧
        ∃ D' : PerturbTrainingObs d L K r → ℝ, MemLp D' 2 μ ∧ ∀ γ ∈ Γ₀, ∀ z, ‖ψ' γ z‖ ≤ D' z := by
  rfl

end Assumptions

section MatrixAssumptions

variable {Θ B : Type*} {d L K r p r₀ : ℕ}

/-- Matrix representation of the population Hessian `H(γ) := 𝔼[∇_γ ψ(γ; obs)]` on
`EuclideanSpace ℝ (Fin p)`. -/
def hessMat (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian M μ γ)

theorem hessMat_def (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ : EuclideanSpace ℝ (Fin p)) :
    hessMat M μ γ = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (popHessian M μ γ) := by rfl

private lemma toEuclideanLin_hessMat
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γ v : EuclideanSpace ℝ (Fin p)) :
    (hessMat M μ γ).toEuclideanLin v = popHessian M μ γ v := by
  rw [hessMat_def, ← Matrix.toEuclideanCLM_apply]; simp

/-- **Assumption `ass: Hessian` (Hessian matrices, Section 3, lines 538–544)**:
(i) `Γ*` is closed and convex; (ii) `H(γ*)` is continuous and has constant rank on `Γ*`;
(iii) there exists a column-orthonormal matrix `Q ∈ ℝ^{p × r₀}` (`Qᵀ Q = I`) such that
`H* := Qᵀ H(γ*) Q` is strictly negative definite for every `γ* ∈ Γ*`. -/
def AssHessian (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin r₀) ℝ) : Prop :=
  IsClosed (stationarySet M μ Γ) ∧ Convex ℝ (stationarySet M μ Γ) ∧
    ContinuousOn (popHessian M μ) (stationarySet M μ Γ) ∧
    (∃ rk : ℕ, ∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).rank = rk) ∧
    Qᵀ * Q = 1 ∧ ∀ γStar ∈ stationarySet M μ Γ, (-(Qᵀ * hessMat M μ γStar * Q)).PosDef

theorem assHessian_def (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin r₀) ℝ) :
    AssHessian M μ Γ Q = (IsClosed (stationarySet M μ Γ) ∧ Convex ℝ (stationarySet M μ Γ) ∧
      ContinuousOn (popHessian M μ) (stationarySet M μ Γ) ∧
      (∃ rk : ℕ, ∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).rank = rk) ∧
      Qᵀ * Q = 1 ∧ ∀ γStar ∈ stationarySet M μ Γ, (-(Qᵀ * hessMat M μ γStar * Q)).PosDef) := by
  rfl

@[simp]
theorem assHessian_iff {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set (EuclideanSpace ℝ (Fin p))}
    {Q : Matrix (Fin p) (Fin r₀) ℝ} :
    AssHessian M μ Γ Q ↔ IsClosed (stationarySet M μ Γ) ∧ Convex ℝ (stationarySet M μ Γ) ∧
      ContinuousOn (popHessian M μ) (stationarySet M μ Γ) ∧
      (∃ rk : ℕ, ∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).rank = rk) ∧
      Qᵀ * Q = 1 ∧ ∀ γStar ∈ stationarySet M μ Γ, (-(Qᵀ * hessMat M μ γStar * Q)).PosDef := by
  rfl

/-- **Assumption `ass: variance` (Variance, Appendix B.2, lines 1267–1273)**:
The reduced covariance matrix `Σ̃ := Qᵀ Cov(ψ(γ*; obs)) Q` is positive definite and constant
across all `γ* ∈ Γ*`, with `ψ(γ*; ·) ∈ L²(μ)` for every `γ* ∈ Γ*`. -/
def AssVariance (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (SigmaTilde : Matrix (Fin r₀) (Fin r₀) ℝ) : Prop :=
  SigmaTilde.PosDef ∧ ∀ γStar ∈ stationarySet M μ Γ,
    MemLp (sampleScoreDiff M γStar) 2 μ ∧
      Qᵀ * TauCeti.covMatrix (μ.map (sampleScoreDiff M γStar)) * Q = SigmaTilde

theorem assVariance_def (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ : Set (EuclideanSpace ℝ (Fin p)))
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (SigmaTilde : Matrix (Fin r₀) (Fin r₀) ℝ) :
    AssVariance M μ Γ Q SigmaTilde = (SigmaTilde.PosDef ∧ ∀ γStar ∈ stationarySet M μ Γ,
      MemLp (sampleScoreDiff M γStar) 2 μ ∧
        Qᵀ * TauCeti.covMatrix (μ.map (sampleScoreDiff M γStar)) * Q = SigmaTilde) := by rfl

@[simp]
theorem assVariance_iff {M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r}
    {μ : Measure (PerturbTrainingObs d L K r)} {Γ : Set (EuclideanSpace ℝ (Fin p))}
    {Q : Matrix (Fin p) (Fin r₀) ℝ} {SigmaTilde : Matrix (Fin r₀) (Fin r₀) ℝ} :
    AssVariance M μ Γ Q SigmaTilde ↔ SigmaTilde.PosDef ∧ ∀ γStar ∈ stationarySet M μ Γ,
      MemLp (sampleScoreDiff M γStar) 2 μ ∧
        Qᵀ * TauCeti.covMatrix (μ.map (sampleScoreDiff M γStar)) * Q = SigmaTilde := by rfl

private lemma memLp_sum_finset {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  revert hf
  exact Finset.induction_on s (fun _ ↦ by simp) fun a s has ih hf ↦ by
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert has
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Exact finite-sample covariance identity for i.i.d. observations `Z` with law `μ`: for every
`n ≥ 1`, `Cov(√n Ψ_n(γ*)) = Cov(ψ(γ*; obs))`. -/
theorem covMatrix_sqrt_nsmul_empiricalEstimatingEq_eq
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (γStar : EuclideanSpace ℝ (Fin p))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → PerturbTrainingObs d L K r}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hmap : P.map (Z 0) = μ) (hL2 : MemLp (sampleScoreDiff M γStar) 2 μ)
    {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.covMatrix (P.map (fun ω ↦
        √(n : ℝ) • empiricalEstimatingEq M γStar (fun i : Fin n ↦ Z i.1 ω))) =
      TauCeti.covMatrix (μ.map (sampleScoreDiff M γStar)) := by
  let f : PerturbTrainingObs d L K r → EuclideanSpace ℝ (Fin p) := sampleScoreDiff M γStar
  have hf_aes : AEStronglyMeasurable f μ := hL2.aestronglyMeasurable
  let g : PerturbTrainingObs d L K r → EuclideanSpace ℝ (Fin p) := hf_aes.mk f
  have hg_meas : Measurable g := hf_aes.stronglyMeasurable_mk.measurable
  have hfg_ae : f =ᵐ[μ] g := hf_aes.ae_eq_mk
  have hmap_i : ∀ i : ℕ, P.map (Z i) = μ := fun i ↦ (hident i).map_eq.trans hmap
  have hf_lp_i : ∀ i : ℕ, MemLp (fun ω ↦ f (Z i ω)) 2 P := fun i ↦ by
    have ha : AEStronglyMeasurable f (P.map (Z i)) := by rwa [hmap_i i]
    have hl : MemLp f 2 (P.map (Z i)) := by rwa [hmap_i i]
    exact (memLp_map_measure_iff ha (hident i).aemeasurable_fst).mp hl
  have hfg_i : ∀ i : ℕ, (fun ω ↦ f (Z i ω)) =ᵐ[P] (fun ω ↦ g (Z i ω)) := fun i ↦ by
    have h1 : ∀ᵐ z ∂(P.map (Z i)), f z = g z := by rwa [hmap_i i]
    exact ae_of_ae_map (hident i).aemeasurable_fst h1
  have hg_coord_lp : ∀ (i : ℕ) (a : Fin p), MemLp (fun ω ↦ (g (Z i ω)) a) 2 P := fun i a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).lipschitzWith.comp_memLp (by simp)
      ((hf_lp_i i).ae_eq (hfg_i i))
  let c : ℝ := √(n : ℝ) * (n : ℝ)⁻¹
  let S : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
    √(n : ℝ) • empiricalEstimatingEq M γStar (fun i : Fin n ↦ Z i.1 ω)
  have hS_aes : AEStronglyMeasurable S P := by
    have hEq : S = fun ω ↦ c • ∑ i : Fin n, f (Z i.1 ω) := by
      ext ω a; simp [S, empiricalEstimatingEq_def, f, c, smul_smul]
    rw [hEq]
    exact ((memLp_sum_finset Finset.univ fun (i : Fin n) _ ↦ hf_lp_i i.1).const_smul
      c).aestronglyMeasurable
  have hcoord_aes : ∀ (ν : Measure (EuclideanSpace ℝ (Fin p))) (a : Fin p),
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin p) ↦ z a) ν := fun _ a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.aestronglyMeasurable
  ext a b
  rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
    covariance_map (hcoord_aes _ a) (hcoord_aes _ b) hS_aes.aemeasurable,
    covariance_map (hcoord_aes _ a) (hcoord_aes _ b) hf_aes.aemeasurable]
  have h_mu : cov[(fun z : EuclideanSpace ℝ (Fin p) ↦ z a) ∘ f,
      (fun z : EuclideanSpace ℝ (Fin p) ↦ z b) ∘ f; μ] =
      cov[fun z ↦ g z a, fun z ↦ g z b; μ] :=
    TauCeti.covariance_congr_ae
      (hfg_ae.mono fun z hz ↦ congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v a) hz)
      (hfg_ae.mono fun z hz ↦ congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v b) hz)
  rw [h_mu]
  have hS_coord : ∀ (k : Fin p),
      (fun ω ↦ (S ω) k) =ᵐ[P] (fun ω ↦ c * ∑ i : Fin n, (g (Z i.1 ω)) k) := fun k ↦ by
    have h_all : ∀ᵐ ω ∂P, ∀ i : Fin n, (f (Z i.1 ω)) k = (g (Z i.1 ω)) k :=
      ae_all_iff.mpr fun i ↦
        (hfg_i i.1).mono fun ω hω ↦ congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v k) hω
    refine h_all.mono fun ω hω ↦ ?_
    change (√(n : ℝ) • empiricalEstimatingEq M γStar (fun i : Fin n ↦ Z i.1 ω)) k =
      c * ∑ i : Fin n, (g (Z i.1 ω)) k
    have hproj_sum : (∑ i : Fin n, f (Z i.1 ω)) k = ∑ i : Fin n, (f (Z i.1 ω)) k :=
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) k) (fun i : Fin n ↦ f (Z i.1 ω)) Finset.univ
    rw [empiricalEstimatingEq_def, smul_smul, PiLp.smul_apply, smul_eq_mul, hproj_sum,
      Finset.sum_congr rfl fun i _ ↦ hω i]
  dsimp only [Function.comp_def]
  rw [TauCeti.covariance_congr_ae (hS_coord a) (hS_coord b)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  have hc1 := covariance_fun_sum_left (fun (i : Fin n) ↦ hg_coord_lp i.1 a)
    (memLp_sum_finset Finset.univ fun (j : Fin n) _ ↦ hg_coord_lp j.1 b)
  rw [hc1]
  have hsum_eq :
      ∑ i : Fin n, cov[fun ω ↦ (g (Z i.1 ω)) a, fun ω ↦ ∑ j : Fin n, (g (Z j.1 ω)) b; P] =
      ∑ _i : Fin n, cov[fun z ↦ g z a, fun z ↦ g z b; μ] := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_fun_sum_right (fun (j : Fin n) ↦ hg_coord_lp j.1 b) (hg_coord_lp i.1 a),
      Finset.sum_eq_single i]
    · have hga : AEStronglyMeasurable (fun z ↦ g z a) (P.map (Z i.1)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp hg_meas).aestronglyMeasurable
      have hgb : AEStronglyMeasurable (fun z ↦ g z b) (P.map (Z i.1)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.comp hg_meas).aestronglyMeasurable
      rw [← hmap_i i.1, covariance_map hga hgb (hident i.1).aemeasurable_fst]; rfl
    · intro j _ hij
      have hind : (fun ω ↦ (g (Z i.1 ω)) a) ⟂ᵢ[P] (fun ω ↦ (g (Z j.1 ω)) b) :=
        (hindep (fun h ↦ hij (Fin.ext h).symm)).comp
          ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp hg_meas)
          ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.comp hg_meas)
      exact hind.covariance_eq_zero (hg_coord_lp i.1 a) (hg_coord_lp j.1 b)
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_sq : c * (c * (n : ℝ)) = 1 := by
    dsimp only [c]
    calc (√(n : ℝ) * (n : ℝ)⁻¹) * ((√(n : ℝ) * (n : ℝ)⁻¹) * n)
      _ = (√(n : ℝ) * √(n : ℝ)) * ((n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * n)) := by ring
      _ = n * ((n : ℝ)⁻¹ * 1) := by rw [Real.mul_self_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne']
      _ = 1 := by rw [mul_one, mul_inv_cancel₀ hn_pos.ne']
  calc c * (c * ((n : ℝ) * cov[fun z ↦ g z a, fun z ↦ g z b; μ]))
    _ = (c * (c * (n : ℝ))) * cov[fun z ↦ g z a, fun z ↦ g z b; μ] := by ring
    _ = cov[fun z ↦ g z a, fun z ↦ g z b; μ] := by rw [hc_sq, one_mul]

end MatrixAssumptions

section ParametricDifferentiation

variable {E Θ B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] {d L K r : ℕ}

/-- Under `AssSmoothJ`, the population gradient `∇J(γ) = 𝔼[ψ(γ; obs)]` is Fréchet differentiable
at every `γ ∈ Γ₀ ∩ interior Γ` with derivative equal to the population Hessian `H(γ)`. -/
theorem hasFDerivAt_popGrad_of_assSmoothJ [BorelSpace E]
    (M : ContinuousPerturbModel E Θ B d L K r)
    {μ : Measure (PerturbTrainingObs d L K r)} [IsFiniteMeasure μ]
    {Γ Γ₀ : Set E} (hSmooth : AssSmoothJ M μ Γ Γ₀)
    {γ : E} (hγ₀ : γ ∈ Γ₀) (hγ_int : γ ∈ interior Γ) :
    HasFDerivAt (popGrad M μ) (popHessian M μ γ) γ := by
  obtain ⟨hΓ₀_open, _, _, hψ_meas, ⟨D, hD_int, hD_bound⟩, _,
    ⟨ψ', hψ_deriv, _, hψ'_meas, ⟨D', hD'_lp, hD'_bound⟩⟩⟩ := hSmooth
  let s : Set E := Γ₀ ∩ interior Γ
  have hs : s ∈ 𝓝 γ := (hΓ₀_open.inter isOpen_interior).mem_nhds ⟨hγ₀, hγ_int⟩
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le hs
    (Filter.eventually_of_mem hs fun x hx ↦
      (hψ_meas x (interior_subset hx.2)).aestronglyMeasurable)
    (hD_int.mono' (hψ_meas γ (interior_subset hγ_int)).aestronglyMeasurable
      (ae_of_all μ fun z ↦ hD_bound γ (interior_subset hγ_int) z))
    (hψ'_meas γ hγ₀).aestronglyMeasurable
    (ae_of_all μ fun z x hx ↦ hD'_bound x hx.1 z)
    (hD'_lp.integrable one_le_two)
    (ae_of_all μ fun z x hx ↦ hψ_deriv x hx.1 z)
  have hgrad_eq : (fun x ↦ ∫ z, sampleScoreDiff M x z ∂μ) = popGrad M μ := by
    ext x; exact (popGrad_def M μ x).symm
  have hhess_eq : (∫ z, ψ' γ z ∂μ) = popHessian M μ γ := by
    rw [popHessian_def]
    exact integral_congr_ae (ae_of_all μ fun z ↦ (hψ_deriv γ hγ₀ z).fderiv.symm)
  rwa [hgrad_eq, hhess_eq] at hfd

/-- Under `AssSmoothJ`, the population Hessian `H(γ)` is continuous on `Γ₀`. -/
theorem continuousOn_popHessian_of_assSmoothJ
    (M : ContinuousPerturbModel E Θ B d L K r)
    {μ : Measure (PerturbTrainingObs d L K r)} [IsFiniteMeasure μ]
    {Γ Γ₀ : Set E} (hSmooth : AssSmoothJ M μ Γ Γ₀) :
    ContinuousOn (popHessian M μ) Γ₀ := by
  obtain ⟨_, _, _, _, _, _, ⟨ψ', hψ_deriv, hψ'_cont, hψ'_meas, ⟨D', hD'_lp, hD'_bound⟩⟩⟩ := hSmooth
  have hcont : ContinuousOn (fun γ ↦ ∫ z, ψ' γ z ∂μ) Γ₀ :=
    MeasureTheory.continuousOn_of_dominated
      (fun γ hγ ↦ (hψ'_meas γ hγ).aestronglyMeasurable)
      (fun γ hγ ↦ ae_of_all μ fun z ↦ hD'_bound γ hγ z)
      (hD'_lp.integrable one_le_two) (ae_of_all μ fun z ↦ hψ'_cont z)
  refine hcont.congr fun γ hγ ↦ ?_
  rw [popHessian_def]
  exact integral_congr_ae (ae_of_all μ fun z ↦ (hψ_deriv γ hγ z).fderiv)

/-- Under `AssSmoothJ`, the matrix representation `hessMat M μ` is continuous on `Γ₀`. -/
theorem continuousOn_hessMat_of_assSmoothJ
    {Θ B : Type*} {d L K r p : ℕ}
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    {μ : Measure (PerturbTrainingObs d L K r)} [IsFiniteMeasure μ]
    {Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p))} (hSmooth : AssSmoothJ M μ Γ Γ₀) :
    ContinuousOn (hessMat M μ) Γ₀ :=
  ((Matrix.continuous_toEuclideanCLM_symm (𝕜 := ℝ) (ι := Fin p)).comp_continuousOn
    (continuousOn_popHessian_of_assSmoothJ M hSmooth)).congr fun γ _ ↦ (hessMat_def M μ γ).symm

end ParametricDifferentiation

/-! ### 2. Over-Parameterized Consistency (`thm: consistency_2`) -/

section OverparametrizedConsistency

/-- **Theorem `thm: consistency_2` (Over-parameterized asymptotic consistency, Section 3,
lines 525–530; proof in Appendix C, lines 1616–1636)**:
Under `AssCompact`, `AssSmoothJ`, nonempty stationary set `Γ*`, and i.i.d. observations `Z`,
any estimator sequence `γ̂_n ∈ Γ` satisfying `‖Ψ_n(γ̂_n)‖ →p 0` satisfies `d(γ̂_n, Γ*) →p 0`. -/
theorem overparametrized_consistency
    {E Θ B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {d L K r : ℕ}
    (M : ContinuousPerturbModel E Θ B d L K r)
    (μ : Measure (PerturbTrainingObs d L K r)) (Γ Γ₀ : Set E)
    (hComp : AssCompact M μ Γ) (hSmooth : AssSmoothJ M μ Γ Γ₀)
    (hne : (stationarySet M μ Γ).Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → PerturbTrainingObs d L K r}
    (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[P] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hmap : P.map (Z 0) = μ) (γ_hat : ℕ → Ω → E) (hmem : ∀ n ω, γ_hat n ω ∈ Γ)
    (hzero : ∀ c > 0, Tendsto (fun n ↦ P.real {ω |
      c ≤ ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖}) atTop (𝓝 0)) :
    ∀ ε > 0,
      Tendsto (fun n ↦ P.real {ω |
        ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P.real {ω |
        ∀ γStar ∈ stationarySet M μ Γ, ε ≤ dist (γ_hat n ω) γStar}) atTop (𝓝 0) := by
  classical
  intro ε hε
  obtain ⟨hΓ_comp, _⟩ := (assCompact_iff).mp hComp
  obtain ⟨_, _, hψ_cont, hψ_meas, ⟨D, _, hD_bound⟩, _, _⟩ := (assSmoothJ_iff).mp hSmooth
  have hZ0 : AEMeasurable (Z 0) P := (hident 0).aemeasurable_fst
  have hD_int_Z0 : Integrable D (P.map (Z 0)) := by rwa [hmap]
  have hpop_cont : ContinuousOn (popGrad M μ) Γ := by
    have hcont : ContinuousOn (fun γ ↦ ∫ ω, sampleScoreDiff M γ (Z 0 ω) ∂P) Γ :=
      continuousOn_expect_of_dominated hZ0 hψ_cont hψ_meas hD_int_Z0 hD_bound
    refine hcont.congr fun γ hγ ↦ ?_
    rw [popGrad_def, ← hmap, integral_map hZ0 (hψ_meas γ hγ).aestronglyMeasurable]
  let Sε : Set E := {γ ∈ Γ | ε ≤ paramSetDist γ (stationarySet M μ Γ)}
  have hmain : Tendsto (fun n ↦ P.real {ω |
      ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0) := by
    rcases Sε.eq_empty_or_nonempty with hSε_empty | hSε_ne
    · have hzero_evt : ∀ n, P.real {ω | ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)} = 0 :=
          fun n ↦ by
        have hset : {ω | ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hle
          have hmem_S : γ_hat n ω ∈ Sε := ⟨hmem n ω, hle⟩
          rwa [hSε_empty] at hmem_S
        rw [hset, measureReal_empty]
      simp only [hzero_evt]; exact tendsto_const_nhds
    · have hSε_comp : IsCompact Sε := by
        change IsCompact (Γ ∩ {γ | ε ≤ paramSetDist γ (stationarySet M μ Γ)})
        refine hΓ_comp.inter_right ?_
        simpa only [paramSetDist_def] using
          isClosed_le continuous_const (Metric.continuous_infDist_pt (stationarySet M μ Γ))
      obtain ⟨γ_min, hγ_min_mem, hγ_min⟩ :=
        hSε_comp.exists_isMinOn hSε_ne (hpop_cont.mono (fun (_ : E) (hx : _ ∈ Sε) ↦ hx.1)).norm
      let η : ℝ := ‖popGrad M μ γ_min‖
      have hη_pos : 0 < η := by
        refine lt_of_le_of_ne (norm_nonneg _) (fun hzero_eq ↦ ?_)
        have hstat : γ_min ∈ stationarySet M μ Γ :=
          mem_stationarySet_iff.mpr ⟨hγ_min_mem.1, norm_eq_zero.mp hzero_eq.symm⟩
        linarith [hγ_min_mem.2, paramSetDist_eq_zero_of_mem hstat]
      have hulln := ulln_tendstoInMeasure_banach hΓ_comp hindep hident hψ_cont hψ_meas hD_int_Z0
        hD_bound (η / 2) (by positivity)
      have hulln' : Tendsto (fun n ↦ P.real {ω | η / 2 ≤ sSup ((fun γ ↦
          ‖empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω) - popGrad M μ γ‖) '' Γ)})
          atTop (𝓝 0) := by
        refine hulln.congr fun n ↦ ?_; congr 1; ext ω; simp only [Set.mem_ofPred_eq]
        rw [show ((fun γ ↦ ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, sampleScoreDiff M γ (Z i ω) -
              ∫ ω', sampleScoreDiff M γ (Z 0 ω') ∂P‖) '' Γ) =
            ((fun γ ↦ ‖empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω) - popGrad M μ γ‖) ''
              Γ) from Set.image_congr fun γ hγ ↦ by
          rw [empiricalEstimatingEq_def,
            ← Fin.sum_univ_eq_sum_range (fun i ↦ sampleScoreDiff M γ (Z i ω)),
            popGrad_def, ← hmap, integral_map hZ0 (hψ_meas γ hγ).aestronglyMeasurable]]
      have hsub : ∀ n : ℕ,
          {ω | ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)} ⊆
            {ω | η / 2 ≤ sSup ((fun γ ↦
              ‖empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω) - popGrad M μ γ‖) '' Γ)} ∪
            {ω | η / 2 ≤ ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖} := by
        intro n ω hω; by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
        have h_eta : η ≤ ‖popGrad M μ (γ_hat n ω)‖ := hγ_min ⟨hmem n ω, hω⟩
        have hemp_cont : ContinuousOn
            (fun γ ↦ empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω)) Γ :=
          ((continuousOn_finsetSum Finset.univ fun (i : Fin n) _ ↦
            hψ_cont (Z i.1 ω)).const_smul (n : ℝ)⁻¹).congr
            fun γ _ ↦ by rw [empiricalEstimatingEq_def]; rfl
        have hbdd : BddAbove ((fun γ ↦
            ‖empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω) - popGrad M μ γ‖) '' Γ) :=
          (hΓ_comp.image_of_continuousOn (hemp_cont.sub hpop_cont).norm).bddAbove
        have hle_sup : ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω) -
              popGrad M μ (γ_hat n ω)‖ ≤
            sSup ((fun γ ↦
              ‖empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω) - popGrad M μ γ‖) '' Γ) :=
          le_csSup hbdd ⟨γ_hat n ω, hmem n ω, rfl⟩
        have htri : ‖popGrad M μ (γ_hat n ω)‖ ≤
            ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖ +
              ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω) -
                popGrad M μ (γ_hat n ω)‖ := by
          simpa [sub_sub_cancel] using norm_sub_le
            (empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω))
            (empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω) -
              popGrad M μ (γ_hat n ω))
        linarith [hnot.1, hnot.2]
      have hub : Tendsto (fun n ↦ P.real {ω | η / 2 ≤ sSup ((fun γ ↦
          ‖empiricalEstimatingEq M γ (fun i : Fin n ↦ Z i.1 ω) - popGrad M μ γ‖) '' Γ)} +
          P.real {ω | η / 2 ≤ ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖})
          atTop (𝓝 0) := by
        simpa only [add_zero] using hulln'.add (hzero (η / 2) (by positivity))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
        (fun _ ↦ measureReal_nonneg) fun n ↦
          (measureReal_mono (hsub n) (measure_ne_top P _)).trans (measureReal_union_le _ _)
  refine ⟨hmain, squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono
    (fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [paramSetDist_def, Metric.le_infDist hne]
      exact hω)
    (measure_ne_top P _)) hmain⟩

end OverparametrizedConsistency

/-! ### 3. Metric-Distance and Measurability Bridges for `Optimization.convexProj` -/

section ConvexProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Distance from `γ` to `Optimization.convexProj S γ` equals `paramSetDist γ S`. -/
theorem dist_convexProj_eq_paramSetDist (S : Set E) (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (γ : E) :
    dist γ (Optimization.convexProj S γ) = paramSetDist γ S := by
  let p := Optimization.convexProj S γ
  refine le_antisymm ?_
    (paramSetDist_le_dist_of_mem (Optimization.convexProj_mem hne hclosed hconv γ))
  rw [paramSetDist_def, Metric.le_infDist hne]
  intro w hw
  have hinner : ⟪γ - p, w - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_convexProj_le_zero hne hclosed hconv γ hw
  have hsq : ‖γ - p‖ ^ 2 ≤ ‖γ - w‖ ^ 2 := by
    have hexp : ‖γ - w‖ ^ 2 = ‖γ - p‖ ^ 2 - 2 * ⟪γ - p, w - p⟫_ℝ + ‖w - p‖ ^ 2 := by
      rw [show γ - w = (γ - p) - (w - p) by abel, norm_sub_sq_real]
    linarith [sq_nonneg ‖w - p‖]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (γ - p), norm_nonneg (γ - w)]

/-- Borel measurability of `Optimization.convexProj S`. -/
theorem measurable_convexProj [MeasurableSpace E] [BorelSpace E] (S : Set E) (hne : S.Nonempty)
    (hclosed : IsClosed S) (hconv : Convex ℝ S) : Measurable (Optimization.convexProj S) :=
  (Optimization.continuous_convexProj hne hclosed hconv).measurable

end ConvexProjection

/-! ### 4. Repaired Lemma 1 (`lem: unique_iden`, Appendix C, L1414–1457) -/

section UniqueIdentifiableComponent

variable {Θ B : Type*} {d L K r p r₀ : ℕ}

private lemma matrix_transpose_mul_eq_of_align
    {H : Matrix (Fin p) (Fin p) ℝ} {Q : Matrix (Fin p) (Fin r₀) ℝ}
    (hsymm : H.IsSymm) (halign : (1 - Q * Qᵀ) * H = 0) :
    Qᵀ * H = (Qᵀ * H * Q) * Qᵀ := by
  have htr : ((1 - Q * Qᵀ) * H)ᵀ = (0 : Matrix (Fin p) (Fin p) ℝ)ᵀ :=
    congrArg Matrix.transpose halign
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose, hsymm.eq, Matrix.transpose_zero, Matrix.mul_sub,
    Matrix.mul_one] at htr
  have hH : H = H * (Q * Qᵀ) := sub_eq_zero.mp htr
  calc Qᵀ * H
    _ = Qᵀ * (H * (Q * Qᵀ)) := by conv_lhs => rw [hH]
    _ = (Qᵀ * H * Q) * Qᵀ := by simp only [Matrix.mul_assoc]

private lemma eq_zero_of_neg_posDef_mulVec
    {A : Matrix (Fin r₀) (Fin r₀) ℝ} (hA : (-A).PosDef) {u : Fin r₀ → ℝ} (hu : A *ᵥ u = 0) :
    u = 0 := by
  by_contra hne
  have hpos := hA.dotProduct_mulVec_pos hne
  have hzero : star u ⬝ᵥ (-A) *ᵥ u = 0 := by
    rw [Matrix.neg_mulVec, hu, neg_zero, dotProduct_zero]
  linarith

/-- **Repaired Lemma 1(i) (`lem: unique_iden`, Appendix C, lines 1417 & 1429–1446)**:
Under `AssCompact`, `AssSmoothJ`, `AssHessian`, symmetry of `hessMat` on `Γ*`, and the
orthogonal-complement alignment condition `(1 - Q Qᵀ) H(γ*) = 0` on `Γ*`, the projection
`Qᵀ γ*` is constant over all `γ* ∈ Γ*`. -/
theorem unique_identifiable_component_part1
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    {μ : Measure (PerturbTrainingObs d L K r)} [IsFiniteMeasure μ]
    (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p))) (Q : Matrix (Fin p) (Fin r₀) ℝ)
    (hComp : AssCompact M μ Γ) (hSmooth : AssSmoothJ M μ Γ Γ₀) (hHess : AssHessian M μ Γ Q)
    (hsymm : ∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).IsSymm)
    (halign : ∀ γStar ∈ stationarySet M μ Γ, (1 - Q * Qᵀ) * hessMat M μ γStar = 0) :
    ∀ γ₁ ∈ stationarySet M μ Γ, ∀ γ₂ ∈ stationarySet M μ Γ, Qᵀ *ᵥ γ₁.ofLp = Qᵀ *ᵥ γ₂.ofLp := by
  intro γ₁ hγ₁ γ₂ hγ₂
  obtain ⟨_, hstat_int⟩ := (assCompact_iff).mp hComp
  obtain ⟨_, hstat_Γ₀, _⟩ := (assSmoothJ_iff).mp hSmooth
  obtain ⟨_, hconv, _, _, _, hposdef⟩ := (assHessian_iff).mp hHess
  let c : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ γ₁ + t • (γ₂ - γ₁)
  have hc_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∈ stationarySet M μ Γ := fun t ht ↦ by
    have hlin : c t = (1 - t) • γ₁ + t • γ₂ := by dsimp only [c]; module
    rw [hlin]; exact hconv hγ₁ hγ₂ (by linarith [ht.1, ht.2]) ht.1 (by ring)
  let t₀ : ℝ := 1 / 2
  have hc_t₀ : c t₀ ∈ stationarySet M μ Γ := hc_mem t₀ ⟨by norm_num [t₀], by norm_num [t₀]⟩
  have hderiv_zero : HasDerivAt (fun t ↦ popGrad M μ (c t)) 0 t₀ := by
    have hev : (fun t ↦ popGrad M μ (c t)) =ᶠ[𝓝 t₀] fun _ ↦ (0 : EuclideanSpace ℝ (Fin p)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num [t₀]) (by norm_num [t₀])) fun t ht ↦
        (mem_stationarySet_iff.mp (hc_mem t ⟨ht.1.le, ht.2.le⟩)).2
    exact (hasDerivAt_const t₀ (0 : EuclideanSpace ℝ (Fin p))).congr_of_eventuallyEq hev
  have hc_deriv : HasDerivAt c (γ₂ - γ₁) t₀ := by
    simpa [c] using ((hasDerivAt_id t₀).smul_const (γ₂ - γ₁)).const_add γ₁
  have hpop_deriv : HasFDerivAt (popGrad M μ) (popHessian M μ (c t₀)) (c t₀) :=
    hasFDerivAt_popGrad_of_assSmoothJ M hSmooth (hstat_Γ₀ hc_t₀) (hstat_int hc_t₀)
  have hhess_zero : (popHessian M μ (c t₀)) (γ₂ - γ₁) = 0 :=
    (hpop_deriv.comp_hasDerivAt t₀ hc_deriv).unique hderiv_zero
  have hmat_zero : (hessMat M μ (c t₀)) *ᵥ (γ₂ - γ₁).ofLp = 0 := by
    have hlin : (hessMat M μ (c t₀)).toEuclideanLin (γ₂ - γ₁) = 0 := by
      rw [toEuclideanLin_hessMat, hhess_zero]
    rw [Matrix.toLpLin_apply] at hlin
    exact congrArg WithLp.ofLp hlin
  have hcomm : Qᵀ * hessMat M μ (c t₀) = (Qᵀ * hessMat M μ (c t₀) * Q) * Qᵀ :=
    matrix_transpose_mul_eq_of_align (hsymm (c t₀) hc_t₀) (halign (c t₀) hc_t₀)
  have hHstar_zero : (Qᵀ * hessMat M μ (c t₀) * Q) *ᵥ (Qᵀ *ᵥ (γ₂ - γ₁).ofLp) = 0 := by
    calc (Qᵀ * hessMat M μ (c t₀) * Q) *ᵥ (Qᵀ *ᵥ (γ₂ - γ₁).ofLp)
      _ = ((Qᵀ * hessMat M μ (c t₀) * Q) * Qᵀ) *ᵥ (γ₂ - γ₁).ofLp := Matrix.mulVec_mulVec _ _ _
      _ = Qᵀ *ᵥ ((hessMat M μ (c t₀)) *ᵥ (γ₂ - γ₁).ofLp) := by
          rw [← hcomm, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmat_zero, Matrix.mulVec_zero]
  have hQdiff_zero : Qᵀ *ᵥ (γ₂ - γ₁).ofLp = 0 :=
    eq_zero_of_neg_posDef_mulVec (hposdef (c t₀) hc_t₀) hHstar_zero
  exact (sub_eq_zero.mp (by rw [← Matrix.mulVec_sub]; exact hQdiff_zero)).symm

/-- Subsingleton characterization of `Qᵀ Γ*` under the hypotheses of
`unique_identifiable_component_part1`. -/
theorem subsingleton_proj_stationarySet
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    {μ : Measure (PerturbTrainingObs d L K r)} [IsFiniteMeasure μ]
    (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p))) (Q : Matrix (Fin p) (Fin r₀) ℝ)
    (hComp : AssCompact M μ Γ) (hSmooth : AssSmoothJ M μ Γ Γ₀) (hHess : AssHessian M μ Γ Q)
    (hsymm : ∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).IsSymm)
    (halign : ∀ γStar ∈ stationarySet M μ Γ, (1 - Q * Qᵀ) * hessMat M μ γStar = 0) :
    Set.Subsingleton
      ((fun γ : EuclideanSpace ℝ (Fin p) ↦ Qᵀ *ᵥ γ.ofLp) '' stationarySet M μ Γ) := by
  rintro _ ⟨γ₁, hγ₁, rfl⟩ _ ⟨γ₂, hγ₂, rfl⟩
  exact unique_identifiable_component_part1 M Γ Γ₀ Q hComp hSmooth hHess hsymm halign γ₁ hγ₁ γ₂ hγ₂

/-- Existence and uniqueness of `g*` satisfying `Qᵀ γ* = g*` for all `γ* ∈ Γ*` when `Γ*` is
nonempty. -/
theorem existsUnique_proj_stationarySet
    (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin p)) Θ B d L K r)
    {μ : Measure (PerturbTrainingObs d L K r)} [IsFiniteMeasure μ]
    (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin p))) (Q : Matrix (Fin p) (Fin r₀) ℝ)
    (hComp : AssCompact M μ Γ) (hSmooth : AssSmoothJ M μ Γ Γ₀) (hHess : AssHessian M μ Γ Q)
    (hne : (stationarySet M μ Γ).Nonempty)
    (hsymm : ∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).IsSymm)
    (halign : ∀ γStar ∈ stationarySet M μ Γ, (1 - Q * Qᵀ) * hessMat M μ γStar = 0) :
    ∃! gStar : Fin r₀ → ℝ, ∀ γStar ∈ stationarySet M μ Γ, Qᵀ *ᵥ γStar.ofLp = gStar := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  refine ⟨Qᵀ *ᵥ γ₀.ofLp, fun γStar hγStar ↦ ?_, fun g hg ↦ (hg γ₀ hγ₀).symm⟩
  exact unique_identifiable_component_part1 M Γ Γ₀ Q hComp hSmooth hHess hsymm halign
    γStar hγStar γ₀ hγ₀

private lemma toEuclideanLin_transpose_mul_self
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (hQ : Qᵀ * Q = 1) (u : EuclideanSpace ℝ (Fin r₀)) :
    Qᵀ.toEuclideanLin (Q.toEuclideanLin u) = u := by
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply]; ext i
  change (Qᵀ *ᵥ (Q *ᵥ u.ofLp)) i = u i
  rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

private lemma inner_toEuclideanLin_transpose_left
    (Q : Matrix (Fin p) (Fin r₀) ℝ)
    (u : EuclideanSpace ℝ (Fin r₀)) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪Q.toEuclideanLin u, v⟫_ℝ = ⟪u, Qᵀ.toEuclideanLin v⟫_ℝ := by
  have hadj : Qᵀ.toEuclideanLin = LinearMap.adjoint Q.toEuclideanLin := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint Q
  rw [hadj, LinearMap.adjoint_inner_right]

/-- **Repaired Lemma 1(ii)(a) (`lem: unique_iden`, Appendix C, lines 1418–1424 & 1448–1456)**:
If `Qᵀ Q = 1` and `γ - Π_{Γ*}(γ) ∈ range Q`, then `d(γ, Γ*) = ‖Qᵀ (γ - Π_{Γ*}(γ))‖`. -/
theorem unique_identifiable_component_part2
    (ΓStar : Set (EuclideanSpace ℝ (Fin p)))
    (hne : ΓStar.Nonempty) (hclosed : IsClosed ΓStar) (hconv : Convex ℝ ΓStar)
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (hQ : Qᵀ * Q = 1) (γ : EuclideanSpace ℝ (Fin p))
    (hmem : γ - Optimization.convexProj ΓStar γ ∈ LinearMap.range Q.toEuclideanLin) :
    paramSetDist γ ΓStar = ‖Qᵀ.toEuclideanLin (γ - Optimization.convexProj ΓStar γ)‖ := by
  obtain ⟨u, hu⟩ := hmem
  rw [← dist_convexProj_eq_paramSetDist ΓStar hne hclosed hconv γ, dist_eq_norm, ← hu,
    toEuclideanLin_transpose_mul_self Q hQ u]
  have hnorm_sq : ‖Q.toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_toEuclideanLin_transpose_left, toEuclideanLin_transpose_mul_self Q hQ u]
  nlinarith [norm_nonneg (Q.toEuclideanLin u), norm_nonneg u]

/-- **Repaired Lemma 1(ii)(b) (`lem: unique_iden`, Appendix C, lines 1418–1424)**:
If `Qᵀ Q = 1` and `Π_{Γ*}(γ)` lies in the relative interior of `Γ*` within the fiber
`{x | Qᵀ x = Qᵀ Π_{Γ*}(γ)}`, then `γ - Π_{Γ*}(γ) ∈ range Q` and
`d(γ, Γ*) = ‖Qᵀ (γ - Π_{Γ*}(γ))‖`. -/
theorem unique_identifiable_component_part2_of_rel_interior
    (ΓStar : Set (EuclideanSpace ℝ (Fin p)))
    (hne : ΓStar.Nonempty) (hclosed : IsClosed ΓStar) (hconv : Convex ℝ ΓStar)
    (Q : Matrix (Fin p) (Fin r₀) ℝ) (hQ : Qᵀ * Q = 1) (γ : EuclideanSpace ℝ (Fin p))
    (hrel : ∃ δ > 0, ∀ v : EuclideanSpace ℝ (Fin p),
      Qᵀ *ᵥ v.ofLp = 0 → ‖v‖ < δ → Optimization.convexProj ΓStar γ + v ∈ ΓStar) :
    γ - Optimization.convexProj ΓStar γ ∈ LinearMap.range Q.toEuclideanLin ∧
      paramSetDist γ ΓStar = ‖Qᵀ.toEuclideanLin (γ - Optimization.convexProj ΓStar γ)‖ := by
  obtain ⟨δ, hδ, hball⟩ := hrel
  let π := Optimization.convexProj ΓStar γ
  let d := γ - π
  let pQ := Q.toEuclideanLin (Qᵀ.toEuclideanLin d)
  let v₀ := d - pQ
  have hv₀_ker : Qᵀ.toEuclideanLin v₀ = 0 := by
    dsimp only [v₀, pQ]; rw [map_sub, toEuclideanLin_transpose_mul_self Q hQ, sub_self]
  have hv₀_mul : Qᵀ *ᵥ v₀.ofLp = 0 := by
    have h0 := congrArg WithLp.ofLp hv₀_ker
    rw [Matrix.toLpLin_apply] at h0; exact h0
  let t : ℝ := (δ / 2) / (‖v₀‖ + 1)
  have ht_pos : 0 < t := by positivity
  have htv₀_norm : ‖t • v₀‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : ‖v₀‖ / (‖v₀‖ + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    calc t * ‖v₀‖ = (δ / 2) * (‖v₀‖ / (‖v₀‖ + 1)) := by dsimp only [t]; ring
      _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ < δ := by linarith
  have htv₀_mul : Qᵀ *ᵥ (t • v₀).ofLp = 0 := by
    change Qᵀ *ᵥ (t • v₀.ofLp) = 0; rw [Matrix.mulVec_smul, hv₀_mul, smul_zero]
  have hinner_le : ⟪d, t • v₀⟫_ℝ ≤ 0 := by
    simpa [d, π] using Optimization.inner_sub_convexProj_le_zero hne hclosed hconv γ
      (hball (t • v₀) htv₀_mul htv₀_norm)
  have hinner_v₀_le : ⟪d, v₀⟫_ℝ ≤ 0 :=
    nonpos_of_mul_nonpos_right (by rwa [real_inner_smul_right] at hinner_le) ht_pos
  have hpQ_orth : ⟪pQ, v₀⟫_ℝ = 0 := by
    dsimp only [pQ]; rw [inner_toEuclideanLin_transpose_left, hv₀_ker, inner_zero_right]
  have hinner_v₀_eq : ⟪d, v₀⟫_ℝ = ‖v₀‖ ^ 2 := by
    conv_lhs => rw [show d = pQ + v₀ by dsimp only [v₀]; abel]
    rw [inner_add_left, hpQ_orth, zero_add, real_inner_self_eq_norm_sq]
  have hv₀_zero : v₀ = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v₀])
  have hrange : d ∈ LinearMap.range Q.toEuclideanLin :=
    ⟨Qᵀ.toEuclideanLin d, (sub_eq_zero.mp hv₀_zero).symm⟩
  exact ⟨hrange, unique_identifiable_component_part2 ΓStar hne hclosed hconv Q hQ γ hrange⟩

end UniqueIdentifiableComponent

end Papers.arxiv_2605_13284
