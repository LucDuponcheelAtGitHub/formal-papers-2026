module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyin Ma, Xinxin Zhang, "Optimal Savings
   under Transition Uncertainty and Learning Dynamics", arXiv:2603.08663 (v1),
   https://arxiv.org/abs/2603.08663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08663.Model
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Spectral Stability, Eventual Contractivity, and Markov Trajectory Bounds

Develops the Markov trajectory expectation API on `TrajectorySpace Z N E` and proves the uniform
spectral stability, eventual contractivity, and discounted maximal-wealth summability results of
Appendix A in `arXiv:2603.08663v1`.

## Main declarations

* Markov trajectory expectations (`SavingsModel`):
  `pathLaw_map_eval_zero`, `lintegral_pathLaw_eval_zero`, `ae_stateProc_beliefProc_zero`,
  `stepKernel_congr_innov`, `lintegral_stepKernel`, `integrable_stepKernel_iff`,
  `integral_stepKernel`, `markovChainLaw_dirac_stepKernel_eq_pathLaw`,
  `lintegral_pathLaw_shift`, `lintegral_pathLaw_shift_const`,
  `lintegral_pathLaw_prefix_mul_shift`, `lintegral_pathLaw_prefix_mul_shift_succ`,
  `ae_inducedWealth_mem_wealthDomain`.
* Common upper eigenvector (Proposition A.1, `ifp_bayes.tex` L1038–1041):
  `SavingsModel.exists_common_upper_eigenvector_of_diag`,
  `SavingsModel.ExpectedMonotoneAssump.exists_common_upper_eigenvector`,
  `SavingsModel.FiniteExpectationAssump.exists_common_upper_eigenvector`,
  `SavingsModel.mulVec_subjectiveKernelMat_le_of_candidate_le`.
* Eventual contractivity (Proposition A.2, Eq. (15), `ifp_bayes.tex` L1091–1100):
  `SavingsModel.discountPower_zero`, `SavingsModel.discountPower_succ`,
  `SavingsModel.discountPower_nonneg`, `SavingsModel.integrable_discountReturnProd`,
  `SavingsModel.exists_eventual_contraction_discountPower`, `SavingsModel.summable_discountPower`,
  `SavingsModel.exists_tsum_discountPower_le`, `SavingsModel.tendsto_discountPower_zero` (with
  `*_of_expected` variants under `ExpectedMonotoneAssump`).
* Finite expected discounted wealth (Lemma A.1, Eq. (19), `ifp_bayes.tex` L1214–1230):
  `SavingsModel.maxWealthPath_eq_add`, `SavingsModel.inducedWealth_le_maxWealthPath`,
  `SavingsModel.integrable_cumDiscount_mul_maxWealthPath`,
  `SavingsModel.lintegral_cumDiscount_mul_maxWealthPath_tsum_lt_top`,
  `SavingsModel.summable_integral_cumDiscount_mul_maxWealthPath`,
  `SavingsModel.tendsto_lintegral_cumDiscount_mul_maxWealthPath`,
  `SavingsModel.tendsto_integral_cumDiscount_mul_maxWealthPath`,
  `SavingsModel.lintegral_cumDiscount_mul_marginal_income_le`,
  `SavingsModel.tendsto_lintegral_cumDiscount_mul_marginal_income`.

## Formalization Notes

Proposition A.1 holds for any strictly positive monotone diagonal `D_α(z)` under
`UniformSpectralAssump` (without requiring aperiodicity of `P*`) by passing to the lazy
operator `B = (1 / 2) I + (1 / (2 r)) P* D_α`, and all Appendix A stability bounds require
only `ExpectedMonotoneAssump` (implied by `FiniteExpectationAssump`, Assumption 2.2).
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2603_08663

namespace SavingsModel

/-! ## 1. Reusable Markov Trajectory Integration API -/

private lemma measurableSingletonClass_stdSimplex (N : ℕ) :
    MeasurableSingletonClass (StdSimplex ℝ (Fin N)) := by
  let _ : T1Space (StdSimplex ℝ (Fin N)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin N)).t1Space
  exact inferInstance

private lemma measurable_on_step {Z : Type*} {N : ℕ} {E : Type*} {α : Type*}
    [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace E]
    [AddCommMonoid α] [MeasurableSpace α] [MeasurableAdd₂ α]
    {f : Z → E → α} (hf : ∀ z, Measurable (f z)) :
    Measurable (fun x : ExogStep Z N E ↦ f x.1 x.2.2) := by
  have _ := Fintype.ofFinite Z
  have hfun : (fun p : Z × E ↦ f p.1 p.2) = fun p : Z × E ↦
      ∑ z₀ : Z, (Prod.fst ⁻¹' ({z₀} : Set Z)).indicator (fun q : Z × E ↦ f z₀ q.2) p := by
    ext p; rw [Finset.sum_eq_single p.1]
    · exact (Set.indicator_of_mem (s := Prod.fst ⁻¹' ({p.1} : Set Z))
        (Set.mem_preimage.mpr (Set.mem_singleton p.1)) (fun q : Z × E ↦ f p.1 q.2)).symm
    · intro z₀ _ hz₀
      exact Set.indicator_of_notMem (s := Prod.fst ⁻¹' ({z₀} : Set Z))
        (fun h ↦ hz₀ (Set.mem_singleton_iff.mp (Set.mem_preimage.mp h)).symm) _
    · intro hp; exact absurd (Finset.mem_univ p.1) hp
  exact (hfun ▸ Finset.measurable_sum Finset.univ fun z₀ _ ↦ ((hf z₀).comp measurable_snd).indicator
    ((measurableSet_singleton z₀).preimage measurable_fst)).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

section TrajectoryIntegration

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

private lemma map_prod_mk_dirac_pi (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    (Measure.dirac z).prod ((Measure.dirac θ).prod M.π) = M.π.map (fun ε₀ ↦ (z, θ, ε₀)) := by
  let _ := M.prob_π
  have hm1 : Measurable (Prod.mk z : (StdSimplex ℝ (Fin N) × E) → ExogStep Z N E) :=
    measurable_const.prodMk measurable_id
  have hm2 : Measurable (Prod.mk θ : E → StdSimplex ℝ (Fin N) × E) :=
    measurable_const.prodMk measurable_id
  rw [Measure.dirac_prod, Measure.dirac_prod, Measure.map_map hm1 hm2]; rfl

/-- Initial marginal law of `M.pathLaw z θ` at `t = 0`. -/
@[simp] theorem pathLaw_map_eval_zero (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    (M.pathLaw z θ).map (fun ω ↦ ω 0) = (Measure.dirac z).prod ((Measure.dirac θ).prod M.π) := by
  rw [pathLaw_def, markovChainLaw_map_eval_zero]

/-- Lebesgue integral of a time-`0` function under `M.pathLaw z θ`. -/
theorem lintegral_pathLaw_eval_zero (z : Z) (θ : StdSimplex ℝ (Fin N))
    {f : ExogStep Z N E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (ω 0) ∂(M.pathLaw z θ) = ∫⁻ ε₀, f (z, θ, ε₀) ∂M.π := by
  have hm : Measurable (fun ε₀ : E ↦ (z, θ, ε₀)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [← lintegral_map hf (measurable_pi_apply 0), M.pathLaw_map_eval_zero z θ,
    M.map_prod_mk_dirac_pi z θ, lintegral_map hf hm]

/-- Under `M.pathLaw z θ`, `(stateProc 0 ω, beliefProc 0 ω) = (z, θ)` almost surely. -/
theorem ae_stateProc_beliefProc_zero (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    ∀ᵐ ω ∂(M.pathLaw z θ), stateProc 0 ω = z ∧ beliefProc 0 ω = θ := by
  let _ := measurableSingletonClass_stdSimplex N
  have hs : MeasurableSet {x : ExogStep Z N E | x.1 = z ∧ x.2.1 = θ} :=
    ((measurableSet_singleton z).preimage measurable_fst).inter
      ((measurableSet_singleton θ).preimage (measurable_fst.comp measurable_snd))
  have hm : Measurable (fun ε₀ : E ↦ (z, θ, ε₀)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [ae_iff, show {ω : TrajectorySpace Z N E | ¬(stateProc 0 ω = z ∧ beliefProc 0 ω = θ)} =
      (fun ω : TrajectorySpace Z N E ↦ ω 0) ⁻¹' {x : ExogStep Z N E | x.1 = z ∧ x.2.1 = θ}ᶜ by
    ext ω; simp, ← Measure.map_apply (measurable_pi_apply 0) hs.compl,
    M.pathLaw_map_eval_zero z θ, M.map_prod_mk_dirac_pi z θ, Measure.map_apply hm hs.compl,
    show (fun ε₀ : E ↦ (z, θ, ε₀)) ⁻¹' {x : ExogStep Z N E | x.1 = z ∧ x.2.1 = θ}ᶜ =
      (∅ : Set E) by ext ε₀; simp, measure_empty]

/-- The one-step transition kernel `M.stepKernel` depends only on `(z, θ)`, not on `ε`. -/
theorem stepKernel_congr_innov (z : Z) (θ : StdSimplex ℝ (Fin N)) (ε₁ ε₂ : E) :
    M.stepKernel (z, θ, ε₁) = M.stepKernel (z, θ, ε₂) := by
  rw [stepKernel_apply, stepKernel_apply]

/-- Unfolding the Lebesgue integral against `M.stepKernel (z, θ, ε)`. -/
theorem lintegral_stepKernel (z : Z) (θ : StdSimplex ℝ (Fin N)) (ε : E)
    {f : ExogStep Z N E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(M.stepKernel (z, θ, ε)) = ∑ z' : Z, ENNReal.ofReal
      (subjectiveTransition M.P θ z z') * ∫⁻ ε', f (z', bayesUpdate M.P
        (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z', ε') ∂M.π := by
  rw [stepKernel_apply, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  have hm : Measurable (fun ε' : E ↦
      (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z', ε')) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf hm]

/-- Integrability criterion for `M.stepKernel (z, θ, ε)`. -/
theorem integrable_stepKernel_iff (z : Z) (θ : StdSimplex ℝ (Fin N)) (ε : E)
    {f : ExogStep Z N E → ℝ} (hf : Measurable f) (hint : ∀ z' : Z, Integrable (fun ε' ↦
      f (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z', ε')) M.π) :
    Integrable f (M.stepKernel (z, θ, ε)) := by
  rw [stepKernel_apply, integrable_sum_measure_iff]
  refine ⟨fun z' ↦ Integrable.smul_measure ?_ ENNReal.ofReal_ne_top, hasSum_fintype _ |>.summable⟩
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)).aemeasurable).mpr (hint z')

/-- Unfolding the Bochner integral against `M.stepKernel (z, θ, ε)`. -/
theorem integral_stepKernel (z : Z) (θ : StdSimplex ℝ (Fin N)) (ε : E)
    {f : ExogStep Z N E → ℝ} (hf : Measurable f) (hint : ∀ z' : Z, Integrable (fun ε' ↦
      f (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z', ε')) M.π) :
    ∫ y, f y ∂(M.stepKernel (z, θ, ε)) = ∑ z' : Z, subjectiveTransition M.P θ z z' *
      ∫ ε', f (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z', ε') ∂M.π := by
  rw [stepKernel_apply, integral_sum_measure (M.integrable_stepKernel_iff z θ ε hf hint),
    tsum_fintype]
  have hst := isStochasticMatrix_subjectiveTransition M.P M.stochastic_P θ
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  have hm : Measurable (fun ε' : E ↦
      (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z', ε')) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hst.1 z z'), smul_eq_mul,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]

/-- Pushing `M.stepKernel.markovChainKernel` along `M.π` at `(z', θ')` recovers `M.pathLaw`. -/
theorem markovChainKernel_bind_pi_eq_pathLaw (z' : Z) (θ' : StdSimplex ℝ (Fin N)) :
    M.stepKernel.markovChainKernel ∘ₘ (M.π.map (fun ε' ↦ (z', θ', ε'))) = M.pathLaw z' θ' := by
  rw [pathLaw_def, Measure.markovChainLaw_eq_comp, M.map_prod_mk_dirac_pi z' θ']

/-- Pushing `M.stepKernel.markovChainKernel` along `M.stepKernel (z, θ, ε)` gives the subjective
mixture of `M.pathLaw` over next-period states. -/
theorem markovChainLaw_stepKernel_eq_sum_pathLaw (z : Z) (θ : StdSimplex ℝ (Fin N)) (ε : E) :
    markovChainLaw (M.stepKernel (z, θ, ε)) M.stepKernel = Measure.sum fun z' : Z ↦
      ENNReal.ofReal (subjectiveTransition M.P θ z z') •
        M.pathLaw z' (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') := by
  let _ := M.instIsMarkovKernelStepKernel; ext s hs
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hs (Kernel.aemeasurable _),
    M.lintegral_stepKernel z θ ε (Kernel.measurable_coe _ hs), Measure.sum_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  set θ' := bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z'
  have hm : Measurable (fun ε' : E ↦ (z', θ', ε')) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [smul_apply, smul_eq_mul, ← M.markovChainKernel_bind_pi_eq_pathLaw z' θ',
    Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_map (Kernel.measurable_coe _ hs) hm]

/-- Shifting the chain started at `(z, θ, ε)` by one step yields the `M.pathLaw` mixture. -/
theorem markovChainLaw_dirac_stepKernel_eq_pathLaw (z : Z) (θ : StdSimplex ℝ (Fin N)) (ε : E) :
    (markovChainLaw (Measure.dirac (z, θ, ε)) M.stepKernel).map (shift (ExogStep Z N E)) =
      Measure.sum fun z' : Z ↦ ENNReal.ofReal (subjectiveTransition M.P θ z z') •
        M.pathLaw z' (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z') := by
  let _ := M.instIsMarkovKernelStepKernel
  have h1 := Measure.markovChainLaw_map_shift_iterate (Measure.dirac (z, θ, ε)) M.stepKernel 1
  simp only [Function.iterate_one, pow_one] at h1
  rw [h1, Measure.dirac_bind (Kernel.measurable _),
    M.markovChainLaw_stepKernel_eq_sum_pathLaw z θ ε]

/-- Shifting `M.pathLaw z θ` by one step yields the same mixture as shifting the Dirac chain. -/
theorem markovChainLaw_dirac_map_shift_eq_pathLaw_map_shift
    (z : Z) (θ : StdSimplex ℝ (Fin N)) (ε : E) :
    (markovChainLaw (Measure.dirac (z, θ, ε)) M.stepKernel).map (shift (ExogStep Z N E)) =
      (M.pathLaw z θ).map (shift (ExogStep Z N E)) := by
  let _ := M.prob_π; let _ := M.instIsMarkovKernelStepKernel
  have h2 := Measure.markovChainLaw_map_shift_iterate
    ((Measure.dirac z).prod ((Measure.dirac θ).prod M.π)) M.stepKernel 1
  simp only [Function.iterate_one, pow_one] at h2
  rw [pathLaw_def, h2, M.markovChainLaw_dirac_stepKernel_eq_pathLaw z θ ε]
  have hbind : ((M.stepKernel : Kernel (ExogStep Z N E) (ExogStep Z N E)) ∘ₘ
      ((Measure.dirac z).prod ((Measure.dirac θ).prod M.π))) = M.stepKernel (z, θ, ε) := by
    ext s hs
    have hm : Measurable (fun ε₀ : E ↦ (z, θ, ε₀)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), M.map_prod_mk_dirac_pi z θ,
      lintegral_map (Kernel.measurable_coe _ hs) hm]
    have hconst : (fun ε₀ : E ↦ M.stepKernel (z, θ, ε₀) s) = fun _ ↦ M.stepKernel (z, θ, ε) s :=
      funext fun ε₀ ↦ by rw [M.stepKernel_congr_innov z θ ε₀ ε]
    change ∫⁻ ε₀, M.stepKernel (z, θ, ε₀) s ∂M.π = M.stepKernel (z, θ, ε) s
    rw [hconst, lintegral_const, measure_univ, mul_one]
  rw [hbind, M.markovChainLaw_stepKernel_eq_sum_pathLaw z θ ε]

/-- Measurability of `(z, θ) ↦ ∫⁻ ω, G ω ∂(M.pathLaw z θ)` for measurable `G`. -/
theorem measurable_lintegral_pathLaw {G : TrajectorySpace Z N E → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun p : Z × StdSimplex ℝ (Fin N) ↦ ∫⁻ ω, G ω ∂(M.pathLaw p.1 p.2)) := by
  let _ := M.prob_π; let _ := M.instIsMarkovKernelStepKernel
  have h1 : Measurable (fun x : ExogStep Z N E ↦ ∫⁻ ω, G ω ∂(M.stepKernel.markovChainKernel x)) :=
    (hG.comp measurable_snd).lintegral_kernel_prod_right'
  have h2 : Measurable (fun p : (Z × StdSimplex ℝ (Fin N)) × E ↦
      ∫⁻ ω, G ω ∂(M.stepKernel.markovChainKernel (p.1.1, p.1.2, p.2))) :=
    h1.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h3 : Measurable (fun q : Z × StdSimplex ℝ (Fin N) ↦
      ∫⁻ ε, (∫⁻ ω, G ω ∂(M.stepKernel.markovChainKernel (q.1, q.2, ε))) ∂M.π) :=
    h2.lintegral_prod_right
  have heq : (fun p : Z × StdSimplex ℝ (Fin N) ↦ ∫⁻ ω, G ω ∂(M.pathLaw p.1 p.2)) =
      fun q : Z × StdSimplex ℝ (Fin N) ↦
        ∫⁻ ε, (∫⁻ ω, G ω ∂(M.stepKernel.markovChainKernel (q.1, q.2, ε))) ∂M.π := funext
    fun ⟨z, θ⟩ ↦ by
      have hm : Measurable (fun ε : E ↦ (z, θ, ε)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      rw [← M.markovChainKernel_bind_pi_eq_pathLaw z θ,
        Measure.lintegral_bind (Kernel.aemeasurable _) hG.aemeasurable, lintegral_map h1 hm]
  rwa [heq]

/-- One-step Markov shift recursion for Lebesgue integrals under `M.pathLaw z θ`. -/
theorem lintegral_pathLaw_shift (z : Z) (θ : StdSimplex ℝ (Fin N))
    {g : ExogStep Z N E → TrajectorySpace Z N E → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, g (ω 0) (shift (ExogStep Z N E) ω) ∂(M.pathLaw z θ) =
      ∫⁻ ε₀, ∑ z' : Z, ENNReal.ofReal (subjectiveTransition M.P θ z z') * ∫⁻ ω', g (z, θ, ε₀) ω'
        ∂(M.pathLaw z' (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z')) ∂M.π := by
  let _ := M.prob_π; let _ := M.instIsMarkovKernelStepKernel
  set ν := (Measure.dirac z).prod ((Measure.dirac θ).prod M.π)
  have hjoint := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd ν M.stepKernel 0
  simp only [Function.iterate_zero, id_eq] at hjoint
  have hproj : Measurable (fun ω : TrajectorySpace Z N E ↦ (fun i : Fin 1 ↦ ω i.1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let κ₀ : Kernel (Fin 1 → ExogStep Z N E) (TrajectorySpace Z N E) :=
    M.stepKernel.markovChainKernel.comap (fun w : Fin 1 → ExogStep Z N E ↦ w (Fin.last 0))
      (measurable_pi_apply _)
  let F : ((Fin 1 → ExogStep Z N E) × TrajectorySpace Z N E) → ℝ≥0∞ :=
    fun p ↦ Function.uncurry g (p.1 0, shift (ExogStep Z N E) p.2)
  have hF : Measurable F := hg.comp
    ((measurable_pi_apply 0 |>.comp measurable_fst).prodMk (measurable_shift.comp measurable_snd))
  have hlhs : ∫⁻ ω, g (ω 0) (shift (ExogStep Z N E) ω) ∂(M.pathLaw z θ) =
      ∫⁻ p, F p ∂((M.pathLaw z θ).map (fun ω ↦ ((fun i : Fin 1 ↦ ω i.1), ω))) :=
    (lintegral_map hF (hproj.prodMk measurable_id)).symm
  rw [hlhs, pathLaw_def, hjoint, Measure.lintegral_compProd hF,
    lintegral_map hF.lintegral_kernel_prod_right' hproj, ← pathLaw_def]
  let constVec : ExogStep Z N E → (Fin 1 → ExogStep Z N E) := fun x _ ↦ x
  let φ : ExogStep Z N E → ℝ≥0∞ := fun x ↦ ∫⁻ b, F (constVec x, b) ∂κ₀ (constVec x)
  have hφ : Measurable φ :=
    hF.lintegral_kernel_prod_right'.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have heval : (fun ω : TrajectorySpace Z N E ↦ ∫⁻ b, F ((fun i : Fin 1 ↦ ω i.1), b)
      ∂κ₀ (fun i : Fin 1 ↦ ω i.1)) = fun ω ↦ φ (ω 0) := funext fun ω ↦ by
    rw [show (fun i : Fin 1 ↦ ω i.1) = constVec (ω 0) from funext fun i ↦ by fin_cases i; rfl]
  change ∫⁻ ω, (∫⁻ b, F ((fun i : Fin 1 ↦ ω i.1), b) ∂κ₀ (fun i : Fin 1 ↦ ω i.1))
      ∂(M.pathLaw z θ) = _
  rw [heval, M.lintegral_pathLaw_eval_zero z θ hφ]
  refine lintegral_congr fun ε₀ ↦ ?_
  dsimp only [φ, κ₀, constVec, F]
  simp only [Kernel.comap_apply, Fin.last_zero, Kernel.markovChainKernel_apply]
  have hg₀ : Measurable (g (z, θ, ε₀)) := hg.comp (measurable_const.prodMk measurable_id)
  change ∫⁻ b, g (z, θ, ε₀) (shift (ExogStep Z N E) b)
      ∂(markovChainLaw (Measure.dirac (z, θ, ε₀)) M.stepKernel) = _
  rw [← lintegral_map hg₀ measurable_shift, M.markovChainLaw_dirac_stepKernel_eq_pathLaw z θ ε₀,
    lintegral_sum_measure, tsum_fintype]
  exact Finset.sum_congr rfl fun z' _ ↦ by rw [lintegral_smul_measure, smul_eq_mul]

/-- One-step Markov shift recursion for functionals depending only on `shift ω` (independent of
`ω 0`). -/
theorem lintegral_pathLaw_shift_const (z : Z) (θ : StdSimplex ℝ (Fin N))
    {G : TrajectorySpace Z N E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (shift (ExogStep Z N E) ω) ∂(M.pathLaw z θ) =
      ∑ z' : Z, ENNReal.ofReal (subjectiveTransition M.P θ z z') * ∫⁻ ω', G ω'
        ∂(M.pathLaw z' (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z')) := by
  let _ := M.prob_π
  exact (M.lintegral_pathLaw_shift z θ (g := fun _ ω' ↦ G ω') (hG.comp measurable_snd)).trans
    (by rw [lintegral_const, measure_univ, mul_one])

/-- General `t`-step Markov prefix/shift factorization for `M.pathLaw z θ`. -/
theorem lintegral_pathLaw_prefix_mul_shift (z : Z) (θ : StdSimplex ℝ (Fin N)) (t : ℕ)
    {F : (Fin (t + 1) → ExogStep Z N E) → ℝ≥0∞} (hF : Measurable F)
    {G : TrajectorySpace Z N E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, F (fun i ↦ ω i.1) * G ((shift (ExogStep Z N E))^[t] ω) ∂(M.pathLaw z θ) =
      ∫⁻ ω, F (fun i ↦ ω i.1) *
        (∫⁻ ω', G ω' ∂(markovChainLaw (Measure.dirac (ω t)) M.stepKernel)) ∂(M.pathLaw z θ) := by
  let _ := M.prob_π; let _ := M.instIsMarkovKernelStepKernel
  set ν := (Measure.dirac z).prod ((Measure.dirac θ).prod M.π)
  have hjoint := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd ν M.stepKernel t
  have hproj : Measurable (fun ω : TrajectorySpace Z N E ↦ (fun i : Fin (t + 1) ↦ ω i.1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let H : ((Fin (t + 1) → ExogStep Z N E) × TrajectorySpace Z N E) → ℝ≥0∞ := fun p ↦ F p.1 * G p.2
  have hH : Measurable H := (hF.comp measurable_fst).mul (hG.comp measurable_snd)
  have hlhs : ∫⁻ ω, F (fun i ↦ ω i.1) * G ((shift (ExogStep Z N E))^[t] ω) ∂(M.pathLaw z θ) =
      ∫⁻ p, H p ∂((M.pathLaw z θ).map
        (fun ω ↦ ((fun i : Fin (t + 1) ↦ ω i.1), (shift (ExogStep Z N E))^[t] ω))) :=
    (lintegral_map hH (hproj.prodMk (measurable_shift_iterate t))).symm
  rw [hlhs, pathLaw_def, hjoint, Measure.lintegral_compProd hH,
    lintegral_map hH.lintegral_kernel_prod_right' hproj, ← pathLaw_def]
  refine lintegral_congr fun ω ↦ ?_
  dsimp only [H]; simp only [Kernel.comap_apply, Fin.val_last, Kernel.markovChainKernel_apply]
  exact lintegral_const_mul _ hG

/-- `t`-step Markov prefix/shift factorization for `M.pathLaw z θ` on `shift (shift^[t] ω)`. -/
theorem lintegral_pathLaw_prefix_mul_shift_succ (z : Z) (θ : StdSimplex ℝ (Fin N)) (t : ℕ)
    {F : (Fin (t + 1) → ExogStep Z N E) → ℝ≥0∞} (hF : Measurable F)
    {G : TrajectorySpace Z N E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, F (fun i ↦ ω i.1) * G (shift (ExogStep Z N E) ((shift (ExogStep Z N E))^[t] ω))
        ∂(M.pathLaw z θ) = ∫⁻ ω, F (fun i ↦ ω i.1) * (∫⁻ ω', G (shift (ExogStep Z N E) ω')
        ∂(M.pathLaw (stateProc t ω) (beliefProc t ω))) ∂(M.pathLaw z θ) := by
  rw [M.lintegral_pathLaw_prefix_mul_shift z θ t hF
    (G := fun b ↦ G (shift (ExogStep Z N E) b)) (hG.comp measurable_shift)]
  refine lintegral_congr fun ω ↦ congrArg (F (fun i ↦ ω i.1) * ·) ?_
  have hω : ω t = (stateProc t ω, beliefProc t ω, innovProc t ω) := rfl
  rw [hω, ← lintegral_map hG measurable_shift,
    M.markovChainLaw_dirac_map_shift_eq_pathLaw_map_shift
      (stateProc t ω) (beliefProc t ω) (innovProc t ω), lintegral_map hG measurable_shift]

/-- Measurability of `M.discountProc t` on `TrajectorySpace Z N E`. -/
theorem measurable_discountProc (t : ℕ) : Measurable (M.discountProc t) :=
  (measurable_on_step M.measurable_β).comp (measurable_pi_apply t)

/-- Measurability of `M.returnProc t` on `TrajectorySpace Z N E`. -/
theorem measurable_returnProc (t : ℕ) : Measurable (M.returnProc t) :=
  (measurable_on_step M.measurable_R).comp (measurable_pi_apply t)

/-- Measurability of `M.incomeProc t` on `TrajectorySpace Z N E`. -/
theorem measurable_incomeProc (t : ℕ) : Measurable (M.incomeProc t) :=
  (measurable_on_step M.measurable_Y).comp (measurable_pi_apply t)

/-- Measurability of `M.cumDiscount t` on `TrajectorySpace Z N E`. -/
theorem measurable_cumDiscount (t : ℕ) : Measurable (M.cumDiscount t) :=
  Finset.measurable_prod (Finset.Icc 1 t) fun i _ ↦ M.measurable_discountProc i

/-- Nonnegativity of `M.cumDiscount t ω`. -/
theorem cumDiscount_nonneg (t : ℕ) (ω : TrajectorySpace Z N E) : 0 ≤ M.cumDiscount t ω :=
  Finset.prod_nonneg fun _ _ ↦ M.nonneg_β _ _

/-- Under `ExpectedMonotoneAssump`, `M.incomeProc (t + 1) ω > 0` almost surely under `M.pathLaw`
whenever `M.u.marginalAtZero = ⊤`. -/
theorem ExpectedMonotoneAssump.ae_incomeProc_succ_pos {M : SavingsModel Z N E}
    (hfin : M.ExpectedMonotoneAssump) (htop : M.u.marginalAtZero = ⊤)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) (t : ℕ) :
    ∀ᵐ ω ∂(M.pathLaw z θ), 0 < M.incomeProc (t + 1) ω := by
  let _ := M.prob_π
  let _ := M.instIsMarkovKernelStepKernel
  have hs : MeasurableSet {x : ExogStep Z N E | M.Y x.1 x.2.2 ≤ 0} :=
    measurableSet_le (measurable_on_step M.measurable_Y) measurable_const
  rw [ae_iff, show {ω : TrajectorySpace Z N E | ¬0 < M.incomeProc (t + 1) ω} =
      (fun ω : TrajectorySpace Z N E ↦ ω (t + 1)) ⁻¹' {x : ExogStep Z N E | M.Y x.1 x.2.2 ≤ 0} by
    ext ω; simp [not_lt], ← Measure.map_apply (measurable_pi_apply (t + 1)) hs, pathLaw_def,
    markovChainLaw_map_eval_succ, Measure.bind_apply hs (Kernel.aemeasurable _)]
  have hzero : ∀ x : ExogStep Z N E,
      M.stepKernel x {y : ExogStep Z N E | M.Y y.1 y.2.2 ≤ 0} = 0 := by
    intro ⟨z₀, θ₀, ε₀⟩
    rw [← lintegral_indicator_one hs]
    change ∫⁻ y, ({x : ExogStep Z N E | M.Y x.1 x.2.2 ≤ 0}).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) y ∂(M.stepKernel (z₀, θ₀, ε₀)) = 0
    rw [M.lintegral_stepKernel z₀ θ₀ ε₀ (measurable_const.indicator hs)]
    refine Finset.sum_eq_zero fun z' _ ↦ ?_
    have hint0 : ∫⁻ ε', ({y : ExogStep Z N E | M.Y y.1 y.2.2 ≤ 0}).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (z', bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ₀ z₀ z', ε') ∂M.π = 0 := by
      refine (lintegral_eq_zero_iff (measurable_const.indicator hs |>.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mpr ?_
      filter_upwards [hfin.ae_income_pos htop z'] with ε' hε'
      exact Set.indicator_of_notMem (not_le.mpr hε') _
    rw [hint0, mul_zero]
  simp_rw [hzero, lintegral_zero]

/-- Under `FiniteExpectationAssump`, `M.incomeProc (t + 1) ω > 0` a.s. when `u'(0) = ⊤`. -/
theorem FiniteExpectationAssump.ae_incomeProc_succ_pos {M : SavingsModel Z N E}
    (hfin : M.FiniteExpectationAssump) (htop : M.u.marginalAtZero = ⊤) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) (t : ℕ) : ∀ᵐ ω ∂(M.pathLaw z θ), 0 < M.incomeProc (t + 1) ω :=
  hfin.toExpectedMonotoneAssump.ae_incomeProc_succ_pos htop z θ t

/-- Under `ExpectedMonotoneAssump`, `M.inducedWealth c s₀ t ω ∈ M.wealthDomain` almost surely. -/
theorem ae_inducedWealth_mem_wealthDomain_of_expected (hfin : M.ExpectedMonotoneAssump)
    (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ) :
    ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), M.inducedWealth c s₀ t ω ∈ M.wealthDomain := by
  rcases eq_or_lt_of_le (le_top : M.u.marginalAtZero ≤ ⊤) with htop | hlt
  · cases t with
    | zero => exact ae_of_all _ fun ω ↦ by simp [s₀.1.2]
    | succ t =>
      filter_upwards [hfin.ae_incomeProc_succ_pos htop s₀.2.1 s₀.2.2 t] with ω hY
      refine M.mem_wealthDomain_of_pos ?_
      have hsave := mul_nonneg (M.nonneg_R (stateProc (t + 1) ω) (innovProc (t + 1) ω))
        (sub_nonneg.mpr (M.inducedConsumption_le_inducedWealth c s₀ t ω))
      change 0 ≤ M.returnProc (t + 1) ω *
        (M.inducedWealth c s₀ t ω - M.inducedConsumption c s₀ t ω) at hsave
      rw [inducedWealth_succ]; linarith
  · exact ae_of_all _ fun ω ↦
      M.mem_wealthDomain_of_nonneg_of_lt_top (M.inducedWealth_nonneg c s₀ t ω) hlt

/-- Under `FiniteExpectationAssump`, `M.inducedWealth c s₀ t ω ∈ M.wealthDomain` almost surely. -/
theorem ae_inducedWealth_mem_wealthDomain (hfin : M.FiniteExpectationAssump)
    (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ) :
    ∀ᵐ ω ∂(M.pathLaw s₀.2.1 s₀.2.2), M.inducedWealth c s₀ t ω ∈ M.wealthDomain :=
  M.ae_inducedWealth_mem_wealthDomain_of_expected hfin.toExpectedMonotoneAssump c s₀ t

end TrajectoryIntegration

/-! ## 2. Common Upper Eigenvector (Proposition A.1) -/

section CommonUpperEigenvector

private lemma pow_nonneg_of_nonneg {Z : Type*} [Fintype Z] [DecidableEq Z]
    {A : Matrix Z Z ℝ} (hA : ∀ i j, 0 ≤ A i j) : ∀ (k : ℕ) (i j : Z), 0 ≤ (A ^ k) i j
  | 0, i, j => by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (pow_nonneg_of_nonneg hA k i m) (hA m j)

private lemma isIrreducible_mul_diagonal {Z : Type*} [Fintype Z] [DecidableEq Z]
    {P : Matrix Z Z ℝ} (hP : P.IsIrreducible) {d : Z → ℝ} (hd : ∀ z, 0 < d z) :
    (P * Matrix.diagonal d).IsIrreducible := by
  have hmul : ∀ i j, (P * Matrix.diagonal d) i j = P i j * d j := fun i j ↦
    Matrix.mul_diagonal d P i j
  have hnn : ∀ i j, 0 ≤ (P * Matrix.diagonal d) i j := fun i j ↦ by
    rw [hmul]; exact mul_nonneg (hP.nonneg i j) (hd j).le
  refine (Matrix.isIrreducible_iff_exists_pow_pos hnn).mpr fun i j ↦ ?_
  obtain ⟨k, hk, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg).mp hP i j
  refine ⟨k, hk, ?_⟩
  induction k generalizing i j with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa [pow_one, hmul] using mul_pos (by simpa [pow_one] using hpos) (hd j)
    · rw [pow_succ, Matrix.mul_apply] at hpos ⊢
      have hex : ∃ m ∈ Finset.univ, 0 < (P ^ k) i m * P m j := by
        by_contra! hle
        exact absurd (Finset.sum_nonpos fun m _ ↦ hle m (Finset.mem_univ m)) hpos.not_ge
      obtain ⟨m, hm_univ, hm_pos⟩ := hex
      have hkm_pos : 0 < (P ^ k) i m :=
        lt_of_le_of_ne (pow_nonneg_of_nonneg hP.nonneg k i m) fun h ↦ by simp [← h] at hm_pos
      have hmj_pos : 0 < P m j :=
        lt_of_le_of_ne (hP.nonneg m j) fun h ↦ by simp [← h] at hm_pos
      have hterm : 0 < ((P * Matrix.diagonal d) ^ k) i m * (P * Matrix.diagonal d) m j := by
        rw [hmul]; exact mul_pos (ih i m hk_pos hkm_pos) (mul_pos hmj_pos (hd j))
      exact lt_of_lt_of_le hterm <| Finset.single_le_sum (fun m' _ ↦
        mul_nonneg (pow_nonneg_of_nonneg hnn k i m') (hnn m' j)) hm_univ

private lemma isPrimitive_half_one_add_smul {Z : Type*} [Fintype Z] [DecidableEq Z]
    {K : Matrix Z Z ℝ} (hK : K.IsIrreducible) {r : ℝ} (hr : 0 < r) :
    ((1 / 2 : ℝ) • (1 : Matrix Z Z ℝ) + (1 / (2 * r)) • K).IsPrimitive := by
  set c : ℝ := 1 / (2 * r)
  have h2c : 0 < 2 * c := by dsimp [c]; positivity
  have hsmul_irr : ((2 * c) • K).IsIrreducible := by
    refine (Matrix.isIrreducible_iff_exists_pow_pos
      fun i j ↦ mul_nonneg h2c.le (hK.nonneg i j)).mpr fun i j ↦ ?_
    obtain ⟨k, hk, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hK.nonneg).mp hK i j
    refine ⟨k, hk, ?_⟩
    change 0 < (((2 * c) • K) ^ k) i j
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]; exact mul_pos (pow_pos h2c k) hpos
  obtain ⟨hnn1, k, hk, hpos1⟩ := hsmul_irr.isPrimitive_one_add
  rw [show (1 / 2 : ℝ) • (1 : Matrix Z Z ℝ) + c • K = (1 / 2 : ℝ) • (1 + (2 * c) • K) by
    ext i j; simp; ring]
  refine ⟨fun i j ↦ mul_nonneg (by positivity) (hnn1 i j), k, hk, fun i j ↦ ?_⟩
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (pow_pos (by positivity) k) (hpos1 i j)

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

/-- **Common upper eigenvector**: if `M.diagEntry α` is strictly positive and monotone on `Z` and
`M.UniformSpectralAssump` holds, there exist a strictly positive monotone vector `x : Z → ℝ` and
`η ∈ (0, 1)` such that `(M.candidateKernelMat i α *ᵥ x) z ≤ η * x z` (and `< x z`). -/
theorem exists_common_upper_eigenvector_of_diag {α : Fin 2}
    (hpos : ∀ z, 0 < M.diagEntry α z) (hmono : Monotone (M.diagEntry α))
    (hunif : M.UniformSpectralAssump) :
    ∃ (x : Z → ℝ) (η : ℝ),
      (∀ z, 0 < x z) ∧ Monotone x ∧ 0 < η ∧ η < 1 ∧
      ∀ (i : Fin N) (z : Z), (M.candidateKernelMat i α *ᵥ x) z ≤ η * x z ∧
        (M.candidateKernelMat i α *ᵥ x) z < x z := by
  classical
  obtain ⟨PStar, _, hP_irr, hP_mono, hP_fosd, hP_sr⟩ := hunif
  set KStar : Matrix Z Z ℝ := PStar * M.diagMat α
  have hK_irr : KStar.IsIrreducible :=
    (show KStar = PStar * Matrix.diagonal (M.diagEntry α) from rfl) ▸
      isIrreducible_mul_diagonal hP_irr hpos
  obtain ⟨r, hr_pos, hr_eq, v, w, hv_pos, hw_pos, hKv, hKw, hwv⟩ :=
    hK_irr.exists_normalized_perron_eigenvectors
  have hr_lt : r < 1 := by
    have hsr := hP_sr α
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot KStar, ← hr_eq] at hsr
    exact ENNReal.ofReal_lt_one.mp hsr
  have hK_mono : ∀ ⦃h : Z → ℝ⦄, Monotone h → (∀ z, 0 ≤ h z) → Monotone (KStar *ᵥ h) := by
    intro h hh hh_nn
    rw [show KStar *ᵥ h = PStar *ᵥ (M.diagMat α *ᵥ h) from (Matrix.mulVec_mulVec _ _ _).symm]
    exact hP_mono fun z₁ z₂ hz ↦ by
      rw [M.mulVec_diagMat, M.mulVec_diagMat]
      exact mul_le_mul (hmono hz) (hh hz) (hh_nn z₁) (hpos z₂).le
  set B : Matrix Z Z ℝ := (1 / 2 : ℝ) • 1 + (1 / (2 * r)) • KStar
  have hB_prim : B.IsPrimitive := isPrimitive_half_one_add_smul hK_irr hr_pos
  have hBv : B *ᵥ v = (1 : ℝ) • v := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hKv,
      smul_smul]
    ext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    field_simp [hr_pos.ne']; ring
  have hBw : Bᵀ *ᵥ w = (1 : ℝ) • w := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hKw, smul_smul]
    ext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    field_simp [hr_pos.ne']; ring
  have hB_lim : Tendsto (fun k : ℕ ↦ B ^ k) atTop (𝓝 (Matrix.vecMulVec v w)) := by
    simpa using hB_prim.tendsto_pow_smul_vecMulVec zero_lt_one hv_pos hBv hBw hwv
  let ones : Z → ℝ := fun _ ↦ 1
  have hiter_mono_nn : ∀ k : ℕ, Monotone ((B ^ k) *ᵥ ones) ∧ ∀ z, 0 ≤ ((B ^ k) *ᵥ ones) z := by
    intro k; induction k with
    | zero => simp only [pow_zero, Matrix.one_mulVec]; exact ⟨monotone_const, fun _ ↦ zero_le_one⟩
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hmK := hK_mono ih.1 ih.2
      refine ⟨fun z₁ z₂ hz ↦ ?_, fun z ↦ Matrix.mulVec_nonneg hB_prim.nonneg ih.2 z⟩
      simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih.1 hz) (by positivity))
        (mul_le_mul_of_nonneg_left (hmK hz) (by positivity))
  have hlim_vec : ∀ z : Z,
      Tendsto (fun k : ℕ ↦ ((B ^ k) *ᵥ ones) z) atTop (𝓝 ((w ⬝ᵥ ones) * v z)) := fun z ↦ by
    have hcont : Continuous (fun A : Matrix Z Z ℝ ↦ (A *ᵥ ones) z) := by
      simp only [Matrix.mulVec, dotProduct, ones, mul_one]; fun_prop
    have ht := (hcont.tendsto (Matrix.vecMulVec v w)).comp hB_lim
    rwa [show (Matrix.vecMulVec v w *ᵥ ones) z = (w ⬝ᵥ ones) * v z by
      rw [Matrix.vecMulVec_mulVec, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, mul_comm]] at ht
  have hw_ones_pos : 0 < w ⬝ᵥ ones :=
    Finset.sum_pos (fun z _ ↦ by simp [ones, hw_pos z]) Finset.univ_nonempty
  have hv_mono : Monotone v := fun z₁ z₂ hz ↦
    le_of_mul_le_mul_left (le_of_tendsto_of_tendsto (hlim_vec z₁) (hlim_vec z₂)
      (Eventually.of_forall fun k ↦ (hiter_mono_nn k).1 hz)) hw_ones_pos
  have hdv_mono : Monotone (M.diagMat α *ᵥ v) := fun z₁ z₂ hz ↦ by
    rw [M.mulVec_diagMat, M.mulVec_diagMat]
    exact mul_le_mul (hmono hz) (hv_mono hz) (hv_pos z₁).le (hpos z₂).le
  refine ⟨v, r, hv_pos, hv_mono, hr_pos, hr_lt, fun i z ↦ ?_⟩
  have hle : (M.candidateKernelMat i α *ᵥ v) z ≤ r * v z := calc
    (M.candidateKernelMat i α *ᵥ v) z = (M.P i *ᵥ (M.diagMat α *ᵥ v)) z := by
      rw [candidateKernelMat_def, Matrix.mulVec_mulVec]
    _ ≤ (PStar *ᵥ (M.diagMat α *ᵥ v)) z := hP_fosd i hdv_mono z
    _ = (KStar *ᵥ v) z := by rw [Matrix.mulVec_mulVec]
    _ = r * v z := by rw [hKv, Pi.smul_apply, smul_eq_mul]
  exact ⟨hle, hle.trans_lt (mul_lt_of_lt_one_left (hv_pos z) hr_lt)⟩

/-- **Common upper eigenvector** (Proposition A.1) under `ExpectedMonotoneAssump`. -/
theorem ExpectedMonotoneAssump.exists_common_upper_eigenvector {M : SavingsModel Z N E}
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump) (α : Fin 2) :
    ∃ (x : Z → ℝ) (η : ℝ), (∀ z, 0 < x z) ∧ Monotone x ∧ 0 < η ∧ η < 1 ∧
      ∀ (i : Fin N) (z : Z), (M.candidateKernelMat i α *ᵥ x) z ≤ η * x z ∧
        (M.candidateKernelMat i α *ᵥ x) z < x z :=
  M.exists_common_upper_eigenvector_of_diag (hfin.diagEntry_pos α) (hfin.diagEntry_mono α) hunif

/-- **Common upper eigenvector** (Proposition A.1) under `FiniteExpectationAssump`. -/
theorem FiniteExpectationAssump.exists_common_upper_eigenvector {M : SavingsModel Z N E}
    (hfin : M.FiniteExpectationAssump) (hunif : M.UniformSpectralAssump) (α : Fin 2) :
    ∃ (x : Z → ℝ) (η : ℝ), (∀ z, 0 < x z) ∧ Monotone x ∧ 0 < η ∧ η < 1 ∧
      ∀ (i : Fin N) (z : Z), (M.candidateKernelMat i α *ᵥ x) z ≤ η * x z ∧
        (M.candidateKernelMat i α *ᵥ x) z < x z :=
  hfin.toExpectedMonotoneAssump.exists_common_upper_eigenvector hunif α

/-- Subjective kernel upper-eigenvector inequality: if `K_i^α x ≤ η x` for
all candidate models `i`, then `K_θ^α x ≤ η x` for every belief `θ ∈ Θ`. -/
theorem mulVec_subjectiveKernelMat_le_of_candidate_le {α : Fin 2} {x : Z → ℝ} {η : ℝ}
    (hcand : ∀ (i : Fin N) (z : Z), (M.candidateKernelMat i α *ᵥ x) z ≤ η * x z)
    (θ : StdSimplex ℝ (Fin N)) (z : Z) :
    (M.subjectiveKernelMat θ α *ᵥ x) z ≤ η * x z := by
  have hdecomp : (M.subjectiveKernelMat θ α *ᵥ x) z =
      ∑ i : Fin N, θ.weights i * (M.candidateKernelMat i α *ᵥ x) z := by
    rw [M.mulVec_subjectiveKernelMat]
    simp_rw [subjectiveTransition_apply, Finset.sum_mul, M.mulVec_candidateKernelMat]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z' _ ↦ by ring
  rw [hdecomp]
  calc ∑ i : Fin N, θ.weights i * (M.candidateKernelMat i α *ᵥ x) z
      ≤ ∑ i : Fin N, θ.weights i * (η * x z) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcand i z) (θ.weights_nonneg i)
    _ = (∑ i : Fin N, θ.weights i) * (η * x z) := (Finset.sum_mul _ _ _).symm
    _ = η * x z := by rw [θ.total_of_fintype, one_mul]

end CommonUpperEigenvector

/-! ## 3. Eventual Contractivity (Proposition A.2) -/

private lemma prod_Icc_one_succ_eq_mul_shift {α : Type*}
    {f : ℕ → (ℕ → α) → ℝ} (hf : ∀ k ω, f (k + 1) ω = f k (shift α ω)) (t : ℕ) (ω : ℕ → α) :
    (∏ i ∈ Finset.Icc 1 (t + 1), f i ω) = f 1 ω * ∏ i ∈ Finset.Icc 1 t, f i (shift α ω) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel_right]
  rw [Finset.prod_range_succ', mul_comm]; simp only [Nat.add_zero]; congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by rw [show 1 + (k + 1) = (1 + k) + 1 by omega, hf]

section EventualContractivity

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

/-- Multi-period discounted return integrand `∏_{i=1}^t β_i R_i^α`. -/
@[expose] noncomputable def discountReturnProd (α : Fin 2) (t : ℕ)
    (ω : TrajectorySpace Z N E) : ℝ :=
  M.cumDiscount t ω * (if α = 0 then 1 else ∏ i ∈ Finset.Icc 1 t, M.returnProc i ω)

lemma discountReturnProd_def (α : Fin 2) (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.discountReturnProd α t ω =
      M.cumDiscount t ω * (if α = 0 then 1 else ∏ i ∈ Finset.Icc 1 t, M.returnProc i ω) := rfl

@[simp] lemma discountReturnProd_zero (α : Fin 2) (ω : TrajectorySpace Z N E) :
    M.discountReturnProd α 0 ω = 1 := by simp [discountReturnProd_def]

lemma discountReturnProd_nonneg (α : Fin 2) (t : ℕ) (ω : TrajectorySpace Z N E) :
    0 ≤ M.discountReturnProd α t ω := by
  rw [discountReturnProd_def]
  exact mul_nonneg (M.cumDiscount_nonneg t ω)
    (by split_ifs <;> [exact zero_le_one; exact Finset.prod_nonneg fun _ _ ↦ M.nonneg_R _ _])

lemma measurable_discountReturnProd (α : Fin 2) (t : ℕ) :
    Measurable (M.discountReturnProd α t) :=
  (M.measurable_cumDiscount t).mul (by
    split_ifs
    · exact measurable_const
    · exact Finset.measurable_prod (Finset.Icc 1 t) fun i _ ↦ M.measurable_returnProc i)

lemma cumDiscount_succ_shift (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.cumDiscount (t + 1) ω = M.discountProc 1 ω * M.cumDiscount t (shift (ExogStep Z N E) ω) := by
  rw [cumDiscount_def, cumDiscount_def]; exact prod_Icc_one_succ_eq_mul_shift (fun _ _ ↦ rfl) t ω

lemma discountReturnProd_succ_shift (α : Fin 2) (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.discountReturnProd α (t + 1) ω =
      (M.discountProc 1 ω * (if α = 0 then 1 else M.returnProc 1 ω)) *
        M.discountReturnProd α t (shift (ExogStep Z N E) ω) := by
  rw [discountReturnProd_def, discountReturnProd_def, M.cumDiscount_succ_shift t ω]
  split_ifs with hα
  · ring
  · rw [prod_Icc_one_succ_eq_mul_shift (f := M.returnProc) (fun _ _ ↦ rfl) t ω]; ring

@[simp] theorem discountPower_zero (α : Fin 2) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.discountPower α 0 z θ = 1 := by
  let _ := M.instIsProbabilityMeasurePathLaw z θ; simp [discountPower_def]

theorem discountPower_nonneg (α : Fin 2) (t : ℕ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    0 ≤ M.discountPower α t z θ :=
  integral_nonneg fun ω ↦ M.discountReturnProd_nonneg α t ω

private lemma lintegral_ofReal_diagEntry_integrand (hfin : M.ExpectedMonotoneAssump)
    (α : Fin 2) (z' : Z) :
    ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * (if α = 0 then 1 else M.R z' ε')) ∂M.π =
      ENNReal.ofReal (M.diagEntry α z') := by
  rw [diagEntry_def]; split_ifs with hα
  · simpa only [mul_one] using (ofReal_integral_eq_lintegral_ofReal
      (hfin.integrable_β z') (ae_of_all _ (M.nonneg_β z'))).symm
  · exact (ofReal_integral_eq_lintegral_ofReal (hfin.integrable_βR z')
      (ae_of_all _ fun ε' ↦ mul_nonneg (M.nonneg_β z' ε') (M.nonneg_R z' ε'))).symm

private lemma lintegral_pathLaw_eval_zero_mul_shift (z' : Z) (θ' : StdSimplex ℝ (Fin N))
    {g1 : ExogStep Z N E → ℝ≥0∞} (hg1 : Measurable g1)
    {H : TrajectorySpace Z N E → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω', g1 (ω' 0) * H (shift (ExogStep Z N E) ω') ∂(M.pathLaw z' θ') =
      (∫⁻ ε', g1 (z', θ', ε') ∂M.π) *
        ∫⁻ ω', H (shift (ExogStep Z N E) ω') ∂(M.pathLaw z' θ') := by
  let _ := M.prob_π
  let g : ExogStep Z N E → TrajectorySpace Z N E → ℝ≥0∞ := fun x ω'' ↦ g1 x * H ω''
  have hg : Measurable (Function.uncurry g) :=
    (hg1.comp measurable_fst).mul (hH.comp measurable_snd)
  rw [M.lintegral_pathLaw_shift z' θ' hg]
  have hfactor : ∀ ε' : E,
      (∑ z'' : Z, ENNReal.ofReal (subjectiveTransition M.P θ' z' z'') *
        ∫⁻ ω'', g (z', θ', ε') ω'' ∂(M.pathLaw z''
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ' z' z''))) =
      g1 (z', θ', ε') * (∑ z'' : Z, ENNReal.ofReal (subjectiveTransition M.P θ' z' z'') *
        ∫⁻ ω'', H ω'' ∂(M.pathLaw z''
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ' z' z''))) := fun ε' ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z'' _ ↦ ?_
    change ENNReal.ofReal (subjectiveTransition M.P θ' z' z'') *
      ∫⁻ ω'', g1 (z', θ', ε') * H ω'' ∂_ = _
    rw [lintegral_const_mul _ hH]; ring
  simp_rw [hfactor]
  have hm_g1 : Measurable (fun ε₀ : E ↦ g1 (z', θ', ε₀)) :=
    hg1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [lintegral_mul_const _ hm_g1, ← M.lintegral_pathLaw_shift_const z' θ' hH]

private lemma discountReturnProd_eq_prod_shift (α : Fin 2) (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.discountReturnProd α t ω =
      ∏ k ∈ Finset.range t, (M.β ((shift (ExogStep Z N E) ω k).1)
        ((shift (ExogStep Z N E) ω k).2.2) * (if α = 0 then 1 else
          M.R ((shift (ExogStep Z N E) ω k).1) ((shift (ExogStep Z N E) ω k).2.2))) := by
  rw [discountReturnProd_def, cumDiscount_def, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  split_ifs with hα
  · simpa only [mul_one] using Finset.prod_congr rfl fun k _ ↦ by simp [shift_apply, add_comm 1 k]
  · rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [shift_apply, add_comm 1 k]

/-- One-step Lebesgue-integral unfolding of `discountReturnProd α (t + 1)` under
`ExpectedMonotoneAssump`. -/
theorem lintegral_discountReturnProd_succ_of_expected (hfin : M.ExpectedMonotoneAssump)
    (α : Fin 2) (t : ℕ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    ∫⁻ ω, ENNReal.ofReal (M.discountReturnProd α (t + 1) ω) ∂(M.pathLaw z θ) =
      ∑ z' : Z, ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        (ENNReal.ofReal (M.diagEntry α z') *
          ∫⁻ ω', ENNReal.ofReal (M.discountReturnProd α t ω')
            ∂(M.pathLaw z' (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z'))) := by
  let g1 : ExogStep Z N E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (M.β x.1 x.2.2 * (if α = 0 then 1 else M.R x.1 x.2.2))
  have hg1 : Measurable g1 := ENNReal.continuous_ofReal.measurable.comp
    ((measurable_on_step M.measurable_β).mul (by split_ifs <;>
      [exact measurable_const; exact measurable_on_step M.measurable_R]))
  let H : TrajectorySpace Z N E → ℝ≥0∞ := fun η ↦ ENNReal.ofReal
    (∏ k ∈ Finset.range t, (M.β (η k).1 (η k).2.2 * (if α = 0 then 1 else M.R (η k).1 (η k).2.2)))
  have hH : Measurable H := ENNReal.continuous_ofReal.measurable.comp
    (Finset.measurable_prod (Finset.range t) fun k _ ↦
      ((measurable_on_step M.measurable_β).comp (measurable_pi_apply k)).mul (by
        split_ifs
        · exact measurable_const
        · exact (measurable_on_step M.measurable_R).comp (measurable_pi_apply k)))
  have hH_shift : ∀ ω',
      H (shift (ExogStep Z N E) ω') = ENNReal.ofReal (M.discountReturnProd α t ω') :=
    fun ω' ↦ by rw [M.discountReturnProd_eq_prod_shift α t ω']
  have hrew : (fun ω ↦ ENNReal.ofReal (M.discountReturnProd α (t + 1) ω)) =
      fun ω ↦ (fun ω' ↦ g1 (ω' 0) * H (shift (ExogStep Z N E) ω')) (shift (ExogStep Z N E) ω) :=
    funext fun ω ↦ by
      have hnn1 : 0 ≤ M.discountProc 1 ω * (if α = 0 then 1 else M.returnProc 1 ω) :=
        mul_nonneg (M.nonneg_β _ _) (by split_ifs <;> [exact zero_le_one; exact M.nonneg_R _ _])
      rw [M.discountReturnProd_succ_shift α t ω, ENNReal.ofReal_mul hnn1, ← hH_shift]; rfl
  have hG1 : Measurable (fun ω' : TrajectorySpace Z N E ↦
      g1 (ω' 0) * H (shift (ExogStep Z N E) ω')) :=
    (hg1.comp (measurable_pi_apply 0)).mul (hH.comp measurable_shift)
  rw [hrew, M.lintegral_pathLaw_shift_const z θ hG1]
  refine Finset.sum_congr rfl fun z' _ ↦ congrArg _ ?_
  set θ' := bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z'
  rw [M.lintegral_pathLaw_eval_zero_mul_shift z' θ' hg1 hH,
    M.lintegral_ofReal_diagEntry_integrand hfin α z']
  congr 1; exact lintegral_congr fun ω' ↦ hH_shift ω'

/-- One-step Lebesgue-integral unfolding of `discountReturnProd α (t + 1)`. -/
theorem lintegral_discountReturnProd_succ (hfin : M.FiniteExpectationAssump)
    (α : Fin 2) (t : ℕ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    ∫⁻ ω, ENNReal.ofReal (M.discountReturnProd α (t + 1) ω) ∂(M.pathLaw z θ) =
      ∑ z' : Z, ENNReal.ofReal (subjectiveTransition M.P θ z z') *
        (ENNReal.ofReal (M.diagEntry α z') *
          ∫⁻ ω', ENNReal.ofReal (M.discountReturnProd α t ω')
            ∂(M.pathLaw z' (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z'))) :=
  M.lintegral_discountReturnProd_succ_of_expected hfin.toExpectedMonotoneAssump α t z θ

/-- Integrability of `M.discountReturnProd α t` under `ExpectedMonotoneAssump`. -/
theorem integrable_discountReturnProd_and_succ_of_expected (hfin : M.ExpectedMonotoneAssump)
    (α : Fin 2) (t : ℕ) :
    (∀ z θ, Integrable (M.discountReturnProd α t) (M.pathLaw z θ)) ∧
    (∀ z θ, ∫⁻ ω, ENNReal.ofReal (M.discountReturnProd α t ω) ∂(M.pathLaw z θ) =
      ENNReal.ofReal (M.discountPower α t z θ)) := by
  induction t with
  | zero =>
    refine ⟨fun z θ ↦ ?_, fun z θ ↦ by let _ := M.instIsProbabilityMeasurePathLaw z θ; simp⟩
    let _ := M.instIsProbabilityMeasurePathLaw z θ
    rw [show M.discountReturnProd α 0 = fun _ ↦ 1 from funext (M.discountReturnProd_zero α)]
    exact integrable_const 1
  | succ t ih =>
    have hlt_all : ∀ z θ,
        ∫⁻ ω, ENNReal.ofReal (M.discountReturnProd α (t + 1) ω) ∂(M.pathLaw z θ) < ⊤ :=
      fun z θ ↦ by
        rw [M.lintegral_discountReturnProd_succ_of_expected hfin α t z θ]
        exact ENNReal.sum_lt_top.mpr fun z' _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [ih.2]; exact ENNReal.ofReal_lt_top))
    have hint : ∀ z θ, Integrable (M.discountReturnProd α (t + 1)) (M.pathLaw z θ) :=
      fun z θ ↦ ⟨(M.measurable_discountReturnProd α (t + 1)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ (M.discountReturnProd_nonneg α (t + 1)))).mpr
          (hlt_all z θ)⟩
    refine ⟨hint, fun z θ ↦ ?_⟩
    rw [discountPower_def]; simp_rw [← discountReturnProd_def]
    exact (ofReal_integral_eq_lintegral_ofReal (hint z θ)
      (ae_of_all _ (M.discountReturnProd_nonneg α (t + 1)))).symm

/-- Integrability of `M.discountReturnProd α t` and Lebesgue-Bochner identity. -/
theorem integrable_discountReturnProd_and_succ (hfin : M.FiniteExpectationAssump)
    (α : Fin 2) (t : ℕ) : (∀ z θ, Integrable (M.discountReturnProd α t) (M.pathLaw z θ)) ∧
    (∀ z θ, ∫⁻ ω, ENNReal.ofReal (M.discountReturnProd α t ω) ∂(M.pathLaw z θ) =
      ENNReal.ofReal (M.discountPower α t z θ)) :=
  M.integrable_discountReturnProd_and_succ_of_expected hfin.toExpectedMonotoneAssump α t

/-- Integrability of `M.discountReturnProd α t` under `ExpectedMonotoneAssump`. -/
theorem integrable_discountReturnProd_of_expected (hfin : M.ExpectedMonotoneAssump)
    (α : Fin 2) (t : ℕ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Integrable (M.discountReturnProd α t) (M.pathLaw z θ) :=
  (M.integrable_discountReturnProd_and_succ_of_expected hfin α t).1 z θ

/-- Integrability of the `discountPower` integrand `∏_{i=1}^t β_i R_i^α`. -/
theorem integrable_discountReturnProd (hfin : M.FiniteExpectationAssump)
    (α : Fin 2) (t : ℕ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Integrable (M.discountReturnProd α t) (M.pathLaw z θ) :=
  M.integrable_discountReturnProd_of_expected hfin.toExpectedMonotoneAssump α t z θ

/-- Dynamic programming recursion for `M.discountPower α (t + 1) z θ` under
`ExpectedMonotoneAssump`. -/
theorem discountPower_succ_of_expected (hfin : M.ExpectedMonotoneAssump)
    (α : Fin 2) (t : ℕ) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    M.discountPower α (t + 1) z θ = ∑ z' : Z, subjectiveTransition M.P θ z z' *
      (M.diagEntry α z' * M.discountPower α t z'
        (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z')) := by
  have hlint := (M.integrable_discountReturnProd_and_succ_of_expected hfin α (t + 1)).2 z θ
  have hrec := M.lintegral_discountReturnProd_succ_of_expected hfin α t z θ
  simp_rw [(M.integrable_discountReturnProd_and_succ_of_expected hfin α t).2] at hrec
  have hst := isStochasticMatrix_subjectiveTransition M.P M.stochastic_P θ
  have hrhs_nn : ∀ z' : Z, 0 ≤ subjectiveTransition M.P θ z z' * (M.diagEntry α z' *
      M.discountPower α t z' (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z')) :=
    fun z' ↦ mul_nonneg (hst.1 z z')
      (mul_nonneg (M.diagEntry_nonneg α z') (M.discountPower_nonneg α t _ _))
  rw [← ENNReal.toReal_ofReal (M.discountPower_nonneg α (t + 1) z θ), ← hlint, hrec,
    ← ENNReal.toReal_ofReal (Finset.sum_nonneg fun z' _ ↦ hrhs_nn z')]
  congr 1; rw [ENNReal.ofReal_sum_of_nonneg fun z' _ ↦ hrhs_nn z']
  exact Finset.sum_congr rfl fun z' _ ↦ by
    rw [ENNReal.ofReal_mul (hst.1 z z'), ENNReal.ofReal_mul (M.diagEntry_nonneg α z')]

/-- Dynamic programming recursion for `M.discountPower α (t + 1) z θ`. -/
theorem discountPower_succ (hfin : M.FiniteExpectationAssump) (α : Fin 2) (t : ℕ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) : M.discountPower α (t + 1) z θ =
    ∑ z' : Z, subjectiveTransition M.P θ z z' * (M.diagEntry α z' * M.discountPower α t z'
      (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z')) :=
  M.discountPower_succ_of_expected hfin.toExpectedMonotoneAssump α t z θ

/-- Geometric upper bound on `M.discountPower α t z θ` using a common upper eigenvector. -/
theorem discountPower_le_of_upper_eigenvector_of_expected (hfin : M.ExpectedMonotoneAssump)
    {α : Fin 2} {x : Z → ℝ} {η : ℝ} (hx_pos : ∀ z, 0 < x z) (hη_nn : 0 ≤ η)
    (hK : ∀ θ z, (M.subjectiveKernelMat θ α *ᵥ x) z ≤ η * x z) :
    ∀ (t : ℕ) (z : Z) (θ : StdSimplex ℝ (Fin N)),
      M.discountPower α t z θ ≤
        (Finset.univ.sup' Finset.univ_nonempty (fun z' : Z ↦ 1 / x z')) * η ^ t * x z := by
  set C := Finset.univ.sup' Finset.univ_nonempty (fun z' : Z ↦ 1 / x z')
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos zero_lt_one (hx_pos (Classical.arbitrary Z)))
    (Finset.le_sup' (fun z' : Z ↦ 1 / x z') (Finset.mem_univ (Classical.arbitrary Z)))
  intro t; induction t with
  | zero =>
    intro z θ; rw [M.discountPower_zero, pow_zero, mul_one]
    calc (1 : ℝ) = (1 / x z) * x z := by field_simp [(hx_pos z).ne']
      _ ≤ C * x z := mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun z' : Z ↦ 1 / x z') (Finset.mem_univ z)) (hx_pos z).le
  | succ t ih =>
    intro z θ; rw [M.discountPower_succ_of_expected hfin]
    have hst := isStochasticMatrix_subjectiveTransition M.P M.stochastic_P θ
    calc ∑ z' : Z, subjectiveTransition M.P θ z z' * (M.diagEntry α z' * M.discountPower α t z'
            (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) θ z z'))
        ≤ ∑ z' : Z, subjectiveTransition M.P θ z z' * (M.diagEntry α z' * (C * η ^ t * x z')) :=
          Finset.sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ih z' _) (M.diagEntry_nonneg α z')) (hst.1 z z')
      _ = (C * η ^ t) * (M.subjectiveKernelMat θ α *ᵥ x) z := by
          rw [M.mulVec_subjectiveKernelMat, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z' _ ↦ by ring
      _ ≤ (C * η ^ t) * (η * x z) :=
          mul_le_mul_of_nonneg_left (hK θ z) (mul_nonneg hC_pos.le (pow_nonneg hη_nn t))
      _ = C * η ^ (t + 1) * x z := by rw [pow_succ]; ring

/-- Geometric upper bound on `M.discountPower α t z θ` using a common upper eigenvector. -/
theorem discountPower_le_of_upper_eigenvector (hfin : M.FiniteExpectationAssump) {α : Fin 2}
    {x : Z → ℝ} {η : ℝ} (hx_pos : ∀ z, 0 < x z) (hη_nn : 0 ≤ η)
    (hK : ∀ θ z, (M.subjectiveKernelMat θ α *ᵥ x) z ≤ η * x z) : ∀ (t : ℕ) (z : Z)
    (θ : StdSimplex ℝ (Fin N)), M.discountPower α t z θ ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun z' : Z ↦ 1 / x z')) * η ^ t * x z :=
  M.discountPower_le_of_upper_eigenvector_of_expected hfin.toExpectedMonotoneAssump hx_pos hη_nn hK

private lemma discountPower_le_geom_of_eigenvector (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (α : Fin 2) :
    ∃ (Cα ηα : ℝ), 0 ≤ Cα ∧ 0 < ηα ∧ ηα < 1 ∧
      ∀ (t : ℕ) (z : Z) (θ : StdSimplex ℝ (Fin N)), M.discountPower α t z θ ≤ Cα * ηα ^ t := by
  obtain ⟨x, ηα, hx_pos, _, hηα_pos, hηα_lt, hcand⟩ :=
    hfin.exists_common_upper_eigenvector hunif α
  set supInv := Finset.univ.sup' Finset.univ_nonempty (fun z' : Z ↦ 1 / x z')
  set supX := Finset.univ.sup' Finset.univ_nonempty x
  refine ⟨supInv * supX, ηα, ?_, hηα_pos, hηα_lt, fun t z θ ↦ ?_⟩
  · have hz := Classical.arbitrary Z
    exact mul_nonneg (le_trans (div_nonneg zero_le_one (hx_pos hz).le)
      (Finset.le_sup' (fun z' : Z ↦ 1 / x z') (Finset.mem_univ hz)))
      (le_trans (hx_pos hz).le (Finset.le_sup' x (Finset.mem_univ hz)))
  · have hbound := M.discountPower_le_of_upper_eigenvector_of_expected hfin (α := α) hx_pos
      hηα_pos.le (fun θ' z' ↦ M.mulVec_subjectiveKernelMat_le_of_candidate_le
        (fun i z'' ↦ (hcand i z'').1) θ' z') t z θ
    have hsup1_nn : 0 ≤ supInv := le_trans (div_nonneg zero_le_one (hx_pos z).le)
      (Finset.le_sup' (fun z' : Z ↦ 1 / x z') (Finset.mem_univ z))
    calc M.discountPower α t z θ ≤ supInv * ηα ^ t * x z := hbound
      _ = (supInv * x z) * ηα ^ t := by ring
      _ ≤ (supInv * supX) * ηα ^ t := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ z)) hsup1_nn)
          (pow_nonneg hηα_pos.le t)

private lemma exists_uniform_discountPower_geom_bound (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) :
    ∃ (Cmax η : ℝ), 0 < Cmax ∧ 0 ≤ η ∧ η < 1 ∧
      ∀ (α : Fin 2) (t : ℕ) (z : Z) (θ : StdSimplex ℝ (Fin N)),
        M.discountPower α t z θ ≤ Cmax * η ^ t := by
  obtain ⟨C0, η0, _, hη0_pos, hη0_lt, h0⟩ := M.discountPower_le_geom_of_eigenvector hfin hunif 0
  obtain ⟨C1, η1, _, hη1_pos, hη1_lt, h1⟩ := M.discountPower_le_geom_of_eigenvector hfin hunif 1
  refine ⟨max (max C0 C1) 1, max η0 η1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    (lt_of_lt_of_le hη0_pos (le_max_left _ _)).le, max_lt hη0_lt hη1_lt, fun α t z θ ↦ ?_⟩
  fin_cases α
  · exact (h0 t z θ).trans (mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      (pow_le_pow_left₀ hη0_pos.le (le_max_left _ _) t) (pow_nonneg hη0_pos.le t) (by positivity))
  · exact (h1 t z θ).trans (mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      (pow_le_pow_left₀ hη1_pos.le (le_max_right _ _) t) (pow_nonneg hη1_pos.le t) (by positivity))

/-- **Eventual contractivity** (Proposition A.2) under `ExpectedMonotoneAssump`. -/
theorem exists_eventual_contraction_discountPower_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) :
    ∃ (n : ℕ) (lam : ℝ), 0 < n ∧ 0 < lam ∧ lam < 1 ∧
      ∀ (α : Fin 2) (z : Z) (θ : StdSimplex ℝ (Fin N)) (t : ℕ),
        n ≤ t → M.discountPower α t z θ ≤ lam ^ t := by
  obtain ⟨C, η, hC_pos, hη_nn, hη_lt, hbound⟩ :=
    M.exists_uniform_discountPower_geom_bound hfin hunif
  set lam : ℝ := (η + 1) / 2
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hratio_lt : η / lam < 1 := (div_lt_one hlam_pos).mpr (by dsimp [lam]; linarith)
  obtain ⟨n0, hn0⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC_pos) hratio_lt
  refine ⟨max n0 1, lam, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hlam_pos,
    by dsimp [lam]; linarith, fun α z θ t ht ↦ ?_⟩
  have h2 : C * η ^ t < C * (C⁻¹ * lam ^ t) := mul_lt_mul_of_pos_left ((div_lt_iff₀
    (pow_pos hlam_pos t)).mp <| by rw [← div_pow]; exact (pow_le_pow_of_le_one
      (div_nonneg hη_nn hlam_pos.le) hratio_lt.le ((le_max_left n0 1).trans ht)).trans_lt hn0)
    hC_pos
  rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at h2
  exact (hbound α t z θ).trans h2.le

/-- **Eventual contractivity** (Proposition A.2). -/
theorem exists_eventual_contraction_discountPower (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) : ∃ (n : ℕ) (lam : ℝ), 0 < n ∧ 0 < lam ∧ lam < 1 ∧
      ∀ (α : Fin 2) (z : Z) (θ : StdSimplex ℝ (Fin N)) (t : ℕ),
        n ≤ t → M.discountPower α t z θ ≤ lam ^ t :=
  M.exists_eventual_contraction_discountPower_of_expected hfin.toExpectedMonotoneAssump hunif

/-- Summability of `t ↦ M.discountPower α t z θ` under `ExpectedMonotoneAssump`. -/
theorem summable_discountPower_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (α : Fin 2) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Summable (fun t : ℕ ↦ M.discountPower α t z θ) := by
  obtain ⟨n, lam, _, hlam_pos, hlam_lt, hle⟩ :=
    M.exists_eventual_contraction_discountPower_of_expected hfin hunif
  rw [← summable_nat_add_iff n]
  exact Summable.of_nonneg_of_le (fun t ↦ M.discountPower_nonneg α (t + n) z θ)
    (fun t ↦ hle α z θ (t + n) (Nat.le_add_left n t))
    ((summable_geometric_of_lt_one hlam_pos.le hlam_lt).comp_injective (fun a b h ↦ by omega))

/-- Summability of `t ↦ M.discountPower α t z θ`. -/
theorem summable_discountPower (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (α : Fin 2) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Summable (fun t : ℕ ↦ M.discountPower α t z θ) :=
  M.summable_discountPower_of_expected hfin.toExpectedMonotoneAssump hunif α z θ

/-- Pointwise convergence `M.discountPower α t z θ → 0` under `ExpectedMonotoneAssump`. -/
theorem tendsto_discountPower_zero_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) (α : Fin 2) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Tendsto (fun t : ℕ ↦ M.discountPower α t z θ) atTop (𝓝 0) :=
  (M.summable_discountPower_of_expected hfin hunif α z θ).tendsto_atTop_zero

/-- Pointwise convergence `M.discountPower α t z θ → 0` as `t → ∞`. -/
theorem tendsto_discountPower_zero (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (α : Fin 2) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Tendsto (fun t : ℕ ↦ M.discountPower α t z θ) atTop (𝓝 0) :=
  M.tendsto_discountPower_zero_of_expected hfin.toExpectedMonotoneAssump hunif α z θ

/-- Uniform geometric-type upper bound on `∑' t, M.discountPower α t z θ` under
`ExpectedMonotoneAssump`. -/
theorem exists_tsum_discountPower_le_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Fin 2) (z : Z) (θ : StdSimplex ℝ (Fin N)),
      Summable (fun t : ℕ ↦ M.discountPower α t z θ) ∧ (∑' t : ℕ, M.discountPower α t z θ) ≤ C := by
  obtain ⟨C, η, hC_pos, hη_nn, hη_lt, hle_pt⟩ :=
    M.exists_uniform_discountPower_geom_bound hfin hunif
  refine ⟨C * (1 - η)⁻¹, mul_pos hC_pos (inv_pos.mpr (sub_pos.mpr hη_lt)), fun α z θ ↦ ?_⟩
  have hsum := M.summable_discountPower_of_expected hfin hunif α z θ
  refine ⟨hsum, ?_⟩
  calc ∑' t : ℕ, M.discountPower α t z θ
      ≤ ∑' t : ℕ, C * η ^ t := Summable.tsum_le_tsum (fun t ↦ hle_pt α t z θ) hsum
          ((summable_geometric_of_lt_one hη_nn hη_lt).mul_left C)
    _ = C * (1 - η)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hη_nn hη_lt]

/-- Uniform geometric-type upper bound on `∑' t, M.discountPower α t z θ`. -/
theorem exists_tsum_discountPower_le (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) : ∃ C : ℝ, 0 < C ∧ ∀ (α : Fin 2) (z : Z)
    (θ : StdSimplex ℝ (Fin N)), Summable (fun t : ℕ ↦ M.discountPower α t z θ) ∧
      (∑' t : ℕ, M.discountPower α t z θ) ≤ C :=
  M.exists_tsum_discountPower_le_of_expected hfin.toExpectedMonotoneAssump hunif

end EventualContractivity

/-! ## 4. Finite Expected Discounted Wealth (Lemma A.1) -/

section MaximalWealthPath

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]
  (M : SavingsModel Z N E)

/-- Nonnegativity of `M.maxWealthPath w t ω` when `w ≥ 0`. -/
theorem maxWealthPath_nonneg {w : ℝ} (hw : 0 ≤ w) (t : ℕ) (ω : TrajectorySpace Z N E) :
    0 ≤ M.maxWealthPath w t ω := by
  induction t with
  | zero => exact hw
  | succ t ih =>
    rw [maxWealthPath_succ]; exact add_nonneg (mul_nonneg (M.nonneg_R _ _) ih) (M.nonneg_Y _ _)

/-- Measurability of `M.maxWealthPath w t` on `TrajectorySpace Z N E`. -/
theorem measurable_maxWealthPath (w : ℝ) (t : ℕ) : Measurable (M.maxWealthPath w t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    exact ((M.measurable_returnProc (t + 1)).mul ih).add (M.measurable_incomeProc (t + 1))

/-- Linearity of `M.maxWealthPath w t ω` in initial wealth. -/
theorem maxWealthPath_eq_add (w : ℝ) (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.maxWealthPath w t ω =
      w * (∏ i ∈ Finset.Icc 1 t, M.returnProc i ω) + M.maxWealthPath 0 t ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [maxWealthPath_succ, maxWealthPath_succ, ih, Finset.prod_Icc_succ_top (Nat.succ_pos t)]; ring

/-- Domination of every feasible wealth path by the zero-consumption maximal path. -/
theorem inducedWealth_le_maxWealthPath (c : M.FeasiblePolicy) (s₀ : M.StateSpace) (t : ℕ)
    (ω : TrajectorySpace Z N E) : M.inducedWealth c s₀ t ω ≤ M.maxWealthPath s₀.1.1 t ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [inducedWealth_succ, maxWealthPath_succ]
    have hdiff : M.inducedWealth c s₀ t ω - M.inducedConsumption c s₀ t ω ≤
        M.maxWealthPath s₀.1.1 t ω := by linarith [M.inducedConsumption_nonneg c s₀ t ω]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hdiff (M.nonneg_R _ _)) _

private lemma maxWealthPath_zero_eq_sum (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.maxWealthPath 0 t ω =
      ∑ j ∈ Finset.Icc 1 t, M.incomeProc j ω * ∏ i ∈ Finset.Icc (j + 1) t, M.returnProc i ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [maxWealthPath_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos t)]
    have htail : (∏ i ∈ Finset.Icc (t + 2) (t + 1), M.returnProc i ω) = 1 := by simp
    rw [show t + 1 + 1 = t + 2 by omega, htail, mul_one, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.prod_Icc_succ_top (by have := (Finset.mem_Icc.mp hj).2; omega : j + 1 ≤ t + 1)]; ring

private lemma cumDiscount_mul_maxWealthPath_zero_eq_sum (t : ℕ) (ω : TrajectorySpace Z N E) :
    M.cumDiscount t ω * M.maxWealthPath 0 t ω = ∑ j ∈ Finset.range t,
      ((M.cumDiscount j ω * M.discountProc (j + 1) ω * M.incomeProc (j + 1) ω) *
        M.discountReturnProd 1 (t - (j + 1)) ((shift (ExogStep Z N E))^[j + 1] ω)) := by
  rw [M.maxWealthPath_zero_eq_sum, Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < t := Finset.mem_range.mp hj
  have hdis_split : M.cumDiscount t ω = (M.cumDiscount j ω * M.discountProc (j + 1) ω) *
      M.cumDiscount (t - (j + 1)) ((shift (ExogStep Z N E))^[j + 1] ω) := by
    rw [cumDiscount_def, cumDiscount_def, cumDiscount_def, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.prod_Ico_succ_top (by omega : 1 ≤ j + 1) (fun i ↦ M.discountProc i ω),
      ← Finset.prod_Ico_consecutive (fun i ↦ M.discountProc i ω)
        (by omega : 1 ≤ j + 2) (by omega : j + 2 ≤ t + 1)]
    congr 1; rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range,
      show t + 1 - (j + 2) = t - (j + 1) + 1 - 1 by omega]
    exact Finset.prod_congr rfl fun k _ ↦ by
      simp only [discountProc_apply, stateProc_apply, innovProc_apply, shift_iterate_apply]
      rw [show 1 + k + (j + 1) = j + 2 + k by omega]
  have hret_eq : (∏ i ∈ Finset.Icc (1 + j + 1) t, M.returnProc i ω) =
      ∏ i ∈ Finset.Icc 1 (t - (j + 1)), M.returnProc i ((shift (ExogStep Z N E))^[j + 1] ω) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range,
      show t + 1 - (1 + j + 1) = t - (j + 1) + 1 - 1 by omega]
    exact Finset.prod_congr rfl fun k _ ↦ by
      simp only [returnProc_apply, stateProc_apply, innovProc_apply, shift_iterate_apply]
      rw [show 1 + k + (j + 1) = 1 + j + 1 + k by omega]
  have hprod_eq : M.discountReturnProd 1 (t - (j + 1)) ((shift (ExogStep Z N E))^[j + 1] ω) =
      M.cumDiscount (t - (j + 1)) ((shift (ExogStep Z N E))^[j + 1] ω) *
        ∏ i ∈ Finset.Icc 1 (t - (j + 1)), M.returnProc i ((shift (ExogStep Z N E))^[j + 1] ω) := by
    rw [discountReturnProd_def, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  rw [hprod_eq, ← hret_eq, show 1 + j = j + 1 by omega, hdis_split]; ring

private lemma lintegral_cumDiscount_mul_step_bound
    (hfin : M.ExpectedMonotoneAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) (j : ℕ)
    {g1 : Z → E → ℝ≥0∞} (hg1 : ∀ z', Measurable (g1 z'))
    {H : TrajectorySpace Z N E → ℝ≥0∞} (hH : Measurable H) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hinner : ∀ ω : TrajectorySpace Z N E, (∑ z' : Z, ENNReal.ofReal
      (subjectiveTransition M.P (beliefProc j ω) (stateProc j ω) z') * ((∫⁻ ε', g1 z' ε' ∂M.π) *
        ∫⁻ ω', H (shift (ExogStep Z N E) ω') ∂(M.pathLaw z' (bayesUpdate M.P
          (fun i a b ↦ (M.stochastic_P i).1 a b) (beliefProc j ω) (stateProc j ω) z')))) ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (M.cumDiscount j ω) * (g1 (stateProc (j + 1) ω) (innovProc (j + 1) ω) *
      H (shift (ExogStep Z N E) ((shift (ExogStep Z N E))^[j + 1] ω))) ∂(M.pathLaw z θ) ≤
      B * ENNReal.ofReal (M.discountPower 0 j z θ) := by
  let _ := M.prob_π
  let F : (Fin (j + 1) → ExogStep Z N E) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    (∏ i ∈ Finset.Icc 1 j, if h : i < j + 1 then M.β (p ⟨i, h⟩).1 (p ⟨i, h⟩).2.2 else 1)
  have hF : Measurable F := ENNReal.continuous_ofReal.measurable.comp
    (Finset.measurable_prod (Finset.Icc 1 j) fun i _ ↦ by
      split_ifs with hi
      · exact (measurable_on_step M.measurable_β).comp (measurable_pi_apply (⟨i, hi⟩ : Fin (j + 1)))
      · exact measurable_const)
  have hF_eval : ∀ ω, F (fun i : Fin (j + 1) ↦ ω i.1) = ENNReal.ofReal (M.cumDiscount j ω) :=
    fun ω ↦ by
      dsimp only [F]; rw [cumDiscount_def]; congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [dite_eq_left (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)]; rfl
  have hm_g1step : Measurable (fun x : ExogStep Z N E ↦ g1 x.1 x.2.2) := measurable_on_step hg1
  let G : TrajectorySpace Z N E → ℝ≥0∞ :=
    fun η ↦ g1 (η 0).1 (η 0).2.2 * H (shift (ExogStep Z N E) η)
  have hG : Measurable G := (hm_g1step.comp (measurable_pi_apply 0)).mul (hH.comp measurable_shift)
  have hlhs : ∫⁻ ω, ENNReal.ofReal (M.cumDiscount j ω) *
      (g1 (stateProc (j + 1) ω) (innovProc (j + 1) ω) *
        H (shift (ExogStep Z N E) ((shift (ExogStep Z N E))^[j + 1] ω))) ∂(M.pathLaw z θ) =
      ∫⁻ ω, F (fun i ↦ ω i.1) * G (shift (ExogStep Z N E) ((shift (ExogStep Z N E))^[j] ω))
        ∂(M.pathLaw z θ) := lintegral_congr fun ω ↦ by
    rw [hF_eval ω]; dsimp only [G]
    rw [← Function.iterate_succ_apply' (shift (ExogStep Z N E)) j ω, shift_iterate_apply]
    simp [stateProc_apply, innovProc_apply]
  rw [hlhs, M.lintegral_pathLaw_prefix_mul_shift_succ z θ j hF hG]
  have hstep_le : ∀ ω, F (fun i ↦ ω i.1) *
      (∫⁻ ω', G (shift (ExogStep Z N E) ω') ∂(M.pathLaw (stateProc j ω) (beliefProc j ω))) ≤
      ENNReal.ofReal (M.cumDiscount j ω) * B := fun ω ↦ by
    rw [hF_eval ω, M.lintegral_pathLaw_shift_const (stateProc j ω) (beliefProc j ω) hG]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hinner ω)) bot_le
    refine Finset.sum_congr rfl fun z' _ ↦ congrArg _ ?_
    exact M.lintegral_pathLaw_eval_zero_mul_shift z'
      (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) (beliefProc j ω) (stateProc j ω) z')
      hm_g1step hH
  refine (lintegral_mono hstep_le).trans_eq ?_
  rw [lintegral_mul_const' _ _ hB]
  have hd0 : (fun ω ↦ ENNReal.ofReal (M.cumDiscount j ω)) =
      fun ω ↦ ENNReal.ofReal (M.discountReturnProd 0 j ω) :=
    funext fun ω ↦ by simp [discountReturnProd_def]
  rw [hd0, (M.integrable_discountReturnProd_and_succ_of_expected hfin 0 j).2, mul_comm]

private lemma lintegral_cumDiscount_mul_maxWealthPath_zero_le
    (hfin : M.ExpectedMonotoneAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) (t : ℕ)
    {C3 Cmax η : ℝ}
    (hC3 : ∀ z', ENNReal.ofReal (∫ ε', M.β z' ε' * M.Y z' ε' ∂M.π) ≤ ENNReal.ofReal C3)
    (hCmax : ∀ k z' θ', M.discountPower 1 k z' θ' ≤ Cmax * η ^ k)
    (hC3_nn : 0 ≤ C3) (hCmax_nn : 0 ≤ Cmax) :
    ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath 0 t ω) ∂(M.pathLaw z θ) ≤
      ∑ j ∈ Finset.range t, ENNReal.ofReal (C3 * Cmax) * ENNReal.ofReal (η ^ (t - (j + 1))) *
        ENNReal.ofReal (M.discountPower 0 j z θ) := by
  have hmeas_sum : ∀ j ∈ Finset.range t, Measurable (fun ω ↦
      ENNReal.ofReal (M.cumDiscount j ω * M.discountProc (j + 1) ω * M.incomeProc (j + 1) ω *
        M.discountReturnProd 1 (t - (j + 1)) ((shift (ExogStep Z N E))^[j + 1] ω))) :=
    fun j _ ↦ ENNReal.continuous_ofReal.measurable.comp
      ((((M.measurable_cumDiscount j).mul (M.measurable_discountProc (j + 1))).mul
        (M.measurable_incomeProc (j + 1))).mul
        ((M.measurable_discountReturnProd 1 (t - (j + 1))).comp (measurable_shift_iterate (j + 1))))
  have hrew : (fun ω ↦ ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath 0 t ω)) =
      fun ω ↦ ∑ j ∈ Finset.range t,
        ENNReal.ofReal (M.cumDiscount j ω * M.discountProc (j + 1) ω * M.incomeProc (j + 1) ω *
          M.discountReturnProd 1 (t - (j + 1)) ((shift (ExogStep Z N E))^[j + 1] ω)) := by
    funext ω; rw [M.cumDiscount_mul_maxWealthPath_zero_eq_sum t ω, ENNReal.ofReal_sum_of_nonneg]
    exact fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (M.cumDiscount_nonneg j ω)
      (M.nonneg_β _ _)) (M.nonneg_Y _ _)) (M.discountReturnProd_nonneg 1 (t - (j + 1)) _)
  rw [hrew, lintegral_finsetSum _ hmeas_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set m := t - (j + 1)
  let g1 : Z → E → ℝ≥0∞ := fun z' ε' ↦ ENNReal.ofReal (M.β z' ε' * M.Y z' ε')
  let H : TrajectorySpace Z N E → ℝ≥0∞ := fun η' ↦
    ENNReal.ofReal (∏ k ∈ Finset.range m, M.β (η' k).1 (η' k).2.2 * M.R (η' k).1 (η' k).2.2)
  have hg1 : ∀ z', Measurable (g1 z') := fun z' ↦
    ENNReal.continuous_ofReal.measurable.comp ((M.measurable_β z').mul (M.measurable_Y z'))
  have hH : Measurable H := ENNReal.continuous_ofReal.measurable.comp
    (Finset.measurable_prod (Finset.range m) fun k _ ↦
      ((measurable_on_step M.measurable_β).comp (measurable_pi_apply k)).mul
        ((measurable_on_step M.measurable_R).comp (measurable_pi_apply k)))
  have hH_shift : ∀ ω',
      H (shift (ExogStep Z N E) ω') = ENNReal.ofReal (M.discountReturnProd 1 m ω') :=
    fun ω' ↦ by rw [M.discountReturnProd_eq_prod_shift 1 m ω']; simp [H]
  have hterm_eq : (fun ω ↦ ENNReal.ofReal (M.cumDiscount j ω * M.discountProc (j + 1) ω *
      M.incomeProc (j + 1) ω * M.discountReturnProd 1 m ((shift (ExogStep Z N E))^[j + 1] ω))) =
      fun ω ↦ ENNReal.ofReal (M.cumDiscount j ω) * (g1 (stateProc (j + 1) ω) (innovProc (j + 1) ω) *
        H (shift (ExogStep Z N E) ((shift (ExogStep Z N E))^[j + 1] ω))) := funext fun ω ↦ by
    have h1 := M.cumDiscount_nonneg j ω
    have h2 : 0 ≤ M.discountProc (j + 1) ω * M.incomeProc (j + 1) ω :=
      mul_nonneg (M.nonneg_β _ _) (M.nonneg_Y _ _)
    rw [mul_assoc (M.cumDiscount j ω) (M.discountProc (j + 1) ω) (M.incomeProc (j + 1) ω),
      mul_assoc (M.cumDiscount j ω), ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2,
      ← hH_shift ((shift (ExogStep Z N E))^[j + 1] ω)]; rfl
  have hinner : ∀ ω : TrajectorySpace Z N E,
      (∑ z' : Z, ENNReal.ofReal (subjectiveTransition M.P (beliefProc j ω) (stateProc j ω) z') *
        ((∫⁻ ε', g1 z' ε' ∂M.π) * ∫⁻ ω', H (shift (ExogStep Z N E) ω') ∂(M.pathLaw z'
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
            (beliefProc j ω) (stateProc j ω) z')))) ≤
      ENNReal.ofReal (C3 * Cmax) * ENNReal.ofReal (η ^ m) := fun ω ↦ by
    have hst := isStochasticMatrix_subjectiveTransition M.P M.stochastic_P (beliefProc j ω)
    have hsum_eq :
        (∑ z' : Z, ENNReal.ofReal (subjectiveTransition M.P (beliefProc j ω) (stateProc j ω) z')) *
          (ENNReal.ofReal C3 * (ENNReal.ofReal Cmax * ENNReal.ofReal (η ^ m))) =
        ENNReal.ofReal (C3 * Cmax) * ENNReal.ofReal (η ^ m) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z' _ ↦ hst.1 _ _, hst.2, ENNReal.ofReal_one, one_mul,
        ← mul_assoc, ← ENNReal.ofReal_mul hC3_nn]
    rw [← hsum_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun z' _ ↦
      mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ bot_le bot_le) bot_le
    · rw [← ofReal_integral_eq_lintegral_ofReal (hfin.integrable_βY z')
        (ae_of_all _ fun ε' ↦ mul_nonneg (M.nonneg_β z' ε') (M.nonneg_Y z' ε'))]
      exact hC3 z'
    · have hint_eq : ∫⁻ ω', H (shift (ExogStep Z N E) ω') ∂(M.pathLaw z'
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
            (beliefProc j ω) (stateProc j ω) z')) = ENNReal.ofReal (M.discountPower 1 m z'
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b)
            (beliefProc j ω) (stateProc j ω) z')) := by
        simp_rw [hH_shift]
        exact (M.integrable_discountReturnProd_and_succ_of_expected hfin 1 m).2 z' _
      rw [hint_eq, ← ENNReal.ofReal_mul hCmax_nn]; exact ENNReal.ofReal_le_ofReal (hCmax m z' _)
  rw [hterm_eq]
  exact M.lintegral_cumDiscount_mul_step_bound hfin z θ j hg1 hH
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hinner

private lemma lintegral_cumDiscount_mul_maxWealthPath_zero_geom_le
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump) :
    ∃ (A η : ℝ), 0 ≤ A ∧ 0 ≤ η ∧ η < 1 ∧
      ∀ (z : Z) (θ : StdSimplex ℝ (Fin N)) (t : ℕ),
        ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath 0 t ω) ∂(M.pathLaw z θ) ≤
          ENNReal.ofReal (A * (t : ℝ) * η ^ t) := by
  obtain ⟨Cmax, η, hCmax_pos, hη_nn, _, hpow⟩ :=
    M.exists_uniform_discountPower_geom_bound hfin hunif
  let f3 : Z → ℝ := fun z' ↦ ∫ ε', M.β z' ε' * M.Y z' ε' ∂M.π
  set C3 := max (Finset.univ.sup' Finset.univ_nonempty f3) 0
  have hC3_nn : 0 ≤ C3 := le_max_right _ _
  have hC3_le : ∀ z' : Z, ENNReal.ofReal (f3 z') ≤ ENNReal.ofReal C3 := fun z' ↦
    ENNReal.ofReal_le_ofReal ((Finset.le_sup' f3 (Finset.mem_univ z')).trans (le_max_left _ _))
  set η' : ℝ := (η + 1) / 2
  have hη'_pos : 0 < η' := by dsimp [η']; linarith
  have hpow' : ∀ α t z θ, M.discountPower α t z θ ≤ Cmax * η' ^ t := fun α t z θ ↦
    (hpow α t z θ).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hη_nn (by dsimp [η']; linarith) t) hCmax_pos.le)
  refine ⟨C3 * Cmax * Cmax / η', η', by positivity, hη'_pos.le, by dsimp [η']; linarith,
    fun z θ t ↦ ?_⟩
  calc ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath 0 t ω) ∂(M.pathLaw z θ)
      ≤ ∑ j ∈ Finset.range t, ENNReal.ofReal (C3 * Cmax) * ENNReal.ofReal (η' ^ (t - (j + 1))) *
          ENNReal.ofReal (M.discountPower 0 j z θ) :=
        M.lintegral_cumDiscount_mul_maxWealthPath_zero_le hfin z θ t hC3_le (hpow' 1)
          hC3_nn hCmax_pos.le
    _ ≤ ∑ _j ∈ Finset.range t, ENNReal.ofReal ((C3 * Cmax * Cmax / η') * η' ^ t) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < t := Finset.mem_range.mp hj
        rw [← ENNReal.ofReal_mul (mul_nonneg hC3_nn hCmax_pos.le), ← ENNReal.ofReal_mul
          (mul_nonneg (mul_nonneg hC3_nn hCmax_pos.le) (pow_nonneg hη'_pos.le _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_t : η' ^ (t - (j + 1)) * η' ^ j = η' ^ t / η' := by
          rw [← pow_add, show t - (j + 1) + j = t - 1 by omega]
          rcases t with _ | t
          · omega
          · rw [Nat.succ_sub_one, pow_succ, mul_div_cancel_right₀ _ hη'_pos.ne']
        calc C3 * Cmax * η' ^ (t - (j + 1)) * M.discountPower 0 j z θ
            ≤ C3 * Cmax * η' ^ (t - (j + 1)) * (Cmax * η' ^ j) := mul_le_mul_of_nonneg_left
              (hpow' 0 j z θ) (mul_nonneg (mul_nonneg hC3_nn hCmax_pos.le)
                (pow_nonneg hη'_pos.le _))
          _ = C3 * Cmax * Cmax * (η' ^ (t - (j + 1)) * η' ^ j) := by ring
          _ = (C3 * Cmax * Cmax / η') * η' ^ t := by rw [hpow_t]; ring
    _ = ENNReal.ofReal (C3 * Cmax * Cmax / η' * (t : ℝ) * η' ^ t) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma summable_const_mul_nat_mul_pow {A η : ℝ} (hη_nn : 0 ≤ η) (hη_lt : η < 1) :
    Summable (fun t : ℕ ↦ A * (t : ℝ) * η ^ t) := by
  have h1 : Summable (fun t : ℕ ↦ (t : ℝ) * η ^ t) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa [Real.norm_of_nonneg hη_nn] using hη_lt)
  simpa [mul_assoc] using h1.mul_left A

private lemma lintegral_cumDiscount_mul_maxWealthPath_eq_add
    (hfin : M.ExpectedMonotoneAssump) {w : ℝ} (hw : 0 ≤ w) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath w t ω) ∂(M.pathLaw z θ) =
      ENNReal.ofReal w * ENNReal.ofReal (M.discountPower 1 t z θ) +
        ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath 0 t ω) ∂(M.pathLaw z θ) := by
  have heq : (fun ω ↦ ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath w t ω)) =
      fun ω ↦ ENNReal.ofReal w * ENNReal.ofReal (M.discountReturnProd 1 t ω) +
        ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath 0 t ω) := funext fun ω ↦ by
    have hprod_eq : M.cumDiscount t ω * (w * ∏ i ∈ Finset.Icc 1 t, M.returnProc i ω) =
        w * M.discountReturnProd 1 t ω := by
      rw [discountReturnProd_def, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]; ring
    have hnn1 : 0 ≤ M.cumDiscount t ω * (w * ∏ i ∈ Finset.Icc 1 t, M.returnProc i ω) :=
      mul_nonneg (M.cumDiscount_nonneg t ω)
        (mul_nonneg hw (Finset.prod_nonneg fun _ _ ↦ M.nonneg_R _ _))
    have hnn2 : 0 ≤ M.cumDiscount t ω * M.maxWealthPath 0 t ω :=
      mul_nonneg (M.cumDiscount_nonneg t ω) (M.maxWealthPath_nonneg le_rfl t ω)
    rw [M.maxWealthPath_eq_add w t ω, mul_add, ENNReal.ofReal_add hnn1 hnn2, hprod_eq,
      ENNReal.ofReal_mul hw]
  have hm1 : Measurable (fun ω ↦ ENNReal.ofReal w * ENNReal.ofReal (M.discountReturnProd 1 t ω)) :=
    (ENNReal.continuous_ofReal.measurable.comp (M.measurable_discountReturnProd 1 t)).const_mul _
  rw [heq, lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (M.integrable_discountReturnProd_and_succ_of_expected hfin 1 t).2 z θ]

/-- **Lemma A.1 (part 1)** under `ExpectedMonotoneAssump`. -/
theorem integrable_cumDiscount_mul_maxWealthPath_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) {w : ℝ} (hw : 0 ≤ w) (z : Z) (θ : StdSimplex ℝ (Fin N))
    (t : ℕ) :
    Integrable (fun ω ↦ M.cumDiscount t ω * M.maxWealthPath w t ω) (M.pathLaw z θ) := by
  obtain ⟨_, _, _, _, _, hbound0⟩ :=
    M.lintegral_cumDiscount_mul_maxWealthPath_zero_geom_le hfin hunif
  refine ⟨((M.measurable_cumDiscount t).mul (M.measurable_maxWealthPath w t)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦
      mul_nonneg (M.cumDiscount_nonneg t ω) (M.maxWealthPath_nonneg hw t ω))).mpr ?_⟩
  rw [M.lintegral_cumDiscount_mul_maxWealthPath_eq_add hfin hw z θ t]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
    lt_of_le_of_lt (hbound0 z θ t) ENNReal.ofReal_lt_top⟩

/-- **Lemma A.1 (part 1)**: `cumDiscount t * maxWealthPath w t` is `pathLaw`-integrable. -/
theorem integrable_cumDiscount_mul_maxWealthPath (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) {w : ℝ} (hw : 0 ≤ w) (z : Z) (θ : StdSimplex ℝ (Fin N))
    (t : ℕ) : Integrable (fun ω ↦ M.cumDiscount t ω * M.maxWealthPath w t ω) (M.pathLaw z θ) :=
  M.integrable_cumDiscount_mul_maxWealthPath_of_expected
    hfin.toExpectedMonotoneAssump hunif hw z θ t

/-- **Lemma A.1 (part 2, `ℝ≥0∞`)** under `ExpectedMonotoneAssump`. -/
theorem lintegral_cumDiscount_mul_maxWealthPath_tsum_lt_top_of_expected
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump) {w : ℝ} (hw : 0 ≤ w)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    (∑' t : ℕ, ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath w t ω)
      ∂(M.pathLaw z θ)) < ⊤ := by
  obtain ⟨A, η, _, hη_nn, hη_lt, hbound0⟩ :=
    M.lintegral_cumDiscount_mul_maxWealthPath_zero_geom_le hfin hunif
  simp_rw [M.lintegral_cumDiscount_mul_maxWealthPath_eq_add hfin hw z θ, tsum_add,
    ENNReal.tsum_mul_left]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_, ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ M.discountPower_nonneg 1 t z θ)
      (M.summable_discountPower_of_expected hfin hunif 1 z θ)]; exact ENNReal.ofReal_lt_top
  · calc ∑' t : ℕ, ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath 0 t ω)
            ∂(M.pathLaw z θ)
        ≤ ∑' t : ℕ, ENNReal.ofReal (A * (t : ℝ) * η ^ t) := tsum_le_tsum fun t ↦ hbound0 z θ t
      _ = ENNReal.ofReal (∑' t : ℕ, A * (t : ℝ) * η ^ t) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun t ↦ by positivity)
            (summable_const_mul_nat_mul_pow hη_nn hη_lt)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Lemma A.1 (part 2, `ℝ≥0∞`)**: `∑' t, ∫⁻ ω, ENNReal.ofReal (β_t w̃_t) < ⊤`. -/
theorem lintegral_cumDiscount_mul_maxWealthPath_tsum_lt_top (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) {w : ℝ} (hw : 0 ≤ w) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    (∑' t : ℕ, ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath w t ω)
      ∂(M.pathLaw z θ)) < ⊤ :=
  M.lintegral_cumDiscount_mul_maxWealthPath_tsum_lt_top_of_expected
    hfin.toExpectedMonotoneAssump hunif hw z θ

/-- **Lemma A.1 (part 2, `ℝ`)** under `ExpectedMonotoneAssump`. -/
theorem summable_integral_cumDiscount_mul_maxWealthPath_of_expected
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump) {w : ℝ} (hw : 0 ≤ w)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Summable (fun t : ℕ ↦ ∫ ω, M.cumDiscount t ω * M.maxWealthPath w t ω ∂(M.pathLaw z θ)) := by
  refine (ENNReal.summable_toReal (M.lintegral_cumDiscount_mul_maxWealthPath_tsum_lt_top_of_expected
    hfin hunif hw z θ).ne).congr fun t ↦ ?_
  have hnn : 0 ≤ᵐ[M.pathLaw z θ] fun ω ↦ M.cumDiscount t ω * M.maxWealthPath w t ω :=
    ae_of_all _ fun ω ↦ mul_nonneg (M.cumDiscount_nonneg t ω) (M.maxWealthPath_nonneg hw t ω)
  rw [← ofReal_integral_eq_lintegral_ofReal
      (M.integrable_cumDiscount_mul_maxWealthPath_of_expected hfin hunif hw z θ t) hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- **Lemma A.1 (part 2, `ℝ`)**: `Summable (fun t ↦ ∫ ω, cumDiscount t ω * w̃_t)`. -/
theorem summable_integral_cumDiscount_mul_maxWealthPath (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) {w : ℝ} (hw : 0 ≤ w) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Summable (fun t : ℕ ↦ ∫ ω, M.cumDiscount t ω * M.maxWealthPath w t ω ∂(M.pathLaw z θ)) :=
  M.summable_integral_cumDiscount_mul_maxWealthPath_of_expected
    hfin.toExpectedMonotoneAssump hunif hw z θ

/-- **Lemma A.1 (part 3, `ℝ≥0∞`)** under `ExpectedMonotoneAssump`. -/
theorem tendsto_lintegral_cumDiscount_mul_maxWealthPath_of_expected
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump) {w : ℝ} (hw : 0 ≤ w)
    (z : Z) (θ : StdSimplex ℝ (Fin N)) : Tendsto (fun t : ℕ ↦ ∫⁻ ω,
      ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath w t ω) ∂(M.pathLaw z θ)) atTop (𝓝 0) :=
  ENNReal.tendsto_atTop_zero_of_tsum_ne_top
    (M.lintegral_cumDiscount_mul_maxWealthPath_tsum_lt_top_of_expected hfin hunif hw z θ).ne

/-- **Lemma A.1 (part 3, `ℝ≥0∞`)**: `∫⁻ ω, ENNReal.ofReal (cumDiscount t ω * w̃_t) → 0`. -/
theorem tendsto_lintegral_cumDiscount_mul_maxWealthPath (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) {w : ℝ} (hw : 0 ≤ w) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Tendsto (fun t : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω * M.maxWealthPath w t ω)
      ∂(M.pathLaw z θ)) atTop (𝓝 0) :=
  M.tendsto_lintegral_cumDiscount_mul_maxWealthPath_of_expected
    hfin.toExpectedMonotoneAssump hunif hw z θ

/-- **Lemma A.1 (part 3, `ℝ`)** under `ExpectedMonotoneAssump`. -/
theorem tendsto_integral_cumDiscount_mul_maxWealthPath_of_expected (hfin : M.ExpectedMonotoneAssump)
    (hunif : M.UniformSpectralAssump) {w : ℝ} (hw : 0 ≤ w) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Tendsto (fun t : ℕ ↦ ∫ ω, M.cumDiscount t ω * M.maxWealthPath w t ω ∂(M.pathLaw z θ))
      atTop (𝓝 0) :=
  (M.summable_integral_cumDiscount_mul_maxWealthPath_of_expected
    hfin hunif hw z θ).tendsto_atTop_zero

/-- **Lemma A.1 (part 3, `ℝ`)**: `∫ ω, cumDiscount t ω * w̃_t ∂(M.pathLaw z θ) → 0`. -/
theorem tendsto_integral_cumDiscount_mul_maxWealthPath (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) {w : ℝ} (hw : 0 ≤ w) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Tendsto (fun t : ℕ ↦ ∫ ω, M.cumDiscount t ω * M.maxWealthPath w t ω ∂(M.pathLaw z θ))
      atTop (𝓝 0) :=
  M.tendsto_integral_cumDiscount_mul_maxWealthPath_of_expected
    hfin.toExpectedMonotoneAssump hunif hw z θ

/-- Uniform marginal-utility income bound for `t ≥ 1` under `ExpectedMonotoneAssump`. -/
theorem lintegral_cumDiscount_mul_marginal_income_le_of_expected (hfin : M.ExpectedMonotoneAssump) :
    ∃ C₀ : ℝ≥0∞, C₀ < ⊤ ∧ ∀ (z : Z) (θ : StdSimplex ℝ (Fin N)) (t : ℕ), 1 ≤ t →
      ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω) * M.u.marginal (M.incomeProc t ω)
        ∂(M.pathLaw z θ) ≤ C₀ * ENNReal.ofReal (M.discountPower 0 (t - 1) z θ) := by
  let ψ : Z → ℝ≥0∞ := fun z' ↦ ∫⁻ ε', ENNReal.ofReal (M.β z' ε') * M.u.marginal (M.Y z' ε') ∂M.π
  let C₀ : ℝ≥0∞ := Finset.univ.sup' Finset.univ_nonempty ψ
  have hC₀_lt : C₀ < ⊤ := by
    rw [Finset.sup'_lt_iff]; exact fun z' _ ↦ hfin.lintegral_β_marginalY_lt_top z'
  refine ⟨C₀, hC₀_lt, fun z θ t ht ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨j, rfl⟩
  rw [Nat.succ_sub_one]
  let g1 : Z → E → ℝ≥0∞ := fun z' ε' ↦ ENNReal.ofReal (M.β z' ε') * M.u.marginal (M.Y z' ε')
  let H : TrajectorySpace Z N E → ℝ≥0∞ := fun _ ↦ 1
  have hrew : (fun ω ↦ ENNReal.ofReal (M.cumDiscount j.succ ω) *
      M.u.marginal (M.incomeProc j.succ ω)) = fun ω ↦ ENNReal.ofReal (M.cumDiscount j ω) *
      (g1 (stateProc (j + 1) ω) (innovProc (j + 1) ω) *
        H (shift (ExogStep Z N E) ((shift (ExogStep Z N E))^[j + 1] ω))) := funext fun ω ↦ by
    rw [Nat.succ_eq_add_one, M.cumDiscount_succ j ω, ENNReal.ofReal_mul (M.cumDiscount_nonneg j ω)]
    simp only [g1, H, mul_one, discountProc_apply, incomeProc_apply]; ring
  rw [hrew]
  refine M.lintegral_cumDiscount_mul_step_bound hfin z θ j
    (fun z' ↦ (ENNReal.continuous_ofReal.measurable.comp (M.measurable_β z')).mul
      (M.u.marginal_antitone.measurable.comp (M.measurable_Y z'))) measurable_const hC₀_lt.ne
    fun ω ↦ ?_
  have hst := isStochasticMatrix_subjectiveTransition M.P M.stochastic_P (beliefProc j ω)
  have hprob : ∀ z' θ', ∫⁻ _ : TrajectorySpace Z N E, (1 : ℝ≥0∞) ∂(M.pathLaw z' θ') = 1 :=
    fun z' θ' ↦ by let _ := M.instIsProbabilityMeasurePathLaw z' θ'; simp
  calc ∑ z' : Z, ENNReal.ofReal (subjectiveTransition M.P (beliefProc j ω) (stateProc j ω) z') *
          ((∫⁻ ε', g1 z' ε' ∂M.π) * ∫⁻ ω', H (shift (ExogStep Z N E) ω') ∂(M.pathLaw z' _))
      = ∑ z' : Z, ENNReal.ofReal
          (subjectiveTransition M.P (beliefProc j ω) (stateProc j ω) z') * ψ z' :=
        Finset.sum_congr rfl fun z' _ ↦ by dsimp only [H, ψ, g1]; rw [hprob, mul_one]
    _ ≤ ∑ z' : Z, ENNReal.ofReal
          (subjectiveTransition M.P (beliefProc j ω) (stateProc j ω) z') * C₀ :=
        Finset.sum_le_sum fun z' _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' ψ (Finset.mem_univ z')) bot_le
    _ = C₀ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun z' _ ↦ hst.1 _ _, hst.2,
          ENNReal.ofReal_one, one_mul]

/-- Uniform marginal-utility income bound for `t ≥ 1`. -/
theorem lintegral_cumDiscount_mul_marginal_income_le (hfin : M.FiniteExpectationAssump) :
    ∃ C₀ : ℝ≥0∞, C₀ < ⊤ ∧ ∀ (z : Z) (θ : StdSimplex ℝ (Fin N)) (t : ℕ), 1 ≤ t →
      ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω) * M.u.marginal (M.incomeProc t ω)
        ∂(M.pathLaw z θ) ≤ C₀ * ENNReal.ofReal (M.discountPower 0 (t - 1) z θ) :=
  M.lintegral_cumDiscount_mul_marginal_income_le_of_expected hfin.toExpectedMonotoneAssump

/-- Convergence to `0` of `∫⁻ β_t u'_+(Y_t)` under `ExpectedMonotoneAssump`. -/
theorem tendsto_lintegral_cumDiscount_mul_marginal_income_of_expected
    (hfin : M.ExpectedMonotoneAssump) (hunif : M.UniformSpectralAssump) (z : Z)
    (θ : StdSimplex ℝ (Fin N)) : Tendsto (fun t : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω) *
      M.u.marginal (M.incomeProc t ω) ∂(M.pathLaw z θ)) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀_lt, hle⟩ := M.lintegral_cumDiscount_mul_marginal_income_le_of_expected hfin
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have ht1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (M.tendsto_discountPower_zero_of_expected hfin hunif 0 z θ)
  rw [ENNReal.ofReal_zero] at ht1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [mul_zero] using ENNReal.Tendsto.const_mul ht1 (Or.inr hC₀_lt.ne)) (fun _ ↦ bot_le)
    fun t ↦ by simpa [Nat.add_sub_cancel] using hle z θ (t + 1) (Nat.le_add_left 1 t)

/-- Convergence to `0` of expected discounted marginal utility of income `∫⁻ β_t u'_+(Y_t)`. -/
theorem tendsto_lintegral_cumDiscount_mul_marginal_income (hfin : M.FiniteExpectationAssump)
    (hunif : M.UniformSpectralAssump) (z : Z) (θ : StdSimplex ℝ (Fin N)) :
    Tendsto (fun t : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (M.cumDiscount t ω) *
      M.u.marginal (M.incomeProc t ω) ∂(M.pathLaw z θ)) atTop (𝓝 0) :=
  M.tendsto_lintegral_cumDiscount_mul_marginal_income_of_expected
    hfin.toExpectedMonotoneAssump hunif z θ
end MaximalWealthPath
end SavingsModel
end Papers.arxiv_2603_08663
end
