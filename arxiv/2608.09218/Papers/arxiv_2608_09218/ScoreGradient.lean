module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Lillo, Giulia Livieri, Gianluca
   Palmari, "Online Learning of Scale Parameters in Score-Driven Filters", arXiv:2608.09218
   (v4), https://arxiv.org/abs/2608.09218. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2608_09218.ConditionalGain
public import Papers.arxiv_2608_09218.LinkSpecializations
public import Papers.arxiv_2608_09218.ScorePullback
public import Papers.arxiv_2608_09218.ScoreCondDiff

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Gradient

/-!
# Conditional Gain-Gradient Identities

Formalization of Section 3.1 and Appendix A.2 of Fabrizio Lillo, Giulia Livieri, and Gianluca
Palmari, *"Online Learning of Scale Parameters in Score-Driven Filters"* (`arXiv:2608.09218v4`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `hasGradientAt_condLossVersion`, `hasGradientAt_condLossVersion_score`,
  `gradient_condLossVersion_ae_eq_condExp`, `exists_continuous_condGradVersion`.
- `hasGradientAt_condLossVersion_randomGain`, `gradient_condLossVersion_randomGain_ae_eq_condExp`,
  `gradient_condLossVersion_locBox_ae_eq_condExp`,
  `gradient_condKernelLoss_randomGain_ae_eq_condExp`.
- `preScoreLossVersion`, `preScoreGradVersion`, `preScoreLossVersion_ae_eq_preScoreLoss`.
- `hasGradientAt_preScoreLossVersion`, `gradient_preScoreLossVersion_ae_eq_condExp`,
  `exists_continuous_preScoreGradVersion`, `hasGradientAt_preScoreLossVersion_randomGain`,
  `gradient_preScoreLossVersion_randomGain_ae_eq_condExp`,
  `gradient_preScoreLossVersion_locBox_ae_eq_condExp`.

## Source correspondence

- Section 3.1 (`prop::proposition_1`, `eq::nabla_gradient`, `eq::nabla_gradient_2`,
  `cor::corollary_1`, `eq::decision_time_gradient`, `eq::decision_time_gradient_policy`) and
  Appendix A.2 (`app::proof_proposition_1`, `app::proof_predictable_gradient`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_09218

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace

noncomputable section

section DominatedDiffCore

private lemma hasGradientAt_integral_of_dominated {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒴] (μ : Measure Ω) {m k : ℕ}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU_open : IsOpen U)
    {α : EuclideanSpace ℝ (Fin k)} (hαU : α ∈ U)
    (hdiff : ∀ᵐ ω ∂μ, DifferentiableOn ℝ (realizedLoss p (yNext ω) (b ω) (H ω)) U)
    {M : Ω → ℝ} (hM_int : Integrable M μ)
    (hM_bd : ∀ᵐ ω ∂μ, ∀ u ∈ U, ‖gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u‖ ≤ M ω)
    (hL_int : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) α) μ) :
    HasGradientAt (fun u ↦ ∫ ω, realizedLoss p (yNext ω) (b ω) (H ω) u ∂μ)
      (∫ ω, gradient (realizedLoss p (yNext ω) (b ω) (H ω)) α ∂μ) α := by
  let F : EuclideanSpace ℝ (Fin k) → Ω → ℝ := fun u ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) u
  let F' : EuclideanSpace ℝ (Fin k) → Ω → StrongDual ℝ (EuclideanSpace ℝ (Fin k)) :=
    fun u ω ↦ InnerProductSpace.toDual ℝ _ (gradient (realizedLoss p (yNext ω) (b ω) (H ω)) u)
  have hF_meas : ∀ᶠ u in 𝓝 α, AEStronglyMeasurable (F u) μ := Eventually.of_forall fun u ↦
    (measurable_realizedLoss_fixed hp hyNext hb hH u).aestronglyMeasurable
  have hdiff_at : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun u ↦ F u ω) α :=
    hdiff.mono fun ω hw ↦ hw.differentiableAt (hU_open.mem_nhds hαU)
  have hF'_meas : AEStronglyMeasurable (F' α) μ :=
    (InnerProductSpace.toDual ℝ _).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_gradient_of_ae_differentiableAt
        (fun u ↦ measurable_realizedLoss_fixed hp hyNext hb hH u) hdiff_at)
  have hF'_bd : ∀ᵐ ω ∂μ, ∀ u ∈ U, ‖F' u ω‖ ≤ M ω :=
    hM_bd.mono fun ω hw u hu ↦ by rw [LinearIsometryEquiv.norm_map]; exact hw u hu
  have hF_diff : ∀ᵐ ω ∂μ, ∀ u ∈ U, HasFDerivAt (F · ω) (F' u ω) u :=
    hdiff.mono fun ω hw u hu ↦ (hw.differentiableAt (hU_open.mem_nhds hu)).hasGradientAt.hasFDerivAt
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (hU_open.mem_nhds hαU)
    hF_meas hL_int hF'_meas hF'_bd hM_int hF_diff
  let dualInv : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin k))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomm : dualInv (∫ ω, F' α ω ∂μ) =
      ∫ ω, gradient (realizedLoss p (yNext ω) (b ω) (H ω)) α ∂μ := by
    have hF'_int : Integrable (F' α) μ := hM_int.mono' hF'_meas (hF'_bd.mono fun _ hw ↦ hw α hαU)
    rw [← dualInv.integral_comp_comm hF'_int]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      (InnerProductSpace.toDual ℝ _).symm_apply_apply _)
  rw [← hcomm]; exact hfd.hasGradientAt

private lemma hasGradientAt_condKernelObj_of_localCondDiff {Ω 𝒴 : Type*}
    {mσ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒴]
    (ℱ : Filtration ℤ mΩ) (hmσ : mσ ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H) (hloc : LocalCondDiff mσ ℱ P p yNext b H 𝒜 t α) :
    ∀ᵐ ω ∂P, HasGradientAt (condKernelObj mσ P p yNext b H ω)
      (∫ ω', gradient (realizedLoss p (yNext ω') (b ω') (H ω')) α ∂(condExpKernel P mσ ω)) α := by
  obtain ⟨_, U, hU_open, hαU, _, hdiff, ⟨M, _, _, hM_int, hM_bd⟩, hL_int⟩ := hloc
  filter_upwards [ae_ae_condExpKernel_of_ae hmσ P hdiff, hM_int,
    ae_ae_condExpKernel_of_ae hmσ P hM_bd, hL_int] with ω hdω hMi hMb hLi
  exact hasGradientAt_integral_of_dominated (condExpKernel P mσ ω) hp hyNext hb hH
    hU_open hαU hdω hMi hMb hLi

private lemma condKernelObj_uniform_grad {Ω 𝒴 : Type*} {mσ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒴]
    (ℱ : Filtration ℤ mΩ) (hmσ : mσ ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsAdmissibleGainSet 𝒜) {t : ℤ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H) (hunif : UniformCondDiff mσ ℱ P p yNext b H 𝒜 t) :
    ∃ Γ : Ω → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k),
      @Measurable (Ω × EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))
        (mσ.prod inferInstance) _ (Function.uncurry Γ) ∧
      (∀ ω, ContinuousOn (Γ ω) (interior 𝒜)) ∧
      (∀ᵐ ω ∂P, ∀ u ∈ interior 𝒜,
        HasGradientAt (condKernelObj mσ P p yNext b H ω) (Γ ω u) u ∧
        gradient (condKernelObj mσ P p yNext b H ω) u = Γ ω u ∧
        Γ ω u = ∫ ω', gradient (realizedLoss p (yNext ω') (b ω') (H ω')) u
          ∂(condExpKernel P mσ ω)) := by
  classical
  obtain ⟨hK, Gtilde, hGt_meas, hGt_cont, hGt_eq⟩ := hunif
  have hKn : ∀ n : ℕ, _ := fun n ↦ hK (gainExhaustion 𝒜 h𝒜 (n + 1))
    (nonempty_gainExhaustion 𝒜 h𝒜 _) (isCompact_gainExhaustion 𝒜 h𝒜 _)
    (convex_gainExhaustion 𝒜 h𝒜 _) (gainExhaustion_subset_interior 𝒜 h𝒜 _)
  choose V hV_open h𝒦V hdiff_K using fun n ↦ (hKn n).1
  choose M hM_nn hM_meas hM_int hM_bd using fun n ↦ (hKn n).2.1
  choose u₀ hu₀ hL₀ using fun n ↦ (hKn n).2.2
  have hbad_null : ∀ n : ℕ, ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧
      ∀ ω' ∉ N, DifferentiableOn ℝ (realizedLoss p (yNext ω') (b ω') (H ω')) (V n) ∧
        ContinuousOn (Gtilde ω') (interior 𝒜) ∧
        (∀ u ∈ interior 𝒜, Gtilde ω' u = gradient (realizedLoss p (yNext ω') (b ω') (H ω')) u) ∧
        (∀ u ∈ gainExhaustion 𝒜 h𝒜 (n + 1),
          ‖gradient (realizedLoss p (yNext ω') (b ω') (H ω')) u‖ ≤ M n ω') := fun n ↦ by
    obtain ⟨N, hSN, hNm, hPN⟩ :=
      exists_measurable_superset_of_null ((hdiff_K n).and (hGt_cont.and (hGt_eq.and (hM_bd n))))
    exact ⟨N, hNm, hPN, fun ω' hω' ↦ by by_contra hcon; exact hω' (hSN hcon)⟩
  choose N hN_meas hN_null hN_good using hbad_null
  let A_n : ℕ → Set Ω := fun n ↦
    {ω | condExpKernel P mσ ω (N n) = 0} ∩
    {ω | ∫⁻ ω', ‖M n ω'‖ₑ ∂(condExpKernel P mσ ω) < ⊤} ∩
    {ω | ∫⁻ ω', ‖realizedLoss p (yNext ω') (b ω') (H ω') (u₀ n)‖ₑ
      ∂(condExpKernel P mσ ω) < ⊤}
  have hA_n_meas : ∀ n : ℕ, MeasurableSet[mσ] (A_n n) := fun n ↦ by
    have hm1 : MeasurableSet[mσ] {ω | condExpKernel P mσ ω (N n) = 0} :=
      measurableSet_eq.preimage ((condExpKernel P mσ).measurable_coe (hN_meas n))
    have hm2 : MeasurableSet[mσ] {ω | ∫⁻ ω', ‖M n ω'‖ₑ ∂(condExpKernel P mσ ω) < ⊤} :=
      measurableSet_lt ((Measure.measurable_lintegral ((hM_meas n).mono (ℱ.le (t + 1))
        le_rfl).eNorm).comp (condExpKernel P mσ).measurable) measurable_const
    have hm3 : MeasurableSet[mσ]
        {ω | ∫⁻ ω', ‖realizedLoss p (yNext ω') (b ω') (H ω') (u₀ n)‖ₑ
          ∂(condExpKernel P mσ ω) < ⊤} :=
      measurableSet_lt ((Measure.measurable_lintegral
        (measurable_realizedLoss_fixed hp hyNext hb hH (u₀ n)).eNorm).comp
        (condExpKernel P mσ).measurable) measurable_const
    exact (hm1.inter hm2).inter hm3
  have hA_n_ae : ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ A_n n := fun n ↦ by
    have hnot : ∀ᵐ ω' ∂P, ω' ∉ N n := by
      rw [ae_iff, show {a | ¬a ∉ N n} = N n from Set.ext fun _ ↦ not_not]
      exact hN_null n
    have hN_ae : ∀ᵐ ω ∂P, condExpKernel P mσ ω (N n) = 0 :=
      (ae_ae_condExpKernel_of_ae hmσ P hnot).mono fun ω hω ↦ by
        rw [ae_iff, show {a | ¬a ∉ N n} = N n from Set.ext fun _ ↦ not_not] at hω
        exact hω
    filter_upwards [hN_ae, (hM_int n).mono fun _ hω ↦ hω.hasFiniteIntegral,
      (hL₀ n).mono fun _ hω ↦ hω.hasFiniteIntegral] with ω h1 h2 h3
    exact ⟨⟨h1, h2⟩, h3⟩
  let A : Set Ω := ⋂ n : ℕ, A_n n
  have hA_meas : MeasurableSet[mσ] A := MeasurableSet.iInter hA_n_meas
  let Γ : Ω → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun ω u ↦
    if ω ∈ A ∧ u ∈ interior 𝒜 then ∫ ω', Gtilde ω' u ∂(condExpKernel P mσ ω) else 0
  have hgood_on_A : ∀ ω ∈ A, ∀ n : ℕ,
      (∀ᵐ ω' ∂(condExpKernel P mσ ω),
        DifferentiableOn ℝ (realizedLoss p (yNext ω') (b ω') (H ω')) (V n) ∧
        ContinuousOn (Gtilde ω') (interior 𝒜) ∧
        (∀ u ∈ interior 𝒜, Gtilde ω' u = gradient (realizedLoss p (yNext ω') (b ω') (H ω')) u) ∧
        (∀ u ∈ gainExhaustion 𝒜 h𝒜 (n + 1),
          ‖gradient (realizedLoss p (yNext ω') (b ω') (H ω')) u‖ ≤ M n ω')) ∧
      Integrable (M n) (condExpKernel P mσ ω) ∧
      Integrable (fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') (u₀ n))
        (condExpKernel P mσ ω) := fun ω hω n ↦ by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_iInter.mp hω n
    have hnot : ∀ᵐ ω' ∂(condExpKernel P mσ ω), ω' ∉ N n := by
      rw [ae_iff, show {a | ¬a ∉ N n} = N n from Set.ext fun _ ↦ not_not]
      exact h1
    exact ⟨hnot.mono fun ω' hω' ↦ hN_good n ω' hω',
      ⟨((hM_meas n).mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable, h2⟩,
      ⟨(measurable_realizedLoss_fixed hp hyNext hb hH (u₀ n)).aestronglyMeasurable, h3⟩⟩
  have hΓ_cont : ∀ ω, ContinuousOn (Γ ω) (interior 𝒜) := fun ω ↦ by
    by_cases hω : ω ∈ A
    · have hcont_cov : ∀ n : ℕ,
          ContinuousOn (fun u ↦ ∫ ω', Gtilde ω' u ∂(condExpKernel P mσ ω))
            (interior (gainExhaustion 𝒜 h𝒜 (n + 1))) := fun n ↦ by
        obtain ⟨hsub, hMi, _⟩ := hgood_on_A ω hω n
        refine continuousOn_of_dominated (fun u _ ↦ ?_) (fun u hu ↦ ?_) hMi
          (hsub.mono fun _ hw ↦
            hw.2.1.mono (interior_subset.trans (gainExhaustion_subset_interior 𝒜 h𝒜 (n + 1))))
        · exact (hGt_meas.comp
            (measurable_id.prodMk measurable_const)).stronglyMeasurable.aestronglyMeasurable
        · filter_upwards [hsub] with ω' hw
          rw [hw.2.2.1 u (gainExhaustion_subset_interior 𝒜 h𝒜 (n + 1) (interior_subset hu))]
          exact hw.2.2.2 u (interior_subset hu)
      have hcov_open : ContinuousOn (fun u ↦ ∫ ω', Gtilde ω' u ∂(condExpKernel P mσ ω))
          (interior 𝒜) := fun u hu ↦ by
        obtain ⟨n, hn⟩ := mem_iUnion.mp ((iUnion_interior_gainExhaustion 𝒜 h𝒜).symm ▸ hu)
        have hn1 := gainExhaustion_subset_interior_succ 𝒜 h𝒜 n (interior_subset hn)
        exact ((hcont_cov n u hn1).continuousAt (isOpen_interior.mem_nhds hn1)).continuousWithinAt
      exact hcov_open.congr fun u hu ↦ by
        dsimp only [Γ]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hω, hu⟩).elim]
    · exact continuousOn_const.congr fun u _ ↦ by
        dsimp only [Γ]; rw [ite_eq_right_iff.mpr fun h ↦ (hω h.1).elim]
  have hΓ_meas : @Measurable (Ω × EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))
      (mσ.prod inferInstance) _ (Function.uncurry Γ) := by
    let Γ_sub : ↥(interior 𝒜) → Ω → EuclideanSpace ℝ (Fin k) := fun u ω ↦ Γ ω u.1
    have hΓ_sub_meas : ∀ u : ↥(interior 𝒜), Measurable[mσ] (Γ_sub u) := fun u ↦ by
      have hm_int : Measurable[mσ] (fun ω ↦ ∫ ω', Gtilde ω' u.1 ∂(condExpKernel P mσ ω)) :=
        ((hGt_meas.comp (measurable_id.prodMk measurable_const)
          ).stronglyMeasurable.integral_condExpKernel).measurable
      have hfun : Γ_sub u = A.indicator (fun ω ↦ ∫ ω', Gtilde ω' u.1 ∂(condExpKernel P mσ ω)) :=
        funext fun ω ↦ by
          by_cases hω : ω ∈ A
          · simp only [Γ_sub, Γ, Set.indicator_of_mem hω]; split_ifs with h
            · rfl
            · exact (h ⟨hω, u.2⟩).elim
          · simp only [Γ_sub, Γ, Set.indicator_of_notMem hω]; split_ifs with h
            · exact (hω h.1).elim
            · rfl
      rw [hfun]; exact hm_int.indicator hA_meas
    have h_unc_sub : @Measurable (↥(interior 𝒜) × Ω) (EuclideanSpace ℝ (Fin k))
        ((inferInstance : MeasurableSpace ↥(interior 𝒜)).prod mσ) _
        (Function.uncurry Γ_sub) :=
      measurable_uncurry_of_continuous_of_measurable (m := mσ)
        (fun ω ↦ continuousOn_iff_continuous_domRestrict.mp (hΓ_cont ω)) hΓ_sub_meas
    have h_swap : @Measurable (Ω × ↥(interior 𝒜)) (EuclideanSpace ℝ (Fin k))
        (mσ.prod (inferInstance : MeasurableSpace ↥(interior 𝒜))) _
        (fun p ↦ Γ p.1 p.2.1) :=
      h_unc_sub.comp (@measurable_swap Ω ↥(interior 𝒜) mσ inferInstance)
    let emb : Ω × ↥(interior 𝒜) → Ω × EuclideanSpace ℝ (Fin k) := Prod.map id Subtype.val
    have hemb : @MeasurableEmbedding (Ω × ↥(interior 𝒜)) (Ω × EuclideanSpace ℝ (Fin k))
        (mσ.prod (inferInstance : MeasurableSpace ↥(interior 𝒜)))
        (mσ.prod inferInstance) emb :=
      (@MeasurableEmbedding.id Ω mσ).prodMap
        (MeasurableEmbedding.subtype_coe isOpen_interior.measurableSet)
    intro s hs
    have hpre : Function.uncurry Γ ⁻¹' s =
        (emb '' ((fun p : Ω × ↥(interior 𝒜) ↦ Γ p.1 p.2.1) ⁻¹' s)) ∪
          (if (0 : EuclideanSpace ℝ (Fin k)) ∈ s then Set.univ ×ˢ (interior 𝒜)ᶜ else ∅) := by
      ext ⟨ω, u⟩
      by_cases hu : u ∈ interior 𝒜
      · simp only [mem_preimage, Function.uncurry_apply_pair, mem_union, mem_image, Prod.exists,
          emb, Prod.map_apply, id_eq]
        constructor
        · intro hsu; exact Or.inl ⟨ω, ⟨u, hu⟩, hsu, rfl⟩
        · rintro (⟨ω', ⟨u', hu'⟩, hsu', hpair⟩ | hif)
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair; exact hsu'
          · split_ifs at hif with h0
            · exact (hif.2 hu).elim
            · exact hif.elim
      · by_cases h0s : (0 : EuclideanSpace ℝ (Fin k)) ∈ s <;>
          simp [Γ, hu, h0s, emb, Prod.ext_iff]
    have h1 : @MeasurableSet _ (mσ.prod inferInstance)
        (emb '' ((fun p : Ω × ↥(interior 𝒜) ↦ Γ p.1 p.2.1) ⁻¹' s)) :=
      (@MeasurableEmbedding.measurableSet_image _ _ _
        (mσ.prod (inferInstance : MeasurableSpace ↥(interior 𝒜)))
        (mσ.prod inferInstance) emb hemb).mpr (h_swap hs)
    have h2 : @MeasurableSet _ (mσ.prod inferInstance)
        (if (0 : EuclideanSpace ℝ (Fin k)) ∈ s then Set.univ ×ˢ (interior 𝒜)ᶜ else ∅) := by
      split_ifs
      · exact @MeasurableSet.prod Ω (EuclideanSpace ℝ (Fin k)) mσ _ Set.univ (interior 𝒜)ᶜ
          (@MeasurableSet.univ Ω mσ) isOpen_interior.measurableSet.compl
      · exact @MeasurableSet.empty _ (mσ.prod inferInstance)
    rw [hpre]
    exact @MeasurableSet.union _ (mσ.prod inferInstance) _ _ h1 h2
  refine ⟨Γ, hΓ_meas, hΓ_cont, ?_⟩
  filter_upwards [ae_all_iff.mpr hA_n_ae] with ω hω u hu
  have hu_mem : u ∈ ⋃ n : ℕ, interior (gainExhaustion 𝒜 h𝒜 n) := by
    rw [iUnion_interior_gainExhaustion 𝒜 h𝒜]; exact hu
  obtain ⟨n, hn⟩ := mem_iUnion.mp hu_mem
  have hn1 := gainExhaustion_subset_interior_succ 𝒜 h𝒜 n (interior_subset hn)
  obtain ⟨hsub, hMi, hLi₀⟩ := hgood_on_A ω (mem_iInter.mpr hω) n
  have hL_all := integrable_realizedLoss_of_convex_bound_measure (condExpKernel P mσ ω) hp hyNext
    hb hH (convex_gainExhaustion 𝒜 h𝒜 (n + 1)) (hV_open n) (h𝒦V n)
    (hsub.mono fun _ hw ↦ hw.1) hMi (hsub.mono fun _ hw ↦ hw.2.2.2) (hu₀ n) hLi₀
  have hgrad := hasGradientAt_integral_of_dominated (condExpKernel P mσ ω) hp hyNext hb hH
    ((hV_open n).inter isOpen_interior) ⟨h𝒦V n (interior_subset hn1), hn1⟩
    (hsub.mono fun _ hw ↦ hw.1.mono inter_subset_left) hMi
    (hsub.mono fun _ hw v hv ↦ hw.2.2.2 v (interior_subset hv.2)) (hL_all u (interior_subset hn1))
  have heq_int : ∫ ω', gradient (realizedLoss p (yNext ω') (b ω') (H ω')) u
      ∂(condExpKernel P mσ ω) = Γ ω u := by
    have hΓeq : Γ ω u = ∫ ω', Gtilde ω' u ∂(condExpKernel P mσ ω) := by
      dsimp only [Γ]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨mem_iInter.mpr hω, hu⟩).elim
    rw [hΓeq]; exact (integral_congr_ae (hsub.mono fun ω' hw ↦ hw.2.2.1 u hu)).symm
  rw [heq_int] at hgrad; exact ⟨hgrad, hgrad.gradient, heq_int.symm⟩

private lemma gradient_condKernelObj_randomGain_ae_eq_condExp {Ω 𝒴 : Type*}
    {mσ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒴]
    (ℱ : Filtration ℤ mΩ) (hmσ : mσ ≤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
    {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsAdmissibleGainSet 𝒜) {t : ℤ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H) (hunif : UniformCondDiff mσ ℱ P p yNext b H 𝒜 t)
    {𝒦 : Set (EuclideanSpace ℝ (Fin k))} (h𝒦_sub : 𝒦 ⊆ interior 𝒜)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα_meas : Measurable[mσ] α)
    (hα_mem : ∀ᵐ ω ∂P, α ω ∈ 𝒦)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) (α ω)))
    {M : Ω → ℝ} (hM_int : Integrable M P)
    (hM_bd : ∀ᵐ ω ∂P, ‖realizedGainGrad p (yNext ω) (b ω) (H ω) (α ω)‖ ≤ M ω) :
    (fun ω ↦ gradient (condKernelObj mσ P p yNext b H ω) (α ω)) =ᵐ[P]
      P[fun ω' ↦ realizedGainGrad p (yNext ω') (b ω') (H ω') (α ω') | mσ] := by
  obtain ⟨_, _, _, hΓ_ae⟩ := condKernelObj_uniform_grad ℱ hmσ P h𝒜 hp hyNext hb hH hunif
  have hG_aesm : AEStronglyMeasurable
      (fun ω ↦ realizedGainGrad p (yNext ω) (b ω) (H ω) (α ω)) P := by
    obtain ⟨_, Gtilde, hGt_meas, _, hGt_eq⟩ := hunif
    refine ((hGt_meas.comp (measurable_id.prodMk
      (hα_meas.mono hmσ le_rfl))).stronglyMeasurable.aestronglyMeasurable).congr ?_
    filter_upwards [hGt_eq, hα_mem, hscore] with ω hGω hαω hsω
    dsimp only [Function.comp_def, Function.uncurry_apply_pair, id_eq]
    rw [hGω (α ω) (h𝒦_sub hαω), gradient_realizedLoss_eq hsω]
  have hG_int : Integrable (fun ω ↦ realizedGainGrad p (yNext ω) (b ω) (H ω) (α ω)) P :=
    hM_int.mono' hG_aesm hM_bd
  refine EventuallyEq.trans ?_ (condExp_ae_eq_integral_condExpKernel hmσ hG_int).symm
  filter_upwards [hΓ_ae, hα_mem, ae_ae_eq_self_condExpKernel hmσ P hα_meas,
    ae_ae_condExpKernel_of_ae hmσ P hscore] with ω hω hαω hαk hsw
  obtain ⟨_, hge, hgi⟩ := hω (α ω) (h𝒦_sub hαω)
  rw [hge, hgi]; refine integral_congr_ae ?_
  filter_upwards [hαk, hsw] with ω' hα' hs'; rw [← hα', gradient_realizedLoss_eq hs', hα']

end DominatedDiffCore

section PostScoreGradient

variable {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
  {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
  {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}

/-- Under local dominated conditional differentiation `LocalCondDiff (ℱ t)` at `α`, the
post-observation conditional loss `condLossVersion` is almost surely differentiable at `α` with
gradient given by the `condExpKernel` integral of the pathwise gradient of `realizedLoss`. -/
theorem hasGradientAt_condLossVersion [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H)
    (hloc : LocalCondDiff (ℱ t) ℱ P p yNext b H 𝒜 t α) :
    ∀ᵐ ω ∂P, HasGradientAt (condLossVersion ℱ P p yNext b H t ω)
      (∫ ω', gradient (realizedLoss p (yNext ω') (b ω) (H ω)) α
        ∂(condExpKernel P (ℱ t) ω)) α := by
  have h1 := hasGradientAt_condKernelObj_of_localCondDiff ℱ (ℱ.le t) P hp hyNext
    (hb.mono (ℱ.le t) le_rfl) (hH.mono (ℱ.le t) le_rfl) hloc
  filter_upwards [h1, condLossVersion_ae_eq_condKernelObj ℱ P p yNext t hb hH,
    ae_ae_eq_self_condExpKernel (ℱ.le t) P hb,
    ae_ae_eq_self_condExpKernel_matrix (ℱ.le t) P hH] with ω hgrad hJeq hbw hHw
  have heq_f : condLossVersion ℱ P p yNext b H t ω =
      condKernelObj (ℱ t) P p yNext b H ω := funext hJeq
  have heq_g : (∫ ω', gradient (realizedLoss p (yNext ω') (b ω) (H ω)) α
        ∂(condExpKernel P (ℱ t) ω)) =
      ∫ ω', gradient (realizedLoss p (yNext ω') (b ω') (H ω')) α
        ∂(condExpKernel P (ℱ t) ω) :=
    integral_congr_ae (by filter_upwards [hbw, hHw] with ω' hb' hH'; rw [hb', hH'])
  rwa [heq_f, heq_g]

/-- Under `LocalCondDiff (ℱ t)` and almost-sure log-density differentiability at
`hatLambda (b ω) (H ω) α`, `condLossVersion` almost surely has gradient `condGradVersion` at `α`. -/
theorem hasGradientAt_condLossVersion_score [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H)
    (hloc : LocalCondDiff (ℱ t) ℱ P p yNext b H 𝒜 t α)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) α)) :
    ∀ᵐ ω ∂P, HasGradientAt (condLossVersion ℱ P p yNext b H t ω)
      (condGradVersion ℱ P p yNext b H t ω α) α := by
  filter_upwards [hasGradientAt_condLossVersion ℱ P hp hyNext hb hH hloc,
    ae_ae_eq_self_condExpKernel (ℱ.le t) P hb,
    ae_ae_eq_self_condExpKernel_matrix (ℱ.le t) P hH,
    ae_ae_condExpKernel_of_ae (ℱ.le t) P hscore] with ω hgrad hbw hHw hsw
  have heq : (∫ ω', gradient (realizedLoss p (yNext ω') (b ω) (H ω)) α
        ∂(condExpKernel P (ℱ t) ω)) = condGradVersion ℱ P p yNext b H t ω α := by
    rw [condGradVersion_def]
    refine integral_congr_ae ?_
    filter_upwards [hbw, hHw, hsw] with ω' hb' hH' hs'
    rw [← hb', ← hH', gradient_realizedLoss_eq hs', hb', hH']
  rwa [← heq]

/-- Conditional-expectation form of the local post-observation gain-gradient identity at a fixed
gain `α` when `realizedGainGrad` is `P`-integrable. -/
theorem gradient_condLossVersion_ae_eq_condExp [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H)
    (hloc : LocalCondDiff (ℱ t) ℱ P p yNext b H 𝒜 t α)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) α))
    (hInt : Integrable (fun ω ↦ realizedGainGrad p (yNext ω) (b ω) (H ω) α) P) :
    (fun ω ↦ gradient (condLossVersion ℱ P p yNext b H t ω) α) =ᵐ[P]
      P[fun ω' ↦ realizedGainGrad p (yNext ω') (b ω') (H ω') α | ℱ t] := by
  refine EventuallyEq.trans ?_ (condExp_ae_eq_integral_condExpKernel (ℱ.le t) hInt).symm
  filter_upwards [hasGradientAt_condLossVersion_score ℱ P hp hyNext hb hH hloc hscore,
    condGradVersion_ae_eq_condKernelGradObj ℱ P p yNext t hb hH] with ω hgrad hG
  exact hgrad.gradient.trans (hG α)

/-- Under `UniformCondDiff (ℱ t)` on an admissible gain domain `𝒜`, there exists a jointly
`(ℱ t ⊗ ℬ)`-measurable map `Γ` continuous on `interior 𝒜` for every `ω` that almost surely
represents the gradient of `condLossVersion` simultaneously across all `u ∈ interior 𝒜`. -/
theorem exists_continuous_condGradVersion [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsAdmissibleGainSet 𝒜) {t : ℤ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H)
    (hunif : UniformCondDiff (ℱ t) ℱ P p yNext b H 𝒜 t) :
    ∃ Γ : Ω → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k),
      @Measurable (Ω × EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))
        ((ℱ t).prod inferInstance) _ (Function.uncurry Γ) ∧
      (∀ ω, ContinuousOn (Γ ω) (interior 𝒜)) ∧
      (∀ᵐ ω ∂P, ∀ u ∈ interior 𝒜,
        HasGradientAt (condLossVersion ℱ P p yNext b H t ω) (Γ ω u) u ∧
        gradient (condLossVersion ℱ P p yNext b H t ω) u = Γ ω u ∧
        Γ ω u = ∫ ω', gradient (realizedLoss p (yNext ω') (b ω) (H ω)) u
          ∂(condExpKernel P (ℱ t) ω)) := by
  obtain ⟨Γ, hΓ_meas, hΓ_cont, hΓ_ae⟩ := condKernelObj_uniform_grad ℱ (ℱ.le t) P h𝒜 hp hyNext
    (hb.mono (ℱ.le t) le_rfl) (hH.mono (ℱ.le t) le_rfl) hunif
  refine ⟨Γ, hΓ_meas, hΓ_cont, ?_⟩
  filter_upwards [hΓ_ae, condLossVersion_ae_eq_condKernelObj ℱ P p yNext t hb hH,
    ae_ae_eq_self_condExpKernel (ℱ.le t) P hb,
    ae_ae_eq_self_condExpKernel_matrix (ℱ.le t) P hH] with ω hω hJeq hbw hHw u hu
  obtain ⟨hgrad, hge, hgi⟩ := hω u hu
  have heq_f : condLossVersion ℱ P p yNext b H t ω =
      condKernelObj (ℱ t) P p yNext b H ω := funext hJeq
  have hgi' : Γ ω u = ∫ ω', gradient (realizedLoss p (yNext ω') (b ω) (H ω)) u
      ∂(condExpKernel P (ℱ t) ω) :=
    hgi.trans (integral_congr_ae (by filter_upwards [hbw, hHw] with ω' hb' hH'; rw [hb', hH']))
  rw [← heq_f] at hgrad hge; exact ⟨hgrad, hge, hgi'⟩

/-- Kernel-integral random-gain gradient identity: for any `ℱ t`-measurable gain `α` valued almost
surely in `𝒦 ⊆ interior 𝒜`, `condLossVersion` almost surely has gradient `condGradVersion` at
`α ω`. -/
theorem hasGradientAt_condLossVersion_randomGain [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsAdmissibleGainSet 𝒜) {t : ℤ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H)
    (hunif : UniformCondDiff (ℱ t) ℱ P p yNext b H 𝒜 t)
    {𝒦 : Set (EuclideanSpace ℝ (Fin k))} (h𝒦_sub : 𝒦 ⊆ interior 𝒜)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα_meas : Measurable[ℱ t] α)
    (hα_mem : ∀ᵐ ω ∂P, α ω ∈ 𝒦)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) (α ω))) :
    ∀ᵐ ω ∂P, HasGradientAt (condLossVersion ℱ P p yNext b H t ω)
      (condGradVersion ℱ P p yNext b H t ω (α ω)) (α ω) := by
  obtain ⟨_, _, _, hΓ_ae⟩ := exists_continuous_condGradVersion ℱ P h𝒜 hp hyNext hb hH hunif
  filter_upwards [hΓ_ae, hα_mem, ae_ae_eq_self_condExpKernel (ℱ.le t) P hα_meas,
    ae_ae_eq_self_condExpKernel (ℱ.le t) P hb,
    ae_ae_eq_self_condExpKernel_matrix (ℱ.le t) P hH,
    ae_ae_condExpKernel_of_ae (ℱ.le t) P hscore] with ω hω hαω hαk hbw hHw hsw
  obtain ⟨hgrad, _, hgi⟩ := hω (α ω) (h𝒦_sub hαω)
  have heq : (∫ ω', gradient (realizedLoss p (yNext ω') (b ω) (H ω)) (α ω)
        ∂(condExpKernel P (ℱ t) ω)) = condGradVersion ℱ P p yNext b H t ω (α ω) := by
    rw [condGradVersion_def]; refine integral_congr_ae ?_
    filter_upwards [hαk, hbw, hHw, hsw] with ω' hα' hb' hH' hs'
    rw [← hα', ← hb', ← hH', gradient_realizedLoss_eq hs', hα', hb', hH']
  rwa [hgi, heq] at hgrad

/-- Conditional-expectation random-gain gradient identity for an `ℱ t`-measurable gain `α` valued
almost surely in `𝒦 ⊆ interior 𝒜` under an integrable norm bound on `realizedGainGrad`. -/
theorem gradient_condLossVersion_randomGain_ae_eq_condExp [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsAdmissibleGainSet 𝒜) {t : ℤ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H)
    (hunif : UniformCondDiff (ℱ t) ℱ P p yNext b H 𝒜 t)
    {𝒦 : Set (EuclideanSpace ℝ (Fin k))} (h𝒦_sub : 𝒦 ⊆ interior 𝒜)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα_meas : Measurable[ℱ t] α)
    (hα_mem : ∀ᵐ ω ∂P, α ω ∈ 𝒦)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) (α ω)))
    {M : Ω → ℝ} (hM_int : Integrable M P)
    (hM_bd : ∀ᵐ ω ∂P, ‖realizedGainGrad p (yNext ω) (b ω) (H ω) (α ω)‖ ≤ M ω) :
    (fun ω ↦ gradient (condLossVersion ℱ P p yNext b H t ω) (α ω)) =ᵐ[P]
      P[fun ω' ↦ realizedGainGrad p (yNext ω') (b ω') (H ω') (α ω') | ℱ t] := by
  have h1 : (fun ω ↦ gradient (condLossVersion ℱ P p yNext b H t ω) (α ω)) =ᵐ[P]
      fun ω ↦ gradient (condKernelObj (ℱ t) P p yNext b H ω) (α ω) := by
    filter_upwards [condLossVersion_ae_eq_condKernelObj ℱ P p yNext t hb hH] with ω hω
    rw [funext hω]
  exact h1.trans (gradient_condKernelObj_randomGain_ae_eq_condExp ℱ (ℱ.le t) P h𝒜 hp hyNext
    (hb.mono (ℱ.le t) le_rfl) (hH.mono (ℱ.le t) le_rfl) hunif h𝒦_sub hα_meas hα_mem hscore
    hM_int hM_bd)

/-- Specialization of `gradient_condLossVersion_randomGain_ae_eq_condExp` to an `ℱ t`-measurable
gain valued almost surely in the interior localization box `locBox α_L α_H ε` (`0 < ε`). -/
theorem gradient_condLossVersion_locBox_ae_eq_condExp [MeasurableSpace 𝒴]
    {α_L α_H : Fin k → ℝ} (hLH : ∀ j, α_L j < α_H j) {ε : ℝ} (hε : 0 < ε) {t : ℤ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H)
    (hunif : UniformCondDiff (ℱ t) ℱ P p yNext b H
      {α | ∀ j, α j ∈ Set.Icc (α_L j) (α_H j)} t)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα_meas : Measurable[ℱ t] α)
    (hα_mem : ∀ᵐ ω ∂P, α ω ∈ locBox α_L α_H ε)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) (α ω)))
    {M : Ω → ℝ} (hM_int : Integrable M P)
    (hM_bd : ∀ᵐ ω ∂P, ‖realizedGainGrad p (yNext ω) (b ω) (H ω) (α ω)‖ ≤ M ω) :
    (fun ω ↦ gradient (condLossVersion ℱ P p yNext b H t ω) (α ω)) =ᵐ[P]
      P[fun ω' ↦ realizedGainGrad p (yNext ω') (b ω') (H ω') (α ω') | ℱ t] :=
  gradient_condLossVersion_randomGain_ae_eq_condExp ℱ P (isAdmissibleGainSet_boxIcc hLH)
    hp hyNext hb hH hunif
    ((locBox_subset_boxOpen hLH hε).trans (interior_boxIcc_eq_boxOpen α_L α_H).symm.subset)
    hα_meas hα_mem hscore hM_int hM_bd

/-- Regular conditional kernel version (`condKernelLoss`) of the post-observation random-gain
gradient identity on standard Borel observation and sample spaces. -/
theorem gradient_condKernelLoss_randomGain_ae_eq_condExp [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
    (t : ℤ) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsAdmissibleGainSet 𝒜)
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H)
    (hκ_cond : ∀ s, MeasurableSet s →
      P[(yNext ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P] fun ω ↦ (κ ω).real s)
    (hunif : UniformCondDiff (ℱ t) ℱ P p yNext b H 𝒜 t)
    {𝒦 : Set (EuclideanSpace ℝ (Fin k))} (h𝒦_sub : 𝒦 ⊆ interior 𝒜)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα_meas : Measurable[ℱ t] α)
    (hα_mem : ∀ᵐ ω ∂P, α ω ∈ 𝒦)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) (α ω)))
    {M : Ω → ℝ} (hM_int : Integrable M P)
    (hM_bd : ∀ᵐ ω ∂P, ‖realizedGainGrad p (yNext ω) (b ω) (H ω) (α ω)‖ ≤ M ω) :
    (fun ω ↦ gradient (condKernelLoss κ p b H ω) (α ω)) =ᵐ[P]
      P[fun ω' ↦ realizedGainGrad p (yNext ω') (b ω') (H ω') (α ω') | ℱ t] := by
  have h1 : (fun ω ↦ gradient (condKernelLoss κ p b H ω) (α ω)) =ᵐ[P]
      fun ω ↦ gradient (condLossVersion ℱ P p yNext b H t ω) (α ω) := by
    filter_upwards [condKernelLoss_ae_eq_condLossVersion ℱ P t κ p yNext hyNext hp b H hκ_cond]
      with ω hω; rw [funext hω]
  exact h1.trans (gradient_condLossVersion_randomGain_ae_eq_condExp ℱ P h𝒜 hp hyNext hb hH hunif
    h𝒦_sub hα_meas hα_mem hscore hM_int hM_bd)

end PostScoreGradient

/-! ### 5. Pre-score conditional gain-gradient identities -/

section PreScoreDefs

/-- Canonical kernel version of the pre-score conditional predictive objective
$\bar{J}_{t\mid t-1}(\omega, u) = \mathsf{E}_{t-1}[L_{t+1}(u)](\omega)$. -/
def preScoreLossVersion {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℤ)
    (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  condKernelObj (ℱ (t - 1)) P p yNext b H ω u

theorem preScoreLossVersion_def {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℤ) (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) :
    preScoreLossVersion ℱ P p yNext b H t ω u =
      ∫ ω', realizedLoss p (yNext ω') (b ω') (H ω') u ∂(condExpKernel P (ℱ (t - 1)) ω) := rfl

/-- Canonical pre-score conditional gradient version $\mathsf{E}_{t-1}[G_{t+1}(u)](\omega)$. -/
def preScoreGradVersion {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴)
    (b : Ω → EuclideanSpace ℝ (Fin m)) (H : Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℤ)
    (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  condKernelGradObj (ℱ (t - 1)) P p yNext b H ω u

theorem preScoreGradVersion_def {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
    (p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ) (yNext : Ω → 𝒴) (b : Ω → EuclideanSpace ℝ (Fin m))
    (H : Ω → Matrix (Fin m) (Fin k) ℝ) (t : ℤ) (ω : Ω) (u : EuclideanSpace ℝ (Fin k)) :
    preScoreGradVersion ℱ P p yNext b H t ω u =
      ∫ ω', realizedGainGrad p (yNext ω') (b ω') (H ω') u ∂(condExpKernel P (ℱ (t - 1)) ω) := rfl

end PreScoreDefs

section PreScoreGradient

variable {Ω 𝒴 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  (ℱ : Filtration ℤ mΩ) (P : Measure Ω) [IsFiniteMeasure P] {m k : ℕ}
  {p : 𝒴 → EuclideanSpace ℝ (Fin m) → ℝ} {yNext : Ω → 𝒴}
  {b : Ω → EuclideanSpace ℝ (Fin m)} {H : Ω → Matrix (Fin m) (Fin k) ℝ}

theorem preScoreLossVersion_ae_eq_condExp (t : ℤ)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα : Measurable[ℱ (t - 1)] α)
    (hint : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) (α ω)) P) :
    (fun ω ↦ preScoreLossVersion ℱ P p yNext b H t ω (α ω)) =ᵐ[P]
      P[fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') (α ω') | ℱ (t - 1)] :=
  condKernelObj_ae_eq_condExp (ℱ.le (t - 1)) P p yNext b H hα hint

/-- Tower identification $\bar{J}_{t\mid t-1}(u) = \mathsf{E}_{t-1}[J_{t+1\mid t}(u)] =
\mathsf{E}_{t-1}[L_{t+1}(u)]$ almost surely when `realizedLoss` is `P`-integrable. -/
theorem preScoreLossVersion_ae_eq_preScoreLoss (t : ℤ)
    (hb : Measurable[ℱ t] b) (hH : Measurable[ℱ t] H) (u : EuclideanSpace ℝ (Fin k))
    (hint : Integrable (fun ω ↦ realizedLoss p (yNext ω) (b ω) (H ω) u) P) :
    (fun ω ↦ preScoreLossVersion ℱ P p yNext b H t ω u) =ᵐ[P]
      preScoreLoss ℱ P t (condLossVersion ℱ P p yNext b H t) u := by
  have hce : preScoreLoss ℱ P t (condLossVersion ℱ P p yNext b H t) u =ᵐ[P]
      P[fun ω' ↦ realizedLoss p (yNext ω') (b ω') (H ω') u | ℱ (t - 1)] :=
    (condExp_congr_ae
      (condLossVersion_ae_eq_condExp ℱ P p yNext t hb hH measurable_const hint)).trans
      (condExp_condExp_of_le (ℱ.mono (sub_one_lt t).le) (ℱ.le t))
  exact (preScoreLossVersion_ae_eq_condExp ℱ P t measurable_const hint).trans hce.symm

/-- Under local dominated conditional differentiation `LocalCondDiff (ℱ (t - 1))` at `α`, the
pre-score conditional loss `preScoreLossVersion` almost surely has gradient `preScoreGradVersion`
at `α`. -/
theorem hasGradientAt_preScoreLossVersion [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    (hloc : LocalCondDiff (ℱ (t - 1)) ℱ P p yNext b H 𝒜 t α)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) α)) :
    ∀ᵐ ω ∂P, HasGradientAt (preScoreLossVersion ℱ P p yNext b H t ω)
      (preScoreGradVersion ℱ P p yNext b H t ω α) α := by
  filter_upwards [hasGradientAt_condKernelObj_of_localCondDiff ℱ (ℱ.le (t - 1)) P hp hyNext hb hH
    hloc, ae_ae_condExpKernel_of_ae (ℱ.le (t - 1)) P hscore] with ω hgrad hsw
  have heq : (∫ ω', gradient (realizedLoss p (yNext ω') (b ω') (H ω')) α
        ∂(condExpKernel P (ℱ (t - 1)) ω)) = preScoreGradVersion ℱ P p yNext b H t ω α :=
    integral_congr_ae (hsw.mono fun ω' hs' ↦ gradient_realizedLoss_eq hs')
  rwa [← heq]

/-- Conditional-expectation form of the local pre-score gain-gradient identity at a fixed gain `α`
when `realizedGainGrad` is `P`-integrable. -/
theorem gradient_preScoreLossVersion_ae_eq_condExp [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} {t : ℤ} {α : EuclideanSpace ℝ (Fin k)}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    (hloc : LocalCondDiff (ℱ (t - 1)) ℱ P p yNext b H 𝒜 t α)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) α))
    (hInt : Integrable (fun ω ↦ realizedGainGrad p (yNext ω) (b ω) (H ω) α) P) :
    (fun ω ↦ gradient (preScoreLossVersion ℱ P p yNext b H t ω) α) =ᵐ[P]
      P[fun ω' ↦ realizedGainGrad p (yNext ω') (b ω') (H ω') α | ℱ (t - 1)] := by
  refine EventuallyEq.trans ?_ (condExp_ae_eq_integral_condExpKernel (ℱ.le (t - 1)) hInt).symm
  filter_upwards [hasGradientAt_preScoreLossVersion ℱ P hp hyNext hb hH hloc hscore] with ω hgrad
  exact hgrad.gradient

/-- Under `UniformCondDiff (ℱ (t - 1))` on an admissible gain domain `𝒜`, there exists a jointly
`(ℱ (t - 1) ⊗ ℬ)`-measurable map `Γbar` continuous on `interior 𝒜` for every `ω` that almost surely
represents the gradient of `preScoreLossVersion` simultaneously across all `u ∈ interior 𝒜`. -/
theorem exists_continuous_preScoreGradVersion [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsAdmissibleGainSet 𝒜) {t : ℤ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    (hunif : UniformCondDiff (ℱ (t - 1)) ℱ P p yNext b H 𝒜 t) :
    ∃ Γbar : Ω → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k),
      @Measurable (Ω × EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))
        ((ℱ (t - 1)).prod inferInstance) _ (Function.uncurry Γbar) ∧
      (∀ ω, ContinuousOn (Γbar ω) (interior 𝒜)) ∧
      (∀ᵐ ω ∂P, ∀ u ∈ interior 𝒜,
        HasGradientAt (preScoreLossVersion ℱ P p yNext b H t ω) (Γbar ω u) u ∧
        gradient (preScoreLossVersion ℱ P p yNext b H t ω) u = Γbar ω u ∧
        Γbar ω u = ∫ ω', gradient (realizedLoss p (yNext ω') (b ω') (H ω')) u
          ∂(condExpKernel P (ℱ (t - 1)) ω)) :=
  condKernelObj_uniform_grad ℱ (ℱ.le (t - 1)) P h𝒜 hp hyNext hb hH hunif

/-- Kernel-integral random-gain gradient identity for `preScoreLossVersion` at a predictable
`ℱ (t - 1)`-measurable gain `α` valued almost surely in `𝒦 ⊆ interior 𝒜`. -/
theorem hasGradientAt_preScoreLossVersion_randomGain [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsAdmissibleGainSet 𝒜) {t : ℤ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    (hunif : UniformCondDiff (ℱ (t - 1)) ℱ P p yNext b H 𝒜 t)
    {𝒦 : Set (EuclideanSpace ℝ (Fin k))} (h𝒦_sub : 𝒦 ⊆ interior 𝒜)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα_meas : Measurable[ℱ (t - 1)] α)
    (hα_mem : ∀ᵐ ω ∂P, α ω ∈ 𝒦)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) (α ω))) :
    ∀ᵐ ω ∂P, HasGradientAt (preScoreLossVersion ℱ P p yNext b H t ω)
      (preScoreGradVersion ℱ P p yNext b H t ω (α ω)) (α ω) := by
  obtain ⟨_, _, _, hΓ_ae⟩ := exists_continuous_preScoreGradVersion ℱ P h𝒜 hp hyNext hb hH hunif
  filter_upwards [hΓ_ae, hα_mem, ae_ae_eq_self_condExpKernel (ℱ.le (t - 1)) P hα_meas,
    ae_ae_condExpKernel_of_ae (ℱ.le (t - 1)) P hscore] with ω hω hαω hαk hsw
  obtain ⟨hgrad, _, hgi⟩ := hω (α ω) (h𝒦_sub hαω)
  have heq : (∫ ω', gradient (realizedLoss p (yNext ω') (b ω') (H ω')) (α ω)
        ∂(condExpKernel P (ℱ (t - 1)) ω)) = preScoreGradVersion ℱ P p yNext b H t ω (α ω) := by
    rw [preScoreGradVersion_def]; refine integral_congr_ae ?_
    filter_upwards [hαk, hsw] with ω' hα' hs'; rw [← hα', gradient_realizedLoss_eq hs', hα']
  rwa [hgi, heq] at hgrad

/-- Conditional-expectation random-gain gradient identity for `preScoreLossVersion` at a
predictable `ℱ (t - 1)`-measurable gain `α` valued almost surely in `𝒦 ⊆ interior 𝒜`. -/
theorem gradient_preScoreLossVersion_randomGain_ae_eq_condExp [MeasurableSpace 𝒴]
    {𝒜 : Set (EuclideanSpace ℝ (Fin k))} (h𝒜 : IsAdmissibleGainSet 𝒜) {t : ℤ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    (hunif : UniformCondDiff (ℱ (t - 1)) ℱ P p yNext b H 𝒜 t)
    {𝒦 : Set (EuclideanSpace ℝ (Fin k))} (h𝒦_sub : 𝒦 ⊆ interior 𝒜)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα_meas : Measurable[ℱ (t - 1)] α)
    (hα_mem : ∀ᵐ ω ∂P, α ω ∈ 𝒦)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) (α ω)))
    {M : Ω → ℝ} (hM_int : Integrable M P)
    (hM_bd : ∀ᵐ ω ∂P, ‖realizedGainGrad p (yNext ω) (b ω) (H ω) (α ω)‖ ≤ M ω) :
    (fun ω ↦ gradient (preScoreLossVersion ℱ P p yNext b H t ω) (α ω)) =ᵐ[P]
      P[fun ω' ↦ realizedGainGrad p (yNext ω') (b ω') (H ω') (α ω') | ℱ (t - 1)] :=
  gradient_condKernelObj_randomGain_ae_eq_condExp ℱ (ℱ.le (t - 1)) P h𝒜 hp hyNext hb hH hunif
    h𝒦_sub hα_meas hα_mem hscore hM_int hM_bd

/-- Specialization of `gradient_preScoreLossVersion_randomGain_ae_eq_condExp` to an
`ℱ (t - 1)`-measurable gain valued almost surely in the interior localization box
`locBox α_L α_H ε` (`0 < ε`). -/
theorem gradient_preScoreLossVersion_locBox_ae_eq_condExp [MeasurableSpace 𝒴]
    {α_L α_H : Fin k → ℝ} (hLH : ∀ j, α_L j < α_H j) {ε : ℝ} (hε : 0 < ε) {t : ℤ}
    (hp : Measurable (Function.uncurry p)) (hyNext : Measurable yNext)
    (hb : Measurable b) (hH : Measurable H)
    (hunif : UniformCondDiff (ℱ (t - 1)) ℱ P p yNext b H
      {α | ∀ j, α j ∈ Set.Icc (α_L j) (α_H j)} t)
    {α : Ω → EuclideanSpace ℝ (Fin k)} (hα_meas : Measurable[ℱ (t - 1)] α)
    (hα_mem : ∀ᵐ ω ∂P, α ω ∈ locBox α_L α_H ε)
    (hscore : ∀ᵐ ω ∂P,
      DifferentiableAt ℝ (fun l ↦ Real.log (p (yNext ω) l)) (hatLambda (b ω) (H ω) (α ω)))
    {M : Ω → ℝ} (hM_int : Integrable M P)
    (hM_bd : ∀ᵐ ω ∂P, ‖realizedGainGrad p (yNext ω) (b ω) (H ω) (α ω)‖ ≤ M ω) :
    (fun ω ↦ gradient (preScoreLossVersion ℱ P p yNext b H t ω) (α ω)) =ᵐ[P]
      P[fun ω' ↦ realizedGainGrad p (yNext ω') (b ω') (H ω') (α ω') | ℱ (t - 1)] :=
  gradient_preScoreLossVersion_randomGain_ae_eq_condExp ℱ P (isAdmissibleGainSet_boxIcc hLH)
    hp hyNext hb hH hunif
    ((locBox_subset_boxOpen hLH hε).trans (interior_boxIcc_eq_boxOpen α_L α_H).symm.subset)
    hα_meas hα_mem hscore hM_int hM_bd

end PreScoreGradient

end

end Papers.arxiv_2608_09218
