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

public import Papers.arxiv_2606_19681.MomentCovariance
public import Papers.arxiv_2606_19681.SmallNoiseExitTime
public import Papers.arxiv_2606_19681.SmallNoiseMoments

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.BurkholderLp
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Small-Noise Second-Moment Linearized Remainder Bound

Formalization of the linearization remainder step in Section 3.5 of Shingyu Leung's preprint
*A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov Exponent Computation in
Stochastic Flows* (`arXiv:2606.19681v1`), establishing:

- `Papers.arxiv_2606_19681.integral_norm_linearizedRemainder_sq_le`: under Assumption 3.8,
  `E[‖X_t^ε - x(t) - ε η_t‖²] ≤ C_R ε⁴` for every strong SDE solution `Xε`, every linearized
  displacement `η`, and every `t ≤ T`, via Itô isometry and Grönwall's inequality.

All results are proved under standard Lean axioms.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 3.5 (linearization remainder estimate in Theorem 3.9).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal InnerProductSpace Interval Matrix NNReal

namespace Papers.arxiv_2606_19681

/-! ### Second-Moment Linearized Remainder Estimate -/

section LinearizedRemainderBound

variable {d m : ℕ}

/-- Continuity on `[0, T]` of `r ↦ E[‖R r.toNNReal‖²]` for a coordinatewise zero-initial-value
`IsMultiItoProcess` `R`. -/
theorem continuousOn_integral_norm_sq_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a : Fin d → ℝ≥0 → Ω → ℝ} {b : Fin d → Fin m → ℝ≥0 → Ω → ℝ}
    (hR : ∀ i : Fin d, IsMultiItoProcess ℱ W P hW (fun t ω ↦ R t ω i) (fun _ ↦ 0) (a i) (b i))
    (T : ℝ≥0) :
    ContinuousOn (fun r : ℝ ↦ ∫ ω, ‖R r.toNNReal ω‖ ^ 2 ∂P) (Icc 0 (T : ℝ)) := by
  have hcoord (i : Fin d) :
      ContinuousOn (fun r : ℝ ↦ ∫ ω, (R r.toNNReal ω i) ^ 2 ∂P) (Icc 0 (T : ℝ)) := by
    let S (ω : Ω) : ℝ := sSup ((fun s ↦ |R s ω i|) '' Icc 0 T)
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (bound := fun ω ↦ S ω ^ 2)
      (fun r ↦ ((hR i).memLp_X r.1.toNNReal).integrable_sq.aestronglyMeasurable)
      (fun r ↦ ((hR i).ae_continuous_X.mono fun ω hω ↦ ?_))
      (((hR i).memLp_sSup_abs_Icc hW_cont T).integrable_sq)
      ((hR i).ae_continuous_X.mono fun ω hω ↦
        (hω.comp (continuous_real_toNNReal.comp continuous_subtype_val)).pow 2)
    have hr_le : r.1.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.2.1]; exact r.2.2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
      (le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨r.1.toNNReal, ⟨zero_le, hr_le⟩, rfl⟩) 2)
  have heq : (fun r : ℝ ↦ ∫ ω, ‖R r.toNNReal ω‖ ^ 2 ∂P) =
      fun r : ℝ ↦ ∑ i : Fin d, ∫ ω, (R r.toNNReal ω i) ^ 2 ∂P := by
    ext r; simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integral_finsetSum Finset.univ fun i _ ↦ ((hR i).memLp_X r.toNNReal).integrable_sq
  rw [heq]; exact continuousOn_finsetSum Finset.univ fun i _ ↦ hcoord i

private lemma isMultiItoProcess_linearizedRemainder_coord
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    {Xε η : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXε : IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε)
    (hη : IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀ η)
    (i : Fin d) :
    let γ := clampedDetFlow u T x₀
    let R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ Xε t ω - γ t - ε • η t ω
    let a_R : ℝ≥0 → Ω → ℝ := fun s ω ↦
      smallNoiseDrift u T s (Xε s ω) i - smallNoiseDrift u T s (γ s) i -
      ε * linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i
    let d_R : Fin m → ℝ≥0 → Ω → ℝ := fun k s ω ↦
      smallNoiseDiff B T ε s (Xε s ω) i k -
      ε * linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i k
    IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun t ω ↦ R t ω i) (fun _ ↦ 0) a_R d_R := by
  have := hW.isProbabilityMeasure
  intro γ R a_R d_R
  obtain ⟨hγ_cont, _, _⟩ := clampedDetFlow_spec hdata x₀
  have hγ_nn : Continuous fun t : ℝ≥0 ↦ γ t := hγ_cont.comp NNReal.continuous_coe
  have hγ_pred : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ γ t i) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hγ_nn
  have hR_pred : IsStronglyPredictable ℱ (fun t ω ↦ R t ω i) := by
    have h1 : IsStronglyPredictable ℱ (fun t ω ↦ Xε t ω i - γ t i) := by
      simpa only [sub_eq_add_neg, neg_one_mul] using
        (hXε.isStronglyPredictable_coord i).add (hγ_pred.const_mul (-1))
    have h2 : IsStronglyPredictable ℱ (fun t ω ↦ Xε t ω i - γ t i - ε * η t ω i) := by
      simpa only [sub_eq_add_neg, neg_one_mul] using
        h1.add (((hη.isStronglyPredictable_coord i).const_mul ε).const_mul (-1))
    have hfun : (fun t ω ↦ R t ω i) = fun t ω ↦ Xε t ω i - γ t i - ε * η t ω i := by
      ext t ω; simp only [R, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rwa [hfun]
  have ha_γ_cont : Continuous fun s : ℝ≥0 ↦ smallNoiseDrift u T s (γ s) i := by
    simp_rw [smallNoiseDrift_apply]
    let projT : ℝ≥0 → ℝ := fun s ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ) : ℝ)
    have hprojT : Continuous projT :=
      (continuous_subtype_val.comp (continuous_projIcc (h := T.coe_nonneg))).comp
        NNReal.continuous_coe
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      (hdata.u_continuousOn.comp_continuous (hγ_nn.prodMk hprojT)
        fun s ↦ ⟨mem_univ (γ s), (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ)).2⟩)
  have ha_γ_bi : BrownianIntegrable ℱ P (fun s _ ↦ smallNoiseDrift u T s (γ s) i) := by
    have hp : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ smallNoiseDrift u T s (γ s) i) :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        fun _ ↦ ha_γ_cont
    refine ⟨hp, fun T' ↦ ?_⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) T') ha_γ_cont.continuousOn
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hnull : ((timeMeasure T').prod P) ((Ioc 0 T')ᶜ ×ˢ (univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod]
      have h0 : timeMeasure T' (Ioc 0 T')ᶜ = 0 := by
        have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' (Ioc (0 : ℝ) T')ᶜ = (Ioc 0 T')ᶜ := by ext x; simp
        rw [← hpre, ← Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Ioc.compl,
          map_coe_timeMeasure, Measure.restrict_apply measurableSet_Ioc.compl,
          Set.compl_inter_self, measure_empty]
      rw [h0, zero_mul]
    refine MemLp.of_bound (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (max C 0) ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp'
    have hp1 : p.1 ∈ Ioc 0 T' := by simpa using hp'
    exact (hC p.1 ⟨hp1.1.le, hp1.2⟩).trans (le_max_left C 0)
  have ha_bi : BrownianIntegrable ℱ P a_R := by
    refine (((hXε.brownianIntegrable_drift i).add (ha_γ_bi.const_mul (-1))).add
      ((hη.brownianIntegrable_drift i).const_mul (-ε))).congr ?_
      (fun _ ↦ .of_forall fun _ ↦ by simp [a_R, sub_eq_add_neg])
    have hp1 := (hXε.brownianIntegrable_drift i).isStronglyPredictable
    have hp2 := ha_γ_bi.isStronglyPredictable.const_mul (-1)
    have hp3 := (hη.brownianIntegrable_drift i).isStronglyPredictable.const_mul (-ε)
    simpa only [a_R, sub_eq_add_neg, neg_one_mul, neg_mul, one_mul] using (hp1.add hp2).add hp3
  have hd_bi (k : Fin m) : BrownianIntegrable ℱ P (d_R k) := by
    refine ((hXε.brownianIntegrable_diff i k).add
      ((hη.brownianIntegrable_diff i k).const_mul (-ε))).congr ?_
      (fun _ ↦ .of_forall fun _ ↦ by simp [d_R, sub_eq_add_neg])
    have hp1 := (hXε.brownianIntegrable_diff i k).isStronglyPredictable
    have hp2 := (hη.brownianIntegrable_diff i k).isStronglyPredictable.const_mul (-ε)
    simpa only [d_R, sub_eq_add_neg, neg_mul] using hp1.add hp2
  refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _, hR_pred, ?_,
    fun t ↦ (((hXε.memLp_coord t i).sub (memLp_const _)).sub ((hη.memLp_coord t i).const_mul ε)),
    ha_bi, hd_bi, fun t ↦ ?_⟩
  · filter_upwards [hXε.ae_continuous, hη.ae_continuous] with ω hωX hωη
    exact (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hωX).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hγ_nn)).sub
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hωη))
  · have hae_ito : ∀ᵐ ω ∂P, ∀ k : Fin m,
        (hW.coord_isFilteredPreBrownianReal k).itoIntegral (d_R k) t ω =
        (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k) t ω -
        ε * (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω') i k) t ω := by
      rw [ae_all_iff]; intro k
      have hsub := ((hW.coord_isFilteredPreBrownianReal k).itoIntegral_sub_indist (hW_cont k)
        (hXε.brownianIntegrable_diff i k)
        ((hη.brownianIntegrable_diff i k).const_mul ε)).ae_eq_eval t
      have hcmul := ((hW.coord_isFilteredPreBrownianReal k).itoIntegral_const_mul_indist (hW_cont k)
        (hη.brownianIntegrable_diff i k) ε).ae_eq_eval t
      filter_upwards [hsub, hcmul] with ω hsub_ω hcmul_ω
      change (hW.coord_isFilteredPreBrownianReal k).itoIntegral
        ((fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k) -
          (fun s ω' ↦ ε * linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω') i k)) t ω = _
      rw [hsub_ω]; exact congrArg (_ - ·) hcmul_ω
    filter_upwards [hXε.ae_eq t i, hη.ae_eq t i, hae_ito,
      ae_integrableOn_and_continuous_integral_Ioc_general (hXε.brownianIntegrable_drift i),
      ae_integrableOn_and_continuous_integral_Ioc_general (hη.brownianIntegrable_drift i)]
      with ω hωX hωη hω_ito hX_int hη_int
    have hγ_int : IntegrableOn (fun s ↦ smallNoiseDrift u T s (γ s) i) (Ioc 0 t) nnvolume :=
      ha_γ_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_eq : (∫ s in Ioc 0 t, a_R s ω ∂nnvolume) =
        (∫ s in Ioc 0 t, smallNoiseDrift u T s (Xε s ω) i ∂nnvolume) -
        (∫ s in Ioc 0 t, smallNoiseDrift u T s (γ s) i ∂nnvolume) -
        ε * (∫ s in Ioc 0 t,
          linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i ∂nnvolume) := by
      have h1 := integral_sub ((hX_int.1 t).sub hγ_int) ((hη_int.1 t).const_mul ε)
      simp only [Pi.sub_apply] at h1
      have h2 := integral_sub (hX_int.1 t) hγ_int
      have h3 := integral_const_mul ε
        (fun s ↦ linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i)
        (μ := nnvolume.restrict (Ioc 0 t))
      exact h1.trans (by rw [h2, h3])
    have hito_eq : (∑ k : Fin m, (hW.coord_isFilteredPreBrownianReal k).itoIntegral (d_R k) t ω) =
        (∑ k : Fin m, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k) t ω) -
        ε * (∑ k : Fin m, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω') i k) t ω) := by
      simp_rw [hω_ito, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [R, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zero_add]
    rw [hωX, clampedDetFlow_coord_eq_integral hdata x₀ t i, hωη, hint_eq, hito_eq]
    simp only [PiLp.zero_apply, zero_add]; ring

/-- Second-moment upper bound from a fourth-moment bound `E[f⁴] ≤ C ε⁴` via Young's
inequality. -/
theorem integral_sq_le_sqrt_mul_of_integral_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) {C ε : ℝ} (hC : 0 ≤ C)
    (hf4_int : Integrable (fun ω ↦ (f ω) ^ 4) P)
    (hf4 : ∫ ω, (f ω) ^ 4 ∂P ≤ C * ε ^ 4)
    (hf2_int : Integrable (fun ω ↦ (f ω) ^ 2) P) :
    ∫ ω, (f ω) ^ 2 ∂P ≤ (Real.sqrt C + 1) * ε ^ 2 := by
  by_cases hε0 : ε = 0
  · subst hε0
    have h0 : ∫ ω, (f ω) ^ 4 ∂P ≤ 0 := by simpa using hf4
    have hae : (fun ω ↦ (f ω) ^ 4) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ pow_nonneg (hf_nn ω) 4) hf4_int).mp
        (le_antisymm h0 (integral_nonneg fun ω ↦ pow_nonneg (hf_nn ω) 4))
    have hae2 : (fun ω ↦ (f ω) ^ 2) =ᵐ[P] 0 :=
      hae.mono fun ω hω ↦ by simp [eq_zero_of_pow_eq_zero hω]
    rw [integral_congr_ae hae2]; simp
  · let c : ℝ := (Real.sqrt C + 1) * ε ^ 2
    have hc_pos : 0 < c := by positivity
    have hpt (ω : Ω) : (f ω) ^ 2 ≤ (1 / (2 * c)) * (f ω) ^ 4 + c / 2 := by
      have hmul : 0 ≤ (1 / (2 * c)) * ((f ω) ^ 2 - c) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hexp : (1 / (2 * c)) * ((f ω) ^ 2 - c) ^ 2 =
          (1 / (2 * c)) * (f ω) ^ 4 + c / 2 - (f ω) ^ 2 := by
        have hc_ne : c ≠ 0 := hc_pos.ne'
        field_simp; ring
      linarith
    have hC_le : C ≤ (Real.sqrt C + 1) ^ 2 := by nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C]
    have h1 : (1 / (2 * c)) * (C * ε ^ 4) ≤ ((Real.sqrt C + 1) / 2) * ε ^ 2 := by
      calc (1 / (2 * c)) * (C * ε ^ 4)
          ≤ (1 / (2 * c)) * ((Real.sqrt C + 1) ^ 2 * ε ^ 4) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le (by positivity))
              (by positivity)
        _ = ((Real.sqrt C + 1) / 2) * ε ^ 2 := by
            have hne1 : Real.sqrt C + 1 ≠ 0 := by positivity
            have hne2 : ε ≠ 0 := hε0
            dsimp only [c]; field_simp
    calc ∫ ω, (f ω) ^ 2 ∂P
        ≤ ∫ ω, ((1 / (2 * c)) * (f ω) ^ 4 + c / 2) ∂P :=
          integral_mono hf2_int ((hf4_int.const_mul _).add (integrable_const _)) hpt
      _ = (1 / (2 * c)) * ∫ ω, (f ω) ^ 4 ∂P + c / 2 := by
          rw [integral_add (hf4_int.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ (1 / (2 * c)) * (C * ε ^ 4) + c / 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hf4 (by positivity)) le_rfl
      _ ≤ ((Real.sqrt C + 1) / 2) * ε ^ 2 + ((Real.sqrt C + 1) / 2) * ε ^ 2 := by
          have hc2 : c / 2 = ((Real.sqrt C + 1) / 2) * ε ^ 2 := by dsimp only [c]; ring
          linarith
      _ = (Real.sqrt C + 1) * ε ^ 2 := by ring

/-- **Second-moment linearized remainder bound** (Section 3.5, Theorem 3.9): under
Assumption 3.8, there exists a constant `C_R ≥ 0` independent of `x₀`, `ε`, `Xε`, `η`, and
`t ≤ T` such that `E[‖X_t^ε - x(t) - ε η_t‖²] ≤ C_R ε⁴`. -/
theorem integral_norm_linearizedRemainder_sq_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (Xε η : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀ η →
        ∀ t ≤ T,
          ∫ ω, ‖Xε t ω - detFlow u 0 (T : ℝ) 0 x₀ t - ε • η t ω‖ ^ 2 ∂P ≤ C_R * ε ^ 4 := by
  have := hW.isProbabilityMeasure
  obtain ⟨C_Y, hCY_nn, hY4⟩ := integral_norm_sub_detFlow_pow_four_le hW_cont hdata
  let C_pre : ℝ := 3 * ((T : ℝ) + (m : ℝ))
  let C_src : ℝ := C_pre * (d : ℝ) *
    (2 * (hdata.Mu / 2) ^ 2 * C_Y + (m : ℝ) * hdata.LB ^ 2 * (Real.sqrt C_Y + 1))
  let C_gr : ℝ := C_pre * (d : ℝ) * (2 * hdata.Ku ^ 2)
  let C_R : ℝ := C_src * (T : ℝ) * Real.exp (C_gr * (T : ℝ))
  refine ⟨C_R, by positivity, fun x₀ ε Xε η hXε hη t ht ↦ ?_⟩
  let γ := clampedDetFlow u T x₀
  obtain ⟨_, _, hγ_flow⟩ := clampedDetFlow_spec hdata x₀
  have hγ_eq : ∀ s ≤ T, γ s = detFlow u 0 (T : ℝ) 0 x₀ s :=
    fun s hs ↦ hγ_flow (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
  let R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ Xε s ω - γ s - ε • η s ω
  let a_R : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω ↦
    smallNoiseDrift u T s (Xε s ω) i - smallNoiseDrift u T s (γ s) i -
    ε * linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i
  let d_R : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k s ω ↦
    smallNoiseDiff B T ε s (Xε s ω) i k -
    ε * linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i k
  have hR_ito : ∀ i : Fin d, IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun s ω ↦ R s ω i) (fun _ ↦ 0) (a_R i) (d_R i) :=
    fun i ↦ isMultiItoProcess_linearizedRemainder_coord hW_cont hdata x₀ ε hXε hη i
  let φ : ℝ → ℝ := fun r ↦ ∫ ω, ‖R r.toNNReal ω‖ ^ 2 ∂P
  have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) :=
    continuousOn_integral_norm_sq_Icc hW_cont hR_ito T
  have hφ_ineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      φ r ≤ C_src * (T : ℝ) * ε ^ 4 + C_gr * ∫ v in (0 : ℝ)..r, φ v := by
    intro r hr
    let s₀ : ℝ≥0 := r.toNNReal
    have hs₀_coe : (s₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have hs₀_le : s₀ ≤ T := by rw [← NNReal.coe_le_coe, hs₀_coe]; exact hr.2
    have hito := IsMultiItoProcess.integral_sum_sq_zero_init_le hW_cont hR_ito (t := s₀) (T := T)
      hs₀_le
    have htime : ∫ s, (∑ i : Fin d, ((∫ ω, (a_R i s ω) ^ 2 ∂P) +
        ∑ k : Fin m, ∫ ω, (d_R i k s ω) ^ 2 ∂P)) ∂(timeMeasure s₀) =
        ∫ v in (0 : ℝ)..r, (∑ i : Fin d, ((∫ ω, (a_R i v.toNNReal ω) ^ 2 ∂P) +
          ∑ k : Fin m, ∫ ω, (d_R i k v.toNNReal ω) ^ 2 ∂P)) := by
      rw [intervalIntegral.integral_of_le hr.1, ← hs₀_coe, ← map_coe_timeMeasure s₀,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
      simp only [timeMeasure_def, Real.toNNReal_coe]
    have hstep : ∀ s ≤ T, (∑ i : Fin d, ((∫ ω, (a_R i s ω) ^ 2 ∂P) +
        ∑ k : Fin m, ∫ ω, (d_R i k s ω) ^ 2 ∂P)) ≤
        (d : ℝ) * (2 * (hdata.Mu / 2) ^ 2 * C_Y +
          (m : ℝ) * hdata.LB ^ 2 * (Real.sqrt C_Y + 1)) * ε ^ 4 +
        (d : ℝ) * (2 * hdata.Ku ^ 2) * ∫ ω, ‖R s ω‖ ^ 2 ∂P := by
      intro s hs
      have hs_icc : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
      have hproj_s : (Set.projIcc 0 (T : ℝ) T.coe_nonneg s : ℝ) = (s : ℝ) :=
        congrArg Subtype.val (Set.projIcc_of_mem T.coe_nonneg hs_icc)
      obtain ⟨hY4_int, hY4_le⟩ := hY4 x₀ ε Xε hXε s hs
      have hY2_int : Integrable (fun ω ↦ ‖Xε s ω - γ s‖ ^ 2) P :=
        (((hXε.memLp s).sub (memLp_const _)).norm).integrable_sq
      have hY2_le : ∫ ω, ‖Xε s ω - γ s‖ ^ 2 ∂P ≤ (Real.sqrt C_Y + 1) * ε ^ 2 := by
        rw [hγ_eq s hs] at hY2_int ⊢
        exact integral_sq_le_sqrt_mul_of_integral_pow_four_le
          (fun _ ↦ norm_nonneg _) hCY_nn hY4_int hY4_le hY2_int
      have hR2_int : Integrable (fun ω ↦ ‖R s ω‖ ^ 2) P := by
        simp_rw [EuclideanSpace.real_norm_sq_eq]
        exact integrable_finsetSum Finset.univ fun i _ ↦ ((hR_ito i).memLp_X s).integrable_sq
      have ha_bound (i : Fin d) : ∫ ω, (a_R i s ω) ^ 2 ∂P ≤
          2 * (hdata.Mu / 2) ^ 2 * C_Y * ε ^ 4 +
          2 * hdata.Ku ^ 2 * ∫ ω, ‖R s ω‖ ^ 2 ∂P := by
        have hpt (ω : Ω) : (a_R i s ω) ^ 2 ≤
            2 * (hdata.Mu / 2) ^ 2 * ‖Xε s ω - γ s‖ ^ 4 +
            2 * hdata.Ku ^ 2 * ‖R s ω‖ ^ 2 := by
          have hlin : linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) =
              fderiv ℝ (fun z ↦ u z (s : ℝ)) (γ s) (η s ω) := by
            rw [linearizedDrift_def, variationalGen_of_mem u T.coe_nonneg 0 x₀ hs_icc,
              jacMatrix_mulVec, hγ_eq s hs]
          have hlin_sub : fderiv ℝ (fun z ↦ u z (s : ℝ)) (γ s) (R s ω) =
              fderiv ℝ (fun z ↦ u z (s : ℝ)) (γ s) (Xε s ω - γ s) -
              ε • fderiv ℝ (fun z ↦ u z (s : ℝ)) (γ s) (η s ω) := by
            dsimp only [R]; rw [map_sub, map_smul]
          have hvec : smallNoiseDrift u T s (Xε s ω) - smallNoiseDrift u T s (γ s) -
              ε • linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) =
              (u (Xε s ω) (s : ℝ) - u (γ s) (s : ℝ) -
                fderiv ℝ (fun z ↦ u z (s : ℝ)) (γ s) (Xε s ω - γ s)) +
              fderiv ℝ (fun z ↦ u z (s : ℝ)) (γ s) (R s ω) := by
            rw [smallNoiseDrift_def, smallNoiseDrift_def, hproj_s, hlin, hlin_sub]; abel
          have hnorm_a : |a_R i s ω| ≤
              (hdata.Mu / 2) * ‖Xε s ω - γ s‖ ^ 2 + hdata.Ku * ‖R s ω‖ := by
            have h1 : |a_R i s ω| ≤ ‖smallNoiseDrift u T s (Xε s ω) - smallNoiseDrift u T s (γ s) -
                ε • linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω)‖ := by
              have hcoord_eq : a_R i s ω =
                  (smallNoiseDrift u T s (Xε s ω) - smallNoiseDrift u T s (γ s) -
                    ε • linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω)) i := by
                simp only [a_R, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              rw [hcoord_eq]
              exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ i)
            rw [hvec] at h1
            exact h1.trans ((norm_add_le _ _).trans (add_le_add
              (hdata.u_taylor_remainder hs_icc (Xε s ω) (γ s))
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hdata.fderiv_u_norm_le (γ s) (s : ℝ) hs_icc)
                  (norm_nonneg _)))))
          calc (a_R i s ω) ^ 2 = |a_R i s ω| ^ 2 := (sq_abs _).symm
            _ ≤ ((hdata.Mu / 2) * ‖Xε s ω - γ s‖ ^ 2 + hdata.Ku * ‖R s ω‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hnorm_a 2
            _ ≤ 2 * (hdata.Mu / 2) ^ 2 * ‖Xε s ω - γ s‖ ^ 4 +
                  2 * hdata.Ku ^ 2 * ‖R s ω‖ ^ 2 := add_sq_le.trans_eq (by ring)
        have hY4_γ : Integrable (fun ω ↦ ‖Xε s ω - γ s‖ ^ 4) P := by
          simpa only [hγ_eq s hs] using hY4_int
        have ha_sq_int : Integrable (fun ω ↦ (a_R i s ω) ^ 2) P :=
          ((hY4_γ.const_mul _).add (hR2_int.const_mul _)).mono'
            ((((((hR_ito i).brownianIntegrable_drift.isStronglyPredictable.stronglyAdapted
              s).mono (ℱ.le s)).aestronglyMeasurable).pow 2))
            (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
        calc ∫ ω, (a_R i s ω) ^ 2 ∂P
            ≤ 2 * (hdata.Mu / 2) ^ 2 * ∫ ω, ‖Xε s ω - γ s‖ ^ 4 ∂P +
                2 * hdata.Ku ^ 2 * ∫ ω, ‖R s ω‖ ^ 2 ∂P := by
              rw [← integral_const_mul, ← integral_const_mul,
                ← integral_add (hY4_γ.const_mul _) (hR2_int.const_mul _)]
              exact integral_mono ha_sq_int ((hY4_γ.const_mul _).add (hR2_int.const_mul _)) hpt
          _ ≤ 2 * (hdata.Mu / 2) ^ 2 * C_Y * ε ^ 4 +
                2 * hdata.Ku ^ 2 * ∫ ω, ‖R s ω‖ ^ 2 ∂P := by
              have hY4_le_γ : ∫ ω, ‖Xε s ω - γ s‖ ^ 4 ∂P ≤ C_Y * ε ^ 4 := by
                simpa only [hγ_eq s hs] using hY4_le
              have hle4 := mul_le_mul_of_nonneg_left hY4_le_γ
                (by positivity : 0 ≤ 2 * (hdata.Mu / 2) ^ 2)
              linarith
      have hd_bound (i : Fin d) (k : Fin m) : ∫ ω, (d_R i k s ω) ^ 2 ∂P ≤
          hdata.LB ^ 2 * (Real.sqrt C_Y + 1) * ε ^ 4 := by
        have hpt (ω : Ω) : (d_R i k s ω) ^ 2 ≤ ε ^ 2 * hdata.LB ^ 2 * ‖Xε s ω - γ s‖ ^ 2 := by
          have h1 : |d_R i k s ω| ≤ |ε| * hdata.LB * ‖Xε s ω - γ s‖ := by
            simp only [d_R, smallNoiseDiff_apply, linearizedDiff_apply, hproj_s, hγ_eq s hs,
              ← mul_sub, abs_mul]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (hdata.B_entry_lip (s : ℝ) hs_icc (Xε s ω) (detFlow u 0 (T : ℝ) 0 x₀ s) i k)
              (abs_nonneg _)
          calc (d_R i k s ω) ^ 2 = |d_R i k s ω| ^ 2 := (sq_abs _).symm
            _ ≤ (|ε| * hdata.LB * ‖Xε s ω - γ s‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = ε ^ 2 * hdata.LB ^ 2 * ‖Xε s ω - γ s‖ ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
        have hd_sq_int : Integrable (fun ω ↦ (d_R i k s ω) ^ 2) P :=
          (hY2_int.const_mul _).mono'
            (((((((hR_ito i).brownianIntegrable_diff k).isStronglyPredictable.stronglyAdapted
              s).mono (ℱ.le s)).aestronglyMeasurable).pow 2))
            (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
        calc ∫ ω, (d_R i k s ω) ^ 2 ∂P
            ≤ ε ^ 2 * hdata.LB ^ 2 * ∫ ω, ‖Xε s ω - γ s‖ ^ 2 ∂P := by
              rw [← integral_const_mul]; exact integral_mono hd_sq_int (hY2_int.const_mul _) hpt
          _ ≤ ε ^ 2 * hdata.LB ^ 2 * ((Real.sqrt C_Y + 1) * ε ^ 2) :=
              mul_le_mul_of_nonneg_left hY2_le (by positivity)
          _ = hdata.LB ^ 2 * (Real.sqrt C_Y + 1) * ε ^ 4 := by ring
      calc ∑ i : Fin d, ((∫ ω, (a_R i s ω) ^ 2 ∂P) + ∑ k : Fin m, ∫ ω, (d_R i k s ω) ^ 2 ∂P)
          ≤ ∑ _ : Fin d, ((2 * (hdata.Mu / 2) ^ 2 * C_Y * ε ^ 4 +
              2 * hdata.Ku ^ 2 * ∫ ω, ‖R s ω‖ ^ 2 ∂P) +
              (m : ℝ) * (hdata.LB ^ 2 * (Real.sqrt C_Y + 1) * ε ^ 4)) :=
            Finset.sum_le_sum fun i _ ↦ add_le_add (ha_bound i)
              ((Finset.sum_le_sum fun k _ ↦ hd_bound i k).trans_eq (by simp))
        _ = (d : ℝ) * (2 * (hdata.Mu / 2) ^ 2 * C_Y +
              (m : ℝ) * hdata.LB ^ 2 * (Real.sqrt C_Y + 1)) * ε ^ 4 +
            (d : ℝ) * (2 * hdata.Ku ^ 2) * ∫ ω, ‖R s ω‖ ^ 2 ∂P := by simp; ring
    have hint_le : ∫ v in (0 : ℝ)..r, (∑ i : Fin d, ((∫ ω, (a_R i v.toNNReal ω) ^ 2 ∂P) +
        ∑ k : Fin m, ∫ ω, (d_R i k v.toNNReal ω) ^ 2 ∂P)) ≤
        ∫ v in (0 : ℝ)..r, ((d : ℝ) * (2 * (hdata.Mu / 2) ^ 2 * C_Y +
          (m : ℝ) * hdata.LB ^ 2 * (Real.sqrt C_Y + 1)) * ε ^ 4 +
          (d : ℝ) * (2 * hdata.Ku ^ 2) * φ v) := by
      have hint_l : IntervalIntegrable (fun v : ℝ ↦ ∑ i : Fin d,
          ((∫ ω, (a_R i v.toNNReal ω) ^ 2 ∂P) +
            ∑ k : Fin m, ∫ ω, (d_R i k v.toNNReal ω) ^ 2 ∂P)) volume 0 r := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1, ← hs₀_coe]
        change Integrable _ (volume.restrict (Ioc (0 : ℝ) s₀))
        rw [← map_coe_timeMeasure s₀,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
        simp only [Function.comp_def, Real.toNNReal_coe]
        exact integrable_finsetSum Finset.univ fun i _ ↦
          (((hR_ito i).brownianIntegrable_drift.memLp_timeMeasure
            s₀).integrable_sq.integral_prod_left).add
            (integrable_finsetSum Finset.univ fun k _ ↦
              (((hR_ito i).brownianIntegrable_diff k).memLp_timeMeasure
                s₀).integrable_sq.integral_prod_left)
      refine intervalIntegral.integral_mono_on hr.1 hint_l
        ((continuousOn_const.add ((hφ_cont.mono
          (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ hr)).const_mul _)).intervalIntegrable)
        fun v hv ↦ ?_
      have hv_le : v.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal v hv.1]; exact hv.2.trans hr.2
      exact hstep v.toNNReal hv_le
    have hint_r : ∫ v in (0 : ℝ)..r, ((d : ℝ) * (2 * (hdata.Mu / 2) ^ 2 * C_Y +
        (m : ℝ) * hdata.LB ^ 2 * (Real.sqrt C_Y + 1)) * ε ^ 4 +
        (d : ℝ) * (2 * hdata.Ku ^ 2) * φ v) ≤
        ((d : ℝ) * (2 * (hdata.Mu / 2) ^ 2 * C_Y +
          (m : ℝ) * hdata.LB ^ 2 * (Real.sqrt C_Y + 1)) * ε ^ 4) * (T : ℝ) +
        (d : ℝ) * (2 * hdata.Ku ^ 2) * ∫ v in (0 : ℝ)..r, φ v := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (((hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl,
          T.coe_nonneg⟩ hr)).const_mul _).intervalIntegrable),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
      refine add_le_add ?_ le_rfl
      rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hr.2 (by positivity)
    calc φ r = ∫ ω, ‖R s₀ ω‖ ^ 2 ∂P := rfl
      _ ≤ C_pre * ∫ v in (0 : ℝ)..r, (∑ i : Fin d, ((∫ ω, (a_R i v.toNNReal ω) ^ 2 ∂P) +
            ∑ k : Fin m, ∫ ω, (d_R i k v.toNNReal ω) ^ 2 ∂P)) := by
          rw [← htime]; simpa only [C_pre, Fintype.card_fin] using hito
      _ ≤ C_pre * (((d : ℝ) * (2 * (hdata.Mu / 2) ^ 2 * C_Y +
            (m : ℝ) * hdata.LB ^ 2 * (Real.sqrt C_Y + 1)) * ε ^ 4) * (T : ℝ) +
            (d : ℝ) * (2 * hdata.Ku ^ 2) * ∫ v in (0 : ℝ)..r, φ v) :=
          mul_le_mul_of_nonneg_left (hint_le.trans hint_r) (by positivity)
      _ = C_src * (T : ℝ) * ε ^ 4 + C_gr * ∫ v in (0 : ℝ)..r, φ v := by
        simp only [C_src, C_gr]; ring
  have hgr_t := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (by positivity) hφ_ineq
    (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hφt : φ (t : ℝ) = ∫ ω, ‖R t ω‖ ^ 2 ∂P := by simp [φ]
  rw [hφt, sub_zero] at hgr_t; rw [← hγ_eq t ht]
  exact (hgr_t.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity)))
      (by positivity))).trans_eq
    (by simp only [C_R]; ring)

/-- Uniform `L⁴(P)` bound on the linearized displacement `η` over `[0, T]` under global
`SmoothSmallNoiseFlowData`: `∫ ω, ‖η t ω‖ ^ 4 ∂P ≤ C_η` independently of `x₀`, `η`, and `t ≤ T`. -/
theorem integral_norm_eta_pow_four_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T) :
    ∃ C_η : ℝ, 0 ≤ C_η ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀ η →
        ∀ t ≤ T,
          Integrable (fun ω ↦ ‖η t ω‖ ^ 4) P ∧
          ∫ ω, ‖η t ω‖ ^ 4 ∂P ≤ C_η := by
  have := hW.isProbabilityMeasure
  let E₁ : ℝ := Real.exp ((d : ℝ) * hdata.Ku * (T : ℝ))
  have hE_nn : 0 ≤ E₁ := Real.exp_nonneg _
  let M_bdg : ℝ := (d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * hdata.Bmax ^ 2 * (T : ℝ)) ^ 2
  have hbdg_nn : 0 ≤ bdgConst 4 := bdgConst_nonneg 4
  let C_η : ℝ := E₁ ^ 4 * M_bdg
  refine ⟨C_η, by positivity, fun x₀ η hη t ht ↦ ?_⟩
  let H : Fin d → Fin m → ℝ≥0 → Ω → ℝ := fun i k s ω ↦
    linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i k
  let S_M : Ω → ℝ := fun ω ↦ ∑ i : Fin d,
    sSup ((fun s ↦ |indepMultiIto hW (H i) s ω|) '' Icc 0 T)
  have hH_bound : ∀ i k s ω, |H i k s ω| ≤ |1| * hdata.Bmax := fun i k s ω ↦ by
    rw [abs_one, one_mul]
    exact hdata.B_entry_le _ _ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s).2 i k
  obtain ⟨hSM_lp, -, hSM_bdg, -⟩ := bounded_multiIto_sSup_rpow_moment (hW := hW) hW_cont
    (fun i k ↦ hη.brownianIntegrable_diff i k) hdata.Bmax_nonneg (ε := 1) hH_bound T
  have hM_cont (i : Fin d) : ∀ᵐ ω ∂P, Continuous fun s ↦ indepMultiIto hW (H i) s ω :=
    hW.ae_continuous_indepMultiIto hW_cont fun k ↦ hη.brownianIntegrable_diff i k
  have hD_info (i : Fin d) : ∀ᵐ ω ∂P,
      (∀ s : ℝ≥0, IntegrableOn (fun z ↦
        linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ z (η z ω) i) (Ioc 0 s) nnvolume) ∧
      Continuous fun s ↦ ∫ z in Ioc 0 s,
        linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ z (η z ω) i ∂nnvolume :=
    ae_integrableOn_and_continuous_integral_Ioc_general (hη.brownianIntegrable_drift i)
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ i : Fin d,
      η (q : ℝ).toNNReal ω i =
        (∫ z in Ioc 0 (q : ℝ).toNNReal,
          linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ z (η z ω) i ∂nnvolume) +
        indepMultiIto hW (H i) (q : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun i ↦
      (hη.ae_eq (q : ℝ).toNNReal i).mono fun ω hω ↦ by
        simp only [PiLp.zero_apply, zero_add, indepMultiIto_apply] at hω ⊢
        exact hω
  have hae : ∀ᵐ ω ∂P, ∀ s ≤ T, ‖η s ω‖ ≤ S_M ω * E₁ := by
    filter_upwards [hη.ae_continuous, ae_all_iff.mpr hM_cont, ae_all_iff.mpr hD_info, hrat]
      with ω hωη hωM hωD hω_rat
    have hsurj : Function.Surjective Real.toNNReal := fun x ↦ ⟨(x : ℝ), Real.toNNReal_coe⟩
    have hdense : DenseRange (fun q : ℚ ↦ (q : ℝ).toNNReal) :=
      hsurj.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
    have heq_all (s : ℝ≥0) (i : Fin d) :
        η s ω i = (∫ z in Ioc 0 s,
          linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ z (η z ω) i ∂nnvolume) +
          indepMultiIto hW (H i) s ω := by
      have h1 : Continuous fun z : ℝ≥0 ↦ η z ω i :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hωη
      have h2 : Continuous fun z : ℝ≥0 ↦
          (∫ r in Ioc 0 z,
            linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ r (η r ω) i ∂nnvolume) +
          indepMultiIto hW (H i) z ω := (hωD i).2.add (hωM i)
      exact congrFun (hdense.equalizer h1 h2 (funext fun q ↦ hω_rat q i)) s
    let φ (r : ℝ) : ℝ := sSup ((fun s ↦ ‖η s ω‖) '' Icc 0 r.toNNReal)
    have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) :=
      continuousOn_sSup_Icc_of_continuous hωη.norm T
    have hφ_ineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
        φ r ≤ S_M ω + (d : ℝ) * hdata.Ku * ∫ v in (0 : ℝ)..r, φ v := by
      intro r hr
      refine csSup_le ⟨‖η 0 ω‖, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hs_le_T : s ≤ T := by
        rw [← NNReal.coe_le_coe]
        exact (NNReal.coe_le_coe.mpr hs.2).trans ((Real.coe_toNNReal r hr.1).le.trans hr.2)
      have hsr : (s : ℝ) ≤ r := (NNReal.coe_le_coe.mpr hs.2).trans (Real.coe_toNNReal r hr.1).le
      have hcoord (i : Fin d) :
          |η s ω i| ≤ sSup ((fun z ↦ |indepMultiIto hW (H i) z ω|) '' Icc 0 T) +
            hdata.Ku * ∫ v in (0 : ℝ)..r, φ v := by
        rw [heq_all s i]
        have hM_le : |indepMultiIto hW (H i) s ω| ≤
            sSup ((fun z ↦ |indepMultiIto hW (H i) z ω|) '' Icc 0 T) :=
          le_csSup (isCompact_Icc.image (hωM i).abs).bddAbove ⟨s, ⟨zero_le, hs_le_T⟩, rfl⟩
        have hD_int_le :
            |∫ z in Ioc 0 s,
              linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ z (η z ω) i ∂nnvolume| ≤
            ∫ z in Ioc 0 s, hdata.Ku * ‖η z ω‖ ∂nnvolume := by
          have hrhs_cont : Continuous fun z : ℝ≥0 ↦ hdata.Ku * ‖η z ω‖ :=
            continuous_const.mul hωη.norm
          refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
            ((hωD i).1 s).norm
            (hrhs_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            measurableSet_Ioc fun z hz ↦ ?_)
          have hz_icc : (z : ℝ) ∈ Icc 0 (T : ℝ) :=
            ⟨z.coe_nonneg, NNReal.coe_le_coe.mpr (hz.2.trans hs_le_T)⟩
          refine (PiLp.norm_apply_le
            (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ z (η z ω)) i).trans ?_
          rw [linearizedDrift_def, variationalGen_of_mem u T.coe_nonneg 0 x₀ hz_icc,
            jacMatrix_mulVec]
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            (hdata.fderiv_u_norm_le _ (z : ℝ) hz_icc) (norm_nonneg _))
        have hnn_eq : ∫ z in Ioc 0 s, hdata.Ku * ‖η z ω‖ ∂nnvolume =
            ∫ v in (0 : ℝ)..(s : ℝ), hdata.Ku * ‖η v.toNNReal ω‖ := by
          rw [intervalIntegral.integral_of_le s.coe_nonneg, ← map_coe_timeMeasure s,
            NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
          simp only [timeMeasure_def, nnvolume_def, Real.toNNReal_coe]
        have hint_mono : ∫ v in (0 : ℝ)..(s : ℝ), hdata.Ku * ‖η v.toNNReal ω‖ ≤
            hdata.Ku * ∫ v in (0 : ℝ)..r, φ v := by
          have hcont1 : Continuous fun v : ℝ ↦ hdata.Ku * ‖η v.toNNReal ω‖ :=
            continuous_const.mul (hωη.norm.comp continuous_real_toNNReal)
          have hφ_int_r : IntervalIntegrable φ volume 0 r :=
            (hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ hr)).intervalIntegrable
          have hφ_int_s : IntervalIntegrable φ volume 0 (s : ℝ) :=
            (hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩
              ⟨s.coe_nonneg, hsr.trans hr.2⟩)).intervalIntegrable
          have h1 : ∫ v in (0 : ℝ)..(s : ℝ), hdata.Ku * ‖η v.toNNReal ω‖ ≤
              ∫ v in (0 : ℝ)..(s : ℝ), hdata.Ku * φ v :=
            intervalIntegral.integral_mono_on s.coe_nonneg (hcont1.intervalIntegrable 0 (s : ℝ))
              (hφ_int_s.const_mul hdata.Ku) fun v _ ↦ mul_le_mul_of_nonneg_left
                (le_csSup (isCompact_Icc.image hωη.norm).bddAbove
                  ⟨v.toNNReal, ⟨zero_le, le_rfl⟩, rfl⟩) hdata.Ku_nonneg
          have h2 : ∫ v in (0 : ℝ)..(s : ℝ), hdata.Ku * φ v ≤
              ∫ v in (0 : ℝ)..r, hdata.Ku * φ v :=
            intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg hsr
              (Filter.Eventually.of_forall fun v ↦ mul_nonneg hdata.Ku_nonneg
                (Real.sSup_nonneg fun _ ⟨_, _, hq⟩ ↦ hq ▸ norm_nonneg _))
              (hφ_int_r.const_mul hdata.Ku)
          rw [← intervalIntegral.integral_const_mul]
          exact h1.trans h2
        rw [hnn_eq] at hD_int_le
        exact (abs_add_le _ _).trans (by
          rw [add_comm]; exact add_le_add hM_le (hD_int_le.trans hint_mono))
      calc ‖η s ω‖
          ≤ ∑ i : Fin d, |η s ω i| := norm_euclideanSpace_le_sum_abs _
        _ ≤ ∑ i : Fin d, (sSup ((fun z ↦ |indepMultiIto hW (H i) z ω|) '' Icc 0 T) +
              hdata.Ku * ∫ v in (0 : ℝ)..r, φ v) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = S_M ω + (d : ℝ) * hdata.Ku * ∫ v in (0 : ℝ)..r, φ v := by
            simp only [S_M, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont
      (mul_nonneg (Nat.cast_nonneg d) hdata.Ku_nonneg) hφ_ineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    intro s hs
    have hle : ‖η s ω‖ ≤ φ (T : ℝ) := by
      dsimp only [φ]; rw [Real.toNNReal_coe]
      exact le_csSup (isCompact_Icc.image hωη.norm).bddAbove ⟨s, ⟨zero_le, hs⟩, rfl⟩
    simpa only [sub_zero] using hle.trans hgr
  have hηt_lp : MemLp (fun ω ↦ η t ω) 4 P := by
    refine MemLp.of_le_mul (c := E₁) hSM_lp (hη.memLp t).aestronglyMeasurable
      (hae.mono fun ω hω ↦ ?_)
    have hSM_nn : 0 ≤ S_M ω := Finset.sum_nonneg fun i _ ↦
      Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    rw [Real.norm_of_nonneg hSM_nn, mul_comm]
    exact hω t ht
  have hint : Integrable (fun ω ↦ ‖η t ω‖ ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hηt_lp.integrable_norm_rpow (by norm_num) (by norm_num)
  refine ⟨hint, ?_⟩
  have hSM4_int : Integrable (fun ω ↦ (S_M ω) ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_pow,
      Even.pow_abs (by decide : Even 4)] using
      hSM_lp.integrable_norm_rpow (by norm_num) (by norm_num)
  calc ∫ ω, ‖η t ω‖ ^ 4 ∂P
      ≤ ∫ ω, E₁ ^ 4 * (S_M ω) ^ 4 ∂P :=
        integral_mono_ae hint (hSM4_int.const_mul _) (hae.mono fun ω hω ↦
          (pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 4).trans_eq (by rw [mul_pow, mul_comm]))
    _ = E₁ ^ 4 * ∫ ω, (S_M ω) ^ 4 ∂P := integral_const_mul _ _
    _ ≤ E₁ ^ 4 * (M_bdg * (1 : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hSM_bdg (pow_nonneg hE_nn 4)
    _ = C_η := by simp only [C_η, one_pow, mul_one]

end LinearizedRemainderBound

end Papers.arxiv_2606_19681


