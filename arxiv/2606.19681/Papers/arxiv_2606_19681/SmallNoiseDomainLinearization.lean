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
public import Papers.arxiv_2606_19681.SmallNoiseDomain
public import Papers.arxiv_2606_19681.SmallNoiseExitTime
public import Papers.arxiv_2606_19681.SmallNoiseLinearization
public import Papers.arxiv_2606_19681.SmallNoiseMoments

import PaperLib.Probability.Martingale.Semimartingale.PredictableVanishing
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.BurkholderLp
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Domain-Local Second-Moment Linearized Remainder Bound

Formalization of the domain-local Assumption 3.8 linearization remainder estimate for Section 3.5
of Shingyu Leung's preprint *A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov
Exponent Computation in Stochastic Flows* (`arXiv:2606.19681v1`), combining:

- compact-thickening smooth cutoff globalization (`Papers.arxiv_2606_19681.SmallNoiseDomain`);
- stopping at the exit time `τ_r := exitStoppingTime T γ r₀ Xc` and its `O(ε⁸)` tail probability
  (`Papers.arxiv_2606_19681.SmallNoiseExitTime`);
- unstopped `L⁴` growth bounds (`Papers.arxiv_2606_19681.SmallNoiseMoments`) and globalized `η`
  `L⁴` bounds (`Papers.arxiv_2606_19681.SmallNoiseLinearization`).

Main results:

- `Papers.arxiv_2606_19681.integral_norm_linearizedRemainder_sq_le_onCompact`: locally uniform
  `O(ε⁴)` second-moment linearization remainder bound over all local deterministic trajectories
  contained in a compact subset `K ⊆ Ω`.
- `Papers.arxiv_2606_19681.integral_norm_linearizedRemainder_sq_le_onDomain`: pointwise
  domain-local specialization for any `IsLocalDetTrajectory Ω u T x₀ γ`.

All results are proved under standard Lean axioms.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 3.5 (Assumption 3.8, Theorem 3.9).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal InnerProductSpace Interval Matrix NNReal

namespace Papers.arxiv_2606_19681

/-! ### Domain-Local Second-Moment Linearized Remainder Estimate -/

section DomainLocalRemainderBound

variable {d m : ℕ}

private lemma setIntegral_Ioc_ite_le_withTop (a : ℝ≥0 → ℝ) (t : ℝ≥0) (u : WithTop ℝ≥0) :
    ∫ r in Set.Ioc 0 t, (if (r : WithTop ℝ≥0) ≤ u then a r else 0) ∂nnvolume =
      ∫ r in Set.Ioc 0 (min (t : WithTop ℝ≥0) u).untopA, a r ∂nnvolume := by
  cases u with
  | top =>
    have hmin : (min (t : WithTop ℝ≥0) ⊤).untopA = t := by
      rw [min_eq_left le_top]; rfl
    simp only [le_top, ↓reduceIte, hmin]
  | coe v =>
    have hmin : (min (t : WithTop ℝ≥0) (v : WithTop ℝ≥0)).untopA = min t v := by
      rw [← WithTop.coe_min]; rfl
    have hind : (fun r : ℝ≥0 ↦ if (r : WithTop ℝ≥0) ≤ (v : WithTop ℝ≥0) then a r else 0) =
        (Set.Iic v).indicator a := by
      ext r; by_cases hr : r ≤ v
      · rw [ite_eq_left (WithTop.coe_le_coe.mpr hr), Set.indicator_of_mem (Set.mem_Iic.mpr hr)]
      · rw [ite_eq_right (mt WithTop.coe_le_coe.mp hr),
          Set.indicator_of_notMem (Set.mem_Iic.not.mpr hr)]
    rw [hind, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, hmin]

private lemma isMultiItoProcess_stoppedProcess
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω₀ → ℝ} {X₀ : Ω₀ → ℝ} {a : ℝ≥0 → Ω₀ → ℝ} {b : Fin m → ℝ≥0 → Ω₀ → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b)
    {τ : Ω₀ → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsMultiItoProcess ℱ W P hW (MeasureTheory.stoppedProcess X τ) X₀
      (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then a s ω else 0)
      (fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then b k s ω else 0) := by
  have hpred_stop :=
    PaperLib.ProbabilityTheory.isStronglyPredictable_stoppedProcess hX.isStronglyPredictable_X hτ
  have ha_bi := hX.brownianIntegrable_drift.ite_le hτ
  have hb_bi (k : Fin m) := (hX.brownianIntegrable_diff k).ite_le hτ
  let R : ℝ≥0 → Ω₀ → ℝ := fun t ω ↦
    X₀ ω + (∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) + ∑ k : Fin m, (hW k).itoIntegral (b k) t ω
  have hR_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ R t ω) := by
    have ha_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ ∫ s in Set.Ioc 0 t, a s ω ∂nnvolume) :=
      (ae_integrableOn_and_continuous_integral_Ioc_general hX.brownianIntegrable_drift).mono
        fun _ hω ↦ hω.2
    filter_upwards [ha_cont, ae_all_iff.mpr fun k : Fin m ↦
      (hW k).ae_continuous_itoIntegral (hW_cont k) (hX.brownianIntegrable_diff k)] with ω hA hI
    exact (continuous_const.add hA).add (continuous_finsetSum Finset.univ fun k _ ↦ hI k)
  have hXR : X ≡ᵐ[P] R := (indist_iff_forall_ae_eq hX.ae_continuous_X hR_cont).mpr hX.ae_eq
  rw [isMultiItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init, hX.memLp_init, hpred_stop,
    hX.ae_continuous_X.mono fun _ hω ↦ continuous_stoppedProcess hω τ, fun t ↦ ?_,
    ha_bi, hb_bi, fun t ↦ ?_⟩
  · refine (hX.memLp_sSup_abs_Icc hW_cont t).mono
      ((hpred_stop.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
      (hX.ae_continuous_X.mono fun ω hω ↦ ?_)
    have hbdd : BddAbove ((fun s ↦ |X s ω|) '' Set.Icc 0 t) :=
      (isCompact_Icc.image hω.abs).bddAbove
    have hs_mem : (min (t : WithTop ℝ≥0) (τ ω)).untopA ∈ Set.Icc 0 t := by
      refine ⟨zero_le, ?_⟩
      cases hτw : τ ω with
      | top => rw [min_eq_left le_top]; exact le_rfl
      | coe u =>
        have hm : (min (t : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopA = min t u := by
          rw [← WithTop.coe_min]; rfl
        rw [hm]; exact min_le_left t u
    have hle := le_csSup hbdd ⟨(min (t : WithTop ℝ≥0) (τ ω)).untopA, hs_mem, rfl⟩
    have hsup_nn : 0 ≤ sSup ((fun s ↦ |X s ω|) '' Set.Icc 0 t) := (abs_nonneg _).trans hle
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg hsup_nn]
  · filter_upwards [hXR, ae_all_iff.mpr fun k : Fin m ↦
      ((hW k).stoppedProcess_itoIntegral_indist (hW_cont k)
        (hX.brownianIntegrable_diff k) hτ).ae_eq_eval t] with ω hωR hωI
    let s₀ : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ ω)).untopA
    have hX_st : MeasureTheory.stoppedProcess X τ t ω = X s₀ ω := rfl
    have hI_sum : ∑ k : Fin m, (hW k).itoIntegral (b k) s₀ ω =
        ∑ k : Fin m, (hW k).itoIntegral
          (fun s ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then b k s ω' else 0) t ω :=
      Finset.sum_congr rfl fun k _ ↦ hωI k
    dsimp only [R] at hωR
    rw [hX_st, hωR s₀, setIntegral_Ioc_ite_le_withTop (fun s ↦ a s ω) t (τ ω), hI_sum]

private lemma isMultiItoProcess_ambientNullAugmentation
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω₀ → ℝ} {X₀ : Ω₀ → ℝ} {a : ℝ≥0 → Ω₀ → ℝ} {b : Fin m → ℝ≥0 → Ω₀ → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal X X₀ a b) :
    let ℱ_aug := ℱ.ambientNullAugmentation P
    let hW_aug := isFilteredIndepPreBrownian_ambientNullAugmentation hW
    IsMultiItoProcess ℱ_aug W P hW_aug.coord_isFilteredPreBrownianReal X X₀ a b := by
  have := hW.isProbabilityMeasure
  intro ℱ_aug hW_aug
  rw [isMultiItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init.mono (ℱ.le_ambientNullAugmentation P 0), hX.memLp_init,
    hX.isStronglyPredictable_X.mono (ProbabilityTheory.predictable_mono
      (ℱ.le_ambientNullAugmentation P)),
    hX.ae_continuous_X, hX.memLp_X,
    ProbabilityTheory.brownianIntegrable_mono (ℱ.le_ambientNullAugmentation P)
      hX.brownianIntegrable_drift,
    fun k ↦ ProbabilityTheory.brownianIntegrable_mono (ℱ.le_ambientNullAugmentation P)
      (hX.brownianIntegrable_diff k),
    fun t ↦ ?_⟩
  have hae_ito : ∀ᵐ ω ∂P, ∀ k : Fin m,
      (hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral (b k) t ω =
        (hW.coord_isFilteredPreBrownianReal k).itoIntegral (b k) t ω :=
    ae_all_iff.mpr fun k ↦
      ((hW.coord_isFilteredPreBrownianReal k).itoIntegral_ambientNullAugmentation_indist
        (hW_cont k) (hX.brownianIntegrable_diff k)).ae_eq_eval t
  filter_upwards [hX.ae_eq t, hae_ito] with ω hω hω_ito
  have hsum : (∑ k : Fin m, (hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral (b k) t ω) =
      ∑ k : Fin m, (hW.coord_isFilteredPreBrownianReal k).itoIntegral (b k) t ω :=
    Finset.sum_congr rfl fun k _ ↦ hω_ito k
  rw [hsum]; exact hω

private lemma isMultiItoProcess_localRemainder_coord
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcut : SmoothSmallNoiseFlowData d m (fun x τ ↦ ψ x • u x τ)
      (fun x τ ↦ ψ x • B x τ) (T : ℝ))
    (hr₀_agree : ∀ t ∈ Icc 0 (T : ℝ), ∀ z ∈ closedBall (γ t) r₀,
      z ∈ interior (ψ ⁻¹' {1}) ∧ z ∈ Ω ∧ ψ z = 1)
    (ε : ℝ) {Xε η : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hXε : IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε)
    (hη : IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀ η)
    (i : Fin d) :
    let uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) := fun x τ ↦ ψ x • u x τ
    let BCut : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ := fun x τ ↦ ψ x • B x τ
    let γc := clampedDetFlow uCut T x₀
    let R : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) := fun t ω ↦ Xε t ω - γc t - ε • η t ω
    let a_R : ℝ≥0 → Ω₀ → ℝ := fun s ω ↦
      smallNoiseDrift u T s (Xε s ω) i - smallNoiseDrift uCut T s (γc s) i -
      ε * linearizedDrift uCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i
    let d_R : Fin m → ℝ≥0 → Ω₀ → ℝ := fun k s ω ↦
      smallNoiseDiff B T ε s (Xε s ω) i k -
      ε * linearizedDiff uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i k
    IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun t ω ↦ R t ω i) (fun _ ↦ 0) a_R d_R := by
  have := hW.isProbabilityMeasure
  intro uCut BCut γc R a_R d_R
  have hη_cut : IsLinearizedDisplacement ℱ W P hW uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀ η :=
    (isLinearizedDisplacement_iff_cutoff hdata T.coe_nonneg hγ hr₀ hcut hr₀_agree).mp hη
  obtain ⟨hγ_cont, _, _⟩ := clampedDetFlow_spec hcut x₀
  have hγ_nn : Continuous fun t : ℝ≥0 ↦ γc t := hγ_cont.comp NNReal.continuous_coe
  have hγ_pred : IsStronglyPredictable ℱ (fun t (_ : Ω₀) ↦ γc t i) :=
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hγ_nn
  have hR_pred : IsStronglyPredictable ℱ (fun t ω ↦ R t ω i) := by
    have h1 : IsStronglyPredictable ℱ (fun t ω ↦ Xε t ω i - γc t i) := by
      simpa only [sub_eq_add_neg, neg_one_mul] using
        (hXε.isStronglyPredictable_coord i).add (hγ_pred.const_mul (-1))
    have h2 : IsStronglyPredictable ℱ (fun t ω ↦ Xε t ω i - γc t i - ε * η t ω i) := by
      simpa only [sub_eq_add_neg, neg_one_mul] using
        h1.add (((hη_cut.isStronglyPredictable_coord i).const_mul ε).const_mul (-1))
    have hfun : (fun t ω ↦ R t ω i) = fun t ω ↦ Xε t ω i - γc t i - ε * η t ω i := by
      ext t ω; simp only [R, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rwa [hfun]
  have ha_γ_cont : Continuous fun s : ℝ≥0 ↦ smallNoiseDrift uCut T s (γc s) i := by
    simp_rw [smallNoiseDrift_apply]
    let projT : ℝ≥0 → ℝ := fun s ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ) : ℝ)
    have hprojT : Continuous projT :=
      (continuous_subtype_val.comp (continuous_projIcc (h := T.coe_nonneg))).comp
        NNReal.continuous_coe
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      (hcut.u_continuousOn.comp_continuous (hγ_nn.prodMk hprojT)
        fun s ↦ ⟨mem_univ (γc s), (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ)).2⟩)
  have ha_γ_bi : BrownianIntegrable ℱ P (fun s _ ↦ smallNoiseDrift uCut T s (γc s) i) := by
    have hp : IsStronglyPredictable ℱ (fun s (_ : Ω₀) ↦ smallNoiseDrift uCut T s (γc s) i) :=
      StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
        fun _ ↦ ha_γ_cont
    refine ⟨hp, fun T' ↦ ?_⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) T') ha_γ_cont.continuousOn
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hnull : ((timeMeasure T').prod P) ((Ioc 0 T')ᶜ ×ˢ (univ : Set Ω₀)) = 0 := by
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
      ((hη_cut.brownianIntegrable_drift i).const_mul (-ε))).congr ?_
      (fun _ ↦ .of_forall fun _ ↦ by simp [a_R, sub_eq_add_neg])
    have hp1 := (hXε.brownianIntegrable_drift i).isStronglyPredictable
    have hp2 := ha_γ_bi.isStronglyPredictable.const_mul (-1)
    have hp3 := (hη_cut.brownianIntegrable_drift i).isStronglyPredictable.const_mul (-ε)
    simpa only [a_R, sub_eq_add_neg, neg_one_mul, neg_mul, one_mul] using (hp1.add hp2).add hp3
  have hd_bi (k : Fin m) : BrownianIntegrable ℱ P (d_R k) := by
    refine ((hXε.brownianIntegrable_diff i k).add
      ((hη_cut.brownianIntegrable_diff i k).const_mul (-ε))).congr ?_
      (fun _ ↦ .of_forall fun _ ↦ by simp [d_R, sub_eq_add_neg])
    have hp1 := (hXε.brownianIntegrable_diff i k).isStronglyPredictable
    have hp2 := (hη_cut.brownianIntegrable_diff i k).isStronglyPredictable.const_mul (-ε)
    simpa only [d_R, sub_eq_add_neg, neg_mul] using hp1.add hp2
  refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _, hR_pred, ?_,
    fun t ↦ (((hXε.memLp_coord t i).sub (memLp_const _)).sub
      ((hη_cut.memLp_coord t i).const_mul ε)),
    ha_bi, hd_bi, fun t ↦ ?_⟩
  · filter_upwards [hXε.ae_continuous, hη_cut.ae_continuous] with ω hωX hωη
    exact (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hωX).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hγ_nn)).sub
      (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hωη))
  · have hae_ito : ∀ᵐ ω ∂P, ∀ k : Fin m,
        (hW.coord_isFilteredPreBrownianReal k).itoIntegral (d_R k) t ω =
        (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k) t ω -
        ε * (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ linearizedDiff uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω') i k)
            t ω := by
      rw [ae_all_iff]; intro k
      have hsub := ((hW.coord_isFilteredPreBrownianReal k).itoIntegral_sub_indist (hW_cont k)
        (hXε.brownianIntegrable_diff i k)
        ((hη_cut.brownianIntegrable_diff i k).const_mul ε)).ae_eq_eval t
      have hcmul := ((hW.coord_isFilteredPreBrownianReal k).itoIntegral_const_mul_indist
        (hW_cont k) (hη_cut.brownianIntegrable_diff i k) ε).ae_eq_eval t
      filter_upwards [hsub, hcmul] with ω hsub_ω hcmul_ω
      change (hW.coord_isFilteredPreBrownianReal k).itoIntegral
        ((fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k) -
          (fun s ω' ↦ ε * linearizedDiff uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s
            (η s ω') i k)) t ω = _
      rw [hsub_ω]; exact congrArg (_ - ·) hcmul_ω
    filter_upwards [hXε.ae_eq t i, hη_cut.ae_eq t i, hae_ito,
      ae_integrableOn_and_continuous_integral_Ioc_general (hXε.brownianIntegrable_drift i),
      ae_integrableOn_and_continuous_integral_Ioc_general (hη_cut.brownianIntegrable_drift i)]
      with ω hωX hωη hω_ito hX_int hη_int
    have hγ_int : IntegrableOn (fun s ↦ smallNoiseDrift uCut T s (γc s) i) (Ioc 0 t) nnvolume :=
      ha_γ_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_eq : (∫ s in Ioc 0 t, a_R s ω ∂nnvolume) =
        (∫ s in Ioc 0 t, smallNoiseDrift u T s (Xε s ω) i ∂nnvolume) -
        (∫ s in Ioc 0 t, smallNoiseDrift uCut T s (γc s) i ∂nnvolume) -
        ε * (∫ s in Ioc 0 t,
          linearizedDrift uCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i ∂nnvolume) := by
      have h1 := integral_sub ((hX_int.1 t).sub hγ_int) ((hη_int.1 t).const_mul ε)
      simp only [Pi.sub_apply] at h1
      have h2 := integral_sub (hX_int.1 t) hγ_int
      have h3 := integral_const_mul ε
        (fun s ↦ linearizedDrift uCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i)
        (μ := nnvolume.restrict (Ioc 0 t))
      exact h1.trans (by rw [h2, h3])
    have hito_eq : (∑ k : Fin m, (hW.coord_isFilteredPreBrownianReal k).itoIntegral (d_R k) t ω) =
        (∑ k : Fin m, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k) t ω) -
        ε * (∑ k : Fin m, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ linearizedDiff uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s
            (η s ω') i k) t ω) := by
      simp_rw [hω_ito, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [R, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zero_add]
    rw [hωX, clampedDetFlow_coord_eq_integral hcut x₀ t i, hωη, hint_eq, hito_eq]
    simp only [PiLp.zero_apply, zero_add]; ring

private noncomputable def localRemDrift
    {Ω₀ : Type*} (u uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (Xε η : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)) (i : Fin d) (s : ℝ≥0) (ω : Ω₀) : ℝ :=
  smallNoiseDrift u T s (Xε s ω) i -
    smallNoiseDrift uCut T s (clampedDetFlow uCut T x₀ s) i -
    ε * linearizedDrift uCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i

private noncomputable def localRemDiff
    {Ω₀ : Type*} (uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B BCut : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (T : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (Xε η : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (k : Fin m) (s : ℝ≥0) (ω : Ω₀) : ℝ :=
  smallNoiseDiff B T ε s (Xε s ω) i k -
    ε * linearizedDiff uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i k

private lemma stopped_remainder_step_le
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀} [IsProbabilityMeasure P]
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hcut : SmoothSmallNoiseFlowData d m (fun x τ ↦ ψ x • u x τ)
      (fun x τ ↦ ψ x • B x τ) (T : ℝ))
    (hγ_int_K : ∀ s ∈ Icc 0 (T : ℝ), ∀ z ∈ closedBall (γ s) r₀,
      z ∈ interior (ψ ⁻¹' {1}) ∧ z ∈ Ω ∧ ψ z = 1)
    (ε : ℝ) (Xε η Xc : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hXc_cont : ∀ ω, Continuous (fun t ↦ Xc t ω))
    (hXc_init : ∀ ω, Xc 0 ω = x₀) (hXc_ind : Xc ≡ᵐ[P] Xε)
    (hdet_eq : EqOn (detFlow (fun x τ ↦ ψ x • u x τ) 0 (T : ℝ) 0 x₀) γ (Icc 0 (T : ℝ)))
    (hγ0 : γ 0 = x₀)
    (hγc_eq : ∀ s ≤ T, clampedDetFlow (fun x τ ↦ ψ x • u x τ) T x₀ s = γ (s : ℝ))
    (hγc_flow : ∀ t ∈ Icc 0 (T : ℝ),
      clampedDetFlow (fun x τ ↦ ψ x • u x τ) T x₀ t =
        detFlow (fun x τ ↦ ψ x • u x τ) 0 (T : ℝ) 0 x₀ t)
    (hmom4 : ∀ t ≤ T,
      Integrable (fun ω ↦ ‖stoppedProcess Xc (exitStoppingTime T γ r₀ Xc) t ω -
        stoppedProcess (fun (s : ℝ≥0) _ ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s))
          (exitStoppingTime T γ r₀ Xc) t ω‖ ^ 4) P ∧
      ∫ ω, ‖stoppedProcess Xc (exitStoppingTime T γ r₀ Xc) t ω -
        stoppedProcess (fun (s : ℝ≥0) _ ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s))
          (exitStoppingTime T γ r₀ Xc) t ω‖ ^ 4 ∂P ≤
        (Real.exp ((d : ℝ) * hcut.Ku * (T : ℝ))) ^ 4 *
          ((d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * hcut.Bmax ^ 2 * (T : ℝ)) ^ 2) * ε ^ 4)
    (hX_stop_sa : StronglyAdapted (ℱ.ambientNullAugmentation P)
      (stoppedProcess Xc (exitStoppingTime T γ r₀ Xc)))
    (hγ_stop_sa : StronglyAdapted (ℱ.ambientNullAugmentation P)
      (stoppedProcess (fun (s : ℝ≥0) _ ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s))
        (exitStoppingTime T γ r₀ Xc)))
    (hR_stop_ito : ∀ i : Fin d,
      let uCut := fun x τ ↦ ψ x • u x τ
      let BCut := fun x τ ↦ ψ x • B x τ
      let γc := clampedDetFlow uCut T x₀
      let τ_r := exitStoppingTime T γ r₀ Xc
      let ℱ_aug := ℱ.ambientNullAugmentation P
      let hW_aug := isFilteredIndepPreBrownian_ambientNullAugmentation hW
      let R_stop := stoppedProcess (fun s ω ↦ Xε s ω - γc s - ε • η s ω) τ_r
      IsMultiItoProcess ℱ_aug W P hW_aug.coord_isFilteredPreBrownianReal
        (fun s ω ↦ R_stop s ω i) (fun _ ↦ 0)
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ_r ω then localRemDrift u uCut T x₀ ε Xε η i s ω
          else 0)
        (fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ τ_r ω then
          localRemDiff uCut B BCut T x₀ ε Xε η i k s ω else 0))
    {s : ℝ≥0} (hs : s ≤ T) :
    let uCut := fun x τ ↦ ψ x • u x τ
    let BCut := fun x τ ↦ ψ x • B x τ
    let γc := clampedDetFlow uCut T x₀
    let τ_r := exitStoppingTime T γ r₀ Xc
    let R_stop := stoppedProcess (fun s ω ↦ Xε s ω - γc s - ε • η s ω) τ_r
    let a_stop : Fin d → ℝ≥0 → Ω₀ → ℝ := fun i s ω ↦
      if (s : WithTop ℝ≥0) ≤ τ_r ω then localRemDrift u uCut T x₀ ε Xε η i s ω else 0
    let d_stop : Fin d → Fin m → ℝ≥0 → Ω₀ → ℝ := fun i k s ω ↦
      if (s : WithTop ℝ≥0) ≤ τ_r ω then localRemDiff uCut B BCut T x₀ ε Xε η i k s ω else 0
    let E₁ : ℝ := Real.exp ((d : ℝ) * hcut.Ku * (T : ℝ))
    let C₄ : ℝ := E₁ ^ 4 * ((d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * hcut.Bmax ^ 2 * (T : ℝ)) ^ 2)
    ∑ i : Fin d, ((∫ ω, (a_stop i s ω) ^ 2 ∂P) + ∑ k : Fin m, ∫ ω, (d_stop i k s ω) ^ 2 ∂P) ≤
      (d : ℝ) * (2 * (hcut.Mu / 2) ^ 2 * C₄ +
        (m : ℝ) * hcut.LB ^ 2 * (Real.sqrt C₄ + 1)) * ε ^ 4 +
      (d : ℝ) * (2 * hcut.Ku ^ 2) * ∫ ω, ‖R_stop s ω‖ ^ 2 ∂P := by
  intro uCut BCut γc τ_r R_stop a_stop d_stop E₁ C₄
  let R : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) := fun s ω ↦ Xε s ω - γc s - ε • η s ω
  let ℱ_aug := ℱ.ambientNullAugmentation P
  let γp : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) :=
    fun s _ ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s)
  let X_stop := stoppedProcess Xc τ_r
  let γ_stop := stoppedProcess γp τ_r
  have hE1_nn : 0 ≤ E₁ := Real.exp_nonneg _
  have hbdg4_nn : 0 ≤ bdgConst 4 := bdgConst_nonneg 4
  have hC4_nn : 0 ≤ C₄ := by positivity
  have hs_icc : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
  have hproj_s : (Set.projIcc 0 (T : ℝ) T.coe_nonneg s : ℝ) = (s : ℝ) :=
    congrArg Subtype.val (Set.projIcc_of_mem T.coe_nonneg hs_icc)
  obtain ⟨hY4_int, hY4_le⟩ := hmom4 s hs
  have hY2_int : Integrable (fun ω ↦ ‖X_stop s ω - γ_stop s ω‖ ^ 2) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖X_stop s ω - γ_stop s ω‖ ^ 2) P :=
      ((((hX_stop_sa s).sub (hγ_stop_sa s)).mono (ℱ_aug.le s)).aestronglyMeasurable.norm).pow 2
    exact (hY4_int.add (integrable_const (1 : ℝ))).mono' hmeas (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply, X_stop, γ_stop, τ_r, γp]
      nlinarith [sq_nonneg (‖stoppedProcess Xc (exitStoppingTime T γ r₀ Xc) s ω -
        stoppedProcess (fun (s : ℝ≥0) _ ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s))
          (exitStoppingTime T γ r₀ Xc) s ω‖ ^ 2 - 1)])
  have hY2_le : ∫ ω, ‖X_stop s ω - γ_stop s ω‖ ^ 2 ∂P ≤ (Real.sqrt C₄ + 1) * ε ^ 2 :=
    integral_sq_le_sqrt_mul_of_integral_pow_four_le (fun _ ↦ norm_nonneg _) hC4_nn hY4_int
      hY4_le hY2_int
  have hR2_int : Integrable (fun ω ↦ ‖R_stop s ω‖ ^ 2) P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ ((hR_stop_ito i).memLp_X s).integrable_sq
  have ha_pt (i : Fin d) : ∀ᵐ ω ∂P, (a_stop i s ω) ^ 2 ≤
      2 * (hcut.Mu / 2) ^ 2 * ‖X_stop s ω - γ_stop s ω‖ ^ 4 +
      2 * hcut.Ku ^ 2 * ‖R_stop s ω‖ ^ 2 := by
    filter_upwards [hXc_ind] with ω hω_eq
    by_cases hle : (s : WithTop ℝ≥0) ≤ τ_r ω
    · have hXst : X_stop s ω = Xc s ω := stoppedProcess_eq_of_le hle
      have hγst : γ_stop s ω = γ (s : ℝ) := by
        dsimp only [γ_stop]; rw [stoppedProcess_eq_of_le hle]; simp [γp, hproj_s]
      have hRst : R_stop s ω = R s ω := stoppedProcess_eq_of_le hle
      have hXeq : Xε s ω = X_stop s ω := by rw [hXst, hω_eq s]
      have hdist : ‖Xc s ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s)‖ ≤ r₀ :=
        norm_sub_le_of_le_exitStoppingTime T (isLocalDetTrajectory_iff.mp hγ).2.1 hr₀_pos.le
          hXc_cont (fun ω' ↦ by rw [hXc_init ω', hγ0]) hle
      have hψ1 : ψ (Xc s ω) = 1 :=
        (hγ_int_K (s : ℝ) hs_icc (Xc s ω)
          (by simpa only [hproj_s] using mem_closedBall_iff_norm.mpr hdist)).2.2
      have hu_eq : smallNoiseDrift u T s (Xε s ω) =
          smallNoiseDrift uCut T s (X_stop s ω) := by
        ext j
        simp only [smallNoiseDrift_apply, uCut, hXeq, hXst, PiLp.smul_apply, smul_eq_mul,
          hψ1, one_mul]
      have hlin : linearizedDrift uCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) =
          fderiv ℝ (fun z ↦ uCut z (s : ℝ)) (γc s) (η s ω) := by
        rw [linearizedDrift_def, variationalGen_of_mem uCut T.coe_nonneg 0 x₀ hs_icc,
          jacMatrix_mulVec, ← hγc_flow (s : ℝ) hs_icc]
      have hγc_s : γc s = γ_stop s ω := (hγc_eq s hs).trans hγst.symm
      have hlin_sub : fderiv ℝ (fun z ↦ uCut z (s : ℝ)) (γc s) (R_stop s ω) =
          fderiv ℝ (fun z ↦ uCut z (s : ℝ)) (γc s) (X_stop s ω - γ_stop s ω) -
          ε • fderiv ℝ (fun z ↦ uCut z (s : ℝ)) (γc s) (η s ω) := by
        have hR_de : R_stop s ω = X_stop s ω - γ_stop s ω - ε • η s ω := by
          rw [hRst]; simp only [R, hXeq, hγc_s]
        rw [hR_de, map_sub, map_smul]
      have hvec : smallNoiseDrift uCut T s (X_stop s ω) - smallNoiseDrift uCut T s (γc s) -
          ε • linearizedDrift uCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) =
          (uCut (X_stop s ω) (s : ℝ) - uCut (γc s) (s : ℝ) -
            fderiv ℝ (fun z ↦ uCut z (s : ℝ)) (γc s) (X_stop s ω - γ_stop s ω)) +
          fderiv ℝ (fun z ↦ uCut z (s : ℝ)) (γc s) (R_stop s ω) := by
        rw [smallNoiseDrift_def, smallNoiseDrift_def, hproj_s, hlin, hlin_sub]; abel
      have hnorm_a : |a_stop i s ω| ≤
          (hcut.Mu / 2) * ‖X_stop s ω - γ_stop s ω‖ ^ 2 + hcut.Ku * ‖R_stop s ω‖ := by
        have hcoord_eq : a_stop i s ω =
            (smallNoiseDrift uCut T s (X_stop s ω) - smallNoiseDrift uCut T s (γc s) -
              ε • linearizedDrift uCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω)) i := by
          simp only [a_stop, ite_eq_left hle, localRemDrift, hu_eq, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul]; rfl
        have h1 : |a_stop i s ω| ≤
            ‖smallNoiseDrift uCut T s (X_stop s ω) - smallNoiseDrift uCut T s (γc s) -
              ε • linearizedDrift uCut 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω)‖ := by
          rw [hcoord_eq]
          exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ i)
        rw [hvec, hγc_s] at h1
        exact h1.trans ((norm_add_le _ _).trans (add_le_add
          (hcut.u_taylor_remainder hs_icc (X_stop s ω) (γ_stop s ω))
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hcut.fderiv_u_norm_le (γ_stop s ω) (s : ℝ) hs_icc)
              (norm_nonneg _)))))
      calc (a_stop i s ω) ^ 2 = |a_stop i s ω| ^ 2 := (sq_abs _).symm
        _ ≤ ((hcut.Mu / 2) * ‖X_stop s ω - γ_stop s ω‖ ^ 2 +
              hcut.Ku * ‖R_stop s ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hnorm_a 2
        _ ≤ 2 * (hcut.Mu / 2) ^ 2 * ‖X_stop s ω - γ_stop s ω‖ ^ 4 +
              2 * hcut.Ku ^ 2 * ‖R_stop s ω‖ ^ 2 := add_sq_le.trans_eq (by ring)
    · dsimp only [a_stop]; rw [ite_eq_right hle, sq, mul_zero]; positivity
  have ha_bound (i : Fin d) : ∫ ω, (a_stop i s ω) ^ 2 ∂P ≤
      2 * (hcut.Mu / 2) ^ 2 * C₄ * ε ^ 4 +
      2 * hcut.Ku ^ 2 * ∫ ω, ‖R_stop s ω‖ ^ 2 ∂P := by
    have ha_sq_int : Integrable (fun ω ↦ (a_stop i s ω) ^ 2) P :=
      ((hY4_int.const_mul _).add (hR2_int.const_mul _)).mono'
        ((((((hR_stop_ito i).brownianIntegrable_drift.isStronglyPredictable.stronglyAdapted
          s).mono (ℱ_aug.le s)).aestronglyMeasurable).pow 2))
        ((ha_pt i).mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    calc ∫ ω, (a_stop i s ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (hcut.Mu / 2) ^ 2 * ‖X_stop s ω - γ_stop s ω‖ ^ 4 +
            2 * hcut.Ku ^ 2 * ‖R_stop s ω‖ ^ 2) ∂P :=
          integral_mono_ae ha_sq_int ((hY4_int.const_mul _).add (hR2_int.const_mul _)) (ha_pt i)
      _ = 2 * (hcut.Mu / 2) ^ 2 * ∫ ω, ‖X_stop s ω - γ_stop s ω‖ ^ 4 ∂P +
            2 * hcut.Ku ^ 2 * ∫ ω, ‖R_stop s ω‖ ^ 2 ∂P := by
          rw [integral_add (hY4_int.const_mul _) (hR2_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (hcut.Mu / 2) ^ 2 * C₄ * ε ^ 4 +
            2 * hcut.Ku ^ 2 * ∫ ω, ‖R_stop s ω‖ ^ 2 ∂P := by
          have hle4 := mul_le_mul_of_nonneg_left hY4_le
            (by positivity : 0 ≤ 2 * (hcut.Mu / 2) ^ 2)
          linarith
  have hd_pt (i : Fin d) (k : Fin m) : ∀ᵐ ω ∂P, (d_stop i k s ω) ^ 2 ≤
      ε ^ 2 * hcut.LB ^ 2 * ‖X_stop s ω - γ_stop s ω‖ ^ 2 := by
    filter_upwards [hXc_ind] with ω hω_eq
    by_cases hle : (s : WithTop ℝ≥0) ≤ τ_r ω
    · have hXst : X_stop s ω = Xc s ω := stoppedProcess_eq_of_le hle
      have hγst : γ_stop s ω = γ (s : ℝ) := by
        dsimp only [γ_stop]; rw [stoppedProcess_eq_of_le hle]; simp [γp, hproj_s]
      have hXeq : Xε s ω = X_stop s ω := by rw [hXst, hω_eq s]
      have hdist : ‖Xc s ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s)‖ ≤ r₀ :=
        norm_sub_le_of_le_exitStoppingTime T (isLocalDetTrajectory_iff.mp hγ).2.1 hr₀_pos.le
          hXc_cont (fun ω' ↦ by rw [hXc_init ω', hγ0]) hle
      have hψ1 : ψ (Xc s ω) = 1 :=
        (hγ_int_K (s : ℝ) hs_icc (Xc s ω)
          (by simpa only [hproj_s] using mem_closedBall_iff_norm.mpr hdist)).2.2
      have hB_eq : smallNoiseDiff B T ε s (Xε s ω) i k =
          smallNoiseDiff BCut T ε s (X_stop s ω) i k := by
        simp only [smallNoiseDiff_apply, BCut, hXeq, hXst, Matrix.smul_apply, smul_eq_mul,
          hψ1, one_mul]
      have h1 : |d_stop i k s ω| ≤ |ε| * hcut.LB * ‖X_stop s ω - γ_stop s ω‖ := by
        dsimp only [d_stop]; rw [ite_eq_left hle]; dsimp only [localRemDiff]; rw [hB_eq]
        simp only [smallNoiseDiff_apply, linearizedDiff_apply, hproj_s]
        rw [hdet_eq hs_icc, ← hγst, ← mul_sub, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hcut.B_entry_lip (s : ℝ) hs_icc (X_stop s ω) (γ_stop s ω) i k) (abs_nonneg _)
      calc (d_stop i k s ω) ^ 2 = |d_stop i k s ω| ^ 2 := (sq_abs _).symm
        _ ≤ (|ε| * hcut.LB * ‖X_stop s ω - γ_stop s ω‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ε ^ 2 * hcut.LB ^ 2 * ‖X_stop s ω - γ_stop s ω‖ ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]
    · dsimp only [d_stop]; rw [ite_eq_right hle, sq, mul_zero]; positivity
  have hd_bound (i : Fin d) (k : Fin m) : ∫ ω, (d_stop i k s ω) ^ 2 ∂P ≤
      hcut.LB ^ 2 * (Real.sqrt C₄ + 1) * ε ^ 4 := by
    have hd_sq_int : Integrable (fun ω ↦ (d_stop i k s ω) ^ 2) P :=
      (hY2_int.const_mul _).mono'
        (((((((hR_stop_ito i).brownianIntegrable_diff k).isStronglyPredictable.stronglyAdapted
          s).mono (ℱ_aug.le s)).aestronglyMeasurable).pow 2))
        ((hd_pt i k).mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    calc ∫ ω, (d_stop i k s ω) ^ 2 ∂P
        ≤ ε ^ 2 * hcut.LB ^ 2 * ∫ ω, ‖X_stop s ω - γ_stop s ω‖ ^ 2 ∂P := by
          rw [← integral_const_mul]
          exact integral_mono_ae hd_sq_int (hY2_int.const_mul _) (hd_pt i k)
      _ ≤ ε ^ 2 * hcut.LB ^ 2 * ((Real.sqrt C₄ + 1) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hY2_le (by positivity)
      _ = hcut.LB ^ 2 * (Real.sqrt C₄ + 1) * ε ^ 4 := by ring
  calc ∑ i : Fin d, ((∫ ω, (a_stop i s ω) ^ 2 ∂P) + ∑ k : Fin m, ∫ ω, (d_stop i k s ω) ^ 2 ∂P)
      ≤ ∑ _ : Fin d, ((2 * (hcut.Mu / 2) ^ 2 * C₄ * ε ^ 4 +
          2 * hcut.Ku ^ 2 * ∫ ω, ‖R_stop s ω‖ ^ 2 ∂P) +
          (m : ℝ) * (hcut.LB ^ 2 * (Real.sqrt C₄ + 1) * ε ^ 4)) :=
        Finset.sum_le_sum fun i _ ↦ add_le_add (ha_bound i)
          ((Finset.sum_le_sum fun k _ ↦ hd_bound i k).trans_eq (by simp))
    _ = (d : ℝ) * (2 * (hcut.Mu / 2) ^ 2 * C₄ +
          (m : ℝ) * hcut.LB ^ 2 * (Real.sqrt C₄ + 1)) * ε ^ 4 +
        (d : ℝ) * (2 * hcut.Ku ^ 2) * ∫ ω, ‖R_stop s ω‖ ^ 2 ∂P := by simp; ring

private lemma stopped_remainder_sq_le
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀} [IsProbabilityMeasure P]
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hcut : SmoothSmallNoiseFlowData d m (fun x τ ↦ ψ x • u x τ)
      (fun x τ ↦ ψ x • B x τ) (T : ℝ))
    (hγ_int_K : ∀ s ∈ Icc 0 (T : ℝ), ∀ z ∈ closedBall (γ s) r₀,
      z ∈ interior (ψ ⁻¹' {1}) ∧ z ∈ Ω ∧ ψ z = 1)
    (ε : ℝ) (Xε η Xc : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hXε : IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε)
    (hη : IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀ η)
    (hXc_ad : Adapted (ℱ.ambientNullAugmentation P) Xc)
    (hXc_cont : ∀ ω, Continuous (fun t ↦ Xc t ω))
    (hXc_init : ∀ ω, Xc 0 ω = x₀) (hXc_ind : Xc ≡ᵐ[P] Xε)
    (hdet_eq : EqOn (detFlow (fun x τ ↦ ψ x • u x τ) 0 (T : ℝ) 0 x₀) γ (Icc 0 (T : ℝ)))
    (hγ0 : γ 0 = x₀)
    (hγc_eq : ∀ s ≤ T, clampedDetFlow (fun x τ ↦ ψ x • u x τ) T x₀ s = γ (s : ℝ))
    (hγc_flow : ∀ t ∈ Icc 0 (T : ℝ),
      clampedDetFlow (fun x τ ↦ ψ x • u x τ) T x₀ t =
        detFlow (fun x τ ↦ ψ x • u x τ) 0 (T : ℝ) 0 x₀ t)
    (hτ_stop : IsStoppingTime (ℱ.ambientNullAugmentation P) (exitStoppingTime T γ r₀ Xc))
    (hmom4 : ∀ t ≤ T,
      Integrable (fun ω ↦ ‖stoppedProcess Xc (exitStoppingTime T γ r₀ Xc) t ω -
        stoppedProcess (fun (s : ℝ≥0) _ ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s))
          (exitStoppingTime T γ r₀ Xc) t ω‖ ^ 4) P ∧
      ∫ ω, ‖stoppedProcess Xc (exitStoppingTime T γ r₀ Xc) t ω -
        stoppedProcess (fun (s : ℝ≥0) _ ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s))
          (exitStoppingTime T γ r₀ Xc) t ω‖ ^ 4 ∂P ≤
        (Real.exp ((d : ℝ) * hcut.Ku * (T : ℝ))) ^ 4 *
          ((d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * hcut.Bmax ^ 2 * (T : ℝ)) ^ 2) * ε ^ 4)
    {t : ℝ≥0} (ht : t ≤ T) :
    let uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) := fun x τ ↦ ψ x • u x τ
    let γc := clampedDetFlow uCut T x₀
    let τ_r := exitStoppingTime T γ r₀ Xc
    let R : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) := fun s ω ↦ Xε s ω - γc s - ε • η s ω
    let R_stop := stoppedProcess R τ_r
    let E₁ : ℝ := Real.exp ((d : ℝ) * hcut.Ku * (T : ℝ))
    let C₄ : ℝ := E₁ ^ 4 * ((d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * hcut.Bmax ^ 2 * (T : ℝ)) ^ 2)
    let C_pre : ℝ := 3 * ((T : ℝ) + (m : ℝ))
    let C_src : ℝ := C_pre * (d : ℝ) *
      (2 * (hcut.Mu / 2) ^ 2 * C₄ + (m : ℝ) * hcut.LB ^ 2 * (Real.sqrt C₄ + 1))
    let C_gr : ℝ := C_pre * (d : ℝ) * (2 * hcut.Ku ^ 2)
    Integrable (fun ω ↦ ‖R_stop t ω‖ ^ 2) P ∧
      ∫ ω, ‖R_stop t ω‖ ^ 2 ∂P ≤ C_src * (T : ℝ) * Real.exp (C_gr * (T : ℝ)) * ε ^ 4 := by
  intro uCut γc τ_r R R_stop E₁ C₄ C_pre C_src C_gr
  let BCut : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ := fun x τ ↦ ψ x • B x τ
  let ℱ_aug := ℱ.ambientNullAugmentation P
  let hW_aug := isFilteredIndepPreBrownian_ambientNullAugmentation hW
  let γp : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) :=
    fun s _ ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s)
  let X_stop := stoppedProcess Xc τ_r
  let γ_stop := stoppedProcess γp τ_r
  let a_stop : Fin d → ℝ≥0 → Ω₀ → ℝ := fun i s ω ↦
    if (s : WithTop ℝ≥0) ≤ τ_r ω then localRemDrift u uCut T x₀ ε Xε η i s ω else 0
  let d_stop : Fin d → Fin m → ℝ≥0 → Ω₀ → ℝ := fun i k s ω ↦
    if (s : WithTop ℝ≥0) ≤ τ_r ω then localRemDiff uCut B BCut T x₀ ε Xε η i k s ω else 0
  have hE1_nn : 0 ≤ E₁ := Real.exp_nonneg _
  have hbdg4_nn : 0 ≤ bdgConst 4 := bdgConst_nonneg 4
  have hC4_nn : 0 ≤ C₄ := by positivity
  have hR_stop_ito (i : Fin d) :
      IsMultiItoProcess ℱ_aug W P hW_aug.coord_isFilteredPreBrownianReal
        (fun s ω ↦ R_stop s ω i) (fun _ ↦ 0) (a_stop i) (d_stop i) := by
    have hR_ito := isMultiItoProcess_localRemainder_coord hW_cont hdata hγ hr₀_pos hcut hγ_int_K
      ε hXε hη i
    have hR_aug := isMultiItoProcess_ambientNullAugmentation (hW := hW) hW_cont hR_ito
    exact isMultiItoProcess_stoppedProcess hW_cont hR_aug hτ_stop
  have hR_stop_int : Integrable (fun ω ↦ ‖R_stop t ω‖ ^ 2) P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦ ((hR_stop_ito i).memLp_X t).integrable_sq
  have hproj_cont : Continuous fun s : ℝ≥0 ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s : ℝ) :=
    (continuous_subtype_val.comp continuous_projIcc).comp NNReal.continuous_coe
  have hγ_proj_cont : Continuous fun s : ℝ≥0 ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s) :=
    (isLocalDetTrajectory_iff.mp hγ).2.1.comp_continuous hproj_cont
      fun s ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ)).2
  have hXc_sa : StronglyAdapted ℱ_aug Xc := fun u ↦ (hXc_ad u).stronglyMeasurable
  have hγp_sa : StronglyAdapted ℱ_aug γp := fun _ ↦ stronglyMeasurable_const
  have hX_stop_sa : StronglyAdapted ℱ_aug X_stop := hXc_sa.stoppedProcess hXc_cont hτ_stop
  have hγ_stop_sa : StronglyAdapted ℱ_aug γ_stop :=
    hγp_sa.stoppedProcess (fun _ ↦ hγ_proj_cont) hτ_stop
  let φ : ℝ → ℝ := fun r ↦ ∫ ω, ‖R_stop r.toNNReal ω‖ ^ 2 ∂P
  have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) :=
    continuousOn_integral_norm_sq_Icc hW_cont hR_stop_ito T
  have hφ_ineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      φ r ≤ C_src * (T : ℝ) * ε ^ 4 + C_gr * ∫ v in (0 : ℝ)..r, φ v := by
    intro r hr
    let s₀ : ℝ≥0 := r.toNNReal
    have hs₀_coe : (s₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have hs₀_le : s₀ ≤ T := by rw [← NNReal.coe_le_coe, hs₀_coe]; exact hr.2
    have hito := IsMultiItoProcess.integral_sum_sq_zero_init_le hW_cont hR_stop_ito (t := s₀)
      (T := T) hs₀_le
    have htime : ∫ s, (∑ i : Fin d, ((∫ ω, (a_stop i s ω) ^ 2 ∂P) +
        ∑ k : Fin m, ∫ ω, (d_stop i k s ω) ^ 2 ∂P)) ∂(timeMeasure s₀) =
        ∫ v in (0 : ℝ)..r, (∑ i : Fin d, ((∫ ω, (a_stop i v.toNNReal ω) ^ 2 ∂P) +
          ∑ k : Fin m, ∫ ω, (d_stop i k v.toNNReal ω) ^ 2 ∂P)) := by
      rw [intervalIntegral.integral_of_le hr.1, ← hs₀_coe, ← map_coe_timeMeasure s₀,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
      simp only [timeMeasure_def, Real.toNNReal_coe]
    have hint_le : ∫ v in (0 : ℝ)..r, (∑ i : Fin d, ((∫ ω, (a_stop i v.toNNReal ω) ^ 2 ∂P) +
        ∑ k : Fin m, ∫ ω, (d_stop i k v.toNNReal ω) ^ 2 ∂P)) ≤
        ∫ v in (0 : ℝ)..r, ((d : ℝ) * (2 * (hcut.Mu / 2) ^ 2 * C₄ +
          (m : ℝ) * hcut.LB ^ 2 * (Real.sqrt C₄ + 1)) * ε ^ 4 +
          (d : ℝ) * (2 * hcut.Ku ^ 2) * φ v) := by
      have hint_l : IntervalIntegrable (fun v : ℝ ↦ ∑ i : Fin d,
          ((∫ ω, (a_stop i v.toNNReal ω) ^ 2 ∂P) +
            ∑ k : Fin m, ∫ ω, (d_stop i k v.toNNReal ω) ^ 2 ∂P)) volume 0 r := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1, ← hs₀_coe]
        change Integrable _ (volume.restrict (Ioc (0 : ℝ) s₀))
        rw [← map_coe_timeMeasure s₀,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
        simp only [Function.comp_def, Real.toNNReal_coe]
        exact integrable_finsetSum Finset.univ fun i _ ↦
          (((hR_stop_ito i).brownianIntegrable_drift.memLp_timeMeasure
            s₀).integrable_sq.integral_prod_left).add
            (integrable_finsetSum Finset.univ fun k _ ↦
              (((hR_stop_ito i).brownianIntegrable_diff k).memLp_timeMeasure
                s₀).integrable_sq.integral_prod_left)
      refine intervalIntegral.integral_mono_on hr.1 hint_l
        ((continuousOn_const.add ((hφ_cont.mono
          (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ hr)).const_mul _)).intervalIntegrable)
        fun v hv ↦ ?_
      have hv_le : v.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal v hv.1]; exact hv.2.trans hr.2
      exact stopped_remainder_step_le (hW := hW) hγ hr₀_pos hcut hγ_int_K ε Xε η Xc
        hXc_cont hXc_init hXc_ind hdet_eq hγ0 hγc_eq hγc_flow hmom4 hX_stop_sa
        hγ_stop_sa hR_stop_ito hv_le
    have hint_r : ∫ v in (0 : ℝ)..r, ((d : ℝ) * (2 * (hcut.Mu / 2) ^ 2 * C₄ +
        (m : ℝ) * hcut.LB ^ 2 * (Real.sqrt C₄ + 1)) * ε ^ 4 +
        (d : ℝ) * (2 * hcut.Ku ^ 2) * φ v) ≤
        ((d : ℝ) * (2 * (hcut.Mu / 2) ^ 2 * C₄ +
          (m : ℝ) * hcut.LB ^ 2 * (Real.sqrt C₄ + 1)) * ε ^ 4) * (T : ℝ) +
        (d : ℝ) * (2 * hcut.Ku ^ 2) * ∫ v in (0 : ℝ)..r, φ v := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (((hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl,
          T.coe_nonneg⟩ hr)).const_mul _).intervalIntegrable),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
      refine add_le_add ?_ le_rfl
      rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hr.2 (by positivity)
    calc φ r = ∫ ω, ‖R_stop s₀ ω‖ ^ 2 ∂P := rfl
      _ ≤ C_pre * ∫ v in (0 : ℝ)..r, (∑ i : Fin d, ((∫ ω, (a_stop i v.toNNReal ω) ^ 2 ∂P) +
            ∑ k : Fin m, ∫ ω, (d_stop i k v.toNNReal ω) ^ 2 ∂P)) := by
          rw [← htime]; simpa only [C_pre, Fintype.card_fin] using hito
      _ ≤ C_pre * (((d : ℝ) * (2 * (hcut.Mu / 2) ^ 2 * C₄ +
            (m : ℝ) * hcut.LB ^ 2 * (Real.sqrt C₄ + 1)) * ε ^ 4) * (T : ℝ) +
            (d : ℝ) * (2 * hcut.Ku ^ 2) * ∫ v in (0 : ℝ)..r, φ v) :=
          mul_le_mul_of_nonneg_left (hint_le.trans hint_r) (by positivity)
      _ = C_src * (T : ℝ) * ε ^ 4 + C_gr * ∫ v in (0 : ℝ)..r, φ v := by
        simp only [C_src, C_gr]; ring
  have ht_icc : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hgr_t := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (by positivity) hφ_ineq
    (t : ℝ) ht_icc
  have hφt : φ (t : ℝ) = ∫ ω, ‖R_stop t ω‖ ^ 2 ∂P := by simp [φ]
  rw [hφt, sub_zero] at hgr_t
  exact ⟨hR_stop_int, (hgr_t.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht_icc.2 (by positivity))) (by positivity))).trans_eq (by ring)⟩

private lemma exit_tail_remainder_sq_le
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀} [IsProbabilityMeasure P]
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {u uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B BCut : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    {R₀ C_X C_η C₈ r₀ : ℝ}
    (hCX_nn : 0 ≤ C_X) (hCη_nn : 0 ≤ C_η) (hr₀_pos : 0 < r₀) (hC8_nn : 0 ≤ C₈)
    (hX_pow4 : ∀ (x₀ : EuclideanSpace ℝ (Fin d)), ‖x₀‖ ≤ R₀ → ∀ (ε : ℝ)
      (Xε : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)),
      IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
      ∀ t ≤ T, Integrable (fun ω ↦ ‖Xε t ω‖ ^ 4) P ∧ ∫ ω, ‖Xε t ω‖ ^ 4 ∂P ≤ C_X * (1 + ε ^ 4))
    (hη_pow4 : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)),
      IsLinearizedDisplacement ℱ W P hW uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀ η →
      ∀ t ≤ T, Integrable (fun ω ↦ ‖η t ω‖ ^ 4) P ∧ ∫ ω, ‖η t ω‖ ^ 4 ∂P ≤ C_η)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_le : ‖x₀‖ ≤ R₀)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {τ_r : Ω₀ → WithTop ℝ≥0}
    (hτ_stop : IsStoppingTime (ℱ.ambientNullAugmentation P) τ_r)
    {ε : ℝ} (hε1 : |ε| ≤ 1)
    (hP_exit : P.real {ω | τ_r ω ≤ (T : WithTop ℝ≥0)} ≤ C₈ / r₀ ^ 8 * ε ^ 8)
    {Xε η : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hXε : IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε)
    (hη_cut : IsLinearizedDisplacement ℱ W P hW uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀ η)
    {t : ℝ≥0} (ht : t ≤ T) (hγt_le : ‖γ (t : ℝ)‖ ≤ R₀) :
    let A : Set Ω₀ := {ω | τ_r ω ≤ (T : WithTop ℝ≥0)}
    let R_raw : Ω₀ → EuclideanSpace ℝ (Fin d) := fun ω ↦ Xε t ω - γ (t : ℝ) - ε • η t ω
    let C_R4 : ℝ := 64 * (2 * C_X + R₀ ^ 4 + C_η)
    ∫ ω in A, ‖R_raw ω‖ ^ 2 ∂P ≤ (C_R4 / 2 + C₈ / (2 * r₀ ^ 8)) * ε ^ 4 := by
  intro A R_raw C_R4
  have hA_meas : MeasurableSet A := (ℱ.ambientNullAugmentation P |>.le T) A (hτ_stop T)
  have hR_raw_memLp : MemLp R_raw 2 P :=
    ((hXε.memLp t).sub (memLp_const _)).sub ((hη_cut.memLp t).const_smul ε)
  have hR_raw_2_int : Integrable (fun ω ↦ ‖R_raw ω‖ ^ 2) P := hR_raw_memLp.norm.integrable_sq
  by_cases hε0 : ε = 0
  · subst hε0
    have hPA0 : P A = 0 := by
      have hpr : P.real A ≤ 0 := by
        simpa only [pow_zero, zero_pow (by decide : 8 ≠ 0), mul_zero] using hP_exit
      by_contra hne
      have hpos : 0 < P.real A := ENNReal.toReal_pos hne (measure_ne_top P A)
      linarith
    simp only [Measure.restrict_eq_zero.mpr hPA0, integral_zero_measure]
    positivity
  · obtain ⟨hX4_int, hX4_le⟩ := hX_pow4 x₀ hx₀_le ε Xε hXε t ht
    obtain ⟨hη4_int, hη4_le⟩ := hη_pow4 x₀ η hη_cut t ht
    have hpt4 (ω : Ω₀) :
        ‖R_raw ω‖ ^ 4 ≤ 64 * (‖Xε t ω‖ ^ 4 + ‖γ (t : ℝ)‖ ^ 4 + ‖η t ω‖ ^ 4) := by
      have htri : ‖R_raw ω‖ ≤ ‖Xε t ω‖ + ‖γ (t : ℝ)‖ + ‖η t ω‖ := by
        have h1 : ‖R_raw ω‖ ≤ ‖Xε t ω - γ (t : ℝ)‖ + ‖ε • η t ω‖ := norm_sub_le _ _
        have h2 : ‖Xε t ω - γ (t : ℝ)‖ ≤ ‖Xε t ω‖ + ‖γ (t : ℝ)‖ := norm_sub_le _ _
        have h3 : ‖ε • η t ω‖ ≤ ‖η t ω‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) hε1
        linarith
      have hpow24 : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b ↦ by
        nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2)]
      have h64 : (‖Xε t ω‖ + ‖γ (t : ℝ)‖ + ‖η t ω‖) ^ 4 ≤
          64 * (‖Xε t ω‖ ^ 4 + ‖γ (t : ℝ)‖ ^ 4 + ‖η t ω‖ ^ 4) := by
        have hA := hpow24 (‖Xε t ω‖ + ‖γ (t : ℝ)‖) ‖η t ω‖
        have hB := hpow24 ‖Xε t ω‖ ‖γ (t : ℝ)‖
        have hη0 : 0 ≤ ‖η t ω‖ ^ 4 := by positivity
        linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans h64
    have hR4_int : Integrable (fun ω ↦ ‖R_raw ω‖ ^ 4) P :=
      (((hX4_int.add (integrable_const (‖γ (t : ℝ)‖ ^ 4))).add hη4_int).const_mul 64).mono'
        (hR_raw_memLp.aestronglyMeasurable.norm.pow 4)
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt4 ω)
    have hε4_le1 : ε ^ 4 ≤ 1 := by
      have h1 : ε ^ 2 ≤ 1 := by
        have := abs_le.mp hε1
        nlinarith
      nlinarith [sq_nonneg ε]
    have hR4_bound : ∫ ω, ‖R_raw ω‖ ^ 4 ∂P ≤ C_R4 := by
      have hγ4 : ‖γ (t : ℝ)‖ ^ 4 ≤ R₀ ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) hγt_le 4
      have hc_int : Integrable (fun _ : Ω₀ ↦ ‖γ (t : ℝ)‖ ^ 4) P :=
        integrable_const (‖γ (t : ℝ)‖ ^ 4)
      have hsum_int : Integrable
          (fun ω ↦ 64 * (‖Xε t ω‖ ^ 4 + ‖γ (t : ℝ)‖ ^ 4 + ‖η t ω‖ ^ 4)) P :=
        ((hX4_int.add hc_int).add hη4_int).const_mul 64
      have hint_le : ∫ ω, ‖R_raw ω‖ ^ 4 ∂P ≤
          64 * (∫ ω, ‖Xε t ω‖ ^ 4 ∂P + ‖γ (t : ℝ)‖ ^ 4 + ∫ ω, ‖η t ω‖ ^ 4 ∂P) := by
        have hia1 : ∫ ω, (‖Xε t ω‖ ^ 4 + ‖γ (t : ℝ)‖ ^ 4) + ‖η t ω‖ ^ 4 ∂P =
            ∫ ω, (‖Xε t ω‖ ^ 4 + ‖γ (t : ℝ)‖ ^ 4) ∂P + ∫ ω, ‖η t ω‖ ^ 4 ∂P :=
          integral_add (hX4_int.add hc_int) hη4_int
        have hia2 : ∫ ω, ‖Xε t ω‖ ^ 4 + ‖γ (t : ℝ)‖ ^ 4 ∂P =
            ∫ ω, ‖Xε t ω‖ ^ 4 ∂P + ‖γ (t : ℝ)‖ ^ 4 := by
          rw [integral_add hX4_int hc_int, integral_const, probReal_univ, one_smul]
        refine (integral_mono hR4_int hsum_int hpt4).trans_eq ?_
        rw [integral_const_mul, hia1, hia2]
      have hCX_le : ∫ ω, ‖Xε t ω‖ ^ 4 ∂P ≤ 2 * C_X :=
        hX4_le.trans ((mul_le_mul_of_nonneg_left (by linarith : 1 + ε ^ 4 ≤ 2)
          hCX_nn).trans_eq (by ring))
      exact hint_le.trans (by dsimp only [C_R4]; linarith)
    have hpt2 (ω : Ω₀) : ‖R_raw ω‖ ^ 2 ≤ (ε ^ 4 / 2) * ‖R_raw ω‖ ^ 4 + (2 * ε ^ 4)⁻¹ := by
      have hsq : 0 ≤ (ε ^ 2 * ‖R_raw ω‖ ^ 2 - (ε ^ 2)⁻¹) ^ 2 := sq_nonneg _
      have hne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0
      have h0 : 0 ≤ ε ^ 4 * ‖R_raw ω‖ ^ 4 - 2 * ‖R_raw ω‖ ^ 2 + (ε ^ 4)⁻¹ := by
        calc 0 ≤ (ε ^ 2 * ‖R_raw ω‖ ^ 2 - (ε ^ 2)⁻¹) ^ 2 := hsq
          _ = ε ^ 4 * ‖R_raw ω‖ ^ 4 - 2 * ‖R_raw ω‖ ^ 2 + (ε ^ 4)⁻¹ := by field_simp; ring
      have hinv : (ε ^ 4)⁻¹ = 2 * (2 * ε ^ 4)⁻¹ := by field_simp
      linarith
    have hrhs_int : IntegrableOn
        (fun ω ↦ (ε ^ 4 / 2) * ‖R_raw ω‖ ^ 4 + (2 * ε ^ 4)⁻¹) A P :=
      (hR4_int.integrableOn.const_mul _).add integrableOn_const
    have h_intA : ∫ ω in A, ‖R_raw ω‖ ^ 2 ∂P ≤
        (ε ^ 4 / 2) * C_R4 + (2 * ε ^ 4)⁻¹ * ((C₈ / r₀ ^ 8) * ε ^ 8) := by
      have h1 : ∫ ω in A, ‖R_raw ω‖ ^ 2 ∂P ≤
          (ε ^ 4 / 2) * ∫ ω in A, ‖R_raw ω‖ ^ 4 ∂P + (2 * ε ^ 4)⁻¹ * P.real A := by
        refine (setIntegral_mono_on hR_raw_2_int.integrableOn hrhs_int hA_meas
          fun ω _ ↦ hpt2 ω).trans_eq ?_
        rw [integral_add (hR4_int.integrableOn.const_mul _) integrableOn_const,
          integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (P.real A)]
      have h2 : ∫ ω in A, ‖R_raw ω‖ ^ 4 ∂P ≤ C_R4 :=
        (setIntegral_le_integral hR4_int (.of_forall fun _ ↦ by positivity)).trans hR4_bound
      have h3 : (ε ^ 4 / 2) * ∫ ω in A, ‖R_raw ω‖ ^ 4 ∂P ≤ (ε ^ 4 / 2) * C_R4 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (2 * ε ^ 4)⁻¹ * P.real A ≤ (2 * ε ^ 4)⁻¹ * ((C₈ / r₀ ^ 8) * ε ^ 8) :=
        mul_le_mul_of_nonneg_left hP_exit (by positivity)
      linarith
    have hne4 : ε ^ 4 ≠ 0 := pow_ne_zero 4 hε0
    exact h_intA.trans_eq (by field_simp)

/-- **Locally uniform domain-local linearized remainder bound** (Section 3.5, Assumption 3.8):
for a compact subset `K ⊆ Ω` of an open spatial domain `Ω ⊆ ℝᵈ`, under
`DomainSmoothSmallNoiseFlowData` and global `HasLinearGrowthOn`, there exists a uniform constant
`C_R ≥ 0` (independent of `x₀`, `γ`, `ε`, `Xε`, `η`, and `t ≤ T`) such that for every
`IsLocalDetTrajectory Ω u T x₀ γ` contained in `K`, every `|ε| ≤ 1`, every strong SDE solution
`Xε`, and every linearized displacement `η`,
`E[‖X_t^ε - x(t) - ε η_t‖²] ≤ C_R ε⁴` for all `t ≤ T`. -/
theorem integral_norm_linearizedRemainder_sq_le_onCompact
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)),
        IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ →
        γ '' Icc 0 (T : ℝ) ⊆ K →
        ∀ {ε : ℝ}, |ε| ≤ 1 →
        ∀ (Xε η : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)),
          IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
          IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀ η →
          ∀ t ≤ T,
            ∫ ω, ‖Xε t ω - detFlow u 0 (T : ℝ) 0 x₀ t - ε • η t ω‖ ^ 2 ∂P ≤ C_R * ε ^ 4 := by
  have := hW.isProbabilityMeasure
  obtain ⟨ψ, r₀, hψ_cd, hψ_range, hψ_cpt, hψ_tsupp, hr₀_pos, hr₀_K⟩ :=
    exists_closedThickening_cutoff hK hdata.Ω_open hKΩ
  obtain ⟨hcut⟩ := smoothSmallNoiseFlowData_cutoff T.coe_nonneg hdata hψ_cd hψ_range hψ_cpt
    hψ_tsupp
  let uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) := fun x τ ↦ ψ x • u x τ
  let BCut : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ := fun x τ ↦ ψ x • B x τ
  obtain ⟨R_K, hRK_bound⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let R₀ : ℝ := max R_K 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right R_K 0
  have hmem_R₀ : ∀ y ∈ K, ‖y‖ ≤ R₀ := fun y hy ↦ (hRK_bound y hy).trans (le_max_left R_K 0)
  obtain ⟨C_X, hCX_nn, hX_pow4⟩ :=
    integral_norm_linearGrowth_pow_four_le_of_norm_le hW_cont hlin hR₀_nn
  obtain ⟨C_η, hCη_nn, hη_pow4⟩ := integral_norm_eta_pow_four_le hW_cont hcut
  let E₁ : ℝ := Real.exp ((d : ℝ) * hcut.Ku * (T : ℝ))
  let C₄ : ℝ := E₁ ^ 4 * ((d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * hcut.Bmax ^ 2 * (T : ℝ)) ^ 2)
  let C₈ : ℝ := E₁ ^ 8 * ((d : ℝ) ^ 8 * bdgConst 8 * ((m : ℝ) * hcut.Bmax ^ 2 * (T : ℝ)) ^ 4)
  have hE1_nn : 0 ≤ E₁ := Real.exp_nonneg _
  have hbdg4_nn : 0 ≤ bdgConst 4 := bdgConst_nonneg 4
  have hbdg8_nn : 0 ≤ bdgConst 8 := bdgConst_nonneg 8
  have hC4_nn : 0 ≤ C₄ := by positivity
  have hC8_nn : 0 ≤ C₈ := by positivity
  let C_pre : ℝ := 3 * ((T : ℝ) + (m : ℝ))
  let C_src : ℝ := C_pre * (d : ℝ) *
    (2 * (hcut.Mu / 2) ^ 2 * C₄ + (m : ℝ) * hcut.LB ^ 2 * (Real.sqrt C₄ + 1))
  let C_gr : ℝ := C_pre * (d : ℝ) * (2 * hcut.Ku ^ 2)
  let C_R_stop : ℝ := C_src * (T : ℝ) * Real.exp (C_gr * (T : ℝ))
  let C_R4 : ℝ := 64 * (2 * C_X + R₀ ^ 4 + C_η)
  let C_R : ℝ := C_R_stop + (C_R4 / 2 + C₈ / (2 * r₀ ^ 8))
  refine ⟨C_R, by positivity, fun x₀ γ hγ hγK {ε} hε1 Xε η hXε hη t ht ↦ ?_⟩
  have hγ_int_K : ∀ s ∈ Icc 0 (T : ℝ), ∀ z ∈ closedBall (γ s) r₀,
      z ∈ interior (ψ ⁻¹' {1}) ∧ z ∈ Ω ∧ ψ z = 1 :=
    fun s hs z hz ↦ hr₀_K (γ s) (hγK ⟨s, hs, rfl⟩) z hz
  have hdet_eq :=
    domain_local_variational_and_charCov_eq hdata T.coe_nonneg hγ hr₀_pos hcut hγ_int_K
  have hγ0 : γ 0 = x₀ := by
    have h0 := (isLocalDetTrajectory_iff.mp hγ).2.2.2 0 ⟨le_rfl, T.coe_nonneg⟩
    simpa only [intervalIntegral.integral_same, add_zero] using h0
  have hx₀_K : x₀ ∈ K := by
    rw [← hγ0]; exact hγK ⟨0, ⟨le_rfl, T.coe_nonneg⟩, rfl⟩
  have ht_icc : (t : ℝ) ∈ Icc 0 (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hγt_K : γ (t : ℝ) ∈ K := hγK ⟨(t : ℝ), ht_icc, rfl⟩
  have hγt_eq : detFlow u 0 (T : ℝ) 0 x₀ (t : ℝ) = γ (t : ℝ) := hdet_eq.1 ht_icc
  rw [hγt_eq]
  obtain ⟨Xc, hXc_ad, hXc_cont, hXc_init, hXc_ind⟩ :=
    exists_continuous_adapted_init_eq hW_cont hXε
  have hmom := stopped_exitTime_fourth_and_eighth_moments hW_cont hγ hr₀_pos hcut hγ_int_K ε hXε
    hXc_ad hXc_cont hXc_init hXc_ind
  let τ_r := exitStoppingTime T γ r₀ Xc
  have hτ_stop : IsStoppingTime (ℱ.ambientNullAugmentation P) τ_r := hmom.1
  let ℱ_aug := ℱ.ambientNullAugmentation P
  let γc := clampedDetFlow uCut T x₀
  obtain ⟨_, _, hγc_flow⟩ := clampedDetFlow_spec hcut x₀
  have hγc_eq : ∀ s ≤ T, γc s = γ (s : ℝ) := fun s hs ↦ by
    have hs_icc : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
    exact (hγc_flow (s : ℝ) hs_icc).trans (hdet_eq.2.1 hs_icc)
  let R : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) := fun s ω ↦ Xε s ω - γc s - ε • η s ω
  let R_stop : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) := stoppedProcess R τ_r
  have hη_cut : IsLinearizedDisplacement ℱ W P hW uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀ η :=
    (isLinearizedDisplacement_iff_cutoff hdata T.coe_nonneg hγ hr₀_pos hcut hγ_int_K).mp hη
  obtain ⟨hR_stop_2_int, hstop_t⟩ :=
    stopped_remainder_sq_le hW_cont hdata hγ hr₀_pos hcut hγ_int_K ε Xε η Xc hXε hη
      hXc_ad hXc_cont hXc_init hXc_ind hdet_eq.2.1 hγ0 hγc_eq hγc_flow hτ_stop hmom.2.1 ht
  let R_raw : Ω₀ → EuclideanSpace ℝ (Fin d) := fun ω ↦ Xε t ω - γ (t : ℝ) - ε • η t ω
  let A : Set Ω₀ := {ω | τ_r ω ≤ (T : WithTop ℝ≥0)}
  have hA_meas : MeasurableSet A := (ℱ_aug.le T) A (hτ_stop T)
  have hR_raw_memLp : MemLp R_raw 2 P :=
    ((hXε.memLp t).sub (memLp_const _)).sub ((hη_cut.memLp t).const_smul ε)
  have hR_raw_2_int : Integrable (fun ω ↦ ‖R_raw ω‖ ^ 2) P := hR_raw_memLp.norm.integrable_sq
  have h_compl_bound : ∫ ω in Aᶜ, ‖R_raw ω‖ ^ 2 ∂P ≤ C_R_stop * ε ^ 4 := by
    have heq_on : EqOn (fun ω ↦ ‖R_raw ω‖ ^ 2) (fun ω ↦ ‖R_stop t ω‖ ^ 2) Aᶜ := by
      intro ω hω
      have hlt : (T : WithTop ℝ≥0) < τ_r ω := lt_of_not_ge hω
      have hle : (t : WithTop ℝ≥0) ≤ τ_r ω := (WithTop.coe_le_coe.mpr ht).trans hlt.le
      have hstop_eq : R_stop t ω = R t ω := stoppedProcess_eq_of_le hle
      have hR_eq : R t ω = R_raw ω := by simp only [R, R_raw, hγc_eq t ht]
      dsimp only
      rw [hstop_eq, hR_eq]
    calc ∫ ω in Aᶜ, ‖R_raw ω‖ ^ 2 ∂P
        = ∫ ω in Aᶜ, ‖R_stop t ω‖ ^ 2 ∂P := setIntegral_congr_fun hA_meas.compl heq_on
      _ ≤ ∫ ω, ‖R_stop t ω‖ ^ 2 ∂P :=
          setIntegral_le_integral hR_stop_2_int (.of_forall fun _ ↦ sq_nonneg _)
      _ ≤ C_R_stop * ε ^ 4 := hstop_t
  have h_exit_bound : ∫ ω in A, ‖R_raw ω‖ ^ 2 ∂P ≤ (C_R4 / 2 + C₈ / (2 * r₀ ^ 8)) * ε ^ 4 :=
    exit_tail_remainder_sq_le hCX_nn hCη_nn hr₀_pos hC8_nn hX_pow4 hη_pow4 (hmem_R₀ x₀ hx₀_K)
      hτ_stop hε1 hmom.2.2.2.1 hXε hη_cut ht (hmem_R₀ _ hγt_K)
  calc ∫ ω, ‖R_raw ω‖ ^ 2 ∂P
      = (∫ ω in A, ‖R_raw ω‖ ^ 2 ∂P) + (∫ ω in Aᶜ, ‖R_raw ω‖ ^ 2 ∂P) :=
        (integral_add_compl hA_meas hR_raw_2_int).symm
    _ ≤ (C_R4 / 2 + C₈ / (2 * r₀ ^ 8)) * ε ^ 4 + C_R_stop * ε ^ 4 :=
        add_le_add h_exit_bound h_compl_bound
    _ = C_R * ε ^ 4 := by simp only [C_R]; ring

/-- **Pointwise domain-local linearized remainder bound** (Section 3.5, Assumption 3.8):
specializes `integral_norm_linearizedRemainder_sq_le_onCompact` to the compact trajectory image
`K := γ '' Icc 0 T ⊆ Ω` for a single `IsLocalDetTrajectory Ω u T x₀ γ`. -/
theorem integral_norm_linearizedRemainder_sq_le_onDomain
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ {ε : ℝ}, |ε| ≤ 1 →
      ∀ (Xε η : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)),
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀ η →
        ∀ t ≤ T,
          ∫ ω, ‖Xε t ω - detFlow u 0 (T : ℝ) 0 x₀ t - ε • η t ω‖ ^ 2 ∂P ≤ C_R * ε ^ 4 := by
  obtain ⟨_, hγ_cont, hγ_int_Ω, _⟩ := isLocalDetTrajectory_iff.mp hγ
  have hK : IsCompact (γ '' Icc 0 (T : ℝ)) := isCompact_Icc.image_of_continuousOn hγ_cont
  have hKΩ : γ '' Icc 0 (T : ℝ) ⊆ Ω := by
    rintro _ ⟨s, hs, rfl⟩
    exact interior_subset (hγ_int_Ω s hs)
  obtain ⟨C_R, hCR_nn, hbound⟩ :=
    integral_norm_linearizedRemainder_sq_le_onCompact hW_cont hdata hlin hK hKΩ
  exact ⟨C_R, hCR_nn, fun {ε} hε1 Xε η hXε hη t ht ↦
    hbound x₀ γ hγ Subset.rfl hε1 Xε η hXε hη t ht⟩

end DomainLocalRemainderBound

end Papers.arxiv_2606_19681
