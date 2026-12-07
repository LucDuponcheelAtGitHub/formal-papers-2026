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

public import PaperLib.Probability.ParabolicSPDE.MartingaleBDG
public import PaperLib.Probability.StochasticDifferentialEquation.MultivariateLipschitz.Uniqueness
public import Papers.arxiv_2606_19681.MomentCovariance
public import Papers.arxiv_2606_19681.SmallNoiseDomain
public import Papers.arxiv_2606_19681.SmallNoiseMoments
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.StochasticCalculus.ItoIntegral.BurkholderLp
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Independence.Completion
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Exit-Time Localization and Stopped Moment Bounds

Formalization of the exit-time localization argument for Assumption 3.8 of Shingyu Leung's
preprint *A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov Exponent
Computation in Stochastic Flows* (`arXiv:2606.19681v1`):

1. **Continuous adapted modification**: `Papers.arxiv_2606_19681.exists_continuous_adapted_init_eq`
   upgrades any `IsMultiSDESolution` `Xε` to an everywhere-continuous
   `ℱ.ambientNullAugmentation P`-adapted modification `Xc` with `∀ ω, Xc 0 ω = x₀`.
2. **Exit stopping time**: `Papers.arxiv_2606_19681.exitStoppingTime` defines
   `τ_r := hittingAfter (‖Xc - γ(projIcc)‖) [r₀, ∞) 0`, establishes stopping-time measurability
   (`isStoppingTime_exitStoppingTime`), pathwise confinement (`norm_sub_le_of_le_exitStoppingTime`),
   and exit lower bound (`norm_stoppedProcess_ge_of_exitStoppingTime_le`).
3. **Stopped `L⁴` / `L⁸` moment bounds and Markov exit tail**:
   `Papers.arxiv_2606_19681.stopped_exitTime_fourth_and_eighth_moments` combines BDG `L⁴`/`L⁸`
   maximal inequalities with stopped Grönwall on `[0, T]` to deduce `O(ε⁴)` and `O(ε⁸)` bounds
   for `X_stop - γ_stop` and `P{τ_r ≤ T} ≤ C_exit ε⁸`.

All results are proved under standard Lean axioms.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 3.5 (Assumption 3.8, Theorem 3.9).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal InnerProductSpace Interval Matrix NNReal

namespace Papers.arxiv_2606_19681

/-! ### Exit-Time Localization and Stopped `L⁴` / `L⁸` Bounds -/

section ExitTimeLocalization

variable {d m : ℕ}

/-- Exit stopping time `τ_r`: first time `t ≥ 0` at which the continuous modification `Xc` reaches
distance `≥ r₀` from the clamped deterministic trajectory `γ(projIcc t)`. -/
@[expose] noncomputable def exitStoppingTime {Ω₀ : Type*}
    (T : ℝ≥0) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (r₀ : ℝ)
    (Xc : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)) : Ω₀ → WithTop ℝ≥0 :=
  MeasureTheory.hittingAfter
    (fun t ω ↦ ‖Xc t ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg t)‖) (Set.Ici r₀) 0

/-- Unfolded definition of `exitStoppingTime`. -/
theorem exitStoppingTime_def {Ω₀ : Type*}
    (T : ℝ≥0) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (r₀ : ℝ)
    (Xc : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)) :
    exitStoppingTime T γ r₀ Xc = MeasureTheory.hittingAfter
      (fun t ω ↦ ‖Xc t ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg t)‖) (Set.Ici r₀) 0 := rfl

/-- `IsFilteredIndepPreBrownian` is preserved under `ambientNullAugmentation`. -/
theorem isFilteredIndepPreBrownian_ambientNullAugmentation {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    (hW : IsFilteredIndepPreBrownian ℱ W P) :
    IsFilteredIndepPreBrownian (ℱ.ambientNullAugmentation P) W P :=
  ⟨hW.1, hW.2.1, fun i t ↦ (hW.2.2.1 i t).mono (ℱ.le_ambientNullAugmentation P t) le_rfl,
    fun _ _ hst ↦ ⟨(hW.2.2.2 hst).1, by
      apply indep_of_indep_of_le_right (hW.2.2.2 hst).2.eventuallyMeasurableSpace_right
      rw [Filtration.ambientNullAugmentation_apply, Filtration.nullAugment_apply]
      exact inf_le_right⟩⟩

/-- `exitStoppingTime T γ r₀ Xc` is a stopping time for `ℱ` whenever `Xc` is `ℱ`-adapted and
everywhere continuous and `γ` is continuous on `[0, T]`. -/
theorem isStoppingTime_exitStoppingTime {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_cont : ContinuousOn γ (Icc 0 (T : ℝ))) (r₀ : ℝ)
    {Xc : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hXc_ad : Adapted ℱ Xc) (hXc_cont : ∀ ω, Continuous (fun t ↦ Xc t ω)) :
    IsStoppingTime ℱ (exitStoppingTime T γ r₀ Xc) := by
  have hγ_proj_cont :
      Continuous (fun t : ℝ≥0 ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (t : ℝ))) :=
    hγ_cont.comp_continuous
      ((continuous_subtype_val.comp continuous_projIcc).comp NNReal.continuous_coe)
      fun t ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (t : ℝ)).2
  have hproc_ad : Adapted ℱ
      (fun t ω ↦ ‖Xc t ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (t : ℝ))‖) := fun t ↦
    (continuous_id.sub continuous_const).norm.measurable.comp (hXc_ad t)
  have hproc_cont : ∀ ω, Continuous
      (fun t : ℝ≥0 ↦ ‖Xc t ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (t : ℝ))‖) := fun ω ↦
    ((hXc_cont ω).sub hγ_proj_cont).norm
  exact hproc_ad.isStoppingTime_hittingAfter_of_isClosed hproc_cont isClosed_Ici 0

/-- Up to and including `exitStoppingTime`, the deviation `‖Xc t ω - γ(projIcc t)‖` never exceeds
`r₀`, provided `Xc 0 ω = γ 0` and `0 ≤ r₀`. -/
theorem norm_sub_le_of_le_exitStoppingTime {Ω₀ : Type*}
    (T : ℝ≥0) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ_cont : ContinuousOn γ (Icc 0 (T : ℝ)))
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {Xc : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hXc_cont : ∀ ω, Continuous (fun t ↦ Xc t ω)) (hinit : ∀ ω, Xc 0 ω = γ 0)
    {t : ℝ≥0} {ω : Ω₀} (ht : (t : WithTop ℝ≥0) ≤ exitStoppingTime T γ r₀ Xc ω) :
    ‖Xc t ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (t : ℝ))‖ ≤ r₀ := by
  have hγ_proj_cont :
      Continuous (fun s : ℝ≥0 ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ))) :=
    hγ_cont.comp_continuous
      ((continuous_subtype_val.comp continuous_projIcc).comp NNReal.continuous_coe)
      fun s ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ)).2
  have hproc_cont : Continuous
      (fun s : ℝ≥0 ↦ ‖Xc s ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ))‖) :=
    ((hXc_cont ω).sub hγ_proj_cont).norm
  have hp0 : (Set.projIcc 0 (T : ℝ) T.coe_nonneg ((0 : ℝ≥0) : ℝ) : ℝ) = 0 :=
    congrArg Subtype.val (Set.projIcc_of_mem T.coe_nonneg ⟨le_rfl, T.coe_nonneg⟩)
  have h0 : ‖Xc 0 ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg ((0 : ℝ≥0) : ℝ))‖ ≤ r₀ := by
    rw [hp0, hinit ω, sub_self, norm_zero]
    exact hr₀
  exact Continuous.le_of_le_hittingAfter_Ici
    (X := fun s (_ : Ω₀) ↦ ‖Xc s ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ))‖)
    (ω := ω) hproc_cont bot_le h0 ht

/-- On the event `exitStoppingTime T γ r₀ Xc ω ≤ T`, the stopped deviation at time `T` attains at
least `r₀`. -/
theorem norm_stoppedProcess_ge_of_exitStoppingTime_le {Ω₀ : Type*}
    (T : ℝ≥0) {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ_cont : ContinuousOn γ (Icc 0 (T : ℝ)))
    {r₀ : ℝ} {Xc : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hXc_cont : ∀ ω, Continuous (fun t ↦ Xc t ω)) {ω : Ω₀}
    (hτ : exitStoppingTime T γ r₀ Xc ω ≤ (T : WithTop ℝ≥0)) :
    r₀ ≤ ‖stoppedProcess Xc (exitStoppingTime T γ r₀ Xc) T ω -
      stoppedProcess (fun (s : ℝ≥0) (_ : Ω₀) ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s))
        (exitStoppingTime T γ r₀ Xc) T ω‖ := by
  have hγ_proj_cont :
      Continuous (fun s : ℝ≥0 ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ))) :=
    hγ_cont.comp_continuous
      ((continuous_subtype_val.comp continuous_projIcc).comp NNReal.continuous_coe)
      fun s ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ)).2
  have hproc_cont : Continuous
      (fun s : ℝ≥0 ↦ ‖Xc s ω - γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg (s : ℝ))‖) :=
    ((hXc_cont ω).sub hγ_proj_cont).norm
  have hfin : exitStoppingTime T γ r₀ Xc ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) hτ
  obtain ⟨u, hu_eq, _, hu_mem⟩ :=
    (isClosed_Ici : IsClosed (Set.Ici r₀)).exists_hittingAfter_eq hproc_cont hfin
  have hu_le : u ≤ T := by
    have : (u : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := hu_eq ▸ hτ
    exact WithTop.coe_le_coe.mp this
  rw [stoppedProcess_eq_stoppedValue, stoppedProcess_eq_stoppedValue]
  simp only [stoppedValue, exitStoppingTime_def] at *
  rw [hu_eq, min_eq_right (WithTop.coe_le_coe.mpr hu_le),
    WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  exact hu_mem

/-- Every `IsMultiSDESolution` with `x₀` admits an everywhere-continuous
`ℱ.ambientNullAugmentation P`-adapted modification `Xc` satisfying `Xc 0 ω = x₀` for all `ω`. -/
theorem exists_continuous_adapted_init_eq {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ}
    {X : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX : IsMultiSDESolution ℱ W P hW x₀ b σ X) :
    ∃ Xc : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d),
      Adapted (ℱ.ambientNullAugmentation P) Xc ∧
      (∀ ω, Continuous (fun t ↦ Xc t ω)) ∧
      (∀ ω, Xc 0 ω = x₀) ∧
      Xc ≡ᵐ[P] X := by
  have hX_ad : Adapted ℱ X := fun t ↦ by
    have hcoord : ∀ i : Fin d, Measurable[ℱ t] (fun ω ↦ X t ω i) := fun i ↦
      ((hX.isStronglyPredictable_coord i).stronglyAdapted t).measurable
    have hpi : @Measurable Ω₀ (Fin d → ℝ) (ℱ t) _ (fun ω i ↦ X t ω i) :=
      (@measurable_pi_iff Ω₀ (Fin d) (fun _ ↦ ℝ) (ℱ t) _
        (fun ω i ↦ X t ω i)).mpr hcoord
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hpi
  obtain ⟨Xc₀, hXc₀_ad, hXc₀_cont, hXc₀_ind⟩ :=
    ProbabilityTheory.exists_continuous_adapted_ambientNullAugmentation hX_ad hX.ae_continuous
  let S : Set Ω₀ := {ω | Xc₀ 0 ω ≠ x₀}
  have hS_meas : MeasurableSet[ℱ.ambientNullAugmentation P 0] S := by
    have hS0 : MeasurableSet S :=
      (measurableSet_singleton x₀).compl.preimage
        ((hXc₀_ad 0).mono ((ℱ.ambientNullAugmentation P).le 0) le_rfl)
    have hS_null : P S = 0 := by
      have hae0 : Xc₀ 0 =ᵐ[P] fun _ ↦ x₀ :=
        (hXc₀_ind.ae_eq_eval 0).trans (hX.zero_ae_eq hW_cont)
      exact ae_iff.mp hae0
    exact ℱ.measurableSet_ambientNullAugmentation_of_null P 0 hS0 hS_null
  let Xc : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) := fun t ω ↦ if ω ∈ S then x₀ else Xc₀ t ω
  refine ⟨Xc, fun t ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, ?_⟩
  · have hS_t : MeasurableSet[ℱ.ambientNullAugmentation P t] S :=
      ((ℱ.ambientNullAugmentation P).mono bot_le) S hS_meas
    have hconst : Measurable[(ℱ.ambientNullAugmentation P) t] (fun _ : Ω₀ ↦ x₀) :=
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ x₀).measurable.comp
        (hXc₀_ad t)
    exact Measurable.ite hS_t hconst (hXc₀_ad t)
  · by_cases hω : ω ∈ S
    · simp only [Xc, hω, ↓reduceIte]; exact continuous_const
    · simp only [Xc, hω, ↓reduceIte]; exact hXc₀_cont ω
  · by_cases hω : ω ∈ S
    · simp [Xc, hω]
    · simp only [Xc, hω, ↓reduceIte]
      exact not_ne_iff.mp hω
  · have hae_S : ∀ᵐ ω ∂P, ω ∉ S := by
      have hae0 : Xc₀ 0 =ᵐ[P] fun _ ↦ x₀ :=
        (hXc₀_ind.ae_eq_eval 0).trans (hX.zero_ae_eq hW_cont)
      exact hae0.mono fun ω hω hne ↦ hne hω
    filter_upwards [hae_S, hXc₀_ind] with ω hωS hω_eq
    intro t
    simp only [Xc, hωS, ↓reduceIte, hω_eq t]

private lemma sum_pow_eight_le' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, |f i|) ^ 8 ≤ (s.card : ℝ) ^ 7 * ∑ i ∈ s, (f i) ^ 8 := by
  have hcs (g : ι → ℝ) : (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
    have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 - (∑ i ∈ s, g i) ^ 2) := by
      have h1 : ∀ i, ∑ j ∈ s, (g i - g j) ^ 2 =
          (s.card : ℝ) * g i ^ 2 - 2 * (g i * ∑ j ∈ s, g j) + ∑ j ∈ s, g j ^ 2 := fun i ↦ by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have h4 := sum_pow_four_le s f
  have h2 : (∑ i ∈ s, (f i) ^ 4) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ((f i) ^ 4) ^ 2 :=
    hcs (fun i ↦ (f i) ^ 4)
  have h8 : ∀ i ∈ s, ((f i) ^ 4) ^ 2 = (f i) ^ 8 := fun i _ ↦ by ring
  rw [Finset.sum_congr rfl h8] at h2
  calc (∑ i ∈ s, |f i|) ^ 8 = ((∑ i ∈ s, |f i|) ^ 4) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) ^ 3 * ∑ i ∈ s, (f i) ^ 4) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) 4) h4 2
    _ = (s.card : ℝ) ^ 6 * (∑ i ∈ s, (f i) ^ 4) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 6 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 8) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg _) 6)
    _ = (s.card : ℝ) ^ 7 * ∑ i ∈ s, (f i) ^ 8 := by ring

theorem bounded_multiIto_sSup_rpow_moment {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {H : Fin d → Fin m → ℝ≥0 → Ω₀ → ℝ}
    (hH : ∀ i k, BrownianIntegrable ℱ P (H i k))
    {B_max : ℝ} (_hB_max : 0 ≤ B_max) {ε : ℝ}
    (hH_bound : ∀ i k s ω, |H i k s ω| ≤ |ε| * B_max) (T : ℝ≥0) :
    let S_M : Ω₀ → ℝ := fun ω ↦ ∑ i : Fin d,
      sSup ((fun s ↦ |indepMultiIto hW (H i) s ω|) '' Icc 0 T)
    MemLp S_M 4 P ∧
    MemLp S_M 8 P ∧
    ∫ ω, (S_M ω) ^ 4 ∂P ≤
      (d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4 ∧
    ∫ ω, (S_M ω) ^ 8 ∂P ≤
      (d : ℝ) ^ 8 * bdgConst 8 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 4 * ε ^ 8 := by
  have := hW.isProbabilityMeasure
  intro S_M
  let S_i (i : Fin d) (ω : Ω₀) : ℝ := sSup ((fun s ↦ |indepMultiIto hW (H i) s ω|) '' Icc 0 T)
  have hQV_le (i : Fin d) (ω : Ω₀) :
      multiItoQuadVar (H i) T ω ≤ (m : ℝ) * B_max ^ 2 * (T : ℝ) * ε ^ 2 := by
    rw [multiItoQuadVar_apply]
    calc ∑ k : Fin m, itoQuadVar (H i k) T ω
        ≤ ∑ _ : Fin m, (B_max ^ 2 * (T : ℝ) * ε ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [itoQuadVar_apply]
          have hmeas_s : StronglyMeasurable fun s : ℝ≥0 ↦ H i k s ω :=
            ((hH i k).isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
              (measurable_id.prodMk measurable_const)
          have hfin : nnvolume (Ioc 0 T) ≠ ⊤ := by rw [nnvolume_Ioc]; simp
          have hpt_s : ∀ s : ℝ≥0, (H i k s ω) ^ 2 ≤ B_max ^ 2 * ε ^ 2 := fun s ↦
            (sq_abs _).symm.trans_le
              ((pow_le_pow_left₀ (abs_nonneg _) (hH_bound i k s ω) 2).trans_eq
                (by rw [mul_pow, sq_abs]; ring))
          have hint_s : IntegrableOn (fun s ↦ (H i k s ω) ^ 2) (Ioc 0 T) nnvolume :=
            (integrableOn_const (C := B_max ^ 2 * ε ^ 2) hfin).mono'
              (hmeas_s.pow 2).aestronglyMeasurable
              (Filter.Eventually.of_forall fun s ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_s s)
          calc ∫ s in Ioc 0 T, (H i k s ω) ^ 2 ∂nnvolume
              ≤ ∫ _ in Ioc 0 T, (B_max ^ 2 * ε ^ 2) ∂nnvolume :=
                setIntegral_mono_on hint_s (integrableOn_const hfin) measurableSet_Ioc
                  fun s _ ↦ hpt_s s
            _ = B_max ^ 2 * (T : ℝ) * ε ^ 2 := by
                simp only [Measure.real, setIntegral_const, smul_eq_mul, nnvolume_Ioc, tsub_zero,
                  ENNReal.coe_toReal]; ring
      _ = (m : ℝ) * B_max ^ 2 * (T : ℝ) * ε ^ 2 := by simp; ring
  have hQV_pow_int (i : Fin d) (q : ℕ) :
      Integrable (fun ω ↦ multiItoQuadVar (H i) T ω ^ q) P :=
    Integrable.of_bound
      (((((isStronglyPredictable_multiItoQuadVar fun k ↦
        (hH i k).isStronglyPredictable).stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable).pow
        q)
      (((m : ℝ) * B_max ^ 2 * (T : ℝ) * ε ^ 2) ^ q) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (multiItoQuadVar_nonneg (H i) T ω) q)]
        exact pow_le_pow_left₀ (multiItoQuadVar_nonneg (H i) T ω) (hQV_le i ω) q)
  have hS_lp4 (i : Fin d) : MemLp (S_i i) 4 P := by
    have hQV_rpow : Integrable (fun ω ↦ multiItoQuadVar (H i) T ω ^ ((4 : ℝ) / 2)) P := by
      simpa only [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        hQV_pow_int i 2
    simpa only [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num] using
      memLp_sSup_abs_indepMultiIto_of_integrable_quadVar_rpow hW hW_cont (hH i) T
        (by norm_num : (1 : ℝ) ≤ 4) hQV_rpow
  have hS_lp8 (i : Fin d) : MemLp (S_i i) 8 P := by
    have hQV_rpow : Integrable (fun ω ↦ multiItoQuadVar (H i) T ω ^ ((8 : ℝ) / 2)) P := by
      simpa only [show (8 : ℝ) / 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        hQV_pow_int i 4
    simpa only [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num] using
      memLp_sSup_abs_indepMultiIto_of_integrable_quadVar_rpow hW hW_cont (hH i) T
        (by norm_num : (1 : ℝ) ≤ 8) hQV_rpow
  have hSM_lp4 : MemLp S_M 4 P := by
    change MemLp (fun ω ↦ ∑ i ∈ Finset.univ, S_i i ω) 4 P
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simp only [Finset.sum_cons]; exact (hS_lp4 a).add ih
  have hSM_lp8 : MemLp S_M 8 P := by
    change MemLp (fun ω ↦ ∑ i ∈ Finset.univ, S_i i ω) 8 P
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simp only [Finset.sum_cons]; exact (hS_lp8 a).add ih
  have hint_pow4 {g : Ω₀ → ℝ} (hg : MemLp g 4 P) : Integrable (fun ω ↦ (g ω) ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_pow,
      Even.pow_abs (by decide : Even 4)] using hg.integrable_norm_rpow (by norm_num) (by norm_num)
  have hint_pow8 {g : Ω₀ → ℝ} (hg : MemLp g 8 P) : Integrable (fun ω ↦ (g ω) ^ 8) P := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_pow,
      Even.pow_abs (by decide : Even 8)] using hg.integrable_norm_rpow (by norm_num) (by norm_num)
  have hnn (i : Fin d) (ω : Ω₀) : 0 ≤ S_i i ω :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hpt4 (ω : Ω₀) : (S_M ω) ^ 4 ≤ (d : ℝ) ^ 3 * ∑ i : Fin d, (S_i i ω) ^ 4 := by
    simpa only [S_M, Finset.card_univ, Fintype.card_fin, abs_of_nonneg (hnn _ ω)] using
      sum_pow_four_le Finset.univ (fun i ↦ S_i i ω)
  have hpt8 (ω : Ω₀) : (S_M ω) ^ 8 ≤ (d : ℝ) ^ 7 * ∑ i : Fin d, (S_i i ω) ^ 8 := by
    simpa only [S_M, Finset.card_univ, Fintype.card_fin, abs_of_nonneg (hnn _ ω)] using
      sum_pow_eight_le' Finset.univ (fun i ↦ S_i i ω)
  have hS_bdg4 (i : Fin d) :
      ∫ ω, (S_i i ω) ^ 4 ∂P ≤ bdgConst 4 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4 := by
    have hQV_rpow : Integrable (fun ω ↦ multiItoQuadVar (H i) T ω ^ ((4 : ℝ) / 2)) P := by
      simpa only [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        hQV_pow_int i 2
    have hbdg := integral_sSup_abs_indepMultiIto_rpow_le_of_integrable_quadVar hW hW_cont (hH i) T
      (by norm_num : (1 : ℝ) ≤ 4) hQV_rpow
    norm_num at hbdg
    have hbdg' : ∫ ω, (S_i i ω) ^ 4 ∂P ≤ bdgConst 4 * ∫ ω, multiItoQuadVar (H i) T ω ^ 2 ∂P := by
      simpa only [S_i, indepMultiIto_apply, multiItoQuadVar_apply, itoQuadVar_apply] using hbdg
    have h2 : ∫ ω, multiItoQuadVar (H i) T ω ^ 2 ∂P ≤
        ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4 :=
      (integral_mono (hQV_pow_int i 2) (integrable_const _) fun ω ↦
        pow_le_pow_left₀ (multiItoQuadVar_nonneg (H i) T ω) (hQV_le i ω) 2).trans_eq (by
        simp only [integral_const, probReal_univ, one_smul]; ring)
    refine (hbdg'.trans (mul_le_mul_of_nonneg_left h2 (bdgConst_nonneg 4))).trans_eq ?_
    ring
  have hS_bdg8 (i : Fin d) :
      ∫ ω, (S_i i ω) ^ 8 ∂P ≤ bdgConst 8 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 4 * ε ^ 8 := by
    have hQV_rpow : Integrable (fun ω ↦ multiItoQuadVar (H i) T ω ^ ((8 : ℝ) / 2)) P := by
      simpa only [show (8 : ℝ) / 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        hQV_pow_int i 4
    have hbdg := integral_sSup_abs_indepMultiIto_rpow_le_of_integrable_quadVar hW hW_cont (hH i) T
      (by norm_num : (1 : ℝ) ≤ 8) hQV_rpow
    norm_num at hbdg
    have hbdg' : ∫ ω, (S_i i ω) ^ 8 ∂P ≤ bdgConst 8 * ∫ ω, multiItoQuadVar (H i) T ω ^ 4 ∂P := by
      simpa only [S_i, indepMultiIto_apply, multiItoQuadVar_apply, itoQuadVar_apply] using hbdg
    have h2 : ∫ ω, multiItoQuadVar (H i) T ω ^ 4 ∂P ≤
        ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 4 * ε ^ 8 :=
      (integral_mono (hQV_pow_int i 4) (integrable_const _) fun ω ↦
        pow_le_pow_left₀ (multiItoQuadVar_nonneg (H i) T ω) (hQV_le i ω) 4).trans_eq (by
        simp only [integral_const, probReal_univ, one_smul]; ring)
    refine (hbdg'.trans (mul_le_mul_of_nonneg_left h2 (bdgConst_nonneg 8))).trans_eq ?_
    ring
  refine ⟨hSM_lp4, hSM_lp8, ?_, ?_⟩
  · calc ∫ ω, (S_M ω) ^ 4 ∂P
        ≤ (d : ℝ) ^ 3 * ∑ i : Fin d, ∫ ω, (S_i i ω) ^ 4 ∂P := by
          rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_pow4 (hS_lp4 i), ← integral_const_mul]
          exact integral_mono (hint_pow4 hSM_lp4)
            ((integrable_finsetSum Finset.univ fun i _ ↦ hint_pow4 (hS_lp4 i)).const_mul _) hpt4
      _ ≤ (d : ℝ) ^ 3 * ∑ _ : Fin d,
            (bdgConst 4 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hS_bdg4 i) (by positivity)
      _ = (d : ℝ) ^ 4 * bdgConst 4 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4 := by simp; ring
  · calc ∫ ω, (S_M ω) ^ 8 ∂P
        ≤ (d : ℝ) ^ 7 * ∑ i : Fin d, ∫ ω, (S_i i ω) ^ 8 ∂P := by
          rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_pow8 (hS_lp8 i), ← integral_const_mul]
          exact integral_mono (hint_pow8 hSM_lp8)
            ((integrable_finsetSum Finset.univ fun i _ ↦ hint_pow8 (hS_lp8 i)).const_mul _) hpt8
      _ ≤ (d : ℝ) ^ 7 * ∑ _ : Fin d,
            (bdgConst 8 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 4 * ε ^ 8) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hS_bdg8 i) (by positivity)
      _ = (d : ℝ) ^ 8 * bdgConst 8 * ((m : ℝ) * B_max ^ 2 * (T : ℝ)) ^ 4 * ε ^ 8 := by simp; ring

/-- Stopped `L⁴` and `L⁸` moment bounds and Markov exit-probability bound for a continuous
`ℱ.ambientNullAugmentation P`-adapted modification `Xc` stopped at
`τ_r := exitStoppingTime T γ r₀ Xc` around a local deterministic trajectory `γ` with cutoff data
`(ψ, r₀, hcut)`. -/
theorem stopped_exitTime_fourth_and_eighth_moments
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀} {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcut : SmoothSmallNoiseFlowData d m (fun x τ ↦ ψ x • u x τ)
      (fun x τ ↦ ψ x • B x τ) (T : ℝ))
    (hr₀_agree : ∀ t ∈ Icc 0 (T : ℝ), ∀ z ∈ closedBall (γ t) r₀,
      z ∈ interior (ψ ⁻¹' {1}) ∧ z ∈ Ω ∧ ψ z = 1)
    (ε : ℝ) {Xε Xc : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hXε : IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε)
    (hXc_ad : Adapted (ℱ.ambientNullAugmentation P) Xc)
    (hXc_cont : ∀ ω, Continuous (fun t ↦ Xc t ω))
    (hXc_init : ∀ ω, Xc 0 ω = x₀)
    (hXc_ind : Xc ≡ᵐ[P] Xε) :
    let τ_r := exitStoppingTime T γ r₀ Xc
    let γp : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d) :=
      fun s _ ↦ γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s)
    let X_stop := stoppedProcess Xc τ_r
    let γ_stop := stoppedProcess γp τ_r
    let E₁ := Real.exp ((d : ℝ) * hcut.Ku * (T : ℝ))
    let C₄ := E₁ ^ 4 * ((d : ℝ) ^ 4 * bdgConst 4 *
      ((m : ℝ) * hcut.Bmax ^ 2 * (T : ℝ)) ^ 2)
    let C₈ := E₁ ^ 8 * ((d : ℝ) ^ 8 * bdgConst 8 *
      ((m : ℝ) * hcut.Bmax ^ 2 * (T : ℝ)) ^ 4)
    IsStoppingTime (ℱ.ambientNullAugmentation P) τ_r ∧
    (∀ t ≤ T, Integrable (fun ω ↦ ‖X_stop t ω - γ_stop t ω‖ ^ 4) P ∧
      ∫ ω, ‖X_stop t ω - γ_stop t ω‖ ^ 4 ∂P ≤ C₄ * ε ^ 4) ∧
    (∀ t ≤ T, Integrable (fun ω ↦ ‖X_stop t ω - γ_stop t ω‖ ^ 8) P ∧
      ∫ ω, ‖X_stop t ω - γ_stop t ω‖ ^ 8 ∂P ≤ C₈ * ε ^ 8) ∧
    P.real {ω | τ_r ω ≤ (T : WithTop ℝ≥0)} ≤ (C₈ / r₀ ^ 8) * ε ^ 8 ∧
    (∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < τ_r ω → X_stop T ω = Xε T ω ∧ γ_stop T ω = γ (T : ℝ)) := by
  have := hW.isProbabilityMeasure
  intro τ_r γp X_stop γ_stop E₁ C₄ C₈
  obtain ⟨_, hγ_cont, _, hγ_int⟩ := isLocalDetTrajectory_iff.mp hγ
  let uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) := fun x τ ↦ ψ x • u x τ
  let BCut : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ := fun x τ ↦ ψ x • B x τ
  let ℱ_aug := ℱ.ambientNullAugmentation P
  let hW_aug := isFilteredIndepPreBrownian_ambientNullAugmentation hW
  have hT : 0 ≤ (T : ℝ) := T.coe_nonneg
  have hγ0 : γ 0 = x₀ := by
    have := hγ_int 0 ⟨le_rfl, hT⟩
    simpa only [intervalIntegral.integral_same, add_zero] using this
  have hτ_stop : IsStoppingTime ℱ_aug τ_r :=
    isStoppingTime_exitStoppingTime T hγ_cont r₀ hXc_ad hXc_cont
  have hproj_cont : Continuous fun s : ℝ≥0 ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s : ℝ) :=
    (continuous_subtype_val.comp continuous_projIcc).comp NNReal.continuous_coe
  have hBCut_bi (i : Fin d) (k : Fin m) :
      BrownianIntegrable ℱ_aug P (fun s ω ↦ smallNoiseDiff BCut T ε s (Xc s ω) i k) := by
    have hsp : IsStronglyPredictable ℱ_aug
        (fun s ω ↦ smallNoiseDiff BCut T ε s (Xc s ω) i k) := by
      have had : StronglyAdapted ℱ_aug (fun s ω ↦ smallNoiseDiff BCut T ε s (Xc s ω) i k) := by
        intro s
        have hBs : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
            smallNoiseDiff BCut T ε s x i k := by
          simp_rw [smallNoiseDiff_apply]
          have hcont_x : Continuous (fun x ↦
              BCut x (Set.projIcc 0 (T : ℝ) T.coe_nonneg s)) :=
            continuousOn_univ.mp (hcut.B_continuousOn.comp
              (continuous_id.prodMk continuous_const).continuousOn
              fun x _ ↦ ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) hT s).2.1,
                (Set.projIcc 0 (T : ℝ) hT s).2.2⟩)
          exact continuous_const.mul (hcont_x.matrix_elem i k)
        exact hBs.comp_stronglyMeasurable (hXc_ad s).stronglyMeasurable
      refine had.isStronglyPredictable_of_continuous fun ω ↦ ?_
      simp_rw [smallNoiseDiff_apply]
      have hcont_t : Continuous fun s : ℝ≥0 ↦
          BCut (Xc s ω) (Set.projIcc 0 (T : ℝ) T.coe_nonneg s) :=
        hcut.B_continuousOn.comp_continuous ((hXc_cont ω).prodMk hproj_cont)
          fun s ↦ ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) hT s).2⟩
      exact continuous_const.mul (hcont_t.matrix_elem i k)
    refine ProbabilityTheory.brownianIntegrable_of_sq_le_growth
      (Z := fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d)))
      hsp (fun _ ↦ ⟨0, le_rfl, fun _ _ ↦ ⟨memLp_const _, by simp⟩⟩)
      (fun _ ↦ ⟨(|ε| * hcut.Bmax) ^ 2, 0, sq_nonneg _, le_rfl, fun s _ ω ↦ by
        simp only [zero_mul, add_zero, smallNoiseDiff_apply]
        have hle : |ε * BCut (Xc s ω) (Set.projIcc 0 (T : ℝ) hT s) i k| ≤ |ε| * hcut.Bmax := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hcut.B_entry_le _ _ (Set.projIcc 0 (T : ℝ) hT s).2 i k) (abs_nonneg _)
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hle 2)⟩)
  let H_raw : Fin d → Fin m → ℝ≥0 → Ω₀ → ℝ := fun i k s ω ↦
    if (s : WithTop ℝ≥0) ≤ τ_r ω then smallNoiseDiff B T ε s (Xε s ω) i k else 0
  let H_stop : Fin d → Fin m → ℝ≥0 → Ω₀ → ℝ := fun i k s ω ↦
    if (s : WithTop ℝ≥0) ≤ τ_r ω then smallNoiseDiff BCut T ε s (Xc s ω) i k else 0
  have hH_raw_bi (i : Fin d) (k : Fin m) : BrownianIntegrable ℱ_aug P (H_raw i k) :=
    (ProbabilityTheory.brownianIntegrable_mono (ℱ.le_ambientNullAugmentation P)
      (hXε.brownianIntegrable_diff i k)).ite_le hτ_stop
  have hH_stop_bi (i : Fin d) (k : Fin m) : BrownianIntegrable ℱ_aug P (H_stop i k) :=
    (hBCut_bi i k).ite_le hτ_stop
  have hW_aug_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) := hW_cont
  have h_ito_raw_eq_stop (i : Fin d) (k : Fin m) :
      (hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral (H_raw i k) ≡ᵐ[P]
        (hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral (H_stop i k) := by
    have hsub := ((hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral_sub_indist
      (hW_aug_cont k) (hH_raw_bi i k) (hH_stop_bi i k))
    have hzero_ae : ∀ t : ℝ≥0,
        (hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral (H_raw i k - H_stop i k) t =ᵐ[P]
          0 := by
      intro t
      have hloc := (hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral_eq_zero_on_event_ae
        (hW_aug_cont k) ((hH_raw_bi i k).sub (hH_stop_bi i k)) t
      filter_upwards [hloc, hXc_ind] with ω hω_loc hω_eq
      apply hω_loc
      intro s _
      dsimp only [Pi.sub_apply, H_raw, H_stop]
      by_cases hs : (s : WithTop ℝ≥0) ≤ τ_r ω
      · have hdist : ‖Xc s ω - γ (Set.projIcc 0 (T : ℝ) hT s)‖ ≤ r₀ :=
          norm_sub_le_of_le_exitStoppingTime T hγ_cont hr₀.le hXc_cont
            (fun ω' ↦ by rw [hXc_init ω', hγ0]) hs
        have hψ1 : ψ (Xc s ω) = 1 :=
          (hr₀_agree _ (Set.projIcc 0 (T : ℝ) hT s).2 (Xc s ω)
            (mem_closedBall_iff_norm.mpr hdist)).2.2
        rw [ite_eq_left hs, ite_eq_left hs]
        simp only [smallNoiseDiff_apply, BCut, Matrix.smul_apply, smul_eq_mul, ← hω_eq s, hψ1,
          one_mul, sub_self]
      · rw [ite_eq_right hs, ite_eq_right hs, sub_self]
    rw [indist_iff_forall_ae_eq
      ((hW_aug.coord_isFilteredPreBrownianReal k).ae_continuous_itoIntegral
        (hW_aug_cont k) (hH_raw_bi i k))
      ((hW_aug.coord_isFilteredPreBrownianReal k).ae_continuous_itoIntegral
        (hW_aug_cont k) (hH_stop_bi i k))]
    intro t
    filter_upwards [hsub.ae_eq_eval t, hzero_ae t] with ω h1 h2
    simp only [Pi.sub_apply] at h1
    have h2' : (hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral
        (H_raw i k - H_stop i k) t ω = 0 := h2
    linarith
  have hS_M_bounds := bounded_multiIto_sSup_rpow_moment (hW := hW_aug) hW_aug_cont hH_stop_bi
    hcut.Bmax_nonneg (ε := ε) (fun i k s ω ↦ by
      dsimp only [H_stop]
      split_ifs
      · simp only [smallNoiseDiff_apply, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hcut.B_entry_le _ _ (Set.projIcc 0 (T : ℝ) hT s).2 i k) (abs_nonneg _)
      · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) hcut.Bmax_nonneg) T
  set S_M : Ω₀ → ℝ := fun ω ↦ ∑ i : Fin d,
    sSup ((fun s ↦ |indepMultiIto hW_aug (H_stop i) s ω|) '' Icc 0 T)
  have hSM_lp4 : MemLp S_M 4 P := hS_M_bounds.1
  have hSM_lp8 : MemLp S_M 8 P := hS_M_bounds.2.1
  have hSM_bdg4 := hS_M_bounds.2.2.1
  have hSM_bdg8 := hS_M_bounds.2.2.2
  have hM_stop_cont : ∀ i : Fin d, ∀ᵐ ω ∂P,
      Continuous fun t ↦ indepMultiIto hW_aug (H_stop i) t ω := fun i ↦
    hW_aug.ae_continuous_indepMultiIto hW_aug_cont fun k ↦ hH_stop_bi i k
  have hD_cont : ∀ i : Fin d, ∀ᵐ ω ∂P,
      Continuous fun t ↦ ∫ s in Ioc 0 t, smallNoiseDrift u T s (Xε s ω) i ∂nnvolume :=
    fun i ↦ (ae_integrableOn_and_continuous_integral_Ioc_general
      (hXε.brownianIntegrable_drift i)).mono fun ω hω ↦ hω.2
  have hM_raw_cont : ∀ i : Fin d, ∀ᵐ ω ∂P,
      Continuous fun t ↦ indepMultiIto hW (fun k s ω' ↦
        smallNoiseDiff B T ε s (Xε s ω') i k) t ω := fun i ↦
    hW.ae_continuous_indepMultiIto hW_cont fun k ↦ hXε.brownianIntegrable_diff i k
  have h_ito_aug_eq (i : Fin d) (k : Fin m) :
      (hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k) ≡ᵐ[P]
        (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k) :=
    (hW.coord_isFilteredPreBrownianReal k).itoIntegral_ambientNullAugmentation_indist
      (hW_cont k) (hXε.brownianIntegrable_diff i k)
  have h_stopped_ito (i : Fin d) (k : Fin m) :
      stoppedProcess ((hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k)) τ_r ≡ᵐ[P]
        (hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral (H_stop i k) := by
    have h1 := ((hW_aug.coord_isFilteredPreBrownianReal k).stoppedProcess_itoIntegral_indist
      (hW_aug_cont k) (ProbabilityTheory.brownianIntegrable_mono
        (ℱ.le_ambientNullAugmentation P) (hXε.brownianIntegrable_diff i k)) hτ_stop)
    have h2 : stoppedProcess ((hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k)) τ_r ≡ᵐ[P]
        stoppedProcess ((hW_aug.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k)) τ_r :=
      (h_ito_aug_eq i k).symm.mono fun ω hω t ↦ by
        rw [stoppedProcess_eq_stoppedValue, stoppedProcess_eq_stoppedValue]
        simp only [stoppedValue]
        exact hω _
    exact (h2.trans h1).trans (h_ito_raw_eq_stop i k)
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ i : Fin d,
      Xε (q : ℝ).toNNReal ω i = x₀ i +
        (∫ s in Ioc 0 (q : ℝ).toNNReal, smallNoiseDrift u T s (Xε s ω) i ∂nnvolume) +
        indepMultiIto hW (fun k s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k)
          (q : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun i ↦
      (hXε.ae_eq (q : ℝ).toNNReal i).mono fun ω hω ↦ by
        rw [indepMultiIto_apply]; exact hω
  obtain ⟨_, _, hγ_flow⟩ := clampedDetFlow_spec hcut x₀
  have hdet_uCut : EqOn (detFlow uCut 0 (T : ℝ) 0 x₀) γ (Icc 0 (T : ℝ)) := by
    have hγ_int' : ∀ t ∈ Icc 0 (T : ℝ), γ t = γ 0 + ∫ s in (0 : ℝ)..t, uCut (γ s) s :=
      fun t ht ↦ by
        rw [hγ0, hγ_int t ht]
        congr 1
        exact intervalIntegral.integral_congr fun s hs ↦ by
          have hs_mem : s ∈ Icc 0 (T : ℝ) := uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hs
          simp only [uCut, (hr₀_agree s hs_mem (γ s) (mem_closedBall_self hr₀.le)).2.2, one_smul]
    rw [← hγ0]
    exact (eq_detFlow_of_isLocalDetTrajectory_aux hr₀ ⟨le_rfl, hT⟩ hcut.Ku_nonneg
      hcut.u_continuousOn (fun τ hτ x y ↦ hcut.u_lipschitz hτ x y) hγ_cont
      (fun t ht z hz ↦ by simp only [uCut, (hr₀_agree t ht z hz).2.2, one_smul]) hγ_int').2
  have h_stop_ae : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ‖X_stop t ω - γ_stop t ω‖ ≤ S_M ω * E₁ := by
    filter_upwards [hXc_ind, hXε.ae_continuous, ae_all_iff.mpr hM_raw_cont,
      ae_all_iff.mpr hM_stop_cont, ae_all_iff.mpr hD_cont, hrat,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ h_stopped_ito i k]
      with ω hω_eq hωX hωM_raw hωM_stop hωD hω_rat hω_stop_ito
    have h_all_eq : ∀ (t : ℝ≥0) (i : Fin d),
        Xc t ω i = x₀ i + (∫ s in Ioc 0 t, smallNoiseDrift u T s (Xc s ω) i ∂nnvolume) +
          indepMultiIto hW (fun k s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k) t ω := by
      intro t i
      have h1 : Continuous fun s : ℝ≥0 ↦ Xc s ω i :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp (hXc_cont ω)
      have heqD (s : ℝ≥0) :
          ∫ r in Ioc 0 s, smallNoiseDrift u T r (Xc r ω) i ∂nnvolume =
            ∫ r in Ioc 0 s, smallNoiseDrift u T r (Xε r ω) i ∂nnvolume := by
        congr 1; ext r; rw [hω_eq r]
      have h2 : Continuous fun s : ℝ≥0 ↦ x₀ i +
          (∫ r in Ioc 0 s, smallNoiseDrift u T r (Xc r ω) i ∂nnvolume) +
          indepMultiIto hW (fun k s ω' ↦ smallNoiseDiff B T ε s (Xε s ω') i k) s ω := by
        simp_rw [heqD]; exact (continuous_const.add (hωD i)).add (hωM_raw i)
      have hsurj : Function.Surjective Real.toNNReal := fun x ↦ ⟨(x : ℝ), Real.toNNReal_coe⟩
      have hdense : DenseRange (fun q : ℚ ↦ (q : ℝ).toNNReal) :=
        hsurj.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
      refine congrFun (hdense.equalizer h1 h2 (funext fun q ↦ ?_)) t
      dsimp only [Function.comp_def]
      rw [hω_eq _, heqD]
      exact hω_rat q i
    have hγ_proj_cont : Continuous fun s : ℝ≥0 ↦ γ (Set.projIcc 0 (T : ℝ) hT s) :=
      hγ_cont.comp_continuous hproj_cont fun s ↦ (Set.projIcc 0 (T : ℝ) hT (s : ℝ)).2
    have hY_cont : Continuous fun t : ℝ≥0 ↦ X_stop t ω - γ_stop t ω :=
      (continuous_stoppedProcess (hXc_cont ω) τ_r).sub (continuous_stoppedProcess hγ_proj_cont τ_r)
    let φ (r : ℝ) : ℝ := sSup ((fun s ↦ ‖X_stop s ω - γ_stop s ω‖) '' Icc 0 r.toNNReal)
    have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) :=
      continuousOn_sSup_Icc_of_continuous hY_cont.norm T
    have hφ_ineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
        φ r ≤ S_M ω + (d : ℝ) * hcut.Ku * ∫ v in (0 : ℝ)..r, φ v := by
      intro r hr
      refine csSup_le ⟨‖X_stop 0 ω - γ_stop 0 ω‖, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hs_le_T : s ≤ T := by
        rw [← NNReal.coe_le_coe]
        exact (NNReal.coe_le_coe.mpr hs.2).trans ((Real.coe_toNNReal r hr.1).le.trans hr.2)
      have hsr : (s : ℝ) ≤ r := (NNReal.coe_le_coe.mpr hs.2).trans (Real.coe_toNNReal r hr.1).le
      let s' : ℝ≥0 := if (s : WithTop ℝ≥0) ≤ τ_r ω then s else (τ_r ω).untopA
      have hs'_le : s' ≤ s ∧ (s' : WithTop ℝ≥0) ≤ τ_r ω := by
        by_cases hle : (s : WithTop ℝ≥0) ≤ τ_r ω
        · dsimp only [s']; rw [ite_eq_left hle]; exact ⟨le_rfl, hle⟩
        · have hlt : τ_r ω < (s : WithTop ℝ≥0) := lt_of_not_ge hle
          have hne : τ_r ω ≠ ⊤ := ne_top_of_lt hlt
          have hcoe : ((τ_r ω).untopA : WithTop ℝ≥0) = τ_r ω := by
            rw [WithTop.untopA_eq_untop hne, WithTop.coe_untop]
          dsimp only [s']; rw [ite_eq_right hle]
          refine ⟨WithTop.coe_le_coe.mp (hcoe ▸ hlt.le), hcoe.le⟩
      have hs'_T : s' ≤ T := hs'_le.1.trans hs_le_T
      have hstop_euc (f : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)) :
          stoppedProcess f τ_r s ω = f s' ω := by
        by_cases hle : (s : WithTop ℝ≥0) ≤ τ_r ω
        · dsimp only [s']; rw [ite_eq_left hle, stoppedProcess_eq_of_le hle]
        · dsimp only [s']; rw [ite_eq_right hle, stoppedProcess_eq_of_ge (not_le.mp hle).le]
      have hstop_real (f : ℝ≥0 → Ω₀ → ℝ) :
          stoppedProcess f τ_r s ω = f s' ω := by
        by_cases hle : (s : WithTop ℝ≥0) ≤ τ_r ω
        · dsimp only [s']; rw [ite_eq_left hle, stoppedProcess_eq_of_le hle]
        · dsimp only [s']; rw [ite_eq_right hle, stoppedProcess_eq_of_ge (not_le.mp hle).le]
      have hcoord (i : Fin d) :
          |X_stop s ω i - γ_stop s ω i| ≤
            sSup ((fun z ↦ |indepMultiIto hW_aug (H_stop i) z ω|) '' Icc 0 T) +
            hcut.Ku * ∫ v in (0 : ℝ)..r, φ v := by
        have hXγ_eq : X_stop s ω i - γ_stop s ω i = Xc s' ω i - γp s' ω i := by
          dsimp only [X_stop, γ_stop]
          rw [hstop_euc Xc, hstop_euc γp]
        have hγp_eq : γp s' ω = clampedDetFlow uCut T x₀ s' := by
          dsimp only [γp]
          have hs'_mem : (s' : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s'.coe_nonneg, NNReal.coe_le_coe.mpr hs'_T⟩
          rw [Set.projIcc_of_mem hT hs'_mem, hγ_flow (s' : ℝ) hs'_mem, hdet_uCut hs'_mem]
        have hX_int :
            ∫ z in Ioc 0 s', smallNoiseDrift u T z (Xc z ω) i ∂nnvolume =
              ∫ z in Ioc 0 s', smallNoiseDrift uCut T z (X_stop z ω) i ∂nnvolume := by
          refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
          have hz_le : (z : WithTop ℝ≥0) ≤ τ_r ω :=
            (WithTop.coe_le_coe.mpr hz.2).trans hs'_le.2
          have hdist : ‖Xc z ω - γ (Set.projIcc 0 (T : ℝ) hT z)‖ ≤ r₀ :=
            norm_sub_le_of_le_exitStoppingTime T hγ_cont hr₀.le hXc_cont
              (fun ω' ↦ by rw [hXc_init ω', hγ0]) hz_le
          have hψ1 : ψ (Xc z ω) = 1 :=
            (hr₀_agree _ (Set.projIcc 0 (T : ℝ) hT z).2 (Xc z ω)
              (mem_closedBall_iff_norm.mpr hdist)).2.2
          have hXz : X_stop z ω = Xc z ω := stoppedProcess_eq_of_le hz_le
          simp only [smallNoiseDrift_apply, uCut, hXz, PiLp.smul_apply, smul_eq_mul, hψ1, one_mul]
        have hγ_int :
            ∫ z in Ioc 0 s', smallNoiseDrift uCut T z (clampedDetFlow uCut T x₀ z) i ∂nnvolume =
              ∫ z in Ioc 0 s', smallNoiseDrift uCut T z (γ_stop z ω) i ∂nnvolume := by
          refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
          have hz_T : z ≤ T := hz.2.trans hs'_T
          have hz_mem : (z : ℝ) ∈ Icc 0 (T : ℝ) := ⟨z.coe_nonneg, NNReal.coe_le_coe.mpr hz_T⟩
          have hz_le : (z : WithTop ℝ≥0) ≤ τ_r ω :=
            (WithTop.coe_le_coe.mpr hz.2).trans hs'_le.2
          have hγz : γ_stop z ω = γ (z : ℝ) := by
            dsimp only [γ_stop]
            rw [stoppedProcess_eq_of_le hz_le]; simp [γp, Set.projIcc_of_mem hT hz_mem]
          rw [hγz, hγ_flow (z : ℝ) hz_mem, hdet_uCut hz_mem]
        have h_ito_eq :
            indepMultiIto hW (fun k z ω' ↦ smallNoiseDiff B T ε z (Xε z ω') i k) s' ω =
              indepMultiIto hW_aug (H_stop i) s ω := by
          simp only [indepMultiIto_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hstop_real ((hW.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun z ω' ↦ smallNoiseDiff B T ε z (Xε z ω') i k))]
          exact hω_stop_ito i k s
        have hX_stop_int :
            IntegrableOn (fun z ↦ smallNoiseDrift uCut T z (X_stop z ω) i) (Ioc 0 s') nnvolume := by
          have hc : Continuous fun z : ℝ≥0 ↦ smallNoiseDrift uCut T z (X_stop z ω) i := by
            simp_rw [smallNoiseDrift_apply]
            exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
              (hcut.u_continuousOn.comp_continuous
                ((continuous_stoppedProcess (hXc_cont ω) τ_r).prodMk hproj_cont)
                fun z ↦ ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) hT z).2⟩)
          exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hγ_stop_int :
            IntegrableOn (fun z ↦ smallNoiseDrift uCut T z (γ_stop z ω) i) (Ioc 0 s') nnvolume := by
          have hc : Continuous fun z : ℝ≥0 ↦ smallNoiseDrift uCut T z (γ_stop z ω) i := by
            simp_rw [smallNoiseDrift_apply]
            exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
              (hcut.u_continuousOn.comp_continuous
                ((continuous_stoppedProcess (X := γp) hγ_proj_cont τ_r).prodMk hproj_cont)
                fun z ↦ ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) hT z).2⟩)
          exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have heq_coord : X_stop s ω i - γ_stop s ω i =
            (∫ z in Ioc 0 s', (smallNoiseDrift uCut T z (X_stop z ω) i -
              smallNoiseDrift uCut T z (γ_stop z ω) i) ∂nnvolume) +
              indepMultiIto hW_aug (H_stop i) s ω := by
          rw [hXγ_eq, hγp_eq, h_all_eq s' i, clampedDetFlow_coord_eq_integral hcut x₀ s' i,
            hX_int, hγ_int, integral_sub hX_stop_int hγ_stop_int, h_ito_eq]
          ring
        rw [heq_coord]
        have hM_le : |indepMultiIto hW_aug (H_stop i) s ω| ≤
            sSup ((fun z ↦ |indepMultiIto hW_aug (H_stop i) z ω|) '' Icc 0 T) :=
          le_csSup (isCompact_Icc.image (hωM_stop i).abs).bddAbove ⟨s, ⟨zero_le, hs_le_T⟩, rfl⟩
        have hD_int_lip :
            |∫ z in Ioc 0 s', (smallNoiseDrift uCut T z (X_stop z ω) i -
              smallNoiseDrift uCut T z (γ_stop z ω) i) ∂nnvolume| ≤
            ∫ z in Ioc 0 s, hcut.Ku * ‖X_stop z ω - γ_stop z ω‖ ∂nnvolume := by
          have hc : Continuous fun z : ℝ≥0 ↦
              ‖smallNoiseDrift uCut T z (X_stop z ω) i -
                smallNoiseDrift uCut T z (γ_stop z ω) i‖ := by
            simp_rw [smallNoiseDrift_apply]
            exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
              (hcut.u_continuousOn.comp_continuous
                ((continuous_stoppedProcess (hXc_cont ω) τ_r).prodMk hproj_cont)
                fun z ↦ ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) hT z).2⟩) |>.sub
              ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
                (hcut.u_continuousOn.comp_continuous
                  ((continuous_stoppedProcess (X := γp) hγ_proj_cont τ_r).prodMk hproj_cont)
                  fun z ↦ ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) hT z).2⟩))).norm
          have hrhs_int : IntegrableOn (fun z ↦ hcut.Ku * ‖X_stop z ω - γ_stop z ω‖)
              (Ioc 0 s) nnvolume :=
            ((continuous_const.mul hY_cont.norm).continuousOn.integrableOn_Icc).mono_set
              Ioc_subset_Icc_self
          have h1 : |∫ z in Ioc 0 s', (smallNoiseDrift uCut T z (X_stop z ω) i -
                smallNoiseDrift uCut T z (γ_stop z ω) i) ∂nnvolume| ≤
              ∫ z in Ioc 0 s', hcut.Ku * ‖X_stop z ω - γ_stop z ω‖ ∂nnvolume := by
            refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
              (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (hrhs_int.mono_set (Ioc_subset_Ioc_right hs'_le.1)) measurableSet_Ioc fun z _ ↦ ?_)
            simp only [Real.norm_eq_abs, smallNoiseDrift_apply]
            exact (PiLp.norm_apply_le _ i).trans
              (hcut.u_lipschitz (Set.projIcc 0 (T : ℝ) hT z).2 (X_stop z ω) (γ_stop z ω))
          have h2 : ∫ z in Ioc 0 s', hcut.Ku * ‖X_stop z ω - γ_stop z ω‖ ∂nnvolume ≤
              ∫ z in Ioc 0 s, hcut.Ku * ‖X_stop z ω - γ_stop z ω‖ ∂nnvolume :=
            setIntegral_mono_set hrhs_int (Filter.Eventually.of_forall fun z ↦
              mul_nonneg hcut.Ku_nonneg (norm_nonneg _))
              (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hs'_le.1))
          exact h1.trans h2
        have hnn_eq : ∫ z in Ioc 0 s, hcut.Ku * ‖X_stop z ω - γ_stop z ω‖ ∂nnvolume =
            ∫ v in (0 : ℝ)..(s : ℝ), hcut.Ku * ‖X_stop v.toNNReal ω - γ_stop v.toNNReal ω‖ := by
          rw [intervalIntegral.integral_of_le s.coe_nonneg, ← map_coe_timeMeasure s,
            NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
          simp only [timeMeasure_def, nnvolume_def, Real.toNNReal_coe]
        have hint_mono :
            ∫ v in (0 : ℝ)..(s : ℝ), hcut.Ku * ‖X_stop v.toNNReal ω - γ_stop v.toNNReal ω‖ ≤
              ∫ v in (0 : ℝ)..r, hcut.Ku * φ v := by
          have hcont1 : Continuous fun v : ℝ ↦
              hcut.Ku * ‖X_stop v.toNNReal ω - γ_stop v.toNNReal ω‖ :=
            continuous_const.mul (hY_cont.norm.comp continuous_real_toNNReal)
          calc ∫ v in (0 : ℝ)..(s : ℝ), hcut.Ku * ‖X_stop v.toNNReal ω - γ_stop v.toNNReal ω‖
              ≤ ∫ v in (0 : ℝ)..(s : ℝ), hcut.Ku * φ v :=
                intervalIntegral.integral_mono_on s.coe_nonneg (hcont1.intervalIntegrable 0 (s : ℝ))
                  (((hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩
                    ⟨s.coe_nonneg, hsr.trans hr.2⟩)).const_mul hcut.Ku).intervalIntegrable)
                  fun v _ ↦ mul_le_mul_of_nonneg_left
                    (le_csSup (isCompact_Icc.image hY_cont.norm).bddAbove
                      ⟨v.toNNReal, ⟨zero_le, le_rfl⟩, rfl⟩) hcut.Ku_nonneg
            _ ≤ ∫ v in (0 : ℝ)..r, hcut.Ku * φ v :=
                intervalIntegral.integral_mono_interval le_rfl s.coe_nonneg hsr
                  (Filter.Eventually.of_forall fun v ↦
                    mul_nonneg hcut.Ku_nonneg
                      (Real.sSup_nonneg fun x hx ↦ by
                        rcases hx with ⟨_, _, rfl⟩; exact norm_nonneg _))
                  (((hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ hr)).const_mul
                    hcut.Ku).intervalIntegrable)
        rw [hnn_eq] at hD_int_lip
        have hD_le : |∫ z in Ioc 0 s', (smallNoiseDrift uCut T z (X_stop z ω) i -
              smallNoiseDrift uCut T z (γ_stop z ω) i) ∂nnvolume| ≤
            hcut.Ku * ∫ v in (0 : ℝ)..r, φ v := by
          simpa only [intervalIntegral.integral_const_mul] using hD_int_lip.trans hint_mono
        exact (abs_add_le _ _).trans (by rw [add_comm]; exact add_le_add hM_le hD_le)
      calc ‖X_stop s ω - γ_stop s ω‖
          ≤ ∑ i : Fin d, |X_stop s ω i - γ_stop s ω i| := norm_euclideanSpace_le_sum_abs _
        _ ≤ ∑ i : Fin d, (sSup ((fun z ↦ |indepMultiIto hW_aug (H_stop i) z ω|) '' Icc 0 T) +
              hcut.Ku * ∫ v in (0 : ℝ)..r, φ v) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = S_M ω + (d : ℝ) * hcut.Ku * ∫ v in (0 : ℝ)..r, φ v := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; ring
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont
      (mul_nonneg (Nat.cast_nonneg d) hcut.Ku_nonneg) hφ_ineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    intro t ht
    have hle : ‖X_stop t ω - γ_stop t ω‖ ≤ φ (T : ℝ) := by
      dsimp only [φ]; rw [Real.toNNReal_coe]
      exact le_csSup (isCompact_Icc.image hY_cont.norm).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩
    simpa only [sub_zero] using hle.trans hgr
  have hγ_proj_cont : Continuous fun s : ℝ≥0 ↦ γ (Set.projIcc 0 (T : ℝ) hT s) :=
    hγ_cont.comp_continuous hproj_cont fun s ↦ (Set.projIcc 0 (T : ℝ) hT (s : ℝ)).2
  have hXc_sa : StronglyAdapted ℱ_aug Xc := fun s ↦ (hXc_ad s).stronglyMeasurable
  have hγp_sa : StronglyAdapted ℱ_aug γp := fun s ↦
    (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦
      γ (Set.projIcc 0 (T : ℝ) T.coe_nonneg s)).comp_stronglyMeasurable (hXc_sa s)
  have hX_stop_sa : StronglyAdapted ℱ_aug X_stop := hXc_sa.stoppedProcess hXc_cont hτ_stop
  have hγ_stop_sa : StronglyAdapted ℱ_aug γ_stop :=
    hγp_sa.stoppedProcess (fun _ ↦ hγ_proj_cont) hτ_stop
  have hdiff_meas (t : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ X_stop t ω - γ_stop t ω) P :=
    (((hX_stop_sa t).sub (hγ_stop_sa t)).mono (ℱ_aug.le t)).aestronglyMeasurable
  have hE1_nn : 0 ≤ E₁ := Real.exp_nonneg _
  have hpow4_bound : ∀ t ≤ T,
      Integrable (fun ω ↦ ‖X_stop t ω - γ_stop t ω‖ ^ 4) P ∧
      ∫ ω, ‖X_stop t ω - γ_stop t ω‖ ^ 4 ∂P ≤ C₄ * ε ^ 4 := by
    intro t ht
    have hYt_lp : MemLp (fun ω ↦ X_stop t ω - γ_stop t ω) 4 P := by
      refine MemLp.of_le_mul (c := E₁) hSM_lp4 (hdiff_meas t) (h_stop_ae.mono fun ω hω ↦ ?_)
      have hSM_nn : 0 ≤ S_M ω := Finset.sum_nonneg fun i _ ↦
        Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
      rw [Real.norm_of_nonneg hSM_nn, mul_comm]
      exact hω t ht
    have hint : Integrable (fun ω ↦ ‖X_stop t ω - γ_stop t ω‖ ^ 4) P := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        hYt_lp.integrable_norm_rpow (by norm_num) (by norm_num)
    refine ⟨hint, ?_⟩
    have hSM4_int : Integrable (fun ω ↦ (S_M ω) ^ 4) P := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_pow,
        Even.pow_abs (by decide : Even 4)] using
        hSM_lp4.integrable_norm_rpow (by norm_num) (by norm_num)
    have hE4 : E₁ ^ 4 = Real.exp (4 * (d : ℝ) * hcut.Ku * (T : ℝ)) := by
      dsimp only [E₁]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc ∫ ω, ‖X_stop t ω - γ_stop t ω‖ ^ 4 ∂P
        ≤ ∫ ω, E₁ ^ 4 * (S_M ω) ^ 4 ∂P :=
          integral_mono_ae hint (hSM4_int.const_mul _) (h_stop_ae.mono fun ω hω ↦
            (pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 4).trans_eq (by rw [mul_pow, mul_comm]))
      _ = E₁ ^ 4 * ∫ ω, (S_M ω) ^ 4 ∂P := integral_const_mul _ _
      _ ≤ E₁ ^ 4 * ((d : ℝ) ^ 4 * bdgConst 4 *
            ((m : ℝ) * hcut.Bmax ^ 2 * (T : ℝ)) ^ 2 * ε ^ 4) :=
          mul_le_mul_of_nonneg_left hSM_bdg4 (pow_nonneg hE1_nn 4)
      _ = C₄ * ε ^ 4 := by simp only [C₄]; ring
  have hpow8_bound : ∀ t ≤ T,
      Integrable (fun ω ↦ ‖X_stop t ω - γ_stop t ω‖ ^ 8) P ∧
      ∫ ω, ‖X_stop t ω - γ_stop t ω‖ ^ 8 ∂P ≤ C₈ * ε ^ 8 := by
    intro t ht
    have hYt_lp : MemLp (fun ω ↦ X_stop t ω - γ_stop t ω) 8 P := by
      refine MemLp.of_le_mul (c := E₁) hSM_lp8 (hdiff_meas t) (h_stop_ae.mono fun ω hω ↦ ?_)
      have hSM_nn : 0 ≤ S_M ω := Finset.sum_nonneg fun i _ ↦
        Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
      rw [Real.norm_of_nonneg hSM_nn, mul_comm]
      exact hω t ht
    have hint : Integrable (fun ω ↦ ‖X_stop t ω - γ_stop t ω‖ ^ 8) P := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        hYt_lp.integrable_norm_rpow (by norm_num) (by norm_num)
    refine ⟨hint, ?_⟩
    have hSM8_int : Integrable (fun ω ↦ (S_M ω) ^ 8) P := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_pow,
        Even.pow_abs (by decide : Even 8)] using
        hSM_lp8.integrable_norm_rpow (by norm_num) (by norm_num)
    calc ∫ ω, ‖X_stop t ω - γ_stop t ω‖ ^ 8 ∂P
        ≤ ∫ ω, E₁ ^ 8 * (S_M ω) ^ 8 ∂P :=
          integral_mono_ae hint (hSM8_int.const_mul _) (h_stop_ae.mono fun ω hω ↦
            (pow_le_pow_left₀ (norm_nonneg _) (hω t ht) 8).trans_eq (by rw [mul_pow, mul_comm]))
      _ = E₁ ^ 8 * ∫ ω, (S_M ω) ^ 8 ∂P := integral_const_mul _ _
      _ ≤ E₁ ^ 8 * ((d : ℝ) ^ 8 * bdgConst 8 *
            ((m : ℝ) * hcut.Bmax ^ 2 * (T : ℝ)) ^ 4 * ε ^ 8) :=
          mul_le_mul_of_nonneg_left hSM_bdg8 (pow_nonneg hE1_nn 8)
      _ = C₈ * ε ^ 8 := by simp only [C₈]; ring
  have hmarkov : P.real {ω | τ_r ω ≤ (T : WithTop ℝ≥0)} ≤ (C₈ / r₀ ^ 8) * ε ^ 8 := by
    have hr08 : 0 < r₀ ^ 8 := pow_pos hr₀ 8
    have hsub : {ω | τ_r ω ≤ (T : WithTop ℝ≥0)} ⊆
        {ω | r₀ ^ 8 ≤ ‖X_stop T ω - γ_stop T ω‖ ^ 8} := fun ω hω ↦
      pow_le_pow_left₀ hr₀.le
        (norm_stoppedProcess_ge_of_exitStoppingTime_le T hγ_cont hXc_cont hω) 8
    have hm := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω ↦ pow_nonneg (norm_nonneg (X_stop T ω - γ_stop T ω)) 8)
      (hpow8_bound T le_rfl).1 (r₀ ^ 8)
    have hmono : P.real {ω | τ_r ω ≤ (T : WithTop ℝ≥0)} ≤
        P.real {ω | r₀ ^ 8 ≤ ‖X_stop T ω - γ_stop T ω‖ ^ 8} :=
      measureReal_mono hsub
    have hdiv : P.real {ω | r₀ ^ 8 ≤ ‖X_stop T ω - γ_stop T ω‖ ^ 8} ≤ (C₈ * ε ^ 8) / r₀ ^ 8 := by
      rw [le_div_iff₀ hr08, mul_comm]
      exact hm.trans (hpow8_bound T le_rfl).2
    exact (hmono.trans hdiv).trans_eq (by ring)
  have hagree_gt : ∀ᵐ ω ∂P,
      (T : WithTop ℝ≥0) < τ_r ω → X_stop T ω = Xε T ω ∧ γ_stop T ω = γ (T : ℝ) := by
    filter_upwards [hXc_ind] with ω hω hlt
    have hle : (T : WithTop ℝ≥0) ≤ τ_r ω := hlt.le
    refine ⟨?_, ?_⟩
    · dsimp only [X_stop]; rw [stoppedProcess_eq_of_le hle]; exact hω T
    · dsimp only [γ_stop]; rw [stoppedProcess_eq_of_le hle]
      simp [γp]
  exact ⟨hτ_stop, hpow4_bound, hpow8_bound, hmarkov, hagree_gt⟩

end ExitTimeLocalization

end Papers.arxiv_2606_19681
