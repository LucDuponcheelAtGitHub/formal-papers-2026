module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet: the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 Carles Rovira, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.PoissonLimit
public import PaperLib.Probability.LevyProcess.UnitPoissonProcess
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2610_23347.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Canonical Uniform Transport Processes and Poisson/Bernoulli Realization

Connects `uniformTransportProcess` (`Defs.lean`) to the canonical `PaperLib` unit-rate Poisson
process (`ProbabilityTheory.IsUnitPoissonProcess` and `ProbabilityTheory.stdPoissonProcess`) and
an independent `Bernoulli(1 / 2)` initial sign:

1. **Poisson bridge**: `isUnitPoissonProcess_stdPoissonProcess` proves that the coerced canonical
   process `(t, ω) ↦ (stdPoissonProcess t.toNNReal ω : ℝ)` under `stdExpSpace` satisfies
   `IsUnitPoissonProcess`.
2. **Automatic integrability, Lipschitz, and measurability**: for any `IsUnitPoissonProcess P N`,
   the piecewise integrand `r ↦ (-1 : ℝ) ^ ⌊N (n^2 r) ω⌋₊` is `IntervalIntegrable` everywhere,
   and `uniformTransportProcess n A (fun u ω ↦ ⌊N u ω⌋₊)` is continuous, measurable, `n`-Lipschitz,
   and bounded by `n` on `[0, 1]`.
3. **Canonical uniform transport law (`canonTransportMeasure`, `canonUniformTransport`,
   `HasUniformTransportLaw`, `IsUniformTransportGenerator`)**: characterizes the law of
   `X_n(t) = n (-1)^A ∫_0^t (-1)^{N(n^2 r)} dr` (`rateBrownian.tex`, Section 2, lines 146–159) and
   proves that every `IsUniformTransportGenerator` realizes `HasUniformTransportLaw`.
4. **Full Section 2 input (`IsUniformTransportApprox`)**: strengthens `IsOneParamTransportApprox`
   by requiring each strip approximation `\wt W_k^{(n)}` (`1 ≤ k ≤ L`) to satisfy
   `HasUniformTransportLaw P n (wtWn n k)`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2610_23347

/-! ### 1. Bridge from `stdPoissonProcess` to `IsUnitPoissonProcess` -/

private lemma toNNReal_sub_toNNReal {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    t.toNNReal - s.toNNReal = (t - s).toNNReal := by
  ext
  rw [NNReal.coe_sub (Real.toNNReal_mono hst), Real.coe_toNNReal _ (hs.trans hst),
    Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (sub_nonneg.mpr hst)]

private lemma stdExpSpace_sub_ne_zero {a b : ℝ≥0} (hab : a ≤ b) :
    stdExpSpace {ω | stdPoissonProcess b ω - stdPoissonProcess a ω ≠ 0} =
      1 - ENNReal.ofReal (Real.exp (-((b : ℝ) - (a : ℝ)))) := by
  have hinc := hasLaw_sub_stdPoissonProcess hab
  have heq : {ω | stdPoissonProcess b ω - stdPoissonProcess a ω ≠ 0} =
      {ω | stdPoissonProcess b ω - stdPoissonProcess a ω = 0}ᶜ := rfl
  have hm0 : MeasurableSet {ω | stdPoissonProcess b ω - stdPoissonProcess a ω = 0} :=
    ((measurable_stdPoissonProcess b).sub (measurable_stdPoissonProcess a))
      (measurableSet_singleton 0)
  have h0 : stdExpSpace {ω | stdPoissonProcess b ω - stdPoissonProcess a ω = 0} =
      poissonMeasure (b - a) {0} := hinc.measure_eq (measurableSet_singleton 0)
  rw [heq, prob_compl_eq_one_sub hm0, h0, poissonMeasure_singleton, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, div_one, NNReal.coe_sub hab]

/-- The canonical `stdPoissonProcess` under `stdExpSpace`, extended by `0` on `(-∞, 0]`, is a
unit-rate Poisson process (`IsUnitPoissonProcess`). -/
theorem isUnitPoissonProcess_stdPoissonProcess :
    IsUnitPoissonProcess stdExpSpace (fun t ω ↦ (stdPoissonProcess t.toNNReal ω : ℝ)) := by
  let N : ℝ → (ℕ → ℝ) → ℝ := fun t ω ↦ (stdPoissonProcess t.toNNReal ω : ℝ)
  have hzero : ∀ ω, ∀ ⦃t : ℝ⦄, t ≤ 0 → N t ω = 0 := fun ω t ht ↦ by
    simp [N, Real.toNNReal_of_nonpos ht, stdPoissonProcess_zero]
  have hmono : ∀ ω, MonotoneOn (N · ω) (Ici 0) := fun ω _ _ _ _ hst ↦
    Nat.cast_le.mpr (monotone_stdPoissonProcess ω (Real.toNNReal_mono hst))
  have hmeas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t) := fun t _ ↦
    measurable_from_top.comp (measurable_stdPoissonProcess t.toNNReal)
  have hlaw : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasLaw (N t) ((poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ)) stdExpSpace := fun t _ ↦
    ⟨(measurable_from_top.comp (measurable_stdPoissonProcess t.toNNReal)).aemeasurable, by
      change stdExpSpace.map ((Nat.cast : ℕ → ℝ) ∘ stdPoissonProcess t.toNNReal) = _
      rw [← Measure.map_map measurable_from_top (measurable_stdPoissonProcess t.toNNReal),
        (hasLaw_stdPoissonProcess t.toNNReal).map_eq]⟩
  have hcadlag : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ N (t : ℝ) ω) := fun ω ↦ by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ stdPoissonProcess s ω) (Set.Ioi t) t :=
        isRightContinuous_stdPoissonProcess ω t
      have heq_f : (fun s : ℝ≥0 ↦ N (s : ℝ) ω) = fun s : ℝ≥0 ↦ (stdPoissonProcess s ω : ℝ) := by
        ext s; simp [N]
      rw [heq_f]
      exact continuous_of_discreteTopology.continuousAt.comp_continuousWithinAt hrc
    · have hm : Monotone (fun s : ℝ≥0 ↦ N (s : ℝ) ω) := fun _ _ h ↦ by
        simp only [N, Real.toNNReal_coe]
        exact Nat.cast_le.mpr (monotone_stdPoissonProcess ω h)
      exact ⟨_, hm.tendsto_nhdsLT t⟩
  have hindep : HasIndepIncrements (fun t : ℝ≥0 ↦ N (t : ℝ)) stdExpSpace := by
    intro r t ht
    have hsub_eq : (fun (i : Fin r) ω ↦ N (t i.succ : ℝ) ω - N (t i.castSucc : ℝ) ω) =
        fun (i : Fin r) ω ↦
          ((stdPoissonProcess (t i.succ) ω - stdPoissonProcess (t i.castSucc) ω : ℕ) : ℝ) := by
      ext i ω
      simp only [N, Real.toNNReal_coe]
      exact (Nat.cast_sub (monotone_stdPoissonProcess ω (ht (Fin.castSucc_le_succ i)))).symm
    rw [hsub_eq]
    exact (indepFun_stdPoissonProcess_increments ht).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ measurable_from_top)
  have hmap : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      Measure.map (fun ω ↦ N t ω - N s ω) stdExpSpace = Measure.map (N (t - s)) stdExpSpace := by
    intro s t hs hst
    have heq : (fun ω ↦ N t ω - N s ω) =
        fun ω ↦ ((stdPoissonProcess t.toNNReal ω - stdPoissonProcess s.toNNReal ω : ℕ) : ℝ) := by
      ext ω
      exact (Nat.cast_sub (monotone_stdPoissonProcess ω (Real.toNNReal_mono hst))).symm
    rw [heq]
    have hl1 : HasLaw (fun ω ↦ ((stdPoissonProcess t.toNNReal ω -
        stdPoissonProcess s.toNNReal ω : ℕ) : ℝ))
        ((poissonMeasure (t.toNNReal - s.toNNReal)).map (Nat.cast : ℕ → ℝ)) stdExpSpace :=
      ⟨(measurable_from_top.comp ((measurable_stdPoissonProcess _).sub
          (measurable_stdPoissonProcess _))).aemeasurable, by
        have hsub_meas : Measurable (fun ω ↦
            stdPoissonProcess t.toNNReal ω - stdPoissonProcess s.toNNReal ω) :=
          (measurable_stdPoissonProcess _).sub (measurable_stdPoissonProcess _)
        change stdExpSpace.map ((Nat.cast : ℕ → ℝ) ∘ fun ω ↦
            stdPoissonProcess t.toNNReal ω - stdPoissonProcess s.toNNReal ω) = _
        rw [← Measure.map_map measurable_from_top hsub_meas,
          (hasLaw_sub_stdPoissonProcess (Real.toNNReal_mono hst)).map_eq]⟩
    have hl2 := hlaw (sub_nonneg.mpr hst)
    rw [hl1.map_eq, hl2.map_eq, toNNReal_sub_toNNReal hs hst]
  have htend : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ stdExpSpace {ω | ε < ‖N s ω - N t ω‖}) (𝓝[Ici 0] t) (𝓝 0) := by
    intro t ht ε hε
    have hle : ∀ s ∈ Ici (0 : ℝ),
        stdExpSpace {ω | ε < ‖N s ω - N t ω‖} ≤ 1 - ENNReal.ofReal (Real.exp (-|s - t|)) := by
      intro s hs
      have hs0 : 0 ≤ s := hs
      rcases le_total s t with hst | hts
      · have hsub : {ω | ε < ‖N s ω - N t ω‖} ⊆
            {ω | stdPoissonProcess t.toNNReal ω - stdPoissonProcess s.toNNReal ω ≠ 0} := by
          intro ω hω heq0
          have hle_n : stdPoissonProcess s.toNNReal ω ≤ stdPoissonProcess t.toNNReal ω :=
            monotone_stdPoissonProcess ω (Real.toNNReal_mono hst)
          have h1 : stdPoissonProcess s.toNNReal ω = stdPoissonProcess t.toNNReal ω := by omega
          simp only [Set.mem_ofPred_eq, N, h1, sub_self, norm_zero] at hω
          exact hε.not_ge hω.le
        refine (measure_mono hsub).trans ?_
        rw [stdExpSpace_sub_ne_zero (Real.toNNReal_mono hst),
          Real.coe_toNNReal _ ht, Real.coe_toNNReal _ hs0,
          abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, neg_neg]
      · have hsub : {ω | ε < ‖N s ω - N t ω‖} ⊆
            {ω | stdPoissonProcess s.toNNReal ω - stdPoissonProcess t.toNNReal ω ≠ 0} := by
          intro ω hω heq0
          have hle_n : stdPoissonProcess t.toNNReal ω ≤ stdPoissonProcess s.toNNReal ω :=
            monotone_stdPoissonProcess ω (Real.toNNReal_mono hts)
          have h1 : stdPoissonProcess t.toNNReal ω = stdPoissonProcess s.toNNReal ω := by omega
          simp only [Set.mem_ofPred_eq, N, h1, sub_self, norm_zero] at hω
          exact hε.not_ge hω.le
        refine (measure_mono hsub).trans ?_
        rw [stdExpSpace_sub_ne_zero (Real.toNNReal_mono hts),
          Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ ht, abs_of_nonneg (sub_nonneg.mpr hts)]
    have hlim : Tendsto (fun s : ℝ ↦ (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-|s - t|)))
        (𝓝[Ici 0] t) (𝓝 0) := by
      have h0 : (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-|t - t|)) = 0 := by simp
      rw [← h0]
      refine ENNReal.Tendsto.sub tendsto_const_nhds
        ((ENNReal.continuous_ofReal.continuousAt.comp
          (by fun_prop : Continuous fun s ↦ Real.exp (-|s - t|)).continuousAt).continuousWithinAt)
        (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ zero_le) (eventually_mem_nhdsWithin.mono hle)
  rw [isUnitPoissonProcess_iff, isSubordinator_iff, isLevyProcess_iff, isLevyProcessInProb_iff]
  exact ⟨⟨⟨⟨inferInstance, hmeas, Eventually.of_forall fun ω ↦ hzero ω le_rfl,
    hindep, hmap, htend⟩, hcadlag, fun ω ↦ hzero ω le_rfl⟩, hmono⟩, hzero, hlaw⟩

/-! ### 2. Automatic regularity of `uniformTransportProcess` for `IsUnitPoissonProcess` -/

section PoissonTransportAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → ℝ}

/-- Every sample path `r ↦ ⌊N r ω⌋₊` of a unit-rate Poisson process is monotone on `ℝ`. -/
theorem monotone_floor_of_isUnitPoissonProcess (hN : IsUnitPoissonProcess P N) (ω : Ω) :
    Monotone (fun r : ℝ ↦ ⌊N r ω⌋₊) := by
  intro a b hab
  dsimp only
  rcases le_or_gt 0 a with ha | ha
  · exact Nat.floor_mono (hN.monotoneOn ω ha (ha.trans hab) hab)
  · rw [hN.zero_of_nonpos ω ha.le, Nat.floor_zero]
    exact Nat.zero_le _

/-- For any unit-rate Poisson process `N`, the integrand `r ↦ (-1 : ℝ) ^ ⌊N (n^2 r) ω⌋₊` is
automatically `IntervalIntegrable` on every interval `[a, b]`. -/
theorem intervalIntegrable_neg_one_pow_floor (hN : IsUnitPoissonProcess P N)
    (n : ℕ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ (-1 : ℝ) ^ ⌊N ((n : ℝ) ^ 2 * r) ω⌋₊) volume a b := by
  have hm : Measurable (fun r : ℝ ↦ (-1 : ℝ) ^ ⌊N ((n : ℝ) ^ 2 * r) ω⌋₊) :=
    measurable_const.pow
      (((monotone_floor_of_isUnitPoissonProcess hN ω).comp
        (monotone_id.const_mul (sq_nonneg (n : ℝ)))).measurable)
  refine IntervalIntegrable.mono_fun' (μ := volume) (a := a) (b := b)
    (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun r ↦ by dsimp only; rw [Real.norm_eq_abs, abs_neg_one_pow]

/-- Speed-`n` Lipschitz property `|X_n(t) - X_n(t')| ≤ n |t - t'|` for any `IsUnitPoissonProcess`,
without requiring an extra `IntervalIntegrable` hypothesis. -/
theorem abs_uniformTransportProcess_sub_le_of_isUnitPoissonProcess
    (hN : IsUnitPoissonProcess P N) (n : ℕ) (A : Ω → ℕ) (t t' : ℝ) (ω : Ω) :
    |uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) t ω -
      uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) t' ω| ≤ (n : ℝ) * |t - t'| :=
  abs_uniformTransportProcess_sub_le n A (fun u ω' ↦ ⌊N u ω'⌋₊)
    (intervalIntegrable_neg_one_pow_floor hN n) t t' ω

/-- Amplitude bound `|X_n(t)| ≤ n` on `[0, 1]` for any `IsUnitPoissonProcess`, without requiring
an extra `IntervalIntegrable` hypothesis. -/
theorem abs_uniformTransportProcess_le_of_isUnitPoissonProcess
    (hN : IsUnitPoissonProcess P N) (n : ℕ) (A : Ω → ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ω : Ω) :
    |uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) t ω| ≤ (n : ℝ) :=
  abs_uniformTransportProcess_le n A (fun u ω' ↦ ⌊N u ω'⌋₊)
    (intervalIntegrable_neg_one_pow_floor hN n) ht ω

/-- Pathwise continuity of `uniformTransportProcess` for any `IsUnitPoissonProcess`. -/
theorem continuous_uniformTransportProcess_of_isUnitPoissonProcess
    (hN : IsUnitPoissonProcess P N) (n : ℕ) (A : Ω → ℕ) (ω : Ω) :
    Continuous (fun t : ℝ ↦ uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) t ω) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / ((n : ℝ) + 1), by positivity, fun {t} ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  by_cases hn0 : n = 0
  · subst hn0
    have hle : |uniformTransportProcess 0 A (fun u ω' ↦ ⌊N u ω'⌋₊) t ω -
        uniformTransportProcess 0 A (fun u ω' ↦ ⌊N u ω'⌋₊) t₀ ω| ≤ 0 := by
      simp
    linarith
  · calc |uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) t ω -
          uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) t₀ ω|
        ≤ (n : ℝ) * |t - t₀| :=
            abs_uniformTransportProcess_sub_le_of_isUnitPoissonProcess hN n A t t₀ ω
      _ < (n : ℝ) * (ε / ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left ht (by positivity)
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Measurability of `uniformTransportProcess` at any time `t : ℝ` for any `IsUnitPoissonProcess`
and measurable `A`. -/
theorem measurable_uniformTransportProcess_of_isUnitPoissonProcess
    (hN : IsUnitPoissonProcess P N) (n : ℕ) {A : Ω → ℕ} (hA : Measurable A) (t : ℝ) :
    Measurable (uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) t) := by
  have hm_uncurry : Measurable (fun p : ℝ × Ω ↦ N (max p.1 0) p.2) :=
    (hN.isLevyProcess.measurable_uncurry).comp measurable_swap
  have hm_prod : Measurable (fun p : ℝ × Ω ↦ (-1 : ℝ) ^ ⌊N ((n : ℝ) ^ 2 * p.1) p.2⌋₊) := by
    have heq : (fun p : ℝ × Ω ↦ (-1 : ℝ) ^ ⌊N ((n : ℝ) ^ 2 * p.1) p.2⌋₊) =
        fun p : ℝ × Ω ↦ (-1 : ℝ) ^ ⌊N (max ((n : ℝ) ^ 2 * p.1) 0) p.2⌋₊ := by
      ext ⟨r, ω⟩
      by_cases hr : 0 ≤ (n : ℝ) ^ 2 * r
      · simp [max_eq_left hr]
      · simp [max_eq_right (le_of_not_ge hr), hN.zero_of_nonpos ω (le_of_not_ge hr),
          hN.zero_of_nonpos ω le_rfl]
    rw [heq]
    exact measurable_const.pow (Nat.measurable_floor.comp
      (hm_uncurry.comp (Measurable.prodMk (measurable_const.mul measurable_fst) measurable_snd)))
  have hm_int : Measurable (fun ω ↦ ∫ r in (0 : ℝ)..t, (-1 : ℝ) ^ ⌊N ((n : ℝ) ^ 2 * r) ω⌋₊) := by
    by_cases ht : 0 ≤ t
    · simp_rw [intervalIntegral.integral_of_le ht]
      exact (hm_prod.stronglyMeasurable.integral_prod_left').measurable
    · simp_rw [intervalIntegral.integral_of_ge (le_of_not_ge ht)]
      exact (hm_prod.stronglyMeasurable.integral_prod_left').measurable.neg
  have heq_u : uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) t =
      fun ω ↦ (n : ℝ) * (-1 : ℝ) ^ (A ω) *
        ∫ r in (0 : ℝ)..t, (-1 : ℝ) ^ ⌊N ((n : ℝ) ^ 2 * r) ω⌋₊ := by
    ext ω; rw [uniformTransportProcess_apply]
  rw [heq_u]
  exact (measurable_const.mul (measurable_const.pow hA)).mul hm_int

end PoissonTransportAPI

/-! ### 3. Canonical uniform transport measure, generators, and laws -/

/-- Canonical product probability measure `Bernoulli(1/2) ⊗ stdExpSpace` on `ℕ × (ℕ → ℝ)`
supporting an independent `Bernoulli(1/2)` initial sign `A` and unit-rate Poisson process `N`. -/
def canonTransportMeasure : Measure (ℕ × (ℕ → ℝ)) :=
  (bernoulliMeasure (0 : ℕ) 1 ⟨1 / 2, by norm_num, by norm_num⟩).prod stdExpSpace

/-- Definitional expansion of `canonTransportMeasure`. -/
theorem canonTransportMeasure_def :
    canonTransportMeasure =
      (bernoulliMeasure (0 : ℕ) 1 ⟨1 / 2, by norm_num, by norm_num⟩).prod stdExpSpace := by rfl

/-- `canonTransportMeasure` is a probability measure. -/
theorem isProbabilityMeasure_canonTransportMeasure :
    IsProbabilityMeasure canonTransportMeasure := by
  unfold canonTransportMeasure
  infer_instance

/-- Canonical speed-`n` uniform transport process
`X_n(t) = n (-1)^A ∫_0^t (-1)^{N(n^2 r)} dr` on `(ℕ × (ℕ → ℝ), canonTransportMeasure)`. -/
def canonUniformTransport (n : ℕ) (t : ℝ≥0) (ω : ℕ × (ℕ → ℝ)) : ℝ :=
  uniformTransportProcess n Prod.fst (fun u q ↦ stdPoissonProcess u.toNNReal q.2) (t : ℝ) ω

/-- Definitional expansion of `canonUniformTransport`. -/
theorem canonUniformTransport_def (n : ℕ) (t : ℝ≥0) (ω : ℕ × (ℕ → ℝ)) :
    canonUniformTransport n t ω =
      uniformTransportProcess n Prod.fst (fun u q ↦ stdPoissonProcess u.toNNReal q.2)
        (t : ℝ) ω := by rfl

private lemma isUnitPoissonProcess_snd_stdPoissonProcess :
    IsUnitPoissonProcess canonTransportMeasure
      (fun u (q : ℕ × (ℕ → ℝ)) ↦ (stdPoissonProcess u.toNNReal q.2 : ℝ)) := by
  have hmp : MeasurePreserving (Prod.snd : ℕ × (ℕ → ℝ) → ℕ → ℝ)
      canonTransportMeasure stdExpSpace := by
    rw [canonTransportMeasure_def]
    exact MeasureTheory.measurePreserving_snd
  have hstd := isUnitPoissonProcess_stdPoissonProcess
  let Nq : ℝ → (ℕ × (ℕ → ℝ)) → ℝ := fun u q ↦ (stdPoissonProcess u.toNNReal q.2 : ℝ)
  have hzero : ∀ q, ∀ ⦃t : ℝ⦄, t ≤ 0 → Nq t q = 0 := fun q t ht ↦ hstd.zero_of_nonpos q.2 ht
  have hmono : ∀ q, MonotoneOn (Nq · q) (Ici 0) := fun q _ ha _ hb hst ↦
    hstd.monotoneOn q.2 ha hb hst
  have hmeas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (Nq t) := fun t ht ↦
    (hstd.isLevyProcess.measurable_eval ht).comp measurable_snd
  have hlaw : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasLaw (Nq t) ((poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ))
        canonTransportMeasure := fun t ht ↦
    ⟨(hmeas ht).aemeasurable, by
      change canonTransportMeasure.map
          ((fun ω ↦ (stdPoissonProcess t.toNNReal ω : ℝ)) ∘ Prod.snd) = _
      rw [← Measure.map_map (hstd.isLevyProcess.measurable_eval ht) measurable_snd,
        hmp.map_eq, (hstd.hasLaw ht).map_eq]⟩
  have hcadlag : ∀ q, IsCadlag (fun t : ℝ≥0 ↦ Nq (t : ℝ) q) := fun q ↦ hstd.isCadlag q.2
  have hindep : HasIndepIncrements (fun t : ℝ≥0 ↦ Nq (t : ℝ)) canonTransportMeasure := by
    intro r t ht
    have hi := hstd.isLevyProcess.hasIndepIncrements r t ht
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S s hs
    have hpre : (⋂ i ∈ S, (fun q ↦ Nq (t i.succ : ℝ) q - Nq (t i.castSucc : ℝ) q) ⁻¹' s i) =
        Prod.snd ⁻¹' (⋂ i ∈ S, (fun ω : ℕ → ℝ ↦
          (stdPoissonProcess (t i.succ : ℝ).toNNReal ω : ℝ) -
            (stdPoissonProcess (t i.castSucc : ℝ).toNNReal ω : ℝ)) ⁻¹' s i) := by
      ext q; simp [Nq]
    have hm_set : ∀ i ∈ S, MeasurableSet ((fun ω : ℕ → ℝ ↦
        (stdPoissonProcess (t i.succ : ℝ).toNNReal ω : ℝ) -
          (stdPoissonProcess (t i.castSucc : ℝ).toNNReal ω : ℝ)) ⁻¹' s i) :=
      fun i hi ↦ ((hstd.isLevyProcess.measurable_eval (t i.succ).coe_nonneg).sub
        (hstd.isLevyProcess.measurable_eval (t i.castSucc).coe_nonneg)) (hs i hi)
    have hi' := hi S (sets := s) hs
    simp only [Real.toNNReal_coe] at hi' hpre hm_set ⊢
    rw [hpre, hmp.measure_preimage (S.measurableSet_biInter hm_set).nullMeasurableSet, hi']
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    dsimp only [Nq]
    simp only [Real.toNNReal_coe]
    exact (hmp.measure_preimage (hm_set i hi).nullMeasurableSet).symm
  have hmap : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      Measure.map (fun q ↦ Nq t q - Nq s q) canonTransportMeasure =
        Measure.map (Nq (t - s)) canonTransportMeasure := by
    intro s t hs hst
    have hm_sub : Measurable (fun ω : ℕ → ℝ ↦
        (stdPoissonProcess t.toNNReal ω : ℝ) - (stdPoissonProcess s.toNNReal ω : ℝ)) :=
      (hstd.isLevyProcess.measurable_eval (hs.trans hst)).sub
        (hstd.isLevyProcess.measurable_eval hs)
    have h1 : (fun q : ℕ × (ℕ → ℝ) ↦ Nq t q - Nq s q) =
        (fun ω ↦ (stdPoissonProcess t.toNNReal ω : ℝ) -
          (stdPoissonProcess s.toNNReal ω : ℝ)) ∘ Prod.snd := rfl
    have h2 : Nq (t - s) = (fun ω ↦ (stdPoissonProcess (t - s).toNNReal ω : ℝ)) ∘ Prod.snd := rfl
    rw [h1, h2, ← Measure.map_map hm_sub measurable_snd,
      ← Measure.map_map (hstd.isLevyProcess.measurable_eval (sub_nonneg.mpr hst)) measurable_snd,
      hmp.map_eq]
    exact hstd.isLevyProcess.map_sub_eq hs hst
  have htend : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ canonTransportMeasure {q | ε < ‖Nq s q - Nq t q‖}) (𝓝[Ici 0] t) (𝓝 0) := by
    intro t ht ε hε
    have heq : (fun s : ℝ ↦ canonTransportMeasure {q | ε < ‖Nq s q - Nq t q‖}) =
        fun s : ℝ ↦ stdExpSpace {ω | ε < ‖(stdPoissonProcess s.toNNReal ω : ℝ) -
          (stdPoissonProcess t.toNNReal ω : ℝ)‖} := by
      funext s
      by_cases hs : 0 ≤ s
      · have hms : MeasurableSet {ω | ε < ‖(stdPoissonProcess s.toNNReal ω : ℝ) -
            (stdPoissonProcess t.toNNReal ω : ℝ)‖} :=
          measurableSet_lt measurable_const (((hstd.isLevyProcess.measurable_eval hs).sub
            (hstd.isLevyProcess.measurable_eval ht)).norm)
        exact hmp.measure_preimage hms.nullMeasurableSet
      · have hs0 : s ≤ 0 := le_of_not_ge hs
        have hms : MeasurableSet {ω | ε < ‖(stdPoissonProcess s.toNNReal ω : ℝ) -
            (stdPoissonProcess t.toNNReal ω : ℝ)‖} := by
          simp only [Real.toNNReal_of_nonpos hs0, stdPoissonProcess_zero, Nat.cast_zero]
          exact measurableSet_lt measurable_const
            ((measurable_const.sub (hstd.isLevyProcess.measurable_eval ht)).norm)
        exact hmp.measure_preimage hms.nullMeasurableSet
    rw [heq]
    exact hstd.isLevyProcess.tendsto_measure_norm_sub_gt ht hε
  have : IsProbabilityMeasure canonTransportMeasure := isProbabilityMeasure_canonTransportMeasure
  rw [isUnitPoissonProcess_iff, isSubordinator_iff, isLevyProcess_iff, isLevyProcessInProb_iff]
  exact ⟨⟨⟨⟨inferInstance, hmeas, Eventually.of_forall fun q ↦ hzero q le_rfl,
    hindep, hmap, htend⟩, hcadlag, fun q ↦ hzero q le_rfl⟩, hmono⟩, hzero, hlaw⟩

/-- Measurability of `canonUniformTransport n t` at every `t : ℝ≥0`. -/
theorem measurable_canonUniformTransport (n : ℕ) (t : ℝ≥0) :
    Measurable (canonUniformTransport n t) := by
  have heq : canonUniformTransport n t =
      uniformTransportProcess n Prod.fst
        (fun u (q : ℕ × (ℕ → ℝ)) ↦ ⌊(stdPoissonProcess u.toNNReal q.2 : ℝ)⌋₊) (t : ℝ) := by
    ext q; simp [canonUniformTransport_def, Nat.floor_natCast]
  rw [heq]
  exact measurable_uniformTransportProcess_of_isUnitPoissonProcess
    isUnitPoissonProcess_snd_stdPoissonProcess n measurable_fst (t : ℝ)

/-- Pathwise continuity of `canonUniformTransport n · ω`. -/
theorem continuous_canonUniformTransport (n : ℕ) (ω : ℕ × (ℕ → ℝ)) :
    Continuous (canonUniformTransport n · ω) := by
  have heq : (fun t : ℝ≥0 ↦ canonUniformTransport n t ω) =
      (fun t : ℝ ↦ uniformTransportProcess n Prod.fst
        (fun u (q : ℕ × (ℕ → ℝ)) ↦ ⌊(stdPoissonProcess u.toNNReal q.2 : ℝ)⌋₊) t ω) ∘
      (Subtype.val : ℝ≥0 → ℝ) := by
    funext t
    simp only [canonUniformTransport_def, uniformTransportProcess_apply, Nat.floor_natCast]
    rfl
  rw [heq]
  exact (continuous_uniformTransportProcess_of_isUnitPoissonProcess
    isUnitPoissonProcess_snd_stdPoissonProcess n Prod.fst ω).comp continuous_subtype_val

/-- A pair `(A, N)` on `(Ω, P)` is a **uniform transport generator** if `A` has law
`Bernoulli(1/2)` on `{0, 1}`, `N` is a unit-rate Poisson process (`IsUnitPoissonProcess P N`), and
`A` is independent of `N`. -/
structure IsUniformTransportGenerator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ℕ) (N : ℝ → Ω → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  hasLaw_A : HasLaw A (bernoulliMeasure (0 : ℕ) 1 ⟨1 / 2, by norm_num, by norm_num⟩) P
  isUnitPoissonProcess : IsUnitPoissonProcess P N
  indepFun : IndepFun A (fun ω (t : ℝ) ↦ N t ω) P

/-- The canonical pair `(Prod.fst, stdPoissonProcess)` under `canonTransportMeasure` satisfies
`IsUniformTransportGenerator`. -/
theorem isUniformTransportGenerator_canon :
    IsUniformTransportGenerator canonTransportMeasure Prod.fst
      (fun u (q : ℕ × (ℕ → ℝ)) ↦ (stdPoissonProcess u.toNNReal q.2 : ℝ)) where
  isProbabilityMeasure := isProbabilityMeasure_canonTransportMeasure
  hasLaw_A := by
    rw [canonTransportMeasure_def]
    exact MeasureTheory.measurePreserving_fst.hasLaw
  isUnitPoissonProcess := isUnitPoissonProcess_snd_stdPoissonProcess
  indepFun := by
    have : IsProbabilityMeasure canonTransportMeasure := isProbabilityMeasure_canonTransportMeasure
    have h1 : IndepFun (Prod.fst : ℕ × (ℕ → ℝ) → ℕ) (Prod.snd : ℕ × (ℕ → ℝ) → ℕ → ℝ)
        canonTransportMeasure := by
      rw [canonTransportMeasure_def]
      exact indepFun_prod measurable_id measurable_id
    have hm : Measurable (fun (q : ℕ → ℝ) (t : ℝ) ↦ (stdPoissonProcess t.toNNReal q : ℝ)) :=
      measurable_pi_iff.mpr fun t ↦
        measurable_from_top.comp (measurable_stdPoissonProcess t.toNNReal)
    exact h1.comp measurable_id hm

/-- A process `X : ℝ≥0 → Ω → ℝ` has the **uniform transport law** of speed `n`
(`HasUniformTransportLaw`) if its law on `[0, 1]` equals that of `canonUniformTransport n`. -/
def HasUniformTransportLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IdentDistrib (fun ω (t : Set.Icc (0 : ℝ≥0) 1) ↦ X t.1 ω)
    (fun ω (t : Set.Icc (0 : ℝ≥0) 1) ↦ canonUniformTransport n t.1 ω) P canonTransportMeasure

/-- Characterization of `HasUniformTransportLaw` as equality in law on `[0, 1]`. -/
theorem hasUniformTransportLaw_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : ℝ≥0 → Ω → ℝ} :
    HasUniformTransportLaw P n X ↔
      IdentDistrib (fun ω (t : Set.Icc (0 : ℝ≥0) 1) ↦ X t.1 ω)
        (fun ω (t : Set.Icc (0 : ℝ≥0) 1) ↦ canonUniformTransport n t.1 ω) P
        canonTransportMeasure :=
  Iff.rfl

/-- Projection from `HasUniformTransportLaw` to the underlying `IdentDistrib` on `[0, 1]`. -/
theorem HasUniformTransportLaw.identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : ℝ≥0 → Ω → ℝ} (h : HasUniformTransportLaw P n X) :
    IdentDistrib (fun ω (t : Set.Icc (0 : ℝ≥0) 1) ↦ X t.1 ω)
      (fun ω (t : Set.Icc (0 : ℝ≥0) 1) ↦ canonUniformTransport n t.1 ω) P
      canonTransportMeasure :=
  h

/-- Stronger half-line version of `HasUniformTransportLaw` on all `ℝ≥0`. -/
def HasUniformTransportLawOnHalfLine {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IdentDistrib (fun ω (t : ℝ≥0) ↦ X t ω)
    (fun ω (t : ℝ≥0) ↦ canonUniformTransport n t ω) P canonTransportMeasure

/-- Characterization of `HasUniformTransportLawOnHalfLine` as equality in law on `ℝ≥0`. -/
theorem hasUniformTransportLawOnHalfLine_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : ℝ≥0 → Ω → ℝ} :
    HasUniformTransportLawOnHalfLine P n X ↔
      IdentDistrib (fun ω (t : ℝ≥0) ↦ X t ω)
        (fun ω (t : ℝ≥0) ↦ canonUniformTransport n t ω) P canonTransportMeasure :=
  Iff.rfl

/-- Projection from `HasUniformTransportLawOnHalfLine` to `IdentDistrib` on `ℝ≥0`. -/
theorem HasUniformTransportLawOnHalfLine.identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : ℝ≥0 → Ω → ℝ} (h : HasUniformTransportLawOnHalfLine P n X) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ X t ω)
      (fun ω (t : ℝ≥0) ↦ canonUniformTransport n t ω) P canonTransportMeasure :=
  h

/-- Restriction from `ℝ≥0` to `[0, 1]` preserves the uniform transport law. -/
theorem HasUniformTransportLawOnHalfLine.hasUniformTransportLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : ℝ≥0 → Ω → ℝ} (h : HasUniformTransportLawOnHalfLine P n X) :
    HasUniformTransportLaw P n X := by
  let res : (ℝ≥0 → ℝ) → (Set.Icc (0 : ℝ≥0) 1 → ℝ) := fun f t ↦ f t.1
  have hres : Measurable res := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
  exact h.comp hres

/-- `canonUniformTransport n` trivially satisfies `HasUniformTransportLawOnHalfLine` and
`HasUniformTransportLaw`. -/
theorem hasUniformTransportLawOnHalfLine_canon (n : ℕ) :
    HasUniformTransportLawOnHalfLine canonTransportMeasure n (canonUniformTransport n) := by
  have hm : AEMeasurable (fun ω (t : ℝ≥0) ↦ canonUniformTransport n t ω) canonTransportMeasure :=
    (measurable_pi_iff.mpr fun t ↦ measurable_canonUniformTransport n t).aemeasurable
  exact IdentDistrib.refl hm

private lemma iIndepFun_hasLaw_pi {Ω ι : Type*} {β : ι → Type*} [Fintype ι]
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)] {P : Measure Ω}
    {Y : ∀ i : ι, Ω → β i} {ν : ∀ i : ι, Measure (β i)} [∀ i, IsProbabilityMeasure (ν i)]
    (hY_meas : ∀ i, Measurable (Y i)) (hindep : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) (ν i) P) :
    HasLaw (fun ω i ↦ Y i ω) (Measure.pi ν) P := by
  refine ⟨(measurable_pi_iff.mpr hY_meas).aemeasurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmap : P.map (fun ω i ↦ Y i ω) (Set.univ.pi s) =
      P (⋂ i ∈ (Finset.univ : Finset ι), Y i ⁻¹' s i) := by
    rw [Measure.map_apply (measurable_pi_iff.mpr hY_meas) (.univ_pi hs)]
    congr 1; ext ω; simp
  rw [hmap, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) Finset.univ (fun i _ ↦ hs i)]
  exact Finset.prod_congr rfl fun i _ ↦ (hlaw i).measure_eq (hs i)

private lemma identDistrib_pi_of_finset {T Ω₁ Ω₂ : Type*} {𝓧 : T → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [∀ t, MeasurableSpace (𝓧 t)]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsFiniteMeasure P₂]
    {X : ∀ t : T, Ω₁ → 𝓧 t} {Y : ∀ t : T, Ω₂ → 𝓧 t}
    (hX : AEMeasurable (fun ω t ↦ X t ω) P₁) (hY : AEMeasurable (fun ω' t ↦ Y t ω') P₂)
    (hfin : ∀ J : Finset T,
      IdentDistrib (fun ω ↦ J.restrict (X · ω)) (fun ω' ↦ J.restrict (Y · ω')) P₁ P₂) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω' t ↦ Y t ω') P₁ P₂ := by
  have h1 := isProjectiveLimit_map hX
  have h2 := isProjectiveLimit_map hY
  have heq : ∀ J : Finset T,
      P₁.map (fun ω ↦ J.restrict (X · ω)) = P₂.map (fun ω' ↦ J.restrict (Y · ω')) :=
    fun J ↦ (hfin J).map_eq
  simp_rw [heq] at h1
  exact ⟨hX, hY, h1.unique h2⟩

private lemma tele_monotone_nat {m : ℕ} (f : Fin (m + 1) → ℕ) (hf0 : f 0 = 0)
    (hf_mono : Monotone f) (k : ℕ) (hk : k ≤ m) :
    (∑ i : Fin m, if i.1 < k then f i.succ - f i.castSucc else 0) =
      f ⟨k, Nat.lt_succ_of_le hk⟩ := by
  induction k with
  | zero => simp [hf0]
  | succ k ih =>
    have hk_le : k ≤ m := Nat.le_of_lt hk
    have hsplit : (∑ i : Fin m, if i.1 < k + 1 then f i.succ - f i.castSucc else 0) =
        ∑ i : Fin m, ((if i.1 < k then f i.succ - f i.castSucc else 0) +
          (if i.1 = k then f i.succ - f i.castSucc else 0)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : i.1 < k
      · have h2 : i.1 < k + 1 := by omega
        have hne : i.1 ≠ k := by omega
        simp [h1, h2, hne]
      · by_cases h2 : i.1 < k + 1
        · have heq : i.1 = k := by omega
          simp [heq]
        · have hne : i.1 ≠ k := by omega
          simp [h1, h2, hne]
    have hsingle : (∑ i : Fin m, if i.1 = k then f i.succ - f i.castSucc else 0) =
        f ⟨k + 1, Nat.lt_succ_of_le hk⟩ - f ⟨k, Nat.lt_succ_of_le hk_le⟩ := by
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [Fin.succ, Fin.castSucc]
      · intro i _ hne
        have hval : i.1 ≠ k := fun h ↦ hne (Fin.ext h)
        simp [hval]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hsplit, Finset.sum_add_distrib, ih hk_le, hsingle]
    exact Nat.add_sub_cancel' (hf_mono (Fin.mk_le_mk.mpr (Nat.le_succ k)))

private lemma poissonProcess_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ → Ω → ℝ} (hN : IsUnitPoissonProcess P N) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ ⌊N (t : ℝ) ω⌋₊)
      (fun q (t : ℝ≥0) ↦ stdPoissonProcess t q) P stdExpSpace := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hm_P : ∀ t : ℝ≥0, Measurable (fun ω ↦ ⌊N (t : ℝ) ω⌋₊) := fun t ↦
    Nat.measurable_floor.comp (hN.isLevyProcess.measurable_eval t.coe_nonneg)
  refine identDistrib_pi_of_finset
    (measurable_pi_iff.mpr hm_P).aemeasurable
    (measurable_pi_iff.mpr measurable_stdPoissonProcess).aemeasurable fun J ↦ ?_
  classical
  let S : Finset ℝ≥0 := insert 0 J
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 J⟩
  let m : ℕ := S.card - 1
  have hm_card : S.card = m + 1 := (Nat.sub_add_cancel hS_pos).symm
  let tEmb : Fin (m + 1) ↪o ℝ≥0 := S.orderEmbOfFin hm_card
  let t : Fin (m + 1) → ℝ≥0 := tEmb
  have ht_mono : Monotone t := tEmb.monotone
  have ht0 : t 0 = 0 := by
    refine le_antisymm ?_ bot_le
    have h0mem : (0 : ℝ≥0) ∈ (S : Set ℝ≥0) := Finset.mem_insert_self 0 J
    rw [← Finset.range_orderEmbOfFin S hm_card] at h0mem
    obtain ⟨j, hj⟩ := h0mem
    simpa [t, tEmb, hj] using ht_mono (Fin.zero_le j)
  let incP : Fin m → Ω → ℕ := fun i ω ↦ ⌊N (t i.succ : ℝ) ω⌋₊ - ⌊N (t i.castSucc : ℝ) ω⌋₊
  let incS : Fin m → (ℕ → ℝ) → ℕ :=
    fun i q ↦ stdPoissonProcess (t i.succ) q - stdPoissonProcess (t i.castSucc) q
  have hincP_meas : ∀ i : Fin m, Measurable (incP i) := fun i ↦
    (hm_P (t i.succ)).sub (hm_P (t i.castSucc))
  have hincS_meas : ∀ i : Fin m, Measurable (incS i) := fun i ↦
    (measurable_stdPoissonProcess _).sub (measurable_stdPoissonProcess _)
  have hincP_ae (i : Fin m) :
      incP i =ᵐ[P] fun ω ↦ ⌊N (t i.succ : ℝ) ω - N (t i.castSucc : ℝ) ω⌋₊ := by
    filter_upwards [hN.ae_natCast_range] with ω hω
    obtain ⟨k₁, hk₁⟩ := hω (t i.castSucc : ℝ)
    obtain ⟨k₂, hk₂⟩ := hω (t i.succ : ℝ)
    have hle : k₁ ≤ k₂ := by
      have h1 : (k₁ : ℝ) ≤ (k₂ : ℝ) := by
        rw [← hk₁, ← hk₂]
        exact hN.monotoneOn ω (t i.castSucc).coe_nonneg (t i.succ).coe_nonneg
          (NNReal.coe_le_coe.mpr (ht_mono (Fin.castSucc_le_succ i)))
      exact_mod_cast h1
    simp only [incP, hk₁, hk₂, Nat.floor_natCast, ← Nat.cast_sub hle]
  have hincP_ind : iIndepFun incP P := by
    have hi := hN.isLevyProcess.hasIndepIncrements m t ht_mono
    exact (iIndepFun_congr hincP_ae).mpr
      (hi.comp (fun _ ↦ Nat.floor) (fun _ ↦ Nat.measurable_floor))
  have hincP_law : ∀ i : Fin m, HasLaw (incP i) (poissonMeasure (t i.succ - t i.castSucc)) P := by
    intro i
    have hmap := hN.isLevyProcess.map_sub_eq (t i.castSucc).coe_nonneg
      (NNReal.coe_le_coe.mpr (ht_mono (Fin.castSucc_le_succ i)))
    have hlaw_diff := hN.hasLaw (sub_nonneg.mpr
      (NNReal.coe_le_coe.mpr (ht_mono (Fin.castSucc_le_succ i))))
    have heq_nn : ((t i.succ : ℝ) - (t i.castSucc : ℝ)).toNNReal = t i.succ - t i.castSucc := by
      ext
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr
          (NNReal.coe_le_coe.mpr (ht_mono (Fin.castSucc_le_succ i)))),
        NNReal.coe_sub (ht_mono (Fin.castSucc_le_succ i))]
    have hm_sub : Measurable (fun ω ↦ N (t i.succ : ℝ) ω - N (t i.castSucc : ℝ) ω) :=
      (hN.isLevyProcess.measurable_eval (t i.succ).coe_nonneg).sub
        (hN.isLevyProcess.measurable_eval (t i.castSucc).coe_nonneg)
    have hlaw_raw : HasLaw (fun ω ↦ N (t i.succ : ℝ) ω - N (t i.castSucc : ℝ) ω)
        ((poissonMeasure (t i.succ - t i.castSucc)).map (Nat.cast : ℕ → ℝ)) P :=
      ⟨hm_sub.aemeasurable, by rw [hmap, hlaw_diff.map_eq, heq_nn]⟩
    have hlaw_fl : HasLaw (fun ω ↦ ⌊N (t i.succ : ℝ) ω - N (t i.castSucc : ℝ) ω⌋₊)
        (poissonMeasure (t i.succ - t i.castSucc)) P :=
      ⟨(Nat.measurable_floor.comp hm_sub).aemeasurable, by
        change Measure.map (Nat.floor ∘ fun ω ↦ N (t i.succ : ℝ) ω -
            N (t i.castSucc : ℝ) ω) P = _
        rw [← Measure.map_map Nat.measurable_floor hm_sub, hlaw_raw.map_eq,
          Measure.map_map Nat.measurable_floor measurable_from_top,
          show (Nat.floor ∘ (Nat.cast : ℕ → ℝ)) = id from funext Nat.floor_natCast,
          Measure.map_id]⟩
    exact hlaw_fl.congr (hincP_ae i)
  have hlaw_P := iIndepFun_hasLaw_pi hincP_meas hincP_ind hincP_law
  have hlaw_S := iIndepFun_hasLaw_pi hincS_meas (indepFun_stdPoissonProcess_increments ht_mono)
    fun i ↦ hasLaw_sub_stdPoissonProcess (ht_mono (Fin.castSucc_le_succ i))
  have hid_inc : IdentDistrib (fun ω i ↦ incP i ω) (fun q i ↦ incS i q) P stdExpSpace :=
    ⟨hlaw_P.aemeasurable, hlaw_S.aemeasurable, hlaw_P.map_eq.trans hlaw_S.map_eq.symm⟩
  let recon (v : Fin m → ℕ) (u : J) : ℕ :=
    ∑ i : Fin m, if (t i.succ : ℝ≥0) ≤ u.1 then v i else 0
  have hrecon_meas : Measurable recon := measurable_pi_iff.mpr fun u ↦
    Finset.measurable_sum _ fun i _ ↦ Measurable.ite (MeasurableSet.const _)
      (measurable_pi_apply i) measurable_const
  have hid_rec := hid_inc.comp hrecon_meas
  have hL : (recon ∘ fun ω i ↦ incP i ω) = fun ω ↦ J.restrict fun u ↦ ⌊N (u : ℝ) ω⌋₊ := by
    ext ω u
    have hmem : u.1 ∈ (S : Set ℝ≥0) := Finset.mem_insert_of_mem u.2
    rw [← Finset.range_orderEmbOfFin S hm_card] at hmem
    obtain ⟨j, hj⟩ := hmem
    have hj' : t j = u.1 := hj
    have hcond : ∀ i : Fin m, (t i.succ ≤ u.1) ↔ i.1 < j.1 := fun i ↦ by
      rw [← hj']
      exact (tEmb.le_iff_le).trans (by simp [Fin.le_def, Fin.succ])
    change (∑ i : Fin m, if t i.succ ≤ u.1 then incP i ω else 0) = ⌊N (u.1 : ℝ) ω⌋₊
    simp_rw [hcond]
    rw [tele_monotone_nat (fun k ↦ ⌊N (t k : ℝ) ω⌋₊)
      (by simp [ht0, hN.zero_of_nonpos ω le_rfl])
      (fun a b hab ↦ (monotone_floor_of_isUnitPoissonProcess hN ω)
        (NNReal.coe_le_coe.mpr (ht_mono hab)))
      j.1 (Nat.le_of_lt_succ j.2)]
    simp [hj']
  have hR : (recon ∘ fun q i ↦ incS i q) = fun q ↦ J.restrict fun u ↦ stdPoissonProcess u q := by
    ext q u
    have hmem : u.1 ∈ (S : Set ℝ≥0) := Finset.mem_insert_of_mem u.2
    rw [← Finset.range_orderEmbOfFin S hm_card] at hmem
    obtain ⟨j, hj⟩ := hmem
    have hj' : t j = u.1 := hj
    have hcond : ∀ i : Fin m, (t i.succ ≤ u.1) ↔ i.1 < j.1 := fun i ↦ by
      rw [← hj']
      exact (tEmb.le_iff_le).trans (by simp [Fin.le_def, Fin.succ])
    change (∑ i : Fin m, if t i.succ ≤ u.1 then incS i q else 0) = stdPoissonProcess u.1 q
    simp_rw [hcond]
    rw [tele_monotone_nat (fun k ↦ stdPoissonProcess (t k) q)
      (by simp [ht0, stdPoissonProcess_zero])
      (fun a b hab ↦ monotone_stdPoissonProcess q (ht_mono hab))
      j.1 (Nat.le_of_lt_succ j.2)]
    simp [hj']
  rwa [hL, hR] at hid_rec

private lemma riemannSum_tendsto_transport (n : ℕ) (a : ℕ) (f : ℝ≥0 → ℕ)
    (hf_rc : IsRightContinuous f) (t : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (n : ℝ) * (-1 : ℝ) ^ a * ((t : ℝ) / ((m + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^
          (f ((n : ℝ) ^ 2 * (t : ℝ) * ((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)).toNNReal)))
      atTop (𝓝 (uniformTransportProcess n (fun _ ↦ a) (fun u _ ↦ f u.toNNReal) (t : ℝ) ())) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
  let g (r : ℝ) : ℝ := (-1 : ℝ) ^ (f ((n : ℝ) ^ 2 * r).toNNReal)
  let step (m : ℕ) : ℝ := (t : ℝ) / ((m + 1 : ℕ) : ℝ)
  let pts (m j : ℕ) : ℝ := step m * (j : ℝ)
  let h_sum (m : ℕ) (r : ℝ) : ℝ :=
    ∑ j ∈ Finset.range (m + 1),
      (Set.Ico (pts m j) (pts m (j + 1))).indicator (fun _ ↦ g (pts m (j + 1))) r
  have hstep_pos (m : ℕ) : 0 < step m := by positivity
  have h_single (m : ℕ) (r : ℝ) {j₀ : ℕ} (hj₀ : j₀ ∈ Finset.range (m + 1))
      (hr₀ : r ∈ Set.Ico (pts m j₀) (pts m (j₀ + 1))) :
      h_sum m r = g (pts m (j₀ + 1)) := by
    dsimp only [h_sum]
    rw [Finset.sum_eq_single j₀]
    · exact Set.indicator_of_mem hr₀ _
    · intro j _ hne
      refine Set.indicator_of_notMem (fun hrj ↦ hne ?_) _
      have h1 : (j : ℝ) * step m ≤ r := by
        linarith [hrj.1, show pts m j = step m * j from rfl]
      have h2 : r < ((j + 1 : ℕ) : ℝ) * step m := by
        linarith [hrj.2, show pts m (j + 1) = step m * (j + 1 : ℕ) from rfl]
      have h3 : (j₀ : ℝ) * step m ≤ r := by
        linarith [hr₀.1, show pts m j₀ = step m * j₀ from rfl]
      have h4 : r < ((j₀ + 1 : ℕ) : ℝ) * step m := by
        linarith [hr₀.2, show pts m (j₀ + 1) = step m * (j₀ + 1 : ℕ) from rfl]
      have hj_lt1 : j < j₀ + 1 := by
        exact_mod_cast (mul_lt_mul_iff_left₀ (hstep_pos m)).mp (h1.trans_lt h4)
      have hj_lt2 : j₀ < j + 1 := by
        exact_mod_cast (mul_lt_mul_iff_left₀ (hstep_pos m)).mp (h3.trans_lt h2)
      omega
    · exact fun h ↦ absurd hj₀ h
  have h_eq (m : ℕ) :
      ((t : ℝ) / ((m + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^
          (f ((n : ℝ) ^ 2 * (t : ℝ) * ((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)).toNNReal) =
        ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), h_sum m r := by
    have hint_j (j : ℕ) : IntegrableOn
        ((Set.Ico (pts m j) (pts m (j + 1))).indicator (fun _ ↦ g (pts m (j + 1))))
        (Set.Ioc (0 : ℝ) (t : ℝ)) volume :=
      IntegrableOn.indicator (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ico
    have hsum_int : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), h_sum m r =
        ∑ j ∈ Finset.range (m + 1), ∫ r in Set.Ioc (0 : ℝ) (t : ℝ),
          (Set.Ico (pts m j) (pts m (j + 1))).indicator (fun _ ↦ g (pts m (j + 1))) r :=
      MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_j j
    rw [hsum_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m + 1 := Finset.mem_range.mp hj
    have hpts_le : pts m (j + 1) ≤ (t : ℝ) := by
      simp only [pts, step]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj_lt) ht_pos.le
    rw [setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Set.inter_comm]
    have hdiff : pts m (j + 1) - pts m j = step m := by
      simp only [pts, Nat.cast_add, Nat.cast_one]; ring
    have hinter_eq :
        volume.real (Set.Ico (pts m j) (pts m (j + 1)) ∩ Set.Ioc (0 : ℝ) (t : ℝ)) =
          step m := by
      rw [Measure.real_def,
        show Set.Ico (pts m j) (pts m (j + 1)) ∩ Set.Ioc (0 : ℝ) (t : ℝ) =
          if j = 0 then Set.Ioo (0 : ℝ) (pts m 1)
          else Set.Ico (pts m j) (pts m (j + 1)) by
        ext r
        by_cases hj0 : j = 0
        · subst hj0
          have hp0 : pts m 0 = 0 := by simp [pts]
          simp only [hp0, ↓reduceIte, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc, Set.mem_Ioo]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, ⟨h1, h2.le.trans hpts_le⟩⟩⟩
        · have hj1 : 0 < pts m j :=
            mul_pos (hstep_pos m) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0))
          simp only [hj0, ↓reduceIte, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨hj1.trans_le h.1, h.2.le.trans hpts_le⟩⟩⟩]
      split_ifs with hj0
      · subst hj0
        have hp1 : pts m 1 = step m := by simp [pts]
        rw [hp1, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hstep_pos m).le]
      · rw [Real.volume_Ico, hdiff, ENNReal.toReal_ofReal (hstep_pos m).le]
    have hg_eq : g (pts m (j + 1)) =
        (-1 : ℝ) ^ (f ((n : ℝ) ^ 2 * (t : ℝ) *
          ((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)).toNNReal) := by
      simp only [g, pts, step]; congr 3; ring
    rw [hinter_eq, hg_eq]
  have hint_eq :
      uniformTransportProcess n (fun _ ↦ a) (fun u _ ↦ f u.toNNReal) (t : ℝ) () =
        (n : ℝ) * (-1 : ℝ) ^ a * ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), g r := by
    rw [uniformTransportProcess_apply, intervalIntegral.integral_of_le ht_pos.le]
  rw [hint_eq]
  simp_rw [h_eq]
  refine tendsto_const_nhds.mul ?_
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun m ↦ ?_)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun m ↦ ?_) ?_
  · exact (Finset.measurable_sum _ fun j _ ↦
      measurable_const.indicator measurableSet_Ico).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
    by_cases hmem : ∃ j ∈ Finset.range (m + 1), r ∈ Set.Ico (pts m j) (pts m (j + 1))
    · obtain ⟨j₀, hj₀, hr₀⟩ := hmem
      rw [h_single m r hj₀ hr₀, Real.norm_eq_abs, abs_neg_one_pow]
    · have hzero : h_sum m r = 0 := Finset.sum_eq_zero fun j hj ↦
        Set.indicator_of_notMem (fun h ↦ hmem ⟨j, hj, h⟩) _
      rw [hzero, norm_zero]; exact zero_le_one
  · have hae_Ioo : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))),
        r ∈ Set.Ioo (0 : ℝ) (t : ℝ) := by
      have hnull : volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) {(t : ℝ)} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      have hae_ne : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))), r ≠ (t : ℝ) := by
        rw [ae_iff]; simp [hnull]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with r hr hne
      exact ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
    filter_upwards [hae_Ioo] with r hr
    have h_event : ∀ᶠ m in atTop,
        h_sum m r = g (pts m (⌊((m + 1 : ℕ) : ℝ) * r / (t : ℝ)⌋₊ + 1)) := by
      refine Eventually.of_forall fun m ↦ ?_
      set j₀ : ℕ := ⌊((m + 1 : ℕ) : ℝ) * r / (t : ℝ)⌋₊
      have hm_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * r / (t : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.1.le) ht_pos.le
      have hj₀_lt : j₀ < m + 1 := by
        rw [Nat.floor_lt hm_nn, div_lt_iff₀ ht_pos]
        exact mul_lt_mul_of_pos_left hr.2 (by positivity)
      have hr₀ : r ∈ Set.Ico (pts m j₀) (pts m (j₀ + 1)) := by
        have hfl_le : (j₀ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * r / (t : ℝ) := Nat.floor_le hm_nn
        have hlt_fl : ((m + 1 : ℕ) : ℝ) * r / (t : ℝ) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        constructor
        · simp only [pts, step]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hmul := (le_div_iff₀ ht_pos).mp hfl_le
          push_cast at hmul ⊢; linarith
        · simp only [pts, step, Nat.cast_add, Nat.cast_one]
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
          have hmul := (div_lt_iff₀ ht_pos).mp hlt_fl
          push_cast at hmul ⊢; linarith
      exact h_single m r (Finset.mem_range.mpr hj₀_lt) hr₀
    refine Tendsto.congr' (h_event.mono fun m hm ↦ hm.symm) ?_
    let qm (m : ℕ) : ℝ := pts m (⌊((m + 1 : ℕ) : ℝ) * r / (t : ℝ)⌋₊ + 1)
    have hqm_gt (m : ℕ) : r < qm m := by
      have hlt_fl := Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * r / (t : ℝ))
      have hmul := (div_lt_iff₀ ht_pos).mp hlt_fl
      simp only [qm, pts, step, Nat.cast_add, Nat.cast_one]
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      push_cast at hmul ⊢; linarith
    have hqm_le (m : ℕ) : qm m ≤ r + step m := by
      have hm_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * r / (t : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.1.le) ht_pos.le
      have hfl_le := Nat.floor_le hm_nn
      have hmul := (le_div_iff₀ ht_pos).mp hfl_le
      have hcast : ((⌊((m + 1 : ℕ) : ℝ) * r / (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) =
          (⌊((m + 1 : ℕ) : ℝ) * r / (t : ℝ)⌋₊ : ℝ) + 1 := by push_cast; rfl
      simp only [qm, pts, step, hcast]
      rw [div_mul_eq_mul_div, mul_add, mul_one, add_div]
      have hdiv : (t : ℝ) * (⌊((m + 1 : ℕ) : ℝ) * r / (t : ℝ)⌋₊ : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ r := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hqm_tend : Tendsto qm atTop (𝓝[>] r) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun m ↦ (hqm_gt m).le) hqm_le, Eventually.of_forall hqm_gt⟩
      have hstep_tend : Tendsto step atTop (𝓝 0) := by
        simpa [step] using tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using tendsto_const_nhds.add hstep_tend
    by_cases hn0 : n = 0
    · subst hn0
      simp only [g, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, Real.toNNReal_zero]
      exact tendsto_const_nhds
    · have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hnn_tend : Tendsto (fun m ↦ ((n : ℝ) ^ 2 * qm m).toNNReal) atTop
          (𝓝[>] ((n : ℝ) ^ 2 * r).toNNReal) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
        · have hcont : Continuous fun x : ℝ ↦ ((n : ℝ) ^ 2 * x).toNNReal :=
            continuous_real_toNNReal.comp (continuous_const.mul continuous_id)
          exact (hcont.continuousAt.tendsto).comp (hqm_tend.mono_right nhdsWithin_le_nhds)
        · rw [Set.mem_Ioi, ← NNReal.coe_lt_coe,
            Real.coe_toNNReal _ (mul_nonneg hn2_pos.le (hr.1.le.trans (hqm_gt m).le)),
            Real.coe_toNNReal _ (mul_nonneg hn2_pos.le hr.1.le)]
          exact mul_lt_mul_of_pos_left (hqm_gt m) hn2_pos
      exact (continuous_of_discreteTopology
        (f := fun k : ℕ ↦ (-1 : ℝ) ^ k)).continuousAt.tendsto.comp
        ((hf_rc ((n : ℝ) ^ 2 * r).toNNReal).tendsto.comp hnn_tend)

/-- Every `IsUniformTransportGenerator P A N` yields a speed-`n` uniform transport process
`X_n(t) = uniformTransportProcess n A (fun u ω ↦ ⌊N u ω⌋₊) (t : ℝ)` satisfying
`HasUniformTransportLawOnHalfLine` and `HasUniformTransportLaw`. -/
theorem IsUniformTransportGenerator.hasUniformTransportLawOnHalfLine
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → ℕ} {N : ℝ → Ω → ℝ}
    (hgen : IsUniformTransportGenerator P A N) (n : ℕ) :
    HasUniformTransportLawOnHalfLine P n
      (fun t ω ↦ uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) (t : ℝ) ω) := by
  have : IsProbabilityMeasure P := hgen.isProbabilityMeasure
  have : IsProbabilityMeasure canonTransportMeasure := isProbabilityMeasure_canonTransportMeasure
  let A' : Ω → ℕ := hgen.hasLaw_A.aemeasurable.mk A
  have hA_ae : A =ᵐ[P] A' := hgen.hasLaw_A.aemeasurable.ae_eq_mk
  have hA_meas : Measurable A' := hgen.hasLaw_A.aemeasurable.measurable_mk
  have hA_law : HasLaw A' (bernoulliMeasure (0 : ℕ) 1 ⟨1 / 2, by norm_num, by norm_num⟩) P :=
    hgen.hasLaw_A.congr hA_ae.symm
  have hA_indep : IndepFun A' (fun ω (t : ℝ) ↦ N t ω) P :=
    hgen.indepFun.congr hA_ae .rfl
  let fp_P : Ω → ℕ × (ℝ≥0 → ℕ) := fun ω ↦ (A' ω, fun t ↦ ⌊N (t : ℝ) ω⌋₊)
  let fp_C : ℕ × (ℕ → ℝ) → ℕ × (ℝ≥0 → ℕ) := fun q ↦ (q.1, fun t ↦ stdPoissonProcess t q.2)
  have hm_P : Measurable fp_P := hA_meas.prodMk
    (measurable_pi_iff.mpr fun t ↦ Nat.measurable_floor.comp
      (hgen.isUnitPoissonProcess.isLevyProcess.measurable_eval t.coe_nonneg))
  have hm_C : Measurable fp_C := measurable_fst.prodMk
    ((measurable_pi_iff.mpr measurable_stdPoissonProcess).comp measurable_snd)
  have hid_N := poissonProcess_identDistrib hgen.isUnitPoissonProcess
  have hind_P : IndepFun A' (fun ω (t : ℝ≥0) ↦ ⌊N (t : ℝ) ω⌋₊) P := by
    let ψ : (ℝ → ℝ) → (ℝ≥0 → ℕ) := fun f t ↦ ⌊f (t : ℝ)⌋₊
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun t ↦
      Nat.measurable_floor.comp (measurable_pi_apply (t : ℝ))
    exact hA_indep.comp measurable_id hψ
  have hind_C : IndepFun Prod.fst (fun (q : ℕ × (ℕ → ℝ)) (t : ℝ≥0) ↦ stdPoissonProcess t q.2)
      canonTransportMeasure := by
    have h1 : IndepFun (Prod.fst : ℕ × (ℕ → ℝ) → ℕ) (Prod.snd : ℕ × (ℕ → ℝ) → ℕ → ℝ)
        canonTransportMeasure := by
      rw [canonTransportMeasure_def]; exact indepFun_prod measurable_id measurable_id
    exact h1.comp measurable_id (measurable_pi_iff.mpr measurable_stdPoissonProcess)
  have hlaw_P : P.map fp_P =
      (bernoulliMeasure (0 : ℕ) 1 ⟨1 / 2, by norm_num, by norm_num⟩).prod
        (P.map fun ω (t : ℝ≥0) ↦ ⌊N (t : ℝ) ω⌋₊) := by
    have hp := hind_P.map_prod_eq_prod_map_map hA_meas.aemeasurable
      (measurable_pi_iff.mpr fun t ↦ Nat.measurable_floor.comp
        (hgen.isUnitPoissonProcess.isLevyProcess.measurable_eval t.coe_nonneg)).aemeasurable
    rwa [hA_law.map_eq] at hp
  have hlaw_C : canonTransportMeasure.map fp_C =
      (bernoulliMeasure (0 : ℕ) 1 ⟨1 / 2, by norm_num, by norm_num⟩).prod
        (stdExpSpace.map fun q (t : ℝ≥0) ↦ stdPoissonProcess t q) := by
    have hfst : canonTransportMeasure.map Prod.fst =
        bernoulliMeasure (0 : ℕ) 1 ⟨1 / 2, by norm_num, by norm_num⟩ := by
      rw [canonTransportMeasure_def]
      exact MeasureTheory.measurePreserving_fst.map_eq
    have hsnd : canonTransportMeasure.map (fun (q : ℕ × (ℕ → ℝ)) (t : ℝ≥0) ↦
        stdPoissonProcess t q.2) = stdExpSpace.map fun q (t : ℝ≥0) ↦ stdPoissonProcess t q := by
      have hm_s : Measurable (fun (q : ℕ → ℝ) (t : ℝ≥0) ↦ stdPoissonProcess t q) :=
        measurable_pi_iff.mpr measurable_stdPoissonProcess
      have hmp_s : MeasurePreserving (Prod.snd : ℕ × (ℕ → ℝ) → ℕ → ℝ)
          canonTransportMeasure stdExpSpace := by
        rw [canonTransportMeasure_def]; exact MeasureTheory.measurePreserving_snd
      change canonTransportMeasure.map ((fun (q : ℕ → ℝ) (t : ℝ≥0) ↦
          stdPoissonProcess t q) ∘ Prod.snd) = _
      rw [← Measure.map_map hm_s measurable_snd, hmp_s.map_eq]
    have hp := hind_C.map_prod_eq_prod_map_map measurable_fst.aemeasurable
      ((measurable_pi_iff.mpr measurable_stdPoissonProcess).comp measurable_snd).aemeasurable
    change canonTransportMeasure.map fp_C =
      (canonTransportMeasure.map Prod.fst).prod
        (canonTransportMeasure.map (fun (q : ℕ × (ℕ → ℝ)) (t : ℝ≥0) ↦
          stdPoissonProcess t q.2)) at hp
    rwa [hfst, hsnd] at hp
  have hid_fp : IdentDistrib fp_P fp_C P canonTransportMeasure :=
    ⟨hm_P.aemeasurable, hm_C.aemeasurable, by rw [hlaw_P, hlaw_C, hid_N.map_eq]⟩
  let S (m : ℕ) (p : ℕ × (ℝ≥0 → ℕ)) (t : ℝ≥0) : ℝ :=
    (n : ℝ) * (-1 : ℝ) ^ p.1 * ((t : ℝ) / ((m + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^
        (p.2 ((n : ℝ) ^ 2 * (t : ℝ) * ((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)).toNNReal))
  let Φ (p : ℕ × (ℝ≥0 → ℕ)) (t : ℝ≥0) : ℝ := liminf (fun m ↦ S m p t) atTop
  have hS_meas (m : ℕ) (t : ℝ≥0) : Measurable (fun p ↦ S m p t) :=
    (measurable_const.mul (measurable_const.pow measurable_fst)).mul
      (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.pow ((measurable_pi_apply _).comp measurable_snd)))
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun t ↦ Measurable.liminf (fun m ↦ hS_meas m t)
  have hid_Φ := hid_fp.comp hΦ_meas
  have hae_P : (Φ ∘ fp_P) =ᵐ[P]
      fun ω t ↦ uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) (t : ℝ) ω := by
    filter_upwards [hgen.isUnitPoissonProcess.ae_natCast_range, hA_ae] with ω hω hAω
    ext t
    have hrc : IsRightContinuous (fun u : ℝ≥0 ↦ ⌊N (u : ℝ) ω⌋₊) := by
      intro u
      obtain ⟨k, hk⟩ := hω (u : ℝ)
      have hrc_real := (hgen.isUnitPoissonProcess.isCadlag ω).isRightContinuous u
      have hball : ∀ᶠ (s : ℝ≥0) in 𝓝[>] u, |N (s : ℝ) ω - (k : ℝ)| < 1 / 2 := by
        have hmem := (Metric.tendsto_nhds.mp hrc_real) (1 / 2) (by norm_num)
        refine hmem.mono fun s hs ↦ ?_
        simpa [Real.dist_eq, hk] using hs
      have hev_eq : ∀ᶠ (s : ℝ≥0) in 𝓝[>] u, ⌊N (s : ℝ) ω⌋₊ = ⌊N (u : ℝ) ω⌋₊ := by
        refine hball.mono fun s hs ↦ ?_
        obtain ⟨m, hm⟩ := hω (s : ℝ)
        have hmk : m = k := by
          by_contra hne
          rw [hm] at hs
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hs; linarith
          · have h1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            rw [abs_of_nonneg (by linarith)] at hs; linarith
        simp [hm, hk, hmk]
      exact tendsto_const_nhds.congr' (hev_eq.mono fun _ h ↦ h.symm)
    have hlim := (riemannSum_tendsto_transport n (A' ω) (fun u ↦ ⌊N (u : ℝ) ω⌋₊) hrc t).liminf_eq
    have heq_u : uniformTransportProcess n (fun _ ↦ A' ω)
        (fun u _ ↦ ⌊N (u.toNNReal : ℝ) ω⌋₊) (t : ℝ) () =
        uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) (t : ℝ) ω := by
      simp only [uniformTransportProcess_apply, hAω]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hr
      rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hr.1)]
    exact hlim.trans heq_u
  have hae_C : (Φ ∘ fp_C) =ᵐ[canonTransportMeasure] fun q t ↦ canonUniformTransport n t q := by
    refine Eventually.of_forall fun q ↦ ?_
    ext t
    have hlim := riemannSum_tendsto_transport n q.1 (fun u ↦ stdPoissonProcess u q.2)
      (isRightContinuous_stdPoissonProcess q.2) t
    have heq_u : uniformTransportProcess n (fun _ ↦ q.1)
        (fun u _ ↦ stdPoissonProcess u.toNNReal q.2) (t : ℝ) () =
        canonUniformTransport n t q := by
      simp only [canonUniformTransport_def, uniformTransportProcess_apply]
    exact hlim.liminf_eq.trans heq_u
  exact (IdentDistrib.of_ae_eq hid_Φ.aemeasurable_fst hae_P).symm.trans
    (hid_Φ.trans (IdentDistrib.of_ae_eq hid_Φ.aemeasurable_snd hae_C))

/-- Every `IsUniformTransportGenerator P A N` induces `HasUniformTransportLaw P n`. -/
theorem IsUniformTransportGenerator.hasUniformTransportLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Ω → ℕ} {N : ℝ → Ω → ℝ}
    (hgen : IsUniformTransportGenerator P A N) (n : ℕ) :
    HasUniformTransportLaw P n
      (fun t ω ↦ uniformTransportProcess n A (fun u ω' ↦ ⌊N u ω'⌋₊) (t : ℝ) ω) :=
  (hgen.hasUniformTransportLawOnHalfLine n).hasUniformTransportLaw

/-- Full Section 2 standing hypotheses for uniform transport strip approximations: `(H1)–(H3)`
(`IsOneParamTransportApprox`) together with `HasUniformTransportLaw` for every strip
approximation `\wt W_k^{(n)}` (`1 ≤ k ≤ L = ⌊n^λ⌋₊`). -/
structure IsUniformTransportApprox {Ω : Type*} [MeasurableSpace Ω]
    (W : ℝ≥0 × ℝ≥0 → Ω → ℝ) (wtWn : ℕ → ℕ → ℝ≥0 → Ω → ℝ)
    (lam : ℝ) (P : Measure Ω := by volume_tac) : Prop
    extends IsOneParamTransportApprox W wtWn lam P where
  hasUniformTransportLaw : ∀ n k, 1 ≤ k → k ≤ stripCount lam n →
    HasUniformTransportLaw P n (wtWn n k)

end Papers.arxiv_2610_23347
