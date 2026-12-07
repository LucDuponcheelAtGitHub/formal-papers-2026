module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.Probability.Distributions.ConjugateDisintegration
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Arcsine.Basic

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# The Binomial Channel: Core Definitions, KKT Optimality, Active Set, and Reference Laws

Core channel, capacity, optimality, and reference-distribution definitions and preliminary results
for Favano, Baniasadi, Zieder, Barletta, and Dytso, *The Binomial Channel: On Capacity, Optimal
Inputs, and Beta-Binomial Approximation* (`arXiv:2607.02683v2`, Sections I, III-A, III-C, and V-C),
formalized under standard Lean axioms.

## Main declarations

* `binomialKernel`, `binomialOutput`, `infoDensityENNReal`, `infoDensity`, `binomialMutualInfo`,
  `binomialCapacity`: binomial Markov kernel, output law, reflection symmetry, information density,
  mutual information, weak-convergence continuity, and channel capacity $C(n)$.
* `IsCAID`, `exists_isCAID`, `isCAID_iff_kkt`, `optimalOutput`, `activeSet`: capacity-achieving
  input distributions, Prokhorov existence, KKT conditions (Lemma 1), unique optimal output
  $P_{Y^\star}$, and active set $\mathcal{A}_n$ (Lemma 2).
* `betaInputMeasure`, `refInputMeasure`, `refOutputMeasure`, `capacityGap`, `zeroCount`,
  `binomialPosterior`: Beta priors, Jeffreys/arcsine reference laws $(X_r, Y_r)$, $\mathrm{Gap}(n)$,
  zero count $\mathsf{N}(\mathcal{B}; f)$, and Bayes posterior kernel $P_{X \mid Y}$.
-/

public section

namespace Papers.arxiv_2607_02683

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact
    (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma integrable_of_continuous_unitInterval {μ : Measure unitInterval} [IsFiniteMeasure μ]
    {f : unitInterval → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### 1. Binomial channel kernel, output distribution, and reflection symmetry -/

/-- The `n`-trial binomial channel Markov kernel `unitInterval → ℕ`. -/
noncomputable def binomialKernel (n : ℕ) : Kernel unitInterval ℕ where
  toFun := ProbabilityTheory.binomial n
  measurable' := by
    have h : ProbabilityTheory.binomial n =
        fun x : unitInterval ↦ ProbabilityTheory.clampedBinomialKernel n (x : ℝ) := by
      ext x : 1; rw [ProbabilityTheory.clampedBinomialKernel_apply, Set.projIcc_val]
    rw [h]; exact (ProbabilityTheory.clampedBinomialKernel n).measurable.comp measurable_subtype_coe
theorem binomialKernel_def (n : ℕ) :
    (binomialKernel n : unitInterval → Measure ℕ) = ProbabilityTheory.binomial n := by rfl
@[simp, grind =] theorem binomialKernel_apply (n : ℕ) (x : unitInterval) :
    binomialKernel n x = ProbabilityTheory.binomial n x := by rfl
private lemma binomialKernel_eq_clamped (n : ℕ) (x : unitInterval) :
    binomialKernel n x = ProbabilityTheory.clampedBinomialKernel n (x : ℝ) := by
  rw [binomialKernel_apply, ProbabilityTheory.clampedBinomialKernel_apply, Set.projIcc_val]
/-- `binomialKernel n` is a Markov kernel for every `n : ℕ`. -/
scoped instance instIsMarkovKernelBinomialKernel (n : ℕ) : IsMarkovKernel (binomialKernel n) where
  isProbabilityMeasure x := by rw [binomialKernel_apply]; infer_instance
/-- Real singleton PMF $P_{Y \mid X}(y \mid x) = \binom{n}{y} x^y (1 - x)^{n - y}$. -/
theorem binomialKernel_real_singleton (n y : ℕ) (x : unitInterval) :
    (binomialKernel n x).real {y} = (n.choose y : ℝ) * (x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - y) :=
  ProbabilityTheory.binomial_real_singleton n y x
private lemma continuous_binomialKernel_real_singleton (n y : ℕ) :
    Continuous fun x : unitInterval ↦ (binomialKernel n x).real {y} := by
  simp_rw [binomialKernel_real_singleton]; fun_prop
theorem binomialKernel_singleton (n y : ℕ) (x : unitInterval) : binomialKernel n x {y} =
    ENNReal.ofReal ((n.choose y : ℝ) * (x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - y)) :=
  ProbabilityTheory.binomial_singleton n y x
/-- At input `0 : unitInterval`, `binomialKernel n 0` is `Measure.dirac 0`. -/
theorem binomialKernel_zero_right (n : ℕ) : binomialKernel n 0 = Measure.dirac 0 :=
  Measure.ext_of_singleton fun y ↦ by
    rw [binomialKernel_singleton, Measure.dirac_apply' _ (measurableSet_singleton y)]
    rcases eq_or_ne y 0 with rfl | hy <;> simp [*, zero_pow]
/-- At input `1 : unitInterval`, `binomialKernel n 1` is `Measure.dirac n`. -/
theorem binomialKernel_one_right (n : ℕ) : binomialKernel n 1 = Measure.dirac n :=
  Measure.ext_of_singleton fun y ↦ by
    rw [binomialKernel_singleton, Measure.dirac_apply' _ (measurableSet_singleton y)]
    rcases lt_trichotomy y n with h | rfl | h
    · simp [h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
    · simp
    · simp [h.ne', Nat.choose_eq_zero_of_lt h]
/-- Channel reflection symmetry $P_{Y \mid X}(y \mid x) = P_{Y \mid X}(n - y \mid 1 - x)$. -/
theorem binomialKernel_real_singleton_symm {n y : ℕ} (x : unitInterval) (hy : y ≤ n) :
    (binomialKernel n x).real {y} = (binomialKernel n (unitInterval.symm x)).real {n - y} := by
  rw [binomialKernel_real_singleton, binomialKernel_real_singleton, unitInterval.coe_symm_eq,
    Nat.choose_symm hy, Nat.sub_sub_self hy, sub_sub_cancel]; ring
/-- Measure-level channel reflection symmetry under `x ↦ 1 - x` and `y ↦ n - y`. -/
theorem binomialKernel_symm (n : ℕ) (x : unitInterval) :
    binomialKernel n (unitInterval.symm x) = (binomialKernel n x).map (fun y ↦ n - y) := by
  rw [binomialKernel_apply, binomialKernel_apply, ProbabilityTheory.binomial_eq_sum_dirac,
    ProbabilityTheory.binomial_eq_sum_dirac, Measure.map_finset_sum .of_discrete]
  simp_rw [Measure.map_smul _ .of_discrete, Measure.map_dirac' .of_discrete]
  refine Finset.sum_nbij (fun k ↦ n - k) (fun k _ ↦ Finset.mem_Iic.mpr (Nat.sub_le n k))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by
      dsimp only at heq; have := Finset.mem_Iic.mp hk₁; have := Finset.mem_Iic.mp hk₂; omega)
    (fun j hj ↦ ⟨n - j, Finset.mem_Iic.mpr (Nat.sub_le n j),
      Nat.sub_sub_self (Finset.mem_Iic.mp hj)⟩) (fun k hk ↦ ?_)
  have hk' := Finset.mem_Iic.mp hk
  rw [Nat.sub_sub_self hk', unitInterval.coe_symm_eq, Nat.choose_symm hk', sub_sub_cancel]
  congr 2; ring
/-- Output measure $P_Y = \kappa_n \circ_m \mu$ on `ℕ` induced by input `μ` on `unitInterval`. -/
noncomputable def binomialOutput (n : ℕ) (μ : Measure unitInterval) : Measure ℕ :=
  binomialKernel n ∘ₘ μ
theorem binomialOutput_def (n : ℕ) (μ : Measure unitInterval) :
    binomialOutput n μ = binomialKernel n ∘ₘ μ := by rfl
@[simp, grind =] theorem binomialOutput_dirac (n : ℕ) (x : unitInterval) :
    binomialOutput n (Measure.dirac x) = binomialKernel n x := by
  ext s hs; rw [binomialOutput_def, Measure.bind_apply hs (binomialKernel n).aemeasurable,
    lintegral_dirac' x ((binomialKernel n).measurable_coe hs)]
@[simp, grind =] theorem binomialOutput_zero (n : ℕ) : binomialOutput n 0 = 0 := by
  ext s; simp [binomialOutput_def]
@[simp, grind =] theorem binomialOutput_smul (n : ℕ) (c : ℝ≥0∞) (μ : Measure unitInterval) :
    binomialOutput n (c • μ) = c • binomialOutput n μ := Measure.comp_smul c
@[simp, grind =] theorem binomialOutput_add (n : ℕ) (μ₁ μ₂ : Measure unitInterval) :
    binomialOutput n (μ₁ + μ₂) = binomialOutput n μ₁ + binomialOutput n μ₂ := Measure.comp_add
/-- `binomialOutput n μ` is finite whenever `μ` is finite. -/
scoped instance instIsFiniteMeasureBinomialOutput (n : ℕ) (μ : Measure unitInterval)
    [IsFiniteMeasure μ] : IsFiniteMeasure (binomialOutput n μ) := by
  rw [binomialOutput_def]; infer_instance
/-- `binomialOutput n μ` is a probability measure whenever `μ` is a probability measure. -/
scoped instance instIsProbabilityMeasureBinomialOutput (n : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (binomialOutput n μ) :=
  by rw [binomialOutput_def]; infer_instance
private lemma binomialOutput_singleton (n : ℕ) (μ : Measure unitInterval) (y : ℕ) :
    binomialOutput n μ {y} = ∫⁻ x, binomialKernel n x {y} ∂μ :=
  Measure.bind_apply (measurableSet_singleton y) (binomialKernel n).aemeasurable
@[simp] theorem binomialOutput_singleton_of_lt {n y : ℕ} (μ : Measure unitInterval) (hy : n < y) :
    binomialOutput n μ {y} = 0 := by
  rw [binomialOutput_singleton]; simp_rw [binomialKernel_singleton, Nat.choose_eq_zero_of_lt hy]
  simp
/-- `binomialOutput n μ` is almost everywhere supported on `{0, ..., n}`. -/
theorem ae_le_binomialOutput (n : ℕ) (μ : Measure unitInterval) : ∀ᵐ y ∂binomialOutput n μ, y ≤ n :=
  ae_iff_of_countable.mpr fun _ hy ↦
    le_of_not_gt fun hgt ↦ hy (binomialOutput_singleton_of_lt μ hgt)
/-- Singleton real mass formula $P_Y(y) = \int_{[0, 1]} \binom{n}{y} x^y (1 - x)^{n - y}\,d\mu$. -/
theorem binomialOutput_real_singleton (n : ℕ) (μ : Measure unitInterval) [IsFiniteMeasure μ]
    (y : ℕ) : (binomialOutput n μ).real {y} =
      ∫ x : unitInterval, (n.choose y : ℝ) * (x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - y) ∂μ := by
  have hnn : 0 ≤ᵐ[μ] fun x : unitInterval ↦
      (n.choose y : ℝ) * (x : ℝ) ^ y * (1 - (x : ℝ)) ^ (n - y) :=
    Eventually.of_forall fun _ ↦ ProbabilityTheory.binomial_nonneg
  rw [Measure.real, binomialOutput_singleton]; simp_rw [binomialKernel_singleton]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_of_continuous_unitInterval (by fun_prop)) hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
/-- Integration against `binomialOutput n μ` for finite `μ` reduces to a finite sum on `Iic n`. -/
theorem integral_binomialOutput {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (μ : Measure unitInterval) [IsFiniteMeasure μ] (f : ℕ → E) :
    ∫ y, f y ∂binomialOutput n μ = ∑ y ∈ Finset.Iic n, (binomialOutput n μ).real {y} • f y := by
  have hsum : binomialOutput n μ = ∑ y ∈ Finset.Iic n, binomialOutput n μ {y} • Measure.dirac y :=
    Measure.ext_of_singleton fun y ↦ by
      rw [sum_apply]; by_cases hy : y ≤ n
      · rw [Finset.sum_eq_single y (fun _ _ hky ↦ by simp [hky])
          (fun h ↦ False.elim (h (Finset.mem_Iic.mpr hy)))]; simp
      · rw [binomialOutput_singleton_of_lt μ (Nat.lt_of_not_ge hy), Finset.sum_eq_zero]
        intro k hk; simp [show k ≠ y from fun h ↦ hy (h ▸ Finset.mem_Iic.mp hk)]
  conv_lhs => rw [hsum]
  rw [integral_finsetSum_measure (fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _))]; simp [Measure.real]
theorem sum_Iic_binomialOutput_real_singleton (n : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] : ∑ y ∈ Finset.Iic n, (binomialOutput n μ).real {y} = 1 := by
  simpa using (integral_binomialOutput n μ (fun _ ↦ (1 : ℝ))).symm
/-- Reflecting the input distribution via `x ↦ 1 - x` reflects the output via `y ↦ n - y`. -/
theorem binomialOutput_map_symm (n : ℕ) (μ : Measure unitInterval) :
    binomialOutput n (μ.map unitInterval.symm) = (binomialOutput n μ).map (fun y ↦ n - y) := by
  ext s hs; rw [binomialOutput_def, Measure.bind_apply hs (binomialKernel n).aemeasurable,
    lintegral_map ((binomialKernel n).measurable_coe hs) unitInterval.continuous_symm.measurable,
    Measure.map_apply .of_discrete hs, binomialOutput_def,
    Measure.bind_apply .of_discrete (binomialKernel n).aemeasurable]
  exact lintegral_congr fun x ↦ by rw [binomialKernel_symm, Measure.map_apply .of_discrete hs]

/-! ### 2. Information density, mutual information, continuity, and channel capacity -/

/-- Extended-nonnegative information density $i(x; \nu) = D(\kappa_n(x) \Vert \nu)$. -/
noncomputable def infoDensityENNReal (n : ℕ) (x : unitInterval) (ν : Measure ℕ) : ℝ≥0∞ :=
  klDiv (binomialKernel n x) ν
theorem infoDensityENNReal_def (n : ℕ) (x : unitInterval) (ν : Measure ℕ) :
    infoDensityENNReal n x ν = klDiv (binomialKernel n x) ν := by rfl
/-- Real-valued information density `(infoDensityENNReal n x ν).toReal`. -/
noncomputable def infoDensity (n : ℕ) (x : unitInterval) (ν : Measure ℕ) : ℝ :=
  (infoDensityENNReal n x ν).toReal
theorem infoDensity_def (n : ℕ) (x : unitInterval) (ν : Measure ℕ) :
    infoDensity n x ν = (infoDensityENNReal n x ν).toReal := by rfl
theorem infoDensity_nonneg (n : ℕ) (x : unitInterval) (ν : Measure ℕ) :
    0 ≤ infoDensity n x ν := ENNReal.toReal_nonneg
private lemma binomialKernel_ac_iff {n : ℕ} {x : unitInterval} {ν : Measure ℕ} :
    binomialKernel n x ≪ ν ↔ ∀ y ≤ n, binomialKernel n x {y} ≠ 0 → ν {y} ≠ 0 := by
  refine ⟨fun hac y _ hbin hν0 ↦ hbin (hac hν0), fun h ↦ Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hνs; rw [binomialKernel_apply, ProbabilityTheory.binomial_eq_sum_dirac, sum_apply]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]; by_cases hys : y ∈ s
  · have hby := Classical.not_not.mp fun hne ↦ h y (Finset.mem_Iic.mp hy) hne
      (measure_mono_null (Set.singleton_subset_iff.mpr hys) hνs)
    rw [binomialKernel_singleton] at hby; simp [hby]
  · simp [Set.indicator_of_notMem hys]
/-- `infoDensityENNReal n x ν ≠ ⊤` iff `ν {y} ≠ 0` at every `y ≤ n` charged by `κ_n(x)`. -/
theorem infoDensityENNReal_ne_top_iff {n : ℕ} {x : unitInterval} {ν : Measure ℕ} :
    infoDensityENNReal n x ν ≠ ⊤ ↔ ∀ y ≤ n, binomialKernel n x {y} ≠ 0 → ν {y} ≠ 0 := by
  rw [infoDensityENNReal_def, klDiv_ne_top_iff, binomialKernel_ac_iff, binomialKernel_apply]
  exact and_iff_left (ProbabilityTheory.integrable_binomial _)
private lemma infoDensity_eq_sum_of_imp {n : ℕ} {x : unitInterval} {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : ∀ y ≤ n, binomialKernel n x {y} ≠ 0 → ν {y} ≠ 0) :
    infoDensity n x ν = ∑ y ∈ Finset.Iic n,
      (binomialKernel n x).real {y} * Real.log ((binomialKernel n x).real {y} / ν.real {y}) := by
  rw [infoDensity_def, infoDensityENNReal_def,
    toReal_klDiv_of_measure_eq (binomialKernel_ac_iff.mpr hν) (by simp),
    binomialKernel_apply, ProbabilityTheory.integral_binomial]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [← ProbabilityTheory.binomial_real_singleton, ← binomialKernel_apply, smul_eq_mul]
  by_cases hp0 : (binomialKernel n x).real {y} = 0
  · rw [hp0]; simp
  · rw [Measure.llr_eq_log_real_div_real_singleton _ _ y (hν y (Finset.mem_Iic.mp hy)
      fun h0 ↦ hp0 (by rw [Measure.real, h0, ENNReal.toReal_zero])) (measure_ne_top ν _)]
/-- Finite-sum log-ratio formula for `infoDensity` when `ν` charges all `y ≤ n`. -/
theorem infoDensity_eq_sum {n : ℕ} (x : unitInterval) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ∀ y ≤ n, ν {y} ≠ 0) : infoDensity n x ν = ∑ y ∈ Finset.Iic n,
      (binomialKernel n x).real {y} * Real.log ((binomialKernel n x).real {y} / ν.real {y}) :=
  infoDensity_eq_sum_of_imp fun y hy _ ↦ hν y hy
private lemma infoDensity_eq_sum_negMulLog_of_imp {n : ℕ} {x : unitInterval} {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (hν : ∀ y ≤ n, binomialKernel n x {y} ≠ 0 → ν {y} ≠ 0) :
    infoDensity n x ν = ∑ y ∈ Finset.Iic n, (-Real.negMulLog ((binomialKernel n x).real {y}) -
      (binomialKernel n x).real {y} * Real.log (ν.real {y})) := by
  rw [infoDensity_eq_sum_of_imp hν]; refine Finset.sum_congr rfl fun y hy ↦ ?_
  by_cases hp0 : (binomialKernel n x).real {y} = 0
  · rw [hp0]; simp
  · have hνr : ν.real {y} ≠ 0 := (ENNReal.toReal_pos (hν y (Finset.mem_Iic.mp hy)
      fun h0 ↦ hp0 (by rw [Measure.real, h0, ENNReal.toReal_zero])) (measure_ne_top ν _)).ne'
    rw [Real.log_div hp0 hνr, Real.negMulLog]; ring
/-- Continuity of `x ↦ infoDensity n x ν` on `unitInterval` when `ν` charges every `y ≤ n`. -/
theorem continuous_infoDensity {n : ℕ} {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ∀ y ≤ n, ν {y} ≠ 0) : Continuous fun x : unitInterval ↦ infoDensity n x ν := by
  simp_rw [fun x ↦ infoDensity_eq_sum_negMulLog_of_imp (x := x) fun y hy _ ↦ hν y hy]
  exact continuous_sum_finset _ fun y _ ↦
    ((Real.continuous_negMulLog.comp (continuous_binomialKernel_real_singleton n y)).neg).sub
      ((continuous_binomialKernel_real_singleton n y).mul continuous_const)
/-- Extended-nonnegative mutual information $I(\mu, \kappa_n)$ across the binomial channel. -/
noncomputable def binomialMutualInfoENNReal (n : ℕ) (μ : Measure unitInterval) : ℝ≥0∞ :=
  channelMutualInfo μ (binomialKernel n)
theorem binomialMutualInfoENNReal_def (n : ℕ) (μ : Measure unitInterval) :
    binomialMutualInfoENNReal n μ = channelMutualInfo μ (binomialKernel n) := by rfl
/-- Real-valued mutual information $I(X; Y)$ across the `n`-trial binomial channel. -/
noncomputable def binomialMutualInfo (n : ℕ) (μ : Measure unitInterval) : ℝ :=
  (binomialMutualInfoENNReal n μ).toReal
theorem binomialMutualInfo_def (n : ℕ) (μ : Measure unitInterval) :
    binomialMutualInfo n μ = (binomialMutualInfoENNReal n μ).toReal := by rfl
theorem binomialMutualInfo_nonneg (n : ℕ) (μ : Measure unitInterval) :
    0 ≤ binomialMutualInfo n μ := ENNReal.toReal_nonneg
@[simp, grind =] theorem binomialMutualInfo_dirac (n : ℕ) (x : unitInterval) :
    binomialMutualInfo n (Measure.dirac x) = 0 := by
  simp [binomialMutualInfo_def, binomialMutualInfoENNReal_def]
/-- Upper bound $I(\mu, \kappa_n) \le \log(n + 1)$ in `ℝ≥0∞` via Kemperman's dual bound. -/
theorem binomialMutualInfoENNReal_le_ofReal_log (n : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] :
    binomialMutualInfoENNReal n μ ≤ ENNReal.ofReal (Real.log (n + 1)) := by
  let u : Measure ℕ := ((n + 1 : ℝ≥0∞)⁻¹) • ∑ y ∈ Finset.Iic n, Measure.dirac y
  have hu_sing {y : ℕ} (hy : y ≤ n) : u {y} = (n + 1 : ℝ≥0∞)⁻¹ := by
    rw [smul_apply, sum_apply, Finset.sum_eq_single y (fun _ _ hky ↦ by simp [hky])
      (fun h ↦ False.elim (h (Finset.mem_Iic.mpr hy)))]; simp
  let _ : IsProbabilityMeasure u := ⟨by
    rw [smul_apply, sum_apply]; simp only [Measure.dirac_apply_of_mem (mem_univ _),
      Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one,
      smul_eq_mul]; exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)⟩
  have hu_ne {y : ℕ} (hy : y ≤ n) : u {y} ≠ 0 :=
    hu_sing hy ▸ ENNReal.inv_ne_zero.mpr (by finiteness)
  refine channelMutualInfo_le_of_ae_klDiv_le (ν := u) (Eventually.of_forall fun x ↦ ?_)
  change infoDensityENNReal n x u ≤ ENNReal.ofReal (Real.log (n + 1))
  rw [← ENNReal.ofReal_toReal (infoDensityENNReal_ne_top_iff.mpr fun _ hy _ ↦ hu_ne hy),
    ← infoDensity_def, infoDensity_eq_sum_negMulLog_of_imp fun _ hy _ ↦ hu_ne hy]
  refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum
    (g := fun y ↦ (binomialKernel n x).real {y} * Real.log (n + 1)) fun y hy ↦ ?_).trans_eq ?_)
  · have hnml := Real.negMulLog_nonneg (x := (binomialKernel n x).real {y})
      measureReal_nonneg measureReal_le_one
    have hur : u.real {y} = ((n : ℝ) + 1)⁻¹ := by
      rw [Measure.real, hu_sing (Finset.mem_Iic.mp hy), ENNReal.toReal_inv,
        ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one]
    rw [hur, Real.log_inv, mul_neg, sub_neg_eq_add]; linarith
  · have hprob : ∑ y ∈ Finset.Iic n, (binomialKernel n x).real {y} = 1 := by
      simpa only [binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton n (.dirac x)
    rw [← Finset.sum_mul, hprob, one_mul]
theorem binomialMutualInfoENNReal_ne_top (n : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] : binomialMutualInfoENNReal n μ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (binomialMutualInfoENNReal_le_ofReal_log n μ)
/-- Upper bound `binomialMutualInfo n μ ≤ Real.log (n + 1)` for any probability measure `μ`. -/
theorem binomialMutualInfo_le_log (n : ℕ) (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    binomialMutualInfo n μ ≤ Real.log (n + 1) :=
  ((ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp
    ((ENNReal.ofReal_toReal (binomialMutualInfoENNReal_ne_top n μ)).trans_le
      (binomialMutualInfoENNReal_le_ofReal_log n μ))).trans_eq
    (ENNReal.toReal_ofReal (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])))
private lemma ae_imp_binomialOutput_ne_zero (n : ℕ) (μ : Measure unitInterval) :
    ∀ᵐ x ∂μ, ∀ y ≤ n, binomialKernel n x {y} ≠ 0 → binomialOutput n μ {y} ≠ 0 := by
  have hall : ∀ᵐ x ∂μ, ∀ y ∈ Finset.Iic n,
      binomialKernel n x {y} ≠ 0 → binomialOutput n μ {y} ≠ 0 :=
    (eventually_all_finset (Finset.Iic n)).mpr fun y _ ↦ by
      by_cases hy0 : binomialOutput n μ {y} = 0
      · filter_upwards [(lintegral_eq_zero_iff
          ((binomialKernel n).measurable_coe (measurableSet_singleton y))).mp
          (binomialOutput_singleton n μ y ▸ hy0)] with _ hx hne using False.elim (hne hx)
      · exact Eventually.of_forall fun _ _ ↦ hy0
  filter_upwards [hall] with x hx y hy using hx y (Finset.mem_Iic.mpr hy)
/-- Integral of `infoDensity` representation of `binomialMutualInfo n μ` for probability `μ`. -/
theorem binomialMutualInfo_eq_integral_infoDensity (n : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] :
    binomialMutualInfo n μ = ∫ x, infoDensity n x (binomialOutput n μ) ∂μ := by
  have hae_fin : ∀ᵐ x ∂μ, infoDensityENNReal n x (binomialOutput n μ) ≠ ⊤ :=
    (ae_imp_binomialOutput_ne_zero n μ).mono fun _ hx ↦ infoDensityENNReal_ne_top_iff.mpr hx
  have hmeas : Measurable fun x ↦ infoDensityENNReal n x (binomialOutput n μ) := by
    simpa only [infoDensityENNReal_def, Kernel.const_apply] using
      Kernel.measurable_klDiv (binomialKernel n) (Kernel.const unitInterval (binomialOutput n μ))
  rw [binomialMutualInfo_def, binomialMutualInfoENNReal_def, channelMutualInfo_eq_lintegral_klDiv]
  exact (integral_toReal hmeas.aemeasurable (hae_fin.mono fun _ hx ↦ hx.lt_top)).symm
/-- Output-entropy minus conditional-entropy formula $I(X; Y) = H(Y) - \mathbb{E}[H(Y \mid X)]$. -/
theorem binomialMutualInfo_eq_entropy_sub (n : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] : binomialMutualInfo n μ =
      (∑ y ∈ Finset.Iic n, Real.negMulLog ((binomialOutput n μ).real {y})) - ∫ x : unitInterval,
        (∑ y ∈ Finset.Iic n, Real.negMulLog ((binomialKernel n x).real {y})) ∂μ := by
  let ν := binomialOutput n μ
  have hint1 (y : ℕ) : Integrable (fun x ↦ Real.negMulLog ((binomialKernel n x).real {y})) μ :=
    integrable_of_continuous_unitInterval
      (Real.continuous_negMulLog.comp (continuous_binomialKernel_real_singleton n y))
  have hint1n (y : ℕ) : Integrable (fun x ↦ -Real.negMulLog ((binomialKernel n x).real {y})) μ :=
    (hint1 y).neg
  have hint2 (y : ℕ) :
      Integrable (fun x ↦ (binomialKernel n x).real {y} * Real.log (ν.real {y})) μ :=
    integrable_of_continuous_unitInterval
      ((continuous_binomialKernel_real_singleton n y).mul continuous_const)
  rw [binomialMutualInfo_eq_integral_infoDensity,
    integral_congr_ae ((ae_imp_binomialOutput_ne_zero n μ).mono fun _ hx ↦
      infoDensity_eq_sum_negMulLog_of_imp hx), integral_finsetSum (Finset.Iic n) (f := fun y x ↦
      -Real.negMulLog ((binomialKernel n x).real {y}) -
        (binomialKernel n x).real {y} * Real.log (ν.real {y})) (fun y _ ↦ (hint1n y).sub (hint2 y)),
    integral_finsetSum (Finset.Iic n) (f := fun y x ↦
      Real.negMulLog ((binomialKernel n x).real {y})) (fun y _ ↦ hint1 y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_sub (hint1n y) (hint2 y), integral_neg, integral_mul_const,
    show ∫ x, (binomialKernel n x).real {y} ∂μ = ν.real {y} by
      simp_rw [binomialKernel_real_singleton, ← binomialOutput_real_singleton]; rfl,
    Real.negMulLog]; ring
/-- Continuity of `μ ↦ binomialMutualInfo n μ` on `ProbabilityMeasure unitInterval`. -/
theorem continuous_binomialMutualInfo (n : ℕ) : Continuous fun μ : ProbabilityMeasure unitInterval ↦
    binomialMutualInfo n (μ : Measure unitInterval) := by
  let hCond : C(unitInterval, ℝ) := ⟨fun x ↦ ∑ y ∈ Finset.Iic n,
    Real.negMulLog ((binomialKernel n x).real {y}), continuous_sum_finset _ fun y _ ↦
      Real.continuous_negMulLog.comp (continuous_binomialKernel_real_singleton n y)⟩
  simp_rw [binomialMutualInfo_eq_entropy_sub]
  refine Continuous.sub (continuous_sum_finset _ fun y _ ↦ Real.continuous_negMulLog.comp ?_)
    (ProbabilityMeasure.continuous_integral_continuousMap hCond)
  let fy : C(unitInterval, ℝ) := ⟨fun x ↦ (binomialKernel n x).real {y},
    continuous_binomialKernel_real_singleton n y⟩
  have hy_eq : (fun μ : ProbabilityMeasure unitInterval ↦
      (binomialOutput n (μ : Measure unitInterval)).real {y}) =
      fun μ : ProbabilityMeasure unitInterval ↦ ∫ x, fy x ∂(μ : Measure unitInterval) := by
    ext μ; rw [binomialOutput_real_singleton]; simp_rw [← binomialKernel_real_singleton]; rfl
  exact hy_eq ▸ ProbabilityMeasure.continuous_integral_continuousMap fy
/-- Capacity $C(n) = \sup_{P_X} I(X; Y)$ of the `n`-trial binomial channel. -/
noncomputable def binomialCapacity (n : ℕ) : ℝ :=
  ⨆ μ : ProbabilityMeasure unitInterval, binomialMutualInfo n (μ : Measure unitInterval)
theorem binomialCapacity_def (n : ℕ) : binomialCapacity n =
    ⨆ μ : ProbabilityMeasure unitInterval, binomialMutualInfo n (μ : Measure unitInterval) := by rfl
private instance instNonemptyProbabilityMeasureI : Nonempty (ProbabilityMeasure unitInterval) :=
  ⟨⟨Measure.dirac 0, inferInstance⟩⟩
private lemma bddAbove_range_binomialMutualInfo (n : ℕ) : BddAbove (Set.range
    fun μ : ProbabilityMeasure unitInterval ↦ binomialMutualInfo n (μ : Measure unitInterval)) :=
  ⟨Real.log (n + 1), by rintro _ ⟨_, rfl⟩; exact binomialMutualInfo_le_log n _⟩
/-- Every input probability measure `μ` has `binomialMutualInfo n μ ≤ binomialCapacity n`. -/
theorem le_binomialCapacity (n : ℕ) (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    binomialMutualInfo n μ ≤ binomialCapacity n :=
  le_ciSup (bddAbove_range_binomialMutualInfo n) ⟨μ, inferInstance⟩
theorem binomialCapacity_nonneg (n : ℕ) : 0 ≤ binomialCapacity n :=
  (binomialMutualInfo_nonneg n (Measure.dirac 0)).trans (le_binomialCapacity n (Measure.dirac 0))
/-- Elementary output-alphabet upper bound $C(n) \le \log(n + 1)$. -/
theorem binomialCapacity_le_log (n : ℕ) : binomialCapacity n ≤ Real.log (n + 1) :=
  ciSup_le fun μ ↦ binomialMutualInfo_le_log n (μ : Measure unitInterval)
@[simp, grind =] theorem binomialCapacity_zero : binomialCapacity 0 = 0 :=
  le_antisymm (by simpa using binomialCapacity_le_log 0) (binomialCapacity_nonneg 0)
/-- Binary endpoint input `(1/2) δ_0 + (1/2) δ_1` gives $C(n) \ge \log 2$ for `n ≥ 1`. -/
theorem log_two_le_binomialCapacity {n : ℕ} (hn : 1 ≤ n) : Real.log 2 ≤ binomialCapacity n := by
  let μ : Measure unitInterval := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hout : binomialOutput n μ =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac n := by
    rw [binomialOutput_add, binomialOutput_smul, binomialOutput_smul, binomialOutput_dirac,
      binomialOutput_dirac, binomialKernel_zero_right, binomialKernel_one_right]
  have h0n : (0 : ℕ) ≠ n := by omega
  have hkl (x : unitInterval) (y : ℕ) (hx : binomialKernel n x = Measure.dirac y)
      (hy : (binomialOutput n μ).real {y} = 2⁻¹) :
      ENNReal.ofReal (Real.log 2) ≤ klDiv (binomialKernel n x) (binomialOutput n μ) := by
    simpa [hy, Real.log_inv] using ofReal_neg_log_measureReal_le_klDiv (μ := binomialKernel n x)
      (ν := binomialOutput n μ) (measurableSet_singleton y) (by rw [hx]; simp [Measure.real])
      (by rw [hy]; norm_num)
  have hμ_eq : μ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • .dirac 0 + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • .dirac 1 := by simp [μ]
  have hle : ENNReal.ofReal (Real.log 2) ≤ binomialMutualInfoENNReal n μ := by
    rw [binomialMutualInfoENNReal_def, hμ_eq, channelMutualInfo_smul_add_smul_eq (.dirac 0)
      (.dirac 1) (binomialKernel n) (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1), ← hμ_eq]
    simp only [channelMutualInfo_dirac, zero_add, ← binomialOutput_def, binomialOutput_dirac,
      ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]; rw [show ENNReal.ofReal (Real.log 2) =
      2⁻¹ * ENNReal.ofReal (Real.log 2) + 2⁻¹ * ENNReal.ofReal (Real.log 2) by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]]; gcongr
    · exact hkl 0 0 (binomialKernel_zero_right n) (by simp [hout, Measure.real,
        Measure.dirac_apply' _ (measurableSet_singleton 0),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr h0n.symm)])
    · exact hkl 1 n (binomialKernel_one_right n) (by simp [hout, Measure.real,
        Measure.dirac_apply' _ (measurableSet_singleton n),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr h0n)])
  exact ((ENNReal.ofReal_le_iff_le_toReal (binomialMutualInfoENNReal_ne_top n μ)).mp hle).trans
    (le_binomialCapacity n μ)

/-! ### 3. CAIDs, Prokhorov existence, KKT optimality, and active set -/

/-- `IsCAID n μ` states that `μ` is a capacity-achieving input distribution (CAID). -/
def IsCAID (n : ℕ) (μ : Measure unitInterval) : Prop :=
  IsProbabilityMeasure μ ∧ binomialMutualInfo n μ = binomialCapacity n
theorem isCAID_def (n : ℕ) (μ : Measure unitInterval) :
    IsCAID n μ ↔ IsProbabilityMeasure μ ∧ binomialMutualInfo n μ = binomialCapacity n := by rfl
private lemma IsCAID.binomialMutualInfoENNReal_eq {n : ℕ} {μ : Measure unitInterval}
    (hμ : IsCAID n μ) : binomialMutualInfoENNReal n μ = ENNReal.ofReal (binomialCapacity n) := by
  let _ := hμ.1; rw [← ENNReal.ofReal_toReal (binomialMutualInfoENNReal_ne_top n μ),
    ← binomialMutualInfo_def, hμ.2]
theorem isCAID_iff_forall_le {n : ℕ} {μ : Measure unitInterval} : IsCAID n μ ↔
    IsProbabilityMeasure μ ∧ ∀ ν, IsProbabilityMeasure ν →
      binomialMutualInfo n ν ≤ binomialMutualInfo n μ :=
  ⟨fun ⟨hprob, heq⟩ ↦ ⟨hprob, fun ν _ ↦ heq ▸ le_binomialCapacity n ν⟩,
    fun ⟨hprob, hmax⟩ ↦ ⟨hprob, le_antisymm (le_binomialCapacity n μ)
      (ciSup_le fun ν ↦ hmax (ν : Measure unitInterval) ν.prop)⟩⟩
theorem isCAID_iff_forall_ennreal_le {n : ℕ} {μ : Measure unitInterval} : IsCAID n μ ↔
    IsProbabilityMeasure μ ∧ ∀ ν, IsProbabilityMeasure ν →
      binomialMutualInfoENNReal n ν ≤ binomialMutualInfoENNReal n μ := by
  rw [isCAID_iff_forall_le]; refine and_congr_right fun _ ↦ forall₂_congr fun ν _ ↦ ?_
  rw [← ENNReal.ofReal_toReal (binomialMutualInfoENNReal_ne_top n ν),
    ← ENNReal.ofReal_toReal (binomialMutualInfoENNReal_ne_top n μ),
    ← binomialMutualInfo_def, ← binomialMutualInfo_def]
  exact (ENNReal.ofReal_le_ofReal_iff (binomialMutualInfo_nonneg n μ)).symm
/-- Existence of a CAID via Prokhorov compactness of `ProbabilityMeasure unitInterval`. -/
theorem exists_isCAID (n : ℕ) : ∃ μ : Measure unitInterval, IsCAID n μ := by
  obtain ⟨μ₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_binomialMutualInfo n).continuousOn
  exact ⟨(μ₀ : Measure unitInterval), isCAID_iff_forall_le.mpr
    ⟨μ₀.prop, fun ν hν ↦ hmax (mem_univ (⟨ν, hν⟩ : ProbabilityMeasure unitInterval))⟩⟩
/-- Unconstrained channel capacity in `ℝ≥0∞` equals `ENNReal.ofReal (binomialCapacity n)`. -/
theorem iSup_binomialMutualInfoENNReal_eq (n : ℕ) :
    (⨆ (μ : Measure unitInterval) (_ : IsProbabilityMeasure μ),
      binomialMutualInfoENNReal n μ) = ENNReal.ofReal (binomialCapacity n) := by
  refine le_antisymm (iSup₂_le fun μ _ ↦ ?_) ((exists_isCAID n).elim fun μ₀ hμ₀ ↦
    hμ₀.binomialMutualInfoENNReal_eq ▸ le_iSup₂_of_le μ₀ hμ₀.1 le_rfl)
  rw [← ENNReal.ofReal_toReal (binomialMutualInfoENNReal_ne_top n μ), ← binomialMutualInfo_def]
  exact ENNReal.ofReal_le_ofReal (le_binomialCapacity n μ)
/-- Any output measure `ν` with finite worst-case `infoDensityENNReal` charges all `y ≤ n`. -/
theorem measure_singleton_ne_zero_of_infoDensityENNReal_le {n : ℕ} {ν : Measure ℕ} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hle : ∀ x : unitInterval, infoDensityENNReal n x ν ≤ c) {y : ℕ} (hy : y ≤ n) :
    ν {y} ≠ 0 := by
  let xMid : unitInterval := ⟨1 / 2, by norm_num⟩
  have hpos : 0 < (binomialKernel n xMid).real {y} := by
    rw [binomialKernel_real_singleton]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hy)) (pow_pos (by norm_num [xMid]) y))
      (pow_pos (by norm_num [xMid]) (n - y))
  exact infoDensityENNReal_ne_top_iff.mp (ne_top_of_le_ne_top hc (hle xMid)) y hy fun h0 ↦
    hpos.ne' (by rw [Measure.real, h0, ENNReal.toReal_zero])
theorem measureReal_singleton_pos_of_infoDensityENNReal_le {n : ℕ} {ν : Measure ℕ}
    [IsFiniteMeasure ν] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hle : ∀ x : unitInterval, infoDensityENNReal n x ν ≤ c) {y : ℕ} (hy : y ≤ n) :
    0 < ν.real {y} :=
  ENNReal.toReal_pos (measure_singleton_ne_zero_of_infoDensityENNReal_le hc hle hy)
    (measure_ne_top ν _)
/-- Necessary and sufficient KKT conditions in `ℝ≥0∞` for `IsCAID n μ`. -/
theorem isCAID_iff_kkt_ennreal {n : ℕ} {μ : Measure unitInterval} [IsProbabilityMeasure μ] :
    IsCAID n μ ↔ (∀ x : unitInterval,
      infoDensityENNReal n x (binomialOutput n μ) ≤ ENNReal.ofReal (binomialCapacity n)) ∧
      (∀ x ∈ μ.support,
        infoDensityENNReal n x (binomialOutput n μ) = ENNReal.ofReal (binomialCapacity n)) := by
  have hcap : IsCAID n μ ↔ channelMutualInfo μ (binomialKernel n) = .ofReal (binomialCapacity n) ∧
      ∀ ν, IsProbabilityMeasure ν →
        channelMutualInfo ν (binomialKernel n) ≤ .ofReal (binomialCapacity n) := by
    refine ⟨fun hμ ↦ ⟨hμ.binomialMutualInfoENNReal_eq, fun ν hν ↦
      hμ.binomialMutualInfoENNReal_eq ▸ (isCAID_iff_forall_ennreal_le.mp hμ).2 ν hν⟩,
      fun ⟨heq, _⟩ ↦ ⟨inferInstance, ?_⟩⟩
    simpa [← binomialMutualInfoENNReal_def, ← binomialMutualInfo_def,
      ENNReal.toReal_ofReal (binomialCapacity_nonneg n)] using congrArg ENNReal.toReal heq
  rw [hcap, achieves_capacity_iff_klDiv_le_and_ae_eq ENNReal.ofReal_ne_top]
  simp_rw [← binomialOutput_def, ← infoDensityENNReal_def]
  refine and_congr_right fun hle ↦ ⟨fun hae x hx ↦ ?_, fun hsupp ↦ ?_⟩
  · have hcont := continuous_infoDensity (n := n) fun _ hy ↦
      measure_singleton_ne_zero_of_infoDensityENNReal_le ENNReal.ofReal_ne_top hle hy
    have hae_r : ∀ᵐ z ∂μ, infoDensity n z (binomialOutput n μ) = binomialCapacity n :=
      hae.mono fun _ hz ↦ by
        simpa [← infoDensity_def, ENNReal.toReal_ofReal (binomialCapacity_nonneg n)] using
          congrArg ENNReal.toReal hz
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle x)),
      ← infoDensity_def,
      Measure.support_subset_of_isClosed (isClosed_eq hcont continuous_const) hae_r hx]
  · filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx using hsupp x hx
/-- Necessary and sufficient real-valued KKT conditions for `IsCAID n μ`. -/
theorem isCAID_iff_kkt {n : ℕ} {μ : Measure unitInterval} [IsProbabilityMeasure μ] :
    IsCAID n μ ↔ (∀ y ≤ n, binomialOutput n μ {y} ≠ 0) ∧
      (∀ x : unitInterval, infoDensity n x (binomialOutput n μ) ≤ binomialCapacity n) ∧
      (∀ x ∈ μ.support, infoDensity n x (binomialOutput n μ) = binomialCapacity n) := by
  rw [isCAID_iff_kkt_ennreal]; refine ⟨fun ⟨hle, hsupp⟩ ↦ ⟨fun _ hy ↦
    measure_singleton_ne_zero_of_infoDensityENNReal_le ENNReal.ofReal_ne_top hle hy,
    fun x ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨hν, hle, hsupp⟩ ↦ ?_⟩
  · simpa [← infoDensity_def, ENNReal.toReal_ofReal (binomialCapacity_nonneg n)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle x)
  · simpa [← infoDensity_def, ENNReal.toReal_ofReal (binomialCapacity_nonneg n)] using
      congrArg ENNReal.toReal (hsupp x hx)
  · have hfin (x : unitInterval) : infoDensityENNReal n x (binomialOutput n μ) ≠ ⊤ :=
      infoDensityENNReal_ne_top_iff.mpr fun y hy _ ↦ hν y hy
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rw [← ENNReal.ofReal_toReal (hfin x), ← infoDensity_def]
      exact ENNReal.ofReal_le_ofReal (hle x)
    · rw [← ENNReal.ofReal_toReal (hfin x), ← infoDensity_def, hsupp x hx]
/-- For `n ≥ 2`, every CAID `μ` assigns nonzero mass to the open unit interval `(0, 1)`. -/
theorem IsCAID.measure_Ioo_ne_zero {n : ℕ} {μ : Measure unitInterval} (hn : 2 ≤ n)
    (hμ : IsCAID n μ) : μ (Set.Ioo (0 : unitInterval) 1) ≠ 0 := fun hIoo ↦ by
  let _ := hμ.1; apply (isCAID_iff_kkt.mp hμ).1 1 (by omega)
  rw [binomialOutput_singleton, lintegral_eq_zero_iff
    ((binomialKernel n).measurable_coe (measurableSet_singleton 1))]
  filter_upwards [show ∀ᵐ x ∂μ, x ∉ Set.Ioo (0 : unitInterval) 1 by
    rw [ae_iff]; convert hIoo using 2; ext x; simp] with x hx
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with h0 | h0
  · rw [show x = 0 from Subtype.ext h0.symm, binomialKernel_zero_right,
      Measure.dirac_apply' _ (measurableSet_singleton 1)]; simp
  · rcases eq_or_lt_of_le (unitInterval.le_one x) with h1 | h1
    · rw [show x = 1 from Subtype.ext h1, binomialKernel_one_right,
        Measure.dirac_apply' _ (measurableSet_singleton 1)]; simp [show (1 : ℕ) ≠ n by omega]
    · exact False.elim (hx ⟨h0, h1⟩)
theorem IsCAID.measureReal_Ioo_pos {n : ℕ} {μ : Measure unitInterval} (hn : 2 ≤ n)
    (hμ : IsCAID n μ) : 0 < μ.real (Set.Ioo (0 : unitInterval) 1) := by
  let _ := hμ.1; exact ENNReal.toReal_pos (hμ.measure_Ioo_ne_zero hn) (measure_ne_top _ _)
/-- Canonical optimal output distribution $P_{Y^\star}$ of the `n`-trial binomial channel. -/
noncomputable def optimalOutput (n : ℕ) : Measure ℕ :=
  binomialOutput n (Classical.choose (exists_isCAID n))
theorem optimalOutput_def (n : ℕ) :
    optimalOutput n = binomialOutput n (Classical.choose (exists_isCAID n)) := by rfl
/-- `optimalOutput n` is a probability measure on `ℕ`. -/
scoped instance instIsProbabilityMeasureOptimalOutput (n : ℕ) :
    IsProbabilityMeasure (optimalOutput n) := by
  let _ := (Classical.choose_spec (exists_isCAID n)).1; rw [optimalOutput_def]; infer_instance
/-- Uniqueness of the optimal output distribution: every CAID induces `optimalOutput n`. -/
theorem binomialOutput_eq_optimalOutput_of_isCAID {n : ℕ} {μ : Measure unitInterval}
    (hμ : IsCAID n μ) : binomialOutput n μ = optimalOutput n := by
  have hμ₀ := Classical.choose_spec (exists_isCAID n); let _ := hμ.1; let _ := hμ₀.1
  exact eq_comp_of_achieves_capacity_of_forall (binomialMutualInfoENNReal_ne_top n μ)
    (fun ν hν ↦ (isCAID_iff_forall_ennreal_le.mp hμ).2 ν hν)
    (hμ₀.binomialMutualInfoENNReal_eq.trans hμ.binomialMutualInfoENNReal_eq.symm)
/-- Existence and uniqueness of the capacity-achieving output distribution $P_{Y^\star}$. -/
theorem existsUnique_optimalOutput (n : ℕ) :
    ∃! ν : Measure ℕ, ∃ μ : Measure unitInterval, IsCAID n μ ∧ binomialOutput n μ = ν :=
  ⟨optimalOutput n, ⟨Classical.choose (exists_isCAID n), Classical.choose_spec (exists_isCAID n),
    rfl⟩, by rintro _ ⟨μ, hμ, rfl⟩; exact binomialOutput_eq_optimalOutput_of_isCAID hμ⟩
theorem optimalOutput_singleton_ne_zero {n y : ℕ} (hy : y ≤ n) : optimalOutput n {y} ≠ 0 := by
  have h := Classical.choose_spec (exists_isCAID n)
  let _ := h.1; exact (isCAID_iff_kkt.mp h).1 y hy
theorem optimalOutput_real_singleton_pos {n y : ℕ} (hy : y ≤ n) : 0 < (optimalOutput n).real {y} :=
  ENNReal.toReal_pos (optimalOutput_singleton_ne_zero hy) (measure_ne_top _ _)
theorem continuous_infoDensity_optimalOutput (n : ℕ) :
    Continuous fun x : unitInterval ↦ infoDensity n x (optimalOutput n) :=
  continuous_infoDensity fun _ hy ↦ optimalOutput_singleton_ne_zero hy
theorem infoDensity_optimalOutput_le (n : ℕ) (x : unitInterval) :
    infoDensity n x (optimalOutput n) ≤ binomialCapacity n := by
  have h := Classical.choose_spec (exists_isCAID n); let _ := h.1; exact (isCAID_iff_kkt.mp h).2.1 x
/-- Topsøe's saddle-point bound: $D(P_Y \Vert P_{Y^\star}) \le C(n) - I(X; Y)$. -/
theorem toReal_klDiv_binomialOutput_optimalOutput_le (n : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] : (klDiv (binomialOutput n μ) (optimalOutput n)).toReal ≤
      binomialCapacity n - binomialMutualInfo n μ := by
  have hμ₀ := Classical.choose_spec (exists_isCAID n); let _ := hμ₀.1
  simpa only [binomialOutput_def, optimalOutput_def, ← binomialMutualInfoENNReal_def,
    ← binomialMutualInfo_def, hμ₀.2] using
    toReal_klDiv_comp_le_sub_channelMutualInfo_of_forall (κ := binomialKernel n)
      (binomialMutualInfoENNReal_ne_top n _)
      (fun ν hν ↦ (isCAID_iff_forall_ennreal_le.mp hμ₀).2 ν hν) μ
/-- Active set $\mathcal{A}_n = \{x \in [0, 1] : i(x; P_{Y^\star}) - C(n) = 0\}$. -/
noncomputable def activeSet (n : ℕ) : Set unitInterval :=
  {x : unitInterval | infoDensity n x (optimalOutput n) - binomialCapacity n = 0}
theorem activeSet_def (n : ℕ) : activeSet n =
    {x : unitInterval | infoDensity n x (optimalOutput n) - binomialCapacity n = 0} := by rfl
@[simp, grind =] theorem mem_activeSet_iff {n : ℕ} {x : unitInterval} :
    x ∈ activeSet n ↔ infoDensity n x (optimalOutput n) = binomialCapacity n := sub_eq_zero
theorem isClosed_activeSet (n : ℕ) : IsClosed (activeSet n) := activeSet_def n ▸
  isClosed_eq ((continuous_infoDensity_optimalOutput n).sub continuous_const) continuous_const
/-- Uniqueness of the active set $\mathcal{A}_n$ across all CAIDs $P_{X^\star}$. -/
theorem activeSet_eq_of_isCAID {n : ℕ} {μ : Measure unitInterval} (hμ : IsCAID n μ) :
    {x : unitInterval | infoDensity n x (binomialOutput n μ) - binomialCapacity n = 0} =
      activeSet n := by rw [binomialOutput_eq_optimalOutput_of_isCAID hμ, activeSet_def]
/-- Support inclusion $\mathsf{supp}(\mu) \subseteq \mathcal{A}_n$ for every CAID `μ`. -/
theorem support_subset_activeSet_of_isCAID {n : ℕ} {μ : Measure unitInterval} (hμ : IsCAID n μ) :
    μ.support ⊆ activeSet n := fun _ hx ↦ by
  let _ := hμ.1; rw [mem_activeSet_iff, ← binomialOutput_eq_optimalOutput_of_isCAID hμ]
  exact (isCAID_iff_kkt.mp hμ).2.2 _ hx
/-! ### 4. Beta and Beta-Binomial priors, Jeffreys/arcsine reference laws, gap, and zero count -/
/-- Beta distribution restricted to `unitInterval` via `comap Subtype.val`. -/
noncomputable def betaInputMeasure (a b : ℝ) : Measure unitInterval :=
  (ProbabilityTheory.betaMeasure a b).comap Subtype.val
theorem betaInputMeasure_def (a b : ℝ) : betaInputMeasure a b =
    (ProbabilityTheory.betaMeasure a b).comap Subtype.val := by rfl
private lemma measurableEmbedding_unitInterval_val :
    MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc
@[simp] theorem map_subtype_val_betaInputMeasure (a b : ℝ) :
    (betaInputMeasure a b).map Subtype.val = ProbabilityTheory.betaMeasure a b := by
  rw [betaInputMeasure_def, measurableEmbedding_unitInterval_val.map_comap, Subtype.range_val]
  exact Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_mem_Icc_betaMeasure a b)
/-- `betaInputMeasure a b` is a probability measure when `a > 0` and `b > 0`. -/
theorem isProbabilityMeasure_betaInputMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaInputMeasure a b) := by
  let _ := ProbabilityTheory.isProbabilityMeasureBeta ha hb; refine ⟨?_⟩
  have h := congrArg (fun m : Measure ℝ ↦ m Set.univ) (map_subtype_val_betaInputMeasure a b)
  rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    measure_univ (μ := ProbabilityTheory.betaMeasure a b)] at h
/-- Integral of `x ↦ f (x : ℝ)` under `betaInputMeasure a b` equals `∫ x, f x ∂betaMeasure a b`. -/
theorem integral_subtype_val_betaInputMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (f : ℝ → E) : ∫ x : unitInterval, f (x : ℝ) ∂betaInputMeasure a b =
      ∫ x : ℝ, f x ∂ProbabilityTheory.betaMeasure a b := by
  rw [← measurableEmbedding_unitInterval_val.integral_map, map_subtype_val_betaInputMeasure]
theorem integral_betaInputMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (g : unitInterval → E) : ∫ x : unitInterval, g x ∂betaInputMeasure a b =
      ∫ x : ℝ, g (Set.projIcc 0 1 zero_le_one x) ∂ProbabilityTheory.betaMeasure a b := by
  simpa only [Set.projIcc_val] using
    integral_subtype_val_betaInputMeasure a b (fun x : ℝ ↦ g (Set.projIcc 0 1 zero_le_one x))
/-- Output of `betaInputMeasure a b` (`a, b > 0`) is `betaBinomialMeasure n a b`. -/
@[simp] theorem binomialOutput_betaInputMeasure (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    binomialOutput n (betaInputMeasure a b) = TauCeti.Probability.betaBinomialMeasure n a b := by
  rw [binomialOutput_def, ← ProbabilityTheory.bind_betaMeasure_clampedBinomialKernel n ha hb,
    ← map_subtype_val_betaInputMeasure a b, Measure.bind_map measurable_subtype_coe.aemeasurable
      (ProbabilityTheory.clampedBinomialKernel n).aemeasurable]
  congr 1; ext x : 1; exact binomialKernel_eq_clamped n x
/-- Jeffreys/arcsine reference input distribution $X_r \sim \mathrm{Beta}(1/2, 1/2)$ on `[0, 1]`. -/
noncomputable def refInputMeasure : Measure unitInterval := betaInputMeasure (1 / 2) (1 / 2)
theorem refInputMeasure_def : refInputMeasure = betaInputMeasure (1 / 2) (1 / 2) := by rfl
/-- `refInputMeasure` is a probability measure on `unitInterval`. -/
scoped instance instIsProbabilityMeasureRefInputMeasure : IsProbabilityMeasure refInputMeasure :=
  isProbabilityMeasure_betaInputMeasure (by norm_num) (by norm_num)
theorem map_subtype_val_refInputMeasure :
    refInputMeasure.map Subtype.val = TauCeti.Probability.arcsineMeasure := by
  rw [refInputMeasure_def, map_subtype_val_betaInputMeasure,
    TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
/-- Reference Beta-Binomial output distribution $P_{Y_r} = \mathrm{BB}(n, 1/2, 1/2)$. -/
noncomputable def refOutputMeasure (n : ℕ) : Measure ℕ :=
  TauCeti.Probability.betaBinomialMeasure n (1 / 2) (1 / 2)
theorem refOutputMeasure_def (n : ℕ) : refOutputMeasure n =
    TauCeti.Probability.betaBinomialMeasure n (1 / 2) (1 / 2) := by rfl
/-- `refOutputMeasure n` is a probability measure on `ℕ`. -/
scoped instance instIsProbabilityMeasureRefOutputMeasure (n : ℕ) :
    IsProbabilityMeasure (refOutputMeasure n) :=
  TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure (by norm_num) (by norm_num) n
@[simp, grind =] theorem binomialOutput_refInputMeasure (n : ℕ) :
    binomialOutput n refInputMeasure = refOutputMeasure n :=
  binomialOutput_betaInputMeasure n (by norm_num) (by norm_num)
@[simp] theorem refOutputMeasure_singleton_ne_zero_iff (n y : ℕ) :
    refOutputMeasure n {y} ≠ 0 ↔ y ≤ n :=
  TauCeti.Probability.betaBinomialMeasure_singleton_ne_zero_iff (by norm_num) (by norm_num) n y
/-- Gamma-function PMF formula for `refOutputMeasure n` at `y ≤ n`. -/
theorem refOutputMeasure_real_singleton {n y : ℕ} (hy : y ≤ n) : (refOutputMeasure n).real {y} =
    Real.Gamma ((y : ℝ) + 1 / 2) * Real.Gamma (((n - y : ℕ) : ℝ) + 1 / 2) /
      (Real.pi * Real.Gamma ((y : ℝ) + 1) * Real.Gamma (((n - y : ℕ) : ℝ) + 1)) := by
  have hsum : ((y : ℝ) + 1 / 2) + (((n - y : ℕ) : ℝ) + 1 / 2) = (n : ℝ) + 1 := by
    rw [Nat.cast_sub hy]; ring
  rw [refOutputMeasure_def,
    TauCeti.Probability.betaBinomialMeasure_real_singleton (by norm_num) (by norm_num) n y,
    ← Nat.cast_sub hy, show ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi by
      norm_num [ProbabilityTheory.beta, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le],
    ProbabilityTheory.beta, add_comm (1 / 2 : ℝ) (y : ℝ),
    add_comm (1 / 2 : ℝ) (((n - y : ℕ) : ℝ)), hsum, Real.Gamma_nat_eq_factorial n,
    Real.Gamma_nat_eq_factorial y, Real.Gamma_nat_eq_factorial (n - y),
    show (n.factorial : ℝ) = (n.choose y : ℝ) * (y.factorial : ℝ) * ((n - y).factorial : ℝ) by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hy).symm]
  have hch : (n.choose y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hy).ne'
  field_simp [Real.pi_ne_zero, hch,
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y) : (y.factorial : ℝ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - y)) : ((n - y).factorial : ℝ) ≠ 0)]
/-- Capacity gap $\mathrm{Gap}(n) = C(n) - I(X_r; Y_r)$ and nonnegativity. -/
noncomputable def capacityGap (n : ℕ) : ℝ :=
  binomialCapacity n - binomialMutualInfo n refInputMeasure
theorem capacityGap_def (n : ℕ) : capacityGap n =
    binomialCapacity n - binomialMutualInfo n refInputMeasure := by rfl
theorem capacityGap_nonneg (n : ℕ) : 0 ≤ capacityGap n :=
  sub_nonneg.mpr (le_binomialCapacity n refInputMeasure)
/-- Topsøe relative-entropy bound $D(P_{Y_r} \Vert P_{Y^\star}) \le \mathrm{Gap}(n)$. -/
theorem toReal_klDiv_refOutputMeasure_optimalOutput_le (n : ℕ) :
    (klDiv (refOutputMeasure n) (optimalOutput n)).toReal ≤ capacityGap n := by
  simpa only [binomialOutput_refInputMeasure, capacityGap_def] using
    toReal_klDiv_binomialOutput_optimalOutput_le n refInputMeasure
/-- Number of zeros $\mathsf{N}(\mathcal{B}; f) = |\{x \in \mathbb{R} : f(x) = 0\} \cap
\mathcal{B}|$. Pair upper-bound uses with `Set.Finite` on the zero set. -/
noncomputable def zeroCount (B : Set ℝ) (f : ℝ → ℝ) : ℕ := ({x : ℝ | f x = 0} ∩ B).ncard
theorem zeroCount_def (B : Set ℝ) (f : ℝ → ℝ) :
    zeroCount B f = ({x : ℝ | f x = 0} ∩ B).ncard := by rfl
@[simp, grind =] theorem zeroCount_empty (f : ℝ → ℝ) : zeroCount ∅ f = 0 := by simp [zeroCount_def]
theorem cast_zeroCount_eq_encard {B : Set ℝ} {f : ℝ → ℝ} (hfin : ({x : ℝ | f x = 0} ∩ B).Finite) :
    (zeroCount B f : ℕ∞) = ({x : ℝ | f x = 0} ∩ B).encard := hfin.cast_ncard_eq
theorem zeroCount_mono {B₁ B₂ : Set ℝ} {f : ℝ → ℝ} (hsub : B₁ ⊆ B₂)
    (hfin : ({x : ℝ | f x = 0} ∩ B₂).Finite) : zeroCount B₁ f ≤ zeroCount B₂ f :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right _ hsub) hfin
/-! ### 5. Bayes posterior kernel for the binomial channel -/
/-- Bayes posterior kernel $P_{X \mid Y} : \mathbb{N} \leadsto [0, 1]$ for prior `μ`. -/
noncomputable def binomialPosterior (n : ℕ) (μ : Measure unitInterval) : Kernel ℕ unitInterval :=
  ProbabilityTheory.countableBayesPosteriorKernel μ (binomialKernel n) μ
theorem binomialPosterior_def (n : ℕ) (μ : Measure unitInterval) : binomialPosterior n μ =
    ProbabilityTheory.countableBayesPosteriorKernel μ (binomialKernel n) μ := by rfl
/-- `binomialPosterior n μ` is a Markov kernel whenever `μ` is a probability measure. -/
scoped instance instIsMarkovKernelBinomialPosterior (n : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] : IsMarkovKernel (binomialPosterior n μ) :=
  by rw [binomialPosterior_def]; infer_instance
/-- Joint Bayes reversal `(μ ⊗ₘ binomialKernel n).map Prod.swap =
binomialOutput n μ ⊗ₘ binomialPosterior n μ` for any probability measure `μ`. -/
theorem map_swap_compProd_binomialPosterior (n : ℕ) (μ : Measure unitInterval)
    [IsProbabilityMeasure μ] :
    (μ ⊗ₘ binomialKernel n).map Prod.swap = binomialOutput n μ ⊗ₘ binomialPosterior n μ :=
  ProbabilityTheory.map_swap_compProd_countableBayesPosteriorKernel μ
private lemma lintegral_binomialKernel_toNNReal_eq (n : ℕ) (μ : Measure unitInterval) (y : ℕ) :
    ∫⁻ x, (((binomialKernel n x).real {y}).toNNReal : ℝ≥0∞) ∂μ = binomialOutput n μ {y} := by
  rw [binomialOutput_singleton]; exact lintegral_congr fun _ ↦ ofReal_measureReal
/-- Singleton Bayes formula in `ℝ` for `binomialPosterior n μ y` at feasible `y`. -/
theorem binomialPosterior_real_singleton {n : ℕ} (μ : Measure unitInterval)
    {y : ℕ} (hy : binomialOutput n μ {y} ≠ 0) (x : unitInterval) :
    (binomialPosterior n μ y).real {x} =
      (binomialKernel n x).real {y} * μ.real {x} / (binomialOutput n μ).real {y} := by
  rw [Measure.real, binomialPosterior_def,
    ProbabilityTheory.countableBayesPosteriorKernel_apply_of_ne_zero μ hy,
    Measure.weighted_apply _ _ (measurableSet_singleton x), lintegral_binomialKernel_toNNReal_eq,
    setLIntegral_congr_fun (measurableSet_singleton x) (g := fun _ ↦ binomialKernel n x {y})
      (fun x' hx' ↦ by rw [Set.mem_singleton_iff.mp hx']; exact ofReal_measureReal),
    setLIntegral_const, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real, ← Measure.real, inv_mul_eq_div]
/-- Integral Bayes rule for `binomialPosterior n μ y` at any feasible observation `y`. -/
theorem integral_binomialPosterior {n : ℕ} (μ : Measure unitInterval)
    {y : ℕ} (hy : binomialOutput n μ {y} ≠ 0) (f : unitInterval → ℝ) :
    ∫ x, f x ∂binomialPosterior n μ y =
      ((binomialOutput n μ).real {y})⁻¹ * ∫ x, (binomialKernel n x).real {y} * f x ∂μ := by
  have hw_meas : Measurable fun x : unitInterval ↦ ((binomialKernel n x).real {y}).toNNReal :=
    ((continuous_binomialKernel_real_singleton n y).measurable).real_toNNReal
  rw [binomialPosterior_def, ProbabilityTheory.countableBayesPosteriorKernel_apply_of_ne_zero μ hy,
    Measure.integral_weighted hw_meas.aemeasurable, lintegral_binomialKernel_toNNReal_eq,
    ← Measure.real, smul_eq_mul]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ measureReal_nonneg])
/-- Law of total expectation across `binomialOutput n μ` and `binomialPosterior n μ`. -/
theorem integral_binomialOutput_integral_binomialPosterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    {f : unitInterval → E} (hf : Integrable f μ) :
    ∫ y, (∫ x, f x ∂binomialPosterior n μ y) ∂binomialOutput n μ = ∫ x, f x ∂μ :=
  ProbabilityTheory.integral_bind_integral_countableBayesPosteriorKernel μ hf
/-- Beta-Binomial conjugacy on `unitInterval` for `a, b > 0` and `y ≤ n`. -/
theorem binomialPosterior_betaInputMeasure {n y : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : y ≤ n) : binomialPosterior n (betaInputMeasure a b) y =
      betaInputMeasure (a + y) (b + ((n - y : ℕ) : ℝ)) := by
  have hne : binomialOutput n (betaInputMeasure a b) {y} ≠ 0 :=
    binomialOutput_betaInputMeasure n ha hb ▸
      (TauCeti.Probability.betaBinomialMeasure_singleton_ne_zero_iff ha hb n y).mpr hy
  refine measurableEmbedding_unitInterval_val.map_injective ?_
  have hw : (fun x : unitInterval ↦ ((binomialKernel n x).real {y}).toNNReal) =
      fun x : unitInterval ↦ ((clampedBinomialKernel n (x : ℝ)).real {y}).toNNReal :=
    funext fun x ↦ by rw [binomialKernel_eq_clamped]
  rw [map_subtype_val_betaInputMeasure, binomialPosterior_def,
    ProbabilityTheory.countableBayesPosteriorKernel_apply_of_ne_zero _ hne, hw,
    ← ProbabilityTheory.weighted_betaMeasure_clampedBinomialKernel_of_le ha hb hy]
  ext B hB; rw [Measure.map_apply measurable_subtype_coe hB,
    Measure.weighted_apply _ _ (measurable_subtype_coe hB), Measure.weighted_apply _ _ hB]
  have heq : (fun p : ℝ ↦ (((clampedBinomialKernel n p).real {y}).toNNReal : ℝ≥0∞)) =
      fun p : ℝ ↦ clampedBinomialKernel n p {y} := funext fun _ ↦ ofReal_measureReal
  have hmeasR : Measurable fun p : ℝ ↦ (((clampedBinomialKernel n p).real {y}).toNNReal : ℝ≥0∞) :=
    heq ▸ (clampedBinomialKernel n).measurable_coe (measurableSet_singleton y)
  rw [← lintegral_map hmeasR measurable_subtype_coe,
    ← setLIntegral_map hB hmeasR measurable_subtype_coe, map_subtype_val_betaInputMeasure]
/-- Specialization of Beta-Binomial conjugacy to `refInputMeasure` (`a = b = 1/2`). -/
theorem binomialPosterior_refInputMeasure {n y : ℕ} (hy : y ≤ n) :
    binomialPosterior n refInputMeasure y =
      betaInputMeasure (1 / 2 + y) (1 / 2 + ((n - y : ℕ) : ℝ)) :=
  binomialPosterior_betaInputMeasure (by norm_num) (by norm_num) hy
end Papers.arxiv_2607_02683
