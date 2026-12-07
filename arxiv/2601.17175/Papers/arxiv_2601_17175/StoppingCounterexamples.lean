module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Klass, Victor H. de la Pena,
   "Beyond Wald's Equation and the Optional Sampling Theorem", arXiv:2601.17175 (v2),
   https://arxiv.org/abs/2601.17175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2601_17175.OvershootFramework

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Two Counterexamples to Theorem 4.1 (Section 5)

This module formalizes Section 5 ("Two counterexamples to Theorem 4.1", lines 265–283 of
`arXiv.tex`) of Klass and de la Peña,
*Beyond Wald's Equation and the Optional Sampling Theorem* (`arXiv:2601.17175 (v2)`).

Theorem 4.1 establishes almost-sure finiteness $P(T_r < \infty) = 1$ of the first exceedance
time $T_r = \inf\{n \ge 1 : M_n > r\}$ (at $r = 0$, $T_0 = \mathrm{firstPositiveTimePos}\,M =
\mathrm{firstExceedTime}\,M\,0$) for a mean-zero martingale $M_n$ under two critical hypotheses:
Condition (i) (`HasAsymptoticWobble`, asymptotic wobble) and Condition (ii)
(`HasBoundedOvershoot` / `HasBoundedOvershootAt`, uniformly bounded expected overshoot on each
crossing event). Section 5 constructs two explicit martingales from independent mean-zero
increments demonstrating that if either condition fails while the other holds, $P(T_0 = \infty) > 0$
can occur:

* **Counterexample 1** (`counterexample1Measure`, `counterexample1Step`, `counterexample1Walk`,
  lines 269–280): independent mean-zero increments $X_1, X_2, \dots$ on `(ℕ → Fin 3)` with
  $P(X_j = 0) = 1 - j^{-2}$ and $P(|X_j| = 1) = j^{-2}$ ($P(X_j = \pm 1) = \frac{1}{2} j^{-2}$).
  Here Condition (i) fails (`not_hasAsymptoticWobble_counterexample1Walk`), Condition (ii) holds
  with $B = 1$ (`hasBoundedOvershoot_counterexample1Walk`), and $P(T_0 = \infty) \ge 1 / 4 > 0$
  (`counterexample1Measure_real_firstPositiveTimePos_eq_top_pos`, `counterexample1_summary`).
* **Counterexample 2** (`counterexample2Measure`, `counterexample2Step`, `counterexample2Walk`,
  lines 281–283): independent mean-zero increments $X_1, X_2, \dots$ on `(ℕ → Bool)` with
  $P(X_j = (2^j - 1)/j) = 2^{-j}$ and $P(X_j = -1/j) = 1 - 2^{-j}$. Here Condition (i) holds
  (`hasAsymptoticWobble_counterexample2Walk`), Condition (ii) fails for every $B \in \mathbb{R}$
  (`not_exists_hasBoundedOvershoot_counterexample2Walk`), and $P(T_0 = \infty) \ge 1 / 4 > 0$
  (`counterexample2Measure_real_firstPositiveTimePos_eq_top_pos`, `counterexample2_summary`).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_17175

/-! ### 1. Shared Martingale Construction for Independent Mean-Zero Increments -/

private lemma martingale_partialSum_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X μ) (hX_int : ∀ k, Integrable (X k) μ)
    (hX_mean : ∀ k, ∫ ω, X k ω ∂μ = 0) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, X k ω) (seqNaturalFiltration X hX_meas) μ := by
  let ℱ := seqNaturalFiltration X hX_meas
  have hstep_meas (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (X k) := by
    have hcomap : StronglyMeasurable[MeasurableSpace.comap (X k) inferInstance] (X k) :=
      stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)
    refine hcomap.mono ?_
    rw [seqNaturalFiltration_apply]
    exact le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl
  have hadp : StronglyAdapted ℱ (fun n ω ↦ ∑ k ∈ Finset.range n, X k ω) := fun n ↦ by
    induction n with
    | zero => simp [stronglyMeasurable_const]
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ih.mono (ℱ.mono (Nat.le_succ n))).add (hstep_meas n)
  have hint (n : ℕ) : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) μ := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hX_int n)
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
  have hsub : (fun ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω) -
      (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) = X k := by
    ext ω; simp [Finset.sum_range_succ]
  rw [hsub]
  have hcomap : StronglyMeasurable[MeasurableSpace.comap (X k) inferInstance] (X k) :=
    stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)
  have hind_k := indep_comap_seqNaturalFiltration hX_meas hX_indep k
  have hce := condExp_indep_eq (hX_meas k).comap_le (ℱ.le k) hcomap hind_k
  rw [hX_mean k] at hce
  exact hce

private lemma eq_top_firstPositiveTimePos_of_forall_nonpos {Ω : Type*} {M : ℕ → Ω → ℝ} {ω : Ω}
    (h : ∀ n : ℕ, 1 ≤ n → M n ω ≤ 0) :
    firstPositiveTimePos M ω = ⊤ := by
  rw [firstPositiveTimePos_apply]
  by_contra hne
  have hmem : M (hittingAfter M (Set.Ioi 0) 1 ω).untopA ω ∈ Set.Ioi (0 : ℝ) :=
    hittingAfter_mem_set_of_ne_top hne
  have h1 : ((1 : ℕ) : WithTop ℕ) ≤ hittingAfter M (Set.Ioi 0) 1 ω := le_hittingAfter ω
  have h1' : 1 ≤ (hittingAfter M (Set.Ioi 0) 1 ω).untopA :=
    (WithTop.le_untopA_iff hne).2 h1
  exact not_lt.2 (h _ h1') hmem

/-! ### 2. Counter-example 1 (Section 5, lines 269–280) -/

/-- Step active probability $((k + 1)^2)^{-1}$ in `ℝ≥0∞` for the $(k + 1)$-th increment $X_{k+1}$
of Counter-example 1 (line 270). -/
noncomputable def counterexample1Prob (k : ℕ) : ℝ≥0∞ :=
  (((k + 1 : ℕ) : ℝ≥0∞) ^ 2)⁻¹

theorem counterexample1Prob_def (k : ℕ) :
    counterexample1Prob k = (((k + 1 : ℕ) : ℝ≥0∞) ^ 2)⁻¹ := by
  rfl

private lemma counterexample1Prob_le_one (k : ℕ) : counterexample1Prob k ≤ 1 := by
  rw [counterexample1Prob_def]
  have h1 : (1 : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.succ_pos k
  have h2 : (1 : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) ^ 2 := by
    simpa using pow_le_pow_left' h1 2
  exact ENNReal.inv_le_one.2 h2

private lemma counterexample1Prob_ne_top (k : ℕ) : counterexample1Prob k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (counterexample1Prob_le_one k)

private lemma toReal_counterexample1Prob (k : ℕ) :
    (counterexample1Prob k).toReal = (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  rw [counterexample1Prob_def, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

/-- Coordinate probability measure on `Fin 3` for the $(k + 1)$-th increment of Counter-example 1:
state `0` (increment `0`) has probability $1 - (k + 1)^{-2}$, state `1` (increment `+1`) has
probability $\frac{1}{2}(k + 1)^{-2}$, and state `2` (increment `-1`) has probability
$\frac{1}{2}(k + 1)^{-2}$. -/
noncomputable def counterexample1CoordLaw (k : ℕ) : Measure (Fin 3) :=
  (1 - counterexample1Prob k) • Measure.dirac 0 +
    ((2⁻¹ : ℝ≥0∞) * counterexample1Prob k) • Measure.dirac 1 +
    ((2⁻¹ : ℝ≥0∞) * counterexample1Prob k) • Measure.dirac 2

theorem counterexample1CoordLaw_def (k : ℕ) :
    counterexample1CoordLaw k =
      (1 - counterexample1Prob k) • Measure.dirac 0 +
        ((2⁻¹ : ℝ≥0∞) * counterexample1Prob k) • Measure.dirac 1 +
        ((2⁻¹ : ℝ≥0∞) * counterexample1Prob k) • Measure.dirac 2 := by
  rfl

instance (k : ℕ) : IsProbabilityMeasure (counterexample1CoordLaw k) := by
  constructor
  simp only [counterexample1CoordLaw_def, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [add_assoc, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  exact tsub_add_cancel_of_le (counterexample1Prob_le_one k)

/-- Infinite product probability measure on `ℕ → Fin 3` for Counter-example 1 (Section 5,
lines 269–270). -/
noncomputable def counterexample1Measure : Measure (ℕ → Fin 3) :=
  Measure.infinitePi counterexample1CoordLaw

theorem counterexample1Measure_def :
    counterexample1Measure = Measure.infinitePi counterexample1CoordLaw := by
  rfl

instance : IsProbabilityMeasure counterexample1Measure := by
  dsimp [counterexample1Measure]
  infer_instance

/-- Increment value map `Fin 3 → ℝ` sending `0 ↦ 0`, `1 ↦ 1`, and `2 ↦ -1`. -/
def counterexample1Val (x : Fin 3) : ℝ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

theorem counterexample1Val_def (x : Fin 3) :
    counterexample1Val x = if x = 0 then 0 else if x = 1 then 1 else -1 := by
  rfl

@[simp]
theorem counterexample1Val_zero : counterexample1Val 0 = 0 := by rfl

@[simp]
theorem counterexample1Val_one : counterexample1Val 1 = 1 := by rfl

@[simp]
theorem counterexample1Val_two : counterexample1Val 2 = -1 := by rfl

private lemma counterexample1Val_eq_zero_iff (x : Fin 3) :
    counterexample1Val x = 0 ↔ x = 0 := by
  fin_cases x <;> norm_num [counterexample1Val]

private lemma abs_counterexample1Val_eq_one_iff (x : Fin 3) :
    |counterexample1Val x| = 1 ↔ x = 1 ∨ x = 2 := by
  fin_cases x <;> norm_num [counterexample1Val]

private lemma abs_counterexample1Val_le_one (x : Fin 3) :
    |counterexample1Val x| ≤ 1 := by
  fin_cases x <;> norm_num [counterexample1Val]

private lemma counterexample1Val_le_one (x : Fin 3) :
    counterexample1Val x ≤ 1 := by
  fin_cases x <;> norm_num [counterexample1Val]

private lemma exists_intCast_counterexample1Val (x : Fin 3) :
    ∃ d : ℤ, counterexample1Val x = (d : ℝ) := by
  fin_cases x
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

/-- The $(k + 1)$-th increment random variable $X_{k+1}$ on `ℕ → Fin 3` of Counter-example 1
(line 270). -/
def counterexample1Step (k : ℕ) (ω : ℕ → Fin 3) : ℝ :=
  counterexample1Val (ω k)

theorem counterexample1Step_def (k : ℕ) (ω : ℕ → Fin 3) :
    counterexample1Step k ω = counterexample1Val (ω k) := by
  rfl

/-- Each increment `counterexample1Step k` is measurable. -/
theorem measurable_counterexample1Step (k : ℕ) : Measurable (counterexample1Step k) :=
  Measurable.of_discrete.comp (measurable_pi_apply k)

/-- Natural filtration generated by the increments `counterexample1Step`. -/
noncomputable def counterexample1Filtration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin 3)) :=
  seqNaturalFiltration counterexample1Step measurable_counterexample1Step

theorem counterexample1Filtration_def :
    counterexample1Filtration =
      seqNaturalFiltration counterexample1Step measurable_counterexample1Step := by
  rfl

/-- Partial-sum process $M_n = \sum_{j=1}^n X_j = \sum_{k < n} \text{counterexample1Step } k$
of Counter-example 1 (lines 271–276). -/
def counterexample1Walk (n : ℕ) (ω : ℕ → Fin 3) : ℝ :=
  ∑ k ∈ Finset.range n, counterexample1Step k ω

theorem counterexample1Walk_def (n : ℕ) (ω : ℕ → Fin 3) :
    counterexample1Walk n ω = ∑ k ∈ Finset.range n, counterexample1Step k ω := by
  rfl

@[simp]
theorem counterexample1Walk_zero (ω : ℕ → Fin 3) :
    counterexample1Walk 0 ω = 0 := by
  simp [counterexample1Walk_def]

theorem counterexample1Walk_succ (n : ℕ) (ω : ℕ → Fin 3) :
    counterexample1Walk (n + 1) ω = counterexample1Walk n ω + counterexample1Step n ω :=
  Finset.sum_range_succ _ n

/-- The increments `counterexample1Step` are mutually independent under `counterexample1Measure`. -/
theorem iIndepFun_counterexample1Step :
    iIndepFun counterexample1Step counterexample1Measure :=
  iIndepFun_infinitePi (P := counterexample1CoordLaw) (X := fun _ ↦ counterexample1Val)
    (fun _ ↦ Measurable.of_discrete)

private lemma counterexample1CoordLaw_singleton_zero (k : ℕ) :
    counterexample1CoordLaw k {0} = 1 - counterexample1Prob k := by
  have h10 : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by decide
  have h20 : (2 : Fin 3) ∉ ({0} : Set (Fin 3)) := by decide
  simp [counterexample1CoordLaw_def, h10, h20]

private lemma counterexample1CoordLaw_singleton_one (k : ℕ) :
    counterexample1CoordLaw k {1} = (2⁻¹ : ℝ≥0∞) * counterexample1Prob k := by
  have h01 : (0 : Fin 3) ∉ ({1} : Set (Fin 3)) := by decide
  have h21 : (2 : Fin 3) ∉ ({1} : Set (Fin 3)) := by decide
  simp [counterexample1CoordLaw_def, h01, h21]

private lemma counterexample1CoordLaw_singleton_two (k : ℕ) :
    counterexample1CoordLaw k {2} = (2⁻¹ : ℝ≥0∞) * counterexample1Prob k := by
  have h02 : (0 : Fin 3) ∉ ({2} : Set (Fin 3)) := by decide
  have h12 : (1 : Fin 3) ∉ ({2} : Set (Fin 3)) := by decide
  simp [counterexample1CoordLaw_def, h02, h12]

/-- Exact law $P(X_{k+1} = 0) = 1 - (k + 1)^{-2}$ in Counter-example 1 (line 270). -/
theorem counterexample1Measure_real_step_eq_zero (k : ℕ) :
    counterexample1Measure.real {ω | counterexample1Step k ω = 0} =
      1 - (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have hset : {ω : ℕ → Fin 3 | counterexample1Step k ω = 0} =
      Function.eval k ⁻¹' ({0} : Set (Fin 3)) := by
    ext ω
    simp [counterexample1Step_def, counterexample1Val_eq_zero_iff]
  have hmp := measurePreserving_eval_infinitePi counterexample1CoordLaw k
  rw [measureReal_def, hset, counterexample1Measure_def,
    hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    counterexample1CoordLaw_singleton_zero,
    ENNReal.toReal_sub_of_le (counterexample1Prob_le_one k) ENNReal.one_ne_top,
    ENNReal.toReal_one, toReal_counterexample1Prob]

/-- 1-indexed form of $P(X_j = 0) = 1 - j^{-2}$ for $j \ge 1$ in Counter-example 1 (line 270). -/
theorem counterexample1Measure_real_step_eq_zero_of_one_le {j : ℕ} (hj : 1 ≤ j) :
    counterexample1Measure.real {ω | counterexample1Step (j - 1) ω = 0} =
      1 - ((j : ℝ) ^ 2)⁻¹ := by
  have h := counterexample1Measure_real_step_eq_zero (j - 1)
  rwa [Nat.sub_add_cancel hj] at h

/-- Exact law $P(|X_{k+1}| = 1) = (k + 1)^{-2}$ in Counter-example 1 (line 270). -/
theorem counterexample1Measure_real_abs_step_eq_one (k : ℕ) :
    counterexample1Measure.real {ω | |counterexample1Step k ω| = 1} =
      (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have hset : {ω : ℕ → Fin 3 | |counterexample1Step k ω| = 1} =
      Function.eval k ⁻¹' ({1, 2} : Set (Fin 3)) := by
    ext ω
    simp [counterexample1Step_def, abs_counterexample1Val_eq_one_iff]
  have hmp := measurePreserving_eval_infinitePi counterexample1CoordLaw k
  have h12 : counterexample1CoordLaw k ({1, 2} : Set (Fin 3)) = counterexample1Prob k := by
    have h0 : (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3)) := by decide
    have h1 : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by decide
    have h2 : (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by decide
    have hm : MeasurableSet ({1, 2} : Set (Fin 3)) := MeasurableSet.of_discrete
    simp only [counterexample1CoordLaw_def, add_apply, smul_apply,
      Measure.dirac_apply' _ hm, Set.indicator_of_notMem h0, Set.indicator_of_mem h1,
      Set.indicator_of_mem h2, Pi.one_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  rw [measureReal_def, hset, counterexample1Measure_def,
    hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet, h12,
    toReal_counterexample1Prob]

/-- 1-indexed form of $P(|X_j| = 1) = j^{-2}$ for $j \ge 1$ in Counter-example 1 (line 270). -/
theorem counterexample1Measure_real_abs_step_eq_one_of_one_le {j : ℕ} (hj : 1 ≤ j) :
    counterexample1Measure.real {ω | |counterexample1Step (j - 1) ω| = 1} =
      ((j : ℝ) ^ 2)⁻¹ := by
  have h := counterexample1Measure_real_abs_step_eq_one (j - 1)
  rwa [Nat.sub_add_cancel hj] at h

private lemma integrable_counterexample1Step (k : ℕ) :
    Integrable (counterexample1Step k) counterexample1Measure := by
  refine Integrable.of_bound (measurable_counterexample1Step k).aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [counterexample1Step_def, Real.norm_eq_abs]
  exact abs_counterexample1Val_le_one (ω k)

private lemma integrable_counterexample1Walk (n : ℕ) :
    Integrable (counterexample1Walk n) counterexample1Measure := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ m ih =>
    have hfun : counterexample1Walk (m + 1) =
        fun ω ↦ counterexample1Walk m ω + counterexample1Step m ω := by
      ext ω; exact counterexample1Walk_succ m ω
    rw [hfun]
    exact ih.add (integrable_counterexample1Step m)

/-- Each increment `counterexample1Step k` has mean zero (line 270). -/
theorem integral_counterexample1Step (k : ℕ) :
    ∫ ω, counterexample1Step k ω ∂counterexample1Measure = 0 := by
  have hmp := measurePreserving_eval_infinitePi counterexample1CoordLaw k
  have hmap := integral_map (measurable_pi_apply k).aemeasurable
    (f := counterexample1Val) Measurable.of_discrete.aestronglyMeasurable
    (μ := counterexample1Measure)
  rw [counterexample1Measure_def, hmp.map_eq] at hmap
  rw [← counterexample1Measure_def] at hmap
  refine hmap.symm.trans ?_
  rw [integral_fintype Integrable.of_finite]
  simp [Fin.sum_univ_three, measureReal_def, counterexample1CoordLaw_singleton_zero,
    counterexample1CoordLaw_singleton_one, counterexample1CoordLaw_singleton_two]

/-- The partial-sum process `counterexample1Walk` is a martingale with respect to
`counterexample1Filtration` and `counterexample1Measure`. -/
theorem martingale_counterexample1Walk :
    Martingale counterexample1Walk counterexample1Filtration counterexample1Measure :=
  martingale_partialSum_of_iIndepFun measurable_counterexample1Step iIndepFun_counterexample1Step
    integrable_counterexample1Step integral_counterexample1Step

/-- Every partial sum `counterexample1Walk n ω` takes an integer value. -/
theorem counterexample1Walk_eq_intCast (n : ℕ) (ω : ℕ → Fin 3) :
    ∃ z : ℤ, counterexample1Walk n ω = (z : ℝ) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    rcases ih with ⟨z, hz⟩
    rcases exists_intCast_counterexample1Val (ω n) with ⟨d, hd⟩
    refine ⟨z + d, ?_⟩
    rw [counterexample1Walk_succ, hz, counterexample1Step_def, hd, Int.cast_add]

private lemma counterexample1Step_le_one (k : ℕ) (ω : ℕ → Fin 3) :
    counterexample1Step k ω ≤ 1 :=
  counterexample1Val_le_one (ω k)

/-- On the crossing event `{T ≥ n, M_n > 0 ≥ M_{n-1}}` at time $n \ge 1$, the integer-valued
unit-step walk `counterexample1Walk n ω` is at most $1$ (in fact equal to $1$). -/
theorem counterexample1Walk_le_one_of_mem_crossingEvent {n : ℕ} (hn : 1 ≤ n) {ω : ℕ → Fin 3}
    (hω : ω ∈ crossingEvent counterexample1Walk (firstPositiveTimePos counterexample1Walk) 0 n) :
    counterexample1Walk n ω ≤ 1 := by
  rw [mem_crossingEvent] at hω
  rcases hω with ⟨-, -, hprev⟩
  have hsucc : counterexample1Walk n ω =
      counterexample1Walk (n - 1) ω + counterexample1Step (n - 1) ω := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, counterexample1Walk_succ]
  linarith [counterexample1Step_le_one (n - 1) ω]

/-- **Counter-example 1, Condition (ii) holds** (Section 5, line 277): `counterexample1Walk`
satisfies `HasBoundedOvershoot` with bound $B = 1$. -/
theorem hasBoundedOvershoot_counterexample1Walk :
    HasBoundedOvershoot counterexample1Measure counterexample1Walk 1 := by
  rw [hasBoundedOvershoot_iff]
  intro n hn
  let E := crossingEvent counterexample1Walk (firstPositiveTimePos counterexample1Walk) 0 n
  have hE_meas : MeasurableSet E := by
    have hadp : Adapted counterexample1Filtration counterexample1Walk := fun k ↦
      (martingale_counterexample1Walk.stronglyAdapted k).measurable
    have hT := isStoppingTime_firstPositiveTimePos hadp
    have h1 : MeasurableSet {ω | (n : WithTop ℕ) ≤ firstPositiveTimePos counterexample1Walk ω} :=
      counterexample1Filtration.le n _ (hT.measurableSet_ge n)
    have h2 : MeasurableSet {ω | 0 < counterexample1Walk n ω} :=
      counterexample1Filtration.le n _ (hadp n measurableSet_Ioi)
    have h3 : MeasurableSet {ω | counterexample1Walk (n - 1) ω ≤ 0} :=
      counterexample1Filtration.le (n - 1) _ (hadp (n - 1) measurableSet_Iic)
    change MeasurableSet (crossingEvent counterexample1Walk
      (firstPositiveTimePos counterexample1Walk) 0 n)
    rw [crossingEvent_def, Set.ofPred_and, Set.ofPred_and]
    exact h1.inter (h2.inter h3)
  have hle := setIntegral_mono_on (integrable_counterexample1Walk n).integrableOn
    (integrableOn_const (C := (1 : ℝ)))
    hE_meas (fun ω hω ↦ counterexample1Walk_le_one_of_mem_crossingEvent hn hω)
  simpa [setIntegral_const] using hle

private lemma prod_one_sub_inv_sq_tail (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    ((k : ℝ) / ((k : ℝ) + 1)) ≤
      ∏ j ∈ Finset.range n,
        (if k ≤ j then 1 - (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 1) := by
  have hmain : ∀ m : ℕ,
      ∏ j ∈ Finset.range (k + m),
        (if k ≤ j then 1 - (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 1) =
      ((k : ℝ) / ((k : ℝ) + 1)) * (((k + m + 1 : ℕ) : ℝ) / ((k + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      have h1 : ∏ j ∈ Finset.range k,
          (if k ≤ j then 1 - (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 1) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        exact ite_eq_right_iff.2 fun hkj ↦ absurd hkj (not_le.2 hj)
      rw [Nat.add_zero, h1]
      push_cast
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    | succ m ih =>
      have hpos : (if k ≤ k + m then 1 - (((k + m + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 1) =
          1 - (((k + m + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
        ite_eq_left_iff.2 fun h ↦ absurd (Nat.le_add_right k m) h
      rw [Nat.add_succ, Finset.prod_range_succ, ih, hpos]
      push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkm : (k : ℝ) + (m : ℝ) ≠ 0 := by
        have : 0 < k + m := by omega
        exact_mod_cast this.ne'
      have hkm1 : (k : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
      have hkm2 : (k : ℝ) + (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  rcases le_or_gt n k with hnk | hkn
  · have h1 : ∏ j ∈ Finset.range n,
        (if k ≤ j then 1 - (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      exact ite_eq_right_iff.2 fun hkj ↦ absurd hkj (not_le.2 (lt_of_lt_of_le hj hnk))
    rw [h1]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := Nat.exists_eq_add_of_le (le_of_lt hkn)
    rw [hmain m]
    have hge1 : 1 ≤ ((k + m + 1 : ℕ) : ℝ) / ((k + m : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by
        have : 0 < k + m := by omega
        exact_mod_cast this
      rw [le_div_iff₀ hpos]
      push_cast
      linarith
    exact le_mul_of_one_le_right (by positivity) hge1

private lemma counterexample1Measure_zero_tail_ge {k : ℕ} (hk : 1 ≤ k) :
    ENNReal.ofReal ((k : ℝ) / ((k : ℝ) + 1)) ≤
      counterexample1Measure {ω | ∀ j ≥ k, ω j = 0} := by
  let t : ℕ → Set (Fin 3) := fun j ↦ if k ≤ j then {0} else Set.univ
  have hset : {ω : ℕ → Fin 3 | ∀ j ≥ k, ω j = 0} = Set.univ.pi t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, t]
    refine forall_congr' fun j ↦ ?_
    by_cases hkj : k ≤ j <;> simp [hkj]
  have hfac (j : ℕ) : counterexample1CoordLaw j (t j) =
      ENNReal.ofReal (if k ≤ j then 1 - (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 1) := by
    by_cases hkj : k ≤ j
    · simp only [t, hkj, ↓reduceIte, counterexample1CoordLaw_singleton_zero]
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
        ← toReal_counterexample1Prob, ENNReal.ofReal_toReal (counterexample1Prob_ne_top j)]
    · simp [t, hkj]
  rw [hset, counterexample1Measure_def,
    Measure.infinitePi_pi_univ _ (fun _ ↦ MeasurableSet.of_discrete),
    ENNReal.tprod_eq_iInf_prod (fun j ↦ prob_le_one)]
  refine le_iInf fun s ↦ ?_
  have hsub : s ⊆ Finset.range (s.sup id + 1) := fun j hj ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have hanti : ∏ j ∈ Finset.range (s.sup id + 1), counterexample1CoordLaw j (t j) ≤
      ∏ j ∈ s, counterexample1CoordLaw j (t j) :=
    Finset.prod_anti_set_of_le_one (fun j ↦ prob_le_one) hsub
  refine le_trans ?_ hanti
  simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg]
  · exact ENNReal.ofReal_le_ofReal (prod_one_sub_inv_sq_tail k hk (s.sup id + 1))
  · intro j _
    split_ifs
    · have : (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
        rw [← toReal_counterexample1Prob]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (counterexample1Prob_le_one j)
      linarith
    · positivity

/-- Upper bound on the tail wobble probability in Counter-example 1: for $k \ge 1$ and
$\varepsilon > 0$,
$$P\left(\exists n \ge k,\; |M_n - M_k| > \varepsilon\right) \le \frac{1}{k + 1}.$$ -/
theorem counterexample1Measure_real_wobble_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    counterexample1Measure.real
        {ω | ∃ n ≥ k, ε < |counterexample1Walk n ω - counterexample1Walk k ω|} ≤
      1 / ((k : ℝ) + 1) := by
  let Z : Set (ℕ → Fin 3) := {ω | ∀ j ≥ k, ω j = 0}
  have hZ_meas : MeasurableSet Z := by
    have hset : Z = Set.univ.pi (fun j ↦ if k ≤ j then ({0} : Set (Fin 3)) else Set.univ) := by
      ext ω
      simp only [Z, Set.mem_ofPred_eq, Set.mem_univ_pi]
      refine forall_congr' fun j ↦ ?_
      by_cases hkj : k ≤ j <;> simp [hkj]
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete
  have hsub : {ω | ∃ n ≥ k, ε < |counterexample1Walk n ω - counterexample1Walk k ω|} ⊆ Zᶜ := by
    rintro ω ⟨n, hnk, hlt⟩ hZ
    have heq : ∀ m : ℕ, counterexample1Walk (k + m) ω = counterexample1Walk k ω := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_succ, counterexample1Walk_succ, ih,
          counterexample1Step_def, hZ (k + m) (Nat.le_add_right k m),
          counterexample1Val_zero, add_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnk
    rw [heq m, sub_self, abs_zero] at hlt
    linarith
  have hmono : counterexample1Measure.real
      {ω | ∃ n ≥ k, ε < |counterexample1Walk n ω - counterexample1Walk k ω|} ≤
      counterexample1Measure.real Zᶜ :=
    measureReal_mono hsub
  have hZc : counterexample1Measure.real Zᶜ = 1 - counterexample1Measure.real Z := by
    rw [measureReal_compl hZ_meas, probReal_univ]
  have hZ_ge : (k : ℝ) / ((k : ℝ) + 1) ≤ counterexample1Measure.real Z := by
    have h := ENNReal.toReal_mono (measure_ne_top counterexample1Measure Z)
      (counterexample1Measure_zero_tail_ge hk)
    rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at h
  have h1 : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- For every $\varepsilon > 0$, the wobble probability in Counter-example 1 converges to $0$ as
$k \to \infty$. -/
theorem tendsto_counterexample1_wobble_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ counterexample1Measure.real
      {ω | ∃ n ≥ k, ε < |counterexample1Walk n ω - counterexample1Walk k ω|})
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact counterexample1Measure_real_wobble_le hk hε

/-- **Counter-example 1, Condition (i) fails** (Section 5, line 277):
`¬ HasAsymptoticWobble counterexample1Measure counterexample1Walk`. -/
theorem not_hasAsymptoticWobble_counterexample1Walk :
    ¬ HasAsymptoticWobble counterexample1Measure counterexample1Walk := by
  rw [hasAsymptoticWobble_iff]
  intro h
  have h_zero : Tendsto (fun ε : ℝ ↦
      Filter.limsup (fun k : ℕ ↦ counterexample1Measure.real
        {ω | ∃ n ≥ k, ε < |counterexample1Walk n ω - counterexample1Walk k ω|}) atTop)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (tendsto_counterexample1_wobble_zero hε).limsup_eq.symm
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h_zero h
  norm_num at h01

/-- Quantitative survival bound $P(T = \infty) \ge 1 / 4$ in Counter-example 1 (line 277). -/
theorem one_fourth_le_counterexample1Measure_real_firstPositiveTimePos_eq_top :
    1 / 4 ≤ counterexample1Measure.real
      {ω | firstPositiveTimePos counterexample1Walk ω = ⊤} := by
  let f₁ : ℕ → Fin 3 := fun k ↦ if k = 0 then 2 else 0
  have hf₁_walk : ∀ n : ℕ, 1 ≤ n → counterexample1Walk n f₁ = -1 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction m with
    | zero =>
      simp [counterexample1Walk_def, counterexample1Step_def, f₁]
    | succ m ih =>
      rw [Nat.add_succ, counterexample1Walk_succ, ih (Nat.le_add_right 1 m)]
      simp [counterexample1Step_def, f₁]
  have hf₁_sub : ({f₁} : Set (ℕ → Fin 3)) ⊆
      {ω | firstPositiveTimePos counterexample1Walk ω = ⊤} := by
    rintro ω rfl
    exact eq_top_firstPositiveTimePos_of_forall_nonpos fun n hn ↦ by linarith [hf₁_walk n hn]
  have hf₁_meas : ENNReal.ofReal (1 / 4) ≤ counterexample1Measure {f₁} := by
    rw [counterexample1Measure_def, Measure.infinitePi_singleton]
    have h0 : counterexample1CoordLaw 0 {f₁ 0} = (2⁻¹ : ℝ≥0∞) := by
      simp [f₁, counterexample1CoordLaw_singleton_two, counterexample1Prob_def]
    have hsucc (k : ℕ) (hk : 1 ≤ k) :
        counterexample1CoordLaw k {f₁ k} =
          ENNReal.ofReal (1 - (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have hk0 : k ≠ 0 := by omega
      simp only [f₁, hk0, ↓reduceIte, counterexample1CoordLaw_singleton_zero]
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
        ← toReal_counterexample1Prob, ENNReal.ofReal_toReal (counterexample1Prob_ne_top k)]
    rw [ENNReal.tprod_eq_iInf_prod (fun j ↦ prob_le_one)]
    refine le_iInf fun s ↦ ?_
    let m := s.sup id
    have hsub : s ⊆ Finset.range (m + 1) := fun j hj ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    have hanti : ∏ j ∈ Finset.range (m + 1), counterexample1CoordLaw j {f₁ j} ≤
        ∏ j ∈ s, counterexample1CoordLaw j {f₁ j} :=
      Finset.prod_anti_set_of_le_one (fun _ ↦ prob_le_one) hsub
    have hsplit : ∏ j ∈ Finset.range (m + 1), counterexample1CoordLaw j {f₁ j} =
        counterexample1CoordLaw 0 {f₁ 0} *
          ∏ j ∈ Finset.range (m + 1),
            (if 1 ≤ j then ENNReal.ofReal (1 - (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) else 1) := by
      rw [Finset.prod_range_succ' _ m, Finset.prod_range_succ' _ m]
      have hnot1 : ¬(1 ≤ 0) := by decide
      simp only [hnot1, ↓reduceIte, mul_one]
      rw [mul_comm (counterexample1CoordLaw 0 {f₁ 0})]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h1j : 1 ≤ j + 1 := Nat.succ_pos j
      simp only [hsucc (j + 1) h1j, h1j, ↓reduceIte]
    rw [hsplit, h0] at hanti
    refine le_trans ?_ hanti
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hfac (j : ℕ) :
        (if 1 ≤ j then ENNReal.ofReal (1 - (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) else (1 : ℝ≥0∞)) =
          ENNReal.ofReal (if 1 ≤ j then 1 - (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 1) := by
      split_ifs <;> simp
    simp_rw [hfac]
    rw [h2, ← ENNReal.ofReal_prod_of_nonneg, ← ENNReal.ofReal_mul (by norm_num)]
    · refine ENNReal.ofReal_le_ofReal ?_
      have htail := prod_one_sub_inv_sq_tail 1 le_rfl (m + 1)
      have h12 : ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) = 1 / 2 := by norm_num
      rw [h12] at htail
      linarith
    · intro j _
      split_ifs
      · have : (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
          rw [← toReal_counterexample1Prob]
          exact ENNReal.toReal_mono ENNReal.one_ne_top (counterexample1Prob_le_one j)
        linarith
      · positivity
  have hle := ENNReal.toReal_mono (measure_ne_top counterexample1Measure _)
    (le_trans hf₁_meas (measure_mono hf₁_sub))
  rwa [ENNReal.toReal_ofReal (by norm_num), ← measureReal_def] at hle

/-- **Counter-example 1, $P(T = \infty) > 0$** (Section 5, line 277):
`0 < counterexample1Measure.real {ω | firstPositiveTimePos counterexample1Walk ω = ⊤}`. -/
theorem counterexample1Measure_real_firstPositiveTimePos_eq_top_pos :
    0 < counterexample1Measure.real
      {ω | firstPositiveTimePos counterexample1Walk ω = ⊤} :=
  lt_of_lt_of_le (by norm_num)
    one_fourth_le_counterexample1Measure_real_firstPositiveTimePos_eq_top

/-- **Counter-example 1 Summary Theorem** (Section 5, lines 269–277): the independent mean-zero
increments `counterexample1Step` with $P(X_j = 0) = 1 - j^{-2}$ and $P(|X_j| = 1) = j^{-2}$
generate a martingale `counterexample1Walk` for which Condition (i) fails, Condition (ii) holds
with $B = 1$, and $P(T = \infty) > 0$. -/
theorem counterexample1_summary :
    iIndepFun counterexample1Step counterexample1Measure ∧
    (∀ k : ℕ, ∫ ω, counterexample1Step k ω ∂counterexample1Measure = 0) ∧
    (∀ j : ℕ, 1 ≤ j →
      counterexample1Measure.real {ω | counterexample1Step (j - 1) ω = 0} =
        1 - ((j : ℝ) ^ 2)⁻¹) ∧
    (∀ j : ℕ, 1 ≤ j →
      counterexample1Measure.real {ω | |counterexample1Step (j - 1) ω| = 1} =
        ((j : ℝ) ^ 2)⁻¹) ∧
    Martingale counterexample1Walk counterexample1Filtration counterexample1Measure ∧
    ¬ HasAsymptoticWobble counterexample1Measure counterexample1Walk ∧
    HasBoundedOvershoot counterexample1Measure counterexample1Walk 1 ∧
    0 < counterexample1Measure.real
      {ω | firstPositiveTimePos counterexample1Walk ω = ⊤} :=
  ⟨iIndepFun_counterexample1Step,
    integral_counterexample1Step,
    fun _ hj ↦ counterexample1Measure_real_step_eq_zero_of_one_le hj,
    fun _ hj ↦ counterexample1Measure_real_abs_step_eq_one_of_one_le hj,
    martingale_counterexample1Walk,
    not_hasAsymptoticWobble_counterexample1Walk,
    hasBoundedOvershoot_counterexample1Walk,
    counterexample1Measure_real_firstPositiveTimePos_eq_top_pos⟩

/-! ### 3. Counter-example 2 (Section 5, lines 281–283) -/

/-- Step positive-jump probability $2^{-(k+1)}$ in `ℝ≥0∞` for the $(k + 1)$-th increment $X_{k+1}$
of Counter-example 2 (line 282). -/
noncomputable def counterexample2Prob (k : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ (k + 1))⁻¹

theorem counterexample2Prob_def (k : ℕ) :
    counterexample2Prob k = ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ := by
  rfl

private lemma counterexample2Prob_le_one (k : ℕ) : counterexample2Prob k ≤ 1 := by
  rw [counterexample2Prob_def]
  have h1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (k + 1) :=
    one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact ENNReal.inv_le_one.2 h1

private lemma counterexample2Prob_ne_top (k : ℕ) : counterexample2Prob k ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (counterexample2Prob_le_one k)

private lemma toReal_counterexample2Prob (k : ℕ) :
    (counterexample2Prob k).toReal = ((2 : ℝ) ^ (k + 1))⁻¹ := by
  rw [counterexample2Prob_def, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- Coordinate Bernoulli probability measure on `Bool` for the $(k + 1)$-th increment of
Counter-example 2: `true` (jump $(2^{k+1} - 1)/(k + 1)$) has probability $2^{-(k+1)}$ and `false`
(step $-1/(k + 1)$) has probability $1 - 2^{-(k+1)}$. -/
noncomputable def counterexample2CoordLaw (k : ℕ) : Measure Bool :=
  counterexample2Prob k • Measure.dirac true +
    (1 - counterexample2Prob k) • Measure.dirac false

theorem counterexample2CoordLaw_def (k : ℕ) :
    counterexample2CoordLaw k =
      counterexample2Prob k • Measure.dirac true +
        (1 - counterexample2Prob k) • Measure.dirac false := by
  rfl

instance (k : ℕ) : IsProbabilityMeasure (counterexample2CoordLaw k) := by
  constructor
  simp only [counterexample2CoordLaw_def, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact add_tsub_cancel_of_le (counterexample2Prob_le_one k)

/-- Infinite product probability measure on `ℕ → Bool` for Counter-example 2 (Section 5,
lines 281–282). -/
noncomputable def counterexample2Measure : Measure (ℕ → Bool) :=
  Measure.infinitePi counterexample2CoordLaw

theorem counterexample2Measure_def :
    counterexample2Measure = Measure.infinitePi counterexample2CoordLaw := by
  rfl

instance : IsProbabilityMeasure counterexample2Measure := by
  dsimp [counterexample2Measure]
  infer_instance

/-- Increment value map `Bool → ℝ` at step `k : ℕ` ($j = k + 1$) sending `true` to
$(2^{k+1} - 1)/(k + 1)$ and `false` to $-1/(k + 1)$ (line 282). -/
noncomputable def counterexample2Val (k : ℕ) (b : Bool) : ℝ :=
  if b then ((2 : ℝ) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ)
  else -1 / ((k + 1 : ℕ) : ℝ)

theorem counterexample2Val_def (k : ℕ) (b : Bool) :
    counterexample2Val k b =
      if b then ((2 : ℝ) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ)
      else -1 / ((k + 1 : ℕ) : ℝ) := by
  rfl

@[simp]
theorem counterexample2Val_true (k : ℕ) :
    counterexample2Val k true = ((2 : ℝ) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ) := by
  rfl

@[simp]
theorem counterexample2Val_false (k : ℕ) :
    counterexample2Val k false = -1 / ((k + 1 : ℕ) : ℝ) := by
  rfl

/-- The $(k + 1)$-th increment random variable $X_{k+1}$ on `ℕ → Bool` of Counter-example 2
(lines 281–282). -/
noncomputable def counterexample2Step (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  counterexample2Val k (ω k)

theorem counterexample2Step_def (k : ℕ) (ω : ℕ → Bool) :
    counterexample2Step k ω = counterexample2Val k (ω k) := by
  rfl

/-- Each increment `counterexample2Step k` is measurable. -/
theorem measurable_counterexample2Step (k : ℕ) : Measurable (counterexample2Step k) :=
  Measurable.of_discrete.comp (measurable_pi_apply k)

/-- Natural filtration generated by the increments `counterexample2Step`. -/
noncomputable def counterexample2Filtration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  seqNaturalFiltration counterexample2Step measurable_counterexample2Step

theorem counterexample2Filtration_def :
    counterexample2Filtration =
      seqNaturalFiltration counterexample2Step measurable_counterexample2Step := by
  rfl

/-- Partial-sum process $M_n = \sum_{j=1}^n X_j = \sum_{k < n} \text{counterexample2Step } k$
of Counter-example 2 (line 282). -/
noncomputable def counterexample2Walk (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range n, counterexample2Step k ω

theorem counterexample2Walk_def (n : ℕ) (ω : ℕ → Bool) :
    counterexample2Walk n ω = ∑ k ∈ Finset.range n, counterexample2Step k ω := by
  rfl

@[simp]
theorem counterexample2Walk_zero (ω : ℕ → Bool) :
    counterexample2Walk 0 ω = 0 := by
  simp [counterexample2Walk_def]

theorem counterexample2Walk_succ (n : ℕ) (ω : ℕ → Bool) :
    counterexample2Walk (n + 1) ω = counterexample2Walk n ω + counterexample2Step n ω :=
  Finset.sum_range_succ _ n

/-- The increments `counterexample2Step` are mutually independent under `counterexample2Measure`. -/
theorem iIndepFun_counterexample2Step :
    iIndepFun counterexample2Step counterexample2Measure :=
  iIndepFun_infinitePi (P := counterexample2CoordLaw) (X := counterexample2Val)
    (fun _ ↦ Measurable.of_discrete)

private lemma counterexample2CoordLaw_singleton_true (k : ℕ) :
    counterexample2CoordLaw k {true} = counterexample2Prob k := by
  simp [counterexample2CoordLaw_def]

private lemma counterexample2CoordLaw_singleton_false (k : ℕ) :
    counterexample2CoordLaw k {false} = 1 - counterexample2Prob k := by
  simp [counterexample2CoordLaw_def]

private lemma one_le_counterexample2Val_true (k : ℕ) :
    1 ≤ counterexample2Val k true := by
  rw [counterexample2Val_true]
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hpos, one_mul]
  have hnat : k + 1 + 1 ≤ 2 ^ (k + 1) := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
  have hreal : ((k + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnat
  linarith

private lemma counterexample2Val_false_neg (k : ℕ) :
    counterexample2Val k false < 0 := by
  rw [counterexample2Val_false]
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) hpos

/-- Exact law $P(X_{k+1} = (2^{k+1} - 1)/(k + 1)) = 2^{-(k+1)}$ in Counter-example 2 (line 282). -/
theorem counterexample2Measure_real_step_eq_pos (k : ℕ) :
    counterexample2Measure.real
        {ω | counterexample2Step k ω = ((2 : ℝ) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ)} =
      ((2 : ℝ) ^ (k + 1))⁻¹ := by
  have hne : counterexample2Val k false ≠ counterexample2Val k true :=
    ne_of_lt (lt_of_lt_of_le (counterexample2Val_false_neg k)
      (by linarith [one_le_counterexample2Val_true k]))
  have hset : {ω : ℕ → Bool | counterexample2Step k ω =
      ((2 : ℝ) ^ (k + 1) - 1) / ((k + 1 : ℕ) : ℝ)} =
      Function.eval k ⁻¹' ({true} : Set Bool) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval, counterexample2Step_def,
      ← counterexample2Val_true k]
    cases ω k
    · simpa using hne
    · simp
  have hmp := measurePreserving_eval_infinitePi counterexample2CoordLaw k
  rw [measureReal_def, hset, counterexample2Measure_def,
    hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    counterexample2CoordLaw_singleton_true, toReal_counterexample2Prob]

/-- 1-indexed form of $P(X_j = (2^j - 1)/j) = 2^{-j}$ for $j \ge 1$ in Counter-example 2
(line 282). -/
theorem counterexample2Measure_real_step_eq_pos_of_one_le {j : ℕ} (hj : 1 ≤ j) :
    counterexample2Measure.real
        {ω | counterexample2Step (j - 1) ω = ((2 : ℝ) ^ j - 1) / (j : ℝ)} =
      ((2 : ℝ) ^ j)⁻¹ := by
  have h := counterexample2Measure_real_step_eq_pos (j - 1)
  rwa [Nat.sub_add_cancel hj] at h

/-- Exact law $P(X_{k+1} = -1/(k + 1)) = 1 - 2^{-(k+1)}$ in Counter-example 2 (line 282). -/
theorem counterexample2Measure_real_step_eq_neg (k : ℕ) :
    counterexample2Measure.real
        {ω | counterexample2Step k ω = -1 / ((k + 1 : ℕ) : ℝ)} =
      1 - ((2 : ℝ) ^ (k + 1))⁻¹ := by
  have hne : counterexample2Val k true ≠ counterexample2Val k false :=
    ne_of_gt (lt_of_lt_of_le (counterexample2Val_false_neg k)
      (by linarith [one_le_counterexample2Val_true k]))
  have hset : {ω : ℕ → Bool | counterexample2Step k ω = -1 / ((k + 1 : ℕ) : ℝ)} =
      Function.eval k ⁻¹' ({false} : Set Bool) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval, counterexample2Step_def,
      ← counterexample2Val_false k]
    cases ω k
    · simp
    · simpa using hne
  have hmp := measurePreserving_eval_infinitePi counterexample2CoordLaw k
  rw [measureReal_def, hset, counterexample2Measure_def,
    hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
    counterexample2CoordLaw_singleton_false,
    ENNReal.toReal_sub_of_le (counterexample2Prob_le_one k) ENNReal.one_ne_top,
    ENNReal.toReal_one, toReal_counterexample2Prob]

/-- 1-indexed form of $P(X_j = -1/j) = 1 - 2^{-j}$ for $j \ge 1$ in Counter-example 2
(line 282). -/
theorem counterexample2Measure_real_step_eq_neg_of_one_le {j : ℕ} (hj : 1 ≤ j) :
    counterexample2Measure.real
        {ω | counterexample2Step (j - 1) ω = -1 / (j : ℝ)} =
      1 - ((2 : ℝ) ^ j)⁻¹ := by
  have h := counterexample2Measure_real_step_eq_neg (j - 1)
  rwa [Nat.sub_add_cancel hj] at h

private lemma integrable_counterexample2Step (k : ℕ) :
    Integrable (counterexample2Step k) counterexample2Measure := by
  refine Integrable.of_bound (measurable_counterexample2Step k).aestronglyMeasurable
    (|counterexample2Val k true| + |counterexample2Val k false|) ?_
  filter_upwards with ω
  rw [counterexample2Step_def, Real.norm_eq_abs]
  cases ω k <;> linarith [abs_nonneg (counterexample2Val k true),
    abs_nonneg (counterexample2Val k false)]

private lemma integrable_counterexample2Walk (n : ℕ) :
    Integrable (counterexample2Walk n) counterexample2Measure := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ k ih =>
    have hfun : counterexample2Walk (k + 1) =
        fun ω ↦ counterexample2Walk k ω + counterexample2Step k ω := by
      ext ω; exact counterexample2Walk_succ k ω
    rw [hfun]
    exact ih.add (integrable_counterexample2Step k)

/-- Each increment `counterexample2Step k` has mean zero (line 282). -/
theorem integral_counterexample2Step (k : ℕ) :
    ∫ ω, counterexample2Step k ω ∂counterexample2Measure = 0 := by
  have hmp := measurePreserving_eval_infinitePi counterexample2CoordLaw k
  have hmap := integral_map (measurable_pi_apply k).aemeasurable
    (f := counterexample2Val k) Measurable.of_discrete.aestronglyMeasurable
    (μ := counterexample2Measure)
  rw [counterexample2Measure_def, hmp.map_eq] at hmap
  rw [← counterexample2Measure_def] at hmap
  refine hmap.symm.trans ?_
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, measureReal_def, counterexample2CoordLaw_singleton_true,
    counterexample2CoordLaw_singleton_false, toReal_counterexample2Prob,
    ENNReal.toReal_sub_of_le (counterexample2Prob_le_one k) ENNReal.one_ne_top,
    ENNReal.toReal_one, counterexample2Val_true, counterexample2Val_false, smul_eq_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The partial-sum process `counterexample2Walk` is a martingale with respect to
`counterexample2Filtration` and `counterexample2Measure`. -/
theorem martingale_counterexample2Walk :
    Martingale counterexample2Walk counterexample2Filtration counterexample2Measure :=
  martingale_partialSum_of_iIndepFun measurable_counterexample2Step iIndepFun_counterexample2Step
    integrable_counterexample2Step integral_counterexample2Step

/-- For every $k \in \mathbb{N}$ and $\varepsilon < 1 / 2$, every trajectory
$\omega \in \mathbb{N} \to \text{Bool}$ experiences a post-$k$ excursion
$|M_n(\omega) - M_k(\omega)| > \varepsilon$ for some $n \ge k$. -/
theorem setOf_exists_ge_lt_abs_counterexample2Walk_sub_eq_univ (k : ℕ) {ε : ℝ}
    (hε : ε < 1 / 2) :
    {ω | ∃ n ≥ k, ε < |counterexample2Walk n ω - counterexample2Walk k ω|} = Set.univ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases hex : ∃ j ∈ Finset.Ico k (2 * k + 1), ω j = true
  · rcases hex with ⟨j, hj, htrue⟩
    rw [Finset.mem_Ico] at hj
    have hstep : 1 ≤ counterexample2Walk (j + 1) ω - counterexample2Walk j ω := by
      rw [counterexample2Walk_succ, add_sub_cancel_left, counterexample2Step_def, htrue]
      exact one_le_counterexample2Val_true j
    have htri : counterexample2Walk (j + 1) ω - counterexample2Walk j ω ≤
        |counterexample2Walk (j + 1) ω - counterexample2Walk k ω| +
          |counterexample2Walk j ω - counterexample2Walk k ω| := by
      have hid : counterexample2Walk (j + 1) ω - counterexample2Walk j ω =
          (counterexample2Walk (j + 1) ω - counterexample2Walk k ω) -
            (counterexample2Walk j ω - counterexample2Walk k ω) := by ring
      rw [hid]
      exact le_trans (le_abs_self _) (abs_sub _ _)
    by_cases h1 : ε < |counterexample2Walk (j + 1) ω - counterexample2Walk k ω|
    · exact ⟨j + 1, by omega, h1⟩
    · refine ⟨j, hj.1, ?_⟩
      linarith
  · push Not at hex
    refine ⟨2 * k + 1, by omega, ?_⟩
    have hdiff : counterexample2Walk (2 * k + 1) ω - counterexample2Walk k ω =
        -∑ j ∈ Finset.Ico k (2 * k + 1), (1 / ((j + 1 : ℕ) : ℝ)) := by
      have hIco : counterexample2Walk (2 * k + 1) ω - counterexample2Walk k ω =
          ∑ j ∈ Finset.Ico k (2 * k + 1), counterexample2Step j ω := by
        rw [counterexample2Walk_def, counterexample2Walk_def,
          ← Finset.sum_Ico_eq_sub _ (by omega)]
      rw [hIco, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hfalse : ω j = false := Bool.eq_false_iff.2 (hex j hj)
      rw [counterexample2Step_def, hfalse, counterexample2Val_false]
      ring
    have hsum_ge : 1 / 2 ≤ ∑ j ∈ Finset.Ico k (2 * k + 1), (1 / ((j + 1 : ℕ) : ℝ)) := by
      have hle : ∑ _j ∈ Finset.Ico k (2 * k + 1), (1 / (2 * ((k + 1 : ℕ) : ℝ))) ≤
          ∑ j ∈ Finset.Ico k (2 * k + 1), (1 / ((j + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hjle : ((j + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
          have : j + 1 ≤ 2 * (k + 1) := by omega
          exact_mod_cast this
        exact one_div_le_one_div_of_le hjpos hjle
      have hcard : ∑ _j ∈ Finset.Ico k (2 * k + 1), (1 / (2 * ((k + 1 : ℕ) : ℝ))) = 1 / 2 := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * k + 1 - k = k + 1 by omega, nsmul_eq_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      linarith
    rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]
    linarith

/-- **Counter-example 2, Condition (i) holds** (Section 5, line 282):
`HasAsymptoticWobble counterexample2Measure counterexample2Walk`. -/
theorem hasAsymptoticWobble_counterexample2Walk :
    HasAsymptoticWobble counterexample2Measure counterexample2Walk := by
  rw [hasAsymptoticWobble_iff]
  refine tendsto_const_nhds.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.2 ⟨Set.Iio (1 / 2), isOpen_Iio, by norm_num, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with ε hε
  have heq : (fun k : ℕ ↦ counterexample2Measure.real
      {ω | ∃ n ≥ k, ε < |counterexample2Walk n ω - counterexample2Walk k ω|}) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext k
    rw [setOf_exists_ge_lt_abs_counterexample2Walk_sub_eq_univ k hε.2, probReal_univ]
  rw [heq, limsup_const]

private lemma nat_mul_pred_add_two_le_two_pow {n : ℕ} (hn : 1 ≤ n) :
    n * (n - 1) + 2 ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => decide
  | succ r ih =>
    rcases r with _ | _ | k
    · decide
    · decide
    · have ih' := ih (Nat.le_add_right 1 (k + 2))
      have h1 : 1 + (k + 2) - 1 = k + 2 := by omega
      have h2 : 1 + (k + 2 + 1) - 1 = k + 3 := by omega
      rw [h1] at ih'
      rw [h2]
      have hpow : 2 ^ (1 + (k + 2 + 1)) = 2 * 2 ^ (1 + (k + 2)) := by ring
      nlinarith

private lemma nat_mul_pred_add_one_le_two_pow (n : ℕ) :
    n * (n - 1) + 1 ≤ 2 ^ n := by
  rcases eq_or_ne n 0 with rfl | hne
  · decide
  · exact le_trans (by omega) (nat_mul_pred_add_two_le_two_pow (Nat.pos_of_ne_zero hne))

private lemma counterexample2_overshoot_lower_bound_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ((2 : ℝ) ^ n - 1) / (n : ℝ) - ((n : ℝ) - 1) := by
  have hnat := nat_mul_pred_add_two_le_two_pow hn
  have hreal : (n : ℝ) * ((n : ℝ) - 1) + 2 ≤ (2 : ℝ) ^ n := by
    have hcast : ((n * (n - 1) + 2 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat] at hcast
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [sub_pos, lt_div_iff₀ hnpos]
  rw [mul_comm (n : ℝ)] at hreal
  linarith

private lemma counterexample2Walk_nonpos_of_forall_false {m : ℕ} {ω : ℕ → Bool}
    (h : ∀ k < m, ω k = false) :
    counterexample2Walk m ω ≤ 0 := by
  rw [counterexample2Walk_def]
  refine Finset.sum_nonpos fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [counterexample2Step_def, h k hk]
  exact le_of_lt (counterexample2Val_false_neg k)

private lemma counterexample2Walk_lower_bound_of_first_true {n : ℕ} (hn : 1 ≤ n) {ω : ℕ → Bool}
    (hfalse : ∀ k < n - 1, ω k = false) (htrue : ω (n - 1) = true) :
    ((2 : ℝ) ^ n - 1) / (n : ℝ) - ((n : ℝ) - 1) ≤ counterexample2Walk n ω := by
  have hsplit : counterexample2Walk n ω =
      counterexample2Walk (n - 1) ω + counterexample2Step (n - 1) ω := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, counterexample2Walk_succ]
  have hstep : counterexample2Step (n - 1) ω = ((2 : ℝ) ^ n - 1) / (n : ℝ) := by
    rw [counterexample2Step_def, htrue, counterexample2Val_true, Nat.sub_add_cancel hn]
  have hprev : -((n : ℝ) - 1) ≤ counterexample2Walk (n - 1) ω := by
    rw [counterexample2Walk_def]
    have hle : ∑ _k ∈ Finset.range (n - 1), (-1 : ℝ) ≤
        ∑ k ∈ Finset.range (n - 1), counterexample2Step k ω := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [counterexample2Step_def, hfalse k hk, counterexample2Val_false]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hdiv : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
      have hneg : -1 / ((k + 1 : ℕ) : ℝ) = -(1 / ((k + 1 : ℕ) : ℝ)) := neg_div _ _
      linarith
    simpa [Finset.sum_const, Nat.cast_sub hn] using hle
  linarith

private lemma forall_false_of_counterexample2Walk_nonpos :
    ∀ (m : ℕ) {ω : ℕ → Bool},
      (∀ j : ℕ, 1 ≤ j → j ≤ m → counterexample2Walk j ω ≤ 0) →
      ∀ k < m, ω k = false
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | r + 1, ω, hle, k, hk => by
    have ihr := forall_false_of_counterexample2Walk_nonpos r (ω := ω)
      (fun j hj1 hjr ↦ hle j hj1 (Nat.le_succ_of_le hjr))
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact ihr k hlt
    · by_contra htrue
      have htrue' : ω k = true := Bool.eq_true_of_not_eq_false htrue
      have hpos := lt_of_lt_of_le (counterexample2_overshoot_lower_bound_pos (Nat.succ_pos k))
        (counterexample2Walk_lower_bound_of_first_true (Nat.succ_pos k)
          (by simpa using ihr) (by simpa using htrue'))
      linarith [hle (k + 1) (Nat.succ_pos k) le_rfl]

/-- For every $n \ge 1$, the crossing event of `counterexample2Walk` at time $n$ is exactly the
event that the first $n - 1$ steps are `false` and the $n$-th step is `true`. -/
theorem crossingEvent_counterexample2Walk_eq {n : ℕ} (hn : 1 ≤ n) :
    crossingEvent counterexample2Walk (firstPositiveTimePos counterexample2Walk) 0 n =
      {ω | (∀ k < n - 1, ω k = false) ∧ ω (n - 1) = true} := by
  ext ω
  rw [mem_crossingEvent, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hT, hpos, -⟩
    rw [firstPositiveTimePos_apply] at hT
    have hnonpos : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 → counterexample2Walk j ω ≤ 0 := by
      intro j hj1 hjn
      have hlt : (j : WithTop ℕ) < hittingAfter counterexample2Walk (Set.Ioi 0) 1 ω := by
        refine lt_of_lt_of_le ?_ hT
        exact mod_cast Nat.lt_of_le_of_lt hjn (Nat.sub_lt hn Nat.one_pos)
      have hnot := notMem_of_lt_hittingAfter hlt hj1
      simpa using hnot
    have hfalse := forall_false_of_counterexample2Walk_nonpos (n - 1) hnonpos
    refine ⟨hfalse, ?_⟩
    by_contra hnot_true
    have hfalse_last : ω (n - 1) = false := Bool.eq_false_iff.2 hnot_true
    have hall : ∀ k < n, ω k = false := by
      intro k hk
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | rfl
      · exact hfalse k hlt
      · exact hfalse_last
    linarith [counterexample2Walk_nonpos_of_forall_false hall]
  · rintro ⟨hfalse, htrue⟩
    have hnonpos : ∀ j : ℕ, 1 ≤ j → j < n → counterexample2Walk j ω ≤ 0 := by
      intro j _ hjn
      exact counterexample2Walk_nonpos_of_forall_false fun k hk ↦
        hfalse k (lt_of_lt_of_le hk (Nat.le_sub_one_of_lt hjn))
    refine ⟨?_, ?_, ?_⟩
    · rw [firstPositiveTimePos_apply]
      by_contra hlt
      push Not at hlt
      have hne : hittingAfter counterexample2Walk (Set.Ioi 0) 1 ω ≠ ⊤ :=
        ne_top_of_lt hlt
      have hmem : 0 < counterexample2Walk
          (hittingAfter counterexample2Walk (Set.Ioi 0) 1 ω).untopA ω :=
        hittingAfter_mem_set_of_ne_top hne
      have h1 : 1 ≤ (hittingAfter counterexample2Walk (Set.Ioi 0) 1 ω).untopA :=
        (WithTop.le_untopA_iff hne).2 (le_hittingAfter ω)
      have hlt' : (hittingAfter counterexample2Walk (Set.Ioi 0) 1 ω).untopA < n :=
        (WithTop.untopA_lt_iff hne).2 hlt
      linarith [hnonpos _ h1 hlt']
    · exact lt_of_lt_of_le (counterexample2_overshoot_lower_bound_pos hn)
        (counterexample2Walk_lower_bound_of_first_true hn hfalse htrue)
    · exact counterexample2Walk_nonpos_of_forall_false hfalse

private lemma crossingEvent_counterexample2Walk_eq_pi {n : ℕ} (hn : 1 ≤ n) :
    crossingEvent counterexample2Walk (firstPositiveTimePos counterexample2Walk) 0 n =
      Set.pi (Finset.range n) (fun k ↦ if k = n - 1 then {true} else {false}) := by
  rw [crossingEvent_counterexample2Walk_eq hn]
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨hfalse, htrue⟩ k hk
    rcases eq_or_ne k (n - 1) with rfl | hne
    · simp [htrue]
    · simp [hne, hfalse k (lt_of_le_of_ne (Nat.le_sub_one_of_lt hk) hne)]
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hk' := h k (lt_of_lt_of_le hk (Nat.sub_le n 1))
      simpa [ne_of_lt hk] using hk'
    · have hn' := h (n - 1) (Nat.sub_lt hn Nat.one_pos)
      simpa using hn'

private lemma counterexample2Measure_real_crossingEvent_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < counterexample2Measure.real
      (crossingEvent counterexample2Walk (firstPositiveTimePos counterexample2Walk) 0 n) := by
  let t : ℕ → Set Bool := fun k ↦ if k = n - 1 then {true} else {false}
  rw [measureReal_def, crossingEvent_counterexample2Walk_eq_pi hn, counterexample2Measure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine ENNReal.toReal_pos (Finset.prod_ne_zero_iff.2 fun k _ ↦ ?_)
    (ENNReal.prod_ne_top fun k _ ↦ measure_ne_top _ _)
  by_cases hkn : k = n - 1
  · simp only [hkn, ↓reduceIte, counterexample2CoordLaw_singleton_true, counterexample2Prob_def,
      ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.pow_ne_top (by norm_num)
  · simp only [hkn, ↓reduceIte, counterexample2CoordLaw_singleton_false, counterexample2Prob_def,
      ne_eq, tsub_eq_zero_iff_le, not_le]
    have hgt : (1 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ (k + 1) := by
      have : 1 < 2 ^ (k + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero k)
      exact_mod_cast this
    exact ENNReal.inv_lt_one.2 hgt

/-- **Counter-example 2, Condition (ii) fails** (Section 5, line 282): there does not exist any
$B \in \mathbb{R}$ satisfying `HasBoundedOvershoot counterexample2Measure counterexample2Walk B`. -/
theorem not_exists_hasBoundedOvershoot_counterexample2Walk :
    ¬ ∃ B : ℝ, HasBoundedOvershoot counterexample2Measure counterexample2Walk B := by
  rintro ⟨B, hB⟩
  rw [hasBoundedOvershoot_iff] at hB
  let m : ℕ := Nat.ceil (max B 0) + 6
  have hm1 : 1 ≤ m := by omega
  let n : ℕ := m + 2
  have hn1 : 1 ≤ n := by omega
  let E := crossingEvent counterexample2Walk (firstPositiveTimePos counterexample2Walk) 0 n
  have hE_eq : E = {ω | (∀ k < n - 1, ω k = false) ∧ ω (n - 1) = true} :=
    crossingEvent_counterexample2Walk_eq hn1
  have hE_meas : MeasurableSet E := by
    change MeasurableSet (crossingEvent counterexample2Walk
      (firstPositiveTimePos counterexample2Walk) 0 n)
    rw [crossingEvent_counterexample2Walk_eq_pi hn1]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
  let c : ℝ := ((2 : ℝ) ^ n - 1) / (n : ℝ) - ((n : ℝ) - 1)
  have hc_le : ∀ ω ∈ E, c ≤ counterexample2Walk n ω := by
    intro ω hω
    rw [hE_eq] at hω
    exact counterexample2Walk_lower_bound_of_first_true hn1 hω.1 hω.2
  have hint_ge : c * counterexample2Measure.real E ≤
      ∫ ω in E, counterexample2Walk n ω ∂counterexample2Measure := by
    have h := setIntegral_mono_on (integrableOn_const (C := c))
      (integrable_counterexample2Walk n).integrableOn hE_meas hc_le
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h
  have hint_le : ∫ ω in E, counterexample2Walk n ω ∂counterexample2Measure ≤
      B * counterexample2Measure.real E := hB n hn1
  have hE_pos : 0 < counterexample2Measure.real E :=
    counterexample2Measure_real_crossingEvent_pos hn1
  have hcB : c ≤ B := le_of_mul_le_mul_right (le_trans hint_ge hint_le) hE_pos
  have hnat := nat_mul_pred_add_one_le_two_pow m
  have hreal : (m : ℝ) * ((m : ℝ) - 1) + 1 ≤ (2 : ℝ) ^ m := by
    have hcast : ((m * (m - 1) + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one, Nat.cast_pow,
      Nat.cast_ofNat] at hcast
  have hpow : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ m := by
    dsimp [n]
    rw [pow_add]
    ring
  have hm_ge : (6 : ℝ) ≤ (m : ℝ) := by
    have : 6 ≤ m := by omega
    exact_mod_cast this
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hne : (n : ℝ) = (m : ℝ) + 2 := by
    dsimp [n]
    push_cast
    rfl
  have hquad : ((m : ℝ) + 2) * (2 * (m : ℝ) - 3) ≤ (2 : ℝ) ^ n - 1 := by
    nlinarith
  have hdiv : 2 * (m : ℝ) - 3 ≤ ((2 : ℝ) ^ n - 1) / (n : ℝ) := by
    rw [le_div_iff₀ hnpos, hne]
    linarith
  have hc_ge : (m : ℝ) - 4 ≤ c := by
    dsimp [c]
    linarith
  have hB_lt : B < (m : ℝ) - 4 := by
    have hceil : B ≤ (Nat.ceil (max B 0) : ℝ) :=
      le_trans (le_max_left B 0) (Nat.le_ceil _)
    have hm_cast : (m : ℝ) = (Nat.ceil (max B 0) : ℝ) + 6 := by
      dsimp [m]
      push_cast
      rfl
    linarith
  linarith

private lemma prod_one_sub_two_pow_inv_ge (N : ℕ) :
    (1 / 4 : ℝ) + ((2 : ℝ) ^ (N + 1))⁻¹ ≤
      ∏ k ∈ Finset.range N, (1 - ((2 : ℝ) ^ (k + 1))⁻¹) := by
  induction N with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ]
    rcases m with _ | k
    · norm_num
    · have hfac_nonneg : 0 ≤ 1 - ((2 : ℝ) ^ (k + 1 + 1))⁻¹ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 1) :=
          one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have h2 : ((2 : ℝ) ^ (k + 1 + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith
      have hmul := mul_le_mul_of_nonneg_right ih hfac_nonneg
      refine le_trans ?_ hmul
      have h2k : ((2 : ℝ) ^ (k + 1 + 1 + 1))⁻¹ = (1 / 2) * ((2 : ℝ) ^ (k + 1 + 1))⁻¹ := by
        rw [pow_succ, mul_inv]
        ring
      have hsq : (((2 : ℝ) ^ (k + 1 + 1))⁻¹) ^ 2 ≤
          (1 / 4) * ((2 : ℝ) ^ (k + 1 + 1))⁻¹ := by
        have hle : ((2 : ℝ) ^ (k + 1 + 1))⁻¹ ≤ 1 / 4 := by
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 1) := by
            have : 4 ≤ 2 ^ (k + 2) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast this
          rw [one_div]
          exact inv_anti₀ (by norm_num) h4
        have hpos : 0 ≤ ((2 : ℝ) ^ (k + 1 + 1))⁻¹ := by positivity
        nlinarith
      nlinarith

/-- Quantitative survival bound $P(T = \infty) \ge 1 / 4$ in Counter-example 2 (line 282). -/
theorem one_fourth_le_counterexample2Measure_real_firstPositiveTimePos_eq_top :
    1 / 4 ≤ counterexample2Measure.real
      {ω | firstPositiveTimePos counterexample2Walk ω = ⊤} := by
  let f₂ : ℕ → Bool := fun _ ↦ false
  have hf₂_walk : ∀ n : ℕ, 1 ≤ n → counterexample2Walk n f₂ ≤ 0 := fun n _ ↦
    counterexample2Walk_nonpos_of_forall_false fun _ _ ↦ rfl
  have hf₂_sub : ({f₂} : Set (ℕ → Bool)) ⊆
      {ω | firstPositiveTimePos counterexample2Walk ω = ⊤} := by
    rintro ω rfl
    exact eq_top_firstPositiveTimePos_of_forall_nonpos hf₂_walk
  have hf₂_meas : ENNReal.ofReal (1 / 4) ≤ counterexample2Measure {f₂} := by
    rw [counterexample2Measure_def, Measure.infinitePi_singleton]
    have hfac (k : ℕ) :
        counterexample2CoordLaw k {f₂ k} =
          ENNReal.ofReal (1 - ((2 : ℝ) ^ (k + 1))⁻¹) := by
      simp only [f₂, counterexample2CoordLaw_singleton_false]
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
        ← toReal_counterexample2Prob, ENNReal.ofReal_toReal (counterexample2Prob_ne_top k)]
    rw [ENNReal.tprod_eq_iInf_prod (fun j ↦ prob_le_one)]
    refine le_iInf fun s ↦ ?_
    let N := s.sup id + 1
    have hsub : s ⊆ Finset.range N := fun j hj ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    refine le_trans ?_ (Finset.prod_anti_set_of_le_one (fun _ ↦ prob_le_one) hsub)
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg]
    · refine ENNReal.ofReal_le_ofReal ?_
      have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (N + 1))⁻¹ := by positivity
      linarith [prod_one_sub_two_pow_inv_ge N]
    · intro k _
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have h2 : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
  have hle := ENNReal.toReal_mono (measure_ne_top counterexample2Measure _)
    (le_trans hf₂_meas (measure_mono hf₂_sub))
  rwa [ENNReal.toReal_ofReal (by norm_num), ← measureReal_def] at hle

/-- **Counter-example 2, $P(T = \infty) > 0$** (Section 5, line 282):
`0 < counterexample2Measure.real {ω | firstPositiveTimePos counterexample2Walk ω = ⊤}`. -/
theorem counterexample2Measure_real_firstPositiveTimePos_eq_top_pos :
    0 < counterexample2Measure.real
      {ω | firstPositiveTimePos counterexample2Walk ω = ⊤} :=
  lt_of_lt_of_le (by norm_num)
    one_fourth_le_counterexample2Measure_real_firstPositiveTimePos_eq_top

/-- **Counter-example 2 Summary Theorem** (Section 5, lines 281–283): the independent mean-zero
increments `counterexample2Step` with $P(X_j = (2^j - 1)/j) = 2^{-j}$ and
$P(X_j = -1/j) = 1 - 2^{-j}$ generate a martingale `counterexample2Walk` for which Condition (ii)
fails, Condition (i) holds, and $P(T = \infty) > 0$. -/
theorem counterexample2_summary :
    iIndepFun counterexample2Step counterexample2Measure ∧
    (∀ k : ℕ, ∫ ω, counterexample2Step k ω ∂counterexample2Measure = 0) ∧
    (∀ j : ℕ, 1 ≤ j →
      counterexample2Measure.real
          {ω | counterexample2Step (j - 1) ω = ((2 : ℝ) ^ j - 1) / (j : ℝ)} =
        ((2 : ℝ) ^ j)⁻¹) ∧
    (∀ j : ℕ, 1 ≤ j →
      counterexample2Measure.real
          {ω | counterexample2Step (j - 1) ω = -1 / (j : ℝ)} =
        1 - ((2 : ℝ) ^ j)⁻¹) ∧
    Martingale counterexample2Walk counterexample2Filtration counterexample2Measure ∧
    ¬ (∃ B : ℝ, HasBoundedOvershoot counterexample2Measure counterexample2Walk B) ∧
    HasAsymptoticWobble counterexample2Measure counterexample2Walk ∧
    0 < counterexample2Measure.real
      {ω | firstPositiveTimePos counterexample2Walk ω = ⊤} :=
  ⟨iIndepFun_counterexample2Step,
    integral_counterexample2Step,
    fun _ hj ↦ counterexample2Measure_real_step_eq_pos_of_one_le hj,
    fun _ hj ↦ counterexample2Measure_real_step_eq_neg_of_one_le hj,
    martingale_counterexample2Walk,
    not_exists_hasBoundedOvershoot_counterexample2Walk,
    hasAsymptoticWobble_counterexample2Walk,
    counterexample2Measure_real_firstPositiveTimePos_eq_top_pos⟩

end Papers.arxiv_2601_17175
