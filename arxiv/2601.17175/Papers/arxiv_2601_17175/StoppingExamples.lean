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
public import Papers.arxiv_2601_17175.StoppingCounterexamples
public import Papers.arxiv_2601_17175.StoppingFiniteness

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2601_17175.StoppedExpectation

/-!
# Section 4 Examples and Theorem 4.1 Counterexample

This module formalizes the remaining Section 4 examples and the single-level $\limsup$
counterexample to Theorem 4.1 of Michael J. Klass and Victor H. de la Peña,
*"Beyond Wald's Equation and the Optional Sampling Theorem"* (`arXiv:2601.17175 (v2)`,
`arXiv.tex`, lines 193–202 and 251–261), under standard Lean
axioms:

1. **Counterexample to Single-Level $\limsup M_n = \infty$ a.s. in Theorem 4.1 (line 201)**:
   `th41CounterMeasure`, `th41CounterFiltration`, `th41CounterStep`, `th41CounterWalk` — a
   mean-zero martingale satisfying `HasAsymptoticWobble` and `HasBoundedOvershootAt _ _ 0 2`
   (and `HasBoundedOvershoot _ _ 2`), yet bounded above by `2` on an event of probability
   $\ge 1/8$, refuting `∀ᵐ ω, ∀ C, ∃ᶠ n, C < M n ω` and `∀ᵐ ω, limsup (M n ω : EReal) = ⊤`.
2. **Example 3 (lines 251–255)**: `example3Prob`, `example3Val`, `example3CoordLaw`,
   `example3Measure`, `example3Step`, `example3Walk`, `example3Filtration` — independent
   mean-zero two-valued increments with $P(X_n > 0) \to 1 / 2$ where Condition (i) holds and
   Condition (ii) fails, yet $X_n > 0$ i.o. a.s., $P(T_0 < \infty) = 1$, and $0 < E M_{T_0} <
   \infty$.
3. **Example 4 (lines 257–260)**: `example4Prob`, `example4Val`, `example4CoordLaw`,
   `example4Measure`, `example4Step`, `example4Walk`, `example4Filtration`, `firstBelowTime` —
   independent mean-zero two-point increments taking values $1$ and $-n^2$, with $X_n = 1$
   eventually a.s., $M_n \to \infty$ a.s., $\liminf M_n = -\infty$ failing a.s., and
   $P(T'_r = \infty) \ge 3 / 20 > 0$ for every $r < 0$.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_17175

/-! ### 0. Private Helpers -/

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
  have hce := condExp_indep_eq (hX_meas k).comap_le (ℱ.le k) hcomap
    (indep_comap_seqNaturalFiltration hX_meas hX_indep k)
  rw [hX_mean k] at hce
  exact hce

private lemma prod_one_sub_two_pow_inv_ge (N : ℕ) :
    (1 / 4 : ℝ) + ((2 : ℝ) ^ (N + 1))⁻¹ ≤
      ∏ k ∈ Finset.range N, (1 - ((2 : ℝ) ^ (k + 1))⁻¹) := by
  induction N with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ]
    rcases m with _ | k
    · norm_num
    · have hfac_nn : 0 ≤ 1 - ((2 : ℝ) ^ (k + 1 + 1))⁻¹ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 1) := one_le_pow₀ (by norm_num)
        linarith [inv_le_one_of_one_le₀ h1]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hfac_nn)
      have h2k : ((2 : ℝ) ^ (k + 1 + 1 + 1))⁻¹ = (1 / 2) * ((2 : ℝ) ^ (k + 1 + 1))⁻¹ := by
        rw [pow_succ, mul_inv]; ring
      have hle4 : ((2 : ℝ) ^ (k + 1 + 1))⁻¹ ≤ 1 / 4 := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 1) := by
          have : 4 ≤ 2 ^ (k + 2) :=
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        rw [one_div]; exact inv_anti₀ (by norm_num) h4
      have hpos : 0 ≤ ((2 : ℝ) ^ (k + 1 + 1))⁻¹ := by positivity
      nlinarith

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (m : ℕ) :
    1 - ∑ j ∈ Finset.range m, a j ≤ ∏ j ∈ Finset.range m, (1 - a j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ j ∈ Finset.range m, a j := Finset.sum_nonneg fun j _ ↦ ha0 j
    have ha_m0 : 0 ≤ a m := ha0 m
    have ha_m1 : 0 ≤ 1 - a m := sub_nonneg.mpr (ha1 m)
    have hmul := mul_le_mul_of_nonneg_right ih ha_m1
    nlinarith

private lemma prod_le_pow_card {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a s)).2
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1) hc

private lemma eq_top_hittingAfter_of_forall_notMem {Ω : Type*} {M : ℕ → Ω → ℝ} {s : Set ℝ}
    {ω : Ω} (h : ∀ n : ℕ, 1 ≤ n → M n ω ∉ s) :
    hittingAfter M s 1 ω = ⊤ := by
  by_contra hne
  exact h _ ((WithTop.le_untopA_iff hne).2 (le_hittingAfter ω))
    (hittingAfter_mem_set_of_ne_top hne)

private lemma sum_telescope_inv_add (a : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + a) - 1 / ((j : ℝ) + (a + 1))) =
      1 / a - 1 / ((m : ℝ) + a) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma hasAsymptoticWobble_of_unit_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (hstep : ∀ k ω, 1 ≤ |M (k + 1) ω - M k ω|) :
    HasAsymptoticWobble μ M := by
  rw [hasAsymptoticWobble_iff]
  refine tendsto_const_nhds.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.2 ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with ε hε
  have heq : (fun k : ℕ ↦ μ.real {ω | ∃ n ≥ k, ε < |M n ω - M k ω|}) = fun _ ↦ (1 : ℝ) := by
    ext k
    have huniv : {ω | ∃ n ≥ k, ε < |M n ω - M k ω|} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨k + 1, Nat.le_succ k, lt_of_lt_of_le hε.2 (hstep k ω)⟩
    rw [huniv, probReal_univ]
  rw [heq, limsup_const]

private lemma isProbabilityMeasure_bool_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 0 ≤ 1 - p) :
    IsProbabilityMeasure (ENNReal.ofReal p • Measure.dirac true +
      ENNReal.ofReal (1 - p) • Measure.dirac false) := by
  constructor
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 hp1, add_sub_cancel, ENNReal.ofReal_one]

private lemma integral_bool_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 0 ≤ 1 - p) (f : Bool → ℝ) :
    ∫ b, f b ∂(ENNReal.ofReal p • Measure.dirac true +
      ENNReal.ofReal (1 - p) • Measure.dirac false) = p * f true + (1 - p) * f false := by
  have := isProbabilityMeasure_bool_bernoulli hp0 hp1
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, measureReal_def, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem,
    Set.indicator_of_notMem, Set.mem_singleton_iff, Bool.true_eq_false, Bool.false_eq_true,
    not_false_eq_true, Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hp1]

private lemma integrable_bool_coord {μ : Measure (ℕ → Bool)} [IsFiniteMeasure μ]
    (k : ℕ) (f : Bool → ℝ) : Integrable (fun ω : ℕ → Bool ↦ f (ω k)) μ := by
  refine Integrable.of_bound
    (Measurable.of_discrete.comp (measurable_pi_apply k)).aestronglyMeasurable
    (|f true| + |f false|) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; cases ω k <;> linarith [abs_nonneg (f true), abs_nonneg (f false)]

private lemma integral_eval_infinitePi_bool (P : ℕ → Measure Bool)
    [∀ k, IsProbabilityMeasure (P k)] (k : ℕ) (f : Bool → ℝ) :
    ∫ ω, f (ω k) ∂(Measure.infinitePi P) = ∫ b, f b ∂(P k) := by
  have hmp := measurePreserving_eval_infinitePi P k
  have hmap := integral_map (measurable_pi_apply k).aemeasurable (f := f)
    Measurable.of_discrete.aestronglyMeasurable (μ := Measure.infinitePi P)
  rw [hmp.map_eq] at hmap; exact hmap.symm

/-! ### 1. Counterexample to Single-Level $\limsup M_n = \infty$ a.s. in Theorem 4.1 -/

/-- Coordinate laws on `Bool` for the Theorem 4.1 single-level $\limsup$ counterexample:
coordinate `0` is a fair coin, and coordinate `k + 1` follows `counterexample2CoordLaw k`. -/
noncomputable def th41CounterCoordLaw : ℕ → Measure Bool
  | 0 => (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  | k + 1 => counterexample2CoordLaw k

theorem th41CounterCoordLaw_zero :
    th41CounterCoordLaw 0 =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by rfl

theorem th41CounterCoordLaw_succ (k : ℕ) :
    th41CounterCoordLaw (k + 1) = counterexample2CoordLaw k := by rfl

instance (k : ℕ) : IsProbabilityMeasure (th41CounterCoordLaw k) := by
  cases k with
  | zero =>
    constructor
    simp only [th41CounterCoordLaw_zero, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two
  | succ k => rw [th41CounterCoordLaw_succ]; infer_instance

/-- Infinite product probability measure on `ℕ → Bool` for the Theorem 4.1 counterexample. -/
noncomputable def th41CounterMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi th41CounterCoordLaw

theorem th41CounterMeasure_def :
    th41CounterMeasure = Measure.infinitePi th41CounterCoordLaw := by rfl

instance : IsProbabilityMeasure th41CounterMeasure := by
  dsimp [th41CounterMeasure]; infer_instance

/-- Coordinate natural filtration on `ℕ → Bool` for `th41CounterWalk`. -/
def th41CounterFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  seqNaturalFiltration (fun k (ω : ℕ → Bool) ↦ ω k) fun k ↦ measurable_pi_apply k

theorem th41CounterFiltration_def :
    th41CounterFiltration =
      seqNaturalFiltration (fun k (ω : ℕ → Bool) ↦ ω k) fun k ↦ measurable_pi_apply k := by rfl

/-- Martingale increments of `th41CounterWalk`: step `0` is `±2` according to `ω 0`, and step
`k + 1` is `(±1) * counterexample2Val k (ω (k + 1))` with sign determined by `ω 0`. -/
noncomputable def th41CounterStep : ℕ → (ℕ → Bool) → ℝ
  | 0, ω => if ω 0 then 2 else -2
  | k + 1, ω => (if ω 0 then (1 : ℝ) else -1) * counterexample2Val k (ω (k + 1))

theorem th41CounterStep_zero (ω : ℕ → Bool) :
    th41CounterStep 0 ω = if ω 0 then 2 else -2 := by rfl

theorem th41CounterStep_succ (k : ℕ) (ω : ℕ → Bool) :
    th41CounterStep (k + 1) ω =
      (if ω 0 then (1 : ℝ) else -1) * counterexample2Val k (ω (k + 1)) := by rfl

/-- Partial-sum martingale $M_n(\omega) = \sum_{k < n} \mathrm{th41CounterStep}\, k\, \omega$
refuting the single-level $\limsup M_n = \infty$ a.s. conclusion of Theorem 4.1 (line 201). -/
noncomputable def th41CounterWalk (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range n, th41CounterStep k ω

theorem th41CounterWalk_def (n : ℕ) (ω : ℕ → Bool) :
    th41CounterWalk n ω = ∑ k ∈ Finset.range n, th41CounterStep k ω := by rfl

@[simp]
theorem th41CounterWalk_zero (ω : ℕ → Bool) : th41CounterWalk 0 ω = 0 := by
  simp [th41CounterWalk_def]

theorem th41CounterWalk_succ (n : ℕ) (ω : ℕ → Bool) :
    th41CounterWalk (n + 1) ω = th41CounterWalk n ω + th41CounterStep n ω := by
  exact Finset.sum_range_succ _ n

private lemma stronglyMeasurable_th41CounterStep (k : ℕ) :
    StronglyMeasurable[th41CounterFiltration (k + 1)] (th41CounterStep k) := by
  have hcoord (j : ℕ) {m : ℕ} (hjm : j < m) :
      Measurable[th41CounterFiltration m] (fun ω : ℕ → Bool ↦ ω j) := by
    refine (Measurable.of_comap_le le_rfl).mono ?_ le_rfl
    rw [th41CounterFiltration_def, seqNaturalFiltration_apply]
    exact le_iSup₂_of_le j hjm le_rfl
  cases k with
  | zero =>
    have hf : Measurable (fun b : Bool ↦ if b then (2 : ℝ) else -2) := Measurable.of_discrete
    exact (hf.comp (hcoord 0 Nat.zero_lt_one)).stronglyMeasurable
  | succ k =>
    have hf1 : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) := Measurable.of_discrete
    have hf2 : Measurable (counterexample2Val k) := Measurable.of_discrete
    exact (hf1.comp (hcoord 0 (Nat.zero_lt_succ _))).stronglyMeasurable.mul
      (hf2.comp (hcoord (k + 1) (Nat.lt_succ_self _))).stronglyMeasurable

private lemma integrable_th41CounterStep (k : ℕ) :
    Integrable (th41CounterStep k) th41CounterMeasure := by
  have hsm : AEStronglyMeasurable (th41CounterStep k) th41CounterMeasure :=
    ((stronglyMeasurable_th41CounterStep k).mono
      (th41CounterFiltration.le (k + 1))).aestronglyMeasurable
  cases k with
  | zero =>
    refine Integrable.of_bound hsm 2 (Eventually.of_forall fun ω ↦ ?_)
    rw [th41CounterStep_zero, Real.norm_eq_abs]; cases ω 0 <;> norm_num
  | succ k =>
    refine Integrable.of_bound hsm
      (|counterexample2Val k true| + |counterexample2Val k false|)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [th41CounterStep_succ, Real.norm_eq_abs, abs_mul]
    have hs : |if ω 0 then (1 : ℝ) else -1| = 1 := by cases ω 0 <;> norm_num
    rw [hs, one_mul]
    cases ω (k + 1) <;>
      linarith [abs_nonneg (counterexample2Val k true), abs_nonneg (counterexample2Val k false)]

private lemma integral_counterexample2Val_coordLaw (k : ℕ) :
    ∫ b, counterexample2Val k b ∂(counterexample2CoordLaw k) = 0 := by
  have h1 : counterexample2Prob k ≤ 1 := by
    rw [counterexample2Prob_def]
    exact ENNReal.inv_le_one.2 (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have htoR : (counterexample2Prob k).toReal = ((2 : ℝ) ^ (k + 1))⁻¹ := by
    rw [counterexample2Prob_def, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, measureReal_def, counterexample2CoordLaw_def, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem,
    Set.indicator_of_notMem, Set.mem_singleton_iff, Bool.true_eq_false, Bool.false_eq_true,
    not_false_eq_true, Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
    ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top, ENNReal.toReal_one, htoR,
    counterexample2Val_true, counterexample2Val_false]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  field_simp; ring

/-- `th41CounterWalk` is a mean-zero martingale with respect to `th41CounterFiltration` and
`th41CounterMeasure`. -/
theorem martingale_th41CounterWalk :
    Martingale th41CounterWalk th41CounterFiltration th41CounterMeasure := by
  have hadp : StronglyAdapted th41CounterFiltration th41CounterWalk := fun n ↦ by
    induction n with
    | zero =>
      have h0 : th41CounterWalk 0 = fun _ ↦ (0 : ℝ) := funext th41CounterWalk_zero
      rw [h0]; exact stronglyMeasurable_const
    | succ n ih =>
      have hfn : th41CounterWalk (n + 1) = fun ω ↦ th41CounterWalk n ω + th41CounterStep n ω :=
        funext (th41CounterWalk_succ n)
      rw [hfn]
      exact (ih.mono (th41CounterFiltration.mono (Nat.le_succ n))).add
        (stronglyMeasurable_th41CounterStep n)
  have hint : ∀ n, Integrable (th41CounterWalk n) th41CounterMeasure := fun n ↦ by
    induction n with
    | zero =>
      have h0 : th41CounterWalk 0 = 0 := funext th41CounterWalk_zero
      rw [h0]; exact integrable_zero _ _ _
    | succ n ih =>
      have hfn : th41CounterWalk (n + 1) = fun ω ↦ th41CounterWalk n ω + th41CounterStep n ω :=
        funext (th41CounterWalk_succ n)
      rw [hfn]; exact ih.add (integrable_th41CounterStep n)
  have hind : iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k) th41CounterMeasure :=
    iIndepFun_infinitePi (P := th41CounterCoordLaw) (X :=
      fun _ (b : Bool) ↦ b) fun _ ↦ measurable_id
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
  have hsub : th41CounterWalk (k + 1) - th41CounterWalk k = th41CounterStep k := by
    ext ω; simp [th41CounterWalk_succ]
  rw [hsub]
  cases k with
  | zero =>
    have hf : Measurable (fun b : Bool ↦ if b then (2 : ℝ) else -2) := Measurable.of_discrete
    have hcomap : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω 0) inferInstance]
        (th41CounterStep 0) := (hf.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce := condExp_indep_eq (measurable_pi_apply 0).comap_le (th41CounterFiltration.le 0)
      hcomap (indep_comap_seqNaturalFiltration (fun j ↦ measurable_pi_apply j) hind 0)
    have hint0 : ∫ ω, th41CounterStep 0 ω ∂th41CounterMeasure = 0 := by
      simp_rw [th41CounterStep_zero]
      rw [th41CounterMeasure_def, integral_eval_infinitePi_bool th41CounterCoordLaw 0
        (fun b ↦ if b then (2 : ℝ) else -2), integral_fintype Integrable.of_finite]
      simp [measureReal_def, th41CounterCoordLaw_zero]
    rwa [hint0] at hce
  | succ k =>
    let s : (ℕ → Bool) → ℝ := fun ω ↦ if ω 0 then (1 : ℝ) else -1
    let Y : (ℕ → Bool) → ℝ := fun ω ↦ counterexample2Val k (ω (k + 1))
    have hsm_s : StronglyMeasurable[th41CounterFiltration (k + 1)] s := by
      have h0 : Measurable[th41CounterFiltration (k + 1)] (fun ω : ℕ → Bool ↦ ω 0) := by
        refine (Measurable.of_comap_le le_rfl).mono ?_ le_rfl
        rw [th41CounterFiltration_def, seqNaturalFiltration_apply]
        exact le_iSup₂_of_le 0 (Nat.succ_pos k) le_rfl
      have hf : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) := Measurable.of_discrete
      exact (hf.comp h0).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_left hsm_s
      (integrable_th41CounterStep (k + 1)) (integrable_bool_coord (k + 1) (counterexample2Val k))
    have hfY : Measurable (counterexample2Val k) := Measurable.of_discrete
    have hcomap_Y :
        StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω (k + 1)) inferInstance] Y :=
      (hfY.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce_Y := condExp_indep_eq (measurable_pi_apply (k + 1)).comap_le
      (th41CounterFiltration.le (k + 1)) hcomap_Y
      (indep_comap_seqNaturalFiltration (fun j ↦ measurable_pi_apply j) hind (k + 1))
    have hint_Y0 : ∫ ω, Y ω ∂th41CounterMeasure = 0 := by
      rw [th41CounterMeasure_def, integral_eval_infinitePi_bool th41CounterCoordLaw (k + 1)
        (counterexample2Val k), th41CounterCoordLaw_succ]
      exact integral_counterexample2Val_coordLaw k
    rw [hint_Y0] at hce_Y
    filter_upwards [hpull, hce_Y] with ω hp hy
    change th41CounterMeasure[s * Y | th41CounterFiltration (k + 1)] ω = 0
    rw [hp, Pi.mul_apply, hy, mul_zero]

/-- `th41CounterWalk` satisfies Condition (i) of Theorem 4.1 (`HasAsymptoticWobble`). -/
theorem hasAsymptoticWobble_th41CounterWalk :
    HasAsymptoticWobble th41CounterMeasure th41CounterWalk := by
  rw [hasAsymptoticWobble_iff]
  refine tendsto_const_nhds.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.2 ⟨Set.Iio (1 / 2), isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with ε hε
  have hev : ∀ᶠ k : ℕ in atTop,
      th41CounterMeasure.real
        {ω | ∃ n ≥ k, ε < |th41CounterWalk n ω - th41CounterWalk k ω|} = 1 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have huniv :
        {ω : ℕ → Bool | ∃ n ≥ k, ε < |th41CounterWalk n ω - th41CounterWalk k ω|} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      let ω' : ℕ → Bool := fun j ↦ ω (j + 1)
      have hce2 := Set.ext_iff.mp
        (setOf_exists_ge_lt_abs_counterexample2Walk_sub_eq_univ (k - 1) hε.2) ω'
      obtain ⟨m, hmk, hlt⟩ := hce2.mpr trivial
      refine ⟨m + 1, by omega, ?_⟩
      have hdiff : th41CounterWalk (m + 1) ω - th41CounterWalk k ω =
          (if ω 0 then (1 : ℝ) else -1) *
            (counterexample2Walk m ω' - counterexample2Walk (k - 1) ω') := by
        have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        have h1 : th41CounterWalk (m + 1) ω - th41CounterWalk k ω =
            ∑ i ∈ Finset.Ico k (m + 1), th41CounterStep i ω := by
          rw [th41CounterWalk_def, th41CounterWalk_def, ← Finset.sum_Ico_eq_sub _ (by omega)]
        have h2 : counterexample2Walk m ω' - counterexample2Walk (k - 1) ω' =
            ∑ j ∈ Finset.Ico (k - 1) m, counterexample2Val j (ω (j + 1)) := by
          rw [counterexample2Walk_def, counterexample2Walk_def, ← Finset.sum_Ico_eq_sub _ hmk]
          exact Finset.sum_congr rfl fun j _ ↦ counterexample2Step_def j ω'
        rw [h1, h2, Finset.mul_sum]
        conv_lhs => rw [hk_eq]
        rw [← Finset.sum_Ico_add' (fun i ↦ th41CounterStep i ω) (k - 1) m 1]
        exact Finset.sum_congr rfl fun j _ ↦ th41CounterStep_succ j ω
      have hs : |if ω 0 then (1 : ℝ) else -1| = 1 := by cases ω 0 <;> norm_num
      rwa [hdiff, abs_mul, hs, one_mul]
    rw [huniv, probReal_univ]
  exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq.symm

/-- `th41CounterWalk` satisfies Condition (ii) of Theorem 4.1 at level `r = 0` with `B = 2`. -/
theorem hasBoundedOvershootAt_th41CounterWalk :
    HasBoundedOvershootAt th41CounterMeasure th41CounterWalk 0 2 := by
  rw [hasBoundedOvershootAt_iff]
  intro n hn
  have hmeas := measurableSet_setOf_firstExceedTime_eq_coe
    martingale_th41CounterWalk.stronglyAdapted.adapted 0 n
  have hle_on : ∀ ω ∈ {ω | firstExceedTime th41CounterWalk 0 ω = (n : WithTop ℕ)},
      th41CounterWalk n ω ≤ 0 + 2 := by
    intro ω hω
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [th41CounterWalk_succ, th41CounterWalk_zero, zero_add, th41CounterStep_zero]
      cases ω 0 <;> norm_num
    · have h1_lt : ((1 : ℕ) : WithTop ℕ) < hittingAfter th41CounterWalk (Set.Ioi 0) 1 ω := by
        rw [← firstExceedTime_apply, hω]; exact WithTop.coe_lt_coe.mpr hgt
      have h1_le : th41CounterWalk 1 ω ≤ 0 := by simpa using notMem_of_lt_hittingAfter h1_lt le_rfl
      have hω0 : ω 0 = false := by
        by_contra h
        rw [th41CounterWalk_succ, th41CounterWalk_zero, zero_add, th41CounterStep_zero,
          Bool.eq_true_of_not_eq_false h] at h1_le
        norm_num at h1_le
      have hprev : th41CounterWalk (n - 1) ω ≤ 0 :=
        (mem_crossingEvent.mp
          ((firstExceedTime_eq_coe_iff_mem_crossingEvent_of_two_le hgt).mp hω)).2.2
      have hstep : th41CounterStep (n - 1) ω ≤ 1 := by
        have hnm : n - 1 = (n - 2) + 1 := by omega
        rw [hnm, th41CounterStep_succ, hω0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ω (n - 2 + 1)
        · rw [counterexample2Val_false]
          have h1 : (1 : ℝ) ≤ ((n - 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n - 2)
          have hdiv : 1 / ((n - 2 + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
          have hneg : -1 * (-1 / ((n - 2 + 1 : ℕ) : ℝ)) = 1 / ((n - 2 + 1 : ℕ) : ℝ) := by ring
          linarith
        · rw [counterexample2Val_true]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 2 + 1) := one_le_pow₀ (by norm_num)
          have hpos : 0 ≤ ((2 : ℝ) ^ (n - 2 + 1) - 1) / ((n - 2 + 1 : ℕ) : ℝ) :=
            div_nonneg (by linarith) (by positivity)
          linarith
      have hsucc : th41CounterWalk n ω = th41CounterWalk (n - 1) ω + th41CounterStep (n - 1) ω := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, th41CounterWalk_succ]
      linarith
  have h := setIntegral_mono_on (martingale_th41CounterWalk.integrable n).integrableOn
    (integrableOn_const (C := (0 + 2 : ℝ))) hmeas hle_on
  simpa [setIntegral_const, smul_eq_mul, mul_comm] using h

/-- Level-`0` crossing-event form of `hasBoundedOvershootAt_th41CounterWalk`. -/
theorem hasBoundedOvershoot_th41CounterWalk :
    HasBoundedOvershoot th41CounterMeasure th41CounterWalk 2 :=
  (hasBoundedOvershootAt_zero_iff_hasBoundedOvershoot
    (Eventually.of_forall fun _ ↦ by simp)).mp hasBoundedOvershootAt_th41CounterWalk

/-- On an event of probability at least `1 / 8`, `th41CounterWalk` stays bounded above by `2`
for all `n : ℕ`. -/
theorem one_eighth_le_th41CounterMeasure_real_forall_le_two :
    1 / 8 ≤ th41CounterMeasure.real {ω | ∀ n : ℕ, th41CounterWalk n ω ≤ 2} := by
  let f : ℕ → Bool := fun k ↦ if k = 0 then true else false
  have hf_le : ∀ n : ℕ, th41CounterWalk n f ≤ 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [th41CounterWalk_succ]
      cases n with
      | zero => simp [th41CounterStep_zero, f]
      | succ k =>
        rw [th41CounterStep_succ]
        have hf0 : f 0 = true := rfl; have hfk : f (k + 1) = false := rfl
        rw [hf0, hfk]; simp only [↓reduceIte, one_mul, counterexample2Val_false]
        linarith [div_nonpos_of_nonpos_of_nonneg (a := (-1 : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
          (by norm_num) (by positivity)]
  have hf_sub : ({f} : Set (ℕ → Bool)) ⊆ {ω | ∀ n : ℕ, th41CounterWalk n ω ≤ 2} := by
    rintro ω rfl; exact hf_le
  have h1le (k : ℕ) : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hf_meas : ENNReal.ofReal (1 / 8) ≤ th41CounterMeasure {f} := by
    rw [th41CounterMeasure_def, Measure.infinitePi_singleton,
      ENNReal.tprod_eq_iInf_prod (fun _ ↦ prob_le_one)]
    refine le_iInf fun s ↦ ?_
    let N := s.sup id + 1
    refine le_trans ?_ (Finset.prod_anti_set_of_le_one (fun _ ↦ prob_le_one)
      (fun j hj ↦ Finset.mem_range.2 (by have : j ≤ s.sup id := Finset.le_sup (f := id) hj; omega)
        : s ⊆ Finset.range (N + 1)))
    dsimp only; rw [Finset.prod_range_succ']
    have h0 : th41CounterCoordLaw 0 {f 0} = ENNReal.ofReal (1 / 2) := by
      simp [f, th41CounterCoordLaw_zero, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]
    have hsucc (k : ℕ) :
        th41CounterCoordLaw (k + 1) {f (k + 1)} = ENNReal.ofReal (1 - ((2 : ℝ) ^ (k + 1))⁻¹) := by
      have hfk : f (k + 1) = false := rfl
      have hle1 : counterexample2Prob k ≤ 1 := by
        rw [counterexample2Prob_def]; exact ENNReal.inv_le_one.2 (one_le_pow₀ (by norm_num))
      have htoR : (counterexample2Prob k).toReal = ((2 : ℝ) ^ (k + 1))⁻¹ := by
        rw [counterexample2Prob_def, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
      simp only [th41CounterCoordLaw_succ, hfk, counterexample2CoordLaw_def, add_apply, smul_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem,
        Set.indicator_of_notMem, Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true,
        Pi.one_apply, smul_eq_mul, mul_one, mul_zero, zero_add]
      rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ← htoR,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle1)]
    simp_rw [hsucc, h0]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ by linarith [h1le k]),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ ↦ by linarith [h1le k])]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (N + 1))⁻¹ := by positivity
    linarith [prod_one_sub_two_pow_inv_ge N]
  have hle := ENNReal.toReal_mono (measure_ne_top th41CounterMeasure _)
    (le_trans hf_meas (measure_mono hf_sub))
  rwa [ENNReal.toReal_ofReal (by norm_num), ← measureReal_def] at hle

/-- **Refutation of Single-Level $\limsup M_n = \infty$ a.s. in Theorem 4.1** (line 201). -/
theorem not_ae_forall_frequently_gt_th41CounterWalk :
    ¬ (∀ᵐ ω ∂th41CounterMeasure, ∀ C : ℝ, ∃ᶠ n in atTop, C < th41CounterWalk n ω) := by
  intro hae
  have hzero : th41CounterMeasure {ω | ∀ n : ℕ, th41CounterWalk n ω ≤ 2} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae)
    intro ω hle hfreq
    obtain ⟨n, _, hgt⟩ := (Filter.frequently_atTop.mp (hfreq 2)) 0; linarith [hle n]
  have hge := one_eighth_le_th41CounterMeasure_real_forall_le_two
  rw [measureReal_def, hzero, ENNReal.toReal_zero] at hge; norm_num at hge

/-- `EReal` `Filter.limsup` refutation form of `not_ae_forall_frequently_gt_th41CounterWalk`. -/
theorem not_ae_limsup_ereal_eq_top_th41CounterWalk :
    ¬ (∀ᵐ ω ∂th41CounterMeasure,
      Filter.limsup (fun n : ℕ ↦ (th41CounterWalk n ω : EReal)) atTop = ⊤) := by
  intro hae
  have hzero : th41CounterMeasure {ω | ∀ n : ℕ, th41CounterWalk n ω ≤ 2} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae)
    intro ω hle htop
    have hbd : Filter.limsup (fun n : ℕ ↦ (th41CounterWalk n ω : EReal)) atTop ≤ (2 : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ EReal.coe_le_coe (hle n))
    rw [htop] at hbd; exact EReal.coe_ne_top 2 (top_le_iff.mp hbd)
  have hge := one_eighth_le_th41CounterMeasure_real_forall_le_two
  rw [measureReal_def, hzero, ENNReal.toReal_zero] at hge; norm_num at hge

/-! ### 2. Example 3 (Section 4, lines 251–255) -/

/-- Positive-step probability $2^k / (2^{k+1} + k)$ for the $(k+1)$-th increment of Example 3
(`arXiv:2601.17175 (v2)`, line 254). -/
noncomputable def example3Prob (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 1) + (k : ℝ))

theorem example3Prob_def (k : ℕ) :
    example3Prob k = (2 : ℝ) ^ k / ((2 : ℝ) ^ (k + 1) + (k : ℝ)) := by rfl

private lemma one_third_le_example3Prob (k : ℕ) : 1 / 3 ≤ example3Prob k := by
  rw [example3Prob_def]
  have hden : (0 : ℝ) < (2 : ℝ) ^ (k + 1) + (k : ℝ) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hden]
  have hk : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  rw [pow_succ]; linarith

private lemma example3Prob_le_half (k : ℕ) : example3Prob k ≤ 1 / 2 := by
  rw [example3Prob_def]
  have hden : (0 : ℝ) < (2 : ℝ) ^ (k + 1) + (k : ℝ) := by positivity
  rw [div_le_div_iff₀ hden (by norm_num), pow_succ]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

/-- Two-valued increment map of Example 3: `true ↦ 2^k + k`, `false ↦ -2^k` (line 254). -/
def example3Val (k : ℕ) (b : Bool) : ℝ :=
  if b then (2 : ℝ) ^ k + (k : ℝ) else -((2 : ℝ) ^ k)

theorem example3Val_def (k : ℕ) (b : Bool) :
    example3Val k b = if b then (2 : ℝ) ^ k + (k : ℝ) else -((2 : ℝ) ^ k) := by rfl

@[simp]
theorem example3Val_true (k : ℕ) : example3Val k true = (2 : ℝ) ^ k + (k : ℝ) := by rfl

@[simp]
theorem example3Val_false (k : ℕ) : example3Val k false = -((2 : ℝ) ^ k) := by rfl

/-- Coordinate Bernoulli law on `Bool` for Example 3. -/
noncomputable def example3CoordLaw (k : ℕ) : Measure Bool :=
  ENNReal.ofReal (example3Prob k) • Measure.dirac true +
    ENNReal.ofReal (1 - example3Prob k) • Measure.dirac false

theorem example3CoordLaw_def (k : ℕ) :
    example3CoordLaw k =
      ENNReal.ofReal (example3Prob k) • Measure.dirac true +
        ENNReal.ofReal (1 - example3Prob k) • Measure.dirac false := by rfl

instance (k : ℕ) : IsProbabilityMeasure (example3CoordLaw k) := by
  rw [example3CoordLaw_def]
  exact isProbabilityMeasure_bool_bernoulli
    (le_trans (by norm_num) (one_third_le_example3Prob k)) (by linarith [example3Prob_le_half k])

/-- Infinite product probability measure on `ℕ → Bool` for Example 3. -/
noncomputable def example3Measure : Measure (ℕ → Bool) := Measure.infinitePi example3CoordLaw

theorem example3Measure_def : example3Measure = Measure.infinitePi example3CoordLaw := by rfl

instance : IsProbabilityMeasure example3Measure := by dsimp [example3Measure]; infer_instance

/-- The $(k+1)$-th increment $X_{k+1}$ of Example 3 (line 254). -/
def example3Step (k : ℕ) (ω : ℕ → Bool) : ℝ := example3Val k (ω k)

theorem example3Step_def (k : ℕ) (ω : ℕ → Bool) :
    example3Step k ω = example3Val k (ω k) := by rfl

theorem measurable_example3Step (k : ℕ) : Measurable (example3Step k) :=
  Measurable.of_discrete.comp (measurable_pi_apply k)

/-- Natural filtration of the Example 3 increments. -/
noncomputable def example3Filtration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  seqNaturalFiltration example3Step measurable_example3Step

theorem example3Filtration_def :
    example3Filtration = seqNaturalFiltration example3Step measurable_example3Step := by rfl

/-- Partial-sum martingale $S_n = \sum_{k < n} X_{k+1}$ of Example 3 (line 254). -/
def example3Walk (n : ℕ) (ω : ℕ → Bool) : ℝ := ∑ k ∈ Finset.range n, example3Step k ω

theorem example3Walk_def (n : ℕ) (ω : ℕ → Bool) :
    example3Walk n ω = ∑ k ∈ Finset.range n, example3Step k ω := by rfl

@[simp]
theorem example3Walk_zero (ω : ℕ → Bool) : example3Walk 0 ω = 0 := by simp [example3Walk_def]

theorem example3Walk_succ (n : ℕ) (ω : ℕ → Bool) :
    example3Walk (n + 1) ω = example3Walk n ω + example3Step n ω := by
  exact Finset.sum_range_succ _ n

theorem iIndepFun_example3Step : iIndepFun example3Step example3Measure :=
  iIndepFun_infinitePi (P := example3CoordLaw) (X := example3Val) fun _ ↦ Measurable.of_discrete

private lemma integrable_example3Step (k : ℕ) : Integrable (example3Step k) example3Measure :=
  integrable_bool_coord k (example3Val k)

theorem integral_example3Step (k : ℕ) : ∫ ω, example3Step k ω ∂example3Measure = 0 := by
  simp_rw [example3Step_def]
  rw [example3Measure_def, integral_eval_infinitePi_bool example3CoordLaw k (example3Val k),
    example3CoordLaw_def, integral_bool_bernoulli
      (le_trans (by norm_num) (one_third_le_example3Prob k))
      (by linarith [example3Prob_le_half k]), example3Val_true, example3Val_false, example3Prob_def]
  have hden : (2 : ℝ) ^ (k + 1) + (k : ℝ) ≠ 0 := by positivity
  rw [pow_succ]; field_simp; ring

theorem martingale_example3Walk :
    Martingale example3Walk example3Filtration example3Measure :=
  martingale_partialSum_of_iIndepFun measurable_example3Step iIndepFun_example3Step
    integrable_example3Step integral_example3Step

private lemma example3Measure_real_pos (k : ℕ) :
    example3Measure.real {ω | 0 < example3Step k ω} = example3Prob k := by
  have hset : {ω : ℕ → Bool | 0 < example3Step k ω} = Function.eval k ⁻¹' ({true} : Set Bool) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval, Set.mem_singleton_iff,
      example3Step_def]
    cases ω k
    · simp only [example3Val_false, Bool.false_eq_true, iff_false, not_lt]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      linarith
    · simp only [example3Val_true, iff_true]; positivity
  have hmp := measurePreserving_eval_infinitePi example3CoordLaw k
  have hp0 : 0 ≤ example3Prob k := le_trans (by norm_num) (one_third_le_example3Prob k)
  rw [measureReal_def, hset, example3Measure_def,
    hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet, example3CoordLaw_def]
  simp [ENNReal.toReal_ofReal hp0]

/-- In Example 3, $P(X_n > 0) \to 1 / 2$ as $n \to \infty$ (`arXiv:2601.17175 (v2)`, line 254). -/
theorem tendsto_example3Measure_real_pos :
    Tendsto (fun k : ℕ ↦ example3Measure.real {ω | 0 < example3Step k ω}) atTop (𝓝 (1 / 2)) := by
  simp_rw [example3Measure_real_pos]
  have hnat : ∀ k : ℕ, k * (k + 1) ≤ 2 * 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rcases k with _ | _ | k
      · decide
      · decide
      · have hpow : 2 * 2 ^ (k + 3) = 2 * (2 * 2 ^ (k + 2)) := by ring
        nlinarith
  have hratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
      (fun k ↦ by positivity) fun k ↦ ?_
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hreal : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (2 : ℝ) ^ k := by exact_mod_cast hnat k
    rw [← div_eq_mul_inv, div_le_div_iff₀ h2 hk1]
    linarith
  have hrew : (fun k : ℕ ↦ example3Prob k) =
      fun k : ℕ ↦ (2 + (k : ℝ) / (2 : ℝ) ^ k)⁻¹ := by
    funext k
    rw [example3Prob_def, pow_succ]
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hden : (2 : ℝ) ^ k * 2 + (k : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hrew, one_div]
  simpa using ((tendsto_const_nhds (x := (2 : ℝ))).add hratio).inv₀ (by norm_num)

private lemma example3Walk_of_forall_false {m : ℕ} {ω : ℕ → Bool} (h : ∀ k < m, ω k = false) :
    example3Walk m ω = 1 - (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [example3Walk_succ, ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk),
      example3Step_def, h m (Nat.lt_succ_self m), example3Val_false, pow_succ]
    ring

private lemma example3Walk_of_first_true {n : ℕ} (hn : 1 ≤ n) {ω : ℕ → Bool}
    (hfalse : ∀ k < n - 1, ω k = false) (htrue : ω (n - 1) = true) :
    example3Walk n ω = (n : ℝ) := by
  have hsplit : example3Walk n ω = example3Walk (n - 1) ω + example3Step (n - 1) ω := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, example3Walk_succ]
  rw [hsplit, example3Walk_of_forall_false hfalse, example3Step_def, htrue, example3Val_true,
    Nat.cast_sub hn, Nat.cast_one]
  ring

/-- For $n \ge 1$ in Example 3, $\{T = n\}$ equals $\{X_1 < 0, \dots, X_{n-1} < 0, X_n > 0\}$
(line 254). -/
theorem setOf_firstPositiveTimePos_eq_example3Walk {n : ℕ} (hn : 1 ≤ n) :
    {ω | firstPositiveTimePos example3Walk ω = (n : WithTop ℕ)} =
      {ω | (∀ k < n - 1, ω k = false) ∧ ω (n - 1) = true} := by
  have hfalse_of : ∀ (m : ℕ) {ω : ℕ → Bool},
      (∀ j, 1 ≤ j → j ≤ m → example3Walk j ω ≤ 0) → ∀ k < m, ω k = false := by
    intro m
    induction m with
    | zero => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ r ih =>
      intro ω hle k hk
      have ihr := ih (fun j hj1 hjr ↦ hle j hj1 (Nat.le_succ_of_le hjr))
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact ihr k hlt
      · by_contra htrue
        have heq := example3Walk_of_first_true (Nat.succ_pos k) (by simpa using ihr)
          (Bool.eq_true_of_not_eq_false htrue)
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        linarith [hle (k + 1) (Nat.succ_pos k) le_rfl]
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hT
    have hnonpos : ∀ j, 1 ≤ j → j ≤ n - 1 → example3Walk j ω ≤ 0 := fun j hj1 hjn ↦ by
      have hlt : (j : WithTop ℕ) < hittingAfter example3Walk (Set.Ioi 0) 1 ω := by
        rw [← firstPositiveTimePos_apply, hT]
        exact mod_cast Nat.lt_of_le_of_lt hjn (Nat.sub_lt hn Nat.one_pos)
      simpa using notMem_of_lt_hittingAfter hlt hj1
    have hfalse := hfalse_of (n - 1) hnonpos
    refine ⟨hfalse, ?_⟩
    by_contra hnt
    have hpos : 0 < example3Walk n ω := by
      rw [firstPositiveTimePos_eq_firstExceedTime_zero] at hT
      have h := lt_stoppedValue_firstExceedTime_of_eq_coe hT
      rwa [stoppedValue_eq_of_eq_coe hT] at h
    have hall : ∀ k < n, ω k = false := fun k hk ↦ by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | rfl
      · exact hfalse k hlt
      · exact Bool.eq_false_iff.2 hnt
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith [example3Walk_of_forall_false hall]
  · rintro ⟨hfalse, htrue⟩
    have hgt : 0 < example3Walk n ω := by
      rw [example3Walk_of_first_true hn hfalse htrue]; positivity
    apply le_antisymm
    · rw [firstPositiveTimePos_apply]; exact hittingAfter_le_of_mem hn hgt
    · rw [firstPositiveTimePos_apply]
      by_contra hlt
      push Not at hlt
      have hne := ne_top_of_lt hlt
      have hmem : 0 < example3Walk (hittingAfter example3Walk (Set.Ioi 0) 1 ω).untopA ω :=
        hittingAfter_mem_set_of_ne_top hne
      have hlt' : (hittingAfter example3Walk (Set.Ioi 0) 1 ω).untopA < n :=
        (WithTop.untopA_lt_iff hne).2 hlt
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (hittingAfter example3Walk (Set.Ioi 0) 1 ω).untopA :=
        one_le_pow₀ (by norm_num)
      linarith [example3Walk_of_forall_false fun k hk ↦
        hfalse k (lt_of_lt_of_le hk (Nat.le_sub_one_of_lt hlt'))]

/-- On `{T = n}` ($n \ge 1$) in Example 3, `example3Walk n ω = n` (line 254). -/
theorem example3Walk_eq_of_firstPositiveTimePos_eq {n : ℕ} (hn : 1 ≤ n) {ω : ℕ → Bool}
    (hT : firstPositiveTimePos example3Walk ω = (n : WithTop ℕ)) :
    example3Walk n ω = (n : ℝ) := by
  have hmem : ω ∈ {ω | (∀ k < n - 1, ω k = false) ∧ ω (n - 1) = true} := by
    rw [← setOf_firstPositiveTimePos_eq_example3Walk hn]; exact hT
  exact example3Walk_of_first_true hn hmem.1 hmem.2

private lemma setOf_firstPositiveTimePos_eq_pi_example3 {n : ℕ} (hn : 1 ≤ n) :
    {ω | firstPositiveTimePos example3Walk ω = (n : WithTop ℕ)} =
      Set.pi (Finset.range n) (fun k ↦ if k = n - 1 then {true} else {false}) := by
  rw [setOf_firstPositiveTimePos_eq_example3Walk hn]
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨hfalse, htrue⟩ k hk
    rcases eq_or_ne k (n - 1) with rfl | hne
    · simp [htrue]
    · simp [hne, hfalse k (lt_of_le_of_ne (Nat.le_sub_one_of_lt hk) hne)]
  · intro h
    refine ⟨fun k hk ↦ ?_, by simpa using h (n - 1) (Nat.sub_lt hn Nat.one_pos)⟩
    simpa [ne_of_lt hk] using h k (lt_of_lt_of_le hk (Nat.sub_le n 1))

/-- Exponential tail decay $P(T = n) \le \frac{1}{2} (2 / 3)^{n - 1}$ in Example 3 (line 254). -/
theorem example3Measure_real_firstPositiveTimePos_eq_le {n : ℕ} (hn : 1 ≤ n) :
    example3Measure.real {ω | firstPositiveTimePos example3Walk ω = (n : WithTop ℕ)} ≤
      (1 / 2) * (2 / 3 : ℝ) ^ (n - 1) := by
  rw [measureReal_def, setOf_firstPositiveTimePos_eq_pi_example3 hn, example3Measure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_prod]
  have hsplit :
      ∏ k ∈ Finset.range n,
        (example3CoordLaw k (if k = n - 1 then {true} else {false})).toReal =
      (∏ k ∈ Finset.range (n - 1), (1 - example3Prob k)) * example3Prob (n - 1) := by
    have hnm : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hnm, Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : k ≠ n - 1 := ne_of_lt (Finset.mem_range.mp hk)
      have hp1 : 0 ≤ 1 - example3Prob k := by linarith [example3Prob_le_half k]
      simp [hne, example3CoordLaw_def, ENNReal.toReal_ofReal hp1]
    · have hp0 : 0 ≤ example3Prob (n - 1) :=
        le_trans (by norm_num) (one_third_le_example3Prob (n - 1))
      simp [example3CoordLaw_def, ENNReal.toReal_ofReal hp0]
  rw [hsplit, mul_comm]
  refine mul_le_mul (example3Prob_le_half (n - 1)) ?_
    (Finset.prod_nonneg fun k _ ↦ by linarith [example3Prob_le_half k]) (by norm_num)
  simpa using prod_le_pow_card (Finset.range (n - 1)) (c := (2 / 3 : ℝ)) (by norm_num)
    fun k _ ↦ ⟨by linarith [example3Prob_le_half k], by linarith [one_third_le_example3Prob k]⟩

private lemma example3Measure_real_firstPositiveTimePos_eq_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < example3Measure.real {ω | firstPositiveTimePos example3Walk ω = (n : WithTop ℕ)} := by
  rw [measureReal_def, setOf_firstPositiveTimePos_eq_pi_example3 hn, example3Measure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_prod]
  refine Finset.prod_pos fun k _ ↦ ?_
  by_cases h : k = n - 1
  · subst h
    have hp0 : 0 < example3Prob (n - 1) :=
      lt_of_lt_of_le (by norm_num) (one_third_le_example3Prob (n - 1))
    simp [example3CoordLaw_def, ENNReal.toReal_ofReal hp0.le, hp0]
  · have hp1 : 0 < 1 - example3Prob k := by linarith [example3Prob_le_half k]
    simp [h, example3CoordLaw_def, ENNReal.toReal_ofReal hp1.le, hp1]

/-- Condition (i) (`HasAsymptoticWobble`) holds for `example3Walk` (line 254). -/
theorem hasAsymptoticWobble_example3Walk :
    HasAsymptoticWobble example3Measure example3Walk :=
  hasAsymptoticWobble_of_unit_step fun k ω ↦ by
    rw [example3Walk_succ, add_sub_cancel_left, example3Step_def]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    cases ω k
    · rw [example3Val_false, abs_neg, abs_of_nonneg (by positivity)]; exact h2
    · rw [example3Val_true, abs_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Condition (ii) (`HasBoundedOvershoot`) fails for `example3Walk` (line 254). -/
theorem not_exists_hasBoundedOvershoot_example3Walk :
    ¬ ∃ B : ℝ, HasBoundedOvershoot example3Measure example3Walk B := by
  rintro ⟨B, hB⟩
  rw [hasBoundedOvershoot_iff] at hB
  let n : ℕ := Nat.ceil (max B 0) + 1
  have hn : 1 ≤ n := by omega
  have hcross : crossingEvent example3Walk (firstPositiveTimePos example3Walk) 0 n =
      {ω | firstPositiveTimePos example3Walk ω = (n : WithTop ℕ)} := by
    symm
    simpa only [firstExceedTime_zero] using
      setOf_firstExceedTime_eq_coe_eq_crossingEvent (M := example3Walk) (h := 0) hn
        (fun _ ↦ by simp)
  have hle := hB n hn
  rw [hcross] at hle
  have hmeas := measurableSet_setOf_firstExceedTime_eq_coe
    martingale_example3Walk.stronglyAdapted.adapted 0 n
  rw [firstExceedTime_zero] at hmeas
  have heq : ∫ ω in {ω | firstPositiveTimePos example3Walk ω = (n : WithTop ℕ)},
      example3Walk n ω ∂example3Measure =
      (n : ℝ) * example3Measure.real {ω | firstPositiveTimePos example3Walk ω = (n : WithTop ℕ)} :=
    by
    rw [setIntegral_congr_fun hmeas fun ω hω ↦
        example3Walk_eq_of_firstPositiveTimePos_eq hn hω,
      setIntegral_const, smul_eq_mul, mul_comm]
  rw [heq] at hle
  have hBn : (n : ℝ) ≤ B :=
    le_of_mul_le_mul_right hle (example3Measure_real_firstPositiveTimePos_eq_pos hn)
  have hB_lt : B < (n : ℝ) := by
    have hceil : B ≤ (Nat.ceil (max B 0) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    dsimp [n]; push_cast; linarith
  linarith

private lemma example3Measure_forall_false_ge_eq_zero (m : ℕ) :
    example3Measure {ω | ∀ k ≥ m, ω k = false} = 0 := by
  refine le_antisymm ?_ zero_le
  have hle_pow : ∀ N : ℕ, example3Measure {ω | ∀ k ≥ m, ω k = false} ≤
      ENNReal.ofReal ((2 / 3 : ℝ) ^ N) := fun N ↦ by
    have hsub : {ω : ℕ → Bool | ∀ k ≥ m, ω k = false} ⊆
        Set.pi (Finset.Ico m (m + N)) fun _ ↦ ({false} : Set Bool) := fun ω hω k hk ↦
      hω k (Finset.mem_Ico.mp hk).1
    refine le_trans (measure_mono hsub) ?_
    rw [example3Measure_def, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
    have hfac (k : ℕ) : example3CoordLaw k {false} = ENNReal.ofReal (1 - example3Prob k) := by
      simp [example3CoordLaw_def]
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ by linarith [example3Prob_le_half k]]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [Nat.card_Ico] using prod_le_pow_card (Finset.Ico m (m + N)) (c := (2 / 3 : ℝ))
      (by norm_num) fun k _ ↦
        ⟨by linarith [example3Prob_le_half k], by linarith [one_third_le_example3Prob k]⟩
  have hlim : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((2 / 3 : ℝ) ^ N)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact ge_of_tendsto' hlim hle_pow

/-- In Example 3, $X_n > 0$ infinitely often almost surely (line 254). -/
theorem ae_frequently_pos_example3Step :
    ∀ᵐ ω ∂example3Measure, ∃ᶠ k : ℕ in atTop, 0 < example3Step k ω := by
  have hcompl : {ω | ∃ᶠ k : ℕ in atTop, 0 < example3Step k ω}ᶜ ⊆
      ⋃ m : ℕ, {ω | ∀ k ≥ m, ω k = false} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Filter.not_frequently,
      Filter.eventually_atTop] at hω
    rcases hω with ⟨m, hm⟩
    refine Set.mem_iUnion.mpr ⟨m, fun k hk ↦ ?_⟩
    have hnot := hm k hk
    rw [example3Step_def] at hnot
    cases hbk : ω k with
    | false => rfl
    | true =>
      rw [hbk, example3Val_true] at hnot
      exact absurd (by positivity : (0 : ℝ) < (2 : ℝ) ^ k + (k : ℝ)) hnot
  exact ae_iff.mpr (measure_mono_null hcompl
    (measure_iUnion_null example3Measure_forall_false_ge_eq_zero))

/-- In Example 3, $P(T < \infty) = 1$ despite Condition (ii) failing (line 254). -/
theorem measureReal_firstPositiveTimePos_lt_top_example3Walk :
    example3Measure.real {ω | firstPositiveTimePos example3Walk ω < ⊤} = 1 := by
  have hsub : {ω | firstPositiveTimePos example3Walk ω = ⊤} ⊆
      {ω | ∀ k ≥ 0, ω k = false} := by
    intro ω htop k _
    by_contra hnt
    have hex : ∃ j : ℕ, ω j = true := ⟨k, Bool.eq_true_of_not_eq_false hnt⟩
    classical
    let j₀ := Nat.find hex
    have hT_eq : firstPositiveTimePos example3Walk ω = ((j₀ + 1 : ℕ) : WithTop ℕ) := by
      change ω ∈ {ω | firstPositiveTimePos example3Walk ω = ((j₀ + 1 : ℕ) : WithTop ℕ)}
      rw [setOf_firstPositiveTimePos_eq_example3Walk (Nat.succ_pos j₀)]
      exact ⟨fun i hi ↦ Bool.eq_false_iff.2 (Nat.find_min hex hi), Nat.find_spec hex⟩
    rw [htop] at hT_eq
    exact WithTop.top_ne_coe hT_eq
  have hzero : example3Measure {ω | firstPositiveTimePos example3Walk ω = ⊤} = 0 :=
    measure_mono_null hsub (example3Measure_forall_false_ge_eq_zero 0)
  have hmeas := measurableSet_lt_top
    (isStoppingTime_firstPositiveTimePos martingale_example3Walk.stronglyAdapted.adapted)
  have hcompl : {ω | firstPositiveTimePos example3Walk ω < ⊤}ᶜ =
      {ω | firstPositiveTimePos example3Walk ω = ⊤} := by
    ext ω; simp [lt_top_iff_ne_top]
  have h0 : example3Measure.real {ω | firstPositiveTimePos example3Walk ω < ⊤}ᶜ = 0 := by
    rw [hcompl, measureReal_def, hzero, ENNReal.toReal_zero]
  rw [measureReal_compl hmeas, probReal_univ] at h0
  linarith

private lemma ae_firstPositiveTimePos_lt_top_example3Walk :
    ∀ᵐ ω ∂example3Measure, firstPositiveTimePos example3Walk ω < ⊤ := by
  have hmeas := measurableSet_lt_top
    (isStoppingTime_firstPositiveTimePos martingale_example3Walk.stronglyAdapted.adapted)
  refine ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp ?_)
  change example3Measure.real {ω | firstPositiveTimePos example3Walk ω < ⊤}ᶜ = 0
  rw [measureReal_compl hmeas, probReal_univ,
    measureReal_firstPositiveTimePos_lt_top_example3Walk, sub_self]

/-- In Example 3, $S_T$ is integrable (`E|S_T| < ∞`, line 254). -/
theorem integrable_stoppedValue_example3Walk :
    Integrable (stoppedValue example3Walk (firstPositiveTimePos example3Walk)) example3Measure := by
  have hsum : Summable (fun n : ℕ ↦
      ∫ ω in {ω | firstExceedTime example3Walk 0 ω = ((n + 1 : ℕ) : WithTop ℕ)},
        example3Walk (n + 1) ω ∂example3Measure) := by
    have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ) * (5 / 6 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
    · have hmeas := measurableSet_setOf_firstExceedTime_eq_coe
        martingale_example3Walk.stronglyAdapted.adapted 0 (n + 1)
      refine setIntegral_nonneg hmeas fun ω hω ↦ ?_
      rw [firstExceedTime_zero] at hω
      rw [example3Walk_eq_of_firstPositiveTimePos_eq (Nat.succ_pos n) hω]
      positivity
    · have hmeas := measurableSet_setOf_firstExceedTime_eq_coe
        martingale_example3Walk.stronglyAdapted.adapted 0 (n + 1)
      rw [setIntegral_congr_fun hmeas fun ω hω ↦
          example3Walk_eq_of_firstPositiveTimePos_eq (Nat.succ_pos n) (by simpa using hω),
        setIntegral_const, smul_eq_mul, mul_comm]
      have hprob := example3Measure_real_firstPositiveTimePos_eq_le (n := n + 1) (Nat.succ_pos n)
      simp only [Nat.add_sub_cancel, firstExceedTime_zero] at hprob ⊢
      have h54 : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
      have hbern : 1 + (n : ℝ) * (1 / 4 : ℝ) ≤ (5 / 4 : ℝ) ^ n := by
        rw [← h54]; exact one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 4) n
      have hlin : ((n + 1 : ℕ) : ℝ) ≤ 4 * (5 / 4 : ℝ) ^ n := by push_cast; linarith
      calc ((n + 1 : ℕ) : ℝ) *
            example3Measure.real
              {ω | firstPositiveTimePos example3Walk ω = ((n + 1 : ℕ) : WithTop ℕ)}
          ≤ ((n + 1 : ℕ) : ℝ) * ((1 / 2) * (2 / 3 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hprob (by positivity)
        _ ≤ (4 * (5 / 4 : ℝ) ^ n) * ((1 / 2) * (2 / 3 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hlin (by positivity)
        _ = 2 * ((5 / 4 : ℝ) * (2 / 3 : ℝ)) ^ n := by rw [mul_pow]; ring
        _ = 2 * (5 / 6 : ℝ) ^ n := by norm_num
  have hint_on : IntegrableOn (stoppedValue example3Walk (firstPositiveTimePos example3Walk))
      {ω | firstPositiveTimePos example3Walk ω < ⊤} example3Measure := by
    rw [firstPositiveTimePos_eq_firstExceedTime_zero]
    exact (integrableOn_stoppedValue_firstExceedTime_iff_summable
      martingale_example3Walk le_rfl).mpr hsum
  rwa [IntegrableOn,
    Measure.restrict_eq_self_of_ae_mem ae_firstPositiveTimePos_lt_top_example3Walk] at hint_on

/-- In Example 3, $E S_T > 0$ (`arXiv:2601.17175 (v2)`, line 254). -/
theorem zero_lt_integral_stoppedValue_example3Walk :
    0 < ∫ ω, stoppedValue example3Walk (firstPositiveTimePos example3Walk) ω ∂example3Measure := by
  have hae_nn : 0 ≤ᵐ[example3Measure]
      stoppedValue example3Walk (firstPositiveTimePos example3Walk) := by
    filter_upwards [ae_firstPositiveTimePos_lt_top_example3Walk] with ω hlt
    rw [firstPositiveTimePos_eq_firstExceedTime_zero] at hlt ⊢
    exact (lt_stoppedValue_firstExceedTime_of_lt_top hlt).le
  let A₁ : Set (ℕ → Bool) := {ω | firstPositiveTimePos example3Walk ω = ((1 : ℕ) : WithTop ℕ)}
  have hle := setIntegral_le_integral integrable_stoppedValue_example3Walk hae_nn (s := A₁)
  have hmeas1 : MeasurableSet A₁ := by
    have h := measurableSet_setOf_firstExceedTime_eq_coe
      martingale_example3Walk.stronglyAdapted.adapted 0 1
    rwa [firstExceedTime_zero] at h
  have hval1 : ∫ ω in A₁,
      stoppedValue example3Walk (firstPositiveTimePos example3Walk) ω ∂example3Measure =
      example3Measure.real A₁ := by
    have hcongr : ∀ ω ∈ A₁,
        stoppedValue example3Walk (firstPositiveTimePos example3Walk) ω = 1 := fun ω hω ↦ by
      rw [stoppedValue_eq_of_eq_coe hω, example3Walk_eq_of_firstPositiveTimePos_eq le_rfl hω,
        Nat.cast_one]
    rw [setIntegral_congr_fun hmeas1 hcongr, setIntegral_const, smul_eq_mul, mul_one]
  have hpos1 : 0 < example3Measure.real A₁ :=
    example3Measure_real_firstPositiveTimePos_eq_pos (n := 1) le_rfl
  linarith

/-! ### 3. Example 4 (Section 4, lines 257–260) -/

/-- Positive-step probability $(k+1)^2 / ((k+1)^2 + 1)$ for the $(k+1)$-th increment of Example 4
(`arXiv:2601.17175 (v2)`, line 260). -/
noncomputable def example4Prob (k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) ^ 2) / (((k + 1 : ℕ) : ℝ) ^ 2 + 1)

theorem example4Prob_def (k : ℕ) :
    example4Prob k = (((k + 1 : ℕ) : ℝ) ^ 2) / (((k + 1 : ℕ) : ℝ) ^ 2 + 1) := by rfl

private lemma example4Prob_pos (k : ℕ) : 0 < example4Prob k := by
  rw [example4Prob_def]; positivity

private lemma one_sub_example4Prob (k : ℕ) :
    1 - example4Prob k = 1 / (((k + 1 : ℕ) : ℝ) ^ 2 + 1) := by
  rw [example4Prob_def]
  have hden : ((k + 1 : ℕ) : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Two-point increment map of Example 4: `true ↦ 1`, `false ↦ -(k+1)^2` (line 260). -/
def example4Val (k : ℕ) (b : Bool) : ℝ :=
  if b then 1 else -(((k + 1 : ℕ) : ℝ) ^ 2)

theorem example4Val_def (k : ℕ) (b : Bool) :
    example4Val k b = if b then 1 else -(((k + 1 : ℕ) : ℝ) ^ 2) := by rfl

@[simp]
theorem example4Val_true (k : ℕ) : example4Val k true = 1 := by rfl

@[simp]
theorem example4Val_false (k : ℕ) : example4Val k false = -(((k + 1 : ℕ) : ℝ) ^ 2) := by rfl

/-- Coordinate Bernoulli law on `Bool` for Example 4. -/
noncomputable def example4CoordLaw (k : ℕ) : Measure Bool :=
  ENNReal.ofReal (example4Prob k) • Measure.dirac true +
    ENNReal.ofReal (1 - example4Prob k) • Measure.dirac false

theorem example4CoordLaw_def (k : ℕ) :
    example4CoordLaw k =
      ENNReal.ofReal (example4Prob k) • Measure.dirac true +
        ENNReal.ofReal (1 - example4Prob k) • Measure.dirac false := by rfl

instance (k : ℕ) : IsProbabilityMeasure (example4CoordLaw k) := by
  rw [example4CoordLaw_def]
  exact isProbabilityMeasure_bool_bernoulli (example4Prob_pos k).le
    (by rw [one_sub_example4Prob]; positivity)

/-- Infinite product probability measure on `ℕ → Bool` for Example 4. -/
noncomputable def example4Measure : Measure (ℕ → Bool) := Measure.infinitePi example4CoordLaw

theorem example4Measure_def : example4Measure = Measure.infinitePi example4CoordLaw := by rfl

instance : IsProbabilityMeasure example4Measure := by dsimp [example4Measure]; infer_instance

/-- The $(k+1)$-th increment $X_{k+1}$ of Example 4 (line 260). -/
def example4Step (k : ℕ) (ω : ℕ → Bool) : ℝ := example4Val k (ω k)

theorem example4Step_def (k : ℕ) (ω : ℕ → Bool) :
    example4Step k ω = example4Val k (ω k) := by rfl

theorem measurable_example4Step (k : ℕ) : Measurable (example4Step k) :=
  Measurable.of_discrete.comp (measurable_pi_apply k)

/-- Natural filtration of the Example 4 increments. -/
noncomputable def example4Filtration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  seqNaturalFiltration example4Step measurable_example4Step

theorem example4Filtration_def :
    example4Filtration = seqNaturalFiltration example4Step measurable_example4Step := by rfl

/-- Partial-sum martingale $M_n = \sum_{k < n} X_{k+1}$ of Example 4 (line 260). -/
def example4Walk (n : ℕ) (ω : ℕ → Bool) : ℝ := ∑ k ∈ Finset.range n, example4Step k ω

theorem example4Walk_def (n : ℕ) (ω : ℕ → Bool) :
    example4Walk n ω = ∑ k ∈ Finset.range n, example4Step k ω := by rfl

@[simp]
theorem example4Walk_zero (ω : ℕ → Bool) : example4Walk 0 ω = 0 := by simp [example4Walk_def]

theorem example4Walk_succ (n : ℕ) (ω : ℕ → Bool) :
    example4Walk (n + 1) ω = example4Walk n ω + example4Step n ω := by
  exact Finset.sum_range_succ _ n

theorem iIndepFun_example4Step : iIndepFun example4Step example4Measure :=
  iIndepFun_infinitePi (P := example4CoordLaw) (X := example4Val) fun _ ↦ Measurable.of_discrete

private lemma integrable_example4Step (k : ℕ) : Integrable (example4Step k) example4Measure :=
  integrable_bool_coord k (example4Val k)

theorem integral_example4Step (k : ℕ) : ∫ ω, example4Step k ω ∂example4Measure = 0 := by
  simp_rw [example4Step_def]
  rw [example4Measure_def, integral_eval_infinitePi_bool example4CoordLaw k (example4Val k),
    example4CoordLaw_def, integral_bool_bernoulli (example4Prob_pos k).le
      (by rw [one_sub_example4Prob]; positivity), example4Val_true, example4Val_false,
    one_sub_example4Prob, example4Prob_def]
  have hden : ((k + 1 : ℕ) : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

theorem martingale_example4Walk :
    Martingale example4Walk example4Filtration example4Measure :=
  martingale_partialSum_of_iIndepFun measurable_example4Step iIndepFun_example4Step
    integrable_example4Step integral_example4Step

/-- In Example 4, $X_k = 1$ from some point on almost surely (`arXiv:2601.17175 (v2)`,
line 260). -/
theorem ae_eventually_example4Step_eq_one :
    ∀ᵐ ω ∂example4Measure, ∃ N : ℕ, ∀ k ≥ N, example4Step k ω = 1 := by
  let E : ℕ → Set (ℕ → Bool) := fun k ↦ {ω | ω k = false}
  have hmeas_E (k : ℕ) :
      example4Measure (E k) = ENNReal.ofReal (1 / (((k + 1 : ℕ) : ℝ) ^ 2 + 1)) := by
    have hmp := measurePreserving_eval_infinitePi example4CoordLaw k
    rw [show E k = Function.eval k ⁻¹' ({false} : Set Bool) from rfl, example4Measure_def,
      hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet, example4CoordLaw_def]
    simp [one_sub_example4Prob]
  have hsum : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) ^ 2 + 1)) := by
    refine summable_of_sum_range_le (c := (3 / 2 : ℝ)) (fun _ ↦ by positivity) fun n ↦ ?_
    rcases n with _ | m
    · norm_num
    · rw [Finset.sum_range_succ']
      have h0 : 1 / (((0 + 1 : ℕ) : ℝ) ^ 2 + 1) = 1 / 2 := by norm_num
      have hstep (j : ℕ) :
          1 / (((j + 1 + 1 : ℕ) : ℝ) ^ 2 + 1) ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
        have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
        have h3 : (0 : ℝ) < ((j + 1 + 1 : ℕ) : ℝ) ^ 2 + 1 := by positivity
        rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (mul_pos h1 h2)]
        push_cast; nlinarith
      have htele : ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) =
          1 - 1 / ((m : ℝ) + 1) := by
        have h := sum_telescope_inv_add 1 m
        rw [show (1 : ℝ) + 1 = 2 by norm_num, div_one] at h; exact h
      have hsum_le := Finset.sum_le_sum (s := Finset.range m) fun j _ ↦ hstep j
      have hnn : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hne_top : (∑' k : ℕ, example4Measure (E k)) ≠ ⊤ := by
    simp_rw [hmeas_E]
    change (∑' k : ℕ, (((1 / (((k + 1 : ℕ) : ℝ) ^ 2 + 1)).toNNReal : ℝ≥0∞))) ≠ ⊤
    rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    exact hsum.congr fun k ↦ (Real.coe_toNNReal _ (by positivity)).symm
  have hae : ∀ᵐ ω ∂example4Measure, ω ∉ Filter.limsup E atTop := by
    rw [ae_iff]; simpa using measure_limsup_atTop_eq_zero hne_top
  filter_upwards [hae] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter] at hω
  simp only [Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, E,
    not_forall, not_exists] at hω
  rcases hω with ⟨N, hN⟩
  exact ⟨N, fun k hk ↦ by rw [example4Step_def, Bool.eq_true_of_not_eq_false (hN k hk),
    example4Val_true]⟩

/-- In Example 4, $M_n \to \infty$ almost surely (`arXiv:2601.17175 (v2)`, line 260). -/
theorem ae_tendsto_example4Walk_atTop :
    ∀ᵐ ω ∂example4Measure, Tendsto (fun n : ℕ ↦ example4Walk n ω) atTop atTop := by
  filter_upwards [ae_eventually_example4Step_eq_one] with ω ⟨N, hN⟩
  have hev : ∀ᶠ n : ℕ in atTop,
      (example4Walk N ω - (N : ℝ)) + (n : ℝ) = example4Walk n ω := by
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, example4Walk_succ, ← ih (Nat.le_add_right N m),
        hN (N + m) (Nat.le_add_right N m)]
      push_cast; ring
  exact (tendsto_atTop_add_const_left atTop (example4Walk N ω - (N : ℝ))
    tendsto_natCast_atTop_atTop).congr' hev

/-- In Example 4, $\liminf M_n = -\infty$ fails almost surely (line 257). -/
theorem not_ae_frequently_lt_example4Walk :
    ¬ (∀ᵐ ω ∂example4Measure, ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, example4Walk n ω < C) := by
  intro hae
  have hdisj : ∀ᵐ ω ∂example4Measure, False := by
    filter_upwards [ae_tendsto_example4Walk_atTop, hae] with ω htend hfreq
    obtain ⟨n, hlt, hge⟩ :=
      ((hfreq 0).and_eventually (htend.eventually (Filter.eventually_ge_atTop 0))).exists
    linarith
  have h0 : (1 : ℝ) = 0 := by
    rw [← probReal_univ (μ := example4Measure), measureReal_def,
      show (Set.univ : Set (ℕ → Bool)) = {ω | ¬ False} by ext; simp, ae_iff.mp hdisj,
      ENNReal.toReal_zero]
  norm_num at h0

/-- First strictly positive time $T'_r = \inf\{n \ge 1 : M_n < r\}$ (`arXiv:2601.17175 (v2)`,
line 260). -/
noncomputable def firstBelowTime {Ω : Type*} (M : ℕ → Ω → ℝ) (r : ℝ) : Ω → WithTop ℕ :=
  hittingAfter M (Set.Iio r) 1

theorem firstBelowTime_def {Ω : Type*} (M : ℕ → Ω → ℝ) (r : ℝ) :
    firstBelowTime M r = hittingAfter M (Set.Iio r) 1 := by rfl

theorem firstBelowTime_apply {Ω : Type*} (M : ℕ → Ω → ℝ) (r : ℝ) (ω : Ω) :
    firstBelowTime M r ω = hittingAfter M (Set.Iio r) 1 ω := by rfl

private lemma example4Walk_all_true (n : ℕ) : example4Walk n (fun _ ↦ true) = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [example4Walk_succ, ih, example4Step_def, example4Val_true]; push_cast; rfl

private lemma three_twentieths_le_example4Measure_all_true :
    ENNReal.ofReal (3 / 20) ≤ example4Measure {fun _ : ℕ ↦ true} := by
  let f : ℕ → Bool := fun _ ↦ true
  change ENNReal.ofReal (3 / 20) ≤ example4Measure {f}
  rw [example4Measure_def, Measure.infinitePi_singleton,
    ENNReal.tprod_eq_iInf_prod (fun _ ↦ prob_le_one)]
  refine le_iInf fun s ↦ ?_
  let N := s.sup id + 1
  have hsub : s ⊆ Finset.range (N + 1) := fun j hj ↦ by
    have hle : j ≤ s.sup id := Finset.le_sup (f := id) hj
    exact Finset.mem_range.2 (by omega)
  refine le_trans ?_ (Finset.prod_anti_set_of_le_one (fun _ ↦ prob_le_one) hsub)
  have hfac (k : ℕ) : example4CoordLaw k {f k} = ENNReal.ofReal (example4Prob k) := by
    simp [f, example4CoordLaw_def]
  dsimp only; simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (example4Prob_pos k).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.prod_range_succ', show example4Prob 0 = 1 / 2 by rw [example4Prob_def]; norm_num]
  have htail : 3 / 10 ≤ ∏ k ∈ Finset.range N, example4Prob (k + 1) := by
    let a : ℕ → ℝ := fun k ↦ 1 - example4Prob (k + 1)
    rw [show ∏ k ∈ Finset.range N, example4Prob (k + 1) = ∏ k ∈ Finset.range N, (1 - a k) from
      Finset.prod_congr rfl fun k _ ↦ by dsimp [a]; ring]
    refine le_trans ?_ (one_sub_sum_le_prod_one_sub
      (fun k ↦ by dsimp [a]; rw [one_sub_example4Prob]; positivity)
      (fun k ↦ by dsimp [a]; linarith [example4Prob_pos (k + 1)]) N)
    have hsum_le : ∑ k ∈ Finset.range N, a k ≤ 7 / 10 := by
      rcases N with _ | m
      · norm_num
      · rw [Finset.sum_range_succ']
        have ha_0 : a 0 = 1 / 5 := by dsimp [a]; rw [one_sub_example4Prob]; norm_num
        have hstep (j : ℕ) : a (j + 1) ≤ 1 / ((j : ℝ) + 2) - 1 / ((j : ℝ) + 3) := by
          dsimp [a]; rw [one_sub_example4Prob]
          have h1 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
          have h2 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
          have h3 : (0 : ℝ) < ((j + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 + 1 := by positivity
          rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (mul_pos h1 h2)]
          push_cast; nlinarith
        have htele : ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 2) - 1 / ((j : ℝ) + 3)) =
            1 / 2 - 1 / ((m : ℝ) + 2) := by
          have h := sum_telescope_inv_add 2 m
          rw [show (2 : ℝ) + 1 = 3 by norm_num] at h; exact h
        have hsum_step := Finset.sum_le_sum (s := Finset.range m) fun j _ ↦ hstep j
        have hnn : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
        linarith
    linarith
  linarith

/-- Quantitative lower bound $P(T'_r = \infty) \ge 3 / 20$ for every $r < 0$ in Example 4
(`arXiv:2601.17175 (v2)`, line 260). -/
theorem three_twentieths_le_example4Measure_firstBelowTime_eq_top {r : ℝ} (hr : r < 0) :
    3 / 20 ≤ example4Measure.real {ω | firstBelowTime example4Walk r ω = ⊤} := by
  have hf_sub : ({fun _ : ℕ ↦ true} : Set (ℕ → Bool)) ⊆
      {ω | firstBelowTime example4Walk r ω = ⊤} := by
    rintro ω rfl
    rw [Set.mem_ofPred_eq, firstBelowTime_apply]
    exact eq_top_hittingAfter_of_forall_notMem fun n _ ↦ by
      rw [Set.mem_Iio, example4Walk_all_true n, not_lt]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle := ENNReal.toReal_mono (measure_ne_top example4Measure _)
    (le_trans three_twentieths_le_example4Measure_all_true (measure_mono hf_sub))
  rwa [ENNReal.toReal_ofReal (by norm_num), ← measureReal_def] at hle

/-- In Example 4, $P(T'_r = \infty) > 0$ for every $r < 0$ (`arXiv:2601.17175 (v2)`, line 260). -/
theorem example4Measure_real_firstBelowTime_eq_top_pos {r : ℝ} (hr : r < 0) :
    0 < example4Measure.real {ω | firstBelowTime example4Walk r ω = ⊤} :=
  lt_of_lt_of_le (by norm_num) (three_twentieths_le_example4Measure_firstBelowTime_eq_top hr)

/-- Condition (i) (`HasAsymptoticWobble`) holds for `example4Walk`. -/
theorem hasAsymptoticWobble_example4Walk :
    HasAsymptoticWobble example4Measure example4Walk :=
  hasAsymptoticWobble_of_unit_step fun k ω ↦ by
    rw [example4Walk_succ, add_sub_cancel_left, example4Step_def]
    cases ω k
    · rw [example4Val_false, abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
    · rw [example4Val_true, abs_one]

/-- Condition (ii) (`HasBoundedOvershootAt`) holds for `example4Walk` at every `r ≥ 0` with `B = 1`
since every upward increment is at most `1`. -/
theorem hasBoundedOvershootAt_example4Walk {r : ℝ} (hr : 0 ≤ r) :
    HasBoundedOvershootAt example4Measure example4Walk r 1 :=
  hasBoundedOvershootAt_of_bdd_upward_step
    martingale_example4Walk.stronglyAdapted.adapted martingale_example4Walk.integrable
    (Eventually.of_forall fun _ ↦ by simp [hr]) fun n ↦ Eventually.of_forall fun ω ↦ by
      rw [example4Walk_succ, add_sub_cancel_left, example4Step_def]
      cases ω n
      · rw [example4Val_false]
        have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
        linarith
      · rw [example4Val_true]

/-- Condition (ii) (`HasBoundedOvershoot`) fails for the negated walk `-example4Walk` (line 260). -/
theorem not_exists_hasBoundedOvershoot_neg_example4Walk :
    ¬ ∃ B : ℝ, HasBoundedOvershoot example4Measure (fun n ω ↦ -example4Walk n ω) B := by
  rintro ⟨B, hB⟩
  let N : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ -example4Walk n ω
  have hN_mart : Martingale N example4Filtration example4Measure := martingale_example4Walk.neg
  have hN_wobble : HasAsymptoticWobble example4Measure N :=
    hasAsymptoticWobble_of_unit_step fun k ω ↦ by
      have hid : N (k + 1) ω - N k ω = -(example4Walk (k + 1) ω - example4Walk k ω) := by
        dsimp [N]; ring
      rw [hid, abs_neg, example4Walk_succ, add_sub_cancel_left, example4Step_def]
      cases ω k
      · rw [example4Val_false, abs_neg, abs_of_nonneg (by positivity)]
        exact_mod_cast Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)
      · rw [example4Val_true, abs_one]
  have hprob1 := (theorem_4_1 hN_mart (Eventually.of_forall fun _ ↦ by simp [N]) hN_wobble hB).1
  have hf_sub : ({fun _ : ℕ ↦ true} : Set (ℕ → Bool)) ⊆ {ω | firstPositiveTimePos N ω = ⊤} := by
    rintro ω rfl
    rw [Set.mem_ofPred_eq, firstPositiveTimePos_apply]
    exact eq_top_hittingAfter_of_forall_notMem fun n _ ↦ by
      rw [Set.mem_Ioi, not_lt]; dsimp [N]
      rw [example4Walk_all_true n]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have htop_ge : 3 / 20 ≤ example4Measure.real {ω | firstPositiveTimePos N ω = ⊤} := by
    have h := ENNReal.toReal_mono (measure_ne_top example4Measure _)
      (le_trans three_twentieths_le_example4Measure_all_true (measure_mono hf_sub))
    rwa [ENNReal.toReal_ofReal (by norm_num), ← measureReal_def] at h
  have hmeas := measurableSet_lt_top
    (isStoppingTime_firstPositiveTimePos hN_mart.stronglyAdapted.adapted)
  have hcompl : {ω | firstPositiveTimePos N ω < ⊤}ᶜ = {ω | firstPositiveTimePos N ω = ⊤} := by
    ext ω; simp [lt_top_iff_ne_top]
  have h0 : example4Measure.real {ω | firstPositiveTimePos N ω = ⊤} = 0 := by
    rw [← hcompl, measureReal_compl hmeas, probReal_univ, hprob1, sub_self]
  linarith

end Papers.arxiv_2601_17175
