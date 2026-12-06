module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Roy D. Yates, Marian
   Codreanu, Hamid R. Sadjadpour, "Age Dispersion and Higher-Order AoI in Status Update
   Systems", arXiv:2608.01006 (v1), https://arxiv.org/abs/2608.01006. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Papers.arxiv_2608_01006.MG11Preemption
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Poisson Thinning of the M/G/1/1 Preemption Clock

This module formalizes Poisson $\theta$-thinning of the preemption arrival stream for the
M/G/1/1 queue with probabilistic preemption from *Age Dispersion and Higher-Order AoI in Status
Update Systems* (arXiv:2608.01006v1), together with reusable measurability lemmas for stopping
times and random finite sums, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_01006.measurable_sInf_nat_set`,
  `Papers.arxiv_2608_01006.measurable_finset_range_sum`,
  `Papers.arxiv_2608_01006.measurable_pi_eval_at`: measurability lemmas for first-hitting times
  and random-horizon sums and evaluations.
* `Papers.arxiv_2608_01006.bernoulliBoolMeasure`,
  `Papers.arxiv_2608_01006.mg11PreemptStreamLaw`,
  `Papers.arxiv_2608_01006.mg11FirstPreemptIdx`,
  `Papers.arxiv_2608_01006.mg11ThinnedClock`,
  `Papers.arxiv_2608_01006.hasLaw_mg11ThinnedClock_expMeasure`: Poisson $\theta$-thinning of an
  i.i.d. stream of $\mathrm{Exp}(\lambda)$ inter-event clocks marked by $\mathrm{Bernoulli}(\theta)$
  preemption indicators, proving via characteristic functions that the first accepted preemption
  clock has law $\mathrm{Exp}(\lambda\theta)$.

## Source correspondence

* Section II-B (`Age_Dispersion.tex:253-293`), Eq. (9) ->
  `bernoulliBoolMeasure`, `mg11PreemptStreamLaw`, `mg11FirstPreemptIdx`, `mg11ThinnedClock`,
  `hasLaw_mg11ThinnedClock_expMeasure`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real Function
open scoped Topology ENNReal

namespace Papers.arxiv_2608_01006

/-! ### Reusable Measurability Helpers -/

/-- The first-hitting index `x ↦ sInf {m : ℕ | P x m}` is measurable whenever each level set
`{x | P x m}` is measurable. -/
theorem measurable_sInf_nat_set {α : Type*} [MeasurableSpace α]
    {P : α → ℕ → Prop} (hP : ∀ m, MeasurableSet {x | P x m}) :
    Measurable (fun x ↦ sInf {m : ℕ | P x m}) := by
  refine measurable_to_countable fun y ↦ ?_
  generalize sInf {m : ℕ | P y m} = n
  have hsucc : ∀ k : ℕ, (fun x ↦ sInf {m : ℕ | P x m}) ⁻¹' {k + 1} =
      {x | P x (k + 1)} ∩ ⋂ j ∈ Finset.range (k + 1), {x | ¬ P x j} := by
    intro k
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      Finset.mem_range]
    refine ⟨fun h ↦ ?_, fun ⟨hk, hlt⟩ ↦ ?_⟩
    · have hne : {m : ℕ | P x m}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        simp [hemp] at h
      refine ⟨h ▸ Nat.sInf_mem hne, fun j hj hPj ↦ ?_⟩
      have hle : k + 1 ≤ j := h ▸ Nat.sInf_le hPj
      omega
    · refine le_antisymm (Nat.sInf_le hk) (le_csInf ⟨k + 1, hk⟩ fun m hm ↦ ?_)
      by_contra hlt'
      push Not at hlt'
      exact hlt m hlt' hm
  cases n with
  | zero =>
    have hzero : (fun x ↦ sInf {m : ℕ | P x m}) ⁻¹' {0} =
        (⋃ k : ℕ, (fun x ↦ sInf {m : ℕ | P x m}) ⁻¹' {k + 1})ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      generalize sInf {m : ℕ | P x m} = m
      cases m <;> simp
    rw [hzero]
    refine (MeasurableSet.iUnion fun k ↦ ?_).compl
    rw [hsucc k]
    exact (hP (k + 1)).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hP j).compl)
  | succ k =>
    rw [hsucc k]
    exact (hP (k + 1)).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hP j).compl)

/-- A random-horizon sum `x ↦ ∑ m ∈ Finset.range (g x + 1), f m x` is measurable when `g` and
each summand `f m` are measurable. -/
theorem measurable_finset_range_sum {α : Type*} [MeasurableSpace α]
    {g : α → ℕ} (hg : Measurable g) {f : ℕ → α → ℝ} (hf : ∀ m, Measurable (f m)) :
    Measurable (fun x ↦ ∑ m ∈ Finset.range (g x + 1), f m x) := by
  intro s hs
  have heq : (fun x ↦ ∑ m ∈ Finset.range (g x + 1), f m x) ⁻¹' s =
      ⋃ n : ℕ, (g ⁻¹' {n} ∩ (fun x ↦ ∑ m ∈ Finset.range (n + 1), f m x) ⁻¹' s) := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    (hg (MeasurableSet.singleton n)).inter ((Finset.measurable_fun_sum _ fun m _ ↦ hf m) hs)

/-- Evaluating a sequence of measurable maps `f x : ℕ → β` at a measurable random index `g x`
produces a measurable map. -/
theorem measurable_pi_eval_at {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → ℕ} (hg : Measurable g) {f : α → ℕ → β} (hf : ∀ m, Measurable (fun x ↦ f x m)) :
    Measurable (fun x ↦ f x (g x)) := by
  intro s hs
  have heq : (fun x ↦ f x (g x)) ⁻¹' s = ⋃ n : ℕ, (g ⁻¹' {n} ∩ (fun x ↦ f x n) ⁻¹' s) := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦ (hg (MeasurableSet.singleton n)).inter ((hf n) hs)

/-- Derivative geometric series $\sum_{n=0}^{\infty} n q^{n-1} = (1 - q)^{-2}$ for $0 \le q < 1$. -/
theorem hasSum_nat_mul_geom_pred {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * q ^ (n - 1)) ((1 - q)⁻¹ ^ 2) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_mul, sub_zero, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel]
  have hval : q / (1 - q) ^ 2 + (1 - q)⁻¹ = (1 - q)⁻¹ ^ 2 := by
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp; ring
  rw [← hval]
  convert (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
    (hasSum_geometric_of_lt_one hq0 hq1) using 1
  ext k; ring

/-- Second-order binomial geometric series
$\sum_{n=0}^{\infty} \binom{n}{2} q^{n-2} = (1 - q)^{-3}$ for $0 \le q < 1$. -/
theorem hasSum_choose_two_mul_geom_sub_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ ((n * (n - 1) / 2 : ℕ) : ℝ) * q ^ (n - 2)) ((1 - q)⁻¹ ^ 3) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hs0 := (hasSum_geometric_of_lt_one hq0 hq1).summable
  have hs1 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hs2 := summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hsum2_eq : (∑' k : ℕ, (k : ℝ) ^ 2 * q ^ k) = q * (1 + q) / (1 - q) ^ 3 := by
    have hshift : (∑' n : ℕ, (n : ℝ) ^ 2 * q ^ n) =
        ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * q ^ (k + 1) := by
      rw [hs2.tsum_eq_zero_add]; simp
    have hexp : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * q ^ (k + 1)) =
        (fun k : ℕ ↦ q * ((k : ℝ) ^ 2 * q ^ k) + (2 * q) * ((k : ℝ) * q ^ k) + q * q ^ k) := by
      ext k; rw [pow_succ]; ring
    rw [hexp, ((hs2.mul_left q).add (hs1.mul_left (2 * q))).tsum_add (hs0.mul_left q),
      (hs2.mul_left q).tsum_add (hs1.mul_left (2 * q)),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).tsum_eq,
      tsum_geometric_of_lt_one hq0 hq1] at hshift
    set S2 := ∑' k : ℕ, (k : ℝ) ^ 2 * q ^ k
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    have hlin : (1 - q) * S2 = q * (2 * (q / (1 - q) ^ 2) + (1 - q)⁻¹) := by linarith
    calc S2 = ((1 - q) * S2) / (1 - q) := by field_simp
      _ = (q * (2 * (q / (1 - q) ^ 2) + (1 - q)⁻¹)) / (1 - q) := by rw [hlin]
      _ = q * (1 + q) / (1 - q) ^ 3 := by field_simp; ring
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_div,
    CharP.cast_eq_zero, zero_mul, add_zero, tsub_self, Nat.mul_zero, Nat.add_sub_cancel, sub_zero]
  have hcast : ∀ k : ℕ, (((k + 2) * (k + 1) / 2 : ℕ) : ℝ) * q ^ k =
      (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * q ^ k) + (3 / 2 : ℝ) * ((k : ℝ) * q ^ k) + 1 * q ^ k := by
    intro k
    have hdvd : 2 ∣ (k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
    have hnat : (((k + 2) * (k + 1) / 2 : ℕ) : ℝ) * 2 = ((k + 2) * (k + 1) : ℕ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    push_cast at hnat
    have hcoe : (((k + 2) * (k + 1) / 2 : ℕ) : ℝ) =
        (1 / 2 : ℝ) * (k : ℝ) ^ 2 + (3 / 2 : ℝ) * (k : ℝ) + 1 := by linarith
    rw [hcoe]; ring
  have hcomb : HasSum
      (fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * q ^ k) +
        (3 / 2 : ℝ) * ((k : ℝ) * q ^ k) + 1 * q ^ k)
      ((1 / 2 : ℝ) * (q * (1 + q) / (1 - q) ^ 3) +
        (3 / 2 : ℝ) * (q / (1 - q) ^ 2) + 1 * (1 - q)⁻¹) := by
    rw [← hsum2_eq]
    exact ((hs2.hasSum.mul_left (1 / 2 : ℝ)).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (3 / 2 : ℝ))).add
      ((hasSum_geometric_of_lt_one hq0 hq1).mul_left 1)
  have hval : (1 / 2 : ℝ) * (q * (1 + q) / (1 - q) ^ 3) +
      (3 / 2 : ℝ) * (q / (1 - q) ^ 2) + 1 * (1 - q)⁻¹ = (1 - q)⁻¹ ^ 3 := by
    have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    field_simp; ring
  rw [← hval]
  convert hcomb using 1
  ext k; exact hcast k

/-- An a.e. nonnegative measurable function whose set integrals over a countable a.e. partition
`E n` equal a summable nonnegative sequence `a n` is integrable with integral `∑' n, a n`. -/
theorem integrable_and_integral_eq_tsum_of_ae_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : ℕ → Set α} (hEm : ∀ n, MeasurableSet (E n))
    (hEd : Pairwise (Disjoint on E)) (hEu : μ (⋃ n, E n)ᶜ = 0)
    {f : α → ℝ} (hfm : Measurable f) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hfi : ∀ n, IntegrableOn f (E n) μ)
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hsum : Summable a)
    (hint_n : ∀ n, ∫ x in E n, f x ∂μ = a n) :
    Integrable f μ ∧ ∫ x, f x ∂μ = ∑' n, a n := by
  have hlint_piece : ∀ n, ∫⁻ x in E n, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (a n) :=
    fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (ae_restrict_of_ae hf0), hint_n n]
  have hlint_top : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ := by
    rw [← lintegral_add_compl _ (MeasurableSet.iUnion hEm),
      setLIntegral_measure_zero _ _ hEu, add_zero, lintegral_iUnion hEm hEd]
    simp_rw [hlint_piece]
    rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsum]
    exact ENNReal.ofReal_lt_top
  have hint : Integrable f μ :=
    ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hf0).mpr hlint_top⟩
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl (MeasurableSet.iUnion hEm) hint,
    setIntegral_measure_zero _ hEu, add_zero, integral_iUnion hEm hEd hint.integrableOn]
  simp_rw [hint_n]

/-- Expectation of a finite coordinate product under an i.i.d. infinite product measure factors as
the product of marginal expectations. -/
theorem integral_finset_range_prod_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ)
    {f : ℕ → α → ℝ} (hf : ∀ m, Measurable (f m)) :
    (∫ seq : ℕ → α, (∏ m ∈ Finset.range (n + 1), f m (seq m))
      ∂Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      ∏ m ∈ Finset.range (n + 1), ∫ a : α, f m a ∂μ := by
  have hindep_coord : iIndepFun (fun m (seq : ℕ → α) ↦ seq m)
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hindep_f : iIndepFun (fun (i : Fin (n + 1)) (seq : ℕ → α) ↦ f i.1 (seq i.1))
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    (hindep_coord.precomp Fin.val_injective).comp (fun i a ↦ f i.1 a) (fun i ↦ hf i.1)
  have hprod_fn : (fun seq : ℕ → α ↦ ∏ m ∈ Finset.range (n + 1), f m (seq m)) =
      ∏ i : Fin (n + 1), (fun seq : ℕ → α ↦ f i.1 (seq i.1)) := by
    ext seq; simp only [Finset.prod_apply, ← Fin.prod_univ_eq_prod_range]
  rw [hprod_fn, hindep_f.integral_prod_eq_prod_integral
    fun i ↦ ((hf i.1).comp (measurable_pi_apply i.1)).aestronglyMeasurable,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← integral_map (measurable_pi_apply i.1).aemeasurable (hf i.1).aestronglyMeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i.1]

/-! ### Section 1: Poisson $\theta$-Thinning of the Preemption Clock -/

/-- Bernoulli probability measure on `Bool` assigning probability $\theta$ to `true` and
$1 - \theta$ to `false`. -/
@[nolint defsWithUnderscore]
noncomputable def bernoulliBoolMeasure (theta : ℝ) : Measure Bool :=
  ENNReal.ofReal theta • Measure.dirac true + ENNReal.ofReal (1 - theta) • Measure.dirac false

/-- Definitional expansion of `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (theta : ℝ) :
    bernoulliBoolMeasure theta =
      ENNReal.ofReal theta • Measure.dirac true +
        ENNReal.ofReal (1 - theta) • Measure.dirac false := by rfl

/-- For $0 \le \theta \le 1$, `bernoulliBoolMeasure theta` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {theta : ℝ} (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure theta) where
  measure_univ := by
    rw [bernoulliBoolMeasure_def]
    simp [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1)]

/-- Measure of `{true}` under `bernoulliBoolMeasure theta`. -/
@[simp]
theorem bernoulliBoolMeasure_singleton_true (theta : ℝ) :
    bernoulliBoolMeasure theta {true} = ENNReal.ofReal theta := by
  simp [bernoulliBoolMeasure_def]

/-- Measure of `{false}` under `bernoulliBoolMeasure theta`. -/
@[simp]
theorem bernoulliBoolMeasure_singleton_false (theta : ℝ) :
    bernoulliBoolMeasure theta {false} = ENNReal.ofReal (1 - theta) := by
  simp [bernoulliBoolMeasure_def]

/-- Real-valued measure of `{true}` under `bernoulliBoolMeasure theta` for $0 \le \theta$. -/
@[simp]
theorem bernoulliBoolMeasure_real_singleton_true {theta : ℝ} (ht0 : 0 ≤ theta) :
    (bernoulliBoolMeasure theta).real {true} = theta := by
  simp [Measure.real, ENNReal.toReal_ofReal ht0]

/-- Real-valued measure of `{false}` under `bernoulliBoolMeasure theta` for $\theta \le 1$. -/
@[simp]
theorem bernoulliBoolMeasure_real_singleton_false {theta : ℝ} (ht1 : theta ≤ 1) :
    (bernoulliBoolMeasure theta).real {false} = 1 - theta := by
  simp [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]

/-- Product law on `ℕ → ℝ × Bool` of an i.i.d. sequence of potential Poisson arrival intervals
with rate $\lambda$ paired with independent $\mathrm{Bernoulli}(\theta)$ preemption decisions. -/
@[nolint defsWithUnderscore]
noncomputable def mg11PreemptStreamLaw (lam theta : ℝ) : Measure (ℕ → ℝ × Bool) :=
  Measure.infinitePi (fun _ ↦ (expMeasure lam).prod (bernoulliBoolMeasure theta))

/-- Definitional expansion of `mg11PreemptStreamLaw`. -/
theorem mg11PreemptStreamLaw_def (lam theta : ℝ) :
    mg11PreemptStreamLaw lam theta =
      Measure.infinitePi (fun _ ↦ (expMeasure lam).prod (bernoulliBoolMeasure theta)) := by rfl

/-- For $\lambda > 0$ and $0 \le \theta \le 1$, `mg11PreemptStreamLaw lam theta` is a probability
measure. -/
theorem isProbabilityMeasure_mg11PreemptStreamLaw {lam theta : ℝ}
    (hlam : 0 < lam) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    IsProbabilityMeasure (mg11PreemptStreamLaw lam theta) := by
  have : IsProbabilityMeasure (expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (bernoulliBoolMeasure theta) :=
    isProbabilityMeasure_bernoulliBoolMeasure ht0 ht1
  rw [mg11PreemptStreamLaw_def]
  infer_instance

/-- Index of the first accepted preemption event in a marked arrival stream `u : ℕ → ℝ × Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def mg11FirstPreemptIdx (u : ℕ → ℝ × Bool) : ℕ :=
  sInf {m : ℕ | (u m).2 = true}

/-- Definitional expansion of `mg11FirstPreemptIdx`. -/
theorem mg11FirstPreemptIdx_def (u : ℕ → ℝ × Bool) :
    mg11FirstPreemptIdx u = sInf {m : ℕ | (u m).2 = true} := by rfl

/-- Total elapsed clock until the first accepted preemption event in `u : ℕ → ℝ × Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def mg11ThinnedClock (u : ℕ → ℝ × Bool) : ℝ :=
  ∑ m ∈ Finset.range (mg11FirstPreemptIdx u + 1), (u m).1

/-- Definitional expansion of `mg11ThinnedClock`. -/
theorem mg11ThinnedClock_def (u : ℕ → ℝ × Bool) :
    mg11ThinnedClock u = ∑ m ∈ Finset.range (mg11FirstPreemptIdx u + 1), (u m).1 := by rfl

private def firstTrueEvent {α : Type*} (p : α → ℕ → Bool) (n : ℕ) : Set α :=
  {x | p x n = true ∧ ∀ k < n, p x k = false}

private lemma measurableSet_firstTrueEvent {α : Type*} [MeasurableSpace α]
    {p : α → ℕ → Bool} (hp : ∀ m, Measurable (fun x ↦ p x m)) (n : ℕ) :
    MeasurableSet (firstTrueEvent p n) := by
  have heq : firstTrueEvent p n =
      {x | p x n = true} ∩ ⋂ k ∈ Finset.range n, {x | p x k = false} := by
    ext x
    simp [firstTrueEvent, Finset.mem_range]
  rw [heq]
  exact ((hp n) (MeasurableSet.singleton true)).inter
    (Finset.measurableSet_biInter _ fun k _ ↦ (hp k) (MeasurableSet.singleton false))

private lemma pairwise_disjoint_firstTrueEvent {α : Type*} (p : α → ℕ → Bool) :
    Pairwise (Disjoint on firstTrueEvent p) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro x hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have := hxn.2 m hlt
    rw [hxm.1] at this
    cases this
  · have := hxm.2 n hgt
    rw [hxn.1] at this
    cases this

private lemma sInf_eq_of_firstTrueEvent {α : Type*} {p : α → ℕ → Bool} {x : α} {n : ℕ}
    (hx : x ∈ firstTrueEvent p n) :
    sInf {m : ℕ | p x m = true} = n := by
  refine le_antisymm (Nat.sInf_le hx.1) (le_csInf ⟨n, hx.1⟩ fun m hm ↦ ?_)
  by_contra hlt
  push Not at hlt
  have := hx.2 m hlt
  rw [hm] at this
  cases this

/-- `mg11FirstPreemptIdx` is measurable. -/
theorem measurable_mg11FirstPreemptIdx : Measurable mg11FirstPreemptIdx :=
  measurable_sInf_nat_set fun m ↦
    (measurable_snd.comp (measurable_pi_apply m)) (MeasurableSet.singleton true)

/-- `mg11ThinnedClock` is measurable. -/
theorem measurable_mg11ThinnedClock : Measurable mg11ThinnedClock :=
  measurable_finset_range_sum measurable_mg11FirstPreemptIdx fun m ↦
    measurable_fst.comp (measurable_pi_apply m)

/-- If `X m` are independent under a measure `μ` and a measurable event `S` has
constant measure `q < 1`, then the event `⋂ m, X m ⁻¹' S` has measure zero. -/
theorem measure_iInter_preimage_eq_zero_of_iIndepFun {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {X : ℕ → α → β}
    (hX : iIndepFun X μ) {S : Set β} (hS : MeasurableSet S)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hprob : ∀ m, μ (X m ⁻¹' S) = ENNReal.ofReal q) :
    μ (⋂ m : ℕ, X m ⁻¹' S) = 0 := by
  have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (q ^ N)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun N ↦ ?_)
  have hsubN : (⋂ m : ℕ, X m ⁻¹' S) ⊆ ⋂ i : Fin N, X i.1 ⁻¹' S :=
    fun x hx ↦ mem_iInter.mpr fun i ↦ mem_iInter.mp hx i.1
  calc μ (⋂ m : ℕ, X m ⁻¹' S)
      ≤ μ (⋂ i : Fin N, X i.1 ⁻¹' S) := measure_mono hsubN
    _ = ∏ i : Fin N, μ (X i.1 ⁻¹' S) :=
        (hX.precomp Fin.val_injective).meas_iInter fun i ↦ ⟨S, hS, rfl⟩
    _ = ENNReal.ofReal (q ^ N) := by simp [hprob, ENNReal.ofReal_pow hq0]

private lemma measure_compl_iUnion_firstTrueEvent_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : α → ℕ → Bool}
    (hp_indep : iIndepFun (fun m x ↦ p x m) μ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hp_false : ∀ m, μ {x | p x m = false} = ENNReal.ofReal q) :
    μ (⋃ n : ℕ, firstTrueEvent p n)ᶜ = 0 := by
  have hsub_all : (⋃ n : ℕ, firstTrueEvent p n)ᶜ ⊆ ⋂ m : ℕ, (fun x ↦ p x m) ⁻¹' {false} := by
    intro x hx
    simp only [mem_compl_iff, mem_iUnion, not_exists, mem_iInter, mem_preimage,
      mem_singleton_iff] at hx ⊢
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases htm : p x m = true
      · exfalso; exact hx m ⟨htm, fun k hk ↦ ih k hk⟩
      · cases hpm : p x m <;> simp_all
  exact measure_mono_null hsub_all
    (measure_iInter_preimage_eq_zero_of_iIndepFun hp_indep (MeasurableSet.singleton false)
      hq0 hq1 hp_false)

private lemma measureReal_firstTrueEvent_coin {theta : ℝ} (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1)
    (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure theta)).real
      (firstTrueEvent (fun b : ℕ → Bool ↦ b) n) = (1 - theta) ^ n * theta := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure theta) :=
    isProbabilityMeasure_bernoulliBoolMeasure ht0 ht1
  set P := Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure theta)
  have hindep : iIndepFun (fun m (b : ℕ → Bool) ↦ b m) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have heq : firstTrueEvent (fun b : ℕ → Bool ↦ b) n =
      ⋂ i : Fin (n + 1), (fun b : ℕ → Bool ↦ b i.1) ⁻¹' {if i.1 = n then true else false} := by
    ext b
    simp only [firstTrueEvent, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff,
      Fin.forall_iff, Nat.lt_succ_iff]
    refine ⟨fun ⟨hn, hlt⟩ i hi ↦ ?_, fun h ↦ ⟨?_, fun k hk ↦ ?_⟩⟩
    · rcases eq_or_lt_of_le hi with rfl | hlt'
      · simp [hn]
      · simp [hlt'.ne, hlt i hlt']
    · simpa using h n le_rfl
    · simpa [hk.ne] using h k hk.le
  rw [Measure.real, heq,
    (hindep.precomp Fin.val_injective).meas_iInter
      (fun i ↦ ⟨{if i.1 = n then true else false}, MeasurableSet.singleton _, rfl⟩)]
  have hterm : ∀ i : Fin (n + 1),
      P ((fun b : ℕ → Bool ↦ b i.1) ⁻¹' {if i.1 = n then true else false}) =
        ENNReal.ofReal (if i.1 = n then theta else 1 - theta) := by
    intro i
    have hmap := Measure.infinitePi_map_eval
      (fun _ : ℕ ↦ bernoulliBoolMeasure theta) i.1
    rw [← Measure.map_apply (measurable_pi_apply i.1) (MeasurableSet.singleton _), hmap]
    split_ifs <;> simp
  simp only [hterm, Fin.prod_univ_castSucc, Fin.val_last, ↓reduceIte, Fin.val_castSucc]
  have hne : ∀ i : Fin n, i.1 ≠ n := fun i ↦ i.2.ne
  simp only [hne, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr ht1),
    ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr ht1) n),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht1) n) ht0)]

private lemma integral_cexp_sum_expMeasure {lam t : ℝ} (hlam : 0 < lam) (N : ℕ) :
    (∫ x : ℕ → ℝ, Complex.exp (t * (∑ m ∈ Finset.range N, x m) * Complex.I)
      ∂Measure.infinitePi (fun _ : ℕ ↦ expMeasure lam)) =
      (charFun (expMeasure lam) t) ^ N := by
  have : IsProbabilityMeasure (expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  set P := Measure.infinitePi (fun _ : ℕ ↦ expMeasure lam)
  have hindep_coord : iIndepFun (fun m (x : ℕ → ℝ) ↦ x m) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  let g : Fin N → ℝ → ℂ := fun _ y ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)
  have hg_meas : ∀ i : Fin N, Measurable (g i) := fun _ ↦
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const)
  have hindep_exp : iIndepFun (fun (i : Fin N) (x : ℕ → ℝ) ↦ g i (x i.1)) P :=
    (hindep_coord.precomp Fin.val_injective).comp g hg_meas
  have hprod_fn : (fun x : ℕ → ℝ ↦ Complex.exp (t * (∑ m ∈ Finset.range N, x m) * Complex.I)) =
      ∏ i : Fin N, (fun x : ℕ → ℝ ↦ g i (x i.1)) := by
    ext x
    simp only [g, Finset.prod_apply, ← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum,
      Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hprod_fn, hindep_exp.integral_prod_eq_prod_integral
    fun i ↦ (hg_meas i |>.comp (measurable_pi_apply i.1)).aestronglyMeasurable]
  have hterm : ∀ i : Fin N, P[fun x : ℕ → ℝ ↦ g i (x i.1)] = charFun (expMeasure lam) t := by
    intro i
    have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure lam) i.1
    rw [charFun_apply_real, ← hmap,
      integral_map (measurable_pi_apply i.1).aemeasurable (hg_meas i).aestronglyMeasurable]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private abbrev PreemptSlot : Bool → Type
  | true => ℝ
  | false => Bool

private instance instMeasurableSpacePreemptSlot : (b : Bool) → MeasurableSpace (PreemptSlot b)
  | true => inferInstance
  | false => inferInstance

private def preemptSlotMeasure (lam theta : ℝ) : (b : Bool) → Measure (PreemptSlot b)
  | true => expMeasure lam
  | false => bernoulliBoolMeasure theta

private lemma isProbabilityMeasure_preemptSlotMeasure {lam theta : ℝ}
    (hlam : 0 < lam) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) (b : Bool) :
    IsProbabilityMeasure (preemptSlotMeasure lam theta b) := by
  cases b
  · exact isProbabilityMeasure_bernoulliBoolMeasure ht0 ht1
  · exact ProbabilityTheory.isProbabilityMeasure_expMeasure hlam

private lemma preemptStreamLaw_eq_map_prod {lam theta : ℝ}
    (hlam : 0 < lam) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure lam)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure theta))).map
      (fun (p : (ℕ → ℝ) × (ℕ → Bool)) (m : ℕ) ↦ (p.1 m, p.2 m)) =
      mg11PreemptStreamLaw lam theta := by
  have : IsProbabilityMeasure (expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (bernoulliBoolMeasure theta) :=
    isProbabilityMeasure_bernoulliBoolMeasure ht0 ht1
  have : ∀ b : Bool, IsProbabilityMeasure (preemptSlotMeasure lam theta b) :=
    isProbabilityMeasure_preemptSlotMeasure hlam ht0 ht1
  set Px := Measure.infinitePi (fun _ : ℕ ↦ expMeasure lam)
  set Pb := Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure theta)
  let μp : (p : (m : ℕ) × Bool) → Measure (PreemptSlot p.2) :=
    fun p ↦ preemptSlotMeasure lam theta p.2
  let Q := Measure.infinitePi μp
  let Q_nested := Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (preemptSlotMeasure lam theta))
  let fX : (∀ p : (m : ℕ) × Bool, PreemptSlot p.2) → (ℕ → ℝ) := fun ω m ↦ ω ⟨m, true⟩
  let fB : (∀ p : (m : ℕ) × Bool, PreemptSlot p.2) → (ℕ → Bool) := fun ω m ↦ ω ⟨m, false⟩
  have hfX_meas : Measurable fX :=
    Measurable.of_eval fun m ↦ measurable_pi_apply (⟨m, true⟩ : (m : ℕ) × Bool)
  have hfB_meas : Measurable fB :=
    Measurable.of_eval fun m ↦ measurable_pi_apply (⟨m, false⟩ : (m : ℕ) × Bool)
  have hindep_all : iIndepFun (fun (p : (m : ℕ) × Bool) ω ↦ ω p) Q :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hQ_nested_map : Q_nested.map (fun η (p : (m : ℕ) × Bool) ↦ η p.1 p.2) = Q := by
    have hind : iIndepFun (fun (p : (m : ℕ) × Bool) η ↦ η p.1 p.2) Q_nested :=
      @iIndepFun_uncurry_infinitePi ℕ (fun _ ↦ Bool) (fun _ ↦ PreemptSlot) _
        (fun _ ↦ PreemptSlot) _ (fun _ _ ↦ id) (fun _ ↦ preemptSlotMeasure lam theta) _
        (fun _ _ ↦ measurable_id)
    refine (hind.map_fun_eq_infinitePi_map
      (fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))).trans ?_
    congr 1
    funext p
    have hcomp : (fun η : ℕ → ∀ b : Bool, PreemptSlot b ↦ η p.1 p.2) =
        (fun f : ∀ b : Bool, PreemptSlot b ↦ f p.2) ∘
          (fun η : ℕ → ∀ b : Bool, PreemptSlot b ↦ η p.1) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply p.2) (measurable_pi_apply p.1),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hQ_map_stream : Q.map (fun ω (m : ℕ) ↦ (ω ⟨m, true⟩, ω ⟨m, false⟩)) =
      mg11PreemptStreamLaw lam theta := by
    let g1 : (∀ p : (m : ℕ) × Bool, PreemptSlot p.2) → (ℕ → ℝ × Bool) :=
      fun ω (m : ℕ) ↦ (ω ⟨m, true⟩, ω ⟨m, false⟩)
    let g2 : (ℕ → ∀ b : Bool, PreemptSlot b) → (∀ p : (m : ℕ) × Bool, PreemptSlot p.2) :=
      fun η p ↦ η p.1 p.2
    have hg1 : Measurable g1 :=
      Measurable.of_eval fun m ↦
        (measurable_pi_apply (⟨m, true⟩ : (m : ℕ) × Bool)).prodMk
          (measurable_pi_apply (⟨m, false⟩ : (m : ℕ) × Bool))
    have hg2 : Measurable g2 :=
      Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    rw [← hQ_nested_map, Measure.map_map hg1 hg2]
    have hindep_m : iIndepFun (fun m η ↦ (η m true, η m false)) Q_nested :=
      (iIndepFun_infinitePi fun _ ↦ measurable_id).comp
        (fun _ (f : ∀ b : Bool, PreemptSlot b) ↦ (f true, f false))
        (fun _ ↦ (measurable_pi_apply true).prodMk (measurable_pi_apply false))
    refine (hindep_m.map_fun_eq_infinitePi_map
      (fun m ↦ ((measurable_pi_apply true).prodMk (measurable_pi_apply false)).comp
        (measurable_pi_apply m))).trans ?_
    rw [mg11PreemptStreamLaw_def]
    congr 1
    funext m
    rw [← Measure.map_map
      ((measurable_pi_apply true).prodMk (measurable_pi_apply false)) (measurable_pi_apply m),
      Measure.infinitePi_map_eval,
      Measure.infinitePi_map_eval_prod (by decide : true ≠ false)]
    rfl
  let S : Set ((m : ℕ) × Bool) := {p | p.2 = true}
  let T : Set ((m : ℕ) × Bool) := {p | p.2 = false}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro ⟨m, b⟩ h1 h2
    simp only [S, T, mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    cases h2
  have hindep_sum : IndepFun fX fB Q := by
    have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi μp hST
    have hX_eq : fX = (fun r (m : ℕ) ↦ r ⟨(⟨m, true⟩ : (m : ℕ) × Bool), rfl⟩) ∘ S.domRestrict := rfl
    have hB_eq : fB =
        (fun r (m : ℕ) ↦ r ⟨(⟨m, false⟩ : (m : ℕ) × Bool), rfl⟩) ∘ T.domRestrict := rfl
    rw [hX_eq, hB_eq]
    exact hdom.comp
      (Measurable.of_eval fun m ↦ measurable_pi_apply (⟨(⟨m, true⟩ : (m : ℕ) × Bool), rfl⟩ : S))
      (Measurable.of_eval fun m ↦ measurable_pi_apply (⟨(⟨m, false⟩ : (m : ℕ) × Bool), rfl⟩ : T))
  have hX_law : Q.map fX = Px := by
    have hX_ind : iIndepFun (fun m ω ↦ ω ⟨m, true⟩) Q :=
      hindep_all.precomp (g := fun m : ℕ ↦ (⟨m, true⟩ : (m : ℕ) × Bool))
        (fun a b h ↦ by injection h)
    refine (hX_ind.map_fun_eq_infinitePi_map
      (fun m ↦ measurable_pi_apply (⟨m, true⟩ : (m : ℕ) × Bool))).trans ?_
    congr 1
    funext m
    exact Measure.infinitePi_map_eval μp ⟨m, true⟩
  have hB_law : Q.map fB = Pb := by
    have hB_ind : iIndepFun (fun m ω ↦ ω ⟨m, false⟩) Q :=
      hindep_all.precomp (g := fun m : ℕ ↦ (⟨m, false⟩ : (m : ℕ) × Bool))
        (fun a b h ↦ by injection h)
    refine (hB_ind.map_fun_eq_infinitePi_map
      (fun m ↦ measurable_pi_apply (⟨m, false⟩ : (m : ℕ) × Bool))).trans ?_
    congr 1
    funext m
    exact Measure.infinitePi_map_eval μp ⟨m, false⟩
  have hQ_pair : Q.map (fun ω ↦ (fX ω, fB ω)) = Px.prod Pb := by
    rw [← hX_law, ← hB_law]
    exact (indepFun_iff_map_prod_eq_prod_map_map hfX_meas.aemeasurable hfB_meas.aemeasurable).mp
      hindep_sum
  have hmeas_pair : Measurable (fun (p : (ℕ → ℝ) × (ℕ → Bool)) (m : ℕ) ↦ (p.1 m, p.2 m)) :=
    Measurable.of_eval fun m ↦
      (measurable_pi_apply m |>.comp measurable_fst).prodMk
        (measurable_pi_apply m |>.comp measurable_snd)
  rw [← hQ_pair, Measure.map_map hmeas_pair (hfX_meas.prodMk hfB_meas)]
  exact hQ_map_stream

/-- **Poisson $\theta$-Thinning Theorem**: If potential preemption arrivals occur according to a
Poisson process of rate $\lambda > 0$ (i.i.d. $\mathrm{Exp}(\lambda)$ inter-arrival times) and each
arrival independently triggers a preemption with probability $\theta \in (0, 1]$, then the elapsed
time until the first accepted preemption has distribution $\mathrm{Exp}(\lambda\theta)$. -/
theorem hasLaw_mg11ThinnedClock_expMeasure {lam theta : ℝ}
    (hlam : 0 < lam) (ht0 : 0 < theta) (ht1 : theta ≤ 1) :
    HasLaw mg11ThinnedClock (expMeasure (lam * theta)) (mg11PreemptStreamLaw lam theta) := by
  have : IsProbabilityMeasure (expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (bernoulliBoolMeasure theta) :=
    isProbabilityMeasure_bernoulliBoolMeasure ht0.le ht1
  have : IsProbabilityMeasure (mg11PreemptStreamLaw lam theta) :=
    isProbabilityMeasure_mg11PreemptStreamLaw hlam ht0.le ht1
  have : IsProbabilityMeasure (expMeasure (lam * theta)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (mul_pos hlam ht0)
  refine ⟨measurable_mg11ThinnedClock.aemeasurable, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  set Px := Measure.infinitePi (fun _ : ℕ ↦ expMeasure lam)
  set Pb := Measure.infinitePi (fun _ : ℕ ↦ bernoulliBoolMeasure theta)
  let pairStream : (ℕ → ℝ) × (ℕ → Bool) → (ℕ → ℝ × Bool) := fun p m ↦ (p.1 m, p.2 m)
  have hmeas_pair : Measurable pairStream :=
    Measurable.of_eval fun m ↦
      (measurable_pi_apply m |>.comp measurable_fst).prodMk
        (measurable_pi_apply m |>.comp measurable_snd)
  let ψ : ℝ → ℂ := fun y ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)
  have hψ_meas : Measurable ψ :=
    Complex.continuous_exp.measurable.comp
      ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const)
  have hchar_lhs : charFun ((mg11PreemptStreamLaw lam theta).map mg11ThinnedClock) t =
      ∫ b : ℕ → Bool, (charFun (expMeasure lam) t) ^ (sInf {m : ℕ | b m = true} + 1) ∂Pb := by
    rw [← preemptStreamLaw_eq_map_prod hlam ht0.le ht1,
      Measure.map_map measurable_mg11ThinnedClock hmeas_pair, charFun_apply_real]
    change ∫ y, ψ y ∂((Px.prod Pb).map (mg11ThinnedClock ∘ pairStream)) = _
    rw [integral_map (measurable_mg11ThinnedClock.comp hmeas_pair).aemeasurable
      hψ_meas.aestronglyMeasurable]
    have hint_prod : Integrable
        (fun p : (ℕ → ℝ) × (ℕ → Bool) ↦ ψ (mg11ThinnedClock (pairStream p))) (Px.prod Pb) := by
      refine Integrable.of_bound
        ((hψ_meas.comp (measurable_mg11ThinnedClock.comp hmeas_pair)).aestronglyMeasurable) 1
        (ae_of_all _ fun p ↦ ?_)
      have hre : ((t : ℂ) * (mg11ThinnedClock (pairStream p) : ℂ) * Complex.I).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have h_fub : (∫ p : (ℕ → ℝ) × (ℕ → Bool), ψ (mg11ThinnedClock (pairStream p)) ∂(Px.prod Pb)) =
        ∫ b : ℕ → Bool, ∫ x : ℕ → ℝ, ψ (mg11ThinnedClock (pairStream (x, b))) ∂Px ∂Pb :=
      integral_prod_symm _ hint_prod
    change ∫ p, ψ (mg11ThinnedClock (pairStream p)) ∂(Px.prod Pb) = _
    rw [h_fub]
    refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
    exact integral_cexp_sum_expMeasure hlam (sInf {m : ℕ | b m = true} + 1)
  rw [hchar_lhs]
  set φ : ℂ := charFun (expMeasure lam) t
  have hφ_norm : ‖φ‖ ≤ 1 := norm_charFun_le_one t
  let E : ℕ → Set (ℕ → Bool) := firstTrueEvent (fun b : ℕ → Bool ↦ b)
  have hEm : ∀ n, MeasurableSet (E n) := fun n ↦ measurableSet_firstTrueEvent measurable_pi_apply n
  have hEd : Pairwise (Disjoint on E) := pairwise_disjoint_firstTrueEvent _
  have hEu : Pb (⋃ n : ℕ, E n)ᶜ = 0 := by
    refine measure_compl_iUnion_firstTrueEvent_eq_zero
      (TauCeti.Probability.iIndepFun_eval_infinitePi _)
      (sub_nonneg.mpr ht1) (sub_lt_self 1 ht0) fun m ↦ ?_
    have hpre : {b : ℕ → Bool | b m = false} = (fun b : ℕ → Bool ↦ b m) ⁻¹' {false} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply m) (MeasurableSet.singleton false),
      Measure.infinitePi_map_eval]
    exact bernoulliBoolMeasure_singleton_false theta
  have hint_b : Integrable (fun b : ℕ → Bool ↦ φ ^ (sInf {m : ℕ | b m = true} + 1)) Pb := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun b ↦ ?_)
    · have hsInf_meas : Measurable (fun b : ℕ → Bool ↦ sInf {m : ℕ | b m = true}) :=
        measurable_sInf_nat_set fun m ↦
          show MeasurableSet ((fun b : ℕ → Bool ↦ b m) ⁻¹' {true}) from
            (measurable_pi_apply m) (MeasurableSet.singleton true)
      exact Measurable.aestronglyMeasurable
        ((Measurable.const_pow measurable_id _).comp (hsInf_meas.add_const 1))
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hφ_norm
  rw [← integral_add_compl (MeasurableSet.iUnion hEm) hint_b,
    setIntegral_measure_zero _ hEu, add_zero,
    integral_iUnion hEm hEd hint_b.integrableOn]
  have hterm : ∀ n : ℕ,
      (∫ b in E n, φ ^ (sInf {m : ℕ | b m = true} + 1) ∂Pb) =
        ((1 - theta) ^ n * theta : ℂ) * φ ^ (n + 1) := by
    intro n
    have hcongr : EqOn (fun b : ℕ → Bool ↦ φ ^ (sInf {m : ℕ | b m = true} + 1))
        (fun _ ↦ φ ^ (n + 1)) (E n) := by
      intro b hb
      dsimp only
      rw [sInf_eq_of_firstTrueEvent hb]
    rw [setIntegral_congr_fun (hEm n) hcongr, setIntegral_const,
      measureReal_firstTrueEvent_coin ht0.le ht1 n, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  simp_rw [hterm]
  have hrewrite : (fun n : ℕ ↦ ((1 - theta) ^ n * theta : ℂ) * φ ^ (n + 1)) =
      (fun n : ℕ ↦ ((theta : ℂ) * φ) * ((1 - (theta : ℂ)) * φ) ^ n) := by
    ext n
    rw [mul_pow, pow_succ]
    ring
  rw [hrewrite, tsum_mul_left]
  have hgeom_norm : ‖(1 - (theta : ℂ)) * φ‖ < 1 := by
    rw [norm_mul]
    have h1 : (1 - (theta : ℂ)) = ((1 - theta : ℝ) : ℂ) := by simp
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
    calc (1 - theta) * ‖φ‖ ≤ (1 - theta) * 1 :=
          mul_le_mul_of_nonneg_left hφ_norm (sub_nonneg.mpr ht1)
      _ < 1 := by linarith
  rw [tsum_geometric_of_norm_lt_one hgeom_norm]
  have hφ_eq : φ = (lam : ℂ) / ((lam : ℂ) - Complex.I * (t : ℂ)) :=
    TauCeti.Probability.charFun_expMeasure hlam t
  rw [hφ_eq, TauCeti.Probability.charFun_expMeasure (mul_pos hlam ht0) t]
  have hden1 : (lam : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.zero_re] at hre
    linarith
  have hden2 : (lam : ℂ) * (theta : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.I_re, zero_mul, Complex.I_im, sub_self, Complex.zero_re] at hre
    have hlt : 0 < lam * theta := mul_pos hlam ht0
    linarith
  have hden3 : 1 - (1 - (theta : ℂ)) * ((lam : ℂ) / ((lam : ℂ) - Complex.I * (t : ℂ))) ≠ 0 := by
    intro h0
    apply hden2
    have hmul : ((lam : ℂ) - Complex.I * (t : ℂ)) *
        (1 - (1 - (theta : ℂ)) * ((lam : ℂ) / ((lam : ℂ) - Complex.I * (t : ℂ)))) =
        (lam : ℂ) * (theta : ℂ) - Complex.I * (t : ℂ) := by
      field_simp
      ring
    rw [← hmul, h0, mul_zero]
  push_cast
  field_simp
  ring

end Papers.arxiv_2608_01006
