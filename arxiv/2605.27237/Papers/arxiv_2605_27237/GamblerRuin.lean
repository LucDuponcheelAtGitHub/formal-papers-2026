module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taehoon Kim, Sigrún Andradóttir, Seong-Hee Kim,
and Yuwei Zhou, "Feasibility Determination for Subjective Probability Constraints",
arXiv:2605.27237 (v2), https://arxiv.org/abs/2605.27237. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.MarkovChain.RandomWalk

import PaperLib.Probability.CoveringHittingTimes.TailBounds

/-!
# Trinomial Gambler's Ruin, Dummy Bernoulli Variables, and Stopping Times

Sequential Bernoulli feasibility determination compares binary observations `Y_n ∈ {0, 1}` with
success probability `p ∈ [0, 1]` against dummy binary indicators `I_n = 𝟙_{U_n ≤ h}` driven by
independent uniform random numbers `U_n` at threshold `h ∈ (0, 1)`. The cumulative difference
`S(r) = ∑_{n < r} (Y_n - I_n)` evolves on `ℤ` as a homogeneous lazy nearest-neighbor random walk
stepping by `+1` with probability `p * (1 - h)`, by `-1` with probability `(1 - p) * h`, and by `0`
with probability `p * h + (1 - p) * (1 - h)`.

We formalize the thresholded dummy Bernoulli indicator `dummyBernoulli` and its
uniform-to-Bernoulli law; the trinomial increment measure `trinomialStepMeasure` and lazy walk
kernel `trinomialWalkKernel`; finite expected exit times, almost-sure absorption, closed-form
two-barrier absorption probabilities (`berfLowerAbsorptionFormula`, including degenerate boundary
cases `p ∈ {0, 1}`), and closed-form expected stopping times (`berfExpectedStoppingFormula`); and
the realization of the partial-sum monitoring process on arbitrary probability spaces `(Ω, P)`.

## Main declarations

* `dummyBernoulli`, `dummyBernoulli_mono_threshold`, `isUniform_Ioo_iff_Icc`,
  `hasLaw_dummyBernoulli`: thresholded dummy Bernoulli indicator variable, threshold monotonicity,
  and uniform-to-Bernoulli law.
* `trinomialStepMeasure`, `trinomialWalkKernel`, `integral_trinomialWalkKernel_apply`,
  `hasLaw_sub_bernoulli_trinomialStepMeasure`, `pos_add_trinomial_rates`: trinomial step law, lazy
  integer walk kernel, one-step expectation formula, and law of the difference of independent
  Bernoulli variables.
* `meanSetHittingTime_trinomialWalkKernel_two_rays_ne_top`,
  `hittingAfter_trinomialWalkKernel_two_rays_ne_top`, `berfLowerAbsorptionFormula`,
  `berfLowerAbsorptionFormula_eq_piecewise`, `monotoneOn_pow_div_one_add_pow`,
  `hitBeforeProb_trinomialWalkKernel_lower`, `hitBeforeProb_trinomialWalkKernel_upper`,
  `hitBeforeProb_trinomialWalkKernel_lower_of_eq_zero`,
  `hitBeforeProb_trinomialWalkKernel_upper_of_eq_one`: finite exit, closed-form two-barrier
  absorption probabilities, odds-ratio monotonicity, and boundary `p ∈ {0, 1}` laws.
* `berfExpectedStoppingFormula`, `berfExpectedStoppingFormula_of_ne_simplified`,
  `toReal_meanSetHittingTime_trinomialWalkKernel`,
  `toReal_meanSetHittingTime_trinomialWalkKernel_shifted`: closed-form expected two-barrier
  stopping times from `0` between `±H` and from `H` between `0` and `2H`.
* `iIndepFun_sub_dummyBernoulli`, `hasLaw_partialSums_sub_dummyBernoulli`,
  `ae_finite_exit_partialSums_sub_dummyBernoulli`,
  `measureReal_lower_absorption_partialSums_sub_dummyBernoulli`,
  `measureReal_upper_absorption_partialSums_sub_dummyBernoulli`,
  `toReal_lintegral_hittingAfter_partialSums_sub_dummyBernoulli`: sequential process realization
  and two-barrier exit laws on general probability spaces `(Ω, P)`.

## Source correspondence

`BRFRecycleFeasibility_arXiv2.tex` (`arXiv:2605.27237v2`):
* Algorithm 1 (Section 3.1) and Equation (7) (Section 4.1): `dummyBernoulli`,
  `dummyBernoulli_mono_threshold`, `isUniform_Ioo_iff_Icc`, `hasLaw_dummyBernoulli`,
  `hasLaw_dummyBernoulli_of_isUniform_Ioo`.
* Lemma 1 and Equation (6) (Section 4.1): `trinomialStepMeasure`, `trinomialWalkKernel`,
  `hasLaw_sub_bernoulli_trinomialStepMeasure`, `pos_add_trinomial_rates`,
  `berfLowerAbsorptionFormula`, `berfLowerAbsorptionFormula_eq_piecewise`,
  `one_sub_berfLowerAbsorptionFormula`, `monotoneOn_pow_div_one_add_pow`,
  `strictMonoOn_pow_div_one_add_pow`, `hitBeforeProb_trinomialWalkKernel_lower`,
  `hitBeforeProb_trinomialWalkKernel_upper`, `hitBeforeProb_trinomialWalkKernel_lower_of_eq_zero`,
  `hitBeforeProb_trinomialWalkKernel_upper_of_eq_one`, `hasLaw_partialSums_sub_dummyBernoulli`,
  `ae_finite_exit_partialSums_sub_dummyBernoulli`,
  `measureReal_lower_absorption_partialSums_sub_dummyBernoulli`,
  `measureReal_upper_absorption_partialSums_sub_dummyBernoulli`.
* Section 5.1 and Equation (10): `berfExpectedStoppingFormula`,
  `berfExpectedStoppingFormula_of_ne_simplified`, `toReal_meanSetHittingTime_trinomialWalkKernel`,
  `toReal_meanSetHittingTime_trinomialWalkKernel_pair`,
  `toReal_meanSetHittingTime_trinomialWalkKernel_shifted`,
  `lintegral_hittingAfter_partialSums_sub_dummyBernoulli_ne_top`,
  `toReal_lintegral_hittingAfter_partialSums_sub_dummyBernoulli`.
-/

public section

namespace Papers.arxiv_2605_27237

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### 1. Thresholded dummy Bernoulli indicator variable and uniform law -/

section DummyBernoulli

/-- The **dummy Bernoulli indicator variable** associated with `u : Ω → ℝ` and threshold `h : ℝ`,
taking integer value `1` when `u ω ≤ h` and `0` otherwise. -/
noncomputable def dummyBernoulli {Ω : Type*} (u : Ω → ℝ) (h : ℝ) (ω : Ω) : ℤ := by
  classical exact if u ω ≤ h then 1 else 0

/-- Definitional indicator expansion of `dummyBernoulli`. -/
theorem dummyBernoulli_def {Ω : Type*} (u : Ω → ℝ) (h : ℝ) (ω : Ω) :
    dummyBernoulli u h ω = (u ⁻¹' Set.Iic h).indicator 1 ω := by
  classical simp [dummyBernoulli, Set.indicator]

/-- Conditional `if`-expression form of `dummyBernoulli` under decidability. -/
theorem dummyBernoulli_ite {Ω : Type*} (u : Ω → ℝ) (h : ℝ) (ω : Ω) [Decidable (u ω ≤ h)] :
    dummyBernoulli u h ω = if u ω ≤ h then 1 else 0 := by
  classical simp only [dummyBernoulli]; split_ifs <;> rfl

@[simp, grind =]
theorem dummyBernoulli_of_le {Ω : Type*} {u : Ω → ℝ} {h : ℝ} {ω : Ω} (hle : u ω ≤ h) :
    dummyBernoulli u h ω = 1 := by
  rw [dummyBernoulli_def, Set.indicator_of_mem hle, Pi.one_apply]

@[simp, grind =]
theorem dummyBernoulli_of_lt {Ω : Type*} {u : Ω → ℝ} {h : ℝ} {ω : Ω} (hlt : h < u ω) :
    dummyBernoulli u h ω = 0 := by
  rw [dummyBernoulli_def, Set.indicator_of_notMem (not_le_of_gt hlt)]

/-- Every value of `dummyBernoulli u h` is either `0` or `1`. -/
theorem dummyBernoulli_eq_zero_or_one {Ω : Type*} (u : Ω → ℝ) (h : ℝ) (ω : Ω) :
    dummyBernoulli u h ω = 0 ∨ dummyBernoulli u h ω = 1 :=
  (le_or_gt (u ω) h).elim (fun hle ↦ Or.inr (dummyBernoulli_of_le hle))
    (fun hlt ↦ Or.inl (dummyBernoulli_of_lt hlt))

/-- `dummyBernoulli u h` is everywhere nonnegative. -/
theorem dummyBernoulli_nonneg {Ω : Type*} (u : Ω → ℝ) (h : ℝ) (ω : Ω) :
    0 ≤ dummyBernoulli u h ω := by
  rcases dummyBernoulli_eq_zero_or_one u h ω with h0 | h1 <;> omega

/-- `dummyBernoulli u h` never exceeds `1`. -/
theorem dummyBernoulli_le_one {Ω : Type*} (u : Ω → ℝ) (h : ℝ) (ω : Ω) :
    dummyBernoulli u h ω ≤ 1 := by
  rcases dummyBernoulli_eq_zero_or_one u h ω with h0 | h1 <;> omega

/-- **Common-random-number threshold monotonicity.** Driven by the same real outcome `u ω`, raising
the threshold from `h₁` to `h₂` (`h₁ ≤ h₂`) can only increase `dummyBernoulli u · ω`. -/
theorem dummyBernoulli_mono_threshold {Ω : Type*} (u : Ω → ℝ) {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂)
    (ω : Ω) : dummyBernoulli u h₁ ω ≤ dummyBernoulli u h₂ ω := by
  rcases le_or_gt (u ω) h₁ with h1 | h1
  · rw [dummyBernoulli_of_le h1, dummyBernoulli_of_le (h1.trans hle)]
  · rw [dummyBernoulli_of_lt h1]; exact dummyBernoulli_nonneg u h₂ ω

/-- Measurability of `dummyBernoulli u h` from measurability of `u`. -/
@[fun_prop]
theorem measurable_dummyBernoulli {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℝ} (hu : Measurable u)
    (h : ℝ) : Measurable (dummyBernoulli u h) :=
  funext (dummyBernoulli_def u h) ▸ measurable_const.indicator (measurableSet_Iic.preimage hu)

/-- Because `(0, 1)` and `[0, 1]` differ only by the Lebesgue-null boundary `{0, 1}`, uniformity on
`Set.Ioo (0 : ℝ) 1` and uniformity on `Set.Icc (0 : ℝ) 1` are equivalent. -/
theorem isUniform_Ioo_iff_Icc {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℝ} {P : Measure Ω} :
    MeasureTheory.pdf.IsUniform u (Set.Ioo (0 : ℝ) 1) P ↔
      MeasureTheory.pdf.IsUniform u (Set.Icc (0 : ℝ) 1) P := by
  simp only [MeasureTheory.pdf.IsUniform, ProbabilityTheory.cond, measure_congr Ioo_ae_eq_Icc,
    Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- **Bernoulli law of a thresholded `[0, 1]`-uniform random variable.** If `u : Ω → ℝ` is uniformly
distributed on `Set.Icc (0 : ℝ) 1` under `P`, then for every threshold `h : unitInterval`,
`dummyBernoulli u (h : ℝ)` has law `bernoulliMeasure (1 : ℤ) 0 h` under `P`. -/
theorem hasLaw_dummyBernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : Ω → ℝ}
    (hu : MeasureTheory.pdf.IsUniform u (Set.Icc (0 : ℝ) 1) P) (h : unitInterval) :
    HasLaw (dummyBernoulli u (h : ℝ)) (bernoulliMeasure (1 : ℤ) 0 h) P := by
  have hvol1 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have := hu.isProbabilityMeasure (by simp [hvol1]) (by simp [hvol1])
  let s : Set Ω := u ⁻¹' Set.Iic (h : ℝ)
  have hs : NullMeasurableSet s P := hu.aemeasurable.nullMeasurable measurableSet_Iic
  have hind := hasLaw_indicator_one_bernoulliMeasure (M := ℤ) hs
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic (h : ℝ) = Set.Icc (0 : ℝ) (h : ℝ) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun ⟨⟨hx0, _⟩, hxh⟩ ↦ ⟨hx0, hxh⟩, fun ⟨hx0, hxh⟩ ↦ ⟨⟨hx0, hxh.trans h.2.2⟩, hxh⟩⟩
  have hPs : P s = ENNReal.ofReal (h : ℝ) := by
    rw [hu.measure_preimage measurableSet_Iic, hinter, hvol1, div_one, Real.volume_Icc, sub_zero]
  have hp_eq : (⟨P.real s, by simp⟩ : unitInterval) = h := by
    ext; simp [measureReal_def, hPs, ENNReal.toReal_ofReal h.2.1]
  rwa [hp_eq, show s.indicator (1 : Ω → ℤ) = dummyBernoulli u (h : ℝ) from
    funext fun ω ↦ (dummyBernoulli_def u (h : ℝ) ω).symm] at hind

/-- **Bernoulli law of a thresholded `(0, 1)`-uniform random variable.** -/
theorem hasLaw_dummyBernoulli_of_isUniform_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → ℝ} (hu : MeasureTheory.pdf.IsUniform u (Set.Ioo (0 : ℝ) 1) P) (h : unitInterval) :
    HasLaw (dummyBernoulli u (h : ℝ)) (bernoulliMeasure (1 : ℤ) 0 h) P :=
  hasLaw_dummyBernoulli (isUniform_Ioo_iff_Icc.mp hu) h

end DummyBernoulli

/-! ### 2. Trinomial increment measure and lazy integer random walk kernel -/

section TrinomialWalk

/-- The **trinomial increment measure** on `ℤ` with upward jump weight `qPos` at `1`, downward jump
weight `qNeg` at `-1`, and holding weight `1 - qPos - qNeg` at `0`. -/
noncomputable def trinomialStepMeasure (qPos qNeg : ℝ) : Measure ℤ :=
  ENNReal.ofReal qPos • Measure.dirac 1 +
    ENNReal.ofReal qNeg • Measure.dirac (-1) +
    ENNReal.ofReal (1 - qPos - qNeg) • Measure.dirac 0

/-- Unfolding equation for `trinomialStepMeasure`. -/
theorem trinomialStepMeasure_def (qPos qNeg : ℝ) :
    trinomialStepMeasure qPos qNeg =
      ENNReal.ofReal qPos • Measure.dirac 1 +
        ENNReal.ofReal qNeg • Measure.dirac (-1) +
        ENNReal.ofReal (1 - qPos - qNeg) • Measure.dirac 0 := by rfl

/-- `trinomialStepMeasure qPos qNeg` is a finite measure on `ℤ` for all real parameters. -/
instance instIsFiniteMeasureTrinomialStepMeasure (qPos qNeg : ℝ) :
    IsFiniteMeasure (trinomialStepMeasure qPos qNeg) :=
  ⟨by simp [trinomialStepMeasure_def, ENNReal.add_lt_top]⟩

@[simp, grind =]
theorem trinomialStepMeasure_apply_one (qPos qNeg : ℝ) :
    trinomialStepMeasure qPos qNeg {1} = ENNReal.ofReal qPos := by simp [trinomialStepMeasure_def]

@[simp, grind =]
theorem trinomialStepMeasure_apply_neg_one (qPos qNeg : ℝ) :
    trinomialStepMeasure qPos qNeg {-1} = ENNReal.ofReal qNeg := by simp [trinomialStepMeasure_def]

@[simp, grind =]
theorem trinomialStepMeasure_apply_zero (qPos qNeg : ℝ) :
    trinomialStepMeasure qPos qNeg {0} = ENNReal.ofReal (1 - qPos - qNeg) := by
  simp [trinomialStepMeasure_def]

/-- When `0 ≤ qPos`, `0 ≤ qNeg`, and `qPos + qNeg ≤ 1`, `trinomialStepMeasure qPos qNeg` is a
probability measure on `ℤ`. -/
theorem isProbabilityMeasure_trinomialStepMeasure {qPos qNeg : ℝ} (hqPos : 0 ≤ qPos)
    (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) :
    IsProbabilityMeasure (trinomialStepMeasure qPos qNeg) := by
  refine ⟨?_⟩
  rw [trinomialStepMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hqPos hqNeg,
    ← ENNReal.ofReal_add (add_nonneg hqPos hqNeg) (by linarith)]
  ring_nf; exact ENNReal.ofReal_one

/-- Bochner expectation of any `f : ℤ → ℝ` under `trinomialStepMeasure qPos qNeg`. -/
theorem integral_trinomialStepMeasure {qPos qNeg : ℝ} (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg)
    (hsum : qPos + qNeg ≤ 1) (f : ℤ → ℝ) :
    ∫ b, f b ∂trinomialStepMeasure qPos qNeg =
      qPos * f 1 + qNeg * f (-1) + (1 - qPos - qNeg) * f 0 := by
  have h1 : Integrable f (ENNReal.ofReal qPos • Measure.dirac (1 : ℤ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal qNeg • Measure.dirac (-1 : ℤ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable f (ENNReal.ofReal (1 - qPos - qNeg) • Measure.dirac (0 : ℤ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [trinomialStepMeasure_def, integral_add_measure (h1.add_measure h2) h3,
    integral_add_measure h1 h2]
  simp [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hqPos,
    ENNReal.toReal_ofReal hqNeg, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - qPos - qNeg)]

/-- The **lazy integer random walk kernel** on `ℤ` with increment law `trinomialStepMeasure`. -/
noncomputable def trinomialWalkKernel (qPos qNeg : ℝ) : Kernel ℤ ℤ :=
  (trinomialStepMeasure qPos qNeg).additiveWalk

/-- Unfolding equation for `trinomialWalkKernel`. -/
theorem trinomialWalkKernel_def (qPos qNeg : ℝ) :
    trinomialWalkKernel qPos qNeg = (trinomialStepMeasure qPos qNeg).additiveWalk := by rfl

@[simp, grind =]
theorem trinomialWalkKernel_apply_add_one (qPos qNeg : ℝ) (z : ℤ) :
    trinomialWalkKernel qPos qNeg z {z + 1} = ENNReal.ofReal qPos := by
  rw [trinomialWalkKernel_def, Measure.additiveWalk_apply' _ z (measurableSet_singleton _),
    show (fun b : ℤ ↦ z + b) ⁻¹' {z + 1} = {1} by ext; simp, trinomialStepMeasure_apply_one]

@[simp, grind =]
theorem trinomialWalkKernel_apply_sub_one (qPos qNeg : ℝ) (z : ℤ) :
    trinomialWalkKernel qPos qNeg z {z - 1} = ENNReal.ofReal qNeg := by
  rw [trinomialWalkKernel_def, Measure.additiveWalk_apply' _ z (measurableSet_singleton _),
    show (fun b : ℤ ↦ z + b) ⁻¹' {z - 1} = {-1} by ext; simp; omega,
    trinomialStepMeasure_apply_neg_one]

@[simp, grind =]
theorem trinomialWalkKernel_apply_self (qPos qNeg : ℝ) (z : ℤ) :
    trinomialWalkKernel qPos qNeg z {z} = ENNReal.ofReal (1 - qPos - qNeg) := by
  rw [trinomialWalkKernel_def, Measure.additiveWalk_apply' _ z (measurableSet_singleton _),
    show (fun b : ℤ ↦ z + b) ⁻¹' {z} = {0} by ext; simp, trinomialStepMeasure_apply_zero]

/-- When `0 ≤ qPos`, `0 ≤ qNeg`, and `qPos + qNeg ≤ 1`, `trinomialWalkKernel qPos qNeg` is a Markov
kernel on `ℤ`. -/
theorem isMarkovKernel_trinomialWalkKernel {qPos qNeg : ℝ} (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg)
    (hsum : qPos + qNeg ≤ 1) : IsMarkovKernel (trinomialWalkKernel qPos qNeg) := by
  have := isProbabilityMeasure_trinomialStepMeasure hqPos hqNeg hsum
  rw [trinomialWalkKernel_def]; infer_instance

/-- For any `p : unitInterval` and `0 ≤ h ≤ 1`, `trinomialWalkKernel (p * (1 - h)) ((1 - p) * h)`
is a Markov kernel on `ℤ`. -/
theorem isMarkovKernel_trinomialWalkKernel_of_mem_Icc (p : unitInterval) {h : ℝ} (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) :
    IsMarkovKernel (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h)) :=
  isMarkovKernel_trinomialWalkKernel (mul_nonneg p.2.1 (sub_nonneg.mpr hh1))
    (mul_nonneg (sub_nonneg.mpr p.2.2) hh0) (by nlinarith [p.2.1, p.2.2])

/-- One-step Bochner transition expectation of `trinomialWalkKernel qPos qNeg` at state `z : ℤ`. -/
theorem integral_trinomialWalkKernel_apply {qPos qNeg : ℝ} (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg)
    (hsum : qPos + qNeg ≤ 1) (z : ℤ) (f : ℤ → ℝ) :
    ∫ y, f y ∂trinomialWalkKernel qPos qNeg z =
      qPos * f (z + 1) + qNeg * f (z - 1) + (1 - qPos - qNeg) * f z := by
  rw [trinomialWalkKernel_def, Measure.additiveWalk_apply,
    integral_map Measurable.of_discrete.aemeasurable
      StronglyMeasurable.of_discrete.aestronglyMeasurable,
    integral_trinomialStepMeasure hqPos hqNeg hsum]
  simp [sub_eq_add_neg]

/-- **Law of the difference of independent Bernoulli variables.** If `Y, I : Ω → ℤ` are independent
under `P` with laws `bernoulliMeasure 1 0 p` and `bernoulliMeasure 1 0 h` (`p, h : unitInterval`),
then `fun ω ↦ Y ω - I ω` has law `trinomialStepMeasure (p * (1 - h)) ((1 - p) * h)` under `P`. -/
theorem hasLaw_sub_bernoulli_trinomialStepMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y I : Ω → ℤ} {p h : unitInterval} (hIndep : IndepFun Y I P)
    (hY : HasLaw Y (bernoulliMeasure 1 0 p) P) (hI : HasLaw I (bernoulliMeasure 1 0 h) P) :
    HasLaw (fun ω ↦ Y ω - I ω)
      (trinomialStepMeasure ((p : ℝ) * (1 - (h : ℝ))) ((1 - (p : ℝ)) * (h : ℝ))) P := by
  have := hY.isProbabilityMeasure
  have hcoe : ∀ q : unitInterval,
      ((unitInterval.toNNReal q : NNReal) : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := fun _ ↦
    ENNReal.ofReal_coe_nnreal.symm
  have hmap : HasLaw (fun q : ℤ × ℤ ↦ q.1 - q.2)
      (trinomialStepMeasure ((p : ℝ) * (1 - (h : ℝ))) ((1 - (p : ℝ)) * (h : ℝ)))
      ((bernoulliMeasure 1 0 p).prod (bernoulliMeasure 1 0 h)) := by
    refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
    rw [lintegral_map hg Measurable.of_discrete,
      lintegral_prod _ Measurable.of_discrete.aemeasurable]
    simp only [bernoulliMeasure_def, trinomialStepMeasure_def, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac, ENNReal.smul_def, smul_eq_mul, sub_self, sub_zero,
      zero_sub, hcoe, unitInterval.coe_symm_eq]
    rw [show 1 - (p : ℝ) * (1 - (h : ℝ)) - (1 - (p : ℝ)) * (h : ℝ) =
        (p : ℝ) * (h : ℝ) + (1 - (p : ℝ)) * (1 - (h : ℝ)) by ring,
      ENNReal.ofReal_add (mul_nonneg p.2.1 h.2.1)
        (mul_nonneg (sub_nonneg.mpr p.2.2) (sub_nonneg.mpr h.2.2)),
      ENNReal.ofReal_mul p.2.1, ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2),
      ENNReal.ofReal_mul p.2.1, ENNReal.ofReal_mul (sub_nonneg.mpr p.2.2)]
    ring
  exact hmap.fun_comp (hIndep.hasLaw_prod hY hI)

/-- **Strict positivity of the combined trinomial step rate.** For any `p : unitInterval` (including
`p = 0` and `p = 1`) and any `0 < h < 1`, the rates `qPos = p * (1 - h)` and `qNeg = (1 - p) * h`
satisfy `0 ≤ qPos`, `0 ≤ qNeg`, `qPos + qNeg ≤ 1`, and `0 < qPos + qNeg`. -/
theorem pos_add_trinomial_rates (p : unitInterval) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    0 ≤ (p : ℝ) * (1 - h) ∧ 0 ≤ (1 - (p : ℝ)) * h ∧
      (p : ℝ) * (1 - h) + (1 - (p : ℝ)) * h ≤ 1 ∧
      0 < (p : ℝ) * (1 - h) + (1 - (p : ℝ)) * h :=
  ⟨mul_nonneg p.2.1 (by linarith), mul_nonneg (sub_nonneg.mpr p.2.2) hh0.le,
    by nlinarith [p.2.1, p.2.2], by by_cases hp : (p : ℝ) ≤ 1 / 2 <;> nlinarith [p.2.1, p.2.2]⟩

/-- For `p, h : unitInterval`, `trinomialStepMeasure (p * (1 - h)) ((1 - p) * h)` is a probability
measure. -/
instance instIsProbabilityMeasureTrinomialStepMeasureUnitInterval (p h : unitInterval) :
    IsProbabilityMeasure
      (trinomialStepMeasure ((p : ℝ) * (1 - (h : ℝ))) ((1 - (p : ℝ)) * (h : ℝ))) :=
  isProbabilityMeasure_trinomialStepMeasure (mul_nonneg p.2.1 (sub_nonneg.mpr h.2.2))
    (mul_nonneg (sub_nonneg.mpr p.2.2) h.2.1) (by nlinarith [p.2.1, p.2.2, h.2.1, h.2.2])

/-- For `p, h : unitInterval`, `trinomialWalkKernel (p * (1 - h)) ((1 - p) * h)` is a Markov
kernel. -/
instance instIsMarkovKernelTrinomialWalkKernelUnitInterval (p h : unitInterval) :
    IsMarkovKernel (trinomialWalkKernel ((p : ℝ) * (1 - (h : ℝ))) ((1 - (p : ℝ)) * (h : ℝ))) :=
  isMarkovKernel_trinomialWalkKernel_of_mem_Icc p h.2.1 h.2.2

end TrinomialWalk

/-! ### 3. Two-barrier absorption probabilities and expected stopping times -/

section TwoBarrierExit

private lemma ae_lazy_steps_trinomialWalkKernel {qPos qNeg : ℝ} (hqPos : 0 ≤ qPos)
    (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) (x : ℤ) :
    ∀ᵐ ω ∂@markovChainLaw ℤ _ (Measure.dirac x) (trinomialWalkKernel qPos qNeg)
        (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum),
      ω 0 = x ∧ ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1 ∨ ω (n + 1) = ω n := by
  let inst := isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum
  refine Filter.Eventually.and (markovChainLaw_dirac_ae_apply_zero _ x) ?_
  rw [ae_all_iff]; intro n
  let s : Set (ℤ × ℤ) := {q | q.2 = q.1 + 1 ∨ q.2 = q.1 - 1 ∨ q.2 = q.1}
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  change ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (trinomialWalkKernel qPos qNeg),
    (ω n, ω (n + 1)) ∈ s
  rw [ae_iff]
  change markovChainLaw (Measure.dirac x) (trinomialWalkKernel qPos qNeg)
    ((fun ω : ℕ → ℤ ↦ (ω n, ω (n + 1))) ⁻¹' sᶜ) = 0
  rw [← Measure.map_apply (by fun_prop) hs.compl, markovChainLaw_map_pair_succ,
    Measure.compProd_apply hs.compl]
  have hzero : ∀ z : ℤ, (trinomialWalkKernel qPos qNeg) z (Prod.mk z ⁻¹' s)ᶜ = 0 := fun z ↦ by
    rw [trinomialWalkKernel_def, Measure.additiveWalk_apply' _ z MeasurableSet.of_discrete,
      trinomialStepMeasure_def]
    let T : Set ℤ := (fun b : ℤ ↦ z + b) ⁻¹' (Prod.mk z ⁻¹' s)ᶜ
    have h1 : (1 : ℤ) ∉ T := by simp [T, s]
    have h2 : (-1 : ℤ) ∉ T := by simp [T, s, sub_eq_add_neg]
    have h0 : (0 : ℤ) ∉ T := by simp [T, s]
    change (ENNReal.ofReal qPos • Measure.dirac (1 : ℤ) +
      ENNReal.ofReal qNeg • Measure.dirac (-1 : ℤ) +
      ENNReal.ofReal (1 - qPos - qNeg) • Measure.dirac (0 : ℤ)) T = 0
    simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, h1, h2, h0]
  simp_rw [Set.preimage_compl, hzero, lintegral_zero]

private lemma hittingAfter_Ici_eq_singleton_of_lazy {b : ℤ} {ω : ℕ → ℤ} (h0 : ω 0 ≤ b)
    (hstep : ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1 ∨ ω (n + 1) = ω n) :
    hittingAfter (fun k w ↦ w k) (Set.Ici b) 0 ω = hittingAfter (fun k w ↦ w k) {b} 0 ω := by
  refine le_antisymm
    (hittingAfter_apply_anti _ 0 ω (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl))) ?_
  induction h : hittingAfter (fun k w ↦ w k) (Set.Ici b) 0 ω using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    have hm_mem : b ≤ ω m := by
      have hm' := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → ℤ) ↦ w k)
        (s := Set.Ici b) (n := 0) (ω := ω) (by simp [h])
      rwa [h] at hm'
    refine hittingAfter_le_of_mem (u := fun k (w : ℕ → ℤ) ↦ w k) (Nat.zero_le m) ?_
    rw [Set.mem_singleton_iff]
    cases m with
    | zero => exact le_antisymm h0 hm_mem
    | succ k =>
      have hnot : ¬ hittingAfter (fun j w ↦ w j) (Set.Ici b) 0 ω ≤ WithTop.some k := by
        rw [h]; exact not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
      rw [hittingAfter_le_iff (i := k)] at hnot; push Not at hnot
      have hk_lt : ω k < b := lt_of_not_ge (hnot k ⟨Nat.zero_le k, le_rfl⟩)
      rcases hstep k with hk1 | hk2 | hk3 <;> omega

private lemma hittingAfter_Iic_eq_singleton_of_lazy {a : ℤ} {ω : ℕ → ℤ} (h0 : a ≤ ω 0)
    (hstep : ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1 ∨ ω (n + 1) = ω n) :
    hittingAfter (fun k w ↦ w k) (Set.Iic a) 0 ω = hittingAfter (fun k w ↦ w k) {a} 0 ω := by
  have hneg := hittingAfter_Ici_eq_singleton_of_lazy (b := -a) (ω := fun k ↦ -ω k) (by omega)
    fun n ↦ (hstep n).elim (fun _ ↦ Or.inr (Or.inl (by omega))) fun h ↦
      h.elim (fun _ ↦ Or.inl (by omega)) fun _ ↦ Or.inr (Or.inr (by omega))
  have h1 : hittingAfter (fun k (w : ℕ → ℤ) ↦ w k) (Set.Ici (-a)) 0 (fun k ↦ -ω k) =
      hittingAfter (fun k w ↦ w k) (Set.Iic a) 0 ω := by
    apply WithTop.eq_of_forall_le_coe_iff; intro m
    simp only [hittingAfter_le_iff, Set.mem_Ici, Set.mem_Iic]
    exact exists_congr fun j ↦ and_congr_right fun _ ↦ ⟨by omega, by omega⟩
  have h2 : hittingAfter (fun k (w : ℕ → ℤ) ↦ w k) {-a} 0 (fun k ↦ -ω k) =
      hittingAfter (fun k w ↦ w k) {a} 0 ω := by
    apply WithTop.eq_of_forall_le_coe_iff; intro m
    simp only [hittingAfter_le_iff, Set.mem_singleton_iff]
    exact exists_congr fun j ↦ and_congr_right fun _ ↦ ⟨by omega, by omega⟩
  rwa [h1, h2] at hneg

private lemma hittingAfter_two_rays_eq_pair_of_lazy {a b : ℤ} {ω : ℕ → ℤ} (ha : a ≤ ω 0)
    (hb : ω 0 ≤ b)
    (hstep : ∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1 ∨ ω (n + 1) = ω n) :
    hittingAfter (fun k w ↦ w k) (Set.Iic a ∪ Set.Ici b) 0 ω =
      hittingAfter (fun k w ↦ w k) ({a, b} : Set ℤ) 0 ω := by
  rw [Set.insert_eq a {b}, hittingAfter_union, hittingAfter_union,
    hittingAfter_Iic_eq_singleton_of_lazy ha hstep, hittingAfter_Ici_eq_singleton_of_lazy hb hstep]

private lemma mul_measure_singleton_le_lintegral (ν : Measure ℤ) (y₀ : ℤ) (f : ℤ → ℝ≥0∞) :
    ν {y₀} * f y₀ ≤ ∫⁻ y, f y ∂ν := by
  calc ν {y₀} * f y₀ = f y₀ * ν {y₀} := mul_comm _ _
    _ = ∫⁻ y, ({y₀} : Set ℤ).indicator (fun _ ↦ f y₀) y ∂ν :=
        (lintegral_indicator_const (measurableSet_singleton y₀) (f y₀)).symm
    _ ≤ ∫⁻ y, f y ∂ν := lintegral_mono fun y ↦ by by_cases hy : y = y₀ <;> simp [hy]

private lemma pow_le_trinomialWalkKernel_pow_step (qPos qNeg : ℝ) {δ : ℤ} {c : ℝ≥0∞}
    (hstep : ∀ y : ℤ, c ≤ (trinomialWalkKernel qPos qNeg) y {y + δ}) (N : ℕ) (z : ℤ) :
    c ^ N ≤ (trinomialWalkKernel qPos qNeg ^ N) z {z + (N : ℤ) * δ} := by
  induction N with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ N ih =>
    rw [Nat.add_comm N 1, Kernel.pow_add, pow_one, Kernel.comp_apply,
      Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _), Nat.add_comm 1 N,
      pow_succ]
    refine (mul_le_mul ih (hstep (z + (N : ℤ) * δ)) zero_le zero_le).trans ?_
    rw [show (z + (N : ℤ) * δ) + δ = z + ((N + 1 : ℕ) : ℤ) * δ by push_cast; ring]
    exact mul_measure_singleton_le_lintegral ((trinomialWalkKernel qPos qNeg ^ N) z)
      (z + (N : ℤ) * δ) fun y ↦ (trinomialWalkKernel qPos qNeg) y {z + ((N + 1 : ℕ) : ℤ) * δ}

private lemma survival_le_one_sub_of_target_mem {κ : Kernel ℤ ℤ} [IsMarkovKernel κ] {A : Set ℤ}
    (hA : MeasurableSet A) (N : ℕ) (z : ℤ) {c : ℝ≥0∞}
    (htgt : z ∉ A → ∃ y₀ ∈ A, c ≤ (κ ^ N) z {y₀}) :
    markovChainLaw (Measure.dirac z) κ
      {ω | ((N + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω} ≤ 1 - c := by
  by_cases hz : z ∈ A
  · have hsub : {ω : ℕ → ℤ | ((N + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω} ⊆
        (fun ω : ℕ → ℤ ↦ ω 0) ⁻¹' Aᶜ := fun ω hω hmem ↦ by
      have hm0 : N + 1 ≤ 0 := WithTop.coe_le_coe.mp (hω.trans (hittingAfter_le_of_mem le_rfl hmem))
      omega
    calc markovChainLaw (Measure.dirac z) κ
          {ω | ((N + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω}
        ≤ ((markovChainLaw (Measure.dirac z) κ).map (fun ω ↦ ω 0)) Aᶜ := by
          rw [Measure.map_apply (measurable_pi_apply 0) hA.compl]; exact measure_mono hsub
      _ = 0 := by rw [markovChainLaw_map_eval_zero, Measure.dirac_apply' z hA.compl]; simp [hz]
      _ ≤ 1 - c := zero_le
  · obtain ⟨y₀, hy₀A, hc⟩ := htgt hz
    have hsub : {ω : ℕ → ℤ | ((N + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω} ⊆
        (fun ω : ℕ → ℤ ↦ ω N) ⁻¹' ({y₀} : Set ℤ)ᶜ := fun ω hω hmem ↦ by
      have hmN : N + 1 ≤ N := WithTop.coe_le_coe.mp
        (hω.trans (hittingAfter_le_of_mem (Nat.zero_le N) ((show ω N = y₀ from hmem) ▸ hy₀A)))
      omega
    calc markovChainLaw (Measure.dirac z) κ
          {ω | ((N + 1 : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k ω ↦ ω k) A 0 ω}
        ≤ ((markovChainLaw (Measure.dirac z) κ).map (fun ω ↦ ω N)) ({y₀} : Set ℤ)ᶜ := by
          rw [Measure.map_apply (measurable_pi_apply N) MeasurableSet.of_discrete]
          exact measure_mono hsub
      _ = ((κ ^ N) z) ({y₀} : Set ℤ)ᶜ := by
          rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
      _ = 1 - (κ ^ N) z {y₀} := prob_compl_eq_one_sub MeasurableSet.of_discrete
      _ ≤ 1 - c := tsub_le_tsub_left hc 1

private lemma maxHittingTail_trinomialWalkKernel_two_rays_lt_one {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) (hpos : 0 < qPos + qNeg)
    {a b : ℤ} (hab : a < b) :
    ∃ m : ℕ, 0 < m ∧
      @Kernel.maxHittingTail ℤ _ (trinomialWalkKernel qPos qNeg)
        (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) (Set.Iic a ∪ Set.Ici b) m < 1 := by
  let inst := isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab.le)
  have hor : 0 < qPos ∨ 0 < qNeg := by by_contra! h; linarith
  rcases hor with hqPos_pos | hqNeg_pos
  · refine ⟨N + 1, by omega, ?_⟩
    rw [Kernel.maxHittingTail_def]
    refine (iSup_le fun z ↦ survival_le_one_sub_of_target_mem (A := Set.Iic a ∪ Set.Ici b)
      MeasurableSet.of_discrete N z fun hz ↦ ?_).trans_lt
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
        (ENNReal.ofReal_pos.mpr (pow_pos hqPos_pos N)).ne')
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hz
    refine ⟨z + (N : ℤ) * 1, Or.inr (Set.mem_Ici.mpr (by omega)), ?_⟩
    rw [ENNReal.ofReal_pow hqPos]
    exact pow_le_trinomialWalkKernel_pow_step qPos qNeg
      (fun y ↦ (trinomialWalkKernel_apply_add_one qPos qNeg y).ge) N z
  · refine ⟨N + 1, by omega, ?_⟩
    rw [Kernel.maxHittingTail_def]
    refine (iSup_le fun z ↦ survival_le_one_sub_of_target_mem (A := Set.Iic a ∪ Set.Ici b)
      MeasurableSet.of_discrete N z fun hz ↦ ?_).trans_lt
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
        (ENNReal.ofReal_pos.mpr (pow_pos hqNeg_pos N)).ne')
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hz
    refine ⟨z + (N : ℤ) * (-1), Or.inl (Set.mem_Iic.mpr (by omega)), ?_⟩
    rw [ENNReal.ofReal_pow hqNeg]
    exact pow_le_trinomialWalkKernel_pow_step qPos qNeg
      (fun y ↦ (by omega : y + (-1 : ℤ) = y - 1) ▸
        (trinomialWalkKernel_apply_sub_one qPos qNeg y).ge) N z

/-- **Finite expected two-ray exit time for `trinomialWalkKernel`.** Whenever `0 ≤ qPos`,
`0 ≤ qNeg`, `qPos + qNeg ≤ 1`, `0 < qPos + qNeg`, and `a < b`, the expected entrance time of
`trinomialWalkKernel qPos qNeg` into `Set.Iic a ∪ Set.Ici b` is finite (`≠ ⊤`) from every `z : ℤ`.
-/
theorem meanSetHittingTime_trinomialWalkKernel_two_rays_ne_top {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) (hpos : 0 < qPos + qNeg)
    {a b : ℤ} (hab : a < b) (z : ℤ) :
    @Kernel.meanSetHittingTime ℤ _ (trinomialWalkKernel qPos qNeg)
      (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) (Set.Iic a ∪ Set.Ici b) z ≠ ⊤ := by
  let inst := isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum
  obtain ⟨m, hm, hq⟩ := maxHittingTail_trinomialWalkKernel_two_rays_lt_one hqPos hqNeg hsum hpos hab
  exact ((le_iSup ((trinomialWalkKernel qPos qNeg).meanSetHittingTime (Set.Iic a ∪ Set.Ici b)) z)
    |>.trans_lt
      ((trinomialWalkKernel qPos qNeg).iSup_meanSetHittingTime_lt_top_of_maxHittingTail_lt_one
        MeasurableSet.of_discrete hm hq)).ne

/-- **Almost-sure two-ray exit for `trinomialWalkKernel`.** Whenever `0 ≤ qPos`, `0 ≤ qNeg`,
`qPos + qNeg ≤ 1`, `0 < qPos + qNeg`, and `a < b`, trajectories started at any `z : ℤ` enter
`Set.Iic a ∪ Set.Ici b` in finite time almost surely. -/
theorem hittingAfter_trinomialWalkKernel_two_rays_ne_top {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) (hpos : 0 < qPos + qNeg)
    {a b : ℤ} (hab : a < b) (z : ℤ) :
    @markovChainLaw ℤ _ (Measure.dirac z) (trinomialWalkKernel qPos qNeg)
      (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum)
      {ω | hittingAfter (fun k ω ↦ ω k) (Set.Iic a ∪ Set.Ici b) 0 ω ≠ ⊤} = 1 :=
  @Kernel.hittingAfter_ne_top_of_meanSetHittingTime_ne_top ℤ _ (trinomialWalkKernel qPos qNeg)
    (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) _ MeasurableSet.of_discrete z
    (meanSetHittingTime_trinomialWalkKernel_two_rays_ne_top hqPos hqNeg hsum hpos hab z)

private lemma hitBeforeProb_congr_of_lazy {qPos qNeg : ℝ} (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg)
    (hsum : qPos + qNeg ≤ 1) {B C B' C' : Set ℤ} (x : ℤ)
    (hcongr : ∀ ω : ℕ → ℤ, ω 0 = x →
      (∀ n : ℕ, ω (n + 1) = ω n + 1 ∨ ω (n + 1) = ω n - 1 ∨ ω (n + 1) = ω n) →
      (ω ∈ hitBeforeEvent B C ↔ ω ∈ hitBeforeEvent B' C')) :
    @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel qPos qNeg)
        (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) B C x =
      @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel qPos qNeg)
        (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) B' C' x := by
  let inst := isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum
  rw [Kernel.hitBeforeProb_def, Kernel.hitBeforeProb_def, measureReal_def, measureReal_def]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [ae_lazy_steps_trinomialWalkKernel hqPos hqNeg hsum x] with ω ⟨h0, hstep⟩
  exact hcongr ω h0 hstep

/-- Starting at `a ≤ x ≤ b`, lower-ray exit before upper-ray exit for `trinomialWalkKernel` agrees
with hitting `{a}` before `{b}`. -/
theorem hitBeforeProb_trinomialWalkKernel_lower_rays_eq_singletons {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) {a b x : ℤ}
    (hax : a ≤ x) (hxb : x ≤ b) :
    @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel qPos qNeg)
        (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) (Set.Iic a) (Set.Ici b) x =
      @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel qPos qNeg)
        (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) {a} {b} x :=
  hitBeforeProb_congr_of_lazy hqPos hqNeg hsum x fun ω h0 hstep ↦ by
    rw [mem_hitBeforeEvent_iff, mem_hitBeforeEvent_iff,
      hittingAfter_Iic_eq_singleton_of_lazy (h0 ▸ hax) hstep,
      hittingAfter_Ici_eq_singleton_of_lazy (h0 ▸ hxb) hstep]

/-- Starting at `a ≤ x ≤ b`, upper-ray exit before lower-ray exit for `trinomialWalkKernel` agrees
with hitting `{b}` before `{a}`. -/
theorem hitBeforeProb_trinomialWalkKernel_upper_rays_eq_singletons {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) {a b x : ℤ}
    (hax : a ≤ x) (hxb : x ≤ b) :
    @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel qPos qNeg)
        (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) (Set.Ici b) (Set.Iic a) x =
      @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel qPos qNeg)
        (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) {b} {a} x :=
  hitBeforeProb_congr_of_lazy hqPos hqNeg hsum x fun ω h0 hstep ↦ by
    rw [mem_hitBeforeEvent_iff, mem_hitBeforeEvent_iff,
      hittingAfter_Ici_eq_singleton_of_lazy (h0 ▸ hxb) hstep,
      hittingAfter_Iic_eq_singleton_of_lazy (h0 ▸ hax) hstep]

/-- Starting at `a ≤ x ≤ b`, the mean entrance time of `trinomialWalkKernel` into
`Set.Iic a ∪ Set.Ici b` coincides with its mean entrance time into `{a, b}`. -/
theorem meanSetHittingTime_trinomialWalkKernel_two_rays_eq_pair {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) {a b x : ℤ}
    (hax : a ≤ x) (hxb : x ≤ b) :
    @Kernel.meanSetHittingTime ℤ _ (trinomialWalkKernel qPos qNeg)
        (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) (Set.Iic a ∪ Set.Ici b) x =
      @Kernel.meanSetHittingTime ℤ _ (trinomialWalkKernel qPos qNeg)
        (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) ({a, b} : Set ℤ) x := by
  let inst := isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum
  rw [Kernel.meanSetHittingTime_def, Kernel.meanSetHittingTime_def]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lazy_steps_trinomialWalkKernel hqPos hqNeg hsum x] with ω ⟨h0, hstep⟩
  rw [hittingAfter_two_rays_eq_pair_of_lazy (h0 ▸ hax) (h0 ▸ hxb) hstep]

/-- **Finite expected two-point exit time for `trinomialWalkKernel`.** -/
theorem meanSetHittingTime_trinomialWalkKernel_pair_ne_top {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) (hpos : 0 < qPos + qNeg)
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    @Kernel.meanSetHittingTime ℤ _ (trinomialWalkKernel qPos qNeg)
      (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) ({a, b} : Set ℤ) x ≠ ⊤ := by
  rw [← meanSetHittingTime_trinomialWalkKernel_two_rays_eq_pair hqPos hqNeg hsum hax hxb]
  exact meanSetHittingTime_trinomialWalkKernel_two_rays_ne_top hqPos hqNeg hsum hpos hab x

/-- **Almost-sure two-point exit for `trinomialWalkKernel`.** -/
theorem hittingAfter_trinomialWalkKernel_pair_ne_top {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) (hpos : 0 < qPos + qNeg)
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    @markovChainLaw ℤ _ (Measure.dirac x) (trinomialWalkKernel qPos qNeg)
      (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum)
      {ω | hittingAfter (fun k ω ↦ ω k) ({a, b} : Set ℤ) 0 ω ≠ ⊤} = 1 :=
  @Kernel.hittingAfter_ne_top_of_meanSetHittingTime_ne_top ℤ _ (trinomialWalkKernel qPos qNeg)
    (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) _ MeasurableSet.of_discrete x
    (meanSetHittingTime_trinomialWalkKernel_pair_ne_top hqPos hqNeg hsum hpos hab hax hxb)

private lemma eq_hitBeforeProb_trinomialWalkKernel_lower_of_harmonic {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) (hpos : 0 < qPos + qNeg)
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    {φ : ℤ → ℝ} (hφa : φ a = 1) (hφb : φ b = 0)
    (hharm : ∀ z : ℤ, a < z → z < b →
      φ z = qPos * φ (z + 1) + qNeg * φ (z - 1) + (1 - qPos - qNeg) * φ z) :
    @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel qPos qNeg)
      (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum) (Set.Iic a) (Set.Ici b) x = φ x := by
  let inst := isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum
  have hBC : Disjoint (Set.Iic a) (Set.Ici b) := Set.disjoint_left.mpr fun z hza hzb ↦ by
    simp only [Set.mem_Iic, Set.mem_Ici] at hza hzb; omega
  let u : ℤ → ℝ := fun z ↦ if z ≤ a then 1 else if b ≤ z then 0 else φ z
  have hu_val : ∀ {z : ℤ}, a ≤ z → z ≤ b → u z = φ z := fun {z} hza hzb ↦ by
    dsimp only [u]; split_ifs with h1 h2
    · rw [le_antisymm h1 hza, hφa]
    · rw [le_antisymm hzb h2, hφb]
    · rfl
  have hu_bdd : ∃ M : ℝ, ∀ z : ℤ, |u z| ≤ M :=
    ⟨1 + ∑ w ∈ Finset.Ioo a b, |φ w|, fun z ↦ by
      have h0 : 0 ≤ ∑ w ∈ Finset.Ioo a b, |φ w| := Finset.sum_nonneg fun w _ ↦ abs_nonneg (φ w)
      dsimp only [u]; split_ifs with h1 h2
      · rw [abs_one]; linarith
      · rw [abs_zero]; linarith
      · push Not at h1 h2
        linarith [Finset.single_le_sum (fun w _ ↦ abs_nonneg (φ w))
          (Finset.mem_Ioo.mpr ⟨h1, h2⟩)]⟩
  have hu_eq := (trinomialWalkKernel qPos qNeg).eq_hitBeforeProb_of_bounded
    MeasurableSet.of_discrete MeasurableSet.of_discrete hBC
    (hittingAfter_trinomialWalkKernel_two_rays_ne_top hqPos hqNeg hsum hpos hab)
    Measurable.of_discrete hu_bdd
    (fun z hzB ↦ ite_eq_left (Set.mem_Iic.mp hzB))
    (fun z hzC ↦ by
      have hbz := Set.mem_Ici.mp hzC; dsimp only [u]; rw [ite_eq_right (by omega), ite_eq_left hbz])
    (fun z hzBC ↦ by
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hzBC
      rw [integral_trinomialWalkKernel_apply hqPos hqNeg hsum, hu_val (by omega) (by omega),
        hu_val (by omega) (by omega), hu_val (by omega) (by omega)]
      exact hharm z hzBC.1 hzBC.2) x
  rw [← hu_eq, hu_val hax hxb]

private lemma eq_toReal_meanSetHittingTime_trinomialWalkKernel_of_poisson {qPos qNeg : ℝ}
    (hqPos : 0 ≤ qPos) (hqNeg : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ 1) (hpos : 0 < qPos + qNeg)
    {a b x : ℤ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    {ψ : ℤ → ℝ} (hψa : ψ a = 0) (hψb : ψ b = 0)
    (hpoiss : ∀ z : ℤ, a < z → z < b →
      ψ z = 1 + (qPos * ψ (z + 1) + qNeg * ψ (z - 1) + (1 - qPos - qNeg) * ψ z)) :
    (@Kernel.meanSetHittingTime ℤ _ (trinomialWalkKernel qPos qNeg)
      (isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum)
      (Set.Iic a ∪ Set.Ici b) x).toReal = ψ x := by
  let inst := isMarkovKernel_trinomialWalkKernel hqPos hqNeg hsum
  let v : ℤ → ℝ := fun z ↦ if a < z ∧ z < b then ψ z else 0
  have hv_val : ∀ {z : ℤ}, a ≤ z → z ≤ b → v z = ψ z := fun {z} hza hzb ↦ by
    dsimp only [v]; split_ifs with h
    · rfl
    · rcases eq_or_lt_of_le hza with rfl | hza_lt
      · exact hψa.symm
      · rw [le_antisymm hzb (le_of_not_gt fun hlt ↦ h ⟨hza_lt, hlt⟩), hψb]
  have hv_bdd : ∃ M : ℝ, ∀ z : ℤ, |v z| ≤ M :=
    ⟨∑ w ∈ Finset.Ioo a b, |ψ w|, fun z ↦ by
      dsimp only [v]; split_ifs with hz
      · exact Finset.single_le_sum (fun w _ ↦ abs_nonneg (ψ w)) (Finset.mem_Ioo.mpr hz)
      · rw [abs_zero]; exact Finset.sum_nonneg fun w _ ↦ abs_nonneg (ψ w)⟩
  have hv_eq := (trinomialWalkKernel qPos qNeg).eq_toReal_meanSetHittingTime_of_bounded
    MeasurableSet.of_discrete
    (meanSetHittingTime_trinomialWalkKernel_two_rays_ne_top hqPos hqNeg hsum hpos hab)
    Measurable.of_discrete hv_bdd
    (fun z hzA ↦ by
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici] at hzA
      exact ite_eq_right fun ⟨h1, h2⟩ ↦ by omega)
    (fun z hzA ↦ by
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hzA
      rw [integral_trinomialWalkKernel_apply hqPos hqNeg hsum, hv_val (by omega) (by omega),
        hv_val (by omega) (by omega), hv_val (by omega) (by omega)]
      exact hpoiss z hzA.1 hzA.2) x
  rw [← hv_eq, hv_val hax hxb]

/-- **Closed-form lower absorption probability formula** `ρ^H / (1 + ρ^H)` with odds ratio
`ρ = ((1 - p) * h) / (p * (1 - h))`. -/
noncomputable def berfLowerAbsorptionFormula (p h : ℝ) (H : ℕ) : ℝ :=
  (((1 - p) * h) / (p * (1 - h))) ^ H / (1 + (((1 - p) * h) / (p * (1 - h))) ^ H)

/-- Unfolding equation for `berfLowerAbsorptionFormula`. -/
theorem berfLowerAbsorptionFormula_def (p h : ℝ) (H : ℕ) :
    berfLowerAbsorptionFormula p h H =
      (((1 - p) * h) / (p * (1 - h))) ^ H / (1 + (((1 - p) * h) / (p * (1 - h))) ^ H) := by rfl

/-- **Piecewise Gambler's Ruin identity for `berfLowerAbsorptionFormula`.** For `0 < p < 1`,
`0 < h < 1`, and `0 < H`, setting `ρ = ((1 - p) * h) / (p * (1 - h))`, `ρ^H / (1 + ρ^H)` equals
`1 / 2` when `ρ = 1` and `(ρ^H - ρ^(2 * H)) / (1 - ρ^(2 * H))` when `ρ ≠ 1`. -/
theorem berfLowerAbsorptionFormula_eq_piecewise {p h : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    berfLowerAbsorptionFormula p h H =
      if ((1 - p) * h) / (p * (1 - h)) = 1 then (1 / 2 : ℝ)
      else
        ((((1 - p) * h) / (p * (1 - h))) ^ H - (((1 - p) * h) / (p * (1 - h))) ^ (2 * H)) /
          (1 - (((1 - p) * h) / (p * (1 - h))) ^ (2 * H)) := by
  set ρ : ℝ := ((1 - p) * h) / (p * (1 - h))
  rw [berfLowerAbsorptionFormula_def]
  change ρ ^ H / (1 + ρ ^ H) =
    if ρ = 1 then (1 / 2 : ℝ) else (ρ ^ H - ρ ^ (2 * H)) / (1 - ρ ^ (2 * H))
  split_ifs with hρ
  · rw [hρ, one_pow]; norm_num
  · have hρ_pos : 0 < ρ := div_pos (mul_pos (sub_pos.mpr hp1) hh0) (mul_pos hp0 (sub_pos.mpr hh1))
    have hsub_ne : 1 - ρ ^ H ≠ 0 := sub_ne_zero.mpr fun heq ↦
      hρ ((pow_eq_one_iff_of_nonneg hρ_pos.le hH.ne').mp heq.symm)
    rw [show 2 * H = H * 2 by omega, pow_mul,
      show ρ ^ H - (ρ ^ H) ^ 2 = ρ ^ H * (1 - ρ ^ H) by ring,
      show 1 - (ρ ^ H) ^ 2 = (1 + ρ ^ H) * (1 - ρ ^ H) by ring, mul_div_mul_right _ _ hsub_ne]

/-- **Complementary upper-absorption reciprocal identity.** For `0 < p < 1` and `0 < h < 1`,
`1 - berfLowerAbsorptionFormula p h H = ρ⁻¹^H / (1 + ρ⁻¹^H)` where
`ρ = ((1 - p) * h) / (p * (1 - h))`. -/
theorem one_sub_berfLowerAbsorptionFormula {p h : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hh0 : 0 < h) (hh1 : h < 1) (H : ℕ) :
    1 - berfLowerAbsorptionFormula p h H =
      (((p * (1 - h)) / ((1 - p) * h)) ^ H) / (1 + (((p * (1 - h)) / ((1 - p) * h)) ^ H)) := by
  set ρ : ℝ := ((1 - p) * h) / (p * (1 - h))
  have hρ_pos : 0 < ρ := div_pos (mul_pos (sub_pos.mpr hp1) hh0) (mul_pos hp0 (sub_pos.mpr hh1))
  rw [berfLowerAbsorptionFormula_def, show (p * (1 - h)) / ((1 - p) * h) = ρ⁻¹ from
    (inv_div _ _).symm, inv_pow]
  change 1 - ρ ^ H / (1 + ρ ^ H) = (ρ ^ H)⁻¹ / (1 + (ρ ^ H)⁻¹)
  have hpow_pos : 0 < ρ ^ H := pow_pos hρ_pos H
  field_simp [hpow_pos.ne', (by positivity : 1 + ρ ^ H ≠ 0), (by positivity : 1 + (ρ ^ H)⁻¹ ≠ 0)]
  ring

/-- **Monotonicity of the odds-ratio absorption curve** `x ↦ x ^ H / (1 + x ^ H)` on `[0, ∞)`. -/
theorem monotoneOn_pow_div_one_add_pow (H : ℕ) :
    MonotoneOn (fun x : ℝ ↦ x ^ H / (1 + x ^ H)) (Set.Ici 0) := fun x hx y hy hxy ↦ by
  simp only [Set.mem_Ici] at hx hy
  have hpow : x ^ H ≤ y ^ H := pow_le_pow_left₀ hx hxy H
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hx H))
    (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hy H))]
  linarith

/-- **Strict monotonicity of the odds-ratio absorption curve** on `[0, ∞)` for `0 < H`. -/
theorem strictMonoOn_pow_div_one_add_pow {H : ℕ} (hH : 0 < H) :
    StrictMonoOn (fun x : ℝ ↦ x ^ H / (1 + x ^ H)) (Set.Ici 0) := fun x hx y hy hxy ↦ by
  simp only [Set.mem_Ici] at hx hy
  have hpow : x ^ H < y ^ H := pow_lt_pow_left₀ hxy hx hH.ne'
  rw [div_lt_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hx H))
    (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hy H))]
  linarith

private lemma trinomial_rho_zpow_harmonic {qPos qNeg : ℝ} (hqPos : 0 < qPos) (hqNeg : 0 < qNeg)
    (w : ℤ) :
    qPos * ((qNeg / qPos) ^ (w + 1)) + qNeg * ((qNeg / qPos) ^ (w - 1)) +
      (1 - qPos - qNeg) * ((qNeg / qPos) ^ w) = (qNeg / qPos) ^ w := by
  have hρ_ne : qNeg / qPos ≠ 0 := div_ne_zero hqNeg.ne' hqPos.ne'
  rw [zpow_add_one₀ hρ_ne, zpow_sub_one₀ hρ_ne]; field_simp [hqPos.ne', hqNeg.ne']; ring

/-- **Closed-form expected two-barrier stopping time formula** `v_H` for the sequential Bernoulli
difference walk: `H^2 / (2 * p * (1 - h))` when `p = h`, and
`(H / (p - h)) * (2 * ((1 - ρ^H) / (1 - ρ^(2 * H))) - 1)` when `p ≠ h`. -/
noncomputable def berfExpectedStoppingFormula (p h : ℝ) (H : ℕ) : ℝ :=
  if p = h then (H : ℝ) ^ 2 / (2 * p * (1 - h))
  else
    ((H : ℝ) / (p - h)) *
      (2 * ((1 - (((1 - p) * h) / (p * (1 - h))) ^ H) /
        (1 - (((1 - p) * h) / (p * (1 - h))) ^ (2 * H))) - 1)

/-- Unfolding equation for `berfExpectedStoppingFormula`. -/
theorem berfExpectedStoppingFormula_def (p h : ℝ) (H : ℕ) :
    berfExpectedStoppingFormula p h H =
      if p = h then (H : ℝ) ^ 2 / (2 * p * (1 - h))
      else
        ((H : ℝ) / (p - h)) *
          (2 * ((1 - (((1 - p) * h) / (p * (1 - h))) ^ H) /
            (1 - (((1 - p) * h) / (p * (1 - h))) ^ (2 * H))) - 1) := by rfl

@[simp, grind =]
theorem berfExpectedStoppingFormula_of_eq {p h : ℝ} (heq : p = h) (H : ℕ) :
    berfExpectedStoppingFormula p h H = (H : ℝ) ^ 2 / (2 * p * (1 - h)) := by
  rw [berfExpectedStoppingFormula_def, ite_eq_left heq]

/-- **Simplified drift expected stopping time formula** `(H / (p - h)) * ((1 - ρ^H) / (1 + ρ^H))`
for `0 < p < 1`, `0 < h < 1`, `p ≠ h`, and `0 < H`. -/
theorem berfExpectedStoppingFormula_of_ne_simplified {p h : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hh0 : 0 < h) (hh1 : h < 1) (hne : p ≠ h) {H : ℕ} (hH : 0 < H) :
    berfExpectedStoppingFormula p h H =
      ((H : ℝ) / (p - h)) *
        ((1 - (((1 - p) * h) / (p * (1 - h))) ^ H) /
          (1 + (((1 - p) * h) / (p * (1 - h))) ^ H)) := by
  rw [berfExpectedStoppingFormula_def, ite_eq_right hne]
  set ρ : ℝ := ((1 - p) * h) / (p * (1 - h))
  have hqPos : 0 < p * (1 - h) := mul_pos hp0 (sub_pos.mpr hh1)
  have hρ_pos : 0 < ρ := div_pos (mul_pos (sub_pos.mpr hp1) hh0) hqPos
  have hρ_ne : ρ ≠ 1 := fun hρ ↦ hne (by linarith [(div_eq_one_iff_eq hqPos.ne').mp hρ])
  have hsub_ne : 1 - ρ ^ H ≠ 0 := sub_ne_zero.mpr fun heq ↦
    hρ_ne ((pow_eq_one_iff_of_nonneg hρ_pos.le hH.ne').mp heq.symm)
  congr 1
  rw [show 2 * H = H * 2 by omega, pow_mul,
    show 1 - (ρ ^ H) ^ 2 = (1 - ρ ^ H) * (1 + ρ ^ H) by ring, div_mul_eq_div_div, div_self hsub_ne]
  field_simp [(by positivity : 1 + ρ ^ H ≠ 0)]; ring

/-- **Lower two-barrier absorption probability (`Set.Iic (-H)` before `Set.Ici H`).** For
`0 < (p : ℝ) < 1`, `0 < h < 1`, and `0 < H`, the probability that
`trinomialWalkKernel (p * (1 - h)) ((1 - p) * h)` started at `0` enters `Set.Iic (-H)` strictly
before `Set.Ici H` equals `berfLowerAbsorptionFormula (p : ℝ) h H`. -/
theorem hitBeforeProb_trinomialWalkKernel_lower {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
      (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le)
      (Set.Iic (-(H : ℤ))) (Set.Ici (H : ℤ)) 0 =
    berfLowerAbsorptionFormula (p : ℝ) h H := by
  obtain ⟨hqPos0, hqNeg0, hsum, hpos⟩ := pos_add_trinomial_rates p hh0 hh1
  let inst := isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le
  have hqPos : 0 < (p : ℝ) * (1 - h) := mul_pos hp0 (sub_pos.mpr hh1)
  have hqNeg : 0 < (1 - (p : ℝ)) * h := mul_pos (sub_pos.mpr hp1) hh0
  set ρ : ℝ := ((1 - (p : ℝ)) * h) / ((p : ℝ) * (1 - h))
  rw [berfLowerAbsorptionFormula_eq_piecewise hp0 hp1 hh0 hh1 hH]
  change (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h)).hitBeforeProb
      (Set.Iic (-(H : ℤ))) (Set.Ici (H : ℤ)) 0 =
    if ρ = 1 then (1 / 2 : ℝ) else (ρ ^ H - ρ ^ (2 * H)) / (1 - ρ ^ (2 * H))
  split_ifs with hρ
  · have hq_eq : (1 - (p : ℝ)) * h = (p : ℝ) * (1 - h) := (div_eq_one_iff_eq hqPos.ne').mp hρ
    have h2H_ne : (2 * (H : ℝ)) ≠ 0 := by positivity
    have hharm := eq_hitBeforeProb_trinomialWalkKernel_lower_of_harmonic hqPos0 hqNeg0 hsum hpos
      (a := -(H : ℤ)) (b := (H : ℤ)) (x := 0) (by omega) (by omega) (by omega)
      (φ := fun z ↦ (((H : ℤ) - z : ℤ) : ℝ) / (2 * (H : ℝ)))
      (by push_cast; field_simp [h2H_ne]; ring) (by simp)
      (fun z _ _ ↦ by rw [hq_eq]; push_cast; field_simp [h2H_ne]; ring)
    rw [hharm]; push_cast; field_simp [Nat.cast_ne_zero.mpr hH.ne']; ring
  · have hρ_pos : 0 < ρ := div_pos hqNeg hqPos
    have hden_ne : 1 - ρ ^ (2 * H) ≠ 0 := sub_ne_zero.mpr fun heq ↦
      hρ ((pow_eq_one_iff_of_nonneg hρ_pos.le (by omega : 2 * H ≠ 0)).mp heq.symm)
    have hharm := eq_hitBeforeProb_trinomialWalkKernel_lower_of_harmonic hqPos0 hqNeg0 hsum hpos
      (a := -(H : ℤ)) (b := (H : ℤ)) (x := 0) (by omega) (by omega) (by omega)
      (φ := fun z ↦ (ρ ^ (z + (H : ℤ)) - ρ ^ (2 * H)) / (1 - ρ ^ (2 * H)))
      (by simp [div_self hden_ne])
      (by rw [show (H : ℤ) + (H : ℤ) = ((2 * H : ℕ) : ℤ) by omega, zpow_natCast, sub_self,
        zero_div])
      (fun z _ _ ↦ by
        have hstep : (p : ℝ) * (1 - h) * ρ ^ (z + 1 + (H : ℤ)) +
            (1 - (p : ℝ)) * h * ρ ^ (z - 1 + (H : ℤ)) +
            (1 - (p : ℝ) * (1 - h) - (1 - (p : ℝ)) * h) * ρ ^ (z + (H : ℤ)) =
            ρ ^ (z + (H : ℤ)) := by
          simpa only [ρ, show z + (H : ℤ) + 1 = z + 1 + (H : ℤ) by omega,
            show z + (H : ℤ) - 1 = z - 1 + (H : ℤ) by omega] using
            trinomial_rho_zpow_harmonic hqPos hqNeg (z + (H : ℤ))
        simp only [mul_div_assoc', ← add_div]; congr 1; linarith)
    rw [hharm, zero_add, zpow_natCast]

/-- **Lower two-barrier absorption probability (`{-H}` before `{H}`).** -/
theorem hitBeforeProb_trinomialWalkKernel_lower_singletons {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
      (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le) {-(H : ℤ)} {(H : ℤ)} 0 =
    berfLowerAbsorptionFormula (p : ℝ) h H := by
  obtain ⟨hqPos0, hqNeg0, hsum, _⟩ := pos_add_trinomial_rates p hh0 hh1
  rw [← hitBeforeProb_trinomialWalkKernel_lower_rays_eq_singletons hqPos0 hqNeg0 hsum
      (by omega) (by omega),
    hitBeforeProb_trinomialWalkKernel_lower hp0 hp1 hh0 hh1 hH]

/-- **Upper two-barrier absorption probability (`Set.Ici H` before `Set.Iic (-H)`).** -/
theorem hitBeforeProb_trinomialWalkKernel_upper {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
      (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le)
      (Set.Ici (H : ℤ)) (Set.Iic (-(H : ℤ))) 0 =
    1 - berfLowerAbsorptionFormula (p : ℝ) h H := by
  obtain ⟨hqPos0, hqNeg0, hsum, hpos⟩ := pos_add_trinomial_rates p hh0 hh1
  let inst := isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le
  have hBC : Disjoint (Set.Iic (-(H : ℤ))) (Set.Ici (H : ℤ)) :=
    Set.disjoint_left.mpr fun z hza hzb ↦ by simp only [Set.mem_Iic, Set.mem_Ici] at hza hzb; omega
  have hadd :=
    (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h)).hitBeforeProb_add_symm_eq_one
      MeasurableSet.of_discrete MeasurableSet.of_discrete hBC
      (hittingAfter_trinomialWalkKernel_two_rays_ne_top hqPos0 hqNeg0 hsum hpos
        (a := -(H : ℤ)) (b := (H : ℤ)) (by omega) 0)
  linarith [hitBeforeProb_trinomialWalkKernel_lower hp0 hp1 hh0 hh1 hH]

/-- **Upper two-barrier absorption probability (`{H}` before `{-H}`).** -/
theorem hitBeforeProb_trinomialWalkKernel_upper_singletons {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
      (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le) {(H : ℤ)} {-(H : ℤ)} 0 =
    1 - berfLowerAbsorptionFormula (p : ℝ) h H := by
  obtain ⟨hqPos0, hqNeg0, hsum, _⟩ := pos_add_trinomial_rates p hh0 hh1
  rw [← hitBeforeProb_trinomialWalkKernel_upper_rays_eq_singletons hqPos0 hqNeg0 hsum
      (by omega) (by omega),
    hitBeforeProb_trinomialWalkKernel_upper hp0 hp1 hh0 hh1 hH]

private lemma toReal_meanSetHittingTime_trinomialWalkKernel_midpoint {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {H : ℕ} (hH : 0 < H) (a : ℤ) :
    (@Kernel.meanSetHittingTime ℤ _
      (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
      (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le)
      (Set.Iic a ∪ Set.Ici (a + 2 * (H : ℤ))) (a + (H : ℤ))).toReal =
    berfExpectedStoppingFormula (p : ℝ) h H := by
  obtain ⟨hqPos0, hqNeg0, hsum, hpos⟩ := pos_add_trinomial_rates p hh0 hh1
  have hqPos : 0 < (p : ℝ) * (1 - h) := mul_pos hp0 (sub_pos.mpr hh1)
  have hqNeg : 0 < (1 - (p : ℝ)) * h := mul_pos (sub_pos.mpr hp1) hh0
  rw [berfExpectedStoppingFormula_def]
  split_ifs with hph
  · have hden_ne : 2 * (p : ℝ) * (1 - h) ≠ 0 := by positivity
    have hpoiss := eq_toReal_meanSetHittingTime_trinomialWalkKernel_of_poisson
      hqPos0 hqNeg0 hsum hpos (a := a) (b := a + 2 * (H : ℤ)) (x := a + (H : ℤ))
      (by omega) (by omega) (by omega)
      (ψ := fun z ↦ (((z - a : ℤ) : ℝ) * (2 * (H : ℝ) - ((z - a : ℤ) : ℝ))) /
        (2 * (p : ℝ) * (1 - h)))
      (by simp) (by push_cast; ring)
      (fun z _ _ ↦ by subst hph; push_cast; field_simp [hden_ne]; ring)
    rw [hpoiss, add_sub_cancel_left]; push_cast; congr 1; ring
  · set ρ : ℝ := ((1 - (p : ℝ)) * h) / ((p : ℝ) * (1 - h))
    have hρ_pos : 0 < ρ := div_pos hqNeg hqPos
    have hρ_ne : ρ ≠ 1 := fun hρ ↦ hph (by linarith [(div_eq_one_iff_eq hqPos.ne').mp hρ])
    have hden_ne : 1 - ρ ^ (2 * H) ≠ 0 := sub_ne_zero.mpr fun heq ↦
      hρ_ne ((pow_eq_one_iff_of_nonneg hρ_pos.le (by omega : 2 * H ≠ 0)).mp heq.symm)
    have hdrift_ne : (p : ℝ) - h ≠ 0 := sub_ne_zero.mpr hph
    have hpoiss := eq_toReal_meanSetHittingTime_trinomialWalkKernel_of_poisson
      hqPos0 hqNeg0 hsum hpos (a := a) (b := a + 2 * (H : ℤ)) (x := a + (H : ℤ))
      (by omega) (by omega) (by omega)
      (ψ := fun z ↦ (1 / ((p : ℝ) - h)) *
        (2 * (H : ℝ) * ((1 - ρ ^ (z - a)) / (1 - ρ ^ (2 * H))) - ((z - a : ℤ) : ℝ)))
      (by simp)
      (by
        rw [add_sub_cancel_left, show (2 * (H : ℤ) : ℤ) = ((2 * H : ℕ) : ℤ) by omega,
          zpow_natCast, div_self hden_ne]
        push_cast; ring)
      (fun z _ _ ↦ by
        have hstep : (p : ℝ) * (1 - h) * ρ ^ (z + 1 - a) +
            (1 - (p : ℝ)) * h * ρ ^ (z - 1 - a) +
            (1 - (p : ℝ) * (1 - h) - (1 - (p : ℝ)) * h) * ρ ^ (z - a) = ρ ^ (z - a) := by
          simpa only [ρ, show z - a + 1 = z + 1 - a by omega,
            show z - a - 1 = z - 1 - a by omega] using
            trinomial_rho_zpow_harmonic hqPos hqNeg (z - a)
        push_cast; field_simp [hden_ne, hdrift_ne]
        linear_combination (2 * (H : ℝ)) * hstep)
    rw [hpoiss, add_sub_cancel_left, zpow_natCast]; push_cast; field_simp [hdrift_ne]

/-- **Expected two-barrier stopping time (`Set.Iic (-H) ∪ Set.Ici H` from `0`).** -/
theorem toReal_meanSetHittingTime_trinomialWalkKernel {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    (@Kernel.meanSetHittingTime ℤ _
      (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
      (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le)
      (Set.Iic (-(H : ℤ)) ∪ Set.Ici (H : ℤ)) 0).toReal =
    berfExpectedStoppingFormula (p : ℝ) h H := by
  have hmid := toReal_meanSetHittingTime_trinomialWalkKernel_midpoint hp0 hp1 hh0 hh1 hH (-(H : ℤ))
  rwa [show -(H : ℤ) + 2 * (H : ℤ) = (H : ℤ) by omega, neg_add_cancel] at hmid

/-- **Expected two-barrier stopping time (`{-H, H}` from `0`).** -/
theorem toReal_meanSetHittingTime_trinomialWalkKernel_pair {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    (@Kernel.meanSetHittingTime ℤ _
      (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
      (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le)
      ({-(H : ℤ), (H : ℤ)} : Set ℤ) 0).toReal =
    berfExpectedStoppingFormula (p : ℝ) h H := by
  obtain ⟨hqPos0, hqNeg0, hsum, _⟩ := pos_add_trinomial_rates p hh0 hh1
  rw [← meanSetHittingTime_trinomialWalkKernel_two_rays_eq_pair hqPos0 hqNeg0 hsum
      (by omega) (by omega),
    toReal_meanSetHittingTime_trinomialWalkKernel hp0 hp1 hh0 hh1 hH]

/-- **Expected stopping time from initial balance `H` between `{0, 2H}`.** -/
theorem toReal_meanSetHittingTime_trinomialWalkKernel_shifted {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    {H : ℕ} (hH : 0 < H) :
    (@Kernel.meanSetHittingTime ℤ _
      (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
      (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le)
      ({0, 2 * (H : ℤ)} : Set ℤ) (H : ℤ)).toReal =
    berfExpectedStoppingFormula (p : ℝ) h H := by
  obtain ⟨hqPos0, hqNeg0, hsum, _⟩ := pos_add_trinomial_rates p hh0 hh1
  rw [← meanSetHittingTime_trinomialWalkKernel_two_rays_eq_pair hqPos0 hqNeg0 hsum
      (by omega) (by omega)]
  have hmid := toReal_meanSetHittingTime_trinomialWalkKernel_midpoint hp0 hp1 hh0 hh1 hH 0
  rwa [zero_add, zero_add] at hmid

/-- **Boundary lower absorption at `(p : ℝ) = 0`.** When `(p : ℝ) = 0`, `0 < h < 1`, and `0 < H`,
the walk started at `0` hits `Set.Iic (-H)` before `Set.Ici H` with probability `1`. -/
theorem hitBeforeProb_trinomialWalkKernel_lower_of_eq_zero {p : unitInterval} (hp0 : (p : ℝ) = 0)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
      (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le)
      (Set.Iic (-(H : ℤ))) (Set.Ici (H : ℤ)) 0 = 1 := by
  obtain ⟨hqPos0, hqNeg0, hsum, hpos⟩ := pos_add_trinomial_rates p hh0 hh1
  have hharm := eq_hitBeforeProb_trinomialWalkKernel_lower_of_harmonic hqPos0 hqNeg0 hsum hpos
    (a := -(H : ℤ)) (b := (H : ℤ)) (x := 0) (by omega) (by omega) (by omega)
    (φ := fun z ↦ if z < (H : ℤ) then 1 else 0) (ite_eq_left (by omega)) (ite_eq_right (by omega))
    (fun z _ hzH ↦ by
      rw [hp0, zero_mul, zero_mul, zero_add, sub_zero, ite_eq_left hzH, ite_eq_left (by omega)]
      ring)
  rw [hharm, ite_eq_left (by omega)]

/-- **Boundary upper absorption at `(p : ℝ) = 1`.** When `(p : ℝ) = 1`, `0 < h < 1`, and `0 < H`,
the walk started at `0` hits `Set.Ici H` before `Set.Iic (-H)` with probability `1`. -/
theorem hitBeforeProb_trinomialWalkKernel_upper_of_eq_one {p : unitInterval} (hp1 : (p : ℝ) = 1)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) :
    @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
      (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le)
      (Set.Ici (H : ℤ)) (Set.Iic (-(H : ℤ))) 0 = 1 := by
  obtain ⟨hqPos0, hqNeg0, hsum, hpos⟩ := pos_add_trinomial_rates p hh0 hh1
  let inst := isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0.le hh1.le
  have hBC : Disjoint (Set.Iic (-(H : ℤ))) (Set.Ici (H : ℤ)) :=
    Set.disjoint_left.mpr fun z hza hzb ↦ by simp only [Set.mem_Iic, Set.mem_Ici] at hza hzb; omega
  have hadd :=
    (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h)).hitBeforeProb_add_symm_eq_one
      MeasurableSet.of_discrete MeasurableSet.of_discrete hBC
      (hittingAfter_trinomialWalkKernel_two_rays_ne_top hqPos0 hqNeg0 hsum hpos
        (a := -(H : ℤ)) (b := (H : ℤ)) (by omega) 0)
  have hlow0 : @Kernel.hitBeforeProb ℤ _
      (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h)) inst
      (Set.Iic (-(H : ℤ))) (Set.Ici (H : ℤ)) 0 = 0 := by
    have hharm := eq_hitBeforeProb_trinomialWalkKernel_lower_of_harmonic hqPos0 hqNeg0 hsum hpos
      (a := -(H : ℤ)) (b := (H : ℤ)) (x := 0) (by omega) (by omega) (by omega)
      (φ := fun z ↦ if z ≤ -(H : ℤ) then 1 else 0) (ite_eq_left le_rfl) (ite_eq_right (by omega))
      (fun z hzH _ ↦ by
        rw [hp1, sub_self, zero_mul, zero_mul, add_zero, one_mul, sub_zero,
          ite_eq_right (by omega), ite_eq_right (by omega)]
        ring)
    rw [hharm, ite_eq_right (by omega)]
  linarith

end TwoBarrierExit

/-! ### 4. Sequential observation-uniform processes on arbitrary probability spaces -/

section SequentialProcessBridge

private lemma iIndepFun_pair_of_indepFun_seq {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {Y : ℕ → Ω → α} {U : ℕ → Ω → β}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    iIndepFun (fun n ω ↦ (Y n ω, U n ω)) P := by
  have := hY_indep.isProbabilityMeasure
  let μY : ℕ → Measure α := fun n ↦ P.map (Y n)
  let μU : ℕ → Measure β := fun n ↦ P.map (U n)
  have hY_law : ∀ n, HasLaw (Y n) (μY n) P := fun n ↦ hasLaw_map (hY_meas n).aemeasurable
  have hU_law : ∀ n, HasLaw (U n) (μU n) P := fun n ↦ hasLaw_map (hU_meas n).aemeasurable
  have hYU_n : ∀ n, HasLaw (fun ω ↦ (Y n ω, U n ω)) ((μY n).prod (μU n)) P := fun n ↦
    (hYU_indep.comp (measurable_pi_apply n) (measurable_pi_apply n)).hasLaw_prod
      (hY_law n) (hU_law n)
  rw [iIndepFun_iff_finset]; intro s
  have : ∀ i : s, SigmaFinite (μY i) := fun i ↦ by
    have : IsProbabilityMeasure (μY i) := (hY_law i).isProbabilityMeasure_iff.mp inferInstance
    infer_instance
  have : ∀ i : s, SigmaFinite (μU i) := fun i ↦ by
    have : IsProbabilityMeasure (μU i) := (hU_law i).isProbabilityMeasure_iff.mp inferInstance
    infer_instance
  change iIndepFun (fun (i : s) ω ↦ (Y i ω, U i ω)) P
  rw [iIndepFun_iff_hasLaw_pi_pi (fun i : s ↦ hYU_n i)]
  have hYs := (iIndepFun_iff_finset.mp hY_indep s).hasLaw_pi (fun i : s ↦ hY_law i)
  have hUs := (iIndepFun_iff_finset.mp hU_indep s).hasLaw_pi (fun i : s ↦ hU_law i)
  have hYUs_indep : IndepFun (fun ω (i : s) ↦ Y i ω) (fun ω (i : s) ↦ U i ω) P :=
    hYU_indep.comp (Finset.measurable_restrict s) (Finset.measurable_restrict s)
  exact (measurePreserving_arrowProdEquivProdArrow α β s
    (fun i : s ↦ μY i) (fun i : s ↦ μU i)).symm.fun_comp_hasLaw (hYUs_indep.hasLaw_prod hYs hUs)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℤ} {U : ℕ → Ω → ℝ}

/-- **Mutual independence of sequential observation-minus-dummy increments.** -/
theorem iIndepFun_sub_dummyBernoulli (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) (h : ℝ) :
    iIndepFun (fun n ω ↦ Y n ω - dummyBernoulli (U n) h ω) P :=
  (iIndepFun_pair_of_indepFun_seq hY_meas hY_indep hU_meas hU_indep hYU_indep).comp
    (fun _ ↦ fun q : ℤ × ℝ ↦ q.1 - dummyBernoulli id h q.2) fun _ ↦
      measurable_fst.sub ((measurable_dummyBernoulli measurable_id h).comp measurable_snd)

/-- **Trinomial marginal law of each sequential observation-minus-dummy increment.** -/
theorem hasLaw_sub_dummyBernoulli {p : unitInterval} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) (n : ℕ) :
    HasLaw (fun ω ↦ Y n ω - dummyBernoulli (U n) h ω)
      (trinomialStepMeasure ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h)) P :=
  hasLaw_sub_bernoulli_trinomialStepMeasure (p := p) (h := ⟨h, hh0, hh1⟩)
    ((hYU_indep.comp (measurable_pi_apply n) (measurable_pi_apply n)).comp
      measurable_id (measurable_dummyBernoulli measurable_id h))
    (hY_law n) (hasLaw_dummyBernoulli (hU_unif n) ⟨h, hh0, hh1⟩)

/-- **Markov-chain path law of the sequential monitoring sum.** -/
theorem hasLaw_partialSums_sub_dummyBernoulli {p : unitInterval} {h : ℝ} (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    HasLaw (fun ω r ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω))
      (@markovChainLaw ℤ _ (Measure.dirac 0)
        (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
        (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0 hh1)) P := by
  have := isProbabilityMeasure_trinomialStepMeasure
    (qPos := (p : ℝ) * (1 - h)) (qNeg := (1 - (p : ℝ)) * h)
    (mul_nonneg p.2.1 (sub_nonneg.mpr hh1))
    (mul_nonneg (sub_nonneg.mpr p.2.2) hh0) (by nlinarith [p.2.1, p.2.2])
  have hps := hasLaw_markovChainLaw_partialSums
    (U := fun n ω ↦ Y n ω - dummyBernoulli (U n) h ω)
    (fun n ↦ (hY_meas n).sub (measurable_dummyBernoulli (hU_meas n) h))
    (iIndepFun_sub_dummyBernoulli hY_meas hY_indep hU_meas hU_indep hYU_indep h)
    (hasLaw_sub_dummyBernoulli hh0 hh1 hY_law hU_unif hYU_indep) 0
  simpa only [zero_add, trinomialWalkKernel_def] using hps

private lemma measureReal_hitBeforeEvent_partialSums_sub_dummyBernoulli {p : unitInterval} {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (B C : Set ℤ) (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P.real {ω | (fun r ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω)) ∈
        hitBeforeEvent B C} =
      @Kernel.hitBeforeProb ℤ _ (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
        (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0 hh1) B C 0 := by
  let inst := isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0 hh1
  have hlaw := hasLaw_partialSums_sub_dummyBernoulli hh0 hh1 hY_meas hY_indep hY_law
    hU_meas hU_indep hU_unif hYU_indep
  rw [hlaw.measureReal_eq (p := (· ∈ hitBeforeEvent B C))
      (measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete)]
  exact (Kernel.hitBeforeProb_def _ B C 0).symm

private lemma lintegral_hittingAfter_partialSums_sub_dummyBernoulli_eq {p : unitInterval} {h : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (A : Set ℤ) (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun r w ↦ w r) A 0
        (fun r ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω))) ∂P) =
      @Kernel.meanSetHittingTime ℤ _ (trinomialWalkKernel ((p : ℝ) * (1 - h)) ((1 - (p : ℝ)) * h))
        (isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0 hh1) A 0 := by
  let inst := isMarkovKernel_trinomialWalkKernel_of_mem_Icc p hh0 hh1
  have hlin := HasLaw.lintegral_hittingAfter_eq
    (X := fun r ω ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω))
    (hasLaw_partialSums_sub_dummyBernoulli hh0 hh1 hY_meas hY_indep hY_law
      hU_meas hU_indep hU_unif hYU_indep) (A := A) MeasurableSet.of_discrete
  rwa [lintegral_dirac' 0 (Kernel.measurable_meanSetHittingTime _ MeasurableSet.of_discrete)]
    at hlin

/-- **Almost-sure finite termination of the sequential monitoring sum** across all
`p : unitInterval` (including `p = 0` and `p = 1`) for `0 < h < 1` and `0 < H`. -/
theorem ae_finite_exit_partialSums_sub_dummyBernoulli {p : unitInterval} {h : ℝ} (hh0 : 0 < h)
    (hh1 : h < 1) {H : ℕ} (hH : 0 < H) (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P {ω | hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ)) ∪ Set.Ici (H : ℤ)) 0
        (fun r ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω)) ≠ ⊤} = 1 := by
  rw [(hasLaw_partialSums_sub_dummyBernoulli hh0.le hh1.le hY_meas hY_indep hY_law
    hU_meas hU_indep hU_unif hYU_indep).measure_eq
    (p := fun w : ℕ → ℤ ↦
      hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ)) ∪ Set.Ici (H : ℤ)) 0 w ≠ ⊤)
    (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0)]
  obtain ⟨hqPos0, hqNeg0, hsum, hpos⟩ := pos_add_trinomial_rates p hh0 hh1
  exact hittingAfter_trinomialWalkKernel_two_rays_ne_top hqPos0 hqNeg0 hsum hpos
    (a := -(H : ℤ)) (b := (H : ℤ)) (by omega) 0

/-- **Finite expected stopping time of the sequential monitoring sum** across all `p : unitInterval`
(including `p = 0` and `p = 1`) for `0 < h < 1` and `0 < H`. -/
theorem lintegral_hittingAfter_partialSums_sub_dummyBernoulli_ne_top {p : unitInterval} {h : ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H) (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y P) (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P)
    (hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    (∫⁻ ω, ENat.toENNReal
      (hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ)) ∪ Set.Ici (H : ℤ)) 0
        (fun r ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω))) ∂P) ≠ ⊤ := by
  rw [lintegral_hittingAfter_partialSums_sub_dummyBernoulli_eq hh0.le hh1.le _
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep]
  obtain ⟨hqPos0, hqNeg0, hsum, hpos⟩ := pos_add_trinomial_rates p hh0 hh1
  exact meanSetHittingTime_trinomialWalkKernel_two_rays_ne_top hqPos0 hqNeg0 hsum hpos
    (a := -(H : ℤ)) (b := (H : ℤ)) (by omega) 0

/-- **Process-level lower absorption probability (`0 < p < 1`).** -/
theorem measureReal_lower_absorption_partialSums_sub_dummyBernoulli {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H)
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P.real {ω | (fun r ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω)) ∈
        hitBeforeEvent (Set.Iic (-(H : ℤ))) (Set.Ici (H : ℤ))} =
      berfLowerAbsorptionFormula (p : ℝ) h H := by
  rw [measureReal_hitBeforeEvent_partialSums_sub_dummyBernoulli hh0.le hh1.le _ _
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep]
  exact hitBeforeProb_trinomialWalkKernel_lower hp0 hp1 hh0 hh1 hH

/-- **Process-level upper absorption probability (`0 < p < 1`).** -/
theorem measureReal_upper_absorption_partialSums_sub_dummyBernoulli {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H)
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P.real {ω | (fun r ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω)) ∈
        hitBeforeEvent (Set.Ici (H : ℤ)) (Set.Iic (-(H : ℤ)))} =
      1 - berfLowerAbsorptionFormula (p : ℝ) h H := by
  rw [measureReal_hitBeforeEvent_partialSums_sub_dummyBernoulli hh0.le hh1.le _ _
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep]
  exact hitBeforeProb_trinomialWalkKernel_upper hp0 hp1 hh0 hh1 hH

/-- **Process-level boundary lower absorption (`p = 0`).** -/
theorem measureReal_lower_absorption_partialSums_sub_dummyBernoulli_of_eq_zero {p : unitInterval}
    (hp0 : (p : ℝ) = 0) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H)
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P.real {ω | (fun r ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω)) ∈
        hitBeforeEvent (Set.Iic (-(H : ℤ))) (Set.Ici (H : ℤ))} = 1 := by
  rw [measureReal_hitBeforeEvent_partialSums_sub_dummyBernoulli hh0.le hh1.le _ _
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep]
  exact hitBeforeProb_trinomialWalkKernel_lower_of_eq_zero hp0 hh0 hh1 hH

/-- **Process-level boundary upper absorption (`p = 1`).** -/
theorem measureReal_upper_absorption_partialSums_sub_dummyBernoulli_of_eq_one {p : unitInterval}
    (hp1 : (p : ℝ) = 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H)
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    P.real {ω | (fun r ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω)) ∈
        hitBeforeEvent (Set.Ici (H : ℤ)) (Set.Iic (-(H : ℤ)))} = 1 := by
  rw [measureReal_hitBeforeEvent_partialSums_sub_dummyBernoulli hh0.le hh1.le _ _
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep]
  exact hitBeforeProb_trinomialWalkKernel_upper_of_eq_one hp1 hh0 hh1 hH

/-- **Process-level expected stopping time (`0 < p < 1`).** -/
theorem toReal_lintegral_hittingAfter_partialSums_sub_dummyBernoulli {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {H : ℕ} (hH : 0 < H)
    (hY_meas : ∀ n, Measurable (Y n)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ n, HasLaw (Y n) (bernoulliMeasure 1 0 p) P) (hU_meas : ∀ n, Measurable (U n))
    (hU_indep : iIndepFun U P)
    (hU_unif : ∀ n, MeasureTheory.pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P)
    (hYU_indep : IndepFun (fun ω n ↦ Y n ω) (fun ω n ↦ U n ω) P) :
    (∫⁻ ω, ENat.toENNReal
      (hittingAfter (fun r w ↦ w r) (Set.Iic (-(H : ℤ)) ∪ Set.Ici (H : ℤ)) 0
        (fun r ↦ ∑ n ∈ Finset.range r, (Y n ω - dummyBernoulli (U n) h ω))) ∂P).toReal =
      berfExpectedStoppingFormula (p : ℝ) h H := by
  rw [lintegral_hittingAfter_partialSums_sub_dummyBernoulli_eq hh0.le hh1.le _
    hY_meas hY_indep hY_law hU_meas hU_indep hU_unif hYU_indep]
  exact toReal_meanSetHittingTime_trinomialWalkKernel hp0 hp1 hh0 hh1 hH

end SequentialProcessBridge

end Papers.arxiv_2605_27237

end
