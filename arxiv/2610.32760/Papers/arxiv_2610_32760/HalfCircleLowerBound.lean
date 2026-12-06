module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharang M. Sriramu, Lampros Gavalakis,
   Ioannis Kontoyiannis, Aaron B. Wagner, "Polarization on Bounded Euclidean Spaces and More
   General Compact Groups", arXiv:2610.32760 (v1), https://arxiv.org/abs/2610.32760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32760.PolarTransform
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.WithDensity

/-!
# Section V Worst-Case Slow Polarization Lower Bound (`Ω(1 / log N)`)

This module formalizes the worst-case slow-polarization example from Section V
of Sriramu, Gavalakis, Kontoyiannis, and Wagner (`arXiv:2610.32760v1`):

For a deterministic source `X = 0` (`X = PUnit`) and output `Y` uniformly distributed over a
half-circle of measure `1 / 2` on `AddCircle (1 : ℝ)` (`Metric.closedBall 0 (1 / 4)`):
1. The channel conditional differential entropy is `h(Y | X) = -log 2` (`-h(Y | X) = log 2`).
2. Across all `N = 2^n` synthetic polar subchannels `U_i | U_1^{i-1}, X^N`, the average
   conditional differential entropy satisfies `(1 / N) ∑_{i=1}^N h(U_i | U_1^{i-1}, X^N) = -log 2`.
3. Every subchannel satisfies the unconditional upper bound
   `-h(U_i | U_1^{i-1}, X^N) ≤ log N + log 2 + 1` (and `≤ 4 log N` for `n > 0`), yielding
   for every `0 < ε` an unconditional `(log 2 - ε) / (4 log N)` (`Ω(1 / log N)`) lower bound
   on the fraction of subchannels with `-h(U_i | U_1^{i-1}, X^N) ≥ ε`.

## Main declarations

- `Papers.arxiv_2610_32760.halfCircleSet`, `Papers.arxiv_2610_32760.halfCircleMeasure`,
  `Papers.arxiv_2610_32760.halfCircleJoint`: uniform distribution on a half-circle of length
  `1 / 2` paired with deterministic `X = 0`.
- `Papers.arxiv_2610_32760.halfCircleJoint_entropy`,
  `Papers.arxiv_2610_32760.halfCircleJoint_negEntropy`: exact initial entropy `h(Y | X) = -log 2`.
- `Papers.arxiv_2610_32760.halfCircleJoint_avg_subchannel_entropy`: exact average subchannel
  conditional differential entropy `(1 / 2^n) ∑_i h(U_i | U_1^{i-1}, X^N) = -log 2`.
- `Papers.arxiv_2610_32760.halfCircleJoint_subchannel_negEntropy_le`,
  `Papers.arxiv_2610_32760.halfCircleJoint_subchannel_negEntropy_le_four_log`: unconditional
  `O(log N)` upper bound on `-h(U_i | U_1^{i-1}, X^N)`.
- `Papers.arxiv_2610_32760.halfCircleJoint_unpolarized_fraction_lower_bound`: unconditional
  `Ω(1 / log N)` lower bound on the fraction of unpolarized subchannels.

## Source correspondence

Corresponds to `template_ITW_2027.tex`, Section V (half-circle worst-case slow-polarization
lower bound).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators

namespace Papers.arxiv_2610_32760

open scoped Papers.arxiv_2610_32760 Papers.arxiv_2610_32760.Channel

section HalfCircleSlowPolarization

private instance isProbabilityMeasure_volume_addCircle_one'' :
    IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨by simp [AddCircle.measure_univ]⟩

/-- Half-circle interval `[-1/4, 1/4] mod 1` of length `1 / 2` on `AddCircle (1 : ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def halfCircleSet : Set (AddCircle (1 : ℝ)) :=
  Metric.closedBall 0 (1 / 4)

theorem measurableSet_halfCircleSet : MeasurableSet halfCircleSet :=
  Metric.isClosed_closedBall.measurableSet

theorem volume_halfCircleSet : (volume : Measure (AddCircle (1 : ℝ))) halfCircleSet = 1 / 2 := by
  rw [halfCircleSet, AddCircle.volume_closedBall]
  norm_num [ENNReal.ofReal_div_of_pos]

theorem volume_real_halfCircleSet :
    (volume : Measure (AddCircle (1 : ℝ))).real halfCircleSet = 1 / 2 := by
  simp [Measure.real, volume_halfCircleSet]

/-- Uniform probability measure on `halfCircleSet` with density `2 · 1_{halfCircleSet}` relative to
normalized Haar measure on `AddCircle (1 : ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def halfCircleMeasure : Measure (AddCircle (1 : ℝ)) :=
  volume.withDensity (halfCircleSet.indicator fun _ ↦ 2)

scoped instance isProbabilityMeasure_halfCircleMeasure :
    IsProbabilityMeasure halfCircleMeasure := by
  refine ⟨?_⟩
  rw [halfCircleMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_halfCircleSet, lintegral_const, Measure.restrict_apply_univ,
    volume_halfCircleSet, one_div]
  exact ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num)

/-- Joint distribution `(X, Y)` with deterministic `X = 0` (`X = PUnit`) and `Y` uniformly
distributed on `halfCircleSet`. -/
@[nolint defsWithUnderscore]
noncomputable def halfCircleJoint : Measure (PUnit × AddCircle (1 : ℝ)) :=
  (Measure.dirac ()).prod halfCircleMeasure

scoped instance isProbabilityMeasure_halfCircleJoint : IsProbabilityMeasure halfCircleJoint := by
  unfold halfCircleJoint
  infer_instance

/-- Differential entropy of `halfCircleMeasure` equals `-Real.log 2`. -/
theorem haarDiffEntropy_halfCircleMeasure :
    haarDiffEntropy (AddCircle (1 : ℝ)) halfCircleMeasure = ((-Real.log 2 : ℝ) : EReal) := by
  let f : AddCircle (1 : ℝ) → ℝ≥0 := halfCircleSet.indicator (fun _ ↦ 2)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_halfCircleSet
  have hfun_enn : (fun x : AddCircle (1 : ℝ) ↦ (f x : ℝ≥0∞)) =
      halfCircleSet.indicator (fun _ ↦ 2) := by
    ext x; by_cases hx : x ∈ halfCircleSet <;> simp [f, hx]
  have hmeas_eq : halfCircleMeasure =
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))).withDensity (fun x ↦ f x) := by
    rw [halfCircleMeasure, Measure.addHaarProbMeasure_addCircle_one_eq_volume, hfun_enn]
  have hfun_log : (fun x : AddCircle (1 : ℝ) ↦ (f x : ℝ) * Real.log (f x)) =
      halfCircleSet.indicator (fun _ ↦ 2 * Real.log 2) := by
    ext x; by_cases hx : x ∈ halfCircleSet <;> simp [f, hx]
  have hint_log : Integrable (fun x : AddCircle (1 : ℝ) ↦ (f x : ℝ) * Real.log (f x))
      (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) := by
    rw [hfun_log]
    exact (integrableOn_const (hs := measure_ne_top _ halfCircleSet)).integrable_indicator
      measurableSet_halfCircleSet
  have hint_eq : ∫ x : AddCircle (1 : ℝ), (f x : ℝ) * Real.log (f x)
      ∂Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) = Real.log 2 := by
    rw [hfun_log, integral_indicator measurableSet_halfCircleSet,
      Measure.addHaarProbMeasure_addCircle_one_eq_volume, setIntegral_const, smul_eq_mul,
      volume_real_halfCircleSet]
    ring
  rw [hmeas_eq, haarDiffEntropy_withDensity (AddCircle (1 : ℝ)) hf_meas.aemeasurable hint_log,
    hint_eq, EReal.coe_neg]

/-- Conditional Kullback–Leibler divergence of `halfCircleJoint` equals `ENNReal.ofReal (log 2)`. -/
theorem halfCircleJoint_condKlDiv :
    (Channel.ofJoint halfCircleJoint).condKlDiv = ENNReal.ofReal (Real.log 2) := by
  have : StandardBorelSpace (AddCircle (1 : ℝ)) :=
    standardBorelSpace_of_compact_t2_secondCountable (AddCircle (1 : ℝ))
  rw [Channel.ofJoint_condKlDiv, halfCircleJoint, Measure.fst_prod,
    Measure.klDiv_prod_right, measure_univ, one_mul]
  have hkl : klDiv halfCircleMeasure (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) ≠ ⊤ := by
    rw [← haarDiffEntropy_ne_bot_iff, haarDiffEntropy_halfCircleMeasure]
    exact EReal.coe_ne_bot _
  have htoReal : (klDiv halfCircleMeasure (Measure.addHaarProbMeasure (AddCircle (1 : ℝ)))).toReal =
      Real.log 2 := by
    have h := toReal_haarDiffEntropy halfCircleMeasure
    rw [haarDiffEntropy_halfCircleMeasure, EReal.toReal_coe] at h
    linarith only [h]
  rw [← ENNReal.ofReal_toReal hkl, htoReal]

/-- Conditional differential entropy `h(Y | X) = -log 2` for the half-circle source. -/
theorem halfCircleJoint_entropy :
    (Channel.ofJoint halfCircleJoint).entropy = ((-Real.log 2 : ℝ) : EReal) := by
  rw [Channel.entropy_eq_neg_condKlDiv, halfCircleJoint_condKlDiv,
    EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg (by norm_num)), EReal.coe_neg]

/-- Conditional negentropy `-h(Y | X) = log 2` for the half-circle source. -/
theorem halfCircleJoint_negEntropy :
    (Channel.ofJoint halfCircleJoint).negEntropy = Real.log 2 := by
  rw [Channel.negEntropy_def, halfCircleJoint_condKlDiv,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]

/-- **Average subchannel conditional differential entropy (Section V)**:
`(1 / 2^n) ∑_{i=1}^{2^n} h(U_i | U_1^{i-1}, X^N) = -log 2`. -/
theorem halfCircleJoint_avg_subchannel_entropy (n : ℕ) :
    (∑ i : Fin (2 ^ n), (jointSubchannel halfCircleJoint n i).entropy.toReal) / (2 : ℝ) ^ n =
      -Real.log 2 := by
  have : StandardBorelSpace (AddCircle (1 : ℝ)) :=
    standardBorelSpace_of_compact_t2_secondCountable (AddCircle (1 : ℝ))
  have hkl : (Channel.ofJoint halfCircleJoint).condKlDiv ≠ ⊤ := by
    rw [halfCircleJoint_condKlDiv]
    exact ENNReal.ofReal_ne_top
  have hsum := sum_jointSubchannel_negEntropy halfCircleJoint hkl n
  have hsum_ent : ∑ i : Fin (2 ^ n), (jointSubchannel halfCircleJoint n i).entropy.toReal =
      -((2 : ℝ) ^ n * Real.log 2) := by
    have heq : ∀ i : Fin (2 ^ n),
        (jointSubchannel halfCircleJoint n i).entropy.toReal =
          -(jointSubchannel halfCircleJoint n i).negEntropy := fun i ↦
      Channel.toReal_entropy_eq_neg_negEntropy _
    simp_rw [heq, Finset.sum_neg_distrib, hsum, halfCircleJoint_negEntropy]
  rw [hsum_ent, neg_div, mul_div_cancel_left₀ _ (by positivity)]

private lemma polarTransform_add {Y : Type*} [AddCommGroup Y] :
    ∀ (n : ℕ) (x y : Fin (2 ^ n) → Y),
      polarTransform n (x + y) = polarTransform n x + polarTransform n y
  | 0, x, y => rfl
  | n + 1, x, y => by
    ext i
    simp only [polarTransform, Pi.add_apply]
    split_ifs with h
    · have hx : (fun j ↦ x (pairEquiv n (j, 0)) + y (pairEquiv n (j, 0)) +
          (x (pairEquiv n (j, 1)) + y (pairEquiv n (j, 1)))) =
          (fun j ↦ x (pairEquiv n (j, 0)) + x (pairEquiv n (j, 1))) +
          (fun j ↦ y (pairEquiv n (j, 0)) + y (pairEquiv n (j, 1))) := by
        ext j; simp only [Pi.add_apply]; abel
      rw [hx, polarTransform_add n]
      rfl
    · have hx : (fun j ↦ x (pairEquiv n (j, 1)) + y (pairEquiv n (j, 1))) =
          (fun j ↦ x (pairEquiv n (j, 1))) + (fun j ↦ y (pairEquiv n (j, 1))) := rfl
      rw [hx, polarTransform_add n]
      rfl

private lemma polarTransform_zero_fun {Y : Type*} [AddCommGroup Y] :
    ∀ (n : ℕ), polarTransform n (0 : Fin (2 ^ n) → Y) = 0
  | 0 => rfl
  | n + 1 => by
    ext i
    simp only [polarTransform, Pi.zero_apply, add_zero]
    split_ifs <;> exact congrFun (polarTransform_zero_fun n) _

private lemma polarTransformEquiv_symm_add {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (n : ℕ) (x y : Fin (2 ^ n) → Y) :
    (polarTransformEquiv Y n).symm (x + y) =
      (polarTransformEquiv Y n).symm x + (polarTransformEquiv Y n).symm y := by
  apply (polarTransformEquiv Y n).injective
  rw [MeasurableEquiv.apply_symm_apply, polarTransformEquiv_apply, polarTransform_add,
    ← polarTransformEquiv_apply, ← polarTransformEquiv_apply,
    MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]

private def invBasisSign : (n : ℕ) → Fin (2 ^ n) → Fin (2 ^ n) → ℤ
  | 0, _, _ => 1
  | n + 1, i, k =>
      let p := (pairEquiv n).symm k
      if h : i.1 < 2 ^ n then
        if p.2 = 0 then invBasisSign n ⟨i.1, h⟩ p.1 else 0
      else
        let i' : Fin (2 ^ n) :=
          ⟨i.1 - 2 ^ n, by have := i.2; have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := (by ring); omega⟩
        if p.2 = 0 then -invBasisSign n i' p.1 else invBasisSign n i' p.1

private lemma invBasisSign_cases :
    ∀ (n : ℕ) (i k : Fin (2 ^ n)),
      invBasisSign n i k = 0 ∨ invBasisSign n i k = 1 ∨ invBasisSign n i k = -1
  | 0, _, _ => Or.inr (Or.inl rfl)
  | n + 1, i, k => by
    dsimp only [invBasisSign]
    by_cases h1 : i.1 < 2 ^ n
    · simp only [h1, ↓reduceDIte]
      split_ifs
      · exact invBasisSign_cases n ⟨i.1, h1⟩ ((pairEquiv n).symm k).1
      · exact Or.inl rfl
    · simp only [h1, ↓reduceDIte]
      let i' : Fin (2 ^ n) :=
        ⟨i.1 - 2 ^ n, by have := i.2; have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := (by ring); omega⟩
      split_ifs
      · rcases invBasisSign_cases n i' ((pairEquiv n).symm k).1 with h | h | h
        · exact Or.inl (by change -invBasisSign n i' _ = 0; rw [h, neg_zero])
        · exact Or.inr (Or.inr (by change -invBasisSign n i' _ = -1; rw [h]))
        · exact Or.inr (Or.inl (by change -invBasisSign n i' _ = 1; rw [h]; norm_num))
      · exact invBasisSign_cases n i' ((pairEquiv n).symm k).1

private lemma polarTransform_invBasisSign_smul {Y : Type*} [AddCommGroup Y] :
    ∀ (n : ℕ) (i : Fin (2 ^ n)) (δ : Y),
      polarTransform n (fun k ↦ invBasisSign n i k • δ) = Pi.single i δ
  | 0, i, δ => by
    ext j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi hj
    rw [polarTransform_zero]
    simp [invBasisSign]
  | n + 1, i, δ => by
    ext r
    by_cases hi : i.1 < 2 ^ n
    · have hleft_fn : (fun j : Fin (2 ^ n) ↦
          invBasisSign (n + 1) i (pairEquiv n (j, 0)) • δ +
          invBasisSign (n + 1) i (pairEquiv n (j, 1)) • δ) =
          (fun j : Fin (2 ^ n) ↦ invBasisSign n ⟨i.1, hi⟩ j • δ) := by
        ext j; simp [invBasisSign, hi]
      have hright_fn : (fun j : Fin (2 ^ n) ↦
          invBasisSign (n + 1) i (pairEquiv n (j, 1)) • δ) = 0 := by
        ext j; simp [invBasisSign, hi]
      by_cases hr : r.1 < 2 ^ n
      · have hr_eq : r = halfSumEquiv n (.inl ⟨r.1, hr⟩) := by ext; simp
        rw [hr_eq, polarTransform_succ_left, hleft_fn,
          polarTransform_invBasisSign_smul n ⟨i.1, hi⟩ δ]
        by_cases hir : i.1 = r.1
        · have heq1 : (⟨r.1, hr⟩ : Fin (2 ^ n)) = ⟨i.1, hi⟩ := by ext; exact hir.symm
          have heq2 : halfSumEquiv n (.inl ⟨r.1, hr⟩) = i := by ext; exact hir.symm
          rw [heq2, heq1, Pi.single_eq_same, Pi.single_eq_same]
        · have hne1 : (⟨r.1, hr⟩ : Fin (2 ^ n)) ≠ ⟨i.1, hi⟩ := fun h ↦ hir (congrArg Fin.val h).symm
          have hne2 : halfSumEquiv n (.inl ⟨r.1, hr⟩) ≠ i := fun h ↦ hir (congrArg Fin.val h).symm
          simp [hne1, hne2]
      · have hr_lt : r.1 - 2 ^ n < 2 ^ n := by
          have hr2 : r.1 < 2 ^ n * 2 := by simpa [pow_succ] using r.2
          omega
        have hr_eq : r = halfSumEquiv n (.inr ⟨r.1 - 2 ^ n, hr_lt⟩) := by
          ext; simp only [halfSumEquiv_inr]; omega
        have hne : halfSumEquiv n (.inr ⟨r.1 - 2 ^ n, hr_lt⟩) ≠ i := by
          intro h; have hv := congrArg Fin.val h; simp only [halfSumEquiv_inr] at hv; omega
        rw [hr_eq, polarTransform_succ_right, hright_fn, polarTransform_zero_fun,
          Pi.single_eq_of_ne hne]
        rfl
    · have hi_lt : i.1 - 2 ^ n < 2 ^ n := by
        have hi2 : i.1 < 2 ^ n * 2 := by simpa [pow_succ] using i.2
        omega
      let i' : Fin (2 ^ n) := ⟨i.1 - 2 ^ n, hi_lt⟩
      have hleft_fn : (fun j : Fin (2 ^ n) ↦
          invBasisSign (n + 1) i (pairEquiv n (j, 0)) • δ +
          invBasisSign (n + 1) i (pairEquiv n (j, 1)) • δ) = 0 := by
        ext j; simp [invBasisSign, hi, neg_smul]
      have hright_fn : (fun j : Fin (2 ^ n) ↦
          invBasisSign (n + 1) i (pairEquiv n (j, 1)) • δ) =
          (fun j : Fin (2 ^ n) ↦ invBasisSign n i' j • δ) := by
        ext j; simp [invBasisSign, hi, i']
      by_cases hr : r.1 < 2 ^ n
      · have hr_eq : r = halfSumEquiv n (.inl ⟨r.1, hr⟩) := by ext; simp
        have hne : halfSumEquiv n (.inl ⟨r.1, hr⟩) ≠ i := by
          intro h; have hv := congrArg Fin.val h; simp only [halfSumEquiv_inl] at hv; omega
        rw [hr_eq, polarTransform_succ_left, hleft_fn, polarTransform_zero_fun,
          Pi.single_eq_of_ne hne]
        rfl
      · have hr_lt : r.1 - 2 ^ n < 2 ^ n := by
          have hr2 : r.1 < 2 ^ n * 2 := by simpa [pow_succ] using r.2
          omega
        have hr_eq : r = halfSumEquiv n (.inr ⟨r.1 - 2 ^ n, hr_lt⟩) := by
          ext; simp only [halfSumEquiv_inr]; omega
        rw [hr_eq, polarTransform_succ_right, hright_fn, polarTransform_invBasisSign_smul n i' δ]
        by_cases hir : i'.1 = r.1 - 2 ^ n
        · have heq1 : (⟨r.1 - 2 ^ n, hr_lt⟩ : Fin (2 ^ n)) = i' := by ext; exact hir.symm
          have heq2 : halfSumEquiv n (.inr ⟨r.1 - 2 ^ n, hr_lt⟩) = i := by
            ext; simp only [halfSumEquiv_inr]; dsimp [i'] at hir; omega
          rw [heq2, heq1, Pi.single_eq_same, Pi.single_eq_same]
        · have hne1 : (⟨r.1 - 2 ^ n, hr_lt⟩ : Fin (2 ^ n)) ≠ i' :=
            fun h ↦ hir (congrArg Fin.val h).symm
          have hne2 : halfSumEquiv n (.inr ⟨r.1 - 2 ^ n, hr_lt⟩) ≠ i := by
            intro h; have hv := congrArg Fin.val h; simp only [halfSumEquiv_inr] at hv
            apply hir; dsimp [i']; omega
          simp [hne1, hne2]

private lemma polarTransformEquiv_symm_single {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (n : ℕ) (i : Fin (2 ^ n)) (δ : Y) :
    (polarTransformEquiv Y n).symm (Pi.single i δ) = fun k ↦ invBasisSign n i k • δ := by
  apply (polarTransformEquiv Y n).injective
  rw [MeasurableEquiv.apply_symm_apply, polarTransformEquiv_apply, polarTransform_invBasisSign_smul]

private noncomputable def toSigned (y : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2) y).1

private lemma measurable_toSigned : Measurable toSigned :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)).measurable

private lemma coe_toSigned (y : AddCircle (1 : ℝ)) : (toSigned y : AddCircle (1 : ℝ)) = y :=
  AddCircle.coe_equivIoc

private lemma toSigned_mem_Ioc (y : AddCircle (1 : ℝ)) :
    toSigned y ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
  have h := (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2) y).2
  change toSigned y ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) at h
  simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h

private lemma toSigned_coe_of_mem {t : ℝ} (ht : t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    toSigned (t : AddCircle (1 : ℝ)) = t := by
  unfold toSigned
  have ht' : t ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using ht
  change ((AddCircle.equivIoc (1 : ℝ) (-1 / 2)) (t : AddCircle (1 : ℝ))).1 = t
  rw [AddCircle.equivIoc_coe_eq ht']

private lemma mem_halfCircleSet_iff (y : AddCircle (1 : ℝ)) :
    y ∈ halfCircleSet ↔ |toSigned y| ≤ 1 / 4 := by
  have hmem := toSigned_mem_Ioc y
  have hle : |toSigned y| ≤ |1| / 2 := by
    rw [abs_of_pos zero_lt_one, abs_le]
    exact ⟨by linarith [hmem.1], hmem.2⟩
  have hnorm : ‖(toSigned y : AddCircle (1 : ℝ))‖ = |toSigned y| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hle
  rw [halfCircleSet, Metric.mem_closedBall, dist_zero_right]
  conv_lhs => rw [← coe_toSigned y]
  rw [hnorm]

private lemma add_zsmul_coe_mem_halfCircleSet {y : AddCircle (1 : ℝ)} (hy : y ∈ halfCircleSet)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ 1 / 4 - (s : ℝ) * toSigned y) :
    y + s • (d : AddCircle (1 : ℝ)) ∈ halfCircleSet := by
  have hy_abs : |toSigned y| ≤ 1 / 4 := (mem_halfCircleSet_iff y).mp hy
  have hy_bd := abs_le.mp hy_abs
  have hsum_abs : |toSigned y + (s : ℝ) * d| ≤ 1 / 4 := by
    rw [abs_le]
    rcases hs with rfl | rfl <;>
      simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hd ⊢ <;>
      constructor <;> linarith
  have hcoe : y + s • (d : AddCircle (1 : ℝ)) =
      ((toSigned y + (s : ℝ) * d : ℝ) : AddCircle (1 : ℝ)) := by
    conv_lhs => rw [← coe_toSigned y]
    rcases hs with rfl | rfl
    · simp
    · simp
  have hle : |toSigned y + (s : ℝ) * d| ≤ |1| / 2 := by
    rw [abs_of_pos zero_lt_one]
    linarith
  have hnorm : ‖((toSigned y + (s : ℝ) * d : ℝ) : AddCircle (1 : ℝ))‖ =
      |toSigned y + (s : ℝ) * d| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hle
  rw [halfCircleSet, Metric.mem_closedBall, dist_zero_right, hcoe, hnorm]
  exact hsum_abs

private lemma volume_toSigned_Ioc {r : ℝ} (hr1 : r ≤ 1 / 2) :
    (volume : Measure (AddCircle (1 : ℝ))) {u : AddCircle (1 : ℝ) | toSigned u ∈ Set.Ioc 0 r} =
      ENNReal.ofReal r := by
  let S : Set (AddCircle (1 : ℝ)) := {u | toSigned u ∈ Set.Ioc 0 r}
  have hS : MeasurableSet S := measurableSet_Ioc.preimage measurable_toSigned
  rw [show {u : AddCircle (1 : ℝ) | toSigned u ∈ Set.Ioc 0 r} = S from rfl,
    AddCircle.add_projection_respects_measure (1 : ℝ) (-1 / 2) hS]
  have hpre : (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S) ∩ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) =
      Set.Ioc 0 r := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, S,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    constructor
    · rintro ⟨htS, htIoc⟩
      change toSigned (t : AddCircle (1 : ℝ)) ∈ Set.Ioc 0 r at htS
      rwa [toSigned_coe_of_mem htIoc] at htS
    · intro htr
      have htIoc : t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [htr.1], htr.2.trans hr1⟩
      refine ⟨?_, htIoc⟩
      rwa [toSigned_coe_of_mem htIoc]
  rw [hpre, Real.volume_Ioc, sub_zero]

private lemma halfCircleMeasure_toSigned_lt {s : ℤ} (hs : s = 1 ∨ s = -1) (u : ℝ) :
    halfCircleMeasure {y : AddCircle (1 : ℝ) | 1 / 4 - (s : ℝ) * toSigned y < u} ≤
      2 * ENNReal.ofReal u := by
  let A : Set (AddCircle (1 : ℝ)) := {y | 1 / 4 - (s : ℝ) * toSigned y < u}
  have hA : MeasurableSet A :=
    measurableSet_Iio.preimage (measurable_const.sub (measurable_const.mul measurable_toSigned))
  rw [show {y : AddCircle (1 : ℝ) | 1 / 4 - (s : ℝ) * toSigned y < u} = A from rfl,
    halfCircleMeasure, withDensity_apply _ hA]
  have hle_ind : ∫⁻ y in A, halfCircleSet.indicator (fun _ ↦ (2 : ℝ≥0∞)) y ∂volume =
      2 * volume (A ∩ halfCircleSet) := by
    rw [← lintegral_indicator hA]
    have hind : A.indicator (halfCircleSet.indicator (fun _ ↦ (2 : ℝ≥0∞))) =
        (A ∩ halfCircleSet).indicator (fun _ ↦ 2) := by
      ext y
      by_cases hyA : y ∈ A <;> by_cases hyH : y ∈ halfCircleSet <;> simp [hyA, hyH]
    rw [hind, lintegral_indicator (hA.inter measurableSet_halfCircleSet), lintegral_const,
      Measure.restrict_apply_univ]
  rw [hle_ind, AddCircle.add_projection_respects_measure (1 : ℝ) (-1 / 2)
    (hA.inter measurableSet_halfCircleSet)]
  have hvol_le : volume ((((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' (A ∩ halfCircleSet)) ∩
      Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)) ≤ ENNReal.ofReal u := by
    have ht_prop : ∀ t ∈ ((((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' (A ∩ halfCircleSet)) ∩
        Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)),
        1 / 4 - (s : ℝ) * t < u ∧ -1 / 4 ≤ t ∧ t ≤ 1 / 4 := by
      rintro t ⟨⟨htA, htH⟩, htIoc⟩
      have htIoc' : t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
        simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using htIoc
      have hts : toSigned (t : AddCircle (1 : ℝ)) = t := toSigned_coe_of_mem htIoc'
      have htA' : 1 / 4 - (s : ℝ) * t < u := by
        change 1 / 4 - (s : ℝ) * toSigned (t : AddCircle (1 : ℝ)) < u at htA
        simpa [hts] using htA
      have htH' : |t| ≤ 1 / 4 := by
        have := (mem_halfCircleSet_iff (t : AddCircle (1 : ℝ))).mp htH
        simpa [hts] using this
      have ⟨ht1, ht2⟩ := abs_le.mp htH'
      exact ⟨htA', by linarith, ht2⟩
    rcases hs with rfl | rfl
    · refine (measure_mono (t := Set.Icc (1 / 4 - u) (1 / 4)) fun t ht ↦ ?_).trans ?_
      · rcases ht_prop t ht with ⟨htA, _, ht2⟩; simp only [Int.cast_one, one_mul] at htA
        exact ⟨by linarith, ht2⟩
      · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · refine (measure_mono (t := Set.Icc (-1 / 4) (-1 / 4 + u)) fun t ht ↦ ?_).trans ?_
      · rcases ht_prop t ht with ⟨htA, ht1, _⟩; simp only [Int.cast_neg, Int.cast_one] at htA
        exact ⟨ht1, by linarith⟩
      · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  gcongr

private theorem measurePreserving_polarTransformEquiv_circle :
    ∀ n : ℕ, MeasurePreserving (polarTransformEquiv (AddCircle (1 : ℝ)) n)
      (Measure.pi (fun _ : Fin (2 ^ n) ↦ (volume : Measure (AddCircle (1 : ℝ)))))
      (Measure.pi (fun _ : Fin (2 ^ n) ↦ (volume : Measure (AddCircle (1 : ℝ)))))
  | 0 => MeasurePreserving.id _
  | n + 1 => by
      let μ : Measure (AddCircle (1 : ℝ)) := volume
      have hshear : MeasurePreserving (addShearMeasurableEquiv (AddCircle (1 : ℝ)))
          (μ.prod μ) (μ.prod μ) := by
        simpa [μ, Measure.addHaarProbMeasure_addCircle_one_eq_volume] using
          measurePreserving_addShear (AddCircle (1 : ℝ))
      have h1 := measurePreserving_pairPiMeasurableEquiv μ n
      have h2 := measurePreserving_pi (fun _ : Fin (2 ^ n) ↦ μ.prod μ)
        (fun _ : Fin (2 ^ n) ↦ μ.prod μ)
        (f := fun _ ↦ addShearMeasurableEquiv (AddCircle (1 : ℝ))) (fun _ ↦ hshear)
      have h3 := measurePreserving_arrowProdEquivProdArrow
        (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) (Fin (2 ^ n)) (fun _ ↦ μ) (fun _ ↦ μ)
      have h4 := (measurePreserving_polarTransformEquiv_circle n).prod
        (measurePreserving_polarTransformEquiv_circle n)
      have h5 := measurePreserving_sumPiEquivProdPi_symm
        (fun _ : Fin (2 ^ n) ⊕ Fin (2 ^ n) ↦ μ)
      have h6 := measurePreserving_piCongrLeft
        (fun _ : Fin (2 ^ (n + 1)) ↦ μ) (halfSumEquiv n)
      exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))

private def insertCoordEquiv (n : ℕ) (i : Fin (2 ^ n)) :
    ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) ≃ᵐ
      (Fin (2 ^ n) → AddCircle (1 : ℝ)) where
  toFun p j := if h : j = i then p.2 else p.1 ⟨j, h⟩
  invFun u := (fun j ↦ u j.1, u i)
  left_inv p := by
    ext j
    · simp [j.2]
    · simp
  right_inv u := by
    ext j; dsimp only
    split_ifs with h
    · rw [h]
    · rfl
  measurable_toFun := measurable_pi_iff.mpr fun j ↦ by
    change Measurable fun p : ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) ×
        AddCircle (1 : ℝ) ↦ if h : j = i then p.2 else p.1 ⟨j, h⟩
    by_cases h : j = i
    · simp only [h, ↓reduceDIte]; exact measurable_snd
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, h⟩ : {j : Fin (2 ^ n) // j ≠ i})).comp measurable_fst
  measurable_invFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1).prodMk (measurable_pi_apply i)

private lemma measurePreserving_insertCoordEquiv (n : ℕ) (i : Fin (2 ^ n)) :
    MeasurePreserving (insertCoordEquiv n i)
      ((Measure.pi (fun _ : {j : Fin (2 ^ n) // j ≠ i} ↦
        (volume : Measure (AddCircle (1 : ℝ))))).prod volume)
      (Measure.pi (fun _ : Fin (2 ^ n) ↦ (volume : Measure (AddCircle (1 : ℝ))))) where
  measurable := (insertCoordEquiv n i).measurable
  map_eq := by
    let μY : Measure (AddCircle (1 : ℝ)) := volume
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (insertCoordEquiv n i).measurable (MeasurableSet.univ_pi hs)]
    have hpre : (insertCoordEquiv n i) ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun j : {j : Fin (2 ^ n) // j ≠ i} ↦ s j.1)) ×ˢ s i := by
      ext ⟨z, u⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
        insertCoordEquiv, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk]
      constructor
      · intro h; exact ⟨fun j ↦ by simpa [j.2] using h j.1, by simpa using h i⟩
      · rintro ⟨hz, hu⟩ j
        by_cases hj : j = i <;> [simpa [hj] using hu; simpa [hj] using hz ⟨j, hj⟩]
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    let e_sub : {j : Fin (2 ^ n) // j ≠ i} ≃ {j : Fin (2 ^ n) // j ∈ Finset.univ.erase i} :=
      Equiv.subtypeEquivRight (by simp)
    have hprod_sub : (∏ j : {j : Fin (2 ^ n) // j ≠ i}, μY (s j.1)) =
        ∏ j ∈ Finset.univ.erase i, μY (s j) := by
      rw [Fintype.prod_equiv e_sub (fun j ↦ μY (s j.1)) (fun j ↦ μY (s j.1)) (fun _ ↦ rfl)]
      exact Finset.prod_coe_sort (Finset.univ.erase i) (fun j ↦ μY (s j))
    rw [hprod_sub, Finset.prod_erase_mul Finset.univ (fun j ↦ μY (s j)) (Finset.mem_univ i)]

private lemma prod_withDensity_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (μ.withDensity f)] [IsProbabilityMeasure (ν.withDensity g)] :
    (μ.withDensity f).prod (ν.withDensity g) =
      (μ.prod ν).withDensity (fun p ↦ f p.1 * g p.2) := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [withDensity_apply _ (hs.prod ht), withDensity_apply _ hs, withDensity_apply _ ht]
  have h1 : (∫⁻ a in s, f a ∂μ) * (∫⁻ b in t, g b ∂ν) =
      (∫⁻ a, s.indicator f a ∂μ) * (∫⁻ b, t.indicator g b ∂ν) := by
    rw [lintegral_indicator hs, lintegral_indicator ht]
  rw [h1, ← lintegral_prod_mul (hf.indicator hs).aemeasurable (hg.indicator ht).aemeasurable,
    ← lintegral_indicator (hs.prod ht)]
  refine lintegral_congr fun ⟨a, b⟩ ↦ ?_
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [ha, hb]

private lemma measure_pi_withDensity_fin :
    ∀ (m : ℕ) (d : Fin m → AddCircle (1 : ℝ) → ℝ≥0∞),
      (∀ k, Measurable (d k)) → (∀ k, IsProbabilityMeasure (volume.withDensity (d k))) →
      Measure.pi (fun k ↦ volume.withDensity (d k)) =
        (Measure.pi (fun _ : Fin m ↦ volume)).withDensity (fun y ↦ ∏ k, d k (y k))
  | 0, d, _, _ => by
      ext s _
      have huniv : ∀ (μ ν : Measure (Fin 0 → AddCircle (1 : ℝ))),
          μ Set.univ = 1 → ν Set.univ = 1 → μ s = ν s := fun μ ν hμ hν ↦
        Subsingleton.set_cases (p := fun s ↦ μ s = ν s) (by simp) (by rw [hμ, hν]) s
      refine huniv _ _ (by simp) ?_
      rw [withDensity_apply _ .univ, Measure.restrict_univ]
      have h1 : (fun y : Fin 0 → AddCircle (1 : ℝ) ↦ ∏ k : Fin 0, d k (y k)) = fun _ ↦ 1 := by
        ext y; simp
      rw [h1, lintegral_const, one_mul, measure_univ]
  | m + 1, d, hd_meas, hd_prob => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ AddCircle (1 : ℝ)) 0
      let d' : Fin m → AddCircle (1 : ℝ) → ℝ≥0∞ := fun k ↦ d k.succ
      have ih := measure_pi_withDensity_fin m d' (fun k ↦ hd_meas k.succ) (fun k ↦ hd_prob k.succ)
      have hmp1 := (measurePreserving_piFinSuccAbove
        (fun k : Fin (m + 1) ↦ volume.withDensity (d k)) 0).symm
      have hmp2 := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ (volume : Measure (AddCircle (1 : ℝ)))) 0)
      have hprob_tail : IsProbabilityMeasure
          ((Measure.pi (fun _ : Fin m ↦ volume)).withDensity (fun y ↦ ∏ k, d' k (y k))) := by
        rw [← ih]; infer_instance
      have hprod : (volume.withDensity (d 0)).prod
          ((Measure.pi (fun _ : Fin m ↦ volume)).withDensity (fun y ↦ ∏ k : Fin m, d' k (y k))) =
          ((volume : Measure (AddCircle (1 : ℝ))).prod
            (Measure.pi (fun _ : Fin m ↦ volume))).withDensity
            (fun p ↦ d 0 p.1 * ∏ k : Fin m, d' k (p.2 k)) :=
        prod_withDensity_eq volume (Measure.pi (fun _ : Fin m ↦ volume)) (hd_meas 0)
          (Finset.measurable_prod _ fun k _ ↦ (hd_meas k.succ).comp (measurable_pi_apply k))
      have htail_eq : (fun j : Fin m ↦ volume.withDensity (d (Fin.succAbove 0 j))) =
          fun k : Fin m ↦ volume.withDensity (d' k) := rfl
      rw [← hmp1.map_eq, htail_eq, ih, hprod]
      have hm_prod : Measurable (fun y : Fin (m + 1) → AddCircle (1 : ℝ) ↦ ∏ k, d k (y k)) :=
        Finset.measurable_prod _ fun k _ ↦ (hd_meas k).comp (measurable_pi_apply k)
      have hmap_wd : (((volume : Measure (AddCircle (1 : ℝ))).prod
          (Measure.pi (fun _ : Fin m ↦ volume))).withDensity
          (fun p ↦ d 0 p.1 * ∏ k : Fin m, d' k (p.2 k))).map e.symm =
          (((volume : Measure (AddCircle (1 : ℝ))).prod
            (Measure.pi (fun _ : Fin m ↦ volume))).map e.symm).withDensity
            (fun y ↦ ∏ k : Fin (m + 1), d k (y k)) := by
        ext s hs
        rw [Measure.map_apply e.symm.measurable hs,
          withDensity_apply _ (hs.preimage e.symm.measurable), withDensity_apply _ hs,
          ← lintegral_indicator (hs.preimage e.symm.measurable), ← lintegral_indicator hs,
          lintegral_map (hm_prod.indicator hs) e.symm.measurable]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : e.symm p ∈ s
        · simp only [Set.mem_preimage, hp, Set.indicator_of_mem, Fin.prod_univ_succ]; rfl
        · simp [hp]
      rw [hmap_wd, hmp2.symm.map_eq]

private lemma measure_pi_halfCircleMeasure (n : ℕ) :
    Measure.pi (fun _ : Fin (2 ^ n) ↦ halfCircleMeasure) =
      (Measure.pi (fun _ : Fin (2 ^ n) ↦ (volume : Measure (AddCircle (1 : ℝ))))).withDensity
        ({y : Fin (2 ^ n) → AddCircle (1 : ℝ) | ∀ k, y k ∈ halfCircleSet}.indicator
          (fun _ ↦ (2 : ℝ≥0∞) ^ (2 ^ n))) := by
  let d : AddCircle (1 : ℝ) → ℝ≥0∞ := halfCircleSet.indicator (fun _ ↦ 2)
  have hd : Measurable d := measurable_const.indicator measurableSet_halfCircleSet
  rw [show (fun _ : Fin (2 ^ n) ↦ halfCircleMeasure) = fun _ ↦ volume.withDensity d from rfl,
    measure_pi_withDensity_fin (2 ^ n) (fun _ ↦ d) (fun _ ↦ hd)
      (fun _ ↦ isProbabilityMeasure_halfCircleMeasure)]
  congr 1; ext y
  classical
  by_cases hy : ∀ k, y k ∈ halfCircleSet
  · have hconst : ∀ k : Fin (2 ^ n), d (y k) = 2 := fun k ↦ Set.indicator_of_mem (hy k) _
    have hy' : y ∈ {y : Fin (2 ^ n) → AddCircle (1 : ℝ) | ∀ k, y k ∈ halfCircleSet} := hy
    simp only [Set.indicator_of_mem hy', hconst, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · push Not at hy
    rcases hy with ⟨k, hk⟩
    have hnot : y ∉ {y : Fin (2 ^ n) → AddCircle (1 : ℝ) | ∀ k, y k ∈ halfCircleSet} :=
      fun h ↦ hk (h k)
    rw [Set.indicator_of_notMem hnot]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)

private noncomputable def halfCirclePi (n : ℕ) :
    Measure (Fin (2 ^ n) → AddCircle (1 : ℝ)) :=
  Measure.pi (fun _ ↦ halfCircleMeasure)

private instance isProbabilityMeasure_halfCirclePi (n : ℕ) :
    IsProbabilityMeasure (halfCirclePi n) := by
  unfold halfCirclePi; infer_instance

private noncomputable def halfCircleFullJoint (n : ℕ) (i : Fin (2 ^ n)) :
    Measure (({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ)) :=
  ((halfCirclePi n).map (polarTransformEquiv (AddCircle (1 : ℝ)) n)).map
    (insertCoordEquiv n i).symm

private instance isProbabilityMeasure_halfCircleFullJoint (n : ℕ) (i : Fin (2 ^ n)) :
    IsProbabilityMeasure (halfCircleFullJoint n i) := by
  unfold halfCircleFullJoint
  have : IsProbabilityMeasure ((halfCirclePi n).map (polarTransformEquiv (AddCircle (1 : ℝ)) n)) :=
    isProbabilityMeasure_map_of_measurable _ (polarTransformEquiv (AddCircle (1 : ℝ)) n).measurable
  exact isProbabilityMeasure_map_of_measurable _ (insertCoordEquiv n i).symm.measurable

private lemma halfCircleJoint_subchannel_condKlDiv_le_full (n : ℕ) (i : Fin (2 ^ n)) :
    (jointSubchannel halfCircleJoint n i).condKlDiv ≤
      klDiv (halfCircleFullJoint n i)
        ((halfCircleFullJoint n i).fst.prod (volume : Measure (AddCircle (1 : ℝ)))) := by
  let Y := AddCircle (1 : ℝ)
  let Z_full := {j : Fin (2 ^ n) // j ≠ i} → Y
  let μY : Measure Y := volume
  let T := polarTransformEquiv Y n
  let e_ins := insertCoordEquiv n i
  let Q_full := halfCircleFullJoint n i
  let projPrefix : Z_full → (Fin i.1 → Y) :=
    fun z r ↦ z ⟨⟨r.1, lt_trans r.2 i.2⟩, Fin.ne_of_lt r.2⟩
  have hprojPrefix : Measurable projPrefix := measurable_pi_iff.mpr fun r ↦ measurable_pi_apply _
  let Q_pref : Measure ((Fin i.1 → Y) × Y) := Q_full.map (Prod.map projPrefix id)
  have hQpref_prob : IsProbabilityMeasure Q_pref :=
    isProbabilityMeasure_map_of_measurable _ (hprojPrefix.prodMap measurable_id)
  let W := Channel.ofJoint halfCircleJoint
  have hrel : (jointSubchannel halfCircleJoint n i).condKlDiv =
      (polarSubchannel W n i).condKlDiv :=
    (jointSubchannel_rel_polarSubchannel halfCircleJoint n i).condKlDiv_eq
  have hW_snd : W.jointMeasure.map Prod.snd = halfCircleMeasure := by
    let eProd : ULift PUnit × Y ≃ᵐ PUnit × Y := uliftProdMeasurableEquiv PUnit Y
    let P' : Measure (ULift PUnit × Y) := halfCircleJoint.map eProd.symm
    have hjoint : W.jointMeasure = P' := P'.disintegrate P'.condKernel
    rw [hjoint]
    change (halfCircleJoint.map eProd.symm).map Prod.snd = halfCircleMeasure
    rw [Measure.map_map measurable_snd eProd.symm.measurable]
    have hcomp : Prod.snd ∘ (eProd.symm : PUnit × Y → ULift PUnit × Y) = Prod.snd := rfl
    rw [hcomp]
    ext s hs
    rw [Measure.map_apply measurable_snd hs, halfCircleJoint]
    have hpre : (Prod.snd : PUnit × Y → Y) ⁻¹' s = Set.univ ×ˢ s := by ext p; simp
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  have hm_drop : Measurable (fun f : Fin (2 ^ n) → W.Input × Y ↦ fun k ↦ (f k).2) :=
    measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hpi_drop : (Measure.pi (fun _ : Fin (2 ^ n) ↦ W.jointMeasure)).map
      (fun f : Fin (2 ^ n) → W.Input × Y ↦ fun k ↦ (f k).2) = halfCirclePi n := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hm_drop (MeasurableSet.univ_pi hs)]
    have hpre : (fun f : Fin (2 ^ n) → W.Input × Y ↦ fun k ↦ (f k).2) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun k ↦ Prod.snd ⁻¹' s k) := rfl
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Measure.map_apply measurable_snd (hs k), hW_snd]
  let u0 : W.Input := ⟨()⟩
  let e_unit : ((Fin i.1 → Y) × Y) ≃ᵐ (((Fin (2 ^ n) → W.Input) × (Fin i.1 → Y)) × Y) :=
    { toFun := fun p ↦ ((fun _ ↦ u0, p.1), p.2)
      invFun := fun q ↦ (q.1.2, q.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x, _⟩, _⟩ ↦ by
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        ext k; change u0 = x k; rcases (x k : ULift PUnit) with ⟨⟨⟩⟩; rfl
      measurable_toFun :=
        ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk measurable_fst).prodMk
          measurable_snd
      measurable_invFun := (measurable_snd.comp measurable_fst).prodMk measurable_snd }
  have hmap_joint : polarPrefixJoint W n i = Q_pref.map e_unit := by
    have hm_out : Measurable (fun y : Fin (2 ^ n) → Y ↦
        ((fun _ : Fin (2 ^ n) ↦ u0,
          fun r : Fin i.1 ↦ polarTransform n y ⟨r.1, lt_trans r.2 i.2⟩),
          polarTransform n y i)) :=
      ((measurable_pi_iff.mpr fun _ ↦ measurable_const).prodMk
        (measurable_pi_iff.mpr fun r ↦
          (measurable_pi_apply _).comp (measurable_polarTransform (Y := Y)))).prodMk
        ((measurable_pi_apply i).comp (measurable_polarTransform (Y := Y)))
    have hfun_eq : (fun f : Fin (2 ^ n) → W.Input × Y ↦
        ((fun k ↦ (f k).1,
          fun r : Fin i.1 ↦ polarTransform n (fun k ↦ (f k).2) ⟨r.1, lt_trans r.2 i.2⟩),
          polarTransform n (fun k ↦ (f k).2) i)) =
        (fun y : Fin (2 ^ n) → Y ↦
          ((fun _ : Fin (2 ^ n) ↦ u0,
            fun r : Fin i.1 ↦ polarTransform n y ⟨r.1, lt_trans r.2 i.2⟩),
            polarTransform n y i)) ∘
        (fun f : Fin (2 ^ n) → W.Input × Y ↦ fun k ↦ (f k).2) := by
      ext f k
      · change (f k).1 = u0; rcases ((f k).1 : ULift PUnit) with ⟨⟨⟩⟩; rfl
      · rfl
      · rfl
    change (Measure.pi (fun _ : Fin (2 ^ n) ↦ W.jointMeasure)).map _ = Q_pref.map e_unit
    rw [hfun_eq, ← Measure.map_map hm_out hm_drop, hpi_drop]
    unfold Q_pref Q_full halfCircleFullJoint
    rw [Measure.map_map e_unit.measurable (hprojPrefix.prodMap measurable_id),
      Measure.map_map (e_unit.measurable.comp (hprojPrefix.prodMap measurable_id))
        e_ins.symm.measurable,
      Measure.map_map ((e_unit.measurable.comp (hprojPrefix.prodMap measurable_id)).comp
        e_ins.symm.measurable) T.measurable]
    congr 1; ext y <;>
      simp [Function.comp_apply, e_unit, e_ins, insertCoordEquiv, projPrefix, T,
        polarTransformEquiv_apply]
  have hmap_prod : (Q_pref.map e_unit).fst.prod μY = (Q_pref.fst.prod μY).map e_unit := by
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply e_unit.measurable (hA.prod hB)]
    have hpre : e_unit ⁻¹' (A ×ˢ B) =
        ((fun u : Fin i.1 → Y ↦ (fun _ : Fin (2 ^ n) ↦ u0, u)) ⁻¹' A) ×ˢ B := rfl
    have hmA : MeasurableSet ((fun u : Fin i.1 → Y ↦ (fun _ : Fin (2 ^ n) ↦ u0, u)) ⁻¹' A) :=
      hA.preimage (measurable_const.prodMk measurable_id)
    rw [hpre, Measure.prod_prod, Measure.fst_apply hA,
      Measure.map_apply e_unit.measurable (hA.preimage measurable_fst), Measure.fst_apply hmA]
    rfl
  have hsub_eq_pref : (jointSubchannel halfCircleJoint n i).condKlDiv =
      klDiv Q_pref (Q_pref.fst.prod μY) := by
    rw [hrel, Channel.condKlDiv_def, polarSubchannel_jointMeasure,
      Measure.addHaarProbMeasure_addCircle_one_eq_volume]
    change klDiv (polarPrefixJoint W n i) ((polarPrefixJoint W n i).fst.prod μY) =
      klDiv Q_pref (Q_pref.fst.prod μY)
    rw [hmap_joint, hmap_prod, klDiv_map_measurableEquiv _ _ e_unit]
  rw [hsub_eq_pref]
  have hprod_map : Q_pref.fst.prod μY = (Q_full.fst.prod μY).map (Prod.map projPrefix id) := by
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply (hprojPrefix.prodMap measurable_id) (hA.prod hB),
      Measure.fst_apply hA, Measure.map_apply (hprojPrefix.prodMap measurable_id)
        (hA.preimage measurable_fst)]
    have hpre1 : (Prod.map projPrefix (id : Y → Y)) ⁻¹' (A ×ˢ B) = (projPrefix ⁻¹' A) ×ˢ B := rfl
    have hpre2 : (Prod.map projPrefix (id : Y → Y)) ⁻¹'
        ((Prod.fst : (Fin i.1 → Y) × Y → _) ⁻¹' A) =
        (Prod.fst : Z_full × Y → Z_full) ⁻¹' (projPrefix ⁻¹' A) := rfl
    rw [hpre1, hpre2, Measure.prod_prod, Measure.fst_apply (hA.preimage hprojPrefix)]
  rw [hprod_map]
  exact klDiv_map_le Q_full (Q_full.fst.prod μY) (hprojPrefix.prodMap measurable_id)

private noncomputable def halfCircleFullDensity (n : ℕ) (i : Fin (2 ^ n))
    (p : ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  {p : ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) |
    ∀ k, (polarTransformEquiv (AddCircle (1 : ℝ)) n).symm (insertCoordEquiv n i p) k ∈
      halfCircleSet}.indicator (fun _ ↦ (2 : ℝ≥0∞) ^ (2 ^ n)) p

private lemma measurable_halfCircleFullDensity (n : ℕ) (i : Fin (2 ^ n)) :
    Measurable (halfCircleFullDensity n i) := by
  have hset : MeasurableSet
      {p : ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) |
        ∀ k, (polarTransformEquiv (AddCircle (1 : ℝ)) n).symm (insertCoordEquiv n i p) k ∈
          halfCircleSet} := by
    have heq : {p : ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) |
        ∀ k, (polarTransformEquiv (AddCircle (1 : ℝ)) n).symm (insertCoordEquiv n i p) k ∈
          halfCircleSet} =
        ⋂ k : Fin (2 ^ n), (fun p ↦
          (polarTransformEquiv (AddCircle (1 : ℝ)) n).symm (insertCoordEquiv n i p) k) ⁻¹'
            halfCircleSet := by ext p; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_halfCircleSet.preimage
      ((measurable_pi_apply k).comp
        ((polarTransformEquiv (AddCircle (1 : ℝ)) n).symm.measurable.comp
          (insertCoordEquiv n i).measurable))
  exact measurable_const.indicator hset

private lemma halfCircleFullJoint_eq_withDensity (n : ℕ) (i : Fin (2 ^ n)) :
    halfCircleFullJoint n i =
      ((Measure.pi (fun _ : {j : Fin (2 ^ n) // j ≠ i} ↦
        (volume : Measure (AddCircle (1 : ℝ))))).prod volume).withDensity
        (halfCircleFullDensity n i) := by
  classical
  let μ₀ : Measure (Fin (2 ^ n) → AddCircle (1 : ℝ)) := Measure.pi (fun _ ↦ volume)
  let μZ : Measure ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) := Measure.pi (fun _ ↦ volume)
  let T := polarTransformEquiv (AddCircle (1 : ℝ)) n
  let e_ins := insertCoordEquiv n i
  have hcomp_mp : MeasurePreserving (e_ins.symm ∘ T) μ₀ (μZ.prod volume) :=
    (measurePreserving_insertCoordEquiv n i).symm.comp
      (measurePreserving_polarTransformEquiv_circle n)
  ext s hs
  unfold halfCircleFullJoint halfCirclePi
  rw [Measure.map_apply e_ins.symm.measurable hs,
    Measure.map_apply T.measurable (hs.preimage e_ins.symm.measurable),
    measure_pi_halfCircleMeasure n,
    withDensity_apply _ ((hs.preimage e_ins.symm.measurable).preimage T.measurable),
    withDensity_apply _ hs,
    ← lintegral_indicator ((hs.preimage e_ins.symm.measurable).preimage T.measurable),
    ← lintegral_indicator hs,
    ← hcomp_mp.lintegral_comp_emb (e_ins.symm.measurableEmbedding.comp T.measurableEmbedding)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : e_ins.symm (T y) ∈ s
  · simp only [Function.comp_apply, Set.mem_preimage, hy, Set.indicator_of_mem,
      halfCircleFullDensity]
    by_cases hy_mem : ∀ k, y k ∈ halfCircleSet
    · have h2 : e_ins.symm (T y) ∈
          {p : ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) |
            ∀ k, T.symm (e_ins p) k ∈ halfCircleSet} := fun k ↦ by
        simp only [e_ins.apply_symm_apply, T.symm_apply_apply]; exact hy_mem k
      rw [Set.indicator_of_mem hy_mem, Set.indicator_of_mem h2]
    · have h2 : e_ins.symm (T y) ∉
          {p : ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) |
            ∀ k, T.symm (e_ins p) k ∈ halfCircleSet} := fun h ↦ by
        apply hy_mem; intro k
        have := h k
        simpa only [e_ins.apply_symm_apply, T.symm_apply_apply] using this
      rw [Set.indicator_of_notMem hy_mem, Set.indicator_of_notMem h2]
  · simp [hy]

private noncomputable def halfCircleFullMargin (n : ℕ) (i : Fin (2 ^ n))
    (z : {j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ∫⁻ u : AddCircle (1 : ℝ), halfCircleFullDensity n i (z, u) ∂volume

private lemma measurable_halfCircleFullMargin (n : ℕ) (i : Fin (2 ^ n)) :
    Measurable (halfCircleFullMargin n i) :=
  (measurable_halfCircleFullDensity n i).lintegral_prod_right'

private lemma halfCircleFullMargin_le (n : ℕ) (i : Fin (2 ^ n))
    (z : {j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) :
    halfCircleFullMargin n i z ≤ (2 : ℝ≥0∞) ^ (2 ^ n) := by
  have hle : ∀ u, halfCircleFullDensity n i (z, u) ≤ (2 : ℝ≥0∞) ^ (2 ^ n) := fun u ↦
    Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ bot_le) (z, u)
  calc halfCircleFullMargin n i z
      ≤ ∫⁻ _ : AddCircle (1 : ℝ), (2 : ℝ≥0∞) ^ (2 ^ n) ∂volume := lintegral_mono hle
    _ = (2 : ℝ≥0∞) ^ (2 ^ n) := by simp

private lemma halfCircleFullMargin_ne_top (n : ℕ) (i : Fin (2 ^ n))
    (z : {j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) :
    halfCircleFullMargin n i z ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (halfCircleFullMargin_le n i z)

private lemma halfCircleFullJoint_fst_eq_withDensity (n : ℕ) (i : Fin (2 ^ n)) :
    (halfCircleFullJoint n i).fst =
      (Measure.pi (fun _ : {j : Fin (2 ^ n) // j ≠ i} ↦
        (volume : Measure (AddCircle (1 : ℝ))))).withDensity (halfCircleFullMargin n i) := by
  ext A hA
  rw [Measure.fst_apply hA, halfCircleFullJoint_eq_withDensity n i,
    withDensity_apply _ (hA.preimage measurable_fst), withDensity_apply _ hA,
    ← lintegral_indicator (hA.preimage measurable_fst), ← lintegral_indicator hA,
    lintegral_prod _ ((measurable_halfCircleFullDensity n i).indicator
      (hA.preimage measurable_fst)).aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ A <;> simp [hz, halfCircleFullMargin]

private lemma halfCircleFullJoint_fst_prod_eq_withDensity (n : ℕ) (i : Fin (2 ^ n)) :
    (halfCircleFullJoint n i).fst.prod (volume : Measure (AddCircle (1 : ℝ))) =
      ((Measure.pi (fun _ : {j : Fin (2 ^ n) // j ≠ i} ↦
        (volume : Measure (AddCircle (1 : ℝ))))).prod volume).withDensity
        (fun p ↦ halfCircleFullMargin n i p.1) := by
  let μZ := Measure.pi (fun _ : {j : Fin (2 ^ n) // j ≠ i} ↦
    (volume : Measure (AddCircle (1 : ℝ))))
  rw [halfCircleFullJoint_fst_eq_withDensity n i]
  have h1 : (volume : Measure (AddCircle (1 : ℝ))) = volume.withDensity (fun _ ↦ 1) := by simp
  have : IsProbabilityMeasure (μZ.withDensity (halfCircleFullMargin n i)) := by
    rw [← halfCircleFullJoint_fst_eq_withDensity n i]; infer_instance
  have : IsProbabilityMeasure ((volume : Measure (AddCircle (1 : ℝ))).withDensity (fun _ ↦ 1)) := by
    rw [← h1]; infer_instance
  conv_lhs => arg 2; rw [h1]
  rw [prod_withDensity_eq μZ volume (measurable_halfCircleFullMargin n i) measurable_const]
  simp [μZ]

private noncomputable def halfCircleCondRN (n : ℕ) (i : Fin (2 ^ n))
    (p : ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  if 0 < halfCircleFullMargin n i p.1 then
    halfCircleFullDensity n i p / halfCircleFullMargin n i p.1
  else 0

private lemma measurable_halfCircleCondRN (n : ℕ) (i : Fin (2 ^ n)) :
    Measurable (halfCircleCondRN n i) :=
  Measurable.ite
    ((measurableSet_lt measurable_const (measurable_halfCircleFullMargin n i)).preimage
      measurable_fst)
    ((measurable_halfCircleFullDensity n i).div
      ((measurable_halfCircleFullMargin n i).comp measurable_fst))
    measurable_const

private lemma halfCircleFullJoint_eq_condWithDensity (n : ℕ) (i : Fin (2 ^ n)) :
    halfCircleFullJoint n i =
      ((halfCircleFullJoint n i).fst.prod (volume : Measure (AddCircle (1 : ℝ)))).withDensity
        (halfCircleCondRN n i) := by
  ext A hA
  conv_lhs => rw [halfCircleFullJoint_eq_withDensity n i]
  conv_rhs => rw [halfCircleFullJoint_fst_prod_eq_withDensity n i]
  have hm_f : Measurable (fun p : ({j : Fin (2 ^ n) // j ≠ i} → AddCircle (1 : ℝ)) ×
      AddCircle (1 : ℝ) ↦ halfCircleFullMargin n i p.1) :=
    (measurable_halfCircleFullMargin n i).comp measurable_fst
  have hmul := lintegral_withDensity_eq_lintegral_mul
    ((Measure.pi (fun _ : {j : Fin (2 ^ n) // j ≠ i} ↦
      (volume : Measure (AddCircle (1 : ℝ))))).prod volume)
    hm_f ((measurable_halfCircleCondRN n i).indicator hA)
  rw [withDensity_apply _ hA, withDensity_apply _ hA,
    ← lintegral_indicator hA, ← lintegral_indicator hA, hmul,
    lintegral_prod _ ((measurable_halfCircleFullDensity n i).indicator hA).aemeasurable,
    lintegral_prod _ (hm_f.mul ((measurable_halfCircleCondRN n i).indicator hA)).aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  by_cases hGz : 0 < halfCircleFullMargin n i z
  · refine lintegral_congr fun u ↦ ?_
    by_cases hzu : (z, u) ∈ A
    · simp only [Pi.mul_apply, Set.indicator_of_mem hzu, halfCircleCondRN, hGz, ↓reduceIte]
      rw [ENNReal.mul_div_cancel (ne_of_gt hGz) (halfCircleFullMargin_ne_top n i z)]
    · simp [hzu]
  · have hGz0 : halfCircleFullMargin n i z = 0 := le_antisymm (not_lt.mp hGz) bot_le
    have hgae : ∀ᵐ u ∂(volume : Measure (AddCircle (1 : ℝ))),
        halfCircleFullDensity n i (z, u) = 0 :=
      (lintegral_eq_zero_iff
        ((measurable_halfCircleFullDensity n i).comp (measurable_const.prodMk measurable_id))).mp
        hGz0
    refine lintegral_congr_ae ?_
    filter_upwards [hgae] with u hu
    by_cases hzu : (z, u) ∈ A <;> simp [hzu, hu, hGz0]

private noncomputable def halfCircleCoordSlack (n : ℕ) (i k : Fin (2 ^ n))
    (y : Fin (2 ^ n) → AddCircle (1 : ℝ)) : ℝ :=
  1 / 4 - (invBasisSign n i k : ℝ) * toSigned (y k)

private lemma measurable_halfCircleCoordSlack (n : ℕ) (i k : Fin (2 ^ n)) :
    Measurable (halfCircleCoordSlack n i k) :=
  measurable_const.sub (measurable_const.mul (measurable_toSigned.comp (measurable_pi_apply k)))

private def halfCircleSupportSet (n : ℕ) (i : Fin (2 ^ n)) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun k ↦ invBasisSign n i k ≠ 0

private noncomputable def halfCircleMarginRadius (n : ℕ) (i : Fin (2 ^ n))
    (y : Fin (2 ^ n) → AddCircle (1 : ℝ)) : ℝ :=
  if hK : (halfCircleSupportSet n i).Nonempty then
    (halfCircleSupportSet n i).inf' hK (fun k ↦ halfCircleCoordSlack n i k y)
  else 1 / 2

private lemma measurable_halfCircleMarginRadius (n : ℕ) (i : Fin (2 ^ n)) :
    Measurable (halfCircleMarginRadius n i) := by
  unfold halfCircleMarginRadius; split_ifs with hK
  · refine measurable_of_Iio fun c ↦ ?_
    have hpre : (fun y ↦ (halfCircleSupportSet n i).inf' hK
        (fun k ↦ halfCircleCoordSlack n i k y)) ⁻¹' Set.Iio c =
        ⋃ k ∈ halfCircleSupportSet n i, {y | halfCircleCoordSlack n i k y < c} := by
      ext y; simp [Finset.inf'_lt_iff hK]
    rw [hpre]
    exact MeasurableSet.biUnion (halfCircleSupportSet n i).countable_toSet fun k _ ↦
      measurableSet_Iio.preimage (measurable_halfCircleCoordSlack n i k)
  · exact measurable_const

private lemma halfCircleMarginRadius_le_half (n : ℕ) (i : Fin (2 ^ n))
    {y : Fin (2 ^ n) → AddCircle (1 : ℝ)} (hy : ∀ k, y k ∈ halfCircleSet) :
    halfCircleMarginRadius n i y ≤ 1 / 2 := by
  unfold halfCircleMarginRadius; split_ifs with hK
  · rcases hK with ⟨k, hk⟩
    refine (Finset.inf'_le (fun k ↦ halfCircleCoordSlack n i k y) hk).trans ?_
    have hy_abs := abs_le.mp ((mem_halfCircleSet_iff (y k)).mp (hy k))
    have hne : invBasisSign n i k ≠ 0 := (Finset.mem_filter.mp hk).2
    rcases invBasisSign_cases n i k with h0 | h1 | h1
    · exact absurd h0 hne
    · simp [halfCircleCoordSlack, h1]; linarith
    · simp [halfCircleCoordSlack, h1]; linarith
  · exact le_rfl

private lemma halfCircleFullMargin_ge (n : ℕ) (i : Fin (2 ^ n))
    {y : Fin (2 ^ n) → AddCircle (1 : ℝ)} (hy : ∀ k, y k ∈ halfCircleSet) :
    (2 : ℝ≥0∞) ^ (2 ^ n) * ENNReal.ofReal (halfCircleMarginRadius n i y) ≤
      halfCircleFullMargin n i
        ((insertCoordEquiv n i).symm (polarTransformEquiv (AddCircle (1 : ℝ)) n y)).1 := by
  let Y := AddCircle (1 : ℝ)
  let T := polarTransformEquiv Y n
  let e_ins := insertCoordEquiv n i
  let z := (e_ins.symm (T y)).1
  let u₀ := (e_ins.symm (T y)).2
  have hR_half : halfCircleMarginRadius n i y ≤ 1 / 2 := halfCircleMarginRadius_le_half n i hy
  let S_u : Set Y := {u : Y | toSigned (u - u₀) ∈ Set.Ioc 0 (halfCircleMarginRadius n i y)}
  have hS_sub : S_u ⊆ {u : Y | halfCircleFullDensity n i (z, u) = (2 : ℝ≥0∞) ^ (2 ^ n)} := by
    intro u hu
    dsimp only [S_u, Set.mem_ofPred_eq] at hu
    let d := toSigned (u - u₀)
    have h_ins_eq : e_ins (z, u) = T y + Pi.single i (d : Y) := by
      ext j
      by_cases hj : j = i
      · have hcoe : (d : Y) = u - u₀ := coe_toSigned (u - u₀)
        change (if h : j = i then u else z ⟨j, h⟩) =
          T y j + (Pi.single i (d : Y) : Fin (2 ^ n) → Y) j
        simp only [hj, ↓reduceDIte, Pi.single_eq_same, hcoe]
        change u = u₀ + (u - u₀); abel
      · change (if h : j = i then u else z ⟨j, h⟩) =
          T y j + (Pi.single i (d : Y) : Fin (2 ^ n) → Y) j
        simp [hj, z, e_ins, insertCoordEquiv]
    have h_symm : T.symm (e_ins (z, u)) = fun k ↦ y k + invBasisSign n i k • (d : Y) := by
      rw [h_ins_eq, polarTransformEquiv_symm_add, T.symm_apply_apply,
        polarTransformEquiv_symm_single]
      rfl
    have hmem_all : ∀ k, (polarTransformEquiv (AddCircle (1 : ℝ)) n).symm
        (insertCoordEquiv n i (z, u)) k ∈ halfCircleSet := by
      intro k; change T.symm (e_ins (z, u)) k ∈ halfCircleSet; rw [h_symm]
      rcases invBasisSign_cases n i k with hs0 | hs1
      · simpa [hs0] using hy k
      · have hk_ne : invBasisSign n i k ≠ 0 := by rcases hs1 with h | h <;> simp [h]
        have hk_mem : k ∈ halfCircleSupportSet n i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne⟩
        have hR_le_v : halfCircleMarginRadius n i y ≤ halfCircleCoordSlack n i k y := by
          unfold halfCircleMarginRadius; split_ifs with hK
          · exact Finset.inf'_le (fun k ↦ halfCircleCoordSlack n i k y) hk_mem
          · exact absurd ⟨k, hk_mem⟩ hK
        exact add_zsmul_coe_mem_halfCircleSet (hy k) hs1 hu.1.le
          (by dsimp [halfCircleCoordSlack] at hR_le_v; linarith [hu.2])
    simp [halfCircleFullDensity, hmem_all]
  have hS_meas : MeasurableSet S_u :=
    measurableSet_Ioc.preimage (measurable_toSigned.comp (measurable_id.sub measurable_const))
  have hvol_Su : (volume : Measure Y) S_u = ENNReal.ofReal (halfCircleMarginRadius n i y) := by
    have hmap : (volume : Measure Y).map (fun u : Y ↦ u - u₀) = volume :=
      (measurePreserving_sub_right (volume : Measure Y) u₀).map_eq
    have hm_sub : Measurable (fun u : Y ↦ u - u₀) := measurable_id.sub measurable_const
    have hpre : (fun u : Y ↦ u - u₀) ⁻¹'
        (toSigned ⁻¹' Set.Ioc 0 (halfCircleMarginRadius n i y)) = S_u := rfl
    rw [← hpre, ← Measure.map_apply hm_sub (measurableSet_Ioc.preimage measurable_toSigned), hmap]
    exact volume_toSigned_Ioc hR_half
  calc (2 : ℝ≥0∞) ^ (2 ^ n) * ENNReal.ofReal (halfCircleMarginRadius n i y)
      = ∫⁻ _ in S_u, (2 : ℝ≥0∞) ^ (2 ^ n) ∂volume := by
        rw [lintegral_const, Measure.restrict_apply_univ, hvol_Su]
    _ ≤ ∫⁻ u in S_u, halfCircleFullDensity n i (z, u) ∂volume :=
        setLIntegral_mono' hS_meas fun u hu ↦ by rw [hS_sub hu]
    _ ≤ halfCircleFullMargin n i z := setLIntegral_le_lintegral _ _

private lemma halfCirclePi_map_eval (n : ℕ) (k : Fin (2 ^ n)) :
    (halfCirclePi n).map (fun y : Fin (2 ^ n) → AddCircle (1 : ℝ) ↦ y k) = halfCircleMeasure := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply k) hs, halfCirclePi]
  have hpre : (fun y : Fin (2 ^ n) → AddCircle (1 : ℝ) ↦ y k) ⁻¹' s =
      Set.univ.pi (fun j ↦ if j = k then s else Set.univ) := by ext y; simp
  rw [hpre, Measure.pi_pi]
  have hite : ∀ j : Fin (2 ^ n),
      halfCircleMeasure (if j = k then s else Set.univ) =
        if j = k then halfCircleMeasure s else 1 := fun j ↦ by split_ifs <;> simp
  simp_rw [hite]; simp

private lemma hae_halfCirclePi_mem (n : ℕ) :
    ∀ᵐ y ∂(halfCirclePi n), ∀ k, y k ∈ halfCircleSet := by
  rw [ae_iff]
  have hsub : {y : Fin (2 ^ n) → AddCircle (1 : ℝ) | ¬∀ k, y k ∈ halfCircleSet} =
      ⋃ k : Fin (2 ^ n), {y | y k ∉ halfCircleSet} := by ext y; simp
  rw [hsub, measure_iUnion_null_iff]
  intro k
  have hpre_k : {y : Fin (2 ^ n) → AddCircle (1 : ℝ) | y k ∉ halfCircleSet} =
      (fun y : Fin (2 ^ n) → AddCircle (1 : ℝ) ↦ y k) ⁻¹' halfCircleSetᶜ := rfl
  rw [hpre_k, ← Measure.map_apply (measurable_pi_apply k) measurableSet_halfCircleSet.compl,
    halfCirclePi_map_eval n k, halfCircleMeasure,
    withDensity_apply _ measurableSet_halfCircleSet.compl]
  exact lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_mem measurableSet_halfCircleSet.compl).mono
    fun y hy ↦ Set.indicator_of_notMem hy _)

private lemma halfCirclePi_coordSlack_lt (n : ℕ) (i k : Fin (2 ^ n))
    (hk : invBasisSign n i k ≠ 0) (u : ℝ) :
    halfCirclePi n {y : Fin (2 ^ n) → AddCircle (1 : ℝ) | halfCircleCoordSlack n i k y < u} ≤
      2 * ENNReal.ofReal u := by
  have hs : invBasisSign n i k = 1 ∨ invBasisSign n i k = -1 := by
    rcases invBasisSign_cases n i k with h0 | h1
    · exact absurd h0 hk
    · exact h1
  have hpre_v : {y : Fin (2 ^ n) → AddCircle (1 : ℝ) | halfCircleCoordSlack n i k y < u} =
      (fun y : Fin (2 ^ n) → AddCircle (1 : ℝ) ↦ y k) ⁻¹'
        {y : AddCircle (1 : ℝ) | 1 / 4 - (invBasisSign n i k : ℝ) * toSigned y < u} := rfl
  have hmeas_v : MeasurableSet
      {y : AddCircle (1 : ℝ) | 1 / 4 - (invBasisSign n i k : ℝ) * toSigned y < u} :=
    measurableSet_Iio.preimage (measurable_const.sub (measurable_const.mul measurable_toSigned))
  rw [hpre_v, ← Measure.map_apply (measurable_pi_apply k) hmeas_v, halfCirclePi_map_eval n k]
  exact halfCircleMeasure_toSigned_lt hs u

private lemma hae_halfCircleMarginRadius_pos (n : ℕ) (i : Fin (2 ^ n)) :
    ∀ᵐ y ∂(halfCirclePi n), 0 < halfCircleMarginRadius n i y := by
  rw [ae_iff]
  by_cases hK : (halfCircleSupportSet n i).Nonempty
  · have hsub : {y : Fin (2 ^ n) → AddCircle (1 : ℝ) | ¬(0 < halfCircleMarginRadius n i y)} ⊆
        ⋃ k ∈ halfCircleSupportSet n i,
          {y : Fin (2 ^ n) → AddCircle (1 : ℝ) | halfCircleCoordSlack n i k y ≤ 0} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, not_lt, halfCircleMarginRadius, hK, ↓reduceDIte] at hy
      obtain ⟨k, hk, hvk⟩ :=
        (Finset.inf'_le_iff (f := fun k ↦ halfCircleCoordSlack n i k y) hK).mp hy
      exact Set.mem_biUnion hk hvk
    refine measure_mono_null hsub
      ((measure_biUnion_null_iff (halfCircleSupportSet n i).countable_toSet).mpr ?_)
    intro k hk
    have hkne : invBasisSign n i k ≠ 0 := (Finset.mem_filter.mp hk).2
    have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ≥0∞) * ENNReal.ofReal (1 / ((m : ℝ) + 1)))
        atTop (nhds 0) := by
      have ht1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht2 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (nhds 0) := by
        simpa using ENNReal.tendsto_ofReal ht1
      simpa using ENNReal.Tendsto.const_mul ht2 (Or.inr (by simp))
    refine le_antisymm ?_ bot_le
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m : ℕ ↦ ?_
    have hsub2 : {y : Fin (2 ^ n) → AddCircle (1 : ℝ) | halfCircleCoordSlack n i k y ≤ 0} ⊆
        {y : Fin (2 ^ n) → AddCircle (1 : ℝ) |
          halfCircleCoordSlack n i k y < 1 / ((m : ℝ) + 1)} :=
      fun y hy ↦ lt_of_le_of_lt hy (by positivity : (0 : ℝ) < _)
    exact (measure_mono hsub2).trans (halfCirclePi_coordSlack_lt n i k hkne (1 / ((m : ℝ) + 1)))
  · have hhalf : ∀ y, halfCircleMarginRadius n i y = 1 / 2 := fun y ↦ by
      simp [halfCircleMarginRadius, hK]
    simp [hhalf]

private lemma halfCircleMarginRadius_layercake_le (n : ℕ) (i : Fin (2 ^ n)) :
    ∫⁻ y, ENNReal.ofReal (-Real.log (halfCircleMarginRadius n i y)) ∂(halfCirclePi n) ≤
      ENNReal.ofReal (Real.log ((2 : ℝ) ^ n) + Real.log 2 + 1) := by
  let L : (Fin (2 ^ n) → AddCircle (1 : ℝ)) → ℝ :=
    fun y ↦ -Real.log (halfCircleMarginRadius n i y)
  have hL_meas : Measurable L := (measurable_halfCircleMarginRadius n i).log.neg
  have hL_nn : 0 ≤ᵐ[halfCirclePi n] L := by
    filter_upwards [hae_halfCirclePi_mem n, hae_halfCircleMarginRadius_pos n i] with y hy hRpos
    have hR := halfCircleMarginRadius_le_half n i hy
    exact neg_nonneg.mpr (Real.log_nonpos hRpos.le (by linarith))
  rw [lintegral_eq_lintegral_meas_lt (halfCirclePi n) hL_nn hL_meas.aemeasurable]
  let c : ℝ := Real.log (2 * (2 : ℝ) ^ n)
  have hc_nonneg : 0 ≤ c :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith)
  have hsplit_Ioi : (Set.Ioi (0 : ℝ)) = Set.Ioc 0 c ∪ Set.Ioi c := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases htc : t ≤ c <;> [exact Or.inl ⟨ht, htc⟩; exact Or.inr (lt_of_not_ge htc)]
    · rintro (⟨ht, _⟩ | htc) <;> [exact ht; exact lt_of_le_of_lt hc_nonneg htc]
  rw [hsplit_Ioi, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  have hpart1 : ∫⁻ t in Set.Ioc 0 c, halfCirclePi n {y | t < L y} ≤ ENNReal.ofReal c := by
    calc ∫⁻ t in Set.Ioc 0 c, halfCirclePi n {y | t < L y}
        ≤ ∫⁻ _ in Set.Ioc 0 c, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦
            (measure_mono (Set.subset_univ _)).trans (by simp)
      _ = ENNReal.ofReal c := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, one_mul]
  have htail_pt : ∀ t > 0,
      halfCirclePi n {y | t < L y} ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ n * Real.exp (-t)) := by
    intro t _
    by_cases hK : (halfCircleSupportSet n i).Nonempty
    · have hsub : {y | t < L y} ⊆
          {y | ¬(0 < halfCircleMarginRadius n i y)} ∪
            ⋃ k ∈ halfCircleSupportSet n i,
              {y | halfCircleCoordSlack n i k y < Real.exp (-t)} := by
        intro y hy
        by_cases hRpos : 0 < halfCircleMarginRadius n i y
        · refine Or.inr ?_
          have hR_lt : halfCircleMarginRadius n i y < Real.exp (-t) := by
            have h1 : Real.log (halfCircleMarginRadius n i y) < -t := by dsimp [L] at hy; linarith
            calc halfCircleMarginRadius n i y
                = Real.exp (Real.log (halfCircleMarginRadius n i y)) := (Real.exp_log hRpos).symm
              _ < Real.exp (-t) := Real.exp_lt_exp.mpr h1
          simp only [halfCircleMarginRadius, hK, ↓reduceDIte] at hR_lt
          obtain ⟨k, hk, hvk⟩ := (Finset.inf'_lt_iff hK).mp hR_lt
          exact Set.mem_biUnion hk hvk
        · exact Or.inl hRpos
      have hnull : halfCirclePi n {y | ¬(0 < halfCircleMarginRadius n i y)} = 0 :=
        ae_iff.mp (hae_halfCircleMarginRadius_pos n i)
      have hbu := measure_biUnion_finset_le (μ := halfCirclePi n) (halfCircleSupportSet n i)
        fun k ↦ {y | halfCircleCoordSlack n i k y < Real.exp (-t)}
      calc halfCirclePi n {y | t < L y}
          ≤ halfCirclePi n {y | ¬(0 < halfCircleMarginRadius n i y)} +
              ∑ k ∈ halfCircleSupportSet n i,
                halfCirclePi n {y | halfCircleCoordSlack n i k y < Real.exp (-t)} :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right hbu _))
        _ ≤ 0 + ∑ _k ∈ halfCircleSupportSet n i, 2 * ENNReal.ofReal (Real.exp (-t)) := by
            rw [hnull]; gcongr with k hk
            exact halfCirclePi_coordSlack_lt n i k (Finset.mem_filter.mp hk).2 (Real.exp (-t))
        _ = ((halfCircleSupportSet n i).card : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-t))) := by
            rw [zero_add, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 ^ n : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-t))) := by
            have hcard : (halfCircleSupportSet n i).card ≤ 2 ^ n :=
              (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
            gcongr
        _ = ENNReal.ofReal (2 * (2 : ℝ) ^ n * Real.exp (-t)) := by
            rw [← ENNReal.ofReal_natCast (2 ^ n), Nat.cast_pow, Nat.cast_ofNat,
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    · have hL_const : ∀ y, L y = Real.log 2 := fun y ↦ by
        simp [L, halfCircleMarginRadius, hK, Real.log_inv]
      by_cases ht2 : t < Real.log 2
      · have hexp : 1 / 2 < Real.exp (-t) := by
          rw [← Real.log_lt_log_iff (by norm_num) (Real.exp_pos _), Real.log_exp,
            one_div, Real.log_inv]
          linarith
        have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hle1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ n * Real.exp (-t) := by nlinarith
        calc halfCirclePi n {y | t < L y}
            ≤ 1 := prob_le_one
          _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ n * Real.exp (-t)) := by
              rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hle1
      · have hempty : {y : Fin (2 ^ n) → AddCircle (1 : ℝ) | t < L y} = ∅ := by
          ext y; simp [hL_const y, ht2]
        rw [hempty, measure_empty]; exact bot_le
  have hpart2 : ∫⁻ t in Set.Ioi c, halfCirclePi n {y | t < L y} ≤ 1 := by
    have hint_exp : IntegrableOn (fun t : ℝ ↦ 2 * (2 : ℝ) ^ n * Real.exp (-t)) (Set.Ioi c) :=
      (integrableOn_exp_neg_Ioi c).const_mul _
    have hint_val : (∫ t in Set.Ioi c, 2 * (2 : ℝ) ^ n * Real.exp (-t)) = 1 := by
      rw [integral_const_mul, integral_exp_neg_Ioi c]
      dsimp [c]
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    calc ∫⁻ t in Set.Ioi c, halfCirclePi n {y | t < L y}
        ≤ ∫⁻ t in Set.Ioi c, ENNReal.ofReal (2 * (2 : ℝ) ^ n * Real.exp (-t)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht ↦ htail_pt t (lt_of_le_of_lt hc_nonneg ht)
      _ = ENNReal.ofReal (∫ t in Set.Ioi c, 2 * (2 : ℝ) ^ n * Real.exp (-t)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_exp
            (ae_of_all _ fun t ↦ by positivity)).symm
      _ = 1 := by rw [hint_val, ENNReal.ofReal_one]
  have hc_eq : c = Real.log ((2 : ℝ) ^ n) + Real.log 2 := by
    dsimp [c]; rw [Real.log_mul (by norm_num) (by positivity), add_comm]
  calc (∫⁻ t in Set.Ioc 0 c, halfCirclePi n {y | t < L y}) +
        ∫⁻ t in Set.Ioi c, halfCirclePi n {y | t < L y}
      ≤ ENNReal.ofReal c + 1 := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (Real.log ((2 : ℝ) ^ n) + Real.log 2 + 1) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hc_nonneg zero_le_one, hc_eq]

private lemma halfCircleFullJoint_ac (n : ℕ) (i : Fin (2 ^ n)) :
    halfCircleFullJoint n i ≪
      (halfCircleFullJoint n i).fst.prod (volume : Measure (AddCircle (1 : ℝ))) := by
  conv_lhs => rw [halfCircleFullJoint_eq_condWithDensity n i]
  exact withDensity_absolutelyContinuous _ _

private lemma halfCircleFullJoint_rnDeriv_ae (n : ℕ) (i : Fin (2 ^ n)) :
    (halfCircleFullJoint n i).rnDeriv ((halfCircleFullJoint n i).fst.prod volume) =ᵐ[
      (halfCircleFullJoint n i).fst.prod (volume : Measure (AddCircle (1 : ℝ)))]
    halfCircleCondRN n i := by
  have h_eq : (halfCircleFullJoint n i).rnDeriv ((halfCircleFullJoint n i).fst.prod volume) =
      (((halfCircleFullJoint n i).fst.prod volume).withDensity
        (halfCircleCondRN n i)).rnDeriv ((halfCircleFullJoint n i).fst.prod volume) :=
    congrArg (fun μ ↦ μ.rnDeriv ((halfCircleFullJoint n i).fst.prod volume))
      (halfCircleFullJoint_eq_condWithDensity n i)
  rw [h_eq]
  exact Measure.rnDeriv_withDensity ((halfCircleFullJoint n i).fst.prod volume)
    (measurable_halfCircleCondRN n i)

private lemma halfCircleCondRN_max_log_lintegral_le (n : ℕ) (i : Fin (2 ^ n)) :
    ∫⁻ p, ENNReal.ofReal (max (Real.log (halfCircleCondRN n i p).toReal) 0)
      ∂(halfCircleFullJoint n i) ≤
      ENNReal.ofReal (Real.log ((2 : ℝ) ^ n) + Real.log 2 + 1) := by
  let T := polarTransformEquiv (AddCircle (1 : ℝ)) n
  let e_ins := insertCoordEquiv n i
  have hmap_Q : halfCircleFullJoint n i = (halfCirclePi n).map (e_ins.symm ∘ T) := by
    unfold halfCircleFullJoint; rw [Measure.map_map e_ins.symm.measurable T.measurable]
  rw [hmap_Q, lintegral_map
    (((measurable_halfCircleCondRN n i).ennreal_toReal.log.max measurable_const).ennreal_ofReal)
    (e_ins.symm.measurable.comp T.measurable)]
  refine (lintegral_mono_ae ?_).trans (halfCircleMarginRadius_layercake_le n i)
  filter_upwards [hae_halfCirclePi_mem n, hae_halfCircleMarginRadius_pos n i] with y hy hRpos
  refine ENNReal.ofReal_le_ofReal ?_
  have hGlb := halfCircleFullMargin_ge n i hy
  let p := e_ins.symm (T y)
  have hG_pos : 0 < halfCircleFullMargin n i p.1 :=
    lt_of_lt_of_le (ENNReal.mul_pos (by positivity) (ne_of_gt (ENNReal.ofReal_pos.mpr hRpos))) hGlb
  have hg_eq : halfCircleFullDensity n i p = (2 : ℝ≥0∞) ^ (2 ^ n) := by
    have hiff : ∀ k, (polarTransformEquiv (AddCircle (1 : ℝ)) n).symm
        (insertCoordEquiv n i p) k ∈ halfCircleSet := fun k ↦ by
      change T.symm (e_ins (e_ins.symm (T y))) k ∈ halfCircleSet
      rw [e_ins.apply_symm_apply, T.symm_apply_apply]; exact hy k
    simp [halfCircleFullDensity, hiff]
  have hh_eq : halfCircleCondRN n i p = (2 : ℝ≥0∞) ^ (2 ^ n) / halfCircleFullMargin n i p.1 := by
    dsimp [halfCircleCondRN]; simp only [hG_pos, ↓reduceIte, hg_eq]
  have hh_le : (halfCircleCondRN n i p).toReal ≤ (halfCircleMarginRadius n i y)⁻¹ := by
    have hle_enn : halfCircleCondRN n i p ≤ (ENNReal.ofReal (halfCircleMarginRadius n i y))⁻¹ := by
      rw [hh_eq, ENNReal.div_le_iff_le_mul (Or.inl (ne_of_gt hG_pos))
        (Or.inl (halfCircleFullMargin_ne_top n i p.1))]
      calc (2 : ℝ≥0∞) ^ (2 ^ n)
          = ((2 : ℝ≥0∞) ^ (2 ^ n) * ENNReal.ofReal (halfCircleMarginRadius n i y)) *
              (ENNReal.ofReal (halfCircleMarginRadius n i y))⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel
              (ne_of_gt (ENNReal.ofReal_pos.mpr hRpos)) ENNReal.ofReal_ne_top, mul_one]
        _ ≤ (ENNReal.ofReal (halfCircleMarginRadius n i y))⁻¹ *
              halfCircleFullMargin n i p.1 := by rw [mul_comm]; gcongr
    calc (halfCircleCondRN n i p).toReal
        ≤ ((ENNReal.ofReal (halfCircleMarginRadius n i y))⁻¹).toReal :=
          ENNReal.toReal_mono
            (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hRpos))) hle_enn
      _ = (halfCircleMarginRadius n i y)⁻¹ := by
          rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hRpos.le]
  have hh_pos : 0 < (halfCircleCondRN n i p).toReal := by
    have hge1 : 1 ≤ halfCircleCondRN n i p := by
      rw [hh_eq]
      exact (ENNReal.le_div_iff_mul_le (Or.inr (by simp))
        (Or.inl (halfCircleFullMargin_ne_top n i p.1))).mpr
        (by simpa using halfCircleFullMargin_le n i p.1)
    have hne_top : halfCircleCondRN n i p ≠ ⊤ := by
      rw [hh_eq]; exact ENNReal.div_ne_top (by simp) (ne_of_gt hG_pos)
    exact lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hne_top hge1)
  have hlog_le : Real.log (halfCircleCondRN n i p).toReal ≤
      -Real.log (halfCircleMarginRadius n i y) := by
    rw [← Real.log_inv]; exact Real.log_le_log hh_pos hh_le
  have hL_ge0 : 0 ≤ -Real.log (halfCircleMarginRadius n i y) :=
    neg_nonneg.mpr (Real.log_nonpos hRpos.le (by linarith [halfCircleMarginRadius_le_half n i hy]))
  exact max_le hlog_le hL_ge0

private lemma halfCircleFullJoint_klDiv_ne_top (n : ℕ) (i : Fin (2 ^ n)) :
    klDiv (halfCircleFullJoint n i) ((halfCircleFullJoint n i).fst.prod volume) ≠ ⊤ := by
  rw [klDiv_eq_lintegral_klFun_of_ac (halfCircleFullJoint_ac n i)]
  have hcongr : (fun p ↦ ENNReal.ofReal
      (klFun ((halfCircleFullJoint n i).rnDeriv
        ((halfCircleFullJoint n i).fst.prod volume) p).toReal))
      =ᵐ[(halfCircleFullJoint n i).fst.prod (volume : Measure (AddCircle (1 : ℝ)))]
      (fun p ↦ ENNReal.ofReal (klFun (halfCircleCondRN n i p).toReal)) := by
    filter_upwards [halfCircleFullJoint_rnDeriv_ae n i] with p hp; rw [hp]
  rw [lintegral_congr_ae hcongr]
  have hpt_le : ∀ p, ENNReal.ofReal (klFun (halfCircleCondRN n i p).toReal) ≤
      1 + halfCircleCondRN n i p *
        ENNReal.ofReal (max (Real.log (halfCircleCondRN n i p).toReal) 0) := by
    intro p
    by_cases hp_top : halfCircleCondRN n i p = ⊤
    · simp [hp_top, klFun]
    · have hx0 : 0 ≤ (halfCircleCondRN n i p).toReal := ENNReal.toReal_nonneg
      have hkl_le : klFun (halfCircleCondRN n i p).toReal ≤
          1 + (halfCircleCondRN n i p).toReal *
            max (Real.log (halfCircleCondRN n i p).toReal) 0 := by
        rw [klFun_apply]
        have hm := mul_le_mul_of_nonneg_left
          (le_max_left (Real.log (halfCircleCondRN n i p).toReal) 0) hx0
        linarith
      calc ENNReal.ofReal (klFun (halfCircleCondRN n i p).toReal)
          ≤ ENNReal.ofReal (1 + (halfCircleCondRN n i p).toReal *
              max (Real.log (halfCircleCondRN n i p).toReal) 0) := ENNReal.ofReal_le_ofReal hkl_le
        _ = 1 + halfCircleCondRN n i p *
              ENNReal.ofReal (max (Real.log (halfCircleCondRN n i p).toReal) 0) := by
            rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hx0 (le_max_right _ _)),
              ENNReal.ofReal_one, ENNReal.ofReal_mul hx0, ENNReal.ofReal_toReal hp_top]
  let base := (halfCircleFullJoint n i).fst.prod (volume : Measure (AddCircle (1 : ℝ)))
  have hsum_le : ∫⁻ p, ENNReal.ofReal (klFun (halfCircleCondRN n i p).toReal) ∂base ≤
      1 + ENNReal.ofReal (Real.log ((2 : ℝ) ^ n) + Real.log 2 + 1) := by
    calc ∫⁻ p, ENNReal.ofReal (klFun (halfCircleCondRN n i p).toReal) ∂base
        ≤ ∫⁻ p, (1 + halfCircleCondRN n i p *
              ENNReal.ofReal (max (Real.log (halfCircleCondRN n i p).toReal) 0)) ∂base :=
          lintegral_mono hpt_le
      _ = (∫⁻ _, (1 : ℝ≥0∞) ∂base) + ∫⁻ p, halfCircleCondRN n i p *
              ENNReal.ofReal (max (Real.log (halfCircleCondRN n i p).toReal) 0) ∂base :=
          lintegral_add_left measurable_const _
      _ = 1 + ∫⁻ p, ENNReal.ofReal (max (Real.log (halfCircleCondRN n i p).toReal) 0)
              ∂(halfCircleFullJoint n i) := by
          congr 1
          · simp [base]
          · conv_rhs => rw [halfCircleFullJoint_eq_condWithDensity n i]
            rw [lintegral_withDensity_eq_lintegral_mul base (measurable_halfCircleCondRN n i)
              (((measurable_halfCircleCondRN n i).ennreal_toReal.log.max
                measurable_const).ennreal_ofReal)]
            rfl
      _ ≤ 1 + ENNReal.ofReal (Real.log ((2 : ℝ) ^ n) + Real.log 2 + 1) :=
          add_le_add_right (halfCircleCondRN_max_log_lintegral_le n i) 1
  exact ne_top_of_le_ne_top (by simp) hsum_le

/-- **Unconditional `O(log N)` subchannel negentropy upper bound** for `halfCircleJoint`:
for every `n : ℕ` and every index `i : Fin (2 ^ n)`,
`-h(U_i | U_1^{i-1}, X^N) ≤ log (2^n) + log 2 + 1`. -/
theorem halfCircleJoint_subchannel_negEntropy_le (n : ℕ) (i : Fin (2 ^ n)) :
    -(jointSubchannel halfCircleJoint n i).entropy.toReal ≤
      Real.log ((2 : ℝ) ^ n) + Real.log 2 + 1 := by
  have hQ_ac := halfCircleFullJoint_ac n i
  have hkl_ne_top := halfCircleFullJoint_klDiv_ne_top n i
  have h_llr_int : Integrable (llr (halfCircleFullJoint n i)
      ((halfCircleFullJoint n i).fst.prod volume)) (halfCircleFullJoint n i) :=
    (klDiv_ne_top_iff.mp hkl_ne_top).2
  have h_pos_bound := halfCircleCondRN_max_log_lintegral_le n i
  have h_kl_toReal_le :
      (klDiv (halfCircleFullJoint n i) ((halfCircleFullJoint n i).fst.prod volume)).toReal ≤
      Real.log ((2 : ℝ) ^ n) + Real.log 2 + 1 := by
    rw [toReal_klDiv_of_measure_eq hQ_ac (by simp)]
    have h_llr_eq : llr (halfCircleFullJoint n i) ((halfCircleFullJoint n i).fst.prod volume)
        =ᵐ[halfCircleFullJoint n i] fun p ↦ Real.log (halfCircleCondRN n i p).toReal := by
      filter_upwards [hQ_ac.ae_le (halfCircleFullJoint_rnDeriv_ae n i)] with p hp
      rw [llr_def]; dsimp only; rw [hp]
    have hmax_int : Integrable (fun p ↦ max (Real.log (halfCircleCondRN n i p).toReal) 0)
        (halfCircleFullJoint n i) := by
      refine ⟨((measurable_halfCircleCondRN n i).ennreal_toReal.log.max
        measurable_const).aestronglyMeasurable, ?_⟩
      have he : (fun p ↦ ‖max (Real.log (halfCircleCondRN n i p).toReal) 0‖ₑ) =
          fun p ↦ ENNReal.ofReal (max (Real.log (halfCircleCondRN n i p).toReal) 0) := by
        ext p; simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ (0 : ℝ))]
      rw [hasFiniteIntegral_def, he]; exact lt_of_le_of_lt h_pos_bound (by simp)
    have hle_int : ∫ p, llr (halfCircleFullJoint n i)
          ((halfCircleFullJoint n i).fst.prod volume) p ∂(halfCircleFullJoint n i) ≤
        ∫ p, max (Real.log (halfCircleCondRN n i p).toReal) 0 ∂(halfCircleFullJoint n i) := by
      rw [integral_congr_ae h_llr_eq]
      exact integral_mono (h_llr_int.congr h_llr_eq) hmax_int (fun p ↦ le_max_left _ _)
    have hof := ofReal_integral_eq_lintegral_ofReal hmax_int (ae_of_all _ fun p ↦ le_max_right _ _)
    have hint_nn : 0 ≤ ∫ p, max (Real.log (halfCircleCondRN n i p).toReal) 0
        ∂(halfCircleFullJoint n i) := integral_nonneg fun p ↦ le_max_right _ _
    calc ∫ p, llr (halfCircleFullJoint n i)
            ((halfCircleFullJoint n i).fst.prod volume) p ∂(halfCircleFullJoint n i)
        ≤ ∫ p, max (Real.log (halfCircleCondRN n i p).toReal) 0
            ∂(halfCircleFullJoint n i) := hle_int
      _ = (∫⁻ p, ENNReal.ofReal (max (Real.log (halfCircleCondRN n i p).toReal) 0)
            ∂(halfCircleFullJoint n i)).toReal := by rw [← hof, ENNReal.toReal_ofReal hint_nn]
      _ ≤ Real.log ((2 : ℝ) ^ n) + Real.log 2 + 1 := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_pos_bound
          rwa [ENNReal.toReal_ofReal (by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            linarith [Real.log_nonneg h1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])] at this
  rw [Channel.toReal_entropy_eq_neg_negEntropy, neg_neg, Channel.negEntropy_def]
  exact (ENNReal.toReal_mono hkl_ne_top
    (halfCircleJoint_subchannel_condKlDiv_le_full n i)).trans h_kl_toReal_le

/-- **Unconditional `4 log N` subchannel negentropy bound** for `n > 0` (`N = 2^n ≥ 2`). -/
theorem halfCircleJoint_subchannel_negEntropy_le_four_log {n : ℕ} (hn : 0 < n)
    (i : Fin (2 ^ n)) :
    -(jointSubchannel halfCircleJoint n i).entropy.toReal ≤ 4 * Real.log ((2 : ℝ) ^ n) := by
  have h1 := halfCircleJoint_subchannel_negEntropy_le n i
  have h_one_lt_two_log2 : 1 < 2 * Real.log 2 := by
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hneg : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at hneg
      simpa using (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp hneg
    have hexp1 : Real.exp 1 < 4 := by
      have h := mul_lt_mul' hexp_half.le hexp_half (Real.exp_pos _).le (by norm_num)
      rw [← Real.exp_add] at h
      linarith [show (1 / 2 : ℝ) + 1 / 2 = 1 by ring]
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp1
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog
    simpa using hlog
  have hlog_pow : Real.log ((2 : ℝ) ^ n) = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hn) hlog2_pos.le]

/-- **Worst-case slow-polarization lower bound (`Ω(1 / log N)`)**:
for every `n > 0` (`N = 2^n`) and `0 < ε`, at least a `(log 2 - ε) / (4 log N)` fraction of the
synthetic polar subchannels of `halfCircleJoint` satisfy `-h(U_i | U_1^{i-1}, X^N) ≥ ε`. -/
theorem halfCircleJoint_unpolarized_fraction_lower_bound (n : ℕ) (hn : 0 < n) {ε : ℝ}
    (hε0 : 0 < ε) :
    (Real.log 2 - ε) / (4 * Real.log ((2 : ℝ) ^ n)) ≤
      ((Finset.univ.filter fun i : Fin (2 ^ n) ↦
        ε ≤ -(jointSubchannel halfCircleJoint n i).entropy.toReal).card : ℝ) / (2 : ℝ) ^ n := by
  let S : Finset (Fin (2 ^ n)) := Finset.univ.filter fun i : Fin (2 ^ n) ↦
    ε ≤ -(jointSubchannel halfCircleJoint n i).entropy.toReal
  let f : Fin (2 ^ n) → ℝ := fun i ↦ -(jointSubchannel halfCircleJoint n i).entropy.toReal
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlog_pos : 0 < 4 * Real.log ((2 : ℝ) ^ n) :=
    mul_pos (by norm_num) (Real.log_pos (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn)))
  have hsum_f : ∑ i : Fin (2 ^ n), f i = (2 : ℝ) ^ n * Real.log 2 := by
    have h2 := (div_eq_iff (by positivity : (2 : ℝ) ^ n ≠ 0)).mp
      (halfCircleJoint_avg_subchannel_entropy n)
    dsimp only [f]; rw [Finset.sum_neg_distrib]; linarith only [h2]
  have hsplit : ∑ i : Fin (2 ^ n), f i = (∑ i ∈ S, f i) + ∑ i ∈ Finset.univ \ S, f i :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
  have hsum_S : ∑ i ∈ S, f i ≤ (S.card : ℝ) * (4 * Real.log ((2 : ℝ) ^ n)) :=
    (Finset.sum_le_sum fun i _ ↦ halfCircleJoint_subchannel_negEntropy_le_four_log hn i).trans_eq
      (by simp)
  have hsum_Sc : ∑ i ∈ Finset.univ \ S, f i ≤ (2 : ℝ) ^ n * ε := by
    have hle_eps : ∀ i ∈ Finset.univ \ S, f i ≤ ε := fun i hi ↦ by
      have hnotS := (Finset.mem_sdiff.mp hi).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotS
      exact hnotS.le
    have hcard_le : ((Finset.univ \ S).card : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (Finset.univ \ S))
    exact (Finset.sum_le_sum hle_eps).trans
      (by simpa using mul_le_mul_of_nonneg_right hcard_le hε0.le)
  have hbound : (2 : ℝ) ^ n * (Real.log 2 - ε) ≤
      (S.card : ℝ) * (4 * Real.log ((2 : ℝ) ^ n)) := by
    linarith only [hsum_f, hsplit, hsum_S, hsum_Sc]
  rw [div_le_div_iff₀ hlog_pos hpow_pos]
  linarith only [hbound]

end HalfCircleSlowPolarization

end Papers.arxiv_2610_32760
