module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis, "Vocabulary-size-independent Convergence
   of Discrete Diffusion Models: adjoint equations induce the right space", arXiv:2605.17232
   (v5), https://arxiv.org/abs/2605.17232v5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.RateEvolution
public import Papers.arxiv_2605_17232.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Regularized CTMC Schedules, Forward Kolmogorov Evolution, and Score-Marginal Cancellation

Time-inhomogeneous forward continuous-time Markov chain (CTMC) marginals, factorized two-time
transition kernels, base-distribution stationarity, and almost-everywhere score-marginal
cancellation for `arXiv:2605.17232v5` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2605_17232.regularizeSchedule`,
  `Papers.arxiv_2605_17232.regularizeGeneratorIcc`,
  `Papers.arxiv_2605_17232.regularizeGenerator`: measurable Markov-generator regularizations on
  compact time intervals.
* `Papers.arxiv_2605_17232.forwardProdGen`, `Papers.arxiv_2605_17232.forwardMarginal`:
  time-inhomogeneous forward CTMC generator and marginal evolution.

## Main results

* `Papers.arxiv_2605_17232.markovEvolution_forwardProdGen_eq_prod`,
  `Papers.arxiv_2605_17232.forwardMarginal_eq_sum_prod`: closed-form factorized product
  transition kernel `p_{t|s}` and marginal expansion.
* `Papers.arxiv_2605_17232.tStar`,
  `Papers.arxiv_2605_17232.ae_score_marginal_cancel_masked`,
  `Papers.arxiv_2605_17232.ae_score_marginal_cancel_uniform`: support threshold and
  almost-everywhere score-marginal cancellation `p_t(x) s_t(x)_y Q_t(y, x) = p_t(y) Q_t(y, x)`.

## References

* `main.tex` (`arXiv:2605.17232v5`): `Eq. (21)` (`main.tex:602`), `Appendix H.2` (`main.tex:1943`).
-/

public section

namespace Papers.arxiv_2605_17232

open scoped BigOperators Matrix
open MeasureTheory Set

/-! ### 1. Regularized schedules and interval generators -/

section Regularization

/-- Measurable nonnegative truncation of a scalar schedule `β` on `[0, T]`, extended by `0` outside
`[0, T]`. -/
noncomputable def regularizeSchedule (β : ℝ → ℝ) (T : ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : t ∈ Icc 0 T ∧ AEStronglyMeasurable β (volume.restrict (Icc 0 T)) then
    max 0 (h.2.mk β t)
  else 0

theorem regularizeSchedule_def (β : ℝ → ℝ) (T : ℝ) :
    regularizeSchedule β T = fun t ↦ by
      classical
      exact if h : t ∈ Icc 0 T ∧ AEStronglyMeasurable β (volume.restrict (Icc 0 T)) then
        max 0 (h.2.mk β t)
      else 0 := by rfl

/-- `regularizeSchedule β T` is measurable for every `β : ℝ → ℝ` and `T : ℝ`. -/
theorem measurable_regularizeSchedule (β : ℝ → ℝ) (T : ℝ) :
    Measurable (regularizeSchedule β T) := by
  classical
  by_cases h : AEStronglyMeasurable β (volume.restrict (Icc 0 T))
  · have heq : regularizeSchedule β T =
        fun t ↦ if t ∈ Icc 0 T then max 0 (h.mk β t) else 0 := by
      ext t
      by_cases ht : t ∈ Icc 0 T <;> simp [regularizeSchedule, ht, h]
    rw [heq]
    exact Measurable.ite measurableSet_Icc (measurable_const.max h.measurable_mk) measurable_const
  · have heq : regularizeSchedule β T = fun _ ↦ (0 : ℝ) := by
      ext t; simp [regularizeSchedule, h]
    rw [heq]
    exact measurable_const

/-- `regularizeSchedule β T` is everywhere nonnegative. -/
theorem regularizeSchedule_nonneg (β : ℝ → ℝ) (T t : ℝ) :
    0 ≤ regularizeSchedule β T t := by
  classical
  unfold regularizeSchedule
  split_ifs
  · exact le_max_left 0 _
  · exact le_rfl

/-- Outside `[0, T]`, `regularizeSchedule β T` vanishes. -/
theorem regularizeSchedule_of_notMem (β : ℝ → ℝ) {T t : ℝ} (ht : t ∉ Icc 0 T) :
    regularizeSchedule β T t = 0 := by
  classical
  simp [regularizeSchedule, ht]

/-- When `β` is nonnegative and interval integrable on `[0, T]`, `regularizeSchedule β T` agrees
almost everywhere on `[0, T]` with `β`. -/
theorem regularizeSchedule_ae_eq {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), regularizeSchedule β T t = β t := by
  classical
  have hmeas : AEStronglyMeasurable β (volume.restrict (Icc 0 T)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc, hmeas.ae_eq_mk] with t ht hmk
  have heq : regularizeSchedule β T t = max 0 (hmeas.mk β t) := by
    simp [regularizeSchedule, ht, hmeas]
  rw [heq, ← hmk, max_eq_right (hnn t ht)]

/-- `regularizeSchedule β T` is `IntegrableOn` `[0, T']` for every `T'` whenever `β` is interval
integrable on `[0, T]`. -/
theorem integrableOn_regularizeSchedule {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) (T' : ℝ) :
    IntegrableOn (regularizeSchedule β T) (Icc 0 T') := by
  classical
  have hmeas : AEStronglyMeasurable β (volume.restrict (Icc 0 T)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint).aestronglyMeasurable
  have hint_Icc : IntegrableOn β (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hint
  have hdom : IntegrableOn (fun t ↦ if t ∈ Icc 0 T then ‖β t‖ else 0) (Icc 0 T') := by
    have hi : IntegrableOn (fun t ↦ (Icc 0 T).indicator (fun u ↦ ‖β u‖) t) (Icc 0 T') :=
      (integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet).mpr
        (IntegrableOn.mono_set hint_Icc.norm inter_subset_left)
    refine hi.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
    by_cases ht : t ∈ Icc 0 T <;> simp [ht]
  have hae_mk : ∀ᵐ t ∂volume.restrict (Icc 0 T'), t ∈ Icc 0 T → hmeas.mk β t = β t := by
    have hr := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left : Icc 0 T ∩ Icc 0 T' ⊆ Icc 0 T) hmeas.ae_eq_mk.symm
    rw [ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' (measurableSet_Icc.inter measurableSet_Icc)] at hr
    filter_upwards [hr] with t hlt ht' ht
    exact hlt ⟨ht, ht'⟩
  refine hdom.mono' (measurable_regularizeSchedule β T).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_mk] with t _ hmk
  by_cases ht : t ∈ Icc 0 T
  · have heq : regularizeSchedule β T t = max 0 (hmeas.mk β t) := by
      simp [regularizeSchedule, ht, hmeas]
    rw [heq, hmk ht, ite_eq_left_iff.mpr fun h ↦ (h ht).elim,
      Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (norm_nonneg _) (le_abs_self _)
  · rw [regularizeSchedule_of_notMem β ht, ite_eq_right_iff.mpr fun h ↦ (ht h).elim, norm_zero]

/-- Interval integrals of `regularizeSchedule β T` agree with those of `β` on subintervals of
`[0, T]`. -/
theorem intervalIntegral_regularizeSchedule {β : ℝ → ℝ} {T s r : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) :
    ∫ u in s..r, regularizeSchedule β T u = ∫ u in s..r, β u := by
  refine intervalIntegral.integral_congr_ae ?_
  have hae := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc hs hr) (regularizeSchedule_ae_eq hT hnn hint)
  rw [ae_restrict_iff' measurableSet_Icc] at hae
  filter_upwards [hae] with u hu hur
  exact hu (Ioc_subset_Icc_self (uIoc_of_le hsr ▸ hur))

/-- Measurable conservative Markov-generator regularization of a time-dependent matrix family `Q`
on `[a, b]`, extended by `0` outside `[a, b]`. -/
noncomputable def regularizeGeneratorIcc {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : ℝ → Matrix Ω Ω ℝ) (a b : ℝ) (t : ℝ) : Matrix Ω Ω ℝ := by
  classical
  exact if h : t ∈ Icc a b ∧
      ∀ x y, x ≠ y → AEStronglyMeasurable (fun u ↦ Q u x y) (volume.restrict (Icc a b)) then
    ProbabilityTheory.stdRateMatrix
      (fun x y ↦ if hxy : x = y then 0 else max 0 ((h.2 x y hxy).mk (fun u ↦ Q u x y) t))
  else 0

theorem regularizeGeneratorIcc_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : ℝ → Matrix Ω Ω ℝ) (a b : ℝ) :
    regularizeGeneratorIcc Q a b = fun t ↦ by
      classical
      exact if h : t ∈ Icc a b ∧
          ∀ x y, x ≠ y → AEStronglyMeasurable (fun u ↦ Q u x y) (volume.restrict (Icc a b)) then
        ProbabilityTheory.stdRateMatrix
          (fun x y ↦ if hxy : x = y then 0 else max 0 ((h.2 x y hxy).mk (fun u ↦ Q u x y) t))
      else 0 := by rfl

theorem regularizeGeneratorIcc_of_mem {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : ℝ → Matrix Ω Ω ℝ) {a b t : ℝ} (ht : t ∈ Icc a b)
    (hmeas : ∀ x y, x ≠ y → AEStronglyMeasurable (fun u ↦ Q u x y) (volume.restrict (Icc a b))) :
    regularizeGeneratorIcc Q a b t = ProbabilityTheory.stdRateMatrix
      (fun x y ↦ if hxy : x = y then 0 else max 0 ((hmeas x y hxy).mk (fun u ↦ Q u x y) t)) := by
  unfold regularizeGeneratorIcc
  split_ifs with hc
  · rfl
  · exact (hc ⟨ht, hmeas⟩).elim

theorem regularizeGeneratorIcc_of_not {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : ℝ → Matrix Ω Ω ℝ) {a b t : ℝ}
    (h : ¬(t ∈ Icc a b ∧
      ∀ x y, x ≠ y → AEStronglyMeasurable (fun u ↦ Q u x y) (volume.restrict (Icc a b)))) :
    regularizeGeneratorIcc Q a b t = 0 := by
  unfold regularizeGeneratorIcc
  split_ifs
  rfl

/-- Measurable conservative Markov-generator regularization on `[0, T]`. -/
noncomputable def regularizeGenerator {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : ℝ → Matrix Ω Ω ℝ) (T : ℝ) (t : ℝ) : Matrix Ω Ω ℝ :=
  regularizeGeneratorIcc Q 0 T t

theorem regularizeGenerator_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : ℝ → Matrix Ω Ω ℝ) (T : ℝ) :
    regularizeGenerator Q T = regularizeGeneratorIcc Q 0 T := by rfl

/-- For every `t : ℝ`, `regularizeGeneratorIcc Q a b t` is a conservative Markov generator. -/
theorem isMarkovGenerator_regularizeGeneratorIcc {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : ℝ → Matrix Ω Ω ℝ) (a b t : ℝ) :
    (regularizeGeneratorIcc Q a b t).IsMarkovGenerator := by
  classical
  by_cases h : t ∈ Icc a b ∧
      ∀ x y, x ≠ y → AEStronglyMeasurable (fun u ↦ Q u x y) (volume.restrict (Icc a b))
  · rw [regularizeGeneratorIcc_of_mem Q h.1 h.2]
    refine ProbabilityTheory.isMarkovGenerator_stdRateMatrix fun x y ↦ ?_
    split_ifs <;> simp
  · rw [regularizeGeneratorIcc_of_not Q h]
    exact Matrix.isMarkovGenerator_zero

/-- `regularizeGeneratorIcc Q a b` is measurable as a function `ℝ → Matrix Ω Ω ℝ`. -/
theorem measurable_regularizeGeneratorIcc {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : ℝ → Matrix Ω Ω ℝ) (a b : ℝ) :
    Measurable (regularizeGeneratorIcc Q a b) := by
  classical
  refine Measurable.of_eval fun x ↦ Measurable.of_eval fun y ↦ ?_
  by_cases h : ∀ u v, u ≠ v → AEStronglyMeasurable (fun s ↦ Q s u v) (volume.restrict (Icc a b))
  · have heq : (fun t ↦ regularizeGeneratorIcc Q a b t x y) = fun t ↦
        if t ∈ Icc a b then ProbabilityTheory.stdRateMatrix
          (fun u v ↦ if huv : u = v then 0 else max 0 ((h u v huv).mk (fun s ↦ Q s u v) t)) x y
        else 0 := by
      ext t
      by_cases ht : t ∈ Icc a b
      · rw [ite_eq_left ht]
        exact congrFun (congrFun (regularizeGeneratorIcc_of_mem Q ht h) x) y
      · rw [ite_eq_right ht]
        exact congrFun (congrFun (regularizeGeneratorIcc_of_not Q (fun hc ↦ ht hc.1)) x) y
    rw [heq]
    refine Measurable.ite measurableSet_Icc ?_ measurable_const
    by_cases hxy : x = y
    · subst hxy
      have hdiag' : (fun t ↦ ProbabilityTheory.stdRateMatrix
          (fun u v ↦ if huv : u = v then 0 else max 0 ((h u v huv).mk (fun s ↦ Q s u v) t)) x x) =
          fun t ↦ -∑ z ∈ Finset.univ.erase x,
            (if hxz : x = z then 0 else max 0 ((h x z hxz).mk (fun s ↦ Q s x z) t)) :=
        funext fun t ↦ ProbabilityTheory.stdRateMatrix_diag _ x
      rw [hdiag']
      refine (Finset.measurable_sum _ fun z hz ↦ ?_).neg
      have hxz : x ≠ z := (Finset.ne_of_mem_erase hz).symm
      have heq_z : (fun t ↦ if hxz' : x = z then (0 : ℝ) else
          max 0 ((h x z hxz').mk (fun s ↦ Q s x z) t)) =
          fun t ↦ max 0 ((h x z hxz).mk (fun s ↦ Q s x z) t) :=
        funext fun t ↦ dite_eq_right hxz
      rw [heq_z]
      exact measurable_const.max (h x z hxz).measurable_mk
    · have hoff : (fun t ↦ ProbabilityTheory.stdRateMatrix
          (fun u v ↦ if huv : u = v then 0 else max 0 ((h u v huv).mk (fun s ↦ Q s u v) t)) x y) =
          fun t ↦ max 0 ((h x y hxy).mk (fun s ↦ Q s x y) t) :=
        funext fun t ↦ (ProbabilityTheory.stdRateMatrix_of_ne _ hxy).trans (dite_eq_right hxy)
      rw [hoff]
      exact measurable_const.max (h x y hxy).measurable_mk
  · have heq : (fun t ↦ regularizeGeneratorIcc Q a b t x y) = fun _ ↦ (0 : ℝ) := by
      ext t
      exact congrFun (congrFun (regularizeGeneratorIcc_of_not Q (fun hc ↦ h hc.2)) x) y
    rw [heq]
    exact measurable_const

/-- Whenever off-diagonal entries of `Q` are `IntegrableOn` `Icc a b`,
`regularizeGeneratorIcc Q a b` has `totalOffDiagRate` integrable on every measurable set
`s : Set ℝ`. -/
theorem integrableOn_totalOffDiagRate_regularizeGeneratorIcc {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {Q : ℝ → Matrix Ω Ω ℝ} {a b : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ Q t x y) (Icc a b)) (s : Set ℝ)
    (hs : MeasurableSet s) :
    IntegrableOn (fun t ↦ Matrix.totalOffDiagRate (regularizeGeneratorIcc Q a b t)) s := by
  classical
  have h : ∀ u v, u ≠ v → AEStronglyMeasurable (fun r ↦ Q r u v) (volume.restrict (Icc a b)) :=
    fun u v huv ↦ (hint u v huv).aestronglyMeasurable
  have hdom : IntegrableOn (fun t ↦ (Icc a b).indicator
      (fun u ↦ ∑ x : Ω, ∑ y ∈ Finset.univ.erase x, ‖Q u x y‖) t) s := by
    refine (integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet).mpr ?_
    exact IntegrableOn.mono_set (integrable_finsetSum _ fun x _ ↦
      integrable_finsetSum _ fun y hy ↦ (hint x y (Finset.ne_of_mem_erase hy).symm).norm)
        inter_subset_left
  have hae_all : ∀ᵐ t ∂volume.restrict s,
      t ∈ Icc a b → ∀ x y (hxy : x ≠ y), (h x y hxy).mk (fun u ↦ Q u x y) t = Q t x y := by
    rw [ae_restrict_iff' hs]
    have hall : ∀ᵐ t ∂volume.restrict (Icc a b),
        ∀ x y (hxy : x ≠ y), (h x y hxy).mk (fun u ↦ Q u x y) t = Q t x y := by
      rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro y; rw [ae_all_iff]; intro hxy
      exact (h x y hxy).ae_eq_mk.symm
    rw [ae_restrict_iff' measurableSet_Icc] at hall
    filter_upwards [hall] with t ht_hall _ ht
    exact ht_hall ht
  refine hdom.mono' (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
    (measurable_regularizeGeneratorIcc Q a b).eval_matrix).aestronglyMeasurable ?_
  filter_upwards [hae_all] with t hmk
  have hrnn : 0 ≤ Matrix.totalOffDiagRate (regularizeGeneratorIcc Q a b t) :=
    Matrix.totalOffDiagRate_nonneg (isMarkovGenerator_regularizeGeneratorIcc Q a b t).isMetzler
  rw [Real.norm_of_nonneg hrnn]
  by_cases ht : t ∈ Icc a b
  · rw [indicator_of_mem ht, regularizeGeneratorIcc_of_mem Q ht h, Matrix.totalOffDiagRate_def]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦ ?_
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    have hlhs : ProbabilityTheory.stdRateMatrix
        (fun u v ↦ if huv : u = v then 0 else max 0 ((h u v huv).mk (fun r ↦ Q r u v) t)) x y =
        max 0 (Q t x y) := by
      rw [ProbabilityTheory.stdRateMatrix_of_ne _ hxy]
      exact (dite_eq_right hxy).trans (congrArg (max 0) (hmk ht x y hxy))
    rw [hlhs]
    exact max_le (norm_nonneg _) (le_abs_self _)
  · rw [indicator_of_notMem ht, regularizeGeneratorIcc_of_not Q (fun hc ↦ ht hc.1),
      Matrix.totalOffDiagRate_zero]

/-- Whenever off-diagonal entries of `Q` are `IntegrableOn` `Icc a b`,
`regularizeGeneratorIcc Q a b` is a locally integrable Markov generator. -/
theorem isLocallyIntegrableGenerator_regularizeGeneratorIcc {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {Q : ℝ → Matrix Ω Ω ℝ} {a b : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ Q t x y) (Icc a b)) :
    Matrix.IsLocallyIntegrableGenerator (regularizeGeneratorIcc Q a b) := by
  exact ⟨measurable_regularizeGeneratorIcc Q a b,
    fun t _ ↦ isMarkovGenerator_regularizeGeneratorIcc Q a b t,
    fun T' _ ↦ integrableOn_totalOffDiagRate_regularizeGeneratorIcc hint (Icc 0 T')
      measurableSet_Icc⟩

/-- Time-reflected `r ↦ regularizeGeneratorIcc Q a b (b - r)` is also a locally integrable Markov
generator whenever off-diagonal entries of `Q` are `IntegrableOn` `Icc a b`. -/
theorem isLocallyIntegrableGenerator_rev_regularizeGeneratorIcc {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] {Q : ℝ → Matrix Ω Ω ℝ} {a b : ℝ}
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ Q t x y) (Icc a b)) :
    Matrix.IsLocallyIntegrableGenerator (fun r ↦ regularizeGeneratorIcc Q a b (b - r)) := by
  refine ⟨(measurable_regularizeGeneratorIcc Q a b).comp (measurable_const.sub measurable_id),
    fun r _ ↦ isMarkovGenerator_regularizeGeneratorIcc Q a b (b - r), fun T' _ ↦ ?_⟩
  have hint_sub : IntegrableOn
      (fun u ↦ Matrix.totalOffDiagRate (regularizeGeneratorIcc Q a b u)) (Icc (b - T') b) :=
    integrableOn_totalOffDiagRate_regularizeGeneratorIcc hint (Icc (b - T') b) measurableSet_Icc
  have hmp : MeasurePreserving (fun r : ℝ ↦ b - r) volume volume :=
    Measure.measurePreserving_sub_left volume b
  have himg : (fun r : ℝ ↦ b - r) ⁻¹' Icc (b - T') b = Icc 0 T' := by
    ext r; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;>
      exact ⟨by linarith, by linarith⟩
  rw [← himg]
  exact (hmp.integrableOn_comp_preimage (measurableEmbedding_subLeft b)).mpr hint_sub

/-- When `Q t` is a Markov generator on `Icc a b` with integrable off-diagonal entries,
`regularizeGeneratorIcc Q a b` agrees almost everywhere on `Icc a b` with `Q`. -/
theorem regularizeGeneratorIcc_ae_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {Q : ℝ → Matrix Ω Ω ℝ} {a b : ℝ}
    (hgen : ∀ t ∈ Icc a b, (Q t).IsMarkovGenerator)
    (hint : ∀ x y, x ≠ y → IntegrableOn (fun t ↦ Q t x y) (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), regularizeGeneratorIcc Q a b t = Q t := by
  classical
  have hmeas : ∀ x y, x ≠ y → AEStronglyMeasurable (fun u ↦ Q u x y) (volume.restrict (Icc a b)) :=
    fun x y hxy ↦ (hint x y hxy).aestronglyMeasurable
  have hae_all : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ x y (hxy : x ≠ y), (hmeas x y hxy).mk (fun u ↦ Q u x y) t = Q t x y := by
    rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro y; rw [ae_all_iff]; intro hxy
    exact (hmeas x y hxy).ae_eq_mk.symm
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_all] with t ht hmk
  have hQ_std : ProbabilityTheory.stdRateMatrix (fun u v ↦ Q t u v) = Q t := by
    rw [ProbabilityTheory.stdRateMatrix_eq_jumpRateMatrix]
    exact (hgen t ht).jumpRateMatrix_eq
  rw [regularizeGeneratorIcc_of_mem Q ht hmeas, ← hQ_std, ProbabilityTheory.stdRateMatrix_eq_iff]
  intro x y hxy
  exact (dite_eq_right hxy).trans
    ((congrArg (max 0) (hmk x y hxy)).trans (max_eq_right ((hgen t ht).offDiag hxy)))

end Regularization

/-! ### 2. Forward CTMC marginals and factorized two-time transition kernels -/

section ForwardProcess

open scoped Matrix.Norms.Operator

/-- Regularized time-inhomogeneous product generator
`t ↦ regularizeSchedule β T t • productTokGenerator Q₀ d`. -/
noncomputable def forwardProdGen {S : Type*} [DecidableEq S] (Q₀ : Matrix S S ℝ) (d : ℕ)
    (β : ℝ → ℝ) (T t : ℝ) : Matrix (Fin d → S) (Fin d → S) ℝ :=
  regularizeSchedule β T t • productTokGenerator Q₀ d

theorem forwardProdGen_def {S : Type*} [DecidableEq S] (Q₀ : Matrix S S ℝ) (d : ℕ)
    (β : ℝ → ℝ) (T : ℝ) :
    forwardProdGen Q₀ d β T = fun t ↦ regularizeSchedule β T t • productTokGenerator Q₀ d := by rfl

@[simp, grind =]
theorem forwardProdGen_apply {S : Type*} [DecidableEq S] (Q₀ : Matrix S S ℝ) (d : ℕ)
    (β : ℝ → ℝ) (T t : ℝ) (x y : Fin d → S) :
    forwardProdGen Q₀ d β T t x y = regularizeSchedule β T t * productTokGenerator Q₀ d x y := by
  rfl

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Whenever `Q₀` is a Markov generator and `β` is interval integrable on `[0, T]`,
`forwardProdGen Q₀ d β T` is a locally integrable Markov generator. -/
theorem isLocallyIntegrableGenerator_forwardProdGen {Q₀ : Matrix S S ℝ}
    (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) :
    Matrix.IsLocallyIntegrableGenerator (forwardProdGen Q₀ d β T) := by
  have hprod : (productTokGenerator Q₀ d).IsMarkovGenerator :=
    isMarkovGenerator_productTokGenerator hQ₀ d
  have hmeas : Measurable (forwardProdGen Q₀ d β T) := by
    refine Measurable.of_eval fun x ↦ Measurable.of_eval fun y ↦ ?_
    simp_rw [forwardProdGen_apply]
    exact (measurable_regularizeSchedule β T).mul measurable_const
  refine ⟨hmeas, fun t _ ↦ hprod.smul (regularizeSchedule_nonneg β T t), fun T' _ ↦ ?_⟩
  simp_rw [forwardProdGen_def, Matrix.totalOffDiagRate_smul]
  exact (integrableOn_regularizeSchedule hT hint T').mul_const _

/-- Forward marginal probability distribution `p_t` on `Fin d → S` at time `t` started from `p₀`. -/
noncomputable def forwardMarginal (Q₀ : Matrix S S ℝ) (d : ℕ) (β : ℝ → ℝ) (T : ℝ)
    (p₀ : (Fin d → S) → ℝ) (t : ℝ) (x : Fin d → S) : ℝ :=
  Matrix.markovFlow (forwardProdGen Q₀ d β T) (WithLp.toLp 2 p₀) t x

theorem forwardMarginal_def (Q₀ : Matrix S S ℝ) (d : ℕ) (β : ℝ → ℝ) (T : ℝ)
    (p₀ : (Fin d → S) → ℝ) (t : ℝ) :
    forwardMarginal Q₀ d β T p₀ t =
      fun x ↦ Matrix.markovFlow (forwardProdGen Q₀ d β T) (WithLp.toLp 2 p₀) t x := by rfl

theorem forwardMarginal_apply (Q₀ : Matrix S S ℝ) (d : ℕ) (β : ℝ → ℝ) (T : ℝ)
    (p₀ : (Fin d → S) → ℝ) (t : ℝ) (x : Fin d → S) :
    forwardMarginal Q₀ d β T p₀ t x =
      Matrix.markovFlow (forwardProdGen Q₀ d β T) (WithLp.toLp 2 p₀) t x := by rfl

@[simp, grind =]
theorem forwardMarginal_zero (Q₀ : Matrix S S ℝ) (d : ℕ) (β : ℝ → ℝ) (T : ℝ)
    (p₀ : (Fin d → S) → ℝ) :
    forwardMarginal Q₀ d β T p₀ 0 = p₀ := by
  ext x
  rw [forwardMarginal_apply, Matrix.markovFlow_zero, PiLp.toLp_apply]

/-- Forward marginal `p_t` remains a probability distribution for all `t ≥ 0`. -/
theorem isProbDist_forwardMarginal {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ)
    {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsProbDist (forwardMarginal Q₀ d β T p₀ t) := by
  rw [ProbabilityTheory.isProbDist_iff, forwardMarginal_def]
  exact Matrix.markovFlow_mem_simplex (isLocallyIntegrableGenerator_forwardProdGen hQ₀ d hT hint)
    ⟨fun x ↦ hp₀.nonneg x, by simpa using hp₀.sum_eq_one⟩ ht

/-- Coordinatewise absolute continuity of `t ↦ forwardMarginal Q₀ d β T p₀ t x` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_forwardMarginal {Q₀ : Matrix S S ℝ}
    (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) (p₀ : (Fin d → S) → ℝ) (x : Fin d → S) :
    AbsolutelyContinuousOnInterval (fun t ↦ forwardMarginal Q₀ d β T p₀ t x) 0 T := by
  have hac := Matrix.absolutelyContinuousOnInterval_markovFlow
    (isLocallyIntegrableGenerator_forwardProdGen hQ₀ d hT hint) (WithLp.toLp 2 p₀) hT
  have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin d → S) ↦ v x) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (u - v) x
  exact hlip.comp_absolutelyContinuousOnInterval hac

/-- Coordinatewise continuity of `t ↦ forwardMarginal Q₀ d β T p₀ t x` on `[0, T]`. -/
theorem continuousOn_forwardMarginal {Q₀ : Matrix S S ℝ}
    (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) (p₀ : (Fin d → S) → ℝ) (x : Fin d → S) :
    ContinuousOn (fun t ↦ forwardMarginal Q₀ d β T p₀ t x) (Icc 0 T) := by
  simpa only [uIcc_of_le hT] using
    (absolutelyContinuousOnInterval_forwardMarginal hQ₀ d hT hint p₀ x).continuousOn

/-- Coordinatewise almost-everywhere forward Kolmogorov ODE on `[0, T]`:
`d/dt p_t(x) = ∑ y, p_t(y) * (β(t) * Q_prod(y, x))`. -/
theorem ae_hasDerivAt_forwardMarginal {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ)
    {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t)
    (hint : IntervalIntegrable β volume 0 T) (p₀ : (Fin d → S) → ℝ) (x : Fin d → S) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun r ↦ forwardMarginal Q₀ d β T p₀ r x)
        (∑ y : Fin d → S, forwardMarginal Q₀ d β T p₀ t y *
          (β t * productTokGenerator Q₀ d y x)) t := by
  have hgen := isLocallyIntegrableGenerator_forwardProdGen hQ₀ d hT hint
  filter_upwards [Matrix.ae_hasDerivAt_markovFlow hgen (WithLp.toLp 2 p₀) hT,
    ae_restrict_mem measurableSet_Icc,
    regularizeSchedule_ae_eq hT hnn hint] with t hdt ht hβt
  have hcomp : HasDerivAt (fun r ↦ forwardMarginal Q₀ d β T p₀ r x)
      ((∑ j ∈ Finset.univ.erase x, forwardMarginal Q₀ d β T p₀ t j *
          forwardProdGen Q₀ d β T t j x) -
        forwardMarginal Q₀ d β T p₀ t x *
          ∑ j ∈ Finset.univ.erase x, forwardProdGen Q₀ d β T t x j) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) x).hasFDerivAt.comp_hasDerivAt t hdt
  have hmk : (forwardProdGen Q₀ d β T t).IsMarkovGenerator := hgen.isMarkovGenerator ht.1
  have hdiag : ∑ y ∈ Finset.univ.erase x, forwardProdGen Q₀ d β T t x y =
      -forwardProdGen Q₀ d β T t x x := hmk.departureRate_eq_neg_diag x
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun y : Fin d → S ↦ forwardMarginal Q₀ d β T p₀ t y * forwardProdGen Q₀ d β T t y x)
    (Finset.mem_univ x)
  have hsum : (∑ j ∈ Finset.univ.erase x, forwardMarginal Q₀ d β T p₀ t j *
        forwardProdGen Q₀ d β T t j x) -
      forwardMarginal Q₀ d β T p₀ t x *
        ∑ j ∈ Finset.univ.erase x, forwardProdGen Q₀ d β T t x j =
      ∑ y : Fin d → S, forwardMarginal Q₀ d β T p₀ t y *
        (β t * productTokGenerator Q₀ d y x) := by
    rw [hdiag, mul_neg, sub_neg_eq_add, hsplit]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [forwardProdGen_apply, hβt]
  exact hcomp.congr_deriv hsum

/-- Closed-form matrix-exponential representation of the two-time transition operator
`markovEvolution (forwardProdGen Q₀ d β T) s t` for `0 ≤ s ≤ t`. -/
theorem markovEvolution_forwardProdGen_eq_exp {Q₀ : Matrix S S ℝ}
    (hQ₀ : Q₀.IsMarkovGenerator) (d : ℕ) {β : ℝ → ℝ} {T s t : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) (hs : 0 ≤ s) (hst : s ≤ t) :
    Matrix.markovEvolution (forwardProdGen Q₀ d β T) s t =
      NormedSpace.exp
        ((∫ u in s..t, regularizeSchedule β T u) • productTokGenerator Q₀ d) := by
  let G : Matrix (Fin d → S) (Fin d → S) ℝ := productTokGenerator Q₀ d
  let b : ℝ → ℝ := regularizeSchedule β T
  let B : ℝ → ℝ := fun r ↦ ∫ u in s..r, b u
  let Y : ℝ → Matrix (Fin d → S) (Fin d → S) ℝ := fun r ↦ NormedSpace.exp (B r • G)
  have hgen := isLocallyIntegrableGenerator_forwardProdGen hQ₀ d hT hint
  have hb_int : IntervalIntegrable b volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
      ((integrableOn_regularizeSchedule hT hint t).mono_set (Icc_subset_Icc_left hs))
  have hB_ac : AbsolutelyContinuousOnInterval B s t :=
    hb_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hB_cont : ContinuousOn B (Icc s t) := by
    simpa only [uIcc_of_le hst] using hB_ac.continuousOn
  have hY_cont : ContinuousOn Y (Icc s t) :=
    (Matrix.continuous_exp_smul G).comp_continuousOn hB_cont
  have hY_deriv : ∀ᵐ u ∂volume.restrict (Icc s t),
      HasDerivAt Y (Y u * forwardProdGen Q₀ d β T u) u := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hb_int.ae_hasDerivAt_integral] with u hdu hu
    have hu' : u ∈ uIcc s t := uIcc_of_le hst ▸ hu
    have hcomp := (Matrix.hasDerivAt_exp_smul G (B u)).scomp u (hdu hu' s left_mem_uIcc)
    refine hcomp.congr_deriv ?_
    change b u • (Y u * G) = Y u * (b u • G)
    rw [Matrix.mul_smul]
  have hY_sol : ∀ r ∈ Icc s t, Y r = 1 + ∫ u in s..r, Y u * forwardProdGen Q₀ d β T u := by
    intro r hr
    have hr_sub : uIcc s r ⊆ uIcc s t := by
      rw [uIcc_of_le hr.1, uIcc_of_le hst]
      exact Icc_subset_Icc_right hr.2
    have hB_ac_r : AbsolutelyContinuousOnInterval B s r := hB_ac.mono hr_sub
    have hYr_ac : AbsolutelyContinuousOnInterval Y s r :=
      hB_ac_r.comp_of_contDiffAt (φ := fun x : ℝ ↦ NormedSpace.exp (x • G))
        fun _ _ ↦ ((NormedSpace.contDiff_exp (𝕂 := ℝ)).comp
          (contDiff_id.smul contDiff_const)).contDiffAt
    have hderiv_r : ∀ᵐ u, u ∈ uIoc s r → HasDerivAt Y (Y u * forwardProdGen Q₀ d β T u) u := by
      have hsub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr.2) hY_deriv
      rw [ae_restrict_iff' measurableSet_Icc] at hsub
      filter_upwards [hsub] with u hdu hur
      exact hdu (Ioc_subset_Icc_self (uIoc_of_le hr.1 ▸ hur))
    have hint_eq : ∫ u in s..r, Y u * forwardProdGen Q₀ d β T u = Y r - Y s :=
      hYr_ac.integral_eq_sub_of_ae_hasDerivAt hderiv_r
    have hYs : Y s = 1 := by simp [Y, B]
    rw [hint_eq, hYs, add_sub_cancel]
  exact (Matrix.eqOn_markovEvolution_of_eq_integral hgen hs hst hY_cont hY_sol
    ⟨hst, le_rfl⟩).symm

/-- Two-time factorized product transition kernel
`p_{t|s}(x_t | x_s) = ∏_i p^i_{t|s}(x_t^i | x_s^i)` when `Q₀ * Q₀ = -Q₀`. -/
theorem markovEvolution_forwardProdGen_eq_prod {Q₀ : Matrix S S ℝ}
    (hQ₀ : Q₀.IsMarkovGenerator) (hidem : Q₀ * Q₀ = -Q₀) (d : ℕ)
    {β : ℝ → ℝ} {T s t : ℝ} (hT : 0 ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u)
    (hint : IntervalIntegrable β volume 0 T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (x y : Fin d → S) :
    Matrix.markovEvolution (forwardProdGen Q₀ d β T) s t x y =
      ∏ i : Fin d, (1 + (1 - Real.exp (-∫ u in s..t, β u)) • Q₀) (x i) (y i) := by
  have hint_eq : ∫ u in s..t, regularizeSchedule β T u = ∫ u in s..t, β u :=
    intervalIntegral_regularizeSchedule hT hnn hint hs hst htT
  rw [markovEvolution_forwardProdGen_eq_exp hQ₀ d hT hint hs hst, hint_eq,
    exp_smul_productTokGenerator hidem d]

/-- Closed-form product marginal expansion for `forwardMarginal Q₀ d β T p₀ t` when
`Q₀ * Q₀ = -Q₀`. -/
theorem forwardMarginal_eq_sum_prod {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsMarkovGenerator)
    (hidem : Q₀ * Q₀ = -Q₀) (d : ℕ) {β : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u) (hint : IntervalIntegrable β volume 0 T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (p₀ : (Fin d → S) → ℝ) (x : Fin d → S) :
    forwardMarginal Q₀ d β T p₀ t x =
      ∑ x₀ : Fin d → S, p₀ x₀ *
        ∏ i : Fin d, (1 + (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)) • Q₀) (x₀ i) (x i) := by
  rw [forwardMarginal_apply, Matrix.markovFlow_apply]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [PiLp.toLp_apply, markovEvolution_forwardProdGen_eq_prod hQ₀ hidem d hT hnn hint
    le_rfl ht0 htT]

/-- Stationarity of `uniformBaseDist S d` under the uniform forward CTMC marginal evolution. -/
theorem forwardMarginal_uniformBaseDist [Nonempty S] (d : ℕ) {β : ℝ → ℝ} {T t : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u) (hint : IntervalIntegrable β volume 0 T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    forwardMarginal (uniformTokGenerator S) d β T (uniformBaseDist S d) t =
      uniformBaseDist S d := by
  ext x
  rw [forwardMarginal_eq_sum_prod isMarkovGenerator_uniformTokGenerator
    uniformTokGenerator_mul_self d hT hnn hint ht0 htT]
  simp_rw [uniformBaseDist_apply, ← Finset.mul_sum]
  let c : ℝ := 1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)
  let f : Fin d → S → ℝ := fun i u ↦ (1 + c • uniformTokGenerator S) u (x i)
  have hcol (i : Fin d) : ∑ u : S, f i u = 1 := by
    have hs : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [f, one_add_smul_uniformTokGenerator_apply, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← mul_assoc, mul_comm (Fintype.card S : ℝ) c, mul_assoc, mul_inv_cancel₀ hs, mul_one,
      sub_add_cancel]
  have hprod : (∑ x₀ : Fin d → S, ∏ i : Fin d, f i (x₀ i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hcol]
  change ((Fintype.card S : ℝ) ^ d)⁻¹ * (∑ x₀ : Fin d → S, ∏ i : Fin d, f i (x₀ i)) =
    ((Fintype.card S : ℝ) ^ d)⁻¹
  rw [hprod, mul_one]

/-! ### 3. Support threshold and score-marginal cancellation -/

/-- Supremum time `t_* ∈ [0, T]` up to which the cumulative regularized schedule integral
vanishes. -/
noncomputable def tStar (β : ℝ → ℝ) (T : ℝ) : ℝ :=
  sSup {t ∈ Icc 0 T | ∫ u in (0 : ℝ)..t, regularizeSchedule β T u = 0}

theorem tStar_def (β : ℝ → ℝ) (T : ℝ) :
    tStar β T = sSup {t ∈ Icc 0 T | ∫ u in (0 : ℝ)..t, regularizeSchedule β T u = 0} := by rfl

/-- For `0 ≤ T`, `tStar β T ∈ [0, T]`. -/
theorem tStar_mem_Icc (β : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    tStar β T ∈ Icc 0 T := by
  have h0 : (0 : ℝ) ∈ {t ∈ Icc 0 T | ∫ u in (0 : ℝ)..t, regularizeSchedule β T u = 0} :=
    ⟨⟨le_rfl, hT⟩, intervalIntegral.integral_same⟩
  have hbdd : BddAbove {t ∈ Icc 0 T | ∫ u in (0 : ℝ)..t, regularizeSchedule β T u = 0} :=
    ⟨T, fun _ ht ↦ ht.1.2⟩
  exact ⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ fun _ ht ↦ ht.1.2⟩

/-- The cumulative regularized schedule integral up to `tStar β T` equals `0`. -/
theorem intervalIntegral_regularizeSchedule_tStar {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable β volume 0 T) :
    ∫ u in (0 : ℝ)..tStar β T, regularizeSchedule β T u = 0 := by
  let b := regularizeSchedule β T
  let S₀ := {t ∈ Icc 0 T | ∫ u in (0 : ℝ)..t, b u = 0}
  have hmem := tStar_mem_Icc β hT
  have hb_int : IntervalIntegrable b volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (integrableOn_regularizeSchedule hT hint T)
  have hcont : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, b u) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using
      (hb_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..tStar β T, b u :=
    intervalIntegral.integral_nonneg hmem.1 fun u _ ↦ regularizeSchedule_nonneg β T u
  by_contra hne
  have hpos : 0 < ∫ u in (0 : ℝ)..tStar β T, b u := lt_of_le_of_ne hnn (Ne.symm hne)
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (tStar β T) hmem (∫ u in (0 : ℝ)..tStar β T, b u) hpos
  have h0 : (0 : ℝ) ∈ S₀ := ⟨⟨le_rfl, hT⟩, intervalIntegral.integral_same⟩
  obtain ⟨t, htS₀, hlt⟩ := exists_lt_of_lt_csSup (s := S₀) ⟨0, h0⟩ (sub_lt_self (tStar β T) hδ)
  have ht_le : t ≤ tStar β T := le_csSup ⟨T, fun _ h ↦ h.1.2⟩ htS₀
  have hdist : dist t (tStar β T) < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_le)]; linarith
  have hlt_int := hball t htS₀.1 hdist
  rw [htS₀.2, dist_zero_left, Real.norm_of_nonneg hpos.le] at hlt_int
  exact lt_irrefl _ hlt_int

/-- `regularizeSchedule β T` (and hence `β`) vanishes almost everywhere on `[0, tStar β T]`. -/
theorem ae_eq_zero_of_le_tStar {β : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 (tStar β T)), β t = 0 := by
  have hmem := tStar_mem_Icc β hT
  have hb_int : IntegrableOn (regularizeSchedule β T) (Icc 0 (tStar β T)) :=
    integrableOn_regularizeSchedule hT hint (tStar β T)
  have hint_zero : ∫ u in Icc 0 (tStar β T), regularizeSchedule β T u = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hmem.1]
    exact intervalIntegral_regularizeSchedule_tStar hT hint
  have hb_zero : regularizeSchedule β T =ᵐ[volume.restrict (Icc 0 (tStar β T))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun u ↦ regularizeSchedule_nonneg β T u) hb_int).mp hint_zero
  have hβ_eq := ae_restrict_of_ae_restrict_of_subset
    (Icc_subset_Icc_right hmem.2) (regularizeSchedule_ae_eq hT hnn hint)
  filter_upwards [hb_zero, hβ_eq] with t ht0 htb
  exact htb.symm.trans ht0

/-- For every `t ∈ (tStar β T, T]`, the cumulative schedule integral `∫ u in 0..t, β u` is strictly
positive. -/
theorem pos_integral_of_tStar_lt {β : ℝ → ℝ} {T t : ℝ} (hT : 0 ≤ T)
    (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u) (hint : IntervalIntegrable β volume 0 T)
    (ht : t ∈ Ioc (tStar β T) T) :
    0 < ∫ u in (0 : ℝ)..t, β u := by
  have hmem := tStar_mem_Icc β hT
  have ht0 : 0 ≤ t := hmem.1.trans ht.1.le
  rw [← intervalIntegral_regularizeSchedule hT hnn hint le_rfl ht0 ht.2]
  have hge : 0 ≤ ∫ u in (0 : ℝ)..t, regularizeSchedule β T u :=
    intervalIntegral.integral_nonneg ht0 fun u _ ↦ regularizeSchedule_nonneg β T u
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  have ht_mem : t ∈ {r ∈ Icc 0 T | ∫ u in (0 : ℝ)..r, regularizeSchedule β T u = 0} :=
    ⟨⟨ht0, ht.2⟩, heq.symm⟩
  exact not_le_of_gt ht.1 (le_csSup ⟨T, fun _ h ↦ h.1.2⟩ ht_mem)

/-- Under the uniform forward process, `forwardMarginal` is bounded below by
`((1 - exp(-∫_0^t β)) / card S) ^ d` for every `t ∈ [0, T]`. -/
theorem forwardMarginal_uniform_ge [Nonempty S] (d : ℕ) {β : ℝ → ℝ} {T t : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (x : Fin d → S) :
    ((1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)) * (Fintype.card S : ℝ)⁻¹) ^ d ≤
      forwardMarginal (uniformTokGenerator S) d β T p₀ t x := by
  rw [forwardMarginal_eq_sum_prod isMarkovGenerator_uniformTokGenerator
    uniformTokGenerator_mul_self d hT hnn hint ht0 htT]
  let c : ℝ := 1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..t, β u :=
    intervalIntegral.integral_nonneg ht0 fun u hu ↦
      hnn u ⟨hu.1, hu.2.trans htT⟩
  have hc0 : 0 ≤ c := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn))
  have hc1 : 0 ≤ 1 - c := by simp [c, Real.exp_nonneg]
  calc (c * (Fintype.card S : ℝ)⁻¹) ^ d
      = (∑ x₀ : Fin d → S, p₀ x₀) * (c * (Fintype.card S : ℝ)⁻¹) ^ d := by
          rw [hp₀.sum_eq_one, one_mul]
    _ = ∑ x₀ : Fin d → S, p₀ x₀ * ∏ _i : Fin d, (c * (Fintype.card S : ℝ)⁻¹) := by
          rw [Finset.sum_mul]; simp
    _ ≤ ∑ x₀ : Fin d → S, p₀ x₀ *
          ∏ i : Fin d, (1 + c • uniformTokGenerator S) (x₀ i) (x i) := by
          refine Finset.sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_) (hp₀.nonneg x₀)
          rw [one_add_smul_uniformTokGenerator_apply]
          by_cases h : x₀ i = x i <;> simp [h, hc1]

/-- Under the masked forward process, whenever `x ≠ y` and `productTokGenerator (maskedTokGenerator
S m) d y x > 0`, `p_t(x) ≥ (1 - exp(-∫_0^t β)) * p_t(y)` for all `t ∈ [0, T]`. -/
theorem forwardMarginal_masked_ge_mul_of_pos_gen (m : S) (d : ℕ) {β : ℝ → ℝ} {T t : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ u ∈ Icc 0 T, 0 ≤ β u) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ∀ z, 0 ≤ p₀ z) (ht0 : 0 ≤ t) (htT : t ≤ T)
    {x y : Fin d → S} (hxy : x ≠ y)
    (hpos : 0 < productTokGenerator (maskedTokGenerator S m) d y x) :
    (1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)) *
        forwardMarginal (maskedTokGenerator S m) d β T p₀ t y ≤
      forwardMarginal (maskedTokGenerator S m) d β T p₀ t x := by
  have hd1 : hammingDist y x = 1 := by
    by_contra hne1
    have hz := productTokGenerator_eq_zero_of_hammingDist_ne_one (maskedTokGenerator S m) d
      hxy.symm hne1
    linarith
  obtain ⟨i, ⟨hyx_i, hother, hgen_eq⟩, _⟩ :=
    productTokGenerator_eq_of_hammingDist_eq_one (maskedTokGenerator S m) d hd1
  have hxim : x i = m := by
    by_contra hnm
    rw [hgen_eq, maskedTokGenerator_apply] at hpos
    simp [hnm, hyx_i] at hpos
  let c : ℝ := 1 - Real.exp (-∫ u in (0 : ℝ)..t, β u)
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..t, β u :=
    intervalIntegral.integral_nonneg ht0 fun u hu ↦ hnn u ⟨hu.1, hu.2.trans htT⟩
  have hc0 : 0 ≤ c := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn))
  have hc1 : 0 ≤ 1 - c := by simp [c, Real.exp_nonneg]
  have hK_nn (u v : S) : 0 ≤ (1 + c • maskedTokGenerator S m) u v := by
    rw [one_add_smul_maskedTokGenerator_apply]
    split_ifs <;> linarith
  have hK_le_one (u v : S) : (1 + c • maskedTokGenerator S m) u v ≤ 1 := by
    rw [one_add_smul_maskedTokGenerator_apply]
    split_ifs <;> linarith
  have hK_m (u : S) : c ≤ (1 + c • maskedTokGenerator S m) u m := by
    simp only [one_add_smul_maskedTokGenerator_apply, ↓reduceIte]
    split_ifs <;> linarith
  rw [forwardMarginal_eq_sum_prod (isMarkovGenerator_maskedTokGenerator m)
      (maskedTokGenerator_mul_self m) d hT hnn hint ht0 htT,
    forwardMarginal_eq_sum_prod (isMarkovGenerator_maskedTokGenerator m)
      (maskedTokGenerator_mul_self m) d hT hnn hint ht0 htT, Finset.mul_sum]
  refine Finset.sum_le_sum fun x₀ _ ↦ ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hp₀ x₀)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have heq_erase : (∏ j ∈ Finset.univ.erase i,
      (1 + c • maskedTokGenerator S m) (x₀ j) (y j)) =
      ∏ j ∈ Finset.univ.erase i, (1 + c • maskedTokGenerator S m) (x₀ j) (x j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hother j (Finset.ne_of_mem_erase hj)]
  rw [heq_erase, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ ↦ hK_nn _ _)
  calc c * (1 + c • maskedTokGenerator S m) (x₀ i) (y i)
      ≤ c * 1 := mul_le_mul_of_nonneg_left (hK_le_one _ _) hc0
    _ = c := mul_one c
    _ ≤ (1 + c • maskedTokGenerator S m) (x₀ i) (x i) := hxim ▸ hK_m (x₀ i)

/-- Almost-everywhere score-marginal cancellation under the uniform forward rate:
`p_t(x) * s_t(x)_y * Q_t(y, x) = p_t(y) * Q_t(y, x)` for all `x ≠ y`. -/
theorem ae_score_marginal_cancel_uniform [Nonempty S] (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x y : Fin d → S, x ≠ y →
      forwardMarginal (uniformTokGenerator S) d β T p₀ t x *
        discreteScore (forwardMarginal (uniformTokGenerator S) d β T p₀ t) x y *
        uniformRateMatrix S d β t y x =
      forwardMarginal (uniformTokGenerator S) d β T p₀ t y *
        uniformRateMatrix S d β t y x := by
  have hae_zero : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ≤ tStar β T → β t = 0 := by
    have hz := ae_eq_zero_of_le_tStar hT hnn hint
    rw [ae_restrict_iff' measurableSet_Icc] at hz ⊢
    filter_upwards [hz] with t ht htT htle
    exact ht ⟨htT.1, htle⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_zero] with t ht hzero x y _
  by_cases hle : t ≤ tStar β T
  · simp [uniformRateMatrix_apply, hzero hle]
  · push Not at hle
    have hpos_int := pos_integral_of_tStar_lt hT hnn hint ⟨hle, ht.2⟩
    have hc : 0 < 1 - Real.exp (-∫ u in (0 : ℝ)..t, β u) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos_int))
    have hs : 0 < (Fintype.card S : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hpx : 0 < forwardMarginal (uniformTokGenerator S) d β T p₀ t x :=
      lt_of_lt_of_le (pow_pos (mul_pos hc hs) d)
        (forwardMarginal_uniform_ge d hT hnn hint hp₀ ht.1 ht.2 x)
    rw [discreteScore_apply, mul_div_cancel₀ _ hpx.ne']

/-- Almost-everywhere score-marginal cancellation under the masked forward rate:
`p_t(x) * s_t(x)_y * Q_t(y, x) = p_t(y) * Q_t(y, x)` for all `x ≠ y`. -/
theorem ae_score_marginal_cancel_masked (m : S) (d : ℕ) {β : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ β t) (hint : IntervalIntegrable β volume 0 T)
    {p₀ : (Fin d → S) → ℝ} (hp₀ : ProbabilityTheory.IsProbDist p₀) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x y : Fin d → S, x ≠ y →
      forwardMarginal (maskedTokGenerator S m) d β T p₀ t x *
        discreteScore (forwardMarginal (maskedTokGenerator S m) d β T p₀ t) x y *
        maskedRateMatrix m d β t y x =
      forwardMarginal (maskedTokGenerator S m) d β T p₀ t y *
        maskedRateMatrix m d β t y x := by
  have hae_zero : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ≤ tStar β T → β t = 0 := by
    have hz := ae_eq_zero_of_le_tStar hT hnn hint
    rw [ae_restrict_iff' measurableSet_Icc] at hz ⊢
    filter_upwards [hz] with t ht htT htle
    exact ht ⟨htT.1, htle⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_zero] with t ht hzero x y hxy
  by_cases hle : t ≤ tStar β T
  · simp [maskedRateMatrix_apply, hzero hle]
  · push Not at hle
    by_cases hQ : productTokGenerator (maskedTokGenerator S m) d y x ≤ 0
    · have hQ0 : productTokGenerator (maskedTokGenerator S m) d y x = 0 :=
        le_antisymm hQ ((isMarkovGenerator_productTokGenerator
          (isMarkovGenerator_maskedTokGenerator m) d).offDiag hxy.symm)
      rw [maskedRateMatrix_apply, hQ0, mul_zero, mul_zero, mul_zero]
    · push Not at hQ
      by_cases hpx : forwardMarginal (maskedTokGenerator S m) d β T p₀ t x = 0
      · have hpos_int := pos_integral_of_tStar_lt hT hnn hint ⟨hle, ht.2⟩
        have hc : 0 < 1 - Real.exp (-∫ u in (0 : ℝ)..t, β u) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos_int))
        have hge := forwardMarginal_masked_ge_mul_of_pos_gen m d hT hnn hint
          (fun z ↦ hp₀.nonneg z) ht.1 ht.2 hxy hQ
        rw [hpx] at hge
        have hpy_nn : 0 ≤ forwardMarginal (maskedTokGenerator S m) d β T p₀ t y :=
          (isProbDist_forwardMarginal (isMarkovGenerator_maskedTokGenerator m) d hT hint
            hp₀ ht.1).nonneg y
        have hpy : forwardMarginal (maskedTokGenerator S m) d β T p₀ t y = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hge hc) hpy_nn
        simp [hpx, hpy]
      · rw [discreteScore_apply, mul_div_cancel₀ _ hpx]

end ForwardProcess

end Papers.arxiv_2605_17232
