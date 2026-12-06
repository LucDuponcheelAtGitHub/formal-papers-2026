module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Ana Foulquié-Moreno,
   Manuel Mañas, "Spectral theory for Markov chains with transition matrix admitting a
   stochastic bidiagonal factorization", arXiv:2601.10890, https://arxiv.org/abs/2601.10890.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10890.Defs
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.Occupation
public import TauCeti.Probability.MarkovChain.Equilibrium
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import PaperLib.Probability.MarkovChain.TimeReversal
public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Markov Chain Preliminaries and Renewal Generating Functions

Formalization of the Markov-chain preliminaries (Section 1.1) and the renewal generating-function
and occupation-time bridges for *Spectral theory for Markov chains with transition matrix admitting
a stochastic bidiagonal factorization* (`arXiv:2601.10890`). All results are proved under standard
Lean axioms.

## Main declarations

* Kernel / matrix bridge: `transitionKernelOfMatrix_pow_apply_singleton`,
  `reaches_transitionKernelOfMatrix_iff`, `isIrreducible_transitionKernelOfMatrix_iff`,
  `isIrreducible_transitionKernelOfMatrix_iff_pow`, `period_eq_one_of_pos_diag`,
  `isAperiodic_of_forall_pos_diag`, `stationaryMeasureOfVec`,
  `isProbabilityMeasure_stationaryMeasureOfVec`, `invariant_stationaryMeasureOfVec_iff`,
  `invariant_stationaryMeasureOfVec_iff_semiVecMul`, `invariant_stationaryMeasureOfVec_iff_fin`.
* Renewal equations and generating functions: `matrixPow_eq_sum_firstPassageProb`,
  `summable_matrixPow_mul_pow`, `summable_firstPassageProb_mul_pow`, `one_le_transGenFun_self`,
  `transGenFun_eq_ite_add_mul`, `transGenFun_eq_firstPassageGenFun_mul_of_ne`,
  `firstPassageGenFun_eq_div_of_ne`, `transGenFun_self_eq_one_add_mul`,
  `firstPassageGenFun_self_eq_one_sub_inv`, `tsum_firstPassageProb_eq_returnProb`,
  `tendsto_firstPassageGenFun_nhdsWithin_one`, `isRecurrent_iff_tendsto_firstPassageGenFun_one`,
  `isRecurrent_iff_tendsto_transGenFun_atTop`, `isTransient_iff_not_tendsto_transGenFun_atTop`.
* Class properties, stationary states, and limit theorems: `class_properties_of_communicates`,
  `unique_stationary_and_recurrent_of_isIrreducible`,
  `existsUnique_stationary_of_isPositiveRecurrent`, `fin_existsUnique_stationary_of_isIrreducible`,
  `fin_stationary_eq_inv_meanReturnTime`, `tendsto_matrixPow_of_ergodic`, `tendsto_pow_of_ergodic`,
  `tendsto_tsum_mul_matrixPow_of_tendsto`, `tendsto_vecMul_pow_of_tendsto`.
* Cesàro / occupation bridge: `meanReturnTime_inv_toReal_eq_of_tendsto_matrixPow_self`,
  `isPositiveRecurrent_of_tendsto_matrixPow_self_pos`.
* Time reversal and stochastic matrix products: `timeReversedMatrix`,
  `isStochasticMatrix_timeReversedMatrix`, `timeReversedMatrix_detailed_balance`,
  `transitionKernelOfMatrix_timeReversedMatrix`, `isStationaryMeasure_of_detailed_balance`,
  `isReversibleMeasure_iff_timeReversedMatrix_eq`, `isStochasticMatrix_mul_fin`,
  `vecMul_mul_eq_two_step`.
-/

public section

namespace Papers.arxiv_2601_10890

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Kernel and Matrix Bridge -/

section KernelBridge

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The `r`-step transition kernel entry equals `ENNReal.ofReal` of `Kernel.matrixPow`. -/
theorem transitionKernelOfMatrix_pow_apply_singleton {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) (r : ℕ) (i j : V) :
    ((Kernel.transitionKernelOfMatrix P) ^ r) i {j} = ENNReal.ofReal (Kernel.matrixPow P r i j) :=
  (Kernel.ofReal_matrixPow hP r i j).symm

/-- For a finite stochastic matrix `P`, the `r`-step transition kernel entry equals
`ENNReal.ofReal ((P ^ r) i j)`. -/
theorem transitionKernelOfMatrix_pow_apply_singleton_fin {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (r : ℕ) (i j : S) :
    ((Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)) ^ r) i {j} =
      ENNReal.ofReal ((P ^ r) i j) := by
  rw [transitionKernelOfMatrix_pow_apply_singleton (isStochasticMatrix_to_kernel hP),
    matrixPow_eq_pow hP]

/-- Reachability for `transitionKernelOfMatrix P` is equivalent to positivity of some matrix
power entry `Kernel.matrixPow P n i j > 0`. -/
theorem reaches_transitionKernelOfMatrix_iff {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i j : V) :
    (Kernel.transitionKernelOfMatrix P).Reaches i j ↔ ∃ n : ℕ, 0 < Kernel.matrixPow P n i j := by
  rw [Kernel.reaches_def]
  refine exists_congr fun n ↦ ?_
  rw [transitionKernelOfMatrix_pow_apply_singleton hP, ENNReal.ofReal_pos]

/-- Communication for `transitionKernelOfMatrix P` expressed via matrix powers. -/
theorem communicates_transitionKernelOfMatrix_iff {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) (i j : V) :
    (Kernel.transitionKernelOfMatrix P).Communicates i j ↔
      (∃ n : ℕ, 0 < Kernel.matrixPow P n i j) ∧ (∃ m : ℕ, 0 < Kernel.matrixPow P m j i) := by
  rw [Kernel.communicates_def, reaches_transitionKernelOfMatrix_iff hP,
    reaches_transitionKernelOfMatrix_iff hP]

/-- Irreducibility of `transitionKernelOfMatrix P` with respect to counting measure is equivalent
to mutual reachability via strictly positive entries of `Kernel.matrixPow P n`. -/
theorem isIrreducible_transitionKernelOfMatrix_iff {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) :
    Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix P) ↔
      ∀ i j : V, ∃ n : ℕ, 0 < Kernel.matrixPow P n i j := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  exact forall₂_congr fun i j ↦ reaches_transitionKernelOfMatrix_iff hP i j

/-- Irreducibility of `transitionKernelOfMatrix` for a finite stochastic matrix `P` is equivalent
to `∀ i j, ∃ n, 0 < (P ^ n) i j`. -/
theorem isIrreducible_transitionKernelOfMatrix_iff_pow {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) :
    Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)) ↔
      ∀ i j : S, ∃ n : ℕ, 0 < (P ^ n) i j := by
  rw [isIrreducible_transitionKernelOfMatrix_iff (isStochasticMatrix_to_kernel hP)]
  exact forall₂_congr fun i j ↦ exists_congr fun n ↦ by rw [matrixPow_eq_pow hP]

/-- Sufficient condition for aperiodicity of a single state: `P i i > 0` implies period `1`. -/
theorem period_eq_one_of_pos_diag {P : V → V → ℝ} {i : V} (hi : 0 < P i i) :
    (Kernel.transitionKernelOfMatrix P).period i = 1 :=
  Kernel.period_eq_one_of_pos_apply (by
    rw [Kernel.transitionKernelOfMatrix_apply_singleton]
    exact ENNReal.ofReal_pos.mpr hi)

/-- If every diagonal entry `P i i` is strictly positive, then `transitionKernelOfMatrix P` is
aperiodic. -/
theorem isAperiodic_of_forall_pos_diag {P : V → V → ℝ} (hdiag : ∀ i : V, 0 < P i i) :
    (Kernel.transitionKernelOfMatrix P).IsAperiodic :=
  Kernel.isAperiodic_iff.mpr fun i ↦ period_eq_one_of_pos_diag (hdiag i)

/-- An irreducible chain with at least one strictly positive diagonal entry is aperiodic. -/
theorem isAperiodic_of_exists_pos_diag (P : V → V → ℝ)
    [Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix P)]
    (hdiag : ∃ i : V, 0 < P i i) :
    (Kernel.transitionKernelOfMatrix P).IsAperiodic := by
  rcases hdiag with ⟨i, hi⟩
  exact (Kernel.isAperiodic_iff_period_eq_one i).mpr (period_eq_one_of_pos_diag hi)

/-- The measure on a countable state space `V` with counting-measure density
`ENNReal.ofReal ∘ π`. -/
noncomputable def stationaryMeasureOfVec (π : V → ℝ) : Measure V :=
  Measure.count.withDensity fun i ↦ ENNReal.ofReal (π i)

omit [Countable V] [MeasurableSingletonClass V] in
/-- Unapplied definitional unfolding of `stationaryMeasureOfVec`. -/
theorem stationaryMeasureOfVec_def :
    (stationaryMeasureOfVec (V := V)) =
      fun π ↦ Measure.count.withDensity fun i ↦ ENNReal.ofReal (π i) := by rfl

omit [Countable V] in
/-- Evaluation of `stationaryMeasureOfVec π` on a singleton `{i}`. -/
@[simp] theorem stationaryMeasureOfVec_apply_singleton (π : V → ℝ) (i : V) :
    stationaryMeasureOfVec π {i} = ENNReal.ofReal (π i) := by
  rw [stationaryMeasureOfVec, withDensity_apply _ (measurableSet_singleton i),
    ← lintegral_indicator (measurableSet_singleton i), lintegral_count,
    tsum_eq_single i (fun a ha ↦ by simp [ha]), Set.indicator_of_mem (Set.mem_singleton i)]

omit [Countable V] in
/-- Evaluation of `stationaryMeasureOfVec π` on `Set.univ`. -/
theorem stationaryMeasureOfVec_univ (π : V → ℝ) :
    stationaryMeasureOfVec π Set.univ = ∑' i : V, ENNReal.ofReal (π i) := by
  rw [stationaryMeasureOfVec, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_count]

omit [Countable V] in
/-- A nonnegative summable vector with sum `1` induces a probability measure via
`stationaryMeasureOfVec`. -/
theorem isProbabilityMeasure_stationaryMeasureOfVec {π : V → ℝ} (hπ_nn : ∀ i, 0 ≤ π i)
    (hπ_sum : Summable π) (hπ_one : ∑' i, π i = 1) :
    IsProbabilityMeasure (stationaryMeasureOfVec π) := by
  refine ⟨?_⟩
  rw [stationaryMeasureOfVec_univ, ← ENNReal.ofReal_tsum_of_nonneg hπ_nn hπ_sum,
    hπ_one, ENNReal.ofReal_one]

/-- On a finite state space, a nonnegative vector with sum `1` induces a probability measure. -/
theorem isProbabilityMeasure_stationaryMeasureOfVec_fin {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {π : S → ℝ} (hπ_nn : ∀ i, 0 ≤ π i)
    (hπ_one : ∑ i, π i = 1) :
    IsProbabilityMeasure (stationaryMeasureOfVec π) :=
  isProbabilityMeasure_stationaryMeasureOfVec hπ_nn (hasSum_fintype π).summable
    ((tsum_fintype π).trans hπ_one)

/-- Any finite measure `μ` on a countable state space equals `stationaryMeasureOfVec` of its
point-mass vector `i ↦ (μ {i}).toReal`. -/
theorem stationaryMeasureOfVec_toReal_eq (μ : Measure V) [IsFiniteMeasure μ] :
    stationaryMeasureOfVec (fun i ↦ (μ {i}).toReal) = μ := by
  ext s hs
  rw [stationaryMeasureOfVec, withDensity_apply _ hs]
  have h1 : ∫⁻ a in s, ENNReal.ofReal (μ {a}).toReal ∂Measure.count =
      ∑' a : V, s.indicator (fun a ↦ μ {a}) a := by
    rw [← lintegral_indicator hs, lintegral_count]
    refine tsum_congr fun a ↦ ?_
    by_cases ha : a ∈ s
    · simp [ha]
    · simp [ha]
  rw [h1]
  conv_rhs => rw [← Measure.sum_smul_dirac μ]
  rw [Measure.sum_apply _ hs]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ s
  · simp [ha, Measure.dirac_apply' _ hs]
  · simp [ha, Measure.dirac_apply' _ hs]

/-- Bridge between kernel invariance of `stationaryMeasureOfVec π` and the balance equations
`∑' i, π i * P i j = π j`. -/
theorem invariant_stationaryMeasureOfVec_iff {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    {π : V → ℝ} (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : Summable π) :
    (Kernel.transitionKernelOfMatrix P).Invariant (stationaryMeasureOfVec π) ↔
      ∀ j : V, ∑' i : V, π i * P i j = π j := by
  rw [Kernel.invariant_iff_singleton]
  refine forall_congr' fun j ↦ ?_
  have hmul_nn : ∀ i, 0 ≤ π i * P i j := fun i ↦ mul_nonneg (hπ_nn i) (hP.nonneg i j)
  have hmul_sum : Summable (fun i ↦ π i * P i j) :=
    Summable.of_nonneg_of_le hmul_nn
      (fun i ↦ mul_le_of_le_one_right (hπ_nn i) (hP.le_one i j)) hπ_sum
  have hlhs : ∑' i : V, stationaryMeasureOfVec π {i} * Kernel.transitionKernelOfMatrix P i {j} =
      ENNReal.ofReal (∑' i : V, π i * P i j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hmul_nn hmul_sum]
    refine tsum_congr fun i ↦ ?_
    rw [stationaryMeasureOfVec_apply_singleton, Kernel.transitionKernelOfMatrix_apply_singleton,
      ENNReal.ofReal_mul (hπ_nn i)]
  rw [hlhs, stationaryMeasureOfVec_apply_singleton,
    ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hmul_nn) (hπ_nn j)]

/-- Specialization of `invariant_stationaryMeasureOfVec_iff` to semi-infinite matrices on `ℕ`
using `semiVecMul`. -/
theorem invariant_stationaryMeasureOfVec_iff_semiVecMul {T : ℕ → ℕ → ℝ}
    (hT : Kernel.IsStochasticMatrix T) {π : ℕ → ℝ} (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : Summable π) :
    (Kernel.transitionKernelOfMatrix T).Invariant (stationaryMeasureOfVec π) ↔
      semiVecMul π T = π := by
  rw [invariant_stationaryMeasureOfVec_iff hT hπ_nn hπ_sum]
  exact ⟨fun h ↦ funext h, fun h j ↦ congrFun h j⟩

/-- Bridge between kernel invariance of `stationaryMeasureOfVec π` and
`ProbabilityTheory.IsStationaryMeasure P π` on a finite state space. -/
theorem invariant_stationaryMeasureOfVec_iff_fin {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) {π : S → ℝ} (hπ_nn : ∀ i, 0 ≤ π i) :
    (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)).Invariant (stationaryMeasureOfVec π) ↔
      ProbabilityTheory.IsStationaryMeasure P π := by
  rw [invariant_stationaryMeasureOfVec_iff (isStochasticMatrix_to_kernel hP) hπ_nn
    (hasSum_fintype π).summable, ProbabilityTheory.isStationaryMeasure_iff]
  constructor
  · intro h; ext j; exact (tsum_fintype (fun i ↦ π i * P i j)).symm.trans (h j)
  · intro h j; exact (tsum_fintype (fun i ↦ π i * P i j)).trans (congrFun h j)

/-- The point-mass vector `i ↦ (μ {i}).toReal` of a probability measure `μ` is nonnegative,
summable, and sums to `1`. -/
private lemma toReal_singleton_prob_vec (μ : Measure V) [IsProbabilityMeasure μ] :
    (∀ i, 0 ≤ (μ {i}).toReal) ∧ Summable (fun i ↦ (μ {i}).toReal) ∧
      ∑' i, (μ {i}).toReal = 1 := by
  have hsum_enn : ∑' i : V, μ {i} = 1 := by
    have h := lintegral_countable' (μ := μ) (fun _ ↦ (1 : ℝ≥0∞))
    simpa [lintegral_one] using h.symm
  have hsum : Summable (fun i : V ↦ (μ {i}).toReal) :=
    ENNReal.summable_toReal (hsum_enn ▸ ENNReal.one_ne_top)
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, hsum, ?_⟩
  rw [← ENNReal.ofReal_eq_one,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum]
  simpa [ENNReal.ofReal_toReal (measure_ne_top μ _)] using hsum_enn

end KernelBridge

/-! ### 2. Renewal Equations and Generating Functions -/

section RenewalAndGenFun

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

omit [Countable V] [MeasurableSingletonClass V] in
/-- The constant `k : WithTop ℕ` is a stopping time for the coordinate filtration
`Filtration.piLE`. -/
private lemma isStoppingTime_const_piLE (k : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V)) (fun _ ↦ (k : WithTop ℕ)) := fun n ↦ by
  by_cases hkn : k ≤ n
  · convert @MeasurableSet.univ _ (Filtration.piLE (X := fun _ : ℕ ↦ V) n)
    simp [hkn]
  · convert @MeasurableSet.empty _ (Filtration.piLE (X := fun _ : ℕ ↦ V) n)
    simp [hkn]

omit [Countable V] in
/-- Every `firstPassageEvent j k` is measurable with respect to the σ-algebra of the constant
stopping time `k` for the coordinate filtration `Filtration.piLE`. -/
private lemma measurableSet_firstPassageEvent_const_stoppingTime (j : V) (k : ℕ) :
    MeasurableSet[(isStoppingTime_const_piLE (V := V) k).measurableSpace]
      (firstPassageEvent j k) := by
  have hk_meas : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ V) k] (firstPassageEvent j k) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [firstPassageEvent_of_pos j (Nat.pos_of_ne_zero hk0),
        show {ω : ℕ → V | ω k = j ∧ ∀ m, 1 ≤ m → m < k → ω m ≠ j} =
          ((fun ω : ℕ → V ↦ ω k) ⁻¹' {j}) ∩
            ⋂ m ∈ Finset.Ico 1 k, (fun ω : ℕ → V ↦ ω m) ⁻¹' ({j} : Set V)ᶜ from
          Set.ext fun _ ↦ by simp [Finset.mem_Ico]]
      have hcoord : ∀ m ≤ k, Measurable[Filtration.piLE (X := fun _ : ℕ ↦ V) k]
          (fun ω : ℕ → V ↦ ω m) := fun m hm ↦
        (Filtration.adapted_piLE m).mono (Filtration.mono _ hm) le_rfl
      exact ((hcoord k le_rfl) (measurableSet_singleton j)).inter
        (Finset.measurableSet_biInter _ fun m hm ↦
          (hcoord m (le_of_lt (Finset.mem_Ico.mp hm).2)) (measurableSet_singleton j).compl)
  rw [IsStoppingTime.measurableSet]
  refine ⟨le_iSup (Filtration.piLE (X := fun _ : ℕ ↦ V)) k _ hk_meas, fun n ↦ ?_⟩
  by_cases hkn : k ≤ n
  · convert (Filtration.piLE (X := fun _ : ℕ ↦ V)).mono hkn _ hk_meas
    ext ω; simp [hkn]
  · convert @MeasurableSet.empty _ (Filtration.piLE (X := fun _ : ℕ ↦ V) n)
    ext ω; simp [hkn]

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Disjoint union decomposition of `{ω | ω r = j}` (for `r ≥ 1`) by the time of first visit
to state `j` in `{1, …, r}`. -/
private lemma setOf_eval_eq_biUnion_firstPassageEvent (j : V) {r : ℕ} (hr : 1 ≤ r) :
    {ω : ℕ → V | ω r = j} =
      ⋃ k ∈ Finset.Icc 1 r, (firstPassageEvent j k ∩ {ω : ℕ → V | ω r = j}) := by
  classical
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Icc, mem_inter_iff]
  constructor
  · intro hω
    have hex : ∃ k : ℕ, 1 ≤ k ∧ ω k = j := ⟨r, hr, hω⟩
    let k := Nat.find hex
    have hk : 1 ≤ k ∧ ω k = j := Nat.find_spec hex
    have hkr : k ≤ r := Nat.find_min' hex ⟨hr, hω⟩
    refine ⟨k, ⟨hk.1, hkr⟩, ?_, hω⟩
    rw [firstPassageEvent_of_pos j (Nat.lt_of_lt_of_le Nat.zero_lt_one hk.1)]
    refine ⟨hk.2, fun m hm1 hmk hm_eq ↦ Nat.find_min hex hmk ⟨hm1, hm_eq⟩⟩
  · rintro ⟨_, _, _, hω⟩; exact hω

/-- Strong-Markov factorization at deterministic time `k ≤ r` on the first-passage event
`firstPassageEvent j k`. -/
private lemma pathLaw_inter_firstPassageEvent {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i j : V) {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    Kernel.pathLaw P i (firstPassageEvent j k ∩ {ω : ℕ → V | ω r = j}) =
      Kernel.pathLaw P i (firstPassageEvent j k) *
        ((Kernel.transitionKernelOfMatrix P) ^ (r - k)) j {j} := by
  let _ := Kernel.isMarkovKernel_transitionKernelOfMatrix hP
  let κ := Kernel.transitionKernelOfMatrix P
  let τ : (ℕ → V) → WithTop ℕ := fun _ ↦ (k : WithTop ℕ)
  have huntop : ((k : WithTop ℕ)).untopA = k := rfl
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ V)) τ :=
    isStoppingTime_const_piLE k
  have hA : MeasurableSet[hτ.measurableSpace] (firstPassageEvent j k) :=
    measurableSet_firstPassageEvent_const_stoppingTime j k
  have hy : ∀ ω ∈ firstPassageEvent j k ∩ {ω | τ ω ≠ ⊤},
      stoppedValue (fun n ω ↦ ω n) τ ω = j := by
    intro ω hω
    have h1 := hω.1
    rw [firstPassageEvent_of_pos j (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)] at h1
    simpa [τ, stoppedValue, huntop] using h1.1
  have hsm := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
    (ν := Measure.dirac i) (κ := κ) hτ hA hy
  have hB : MeasurableSet {η : ℕ → V | η (r - k) = j} :=
    (measurableSet_singleton j).preimage (measurable_pi_apply (r - k))
  have hθ : Measurable (stoppedValue (fun n ↦ (shift V)^[n]) τ) := by
    have : stoppedValue (fun n ↦ (shift V)^[n]) τ = (shift V)^[k] := by
      ext ω m; simp [τ, stoppedValue, huntop]
    rw [this]; exact measurable_shift_iterate k
  have heval := congrArg (fun m ↦ m {η : ℕ → V | η (r - k) = j}) hsm
  rw [Measure.map_apply hθ hB, Measure.restrict_apply (hθ hB),
    smul_apply, smul_eq_mul] at heval
  have hτ_univ : {ω : ℕ → V | τ ω ≠ ⊤} = Set.univ := Set.ext fun _ ↦ by simp [τ]
  have hpre : stoppedValue (fun n ↦ (shift V)^[n]) τ ⁻¹' {η : ℕ → V | η (r - k) = j} =
      {ω : ℕ → V | ω r = j} := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, τ, stoppedValue, huntop, shift_iterate_apply]
    rw [Nat.sub_add_cancel hkr]
  rw [hτ_univ, Set.inter_univ, hpre, Set.inter_comm] at heval
  rw [Kernel.pathLaw_eq_markovChainLaw hP i, heval,
    Measure.markovChainLaw_setOf_apply_eq_comp,
    Measure.dirac_bind (κ ^ (r - k)).measurable]

/-- **First-passage renewal equation**: for any countable stochastic matrix `P` and `r ≥ 1`,
`P^r_{i,j} = ∑_{k=1}^r f^k_{i,j} P^{r-k}_{j,j}`. -/
theorem matrixPow_eq_sum_firstPassageProb {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    {r : ℕ} (hr : 1 ≤ r) (i j : V) :
    Kernel.matrixPow P r i j =
      ∑ k ∈ Finset.Icc 1 r, firstPassageProb P k i j * Kernel.matrixPow P (r - k) j j := by
  have : IsProbabilityMeasure (Kernel.pathLaw P i) := Kernel.isProbabilityMeasure_pathLaw hP i
  have hdisj : (Finset.Icc 1 r : Set ℕ).PairwiseDisjoint
      (fun k ↦ firstPassageEvent j k ∩ {ω : ℕ → V | ω r = j}) := fun a _ b _ hab ↦
    ((pairwise_disjoint_firstPassageEvent j hab).mono Set.inter_subset_left Set.inter_subset_left)
  have hmeas : ∀ k ∈ Finset.Icc 1 r,
      MeasurableSet (firstPassageEvent j k ∩ {ω : ℕ → V | ω r = j}) := fun k _ ↦
    (measurableSet_firstPassageEvent j k).inter
      ((measurableSet_singleton j).preimage (measurable_pi_apply r))
  have henn : ((Kernel.transitionKernelOfMatrix P) ^ r) i {j} =
      ∑ k ∈ Finset.Icc 1 r, Kernel.pathLaw P i (firstPassageEvent j k) *
        ((Kernel.transitionKernelOfMatrix P) ^ (r - k)) j {j} := by
    rw [← Kernel.pathLaw_apply_coord hP r i j, setOf_eval_eq_biUnion_firstPassageEvent j hr,
      measure_biUnion_finset hdisj hmeas]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact pathLaw_inter_firstPassageEvent hP i j (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  rw [Kernel.matrixPow_def, henn, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.toReal_mul, firstPassageProb_def, Measure.real_def, Kernel.matrixPow_def]
  · intro k _
    let _ := Kernel.isMarkovKernel_transitionKernelOfMatrix hP
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

/-- Absolute summability of the transition-probability generating series for `|s| < 1`. -/
theorem summable_norm_matrixPow_mul_pow {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i j : V) {s : ℝ} (hs : |s| < 1) :
    Summable (fun r : ℕ ↦ ‖Kernel.matrixPow P r i j * s ^ r‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (summable_geometric_of_lt_one (abs_nonneg s) hs)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Kernel.matrixPow_nonneg P r i j)]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg s) r) (Kernel.matrixPow_le_one hP r i j)

/-- Summability of the transition-probability generating series for `|s| < 1`. -/
theorem summable_matrixPow_mul_pow {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i j : V) {s : ℝ} (hs : |s| < 1) :
    Summable (fun r : ℕ ↦ Kernel.matrixPow P r i j * s ^ r) :=
  (summable_norm_matrixPow_mul_pow hP i j hs).of_norm

/-- Absolute summability of the first-passage generating series for `|s| < 1`. -/
theorem summable_norm_firstPassageProb_mul_pow {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i j : V) {s : ℝ} (hs : |s| < 1) :
    Summable (fun r : ℕ ↦ ‖firstPassageProb P r i j * s ^ r‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
    (summable_geometric_of_lt_one (abs_nonneg s) hs)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (firstPassageProb_nonneg P r i j)]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg s) r) (firstPassageProb_le_one hP r i j)

/-- Summability of the first-passage generating series for `|s| < 1`. -/
theorem summable_firstPassageProb_mul_pow {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i j : V) {s : ℝ} (hs : |s| < 1) :
    Summable (fun r : ℕ ↦ firstPassageProb P r i j * s ^ r) :=
  (summable_norm_firstPassageProb_mul_pow hP i j hs).of_norm

/-- For `s ∈ [0, 1)`, the diagonal generating function satisfies `1 ≤ P_{i,i}(s)`. -/
theorem one_le_transGenFun_self {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i : V) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 ≤ transGenFun P i i s := by
  have hs : |s| < 1 := by rwa [abs_of_nonneg hs0]
  rw [transGenFun_def]
  have h0 : (1 : ℝ) = Kernel.matrixPow P 0 i i * s ^ 0 := by simp
  rw [h0]
  exact Summable.le_tsum (summable_matrixPow_mul_pow hP i i hs) 0 fun r _ ↦
    mul_nonneg (Kernel.matrixPow_nonneg P r i i) (pow_nonneg hs0 r)

/-- For `s ∈ [0, 1)`, `P_{i,i}(s) > 0`. -/
theorem transGenFun_self_pos {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i : V) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < transGenFun P i i s :=
  lt_of_lt_of_le zero_lt_one (one_le_transGenFun_self hP i hs0 hs1)

/-- For `s ∈ [0, 1)`, `P_{i,i}(s) ≠ 0`. -/
theorem transGenFun_self_ne_zero {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i : V) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    transGenFun P i i s ≠ 0 :=
  ne_of_gt (transGenFun_self_pos hP i hs0 hs1)

/-- Unified generating-function renewal identity: for `|s| < 1`,
`P_{i,j}(s) = δ_{i,j} + F_{i,j}(s) P_{j,j}(s)`. -/
theorem transGenFun_eq_ite_add_mul {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i j : V) [Decidable (i = j)] {s : ℝ} (hs : |s| < 1) :
    transGenFun P i j s =
      (if i = j then 1 else 0) + firstPassageGenFun P i j s * transGenFun P j j s := by
  have hprod : firstPassageGenFun P i j s * transGenFun P j j s =
      ∑' r : ℕ, ∑ k ∈ Finset.range (r + 1),
        (firstPassageProb P k i j * s ^ k) * (Kernel.matrixPow P (r - k) j j * s ^ (r - k)) := by
    rw [firstPassageGenFun_def, transGenFun_def]
    exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (summable_norm_firstPassageProb_mul_pow hP i j hs)
      (summable_norm_matrixPow_mul_pow hP j j hs)
  have hterm : ∀ r : ℕ, (∑ k ∈ Finset.range (r + 1),
      (firstPassageProb P k i j * s ^ k) * (Kernel.matrixPow P (r - k) j j * s ^ (r - k))) =
      if r = 0 then 0 else Kernel.matrixPow P r i j * s ^ r := by
    intro r
    rcases r with _ | r
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hsplit : ∑ k ∈ Finset.range (r + 2),
          (firstPassageProb P k i j * s ^ k) *
            (Kernel.matrixPow P (r + 1 - k) j j * s ^ (r + 1 - k)) =
          ∑ k ∈ Finset.Icc 1 (r + 1),
            (firstPassageProb P k i j * Kernel.matrixPow P (r + 1 - k) j j) * s ^ (r + 1) := by
        rw [Finset.sum_range_succ']
        simp only [firstPassageProb_zero, zero_mul, add_zero]
        rw [show Finset.Icc 1 (r + 1) = (Finset.range (r + 1)).map
            ⟨Nat.succ, Nat.succ_injective⟩ by
          ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩,
            fun ⟨m, hm, hmk⟩ ↦ ⟨by omega, by omega⟩⟩, Finset.sum_map]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm' : m + 1 ≤ r + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hm)
        calc (firstPassageProb P (m + 1) i j * s ^ (m + 1)) *
              (Kernel.matrixPow P (r + 1 - (m + 1)) j j * s ^ (r + 1 - (m + 1)))
            = (firstPassageProb P (m + 1) i j * Kernel.matrixPow P (r + 1 - (m + 1)) j j) *
                (s ^ (m + 1) * s ^ (r + 1 - (m + 1))) := by ring
          _ = (firstPassageProb P (m + 1) i j * Kernel.matrixPow P (r + 1 - (m + 1)) j j) *
                s ^ (r + 1) := by rw [← pow_add, Nat.add_sub_of_le hm']
      rw [hsplit, ← Finset.sum_mul, ← matrixPow_eq_sum_firstPassageProb hP (Nat.succ_pos r) i j]
  rw [hprod, tsum_congr hterm, transGenFun_def,
    (summable_matrixPow_mul_pow hP i j hs).tsum_eq_zero_add]
  have htail : (∑' r : ℕ, if r = 0 then (0 : ℝ) else Kernel.matrixPow P r i j * s ^ r) =
      ∑' r : ℕ, Kernel.matrixPow P (r + 1) i j * s ^ (r + 1) := by
    have hsum_ite : Summable (fun r : ℕ ↦
        if r = 0 then (0 : ℝ) else Kernel.matrixPow P r i j * s ^ r) :=
      (summable_nat_add_iff 1).mp (by
        simpa using (summable_nat_add_iff 1).mpr (summable_matrixPow_mul_pow hP i j hs))
    rw [hsum_ite.tsum_eq_zero_add]
    simp
  rw [htail, pow_zero, mul_one, Kernel.matrixPow_zero_eq_ite]

/-- Off-diagonal generating-function renewal identity: for `i ≠ j` and `|s| < 1`,
`P_{i,j}(s) = F_{i,j}(s) P_{j,j}(s)`. -/
theorem transGenFun_eq_firstPassageGenFun_mul_of_ne {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) {i j : V} (hij : i ≠ j) {s : ℝ} (hs : |s| < 1) :
    transGenFun P i j s = firstPassageGenFun P i j s * transGenFun P j j s := by
  classical
  simpa [hij] using transGenFun_eq_ite_add_mul hP i j hs

/-- Off-diagonal ratio formula: for `i ≠ j`, `|s| < 1`, and `P_{j,j}(s) ≠ 0`,
`F_{i,j}(s) = P_{i,j}(s) / P_{j,j}(s)`. -/
theorem firstPassageGenFun_eq_div_of_ne {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    {i j : V} (hij : i ≠ j) {s : ℝ} (hs : |s| < 1) (hPjj : transGenFun P j j s ≠ 0) :
    firstPassageGenFun P i j s = transGenFun P i j s / transGenFun P j j s := by
  rw [transGenFun_eq_firstPassageGenFun_mul_of_ne hP hij hs, mul_div_cancel_right₀ _ hPjj]

/-- Diagonal generating-function renewal identity: for `|s| < 1`,
`P_{i,i}(s) = 1 + F_{i,i}(s) P_{i,i}(s)`. -/
theorem transGenFun_self_eq_one_add_mul {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i : V) {s : ℝ} (hs : |s| < 1) :
    transGenFun P i i s = 1 + firstPassageGenFun P i i s * transGenFun P i i s := by
  classical
  simpa using transGenFun_eq_ite_add_mul hP i i hs

/-- Diagonal identity `F_{i,i}(s) = 1 - 1 / P_{i,i}(s)` whenever `|s| < 1` and
`P_{i,i}(s) ≠ 0` (in particular for all `s ∈ [0, 1)`). -/
theorem firstPassageGenFun_self_eq_one_sub_inv {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i : V) {s : ℝ} (hs : |s| < 1) (hPii : transGenFun P i i s ≠ 0) :
    firstPassageGenFun P i i s = 1 - 1 / transGenFun P i i s := by
  have h := transGenFun_self_eq_one_add_mul hP i hs
  field_simp [hPii]
  linarith

/-- For `s ∈ [0, 1)`, `F_{i,i}(s) < 1` and `P_{i,i}(s) = (1 - F_{i,i}(s))⁻¹`. -/
theorem transGenFun_self_eq_inv_one_sub {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i : V) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < 1 - firstPassageGenFun P i i s ∧
      transGenFun P i i s = (1 - firstPassageGenFun P i i s)⁻¹ := by
  have hs : |s| < 1 := by rwa [abs_of_nonneg hs0]
  have hpos : 0 < transGenFun P i i s := transGenFun_self_pos hP i hs0 hs1
  have hF := firstPassageGenFun_self_eq_one_sub_inv hP i hs (ne_of_gt hpos)
  have hsub : 1 - firstPassageGenFun P i i s = (transGenFun P i i s)⁻¹ := by
    rw [hF]; simp [one_div]
  refine ⟨by rw [hsub]; exact inv_pos.mpr hpos, ?_⟩
  rw [hsub, inv_inv]

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Decomposition of the positive-time hitting event into disjoint first-passage events. -/
private lemma setOf_hittingAfter_one_ne_top_eq_iUnion (j : V) :
    {ω : ℕ → V | hittingAfter (fun n ω ↦ ω n) {j} 1 ω ≠ ⊤} =
      ⋃ r : ℕ, firstPassageEvent j r := by
  classical
  ext ω
  simp only [mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff, mem_singleton_iff,
    not_forall, not_not, mem_iUnion]
  constructor
  · intro hex
    let r := Nat.find hex
    rcases Nat.find_spec hex with ⟨hr1, hr2⟩
    refine ⟨r, ?_⟩
    rw [firstPassageEvent_of_pos j (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)]
    exact ⟨hr2, fun k hk1 hkr hkj ↦ Nat.find_min hex hkr ⟨hk1, hkj⟩⟩
  · rintro ⟨r, hr⟩
    by_cases hr0 : r = 0
    · subst hr0; simp at hr
    · rw [firstPassageEvent_of_pos j (Nat.pos_of_ne_zero hr0)] at hr
      exact ⟨r, Nat.pos_of_ne_zero hr0, hr.1⟩

/-- The first-passage probabilities `r ↦ f^r_{i,j}` are summable over `r : ℕ`. -/
theorem summable_firstPassageProb {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P) (i j : V) :
    Summable (fun r : ℕ ↦ firstPassageProb P r i j) := by
  have : IsProbabilityMeasure (Kernel.pathLaw P i) := Kernel.isProbabilityMeasure_pathLaw hP i
  have hsum_enn : ∑' r : ℕ, Kernel.pathLaw P i (firstPassageEvent j r) ≠ ⊤ := by
    rw [← measure_iUnion (pairwise_disjoint_firstPassageEvent j)
      (measurableSet_firstPassageEvent j)]
    exact measure_ne_top _ _
  exact ENNReal.summable_toReal hsum_enn

/-- The total first-passage probability `∑' r, f^r_{i,j}` equals the positive-time hitting
probability `Pr_i(hittingAfter {j} 1 ≠ ⊤)`. -/
theorem tsum_firstPassageProb_eq_returnProb {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    (i j : V) :
    ∑' r : ℕ, firstPassageProb P r i j =
      (Kernel.pathLaw P i).real {ω : ℕ → V | hittingAfter (fun n ω ↦ ω n) {j} 1 ω ≠ ⊤} := by
  have : IsProbabilityMeasure (Kernel.pathLaw P i) := Kernel.isProbabilityMeasure_pathLaw hP i
  rw [setOf_hittingAfter_one_ne_top_eq_iUnion j, Measure.real_def,
    measure_iUnion (pairwise_disjoint_firstPassageEvent j) (measurableSet_firstPassageEvent j),
    ENNReal.tsum_toReal_eq (fun r ↦ measure_ne_top _ _)]
  rfl

/-- Abel radial limit for the first-passage generating function as `s → 1⁻`. -/
theorem tendsto_firstPassageGenFun_nhdsWithin_one {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) (i j : V) :
    Tendsto (firstPassageGenFun P i j) (𝓝[<] (1 : ℝ)) (𝓝 (∑' r : ℕ, firstPassageProb P r i j)) := by
  have hfun : firstPassageGenFun P i j = fun s ↦ ∑' r : ℕ, firstPassageProb P r i j * s ^ r :=
    funext fun s ↦ firstPassageGenFun_def P i j s
  rw [hfun]
  exact Real.tendsto_tsum_powerSeries_nhdsWithin_lt
    (summable_firstPassageProb hP i j).hasSum.tendsto_sum_nat

/-- A state `i` is recurrent iff its total return probability `∑' r, f^r_{i,i}` equals `1`. -/
theorem isRecurrent_iff_tsum_firstPassageProb_eq_one {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)]
    (i : V) :
    (Kernel.transitionKernelOfMatrix P).IsRecurrent i ↔ ∑' r : ℕ, firstPassageProb P r i i = 1 := by
  have : IsProbabilityMeasure (Kernel.pathLaw P i) := Kernel.isProbabilityMeasure_pathLaw hP i
  rw [Kernel.isRecurrent_iff, ← Kernel.pathLaw_eq_markovChainLaw hP i,
    tsum_firstPassageProb_eq_returnProb hP i i, Measure.real_def]
  constructor
  · intro h; rw [h]; simp
  · intro h
    have hne : Kernel.pathLaw P i {ω | hittingAfter (fun n ω ↦ ω n) {i} 1 ω ≠ ⊤} ≠ ⊤ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne, h, ENNReal.ofReal_one]

/-- Generating-function characterization of recurrence: state `i` is recurrent iff
`lim_{s → 1⁻} F_{i,i}(s) = 1`. -/
theorem isRecurrent_iff_tendsto_firstPassageGenFun_one {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)]
    (i : V) :
    (Kernel.transitionKernelOfMatrix P).IsRecurrent i ↔
      Tendsto (firstPassageGenFun P i i) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  rw [isRecurrent_iff_tsum_firstPassageProb_eq_one hP i]
  have hlim := tendsto_firstPassageGenFun_nhdsWithin_one hP i i
  exact ⟨fun h ↦ h ▸ hlim, fun h ↦ tendsto_nhds_unique hlim h⟩

/-- Remark on divergence of the diagonal transition generating function: state `i` is recurrent
iff `lim_{s → 1⁻} P_{i,i}(s) = +∞`. -/
theorem isRecurrent_iff_tendsto_transGenFun_atTop {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)]
    (i : V) :
    (Kernel.transitionKernelOfMatrix P).IsRecurrent i ↔
      Tendsto (transGenFun P i i) (𝓝[<] (1 : ℝ)) atTop := by
  rw [isRecurrent_iff_tendsto_firstPassageGenFun_one hP i]
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  constructor
  · intro hF
    have hsub_nhds : Tendsto (fun s ↦ 1 - firstPassageGenFun P i i s) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hF
    have hsub_pos : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < 1 - firstPassageGenFun P i i s := by
      filter_upwards [hIoo] with s hs
      exact (transGenFun_self_eq_inv_one_sub hP i (le_of_lt hs.1) hs.2).1
    have hinv : Tendsto (fun s ↦ (1 - firstPassageGenFun P i i s)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_nhds hsub_pos)
    refine hinv.congr' ?_
    filter_upwards [hIoo] with s hs
    exact (transGenFun_self_eq_inv_one_sub hP i (le_of_lt hs.1) hs.2).2.symm
  · intro hP_top
    have hinv : Tendsto (fun s ↦ 1 - 1 / transGenFun P i i s) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have h0 : Tendsto (fun s ↦ 1 / transGenFun P i i s) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hcomp : Tendsto (fun s ↦ (transGenFun P i i s)⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hP_top
        simpa only [one_div] using hcomp
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine hinv.congr' ?_
    filter_upwards [hIoo] with s hs
    have habs : |s| < 1 := by rw [abs_of_nonneg (le_of_lt hs.1)]; exact hs.2
    exact (firstPassageGenFun_self_eq_one_sub_inv hP i habs
      (transGenFun_self_ne_zero hP i (le_of_lt hs.1) hs.2)).symm

/-- Transience characterization via the diagonal transition generating function. -/
theorem isTransient_iff_not_tendsto_transGenFun_atTop {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)]
    (i : V) :
    (Kernel.transitionKernelOfMatrix P).IsTransient i ↔
      ¬ Tendsto (transGenFun P i i) (𝓝[<] (1 : ℝ)) atTop := by
  rw [Kernel.isTransient_iff, isRecurrent_iff_tendsto_transGenFun_atTop hP i]

end RenewalAndGenFun

/-! ### 3. Class Properties, Stationary States, and Limit Theorems -/

section ClassAndLimit

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Class properties theorem**: states in the same communicating class are either all recurrent
or all transient, and have the same period. -/
theorem class_properties_of_communicates {P : V → V → ℝ}
    [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)] {i j : V}
    (hcomm : (Kernel.transitionKernelOfMatrix P).Communicates i j) :
    ((Kernel.transitionKernelOfMatrix P).IsRecurrent i ↔
        (Kernel.transitionKernelOfMatrix P).IsRecurrent j) ∧
      ((Kernel.transitionKernelOfMatrix P).IsTransient i ↔
        (Kernel.transitionKernelOfMatrix P).IsTransient j) ∧
      (Kernel.transitionKernelOfMatrix P).period i =
        (Kernel.transitionKernelOfMatrix P).period j := by
  refine ⟨hcomm.isRecurrent_iff, hcomm.isTransient_iff, ?_⟩
  rcases (Kernel.communicates_def i j).mp hcomm with ⟨hij, hji⟩
  rcases (Kernel.reaches_def i j).mp hij with ⟨a, ha⟩
  rcases (Kernel.reaches_def j i).mp hji with ⟨b, hb⟩
  exact Kernel.period_eq_period_of_pos ha hb

/-- **Irreducible steady-state theorem (countable state space)**: if an irreducible Markov chain
admits a stationary probability vector `π`, then `π` is unique, strictly positive, every state is
positive recurrent (hence recurrent), and `π i = (meanReturnTime i)⁻¹.toReal` (equivalently
`(meanReturnTime i).toReal = 1 / π i`). -/
theorem unique_stationary_and_recurrent_of_isIrreducible {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)]
    [Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix P)]
    {π : V → ℝ} (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : Summable π) (hπ_one : ∑' i, π i = 1)
    (hπ_stat : ∀ j, ∑' i, π i * P i j = π j) :
    (∀ π' : V → ℝ, (∀ i, 0 ≤ π' i) → Summable π' → ∑' i, π' i = 1 →
        (∀ j, ∑' i, π' i * P i j = π' j) → π' = π) ∧
      (∀ i, 0 < π i) ∧
      (∀ i, (Kernel.transitionKernelOfMatrix P).IsPositiveRecurrent i) ∧
      (∀ i, (Kernel.transitionKernelOfMatrix P).IsRecurrent i) ∧
      (∀ i, π i = ((Kernel.transitionKernelOfMatrix P).meanReturnTime i)⁻¹.toReal) ∧
      (∀ i, ((Kernel.transitionKernelOfMatrix P).meanReturnTime i).toReal = 1 / π i) := by
  have : IsProbabilityMeasure (stationaryMeasureOfVec π) :=
    isProbabilityMeasure_stationaryMeasureOfVec hπ_nn hπ_sum hπ_one
  have hinv : (Kernel.transitionKernelOfMatrix P).Invariant (stationaryMeasureOfVec π) :=
    (invariant_stationaryMeasureOfVec_iff hP hπ_nn hπ_sum).mpr hπ_stat
  have hpos : ∀ i, 0 < π i := fun i ↦ by
    have h := hinv.apply_singleton_pos_of_isIrreducible i
    rwa [stationaryMeasureOfVec_apply_singleton, ENNReal.ofReal_pos] at h
  have hpr : ∀ i, (Kernel.transitionKernelOfMatrix P).IsPositiveRecurrent i :=
    hinv.isPositiveRecurrent_of_isIrreducible
  have hrec : ∀ i, (Kernel.transitionKernelOfMatrix P).IsRecurrent i := fun i ↦
    (hpr i).isRecurrent
  have hpi_eq : ∀ i, π i = ((Kernel.transitionKernelOfMatrix P).meanReturnTime i)⁻¹.toReal := by
    intro i
    have h := hinv.apply_singleton_eq_inv_meanReturnTime i
    rw [stationaryMeasureOfVec_apply_singleton] at h
    have h' := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (hπ_nn i)] at h'
  have hmean : ∀ i, ((Kernel.transitionKernelOfMatrix P).meanReturnTime i).toReal = 1 / π i := by
    intro i
    have h := hinv.meanReturnTime_eq_inv_apply_singleton i
    rw [stationaryMeasureOfVec_apply_singleton] at h
    rw [h, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hπ_nn i), one_div]
  refine ⟨?_, hpos, hpr, hrec, hpi_eq, hmean⟩
  intro π' hπ'_nn hπ'_sum hπ'_one hπ'_stat
  have : IsProbabilityMeasure (stationaryMeasureOfVec π') :=
    isProbabilityMeasure_stationaryMeasureOfVec hπ'_nn hπ'_sum hπ'_one
  have hinv' : (Kernel.transitionKernelOfMatrix P).Invariant (stationaryMeasureOfVec π') :=
    (invariant_stationaryMeasureOfVec_iff hP hπ'_nn hπ'_sum).mpr hπ'_stat
  have hmeas_eq := hinv'.eq_of_isProbabilityMeasure hinv
  ext i
  have hi := congrArg (fun m ↦ (m {i}).toReal) hmeas_eq
  simpa [ENNReal.toReal_ofReal (hπ'_nn i), ENNReal.toReal_ofReal (hπ_nn i)] using hi

/-- **Existence and uniqueness of a stationary distribution for positive recurrent irreducible
countable chains**. -/
theorem existsUnique_stationary_of_isPositiveRecurrent {P : V → V → ℝ}
    (hP : Kernel.IsStochasticMatrix P) [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)]
    [Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix P)]
    {x : V} (hx : (Kernel.transitionKernelOfMatrix P).IsPositiveRecurrent x) :
    ∃! π : V → ℝ, (∀ i, 0 ≤ π i) ∧ Summable π ∧ ∑' i, π i = 1 ∧
      ∀ j, ∑' i, π i * P i j = π j := by
  have htfae := Kernel.tfae_isPositiveRecurrent_of_isIrreducible
    (Kernel.transitionKernelOfMatrix P)
  have h13 : (∃ π : Measure V, IsProbabilityMeasure π ∧
      (Kernel.transitionKernelOfMatrix P).Invariant π) ↔
      ∃ y : V, (Kernel.transitionKernelOfMatrix P).IsPositiveRecurrent y := htfae.out 1 3
  rcases h13.mpr ⟨x, hx⟩ with ⟨μ, hμ_prob, hμ_inv⟩
  let π : V → ℝ := fun i ↦ (μ {i}).toReal
  have ⟨hπ_nn, hπ_sum, hπ_one⟩ := toReal_singleton_prob_vec μ
  have hμ_eq : stationaryMeasureOfVec π = μ := stationaryMeasureOfVec_toReal_eq μ
  have hinv_π : (Kernel.transitionKernelOfMatrix P).Invariant (stationaryMeasureOfVec π) := by
    rwa [hμ_eq]
  have hπ_stat : ∀ j, ∑' i, π i * P i j = π j :=
    (invariant_stationaryMeasureOfVec_iff hP hπ_nn hπ_sum).mp hinv_π
  refine ⟨π, ⟨hπ_nn, hπ_sum, hπ_one, hπ_stat⟩, fun π' ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  exact (unique_stationary_and_recurrent_of_isIrreducible hP hπ_nn hπ_sum hπ_one hπ_stat).1
    π' h1 h2 h3 h4

/-- **Finite irreducible steady-state theorem**: a finite irreducible Markov chain on a nonempty
state space is positive recurrent and admits a unique stationary probability vector `π`. -/
theorem fin_existsUnique_stationary_of_isIrreducible {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    [IsMarkovKernel (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y))]
    [Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y))] :
    (∀ i : S, (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)).IsRecurrent i) ∧
      ∃! π : S → ℝ, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧
        ProbabilityTheory.IsStationaryMeasure P π := by
  have hrec : ∀ i : S, (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)).IsRecurrent i :=
    fun i ↦ Kernel.isRecurrent_of_finite i
  obtain ⟨x⟩ := ‹Nonempty S›
  have hpr : (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)).IsPositiveRecurrent x :=
    Kernel.isPositiveRecurrent_of_finite _ x
  rcases existsUnique_stationary_of_isPositiveRecurrent
    (isStochasticMatrix_to_kernel hP) hpr with ⟨π, ⟨hπ_nn, _, hπ_tsum, hπ_stat⟩, huniq⟩
  have hπ_sum : ∑ i, π i = 1 := (tsum_fintype π).symm.trans hπ_tsum
  have hπ_stat' : ProbabilityTheory.IsStationaryMeasure P π :=
    (invariant_stationaryMeasureOfVec_iff_fin hP hπ_nn).mp
      ((invariant_stationaryMeasureOfVec_iff (isStochasticMatrix_to_kernel hP) hπ_nn
        (hasSum_fintype π).summable).mpr hπ_stat)
  refine ⟨hrec, π, ⟨hπ_nn, hπ_sum, hπ_stat'⟩, fun π' ⟨h1, h2, h3⟩ ↦ ?_⟩
  exact huniq π' ⟨h1, (hasSum_fintype π').summable, (tsum_fintype π').trans h2,
    (invariant_stationaryMeasureOfVec_iff (isStochasticMatrix_to_kernel hP) h1
      (hasSum_fintype π').summable).mp
      ((invariant_stationaryMeasureOfVec_iff_fin hP h1).mpr h3)⟩

/-- Reciprocal mean-return-time identity for a finite irreducible Markov chain with stationary
probability vector `π`. -/
theorem fin_stationary_eq_inv_meanReturnTime {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    [IsMarkovKernel (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y))]
    [Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y))]
    {π : S → ℝ} (hπ_nn : ∀ i, 0 ≤ π i) (hπ_one : ∑ i, π i = 1)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) :
    (∀ i, 0 < π i) ∧
      (∀ i, π i =
        ((Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)).meanReturnTime i)⁻¹.toReal) ∧
      (∀ i, ((Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)).meanReturnTime i).toReal =
        1 / π i) := by
  have hstat_tsum : ∀ j, ∑' i, π i * P i j = π j :=
    (invariant_stationaryMeasureOfVec_iff (isStochasticMatrix_to_kernel hP) hπ_nn
      (hasSum_fintype π).summable).mp
      ((invariant_stationaryMeasureOfVec_iff_fin hP hπ_nn).mpr hπ_stat)
  have h := unique_stationary_and_recurrent_of_isIrreducible
    (isStochasticMatrix_to_kernel hP) hπ_nn (hasSum_fintype π).summable
    ((tsum_fintype π).trans hπ_one) hstat_tsum
  exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Ergodic limit theorem (countable state space)**: for an irreducible, aperiodic stochastic
matrix `P` with stationary probability vector `π`, `P^r_{i,j} → π_j` as `r → ∞`. -/
theorem tendsto_matrixPow_of_ergodic {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)]
    [Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix P)]
    (hAp : (Kernel.transitionKernelOfMatrix P).IsAperiodic)
    {π : V → ℝ} (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : Summable π) (hπ_one : ∑' i, π i = 1)
    (hπ_stat : ∀ j, ∑' i, π i * P i j = π j) (i j : V) :
    Tendsto (fun r : ℕ ↦ Kernel.matrixPow P r i j) atTop (𝓝 (π j)) := by
  have : IsProbabilityMeasure (stationaryMeasureOfVec π) :=
    isProbabilityMeasure_stationaryMeasureOfVec hπ_nn hπ_sum hπ_one
  have hinv : (Kernel.transitionKernelOfMatrix P).Invariant (stationaryMeasureOfVec π) :=
    (invariant_stationaryMeasureOfVec_iff hP hπ_nn hπ_sum).mpr hπ_stat
  have htv : Tendsto (fun r : ℕ ↦
      tvDist (((Kernel.transitionKernelOfMatrix P) ^ r : Kernel V V) ∘ₘ Measure.dirac i)
        (stationaryMeasureOfVec π)) atTop (𝓝 0) :=
    hinv.tendsto_tvDist_pow_comp hAp (Measure.dirac i)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  rcases Metric.tendsto_atTop.mp htv ε hε with ⟨N, hN⟩
  refine ⟨N, fun r hr ↦ ?_⟩
  have hbound := MeasureTheory.abs_measureReal_sub_le_tvDist
    (μ := ((Kernel.transitionKernelOfMatrix P) ^ r : Kernel V V) ∘ₘ Measure.dirac i)
    (ν := stationaryMeasureOfVec π) (measurableSet_singleton j)
  have hcomp : (((Kernel.transitionKernelOfMatrix P) ^ r : Kernel V V) ∘ₘ Measure.dirac i).real
      {j} = Kernel.matrixPow P r i j := by
    rw [Measure.real_def, Measure.dirac_bind ((Kernel.transitionKernelOfMatrix P) ^ r).measurable,
      Kernel.matrixPow_def]
  have hpi : (stationaryMeasureOfVec π).real {j} = π j := by
    rw [Measure.real_def, stationaryMeasureOfVec_apply_singleton, ENNReal.toReal_ofReal (hπ_nn j)]
  rw [hcomp, hpi] at hbound
  have htv_lt : tvDist (((Kernel.transitionKernelOfMatrix P) ^ r : Kernel V V) ∘ₘ Measure.dirac i)
      (stationaryMeasureOfVec π) < ε := by
    have hdist := hN r hr
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hdist
  exact lt_of_le_of_lt (by rwa [Real.dist_eq]) htv_lt

/-- **Ergodic limit theorem (finite state space)**: for a finite irreducible aperiodic stochastic
matrix `P` with stationary probability vector `π`, `(P ^ r) i j → π j` as `r → ∞`. -/
theorem tendsto_pow_of_ergodic {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    [IsMarkovKernel (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y))]
    [Kernel.IsIrreducible Measure.count (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y))]
    (hAp : (Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)).IsAperiodic)
    {π : S → ℝ} (hπ_nn : ∀ i, 0 ≤ π i) (hπ_one : ∑ i, π i = 1)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) (i j : S) :
    Tendsto (fun r : ℕ ↦ (P ^ r) i j) atTop (𝓝 (π j)) := by
  have hstat_tsum : ∀ k, ∑' m, π m * P m k = π k :=
    (invariant_stationaryMeasureOfVec_iff (isStochasticMatrix_to_kernel hP) hπ_nn
      (hasSum_fintype π).summable).mp
      ((invariant_stationaryMeasureOfVec_iff_fin hP hπ_nn).mpr hπ_stat)
  simpa [matrixPow_eq_pow hP] using
    tendsto_matrixPow_of_ergodic (isStochasticMatrix_to_kernel hP) hAp hπ_nn
      (hasSum_fintype π).summable ((tsum_fintype π).trans hπ_one) hstat_tsum i j

/-- **Convergence of arbitrary initial distributions (countable state space)**: if `P^r_{i,j} → π_j`
for every `i`, then for any initial probability vector `π₀`, `∑' i, π₀ i * P^r_{i,j} → π_j`. -/
theorem tendsto_tsum_mul_matrixPow_of_tendsto {P : V → V → ℝ} (hP : Kernel.IsStochasticMatrix P)
    {π₀ π : V → ℝ} (hπ₀_nn : ∀ i, 0 ≤ π₀ i) (hπ₀_sum : Summable π₀) (hπ₀_one : ∑' i, π₀ i = 1)
    {j : V} (hlim : ∀ i, Tendsto (fun r : ℕ ↦ Kernel.matrixPow P r i j) atTop (𝓝 (π j))) :
    Tendsto (fun r : ℕ ↦ ∑' i : V, π₀ i * Kernel.matrixPow P r i j) atTop (𝓝 (π j)) := by
  have hdom : Tendsto (fun r : ℕ ↦ ∑' i : V, π₀ i * Kernel.matrixPow P r i j) atTop
      (𝓝 (∑' i : V, π₀ i * π j)) := by
    refine tendsto_tsum_of_dominated_convergence hπ₀_sum
      (fun i ↦ (tendsto_const_nhds (x := π₀ i)).mul (hlim i))
      (Filter.Eventually.of_forall fun r i ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ₀_nn i),
      abs_of_nonneg (Kernel.matrixPow_nonneg P r i j)]
    exact mul_le_of_le_one_right (hπ₀_nn i) (Kernel.matrixPow_le_one hP r i j)
  rwa [tsum_mul_right, hπ₀_one, one_mul] at hdom

/-- **Convergence of arbitrary initial distributions (finite state space)**: if `(P^r)_{i,j} → π_j`
for every `i`, then `(π₀ ᵥ* P^r) j → π_j` for every probability vector `π₀`. -/
theorem tendsto_vecMul_pow_of_tendsto {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π₀ π : S → ℝ} (hπ₀_one : ∑ i, π₀ i = 1) {j : S}
    (hlim : ∀ i, Tendsto (fun r : ℕ ↦ (P ^ r) i j) atTop (𝓝 (π j))) :
    Tendsto (fun r : ℕ ↦ (π₀ ᵥ* P ^ r) j) atTop (𝓝 (π j)) := by
  have hsum : ∀ s : Finset S, Tendsto (fun r : ℕ ↦ ∑ i ∈ s, π₀ i * (P ^ r) i j) atTop
      (𝓝 (∑ i ∈ s, π₀ i * π j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((tendsto_const_nhds (x := π₀ a)).mul (hlim a)).add ih
  have huniv := hsum Finset.univ
  rw [← Finset.sum_mul, hπ₀_one, one_mul] at huniv
  simpa [Matrix.vecMul, dotProduct] using huniv

end ClassAndLimit

/-! ### 4. Cesàro and Occupation-Time Bridge -/

section CesaroOccupation

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Cesàro–occupation limit identity**: if `P^k_{x,x} → c` as `k → ∞`, then the reciprocal
mean return time `(meanReturnTime x)⁻¹.toReal` equals `c`. -/
theorem meanReturnTime_inv_toReal_eq_of_tendsto_matrixPow_self {P : V → V → ℝ}
    [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)]
    {x : V} {c : ℝ} (hlim : Tendsto (fun k : ℕ ↦ Kernel.matrixPow P k x x) atTop (𝓝 c)) :
    ((Kernel.transitionKernelOfMatrix P).meanReturnTime x)⁻¹.toReal = c := by
  let κ := Kernel.transitionKernelOfMatrix P
  have hshift : Tendsto (fun k : ℕ ↦ Kernel.matrixPow P (k + 1) x x) atTop (𝓝 c) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hcesaro : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Kernel.matrixPow P (k + 1) x x) atTop (𝓝 c) :=
    hshift.cesaro
  have hid : HasLaw (id : (ℕ → V) → ℕ → V) (markovChainLaw (Measure.dirac x) κ)
      (markovChainLaw (Measure.dirac x) κ) := HasLaw.id
  have hocc := hid.tendsto_integral_visitCount_div_markovChainLaw_dirac
  dsimp only [id] at hocc
  have hEq : (fun n : ℕ ↦ ∫ ω, (TauCeti.visitCount (fun k ↦ ω (k + 1)) x n : ℝ) / (n : ℝ)
      ∂markovChainLaw (Measure.dirac x) κ) =
      fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Kernel.matrixPow P (k + 1) x x := by
    ext n
    rw [integral_div, Kernel.integral_visitCount_succ_markovChainLaw_dirac, div_eq_inv_mul]
    rfl
  rw [hEq] at hocc
  exact tendsto_nhds_unique hocc hcesaro

/-- **Positive recurrence from positive diagonal limit**: if `P^k_{x,x} → c` with `0 < c`, then
state `x` is positive recurrent (with `(meanReturnTime x)⁻¹.toReal = c`). -/
theorem isPositiveRecurrent_of_tendsto_matrixPow_self_pos {P : V → V → ℝ}
    [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)]
    {x : V} {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun k : ℕ ↦ Kernel.matrixPow P k x x) atTop (𝓝 c)) :
    (Kernel.transitionKernelOfMatrix P).IsPositiveRecurrent x := by
  have heq := meanReturnTime_inv_toReal_eq_of_tendsto_matrixPow_self hlim
  rw [Kernel.isPositiveRecurrent_iff_ne_top]
  intro htop
  rw [htop, ENNReal.inv_top, ENNReal.toReal_zero] at heq
  linarith

end CesaroOccupation

/-! ### 5. Time Reversal and Products of Stochastic Matrices -/

section TimeReversalAndProducts

variable {S : Type*}

/-- The time-reversed transition matrix `Q_{i,j} = (π_j / π_i) P_{j,i}`. -/
noncomputable def timeReversedMatrix (P : Matrix S S ℝ) (π : S → ℝ) : Matrix S S ℝ :=
  fun i j ↦ (π j / π i) * P j i

/-- Unapplied definitional unfolding of `timeReversedMatrix`. -/
theorem timeReversedMatrix_def (P : Matrix S S ℝ) (π : S → ℝ) :
    timeReversedMatrix P π = fun i j ↦ (π j / π i) * P j i := by rfl

/-- Entrywise evaluation of `timeReversedMatrix`. -/
@[simp] theorem timeReversedMatrix_apply (P : Matrix S S ℝ) (π : S → ℝ) (i j : S) :
    timeReversedMatrix P π i j = (π j / π i) * P j i := by rfl

/-- Detailed balance between `P` and its time-reversal `Q = timeReversedMatrix P π`. -/
theorem timeReversedMatrix_detailed_balance (P : Matrix S S ℝ) {π : S → ℝ}
    (hπ : ∀ i, π i ≠ 0) (i j : S) :
    π i * timeReversedMatrix P π i j = π j * P j i := by
  rw [timeReversedMatrix_apply]
  field_simp [hπ i]

/-- For a finite stochastic matrix `P` and a strictly positive stationary vector `π`, the
time-reversed matrix `Q_{i,j} = (π_j / π_i) P_{j,i}` is stochastic. -/
theorem isStochasticMatrix_timeReversedMatrix [Fintype S] {P : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) {π : S → ℝ} (hπ_pos : ∀ i, 0 < π i)
    (hπ_stat : ProbabilityTheory.IsStationaryMeasure P π) :
    ProbabilityTheory.IsStochasticMatrix (timeReversedMatrix P π) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun i j ↦ mul_nonneg (div_nonneg (le_of_lt (hπ_pos j)) (le_of_lt (hπ_pos i)))
      (hP.nonneg j i), fun i ↦ ?_⟩
  have hbal : ∑ j : S, π j * P j i = π i := by
    have h := congrFun ((ProbabilityTheory.isStationaryMeasure_iff P π).mp hπ_stat) i
    simpa [Matrix.vecMul, dotProduct] using h
  calc ∑ j : S, timeReversedMatrix P π i j
      = ∑ j : S, (π j * P j i) / π i := Finset.sum_congr rfl fun j _ ↦ by
          rw [timeReversedMatrix_apply, div_mul_eq_mul_div]
    _ = (∑ j : S, π j * P j i) / π i := (Finset.sum_div _ _ _).symm
    _ = π i / π i := by rw [hbal]
    _ = 1 := div_self (ne_of_gt (hπ_pos i))

/-- The transition kernel of `timeReversedMatrix P π` agrees with `Kernel.timeReversed` on
`stationaryMeasureOfVec π`. -/
theorem transitionKernelOfMatrix_timeReversedMatrix [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : Matrix S S ℝ) {π : S → ℝ} (hπ_pos : ∀ i, 0 < π i) :
    Kernel.transitionKernelOfMatrix (fun i j ↦ timeReversedMatrix P π i j) =
      (Kernel.transitionKernelOfMatrix (fun i j ↦ P i j)).timeReversed
        (stationaryMeasureOfVec π) := by
  ext i s hs
  have hsing : ∀ j : S,
      Kernel.transitionKernelOfMatrix (fun x y ↦ timeReversedMatrix P π x y) i {j} =
        ((Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)).timeReversed
          (stationaryMeasureOfVec π)) i {j} := by
    intro j
    have hpos_i : 0 < stationaryMeasureOfVec π {i} := by
      rw [stationaryMeasureOfVec_apply_singleton]; exact ENNReal.ofReal_pos.mpr (hπ_pos i)
    have hlt_i : stationaryMeasureOfVec π {i} < ∞ := by
      rw [stationaryMeasureOfVec_apply_singleton]; exact ENNReal.ofReal_lt_top
    rw [Kernel.transitionKernelOfMatrix_apply_singleton,
      Kernel.timeReversed_apply_singleton_of_pos_of_lt_top _ _ hpos_i hlt_i,
      stationaryMeasureOfVec_apply_singleton, stationaryMeasureOfVec_apply_singleton,
      Kernel.transitionKernelOfMatrix_apply_singleton, timeReversedMatrix_apply,
      ENNReal.ofReal_mul (div_nonneg (le_of_lt (hπ_pos j)) (le_of_lt (hπ_pos i))),
      ENNReal.ofReal_div_of_pos (hπ_pos i), div_eq_mul_inv]
    ring
  have hmeq : Kernel.transitionKernelOfMatrix (fun x y ↦ timeReversedMatrix P π x y) i =
      ((Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)).timeReversed
        (stationaryMeasureOfVec π)) i := by
    rw [← Measure.sum_smul_dirac (Kernel.transitionKernelOfMatrix
          (fun x y ↦ timeReversedMatrix P π x y) i),
      ← Measure.sum_smul_dirac (((Kernel.transitionKernelOfMatrix (fun x y ↦ P x y)).timeReversed
          (stationaryMeasureOfVec π)) i)]
    congr 1; ext j; rw [hsing j]
  rw [hmeq]

/-- Converse detailed balance criterion: if a stochastic matrix `Q` satisfies
`π i * Q i j = π j * P j i` for all `i, j`, then `π` is stationary for `P`. -/
theorem isStationaryMeasure_of_detailed_balance [Fintype S] {P Q : Matrix S S ℝ}
    (hQ : ProbabilityTheory.IsStochasticMatrix Q) {π : S → ℝ}
    (hdb : ∀ i j, π i * Q i j = π j * P j i) :
    ProbabilityTheory.IsStationaryMeasure P π := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  ext i
  rw [Matrix.vecMul, dotProduct]
  calc ∑ j : S, π j * P j i
      = ∑ j : S, π i * Q i j := Finset.sum_congr rfl fun j _ ↦ (hdb i j).symm
    _ = π i * ∑ j : S, Q i j := (Finset.mul_sum _ _ _).symm
    _ = π i * 1 := by rw [hQ.row_sum i]
    _ = π i := mul_one _

/-- For strictly positive `π`, reversibility of `P` with respect to `π` is equivalent to
`timeReversedMatrix P π = P`. -/
theorem isReversibleMeasure_iff_timeReversedMatrix_eq {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ_pos : ∀ i, 0 < π i) :
    ProbabilityTheory.IsReversibleMeasure P π ↔ timeReversedMatrix P π = P := by
  rw [ProbabilityTheory.isReversibleMeasure_iff]
  constructor
  · intro hrev
    ext i j
    rw [timeReversedMatrix_apply, div_mul_eq_mul_div, ← hrev i j,
      mul_div_cancel_left₀ _ (ne_of_gt (hπ_pos i))]
  · intro heq i j
    have hij := congrFun (congrFun heq i) j
    rw [timeReversedMatrix_apply] at hij
    calc π i * P i j = π i * ((π j / π i) * P j i) := by rw [← hij]
      _ = π j * P j i := by field_simp [ne_of_gt (hπ_pos i)]

/-- Remark on products of finite stochastic matrices: `P * Q` is stochastic. -/
theorem isStochasticMatrix_mul_fin [Fintype S] {P Q : Matrix S S ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P)
    (hQ : ProbabilityTheory.IsStochasticMatrix Q) :
    ProbabilityTheory.IsStochasticMatrix (P * Q) :=
  hP.mul hQ

/-- Two-step evolution identity `π ᵥ* (P * Q) = (π ᵥ* P) ᵥ* Q`. -/
theorem vecMul_mul_eq_two_step [Fintype S] (π : S → ℝ) (P Q : Matrix S S ℝ) :
    π ᵥ* (P * Q) = (π ᵥ* P) ᵥ* Q :=
  (Matrix.vecMul_vecMul π P Q).symm

end TimeReversalAndProducts

end Papers.arxiv_2601_10890
