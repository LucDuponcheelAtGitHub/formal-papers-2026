module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kashif Rashid, "A Robust Binary Nonlinear Solver for Multi-stage Decisions", arXiv:2609.10145,
   https://arxiv.org/abs/2609.10145 (staged source Multistage_framework_v2.tex). Original paper
   copyright (c) 2026 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
   penalty formulations, test-case properties, and algorithm semantics translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Stochastic Binary Nonlinear Solver Operators and Invariants

Formalization of the robust binary nonlinear stochastic solver (RSS) operators and invariants
from Kashif Rashid, *A Robust Binary Nonlinear Solver for Multi-stage Decisions*
(`Multistage_framework_v2.tex`, `arXiv:2609.10145`).

As explicitly stated in Section 3 (`Multistage_framework_v2.tex`, line 252), the stochastic solver
procedure is sample-dependent and carries no optimality guarantee; this module formalizes the
solver's deterministic structural invariants, Lebesgue sampling laws, probability-box bounds, and
monotone incumbent tracking. Note also that Section 5 (`Sample Set` and `Iteration Evaluation`)
parameterizes `Xd` as the `0`-bit (`false`) threshold probability while Section 3 prose refers to
`1`-bit probability (`0 ↔ 1` polarity convention).

## Main declarations

- **Solver parameters (`Set Paras`)**: `Papers.arxiv_2609_10145.RssParams`,
  `Papers.arxiv_2609_10145.RssParams.default`,
  `Papers.arxiv_2609_10145.HasAdmissibleRssParams`,
  `Papers.arxiv_2609_10145.hasAdmissibleRssParams_default`.
- **Sampling operator (`Sample Set`)**: `Papers.arxiv_2609_10145.effSampleProb`,
  `Papers.arxiv_2609_10145.sampleBit`, `Papers.arxiv_2609_10145.sampleSet`,
  `Papers.arxiv_2609_10145.effSampleProb_mem_Icc`,
  `Papers.arxiv_2609_10145.sampleSet_first_of_half_le`,
  `Papers.arxiv_2609_10145.sampleSet_uniform_first`,
  `Papers.arxiv_2609_10145.sampleSet_eq_true_of_zero`,
  `Papers.arxiv_2609_10145.sampleSet_eq_false_of_one`,
  `Papers.arxiv_2609_10145.volume_sampleBit_false`,
  `Papers.arxiv_2609_10145.volume_sampleBit_true`.
- **Distribution update (`Iteration Evaluation`)**: `Papers.arxiv_2609_10145.sampleMean`,
  `Papers.arxiv_2609_10145.sampleMean_nonneg`,
  `Papers.arxiv_2609_10145.sampleMean_le_one`,
  `Papers.arxiv_2609_10145.sampleMean_mem_Icc`,
  `Papers.arxiv_2609_10145.sampleMean_eq_zero_iff`,
  `Papers.arxiv_2609_10145.sampleMean_eq_one_iff`,
  `Papers.arxiv_2609_10145.relaxedTarget`,
  `Papers.arxiv_2609_10145.relaxedTarget_zero`,
  `Papers.arxiv_2609_10145.relaxedTarget_one`,
  `Papers.arxiv_2609_10145.relaxedTarget_of_ne`,
  `Papers.arxiv_2609_10145.relaxedTarget_mem_Icc`,
  `Papers.arxiv_2609_10145.relaxedTarget_mem_Ioo`,
  `Papers.arxiv_2609_10145.relaxedTarget_sampleMean_mem_Icc_alpha`,
  `Papers.arxiv_2609_10145.relaxedTarget_exceeds_one_sub_alpha_witness`,
  `Papers.arxiv_2609_10145.iterEval`, `Papers.arxiv_2609_10145.isUnitBoxVec_iterEval`,
  `Papers.arxiv_2609_10145.iterEval_mem_Ioo`,
  `Papers.arxiv_2609_10145.iterEval_sub_relaxedTarget`,
  `Papers.arxiv_2609_10145.iterEval_eq_self_iff`,
  `Papers.arxiv_2609_10145.iterEval_uniform_mem_Ioo`.
- **Population selection and incumbent tracking (`Evaluate Set`, `Evaluate Path`, `Run Cycle`)**:
  `Papers.arxiv_2609_10145.bestSampleIdx`,
  `Papers.arxiv_2609_10145.F_pop_bestSampleIdx_le`,
  `Papers.arxiv_2609_10145.bestSampleIdx_le_of_isMin`,
  `Papers.arxiv_2609_10145.evalSetBest`,
  `Papers.arxiv_2609_10145.F_evalSetBest_le`,
  `Papers.arxiv_2609_10145.evalSetBest_mem_range`,
  `Papers.arxiv_2609_10145.incumbentStep`,
  `Papers.arxiv_2609_10145.F_incumbentStep`,
  `Papers.arxiv_2609_10145.incumbentTrace`,
  `Papers.arxiv_2609_10145.F_incumbentTrace_antitone`,
  `Papers.arxiv_2609_10145.F_incumbentTrace_le_cand`,
  `Papers.arxiv_2609_10145.F_incumbentTrace_le_init`.
- **Full 4-level nested RSS solver (`Evaluate Path`, `Run Cycle`, `Run RSS`)**:
  `Papers.arxiv_2609_10145.incumbentFold`, `Papers.arxiv_2609_10145.incumbentFoldOpt`,
  `Papers.arxiv_2609_10145.EvalPathResult`, `Papers.arxiv_2609_10145.evalPathStep`,
  `Papers.arxiv_2609_10145.evalPath`, `Papers.arxiv_2609_10145.evalPath_xd_mem_Ioo`,
  `Papers.arxiv_2609_10145.F_evalPath_yBest_le_init`,
  `Papers.arxiv_2609_10145.F_evalPath_yBest_le_step`,
  `Papers.arxiv_2609_10145.RunCycleResult`, `Papers.arxiv_2609_10145.runCycleIter`,
  `Papers.arxiv_2609_10145.runCycle`, `Papers.arxiv_2609_10145.runCycle_xd_mem_Ioo`,
  `Papers.arxiv_2609_10145.F_runCycle_vBest_le_init`,
  `Papers.arxiv_2609_10145.F_runCycle_vBest_le_path`,
  `Papers.arxiv_2609_10145.RunRssResult`, `Papers.arxiv_2609_10145.runRss`,
  `Papers.arxiv_2609_10145.runRss_xSol_mem_Ioo`,
  `Papers.arxiv_2609_10145.F_runRss_vSol_le_cycle`,
  `Papers.arxiv_2609_10145.F_runRss_vSol_le_cyclePath`,
  `Papers.arxiv_2609_10145.F_runRss_vSol_le_finalPath`.

## Source correspondence

Corresponds to `Multistage_framework_v2.tex`:

- Section 3 (`lines 220–288`): Binary nonlinear optimization problem `min F(Z)` over `{0, 1}^n`,
  probability-vector updates without optimality guarantee (line 252), and `1`-bit prose polarity.
- Section 5 `Set Paras` (`lines 499–512`, `713`): `RssParams`, `RssParams.default`,
  `HasAdmissibleRssParams`, `hasAdmissibleRssParams_default`.
- Section 5 `Sample Set` (`lines 637–652`): `effSampleProb`, `sampleBit`, `sampleSet` (using
  `0`-bit threshold probability `Xd`), first-sample anchoring (`sampleSet_first_of_half_le`,
  `sampleSet_uniform_first`), boundary behavior (`sampleSet_eq_true_of_zero`,
  `sampleSet_eq_false_of_one`), and uniform Lebesgue measure laws (`volume_sampleBit_false`,
  `volume_sampleBit_true`).
- Section 5 `Iteration Evaluation` (`lines 708–725`): `sampleMean`, `relaxedTarget`, `iterEval`,
  unit-box preservation (`isUnitBoxVec_iterEval`), strict interior contraction (`iterEval_mem_Ioo`,
  `iterEval_uniform_mem_Ioo`), target interval bounds (`relaxedTarget_sampleMean_mem_Icc_alpha`),
  and the `m = 1000` sharpness witness (`relaxedTarget_exceeds_one_sub_alpha_witness`).
- Section 5 `Evaluate Set`, `Evaluate Path`, `Run Cycle`, `Run RSS` (`lines 549–632`, `658–674`):
  `bestSampleIdx`, `evalSetBest`, `F_evalSetBest_le`, `evalSetBest_mem_range`, `incumbentStep`,
  `incumbentTrace`, `incumbentFold`, `evalPath`, `runCycle`, `runRss`, and their interior-box and
  global-incumbent dominance theorems.

## Formalization Notes

Section 5 (`Sample Set` and `Iteration Evaluation`) parameterizes `Xd` as the `0`-bit threshold
probability while Section 3 prose refers to `1`-bit probability (`0 ↔ 1` polarity convention),
and the stochastic solver carries no deterministic global optimality guarantee (proved structural
and incumbent-dominance invariants only). In `Run RSS` (`Multistage_framework_v2.tex`, line 560),
the polishing call `iteration evaluation(PV, α/10)` omits the third argument `Xold`; `runRss`
supplies the uniform base `fun _ ↦ 1 / 2`.
-/

public section

namespace Papers.arxiv_2609_10145

open PaperLib

/-! ### Solver Parameters (`Set Paras`) -/

/-- Parameter record for the robust binary nonlinear stochastic solver (`Set Paras` and
`Iteration Evaluation`). -/
@[ext]
structure RssParams where
  /-- Number of outer solver cycles (`n_cyc`). -/
  nCyc : ℕ
  /-- Number of inner trial paths per outer iteration (`n_path`). -/
  nPath : ℕ
  /-- Number of steps per trial path (`p_step`). -/
  pStep : ℕ
  /-- Number of outer loop iterations per cycle (`k_itns`). -/
  kItns : ℕ
  /-- Initial step sample size (`n_s1`). -/
  nS1 : ℕ
  /-- Subsequent step sample size (`n_s2`). -/
  nS2 : ℕ
  /-- Probability relaxation factor (`α`). -/
  alpha : ℝ
  /-- Probability learning rate (`λ`). -/
  learningRate : ℝ
  /-- Uniform initial sampling flag (`f_un`). -/
  fUn : Bool
  /-- Fast incumbent update flag (`f_upd`). -/
  fUpd : Bool

/-- Default RSS algorithm parameters from `Set Paras` and `Iteration Evaluation`. -/
@[expose]
noncomputable def RssParams.default : RssParams where
  nCyc := 6
  nPath := 48
  pStep := 120
  kItns := 12
  nS1 := 10000
  nS2 := 1000
  alpha := 1 / 100
  learningRate := 4 / 5
  fUn := false
  fUpd := false

lemma RssParams.default_def :
    RssParams.default =
      { nCyc := 6, nPath := 48, pStep := 120, kItns := 12, nS1 := 10000, nS2 := 1000,
        alpha := 1 / 100, learningRate := 4 / 5, fUn := false, fUpd := false } :=
  rfl

@[simp, grind =] lemma RssParams.default_nCyc : RssParams.default.nCyc = 6 := rfl
@[simp, grind =] lemma RssParams.default_nPath : RssParams.default.nPath = 48 := rfl
@[simp, grind =] lemma RssParams.default_pStep : RssParams.default.pStep = 120 := rfl
@[simp, grind =] lemma RssParams.default_kItns : RssParams.default.kItns = 12 := rfl
@[simp, grind =] lemma RssParams.default_nS1 : RssParams.default.nS1 = 10000 := rfl
@[simp, grind =] lemma RssParams.default_nS2 : RssParams.default.nS2 = 1000 := rfl
@[simp, grind =] lemma RssParams.default_alpha : RssParams.default.alpha = 1 / 100 := rfl
@[simp, grind =] lemma RssParams.default_learningRate :
    RssParams.default.learningRate = 4 / 5 := rfl
@[simp, grind =] lemma RssParams.default_fUn : RssParams.default.fUn = false := rfl
@[simp, grind =] lemma RssParams.default_fUpd : RssParams.default.fUpd = false := rfl

/-- Admissibility conditions for `RssParams`: positive counts, `alpha ∈ (0, 1 / 2)`, and
`learningRate ∈ (0, 1]`. -/
@[expose]
def HasAdmissibleRssParams (p : RssParams) : Prop :=
  0 < p.nCyc ∧ 0 < p.kItns ∧ 0 < p.nPath ∧ 0 < p.pStep ∧ 0 < p.nS1 ∧ 0 < p.nS2 ∧
    p.alpha ∈ Set.Ioo 0 (1 / 2) ∧ p.learningRate ∈ Set.Ioc 0 1

lemma hasAdmissibleRssParams_def (p : RssParams) :
    HasAdmissibleRssParams p =
      (0 < p.nCyc ∧ 0 < p.kItns ∧ 0 < p.nPath ∧ 0 < p.pStep ∧ 0 < p.nS1 ∧ 0 < p.nS2 ∧
        p.alpha ∈ Set.Ioo 0 (1 / 2) ∧ p.learningRate ∈ Set.Ioc 0 1) :=
  rfl

@[grind =]
lemma hasAdmissibleRssParams_iff (p : RssParams) :
    HasAdmissibleRssParams p ↔
      0 < p.nCyc ∧ 0 < p.kItns ∧ 0 < p.nPath ∧ 0 < p.pStep ∧ 0 < p.nS1 ∧ 0 < p.nS2 ∧
        p.alpha ∈ Set.Ioo 0 (1 / 2) ∧ p.learningRate ∈ Set.Ioc 0 1 := by
  rw [hasAdmissibleRssParams_def p]

/-- The default RSS parameter configuration `RssParams.default` is admissible. -/
theorem hasAdmissibleRssParams_default : HasAdmissibleRssParams RssParams.default := by
  rw [hasAdmissibleRssParams_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num

/-! ### Sampling Operator (`Sample Set`) -/

/-- Effective `0`-bit sampling probability at coordinate `k`: `1 / 2` when uniform flag `fUn` is
set, and `x k` otherwise. -/
@[expose]
noncomputable def effSampleProb {n : ℕ} (x : Fin n → ℝ) (fUn : Bool) (k : Fin n) : ℝ :=
  if fUn then 1 / 2 else x k

lemma effSampleProb_def {n : ℕ} (x : Fin n → ℝ) (fUn : Bool) :
    effSampleProb x fUn = fun k ↦ if fUn then 1 / 2 else x k :=
  rfl

@[simp, grind =]
lemma effSampleProb_apply {n : ℕ} (x : Fin n → ℝ) (fUn : Bool) (k : Fin n) :
    effSampleProb x fUn k = if fUn then 1 / 2 else x k :=
  rfl

/-- Single-bit sampling rule from `Sample Set`: outputs `false` (`0`-bit) if `β < p` or if
`isFirst` holds with `1 / 2 ≤ p`, and outputs `true` (`1`-bit) otherwise. -/
@[expose]
noncomputable def sampleBit (p β : ℝ) (isFirst : Bool) : Bool := by
  classical
  exact if β < p ∨ (isFirst ∧ 1 / 2 ≤ p) then false else true

lemma sampleBit_def (p β : ℝ) (isFirst : Bool) :
    sampleBit p β isFirst =
      (by classical exact if β < p ∨ (isFirst ∧ 1 / 2 ≤ p) then false else true) :=
  rfl

@[simp, grind =]
lemma sampleBit_eq_false_iff (p β : ℝ) (isFirst : Bool) :
    sampleBit p β isFirst = false ↔ β < p ∨ (isFirst = true ∧ 1 / 2 ≤ p) := by
  classical
  rw [sampleBit_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false not_false h

@[simp, grind =]
lemma sampleBit_eq_true_iff (p β : ℝ) (isFirst : Bool) :
    sampleBit p β isFirst = true ↔ p ≤ β ∧ (isFirst = true → p < 1 / 2) := by
  rw [← Bool.ne_false_iff, ne_eq, sampleBit_eq_false_iff]
  push Not
  rfl

/-- Matrix sampling operator `Sample Set` generating `m` binary vectors in `Fin n → Bool` from
threshold probabilities `x` and uniform draws `β`. -/
@[expose]
noncomputable def sampleSet {n m : ℕ} (x : Fin n → ℝ) (fUn : Bool)
    (β : Fin m → Fin n → ℝ) : Fin m → Fin n → Bool :=
  fun j k ↦ sampleBit (effSampleProb x fUn k) (β j k) (decide (j.1 = 0))

lemma sampleSet_def {n m : ℕ} (x : Fin n → ℝ) (fUn : Bool) (β : Fin m → Fin n → ℝ) :
    sampleSet x fUn β =
      fun j k ↦ sampleBit (effSampleProb x fUn k) (β j k) (decide (j.1 = 0)) :=
  rfl

@[simp, grind =]
lemma sampleSet_apply {n m : ℕ} (x : Fin n → ℝ) (fUn : Bool) (β : Fin m → Fin n → ℝ)
    (j : Fin m) (k : Fin n) :
    sampleSet x fUn β j k = sampleBit (effSampleProb x fUn k) (β j k) (decide (j.1 = 0)) :=
  rfl

/-- Effective sampling probabilities remain in `[0, 1]` whenever `x` lies in the unit box. -/
theorem effSampleProb_mem_Icc {n : ℕ} {x : Fin n → ℝ} (hx : UnitCommitment.IsUnitBoxVec x)
    (fUn : Bool) (k : Fin n) : effSampleProb x fUn k ∈ Set.Icc (0 : ℝ) 1 := by
  cases fUn
  · exact (UnitCommitment.isUnitBoxVec_iff x).mp hx k
  · simp only [effSampleProb_apply, ↓reduceIte, Set.mem_Icc]
    constructor <;> norm_num

/-- Whenever `1 / 2 ≤ effSampleProb x fUn k`, the first sample row `⟨0, hm⟩` always produces
`false` (`0`-bit). -/
theorem sampleSet_first_of_half_le {n m : ℕ} (hm : 0 < m) {x : Fin n → ℝ} {fUn : Bool}
    (β : Fin m → Fin n → ℝ) {k : Fin n} (hk : 1 / 2 ≤ effSampleProb x fUn k) :
    sampleSet x fUn β ⟨0, hm⟩ k = false := by
  rw [sampleSet_apply, sampleBit_eq_false_iff]
  exact Or.inr ⟨rfl, hk⟩

/-- Under uniform sampling (`fUn = true`), the first sample row `⟨0, hm⟩` always produces `false`
(`0`-bit) in every coordinate. -/
theorem sampleSet_uniform_first {n m : ℕ} (hm : 0 < m) (x : Fin n → ℝ)
    (β : Fin m → Fin n → ℝ) (k : Fin n) :
    sampleSet x true β ⟨0, hm⟩ k = false := by
  apply sampleSet_first_of_half_le hm β
  simp

/-- At a coordinate with `x k = 0` and non-uniform sampling (`fUn = false`), every nonnegative draw
`0 ≤ β j k` produces `true` (`1`-bit). -/
theorem sampleSet_eq_true_of_zero {n m : ℕ} {x : Fin n → ℝ} {β : Fin m → Fin n → ℝ}
    {j : Fin m} {k : Fin n} (hx : x k = 0) (hβ : 0 ≤ β j k) :
    sampleSet x false β j k = true := by
  simp only [sampleSet_apply, effSampleProb_apply, Bool.false_eq_true, ↓reduceIte, hx,
    sampleBit_eq_true_iff, decide_eq_true_eq]
  exact ⟨hβ, fun _ ↦ by norm_num⟩

/-- At a coordinate with `x k = 1` and non-uniform sampling (`fUn = false`), every draw `β j k < 1`
produces `false` (`0`-bit). -/
theorem sampleSet_eq_false_of_one {n m : ℕ} {x : Fin n → ℝ} {β : Fin m → Fin n → ℝ}
    {j : Fin m} {k : Fin n} (hx : x k = 1) (hβ : β j k < 1) :
    sampleSet x false β j k = false := by
  simp only [sampleSet_apply, effSampleProb_apply, Bool.false_eq_true, ↓reduceIte, hx,
    sampleBit_eq_false_iff, decide_eq_true_eq]
  exact Or.inl hβ

/-- Lebesgue measure law for `false` (`0`-bit) samples on `[0, 1]` when `isFirst = false` and
`p ∈ [0, 1]`. -/
theorem volume_sampleBit_false {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.volume {u : ℝ | u ∈ Set.Icc 0 1 ∧ sampleBit p u false = false} =
      ENNReal.ofReal p := by
  have hEq :
      {u : ℝ | u ∈ Set.Icc 0 1 ∧ sampleBit p u false = false} = Set.Ico 0 p := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sampleBit_eq_false_iff, Bool.false_eq_true,
      false_and, or_false, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hu0, _⟩, hup⟩
      exact ⟨hu0, hup⟩
    · rintro ⟨hu0, hup⟩
      exact ⟨⟨hu0, hup.le.trans hp.2⟩, hup⟩
  rw [hEq, Real.volume_Ico, sub_zero]

/-- Lebesgue measure law for `true` (`1`-bit) samples on `[0, 1]` when `isFirst = false` and
`p ∈ [0, 1]`. -/
theorem volume_sampleBit_true {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.volume {u : ℝ | u ∈ Set.Icc 0 1 ∧ sampleBit p u false = true} =
      ENNReal.ofReal (1 - p) := by
  have hEq :
      {u : ℝ | u ∈ Set.Icc 0 1 ∧ sampleBit p u false = true} = Set.Icc p 1 := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, sampleBit_eq_true_iff, Bool.false_eq_true,
      IsEmpty.forall_iff, and_true]
    constructor
    · rintro ⟨⟨_, hu1⟩, hpu⟩
      exact ⟨hpu, hu1⟩
    · rintro ⟨hpu, hu1⟩
      exact ⟨⟨hp.1.trans hpu, hu1⟩, hpu⟩
  rw [hEq, Real.volume_Icc]

/-! ### Distribution Update (`Iteration Evaluation`) -/

/-- Empirical column mean of `1`-bits (`true` entries) in coordinate `k` over `m` samples. -/
@[expose]
noncomputable def sampleMean {m n : ℕ} (V : Fin m → Fin n → Bool) (k : Fin n) : ℝ :=
  (∑ j : Fin m, if V j k then (1 : ℝ) else 0) / (m : ℝ)

lemma sampleMean_def {m n : ℕ} (V : Fin m → Fin n → Bool) :
    sampleMean V = fun k ↦ (∑ j : Fin m, if V j k then (1 : ℝ) else 0) / (m : ℝ) :=
  rfl

@[simp, grind =]
lemma sampleMean_apply {m n : ℕ} (V : Fin m → Fin n → Bool) (k : Fin n) :
    sampleMean V k = (∑ j : Fin m, if V j k then (1 : ℝ) else 0) / (m : ℝ) :=
  rfl

/-- Guarded nonnegativity of `sampleMean` when `0 < m`. -/
theorem sampleMean_nonneg {m n : ℕ} (hm : 0 < m) (V : Fin m → Fin n → Bool) (k : Fin n) :
    0 ≤ sampleMean V k := by
  rw [sampleMean_apply]
  refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (Nat.cast_pos.mpr hm).le
  split_ifs <;> norm_num

/-- Guarded unit upper bound of `sampleMean` when `0 < m`. -/
theorem sampleMean_le_one {m n : ℕ} (hm : 0 < m) (V : Fin m → Fin n → Bool) (k : Fin n) :
    sampleMean V k ≤ 1 := by
  rw [sampleMean_apply, div_le_one (Nat.cast_pos.mpr hm)]
  calc
    ∑ j : Fin m, (if V j k then (1 : ℝ) else 0) ≤ ∑ _j : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> norm_num
    _ = (m : ℝ) := by simp

/-- Guarded unit-interval membership of `sampleMean` when `0 < m`. -/
theorem sampleMean_mem_Icc {m n : ℕ} (hm : 0 < m) (V : Fin m → Fin n → Bool) (k : Fin n) :
    sampleMean V k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sampleMean_nonneg hm V k, sampleMean_le_one hm V k⟩

/-- When `0 < m`, `sampleMean V k = 0` iff every sample at coordinate `k` is `false`. -/
theorem sampleMean_eq_zero_iff {m n : ℕ} (hm : 0 < m) (V : Fin m → Fin n → Bool) (k : Fin n) :
    sampleMean V k = 0 ↔ ∀ j : Fin m, V j k = false := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [sampleMean_apply, div_eq_zero_iff, or_iff_left hm_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by split_ifs <;> norm_num]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun j ↦ ?_
  cases V j k <;> simp

/-- When `0 < m`, `sampleMean V k = 1` iff every sample at coordinate `k` is `true`. -/
theorem sampleMean_eq_one_iff {m n : ℕ} (hm : 0 < m) (V : Fin m → Fin n → Bool) (k : Fin n) :
    sampleMean V k = 1 ↔ ∀ j : Fin m, V j k = true := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [sampleMean_apply, div_eq_one_iff_eq hm_ne]
  have hm_sum : (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) := by simp
  rw [hm_sum, Finset.sum_eq_sum_iff_of_le (fun j _ ↦ by split_ifs <;> norm_num)]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun j ↦ ?_
  by_cases hj : V j k = true <;> simp [hj]

/-- Relaxed `0`-bit target probability from `Iteration Evaluation`: maps `s = 0` to `1 - α`,
`s = 1` to `α`, and interior `s` to `1 - s`. -/
@[expose]
noncomputable def relaxedTarget (α s : ℝ) : ℝ := by
  classical
  exact if s = 0 then 1 - α else if s = 1 then α else 1 - s

lemma relaxedTarget_def (α s : ℝ) :
    relaxedTarget α s = (by classical exact if s = 0 then 1 - α else if s = 1 then α else 1 - s) :=
  rfl

@[simp, grind =]
lemma relaxedTarget_zero (α : ℝ) : relaxedTarget α 0 = 1 - α := by
  classical
  simp [relaxedTarget]

@[simp, grind =]
lemma relaxedTarget_one (α : ℝ) : relaxedTarget α 1 = α := by
  classical
  simp [relaxedTarget]

/-- Away from `s = 0` and `s = 1`, `relaxedTarget α s` equals `1 - s`. -/
lemma relaxedTarget_of_ne {α s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    relaxedTarget α s = 1 - s := by
  classical
  simp [relaxedTarget, hs0, hs1]

/-- For `α ∈ [0, 1]` and `s ∈ [0, 1]`, `relaxedTarget α s` lies in `[0, 1]`. -/
theorem relaxedTarget_mem_Icc {α s : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : relaxedTarget α s ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [relaxedTarget_zero]
    exact ⟨sub_nonneg.mpr hα.2, sub_le_self 1 hα.1⟩
  · by_cases hs1 : s = 1
    · subst hs1
      rw [relaxedTarget_one]
      exact hα
    · rw [relaxedTarget_of_ne hs0 hs1]
      exact ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩

/-- For `α ∈ (0, 1)` and `s ∈ [0, 1]`, `relaxedTarget α s` lies strictly inside `(0, 1)`. -/
theorem relaxedTarget_mem_Ioo {α s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : relaxedTarget α s ∈ Set.Ioo (0 : ℝ) 1 := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [relaxedTarget_zero]
    exact ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  · by_cases hs1 : s = 1
    · subst hs1
      rw [relaxedTarget_one]
      exact hα
    · rw [relaxedTarget_of_ne hs0 hs1]
      have hs0' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hs1' : s < 1 := lt_of_le_of_ne hs.2 hs1
      exact ⟨sub_pos.mpr hs1', sub_lt_self 1 hs0'⟩

private lemma sum_bool_ite_eq_card_filter {m n : ℕ} (V : Fin m → Fin n → Bool) (k : Fin n) :
    (∑ j : Fin m, if V j k then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun j : Fin m ↦ V j k = true).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : V j k = true <;> simp [hj]

/-- When `0 < m`, `α ∈ [0, 1 / 2]`, and `α ≤ 1 / m`, `relaxedTarget α (sampleMean V k)` lies
inside `[α, 1 - α]` (applicable e.g. to `Run Cycle` with `m = 48` and `α = 0.01`). -/
theorem relaxedTarget_sampleMean_mem_Icc_alpha {m n : ℕ} (hm : 0 < m) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2)) (hαm : α ≤ 1 / (m : ℝ))
    (V : Fin m → Fin n → Bool) (k : Fin n) :
    relaxedTarget α (sampleMean V k) ∈ Set.Icc α (1 - α) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h_half : α ≤ 1 - α := by linarith [hα.2]
  set c : ℕ := (Finset.univ.filter fun j : Fin m ↦ V j k = true).card
  have hc_le : c ≤ m := by
    simpa [c] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j ↦ V j k = true)
  have hs_eq : sampleMean V k = (c : ℝ) / (m : ℝ) := by
    rw [sampleMean_apply, sum_bool_ite_eq_card_filter]
  rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
  · have hs0 : sampleMean V k = 0 := by rw [hs_eq, hc0, Nat.cast_zero, zero_div]
    rw [hs0, relaxedTarget_zero]
    exact ⟨h_half, le_rfl⟩
  · rcases eq_or_lt_of_le hc_le with hcm | hcm
    · have hs1 : sampleMean V k = 1 := by
        rw [hs_eq, hcm, div_self hm_pos.ne']
      rw [hs1, relaxedTarget_one]
      exact ⟨le_rfl, h_half⟩
    · have hs0 : sampleMean V k ≠ 0 := by
        rw [hs_eq]
        exact div_ne_zero (Nat.cast_ne_zero.mpr hc_pos.ne') hm_pos.ne'
      have hs1 : sampleMean V k ≠ 1 := by
        rw [hs_eq, ne_eq, div_eq_one_iff_eq hm_pos.ne']
        exact_mod_cast hcm.ne
      rw [relaxedTarget_of_ne hs0 hs1, hs_eq]
      have h1_le_c : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
      have hc_le_m1 : (c : ℝ) ≤ (m : ℝ) - 1 := by
        have hnat : c + 1 ≤ m := hcm
        have hcast : (c : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnat
        linarith
      have h_lower_div : (1 : ℝ) / (m : ℝ) ≤ (c : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right h1_le_c hm_pos.le
      have h_upper_div : (c : ℝ) / (m : ℝ) ≤ 1 - (1 : ℝ) / (m : ℝ) := by
        have : (c : ℝ) / (m : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) :=
          div_le_div_of_nonneg_right hc_le_m1 hm_pos.le
        rwa [sub_div, div_self hm_pos.ne'] at this
      have h_ge_alpha : α ≤ (c : ℝ) / (m : ℝ) := hαm.trans h_lower_div
      have h_le_one_sub : (c : ℝ) / (m : ℝ) ≤ 1 - α := h_upper_div.trans (sub_le_sub_left hαm 1)
      constructor <;> linarith

/-- Sharpness witness for `m = 1000` (`Evaluate Path` parameter `n_s2`) and `α = 1 / 100`: a
population with one `true` row and `999` `false` rows gives `sampleMean V 0 = 1 / 1000` and
`1 - α < relaxedTarget α (sampleMean V 0)`, showing that `α ≤ 1 / m` in
`relaxedTarget_sampleMean_mem_Icc_alpha` cannot be omitted. -/
theorem relaxedTarget_exceeds_one_sub_alpha_witness :
    sampleMean (fun (j : Fin 1000) (_ : Fin 1) ↦ decide (j.1 = 0)) 0 = 1 / 1000 ∧
      (1 - (1 / 100 : ℝ)) <
        relaxedTarget (1 / 100)
          (sampleMean (fun (j : Fin 1000) (_ : Fin 1) ↦ decide (j.1 = 0)) 0) := by
  have hsum :
      (∑ j : Fin 1000, if decide (j.1 = 0) then (1 : ℝ) else 0) = 1 := by
    have hcongr :
        (∑ j : Fin 1000, if decide (j.1 = 0) then (1 : ℝ) else 0) =
          ∑ j : Fin 1000, if j = (0 : Fin 1000) then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : j = (0 : Fin 1000)
      · simp [h]
      · simp [h]
    rw [hcongr, Finset.sum_ite_eq']
    simp
  have hmean :
      sampleMean (fun (j : Fin 1000) (_ : Fin 1) ↦ decide (j.1 = 0)) 0 = 1 / 1000 := by
    rw [sampleMean_apply, hsum]
    norm_num
  refine ⟨hmean, ?_⟩
  rw [hmean, relaxedTarget_of_ne (by norm_num) (by norm_num)]
  norm_num

/-- Damped distribution update `Iteration Evaluation`: updates `xOld` toward
`relaxedTarget α (sampleMean V k)` with learning rate `lam`. -/
@[expose]
noncomputable def iterEval {m n : ℕ} (α lam : ℝ) (V : Fin m → Fin n → Bool)
    (xOld : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ xOld k + lam * (relaxedTarget α (sampleMean V k) - xOld k)

lemma iterEval_def {m n : ℕ} (α lam : ℝ) (V : Fin m → Fin n → Bool) (xOld : Fin n → ℝ) :
    iterEval α lam V xOld = fun k ↦ xOld k + lam * (relaxedTarget α (sampleMean V k) - xOld k) :=
  rfl

@[simp, grind =]
lemma iterEval_apply {m n : ℕ} (α lam : ℝ) (V : Fin m → Fin n → Bool)
    (xOld : Fin n → ℝ) (k : Fin n) :
    iterEval α lam V xOld k = xOld k + lam * (relaxedTarget α (sampleMean V k) - xOld k) :=
  rfl

/-- `iterEval` preserves the unit box `[0, 1]^n` whenever `0 < m`, `α ∈ [0, 1]`, and
`lam ∈ [0, 1]`. -/
theorem isUnitBoxVec_iterEval {m n : ℕ} (hm : 0 < m) {α lam : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (V : Fin m → Fin n → Bool)
    {xOld : Fin n → ℝ} (hxOld : UnitCommitment.IsUnitBoxVec xOld) :
    UnitCommitment.IsUnitBoxVec (iterEval α lam V xOld) := by
  rw [UnitCommitment.isUnitBoxVec_iff]
  intro k
  have hx := (UnitCommitment.isUnitBoxVec_iff xOld).mp hxOld k
  have hy := relaxedTarget_mem_Icc hα (sampleMean_mem_Icc hm V k)
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have h_eq :
      iterEval α lam V xOld k =
        (1 - lam) * xOld k + lam * relaxedTarget α (sampleMean V k) := by
    rw [iterEval_apply]; ring
  rw [h_eq]
  refine ⟨add_nonneg (mul_nonneg h1 hx.1) (mul_nonneg hlam.1 hy.1), ?_⟩
  nlinarith [hx.2, hy.2, hlam.1]

/-- One step of `iterEval` with `0 < m`, `α ∈ (0, 1)`, and `lam ∈ (0, 1]` maps any vector in the
unit box `[0, 1]^n` strictly into the open unit cube `(0, 1)^n`. -/
theorem iterEval_mem_Ioo {m n : ℕ} (hm : 0 < m) {α lam : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) (V : Fin m → Fin n → Bool)
    {xOld : Fin n → ℝ} (hxOld : UnitCommitment.IsUnitBoxVec xOld) (k : Fin n) :
    iterEval α lam V xOld k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx := (UnitCommitment.isUnitBoxVec_iff xOld).mp hxOld k
  have hy := relaxedTarget_mem_Ioo hα (sampleMean_mem_Icc hm V k)
  have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have h_eq :
      iterEval α lam V xOld k =
        (1 - lam) * xOld k + lam * relaxedTarget α (sampleMean V k) := by
    rw [iterEval_apply]; ring
  rw [h_eq]
  refine ⟨?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hx.1) (mul_pos hlam.1 hy.1)
  · have hA : (1 - lam) * xOld k ≤ 1 - lam := mul_le_of_le_one_right h1 hx.2
    have hB : lam * relaxedTarget α (sampleMean V k) < lam := mul_lt_of_lt_one_right hlam.1 hy.2
    linarith

/-- Residual contraction identity for `iterEval` toward `relaxedTarget α (sampleMean V k)`. -/
theorem iterEval_sub_relaxedTarget {m n : ℕ} (α lam : ℝ) (V : Fin m → Fin n → Bool)
    (xOld : Fin n → ℝ) (k : Fin n) :
    iterEval α lam V xOld k - relaxedTarget α (sampleMean V k) =
      (1 - lam) * (xOld k - relaxedTarget α (sampleMean V k)) := by
  rw [iterEval_apply]
  ring

/-- Fixed-point characterization for `iterEval`: `iterEval α lam V xOld = xOld` iff `lam = 0` or
every coordinate already equals its relaxed target. -/
theorem iterEval_eq_self_iff {m n : ℕ} (α lam : ℝ) (V : Fin m → Fin n → Bool)
    (xOld : Fin n → ℝ) :
    iterEval α lam V xOld = xOld ↔
      lam = 0 ∨ ∀ k : Fin n, relaxedTarget α (sampleMean V k) = xOld k := by
  rw [funext_iff]
  simp only [iterEval_apply, add_eq_left, mul_eq_zero, sub_eq_zero]
  by_cases hlam : lam = 0
  · simp [hlam]
  · simp [hlam]

/-- Starting from the uniform distribution `fun _ ↦ 1 / 2` with the default learning rate `4 / 5`,
one `iterEval` update with `0 < m` and `α ∈ (0, 1)` keeps every coordinate in `(1 / 10, 9 / 10)`. -/
theorem iterEval_uniform_mem_Ioo {m n : ℕ} (hm : 0 < m) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (V : Fin m → Fin n → Bool) (k : Fin n) :
    iterEval α (4 / 5) V (fun _ ↦ 1 / 2) k ∈ Set.Ioo (1 / 10) (9 / 10) := by
  have hy := relaxedTarget_mem_Ioo hα (sampleMean_mem_Icc hm V k)
  rw [iterEval_apply]
  constructor <;> linarith [hy.1, hy.2]

/-! ### Population Selection and Monotone Incumbent Tracking (`Evaluate Set`, `Evaluate Path`) -/

/-- Least index in `Fin m` minimizing `F (pop j)` when `0 < m`. -/
@[expose]
noncomputable def bestSampleIdx {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (pop : Fin m → Fin n → Bool) : Fin m := by
  classical
  exact (Finset.univ.filter fun j : Fin m ↦ ∀ i : Fin m, F (pop j) ≤ F (pop i)).min' <| by
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_min_image Finset.univ (fun j ↦ F (pop j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, fun i ↦ hj₀ i (Finset.mem_univ i)⟩⟩

lemma bestSampleIdx_def {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (pop : Fin m → Fin n → Bool) :
    bestSampleIdx hm F pop =
      (by
        classical
        exact
          (Finset.univ.filter fun j : Fin m ↦ ∀ i : Fin m, F (pop j) ≤ F (pop i)).min' <| by
            obtain ⟨j₀, _, hj₀⟩ :=
              Finset.exists_min_image Finset.univ (fun j ↦ F (pop j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
            exact ⟨j₀, Finset.mem_filter.mpr
              ⟨Finset.mem_univ j₀, fun i ↦ hj₀ i (Finset.mem_univ i)⟩⟩) :=
  rfl

/-- `pop (bestSampleIdx hm F pop)` minimizes `F ∘ pop` over `Fin m`. -/
theorem F_pop_bestSampleIdx_le {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (pop : Fin m → Fin n → Bool) (j : Fin m) :
    F (pop (bestSampleIdx hm F pop)) ≤ F (pop j) := by
  classical
  have hne :
      (Finset.univ.filter fun a : Fin m ↦ ∀ i : Fin m, F (pop a) ≤ F (pop i)).Nonempty := by
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_min_image Finset.univ (fun a ↦ F (pop a)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, fun i ↦ hj₀ i (Finset.mem_univ i)⟩⟩
  have hmem :
      bestSampleIdx hm F pop ∈
        Finset.univ.filter fun a : Fin m ↦ ∀ i : Fin m, F (pop a) ≤ F (pop i) := by
    rw [bestSampleIdx_def]
    exact Finset.min'_mem _ hne
  exact (Finset.mem_filter.mp hmem).2 j

/-- `bestSampleIdx hm F pop` is bounded above by every minimizer index of `F ∘ pop`. -/
theorem bestSampleIdx_le_of_isMin {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (pop : Fin m → Fin n → Bool) {j : Fin m} (hj : ∀ i : Fin m, F (pop j) ≤ F (pop i)) :
    bestSampleIdx hm F pop ≤ j := by
  classical
  rw [bestSampleIdx_def]
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Least-minimizer characterization of `bestSampleIdx`. -/
lemma bestSampleIdx_eq_iff {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (pop : Fin m → Fin n → Bool) (j : Fin m) :
    bestSampleIdx hm F pop = j ↔
      (∀ i : Fin m, F (pop j) ≤ F (pop i)) ∧
        ∀ i : Fin m, (∀ l : Fin m, F (pop i) ≤ F (pop l)) → j ≤ i := by
  constructor
  · rintro rfl
    exact ⟨F_pop_bestSampleIdx_le hm F pop, fun _ hi ↦ bestSampleIdx_le_of_isMin hm F pop hi⟩
  · rintro ⟨hj, hleast⟩
    exact le_antisymm (bestSampleIdx_le_of_isMin hm F pop hj)
      (hleast (bestSampleIdx hm F pop) (F_pop_bestSampleIdx_le hm F pop))

/-- Deterministic population best candidate selected by `Evaluate Set`. -/
@[expose]
noncomputable def evalSetBest {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (pop : Fin m → Fin n → Bool) : Fin n → Bool :=
  pop (bestSampleIdx hm F pop)

lemma evalSetBest_def {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (pop : Fin m → Fin n → Bool) :
    evalSetBest hm F pop = pop (bestSampleIdx hm F pop) :=
  rfl

@[simp, grind =]
lemma evalSetBest_apply {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (pop : Fin m → Fin n → Bool) (k : Fin n) :
    evalSetBest hm F pop k = pop (bestSampleIdx hm F pop) k :=
  rfl

/-- `evalSetBest` achieves the minimum objective value across all rows of `pop`. -/
theorem F_evalSetBest_le {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (pop : Fin m → Fin n → Bool) (j : Fin m) :
    F (evalSetBest hm F pop) ≤ F (pop j) :=
  F_pop_bestSampleIdx_le hm F pop j

/-- `evalSetBest` belongs to the range of rows in `pop`. -/
theorem evalSetBest_mem_range {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (pop : Fin m → Fin n → Bool) :
    evalSetBest hm F pop ∈ Set.range pop :=
  ⟨bestSampleIdx hm F pop, rfl⟩

/-- Deterministic incumbent update (`if F cand < F curr then cand else curr`) used in
`Evaluate Path`, `Run Cycle`, and `Run RSS`. -/
@[expose]
noncomputable def incumbentStep {n : ℕ} (F : (Fin n → Bool) → ℝ)
    (cand curr : Fin n → Bool) : Fin n → Bool := by
  classical
  exact if F cand < F curr then cand else curr

lemma incumbentStep_def {n : ℕ} (F : (Fin n → Bool) → ℝ) (cand curr : Fin n → Bool) :
    incumbentStep F cand curr = (by classical exact if F cand < F curr then cand else curr) :=
  rfl

@[simp, grind =]
lemma incumbentStep_apply {n : ℕ} (F : (Fin n → Bool) → ℝ) (cand curr : Fin n → Bool)
    (k : Fin n) :
    incumbentStep F cand curr k =
      (by classical exact if F cand < F curr then cand k else curr k) := by
  classical
  simp only [incumbentStep]
  split_ifs <;> rfl

/-- When `F cand < F curr`, `incumbentStep` replaces `curr` with `cand`. -/
@[simp]
lemma incumbentStep_of_lt {n : ℕ} {F : (Fin n → Bool) → ℝ} {cand curr : Fin n → Bool}
    (h : F cand < F curr) : incumbentStep F cand curr = cand := by
  classical
  simp [incumbentStep, h]

/-- When `F curr ≤ F cand`, `incumbentStep` retains `curr`. -/
@[simp]
lemma incumbentStep_of_le {n : ℕ} {F : (Fin n → Bool) → ℝ} {cand curr : Fin n → Bool}
    (h : F curr ≤ F cand) : incumbentStep F cand curr = curr := by
  classical
  simp [incumbentStep, not_lt_of_ge h]

/-- The objective value after `incumbentStep` equals `min (F cand) (F curr)`. -/
theorem F_incumbentStep {n : ℕ} (F : (Fin n → Bool) → ℝ) (cand curr : Fin n → Bool) :
    F (incumbentStep F cand curr) = min (F cand) (F curr) := by
  rcases lt_or_ge (F cand) (F curr) with h | h
  · rw [incumbentStep_of_lt h, min_eq_left h.le]
  · rw [incumbentStep_of_le h, min_eq_right h]

/-- Deterministic sequence of incumbents produced by iterating `incumbentStep` from `init` across
candidates `cands 0, cands 1, ...`. -/
@[expose]
noncomputable def incumbentTrace {n : ℕ} (F : (Fin n → Bool) → ℝ)
    (cands : ℕ → Fin n → Bool) (init : Fin n → Bool) : ℕ → Fin n → Bool
  | 0 => init
  | k + 1 => incumbentStep F (cands k) (incumbentTrace F cands init k)

lemma incumbentTrace_def {n : ℕ} (F : (Fin n → Bool) → ℝ)
    (cands : ℕ → Fin n → Bool) (init : Fin n → Bool) :
    incumbentTrace F cands init =
      Nat.rec init (fun k prev ↦ incumbentStep F (cands k) prev) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [incumbentTrace, ih]

@[simp, grind =]
lemma incumbentTrace_zero {n : ℕ} (F : (Fin n → Bool) → ℝ)
    (cands : ℕ → Fin n → Bool) (init : Fin n → Bool) :
    incumbentTrace F cands init 0 = init :=
  rfl

@[simp, grind =]
lemma incumbentTrace_succ {n : ℕ} (F : (Fin n → Bool) → ℝ)
    (cands : ℕ → Fin n → Bool) (init : Fin n → Bool) (k : ℕ) :
    incumbentTrace F cands init (k + 1) =
      incumbentStep F (cands k) (incumbentTrace F cands init k) :=
  rfl

/-- Objective values along `incumbentTrace` are antitone (nonincreasing in the step index). -/
theorem F_incumbentTrace_antitone {n : ℕ} (F : (Fin n → Bool) → ℝ)
    (cands : ℕ → Fin n → Bool) (init : Fin n → Bool) :
    Antitone (fun k ↦ F (incumbentTrace F cands init k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [incumbentTrace_succ, F_incumbentStep F]
  exact min_le_right _ _

/-- At step `k`, the incumbent objective value is at most the objective value of every previously
processed candidate `cands j` (`j < k`). -/
theorem F_incumbentTrace_le_cand {n : ℕ} (F : (Fin n → Bool) → ℝ)
    (cands : ℕ → Fin n → Bool) (init : Fin n → Bool) {j k : ℕ} (hjk : j < k) :
    F (incumbentTrace F cands init k) ≤ F (cands j) := by
  have hstep : F (incumbentTrace F cands init (j + 1)) ≤ F (cands j) := by
    rw [incumbentTrace_succ, F_incumbentStep F]
    exact min_le_left _ _
  exact (F_incumbentTrace_antitone F cands init hjk).trans hstep

/-- At every step `k`, the incumbent objective value is at most the initial objective value
`F init`. -/
theorem F_incumbentTrace_le_init {n : ℕ} (F : (Fin n → Bool) → ℝ)
    (cands : ℕ → Fin n → Bool) (init : Fin n → Bool) (k : ℕ) :
    F (incumbentTrace F cands init k) ≤ F init :=
  F_incumbentTrace_antitone F cands init (Nat.zero_le k)

/-! ### Full 4-Level Nested Solver (`Evaluate Path`, `Run Cycle`, `Run RSS`) -/

/-- Auxiliary recursion for `incumbentFold`. -/
@[expose]
noncomputable def incumbentFoldAux {m n : ℕ} (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) (init : Fin n → Bool) : ℕ → Fin n → Bool
  | 0 => init
  | k + 1 =>
    if hk : k < m then
      incumbentStep F (v ⟨k, hk⟩) (incumbentFoldAux F v init k)
    else
      incumbentFoldAux F v init k

/-- Left-to-right deterministic incumbent fold over `m` candidate vectors `v 0, ..., v (m - 1)`
starting from `init`. -/
@[expose]
noncomputable def incumbentFold {m n : ℕ} (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) (init : Fin n → Bool) : Fin n → Bool :=
  incumbentFoldAux F v init m

private lemma F_incumbentFoldAux_le_init {m n : ℕ} (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) (init : Fin n → Bool) (k : ℕ) :
    F (incumbentFoldAux F v init k) ≤ F init := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [incumbentFoldAux]
    split_ifs with hk
    · rw [F_incumbentStep F]
      exact (min_le_right _ _).trans ih
    · exact ih

private lemma F_incumbentFoldAux_le_cand {m n : ℕ} (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) (init : Fin n → Bool) {j : Fin m} {k : ℕ} (hjk : j.1 < k) :
    F (incumbentFoldAux F v init k) ≤ F (v j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [incumbentFoldAux]
    split_ifs with hk
    · rw [F_incumbentStep F]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | rfl
      · exact (min_le_right _ _).trans (ih hlt)
      · exact min_le_left _ _
    · exact ih (by omega)

/-- `incumbentFold` achieves objective at most `F init`. -/
theorem F_incumbentFold_le_init {m n : ℕ} (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) (init : Fin n → Bool) :
    F (incumbentFold F v init) ≤ F init :=
  F_incumbentFoldAux_le_init F v init m

/-- `incumbentFold` achieves objective at most `F (v j)` for every candidate `j : Fin m`. -/
theorem F_incumbentFold_le_cand {m n : ℕ} (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) (init : Fin n → Bool) (j : Fin m) :
    F (incumbentFold F v init) ≤ F (v j) :=
  F_incumbentFoldAux_le_cand F v init j.2

/-- Optional-seed incumbent fold over a nonempty candidate family (`0 < m`): uses `init` when
`some init` is provided and initializes from `v ⟨0, hm⟩` when `none`. -/
@[expose]
noncomputable def incumbentFoldOpt {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) : Option (Fin n → Bool) → Fin n → Bool
  | some init => incumbentFold F v init
  | none => incumbentFold F v (v ⟨0, hm⟩)

/-- If `vInit = some init`, `incumbentFoldOpt` achieves objective at most `F init`. -/
theorem F_incumbentFoldOpt_le_init {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) {init : Fin n → Bool} :
    F (incumbentFoldOpt hm F v (some init)) ≤ F init :=
  F_incumbentFold_le_init F v init

/-- `incumbentFoldOpt` achieves objective at most `F (v j)` for every candidate `j : Fin m`. -/
theorem F_incumbentFoldOpt_le_cand {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) (vInit : Option (Fin n → Bool)) (j : Fin m) :
    F (incumbentFoldOpt hm F v vInit) ≤ F (v j) := by
  cases vInit with
  | none => exact F_incumbentFold_le_cand F v (v ⟨0, hm⟩) j
  | some init => exact F_incumbentFold_le_cand F v init j

private lemma incumbentFoldAux_mem {m n : ℕ} (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) (init : Fin n → Bool) (k : ℕ)
    {P : (Fin n → Bool) → Prop} (hinit : P init) (hv : ∀ j, P (v j)) :
    P (incumbentFoldAux F v init k) := by
  induction k with
  | zero => exact hinit
  | succ k ih =>
    simp only [incumbentFoldAux]
    split_ifs with hk
    · by_cases hlt : F (v ⟨k, hk⟩) < F (incumbentFoldAux F v init k)
      · rw [incumbentStep_of_lt hlt]
        exact hv _
      · rw [incumbentStep_of_le (le_of_not_gt hlt)]
        exact ih
    · exact ih

private lemma incumbentFoldOpt_mem {m n : ℕ} (hm : 0 < m) (F : (Fin n → Bool) → ℝ)
    (v : Fin m → Fin n → Bool) (vInit : Option (Fin n → Bool))
    {P : (Fin n → Bool) → Prop}
    (hinit : ∀ init, vInit = some init → P init) (hv : ∀ j, P (v j)) :
    P (incumbentFoldOpt hm F v vInit) := by
  cases vInit with
  | none => exact incumbentFoldAux_mem F v (v ⟨0, hm⟩) m (hv ⟨0, hm⟩) hv
  | some init => exact incumbentFoldAux_mem F v init m (hinit init rfl) hv

/-- Output of `Evaluate Path` (`evalPath`): the updated distribution vector `xd` after `pStep`
steps and the best sampled binary vector `yBest`. -/
@[ext]
structure EvalPathResult (n : ℕ) where
  /-- Updated `0`-bit threshold distribution vector after `pStep` steps. -/
  xd : Fin n → ℝ
  /-- Best sampled binary vector encountered along the path. -/
  yBest : Fin n → Bool

/-- Positivity of `nCyc` from `HasAdmissibleRssParams`. -/
lemma hp_nCyc {p : RssParams} (hp : HasAdmissibleRssParams p) : 0 < p.nCyc := hp.1
/-- Positivity of `kItns` from `HasAdmissibleRssParams`. -/
lemma hp_kItns {p : RssParams} (hp : HasAdmissibleRssParams p) : 0 < p.kItns := hp.2.1
/-- Positivity of `nPath` from `HasAdmissibleRssParams`. -/
lemma hp_nPath {p : RssParams} (hp : HasAdmissibleRssParams p) : 0 < p.nPath := hp.2.2.1
/-- Positivity of `nS1` from `HasAdmissibleRssParams`. -/
lemma hp_nS1 {p : RssParams} (hp : HasAdmissibleRssParams p) : 0 < p.nS1 := hp.2.2.2.2.1
/-- Positivity of `nS2` from `HasAdmissibleRssParams`. -/
lemma hp_nS2 {p : RssParams} (hp : HasAdmissibleRssParams p) : 0 < p.nS2 :=
  hp.2.2.2.2.2.1
private lemma hp_alpha {p : RssParams} (hp : HasAdmissibleRssParams p) :
    p.alpha ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hp.2.2.2.2.2.2.1.1, hp.2.2.2.2.2.2.1.2.trans (by norm_num)⟩
private lemma hp_lam {p : RssParams} (hp : HasAdmissibleRssParams p) :
    p.learningRate ∈ Set.Ioc (0 : ℝ) 1 :=
  hp.2.2.2.2.2.2.2

/-- Stepwise execution of `Evaluate Path` (`Multistage_framework_v2.tex`, lines 610–632): step `0`
(`k = 1`) draws `nS1` samples with uniform flag `p.fUn`; each subsequent step `t + 1` draws `nS2`
samples with `fUn = false`, updates the incumbent via `incumbentStep`, and applies `iterEval` to
the step winner. -/
@[expose]
noncomputable def evalPathStep {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (xInit : Fin n → ℝ)
    (rvInit : Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) :
    ℕ → EvalPathResult n
  | 0 =>
    let pop0 := sampleSet xInit p.fUn rvInit
    let y0 := evalSetBest (hp_nS1 hp) F pop0
    ⟨iterEval p.alpha p.learningRate (fun _ : Fin 1 ↦ y0) xInit, y0⟩
  | t + 1 =>
    let prev := evalPathStep p hp F xInit rvInit rvSteps t
    if ht : t < p.pStep - 1 then
      let pop := sampleSet prev.xd false (rvSteps ⟨t, ht⟩)
      let yt := evalSetBest (hp_nS2 hp) F pop
      ⟨iterEval p.alpha p.learningRate (fun _ : Fin 1 ↦ yt) prev.xd,
        incumbentStep F yt prev.yBest⟩
    else
      prev

/-- Full `Evaluate Path` operator returning the state after `p.pStep` steps (`t = p.pStep - 1`). -/
@[expose]
noncomputable def evalPath {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (xInit : Fin n → ℝ)
    (rvInit : Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) :
    EvalPathResult n :=
  evalPathStep p hp F xInit rvInit rvSteps (p.pStep - 1)

private lemma evalPathStep_xd_mem_Ioo {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) {xInit : Fin n → ℝ} (hx : UnitCommitment.IsUnitBoxVec xInit)
    (rvInit : Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) (t : ℕ) (k : Fin n) :
    (evalPathStep p hp F xInit rvInit rvSteps t).xd k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hα := hp_alpha hp
  have hlam := hp_lam hp
  induction t generalizing k with
  | zero =>
    exact iterEval_mem_Ioo (by decide) hα hlam _ hx k
  | succ t ih =>
    simp only [evalPathStep]
    split_ifs with ht
    · have hxPrev : UnitCommitment.IsUnitBoxVec
          (evalPathStep p hp F xInit rvInit rvSteps t).xd :=
        fun j ↦ ⟨(ih j).1.le, (ih j).2.le⟩
      exact iterEval_mem_Ioo (by decide) hα hlam _ hxPrev k
    · exact ih k

/-- Whenever `xInit ∈ [0, 1]^n`, the final distribution vector `(evalPath ...).xd` lies strictly
inside `(0, 1)^n`. -/
theorem evalPath_xd_mem_Ioo {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) {xInit : Fin n → ℝ} (hx : UnitCommitment.IsUnitBoxVec xInit)
    (rvInit : Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) (k : Fin n) :
    (evalPath p hp F xInit rvInit rvSteps).xd k ∈ Set.Ioo (0 : ℝ) 1 :=
  evalPathStep_xd_mem_Ioo p hp F hx rvInit rvSteps (p.pStep - 1) k

private lemma F_evalPathStep_yBest_antitone {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (xInit : Fin n → ℝ)
    (rvInit : Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) :
    Antitone (fun t ↦ F (evalPathStep p hp F xInit rvInit rvSteps t).yBest) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  simp only [evalPathStep]
  split_ifs with ht
  · dsimp only
    rw [F_incumbentStep F]
    exact min_le_right _ _
  · exact le_rfl

/-- `evalPath`'s returned incumbent `yBest` achieves objective at most every sample in the initial
step (`k = 1`) population. -/
theorem F_evalPath_yBest_le_init {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (xInit : Fin n → ℝ)
    (rvInit : Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) (j : Fin p.nS1) :
    F (evalPath p hp F xInit rvInit rvSteps).yBest ≤
      F (sampleSet xInit p.fUn rvInit j) := by
  have hle := F_evalPathStep_yBest_antitone p hp F xInit rvInit rvSteps (Nat.zero_le (p.pStep - 1))
  exact hle.trans (F_evalSetBest_le (hp_nS1 hp) F (sampleSet xInit p.fUn rvInit) j)

/-- `evalPath`'s returned incumbent `yBest` achieves objective at most every sample in every
subsequent step `t : Fin (p.pStep - 1)`. -/
theorem F_evalPath_yBest_le_step {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (xInit : Fin n → ℝ)
    (rvInit : Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ)
    (t : Fin (p.pStep - 1)) (j : Fin p.nS2) :
    F (evalPath p hp F xInit rvInit rvSteps).yBest ≤
      F (sampleSet (evalPathStep p hp F xInit rvInit rvSteps t.1).xd false (rvSteps t) j) := by
  have hstep :
      F (evalPathStep p hp F xInit rvInit rvSteps (t.1 + 1)).yBest ≤
        F (evalSetBest (hp_nS2 hp) F
          (sampleSet (evalPathStep p hp F xInit rvInit rvSteps t.1).xd false (rvSteps t))) := by
    simp only [evalPathStep, t.2, ↓reduceDIte]
    rw [F_incumbentStep F]
    exact min_le_left _ _
  have ht1 : t.1 + 1 ≤ p.pStep - 1 := t.2
  have hmono := F_evalPathStep_yBest_antitone p hp F xInit rvInit rvSteps ht1
  exact hmono.trans (hstep.trans (F_evalSetBest_le (hp_nS2 hp) F _ j))

/-- Output of `Run Cycle` (`runCycle`): the final distribution vector `xd` and incumbent `vBest`. -/
@[ext]
structure RunCycleResult (n : ℕ) where
  /-- Final `0`-bit threshold distribution vector after `kItns` iterations and final update. -/
  xd : Fin n → ℝ
  /-- Best binary vector found during the cycle (or retained from `init`). -/
  vBest : Fin n → Bool

/-- One outer iteration of `Run Cycle` (`Multistage_framework_v2.tex`, lines 587–601): evaluates
`nPath` trial paths from `xd`, folds path winners into `vBest`, updates `xd` via `iterEval`, and
optionally performs the fast `vBest` update when `p.fUpd = true`. -/
@[expose]
noncomputable def runCycleStep {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (xd : Fin n → ℝ) (vInit : Option (Fin n → Bool))
    (rvInit : Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) :
    RunCycleResult n :=
  let pathWinners : Fin p.nPath → Fin n → Bool := fun k ↦
    (evalPath p hp F xd (rvInit k) (rvSteps k)).yBest
  let vBestNext := incumbentFoldOpt (hp_nPath hp) F pathWinners vInit
  let xdBase := iterEval p.alpha p.learningRate pathWinners xd
  let xdNext :=
    if p.fUpd then iterEval p.alpha p.learningRate (fun _ : Fin 1 ↦ vBestNext) xdBase else xdBase
  ⟨xdNext, vBestNext⟩

/-- Iterative `kItns` state evolution inside `Run Cycle`. -/
@[expose]
noncomputable def runCycleIter {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (init : Option ((Fin n → ℝ) × (Fin n → Bool)))
    (rvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) :
    ℕ → RunCycleResult n
  | 0 =>
    let xd0 := match init with | none => (fun _ ↦ 1 / 2) | some (xIn, _) => xIn
    runCycleStep p hp F xd0 (init.map Prod.snd) (rvInit ⟨0, hp_kItns hp⟩)
      (rvSteps ⟨0, hp_kItns hp⟩)
  | t + 1 =>
    let prev := runCycleIter p hp F init rvInit rvSteps t
    if ht : t + 1 < p.kItns then
      runCycleStep p hp F prev.xd (some prev.vBest) (rvInit ⟨t + 1, ht⟩) (rvSteps ⟨t + 1, ht⟩)
    else
      prev

/-- Full `Run Cycle` operator (`Multistage_framework_v2.tex`, lines 573–605), including the final
`iterEval` update toward `Vbest` (line 603). -/
@[expose]
noncomputable def runCycle {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (init : Option ((Fin n → ℝ) × (Fin n → Bool)))
    (rvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) :
    RunCycleResult n :=
  let res := runCycleIter p hp F init rvInit rvSteps (p.kItns - 1)
  ⟨iterEval p.alpha p.learningRate (fun _ : Fin 1 ↦ res.vBest) res.xd, res.vBest⟩

private lemma runCycleStep_xd_mem_Ioo {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) {xd : Fin n → ℝ} (hxd : UnitCommitment.IsUnitBoxVec xd)
    (vInit : Option (Fin n → Bool))
    (rvInit : Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) (k : Fin n) :
    (runCycleStep p hp F xd vInit rvInit rvSteps).xd k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hα := hp_alpha hp
  have hlam := hp_lam hp
  simp only [runCycleStep]
  split_ifs
  · have hbase : UnitCommitment.IsUnitBoxVec
        (iterEval p.alpha p.learningRate
          (fun m ↦ (evalPath p hp F xd (rvInit m) (rvSteps m)).yBest) xd) :=
      isUnitBoxVec_iterEval (hp_nPath hp) ⟨hα.1.le, hα.2.le⟩ ⟨hlam.1.le, hlam.2⟩ _ hxd
    exact iterEval_mem_Ioo (by decide) hα hlam _ hbase k
  · exact iterEval_mem_Ioo (hp_nPath hp) hα hlam _ hxd k

private lemma runCycleIter_xd_mem_Ioo {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (init : Option ((Fin n → ℝ) × (Fin n → Bool)))
    (hinit : ∀ xIn vIn, init = some (xIn, vIn) → UnitCommitment.IsUnitBoxVec xIn)
    (rvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ)
    (t : ℕ) (k : Fin n) :
    (runCycleIter p hp F init rvInit rvSteps t).xd k ∈ Set.Ioo (0 : ℝ) 1 := by
  induction t generalizing k with
  | zero =>
    have hxd0 : UnitCommitment.IsUnitBoxVec
        (match init with | none => (fun _ ↦ 1 / 2) | some (xIn, _) => xIn) := by
      cases init with
      | none => intro _; exact ⟨by norm_num, by norm_num⟩
      | some xv => exact hinit xv.1 xv.2 rfl
    exact runCycleStep_xd_mem_Ioo p hp F hxd0 _ _ _ k
  | succ t ih =>
    simp only [runCycleIter]
    split_ifs with ht
    · have hprev : UnitCommitment.IsUnitBoxVec
          (runCycleIter p hp F init rvInit rvSteps t).xd :=
        fun j ↦ ⟨(ih j).1.le, (ih j).2.le⟩
      exact runCycleStep_xd_mem_Ioo p hp F hprev _ _ _ k
    · exact ih k

/-- Whenever any supplied initial distribution lies in `[0, 1]^n`, the final distribution vector
`(runCycle ...).xd` lies strictly inside `(0, 1)^n`. -/
theorem runCycle_xd_mem_Ioo {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (init : Option ((Fin n → ℝ) × (Fin n → Bool)))
    (hinit : ∀ xIn vIn, init = some (xIn, vIn) → UnitCommitment.IsUnitBoxVec xIn)
    (rvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ)
    (k : Fin n) :
    (runCycle p hp F init rvInit rvSteps).xd k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hα := hp_alpha hp
  have hlam := hp_lam hp
  have hres : UnitCommitment.IsUnitBoxVec
      (runCycleIter p hp F init rvInit rvSteps (p.kItns - 1)).xd := by
    intro j
    have hj := runCycleIter_xd_mem_Ioo p hp F init hinit rvInit rvSteps (p.kItns - 1) j
    exact ⟨hj.1.le, hj.2.le⟩
  exact iterEval_mem_Ioo (by decide) hα hlam _ hres k

private lemma F_runCycleIter_vBest_antitone {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (init : Option ((Fin n → ℝ) × (Fin n → Bool)))
    (rvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) :
    Antitone (fun t ↦ F (runCycleIter p hp F init rvInit rvSteps t).vBest) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  simp only [runCycleIter]
  split_ifs with ht
  · dsimp only [runCycleStep]
    exact F_incumbentFoldOpt_le_init (hp_nPath hp) F _
  · exact le_rfl

/-- When `init = some (xIn, vIn)`, `runCycle` achieves objective at most `F vIn`. -/
theorem F_runCycle_vBest_le_init {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (xIn : Fin n → ℝ) (vIn : Fin n → Bool)
    (rvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ) :
    F (runCycle p hp F (some (xIn, vIn)) rvInit rvSteps).vBest ≤ F vIn := by
  have hmono := F_runCycleIter_vBest_antitone p hp F (some (xIn, vIn)) rvInit rvSteps
    (Nat.zero_le (p.kItns - 1))
  have h0 : F (runCycleIter p hp F (some (xIn, vIn)) rvInit rvSteps 0).vBest ≤ F vIn := by
    dsimp only [runCycleIter, runCycleStep]
    exact F_incumbentFoldOpt_le_init (hp_nPath hp) F _
  exact hmono.trans h0

/-- `runCycle`'s incumbent `vBest` achieves objective at most every trial path winner
`(j, k)` evaluated across all `kItns` iterations and `nPath` paths. -/
theorem F_runCycle_vBest_le_path {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ) (init : Option ((Fin n → ℝ) × (Fin n → Bool)))
    (rvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (rvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 → Fin n → ℝ)
    (j : Fin p.kItns) (k : Fin p.nPath) :
    let xdJ := match j.1 with
      | 0 => match init with | none => (fun _ ↦ 1 / 2) | some (xIn, _) => xIn
      | t + 1 => (runCycleIter p hp F init rvInit rvSteps t).xd
    F (runCycle p hp F init rvInit rvSteps).vBest ≤
      F (evalPath p hp F xdJ (rvInit j k) (rvSteps j k)).yBest := by
  dsimp only
  cases hj : j.1 with
  | zero =>
    have hj0 : j = ⟨0, hp_kItns hp⟩ := Fin.ext hj
    subst hj0
    have hmono := F_runCycleIter_vBest_antitone p hp F init rvInit rvSteps
      (Nat.zero_le (p.kItns - 1))
    dsimp only [runCycle, runCycleIter, runCycleStep] at hmono ⊢
    exact hmono.trans (F_incumbentFoldOpt_le_cand (hp_nPath hp) F _ _ k)
  | succ t =>
    have ht : t + 1 < p.kItns := by rw [← hj]; exact j.2
    have hle_j : t + 1 ≤ p.kItns - 1 := by omega
    have hmono := F_runCycleIter_vBest_antitone p hp F init rvInit rvSteps hle_j
    have hstep :
        F (runCycleIter p hp F init rvInit rvSteps (t + 1)).vBest ≤
          F (evalPath p hp F (runCycleIter p hp F init rvInit rvSteps t).xd
            (rvInit ⟨t + 1, ht⟩ k) (rvSteps ⟨t + 1, ht⟩ k)).yBest := by
      simp only [runCycleIter, ht, ↓reduceDIte, runCycleStep]
      exact F_incumbentFoldOpt_le_cand (hp_nPath hp) F _ _ k
    have hj_eq : j = ⟨t + 1, ht⟩ := Fin.ext hj
    rw [hj_eq]
    exact hmono.trans hstep

/-- Output of `Run RSS` (`runRss`): final distribution `xSol`, final incumbent `vSol`, final
objective `fSol`, cycle winners `pv`, and cycle objectives `pf`. -/
@[ext]
structure RunRssResult (p : RssParams) (n : ℕ) where
  /-- Final `0`-bit threshold distribution vector returned by the polishing cycle. -/
  xSol : Fin n → ℝ
  /-- Best binary vector returned by `Run RSS`. -/
  vSol : Fin n → Bool
  /-- Objective value `F vSol`. -/
  fSol : ℝ
  /-- Best binary vectors `PV` collected across the `nCyc` independent cycles. -/
  pv : Fin p.nCyc → Fin n → Bool
  /-- Objective values `PF` of the `nCyc` cycle winners. -/
  pf : Fin p.nCyc → ℝ

/-- Full 4-level `Run RSS` solver (`Multistage_framework_v2.tex`, lines 549–567): runs `p.nCyc`
independent `runCycle` calls from uniform initialization, computes
`xdPolish = iterEval (p.alpha / 10) p.learningRate pv (fun _ ↦ 1 / 2)`, and executes a final
polishing `runCycle` seeded with `(xdPolish, vBestCycles)`. -/
@[expose]
noncomputable def runRss {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ)
    (cycRvInit : Fin p.nCyc → Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (cycRvSteps : Fin p.nCyc → Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) →
      Fin p.nS2 → Fin n → ℝ)
    (finalRvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (finalRvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 →
      Fin n → ℝ) :
    RunRssResult p n :=
  let cycResults : Fin p.nCyc → RunCycleResult n := fun c ↦
    runCycle p hp F none (cycRvInit c) (cycRvSteps c)
  let pv : Fin p.nCyc → Fin n → Bool := fun c ↦ (cycResults c).vBest
  let vBestCycles := incumbentFoldOpt (hp_nCyc hp) F pv none
  let xdPolish := iterEval (p.alpha / 10) p.learningRate pv (fun _ ↦ 1 / 2)
  let finalRes := runCycle p hp F (some (xdPolish, vBestCycles)) finalRvInit finalRvSteps
  ⟨finalRes.xd, finalRes.vBest, F finalRes.vBest, pv, fun c ↦ F (pv c)⟩

/-- Unconditionally under `HasAdmissibleRssParams p`, the final distribution `xSol` of `runRss`
lies strictly inside the open unit cube `(0, 1)^n`. -/
theorem runRss_xSol_mem_Ioo {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ)
    (cycRvInit : Fin p.nCyc → Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (cycRvSteps : Fin p.nCyc → Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) →
      Fin p.nS2 → Fin n → ℝ)
    (finalRvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (finalRvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 →
      Fin n → ℝ)
    (k : Fin n) :
    (runRss p hp F cycRvInit cycRvSteps finalRvInit finalRvSteps).xSol k ∈ Set.Ioo (0 : ℝ) 1 := by
  refine runCycle_xd_mem_Ioo p hp F _ (fun xIn vIn hxy ↦ ?_) _ _ k
  injection hxy with hxy'
  have h1 : xIn = iterEval (p.alpha / 10) p.learningRate
      (fun c ↦ (runCycle p hp F none (cycRvInit c) (cycRvSteps c)).vBest) (fun _ ↦ 1 / 2) :=
    congrArg Prod.fst hxy'.symm
  rw [h1]
  have hα := hp_alpha hp
  have hα10 : p.alpha / 10 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hlam := hp_lam hp
  exact isUnitBoxVec_iterEval (hp_nCyc hp) hα10 ⟨hlam.1.le, hlam.2⟩ _
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)

/-- `runRss` returns a solution `vSol` whose objective is at most every cycle winner `pf c`. -/
theorem F_runRss_vSol_le_cycle {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ)
    (cycRvInit : Fin p.nCyc → Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (cycRvSteps : Fin p.nCyc → Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) →
      Fin p.nS2 → Fin n → ℝ)
    (finalRvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (finalRvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 →
      Fin n → ℝ)
    (c : Fin p.nCyc) :
    let res := runRss p hp F cycRvInit cycRvSteps finalRvInit finalRvSteps
    F res.vSol ≤ res.pf c := by
  dsimp only [runRss]
  exact (F_runCycle_vBest_le_init p hp F _ _ finalRvInit finalRvSteps).trans
    (F_incumbentFoldOpt_le_cand (hp_nCyc hp) F _ none c)

/-- `runRss` returns a solution `vSol` whose objective is at most every trial path winner inside
every cycle `c : Fin p.nCyc`. -/
theorem F_runRss_vSol_le_cyclePath {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ)
    (cycRvInit : Fin p.nCyc → Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (cycRvSteps : Fin p.nCyc → Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) →
      Fin p.nS2 → Fin n → ℝ)
    (finalRvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (finalRvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 →
      Fin n → ℝ)
    (c : Fin p.nCyc) (j : Fin p.kItns) (k : Fin p.nPath) :
    let xdJ := match j.1 with
      | 0 => (fun _ ↦ 1 / 2)
      | t + 1 => (runCycleIter p hp F none (cycRvInit c) (cycRvSteps c) t).xd
    F (runRss p hp F cycRvInit cycRvSteps finalRvInit finalRvSteps).vSol ≤
      F (evalPath p hp F xdJ (cycRvInit c j k) (cycRvSteps c j k)).yBest := by
  have h1 := F_runRss_vSol_le_cycle p hp F cycRvInit cycRvSteps finalRvInit finalRvSteps c
  have h2 := F_runCycle_vBest_le_path p hp F none (cycRvInit c) (cycRvSteps c) j k
  exact h1.trans h2

/-- `runRss` returns a solution `vSol` whose objective is at most every trial path winner in the
final polishing cycle. -/
theorem F_runRss_vSol_le_finalPath {n : ℕ} (p : RssParams) (hp : HasAdmissibleRssParams p)
    (F : (Fin n → Bool) → ℝ)
    (cycRvInit : Fin p.nCyc → Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (cycRvSteps : Fin p.nCyc → Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) →
      Fin p.nS2 → Fin n → ℝ)
    (finalRvInit : Fin p.kItns → Fin p.nPath → Fin p.nS1 → Fin n → ℝ)
    (finalRvSteps : Fin p.kItns → Fin p.nPath → Fin (p.pStep - 1) → Fin p.nS2 →
      Fin n → ℝ)
    (j : Fin p.kItns) (k : Fin p.nPath) :
    let res := runRss p hp F cycRvInit cycRvSteps finalRvInit finalRvSteps
    let xdPolish := iterEval (p.alpha / 10) p.learningRate res.pv (fun _ ↦ 1 / 2)
    let vBestCycles := incumbentFoldOpt (hp_nCyc hp) F res.pv none
    let xdJ := match j.1 with
      | 0 => xdPolish
      | t + 1 => (runCycleIter p hp F (some (xdPolish, vBestCycles))
          finalRvInit finalRvSteps t).xd
    F res.vSol ≤ F (evalPath p hp F xdJ (finalRvInit j k) (finalRvSteps j k)).yBest := by
  exact F_runCycle_vBest_le_path p hp F _ finalRvInit finalRvSteps j k

end Papers.arxiv_2609_10145
