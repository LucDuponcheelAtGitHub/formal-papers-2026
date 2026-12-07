module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "The Value of a Prompt: An
   LLM-Relative Kolmogorov-Complexity Approach", arXiv:2608.16438 (v2),
   https://arxiv.org/abs/2608.16438v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Core Autoregressive LLM and Extended-Logarithm Foundations

This module formalizes the autoregressive LLM model and Ionescu–Tulcea trajectory measure of
Section 2 of Rafael Pass, *"The Value of a Prompt: An
LLM-Relative Kolmogorov-Complexity Approach"* (`arXiv:2608.16438v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16438.negLog2ENNReal`, `exp2ENNRealFun`, `log2ENNRealFun`,
  `exp2ENNRealOrderIso`: base-2 negative logarithm, exponential, and order isomorphism
  `ℝ≥0∞ ≃o Set.Ici (1 : ℝ≥0∞)`.
* `Papers.arxiv_2608_16438.NextToken`, `eosToken`, `terminatedSeq`, `eosStoppingTime`,
  `emitsOutputEvent`: extended token alphabet `Γ = Σ ∪ {EOS}` (`Option Σ`) and trajectory
  termination events.
* `Papers.arxiv_2608_16438.llmStepKernel`, `llmTrajMeasure`, `AutoregressiveLLM`:
  autoregressive LLM with canonical Ionescu–Tulcea trajectory measure via
  `ProbabilityTheory.Kernel.trajMeasure`, almost-sure termination, and finite expected output
  length.
* `Papers.arxiv_2608_16438.AutoregressiveLLM.seqProb`, `seqPMF`,
  `trajMeasure_emitsOutputEvent`, `tsum_length_mul_seqProb_lt_top`: finite-sequence probability
  `P_M(x | y)`, trajectory equivalence, normalization (`PMF`), and finite
  expected length.

## Source correspondence

* `prompt_value_final.tex`, Definition `\label{def:llm}` and `\label{eq:seqprob}` (lines 478–505).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16438

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Base-2 extended-real / ENNReal helpers -/

/-- Extended non-negative base-2 negative logarithm `-log₂ p` taking values in `ℝ≥0∞`,
equal to `⊤` when `p = 0`, `0` when `p ≥ 1`, and `-log₂(p)` when `0 < p ≤ 1`. -/
noncomputable def negLog2ENNReal (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 0 then ⊤
  else if 1 ≤ p then 0
  else ENNReal.ofReal (-Real.logb 2 p.toReal)

theorem negLog2ENNReal_def (p : ℝ≥0∞) :
    negLog2ENNReal p =
      if p = 0 then ⊤
      else if 1 ≤ p then 0
      else ENNReal.ofReal (-Real.logb 2 p.toReal) := by
  rfl

@[simp]
theorem negLog2ENNReal_zero : negLog2ENNReal 0 = ⊤ := by
  simp [negLog2ENNReal]

@[simp]
theorem negLog2ENNReal_one : negLog2ENNReal 1 = 0 := by
  simp [negLog2ENNReal]

theorem negLog2ENNReal_of_ge_one {p : ℝ≥0∞} (hp : 1 ≤ p) : negLog2ENNReal p = 0 := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  simp [negLog2ENNReal, hp0, hp]

theorem negLog2ENNReal_eq_top_iff {p : ℝ≥0∞} : negLog2ENNReal p = ⊤ ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp0
    by_cases hp1 : 1 ≤ p
    · simp [negLog2ENNReal, hp0, hp1] at h
    · simp [negLog2ENNReal, hp0, hp1] at h
  · rintro rfl
    exact negLog2ENNReal_zero

theorem negLog2ENNReal_ne_top_iff {p : ℝ≥0∞} : negLog2ENNReal p ≠ ⊤ ↔ p ≠ 0 :=
  negLog2ENNReal_eq_top_iff.not

theorem negLog2ENNReal_of_pos_le_one {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : p ≤ 1) :
    negLog2ENNReal p = ENNReal.ofReal (-Real.logb 2 p.toReal) := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · simp
  · have hnot : ¬ (1 ≤ p) := not_le.mpr hlt
    simp [negLog2ENNReal, hp0, hnot]

theorem toReal_negLog2ENNReal {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : p ≤ 1) :
    (negLog2ENNReal p).toReal = -Real.logb 2 p.toReal := by
  rw [negLog2ENNReal_of_pos_le_one hp0 hp1]
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hle : p.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1
  have hlog_nonpos : Real.logb 2 p.toReal ≤ 0 :=
    Real.logb_nonpos (by norm_num) hpos.le hle
  exact ENNReal.toReal_ofReal (neg_nonneg.mpr hlog_nonpos)

theorem negLog2ENNReal_anti : Antitone negLog2ENNReal := by
  intro a b hab
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hb0 : b ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr ha0).trans_le hab)
    by_cases hb1 : 1 ≤ b
    · rw [negLog2ENNReal_of_ge_one hb1]
      exact bot_le
    · push Not at hb1
      have ha1 : a ≤ 1 := hab.trans hb1.le
      rw [negLog2ENNReal_of_pos_le_one ha0 ha1, negLog2ENNReal_of_pos_le_one hb0 hb1.le]
      apply ENNReal.ofReal_le_ofReal
      apply neg_le_neg
      have hb_top : b ≠ ⊤ := ne_top_of_lt hb1
      have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 (ne_top_of_le_ne_top hb_top hab)
      exact Real.logb_le_logb_of_le (by norm_num) ha_pos (ENNReal.toReal_mono hb_top hab)

/-- Base-2 exponentiation `x ↦ 2^x` on `ℝ≥0∞`, mapping `0 ↦ 1`, finite `x ↦ 2^(x.toReal)`,
and `⊤ ↦ ⊤`. -/
noncomputable def exp2ENNRealFun (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal ((2 : ℝ) ^ x.toReal)

theorem exp2ENNRealFun_def (x : ℝ≥0∞) :
    exp2ENNRealFun x = if x = ⊤ then ⊤ else ENNReal.ofReal ((2 : ℝ) ^ x.toReal) := by
  rfl

@[simp]
theorem exp2ENNRealFun_zero : exp2ENNRealFun 0 = 1 := by
  simp [exp2ENNRealFun]

@[simp]
theorem exp2ENNRealFun_top : exp2ENNRealFun ⊤ = ⊤ := by
  simp [exp2ENNRealFun]

theorem exp2ENNRealFun_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    exp2ENNRealFun x = ENNReal.ofReal ((2 : ℝ) ^ x.toReal) := by
  simp [exp2ENNRealFun, hx]

theorem exp2ENNRealFun_ofReal {r : ℝ} (hr : 0 ≤ r) :
    exp2ENNRealFun (ENNReal.ofReal r) = ENNReal.ofReal ((2 : ℝ) ^ r) := by
  simp [exp2ENNRealFun, ENNReal.toReal_ofReal hr]

theorem exp2ENNRealFun_coe_nnreal (r : ℝ≥0) :
    exp2ENNRealFun (r : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (r : ℝ)) := by
  simpa [ENNReal.ofReal_coe_nnreal] using exp2ENNRealFun_ofReal r.coe_nonneg

theorem exp2ENNRealFun_ne_top_iff {x : ℝ≥0∞} : exp2ENNRealFun x ≠ ⊤ ↔ x ≠ ⊤ := by
  by_cases hx : x = ⊤ <;> simp [exp2ENNRealFun, hx]

theorem one_le_exp2ENNRealFun (x : ℝ≥0∞) : 1 ≤ exp2ENNRealFun x := by
  by_cases hx : x = ⊤
  · simp [hx]
  · rw [exp2ENNRealFun_of_ne_top hx, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by norm_num) ENNReal.toReal_nonneg)

theorem exp2ENNRealFun_strictMono : StrictMono exp2ENNRealFun := by
  intro a b hab
  cases a with
  | top => exact (not_top_lt hab).elim
  | coe a =>
    cases b with
    | top =>
      rw [exp2ENNRealFun_coe_nnreal, exp2ENNRealFun_top]
      exact ENNReal.ofReal_lt_top
    | coe b =>
      rw [exp2ENNRealFun_coe_nnreal, exp2ENNRealFun_coe_nnreal]
      have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (b : ℝ) := by positivity
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
        (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) habR)

theorem exp2ENNRealFun_add (x y : ℝ≥0∞) :
    exp2ENNRealFun (x + y) = exp2ENNRealFun x * exp2ENNRealFun y := by
  cases x with
  | top =>
    have hy0 : exp2ENNRealFun y ≠ 0 :=
      ne_of_gt (zero_lt_one.trans_le (one_le_exp2ENNRealFun y))
    simp [ENNReal.top_mul hy0]
  | coe x =>
    cases y with
    | top =>
      have hx0 : exp2ENNRealFun (x : ℝ≥0∞) ≠ 0 :=
        ne_of_gt (zero_lt_one.trans_le (one_le_exp2ENNRealFun _))
      simp [ENNReal.mul_top hx0]
    | coe y =>
      rw [← ENNReal.coe_add, exp2ENNRealFun_coe_nnreal, exp2ENNRealFun_coe_nnreal,
        exp2ENNRealFun_coe_nnreal, NNReal.coe_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]

/-- Base-2 logarithm `y ↦ log₂ y` on `ℝ≥0∞`, mapping `[0, 1] ↦ 0`, finite `y ≥ 1 ↦ log₂ y`,
and `⊤ ↦ ⊤`. -/
noncomputable def log2ENNRealFun (y : ℝ≥0∞) : ℝ≥0∞ :=
  if y = ⊤ then ⊤
  else if y ≤ 1 then 0
  else ENNReal.ofReal (Real.logb 2 y.toReal)

theorem log2ENNRealFun_def (y : ℝ≥0∞) :
    log2ENNRealFun y =
      if y = ⊤ then ⊤
      else if y ≤ 1 then 0
      else ENNReal.ofReal (Real.logb 2 y.toReal) := by
  rfl

@[simp]
theorem log2ENNRealFun_top : log2ENNRealFun ⊤ = ⊤ := by
  simp [log2ENNRealFun]

@[simp]
theorem log2ENNRealFun_one : log2ENNRealFun 1 = 0 := by
  simp [log2ENNRealFun]

@[simp]
theorem log2ENNRealFun_zero : log2ENNRealFun 0 = 0 := by
  simp [log2ENNRealFun]

theorem log2ENNRealFun_ofReal {r : ℝ} (hr : 1 ≤ r) :
    log2ENNRealFun (ENNReal.ofReal r) = ENNReal.ofReal (Real.logb 2 r) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · have htop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
    have hle1 : ¬ (ENNReal.ofReal r ≤ 1) := by
      rw [not_le]
      simpa using (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hlt)).mpr hlt
    simp [log2ENNRealFun, htop, hle1, ENNReal.toReal_ofReal (zero_le_one.trans hr)]

theorem log2ENNRealFun_exp2ENNRealFun (x : ℝ≥0∞) :
    log2ENNRealFun (exp2ENNRealFun x) = x := by
  cases x with
  | top => simp
  | coe x =>
    rw [exp2ENNRealFun_coe_nnreal]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (x : ℝ) := Real.one_le_rpow (by norm_num) x.coe_nonneg
    rw [log2ENNRealFun_ofReal hge1, Real.logb_rpow (by norm_num) (by norm_num),
      ENNReal.ofReal_coe_nnreal]

theorem exp2ENNRealFun_log2ENNRealFun {y : ℝ≥0∞} (hy : 1 ≤ y) :
    exp2ENNRealFun (log2ENNRealFun y) = y := by
  cases y with
  | top => simp
  | coe y =>
    have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    rw [← ENNReal.ofReal_coe_nnreal, log2ENNRealFun_ofReal hyR]
    have hlog : 0 ≤ Real.logb 2 (y : ℝ) := Real.logb_nonneg (by norm_num) hyR
    rw [exp2ENNRealFun_ofReal hlog, Real.rpow_logb (by norm_num) (by norm_num)
      (zero_lt_one.trans_le hyR)]

/-- Order isomorphism `x ↦ 2^x` from `[0, ∞]` (`ℝ≥0∞`) onto `{y : ℝ≥0∞ // 1 ≤ y}`. -/
noncomputable def exp2ENNRealOrderIso : ℝ≥0∞ ≃o Set.Ici (1 : ℝ≥0∞) where
  toFun x := ⟨exp2ENNRealFun x, one_le_exp2ENNRealFun x⟩
  invFun y := log2ENNRealFun y.1
  left_inv x := log2ENNRealFun_exp2ENNRealFun x
  right_inv y := Subtype.ext (exp2ENNRealFun_log2ENNRealFun y.2)
  map_rel_iff' := by
    intro a b
    exact exp2ENNRealFun_strictMono.le_iff_le

@[simp]
theorem exp2ENNRealOrderIso_apply_coe (x : ℝ≥0∞) :
    (exp2ENNRealOrderIso x : ℝ≥0∞) = exp2ENNRealFun x := by
  rfl

@[simp]
theorem exp2ENNRealOrderIso_symm_apply (y : Set.Ici (1 : ℝ≥0∞)) :
    exp2ENNRealOrderIso.symm y = log2ENNRealFun y.1 := by
  rfl

theorem exp2ENNRealFun_negLog2ENNReal_add_log2 {p c : ℝ≥0∞} (hp : p ≤ 1) (hc1 : 1 ≤ c) :
    exp2ENNRealFun (negLog2ENNReal p + log2ENNRealFun c) = c / p := by
  by_cases hp0 : p = 0
  · subst hp0
    have hc0 : c ≠ 0 := ne_of_gt (zero_lt_one.trans_le hc1)
    simp [ENNReal.div_zero hc0]
  · rw [exp2ENNRealFun_add, exp2ENNRealFun_log2ENNRealFun hc1,
      negLog2ENNReal_of_pos_le_one hp0 hp]
    have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hp_le1 : p.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
    have hlog_nonneg : 0 ≤ -Real.logb 2 p.toReal :=
      neg_nonneg.mpr (Real.logb_nonpos (by norm_num) hp_pos.le hp_le1)
    rw [exp2ENNRealFun_ofReal hlog_nonneg, Real.rpow_neg (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hp_pos,
      ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_toReal hp_top, div_eq_mul_inv, mul_comm]

/-! ### Extended token alphabet `Γ = Σ ∪ {EOS}` and trajectory stopping -/

/-- Extended token alphabet `Γ = Σ ∪ {EOS}` modeled by `Option Σ`, where `none` represents
the distinguished end-of-sequence token `EOS ∉ Σ` and `some a` represents `a ∈ Σ`. -/
abbrev NextToken (Sigma : Type*) : Type _ := Option Sigma

/-- The distinguished end-of-sequence token `EOS ∈ Γ`. -/
abbrev eosToken {Sigma : Type*} : NextToken Sigma := none

/-- Terminated output sequence `\bar x = x EOS` in `List (NextToken Σ)`. -/
def terminatedSeq {Sigma : Type*} (x : List Sigma) : List (NextToken Sigma) :=
  x.map some ++ [none]

theorem terminatedSeq_def {Sigma : Type*} (x : List Sigma) :
    terminatedSeq x = x.map some ++ [none] := by
  rfl

@[simp]
theorem length_terminatedSeq {Sigma : Type*} (x : List Sigma) :
    (terminatedSeq x).length = x.length + 1 := by
  simp [terminatedSeq]

theorem terminatedSeq_injective {Sigma : Type*} :
    Function.Injective (terminatedSeq (Sigma := Sigma)) := by
  intro x y h
  rw [terminatedSeq, terminatedSeq, List.append_cancel_right_eq] at h
  exact (List.map_injective_iff.mpr (Option.some_injective Sigma)) h

/-- Prefix of non-`EOS` tokens emitted strictly before step `n` along an infinite trajectory
`ω : ℕ → NextToken Σ`: if `EOS` occurred at some index `< n`, no further tokens are added. -/
def activePrefix {Sigma : Type*} : ℕ → (ℕ → NextToken Sigma) → List Sigma
  | 0, _ => []
  | n + 1, ω =>
    if ∀ i < n, ω i ≠ none then
      match ω n with
      | some a => activePrefix n ω ++ [a]
      | none => activePrefix n ω
    else activePrefix n ω

@[simp]
theorem activePrefix_zero {Sigma : Type*} (ω : ℕ → NextToken Sigma) :
    activePrefix 0 ω = [] := by
  rfl

theorem activePrefix_succ {Sigma : Type*} (n : ℕ) (ω : ℕ → NextToken Sigma) :
    activePrefix (n + 1) ω =
      if ∀ i < n, ω i ≠ none then
        match ω n with
        | some a => activePrefix n ω ++ [a]
        | none => activePrefix n ω
      else activePrefix n ω := by
  rfl

theorem activePrefix_dependsOn_lt {Sigma : Type*} :
    ∀ (n : ℕ) {ω₁ ω₂ : ℕ → NextToken Sigma},
      (∀ i < n, ω₁ i = ω₂ i) → activePrefix n ω₁ = activePrefix n ω₂
  | 0, _, _, _ => rfl
  | n + 1, ω₁, ω₂, h => by
    have ih := activePrefix_dependsOn_lt n (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    have hall : (∀ i < n, ω₁ i ≠ none) ↔ (∀ i < n, ω₂ i ≠ none) :=
      forall₂_congr fun i hi ↦ by rw [h i (Nat.lt_succ_of_lt hi)]
    have hωn := h n (Nat.lt_succ_self n)
    simp only [activePrefix_succ, ih, hall, hωn]

theorem activePrefix_of_forall_some {Sigma : Type*} (x : List Sigma)
    (ω : ℕ → NextToken Sigma) (h : ∀ i : Fin x.length, ω i.1 = some (x.get i)) :
    activePrefix x.length ω = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    rw [List.length_append, List.length_singleton]
    have ih' : activePrefix xs.length ω = xs := by
      apply ih
      intro i
      have hi : i.1 < (xs ++ [a]).length := by simp [Nat.lt_succ_of_lt i.2]
      simpa [List.getElem_append_left i.2] using h ⟨i.1, hi⟩
    have hall : ∀ i < xs.length, ω i ≠ none := by
      intro i hi
      have hi' : i < (xs ++ [a]).length := by simp [Nat.lt_succ_of_lt hi]
      rw [h ⟨i, hi'⟩]
      exact Option.some_ne_none _
    have hlast : ω xs.length = some a := by
      have hlen : xs.length < (xs ++ [a]).length := by simp
      simpa using h ⟨xs.length, hlen⟩
    rw [activePrefix_succ, ite_eq_left_iff.mpr fun hnot ↦ (hnot hall).elim, hlast, ih']

/-- First emission time of `EOS` (`none`) along an infinite token trajectory `ω : ℕ → NextToken Σ`,
valued in `ℕ∞` (`⊤` if `EOS` is never emitted). -/
noncomputable def eosStoppingTime {Sigma : Type*} (ω : ℕ → NextToken Sigma) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ ω k = none}

theorem eosStoppingTime_def {Sigma : Type*} (ω : ℕ → NextToken Sigma) :
    eosStoppingTime ω = sInf {n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ ω k = none} := by
  rfl

theorem eosStoppingTime_eq_top_iff {Sigma : Type*} {ω : ℕ → NextToken Sigma} :
    eosStoppingTime ω = ⊤ ↔ ∀ k : ℕ, ω k ≠ none := by
  rw [eosStoppingTime, sInf_eq_top]
  constructor
  · intro h k hk
    have := h (k : ℕ∞) ⟨k, rfl, hk⟩
    exact ENat.natCast_ne_top k this
  · rintro h n ⟨k, rfl, hk⟩
    exact (h k hk).elim

theorem eosStoppingTime_ne_top_iff {Sigma : Type*} {ω : ℕ → NextToken Sigma} :
    eosStoppingTime ω ≠ ⊤ ↔ ∃ k : ℕ, ω k = none := by
  rw [Ne, eosStoppingTime_eq_top_iff]
  push Not
  rfl

theorem eosStoppingTime_eq_coe_iff {Sigma : Type*} {ω : ℕ → NextToken Sigma} {n : ℕ} :
    eosStoppingTime ω = (n : ℕ∞) ↔ ω n = none ∧ ∀ i < n, ω i ≠ none := by
  classical
  constructor
  · intro h
    have hne : eosStoppingTime ω ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top n
    obtain ⟨k, hk⟩ := eosStoppingTime_ne_top_iff.mp hne
    let m := Nat.find (⟨k, hk⟩ : ∃ j, ω j = none)
    have hm_none : ω m = none := Nat.find_spec (⟨k, hk⟩ : ∃ j, ω j = none)
    have hm_min : ∀ i < m, ω i ≠ none := fun i hi ↦ Nat.find_min (⟨k, hk⟩ : ∃ j, ω j = none) hi
    have hle : eosStoppingTime ω ≤ (m : ℕ∞) := sInf_le ⟨m, rfl, hm_none⟩
    have hge : (m : ℕ∞) ≤ eosStoppingTime ω := by
      refine le_sInf ?_
      rintro _ ⟨j, rfl, hj⟩
      exact_mod_cast Nat.find_min' (⟨k, hk⟩ : ∃ j, ω j = none) hj
    have heq : (m : ℕ∞) = (n : ℕ∞) := le_antisymm (hge.trans_eq h) (h ▸ hle)
    have hmn : m = n := ENat.natCast_inj.mp heq
    subst hmn
    exact ⟨hm_none, hm_min⟩
  · rintro ⟨hn, hlt⟩
    apply le_antisymm
    · exact sInf_le ⟨n, rfl, hn⟩
    · refine le_sInf ?_
      rintro _ ⟨j, rfl, hj⟩
      by_contra hnj
      rw [not_le] at hnj
      exact hlt j (ENat.natCast_lt_natCast.mp hnj) hj

/-- Event in trajectory space `(ℕ → NextToken Σ)` that the autoregressive trajectory emits exact
output `x ∈ Σ*` followed immediately by `EOS`. -/
def emitsOutputEvent {Sigma : Type*} (x : List Sigma) : Set (ℕ → NextToken Sigma) :=
  {ω | (∀ i : Fin x.length, ω i.1 = some (x.get i)) ∧ ω x.length = none}

theorem emitsOutputEvent_def {Sigma : Type*} (x : List Sigma) :
    emitsOutputEvent x =
      {ω | (∀ i : Fin x.length, ω i.1 = some (x.get i)) ∧ ω x.length = none} := by
  rfl

private theorem disjoint_emitsOutputEvent_of_le {Sigma : Type*} {x y : List Sigma} (hxy : x ≠ y)
    (hlen : x.length ≤ y.length) :
    Disjoint (emitsOutputEvent x) (emitsOutputEvent y) := by
  rw [Set.disjoint_left]
  intro ω ⟨hx1, hx2⟩ ⟨hy1, _⟩
  rcases eq_or_lt_of_le hlen with heq | hlt
  · apply hxy
    apply List.ext_get heq
    intro i hi1 hi2
    exact Option.some_injective _ ((hx1 ⟨i, hi1⟩).symm.trans (hy1 ⟨i, hi2⟩))
  · have hy_some := hy1 ⟨x.length, hlt⟩
    rw [hx2] at hy_some
    cases hy_some

theorem pairwise_disjoint_emitsOutputEvent {Sigma : Type*} :
    Pairwise (Disjoint on (emitsOutputEvent (Sigma := Sigma))) := by
  intro x y hxy
  rw [Function.onFun]
  rcases le_total x.length y.length with hle | hge
  · exact disjoint_emitsOutputEvent_of_le hxy hle
  · exact (disjoint_emitsOutputEvent_of_le hxy.symm hge).symm

theorem iUnion_emitsOutputEvent_of_length {Sigma : Type*} (n : ℕ) :
    (⋃ (x : List Sigma) (_ : x.length = n), emitsOutputEvent x) =
      {ω | eosStoppingTime ω = (n : ℕ∞)} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, eosStoppingTime_eq_coe_iff]
  constructor
  · rintro ⟨x, rfl, hx1, hx2⟩
    refine ⟨hx2, fun i hi ↦ ?_⟩
    rw [hx1 ⟨i, hi⟩]
    exact Option.some_ne_none _
  · rintro ⟨hn, hlt⟩
    have hsome : ∀ i : Fin n, ∃ a : Sigma, ω i.1 = some a := by
      intro i
      cases hω : ω i.1 with
      | none => exact (hlt i.1 i.2 hω).elim
      | some a => exact ⟨a, rfl⟩
    choose f hf using hsome
    refine ⟨List.ofFn f, List.length_ofFn, ?_, ?_⟩
    · intro i
      have hi : i.1 < n := by simpa using i.2
      simpa using hf ⟨i.1, hi⟩
    · simpa using hn

/-! ### Autoregressive LLMs via Ionescu–Tulcea Trajectory Measures -/

section TrajectoryKernel

/-- Prefix of active tokens reconstructed from a finite trajectory prefix `u : Π i : Iic n, Γ`. -/
def activePrefixIic {Sigma : Type*} :
    (n : ℕ) → (Π _i : Finset.Iic n, NextToken Sigma) → List Sigma
  | 0, u =>
    match u ⟨0, Finset.mem_Iic.mpr le_rfl⟩ with
    | some a => [a]
    | none => []
  | n + 1, u =>
    let prev := activePrefixIic n
      (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ NextToken Sigma) (Nat.le_succ n) u)
    if ∀ i : Fin (n + 1),
        u ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Nat.le_of_lt_succ i.2))⟩ ≠ none then
      match u ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ with
      | some a => prev ++ [a]
      | none => prev
    else prev

theorem activePrefixIic_frestrictLe {Sigma : Type*} (n : ℕ) (ω : ℕ → NextToken Sigma) :
    activePrefixIic n (Preorder.frestrictLe n ω) = activePrefix (n + 1) ω := by
  induction n with
  | zero =>
    rw [activePrefix_succ, activePrefix_zero]
    have h0 : ∀ i < 0, ω i ≠ none := fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h0).elim]
    cases hω : ω 0 <;> simp [activePrefixIic, Preorder.frestrictLe, hω]
  | succ n ih =>
    rw [activePrefix_succ]
    have hrestrict :
        Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ NextToken Sigma) (Nat.le_succ n)
          (Preorder.frestrictLe (n + 1) ω) = Preorder.frestrictLe n ω := by
      ext ⟨i, hi⟩
      rfl
    have hall :
        (∀ i : Fin (n + 1),
          Preorder.frestrictLe (n + 1) ω
            ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Nat.le_of_lt_succ i.2))⟩ ≠ none) ↔
        (∀ i < n + 1, ω i ≠ none) := by
      constructor
      · intro h i hi
        exact h ⟨i, hi⟩
      · intro h ⟨i, hi⟩
        exact h i hi
    by_cases hcond : ∀ i < n + 1, ω i ≠ none
    · have hcond' := hall.mpr hcond
      dsimp only [activePrefixIic]
      rw [hrestrict, ih, ite_eq_left_iff.mpr fun hn ↦ (hn hcond').elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim]
      rfl
    · have hcond' : ¬ ∀ i : Fin (n + 1),
          Preorder.frestrictLe (n + 1) ω
            ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Nat.le_of_lt_succ i.2))⟩ ≠ none :=
        mt hall.mp hcond
      dsimp only [activePrefixIic]
      rw [hrestrict, ih, ite_eq_right_iff.mpr fun hp ↦ (hcond' hp).elim,
        ite_eq_right_iff.mpr fun hp ↦ (hcond hp).elim]

section WithDiscreteMeasurable

variable {Sigma : Type*} [Fintype Sigma]

/-- Markov transition kernel at step `n` for next-token probabilities `nextProb` in context `y`. -/
noncomputable def llmStepKernel (nextProb : List Sigma → PMF (NextToken Sigma)) (y : List Sigma)
    (n : ℕ) :
    @Kernel (Π _i : Finset.Iic n, NextToken Sigma) (NextToken Sigma)
      (let _ : MeasurableSpace (NextToken Sigma) := ⊤; inferInstance) ⊤ :=
  let _ : MeasurableSpace (NextToken Sigma) := ⊤
  have _ : DiscreteMeasurableSpace (NextToken Sigma) := ⟨fun _ ↦ trivial⟩
  Kernel.ofFunOfCountable fun u ↦
    if ∀ i : Fin (n + 1),
        u ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩ ≠ none then
      (nextProb (y ++ activePrefixIic n u)).toMeasure
    else
      Measure.dirac none

theorem llmStepKernel_apply (nextProb : List Sigma → PMF (NextToken Sigma)) (y : List Sigma)
    (n : ℕ) (u : Π _i : Finset.Iic n, NextToken Sigma) :
    llmStepKernel nextProb y n u =
      (let _ : MeasurableSpace (NextToken Sigma) := ⊤
       if ∀ i : Fin (n + 1),
           u ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩ ≠ none then
         (nextProb (y ++ activePrefixIic n u)).toMeasure
       else
         Measure.dirac none) := by
  rfl

instance instIsMarkovKernelLLMStep (nextProb : List Sigma → PMF (NextToken Sigma))
    (y : List Sigma) (n : ℕ) : IsMarkovKernel (llmStepKernel nextProb y n) := by
  let _ : MeasurableSpace (NextToken Sigma) := ⊤
  constructor
  intro u
  rw [llmStepKernel_apply]
  dsimp only
  split_ifs
  · infer_instance
  · infer_instance

/-- Canonical Ionescu–Tulcea trajectory probability measure on `ℕ → NextToken Σ` generated by
repeatedly sampling `nextProb` starting from context `y` (absorbing at `EOS` once emitted). -/
noncomputable def llmTrajMeasure (nextProb : List Sigma → PMF (NextToken Sigma))
    (y : List Sigma) :
    @Measure (ℕ → NextToken Sigma)
      (let _ : MeasurableSpace (NextToken Sigma) := ⊤; inferInstance) :=
  let _ : MeasurableSpace (NextToken Sigma) := ⊤
  Kernel.trajMeasure (X := fun _ ↦ NextToken Sigma) (nextProb y).toMeasure
    (llmStepKernel nextProb y)

theorem llmTrajMeasure_def (nextProb : List Sigma → PMF (NextToken Sigma)) (y : List Sigma) :
    llmTrajMeasure nextProb y =
      (let _ : MeasurableSpace (NextToken Sigma) := ⊤
       Kernel.trajMeasure (X := fun _ ↦ NextToken Sigma) (nextProb y).toMeasure
         (llmStepKernel nextProb y)) := by
  rfl

instance instIsProbabilityMeasureLLMTraj (nextProb : List Sigma → PMF (NextToken Sigma))
    (y : List Sigma) : IsProbabilityMeasure (llmTrajMeasure nextProb y) := by
  let _ : MeasurableSpace (NextToken Sigma) := ⊤
  rw [llmTrajMeasure_def]
  infer_instance

end WithDiscreteMeasurable

end TrajectoryKernel

/-- An **autoregressive LLM** over a finite token alphabet `Sigma`:
for every context `c ∈ Sigma*`, `nextProb c` is a probability distribution over
`Γ = Sigma ∪ {EOS}`, satisfying *proper termination*: for every context `y`, repeated next-token
sampling under the canonical Ionescu–Tulcea trajectory measure emits `EOS` almost surely, with
finite expected number of tokens emitted before termination. -/
structure AutoregressiveLLM (Sigma : Type*) [Fintype Sigma] where
  /-- Next-token probability mass function `P_M(· | c) ∈ Δ(Γ)` for each context `c ∈ Σ*`. -/
  nextProb : List Sigma → PMF (NextToken Sigma)
  /-- Almost-sure emission of `EOS` under repeated next-token sampling in every context `y`. -/
  ae_terminates : ∀ y : List Sigma,
    let _ : MeasurableSpace (NextToken Sigma) := ⊤
    have _ : DiscreteMeasurableSpace (NextToken Sigma) := ⟨fun _ ↦ trivial⟩
    ∀ᵐ ω ∂llmTrajMeasure nextProb y, eosStoppingTime ω < ⊤
  /-- Finite expected number of tokens before `EOS` in every context `y`. -/
  expected_tokens_lt_top : ∀ y : List Sigma,
    let _ : MeasurableSpace (NextToken Sigma) := ⊤
    have _ : DiscreteMeasurableSpace (NextToken Sigma) := ⟨fun _ ↦ trivial⟩
    (∫⁻ ω, (eosStoppingTime ω : ℝ≥0∞) ∂llmTrajMeasure nextProb y) < ⊤

namespace AutoregressiveLLM

section SeqProbNoFintype

variable {Sigma : Type*}

private theorem measurableSet_emitsOutputEvent_aux [MeasurableSpace (NextToken Sigma)]
    [DiscreteMeasurableSpace (NextToken Sigma)] (x : List Sigma) :
    MeasurableSet (emitsOutputEvent x) := by
  have heq : emitsOutputEvent x =
      (⋂ i : Fin x.length, (fun ω : ℕ → NextToken Sigma ↦ ω i.1) ⁻¹' {some (x.get i)}) ∩
        ((fun ω : ℕ → NextToken Sigma ↦ ω x.length) ⁻¹' {none}) := by
    ext ω
    simp [emitsOutputEvent]
  rw [heq]
  refine (MeasurableSet.iInter fun i : Fin x.length ↦ ?_).inter ?_
  · exact measurable_pi_apply i.1 MeasurableSet.of_discrete
  · exact measurable_pi_apply x.length MeasurableSet.of_discrete

end SeqProbNoFintype

variable {Sigma : Type*} [Fintype Sigma] (M : AutoregressiveLLM Sigma)

/-- Probability `P_M(x | y)` of generating finite output `x = (x_1,…,x_n)`
followed by `EOS` in context `y`:
`P_M(x | y) = (∏_{i=1}^n P_M(x_i | y x_{<i})) · P_M(EOS | y x)`. -/
noncomputable def seqProb (y x : List Sigma) : ℝ≥0∞ :=
  (∏ i : Fin x.length, M.nextProb (y ++ x.take i.1) (some (x.get i))) *
    M.nextProb (y ++ x) none

theorem seqProb_def (y x : List Sigma) :
    M.seqProb y x =
      (∏ i : Fin x.length, M.nextProb (y ++ x.take i.1) (some (x.get i))) *
        M.nextProb (y ++ x) none := by
  rfl

@[simp]
theorem seqProb_nil (y : List Sigma) :
    M.seqProb y [] = M.nextProb y none := by
  simp [seqProb]

theorem seqProb_cons (y : List Sigma) (a : Sigma) (xs : List Sigma) :
    M.seqProb y (a :: xs) =
      M.nextProb y (some a) * M.seqProb (y ++ [a]) xs := by
  rw [seqProb, seqProb]
  let e : Fin (xs.length + 1) ≃ Fin (a :: xs).length := finCongr rfl
  rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
  have hhead :
      M.nextProb (y ++ (a :: xs).take (e 0).1) (some ((a :: xs).get (e 0))) =
        M.nextProb y (some a) := by
    simp [e]
  have htail :
      (∏ i : Fin xs.length,
          M.nextProb (y ++ (a :: xs).take (e i.succ).1) (some ((a :: xs).get (e i.succ)))) =
        ∏ i : Fin xs.length,
          M.nextProb ((y ++ [a]) ++ xs.take i.1) (some (xs.get i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [e, List.append_assoc]
  have hend : M.nextProb (y ++ (a :: xs)) none = M.nextProb ((y ++ [a]) ++ xs) none := by
    simp [List.append_assoc]
  rw [hhead, htail, hend, mul_assoc]

theorem seqProb_append_singleton (y xs : List Sigma) (a : Sigma) :
    M.seqProb y (xs ++ [a]) =
      (∏ i : Fin xs.length, M.nextProb (y ++ xs.take i.1) (some (xs.get i))) *
        M.nextProb (y ++ xs) (some a) * M.nextProb (y ++ xs ++ [a]) none := by
  rw [seqProb]
  have hlen : (xs ++ [a]).length = xs.length + 1 := by simp
  let e : Fin (xs.length + 1) ≃ Fin (xs ++ [a]).length := finCongr hlen.symm
  rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
  simp only [List.append_assoc]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : i.1 < xs.length := i.2
    simp [e, List.take_append_of_le_length hi.le, List.getElem_append_left hi]
  · simp [e, List.take_append_of_le_length (le_refl xs.length)]

/-- Unprompted output probability `P_M(x) := P_M(x | ε)` (`ε = []`). -/
noncomputable def unpromptedProb (x : List Sigma) : ℝ≥0∞ :=
  M.seqProb [] x

theorem unpromptedProb_def :
    M.unpromptedProb = M.seqProb [] := by
  rfl

@[simp]
theorem unpromptedProb_apply (x : List Sigma) :
    M.unpromptedProb x = M.seqProb [] x := by
  rfl

section TrajBridge

private local instance instMeasNext : MeasurableSpace (NextToken Sigma) := ⊤
private local instance instDiscMeasNext : DiscreteMeasurableSpace (NextToken Sigma) :=
  ⟨fun _ ↦ trivial⟩

/-- Prefix probability `(∏_{i < n} P_M(x_i | y x_{<i}))` before emitting `EOS`. -/
private noncomputable def prefixProb (y x : List Sigma) : ℝ≥0∞ :=
  ∏ i : Fin x.length, M.nextProb (y ++ x.take i.1) (some (x.get i))

private theorem exists_append_singleton_of_length_succ {α : Type*} :
    ∀ (xs : List α) {m : ℕ}, xs.length = m + 1 →
      ∃ (init : List α) (last : α), xs = init ++ [last]
  | [], _, h => by simp at h
  | x :: xs, m, h => by
    rcases xs with _ | ⟨y, ys⟩
    · exact ⟨[], x, rfl⟩
    · have hlen : (y :: ys).length = m := by simpa using h
      rcases m with _ | m'
      · simp at hlen
      · obtain ⟨init, last, heq⟩ := exists_append_singleton_of_length_succ (y :: ys) hlen
        exact ⟨x :: init, last, by simp [heq]⟩

private theorem partialTraj_singleton_some (y : List Sigma) :
    ∀ (m : ℕ) (xs : List Sigma) (hlen : xs.length = m + 1),
      ((llmTrajMeasure M.nextProb y).map (Preorder.frestrictLe m))
        {u : Π _i : Finset.Iic m, NextToken Sigma |
          ∀ j : Fin (m + 1),
            u ⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩ =
              some (xs.get ⟨j.1, hlen.symm ▸ j.2⟩)} =
        prefixProb M y xs
  | 0, xs, hlen => by
    rcases xs with _ | ⟨a, _ | _⟩
    · simp at hlen
    · have htraj :
          ((llmTrajMeasure M.nextProb y).map (Preorder.frestrictLe 0)) =
            (M.nextProb y).toMeasure.map
              (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ NextToken Sigma)).symm := by
        rw [llmTrajMeasure_def]
        dsimp only
        rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
          Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
      rw [htraj, Measure.map_apply (MeasurableEquiv.measurable _) MeasurableSet.of_discrete]
      simp only [List.get_eq_getElem]
      have hset' :
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ NextToken Sigma)).symm ⁻¹'
            {u : Π _i : Finset.Iic 0, NextToken Sigma |
              ∀ j : Fin 1,
                u ⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩ =
                  some ([a][j.1]'(hlen.symm ▸ j.2))} = {some a} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h; simpa [MeasurableEquiv.piUnique] using h 0
        · intro h j; fin_cases j; simpa [MeasurableEquiv.piUnique] using h
      rw [hset', (M.nextProb y).toMeasure_apply_singleton (some a) MeasurableSet.of_discrete]
      simp [prefixProb]
    · simp at hlen
  | m + 1, xs, hlen => by
    obtain ⟨init, last, rfl⟩ := exists_append_singleton_of_length_succ xs hlen
    have hinit_len : init.length = m + 1 := by simpa using hlen
    have ih := partialTraj_singleton_some y m init hinit_len
    let u₀ : Π i : Finset.Iic m, NextToken Sigma := fun i ↦
      some (init.get ⟨i.1, hinit_len.symm ▸ Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩)
    have hstep :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ ↦ NextToken Sigma)
        (μ₀ := (M.nextProb y).toMeasure) (κ := llmStepKernel M.nextProb y) (a := m)
    let S : Set (Π _i : Finset.Iic (m + 1), NextToken Sigma) :=
      {u | ∀ j : Fin (m + 2),
        u ⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩ =
          some ((init ++ [last]).get ⟨j.1, hlen.symm ▸ j.2⟩)}
    let ePair : (Π _i : Finset.Iic (m + 1), NextToken Sigma) →
        (Π _i : Finset.Iic m, NextToken Sigma) × NextToken Sigma :=
      fun u ↦
        (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ NextToken Sigma) (Nat.le_succ m) u,
          u ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩)
    have hePair_comp :
        (fun ω : ℕ → NextToken Sigma ↦ (Preorder.frestrictLe m ω, ω (m + 1))) =
          ePair ∘ Preorder.frestrictLe (m + 1) := rfl
    have hS_eq : S = ePair ⁻¹' ({u₀} ×ˢ {some last}) := by
      ext u
      simp only [S, ePair, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
        Set.mem_singleton_iff]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · funext ⟨i, hi⟩
          have hi' : i < m + 1 := Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)
          have h1 := h ⟨i, Nat.lt_succ_of_lt hi'⟩
          simpa [u₀, Preorder.frestrictLe₂,
            List.getElem_append_left (hinit_len.symm ▸ hi')] using h1
        · have h2 := h ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
          simpa [hinit_len] using h2
      · rintro ⟨hu, hlast⟩ ⟨j, hj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · have h1 := congr_fun hu ⟨j, Finset.mem_Iic.mpr (Nat.le_of_lt_succ hlt)⟩
          simpa [u₀, Preorder.frestrictLe₂,
            List.getElem_append_left (hinit_len.symm ▸ hlt)] using h1
        · simpa [hinit_len] using hlast
    have hlhs :
        ((llmTrajMeasure M.nextProb y).map (Preorder.frestrictLe (m + 1))) S =
          (((llmTrajMeasure M.nextProb y).map (Preorder.frestrictLe m)) ⊗ₘ
            llmStepKernel M.nextProb y m) ({u₀} ×ˢ {some last}) := by
      rw [hS_eq, ← Measure.map_apply (measurable_of_countable ePair) MeasurableSet.of_discrete,
        Measure.map_map (measurable_of_countable ePair)
          (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ NextToken Sigma) (m + 1)),
        ← hePair_comp, llmTrajMeasure_def]
      dsimp only
      exact congr_arg (fun ν ↦ ν ({u₀} ×ˢ {some last})) hstep.symm
    rw [hlhs, Measure.compProd_apply_prod MeasurableSet.of_discrete MeasurableSet.of_discrete,
      lintegral_singleton]
    have hu₀_set :
        ({u₀} : Set (Π _i : Finset.Iic m, NextToken Sigma)) =
          {u | ∀ j : Fin (m + 1),
            u ⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩ =
              some (init.get ⟨j.1, hinit_len.symm ▸ j.2⟩)} := by
      ext u
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl j; rfl
      · intro h
        funext ⟨i, hi⟩
        exact h ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)⟩
    rw [hu₀_set, ih]
    have hu₀_some :
        ∀ i : Fin (m + 1),
          u₀ ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩ ≠ none :=
      fun _ ↦ Option.some_ne_none _
    let ω₀ : ℕ → NextToken Sigma := fun k ↦
      if hk : k < init.length then some (init.get ⟨k, hk⟩) else none
    have hrestrict_ω₀ : Preorder.frestrictLe m ω₀ = u₀ := by
      funext ⟨i, hi⟩
      have hi' : i < init.length := hinit_len.symm ▸ Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)
      simp [ω₀, hi', u₀]
    have hact : activePrefixIic m u₀ = init := by
      rw [← hrestrict_ω₀, activePrefixIic_frestrictLe, ← hinit_len]
      apply activePrefix_of_forall_some
      intro i
      simp [ω₀, i.2]
    have hkern :
        llmStepKernel M.nextProb y m u₀ {some last} = M.nextProb (y ++ init) (some last) := by
      rw [llmStepKernel_apply]
      dsimp only
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hu₀_some).elim, hact,
        (M.nextProb (y ++ init)).toMeasure_apply_singleton (some last) MeasurableSet.of_discrete]
    rw [hkern, prefixProb, prefixProb, mul_comm]
    have hlen' : (init ++ [last]).length = init.length + 1 := by simp
    let e : Fin (init.length + 1) ≃ Fin (init ++ [last]).length := finCongr hlen'.symm
    rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : i.1 < init.length := i.2
      simp [e, List.take_append_of_le_length hi.le, List.getElem_append_left hi]
    · simp [e, List.take_append_of_le_length (le_refl init.length)]

/-- The trajectory probability of emitting `x` followed immediately by `EOS` under Ionescu–Tulcea
equals the product formula `P_M(x | y)` of `\label{eq:seqprob}`. -/
theorem trajMeasure_emitsOutputEvent (y x : List Sigma) :
    (let _ : MeasurableSpace (NextToken Sigma) := ⊤
     have _ : DiscreteMeasurableSpace (NextToken Sigma) := ⟨fun _ ↦ trivial⟩
     llmTrajMeasure M.nextProb y (emitsOutputEvent x)) = M.seqProb y x := by
  dsimp only
  rcases x with _ | ⟨a, xs⟩
  · have htraj :
        ((llmTrajMeasure M.nextProb y).map (Preorder.frestrictLe 0)) =
          (M.nextProb y).toMeasure.map
            (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ NextToken Sigma)).symm := by
      rw [llmTrajMeasure_def]
      dsimp only
      rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    let S₀ : Set (Π _i : Finset.Iic 0, NextToken Sigma) :=
      {u | u ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = none}
    have hev : emitsOutputEvent ([] : List Sigma) = Preorder.frestrictLe 0 ⁻¹' S₀ := by
      ext ω
      simp [emitsOutputEvent, S₀, Preorder.frestrictLe]
    rw [hev, ← Measure.map_apply (Preorder.measurable_frestrictLe 0) MeasurableSet.of_discrete,
      htraj, Measure.map_apply (MeasurableEquiv.measurable _) MeasurableSet.of_discrete]
    have hpre :
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ NextToken Sigma)).symm ⁻¹' S₀ =
          ({none} : Set (NextToken Sigma)) := by
      ext z
      simp [S₀, MeasurableEquiv.piUnique]
    rw [hpre, (M.nextProb y).toMeasure_apply_singleton none MeasurableSet.of_discrete,
      seqProb_nil]
  · let full := a :: xs
    let m := xs.length
    have hlen : full.length = m + 1 := rfl
    let u₀ : Π i : Finset.Iic m, NextToken Sigma := fun i ↦
      some (full.get ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩)
    have hstep :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ ↦ NextToken Sigma)
        (μ₀ := (M.nextProb y).toMeasure) (κ := llmStepKernel M.nextProb y) (a := m)
    have hev :
        emitsOutputEvent full =
          (fun ω : ℕ → NextToken Sigma ↦ (Preorder.frestrictLe m ω, ω (m + 1))) ⁻¹'
            ({u₀} ×ˢ {none}) := by
      ext ω
      simp only [emitsOutputEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        funext ⟨i, hi⟩
        exact h1 ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)⟩
      · rintro ⟨hu, hnone⟩
        refine ⟨fun j ↦ ?_, hnone⟩
        exact congr_fun hu ⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩
    rw [hev, ← Measure.map_apply
      ((Preorder.measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1)))
      MeasurableSet.of_discrete, llmTrajMeasure_def]
    dsimp only
    have hstep' :
        (Kernel.trajMeasure (X := fun _ : ℕ ↦ NextToken Sigma) (M.nextProb y).toMeasure
            (llmStepKernel M.nextProb y)).map
            (fun x ↦ (Preorder.frestrictLe m x, x (m + 1))) =
          ((llmTrajMeasure M.nextProb y).map (Preorder.frestrictLe m)) ⊗ₘ
            llmStepKernel M.nextProb y m := by
      rw [llmTrajMeasure_def]
      exact hstep.symm
    rw [hstep', Measure.compProd_apply_prod MeasurableSet.of_discrete MeasurableSet.of_discrete,
      lintegral_singleton]
    have hu₀_set :
        ({u₀} : Set (Π _i : Finset.Iic m, NextToken Sigma)) =
          {u | ∀ j : Fin (m + 1),
            u ⟨j.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2)⟩ =
              some (full.get ⟨j.1, j.2⟩)} := by
      ext u
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl j; rfl
      · intro h
        funext ⟨i, hi⟩
        exact h ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)⟩
    rw [hu₀_set, partialTraj_singleton_some M y m full hlen]
    have hu₀_some :
        ∀ i : Fin (m + 1),
          u₀ ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩ ≠ none :=
      fun _ ↦ Option.some_ne_none _
    let ω₀ : ℕ → NextToken Sigma := fun k ↦
      if hk : k < full.length then some (full.get ⟨k, hk⟩) else none
    have hrestrict_ω₀ : Preorder.frestrictLe m ω₀ = u₀ := by
      funext ⟨i, hi⟩
      have hi' : i < full.length := Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)
      simp [ω₀, hi', u₀]
    have hact : activePrefixIic m u₀ = full := by
      rw [← hrestrict_ω₀, activePrefixIic_frestrictLe, ← hlen]
      apply activePrefix_of_forall_some
      intro i
      simp [ω₀, i.2]
    have hkern : llmStepKernel M.nextProb y m u₀ {none} = M.nextProb (y ++ full) none := by
      rw [llmStepKernel_apply]
      dsimp only
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hu₀_some).elim, hact,
        (M.nextProb (y ++ full)).toMeasure_apply_singleton none MeasurableSet.of_discrete]
    rw [hkern, prefixProb, seqProb, mul_comm]

/-- Under proper termination (`ae_terminates`), the sequence probabilities `P_M(x | y)` sum to `1`
over `x ∈ Σ*`. -/
theorem hasSum_seqProb (y : List Sigma) : HasSum (M.seqProb y) 1 := by
  have hdisj := pairwise_disjoint_emitsOutputEvent (Sigma := Sigma)
  have hmeas : ∀ x : List Sigma, MeasurableSet (emitsOutputEvent x) :=
    measurableSet_emitsOutputEvent_aux
  have hiUnion :
      (⋃ x : List Sigma, emitsOutputEvent x) =
        {ω : ℕ → NextToken Sigma | eosStoppingTime ω < ⊤} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, lt_top_iff_ne_top, eosStoppingTime_ne_top_iff]
    constructor
    · rintro ⟨x, _, hx2⟩
      exact ⟨x.length, hx2⟩
    · intro h
      have hne : eosStoppingTime ω ≠ ⊤ := eosStoppingTime_ne_top_iff.mpr h
      lift eosStoppingTime ω to ℕ using hne with n hn
      have hmem : ω ∈ {ω' | eosStoppingTime ω' = (n : ℕ∞)} := hn.symm
      rw [← iUnion_emitsOutputEvent_of_length n] at hmem
      rcases Set.mem_iUnion₂.mp hmem with ⟨x, -, hx⟩
      exact ⟨x, hx⟩
  have hmeas_union : MeasurableSet (⋃ x : List Sigma, emitsOutputEvent x) :=
    MeasurableSet.iUnion hmeas
  have hae_mem : (⋃ x : List Sigma, emitsOutputEvent x) ∈ ae (llmTrajMeasure M.nextProb y) := by
    rw [hiUnion]
    exact M.ae_terminates y
  have hprob_one : llmTrajMeasure M.nextProb y (⋃ x : List Sigma, emitsOutputEvent x) = 1 :=
    (mem_ae_iff_prob_eq_one hmeas_union).mp hae_mem
  have htsum : (∑' x : List Sigma, M.seqProb y x) = 1 := by
    rw [← hprob_one, measure_iUnion hdisj hmeas]
    exact tsum_congr fun x ↦ (M.trajMeasure_emitsOutputEvent y x).symm
  rw [← htsum]
  exact CompleteLattice.summable.hasSum

theorem tsum_seqProb (y : List Sigma) : (∑' x : List Sigma, M.seqProb y x) = 1 :=
  (M.hasSum_seqProb y).tsum_eq

theorem seqProb_le_one (y x : List Sigma) : M.seqProb y x ≤ 1 := by
  rw [← M.tsum_seqProb y]
  exact le_tsum (M.seqProb y) x

theorem seqProb_ne_top (y x : List Sigma) : M.seqProb y x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (M.seqProb_le_one y x)

/-- Normalized output distribution `PMF (List Sigma)` induced by `M` in context `y`. -/
noncomputable def seqPMF (y : List Sigma) : PMF (List Sigma) :=
  ⟨M.seqProb y, M.hasSum_seqProb y⟩

@[simp]
theorem seqPMF_apply (y x : List Sigma) : M.seqPMF y x = M.seqProb y x := by
  rfl

/-- Under `expected_tokens_lt_top`, the expected output length `∑' x, |x| · P_M(x | y)` is
finite. -/
theorem tsum_length_mul_seqProb_lt_top (y : List Sigma) :
    (∑' x : List Sigma, (x.length : ℝ≥0∞) * M.seqProb y x) < ⊤ := by
  have hfin : (∫⁻ ω, (eosStoppingTime ω : ℝ≥0∞) ∂llmTrajMeasure M.nextProb y) < ⊤ :=
    M.expected_tokens_lt_top y
  have hle :
      (∑' x : List Sigma, (x.length : ℝ≥0∞) * M.seqProb y x) ≤
        ∫⁻ ω, (eosStoppingTime ω : ℝ≥0∞) ∂llmTrajMeasure M.nextProb y := by
    have hpunct :
        ∀ ω : ℕ → NextToken Sigma,
          (∑' x : List Sigma,
            (emitsOutputEvent x).indicator (fun _ ↦ (x.length : ℝ≥0∞)) ω) ≤
          (eosStoppingTime ω : ℝ≥0∞) := by
      intro ω
      by_cases hmem : ∃ x : List Sigma, ω ∈ emitsOutputEvent x
      · rcases hmem with ⟨x₀, hx₀⟩
        rw [tsum_eq_single x₀]
        · rw [Set.indicator_of_mem hx₀]
          have hstop : eosStoppingTime ω = (x₀.length : ℕ∞) := by
            have h1 : ω ∈ ⋃ (x : List Sigma) (_ : x.length = x₀.length), emitsOutputEvent x :=
              Set.mem_iUnion₂.mpr ⟨x₀, rfl, hx₀⟩
            rw [iUnion_emitsOutputEvent_of_length] at h1
            exact h1
          simp [hstop]
        · intro x hx
          have hnot : ω ∉ emitsOutputEvent x :=
            Set.disjoint_left.mp (pairwise_disjoint_emitsOutputEvent hx.symm) hx₀
          exact Set.indicator_of_notMem hnot _
      · push Not at hmem
        simp [Set.indicator_of_notMem (hmem _)]
    calc
      (∑' x : List Sigma, (x.length : ℝ≥0∞) * M.seqProb y x)
          = ∑' x : List Sigma,
              ∫⁻ ω, (emitsOutputEvent x).indicator (fun _ ↦ (x.length : ℝ≥0∞)) ω
                ∂llmTrajMeasure M.nextProb y := by
            refine tsum_congr fun x ↦ ?_
            rw [lintegral_indicator (measurableSet_emitsOutputEvent_aux x),
              lintegral_const, Measure.restrict_apply_univ, M.trajMeasure_emitsOutputEvent y]
      _ = ∫⁻ ω,
            (∑' x : List Sigma,
              (emitsOutputEvent x).indicator (fun _ ↦ (x.length : ℝ≥0∞)) ω)
            ∂llmTrajMeasure M.nextProb y := by
            rw [lintegral_tsum]
            intro x
            exact (measurable_const.indicator
              (measurableSet_emitsOutputEvent_aux x)).aemeasurable
      _ ≤ ∫⁻ ω, (eosStoppingTime ω : ℝ≥0∞) ∂llmTrajMeasure M.nextProb y :=
            lintegral_mono hpunct
  exact hle.trans_lt hfin

end TrajBridge

end AutoregressiveLLM

end Papers.arxiv_2608_16438
