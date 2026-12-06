module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Butbaia, Paul Orland, Coco Huang,
   Davide Passaro, Lucas Fagan, Michele Tarquini, Hailong Dao, David Eisenbud, Ali Shehper,
   Sergei Gukov, "Hierarchical Reinforcement Learning for Sparse-Reward Search in Commutative
   Algebra", arXiv:2606.22922 (v1), https://arxiv.org/abs/2606.22922v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.HistoryPolicy
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2606_22922.LinearPresentation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Spines, Deterministic Toggle MDPs, Cycle Rank, and Chained Constrained Options

This module formalizes the maximal-graph embedding, MDP and reward-shaping formulations, cycle-rank
bottleneck frequency, spine graph characterization, supporting-spine existence and trajectory
constructions, and chained option probability factorization from `arXiv:2606.22922v1`.

## Main declarations

* `Papers.arxiv_2606_22922.generatorGraphEmbed`, `Papers.arxiv_2606_22922.stateMask`,
  `Papers.arxiv_2606_22922.generatorGraphIsoInduceMaxGraph`.
* `Papers.arxiv_2606_22922.toggleKernel`, `Papers.arxiv_2606_22922.naiveReward`,
  `Papers.arxiv_2606_22922.stepCostReward`, `Papers.arxiv_2606_22922.pbrsReward`,
  `Papers.arxiv_2606_22922.sum_pbrsReward_eq`, `Papers.arxiv_2606_22922.tsum_pbrsReward_eq`,
  `Papers.arxiv_2606_22922.integral_trajReward_pbrsReward_eq`,
  `Papers.arxiv_2606_22922.pbrs_optimal_policy_invariant`,
  `Papers.arxiv_2606_22922.hurlReward`, `Papers.arxiv_2606_22922.priorityFn`,
  `Papers.arxiv_2606_22922.herGoal`, `Papers.arxiv_2606_22922.herReward`,
  `Papers.arxiv_2606_22922.goalHittingReward`, `Papers.arxiv_2606_22922.softConstraintCost`,
  `Papers.arxiv_2606_22922.icmReward`.
* `Papers.arxiv_2606_22922.cycleRank`,
  `Papers.arxiv_2606_22922.cycleRank_eq_zero_iff_isAcyclic`,
  `Papers.arxiv_2606_22922.minCycleRankFreq`, `Papers.arxiv_2606_22922.tsum_minCycleRankFreq`,
  `Papers.arxiv_2606_22922.isSpine_iff_isTree_maxDeg_two_and_lt_diam`.
* `Papers.arxiv_2606_22922.exists_supportingSpine_of_isNonHirsch`,
  `Papers.arxiv_2606_22922.exists_spine_trajectory_from_singleton`,
  `Papers.arxiv_2606_22922.thm_spineToLin`, `Papers.arxiv_2606_22922.optionSwitchPolicy`,
  `Papers.arxiv_2606_22922.chainedPolicy`, `Papers.arxiv_2606_22922.chainedOptionPrefixProb`,
  `Papers.arxiv_2606_22922.chainedOptionPrefixProb_stationary`.

## Source correspondence

Corresponds to `arXiv:2606.22922v1`:
- `src/search_algorithms.tex` (lines 45–48) and `src/sconv.tex` (lines 3–9).
- `src/attempts.tex` (`\label{eq:naiveRewards}`, lines 9–28).
- `src/HRL.tex` (`\label{sec:spines}`, lines 14–123).
- `src/appendices/linear_ideals.tex` (`\label{thm:spineToLin}`, lines 183–187).
- `src/appendices/soft_nonspines.tex` (line 2) and `src/appendices/training.tex` (lines 96–103).

## Formalization notes

None for the results in this module (`thm:spineToLin` preserves strict connectedness at every
intermediate step via a spanning-cut vertex ordering inside `s_T`).
-/

public section

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_22922

/-! ### 1. Maximal Graph Embedding and Inclusion Mask -/

section MaximalGraphEmbedding

/-- Canonical graph embedding of `SimpleGraph.generatorGraph S` into `maxGraph V d`
(`src/search_algorithms.tex:45-48`, `src/sconv.tex:3-9`). -/
def generatorGraphEmbed {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : SimpleGraph.generatorGraph S ↪g maxGraph V d where
  toFun u := ⟨u.1, mem_maxFamily d u.1⟩
  inj' _ _ h := Subtype.ext (congrArg (Subtype.val : maxFamily V d → _) h)
  map_rel_iff' := by simp only [maxGraph_def, SimpleGraph.generatorGraph_adj]; exact Iff.rfl

/-- Evaluation of `generatorGraphEmbed`. -/
@[simp, grind =]
theorem generatorGraphEmbed_apply {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (u : S) :
    generatorGraphEmbed S u = ⟨u.1, mem_maxFamily d u.1⟩ := (rfl)

/-- Binary inclusion mask `m` identifying the generators of `S` inside `maxFamily V d`. -/
def stateMask {V : Type*} [DecidableEq V] {d : ℕ} (S : Finset {s : Finset V // s.card = d})
    (s : {s : Finset V // s.card = d}) : Bool := decide (s ∈ S)

/-- Definitional formula for `stateMask`. -/
theorem stateMask_def {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : stateMask S = fun s ↦ decide (s ∈ S) := (rfl)

/-- Evaluation formula for `stateMask`. -/
@[simp, grind =] theorem stateMask_apply {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (s : {s : Finset V // s.card = d}) :
    stateMask S s = decide (s ∈ S) := (rfl)

/-- `stateMask S s = true` iff `s ∈ S`. -/
theorem stateMask_eq_true_iff {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (s : {s : Finset V // s.card = d}) :
    stateMask S s = true ↔ s ∈ S := decide_eq_true_iff

/-- Graph isomorphism between `SimpleGraph.generatorGraph S` and the induced subgraph of
`maxGraph V d` picked out by `stateMask S`. -/
def generatorGraphIsoInduceMaxGraph {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    SimpleGraph.generatorGraph S ≃g (maxGraph V d).induce {v | stateMask S v.1 = true} where
  toFun u := ⟨⟨u.1, mem_maxFamily d u.1⟩, (stateMask_eq_true_iff S u.1).mpr u.2⟩
  invFun v := ⟨v.1.1, (stateMask_eq_true_iff S v.1.1).mp v.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' := by
    simp only [SimpleGraph.induce_adj, maxGraph_def, SimpleGraph.generatorGraph_adj]; exact Iff.rfl

/-- Underlying `d`-subset of `generatorGraphIsoInduceMaxGraph`. -/
@[simp, grind =]
theorem generatorGraphIsoInduceMaxGraph_apply_val {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d}) (u : S) :
    ((generatorGraphIsoInduceMaxGraph S u).1).1 = u.1 := (rfl)

/-- Underlying `d`-subset of `(generatorGraphIsoInduceMaxGraph S).symm`. -/
@[simp, grind =]
theorem generatorGraphIsoInduceMaxGraph_symm_apply_val {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (S : Finset {s : Finset V // s.card = d})
    (v : {v : maxFamily V d // stateMask S v.1 = true}) :
    ((generatorGraphIsoInduceMaxGraph S).symm v).1 = v.1.1 := (rfl)

end MaximalGraphEmbedding

universe u

/-! ### 2. Deterministic Toggle MDP and Reward Functions -/

section ToggleMDPAndRewards

/-- Deterministic transition kernel `p(s' | s, a) = δ_{toggleAction s a}(s')` for the toggle MDP
(`src/attempts.tex:9`). -/
noncomputable def toggleKernel {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (a : {s : Finset V // s.card = d}) :
    PMF (Finset {s : Finset V // s.card = d}) := PMF.pure (toggleAction S a)

/-- Definitional formula for `toggleKernel`. -/
theorem toggleKernel_def {V : Type*} [DecidableEq V] {d : ℕ} :
    (toggleKernel : Finset {s : Finset V // s.card = d} → {s : Finset V // s.card = d} →
        PMF (Finset {s : Finset V // s.card = d})) = fun S a ↦ PMF.pure (toggleAction S a) := (rfl)

/-- Evaluation formula for `toggleKernel` as a Kronecker delta. -/
@[simp, grind =] theorem toggleKernel_apply {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) :
    toggleKernel S a S' = if S' = toggleAction S a then 1 else 0 := by
  rw [toggleKernel_def, PMF.pure_apply]; split_ifs <;> simp_all

/-- Diameter penalty component `r_D(s, a, s')` in `eq:naiveRewards` (`src/attempts.tex:11`). -/
noncomputable def naiveDiamPenalty {V : Type*} [DecidableEq V] (d : ℕ)
    (_S S' : Finset {s : Finset V // s.card = d}) : ℝ :=
  if (SimpleGraph.generatorGraph S').diam ≤ d then -1 else 0

/-- Definitional formula for `naiveDiamPenalty`. -/
theorem naiveDiamPenalty_def {V : Type*} [DecidableEq V] (d : ℕ) : (naiveDiamPenalty (V := V) d) =
      fun _ S' ↦ if (SimpleGraph.generatorGraph S').diam ≤ d then -1 else 0 := (rfl)

/-- Evaluation formula for `naiveDiamPenalty`. -/
@[simp, grind =] theorem naiveDiamPenalty_apply {V : Type*} [DecidableEq V] (d : ℕ)
    (S S' : Finset {s : Finset V // s.card = d}) :
    naiveDiamPenalty d S S' = if (SimpleGraph.generatorGraph S').diam ≤ d then -1 else 0 := (rfl)

/-- Linear non-Hirsch reward component `r_L(s, a, s')` in `eq:naiveRewards`
(`src/attempts.tex:12-14`). -/
noncomputable def naiveLinearReward {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (_S S' : Finset {s : Finset V // s.card = d}) : ℝ :=
  @ite ℝ (IsNonHirsch k S') (Classical.propDecidable _) 1 0

/-- Definitional formula for `naiveLinearReward`. -/
theorem naiveLinearReward_def {V : Type u} [DecidableEq V] (k : Type u) [Field k] (d : ℕ) :
    (naiveLinearReward (V := V) k (d := d)) =
      fun _ S' ↦ @ite ℝ (IsNonHirsch k S') (Classical.propDecidable _) 1 0 := (rfl)

/-- Evaluation formula for `naiveLinearReward`. -/
@[grind =]
theorem naiveLinearReward_apply {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S S' : Finset {s : Finset V // s.card = d}) :
    naiveLinearReward k S S' = @ite ℝ (IsNonHirsch k S') (Classical.propDecidable _) 1 0 := (rfl)

/-- Combined naive reward `r(s, a, s') = r_L(s, a, s') + r_D(s, a, s')` (`src/attempts.tex:11`). -/
noncomputable def naiveReward {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (_a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) : ℝ :=
  naiveLinearReward k S S' + naiveDiamPenalty d S S'

/-- Definitional formula for `naiveReward`. -/
theorem naiveReward_def {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ} :
    (naiveReward (V := V) k (d := d)) =
      fun S _ S' ↦ naiveLinearReward k S S' + naiveDiamPenalty d S S' := (rfl)

/-- Evaluation formula for `naiveReward`. -/
@[grind =] theorem naiveReward_apply {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) :
    naiveReward k S a S' = naiveLinearReward k S S' + naiveDiamPenalty d S S' := (rfl)

/-- Upper bound `naiveReward k S a S' ≤ 1`. -/
theorem naiveReward_le_one {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) : naiveReward k S a S' ≤ 1 := by
  simp only [naiveReward_apply, naiveLinearReward_apply, naiveDiamPenalty_apply]
  split_ifs <;> norm_num

/-- `naiveReward k S a S' = 1` iff `S'` is non-Hirsch over `k`. -/
theorem naiveReward_eq_one_iff {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) : naiveReward k S a S' = 1 ↔ IsNonHirsch k S' := by
  simp only [naiveReward_apply, naiveLinearReward_apply, naiveDiamPenalty_apply]
  split_ifs with h1 h2 <;> [exact absurd h1.lt_diam (not_lt.mpr h2);
    exact iff_of_true (by norm_num) h1; exact iff_of_false (by norm_num) h1;
    exact iff_of_false (by norm_num) h1]

/-- Constant step-cost reward `r(s, a, s') = -1` (`src/HRL.tex:22-24`). -/
def stepCostReward {S A : Type*} (_s : S) (_a : A) (_s' : S) : ℝ := -1

/-- Definitional formula for `stepCostReward`. -/
theorem stepCostReward_def {S A : Type*} :
    (stepCostReward : S → A → S → ℝ) = fun _ _ _ ↦ -1 := (rfl)

/-- Evaluation formula for `stepCostReward`. -/
@[simp, grind =] theorem stepCostReward_apply {S A : Type*} (s : S) (a : A) (s' : S) :
    stepCostReward s a s' = -1 := (rfl)

/-- Potential-based reward shaping `r(s, a, s') + γ φ(s') - φ(s)` (`src/HRL.tex:28`). -/
def pbrsReward {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) (φ : S → ℝ) (s : S) (a : A)
    (s' : S) : ℝ := r s a s' + γ * φ s' - φ s

/-- Definitional formula for `pbrsReward`. -/
theorem pbrsReward_def {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) (φ : S → ℝ) :
    pbrsReward r γ φ = fun s a s' ↦ r s a s' + γ * φ s' - φ s := (rfl)

/-- Evaluation formula for `pbrsReward`. -/
@[simp, grind =] theorem pbrsReward_apply {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) (φ : S → ℝ)
    (s : S) (a : A) (s' : S) : pbrsReward r γ φ s a s' = r s a s' + γ * φ s' - φ s := (rfl)

/-- Finite-horizon Ng–Harada–Russell telescoping identity for `pbrsReward`. -/
theorem sum_pbrsReward_eq {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) (φ : S → ℝ)
    (s : ℕ → S) (a : ℕ → A) : ∀ T : ℕ,
      ∑ t ∈ Finset.range T, γ ^ t * pbrsReward r γ φ (s t) (a t) (s (t + 1)) =
        (∑ t ∈ Finset.range T, γ ^ t * r (s t) (a t) (s (t + 1))) + γ ^ T * φ (s T) - φ (s 0)
  | 0 => by simp
  | T + 1 => by
      rw [Finset.sum_range_succ, sum_pbrsReward_eq r γ φ s a T, Finset.sum_range_succ,
        pbrsReward_apply, pow_succ']; ring

private lemma tendsto_pow_mul_bounded_zero {γ M : ℝ} (hγ : |γ| < 1) (f : ℕ → ℝ)
    (hf : ∀ t, |f t| ≤ M) : Tendsto (fun t : ℕ ↦ γ ^ t * f t) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hbd : ∀ t : ℕ, ‖γ ^ t * f t‖ ≤ |γ| ^ t * M := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (hf t) (pow_nonneg (abs_nonneg γ) t)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg γ) hγ).mul_const M)

/-- Infinite-horizon pathwise Ng–Harada–Russell shift identity for `pbrsReward`: for `|γ| < 1`,
bounded potential `φ`, and summable discounted reward `r`, shaping shifts the infinite-horizon
discounted return by `-φ (s 0)`. -/
theorem tsum_pbrsReward_eq {S A : Type*} (r : S → A → S → ℝ) {γ M : ℝ} (hγ : |γ| < 1)
    (φ : S → ℝ) (hφ : ∀ x : S, |φ x| ≤ M) (s : ℕ → S) (a : ℕ → A)
    (hr : Summable (fun t : ℕ ↦ γ ^ t * r (s t) (a t) (s (t + 1)))) :
    Summable (fun t : ℕ ↦ γ ^ t * pbrsReward r γ φ (s t) (a t) (s (t + 1))) ∧
      ∑' t : ℕ, γ ^ t * pbrsReward r γ φ (s t) (a t) (s (t + 1)) =
        (∑' t : ℕ, γ ^ t * r (s t) (a t) (s (t + 1))) - φ (s 0) := by
  have hpot_sum : ∀ T : ℕ, ∑ t ∈ Finset.range T, γ ^ t * (γ * φ (s (t + 1)) - φ (s t)) =
      γ ^ T * φ (s T) - φ (s 0) := fun T ↦ by
    induction T with | zero => simp | succ T ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
  have hhasPot : HasSum (fun t : ℕ ↦ γ ^ t * (γ * φ (s (t + 1)) - φ (s t))) (-φ (s 0)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · simp_rw [hpot_sum]
      simpa only [zero_sub] using (tendsto_pow_mul_bounded_zero hγ (fun t ↦ φ (s t))
        (fun t ↦ hφ (s t))).sub_const (φ (s 0))
    · refine ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right
        ((|γ| + 1) * max M 0)).of_norm_bounded fun t ↦ ?_
      simp only [Real.norm_eq_abs, abs_abs, abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg γ) t)
      calc |γ * φ (s (t + 1)) - φ (s t)| ≤ |γ * φ (s (t + 1))| + |φ (s t)| := abs_sub _ _
        _ = |γ| * |φ (s (t + 1))| + |φ (s t)| := by rw [abs_mul]
        _ ≤ |γ| * max M 0 + max M 0 := add_le_add
            (mul_le_mul_of_nonneg_left ((hφ _).trans (le_max_left M 0)) (abs_nonneg γ))
            ((hφ _).trans (le_max_left M 0))
        _ = (|γ| + 1) * max M 0 := by ring
  have heq : (fun t : ℕ ↦ γ ^ t * pbrsReward r γ φ (s t) (a t) (s (t + 1))) = fun t : ℕ ↦
      γ ^ t * r (s t) (a t) (s (t + 1)) + γ ^ t * (γ * φ (s (t + 1)) - φ (s t)) := by
    ext t; rw [pbrsReward_apply]; ring
  rw [heq]; have hsum_all := hr.hasSum.add hhasPot
  exact ⟨hsum_all.summable, by rw [hsum_all.tsum_eq, hr.hasSum.tsum_eq, ← sub_eq_add_neg]⟩

/-- Infinite-horizon discounted return of a transition reward `r s a s'` along `ω : ℕ → S × A`. -/
noncomputable def trajReward {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) (ω : ℕ → S × A) : ℝ :=
  ∑' t : ℕ, γ ^ t * r (ω t).1 (ω t).2 (ω (t + 1)).1

/-- Definitional formula for `trajReward`. -/
theorem trajReward_def {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) :
    trajReward r γ = fun ω ↦ ∑' t : ℕ, γ ^ t * r (ω t).1 (ω t).2 (ω (t + 1)).1 := (rfl)

/-- Evaluation formula for `trajReward`. -/
@[simp, grind =]
theorem trajReward_apply {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) (ω : ℕ → S × A) :
    trajReward r γ ω = ∑' t : ℕ, γ ^ t * r (ω t).1 (ω t).2 (ω (t + 1)).1 := (rfl)

private lemma summable_trajReward_term {S A : Type*} {r : S → A → S → ℝ} {γ M : ℝ}
    (hγ : |γ| < 1) (hr : ∀ x a y, |r x a y| ≤ M) (ω : ℕ → S × A) :
    Summable (fun t : ℕ ↦ γ ^ t * r (ω t).1 (ω t).2 (ω (t + 1)).1) := by
  refine ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right (max M 0)).of_norm_bounded
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left ((hr _ _ _).trans (le_max_left M 0)) (pow_nonneg (abs_nonneg γ) t)

private lemma abs_trajReward_le {S A : Type*} {r : S → A → S → ℝ} {γ M : ℝ}
    (hγ : |γ| < 1) (hr : ∀ x a y, |r x a y| ≤ M) (ω : ℕ → S × A) :
    |trajReward r γ ω| ≤ max M 0 / (1 - |γ|) := by
  have hsum := summable_trajReward_term hγ hr ω
  have hbound : Summable (fun t : ℕ ↦ |γ| ^ t * max M 0) :=
    (summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right (max M 0)
  rw [trajReward_apply]
  calc |∑' t : ℕ, γ ^ t * r (ω t).1 (ω t).2 (ω (t + 1)).1|
      ≤ ∑' t : ℕ, |γ ^ t * r (ω t).1 (ω t).2 (ω (t + 1)).1| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' t : ℕ, |γ| ^ t * max M 0 := hsum.abs.tsum_le_tsum (fun t ↦ by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left ((hr _ _ _).trans (le_max_left M 0))
          (pow_nonneg (abs_nonneg γ) t)) hbound
    _ = (∑' t : ℕ, |γ| ^ t) * max M 0 := tsum_mul_right
    _ = max M 0 / (1 - |γ|) := by rw [tsum_geometric_of_lt_one (abs_nonneg γ) hγ, div_eq_inv_mul]

private lemma measurable_trajReward_of_countable {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [Countable S] [Countable A] {r : S → A → S → ℝ} {γ M : ℝ}
    (hγ : |γ| < 1) (hr : ∀ x a y, |r x a y| ≤ M) : Measurable (trajReward r γ) := by
  refine measurable_of_tendsto_metrizable (f := fun T (ω' : ℕ → S × A) ↦
      ∑ t ∈ Finset.range (T + 1), γ ^ t * r (ω' t).1 (ω' t).2 (ω' (t + 1)).1)
    (fun T ↦ Finset.measurable_sum (Finset.range (T + 1)) fun t _ ↦ measurable_const.mul
      ((measurable_of_countable (fun p : (S × A) × (S × A) ↦ r p.1.1 p.1.2 p.2.1)).comp
        (f := fun ω : ℕ → S × A ↦ (ω t, ω (t + 1)))
        ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))))
    (tendsto_pi_nhds.mpr fun ω ↦ by rw [trajReward_apply]; exact
      (summable_trajReward_term hγ hr ω).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

private lemma integral_trajReward_pbrsReward_eq_of_proj {S A : Type*} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (μ : Measure (ℕ → S × A)) [IsProbabilityMeasure μ]
    (r : S → A → S → ℝ) {γ : ℝ} (hγ : |γ| < 1) (φ : S → ℝ) (s₀ : S)
    (h0 : μ.map (fun ω : ℕ → S × A ↦ (ω 0).1) = (PMF.pure s₀).toMeasure) :
    ∫ ω, trajReward (pbrsReward r γ φ) γ ω ∂μ = (∫ ω, trajReward r γ ω ∂μ) - φ s₀ := by
  have : Fintype S := Fintype.ofFinite S
  have : Fintype A := Fintype.ofFinite A
  let Mr : ℝ := ∑ p : S × A × S, |r p.1 p.2.1 p.2.2|
  have hr : ∀ x a y, |r x a y| ≤ Mr := fun x a y ↦ Finset.single_le_sum
    (f := fun p : S × A × S ↦ |r p.1 p.2.1 p.2.2|) (fun p _ ↦ abs_nonneg _)
    (Finset.mem_univ (x, a, y))
  let Mφ : ℝ := ∑ x : S, |φ x|; have hφ : ∀ x, |φ x| ≤ Mφ := fun x ↦
    Finset.single_le_sum (fun x' _ ↦ abs_nonneg (φ x')) (Finset.mem_univ x)
  have hpt : ∀ ω : ℕ → S × A,
      trajReward (pbrsReward r γ φ) γ ω = trajReward r γ ω - φ (ω 0).1 := fun ω ↦ by
    simpa only [trajReward_apply] using (tsum_pbrsReward_eq r hγ φ hφ (fun t ↦ (ω t).1)
      (fun t ↦ (ω t).2) (summable_trajReward_term hγ hr ω)).2
  have hr_int : Integrable (trajReward r γ) μ :=
    ⟨(measurable_trajReward_of_countable hγ hr).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_trajReward_le hγ hr ω)⟩
  have hφ_int : Integrable (fun ω : ℕ → S × A ↦ φ (ω 0).1) μ :=
    ⟨((measurable_of_countable φ).comp
        (measurable_fst.comp (measurable_pi_apply 0))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hφ (ω 0).1)⟩
  have hint_φ0 : ∫ ω : ℕ → S × A, φ (ω 0).1 ∂μ = φ s₀ := by
    have hmap : ∫ ω : ℕ → S × A, φ (ω 0).1 ∂μ =
        ∫ x : S, φ x ∂(μ.map (fun ω : ℕ → S × A ↦ (ω 0).1)) :=
      (integral_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        (measurable_of_countable φ).aestronglyMeasurable).symm
    rw [hmap, h0, PMF.toMeasure_pure, integral_dirac]
  simp_rw [hpt]; rw [integral_sub hr_int hφ_int, hint_φ0]

/-- Under `MDP.trajMeasure`, PBRS shifts expected discounted return by `-φ s₀`. -/
theorem integral_trajReward_pbrsReward_eq {S A : Type u} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (P : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ : |γ| < 1) (φ : S → ℝ) (s₀ : S) :
    ∫ ω, trajReward (pbrsReward r γ φ) γ ω ∂(MDP.trajMeasure P π s₀) =
      (∫ ω, trajReward r γ ω ∂(MDP.trajMeasure P π s₀)) - φ s₀ := by
  refine integral_trajReward_pbrsReward_eq_of_proj (MDP.trajMeasure P π s₀) r hγ φ s₀ ?_
  have hmap := MDP.map_trajMeasure_eq_prefixPMF P π s₀ 0
  rw [MDP.prefixPMF_zero] at hmap
  exact hmap

/-- PBRS preserves the ordering of expected discounted returns between any two policies
`π₁` and `π₂` from any initial state `s₀` (`src/HRL.tex:26-29`). -/
theorem pbrs_optimal_policy_invariant {S A : Type u} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S]
    [MeasurableSingletonClass A] (P : S → A → PMF S) (π₁ π₂ : MDP.HistoryPolicy S A)
    (r : S → A → S → ℝ) {γ : ℝ} (hγ : |γ| < 1) (φ : S → ℝ) (s₀ : S) :
    ∫ ω, trajReward (pbrsReward r γ φ) γ ω ∂(MDP.trajMeasure P π₁ s₀) ≤
      ∫ ω, trajReward (pbrsReward r γ φ) γ ω ∂(MDP.trajMeasure P π₂ s₀) ↔
    ∫ ω, trajReward r γ ω ∂(MDP.trajMeasure P π₁ s₀) ≤
      ∫ ω, trajReward r γ ω ∂(MDP.trajMeasure P π₂ s₀) := by
  rw [integral_trajReward_pbrsReward_eq P π₁ r hγ φ s₀,
    integral_trajReward_pbrsReward_eq P π₂ r hγ φ s₀, sub_le_sub_iff_right]

/-- HuRL heuristic-guided shaped reward `r(s, a, s') + (1 - λ) γ φ(s')` (`src/HRL.tex:30-34`). -/
def hurlReward {S A : Type*} (r : S → A → S → ℝ) (γ lam : ℝ) (φ : S → ℝ) (s : S) (a : A)
    (s' : S) : ℝ := r s a s' + (1 - lam) * γ * φ s'

/-- Definitional formula for `hurlReward`. -/
theorem hurlReward_def {S A : Type*} (r : S → A → S → ℝ) (γ lam : ℝ) (φ : S → ℝ) :
    hurlReward r γ lam φ = fun s a s' ↦ r s a s' + (1 - lam) * γ * φ s' := (rfl)

/-- Evaluation formula for `hurlReward`. -/
@[simp, grind =]
theorem hurlReward_apply {S A : Type*} (r : S → A → S → ℝ) (γ lam : ℝ) (φ : S → ℝ)
    (s : S) (a : A) (s' : S) :
    hurlReward r γ lam φ s a s' = r s a s' + (1 - lam) * γ * φ s' := (rfl)

/-- At `λ = 1`, `hurlReward` recovers the unshaped reward `r`. -/
theorem hurlReward_one {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) (φ : S → ℝ)
    (s : S) (a : A) (s' : S) : hurlReward r γ 1 φ s a s' = r s a s' := by simp [hurlReward_apply]

/-- At `λ = 0`, `hurlReward` adds the full discounted potential `γ φ(s')`. -/
theorem hurlReward_zero {S A : Type*} (r : S → A → S → ℝ) (γ : ℝ) (φ : S → ℝ) (s : S) (a : A)
    (s' : S) : hurlReward r γ 0 φ s a s' = r s a s' + γ * φ s' := by simp [hurlReward_apply]

/-- Scheduled HuRL discount factor `λ γ` (`src/HRL.tex:30`). -/
def hurlDiscount (lam γ : ℝ) : ℝ := lam * γ

/-- Definitional formula for `hurlDiscount`. -/
theorem hurlDiscount_def (lam γ : ℝ) : hurlDiscount lam γ = lam * γ := (rfl)

/-- At `λ = 1`, `hurlDiscount` recovers the unshaped discount `γ`. -/
@[simp] theorem hurlDiscount_one (γ : ℝ) : hurlDiscount 1 γ = γ := one_mul γ

/-- Population buffer priority `P(I) := -h(I) - |diam(I) - (d + 1)|` (`src/HRL.tex:40-42`). -/
noncomputable def priorityFn {V : Type u} [DecidableEq V] (k : Type u) [Field k] (d : ℕ)
    (S : Finset {s : Finset V // s.card = d}) : ℤ :=
  -(irredHeuristic k S : ℤ) - |((SimpleGraph.generatorGraph S).diam : ℤ) - ((d : ℤ) + 1)|

/-- Definitional formula for `priorityFn`. -/
theorem priorityFn_def {V : Type u} [DecidableEq V] (k : Type u) [Field k] (d : ℕ) :
    (priorityFn (V := V) k d) = fun S ↦ -(irredHeuristic k S : ℤ) -
      |((SimpleGraph.generatorGraph S).diam : ℤ) - ((d : ℤ) + 1)| := (rfl)

/-- Evaluation formula for `priorityFn`. -/
@[simp, grind =]
theorem priorityFn_apply {V : Type u} [DecidableEq V] (k : Type u) [Field k] (d : ℕ)
    (S : Finset {s : Finset V // s.card = d}) : priorityFn k d S = -(irredHeuristic k S : ℤ) -
      |((SimpleGraph.generatorGraph S).diam : ℤ) - ((d : ℤ) + 1)| := (rfl)

/-- `priorityFn` is always nonpositive. -/
theorem priorityFn_le_zero {V : Type u} [DecidableEq V] (k : Type u) [Field k] (d : ℕ)
    (S : Finset {s : Finset V // s.card = d}) : priorityFn k d S ≤ 0 := by
  rw [priorityFn_apply]; have : (0 : ℤ) ≤ (irredHeuristic k S : ℤ) := Int.natCast_nonneg _
  have : (0 : ℤ) ≤ |((SimpleGraph.generatorGraph S).diam : ℤ) - ((d : ℤ) + 1)| := abs_nonneg _
  omega

/-- `priorityFn k d S = 0` iff `S` is non-Hirsch over `k` and has diameter `d + 1`. -/
theorem priorityFn_eq_zero_iff {V : Type u} [DecidableEq V] (k : Type u) [Field k] (d : ℕ)
    (S : Finset {s : Finset V // s.card = d}) :
    priorityFn k d S = 0 ↔ IsNonHirsch k S ∧ (SimpleGraph.generatorGraph S).diam = d + 1 := by
  rw [priorityFn_apply, isNonHirsch_iff]
  have : (0 : ℤ) ≤ (irredHeuristic k S : ℤ) := Int.natCast_nonneg _
  have : (0 : ℤ) ≤ |((SimpleGraph.generatorGraph S).diam : ℤ) - ((d : ℤ) + 1)| := abs_nonneg _
  constructor
  · intro hp; have hirr0 : irredHeuristic k S = 0 := by omega
    have hsub := abs_eq_zero.mp (by omega :
      |((SimpleGraph.generatorGraph S).diam : ℤ) - ((d : ℤ) + 1)| = 0)
    exact ⟨⟨(irredHeuristic_eq_zero_iff_isLinearlyPresented S).mp hirr0, by omega⟩, by omega⟩
  · rintro ⟨⟨hlin, _⟩, hdiam⟩
    simp [(irredHeuristic_eq_zero_iff_isLinearlyPresented S).mpr hlin, hdiam]

/-- Hindsight Experience Replay goal descriptor `g_s = (diam(s), h(s))` (`src/HRL.tex:53`). -/
noncomputable def herGoal {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) : ℕ × ℕ :=
  ((SimpleGraph.generatorGraph S).diam, irredHeuristic k S)

/-- Definitional formula for `herGoal`. -/
theorem herGoal_def {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ} :
    (herGoal (V := V) k (d := d)) =
      fun S ↦ ((SimpleGraph.generatorGraph S).diam, irredHeuristic k S) := (rfl)

/-- Evaluation formula for `herGoal`. -/
@[simp, grind =] theorem herGoal_apply {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    herGoal k S = ((SimpleGraph.generatorGraph S).diam, irredHeuristic k S) := (rfl)

/-- `herGoal k S` hits target `(d + 1, 0)` iff `S` is non-Hirsch of diameter `d + 1`. -/
theorem herGoal_eq_target_iff {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    herGoal k S = (d + 1, 0) ↔ IsNonHirsch k S ∧ (SimpleGraph.generatorGraph S).diam = d + 1 := by
  rw [herGoal_apply, Prod.mk.injEq, irredHeuristic_eq_zero_iff_isLinearlyPresented, isNonHirsch_iff]
  exact ⟨fun ⟨hd, hl⟩ ↦ ⟨⟨hl, by omega⟩, hd⟩, fun ⟨⟨hl, _⟩, hd⟩ ↦ ⟨hd, hl⟩⟩

/-- HER goal-conditioned reward `-[g_{s'} ≠ g]` (`src/HRL.tex:55`). -/
noncomputable def herReward {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (g : ℕ × ℕ) (_S : Finset {s : Finset V // s.card = d}) (_a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) : ℝ := if herGoal k S' = g then 0 else -1

/-- Definitional formula for `herReward`. -/
theorem herReward_def {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ} (g : ℕ × ℕ) :
    (herReward (V := V) k (d := d) g) = fun _ _ S' ↦ if herGoal k S' = g then 0 else -1 := (rfl)

/-- Evaluation formula for `herReward`. -/
@[grind =] theorem herReward_apply {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (g : ℕ × ℕ) (S : Finset {s : Finset V // s.card = d}) (a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) :
    herReward k g S a S' = if herGoal k S' = g then 0 else -1 := (rfl)

/-- Target HER reward vanishes iff `S'` is non-Hirsch of diameter `d + 1`. -/
theorem herReward_eq_zero_iff {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) : herReward k (d + 1, 0) S a S' = 0 ↔
      IsNonHirsch k S' ∧ (SimpleGraph.generatorGraph S').diam = d + 1 := by
  rw [herReward_apply]; split_ifs with h <;>
    [exact iff_of_true rfl ((herGoal_eq_target_iff k S').mp h);
     exact iff_of_false (by norm_num) (mt (herGoal_eq_target_iff k S').mpr h)]

/-- Goal-hitting sparse reward returning `1` iff `S'` is non-Hirsch (`src/HRL.tex:118-123`). -/
noncomputable def goalHittingReward {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (_S : Finset {s : Finset V // s.card = d}) (_a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) : ℝ :=
  @ite ℝ (IsNonHirsch k S') (Classical.propDecidable _) 1 0

/-- Definitional formula for `goalHittingReward`. -/
theorem goalHittingReward_def {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ} :
    (goalHittingReward (V := V) k (d := d)) =
      fun _ _ S' ↦ @ite ℝ (IsNonHirsch k S') (Classical.propDecidable _) 1 0 := (rfl)

/-- Evaluation formula for `goalHittingReward`. -/
@[grind =]
theorem goalHittingReward_apply {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) :
    goalHittingReward k S a S' = @ite ℝ (IsNonHirsch k S') (Classical.propDecidable _) 1 0 := (rfl)

/-- `goalHittingReward` equals `1` iff `S'` is non-Hirsch over `k`. -/
theorem goalHittingReward_eq_one_iff {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) (a : {s : Finset V // s.card = d})
    (S' : Finset {s : Finset V // s.card = d}) :
    goalHittingReward k S a S' = 1 ↔ IsNonHirsch k S' := by
  rw [goalHittingReward_apply]
  split_ifs with h <;> [exact iff_of_true rfl h; exact iff_of_false zero_ne_one h]

/-- Soft-constraint cost `c_S` (`src/appendices/soft_nonspines.tex:2`). -/
noncomputable def softConstraintCost {V : Type*} [DecidableEq V] {d : ℕ}
    (term : Finset {s : Finset V // s.card = d} → Bool)
    (sPrev sCurr : Finset {s : Finset V // s.card = d}) : ℤ := if term sPrev then 0
  else ((SimpleGraph.generatorGraph sPrev).diam : ℤ) - ((SimpleGraph.generatorGraph sCurr).diam : ℤ)

/-- Definitional formula for `softConstraintCost`. -/
theorem softConstraintCost_def {V : Type*} [DecidableEq V] {d : ℕ}
    (term : Finset {s : Finset V // s.card = d} → Bool) :
    softConstraintCost term = fun sPrev sCurr ↦ if term sPrev then 0
      else ((SimpleGraph.generatorGraph sPrev).diam : ℤ) -
        ((SimpleGraph.generatorGraph sCurr).diam : ℤ) := (rfl)

/-- Evaluation formula for `softConstraintCost`. -/
@[simp, grind =] theorem softConstraintCost_apply {V : Type*} [DecidableEq V] {d : ℕ}
    (term : Finset {s : Finset V // s.card = d} → Bool)
    (sPrev sCurr : Finset {s : Finset V // s.card = d}) :
    softConstraintCost term sPrev sCurr = if term sPrev then 0
      else ((SimpleGraph.generatorGraph sPrev).diam : ℤ) -
        ((SimpleGraph.generatorGraph sCurr).diam : ℤ) := (rfl)

/-- When the diameter does not decrease, `softConstraintCost` is nonpositive. -/
theorem softConstraintCost_nonpos_of_diam_le {V : Type*} [DecidableEq V] {d : ℕ}
    (term : Finset {s : Finset V // s.card = d} → Bool)
    {sPrev sCurr : Finset {s : Finset V // s.card = d}}
    (hdiam : (SimpleGraph.generatorGraph sPrev).diam ≤ (SimpleGraph.generatorGraph sCurr).diam) :
    softConstraintCost term sPrev sCurr ≤ 0 := by rw [softConstraintCost_apply]; split_ifs <;> omega

/-- Intrinsic Curiosity Module (ICM) forward-prediction reward `η ‖φHat s - φ s'‖²`
(`src/appendices/training.tex:102`). -/
def icmReward {S F : Type*} [NormedAddCommGroup F] (η : ℝ) (φHat φ : S → F) (s s' : S) : ℝ :=
  η * ‖φHat s - φ s'‖ ^ 2

/-- Definitional formula for `icmReward`. -/
theorem icmReward_def {S F : Type*} [NormedAddCommGroup F] (η : ℝ) (φHat φ : S → F) :
    icmReward η φHat φ = fun s s' ↦ η * ‖φHat s - φ s'‖ ^ 2 := (rfl)

/-- Evaluation formula for `icmReward`. -/
@[simp, grind =]
theorem icmReward_apply {S F : Type*} [NormedAddCommGroup F] (η : ℝ) (φHat φ : S → F)
    (s s' : S) : icmReward η φHat φ s s' = η * ‖φHat s - φ s'‖ ^ 2 := (rfl)

/-- Nonnegativity of `icmReward` for `0 ≤ η`. -/
theorem icmReward_nonneg {S F : Type*} [NormedAddCommGroup F] {η : ℝ} (hη : 0 ≤ η)
    (φHat φ : S → F) (s s' : S) : 0 ≤ icmReward η φHat φ s s' := mul_nonneg hη (sq_nonneg _)

end ToggleMDPAndRewards

/-! ### 3. Cycle Rank, Trajectory Frequency, and Spine Equivalence -/

section CycleRankAndSpines

/-- Cycle rank (first Betti number) `b_1(G) = |E(G)| + c(G) - |V(G)|` of a finite simple graph
(`src/attempts.tex:21`). -/
noncomputable def cycleRank {U : Type*} (G : SimpleGraph U) [Fintype U] [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card + Nat.card G.ConnectedComponent - Fintype.card U

/-- Definitional formula for `cycleRank`. -/
theorem cycleRank_def {U : Type*} (G : SimpleGraph U) [Fintype U] [DecidableRel G.Adj] :
    cycleRank G = G.edgeFinset.card + Nat.card G.ConnectedComponent - Fintype.card U := (rfl)

/-- `cycleRank G` in terms of `Fintype.card G.ConnectedComponent`. -/
theorem cycleRank_eq_fintypeCard {U : Type*} (G : SimpleGraph U) [Fintype U]
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent] :
    cycleRank G = G.edgeFinset.card + Fintype.card G.ConnectedComponent - Fintype.card U := by
  rw [cycleRank_def, Nat.card_eq_fintype_card]

/-- `cycleRank G` equals `G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card U`. -/
theorem cycleRank_eq_ncard {U : Type*} (G : SimpleGraph U) [Fintype U] [DecidableRel G.Adj] :
    cycleRank G = G.edgeSet.ncard + Nat.card G.ConnectedComponent - Nat.card U := by
  rw [cycleRank_def, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard,
    ← Nat.card_eq_fintype_card]

private noncomputable def connectedComponentEquivOfReachableEq {U : Type*}
    {F G : SimpleGraph U} (hreach : F.Reachable = G.Reachable) :
    F.ConnectedComponent ≃ G.ConnectedComponent where
  toFun := Quot.lift (fun u ↦ G.connectedComponentMk u) fun _ _ (hab : F.Reachable _ _) ↦
    SimpleGraph.ConnectedComponent.sound (hreach ▸ hab)
  invFun := Quot.lift (fun u ↦ F.connectedComponentMk u) fun _ _ (hab : G.Reachable _ _) ↦
    SimpleGraph.ConnectedComponent.sound (hreach.symm ▸ hab)
  left_inv c := c.ind fun _ ↦ rfl
  right_inv c := c.ind fun _ ↦ rfl

/-- Spanning-forest inequality `|U| ≤ |E(G)| + c(G)` on any finite simple graph `G`, ensuring
`cycleRank G` suffers no natural-subtraction truncation. -/
theorem card_le_card_edgeFinset_add_card_connectedComponent {U : Type*} (G : SimpleGraph U)
    [Fintype U] [DecidableRel G.Adj] [Fintype G.ConnectedComponent] :
    Fintype.card U ≤ G.edgeFinset.card + Fintype.card G.ConnectedComponent := by
  obtain ⟨F, hFG, hFacyc, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hcomp : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent :=
    Nat.card_congr (connectedComponentEquivOfReachableEq hreach)
  have heuler := hFacyc.ncard_edgeSet_add_card_connectedComponent
  have hle_edge : F.edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFG) (Set.toFinite G.edgeSet)
  rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hcomp]; omega

/-- A finite simple graph `G` has cycle rank `0` iff `G` is acyclic (`src/attempts.tex:28`). -/
theorem cycleRank_eq_zero_iff_isAcyclic {U : Type*} (G : SimpleGraph U)
    [Fintype U] [DecidableRel G.Adj] : cycleRank G = 0 ↔ G.IsAcyclic := by
  have hle := card_le_card_edgeFinset_add_card_connectedComponent G
  rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hle
  constructor
  · intro h0
    obtain ⟨F, hFG, hFacyc, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
    have hcomp : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent :=
      Nat.card_congr (connectedComponentEquivOfReachableEq hreach)
    have heuler := hFacyc.ncard_edgeSet_add_card_connectedComponent
    rw [cycleRank_eq_ncard] at h0; have hcard_eq : F.edgeSet.ncard = G.edgeSet.ncard := by omega
    exact (SimpleGraph.edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hFG)
      (le_of_eq hcard_eq.symm) (Set.toFinite G.edgeSet))) ▸ hFacyc
  · intro hacyc; rw [cycleRank_eq_ncard, hacyc.ncard_edgeSet_add_card_connectedComponent, tsub_self]

/-- Every finite tree has cycle rank `0`. -/
theorem cycleRank_eq_zero_of_isTree {U : Type*} {G : SimpleGraph U}
    [Fintype U] [DecidableRel G.Adj] (hT : G.IsTree) : cycleRank G = 0 :=
  (cycleRank_eq_zero_iff_isAcyclic G).mpr hT.isAcyclic

/-- Minimum cycle rank along a finite trajectory prefix `0, ..., T`. -/
noncomputable def minCycleRank {V : Type*} [DecidableEq V] {d : ℕ}
    (τ : ℕ → Finset {s : Finset V // s.card = d}) (T : ℕ) : ℕ :=
  (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
    fun t ↦ cycleRank (SimpleGraph.generatorGraph (τ t))

/-- Definitional formula for `minCycleRank`. -/
theorem minCycleRank_def {V : Type*} [DecidableEq V] {d : ℕ}
    (τ : ℕ → Finset {s : Finset V // s.card = d}) (T : ℕ) :
    minCycleRank τ T = (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
      fun t ↦ cycleRank (SimpleGraph.generatorGraph (τ t)) := (rfl)

/-- Every prefix state `t ≤ T` has cycle rank at least `minCycleRank τ T`. -/
theorem minCycleRank_le {V : Type*} [DecidableEq V] {d : ℕ}
    (τ : ℕ → Finset {s : Finset V // s.card = d}) {T t : ℕ} (ht : t ≤ T) :
    minCycleRank τ T ≤ cycleRank (SimpleGraph.generatorGraph (τ t)) :=
  Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Minimum cycle rank `min_{t ≥ 0} b_1(s_t)` along an infinite state-action trajectory. -/
noncomputable def trajMinCycleRank {V : Type*} [DecidableEq V] {d : ℕ}
    (τ : ℕ → Finset {s : Finset V // s.card = d} × {s : Finset V // s.card = d}) : ℕ :=
  ⨅ t : ℕ, cycleRank (SimpleGraph.generatorGraph (τ t).1)

/-- Definitional formula for `trajMinCycleRank`. -/
theorem trajMinCycleRank_def {V : Type*} [DecidableEq V] {d : ℕ}
    (τ : ℕ → Finset {s : Finset V // s.card = d} × {s : Finset V // s.card = d}) :
    trajMinCycleRank τ = ⨅ t : ℕ, cycleRank (SimpleGraph.generatorGraph (τ t).1) := (rfl)

/-- Every step `t : ℕ` satisfies `trajMinCycleRank τ ≤ cycleRank (generatorGraph (τ t).1)`. -/
theorem trajMinCycleRank_le {V : Type*} [DecidableEq V] {d : ℕ}
    (τ : ℕ → Finset {s : Finset V // s.card = d} × {s : Finset V // s.card = d}) (t : ℕ) :
    trajMinCycleRank τ ≤ cycleRank (SimpleGraph.generatorGraph (τ t).1) := Nat.sInf_le ⟨t, rfl⟩

/-- `trajMinCycleRank τ` is attained at some finite step `t₀ : ℕ`. -/
theorem exists_trajMinCycleRank_eq {V : Type*} [DecidableEq V] {d : ℕ}
    (τ : ℕ → Finset {s : Finset V // s.card = d} × {s : Finset V // s.card = d}) :
    ∃ t₀ : ℕ, trajMinCycleRank τ = cycleRank (SimpleGraph.generatorGraph (τ t₀).1) :=
  let ⟨t₀, ht₀⟩ := Nat.sInf_mem
    (Set.range_nonempty fun t : ℕ ↦ cycleRank (SimpleGraph.generatorGraph (τ t).1))
  ⟨t₀, ht₀.symm⟩

/-- Finite-prefix minimum cycle rank stabilizes to `trajMinCycleRank` for large horizons `T`. -/
theorem minCycleRank_eq_trajMinCycleRank_eventually {V : Type*} [DecidableEq V] {d : ℕ}
    (τ : ℕ → Finset {s : Finset V // s.card = d} × {s : Finset V // s.card = d}) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, minCycleRank (fun t ↦ (τ t).1) T = trajMinCycleRank τ := by
  obtain ⟨t₀, ht₀⟩ := exists_trajMinCycleRank_eq τ; refine ⟨t₀, fun T hT ↦ le_antisymm ?_ ?_⟩
  · rw [ht₀]; exact minCycleRank_le (fun t ↦ (τ t).1) hT
  · exact Finset.le_inf' _ _ fun t _ ↦ trajMinCycleRank_le τ t

private lemma tsum_trajInf_eq_one {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [Countable S]
    (f : S → ℕ) (μ : Measure (ℕ → S × A)) [IsProbabilityMeasure μ] :
    ∑' n : ℕ, μ.real {τ | (⨅ t : ℕ, f (τ t).1) = n} = 1 := by
  let val : (ℕ → S × A) → ℕ := fun τ ↦ ⨅ t : ℕ, f (τ t).1
  let B : ℕ → Set (ℕ → S × A) := fun n ↦ {τ | val τ = n}
  have hmeas_t : ∀ t : ℕ, Measurable (fun τ : ℕ → S × A ↦ f (τ t).1) := fun t ↦
    (measurable_of_countable f).comp (measurable_fst.comp (measurable_pi_apply t))
  have hmeas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦ by
    have hset : B n = (⋂ t : ℕ, {τ | n ≤ f (τ t).1}) ∩ (⋃ t : ℕ, {τ | f (τ t).1 = n}) := by
      ext τ
      simp only [B, val, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · rintro rfl; obtain ⟨t₀, ht₀⟩ := Nat.sInf_mem (Set.range_nonempty fun t : ℕ ↦ f (τ t).1)
        exact ⟨fun t ↦ Nat.sInf_le ⟨t, rfl⟩, t₀, ht₀⟩
      · rintro ⟨hle, t₀, ht₀⟩
        exact le_antisymm (Nat.sInf_le (⟨t₀, ht₀⟩ : n ∈ Set.range fun t : ℕ ↦ f (τ t).1))
          (le_csInf (Set.range_nonempty _) fun m ⟨t, hm⟩ ↦ hm ▸ hle t)
    rw [hset]
    exact (MeasurableSet.iInter fun t ↦ measurableSet_le measurable_const (hmeas_t t)).inter
      (MeasurableSet.iUnion fun t ↦ measurableSet_eq_fun (hmeas_t t) measurable_const)
  have hdisj : Pairwise fun m n ↦ Disjoint (B m) (B n) := fun _ _ hmn ↦
    Set.disjoint_left.mpr fun _ hm hn ↦ hmn (hm.symm.trans hn)
  have hunion : (⋃ n : ℕ, B n) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun τ ↦ Set.mem_iUnion.mpr ⟨val τ, rfl⟩
  have hsum : ∑' n : ℕ, μ (B n) = 1 := by rw [← measure_iUnion hdisj hmeas, hunion, measure_univ]
  have hreal : ∑' n : ℕ, (μ (B n)).toReal = (∑' n : ℕ, μ (B n)).toReal :=
    (ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top μ (B n)).symm
  rw [hsum, ENNReal.toReal_one] at hreal; simpa only [Measure.real, B, val] using hreal

/-- Trajectory frequency `f_π(n) = P_π(min_{t ≥ 0} b_1(s_t) = n)` of minimal cycle rank `n`
starting from `s₀` (`eq:frequency`, `src/attempts.tex:25-27`). -/
noncomputable def minCycleRankFreq {V : Type u} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : Finset {s : Finset V // s.card = d} → {s : Finset V // s.card = d} →
      PMF (Finset {s : Finset V // s.card = d}))
    (π : MDP.HistoryPolicy (Finset {s : Finset V // s.card = d}) {s : Finset V // s.card = d})
    (s₀ : Finset {s : Finset V // s.card = d}) (n : ℕ) : ℝ :=
  (MDP.trajMeasure P π s₀).real {τ | trajMinCycleRank τ = n}

/-- Definitional formula for `minCycleRankFreq`. -/
theorem minCycleRankFreq_def {V : Type u} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : Finset {s : Finset V // s.card = d} → {s : Finset V // s.card = d} →
      PMF (Finset {s : Finset V // s.card = d}))
    (π : MDP.HistoryPolicy (Finset {s : Finset V // s.card = d}) {s : Finset V // s.card = d})
    (s₀ : Finset {s : Finset V // s.card = d}) (n : ℕ) : minCycleRankFreq P π s₀ n =
      (MDP.trajMeasure P π s₀).real {τ | trajMinCycleRank τ = n} := (rfl)

/-- Nonnegativity of `minCycleRankFreq`. -/
theorem minCycleRankFreq_nonneg {V : Type u} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : Finset {s : Finset V // s.card = d} → {s : Finset V // s.card = d} →
      PMF (Finset {s : Finset V // s.card = d}))
    (π : MDP.HistoryPolicy (Finset {s : Finset V // s.card = d}) {s : Finset V // s.card = d})
    (s₀ : Finset {s : Finset V // s.card = d}) (n : ℕ) :
    0 ≤ minCycleRankFreq P π s₀ n := measureReal_nonneg

/-- The trajectory cycle-rank frequencies `f_π(n)` sum to `1` over `n : ℕ`. -/
theorem tsum_minCycleRankFreq {V : Type u} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : Finset {s : Finset V // s.card = d} → {s : Finset V // s.card = d} →
      PMF (Finset {s : Finset V // s.card = d}))
    (π : MDP.HistoryPolicy (Finset {s : Finset V // s.card = d}) {s : Finset V // s.card = d})
    (s₀ : Finset {s : Finset V // s.card = d}) : ∑' n : ℕ, minCycleRankFreq P π s₀ n = 1 := by
  simpa only [minCycleRankFreq_def, trajMinCycleRank_def] using
    tsum_trajInf_eq_one (fun S ↦ cycleRank (SimpleGraph.generatorGraph S))
      (MDP.trajMeasure P π s₀)

private lemma degree_pathGraph_le_two (n : ℕ) (i : Fin n) :
    (SimpleGraph.pathGraph n).degree i ≤ 2 := by
  let targets : Finset ℕ := {(i : ℕ) + 1, (i : ℕ) - 1}
  have hcard : ((SimpleGraph.pathGraph n).neighborFinset i).card ≤ targets.card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hj
    simp only [targets, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]; omega
  exact (SimpleGraph.card_neighborFinset_eq_degree _ i).symm.trans_le
    (hcard.trans Finset.card_le_two)

private lemma degree_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) [G.LocallyFinite] [H.LocallyFinite] (v : V) : G.degree v = H.degree (e v) := by
  rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
  exact Fintype.card_congr (e.mapNeighborSet v)

/-- A family `S` is a spine (`IsSpine d S`) iff `generatorGraph S` is a tree of maximum degree at
most `2` satisfying `d < (generatorGraph S).diam` (`src/HRL.tex:14-16`). -/
theorem isSpine_iff_isTree_maxDeg_two_and_lt_diam {V : Type*} [DecidableEq V] {d : ℕ}
    (S : Finset {s : Finset V // s.card = d}) :
    IsSpine d S ↔ (SimpleGraph.generatorGraph S).IsTree ∧
      (∀ v : S, (SimpleGraph.generatorGraph S).degree v ≤ 2) ∧
      d < (SimpleGraph.generatorGraph S).diam := by
  rw [isSpine_iff]; constructor
  · rintro ⟨⟨e⟩, hlt⟩
    have hne : S.card ≠ 0 := fun h0 ↦ by
      have hsub : Subsingleton S := by
        rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe, h0]; exact zero_le_one
      have hd0 : (SimpleGraph.generatorGraph S).diam = 0 :=
        SimpleGraph.diam_eq_zero.mpr (Or.inr hsub)
      omega
    refine ⟨e.isTree_iff.mpr (SimpleGraph.isTree_pathGraph.mpr hne), fun v ↦ ?_, hlt⟩
    rw [degree_eq_of_iso e v]; exact degree_pathGraph_le_two S.card (e v)
  · rintro ⟨htree, hdeg, hlt⟩
    obtain ⟨e⟩ := SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two htree hdeg
    rw [Fintype.card_coe S] at e; exact ⟨⟨e⟩, hlt⟩

end CycleRankAndSpines

/-! ### 4. Supporting Spines and Chained Constrained Options -/

section SupportingSpinesAndOptions

private lemma dist_getVert_eq_index {U : Type*} {G : SimpleGraph U} {u v : U}
    (hconn : G.Connected) {p : G.Walk u v} (hp : p.length = G.dist u v)
    {k : ℕ} (hk : k ≤ p.length) : G.dist u (p.getVert k) = k := by
  have h1 : G.dist u (p.getVert k) ≤ k := by
    have ht := SimpleGraph.dist_le (p.take k)
    rwa [SimpleGraph.Walk.take_length, min_eq_left hk] at ht
  have h2 : G.dist (p.getVert k) v ≤ p.length - k := by
    have hd := SimpleGraph.dist_le (p.drop k); rwa [SimpleGraph.Walk.drop_length] at hd
  have htri := hconn.dist_triangle (u := u) (v := p.getVert k) (w := v); omega

private lemma iso_ediam_eq {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W} (e : G ≃g H) :
    G.ediam = H.ediam := le_antisymm
  (SimpleGraph.ediam_le_of_edist_le fun x y ↦ by
    rw [← e.edist_eq x y]; exact SimpleGraph.edist_le_ediam)
  (SimpleGraph.ediam_le_of_edist_le fun x y ↦ by
    rw [← e.symm.edist_eq x y]; exact SimpleGraph.edist_le_ediam)

/-- Every non-Hirsch ideal `S_T` contains a supporting spine `s₀ ⊆ S_T` (`src/HRL.tex:60`). -/
theorem exists_supportingSpine_of_isNonHirsch {V : Type u} [DecidableEq V]
    {k : Type u} [Field k] {d : ℕ} {S_T : Finset {s : Finset V // s.card = d}}
    (hNH : IsNonHirsch k S_T) :
    ∃ s₀ : Finset {s : Finset V // s.card = d}, s₀ ⊆ S_T ∧ IsSupportingSpine k s₀ := by
  let G_T := SimpleGraph.generatorGraph S_T; have hconn : G_T.Connected := hNH.connected
  have _ : Nonempty S_T := hconn.nonempty; obtain ⟨u, v, huv_dist⟩ := G_T.exists_dist_eq_diam
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
  let s₀ : Finset {s : Finset V // s.card = d} := (p.support.map Subtype.val).toFinset
  have hs₀_sub : s₀ ⊆ S_T := fun _ hx ↦ by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact y.2
  have hs₀_card : s₀.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup (hp_path.support_nodup.map Subtype.val_injective),
      List.length_map, p.length_support]
  let φ : Fin (p.length + 1) → s₀ := fun i ↦ ⟨(p.getVert i.1).1,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p.getVert i.1, p.getVert_mem_support i.1, rfl⟩)⟩
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    have hval : p.getVert i.1 = p.getVert j.1 := Subtype.ext (congrArg (Subtype.val : s₀ → _) hij)
    rw [p.getVert_eq_support_getElem (Nat.le_of_lt_succ i.2),
      p.getVert_eq_support_getElem (Nat.le_of_lt_succ j.2)] at hval
    have hi : (i : ℕ) < p.support.length := by rw [p.length_support]; exact i.2
    have hj : (j : ℕ) < p.support.length := by rw [p.length_support]; exact j.2
    exact Fin.ext ((hp_path.support_nodup.getElem_inj_iff).mp hval)
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨z, hz_mem, hz_val⟩ := List.mem_map.mp (List.mem_toFinset.mp y.2)
    obtain ⟨i, hiz, hile⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz_mem
    exact ⟨⟨i, Nat.lt_succ_of_le hile⟩, Subtype.ext (by simp [φ, hiz, hz_val])⟩
  let eEquiv : Fin (p.length + 1) ≃ s₀ := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have he_adj : ∀ i j : Fin (p.length + 1), (SimpleGraph.pathGraph (p.length + 1)).Adj i j ↔
      (SimpleGraph.generatorGraph s₀).Adj (eEquiv i) (eEquiv j) := fun i j ↦ by
    constructor
    · intro hadj; rw [SimpleGraph.pathGraph_adj] at hadj
      have hadj_T : G_T.Adj (p.getVert i.1) (p.getVert j.1) := by
        rcases hadj with hij | hji
        · rw [← hij]; exact p.adj_getVert_succ (by omega)
        · rw [← hji]; exact (p.adj_getVert_succ (by omega)).symm
      rw [SimpleGraph.generatorGraph_adj]; exact (SimpleGraph.generatorGraph_adj S_T _ _).mp hadj_T
    · intro hadj
      have hadj_T : G_T.Adj (p.getVert i.1) (p.getVert j.1) :=
        (SimpleGraph.generatorGraph_adj S_T _ _).mpr
          ((SimpleGraph.generatorGraph_adj s₀ _ _).mp hadj)
      have hne : i ≠ j := fun heq ↦ hadj_T.ne (by subst heq; rfl)
      have hdiff := SimpleGraph.Adj.diff_dist_adj (u := u) hadj_T
      rw [dist_getVert_eq_index hconn hp_len (Nat.le_of_lt_succ i.2),
        dist_getVert_eq_index hconn hp_len (Nat.le_of_lt_succ j.2)] at hdiff
      rw [SimpleGraph.pathGraph_adj]; rcases hdiff with heq | hsucc | _
      · exact absurd (Fin.ext heq.symm) hne
      · exact Or.inl hsucc.symm
      · have hij_ne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h); omega
  let castEquiv : Fin s₀.card ≃ Fin (p.length + 1) :=
    ⟨Fin.cast hs₀_card, Fin.cast hs₀_card.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let iso : SimpleGraph.pathGraph s₀.card ≃g SimpleGraph.generatorGraph s₀ :=
    { toEquiv := castEquiv.trans eEquiv
      map_rel_iff' := fun {a b} ↦ by
        have h1 : (SimpleGraph.pathGraph s₀.card).Adj a b ↔
            (SimpleGraph.pathGraph (p.length + 1)).Adj
              (Fin.cast hs₀_card a) (Fin.cast hs₀_card b) := by simp [SimpleGraph.pathGraph_adj]
        rw [h1, he_adj]; rfl }
  have hdiam_eq : (SimpleGraph.generatorGraph s₀).diam = G_T.diam := by
    rw [SimpleGraph.diam, iso_ediam_eq iso.symm, SimpleGraph.ediam_pathGraph, hs₀_card,
      Nat.add_sub_cancel, ENat.toNat_natCast, hp_len, huv_dist]
  let u₀ : s₀ := φ ⟨0, Nat.zero_lt_succ p.length⟩
  let v₀ : s₀ := φ ⟨p.length, Nat.lt_succ_self p.length⟩
  have hu₀_val : (⟨u₀.1, hs₀_sub u₀.2⟩ : S_T) = u :=
    Subtype.ext (by change (p.getVert 0).1 = u.1; rw [SimpleGraph.Walk.getVert_zero])
  have hv₀_val : (⟨v₀.1, hs₀_sub v₀.2⟩ : S_T) = v :=
    Subtype.ext (by change (p.getVert p.length).1 = v.1; rw [SimpleGraph.Walk.getVert_length])
  have hdist_s₀ : (SimpleGraph.generatorGraph s₀).dist u₀ v₀ =
      (SimpleGraph.generatorGraph s₀).diam := by
    have hed_s₀ : (SimpleGraph.generatorGraph s₀).ediam ≠ ⊤ := by
      rw [iso_ediam_eq iso.symm, SimpleGraph.ediam_pathGraph]; exact ENat.natCast_ne_top _
    have _ : Nonempty s₀ := ⟨u₀⟩; have hs₀_conn : (SimpleGraph.generatorGraph s₀).Connected :=
      SimpleGraph.connected_iff_ediam_ne_top.mpr hed_s₀
    have hge_T : G_T.dist ⟨u₀.1, hs₀_sub u₀.2⟩ ⟨v₀.1, hs₀_sub v₀.2⟩ ≤
        (SimpleGraph.generatorGraph s₀).dist u₀ v₀ := by
      obtain ⟨q, hq_len⟩ := hs₀_conn.exists_walk_length_eq_dist u₀ v₀
      let emb : SimpleGraph.generatorGraph s₀ →g G_T := ⟨fun x ↦ ⟨x.1, hs₀_sub x.2⟩,
        fun h ↦ (SimpleGraph.generatorGraph_adj S_T _ _).mpr
          ((SimpleGraph.generatorGraph_adj s₀ _ _).mp h)⟩
      have hle := SimpleGraph.dist_le (q.map emb); rwa [SimpleGraph.Walk.length_map, hq_len] at hle
    rw [hu₀_val, hv₀_val, huv_dist, ← hdiam_eq] at hge_T
    exact le_antisymm (SimpleGraph.dist_le_diam hed_s₀ (u := u₀) (v := v₀)) hge_T
  refine ⟨s₀, hs₀_sub, ?_⟩; rw [isSupportingSpine_iff, isSpine_iff]
  refine ⟨⟨⟨iso.symm⟩, by rw [hdiam_eq]; exact hNH.lt_diam⟩, S_T, hs₀_sub, hNH,
    u₀, v₀, hdist_s₀, ?_, hdiam_eq⟩
  rw [hu₀_val, hv₀_val, huv_dist]

/-- Initialization set `I_S` of spine option `ω_S`: single-generator states (`src/HRL.tex:94`). -/
def optionInitS {V : Type*} {d : ℕ} : Set (Finset {s : Finset V // s.card = d}) := {S | S.card = 1}

/-- Definitional formula for `optionInitS`. -/
theorem optionInitS_def {V : Type*} {d : ℕ} :
    (optionInitS : Set (Finset {s : Finset V // s.card = d})) = {S | S.card = 1} := (rfl)

/-- Membership characterization for `optionInitS`. -/
@[simp, grind =]
theorem mem_optionInitS_iff {V : Type*} {d : ℕ} {S : Finset {s : Finset V // s.card = d}} :
    S ∈ (optionInitS : Set (Finset {s : Finset V // s.card = d})) ↔ S.card = 1 := Iff.rfl

/-- Termination set `β_S` of spine option `ω_S`: spines of diameter `> d` (`src/HRL.tex:94`). -/
def optionTermS {V : Type*} [DecidableEq V] (d : ℕ) :
    Set (Finset {s : Finset V // s.card = d}) := {S | IsSpine d S}

/-- Definitional formula for `optionTermS`. -/
theorem optionTermS_def {V : Type*} [DecidableEq V] (d : ℕ) :
    (optionTermS (V := V) d) = {S | IsSpine d S} := (rfl)

/-- Membership characterization for `optionTermS`. -/
@[grind =] theorem mem_optionTermS_iff {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} : S ∈ optionTermS d ↔ IsSpine d S := Iff.rfl

/-- Initialization set `I_L = β_S` of linearization option `ω_L` (`src/HRL.tex:94`). -/
def optionInitL {V : Type*} [DecidableEq V] (d : ℕ) :
    Set (Finset {s : Finset V // s.card = d}) := optionTermS d

/-- Definitional formula for `optionInitL`. -/
theorem optionInitL_def {V : Type*} [DecidableEq V] (d : ℕ) :
    (optionInitL (V := V) d) = optionTermS d := (rfl)

/-- Membership characterization for `optionInitL`. -/
@[grind =] theorem mem_optionInitL_iff {V : Type*} [DecidableEq V] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} : S ∈ optionInitL d ↔ IsSpine d S := Iff.rfl

/-- Termination set `β_L` of option `ω_L`: non-Hirsch ideals (`src/HRL.tex:94`). -/
def optionTermL {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ} :
    Set (Finset {s : Finset V // s.card = d}) := {S | IsNonHirsch k S}

/-- Definitional formula for `optionTermL`. -/
theorem optionTermL_def {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ} :
    (optionTermL (V := V) k (d := d)) = {S | IsNonHirsch k S} := (rfl)

/-- Membership characterization for `optionTermL`. -/
@[grind =] theorem mem_optionTermL_iff {V : Type u} [DecidableEq V] (k : Type u) [Field k] {d : ℕ}
    {S : Finset {s : Finset V // s.card = d}} : S ∈ optionTermL k ↔ IsNonHirsch k S := Iff.rfl

/-- Spine-option intra-option constraint `C_S(s)` (`eq:constraintS`, `src/HRL.tex:97`). -/
def constraintS {V : Type*} [DecidableEq V] {d : ℕ}
    (s : Finset {s : Finset V // s.card = d}) : Set {s : Finset V // s.card = d} :=
  {a | (SimpleGraph.generatorGraph s).diam < (SimpleGraph.generatorGraph (toggleAction s a)).diam ∧
    (SimpleGraph.generatorGraph (toggleAction s a)).ediam ≠ ⊤}

/-- Definitional formula for `constraintS`. -/
theorem constraintS_def {V : Type*} [DecidableEq V] {d : ℕ}
    (s : Finset {s : Finset V // s.card = d}) : constraintS s =
      {a | (SimpleGraph.generatorGraph s).diam <
          (SimpleGraph.generatorGraph (toggleAction s a)).diam ∧
        (SimpleGraph.generatorGraph (toggleAction s a)).ediam ≠ ⊤} := (rfl)

/-- Membership characterization for `constraintS`. -/
@[grind =] theorem mem_constraintS_iff {V : Type*} [DecidableEq V] {d : ℕ}
    {s : Finset {s : Finset V // s.card = d}} {a : {s : Finset V // s.card = d}} :
    a ∈ constraintS s ↔ (SimpleGraph.generatorGraph s).diam <
        (SimpleGraph.generatorGraph (toggleAction s a)).diam ∧
      (SimpleGraph.generatorGraph (toggleAction s a)).ediam ≠ ⊤ := Iff.rfl

/-- Linearization-option intra-option constraint `C_L(s)` (`eq:constraintL`, `src/HRL.tex:101`). -/
def constraintL {V : Type*} [DecidableEq V] (d : ℕ)
    (s : Finset {s : Finset V // s.card = d}) : Set {s : Finset V // s.card = d} :=
  {a | d < (SimpleGraph.generatorGraph (toggleAction s a)).diam}

/-- Definitional formula for `constraintL`. -/
theorem constraintL_def {V : Type*} [DecidableEq V] (d : ℕ)
    (s : Finset {s : Finset V // s.card = d}) :
    constraintL d s = {a | d < (SimpleGraph.generatorGraph (toggleAction s a)).diam} := (rfl)

/-- Membership characterization for `constraintL`. -/
@[simp, grind =] theorem mem_constraintL_iff {V : Type*} [DecidableEq V] {d : ℕ}
    {s : Finset {s : Finset V // s.card = d}} {a : {s : Finset V // s.card = d}} :
    a ∈ constraintL d s ↔ d < (SimpleGraph.generatorGraph (toggleAction s a)).diam := Iff.rfl

/-- Every spine `s₀` can be built from a single-node state in `optionInitS` by a finite toggle
trajectory staying strictly inside `constraintS`. -/
theorem exists_spine_trajectory_from_singleton {V : Type*} [DecidableEq V] {d : ℕ}
    {s₀ : Finset {s : Finset V // s.card = d}} (hS : IsSpine d s₀) :
    ∃ (T : ℕ) (t : Fin (T + 1) → Finset {s : Finset V // s.card = d})
      (a : Fin T → {s : Finset V // s.card = d}),
      t 0 ∈ optionInitS ∧ t (Fin.last T) = s₀ ∧ s₀ ∈ optionTermS d ∧
        (∀ i : Fin T, t i.succ = toggleAction (t i.castSucc) (a i)) ∧
        (∀ i : Fin T, a i ∈ constraintS (t i.castSucc)) := by
  have hcard2 : 2 ≤ s₀.card := by have := hS.two_le_card; omega
  obtain ⟨⟨e⟩, -⟩ := (isSpine_iff d s₀).mp hS
  let T : ℕ := s₀.card - 1; have hT_eq : T + 1 = s₀.card := by omega
  let v : Fin (T + 1) → s₀ := fun i ↦ e.symm (Fin.cast hT_eq i)
  have hv_inj : Function.Injective v := fun _ _ hij ↦
    Fin.ext (congrArg Fin.val (Fin.cast_injective hT_eq (e.symm.injective hij)))
  let t : Fin (T + 1) → Finset {s : Finset V // s.card = d} := fun k ↦
    (Finset.univ.filter fun i : Fin (T + 1) ↦ i.1 ≤ k.1).image fun i ↦ (v i).1
  let a : Fin T → {s : Finset V // s.card = d} := fun i ↦ (v i.succ).1
  have ht_card0 : (t 0).card = 1 := by
    have h0 : t 0 = {(v 0).1} := by
      ext x; simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_zero, Nat.le_zero, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi0, h⟩ ↦ by subst h; exact congrArg (fun k ↦ (v k).1) (Fin.ext hi0),
        fun h ↦ ⟨0, rfl, h.symm⟩⟩
    rw [h0, Finset.card_singleton]
  have ht_last : t (Fin.last T) = s₀ := by
    ext x; simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_last]
    refine ⟨fun ⟨i, _, h⟩ ↦ h ▸ (v i).2, fun hx ↦ ?_⟩; obtain ⟨j, hj⟩ := e.symm.surjective ⟨x, hx⟩
    exact ⟨Fin.cast hT_eq.symm j, Nat.le_of_lt_succ (by simp [hT_eq]),
      congrArg Subtype.val (by simpa only [v, Fin.cast_cast, Fin.cast_refl, Equiv.refl_apply]
        using hj)⟩
  have ht_step : ∀ i : Fin T, t i.succ = toggleAction (t i.castSucc) (a i) := fun i ↦ by
    have hnot : a i ∉ t i.castSucc := by
      simp only [t, a, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_castSucc]
      rintro ⟨j, hj_le, hj_eq⟩
      have hval := congrArg Fin.val (hv_inj (Subtype.ext hj_eq)); simp only [Fin.val_succ] at hval
      omega
    rw [toggleAction_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    ext x; simp only [t, a, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
    constructor
    · rintro ⟨j, hj_le, rfl⟩
      rcases Nat.lt_or_eq_of_le hj_le with hlt | heq
      · exact Or.inr ⟨j, Nat.le_of_lt_succ hlt, rfl⟩
      · exact Or.inl (congrArg (fun k ↦ (v k).1) (Fin.ext heq))
    · rintro (rfl | ⟨j, hj_le, rfl⟩)
      · exact ⟨i.succ, le_rfl, rfl⟩
      · exact ⟨j, Nat.le_succ_of_le hj_le, rfl⟩
  have ht_diam : ∀ k : Fin (T + 1), (SimpleGraph.generatorGraph (t k)).diam = k.1 ∧
      (SimpleGraph.generatorGraph (t k)).ediam ≠ ⊤ := fun k ↦ by
    let φk : Fin (k.1 + 1) → t k := fun j ↦
      ⟨(v ⟨j.1, lt_of_le_of_lt (Nat.le_of_lt_succ j.2) k.2⟩).1, Finset.mem_image.mpr
        ⟨⟨j.1, lt_of_le_of_lt (Nat.le_of_lt_succ j.2) k.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.2⟩, rfl⟩⟩
    have hφk_inj : Function.Injective φk := fun _ _ hj ↦ Fin.ext (congrArg
      (Fin.val : Fin (T + 1) → ℕ) (hv_inj (Subtype.ext (congrArg (Subtype.val : t k → _) hj))))
    have hφk_surj : Function.Surjective φk := fun y ↦ by
      obtain ⟨i, hi_mem, hi_eq⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨i.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hi_mem).2⟩, Subtype.ext hi_eq⟩
    let ek : SimpleGraph.generatorGraph (t k) ≃g SimpleGraph.pathGraph (k.1 + 1) :=
      RelIso.symm ⟨Equiv.ofBijective φk ⟨hφk_inj, hφk_surj⟩, fun {j₁ j₂} ↦ by
        have h1 : (SimpleGraph.generatorGraph (t k)).Adj
              ((Equiv.ofBijective φk ⟨hφk_inj, hφk_surj⟩) j₁)
              ((Equiv.ofBijective φk ⟨hφk_inj, hφk_surj⟩) j₂) ↔
            (SimpleGraph.generatorGraph s₀).Adj
              (e.symm (Fin.cast hT_eq ⟨j₁.1, lt_of_le_of_lt (Nat.le_of_lt_succ j₁.2) k.2⟩))
              (e.symm (Fin.cast hT_eq ⟨j₂.1, lt_of_le_of_lt (Nat.le_of_lt_succ j₂.2) k.2⟩)) := by
          rw [SimpleGraph.generatorGraph_adj, SimpleGraph.generatorGraph_adj]; rfl
        rw [h1, e.symm.map_rel_iff]; simp [SimpleGraph.pathGraph_adj]⟩
    rw [SimpleGraph.diam, iso_ediam_eq ek, SimpleGraph.ediam_pathGraph, Nat.add_sub_cancel,
      ENat.toNat_natCast]; exact ⟨rfl, ENat.natCast_ne_top _⟩
  refine ⟨T, t, a, (mem_optionInitS_iff.mpr ht_card0), ht_last, mem_optionTermS_iff.mpr hS,
    ht_step, fun i ↦ ?_⟩
  rw [mem_constraintS_iff, ← ht_step i]
  exact ⟨by rw [(ht_diam i.castSucc).1, (ht_diam i.succ).1]; exact Nat.lt_succ_self i.1,
    (ht_diam i.succ).2⟩

private lemma generatorGraph_connected_insert_of_adj {V : Type*} [DecidableEq V] {d : ℕ}
    {s : Finset {s : Finset V // s.card = d}} (hs_conn : (SimpleGraph.generatorGraph s).Connected)
    {w a : {s : Finset V // s.card = d}} (hw : w ∈ s) (hadj : (w.1 ∩ a.1).card + 1 = d) :
    (SimpleGraph.generatorGraph (insert a s)).Connected := by
  let G' := SimpleGraph.generatorGraph (insert a s)
  have hs_sub : s ⊆ insert a s := Finset.subset_insert a s
  let w' : ↥(insert a s) := ⟨w, hs_sub hw⟩
  let a' : ↥(insert a s) := ⟨a, Finset.mem_insert_self a s⟩
  have _ : Nonempty ↥(insert a s) := ⟨a'⟩
  have hadj' : G'.Adj w' a' := (SimpleGraph.generatorGraph_adj (insert a s) w' a').mpr hadj
  have hreach_w' : ∀ z : ↥(insert a s), G'.Reachable z w' := fun z ↦ by
    rcases Finset.mem_insert.mp z.2 with hza | hzs
    · rw [show z = a' from Subtype.ext hza]; exact hadj'.symm.reachable
    · obtain ⟨p⟩ := hs_conn ⟨z.1, hzs⟩ ⟨w, hw⟩
      exact ⟨p.map ⟨fun x ↦ ⟨x.1, hs_sub x.2⟩, fun h ↦ (SimpleGraph.generatorGraph_adj
        (insert a s) _ _).mpr ((SimpleGraph.generatorGraph_adj s _ _).mp h)⟩⟩
  exact ⟨fun x y ↦ (hreach_w' x).trans (hreach_w' y).symm⟩

private lemma diam_lt_of_sub_connected {V : Type*} [DecidableEq V] {d : ℕ}
    {s₀ s s_T : Finset {s : Finset V // s.card = d}} {u v : s₀}
    (hs₀s : s₀ ⊆ s) (hss_T : s ⊆ s_T) (hs₀T : s₀ ⊆ s_T)
    (hs_conn : (SimpleGraph.generatorGraph s).Connected)
    (hdistT : (SimpleGraph.generatorGraph s_T).dist ⟨u.1, hs₀T u.2⟩ ⟨v.1, hs₀T v.2⟩ =
      (SimpleGraph.generatorGraph s_T).diam) (hltT : d < (SimpleGraph.generatorGraph s_T).diam) :
    d < (SimpleGraph.generatorGraph s).diam := by
  have _ : Nonempty ↥s := hs_conn.nonempty; have hed_s : (SimpleGraph.generatorGraph s).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp hs_conn
  have hdist_le : (SimpleGraph.generatorGraph s_T).dist ⟨u.1, hs₀T u.2⟩ ⟨v.1, hs₀T v.2⟩ ≤
      (SimpleGraph.generatorGraph s).dist ⟨u.1, hs₀s u.2⟩ ⟨v.1, hs₀s v.2⟩ := by
    obtain ⟨p, hp_len⟩ := hs_conn.exists_walk_length_eq_dist ⟨u.1, hs₀s u.2⟩ ⟨v.1, hs₀s v.2⟩
    let emb : SimpleGraph.generatorGraph s →g SimpleGraph.generatorGraph s_T :=
      ⟨fun x ↦ ⟨x.1, hss_T x.2⟩, fun h ↦ (SimpleGraph.generatorGraph_adj s_T _ _).mpr
        ((SimpleGraph.generatorGraph_adj s _ _).mp h)⟩
    have hle := SimpleGraph.dist_le (p.map emb); rwa [SimpleGraph.Walk.length_map, hp_len] at hle
  have hle_diam := hdist_le.trans (SimpleGraph.dist_le_diam hed_s)
  rw [hdistT] at hle_diam; exact lt_of_lt_of_le hltT hle_diam

/-- **Theorem (`thm:spineToLin`)**: given any supporting spine `s₀`, there exists a finite toggle
trajectory `s₀, ..., s_T` ending at a non-Hirsch ideal `s_T` such that every intermediate step
stays inside `constraintL d` and satisfies `d < (generatorGraph (s t)).diam`
(`src/appendices/linear_ideals.tex:183-187`). -/
theorem thm_spineToLin {V : Type u} [DecidableEq V] {k : Type u} [Field k] {d : ℕ}
    {s₀ : Finset {s : Finset V // s.card = d}} (hSupp : IsSupportingSpine k s₀) :
    ∃ (T : ℕ) (s : Fin (T + 1) → Finset {s : Finset V // s.card = d})
      (a : Fin T → {s : Finset V // s.card = d}), s 0 = s₀ ∧ IsNonHirsch k (s (Fin.last T)) ∧
        (∀ i : Fin T, s i.succ = toggleAction (s i.castSucc) (a i)) ∧
        (∀ i : Fin T, a i ∈ constraintL d (s i.castSucc)) ∧
        (∀ t : Fin (T + 1), d < (SimpleGraph.generatorGraph (s t)).diam) := by
  rcases (isSupportingSpine_iff k s₀).mp hSupp with ⟨hSpine, s_T, hs₀T, hNH, u, v, _, hdistT, _⟩
  have hstep : ∀ n : ℕ, ∀ s : Finset {s : Finset V // s.card = d},
      (s_T \ s).card = n → s₀ ⊆ s → s ⊆ s_T → (SimpleGraph.generatorGraph s).Connected →
      ∃ (T : ℕ) (traj : Fin (T + 1) → Finset {s : Finset V // s.card = d})
        (act : Fin T → {s : Finset V // s.card = d}), traj 0 = s ∧ traj (Fin.last T) = s_T ∧
          (∀ i : Fin T, traj i.succ = toggleAction (traj i.castSucc) (act i)) ∧
          (∀ i : Fin T, act i ∈ constraintL d (traj i.castSucc)) ∧
          (∀ t : Fin (T + 1), d < (SimpleGraph.generatorGraph (traj t)).diam) := by
    intro n; induction n with
    | zero =>
      intro s hcard _ hss_T _; have hs_eq : s = s_T := Finset.Subset.antisymm hss_T
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)); subst hs_eq
      exact ⟨0, fun _ ↦ s, Fin.elim0, rfl, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun _ ↦ hNH.lt_diam⟩
    | succ n ih =>
      intro s hcard hs₀s hss_T hs_conn
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (s_T \ s).card)
      obtain ⟨x₀, hx₀⟩ := hSpine.nonempty
      obtain ⟨q⟩ := hNH.connected ⟨x₀, hss_T (hs₀s hx₀)⟩ ⟨y₀, (Finset.mem_sdiff.mp hy₀).1⟩
      obtain ⟨dart, _, hw_mem, ha_nmem⟩ := q.exists_boundary_dart {z : s_T | z.1 ∈ s}
        (hs₀s hx₀) (Finset.mem_sdiff.mp hy₀).2
      let w := dart.fst; let a := dart.snd; have ha_ns : a.1 ∉ s := ha_nmem
      let s' : Finset {s : Finset V // s.card = d} := toggleAction s a.1
      have hs'_eq : s' = insert a.1 s := by
        dsimp [s']; rw [toggleAction_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h ha_ns]
      have hs₀s' : s₀ ⊆ s' := hs₀s.trans (by rw [hs'_eq]; exact Finset.subset_insert _ _)
      have hs'_sub_T : s' ⊆ s_T := by rw [hs'_eq]; exact Finset.insert_subset a.2 hss_T
      have hs'_conn : (SimpleGraph.generatorGraph s').Connected := by
        rw [hs'_eq]; exact generatorGraph_connected_insert_of_adj hs_conn hw_mem
          ((SimpleGraph.generatorGraph_adj s_T w a).mp dart.adj)
      have hcard' : (s_T \ s').card = n := by
        have hsdiff' : s_T \ s' = (s_T \ s).erase a.1 := by
          rw [hs'_eq]; ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
            not_or]; tauto
        rw [hsdiff', Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨a.2, ha_ns⟩), hcard]; omega
      have hdiam_s := diam_lt_of_sub_connected hs₀s hss_T hs₀T hs_conn hdistT hNH.lt_diam
      have hdiam_s' := diam_lt_of_sub_connected hs₀s' hs'_sub_T hs₀T hs'_conn hdistT hNH.lt_diam
      obtain ⟨T', traj', act', h0', hlast', hstep', hcon', hdiam'⟩ :=
        ih s' hcard' hs₀s' hs'_sub_T hs'_conn
      refine ⟨T' + 1, Fin.cons s traj', Fin.cons a.1 act', rfl, by simpa using hlast',
        fun i ↦ ?_, fun i ↦ ?_, fun t ↦ ?_⟩
      · cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero, Fin.cons_succ, h0']; rfl
        | succ j => rw [Fin.cons_succ, ← Fin.succ_castSucc, Fin.cons_succ]; exact hstep' j
      · cases i using Fin.cases with
        | zero => rw [mem_constraintL_iff, Fin.castSucc_zero, Fin.cons_zero]; exact hdiam_s'
        | succ j => rw [← Fin.succ_castSucc, Fin.cons_succ]; exact hcon' j
      · cases t using Fin.cases with
        | zero => rw [Fin.cons_zero]; exact hdiam_s
        | succ j => rw [Fin.cons_succ]; exact hdiam' j
  obtain ⟨T, traj, act, h0, hlast, hstep_eq, hcon, hdiam⟩ :=
    hstep (s_T \ s₀).card s₀ rfl (Finset.Subset.refl s₀) hs₀T hSpine.connected
  exact ⟨T, traj, act, h0, hlast ▸ hNH, hstep_eq, hcon, hdiam⟩

/-- Finite `t`-step `MDP.History` associated to state-action sequences `s` and `a`. -/
def histOfPath {S A : Type u} (s : ℕ → S) (a : ℕ → A) : ∀ t : ℕ, MDP.History S A t
  | 0 => s 0
  | t + 1 => (histOfPath s a t, a t, s (t + 1))

/-- Evaluation of `histOfPath` at step `0`. -/
@[simp, grind =]
theorem histOfPath_zero {S A : Type u} (s : ℕ → S) (a : ℕ → A) : histOfPath s a 0 = s 0 := (rfl)

/-- Recursive step of `histOfPath`. -/
@[simp, grind =] theorem histOfPath_succ {S A : Type u} (s : ℕ → S) (a : ℕ → A) (t : ℕ) :
    histOfPath s a (t + 1) = (histOfPath s a t, a t, s (t + 1)) := (rfl)

/-- Terminal state of `histOfPath s a t` equals `s t`. -/
@[simp, grind =] theorem histOfPath_lastState {S A : Type u} (s : ℕ → S) (a : ℕ → A) :
    ∀ t : ℕ, (histOfPath s a t).lastState = s t
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state of `histOfPath s a t` equals `s 0`. -/
@[simp, grind =] theorem histOfPath_initState {S A : Type u} (s : ℕ → S) (a : ℕ → A) :
    ∀ t : ℕ, (histOfPath s a t).initState = s 0
  | 0 => rfl
  | t + 1 => histOfPath_initState s a t

/-- Boolean flag recording whether a history has entered phase `L` (`termS x = true`). -/
def hasReachedPhaseL {S A : Type u} (termS : S → Bool) : ∀ {t : ℕ}, MDP.History S A t → Bool
  | 0, x => termS x
  | _ + 1, (h, _, x) => hasReachedPhaseL termS h || termS x

/-- Base evaluation of `hasReachedPhaseL`. -/
@[simp, grind =] theorem hasReachedPhaseL_zero {S A : Type u} (termS : S → Bool) (x : S) :
    hasReachedPhaseL (A := A) termS (t := 0) x = termS x := (rfl)

/-- Recursive step of `hasReachedPhaseL`. -/
@[simp, grind =] theorem hasReachedPhaseL_succ {S A : Type u} (termS : S → Bool) {t : ℕ}
    (h : MDP.History S A t) (a : A) (x : S) :
    hasReachedPhaseL termS (t := t + 1) (h, a, x) = (hasReachedPhaseL termS h || termS x) := (rfl)

/-- `hasReachedPhaseL termS (histOfPath s a t) = true` iff `∃ j ≤ t, termS (s j) = true`. -/
theorem hasReachedPhaseL_histOfPath_iff {S A : Type u} (termS : S → Bool)
    (s : ℕ → S) (a : ℕ → A) :
    ∀ t : ℕ, hasReachedPhaseL termS (histOfPath s a t) = true ↔ ∃ j ≤ t, termS (s j) = true
  | 0 => by
      rw [histOfPath_zero, hasReachedPhaseL_zero]
      exact ⟨fun h ↦ ⟨0, le_rfl, h⟩, fun ⟨j, hj, h⟩ ↦ by rwa [Nat.le_zero.mp hj] at h⟩
  | t + 1 => by
      change (hasReachedPhaseL termS (histOfPath s a t) || termS (s (t + 1))) = true ↔ _
      rw [Bool.or_eq_true, hasReachedPhaseL_histOfPath_iff termS s a t]
      constructor
      · rintro (⟨j, hj, h⟩ | h) <;> [exact ⟨j, Nat.le_succ_of_le hj, h⟩; exact ⟨t + 1, le_rfl, h⟩]
      · rintro ⟨j, hj, h⟩
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact Or.inl ⟨j, Nat.le_of_lt_succ hlt, h⟩
        · exact Or.inr h

/-- Before first hitting `termS` at time `TS`, `hasReachedPhaseL` stays `false`. -/
theorem hasReachedPhaseL_histOfPath_lt {S A : Type u} (termS : S → Bool)
    (s : ℕ → S) (a : ℕ → A) {TS t : ℕ} (hbefore : ∀ j < TS, termS (s j) = false)
    (ht : t < TS) : hasReachedPhaseL termS (histOfPath s a t) = false := by
  rw [← Bool.not_eq_true, hasReachedPhaseL_histOfPath_iff]; rintro ⟨j, hj, hj_true⟩
  rw [hbefore j (lt_of_le_of_lt hj ht)] at hj_true; exact Bool.false_ne_true hj_true

/-- At and after hitting `termS` at time `TS`, `hasReachedPhaseL` stays `true`. -/
theorem hasReachedPhaseL_histOfPath_ge {S A : Type u} (termS : S → Bool)
    (s : ℕ → S) (a : ℕ → A) {TS t : ℕ} (hhit : termS (s TS) = true) (ht : TS ≤ t) :
    hasReachedPhaseL termS (histOfPath s a t) = true :=
  (hasReachedPhaseL_histOfPath_iff termS s a t).mpr ⟨TS, ht, hhit⟩

/-- Two-phase option-switching history policy: executes `πS` until `termS` first holds along
the history, then switches irreversibly to `πL` (`src/HRL.tex:91-108`). -/
def optionSwitchPolicy {S A : Type u} (termS : S → Bool) (πS πL : MDP.HistoryPolicy S A) :
    MDP.HistoryPolicy S A := fun t h ↦ if hasReachedPhaseL termS h then πL t h else πS t h

/-- Definitional formula for `optionSwitchPolicy`. -/
theorem optionSwitchPolicy_def {S A : Type u} (termS : S → Bool) (πS πL : MDP.HistoryPolicy S A) :
    optionSwitchPolicy termS πS πL =
      fun t h ↦ if hasReachedPhaseL termS h then πL t h else πS t h := (rfl)

/-- Evaluation formula for `optionSwitchPolicy`. -/
@[simp, grind =] theorem optionSwitchPolicy_apply {S A : Type u} (termS : S → Bool)
    (πS πL : MDP.HistoryPolicy S A) (t : ℕ) (h : MDP.History S A t) :
    optionSwitchPolicy termS πS πL t h =
      if hasReachedPhaseL termS h then πL t h else πS t h := (rfl)

/-- Chained constrained option policy switching from spine option `ω_S` to linearization option
`ω_L` upon reaching `optionTermS d` (`src/HRL.tex:91-95`). -/
noncomputable def chainedPolicy {V : Type u} [DecidableEq V] (d : ℕ)
    (πS πL : MDP.HistoryPolicy (Finset {s : Finset V // s.card = d}) {s : Finset V // s.card = d}) :
    MDP.HistoryPolicy (Finset {s : Finset V // s.card = d}) {s : Finset V // s.card = d} :=
  optionSwitchPolicy (fun S ↦ @decide (S ∈ optionTermS d) (Classical.propDecidable _)) πS πL

/-- Definitional formula for `chainedPolicy`. -/
theorem chainedPolicy_def {V : Type u} [DecidableEq V] (d : ℕ)
    (πS πL : MDP.HistoryPolicy (Finset {s : Finset V // s.card = d}) {s : Finset V // s.card = d}) :
    chainedPolicy d πS πL =
      optionSwitchPolicy (fun S ↦ @decide (S ∈ optionTermS d) (Classical.propDecidable _))
        πS πL := (rfl)

/-- Evaluation formula for `chainedPolicy`. -/
theorem chainedPolicy_apply {V : Type u} [DecidableEq V] (d : ℕ)
    (πS πL : MDP.HistoryPolicy (Finset {s : Finset V // s.card = d}) {s : Finset V // s.card = d})
    (t : ℕ) (h : MDP.History (Finset {s : Finset V // s.card = d})
      {s : Finset V // s.card = d} t) : chainedPolicy d πS πL t h =
      if hasReachedPhaseL (fun S ↦ @decide (S ∈ optionTermS d) (Classical.propDecidable _)) h
      then πL t h else πS t h := (rfl)

/-- One-step evaluation of `MDP.prefixPMF` on a `(t + 1)`-step history `(h, a, x')`. -/
theorem prefixPMF_succ_apply {S A : Type u} (P : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    (x₀ : S) {t : ℕ} (h : MDP.History S A t) (a : A) (x' : S) :
    MDP.prefixPMF P π x₀ (t + 1) (h, a, x') =
      MDP.prefixPMF P π x₀ t h * (π t h a * P h.lastState a x') := by
  change ((MDP.prefixPMF P π x₀ t).bind fun h₁ ↦ (π t h₁).bind fun a₁ ↦
    (P h₁.lastState a₁).map fun y ↦ (h₁, a₁, y)) (h, a, x') = _
  rw [PMF.bind_apply, tsum_eq_single h]
  · rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single x']
      · split_ifs with heq <;> [rfl; exact absurd rfl heq]
      · intro y hy; split_ifs with heq
        · exact absurd (congrArg (fun z : MDP.History S A t × A × S ↦ z.2.2) heq).symm hy
        · rfl
    · intro a₁ ha₁; rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun y ↦ ?_); split_ifs with heq <;>
        [exact absurd (congrArg (fun z : MDP.History S A t × A × S ↦ z.2.1) heq).symm ha₁; rfl]
  · intro h₁ hh₁; refine mul_eq_zero_of_right _ ?_
    rw [PMF.bind_apply, tsum_eq_zero_iff]; intro a₁; rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun y ↦ ?_); split_ifs with heq <;>
      [exact absurd (congrArg (fun z : MDP.History S A t × A × S ↦ z.1) heq).symm hh₁; rfl]

/-- `MDP.prefixPMF P π x₀ t` assigns `0` to any history whose initial state differs from `x₀`. -/
theorem prefixPMF_eq_zero_of_initState_ne {S A : Type u} (P : S → A → PMF S)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    ∀ {t : ℕ} (h : MDP.History S A t), h.initState ≠ x₀ → MDP.prefixPMF P π x₀ t h = 0
  | 0, h, hne => by
      let x : S := h
      change x ≠ x₀ at hne
      change (PMF.pure x₀) x = 0
      rw [PMF.pure_apply]
      split_ifs with heq <;> [exact absurd heq hne; rfl]
  | t + 1, h, hne => by
      let p : MDP.History S A t × A × S := h
      change p.1.initState ≠ x₀ at hne
      change MDP.prefixPMF P π x₀ (t + 1) (p.1, p.2.1, p.2.2) = 0
      rw [prefixPMF_succ_apply, prefixPMF_eq_zero_of_initState_ne P π x₀ p.1 hne, zero_mul]

/-- Exact finite-horizon trajectory probability of `histOfPath s a T` starting from `s 0`. -/
theorem prefixPMF_histOfPath {S A : Type u} (P : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    (s : ℕ → S) (a : ℕ → A) : ∀ T : ℕ, MDP.prefixPMF P π (s 0) T (histOfPath s a T) =
      ∏ t ∈ Finset.range T, π t (histOfPath s a t) (a t) * P (s t) (a t) (s (t + 1))
  | 0 => by
      change (PMF.pure (s 0)) (s 0) = _
      rw [PMF.pure_apply, Finset.range_zero, Finset.prod_empty]
      split_ifs with heq <;> [rfl; exact absurd rfl heq]
  | T + 1 => by
      change MDP.prefixPMF P π (s 0) (T + 1) (histOfPath s a T, a T, s (T + 1)) = _
      rw [prefixPMF_succ_apply, prefixPMF_histOfPath P π s a T,
        histOfPath_lastState, Finset.prod_range_succ]

/-- Exact finite-horizon trajectory probability of `histOfPath s a T` from initial law `μ₀`. -/
theorem prefixPMF_bind_histOfPath {S A : Type u} (P : S → A → PMF S) (π : MDP.HistoryPolicy S A)
    (μ₀ : PMF S) (s : ℕ → S) (a : ℕ → A) (T : ℕ) :
    (μ₀.bind fun x₀ ↦ MDP.prefixPMF P π x₀ T) (histOfPath s a T) = μ₀ (s 0) *
      ∏ t ∈ Finset.range T, π t (histOfPath s a t) (a t) * P (s t) (a t) (s (t + 1)) := by
  rw [PMF.bind_apply, tsum_eq_single (s 0), prefixPMF_histOfPath]; intro x₀ hx₀
  rw [prefixPMF_eq_zero_of_initState_ne P π x₀ (histOfPath s a T)
    (by rw [histOfPath_initState]; exact hx₀.symm), mul_zero]

/-- Trajectory probability factorization (`src/HRL.tex:104-107`) for chained options: if
`termS` first holds at step `TS`, the `(TS + TL)`-step prefix probability under `μ₀` and
`optionSwitchPolicy termS πS πL` factors into `μ₀ (s 0)`, the `ω_S` phase on `0 .. TS - 1`, and
the `ω_L` phase on `TS .. TS + TL - 1`. -/
theorem chainedOptionPrefixProb {S A : Type u} (P : S → A → PMF S) (termS : S → Bool)
    (πS πL : MDP.HistoryPolicy S A) (μ₀ : PMF S) (s : ℕ → S) (a : ℕ → A) (TS TL : ℕ)
    (hbefore : ∀ t < TS, termS (s t) = false) (hhit : termS (s TS) = true) :
    (μ₀.bind fun x₀ ↦ MDP.prefixPMF P (optionSwitchPolicy termS πS πL) x₀ (TS + TL))
        (histOfPath s a (TS + TL)) =
      μ₀ (s 0) *
        ((∏ t ∈ Finset.range TS, πS t (histOfPath s a t) (a t) * P (s t) (a t) (s (t + 1))) *
          (∏ t ∈ Finset.Ico TS (TS + TL),
            πL t (histOfPath s a t) (a t) * P (s t) (a t) (s (t + 1)))) := by
  rw [prefixPMF_bind_histOfPath, Finset.prod_range_add, Finset.prod_Ico_eq_prod_range,
    Nat.add_sub_cancel_left]
  refine congrArg (μ₀ (s 0) * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun t ht ↦ ?_) (Finset.prod_congr rfl fun k _ ↦ ?_))
  · rw [optionSwitchPolicy_apply,
      hasReachedPhaseL_histOfPath_lt termS s a hbefore (Finset.mem_range.mp ht),
      ite_eq_right_iff.mpr fun hf ↦ absurd hf Bool.false_ne_true]
  · rw [optionSwitchPolicy_apply,
      hasReachedPhaseL_histOfPath_ge termS s a hhit (Nat.le_add_right TS k),
      ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]

/-- Stationary intra-option specialization of `chainedOptionPrefixProb` matching
`src/HRL.tex:105-106`. -/
theorem chainedOptionPrefixProb_stationary {S A : Type u} (P : S → A → PMF S) (termS : S → Bool)
    (πS πL : MDP.StationaryPolicy S A) (μ₀ : PMF S) (s : ℕ → S) (a : ℕ → A) (TS TL : ℕ)
    (hbefore : ∀ t < TS, termS (s t) = false) (hhit : termS (s TS) = true) :
    (μ₀.bind fun x₀ ↦ MDP.prefixPMF P (optionSwitchPolicy termS
        πS.toHistoryPolicy πL.toHistoryPolicy) x₀ (TS + TL)) (histOfPath s a (TS + TL)) =
      μ₀ (s 0) * ((∏ t ∈ Finset.Ico TS (TS + TL), P (s t) (a t) (s (t + 1)) * πL (s t) (a t)) *
          (∏ t ∈ Finset.range TS, P (s t) (a t) (s (t + 1)) * πS (s t) (a t))) := by
  rw [chainedOptionPrefixProb P termS πS.toHistoryPolicy πL.toHistoryPolicy μ₀ s a TS TL
    hbefore hhit]
  simp only [MDP.StationaryPolicy.toHistoryPolicy_def, MDP.MarkovPolicy.toHistoryPolicy_def,
    MDP.StationaryPolicy.toMarkovPolicy_def, histOfPath_lastState]
  rw [mul_comm (∏ t ∈ Finset.range TS, _)]; refine congrArg (μ₀ (s 0) * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _) (Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _))

/-- Finite-horizon prefix probability factorization for `chainedPolicy` on the deterministic
toggle MDP (`src/HRL.tex:91-107`). -/
theorem chainedPolicy_prefixProb {V : Type u} [DecidableEq V] {d : ℕ}
    (πS πL : MDP.HistoryPolicy (Finset {s : Finset V // s.card = d}) {s : Finset V // s.card = d})
    (μ₀ : PMF (Finset {s : Finset V // s.card = d}))
    (s : ℕ → Finset {s : Finset V // s.card = d}) (a : ℕ → {s : Finset V // s.card = d})
    (TS TL : ℕ) (hbefore : ∀ t < TS, s t ∉ optionTermS d) (hhit : s TS ∈ optionTermS d)
    (hstep : ∀ t < TS + TL, s (t + 1) = toggleAction (s t) (a t)) :
    (μ₀.bind fun x₀ ↦ MDP.prefixPMF toggleKernel (chainedPolicy d πS πL) x₀ (TS + TL))
        (histOfPath s a (TS + TL)) =
      μ₀ (s 0) * ((∏ t ∈ Finset.range TS, πS t (histOfPath s a t) (a t)) *
          (∏ t ∈ Finset.Ico TS (TS + TL), πL t (histOfPath s a t) (a t))) := by
  classical
  rw [chainedPolicy_def, chainedOptionPrefixProb toggleKernel _ πS πL μ₀ s a TS TL
    (fun t ht ↦ decide_eq_false_iff_not.mpr (hbefore t ht)) (decide_eq_true hhit)]
  refine congrArg (μ₀ (s 0) * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun t ht ↦ ?_) (Finset.prod_congr rfl fun t ht ↦ ?_))
  · have hlt := lt_of_lt_of_le (Finset.mem_range.mp ht) (Nat.le_add_right TS TL)
    rw [toggleKernel_apply]
    split_ifs with heq <;> [exact mul_one _; exact absurd (hstep t hlt) heq]
  · rw [toggleKernel_apply]; split_ifs with heq <;>
      [exact mul_one _; exact absurd (hstep t (Finset.mem_Ico.mp ht).2) heq]

end SupportingSpinesAndOptions

end Papers.arxiv_2606_22922
