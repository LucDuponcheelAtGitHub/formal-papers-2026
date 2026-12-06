module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phalguni Nanda, Zaiwei Chen, "Natural
   Policy Gradient as Doubly Smoothed Policy Iteration: A Bellman-Operator Framework",
   arXiv:2605.10671 (v1), https://arxiv.org/abs/2605.10671. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stochastic Shortest Path MDPs, Proper Policies, and Bellman Operators

Formalization of the stochastic shortest path (SSP) Markov decision process model, induced Markov
kernels and substochastic matrices, properness (`IsProper`, `AllProper`), expected total reward
value definitions, and SSP and smoothed Bellman operators with monotonicity, dominance, affineness,
and unweighted `ℓ_∞` nonexpansiveness.

## Main declarations

- `NonTerm`, `IsSSP`, `sspStateKernel`, `sspSAKernel`, `sspNonTermProb`, `IsProper`, `AllProper`,
  `sspSubMatrix`, `isProper_iff_pow_sum_lt_one`, `sspSubMatrix_summable_of_isProper`.
- `sspSALaw`, `sspCostSeries`, `sspQTerm`, `sspVTerm`, `sspQFunc`, `sspVFunc`, `sspSmoothField`.
- `sspPolicyTransition`, `sspBellmanQ`, `sspOptBellmanQ`, `sspSmoothBellmanQ`,
  `sspSmoothOptBellmanQ`, `sspBellmanQ_mono`, `sspOptBellmanQ_mono`, `sspSmoothBellmanQ_mono`,
  `sspSmoothOptBellmanQ_mono`, `sspBellmanQ_le_sspOptBellmanQ`,
  `sspSmoothBellmanQ_le_sspSmoothOptBellmanQ`, `sspOptBellmanQ_le_sspSmoothOptBellmanQ`,
  `sspBellmanQ_affine`, `sspSmoothBellmanQ_affine`, `norm_sspBellmanQ_sub_le`,
  `norm_sspSmoothBellmanQ_sub_le`, `norm_sspOptBellmanQ_sub_le`,
  `norm_sspSmoothOptBellmanQ_sub_le`, `sspBellmanQ_iterate_eq`.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2605.10671v1`):
- Appendix D: SSP MDP model, expected total reward value functions, proper policies, and all-proper
  assumption.
- Appendix D.2: SSP Bellman operators and smoothed Bellman operators.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_10671

section Helpers
private lemma sum_pmf_mul_const {ι : Type*} [Fintype ι] (p : PMF ι) (c : ℝ) :
    ∑ i : ι, (p i).toReal * c = c := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma sum_pmf_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, f i ≤ C) : ∑ i : ι, (p i).toReal * f i ≤ C :=
  (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i)
    ENNReal.toReal_nonneg).trans_eq (sum_pmf_mul_const p C)

private lemma abs_sum_pmf_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i, |f i| ≤ C) : |∑ i : ι, (p i).toReal * f i| ≤ C :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg).trans_eq
    (sum_pmf_mul_const p C)

private lemma pi_norm_q_le_iff {α β : Type*} [Fintype α] [Fintype β] {c : ℝ} (hc : 0 ≤ c)
    (Q : α → β → ℝ) : ‖Q‖ ≤ c ↔ ∀ s a, |Q s a| ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  exact forall_congr' fun _ ↦ by rw [pi_norm_le_iff_of_nonneg hc]; simp [Real.norm_eq_abs]

private lemma abs_q_le_pi_norm {α β : Type*} [Fintype α] [Fintype β] (Q : α → β → ℝ)
    (s : α) (a : β) : |Q s a| ≤ ‖Q‖ :=
  (pi_norm_q_le_iff (norm_nonneg Q) Q).mp le_rfl s a
end Helpers

/-! ### 1. SSP Model, Kernels, Proper Policies, and Sub-Stochastic Matrices -/

section Model
/-- Non-terminal state subtype `S₀ \ {s_tm}` of a stochastic shortest path state space `S₀`. -/
abbrev NonTerm (S₀ : Type*) (s_tm : S₀) := {s : S₀ // s ≠ s_tm}

/-- Definitional unfolding of `NonTerm`. -/
lemma nonTerm_def (S₀ : Type*) (s_tm : S₀) : NonTerm S₀ s_tm = {s : S₀ // s ≠ s_tm} := (rfl)

/-- Every non-terminal state is distinct from the terminal state `s_tm`. -/
@[simp] lemma nonTerm_ne {S₀ : Type*} {s_tm : S₀} (s : NonTerm S₀ s_tm) : s.1 ≠ s_tm := s.2

/-- Stochastic shortest path (SSP) MDP `(S₀, A, P, r)` with absorbing zero-reward `s_tm` and
rewards in `[-1, 0]`. -/
def IsSSP {S₀ A : Type*} (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) : Prop :=
  (∀ s a, -1 ≤ r s a ∧ r s a ≤ 0) ∧ (∀ a, r s_tm a = 0) ∧ (∀ a, P s_tm a = PMF.pure s_tm)

/-- Definitional unfolding of `IsSSP`. -/
lemma isSSP_def {S₀ A : Type*} (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) :
    IsSSP s_tm P r = ((∀ s a, -1 ≤ r s a ∧ r s a ≤ 0) ∧ (∀ a, r s_tm a = 0) ∧
      (∀ a, P s_tm a = PMF.pure s_tm)) := (rfl)

/-- Characterization of `IsSSP`. -/
@[simp, grind =] lemma isSSP_iff {S₀ A : Type*} (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (r : S₀ → A → ℝ) : IsSSP s_tm P r ↔
      (∀ s a, -1 ≤ r s a ∧ r s a ≤ 0) ∧ (∀ a, r s_tm a = 0) ∧
        (∀ a, P s_tm a = PMF.pure s_tm) := Iff.rfl

lemma IsSSP.reward_ge_neg_one {S₀ A : Type*} {s_tm : S₀} {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (h : IsSSP s_tm P r) (s : S₀) (a : A) : -1 ≤ r s a := (h.1 s a).1

lemma IsSSP.reward_nonpos {S₀ A : Type*} {s_tm : S₀} {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (h : IsSSP s_tm P r) (s : S₀) (a : A) : r s a ≤ 0 := (h.1 s a).2

lemma IsSSP.abs_reward_le_one {S₀ A : Type*} {s_tm : S₀} {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (h : IsSSP s_tm P r) (s : S₀) (a : A) : |r s a| ≤ 1 :=
  abs_le.mpr ⟨h.reward_ge_neg_one s a, (h.reward_nonpos s a).trans zero_le_one⟩

lemma IsSSP.reward_tm {S₀ A : Type*} {s_tm : S₀} {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (h : IsSSP s_tm P r) (a : A) : r s_tm a = 0 := h.2.1 a

lemma IsSSP.prob_tm {S₀ A : Type*} {s_tm : S₀} {P : S₀ → A → PMF S₀}
    {r : S₀ → A → ℝ} (h : IsSSP s_tm P r) (a : A) : P s_tm a = PMF.pure s_tm := h.2.2 a
end Model

section Kernels
variable {S₀ A : Type*} [DecidableEq S₀]

/-- Induced one-step state transition kernel on `S₀` for `π`, fixing `s_tm` as absorbing. -/
def sspStateKernel (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (s : S₀) : PMF S₀ :=
  if h : s = s_tm then PMF.pure s_tm else (π ⟨s, h⟩).bind (P s)

/-- Definitional unfolding of `sspStateKernel`. -/
lemma sspStateKernel_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A) :
    sspStateKernel s_tm P π =
      fun s ↦ if h : s = s_tm then PMF.pure s_tm else (π ⟨s, h⟩).bind (P s) := (rfl)

/-- Evaluation formula for `sspStateKernel` at a state `s`. -/
@[grind =] lemma sspStateKernel_apply (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) (s : S₀) : sspStateKernel s_tm P π s =
      if h : s = s_tm then PMF.pure s_tm else (π ⟨s, h⟩).bind (P s) := (rfl)

/-- At `s_tm`, `sspStateKernel` stays at `s_tm` with probability `1`. -/
@[simp] lemma sspStateKernel_tm (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) : sspStateKernel s_tm P π s_tm = PMF.pure s_tm := by
  rw [sspStateKernel_apply]; simp

/-- At a non-terminal state `s`, `sspStateKernel` draws from `π s` and transitions via `P`. -/
@[simp] lemma sspStateKernel_nonTerm (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) :
    sspStateKernel s_tm P π s.1 = (π s).bind (P s.1) := by
  rw [sspStateKernel_apply]; split_ifs with h <;> [exact absurd h s.2; rfl]

/-- Induced one-step state-action transition kernel on `S₀ × A` under policy `π`. -/
def sspSAKernel (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (sa : S₀ × A) : PMF (S₀ × A) :=
  (P sa.1 sa.2).bind fun s' ↦
    if h : s' = s_tm then PMF.pure (s_tm, sa.2) else (π ⟨s', h⟩).map fun a' ↦ (s', a')

/-- Definitional unfolding of `sspSAKernel`. -/
lemma sspSAKernel_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A) :
    sspSAKernel s_tm P π = fun sa ↦ (P sa.1 sa.2).bind fun s' ↦
      if h : s' = s_tm then PMF.pure (s_tm, sa.2)
      else (π ⟨s', h⟩).map fun a' ↦ (s', a') := (rfl)

/-- Evaluation formula for `sspSAKernel` at a state-action pair `sa`. -/
@[simp, grind =] lemma sspSAKernel_apply (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) (sa : S₀ × A) :
    sspSAKernel s_tm P π sa = (P sa.1 sa.2).bind fun s' ↦
      if h : s' = s_tm then PMF.pure (s_tm, sa.2)
      else (π ⟨s', h⟩).map fun a' ↦ (s', a') := (rfl)

/-- Transition probability of `sspSAKernel` to a non-terminal state-action pair `(s'.1, a')`. -/
lemma sspSAKernel_apply_nonTerm (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (sa : S₀ × A) (s' : NonTerm S₀ s_tm) (a' : A) :
    sspSAKernel s_tm P π sa (s'.1, a') = P sa.1 sa.2 s'.1 * π s' a' := by
  classical
  rw [sspSAKernel_apply, PMF.bind_apply, tsum_eq_single s'.1]
  · split_ifs with h
    · exact absurd h s'.2
    · rw [PMF.map_apply, tsum_eq_single a'] <;> [simp; exact fun b hb ↦ by simp [hb.symm]]
  · intro x hx; split_ifs with h
    · have hne : (s'.1, a') ≠ (s_tm, sa.2) := fun heq ↦ s'.2 (congrArg Prod.fst heq)
      simp [PMF.pure_apply, hne]
    · rw [PMF.map_apply]; simp [hx.symm]

/-- Under `IsSSP`, `sspSAKernel` has zero transition probability from `(s_tm, a)` to any
non-terminal state-action pair `(s'.1, a')`. -/
lemma sspSAKernel_tm_nonTerm {r : S₀ → A → ℝ} {s_tm : S₀} {P : S₀ → A → PMF S₀}
    (hSSP : IsSSP s_tm P r) (π : NonTerm S₀ s_tm → PMF A) (a a' : A) (s' : NonTerm S₀ s_tm) :
    sspSAKernel s_tm P π (s_tm, a) (s'.1, a') = 0 := by
  classical
  rw [sspSAKernel_apply_nonTerm, hSSP.prob_tm a, PMF.pure_apply]; simp [s'.2]
end Kernels

section SumHelpers
private lemma sum_nonTerm_eq_sum_of_tm_zero {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    {s_tm : S₀} {f : S₀ → ℝ} (htm : f s_tm = 0) :
    ∑ c : NonTerm S₀ s_tm, f c.1 = ∑ c : S₀, f c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : S₀ ↦ x ≠ s_tm) f]
  have hz : ∑ c : {x : S₀ // ¬x ≠ s_tm}, f c.1 = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by rw [not_not.mp c.2, htm]
  rw [hz, add_zero]

private lemma sum_nonTerm_le_sum {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    {s_tm : S₀} {f : S₀ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ c : NonTerm S₀ s_tm, f c.1 ≤ ∑ c : S₀, f c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : S₀ ↦ x ≠ s_tm) f]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun c _ ↦ hf c.1)

private lemma sum_nonTerm_prob_le_one {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀]
    (s_tm : S₀) (P : S₀ → A → PMF S₀) (s : S₀) (a : A) :
    ∑ s' : NonTerm S₀ s_tm, (P s a s'.1).toReal ≤ 1 :=
  (sum_nonTerm_le_sum fun _ ↦ ENNReal.toReal_nonneg).trans_eq (PMF.sum_toReal_eq_one (P s a))
end SumHelpers

section SubMatrix
variable {S₀ A : Type*} [Fintype A]

/-- Non-terminal substochastic transition matrix `P_π` on `NonTerm S₀ s_tm` induced by `π`. -/
def sspSubMatrix (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A) :
    Matrix (NonTerm S₀ s_tm) (NonTerm S₀ s_tm) ℝ :=
  Matrix.of fun s s' ↦ ∑ a : A, (π s a).toReal * (P s.1 a s'.1).toReal

/-- Definitional unfolding of `sspSubMatrix`. -/
lemma sspSubMatrix_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A) :
    sspSubMatrix s_tm P π =
      Matrix.of fun s s' ↦ ∑ a : A, (π s a).toReal * (P s.1 a s'.1).toReal := (rfl)

/-- Entrywise evaluation of `sspSubMatrix`. -/
@[simp, grind =] lemma sspSubMatrix_apply (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) (s s' : NonTerm S₀ s_tm) :
    sspSubMatrix s_tm P π s s' = ∑ a : A, (π s a).toReal * (P s.1 a s'.1).toReal := (rfl)

/-- Every entry of `sspSubMatrix` is nonnegative. -/
lemma sspSubMatrix_nonneg (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (s s' : NonTerm S₀ s_tm) : 0 ≤ sspSubMatrix s_tm P π s s' :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Every row sum of `sspSubMatrix` is at most `1`. -/
lemma sspSubMatrix_rowSum_le_one [Fintype S₀] [DecidableEq S₀] (s_tm : S₀)
    (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) :
    ∑ s' : NonTerm S₀ s_tm, sspSubMatrix s_tm P π s s' ≤ 1 := by
  simp only [sspSubMatrix_apply]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm]
  exact sum_pmf_mul_le (π s) fun a ↦ sum_nonTerm_prob_le_one s_tm P s.1 a
end SubMatrix

section MatrixPowHelpers
private lemma matrix_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : ι) : 0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (ih i u) (hM u j)

private lemma matrix_pow_rowSum_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM0 : ∀ i j, 0 ≤ M i j) (hM1 : ∀ i, ∑ j, M i j ≤ 1)
    (k : ℕ) (i : ι) : ∑ j, (M ^ k) i j ≤ 1 := by
  induction k with
  | zero => simp [pow_zero, Matrix.one_apply]
  | succ k ih =>
    simp_rw [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
    calc ∑ u : ι, ∑ j : ι, (M ^ k) i u * M u j
        = ∑ u : ι, (M ^ k) i u * ∑ j : ι, M u j :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ u : ι, (M ^ k) i u * 1 := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hM1 u) (matrix_pow_nonneg hM0 k i u)
      _ ≤ 1 := by simpa using ih

private lemma matrix_pow_mul_rowSum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM0 : ∀ i j, 0 ≤ M i j) {n : ℕ} {ρ : ℝ}
    (hρ : ∀ i, ∑ j, (M ^ n) i j ≤ ρ) (m : ℕ) (i : ι) : ∑ j, (M ^ (m * n)) i j ≤ ρ ^ m := by
  induction m generalizing i with
  | zero => simp [pow_zero, Matrix.one_apply]
  | succ m ih =>
    rw [Nat.succ_mul, pow_add]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    calc ∑ u : ι, ∑ j : ι, (M ^ (m * n)) i u * (M ^ n) u j
        = ∑ u : ι, (M ^ (m * n)) i u * ∑ j : ι, (M ^ n) u j :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ u : ι, (M ^ (m * n)) i u * ρ := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hρ u) (matrix_pow_nonneg hM0 (m * n) i u)
      _ = (∑ u : ι, (M ^ (m * n)) i u) * ρ := (Finset.sum_mul _ _ _).symm
      _ ≤ ρ ^ m * ρ := mul_le_mul_of_nonneg_right (ih i)
          ((Finset.sum_nonneg fun j _ ↦ matrix_pow_nonneg hM0 n i j).trans (hρ i))
      _ = ρ ^ (m + 1) := (pow_succ ρ m).symm

private lemma matrix_pow_rowSum_le_pow_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM0 : ∀ i j, 0 ≤ M i j) (hM1 : ∀ i, ∑ j, M i j ≤ 1)
    {n : ℕ} {ρ : ℝ} (hρ : ∀ i, ∑ j, (M ^ n) i j ≤ ρ) (k : ℕ) (i : ι) :
    ∑ j, (M ^ k) i j ≤ ρ ^ (k / n) := by
  conv_lhs => rw [← Nat.div_add_mod' k n, pow_add]
  simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
  calc ∑ u : ι, ∑ j : ι, (M ^ (k / n * n)) i u * (M ^ (k % n)) u j
      = ∑ u : ι, (M ^ (k / n * n)) i u * ∑ j : ι, (M ^ (k % n)) u j :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ u : ι, (M ^ (k / n * n)) i u * 1 := Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (matrix_pow_rowSum_le_one hM0 hM1 (k % n) u)
          (matrix_pow_nonneg hM0 (k / n * n) i u)
    _ ≤ ρ ^ (k / n) := by simpa using matrix_pow_mul_rowSum_le hM0 hρ (k / n) i

private lemma sum_range_mul_div_eq (n : ℕ) (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (M * n), f (k / n) = (n : ℝ) * ∑ m ∈ Finset.range M, f m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hc : ∑ x ∈ Finset.range n, f ((M * n + x) / n) = ∑ _x ∈ Finset.range n, f M :=
      Finset.sum_congr rfl fun x hx ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at hx
        · rw [add_comm, Nat.add_mul_div_right _ _ hn,
            Nat.div_eq_of_lt (Finset.mem_range.mp hx), zero_add]
    rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma summable_pow_div_of_nonneg_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {n : ℕ} (hn : 0 < n) : Summable (fun k : ℕ ↦ ρ ^ (k / n)) := by
  refine @summable_of_sum_range_le (fun k ↦ ρ ^ (k / n)) ((n : ℝ) * (1 - ρ)⁻¹)
    (fun k ↦ pow_nonneg hρ0 (k / n)) fun K ↦ ?_
  calc ∑ k ∈ Finset.range K, ρ ^ (k / n)
      ≤ ∑ k ∈ Finset.range (K * n), ρ ^ (k / n) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_mul_of_pos_right K hn)) fun _ _ _ ↦ pow_nonneg hρ0 _
    _ = (n : ℝ) * ∑ m ∈ Finset.range K, ρ ^ m := sum_range_mul_div_eq n (fun m ↦ ρ ^ m) K
    _ ≤ (n : ℝ) * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [geom_sum_eq hρ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ0 K))
          (inv_nonneg.mpr (sub_pos.mpr hρ1).le)).trans_eq (one_mul _)) (Nat.cast_nonneg n)
end MatrixPowHelpers

section Properness
private lemma kernel_pow_isMarkov {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (k : ℕ) : IsMarkovKernel (κ ^ k) := by
  induction k with
  | zero => rw [pow_zero]; change IsMarkovKernel Kernel.id; infer_instance
  | succ k _ => rw [pow_succ]; change IsMarkovKernel ((κ ^ k) ∘ₖ κ); infer_instance

private lemma kernel_pow_measure_ne_top {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (k : ℕ) (x : α) (E : Set α) : ((κ ^ k) x) E ≠ ⊤ := by
  have _ : IsMarkovKernel (κ ^ k) := kernel_pow_isMarkov κ k
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ E)).trans_eq measure_univ)

private lemma markovChainLaw_dirac_set_le_one {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] (x : α) (E : Set (ℕ → α)) :
    TauCeti.Probability.markovChainLaw (Measure.dirac x) κ E ≤ 1 :=
  (measure_mono (subset_univ _)).trans_eq measure_univ

variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀]

/-- Probability (in `ℝ≥0∞`) that the state chain induced by `π` starting at `s` is non-terminal
at stage `k`. -/
def sspNonTermProb (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A) (k : ℕ)
    (s : NonTerm S₀ s_tm) : ℝ≥0∞ :=
  @TauCeti.Probability.markovChainLaw S₀ ⊤ (@Measure.dirac S₀ ⊤ s.1)
    (@ProbabilityTheory.Kernel.ofPMF S₀ S₀ ⊤ ⊤ inferInstance
      (@MeasurableSingletonClass.mk S₀ ⊤ fun _ ↦ trivial) (sspStateKernel s_tm P π))
    (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF S₀ S₀ ⊤ ⊤ inferInstance
      (@MeasurableSingletonClass.mk S₀ ⊤ fun _ ↦ trivial) (sspStateKernel s_tm P π))
    {x | x k ≠ s_tm}

/-- Definitional unfolding of `sspNonTermProb`. -/
lemma sspNonTermProb_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (k : ℕ) (s : NonTerm S₀ s_tm) :
    sspNonTermProb s_tm P π k s =
      @TauCeti.Probability.markovChainLaw S₀ ⊤ (@Measure.dirac S₀ ⊤ s.1)
        (@ProbabilityTheory.Kernel.ofPMF S₀ S₀ ⊤ ⊤ inferInstance
          (@MeasurableSingletonClass.mk S₀ ⊤ fun _ ↦ trivial) (sspStateKernel s_tm P π))
        (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF S₀ S₀ ⊤ ⊤ inferInstance
          (@MeasurableSingletonClass.mk S₀ ⊤ fun _ ↦ trivial) (sspStateKernel s_tm P π))
        {x | x k ≠ s_tm} := (rfl)

/-- A stationary policy `π` is proper if from every non-terminal state `s`, the chain has
positive probability of reaching `s_tm` within `|NonTerm S₀ s_tm|` steps. -/
def IsProper (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A) : Prop :=
  ∀ s : NonTerm S₀ s_tm,
    (sspNonTermProb s_tm P π (Fintype.card (NonTerm S₀ s_tm)) s).toReal < 1

/-- Definitional unfolding of `IsProper`. -/
lemma isProper_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A) :
    IsProper s_tm P π = (∀ s : NonTerm S₀ s_tm,
      (sspNonTermProb s_tm P π (Fintype.card (NonTerm S₀ s_tm)) s).toReal < 1) := (rfl)

/-- Characterization of `IsProper`. -/
@[simp, grind =] lemma isProper_iff (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) : IsProper s_tm P π ↔ ∀ s : NonTerm S₀ s_tm,
      (sspNonTermProb s_tm P π (Fintype.card (NonTerm S₀ s_tm)) s).toReal < 1 := Iff.rfl

/-- Characterization of `IsProper` in `ℝ≥0∞`. -/
lemma isProper_iff_ennreal (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A) :
    IsProper s_tm P π ↔ ∀ s : NonTerm S₀ s_tm,
      sspNonTermProb s_tm P π (Fintype.card (NonTerm S₀ s_tm)) s < 1 := by
  rw [isProper_iff]; refine forall_congr' fun s ↦ ?_
  have hle : sspNonTermProb s_tm P π (Fintype.card (NonTerm S₀ s_tm)) s ≤ 1 := by
    rw [sspNonTermProb_def]
    exact @markovChainLaw_dirac_set_le_one S₀ ⊤ _
      (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF S₀ S₀ ⊤ ⊤ inferInstance
        (@MeasurableSingletonClass.mk S₀ ⊤ fun _ ↦ trivial) (sspStateKernel s_tm P π))
      s.1 {x | x (Fintype.card (NonTerm S₀ s_tm)) ≠ s_tm}
  rw [← ENNReal.toReal_one,
    ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hle) ENNReal.one_ne_top]

/-- All stationary policies on `(S₀, A, P)` are proper. -/
def AllProper (s_tm : S₀) (P : S₀ → A → PMF S₀) : Prop :=
  ∀ π : NonTerm S₀ s_tm → PMF A, IsProper s_tm P π

/-- Definitional unfolding of `AllProper`. -/
lemma allProper_def (s_tm : S₀) (P : S₀ → A → PMF S₀) :
    AllProper s_tm P = ∀ π : NonTerm S₀ s_tm → PMF A, IsProper s_tm P π := (rfl)

/-- Characterization of `AllProper`. -/
@[simp, grind =] lemma allProper_iff (s_tm : S₀) (P : S₀ → A → PMF S₀) :
    AllProper s_tm P ↔ ∀ π : NonTerm S₀ s_tm → PMF A, IsProper s_tm P π := Iff.rfl

private lemma sspStateKernel_pow_toReal [Fintype A]
    (mS₀ : MeasurableSpace S₀) (msc : @MeasurableSingletonClass S₀ mS₀)
    (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (k : ℕ) (s s' : NonTerm S₀ s_tm) :
    (((@ProbabilityTheory.Kernel.ofPMF S₀ S₀ mS₀ mS₀ inferInstance msc
      (sspStateKernel s_tm P π) ^ k) s.1) {s'.1}).toReal =
      ((sspSubMatrix s_tm P π) ^ k) s s' := by
  let _mS₀ := mS₀; let _msc := msc
  set κ := ProbabilityTheory.Kernel.ofPMF (sspStateKernel s_tm P π)
  induction k generalizing s with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    change ((Kernel.id s.1) {s'.1}).toReal = if s = s' then 1 else 0
    rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : s = s'
    · subst h; simp
    · have hval : s'.1 ≠ s.1 := fun h1 ↦ h (Subtype.ext h1.symm); simp [h, hval]
  | succ k ih =>
    conv_lhs => rw [add_comm k 1, Kernel.pow_add_apply_singleton κ 1 k s.1 s'.1, pow_one]
    rw [tsum_fintype, ENNReal.toReal_sum]
    · have hk0 : ∀ m : ℕ, ((κ ^ m) s_tm) {s'.1} = 0 := fun m ↦ by
        induction m with
        | zero =>
          rw [pow_zero]; change (Kernel.id s_tm) {s'.1} = 0
          rw [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [s'.2.symm]
        | succ m ihm =>
          rw [add_comm m 1, Kernel.pow_add_apply_singleton κ 1 m s_tm s'.1, pow_one, tsum_fintype]
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          by_cases hdt : d = s_tm
          · subst hdt; rw [ihm, mul_zero]
          · have hd0 : κ s_tm {d} = 0 := by
              rw [Kernel.ofPMF_apply_singleton, sspStateKernel_tm, PMF.pure_apply]; simp [hdt]
            rw [hd0, zero_mul]
      have hsplit : ∑ c : S₀, (κ s.1 {c} * (κ ^ k) c {s'.1}).toReal =
          ∑ c : NonTerm S₀ s_tm, (κ s.1 {c.1} * (κ ^ k) c.1 {s'.1}).toReal :=
        (sum_nonTerm_eq_sum_of_tm_zero (s_tm := s_tm) (by simp [hk0 k])).symm
      rw [hsplit, pow_succ', Matrix.mul_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [ENNReal.toReal_mul, ih c]; congr 1
      rw [Kernel.ofPMF_apply_singleton, sspStateKernel_nonTerm, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      simp_rw [ENNReal.toReal_mul, sspSubMatrix_apply]
    · exact fun c _ ↦
        ENNReal.mul_ne_top (measure_ne_top _ _) (kernel_pow_measure_ne_top κ k c {s'.1})

private lemma sspNonTermProb_toReal_eq_aux [Fintype A]
    (mS₀ : MeasurableSpace S₀) (msc : @MeasurableSingletonClass S₀ mS₀)
    (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (k : ℕ) (s : NonTerm S₀ s_tm) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac s.1)
      (ProbabilityTheory.Kernel.ofPMF (sspStateKernel s_tm P π)) {x | x k ≠ s_tm}).toReal =
      ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ k) s s' := by
  let _mS₀ := mS₀; let _msc := msc
  have hset : {x : ℕ → S₀ | x k ≠ s_tm} = ⋃ s' : NonTerm S₀ s_tm, {x : ℕ → S₀ | x k = s'.1} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    exact ⟨fun h ↦ ⟨x k, h, rfl⟩, fun ⟨y, hy, heq⟩ ↦ heq ▸ hy⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      fun s' : NonTerm S₀ s_tm ↦ {x : ℕ → S₀ | x k = s'.1}) := fun a b hab ↦
    Set.disjoint_left.mpr fun x ha hb ↦ hab (Subtype.ext (ha.symm.trans hb))
  have hmeas : ∀ s' : NonTerm S₀ s_tm, MeasurableSet {x : ℕ → S₀ | x k = s'.1} := fun s' ↦
    (@measurableSet_singleton S₀ mS₀ msc s'.1).preimage
      (measurable_pi_apply k : Measurable (fun x : ℕ → S₀ ↦ x k))
  rw [hset, measure_iUnion hdisj hmeas, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
  exact sspStateKernel_pow_toReal mS₀ msc s_tm P π k s s'

/-- Evaluation of `sspNonTermProb` in `ℝ` as a row sum of `(sspSubMatrix s_tm P π) ^ k`. -/
lemma sspNonTermProb_toReal_eq [Fintype A] (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) (k : ℕ) (s : NonTerm S₀ s_tm) :
    (sspNonTermProb s_tm P π k s).toReal =
      ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ k) s s' := by
  rw [sspNonTermProb_def]
  exact sspNonTermProb_toReal_eq_aux ⊤ (@MeasurableSingletonClass.mk S₀ ⊤ fun _ ↦ trivial)
    s_tm P π k s

/-- Matrix characterization of `IsProper`: `π` is proper iff every row sum of
`(sspSubMatrix s_tm P π) ^ |NonTerm S₀ s_tm|` is strictly less than `1`. -/
lemma isProper_iff_pow_sum_lt_one [Fintype A] (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) : IsProper s_tm P π ↔ ∀ s : NonTerm S₀ s_tm,
      ∑ s' : NonTerm S₀ s_tm,
        ((sspSubMatrix s_tm P π) ^ (Fintype.card (NonTerm S₀ s_tm))) s s' < 1 := by
  simp only [isProper_iff, sspNonTermProb_toReal_eq]

/-- Geometric decay and summability of the substochastic matrix powers for any proper policy. -/
lemma sspSubMatrix_summable_of_isProper [Fintype A] {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    {P : S₀ → A → PMF S₀} {π : NonTerm S₀ s_tm → PMF A} (hπ : IsProper s_tm P π) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      (∀ (k : ℕ) (s : NonTerm S₀ s_tm),
        ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ k) s s' ≤
          ρ ^ (k / Fintype.card (NonTerm S₀ s_tm))) ∧
      (∀ s : NonTerm S₀ s_tm,
        Summable fun k : ℕ ↦ ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P π) ^ k) s s') := by
  set n := Fintype.card (NonTerm S₀ s_tm); set M := sspSubMatrix s_tm P π
  have hM0 : ∀ u v, 0 ≤ M u v := sspSubMatrix_nonneg s_tm P π
  set ρ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ ∑ s', (M ^ n) s s')
  have hρ0 : 0 ≤ ρ := by
    obtain ⟨s₀⟩ := ‹Nonempty (NonTerm S₀ s_tm)›
    exact (Finset.sum_nonneg fun s' _ ↦ matrix_pow_nonneg hM0 n s₀ s').trans
      (Finset.le_sup' (fun s ↦ ∑ s', (M ^ n) s s') (Finset.mem_univ s₀))
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun s _ ↦
    (isProper_iff_pow_sum_lt_one s_tm P π).mp hπ s
  have hpow : ∀ k s, ∑ s', (M ^ k) s s' ≤ ρ ^ (k / n) := fun k s ↦
    matrix_pow_rowSum_le_pow_div hM0 (sspSubMatrix_rowSum_le_one s_tm P π)
      (fun u ↦ Finset.le_sup' (fun s ↦ ∑ s', (M ^ n) s s') (Finset.mem_univ u)) k s
  refine ⟨ρ, ⟨hρ0, hρ1⟩, hpow, fun s ↦ Summable.of_nonneg_of_le
    (fun k ↦ Finset.sum_nonneg fun s' _ ↦ matrix_pow_nonneg hM0 k s s')
    (fun k ↦ hpow k s) (summable_pow_div_of_nonneg_lt_one hρ0 hρ1 Fintype.card_pos)⟩
end Properness

/-! ### 2. Expected Total Reward, Cost Series, and SSP Bellman Operators -/

section ValueDefs
variable {S₀ A : Type*} [Finite S₀] [DecidableEq S₀] [Finite A]

/-- Path law on `ℕ → S₀ × A` induced by `sspSAKernel` from an initial distribution `ν`. -/
def sspSALaw (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (ν : @Measure (S₀ × A) ⊤) :
    @Measure (ℕ → S₀ × A) (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ ⊤)) :=
  @TauCeti.Probability.markovChainLaw (S₀ × A) ⊤ ν
    (@ProbabilityTheory.Kernel.ofPMF (S₀ × A) (S₀ × A) ⊤ ⊤ inferInstance
      (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial) (sspSAKernel s_tm P π))
    (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF (S₀ × A) (S₀ × A) ⊤ ⊤ inferInstance
      (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial) (sspSAKernel s_tm P π))

/-- Definitional unfolding of `sspSALaw`. -/
lemma sspSALaw_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (ν : @Measure (S₀ × A) ⊤) : sspSALaw s_tm P π ν =
      @TauCeti.Probability.markovChainLaw (S₀ × A) ⊤ ν
        (@ProbabilityTheory.Kernel.ofPMF (S₀ × A) (S₀ × A) ⊤ ⊤ inferInstance
          (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial) (sspSAKernel s_tm P π))
        (@ProbabilityTheory.Kernel.instIsMarkovKernelOfPMF (S₀ × A) (S₀ × A) ⊤ ⊤ inferInstance
          (@MeasurableSingletonClass.mk (S₀ × A) ⊤ fun _ ↦ trivial)
          (sspSAKernel s_tm P π)) := (rfl)

/-- Extended-real expected total cost series starting from `(s, a)`. -/
def sspCostSeries (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) : ℝ≥0∞ :=
  ∑' k : ℕ, @lintegral (ℕ → S₀ × A) (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ ⊤))
    (sspSALaw s_tm P π (@Measure.dirac (S₀ × A) ⊤ (s.1, a)))
    (fun x ↦ ENNReal.ofReal (-r (x k).1 (x k).2))

/-- Definitional unfolding of `sspCostSeries`. -/
lemma sspCostSeries_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) :
    sspCostSeries s_tm P r π s a =
      ∑' k : ℕ, @lintegral (ℕ → S₀ × A) (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ ⊤))
        (sspSALaw s_tm P π (@Measure.dirac (S₀ × A) ⊤ (s.1, a)))
        (fun x ↦ ENNReal.ofReal (-r (x k).1 (x k).2)) := (rfl)

/-- Stage-`k` expected reward `𝔼_π[r(S_k, A_k) | S_0 = s, A_0 = a]`. -/
def sspQTerm (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (k : ℕ) (s : NonTerm S₀ s_tm) (a : A) : ℝ :=
  @integral (ℕ → S₀ × A) ℝ _ _ (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ ⊤))
    (sspSALaw s_tm P π (@Measure.dirac (S₀ × A) ⊤ (s.1, a))) (fun x ↦ r (x k).1 (x k).2)

/-- Definitional unfolding of `sspQTerm`. -/
lemma sspQTerm_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (k : ℕ) (s : NonTerm S₀ s_tm) (a : A) :
    sspQTerm s_tm P r π k s a =
      @integral (ℕ → S₀ × A) ℝ _ _ (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ ⊤))
        (sspSALaw s_tm P π (@Measure.dirac (S₀ × A) ⊤ (s.1, a)))
        (fun x ↦ r (x k).1 (x k).2) := (rfl)

/-- Stage-`k` expected reward `𝔼_π[r(S_k, A_k) | S_0 = s]` under initial action draw `π s`. -/
def sspVTerm (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (k : ℕ) (s : NonTerm S₀ s_tm) : ℝ :=
  @integral (ℕ → S₀ × A) ℝ _ _ (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ ⊤))
    (sspSALaw s_tm P π (@PMF.toMeasure (S₀ × A) ⊤ ((π s).map fun a ↦ (s.1, a))))
    (fun x ↦ r (x k).1 (x k).2)

/-- Definitional unfolding of `sspVTerm`. -/
lemma sspVTerm_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (k : ℕ) (s : NonTerm S₀ s_tm) :
    sspVTerm s_tm P r π k s =
      @integral (ℕ → S₀ × A) ℝ _ _ (@MeasurableSpace.pi ℕ (fun _ ↦ S₀ × A) (fun _ ↦ ⊤))
        (sspSALaw s_tm P π (@PMF.toMeasure (S₀ × A) ⊤ ((π s).map fun a ↦ (s.1, a))))
        (fun x ↦ r (x k).1 (x k).2) := (rfl)

/-- Expected total reward state-action value function `Q^π(s, a) = ∑' k, sspQTerm ... k s a`. -/
def sspQFunc (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) : ℝ :=
  ∑' k : ℕ, sspQTerm s_tm P r π k s a

/-- Definitional unfolding of `sspQFunc`. -/
lemma sspQFunc_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) :
    sspQFunc s_tm P r π = fun s a ↦ ∑' k : ℕ, sspQTerm s_tm P r π k s a := (rfl)

/-- Evaluation formula for `sspQFunc`. -/
lemma sspQFunc_apply (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) :
    sspQFunc s_tm P r π s a = ∑' k : ℕ, sspQTerm s_tm P r π k s a := (rfl)
end ValueDefs

section VFuncAndSmoothField
variable {S₀ A : Type*} [Finite S₀] [DecidableEq S₀] [Fintype A]

/-- Expected total reward state value function `V^π(s) = ∑ a, π(a | s) Q^π(s, a)`. -/
def sspVFunc (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) : ℝ :=
  ∑ a : A, (π s a).toReal * sspQFunc s_tm P r π s a

/-- Definitional unfolding of `sspVFunc`. -/
lemma sspVFunc_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) :
    sspVFunc s_tm P r π = fun s ↦ ∑ a : A, (π s a).toReal * sspQFunc s_tm P r π s a := (rfl)

/-- Evaluation formula for `sspVFunc`. -/
@[simp, grind =] lemma sspVFunc_apply (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) :
    sspVFunc s_tm P r π s = ∑ a : A, (π s a).toReal * sspQFunc s_tm P r π s a := (rfl)
end VFuncAndSmoothField

section SmoothFieldDef
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀]

/-- Smoothed regularization field `g(π)(s, a) = ∑_{s' ∈ S} P(s' | s, a) ν(π(s'))`. -/
def sspSmoothField (s_tm : S₀) (P : S₀ → A → PMF S₀) (ν : PMF A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) : ℝ :=
  ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ν (π s')

/-- Definitional unfolding of `sspSmoothField`. -/
lemma sspSmoothField_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (ν : PMF A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) : sspSmoothField s_tm P ν π =
      fun s a ↦ ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ν (π s') := (rfl)

/-- Evaluation formula for `sspSmoothField`. -/
@[simp, grind =] lemma sspSmoothField_apply (s_tm : S₀) (P : S₀ → A → PMF S₀) (ν : PMF A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) :
    sspSmoothField s_tm P ν π s a =
      ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ν (π s') := (rfl)
end SmoothFieldDef

section BellmanOperators
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]

/-- Linear state-action transition expectation operator `P_π` on non-terminal `Q`-functions. -/
def sspPolicyTransition (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (Q : NonTerm S₀ s_tm → A → ℝ) (s : NonTerm S₀ s_tm) (a : A) : ℝ :=
  ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * Q s' a'

/-- Definitional unfolding of `sspPolicyTransition`. -/
lemma sspPolicyTransition_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (π : NonTerm S₀ s_tm → PMF A)
    (Q : NonTerm S₀ s_tm → A → ℝ) : sspPolicyTransition s_tm P π Q = fun s a ↦
      ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * Q s' a' :=
  (rfl)

/-- Evaluation formula for `sspPolicyTransition`. -/
@[simp, grind =] lemma sspPolicyTransition_apply (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) (Q : NonTerm S₀ s_tm → A → ℝ) (s : NonTerm S₀ s_tm) (a : A) :
    sspPolicyTransition s_tm P π Q s a =
      ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * Q s' a' :=
  (rfl)

/-- SSP policy Bellman operator `widetilde{H}^π` on `Q`-functions. -/
def sspBellmanQ (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (Q : NonTerm S₀ s_tm → A → ℝ)
    (s : NonTerm S₀ s_tm) (a : A) : ℝ :=
  r s.1 a + ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * Q s' a'

/-- Definitional unfolding of `sspBellmanQ`. -/
lemma sspBellmanQ_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (Q : NonTerm S₀ s_tm → A → ℝ) : sspBellmanQ s_tm P r π Q =
      fun s a ↦ r s.1 a +
        ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * Q s' a' :=
  (rfl)

/-- Evaluation formula for `sspBellmanQ`. -/
@[simp, grind =] lemma sspBellmanQ_apply (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (Q : NonTerm S₀ s_tm → A → ℝ)
    (s : NonTerm S₀ s_tm) (a : A) : sspBellmanQ s_tm P r π Q s a = r s.1 a +
      ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * Q s' a' :=
  (rfl)

lemma sspBellmanQ_eq_add_policyTransition (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (Q : NonTerm S₀ s_tm → A → ℝ) (s : NonTerm S₀ s_tm) (a : A) :
    sspBellmanQ s_tm P r π Q s a = r s.1 a + sspPolicyTransition s_tm P π Q s a := (rfl)

/-- SSP Bellman optimality operator `widetilde{H}` on `Q`-functions. -/
def sspOptBellmanQ [Nonempty A] (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (Q : NonTerm S₀ s_tm → A → ℝ) (s : NonTerm S₀ s_tm) (a : A) : ℝ :=
  r s.1 a +
    ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * Finset.univ.sup' Finset.univ_nonempty (Q s')

/-- Definitional unfolding of `sspOptBellmanQ`. -/
lemma sspOptBellmanQ_def [Nonempty A] (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (Q : NonTerm S₀ s_tm → A → ℝ) : sspOptBellmanQ s_tm P r Q = fun s a ↦ r s.1 a +
      ∑ s' : NonTerm S₀ s_tm,
        (P s.1 a s'.1).toReal * Finset.univ.sup' Finset.univ_nonempty (Q s') := (rfl)

/-- Evaluation formula for `sspOptBellmanQ`. -/
@[simp, grind =] lemma sspOptBellmanQ_apply [Nonempty A] (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (r : S₀ → A → ℝ) (Q : NonTerm S₀ s_tm → A → ℝ) (s : NonTerm S₀ s_tm) (a : A) :
    sspOptBellmanQ s_tm P r Q s a = r s.1 a + ∑ s' : NonTerm S₀ s_tm,
      (P s.1 a s'.1).toReal * Finset.univ.sup' Finset.univ_nonempty (Q s') := (rfl)

/-- Smoothed SSP policy Bellman operator `widetilde{H}_η^π`. -/
def sspSmoothBellmanQ (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (ν : PMF A → ℝ)
    (η : ℝ) (π : NonTerm S₀ s_tm → PMF A) (Q : NonTerm S₀ s_tm → A → ℝ)
    (s : NonTerm S₀ s_tm) (a : A) : ℝ :=
  r s.1 a + ∑ s' : NonTerm S₀ s_tm,
    (P s.1 a s'.1).toReal * ((∑ a' : A, (π s' a').toReal * Q s' a') + η * ν (π s'))

/-- Definitional unfolding of `sspSmoothBellmanQ`. -/
lemma sspSmoothBellmanQ_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (ν : PMF A → ℝ)
    (η : ℝ) (π : NonTerm S₀ s_tm → PMF A) (Q : NonTerm S₀ s_tm → A → ℝ) :
    sspSmoothBellmanQ s_tm P r ν η π Q = fun s a ↦ r s.1 a + ∑ s' : NonTerm S₀ s_tm,
      (P s.1 a s'.1).toReal * ((∑ a' : A, (π s' a').toReal * Q s' a') + η * ν (π s')) := (rfl)

/-- Evaluation formula for `sspSmoothBellmanQ`. -/
@[simp, grind =] lemma sspSmoothBellmanQ_apply (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (ν : PMF A → ℝ) (η : ℝ) (π : NonTerm S₀ s_tm → PMF A) (Q : NonTerm S₀ s_tm → A → ℝ)
    (s : NonTerm S₀ s_tm) (a : A) : sspSmoothBellmanQ s_tm P r ν η π Q s a = r s.1 a +
      ∑ s' : NonTerm S₀ s_tm,
        (P s.1 a s'.1).toReal * ((∑ a' : A, (π s' a').toReal * Q s' a') + η * ν (π s')) := (rfl)

/-- Smoothed SSP Bellman optimality operator `widetilde{H}_η`. -/
def sspSmoothOptBellmanQ (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (ν : PMF A → ℝ)
    (η : ℝ) (Q : NonTerm S₀ s_tm → A → ℝ) (s : NonTerm S₀ s_tm) (a : A) : ℝ :=
  r s.1 a + ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal *
    sSup (Set.range fun μ : PMF A ↦ (∑ a' : A, (μ a').toReal * Q s' a') + η * ν μ)

/-- Definitional unfolding of `sspSmoothOptBellmanQ`. -/
lemma sspSmoothOptBellmanQ_def (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (ν : PMF A → ℝ) (η : ℝ) (Q : NonTerm S₀ s_tm → A → ℝ) :
    sspSmoothOptBellmanQ s_tm P r ν η Q = fun s a ↦ r s.1 a +
      ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal *
        sSup (Set.range fun μ : PMF A ↦ (∑ a' : A, (μ a').toReal * Q s' a') + η * ν μ) := (rfl)

/-- Evaluation formula for `sspSmoothOptBellmanQ`. -/
@[simp, grind =] lemma sspSmoothOptBellmanQ_apply (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (r : S₀ → A → ℝ) (ν : PMF A → ℝ) (η : ℝ) (Q : NonTerm S₀ s_tm → A → ℝ)
    (s : NonTerm S₀ s_tm) (a : A) : sspSmoothOptBellmanQ s_tm P r ν η Q s a = r s.1 a +
      ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal *
        sSup (Set.range fun μ : PMF A ↦ (∑ a' : A, (μ a').toReal * Q s' a') + η * ν μ) := (rfl)

/-- Relation `widetilde{H}_η^π(Q) = widetilde{H}^π(Q) + η • g(π)`. -/
lemma sspSmoothBellmanQ_eq_add_smul_smoothField (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (r : S₀ → A → ℝ) (ν : PMF A → ℝ) (η : ℝ) (π : NonTerm S₀ s_tm → PMF A)
    (Q : NonTerm S₀ s_tm → A → ℝ) : sspSmoothBellmanQ s_tm P r ν η π Q =
      sspBellmanQ s_tm P r π Q + η • sspSmoothField s_tm P ν π := by
  ext s a; simp only [sspSmoothBellmanQ_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sspBellmanQ_apply, sspSmoothField_apply]
  have hrow : ∀ s' : NonTerm S₀ s_tm,
      (P s.1 a s'.1).toReal * ((∑ a' : A, (π s' a').toReal * Q s' a') + η * ν (π s')) =
        (P s.1 a s'.1).toReal * (∑ a' : A, (π s' a').toReal * Q s' a') +
          η * ((P s.1 a s'.1).toReal * ν (π s')) := fun _ ↦ by ring
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
end BellmanOperators

section BellmanAlgebra
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]

omit [Fintype A] in
private lemma abs_sum_nonTerm_sub_le (s_tm : S₀) (P : S₀ → A → PMF S₀)
    {f₁ f₂ : NonTerm S₀ s_tm → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ s', |f₁ s' - f₂ s'| ≤ C)
    (s : NonTerm S₀ s_tm) (a : A) :
    |∑ s' : NonTerm S₀ s_tm, ((P s.1 a s'.1).toReal * f₁ s' - (P s.1 a s'.1).toReal * f₂ s')| ≤
      C := by
  calc |∑ s' : NonTerm S₀ s_tm, ((P s.1 a s'.1).toReal * f₁ s' - (P s.1 a s'.1).toReal * f₂ s')|
      ≤ ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * C :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hf s') ENNReal.toReal_nonneg)
    _ ≤ 1 * C := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_nonTerm_prob_le_one s_tm P s.1 a) hC
    _ = C := one_mul _

private lemma bddAbove_smooth_range [Nonempty A] {ν : PMF A → ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hν : BddAbove (Set.range ν)) (q : A → ℝ) :
    BddAbove (Set.range fun μ : PMF A ↦ (∑ a : A, (μ a).toReal * q a) + η * ν μ) := by
  obtain ⟨M, hM⟩ := hν
  refine ⟨Finset.univ.sup' Finset.univ_nonempty q + η * M, ?_⟩
  rintro _ ⟨μ, rfl⟩
  have h1 : ∑ a : A, (μ a).toReal * q a ≤ Finset.univ.sup' Finset.univ_nonempty q :=
    sum_pmf_mul_le μ fun a ↦ Finset.le_sup' q (Finset.mem_univ a)
  linarith [mul_le_mul_of_nonneg_left (hM ⟨μ, rfl⟩) hη]

/-- Monotonicity of `sspPolicyTransition`. -/
lemma sspPolicyTransition_mono (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) : Monotone (sspPolicyTransition s_tm P π) := fun _ _ hQ _ _ ↦
  Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left (hQ s' a') ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

/-- Linearity of `sspPolicyTransition`. -/
lemma sspPolicyTransition_linear (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) (c₁ c₂ : ℝ) (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ) :
    sspPolicyTransition s_tm P π (c₁ • Q₁ + c₂ • Q₂) =
      c₁ • sspPolicyTransition s_tm P π Q₁ + c₂ • sspPolicyTransition s_tm P π Q₂ := by
  ext s a; simp only [sspPolicyTransition_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hrow : ∀ s' : NonTerm S₀ s_tm,
      (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * (c₁ * Q₁ s' a' + c₂ * Q₂ s' a') =
        c₁ * ((P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * Q₁ s' a') +
          c₂ * ((P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * Q₂ s' a') := fun s' ↦ by
    have ht : ∀ a' : A, (π s' a').toReal * (c₁ * Q₁ s' a' + c₂ * Q₂ s' a') =
        c₁ * ((π s' a').toReal * Q₁ s' a') + c₂ * ((π s' a').toReal * Q₂ s' a') := fun _ ↦ by ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Monotonicity of `sspBellmanQ`. -/
theorem sspBellmanQ_mono (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) : Monotone (sspBellmanQ s_tm P r π) := fun _ _ hQ s a ↦
  add_le_add_right (sspPolicyTransition_mono s_tm P π hQ s a) _

/-- Monotonicity of `sspOptBellmanQ`. -/
theorem sspOptBellmanQ_mono [Nonempty A] (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (r : S₀ → A → ℝ) : Monotone (sspOptBellmanQ s_tm P r) := fun _ _ hQ _ _ ↦
  add_le_add_right (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦
      (hQ s' a').trans (Finset.le_sup' _ (Finset.mem_univ a'))) ENNReal.toReal_nonneg) _

/-- Monotonicity of `sspSmoothBellmanQ`. -/
theorem sspSmoothBellmanQ_mono (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (ν : PMF A → ℝ) (η : ℝ) (π : NonTerm S₀ s_tm → PMF A) :
    Monotone (sspSmoothBellmanQ s_tm P r ν η π) := fun _ _ hQ ↦ by
  rw [sspSmoothBellmanQ_eq_add_smul_smoothField, sspSmoothBellmanQ_eq_add_smul_smoothField]
  exact add_le_add_left (sspBellmanQ_mono s_tm P r π hQ) _

/-- Monotonicity of `sspSmoothOptBellmanQ` when `η ≥ 0` and `ν` is bounded above. -/
theorem sspSmoothOptBellmanQ_mono [Nonempty A] (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (r : S₀ → A → ℝ) {ν : PMF A → ℝ} {η : ℝ} (hη : 0 ≤ η) (hν : BddAbove (Set.range ν)) :
    Monotone (sspSmoothOptBellmanQ s_tm P r ν η) := fun Q₁ Q₂ hQ _ _ ↦ by
  refine add_le_add_right (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
    (csSup_le (Set.range_nonempty _) ?_) ENNReal.toReal_nonneg) _
  rintro _ ⟨μ, rfl⟩
  exact (add_le_add_left (Finset.sum_le_sum fun a' _ ↦
    mul_le_mul_of_nonneg_left (hQ s' a') ENNReal.toReal_nonneg) _).trans
    (le_csSup (bddAbove_smooth_range hη hν (Q₂ s')) ⟨μ, rfl⟩)

/-- Pointwise dominance `widetilde{H}^π(Q) ≤ widetilde{H}(Q)`. -/
theorem sspBellmanQ_le_sspOptBellmanQ [Nonempty A] (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (r : S₀ → A → ℝ) (π : NonTerm S₀ s_tm → PMF A) (Q : NonTerm S₀ s_tm → A → ℝ) :
    sspBellmanQ s_tm P r π Q ≤ sspOptBellmanQ s_tm P r Q := fun _ _ ↦
  add_le_add_right (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
    (sum_pmf_mul_le (π s') fun a' ↦ Finset.le_sup' (Q s') (Finset.mem_univ a'))
    ENNReal.toReal_nonneg) _

/-- Pointwise dominance `widetilde{H}_η^π(Q) ≤ widetilde{H}_η(Q)` when `η ≥ 0` and `ν` is bounded
above. -/
theorem sspSmoothBellmanQ_le_sspSmoothOptBellmanQ [Nonempty A] (s_tm : S₀)
    (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) {ν : PMF A → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hν : BddAbove (Set.range ν)) (π : NonTerm S₀ s_tm → PMF A)
    (Q : NonTerm S₀ s_tm → A → ℝ) :
    sspSmoothBellmanQ s_tm P r ν η π Q ≤ sspSmoothOptBellmanQ s_tm P r ν η Q := fun _ _ ↦
  add_le_add_right (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_smooth_range hη hν (Q s')) ⟨π s', rfl⟩) ENNReal.toReal_nonneg) _

/-- Pointwise dominance `widetilde{H}(Q) ≤ widetilde{H}_η(Q)` when `η ≥ 0` and `ν ≥ 0` is bounded
above. -/
theorem sspOptBellmanQ_le_sspSmoothOptBellmanQ [Nonempty A] (s_tm : S₀)
    (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) {ν : PMF A → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hν0 : ∀ μ, 0 ≤ ν μ) (hνbd : BddAbove (Set.range ν)) (Q : NonTerm S₀ s_tm → A → ℝ) :
    sspOptBellmanQ s_tm P r Q ≤ sspSmoothOptBellmanQ s_tm P r ν η Q := fun _ _ ↦ by
  refine add_le_add_right (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_) ENNReal.toReal_nonneg) _
  have ha' : Q s' a' ≤ (∑ b : A, (PMF.pure a' b).toReal * Q s' b) + η * ν (PMF.pure a') := by
    classical
    rw [show ∑ b : A, (PMF.pure a' b).toReal * Q s' b = Q s' a' by
      simp [PMF.pure_apply, apply_ite ENNReal.toReal]]
    exact le_add_of_nonneg_right (mul_nonneg hη (hν0 _))
  exact ha'.trans (le_csSup (bddAbove_smooth_range hη hνbd (Q s')) ⟨PMF.pure a', rfl⟩)

/-- Affine combination property of `sspBellmanQ` when `c₁ + c₂ = 1`. -/
theorem sspBellmanQ_affine (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1)
    (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ) : sspBellmanQ s_tm P r π (c₁ • Q₁ + c₂ • Q₂) =
      c₁ • sspBellmanQ s_tm P r π Q₁ + c₂ • sspBellmanQ s_tm P r π Q₂ := by
  ext s a
  have hlin := congrFun (congrFun (sspPolicyTransition_linear s_tm P π c₁ c₂ Q₁ Q₂) s) a
  simp only [sspBellmanQ_eq_add_policyTransition, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hlin ⊢
  rw [hlin]; conv_lhs => rw [← one_mul (r s.1 a), ← hc]
  ring

/-- Affine combination property of `sspSmoothBellmanQ` when `c₁ + c₂ = 1`. -/
theorem sspSmoothBellmanQ_affine (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (ν : PMF A → ℝ) (η : ℝ) (π : NonTerm S₀ s_tm → PMF A) {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1)
    (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ) :
    sspSmoothBellmanQ s_tm P r ν η π (c₁ • Q₁ + c₂ • Q₂) =
      c₁ • sspSmoothBellmanQ s_tm P r ν η π Q₁ + c₂ • sspSmoothBellmanQ s_tm P r ν η π Q₂ := by
  simp only [sspSmoothBellmanQ_eq_add_smul_smoothField, sspBellmanQ_affine _ _ _ _ hc]
  ext s a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← one_mul (η * sspSmoothField s_tm P ν π s a), ← hc]
  ring

/-- Unweighted `ℓ_∞` nonexpansiveness of `sspPolicyTransition`. -/
lemma norm_sspPolicyTransition_sub_le (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (π : NonTerm S₀ s_tm → PMF A) (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ) :
    ‖sspPolicyTransition s_tm P π Q₁ - sspPolicyTransition s_tm P π Q₂‖ ≤ ‖Q₁ - Q₂‖ := by
  refine (pi_norm_q_le_iff (norm_nonneg (Q₁ - Q₂)) _).mpr fun s a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, sspPolicyTransition_apply, sspPolicyTransition_apply,
    ← Finset.sum_sub_distrib]
  refine abs_sum_nonTerm_sub_le s_tm P (norm_nonneg _) (fun s' ↦ ?_) s a
  rw [← Finset.sum_sub_distrib]
  have h1 : ∀ a', (π s' a').toReal * Q₁ s' a' - (π s' a').toReal * Q₂ s' a' =
      (π s' a').toReal * (Q₁ s' a' - Q₂ s' a') := fun _ ↦ (mul_sub _ _ _).symm
  simp_rw [h1]
  exact abs_sum_pmf_mul_le (π s') fun a' ↦ by
    simpa [Pi.sub_apply] using abs_q_le_pi_norm (Q₁ - Q₂) s' a'

/-- Unweighted `ℓ_∞` nonexpansiveness of `sspBellmanQ`. -/
theorem norm_sspBellmanQ_sub_le (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ) :
    ‖sspBellmanQ s_tm P r π Q₁ - sspBellmanQ s_tm P r π Q₂‖ ≤ ‖Q₁ - Q₂‖ := by
  rw [show sspBellmanQ s_tm P r π Q₁ - sspBellmanQ s_tm P r π Q₂ =
    sspPolicyTransition s_tm P π Q₁ - sspPolicyTransition s_tm P π Q₂ by ext s a; simp]
  exact norm_sspPolicyTransition_sub_le s_tm P π Q₁ Q₂

/-- Unweighted `ℓ_∞` nonexpansiveness of `sspSmoothBellmanQ`. -/
theorem norm_sspSmoothBellmanQ_sub_le (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (ν : PMF A → ℝ) (η : ℝ) (π : NonTerm S₀ s_tm → PMF A) (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ) :
    ‖sspSmoothBellmanQ s_tm P r ν η π Q₁ - sspSmoothBellmanQ s_tm P r ν η π Q₂‖ ≤ ‖Q₁ - Q₂‖ := by
  rw [show sspSmoothBellmanQ s_tm P r ν η π Q₁ - sspSmoothBellmanQ s_tm P r ν η π Q₂ =
    sspBellmanQ s_tm P r π Q₁ - sspBellmanQ s_tm P r π Q₂ by
      ext s a; simp [sspSmoothBellmanQ_eq_add_smul_smoothField]]
  exact norm_sspBellmanQ_sub_le s_tm P r π Q₁ Q₂

/-- Unweighted `ℓ_∞` nonexpansiveness of `sspOptBellmanQ`. -/
theorem norm_sspOptBellmanQ_sub_le [Nonempty A] (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (r : S₀ → A → ℝ) (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ) :
    ‖sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂‖ ≤ ‖Q₁ - Q₂‖ := by
  refine (pi_norm_q_le_iff (norm_nonneg (Q₁ - Q₂)) _).mpr fun s a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, sspOptBellmanQ_apply, sspOptBellmanQ_apply,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine abs_sum_nonTerm_sub_le s_tm P (norm_nonneg _) (fun s' ↦ ?_) s a
  have hle : ∀ X Y : NonTerm S₀ s_tm → A → ℝ, Finset.univ.sup' Finset.univ_nonempty (X s') -
      Finset.univ.sup' Finset.univ_nonempty (Y s') ≤ ‖X - Y‖ := fun X Y ↦ by
    obtain ⟨a', -, ha'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (X s')
    rw [ha']
    have hq := (abs_le.mp (abs_q_le_pi_norm (X - Y) s' a')).2
    rw [Pi.sub_apply, Pi.sub_apply] at hq; linarith [Finset.le_sup' (Y s') (Finset.mem_univ a')]
  exact abs_le.mpr ⟨by have := hle Q₂ Q₁; rw [norm_sub_rev] at this; linarith, hle Q₁ Q₂⟩

/-- Unweighted `ℓ_∞` nonexpansiveness of `sspSmoothOptBellmanQ` when `η ≥ 0` and `ν` is bounded
above. -/
theorem norm_sspSmoothOptBellmanQ_sub_le [Nonempty A] (s_tm : S₀) (P : S₀ → A → PMF S₀)
    (r : S₀ → A → ℝ) {ν : PMF A → ℝ} {η : ℝ} (hη : 0 ≤ η) (hν : BddAbove (Set.range ν))
    (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ) :
    ‖sspSmoothOptBellmanQ s_tm P r ν η Q₁ - sspSmoothOptBellmanQ s_tm P r ν η Q₂‖ ≤ ‖Q₁ - Q₂‖ := by
  refine (pi_norm_q_le_iff (norm_nonneg (Q₁ - Q₂)) _).mpr fun s a ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, sspSmoothOptBellmanQ_apply, sspSmoothOptBellmanQ_apply,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  set f : (NonTerm S₀ s_tm → A → ℝ) → NonTerm S₀ s_tm → PMF A → ℝ :=
    fun Q s' μ ↦ (∑ a' : A, (μ a').toReal * Q s' a') + η * ν μ
  refine abs_sum_nonTerm_sub_le s_tm P (norm_nonneg _) (fun s' ↦ ?_) s a
  have hle : ∀ B C : NonTerm S₀ s_tm → A → ℝ,
      sSup (Set.range (f B s')) - sSup (Set.range (f C s')) ≤ ‖B - C‖ := fun B C ↦ by
    have hs : sSup (Set.range (f B s')) ≤ sSup (Set.range (f C s')) + ‖B - C‖ := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨μ, rfl⟩
      have h1 : ∑ a' : A, (μ a').toReal * B s' a' - ∑ a' : A, (μ a').toReal * C s' a' ≤
          ‖B - C‖ := by
        rw [← Finset.sum_sub_distrib]
        have ht : ∀ a', (μ a').toReal * B s' a' - (μ a').toReal * C s' a' =
            (μ a').toReal * (B s' a' - C s' a') := fun _ ↦ (mul_sub _ _ _).symm
        simp_rw [ht]
        exact sum_pmf_mul_le μ fun a' ↦ by
          simpa [Pi.sub_apply] using (abs_le.mp (abs_q_le_pi_norm (B - C) s' a')).2
      linarith [le_csSup (bddAbove_smooth_range hη hν (C s')) ⟨μ, rfl⟩]
    linarith
  exact abs_le.mpr ⟨by have := hle Q₂ Q₁; rw [norm_sub_rev] at this; linarith, hle Q₁ Q₂⟩

/-- Expansion of `N`-fold iteration of `sspBellmanQ` in terms of powers of `sspPolicyTransition`. -/
theorem sspBellmanQ_iterate_eq (s_tm : S₀) (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    (π : NonTerm S₀ s_tm → PMF A) (Q : NonTerm S₀ s_tm → A → ℝ) (N : ℕ) :
    (sspBellmanQ s_tm P r π)^[N] Q =
      (fun s a ↦ ∑ k ∈ Finset.range N, (sspPolicyTransition s_tm P π)^[k] (fun u b ↦ r u.1 b) s a) +
        (sspPolicyTransition s_tm P π)^[N] Q := by
  induction N with
  | zero => ext s a; simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih]; ext s a
    have hlin := congrFun (congrFun (sspPolicyTransition_linear s_tm P π (1 : ℝ) (1 : ℝ)
      (fun s a ↦ ∑ k ∈ Finset.range N, (sspPolicyTransition s_tm P π)^[k] (fun u b ↦ r u.1 b) s a)
      ((sspPolicyTransition s_tm P π)^[N] Q)) s) a
    simp only [one_smul] at hlin
    rw [sspBellmanQ_eq_add_policyTransition, hlin, Pi.add_apply, Pi.add_apply]
    have hsum_comm : sspPolicyTransition s_tm P π
        (fun u b ↦ ∑ k ∈ Finset.range N,
          (sspPolicyTransition s_tm P π)^[k] (fun v c ↦ r v.1 c) u b) s a =
        ∑ k ∈ Finset.range N, (sspPolicyTransition s_tm P π)^[k + 1] (fun v c ↦ r v.1 c) s a := by
      simp only [sspPolicyTransition_apply]
      have hterm : ∀ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal *
            (∑ k ∈ Finset.range N, (sspPolicyTransition s_tm P π)^[k] (fun v c ↦ r v.1 c) s' a') =
          ∑ k ∈ Finset.range N, (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal *
            (sspPolicyTransition s_tm P π)^[k] (fun v c ↦ r v.1 c) s' a' := fun s' ↦ by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Function.iterate_succ_apply', sspPolicyTransition_apply]
    rw [hsum_comm]; dsimp only [Pi.add_apply]; rw [Finset.sum_range_succ']
    rw [Function.iterate_zero, id_eq,
      Function.iterate_succ_apply' (sspPolicyTransition s_tm P π) N Q]
    ring
end BellmanAlgebra

end Papers.arxiv_2605_10671

end

end
