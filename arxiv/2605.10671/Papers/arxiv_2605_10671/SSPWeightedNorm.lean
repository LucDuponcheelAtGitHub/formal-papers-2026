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

public import Papers.arxiv_2605_10671.SSPQSeries
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Weighted Supremum-Norm Contraction, Optimal SSP Values, and Norm Equivalence

Formalization of the Bertsekas–Tsitsiklis weighted supremum-norm contraction for stochastic
shortest path (SSP) Bellman operators under `AllProper`, existence and uniqueness of the optimal
SSP value functions `Q^*` and `V^*`, equivalence between the `ξ`-weighted supremum norm and the
unweighted `ℓ_∞` norm, and the uniform `min(1, κ / (1 - κ)) * ν_max` bound on the smoothed
regularization field `g`.

## Main declarations

- `weightedNorm`, `weightedStateNorm`: `ξ`-weighted supremum norms on state-action and state
  functions.
- `exists_weighted_contraction`, `contractingWith_scaledOpt`: Bertsekas–Tsitsiklis weighted
  contraction of `sspOptBellmanQ` and `sspBellmanQ` under `AllProper` with `ξ > 1` and
  `κ = max (ξ - 1) / ξ ∈ (0, 1)`.
- `sspQStar`, `sspVStar`, `sspOptBellmanQ_sspQStar`, `sspQStar_unique`, `sspQFunc_le_sspQStar`,
  `sspVFunc_le_sspVStar`, `exists_optimal_det_policy`, `weightedNorm_sspQFunc_le`: optimal SSP
  state-action and state value functions, fixed-point uniqueness, dominance, and greedy optimal
  deterministic policy under standard Lean axioms.
- `one_sub_mul_norm_le_weightedNorm`, `weightedNorm_le_norm`,
  `one_sub_mul_norm_le_weightedStateNorm`, `weightedStateNorm_le_norm`,
  `sum_nonTerm_prob_le_min_contraction`, `sspSmoothField_le`: norm equivalence and uniform bound on
  the smoothed regularization field `g`.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2605.10671v1`):
- Appendix D: existence and uniqueness of `Q^*` and `V^*` under
  .
- Appendix D.5: Bertsekas–Tsitsiklis
  weighted supremum-norm contraction and norm equivalence.
- Appendix D.6: proof of norm equivalence and
  uniform bound on `g(π)`.

## Formalization Notes

See `README.md#formalization-notes` regarding the non-strict upper bound
`‖Q‖_ξ ≤ ‖Q‖_∞` in the proof of Corollary `coro:norm-equiv` when `Q = 0`.
-/

public section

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

private lemma sum_nonTerm_le_sum {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    {s_tm : S₀} {f : S₀ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ c : NonTerm S₀ s_tm, f c.1 ≤ ∑ c : S₀, f c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x : S₀ ↦ x ≠ s_tm) f]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun c _ ↦ hf c.1)

private lemma sum_nonTerm_prob_le_one {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀]
    (s_tm : S₀) (P : S₀ → A → PMF S₀) (s : S₀) (a : A) :
    ∑ s' : NonTerm S₀ s_tm, (P s a s'.1).toReal ≤ 1 :=
  (sum_nonTerm_le_sum fun _ ↦ ENNReal.toReal_nonneg).trans_eq (PMF.sum_toReal_eq_one (P s a))

private lemma matrix_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : ι) : 0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (ih i u) (hM u j)

private lemma tendsto_pow_div_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {n : ℕ} (hn : 0 < n) : Tendsto (fun k : ℕ ↦ ρ ^ (k / n)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp (Nat.tendsto_div_const_atTop hn.ne')
end Helpers

/-! ### 1. Weighted Supremum Norm -/

section WeightedNorm
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]

/-- Weighted supremum norm `‖Q‖_ξ = max_{(s, a)} |Q(s, a)| / ξ(s, a)`. -/
def weightedNorm {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (ξ : NonTerm S₀ s_tm → A → ℝ) (Q : NonTerm S₀ s_tm → A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : NonTerm S₀ s_tm × A ↦ |Q p.1 p.2| / ξ p.1 p.2)

/-- Definitional unfolding of `weightedNorm`. -/
lemma weightedNorm_def {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (ξ Q : NonTerm S₀ s_tm → A → ℝ) : weightedNorm ξ Q = Finset.univ.sup' Finset.univ_nonempty
      (fun p : NonTerm S₀ s_tm × A ↦ |Q p.1 p.2| / ξ p.1 p.2) := (rfl)

/-- Evaluation formula for `weightedNorm`. -/
lemma weightedNorm_apply {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (ξ Q : NonTerm S₀ s_tm → A → ℝ) : weightedNorm ξ Q = Finset.univ.sup' Finset.univ_nonempty
      (fun p : NonTerm S₀ s_tm × A ↦ |Q p.1 p.2| / ξ p.1 p.2) := (rfl)

/-- Zero vector has zero weighted norm. -/
@[simp, grind =] lemma weightedNorm_zero {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (ξ : NonTerm S₀ s_tm → A → ℝ) : weightedNorm ξ 0 = 0 := by simp [weightedNorm_def]

/-- Weighted state supremum norm `‖v‖_{ξ_tilde} = max_s |v(s)| / ξ_tilde(s)`. -/
def weightedStateNorm {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    (ξ_tilde : NonTerm S₀ s_tm → ℝ) (v : NonTerm S₀ s_tm → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s : NonTerm S₀ s_tm ↦ |v s| / ξ_tilde s)

/-- Definitional unfolding of `weightedStateNorm`. -/
lemma weightedStateNorm_def {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    (ξ_tilde v : NonTerm S₀ s_tm → ℝ) : weightedStateNorm ξ_tilde v =
      Finset.univ.sup' Finset.univ_nonempty (fun s : NonTerm S₀ s_tm ↦ |v s| / ξ_tilde s) := (rfl)

/-- Evaluation formula for `weightedStateNorm`. -/
lemma weightedStateNorm_apply {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    (ξ_tilde v : NonTerm S₀ s_tm → ℝ) : weightedStateNorm ξ_tilde v =
      Finset.univ.sup' Finset.univ_nonempty (fun s : NonTerm S₀ s_tm ↦ |v s| / ξ_tilde s) := (rfl)

/-- Zero state vector has zero weighted state norm. -/
@[simp, grind =] lemma weightedStateNorm_zero {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    (ξ_tilde : NonTerm S₀ s_tm → ℝ) : weightedStateNorm ξ_tilde 0 = 0 := by
  simp [weightedStateNorm_def]

/-- Nonnegativity of `weightedNorm ξ Q` for strictly positive weights `ξ > 0`. -/
lemma weightedNorm_nonneg {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    {ξ : NonTerm S₀ s_tm → A → ℝ} (hξ : ∀ s a, 0 < ξ s a) (Q : NonTerm S₀ s_tm → A → ℝ) :
    0 ≤ weightedNorm ξ Q := by
  obtain ⟨s₀⟩ := ‹Nonempty (NonTerm S₀ s_tm)›; obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (div_nonneg (abs_nonneg _) (hξ s₀ a₀).le).trans
    (Finset.le_sup' (fun p : NonTerm S₀ s_tm × A ↦ |Q p.1 p.2| / ξ p.1 p.2)
      (Finset.mem_univ (s₀, a₀)))

/-- Coordinate ratio bound `|Q(s, a)| / ξ(s, a) ≤ weightedNorm ξ Q`. -/
lemma abs_div_le_weightedNorm {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (ξ Q : NonTerm S₀ s_tm → A → ℝ) (s : NonTerm S₀ s_tm) (a : A) :
    |Q s a| / ξ s a ≤ weightedNorm ξ Q :=
  Finset.le_sup' (fun p : NonTerm S₀ s_tm × A ↦ |Q p.1 p.2| / ξ p.1 p.2) (Finset.mem_univ (s, a))

/-- Scaled coordinate bound `|Q(s, a)| ≤ weightedNorm ξ Q * ξ(s, a)` for `ξ > 0`. -/
lemma abs_le_weightedNorm_mul {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    {ξ : NonTerm S₀ s_tm → A → ℝ} (hξ : ∀ s a, 0 < ξ s a)
    (Q : NonTerm S₀ s_tm → A → ℝ) (s : NonTerm S₀ s_tm) (a : A) :
    |Q s a| ≤ weightedNorm ξ Q * ξ s a :=
  (div_le_iff₀ (hξ s a)).mp (abs_div_le_weightedNorm ξ Q s a)

/-- Upper-bound characterization of `weightedNorm ξ Q ≤ c` for `ξ > 0`. -/
lemma weightedNorm_le_iff {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    {ξ : NonTerm S₀ s_tm → A → ℝ} (hξ : ∀ s a, 0 < ξ s a)
    (Q : NonTerm S₀ s_tm → A → ℝ) {c : ℝ} :
    weightedNorm ξ Q ≤ c ↔ ∀ s a, |Q s a| ≤ c * ξ s a := by
  rw [weightedNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h s a ↦ (div_le_iff₀ (hξ s a)).mp (h (s, a) (Finset.mem_univ _)),
    fun h p _ ↦ (div_le_iff₀ (hξ p.1 p.2)).mpr (h p.1 p.2)⟩

/-- Triangle inequality for `weightedNorm` under `ξ > 0`. -/
lemma weightedNorm_triangle {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    {ξ : NonTerm S₀ s_tm → A → ℝ} (hξ : ∀ s a, 0 < ξ s a)
    (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ) :
    weightedNorm ξ (Q₁ + Q₂) ≤ weightedNorm ξ Q₁ + weightedNorm ξ Q₂ := by
  refine (weightedNorm_le_iff hξ _).mpr fun s a ↦ ?_
  rw [Pi.add_apply, Pi.add_apply, add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_le_weightedNorm_mul hξ Q₁ s a) (abs_le_weightedNorm_mul hξ Q₂ s a))

/-- Positive homogeneity `weightedNorm ξ (c • Q) = |c| * weightedNorm ξ Q` for `ξ > 0`. -/
lemma weightedNorm_smul {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    {ξ : NonTerm S₀ s_tm → A → ℝ} (hξ : ∀ s a, 0 < ξ s a) (c : ℝ)
    (Q : NonTerm S₀ s_tm → A → ℝ) :
    weightedNorm ξ (c • Q) = |c| * weightedNorm ξ Q := by
  refine le_antisymm ((weightedNorm_le_iff hξ _).mpr fun s a ↦ ?_) ?_
  · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_le_weightedNorm_mul hξ Q s a) (abs_nonneg c)
  · obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun p : NonTerm S₀ s_tm × A ↦ |Q p.1 p.2| / ξ p.1 p.2)
    rw [weightedNorm_def, hp, ← mul_div_assoc, ← abs_mul]
    exact abs_div_le_weightedNorm ξ (c • Q) p.1 p.2

private lemma weightedNorm_eq_pi_norm_scale {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    {ξ : NonTerm S₀ s_tm → A → ℝ} (hξ : ∀ s a, 0 < ξ s a) (Q : NonTerm S₀ s_tm → A → ℝ) :
    weightedNorm ξ Q = ‖fun s a ↦ Q s a / ξ s a‖ := by
  refine le_antisymm ?_ ?_
  · refine (weightedNorm_le_iff hξ Q).mpr fun s a ↦ ?_
    have hq := abs_q_le_pi_norm (fun u b ↦ Q u b / ξ u b) s a
    rw [abs_div, abs_of_pos (hξ s a)] at hq; exact (div_le_iff₀ (hξ s a)).mp hq
  · refine (pi_norm_q_le_iff (weightedNorm_nonneg hξ Q) _).mpr fun s a ↦ ?_
    rw [abs_div, abs_of_pos (hξ s a)]; exact abs_div_le_weightedNorm ξ Q s a
end WeightedNorm

/-! ### 2. Bertsekas–Tsitsiklis Weighted Contraction and Optimal SSP Values -/

section WeightedContraction
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]

private def detPol {s_tm : S₀} (d : NonTerm S₀ s_tm → A) : NonTerm S₀ s_tm → PMF A :=
  fun s ↦ PMF.pure (d s)

omit [Fintype S₀] [DecidableEq S₀] in
private lemma detMat_apply {s_tm : S₀} (P : S₀ → A → PMF S₀) (d : NonTerm S₀ s_tm → A)
    (s s' : NonTerm S₀ s_tm) :
    sspSubMatrix s_tm P (detPol d) s s' = (P s.1 (d s) s'.1).toReal := by
  classical
  simp [sspSubMatrix_apply, detPol, PMF.pure_apply, apply_ite ENNReal.toReal]

private def detWeight {s_tm : S₀} (P : S₀ → A → PMF S₀) (d : NonTerm S₀ s_tm → A)
    (s : NonTerm S₀ s_tm) : ℝ :=
  ∑' k : ℕ, ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P (detPol d) ^ k) s s') * 2

private lemma detWeight_summable {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    {P : S₀ → A → PMF S₀} (hAll : AllProper s_tm P) (d : NonTerm S₀ s_tm → A)
    (s : NonTerm S₀ s_tm) :
    Summable fun k : ℕ ↦ ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P (detPol d) ^ k) s s') * 2 :=
  by obtain ⟨_, _, _, hsum⟩ := sspSubMatrix_summable_of_isProper (hAll (detPol d))
     simpa [Finset.sum_mul] using (hsum s).mul_right 2

private lemma two_le_detWeight {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    {P : S₀ → A → PMF S₀} (hAll : AllProper s_tm P) (d : NonTerm S₀ s_tm → A)
    (s : NonTerm S₀ s_tm) : 2 ≤ detWeight P d s := by
  rw [detWeight, (detWeight_summable hAll d s).tsum_eq_zero_add]
  have h0 : ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P (detPol d) ^ 0) s s') * 2 = 2 := by
    simp [pow_zero, Matrix.one_apply]
  have htail : 0 ≤ ∑' k : ℕ, ∑ s' : NonTerm S₀ s_tm,
      ((sspSubMatrix s_tm P (detPol d) ^ (k + 1)) s s') * 2 := tsum_nonneg fun k ↦
    Finset.sum_nonneg fun s' _ ↦
      mul_nonneg (matrix_pow_nonneg (sspSubMatrix_nonneg s_tm P (detPol d)) (k + 1) s s')
        zero_le_two
  linarith

private lemma detWeight_eq {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    {P : S₀ → A → PMF S₀} (hAll : AllProper s_tm P) (d : NonTerm S₀ s_tm → A)
    (s : NonTerm S₀ s_tm) :
    detWeight P d s = 2 + ∑ t : NonTerm S₀ s_tm, (P s.1 (d s) t.1).toReal * detWeight P d t := by
  rw [detWeight, (detWeight_summable hAll d s).tsum_eq_zero_add]
  rw [show ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P (detPol d) ^ 0) s s') * 2 = 2 by
    simp [pow_zero, Matrix.one_apply]]; congr 1
  have hterm : ∀ k : ℕ,
      ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P (detPol d) ^ (k + 1)) s s') * 2 =
        ∑ t : NonTerm S₀ s_tm, (P s.1 (d s) t.1).toReal *
          ∑ s' : NonTerm S₀ s_tm, ((sspSubMatrix s_tm P (detPol d) ^ k) t s') * 2 := fun k ↦ by
    simp_rw [pow_succ', Matrix.mul_apply, detMat_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm, Summable.tsum_finsetSum (fun t _ ↦ (detWeight_summable hAll d t).mul_left _)]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [(detWeight_summable hAll d t).tsum_mul_left, detWeight]

private lemma le_detWeight_of_le {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    {P : S₀ → A → PMF S₀} (hAll : AllProper s_tm P) (d : NonTerm S₀ s_tm → A)
    {v : NonTerm S₀ s_tm → ℝ}
    (hv : ∀ s, v s ≤ 2 + ∑ t : NonTerm S₀ s_tm, (P s.1 (d s) t.1).toReal * v t) :
    ∀ s, v s ≤ detWeight P d s := by
  set M := sspSubMatrix s_tm P (detPol d)
  have hiter : ∀ K : ℕ, ∀ s : NonTerm S₀ s_tm,
      v s ≤ (∑ k ∈ Finset.range K, ∑ s' : NonTerm S₀ s_tm, ((M ^ k) s s') * 2) +
        ∑ t : NonTerm S₀ s_tm, (M ^ K) s t * v t := fun K ↦ by
    induction K with
    | zero => intro s; simp [pow_zero, Matrix.one_apply]
    | succ K ih =>
      intro s
      calc v s ≤ 2 + ∑ t : NonTerm S₀ s_tm, M s t * v t := by
            simpa only [M, detMat_apply] using hv s
        _ ≤ 2 + ∑ t : NonTerm S₀ s_tm, M s t *
              ((∑ k ∈ Finset.range K, ∑ s' : NonTerm S₀ s_tm, ((M ^ k) t s') * 2) +
                ∑ u : NonTerm S₀ s_tm, (M ^ K) t u * v u) := add_le_add_right
            (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (ih t)
              (sspSubMatrix_nonneg _ _ _ _ _)) _
        _ = (∑ k ∈ Finset.range (K + 1), ∑ s' : NonTerm S₀ s_tm, ((M ^ k) s s') * 2) +
              ∑ u : NonTerm S₀ s_tm, (M ^ (K + 1)) s u * v u := by
            rw [Finset.sum_range_succ', show ∑ s' : NonTerm S₀ s_tm, ((M ^ 0) s s') * 2 = 2 by
              simp [pow_zero, Matrix.one_apply]]
            simp_rw [mul_add, Finset.sum_add_distrib]
            have h1 : ∑ t : NonTerm S₀ s_tm, M s t *
                ∑ k ∈ Finset.range K, ∑ s' : NonTerm S₀ s_tm, ((M ^ k) t s') * 2 =
                ∑ k ∈ Finset.range K, ∑ s' : NonTerm S₀ s_tm, ((M ^ (k + 1)) s s') * 2 := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            have h2 : ∑ t : NonTerm S₀ s_tm, M s t * ∑ u : NonTerm S₀ s_tm, (M ^ K) t u * v u =
                ∑ u : NonTerm S₀ s_tm, (M ^ (K + 1)) s u * v u := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [pow_succ', Matrix.mul_apply, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [h1, h2]; ring
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hpow, _⟩ := sspSubMatrix_summable_of_isProper (hAll (detPol d))
  set B := Finset.univ.sup' Finset.univ_nonempty (fun t : NonTerm S₀ s_tm ↦ |v t|)
  have hB0 : 0 ≤ B := by
    obtain ⟨t₀⟩ := ‹Nonempty (NonTerm S₀ s_tm)›
    exact (abs_nonneg (v t₀)).trans (Finset.le_sup' (fun t ↦ |v t|) (Finset.mem_univ t₀))
  intro s
  have hrem : Tendsto (fun K : ℕ ↦ ∑ t : NonTerm S₀ s_tm, (M ^ K) s t * v t) atTop (𝓝 0) := by
    have hn : 0 < Fintype.card (NonTerm S₀ s_tm) := Fintype.card_pos
    have hlim : Tendsto (fun K : ℕ ↦ B * ρ ^ (K / Fintype.card (NonTerm S₀ s_tm)))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_div_zero hρ0 hρ1 hn).const_mul B
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim (fun _ ↦ norm_nonneg _) fun K ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∑ t : NonTerm S₀ s_tm, (M ^ K) s t * v t|
        ≤ ∑ t : NonTerm S₀ s_tm, (M ^ K) s t * B := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun t _ ↦ by
            rw [abs_mul, abs_of_nonneg (matrix_pow_nonneg (sspSubMatrix_nonneg _ _ _) K s t)]
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun u ↦ |v u|) (Finset.mem_univ t))
              (matrix_pow_nonneg (sspSubMatrix_nonneg _ _ _) K s t))
      _ = B * ∑ t : NonTerm S₀ s_tm, (M ^ K) s t := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ B * ρ ^ (K / Fintype.card (NonTerm S₀ s_tm)) :=
          mul_le_mul_of_nonneg_left (hpow K s) hB0
  have hsum : Tendsto (fun K : ℕ ↦
      (∑ k ∈ Finset.range K, ∑ s' : NonTerm S₀ s_tm, ((M ^ k) s s') * 2) +
        ∑ t : NonTerm S₀ s_tm, (M ^ K) s t * v t) atTop (𝓝 (detWeight P d s)) := by
    simpa [detWeight] using (detWeight_summable hAll d s).hasSum.tendsto_sum_nat.add hrem
  exact ge_of_tendsto hsum (Filter.Eventually.of_forall fun K ↦ hiter K s)

/-- Bertsekas–Tsitsiklis weighted supremum-norm contraction lemma: under `AllProper`, there exist a
weight vector `ξ > 1` and contraction factor `κ ∈ (0, 1)` such that both `sspOptBellmanQ` and every
`sspBellmanQ π` are `κ`-contractions under `weightedNorm ξ`. -/
theorem exists_weighted_contraction (s_tm : S₀) [Nonempty (NonTerm S₀ s_tm)]
    [Nonempty A] (P : S₀ → A → PMF S₀) (hAll : AllProper s_tm P) :
    ∃ (ξ : NonTerm S₀ s_tm → A → ℝ) (κ : ℝ), (∀ s a, 1 < ξ s a) ∧
      κ = Finset.univ.sup' Finset.univ_nonempty
        (fun p : NonTerm S₀ s_tm × A ↦ (ξ p.1 p.2 - 1) / ξ p.1 p.2) ∧
      κ ∈ Set.Ioo 0 1 ∧
      (∀ (r : S₀ → A → ℝ) (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ),
        weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
          κ * weightedNorm ξ (Q₁ - Q₂)) ∧
      (∀ (r : S₀ → A → ℝ) (π : NonTerm S₀ s_tm → PMF A) (Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ),
        weightedNorm ξ (sspBellmanQ s_tm P r π Q₁ - sspBellmanQ s_tm P r π Q₂) ≤
          κ * weightedNorm ξ (Q₁ - Q₂)) := by
  classical
  obtain ⟨dStar, -, hdStar⟩ := Finset.exists_max_image
    (Finset.univ : Finset (NonTerm S₀ s_tm → A)) (fun d ↦ ∑ s : NonTerm S₀ s_tm, detWeight P d s)
    Finset.univ_nonempty
  set uStar := detWeight P dStar
  have hu_le : ∀ s a, 2 + ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * uStar s' ≤ uStar s := by
    by_contra hneg; push Not at hneg; obtain ⟨s₀, a₀, hs₀⟩ := hneg
    let d' : NonTerm S₀ s_tm → A := fun s ↦ if s = s₀ then a₀ else dStar s
    have hle : ∀ s, uStar s ≤ detWeight P d' s := le_detWeight_of_le hAll d' fun s ↦ by
      by_cases hs : s = s₀
      · subst hs; simp only [d', ↓reduceIte]; exact hs₀.le
      · simp only [d', hs, ↓reduceIte]; exact (detWeight_eq hAll dStar s).le
    have hlt : uStar s₀ < detWeight P d' s₀ := calc
      uStar s₀ < 2 + ∑ s' : NonTerm S₀ s_tm, (P s₀.1 a₀ s'.1).toReal * uStar s' := hs₀
      _ ≤ 2 + ∑ s' : NonTerm S₀ s_tm, (P s₀.1 (d' s₀) s'.1).toReal * detWeight P d' s' := by
          simp only [d', ↓reduceIte]
          exact add_le_add_right (Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (hle s') ENNReal.toReal_nonneg) _
      _ = detWeight P d' s₀ := (detWeight_eq hAll d' s₀).symm
    exact (Finset.sum_lt_sum (fun s _ ↦ hle s) ⟨s₀, Finset.mem_univ s₀, hlt⟩).not_ge
      (hdStar d' (Finset.mem_univ d'))
  set ξ : NonTerm S₀ s_tm → A → ℝ := fun s _ ↦ uStar s
  set κ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun p : NonTerm S₀ s_tm × A ↦ (ξ p.1 p.2 - 1) / ξ p.1 p.2)
  have hξ1 : ∀ s a, 1 < ξ s a := fun s _ ↦ by linarith [two_le_detWeight hAll dStar s]
  have hξ0 : ∀ s a, 0 < ξ s a := fun s a ↦ by linarith [hξ1 s a]
  have hκ0 : 0 < κ := by
    obtain ⟨s₀⟩ := ‹Nonempty (NonTerm S₀ s_tm)›; obtain ⟨a₀⟩ := ‹Nonempty A›
    exact (div_pos (sub_pos.mpr (hξ1 s₀ a₀)) (hξ0 s₀ a₀)).trans_le (Finset.le_sup'
      (fun p : NonTerm S₀ s_tm × A ↦ (ξ p.1 p.2 - 1) / ξ p.1 p.2) (Finset.mem_univ (s₀, a₀)))
  have hκ1 : κ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun p _ ↦
    (div_lt_one (hξ0 p.1 p.2)).mpr (by linarith)
  have hκ_step : ∀ s a, ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * uStar s' ≤ κ * ξ s a :=
    fun s a ↦ (by linarith [hu_le s a] : _ ≤ ξ s a - 1).trans ((div_le_iff₀ (hξ0 s a)).mp
      (Finset.le_sup' (fun p : NonTerm S₀ s_tm × A ↦ (ξ p.1 p.2 - 1) / ξ p.1 p.2)
        (Finset.mem_univ (s, a))))
  refine ⟨ξ, κ, hξ1, rfl, ⟨hκ0, hκ1⟩, ?_, ?_⟩
  · intro r Q₁ Q₂; refine (weightedNorm_le_iff hξ0 _).mpr fun s a ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply, sspOptBellmanQ_apply, sspOptBellmanQ_apply,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hsup : ∀ s', |Finset.univ.sup' Finset.univ_nonempty (Q₁ s') -
        Finset.univ.sup' Finset.univ_nonempty (Q₂ s')| ≤ weightedNorm ξ (Q₁ - Q₂) * uStar s' :=
      fun s' ↦ by
        have hle : ∀ X Y : NonTerm S₀ s_tm → A → ℝ, Finset.univ.sup' Finset.univ_nonempty (X s') -
            Finset.univ.sup' Finset.univ_nonempty (Y s') ≤
              weightedNorm ξ (X - Y) * uStar s' := fun X Y ↦ by
          obtain ⟨a', -, ha'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (X s')
          rw [ha']
          have hq := (abs_le.mp (abs_le_weightedNorm_mul hξ0 (X - Y) s' a')).2
          rw [Pi.sub_apply, Pi.sub_apply] at hq
          linarith [Finset.le_sup' (Y s') (Finset.mem_univ a')]
        refine abs_le.mpr ⟨?_, hle Q₁ Q₂⟩
        have h21 := hle Q₂ Q₁
        have hnorm : weightedNorm ξ (Q₂ - Q₁) = weightedNorm ξ (Q₁ - Q₂) := by
          simp only [weightedNorm_def, Pi.sub_apply, abs_sub_comm]
        rw [hnorm] at h21; linarith
    calc |∑ s' : NonTerm S₀ s_tm,
          ((P s.1 a s'.1).toReal * Finset.univ.sup' Finset.univ_nonempty (Q₁ s') -
            (P s.1 a s'.1).toReal * Finset.univ.sup' Finset.univ_nonempty (Q₂ s'))|
        ≤ ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * (weightedNorm ξ (Q₁ - Q₂) * uStar s') :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hsup s') ENNReal.toReal_nonneg)
      _ = weightedNorm ξ (Q₁ - Q₂) * ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * uStar s' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
      _ ≤ weightedNorm ξ (Q₁ - Q₂) * (κ * ξ s a) :=
          mul_le_mul_of_nonneg_left (hκ_step s a) (weightedNorm_nonneg hξ0 _)
      _ = κ * weightedNorm ξ (Q₁ - Q₂) * ξ s a := by ring
  · intro r π Q₁ Q₂; refine (weightedNorm_le_iff hξ0 _).mpr fun s a ↦ ?_
    rw [Pi.sub_apply, Pi.sub_apply, sspBellmanQ_apply, sspBellmanQ_apply,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc |∑ s' : NonTerm S₀ s_tm, ((P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * Q₁ s' a' -
          (P s.1 a s'.1).toReal * ∑ a' : A, (π s' a').toReal * Q₂ s' a')|
        ≤ ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal *
            |∑ a' : A, (π s' a').toReal * (Q₁ s' a' - Q₂ s' a')| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun s' _ ↦ by
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            congr 2; exact Finset.sum_congr rfl fun a' _ ↦ (mul_sub _ _ _).symm)
      _ ≤ ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * (weightedNorm ξ (Q₁ - Q₂) * uStar s') :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (abs_sum_pmf_mul_le (π s')
            fun a' ↦ by simpa [Pi.sub_apply] using abs_le_weightedNorm_mul hξ0 (Q₁ - Q₂) s' a')
            ENNReal.toReal_nonneg
      _ = weightedNorm ξ (Q₁ - Q₂) * ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * uStar s' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ by ring
      _ ≤ weightedNorm ξ (Q₁ - Q₂) * (κ * ξ s a) :=
          mul_le_mul_of_nonneg_left (hκ_step s a) (weightedNorm_nonneg hξ0 _)
      _ = κ * weightedNorm ξ (Q₁ - Q₂) * ξ s a := by ring
end WeightedContraction

section OptimalValueSetup
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]

omit [Fintype S₀] [DecidableEq S₀] [Fintype A] in
private lemma unscale_scale_eq {s_tm : S₀} {ξ : NonTerm S₀ s_tm → A → ℝ}
    (hξ : ∀ s a, 0 < ξ s a) (Q : NonTerm S₀ s_tm → A → ℝ) :
    (fun s a ↦ ξ s a * (Q s a / ξ s a)) = Q := by ext s a; exact mul_div_cancel₀ _ (hξ s a).ne'

/-- Contraction witness for the `ξ`-scaled optimal SSP Bellman operator. -/
lemma contractingWith_scaledOpt (s_tm : S₀) [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ0 : ∀ s a, 0 < ξ s a) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂)) :
    ContractingWith ⟨κ, hκ0⟩
      (fun W s a ↦ sspOptBellmanQ s_tm P r (fun u b ↦ ξ u b * W u b) s a / ξ s a) := by
  refine ⟨Subtype.mk_lt_mk.mpr hκ1, LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_⟩
  change ‖(fun s a ↦ sspOptBellmanQ s_tm P r (fun u b ↦ ξ u b * W₁ u b) s a / ξ s a) -
      (fun s a ↦ sspOptBellmanQ s_tm P r (fun u b ↦ ξ u b * W₂ u b) s a / ξ s a)‖ ≤ κ * ‖W₁ - W₂‖
  have hdiff : (fun s a ↦ sspOptBellmanQ s_tm P r (fun u b ↦ ξ u b * W₁ u b) s a / ξ s a) -
      (fun s a ↦ sspOptBellmanQ s_tm P r (fun u b ↦ ξ u b * W₂ u b) s a / ξ s a) =
      fun s a ↦ (sspOptBellmanQ s_tm P r (fun u b ↦ ξ u b * W₁ u b) -
        sspOptBellmanQ s_tm P r (fun u b ↦ ξ u b * W₂ u b)) s a / ξ s a := by
    ext s a; dsimp only [Pi.sub_apply]; rw [sub_div]
  rw [hdiff, ← weightedNorm_eq_pi_norm_scale hξ0]
  refine (hcontr (fun u b ↦ ξ u b * W₁ u b) (fun u b ↦ ξ u b * W₂ u b)).trans_eq ?_
  congr 1; rw [weightedNorm_eq_pi_norm_scale hξ0]; congr 1; ext s a
  dsimp only [Pi.sub_apply]; rw [← mul_sub, mul_div_cancel_left₀ _ (hξ0 s a).ne']
end OptimalValueSetup

section OptimalValueFinite
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Finite A]

/-- Existence and convergence to a fixed point `Q^*` of `widetilde{H}` under `AllProper`. -/
lemma exists_sspQStar {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (hAll : AllProper s_tm P) :
    ∃ Q : NonTerm S₀ s_tm → A → ℝ,
      ∀ [Fintype A], sspOptBellmanQ s_tm P r Q = Q ∧
        ∀ Q₀ : NonTerm S₀ s_tm → A → ℝ,
          Tendsto (fun k : ℕ ↦ (sspOptBellmanQ s_tm P r)^[k] Q₀) atTop (𝓝 Q) := by
  let fA : Fintype A := Fintype.ofFinite A
  obtain ⟨ξ, κ, hξ1, _, hκIoo, hcontr, _⟩ := exists_weighted_contraction s_tm P hAll
  have hξ0 : ∀ s a, 0 < ξ s a := fun s a ↦ by linarith [hξ1 s a]
  set T_s : (NonTerm S₀ s_tm → A → ℝ) → (NonTerm S₀ s_tm → A → ℝ) :=
    fun W s a ↦ sspOptBellmanQ s_tm P r (fun u b ↦ ξ u b * W u b) s a / ξ s a
  have hcw : ContractingWith ⟨κ, hκIoo.1.le⟩ T_s :=
    contractingWith_scaledOpt s_tm P r hξ0 hκIoo.1.le hκIoo.2 (hcontr r)
  set WStar : NonTerm S₀ s_tm → A → ℝ := ContractingWith.fixedPoint T_s hcw
  refine ⟨fun s a ↦ ξ s a * WStar s a, fun {fA'} ↦ ?_⟩
  obtain rfl : fA = fA' := Subsingleton.elim _ _
  refine ⟨?_, fun Q₀ ↦ ?_⟩
  · ext s a
    have hs := congrArg (fun x ↦ ξ s a * x) (congrFun (congrFun hcw.fixedPoint_isFixedPt s) a)
    dsimp only [T_s, WStar] at hs ⊢; rwa [mul_div_cancel₀ _ (hξ0 s a).ne'] at hs
  · have hiter : ∀ k : ℕ, (sspOptBellmanQ s_tm P r)^[k] Q₀ =
        fun s a ↦ ξ s a * T_s^[k] (fun u b ↦ Q₀ u b / ξ u b) s a := fun k ↦ by
      induction k with
      | zero => exact (unscale_scale_eq hξ0 Q₀).symm
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        ext s a; dsimp only [T_s]; exact (mul_div_cancel₀ _ (hξ0 s a).ne').symm
    simp_rw [hiter]
    have htend := hcw.tendsto_iterate_fixedPoint (fun u b ↦ Q₀ u b / ξ u b)
    have hcont : Continuous (fun (W : NonTerm S₀ s_tm → A → ℝ) s a ↦ ξ s a * W s a) := by
      rw [continuous_pi_iff]; intro s; rw [continuous_pi_iff]; intro a
      exact continuous_const.mul ((continuous_apply a).comp (continuous_apply s))
    exact (hcont.tendsto _).comp htend

/-- Unique optimal SSP state-action value function `Q^*` satisfying `widetilde{H}(Q^*) = Q^*`. -/
def sspQStar (s_tm : S₀) [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (hAll : AllProper s_tm P) :
    NonTerm S₀ s_tm → A → ℝ :=
  (exists_sspQStar P r hAll).choose

/-- Definitional unfolding of `sspQStar`. -/
lemma sspQStar_def (s_tm : S₀) [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (hAll : AllProper s_tm P) :
    sspQStar s_tm P r hAll = (exists_sspQStar P r hAll).choose := (rfl)

/-- Optimality domination `Q^π ≤ Q^*` for every policy `π` under `IsSSP` and `AllProper`. -/
theorem sspQFunc_le_sspQStar {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) (π : NonTerm S₀ s_tm → PMF A) :
    sspQFunc s_tm P r π ≤ sspQStar s_tm P r hAll := by
  let _fA : Fintype A := Fintype.ofFinite A
  have h0 : sspQFunc s_tm P r π ≤ sspOptBellmanQ s_tm P r (sspQFunc s_tm P r π) :=
    (sspBellmanQ_sspQFunc hSSP (hAll π)).symm.trans_le (sspBellmanQ_le_sspOptBellmanQ s_tm P r π _)
  have hiter : ∀ k : ℕ, sspQFunc s_tm P r π ≤
      (sspOptBellmanQ s_tm P r)^[k] (sspQFunc s_tm P r π) := fun k ↦ by
    induction k with | zero => exact le_rfl | succ k ih =>
      exact Function.iterate_succ_apply' (sspOptBellmanQ s_tm P r) k _ ▸
        h0.trans (sspOptBellmanQ_mono s_tm P r ih)
  intro s a
  have ht := (((continuous_apply a).comp (continuous_apply s)).tendsto _).comp
    (sspQStar_def s_tm P r hAll ▸ ((exists_sspQStar P r hAll).choose_spec).2 (sspQFunc s_tm P r π))
  exact ge_of_tendsto ht (Filter.Eventually.of_forall fun k ↦ hiter k s a)

/-- Nonpositivity `Q^* ≤ 0` under `IsSSP` and `AllProper`. -/
theorem sspQStar_le_zero {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) : sspQStar s_tm P r hAll ≤ 0 := by
  let _fA : Fintype A := Fintype.ofFinite A
  have h0 : sspOptBellmanQ s_tm P r 0 ≤ 0 := fun s a ↦ by
    simp only [sspOptBellmanQ_apply, Pi.zero_apply, Finset.sup'_const, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact hSSP.reward_nonpos s.1 a
  have hiter : ∀ k : ℕ, (sspOptBellmanQ s_tm P r)^[k] 0 ≤ 0 := fun k ↦ by
    induction k with | zero => exact le_rfl | succ k ih =>
      exact Function.iterate_succ_apply' (sspOptBellmanQ s_tm P r) k 0 ▸
        (sspOptBellmanQ_mono s_tm P r ih).trans h0
  intro s a
  have ht := (((continuous_apply a).comp (continuous_apply s)).tendsto _).comp
    (sspQStar_def s_tm P r hAll ▸ ((exists_sspQStar P r hAll).choose_spec).2 0)
  exact le_of_tendsto ht (Filter.Eventually.of_forall fun k ↦ hiter k s a)
end OptimalValueFinite

section OptimalValue
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]

/-- Optimal SSP state value function `V^*(s) = max_a Q^*(s, a)`. -/
def sspVStar (s_tm : S₀) [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (hAll : AllProper s_tm P)
    (s : NonTerm S₀ s_tm) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (sspQStar s_tm P r hAll s)

/-- Definitional unfolding of `sspVStar`. -/
lemma sspVStar_def (s_tm : S₀) [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (hAll : AllProper s_tm P) :
    sspVStar s_tm P r hAll = fun s ↦ Finset.univ.sup' Finset.univ_nonempty
      (sspQStar s_tm P r hAll s) := (rfl)

/-- Evaluation formula for `sspVStar`. -/
lemma sspVStar_apply (s_tm : S₀) [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (hAll : AllProper s_tm P)
    (s : NonTerm S₀ s_tm) :
    sspVStar s_tm P r hAll s = Finset.univ.sup' Finset.univ_nonempty
      (sspQStar s_tm P r hAll s) := (rfl)

/-- Bellman optimality equation `widetilde{H}(Q^*) = Q^*`. -/
theorem sspOptBellmanQ_sspQStar {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)]
    [Nonempty A] (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (hAll : AllProper s_tm P) :
    sspOptBellmanQ s_tm P r (sspQStar s_tm P r hAll) = sspQStar s_tm P r hAll := by
  rw [sspQStar_def]; exact ((exists_sspQStar P r hAll).choose_spec).1

/-- Uniqueness of the fixed point `Q^*` of `widetilde{H}`. -/
theorem sspQStar_unique {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]
    (P : S₀ → A → PMF S₀) (r : S₀ → A → ℝ) (hAll : AllProper s_tm P)
    {Q : NonTerm S₀ s_tm → A → ℝ} (hQ : sspOptBellmanQ s_tm P r Q = Q) :
    Q = sspQStar s_tm P r hAll := by
  have hconst : (fun k : ℕ ↦ (sspOptBellmanQ s_tm P r)^[k] Q) = fun _ ↦ Q :=
    funext fun k ↦ Function.iterate_fixed hQ k
  have htend : Tendsto (fun k : ℕ ↦ (sspOptBellmanQ s_tm P r)^[k] Q) atTop
      (𝓝 (sspQStar s_tm P r hAll)) := by
    rw [sspQStar_def]; exact ((exists_sspQStar P r hAll).choose_spec).2 Q
  rw [hconst] at htend; exact tendsto_const_nhds_iff.mp htend

variable {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]

/-- Optimality domination `V^π ≤ V^*` for every policy `π` under `IsSSP` and `AllProper`. -/
theorem sspVFunc_le_sspVStar {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) (π : NonTerm S₀ s_tm → PMF A) :
    sspVFunc s_tm P r π ≤ sspVStar s_tm P r hAll := fun s ↦ by
  rw [sspVFunc_apply, sspVStar_apply]
  exact sum_pmf_mul_le (π s) fun a ↦ (sspQFunc_le_sspQStar hSSP hAll π s a).trans
    (Finset.le_sup' (sspQStar s_tm P r hAll s) (Finset.mem_univ a))

/-- Bellman optimality equation for `V^*` on `NonTerm S₀ s_tm`. -/
theorem sspVStar_bellman_eq {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hAll : AllProper s_tm P) (s : NonTerm S₀ s_tm) :
    sspVStar s_tm P r hAll s = Finset.univ.sup' Finset.univ_nonempty fun a ↦
      r s.1 a + ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * sspVStar s_tm P r hAll s' := by
  rw [sspVStar_apply]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun a ↦ ?_)
  have hfp := congrFun (congrFun (sspOptBellmanQ_sspQStar P r hAll) s) a
  rw [sspOptBellmanQ_apply] at hfp
  exact hfp.symm.trans (by rfl)

/-- Existence of a greedy optimal deterministic policy attaining `Q^*` and `V^*`. -/
theorem exists_optimal_det_policy {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) (hAll : AllProper s_tm P) :
    ∃ d : NonTerm S₀ s_tm → A,
      sspQFunc s_tm P r (fun s ↦ PMF.pure (d s)) = sspQStar s_tm P r hAll ∧
      sspVFunc s_tm P r (fun s ↦ PMF.pure (d s)) = sspVStar s_tm P r hAll := by
  classical
  let d : NonTerm S₀ s_tm → A := fun s ↦
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (sspQStar s_tm P r hAll s)).choose
  have hsup : ∀ u, sspQStar s_tm P r hAll u (d u) =
      Finset.univ.sup' Finset.univ_nonempty (sspQStar s_tm P r hAll u) := fun u ↦
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (sspQStar s_tm P r hAll u)).choose_spec.2.symm
  have hd : sspBellmanQ s_tm P r (fun s ↦ PMF.pure (d s)) (sspQStar s_tm P r hAll) =
      sspQStar s_tm P r hAll := by
    have hbell : sspBellmanQ s_tm P r (fun s ↦ PMF.pure (d s)) (sspQStar s_tm P r hAll) =
        sspOptBellmanQ s_tm P r (sspQStar s_tm P r hAll) := by
      ext s a; simp only [sspBellmanQ_apply, sspOptBellmanQ_apply]
      congr 1; refine Finset.sum_congr rfl fun s' _ ↦ congrArg _ ?_
      simp [PMF.pure_apply, apply_ite ENNReal.toReal, hsup s']
    exact hbell.trans (sspOptBellmanQ_sspQStar P r hAll)
  have hQ : sspQFunc s_tm P r (fun s ↦ PMF.pure (d s)) = sspQStar s_tm P r hAll :=
    (sspQFunc_unique hSSP (hAll _) hd).symm
  refine ⟨d, hQ, ?_⟩; ext s; rw [sspVFunc_apply, hQ, sspVStar_apply]
  simp [PMF.pure_apply, apply_ite ENNReal.toReal, hsup s]

/-- Weighted norm bound `‖Q^π‖_ξ ≤ (1 - κ)⁻¹` under `IsSSP` (`r ∈ [-1, 0]`). -/
theorem weightedNorm_sspQFunc_le {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    (hSSP : IsSSP s_tm P r) {π : NonTerm S₀ s_tm → PMF A} (hπ : IsProper s_tm P π)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ : ∀ s a, 1 < ξ s a) (hκ1 : κ < 1)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspBellmanQ s_tm P r π Q₁ - sspBellmanQ s_tm P r π Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂)) :
    weightedNorm ξ (sspQFunc s_tm P r π) ≤ (1 - κ)⁻¹ := by
  have hξ0 : ∀ s a, 0 < ξ s a := fun s a ↦ by linarith [hξ s a]
  set Qπ := sspQFunc s_tm P r π
  have h0 : weightedNorm ξ (sspBellmanQ s_tm P r π 0) ≤ 1 :=
    (weightedNorm_le_iff hξ0 _).mpr fun s a ↦ by
      simpa [sspBellmanQ_apply] using (hSSP.abs_reward_le_one s.1 a).trans (hξ s a).le
  have htri : weightedNorm ξ Qπ ≤
      weightedNorm ξ (sspBellmanQ s_tm P r π Qπ - sspBellmanQ s_tm P r π 0) +
        weightedNorm ξ (sspBellmanQ s_tm P r π 0) := by
    have hsp : Qπ = (sspBellmanQ s_tm P r π Qπ - sspBellmanQ s_tm P r π 0) +
        sspBellmanQ s_tm P r π 0 := by rw [sspBellmanQ_sspQFunc hSSP hπ]; ring
    conv_lhs => rw [hsp]
    exact weightedNorm_triangle hξ0 _ _
  have hc0 : weightedNorm ξ (sspBellmanQ s_tm P r π Qπ - sspBellmanQ s_tm P r π 0) ≤
      κ * weightedNorm ξ Qπ := by simpa [sub_zero] using hcontr Qπ 0
  rw [← one_div]; exact (le_div_iff₀ (sub_pos.mpr hκ1)).mpr (by linarith)
end OptimalValue

/-! ### 3. Norm Equivalence and Bound on the Smoothed Field -/

section NormEquivAndSmoothBound
variable {S₀ A : Type*} [Fintype S₀] [DecidableEq S₀] [Fintype A]
  {s_tm : S₀} [Nonempty (NonTerm S₀ s_tm)] [Nonempty A]

/-- Norm equivalence lower bound `(1 - κ) * ‖Q‖ ≤ weightedNorm ξ Q`. -/
theorem one_sub_mul_norm_le_weightedNorm {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ}
    (hξ0 : ∀ s a, 0 < ξ s a) (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ)
    (Q : NonTerm S₀ s_tm → A → ℝ) : (1 - κ) * ‖Q‖ ≤ weightedNorm ξ Q := by
  have hpt : ∀ s a, (1 - κ) * |Q s a| ≤ weightedNorm ξ Q := fun s a ↦ by
    have hs := hκ s a; rw [sub_div, div_self (hξ0 s a).ne', one_div] at hs
    calc (1 - κ) * |Q s a| ≤ (ξ s a)⁻¹ * |Q s a| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |Q s a| / ξ s a := by rw [div_eq_inv_mul]
      _ ≤ weightedNorm ξ Q := abs_div_le_weightedNorm ξ Q s a
  rcases le_or_gt (1 - κ) 0 with hk | hk
  · exact (mul_nonpos_of_nonpos_of_nonneg hk (norm_nonneg Q)).trans (weightedNorm_nonneg hξ0 Q)
  · exact (le_inv_mul_iff₀ hk).mp <|
      (pi_norm_q_le_iff (mul_nonneg (inv_nonneg.mpr hk.le) (weightedNorm_nonneg hξ0 Q)) Q).mpr
        fun s a ↦ (le_inv_mul_iff₀ hk).mpr (hpt s a)

/-- Norm equivalence upper bound `weightedNorm ξ Q ≤ ‖Q‖` whenever `ξ ≥ 1`. -/
theorem weightedNorm_le_norm {ξ : NonTerm S₀ s_tm → A → ℝ} (hξ1 : ∀ s a, 1 ≤ ξ s a)
    (Q : NonTerm S₀ s_tm → A → ℝ) : weightedNorm ξ Q ≤ ‖Q‖ :=
  (weightedNorm_le_iff (fun s a ↦ by linarith [hξ1 s a]) Q).mpr fun s a ↦
    (abs_q_le_pi_norm Q s a).trans (le_mul_of_one_le_right (norm_nonneg Q) (hξ1 s a))

/-- Combined norm equivalence `(1 - κ) * ‖Q‖ ≤ weightedNorm ξ Q ∧ weightedNorm ξ Q ≤ ‖Q‖`. -/
theorem weightedNorm_equiv {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ}
    (hξ1 : ∀ s a, 1 < ξ s a) (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ)
    (Q : NonTerm S₀ s_tm → A → ℝ) :
    (1 - κ) * ‖Q‖ ≤ weightedNorm ξ Q ∧ weightedNorm ξ Q ≤ ‖Q‖ :=
  ⟨one_sub_mul_norm_le_weightedNorm (fun s a ↦ by linarith [hξ1 s a]) hκ Q,
    weightedNorm_le_norm (fun s a ↦ (hξ1 s a).le) Q⟩

/-- State-norm equivalence lower bound `(1 - κ) * ‖v‖ ≤ weightedStateNorm ξ_tilde v`. -/
theorem one_sub_mul_norm_le_weightedStateNorm {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ}
    (hξ0 : ∀ s a, 0 < ξ s a) (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ) (v : NonTerm S₀ s_tm → ℝ) :
    (1 - κ) * ‖v‖ ≤
      weightedStateNorm (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (ξ s)) v := by
  set ξ_t : NonTerm S₀ s_tm → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty (ξ s)
  have hpt : ∀ s, (1 - κ) * |v s| ≤ weightedStateNorm ξ_t v := fun s ↦ by
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (ξ s)
    have hs := hκ s a₀; rw [← ha₀] at hs
    have hpos : 0 < ξ_t s := by dsimp only [ξ_t]; rw [ha₀]; exact hξ0 s a₀
    rw [sub_div, div_self hpos.ne', one_div] at hs
    calc (1 - κ) * |v s| ≤ (ξ_t s)⁻¹ * |v s| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |v s| / ξ_t s := by rw [div_eq_inv_mul]
      _ ≤ weightedStateNorm ξ_t v := Finset.le_sup' (fun u ↦ |v u| / ξ_t u) (Finset.mem_univ s)
  have hw0 : 0 ≤ weightedStateNorm ξ_t v := by
    obtain ⟨s₀⟩ := ‹Nonempty (NonTerm S₀ s_tm)›; obtain ⟨a₀⟩ := ‹Nonempty A›
    have hpos : 0 < ξ_t s₀ := (hξ0 s₀ a₀).trans_le (Finset.le_sup' (ξ s₀) (Finset.mem_univ a₀))
    exact (div_nonneg (abs_nonneg _) hpos.le).trans
      (Finset.le_sup' (fun u ↦ |v u| / ξ_t u) (Finset.mem_univ s₀))
  rcases le_or_gt (1 - κ) 0 with hk | hk
  · exact (mul_nonpos_of_nonpos_of_nonneg hk (norm_nonneg v)).trans hw0
  · exact (le_inv_mul_iff₀ hk).mp <|
      (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hk.le) hw0)).mpr fun s ↦ by
        simpa only [Real.norm_eq_abs] using (le_inv_mul_iff₀ hk).mpr (hpt s)

/-- State-norm equivalence upper bound `weightedStateNorm ξ_tilde v ≤ ‖v‖` when `ξ ≥ 1`. -/
theorem weightedStateNorm_le_norm {ξ : NonTerm S₀ s_tm → A → ℝ} (hξ1 : ∀ s a, 1 ≤ ξ s a)
    (v : NonTerm S₀ s_tm → ℝ) :
    weightedStateNorm (fun s ↦ Finset.univ.sup' Finset.univ_nonempty (ξ s)) v ≤ ‖v‖ := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h1 : 1 ≤ Finset.univ.sup' Finset.univ_nonempty (ξ s) :=
    (hξ1 s a₀).trans (Finset.le_sup' (ξ s) (Finset.mem_univ a₀))
  rw [div_le_iff₀ (by linarith)]
  exact (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v s : |v s| ≤ ‖v‖).trans
    (le_mul_of_one_le_right (norm_nonneg v) h1)

/-- Total non-terminal transition probability bound
`∑_{s' ∈ S} P(s' | s, a) ≤ min 1 (κ / (1 - κ))`. -/
theorem sum_nonTerm_prob_le_min_contraction {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ}
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ1 : ∀ s a, 1 < ξ s a) (hκ1 : κ < 1)
    (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂))
    (s : NonTerm S₀ s_tm) (a : A) :
    ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal ≤ min 1 (κ / (1 - κ)) := by
  refine le_min (sum_nonTerm_prob_le_one s_tm P s.1 a) ?_
  have hξ0 : ∀ u b, 0 < ξ u b := fun u b ↦ by linarith [hξ1 u b]
  let Q₁ : NonTerm S₀ s_tm → A → ℝ := fun _ _ ↦ 1
  have hQ₁ : weightedNorm ξ (Q₁ - 0) ≤ 1 := by
    rw [sub_zero]
    exact (weightedNorm_le_norm (fun u b ↦ (hξ1 u b).le) Q₁).trans
      ((pi_norm_q_le_iff zero_le_one Q₁).mpr fun _ _ ↦ by norm_num [Q₁])
  have h1 := abs_le_weightedNorm_mul hξ0
    (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r 0) s a
  rw [show (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r 0) s a =
      ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal by simp [sspOptBellmanQ_apply, Q₁],
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)] at h1
  have hκ0 : 0 ≤ κ := by
    have := div_pos (sub_pos.mpr (hξ1 s a)) (hξ0 s a); linarith [hκ s a]
  have hξbd : ξ s a ≤ (1 - κ)⁻¹ := by
    have hs := hκ s a; rw [div_le_iff₀ (hξ0 s a)] at hs
    rw [← one_div]; exact (le_div_iff₀ (sub_pos.mpr hκ1)).mpr (by linarith)
  calc ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal
      ≤ weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r 0) * ξ s a := h1
    _ ≤ (κ * weightedNorm ξ (Q₁ - 0)) * ξ s a :=
        mul_le_mul_of_nonneg_right (hcontr Q₁ 0) (hξ0 s a).le
    _ ≤ (κ * 1) * (1 - κ)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQ₁ hκ0) hξbd (hξ0 s a).le
          (mul_nonneg hκ0 zero_le_one)
    _ = κ / (1 - κ) := by rw [mul_one, div_eq_mul_inv]

/-- Uniform upper bound on the smoothed field `g(π)(s, a) ≤ min 1 (κ / (1 - κ)) * ν_max`. -/
theorem sspSmoothField_le {P : S₀ → A → PMF S₀} {r : S₀ → A → ℝ} {ν : PMF A → ℝ}
    {ν_max : ℝ} (hν : ∀ μ : PMF A, 0 ≤ ν μ ∧ ν μ ≤ ν_max)
    {ξ : NonTerm S₀ s_tm → A → ℝ} {κ : ℝ} (hξ1 : ∀ s a, 1 < ξ s a) (hκ1 : κ < 1)
    (hκ : ∀ s a, (ξ s a - 1) / ξ s a ≤ κ)
    (hcontr : ∀ Q₁ Q₂ : NonTerm S₀ s_tm → A → ℝ,
      weightedNorm ξ (sspOptBellmanQ s_tm P r Q₁ - sspOptBellmanQ s_tm P r Q₂) ≤
        κ * weightedNorm ξ (Q₁ - Q₂))
    (π : NonTerm S₀ s_tm → PMF A) (s : NonTerm S₀ s_tm) (a : A) :
    sspSmoothField s_tm P ν π s a ≤ min 1 (κ / (1 - κ)) * ν_max := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hνmax0 : 0 ≤ ν_max := (hν (PMF.pure a₀)).1.trans (hν (PMF.pure a₀)).2
  calc sspSmoothField s_tm P ν π s a
      ≤ ∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal * ν_max :=
        Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hν (π s')).2 ENNReal.toReal_nonneg
    _ = (∑ s' : NonTerm S₀ s_tm, (P s.1 a s'.1).toReal) * ν_max := (Finset.sum_mul _ _ _).symm
    _ ≤ min 1 (κ / (1 - κ)) * ν_max :=
        mul_le_mul_of_nonneg_right (sum_nonTerm_prob_le_min_contraction hξ1 hκ1 hκ hcontr s a)
          hνmax0
end NormEquivAndSmoothBound

end Papers.arxiv_2605_10671

end

end
