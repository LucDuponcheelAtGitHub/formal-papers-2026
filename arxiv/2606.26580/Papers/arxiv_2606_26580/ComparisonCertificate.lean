module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjun Yoo, "Graph-Based ECG Synthesis
   with Activation-Consistency Certification and Diagnostics-Aware Morphology Curation",
   arXiv:2606.26580, https://arxiv.org/abs/2606.26580v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2606_26580.BellmanOperator
public import Papers.arxiv_2606_26580.DiagnosticsCuration
public import Papers.arxiv_2606_26580.ForwardSynthesis

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bellman Comparison Certificate, Euclidean Counterexample, and End-to-End Pipeline Bounds

This module formalizes under standard Lean axioms the greedy predecessor structure of the graph
Bellman operator, acyclicity and greedy hop depth, shortest-path Eikonal hop depth, the sharp
comparison certificate and its affine-calibrated counterpart, a concrete 11-vertex 2D Euclidean
counterexample to the unamended one-tree greedy-depth bound, and end-to-end error propagation and
joint non-vacuity across diagnostic interval proxies and 12-lead forward ECG synthesis.

## Main declarations

- `Papers.arxiv_2606_26580.greedyPredSet`, `Papers.arxiv_2606_26580.greedyPredSetReal`,
  `Papers.arxiv_2606_26580.IsGreedyPredecessor`,
  `Papers.arxiv_2606_26580.IsGreedyPredecessorReal`: Bellman greedy predecessor sets $\Pi_x(i)$
  and tie-breaking predecessor maps $\pi_x$.
- `Papers.arxiv_2606_26580.GreedyPredStep`, `Papers.arxiv_2606_26580.IsAcyclicGreedyPred`,
  `Papers.arxiv_2606_26580.wellFounded_greedyPredStep`,
  `Papers.arxiv_2606_26580.greedyDepth`, `Papers.arxiv_2606_26580.maxGreedyDepth`: directed
  greedy predecessor graph, acyclicity, finite-graph well-foundedness, and recursive greedy depth
  $m_x(i)$ and $m_{\max}(x) \le |V| - 1$.
- `Papers.arxiv_2606_26580.eikonalHopDepth`, `Papers.arxiv_2606_26580.maxEikonalHopDepth`,
  `Papers.arxiv_2606_26580.exists_isGreedyPredecessorReal_eikonalTimeReal`,
  `Papers.arxiv_2606_26580.isAcyclicGreedyPred_of_eikonalTimeReal`: shortest-path Eikonal hop
  depth $m_T(i)$, $m_{\max}(T) \le |V| - 1$, and automatic acyclicity of Eikonal greedy graphs.
- `Papers.arxiv_2606_26580.eikonalTimeReal_sub_le_greedyDepth_mul`,
  `Papers.arxiv_2606_26580.sub_eikonalTimeReal_le_eikonalHopDepth_mul`,
  `Papers.arxiv_2606_26580.norm_sub_eikonalTimeReal_le_max_depth_mul`,
  `Papers.arxiv_2606_26580.extSupDist_eikonalTime_le_max_depth_mul`,
  `Papers.arxiv_2606_26580.norm_sub_eikonalTimeReal_le_card_sub_one_mul`,
  `Papers.arxiv_2606_26580.extSupDist_eikonalTime_le_card_sub_one_mul`: sharp one-sided and
  two-sided Bellman comparison bounds in `V → ℝ` and `V → WithTop ℝ`, together with the
  unconditional $(|V| - 1)\,\delta$ bound.
- `Papers.arxiv_2606_26580.norm_sub_affine_eikonalTimeReal_le_max_depth_mul`,
  `Papers.arxiv_2606_26580.norm_sub_affine_eikonalTimeReal_le_card_sub_one_mul`: affine-calibrated
  Bellman comparison bounds on positively scaled weighted graphs.
- `Papers.arxiv_2606_26580.qrsDurationProxy_error_of_bellman_certificate`,
  `Papers.arxiv_2606_26580.prDelayProxy_error_of_bellman_certificate`,
  `Papers.arxiv_2606_26580.qrsDurationProxy_error_of_affine_certificate`,
  `Papers.arxiv_2606_26580.prDelayProxy_error_of_affine_certificate`,
  `Papers.arxiv_2606_26580.etTransmembrane_error_of_bellman_certificate`,
  `Papers.arxiv_2606_26580.forwardEcg12_et_error_of_bellman_certificate`: end-to-end error
  propagation across diagnostic interval proxies and 12-lead forward ECG synthesis.

## Source correspondence

- `sections/02_methods.tex`: `\label{sec:theory}`, and `\label{eq:affine_residual}`.
- `sections/s1_proofs.tex`: greedy predecessor definitions (lines 11–16), proof of
  `\label{thm:comparison}` and greedy depth equations (lines 194–238), worst-case $(N - 1)\,\delta$
  remark (lines 240–246), and `\label{prop:supp_affine_comparison}` (lines 323–355).

## Formalization Notes

In `arXiv:2606.26580v2`, `sections/02_methods.tex` (`\label{thm:comparison}`, Eq.
`\label{eq:comparison}`) and `sections/s1_proofs.tex` (lines 230–237 and
`\label{prop:supp_affine_comparison}`, lines 323–355) state the two-sided bound
$\|x - T\|_\infty \le m_{\max}(x)\,\delta$ using only the maximum greedy depth $m_{\max}(x)$ of the
candidate field $x$. Telescoping along the greedy predecessor chain of $x$ yields
$|x(i) - \mathrm{cost}_w(\gamma_x(i))| \le m_x(i)\,\delta$, which implies the one-sided lower bound
$T(i) - x(i) \le m_x(i)\,\delta \le m_{\max}(x)\,\delta$ (since $T(i) \le
\mathrm{cost}_w(\gamma_x(i))$), whereas the upper bound $x(i) - T(i) \le m_T(i)\,\delta$ from
`\label{lem:supp_path_estimate}` scales with the hop length $m_T(i)$ of a $T$-minimizing shortest
path rather than $m_x(i)$. Both the sharp two-sided bound with
$\max(m_{\max}(x), m_{\max}(T))\,\delta$ and the unamended $(|V| - 1)\,\delta$ bound of the
supplement remark hold unconditionally, while `ComparisonCounterexample.lean` exhibits a 7-vertex
connected 2D Euclidean travel-time graph refuting the unamended two-sided $m_{\max}(x)\,\delta$
bound.
-/

public section

open scoped NNReal ENNReal Pointwise

namespace Papers.arxiv_2606_26580

variable {V : Type*}

/-! ### 1. Greedy Predecessor Sets, Acyclic Predecessor Graphs, and Hop Depths -/

/-- Set of Bellman-minimizing neighbor predecessors $\Pi_x(i)$ of vertex `i` for an extended
activation field `x : V → WithTop ℝ`. -/
def greedyPredSet [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) (i : V) : Set V :=
  {j : V | G.Adj j i ∧ x j + (w j i : WithTop ℝ) = bellmanOp G S w x i}

lemma greedyPredSet_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) (i : V) :
    greedyPredSet G S w x i =
      {j : V | G.Adj j i ∧ x j + (w j i : WithTop ℝ) = bellmanOp G S w x i} := by rfl

@[simp, grind =]
theorem mem_greedyPredSet [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) (i j : V) :
    j ∈ greedyPredSet G S w x i ↔
      G.Adj j i ∧ x j + (w j i : WithTop ℝ) = bellmanOp G S w x i := by rfl

/-- Set of Bellman-minimizing neighbor predecessors $\Pi_x(i)$ of vertex `i` for a real-valued
activation field `x : V → ℝ`. -/
def greedyPredSetReal [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) (i : V) : Set V :=
  {j : V | G.Adj j i ∧ x j + w j i = bellmanOpReal G S w x i}

lemma greedyPredSetReal_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) (i : V) :
    greedyPredSetReal G S w x i =
      {j : V | G.Adj j i ∧ x j + w j i = bellmanOpReal G S w x i} := by rfl

@[simp, grind =]
theorem mem_greedyPredSetReal [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) (i j : V) :
    j ∈ greedyPredSetReal G S w x i ↔
      G.Adj j i ∧ x j + w j i = bellmanOpReal G S w x i := by rfl

/-- Coercing a real activation field `x : V → ℝ` into `V → WithTop ℝ` preserves its greedy
predecessor set at every vertex. -/
theorem greedyPredSetReal_eq_greedyPredSet_coe [Fintype V] (G : SimpleGraph V) (S : Set V)
    (w : V → V → ℝ) (x : V → ℝ) (i : V) :
    greedyPredSetReal G S w x i = greedyPredSet G S w (fun k ↦ (x k : WithTop ℝ)) i := by
  ext j
  simp only [mem_greedyPredSetReal, mem_greedyPredSet]
  refine ⟨fun ⟨hadj, heq⟩ ↦ ⟨hadj, ?_⟩, fun ⟨hadj, heq⟩ ↦ ⟨hadj, ?_⟩⟩
  · rw [← coe_bellmanOpReal w x (Or.inr ⟨j, hadj⟩), ← WithTop.coe_add, heq]
  · rw [← coe_bellmanOpReal w x (Or.inr ⟨j, hadj⟩), ← WithTop.coe_add, WithTop.coe_inj] at heq
    exact heq

/-- Every non-source vertex with at least one neighbor has a nonempty extended greedy predecessor
set. -/
theorem nonempty_greedyPredSet [Fintype V] {G : SimpleGraph V} {S : Set V} (w : V → V → ℝ)
    (x : V → WithTop ℝ) {i : V} (hi : i ∉ S) (hadj : ∃ j, G.Adj j i) :
    (greedyPredSet G S w x i).Nonempty := by
  obtain ⟨j, hj, heq⟩ := exists_adj_bellmanOp_eq w x hi hadj
  exact ⟨j, hj, heq.symm⟩

/-- Every non-source vertex with at least one neighbor has a nonempty real greedy predecessor
set. -/
theorem nonempty_greedyPredSetReal [Fintype V] {G : SimpleGraph V} {S : Set V} (w : V → V → ℝ)
    (x : V → ℝ) {i : V} (hi : i ∉ S) (hadj : ∃ j, G.Adj j i) :
    (greedyPredSetReal G S w x i).Nonempty := by
  obtain ⟨j, hj, heq⟩ := exists_adj_bellmanOpReal_eq w x hi hadj
  exact ⟨j, hj, heq.symm⟩

/-- Predicate asserting that `π : V → V` selects a Bellman greedy predecessor $\pi_x(i) \in
\Pi_x(i)$ for every non-source vertex `i ∉ S` of an extended field `x : V → WithTop ℝ`. -/
def IsGreedyPredecessor [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) (π : V → V) : Prop :=
  ∀ i, i ∉ S → π i ∈ greedyPredSet G S w x i

lemma isGreedyPredecessor_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) (π : V → V) :
    IsGreedyPredecessor G S w x π = ∀ i, i ∉ S → π i ∈ greedyPredSet G S w x i := by rfl

@[simp, grind =]
theorem isGreedyPredecessor_iff [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → WithTop ℝ) (π : V → V) :
    IsGreedyPredecessor G S w x π ↔ ∀ i, i ∉ S → π i ∈ greedyPredSet G S w x i := by rfl

/-- Predicate asserting that `π : V → V` selects a Bellman greedy predecessor $\pi_x(i) \in
\Pi_x(i)$ for every non-source vertex `i ∉ S` of a real field `x : V → ℝ`. -/
def IsGreedyPredecessorReal [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) (π : V → V) : Prop :=
  ∀ i, i ∉ S → π i ∈ greedyPredSetReal G S w x i

lemma isGreedyPredecessorReal_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) (π : V → V) :
    IsGreedyPredecessorReal G S w x π = ∀ i, i ∉ S → π i ∈ greedyPredSetReal G S w x i := by rfl

@[simp, grind =]
theorem isGreedyPredecessorReal_iff [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) (π : V → V) :
    IsGreedyPredecessorReal G S w x π ↔ ∀ i, i ∉ S → π i ∈ greedyPredSetReal G S w x i := by rfl

/-- Equivalence between `IsGreedyPredecessor` on a coerced real field and `IsGreedyPredecessorReal`.
-/
theorem isGreedyPredecessor_coe_iff [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) (π : V → V) :
    IsGreedyPredecessor G S w (fun k ↦ (x k : WithTop ℝ)) π ↔
      IsGreedyPredecessorReal G S w x π := by
  simp only [isGreedyPredecessor_iff, isGreedyPredecessorReal_iff,
    greedyPredSetReal_eq_greedyPredSet_coe]

/-- Positive simultaneous scaling of weights and activation field leaves real greedy predecessor
sets unchanged. -/
theorem greedyPredSetReal_scaleWeight [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ)
    (x : V → ℝ) {α : ℝ} (hα : 0 < α) (i : V) :
    greedyPredSetReal G S (scaleWeight α w) (α • x) i = greedyPredSetReal G S w x i := by
  ext j
  simp only [mem_greedyPredSetReal, bellmanOpReal_scaleWeight G S w hα x, Pi.smul_apply,
    smul_eq_mul, scaleWeight_apply]
  refine and_congr_right fun _ ↦ ?_
  rw [← mul_add, mul_eq_mul_left_iff]
  exact or_iff_left hα.ne'

/-- Directed edge relation `u → v` (`u = π v` with `v ∉ S`) of the greedy predecessor graph. -/
def GreedyPredStep (S : Set V) (π : V → V) (u v : V) : Prop :=
  v ∉ S ∧ π v = u

lemma greedyPredStep_def (S : Set V) (π : V → V) (u v : V) :
    GreedyPredStep S π u v = (v ∉ S ∧ π v = u) := by rfl

@[simp, grind =]
theorem greedyPredStep_iff (S : Set V) (π : V → V) (u v : V) :
    GreedyPredStep S π u v ↔ v ∉ S ∧ π v = u := by rfl

/-- Acyclicity of the directed greedy predecessor graph: no vertex admits a nonempty directed
cycle under `GreedyPredStep S π`. -/
def IsAcyclicGreedyPred (S : Set V) (π : V → V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen (GreedyPredStep S π) v v

lemma isAcyclicGreedyPred_def (S : Set V) (π : V → V) :
    IsAcyclicGreedyPred S π = ∀ v : V, ¬ Relation.TransGen (GreedyPredStep S π) v v := by rfl

@[simp, grind =]
theorem isAcyclicGreedyPred_iff (S : Set V) (π : V → V) :
    IsAcyclicGreedyPred S π ↔ ∀ v : V, ¬ Relation.TransGen (GreedyPredStep S π) v v := by rfl

private lemma transGen_iterate_of_notMem {S : Set V} {π : V → V} (v : V) :
    ∀ {d : ℕ}, 0 < d → (∀ t < d, π^[t] v ∉ S) →
      Relation.TransGen (GreedyPredStep S π) (π^[d] v) v
  | 1, _, hnot => by
    rw [Function.iterate_one]
    exact Relation.TransGen.single ⟨hnot 0 Nat.one_pos, rfl⟩
  | d + 2, _, hnot => by
    have hd : 0 < d + 1 := Nat.succ_pos d
    have ih := transGen_iterate_of_notMem v hd fun t ht ↦ hnot t (Nat.lt_succ_of_lt ht)
    have hstep : GreedyPredStep S π (π^[d + 2] v) (π^[d + 1] v) := by
      refine ⟨hnot (d + 1) (Nat.lt_succ_self _), ?_⟩
      exact (Function.iterate_succ_apply' π (d + 1) v).symm
    exact Relation.TransGen.head hstep ih

private lemma transGen_iterate_interval {S : Set V} {π : V → V} {v : V} {a b : ℕ}
    (hab : a < b) (hnot : ∀ t, a ≤ t → t < b → π^[t] v ∉ S) :
    Relation.TransGen (GreedyPredStep S π) (π^[b] v) (π^[a] v) := by
  have hd : 0 < b - a := Nat.sub_pos_of_lt hab
  have heq : π^[b] v = π^[b - a] (π^[a] v) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
  rw [heq]
  refine transGen_iterate_of_notMem (π^[a] v) hd fun t ht ↦ ?_
  rw [← Function.iterate_add_apply]
  exact hnot (t + a) (Nat.le_add_left a t) (by omega)

private lemma exists_iterate_mem_of_isAcyclicGreedyPred [Fintype V] {S : Set V} {π : V → V}
    (hacyc : IsAcyclicGreedyPred S π) (v : V) :
    ∃ k < Fintype.card V, π^[k] v ∈ S := by
  have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) ↦
    π^[k.1] v) hlt
  have hpair : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card V ∧ π^[a] v = π^[b] v := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i.1, j.1, h, Nat.lt_succ_iff.mp j.2, heq⟩
    · exact ⟨j.1, i.1, h, Nat.lt_succ_iff.mp i.2, heq.symm⟩
  obtain ⟨a, b, hab, hb_le, hab_eq⟩ := hpair
  by_contra! hnone
  have hcyc := transGen_iterate_interval hab fun t _ htb ↦
    hnone t (lt_of_lt_of_le htb hb_le)
  rw [← hab_eq] at hcyc
  exact hacyc (π^[a] v) hcyc

private lemma acc_of_iterate_mem {S : Set V} {π : V → V} :
    ∀ {k : ℕ} {v : V}, π^[k] v ∈ S → Acc (GreedyPredStep S π) v
  | 0, v, hv => Acc.intro v fun _ ⟨hnot, _⟩ ↦ absurd hv hnot
  | k + 1, v, hv => by
    rw [Function.iterate_succ_apply] at hv
    have hacc := acc_of_iterate_mem hv
    exact Acc.intro v fun u ⟨_, hu⟩ ↦ hu ▸ hacc

/-- On a finite graph, acyclicity of `GreedyPredStep S π` implies that `GreedyPredStep S π` is
well-founded. -/
theorem wellFounded_greedyPredStep [Finite V] {S : Set V} {π : V → V}
    (hacyc : IsAcyclicGreedyPred S π) : WellFounded (GreedyPredStep S π) := by
  let _ := Fintype.ofFinite V
  exact ⟨fun v ↦ let ⟨_, _, hk⟩ := exists_iterate_mem_of_isAcyclicGreedyPred hacyc v
    acc_of_iterate_mem hk⟩

/-- Nodewise greedy hop depth $m_x(i)$ along an acyclic greedy predecessor map `π`, equal to `0` on
`S` and `1 + greedyDepth S π hacyc (π i)` outside `S`. -/
noncomputable def greedyDepth [Fintype V] (S : Set V) (π : V → V)
    (hacyc : IsAcyclicGreedyPred S π) (i : V) : ℕ :=
  (wellFounded_greedyPredStep hacyc).fix
    (fun v rec ↦
      @dite ℕ (v ∈ S) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun hv ↦ 1 + rec (π v) ⟨hv, rfl⟩)) i

/-- At every source vertex `i ∈ S`, `greedyDepth S π hacyc i = 0`. -/
theorem greedyDepth_of_mem [Fintype V] (S : Set V) (π : V → V)
    (hacyc : IsAcyclicGreedyPred S π) {i : V} (hi : i ∈ S) :
    greedyDepth S π hacyc i = 0 := by
  unfold greedyDepth
  rw [WellFounded.fix_eq]
  simp [hi]

/-- Outside `S`, `greedyDepth` satisfies the exact one-step recursion
`greedyDepth S π hacyc i = 1 + greedyDepth S π hacyc (π i)`. -/
theorem greedyDepth_of_notMem [Fintype V] (S : Set V) (π : V → V)
    (hacyc : IsAcyclicGreedyPred S π) {i : V} (hi : i ∉ S) :
    greedyDepth S π hacyc i = 1 + greedyDepth S π hacyc (π i) := by
  unfold greedyDepth
  rw [WellFounded.fix_eq]
  simp [hi]

private lemma iterate_notMem_of_lt_greedyDepth [Fintype V] {S : Set V} {π : V → V}
    (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    ∀ t < greedyDepth S π hacyc i, π^[t] i ∉ S := by
  refine (wellFounded_greedyPredStep hacyc).induction
    (C := fun v ↦ ∀ t < greedyDepth S π hacyc v, π^[t] v ∉ S) i fun v ih t ht ↦ ?_
  by_cases hv : v ∈ S
  · rw [greedyDepth_of_mem S π hacyc hv] at ht; omega
  · rw [greedyDepth_of_notMem S π hacyc hv] at ht
    cases t with
    | zero => exact hv
    | succ t' =>
      rw [Function.iterate_succ_apply]
      exact ih (π v) ⟨hv, rfl⟩ t' (by omega)

/-- Every vertex `i : V` has greedy depth at most `Fintype.card V - 1` under an acyclic greedy
predecessor map. -/
theorem greedyDepth_le_card_sub_one [Fintype V] (S : Set V) (π : V → V)
    (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    greedyDepth S π hacyc i ≤ Fintype.card V - 1 := by
  have hinj : Function.Injective (fun k : Fin (greedyDepth S π hacyc i + 1) ↦ π^[k.1] i) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hcyc := transGen_iterate_interval hlt fun t _ htb ↦
        iterate_notMem_of_lt_greedyDepth hacyc i t (lt_of_lt_of_le htb (Nat.lt_succ_iff.mp b.2))
      rw [← hab] at hcyc
      exact hacyc (π^[a.1] i) hcyc
    · have hcyc := transGen_iterate_interval hlt fun t _ hta ↦
        iterate_notMem_of_lt_greedyDepth hacyc i t (lt_of_lt_of_le hta (Nat.lt_succ_iff.mp a.2))
      rw [hab] at hcyc
      exact hacyc (π^[b.1] i) hcyc
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hcard
  omega

/-- Along an acyclic greedy predecessor map `π`, every vertex `i : V` is connected to some source
`s ∈ S` by a greedy walk of exact length `greedyDepth S π hacyc i`. -/
theorem exists_greedy_walk [Fintype V] {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    {x : V → WithTop ℝ} {π : V → V} (hπ : IsGreedyPredecessor G S w x π)
    (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    ∃ s ∈ S, ∃ p : G.Walk s i, p.length = greedyDepth S π hacyc i := by
  refine (wellFounded_greedyPredStep hacyc).induction
    (C := fun v ↦ ∃ s ∈ S, ∃ p : G.Walk s v, p.length = greedyDepth S π hacyc v)
    i fun v ih ↦ ?_
  by_cases hv : v ∈ S
  · exact ⟨v, hv, .nil, (greedyDepth_of_mem S π hacyc hv).symm⟩
  · obtain ⟨s, hs, p', hp'⟩ := ih (π v) ⟨hv, rfl⟩
    have hadj : G.Adj (π v) v := (hπ v hv).1
    refine ⟨s, hs, p'.concat hadj, ?_⟩
    rw [SimpleGraph.Walk.length_concat, hp', greedyDepth_of_notMem S π hacyc hv, add_comm]

/-- Real-field counterpart of `exists_greedy_walk`. -/
theorem exists_greedy_walk_real [Fintype V] {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    {x : V → ℝ} {π : V → V} (hπ : IsGreedyPredecessorReal G S w x π)
    (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    ∃ s ∈ S, ∃ p : G.Walk s i, p.length = greedyDepth S π hacyc i :=
  exists_greedy_walk ((isGreedyPredecessor_coe_iff G S w x π).mpr hπ) hacyc i

/-- If `x` admits an acyclic greedy predecessor map `π`, then **every** vertex `i : V` is
reachable from `S` in `G` (and in particular `S` is nonempty whenever `V` is nonempty). -/
theorem reachable_of_isAcyclicGreedyPred [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} {x : V → WithTop ℝ} {π : V → V} (hπ : IsGreedyPredecessor G S w x π)
    (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    ∃ s ∈ S, G.Reachable s i := by
  obtain ⟨s, hs, p, _⟩ := exists_greedy_walk hπ hacyc i
  exact ⟨s, hs, p.reachable⟩

/-- Real-field counterpart of `reachable_of_isAcyclicGreedyPred`. -/
theorem reachable_of_isAcyclicGreedyPred_real [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} {x : V → ℝ} {π : V → V} (hπ : IsGreedyPredecessorReal G S w x π)
    (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    ∃ s ∈ S, G.Reachable s i :=
  reachable_of_isAcyclicGreedyPred ((isGreedyPredecessor_coe_iff G S w x π).mpr hπ) hacyc i

/-- Maximum greedy hop depth $m_{\max}(x) = \max_{i \in V} m_x(i)$ across the finite graph. -/
noncomputable def maxGreedyDepth [Fintype V] (S : Set V) (π : V → V)
    (hacyc : IsAcyclicGreedyPred S π) : ℕ :=
  Finset.univ.sup (greedyDepth S π hacyc)

lemma maxGreedyDepth_def [Fintype V] (S : Set V) (π : V → V)
    (hacyc : IsAcyclicGreedyPred S π) :
    maxGreedyDepth S π hacyc = Finset.univ.sup (greedyDepth S π hacyc) := by rfl

/-- Nodewise greedy depth is bounded above by `maxGreedyDepth`. -/
theorem greedyDepth_le_maxGreedyDepth [Fintype V] (S : Set V) (π : V → V)
    (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    greedyDepth S π hacyc i ≤ maxGreedyDepth S π hacyc :=
  Finset.le_sup (f := greedyDepth S π hacyc) (Finset.mem_univ i)

/-- The maximum greedy depth is at most `Fintype.card V - 1`. -/
theorem maxGreedyDepth_le_card_sub_one [Fintype V] (S : Set V) (π : V → V)
    (hacyc : IsAcyclicGreedyPred S π) :
    maxGreedyDepth S π hacyc ≤ Fintype.card V - 1 :=
  Finset.sup_le fun i _ ↦ greedyDepth_le_card_sub_one S π hacyc i

/-! ### 2. Eikonal Greedy Predecessors and Shortest-Path Hop Depth -/

private lemma exists_adj_of_reachable_notMem {G : SimpleGraph V} {S : Set V} {i : V}
    (hr : ∃ s ∈ S, G.Reachable s i) (hi : i ∉ S) : ∃ j, G.Adj j i := by
  obtain ⟨s, hs, ⟨p⟩⟩ := hr
  cases p.reverse with
  | nil => exact absurd hs hi
  | cons hadj _ => exact ⟨_, hadj.symm⟩

/-- When every vertex is reachable from `S`, the real Eikonal activation field `eikonalTimeReal`
admits at least one greedy predecessor map `πT`. -/
theorem exists_isGreedyPredecessorReal_eikonalTimeReal [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hreach : ∀ i : V, ∃ s ∈ S, G.Reachable s i) :
    ∃ πT : V → V, IsGreedyPredecessorReal G S w (eikonalTimeReal G S w) πT := by
  classical
  refine ⟨fun i ↦ if hi : i ∉ S then
    (nonempty_greedyPredSetReal w (eikonalTimeReal G S w) hi
      (exists_adj_of_reachable_notMem (hreach i) hi)).some else i, fun i hi ↦ ?_⟩
  simp only [hi]
  exact (nonempty_greedyPredSetReal w (eikonalTimeReal G S w) hi
    (exists_adj_of_reachable_notMem (hreach i) hi)).some_mem

private lemma bellmanOpReal_eikonalTimeReal_of_reachable [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hreach : ∀ i : V, ∃ s ∈ S, G.Reachable s i) (i : V) :
    bellmanOpReal G S w (eikonalTimeReal G S w) i = eikonalTimeReal G S w i := by
  have hcoe_fun : (fun k ↦ (eikonalTimeReal G S w k : WithTop ℝ)) = eikonalTime G S w :=
    funext fun k ↦ coe_eikonalTimeReal_of_reachable (hreach k)
  have hor : i ∈ S ∨ ∃ j, G.Adj j i := by
    by_cases hi : i ∈ S
    · exact Or.inl hi
    · exact Or.inr (exists_adj_of_reachable_notMem (hreach i) hi)
  have hbell := coe_bellmanOpReal (S := S) w (eikonalTimeReal G S w) hor
  rw [hcoe_fun, bellmanOp_eikonalTime hw, ← coe_eikonalTimeReal_of_reachable (hreach i)] at hbell
  exact WithTop.coe_inj.mp hbell

/-- Under positive edge weights and global reachability from `S`, **every** greedy predecessor map
of `eikonalTimeReal G S w` is strictly time-decreasing along edges and hence automatically
acyclic. -/
theorem isAcyclicGreedyPred_of_eikonalTimeReal [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hreach : ∀ i : V, ∃ s ∈ S, G.Reachable s i)
    {πT : V → V} (hπT : IsGreedyPredecessorReal G S w (eikonalTimeReal G S w) πT) :
    IsAcyclicGreedyPred S πT := by
  have hstep_lt : ∀ {u v : V}, GreedyPredStep S πT u v →
      eikonalTimeReal G S w u < eikonalTimeReal G S w v := by
    rintro u v ⟨hv, rfl⟩
    obtain ⟨hadj, heq⟩ := hπT v hv
    rw [bellmanOpReal_eikonalTimeReal_of_reachable hw hreach v] at heq
    linarith [hw.pos hadj]
  have htrans_lt : ∀ {u v : V}, Relation.TransGen (GreedyPredStep S πT) u v →
      eikonalTimeReal G S w u < eikonalTimeReal G S w v := by
    intro u v htr
    induction htr with
    | single h => exact hstep_lt h
    | tail _ h ih => exact ih.trans (hstep_lt h)
  exact fun v hcyc ↦ lt_irrefl _ (htrans_lt hcyc)

/-- Canonical shortest-path hop depth $m_T(i)$ of vertex `i`, defined as the minimum hop length of
a walk from `S` to `i` achieving `eikonalTime G S w i` (or `0` when unreachable). -/
noncomputable def eikonalHopDepth (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ) (i : V) : ℕ :=
  sInf {n : ℕ | ∃ s ∈ S, ∃ p : G.Walk s i,
    (p.weight w : WithTop ℝ) = eikonalTime G S w i ∧ p.length = n}

lemma eikonalHopDepth_def (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ) (i : V) :
    eikonalHopDepth G S w i =
      sInf {n : ℕ | ∃ s ∈ S, ∃ p : G.Walk s i,
        (p.weight w : WithTop ℝ) = eikonalTime G S w i ∧ p.length = n} := by rfl

/-- Maximum shortest-path Eikonal hop depth $m_{\max}(T) = \max_{i \in V} m_T(i)$. -/
noncomputable def maxEikonalHopDepth [Fintype V] (G : SimpleGraph V) (S : Set V)
    (w : V → V → ℝ) : ℕ :=
  Finset.univ.sup (eikonalHopDepth G S w)

lemma maxEikonalHopDepth_def [Fintype V] (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ) :
    maxEikonalHopDepth G S w = Finset.univ.sup (eikonalHopDepth G S w) := by rfl

/-- Nodewise shortest-path hop depth is bounded above by `maxEikonalHopDepth`. -/
theorem eikonalHopDepth_le_maxEikonalHopDepth [Fintype V] (G : SimpleGraph V) (S : Set V)
    (w : V → V → ℝ) (i : V) :
    eikonalHopDepth G S w i ≤ maxEikonalHopDepth G S w :=
  Finset.le_sup (f := eikonalHopDepth G S w) (Finset.mem_univ i)

/-- Any walk `p` from `s ∈ S` to `i` achieving `eikonalTime G S w i` has length at least
`eikonalHopDepth G S w i`. -/
theorem eikonalHopDepth_le_walk_length {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    {s i : V} (hs : s ∈ S) (p : G.Walk s i)
    (hp : (p.weight w : WithTop ℝ) = eikonalTime G S w i) :
    eikonalHopDepth G S w i ≤ p.length :=
  Nat.sInf_le ⟨s, hs, p, hp, rfl⟩

/-- Every source vertex `s ∈ S` has zero Eikonal hop depth under positive edge weights. -/
theorem eikonalHopDepth_mem_source {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {s : V} (hs : s ∈ S) :
    eikonalHopDepth G S w s = 0 := by
  refine Nat.eq_zero_of_le_zero (eikonalHopDepth_le_walk_length hs (.nil : G.Walk s s) ?_)
  simp [eikonalTime_mem_source hw hs]

/-- On a finite positively weighted graph, whenever `i` is reachable from `S`, there exists a
shortest walk `p : G.Walk s i` from some `s ∈ S` of weight `eikonalTimeReal G S w i` and exact
hop length `eikonalHopDepth G S w i`. -/
theorem exists_walk_length_eq_eikonalHopDepth [Finite V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {i : V} (hr : ∃ s ∈ S, G.Reachable s i) :
    ∃ s ∈ S, ∃ p : G.Walk s i,
      p.weight w = eikonalTimeReal G S w i ∧ p.length = eikonalHopDepth G S w i := by
  let _ := Fintype.ofFinite V
  obtain ⟨s₀, hs₀, p₀, _, _, _, hp₀⟩ := exists_isPath_weight_eq_eikonalTime hw hr
  have hne : {n : ℕ | ∃ s ∈ S, ∃ p : G.Walk s i,
      (p.weight w : WithTop ℝ) = eikonalTime G S w i ∧ p.length = n}.Nonempty :=
    ⟨p₀.length, s₀, hs₀, p₀, hp₀, rfl⟩
  obtain ⟨s, hs, p, hp_wt, hp_len⟩ := Nat.sInf_mem hne
  rw [← coe_eikonalTimeReal_of_reachable hr, WithTop.coe_inj] at hp_wt
  exact ⟨s, hs, p, hp_wt, hp_len⟩

/-- Every vertex has Eikonal shortest-path hop depth at most `Fintype.card V - 1` under positive
edge weights. -/
theorem eikonalHopDepth_le_card_sub_one [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (i : V) :
    eikonalHopDepth G S w i ≤ Fintype.card V - 1 := by
  by_cases hr : ∃ s ∈ S, G.Reachable s i
  · obtain ⟨s, hs, p, _, hp_lt, _, hp_wt⟩ := exists_isPath_weight_eq_eikonalTime hw hr
    have hle := eikonalHopDepth_le_walk_length hs p hp_wt
    omega
  · have hemp : {n : ℕ | ∃ s ∈ S, ∃ p : G.Walk s i,
        (p.weight w : WithTop ℝ) = eikonalTime G S w i ∧ p.length = n} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, hs, p, _, _⟩
      exact hr ⟨s, hs, p.reachable⟩
    simp [eikonalHopDepth_def, hemp]

/-- The maximum shortest-path Eikonal hop depth is at most `Fintype.card V - 1`. -/
theorem maxEikonalHopDepth_le_card_sub_one [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) :
    maxEikonalHopDepth G S w ≤ Fintype.card V - 1 :=
  Finset.sup_le fun i _ ↦ eikonalHopDepth_le_card_sub_one hw i

/-! ### 3. Sharp Bellman Comparison Principle and Affine Calibration Bounds -/

private lemma abs_sub_bellmanOpReal_le_of_residual [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} {x : V → ℝ} {δ : ℝ} (hres : bellmanResidualReal G S w x ≤ δ) (i : V) :
    |x i - bellmanOpReal G S w x i| ≤ δ := by
  rw [bellmanResidualReal_def] at hres
  exact (Real.norm_eq_abs (x i - bellmanOpReal G S w x i)).symm.trans_le
    ((norm_le_pi_norm (x - bellmanOpReal G S w x) i).trans hres)

/-- **One-sided Bellman comparison lower bound**: along any acyclic greedy predecessor map `π` of
`x`, `eikonalTimeReal G S w i - x i` is bounded above by `greedyDepth S π hacyc i * δ`. -/
theorem eikonalTimeReal_sub_le_greedyDepth_mul [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → ℝ} (hx : IsRealActivationField S x)
    {δ : ℝ} (hres : bellmanResidualReal G S w x ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S w x π) (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    eikonalTimeReal G S w i - x i ≤ (greedyDepth S π hacyc i : ℝ) * δ := by
  have hreach : ∀ v : V, ∃ s ∈ S, G.Reachable s v :=
    reachable_of_isAcyclicGreedyPred_real hπ hacyc
  refine (wellFounded_greedyPredStep hacyc).induction
    (C := fun v ↦ eikonalTimeReal G S w v - x v ≤ (greedyDepth S π hacyc v : ℝ) * δ)
    i fun v ih ↦ ?_
  by_cases hv : v ∈ S
  · rw [eikonalTimeReal_mem_source hw hv, hx v hv, greedyDepth_of_mem S π hacyc hv]
    simp
  · have hih := ih (π v) ⟨hv, rfl⟩
    obtain ⟨hadj, hbell_eq⟩ := hπ v hv
    have hpt := (abs_le.mp (abs_sub_bellmanOpReal_le_of_residual hres v)).1
    rw [← hbell_eq] at hpt
    have htri_top := eikonalTime_le_add_weight_of_adj (S := S) hw hadj
    rw [← coe_eikonalTimeReal_of_reachable (hreach v),
      ← coe_eikonalTimeReal_of_reachable (hreach (π v)), ← WithTop.coe_add,
      WithTop.coe_le_coe] at htri_top
    rw [greedyDepth_of_notMem S π hacyc hv, Nat.cast_add, Nat.cast_one]
    linarith

/-- Uniform one-sided Bellman lower bound controlled by `maxGreedyDepth S π hacyc * δ`. -/
theorem eikonalTimeReal_sub_le_maxGreedyDepth_mul [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → ℝ} (hx : IsRealActivationField S x)
    {δ : ℝ} (hres : bellmanResidualReal G S w x ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S w x π) (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    eikonalTimeReal G S w i - x i ≤ (maxGreedyDepth S π hacyc : ℝ) * δ := by
  have hδ : 0 ≤ δ := (bellmanResidualReal_nonneg G S w x).trans hres
  have hle : (greedyDepth S π hacyc i : ℝ) ≤ (maxGreedyDepth S π hacyc : ℝ) := by
    exact_mod_cast greedyDepth_le_maxGreedyDepth S π hacyc i
  exact (eikonalTimeReal_sub_le_greedyDepth_mul hw hx hres hπ hacyc i).trans
    (mul_le_mul_of_nonneg_right hle hδ)

/-- **One-sided Bellman comparison upper bound**: at every vertex `i` reachable from `S`,
`x i - eikonalTimeReal G S w i` is bounded above by `eikonalHopDepth G S w i * δ` without any
acyclicity hypothesis on `x`. -/
theorem sub_eikonalTimeReal_le_eikonalHopDepth_mul [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → ℝ} (hx : IsRealActivationField S x)
    {δ : ℝ} (hres : bellmanResidualReal G S w x ≤ δ) {i : V} (hr : ∃ s ∈ S, G.Reachable s i) :
    x i - eikonalTimeReal G S w i ≤ (eikonalHopDepth G S w i : ℝ) * δ := by
  have hδ : 0 ≤ δ := (bellmanResidualReal_nonneg G S w x).trans hres
  have hdpp : ∀ v : V, x v ≤ bellmanOpReal G S w x v + δ := fun v ↦ by
    linarith [(abs_le.mp (abs_sub_bellmanOpReal_le_of_residual hres v)).2]
  obtain ⟨s, hs, p, hp_wt, hp_len⟩ := exists_walk_length_eq_eikonalHopDepth hw hr
  have hwalk := le_walk_weight_add_length_mul_of_le_bellmanOpReal_add hw hx hδ hdpp hs p
  rw [hp_wt, hp_len] at hwalk
  linarith

/-- **Sharp two-sided Bellman comparison principle** (`V → ℝ` supremum norm): for any real
activation field `x` with Bellman residual at most `δ` and an acyclic greedy predecessor map `π`,
`‖x - eikonalTimeReal G S w‖ ≤ max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) * δ`. -/
theorem norm_sub_eikonalTimeReal_le_max_depth_mul [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → ℝ} (hx : IsRealActivationField S x)
    {δ : ℝ} (hres : bellmanResidualReal G S w x ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S w x π) (hacyc : IsAcyclicGreedyPred S π) :
    ‖x - eikonalTimeReal G S w‖ ≤
      (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := by
  have hδ : 0 ≤ δ := (bellmanResidualReal_nonneg G S w x).trans hres
  have hnonneg : 0 ≤ (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ :=
    mul_nonneg (by positivity) hδ
  refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hr : ∃ s ∈ S, G.Reachable s i := reachable_of_isAcyclicGreedyPred_real hπ hacyc i
  have hlow := eikonalTimeReal_sub_le_maxGreedyDepth_mul hw hx hres hπ hacyc i
  have hup := sub_eikonalTimeReal_le_eikonalHopDepth_mul hw hx hres hr
  have hm₁ : (maxGreedyDepth S π hacyc : ℝ) ≤
      (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) := le_max_left _ _
  have hm₂ : (eikonalHopDepth G S w i : ℝ) ≤
      (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) :=
    (Nat.cast_le.mpr (eikonalHopDepth_le_maxEikonalHopDepth G S w i)).trans (le_max_right _ _)
  have hlow' := hlow.trans (mul_le_mul_of_nonneg_right hm₁ hδ)
  have hup' := hup.trans (mul_le_mul_of_nonneg_right hm₂ hδ)
  exact ⟨by linarith, hup'⟩

/-- Every extended activation field `x : V → WithTop ℝ` with finite Bellman residual
`bellmanResidual G S w x ≤ ENNReal.ofReal δ` and an acyclic greedy predecessor map takes finite
real values everywhere (`x i ≠ ⊤`). -/
theorem ne_top_of_bellmanResidual_le [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} {x : V → WithTop ℝ} (hx : IsActivationField S x) {δ : ℝ}
    (hres : bellmanResidual G S w x ≤ ENNReal.ofReal δ) {π : V → V}
    (hπ : IsGreedyPredecessor G S w x π) (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    x i ≠ ⊤ := by
  refine (wellFounded_greedyPredStep hacyc).induction (C := fun v ↦ x v ≠ ⊤) i fun v ih ↦ ?_
  by_cases hv : v ∈ S
  · rw [hx v hv]; exact WithTop.zero_ne_top
  · have hpred_ne : x (π v) ≠ ⊤ := ih (π v) ⟨hv, rfl⟩
    obtain ⟨_, hbell_eq⟩ := hπ v hv
    have hpt : extPointDist (x v) (bellmanOp G S w x v) < ⊤ :=
      ((extPointDist_le_extSupDist x (bellmanOp G S w x) v).trans
        (bellmanResidual_def G S w x ▸ hres)).trans_lt ENNReal.ofReal_lt_top
    intro htop
    induction hxp : x (π v) using WithTop.recTopCoe with
    | top => exact hpred_ne hxp
    | coe r =>
      rw [hxp, ← WithTop.coe_add] at hbell_eq
      rw [htop, ← hbell_eq, extPointDist_top_coe] at hpt
      exact lt_irrefl _ hpt

/-- **Sharp two-sided Bellman comparison principle** (`V → WithTop ℝ` extended distance): for any
extended activation field `x` with `bellmanResidual G S w x ≤ ENNReal.ofReal δ` (`0 ≤ δ`) and an
acyclic greedy predecessor map `π`, `extSupDist x (eikonalTime G S w)` is bounded above by
`max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) * ENNReal.ofReal δ`. -/
theorem extSupDist_eikonalTime_le_max_depth_mul [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → WithTop ℝ} (hx : IsActivationField S x)
    {δ : ℝ} (hδ : 0 ≤ δ) (hres : bellmanResidual G S w x ≤ ENNReal.ofReal δ) {π : V → V}
    (hπ : IsGreedyPredecessor G S w x π) (hacyc : IsAcyclicGreedyPred S π) :
    extSupDist x (eikonalTime G S w) ≤
      (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ≥0∞) * ENNReal.ofReal δ := by
  let xR : V → ℝ := fun i ↦ (x i).untopD 0
  have hx_coe : (fun i ↦ (xR i : WithTop ℝ)) = x := by
    funext i
    have hne := ne_top_of_bellmanResidual_le hx hres hπ hacyc i
    induction hxi : x i using WithTop.recTopCoe with
    | top => exact absurd hxi hne
    | coe r => simp [xR, hxi]
  have hxR : IsRealActivationField S xR :=
    (isActivationField_coe_iff S xR).mp (hx_coe.symm ▸ hx)
  have hπR : IsGreedyPredecessorReal G S w xR π :=
    (isGreedyPredecessor_coe_iff G S w xR π).mp (hx_coe.symm ▸ hπ)
  have hadj : ∀ i, i ∉ S → ∃ j, G.Adj j i := fun i hi ↦ ⟨π i, (hπ i hi).1⟩
  have hres_eq := bellmanResidual_coe_eq_ofReal_bellmanResidualReal (G := G) (S := S) w xR hadj
  rw [hx_coe] at hres_eq
  have hresR : bellmanResidualReal G S w xR ≤ δ :=
    (ENNReal.ofReal_le_ofReal_iff hδ).mp (hres_eq ▸ hres)
  have hT_coe : (fun i ↦ (eikonalTimeReal G S w i : WithTop ℝ)) = eikonalTime G S w :=
    funext fun i ↦ coe_eikonalTimeReal_of_reachable (reachable_of_isAcyclicGreedyPred hπ hacyc i)
  rw [← hx_coe, ← hT_coe, extSupDist_coe_eq_ofReal_norm]
  have hnorm := norm_sub_eikonalTimeReal_le_max_depth_mul hw hxR hresR hπR hacyc
  let M : ℕ := max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w)
  have hM_real : ((M : ℕ) : ℝ) =
      max (maxGreedyDepth S π hacyc : ℝ) (maxEikonalHopDepth G S w : ℝ) := by
    simp [M, Nat.cast_max]
  have hM_enn : ((M : ℕ) : ℝ≥0∞) =
      max (maxGreedyDepth S π hacyc : ℝ≥0∞) (maxEikonalHopDepth G S w : ℝ≥0∞) := by
    change ((max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℕ) : ℝ≥0∞) = _
    exact Nat.mono_cast.map_max
  rw [← hM_real] at hnorm
  rw [← hM_enn]
  calc
    ENNReal.ofReal ‖xR - eikonalTimeReal G S w‖
        ≤ ENNReal.ofReal ((M : ℝ) * δ) := ENNReal.ofReal_le_ofReal hnorm
    _ = ENNReal.ofReal (M : ℝ) * ENNReal.ofReal δ := ENNReal.ofReal_mul (Nat.cast_nonneg M)
    _ = (M : ℝ≥0∞) * ENNReal.ofReal δ := by rw [ENNReal.ofReal_natCast]

/-- If `π` is an acyclic greedy predecessor map for `eikonalTimeReal G S w`, then at every vertex
`eikonalHopDepth G S w i ≤ greedyDepth S π hacyc i`. -/
theorem eikonalHopDepth_le_greedyDepth_of_eikonalTimeReal [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {π : V → V}
    (hπT : IsGreedyPredecessorReal G S w (eikonalTimeReal G S w) π)
    (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    eikonalHopDepth G S w i ≤ greedyDepth S π hacyc i := by
  have hreach : ∀ v : V, ∃ s ∈ S, G.Reachable s v :=
    reachable_of_isAcyclicGreedyPred_real hπT hacyc
  suffices ∀ v : V, ∃ s ∈ S, ∃ p : G.Walk s v,
      p.weight w = eikonalTimeReal G S w v ∧ p.length = greedyDepth S π hacyc v by
    obtain ⟨s, hs, p, hp_wt, hp_len⟩ := this i
    have hp_top : (p.weight w : WithTop ℝ) = eikonalTime G S w i := by
      rw [hp_wt, coe_eikonalTimeReal_of_reachable (hreach i)]
    exact hp_len ▸ eikonalHopDepth_le_walk_length hs p hp_top
  intro v
  refine (wellFounded_greedyPredStep hacyc).induction
    (C := fun u ↦ ∃ s ∈ S, ∃ p : G.Walk s u,
      p.weight w = eikonalTimeReal G S w u ∧ p.length = greedyDepth S π hacyc u)
    v fun u ih ↦ ?_
  by_cases hu : u ∈ S
  · exact ⟨u, hu, .nil, by simp [eikonalTimeReal_mem_source hw hu],
      (greedyDepth_of_mem S π hacyc hu).symm⟩
  · obtain ⟨s, hs, p', hp'_wt, hp'_len⟩ := ih (π u) ⟨hu, rfl⟩
    obtain ⟨hadj, hbell⟩ := hπT u hu
    rw [bellmanOpReal_eikonalTimeReal_of_reachable hw hreach u] at hbell
    refine ⟨s, hs, p'.concat hadj, ?_, ?_⟩
    · rw [SimpleGraph.Walk.weight_concat, hp'_wt, hbell]
    · rw [SimpleGraph.Walk.length_concat, hp'_len, greedyDepth_of_notMem S π hacyc hu, add_comm]

/-- If `π` is an acyclic greedy predecessor map for `eikonalTimeReal G S w`, then
`maxEikonalHopDepth G S w ≤ maxGreedyDepth S π hacyc`. -/
theorem maxEikonalHopDepth_le_maxGreedyDepth_of_eikonalTimeReal [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {π : V → V}
    (hπT : IsGreedyPredecessorReal G S w (eikonalTimeReal G S w) π)
    (hacyc : IsAcyclicGreedyPred S π) :
    maxEikonalHopDepth G S w ≤ maxGreedyDepth S π hacyc :=
  Finset.sup_le fun i _ ↦
    (eikonalHopDepth_le_greedyDepth_of_eikonalTimeReal hw hπT hacyc i).trans
      (greedyDepth_le_maxGreedyDepth S π hacyc i)

/-- Exact $m_{\max}(x)\,\delta$ two-sided Bellman bound under the explicit hop-depth dominance
condition `maxEikonalHopDepth G S w ≤ maxGreedyDepth S π hacyc`. -/
theorem norm_sub_eikonalTimeReal_le_maxGreedyDepth_mul [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → ℝ}
    (hx : IsRealActivationField S x) {δ : ℝ} (hres : bellmanResidualReal G S w x ≤ δ)
    {π : V → V} (hπ : IsGreedyPredecessorReal G S w x π) (hacyc : IsAcyclicGreedyPred S π)
    (hdom : maxEikonalHopDepth G S w ≤ maxGreedyDepth S π hacyc) :
    ‖x - eikonalTimeReal G S w‖ ≤ (maxGreedyDepth S π hacyc : ℝ) * δ := by
  have h := norm_sub_eikonalTimeReal_le_max_depth_mul hw hx hres hπ hacyc
  rwa [max_eq_left (Nat.cast_le.mpr hdom)] at h

/-- When `x` shares a common greedy predecessor map `π` with `eikonalTimeReal G S w`, the two-sided
$m_{\max}(x)\,\delta$ bound holds without extra depth assumptions. -/
theorem norm_sub_eikonalTimeReal_le_maxGreedyDepth_mul_of_shared_pred [Fintype V]
    {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → ℝ}
    (hx : IsRealActivationField S x) {δ : ℝ} (hres : bellmanResidualReal G S w x ≤ δ)
    {π : V → V} (hπ : IsGreedyPredecessorReal G S w x π)
    (hπT : IsGreedyPredecessorReal G S w (eikonalTimeReal G S w) π)
    (hacyc : IsAcyclicGreedyPred S π) :
    ‖x - eikonalTimeReal G S w‖ ≤ (maxGreedyDepth S π hacyc : ℝ) * δ :=
  norm_sub_eikonalTimeReal_le_maxGreedyDepth_mul hw hx hres hπ hacyc
    (maxEikonalHopDepth_le_maxGreedyDepth_of_eikonalTimeReal hw hπT hacyc)

/-- **Unconditional worst-case Bellman comparison bound** (`V → ℝ`): on any nonempty finite
positively weighted graph, if `bellmanResidualReal G S w x ≤ δ` and `x` admits an acyclic greedy
predecessor map, then `‖x - eikonalTimeReal G S w‖ ≤ (Fintype.card V - 1) * δ`. -/
theorem norm_sub_eikonalTimeReal_le_card_sub_one_mul [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → ℝ}
    (hx : IsRealActivationField S x) {δ : ℝ} (hres : bellmanResidualReal G S w x ≤ δ)
    {π : V → V} (hπ : IsGreedyPredecessorReal G S w x π) (hacyc : IsAcyclicGreedyPred S π) :
    ‖x - eikonalTimeReal G S w‖ ≤ (Fintype.card V - 1 : ℝ) * δ := by
  have hδ : 0 ≤ δ := (bellmanResidualReal_nonneg G S w x).trans hres
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hmax₁ : (maxGreedyDepth S π hacyc : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub h1]
    exact Nat.cast_le.mpr (maxGreedyDepth_le_card_sub_one S π hacyc)
  have hmax₂ : (maxEikonalHopDepth G S w : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub h1]
    exact Nat.cast_le.mpr (maxEikonalHopDepth_le_card_sub_one hw)
  exact (norm_sub_eikonalTimeReal_le_max_depth_mul hw hx hres hπ hacyc).trans
    (mul_le_mul_of_nonneg_right (max_le hmax₁ hmax₂) hδ)

/-- **Unconditional worst-case Bellman comparison bound** (`V → WithTop ℝ`): on any finite
positively weighted graph, if `bellmanResidual G S w x ≤ ENNReal.ofReal δ` (`0 ≤ δ`) and `x`
admits an acyclic greedy predecessor map, then `extSupDist x (eikonalTime G S w)` is bounded above
by `(Fintype.card V - 1) * ENNReal.ofReal δ`. -/
theorem extSupDist_eikonalTime_le_card_sub_one_mul [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {x : V → WithTop ℝ}
    (hx : IsActivationField S x) {δ : ℝ} (hδ : 0 ≤ δ)
    (hres : bellmanResidual G S w x ≤ ENNReal.ofReal δ) {π : V → V}
    (hπ : IsGreedyPredecessor G S w x π) (hacyc : IsAcyclicGreedyPred S π) :
    extSupDist x (eikonalTime G S w) ≤
      (Fintype.card V - 1 : ℝ≥0∞) * ENNReal.ofReal δ := by
  have hle_enn : ∀ k : ℕ, k ≤ Fintype.card V - 1 → (k : ℝ≥0∞) ≤ (Fintype.card V - 1 : ℝ≥0∞) := by
    intro k hk
    by_cases h1 : 1 ≤ Fintype.card V
    · have hreal : (k : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        rw [← Nat.cast_one, ← Nat.cast_sub h1]
        exact Nat.cast_le.mpr hk
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ zero_le_one]
      exact ENNReal.ofReal_le_ofReal hreal
    · have hc0 : Fintype.card V = 0 := by omega
      have hk0 : k = 0 := by omega
      simp [hc0, hk0]
  have hcast : max (maxGreedyDepth S π hacyc : ℝ≥0∞) (maxEikonalHopDepth G S w : ℝ≥0∞) ≤
      (Fintype.card V - 1 : ℝ≥0∞) :=
    max_le (hle_enn _ (maxGreedyDepth_le_card_sub_one S π hacyc))
      (hle_enn _ (maxEikonalHopDepth_le_card_sub_one hw))
  exact (extSupDist_eikonalTime_le_max_depth_mul hw hx hδ hres hπ hacyc).trans
    (mul_le_mul_of_nonneg_right hcast (by simp))

/-! ### 4. Positive Weight Scaling of Hop Depth and Sharp Affine Comparison Principle -/

/-- Rescaling edge weights by any positive factor `α > 0` leaves the shortest-path hop depth
`eikonalHopDepth` unchanged at every vertex. -/
theorem eikonalHopDepth_scaleWeight (G : SimpleGraph V) (S : Set V) (w : V → V → ℝ) {α : ℝ}
    (hα : 0 < α) : eikonalHopDepth G S (scaleWeight α w) = eikonalHopDepth G S w := by
  funext i
  rw [eikonalHopDepth_def, eikonalHopDepth_def]
  congr 1; ext n
  refine exists_congr fun s ↦ and_congr_right fun hs ↦
    exists_congr fun p ↦ and_congr_left fun _ ↦ ?_
  have hr : ∃ s' ∈ S, G.Reachable s' i := ⟨s, hs, p.reachable⟩
  rw [eikonalTime_of_reachable hr, eikonalTime_of_reachable hr, WithTop.coe_inj, WithTop.coe_inj,
    weight_scaleWeight]
  have hset : {r : ℝ | ∃ s' ∈ S, ∃ q : G.Walk s' i, q.weight (scaleWeight α w) = r} =
      α • {r : ℝ | ∃ s' ∈ S, ∃ q : G.Walk s' i, q.weight w = r} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, weight_scaleWeight]
    exact ⟨fun ⟨s', hs', q, hq⟩ ↦ ⟨q.weight w, ⟨s', hs', q, rfl⟩, hq⟩,
      fun ⟨_, ⟨s', hs', q, rfl⟩, hq⟩ ↦ ⟨s', hs', q, hq⟩⟩
  rw [hset, Real.sInf_smul_of_nonneg hα.le, smul_eq_mul, mul_eq_mul_left_iff]
  exact or_iff_left hα.ne'

/-- Rescaling edge weights by `α > 0` leaves `maxEikonalHopDepth` unchanged. -/
theorem maxEikonalHopDepth_scaleWeight [Fintype V] (G : SimpleGraph V) (S : Set V)
    (w : V → V → ℝ) {α : ℝ} (hα : 0 < α) :
    maxEikonalHopDepth G S (scaleWeight α w) = maxEikonalHopDepth G S w := by
  rw [maxEikonalHopDepth_def, maxEikonalHopDepth_def, eikonalHopDepth_scaleWeight G S w hα]

/-- Nodewise one-sided affine Bellman lower bound: `(α * eikonalTimeReal G S w i + β) - τ i` is
bounded above by `greedyDepth S π hacyc i * δ`. -/
theorem affine_eikonal_sub_le_greedyDepth_mul [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {τ : V → ℝ} {α β δ : ℝ}
    (hτS : ∀ s ∈ S, τ s = β) (hα : 0 < α)
    (hres : affineBellmanResidualReal G S w τ α β ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S (scaleWeight α w) (fun i ↦ τ i - β) π)
    (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    (α * eikonalTimeReal G S w i + β) - τ i ≤ (greedyDepth S π hacyc i : ℝ) * δ := by
  have hx : IsRealActivationField S (fun j ↦ τ j - β) := fun s hs ↦ sub_eq_zero.mpr (hτS s hs)
  have hlow := eikonalTimeReal_sub_le_greedyDepth_mul (isPosEdgeWeight_scaleWeight hα hw) hx
    (affineBellmanResidualReal_def G S w τ α β ▸ hres) hπ hacyc i
  rw [eikonalTimeReal_scaleWeight hw hα, Pi.smul_apply, smul_eq_mul] at hlow
  linarith

/-- Uniform one-sided affine Bellman lower bound controlled by `maxGreedyDepth S π hacyc * δ`. -/
theorem affine_eikonal_sub_le_maxGreedyDepth_mul [Fintype V] {G : SimpleGraph V} {S : Set V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {τ : V → ℝ} {α β δ : ℝ}
    (hτS : ∀ s ∈ S, τ s = β) (hα : 0 < α)
    (hres : affineBellmanResidualReal G S w τ α β ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S (scaleWeight α w) (fun i ↦ τ i - β) π)
    (hacyc : IsAcyclicGreedyPred S π) (i : V) :
    (α * eikonalTimeReal G S w i + β) - τ i ≤ (maxGreedyDepth S π hacyc : ℝ) * δ := by
  have hx : IsRealActivationField S (fun j ↦ τ j - β) := fun s hs ↦ sub_eq_zero.mpr (hτS s hs)
  have hlow := eikonalTimeReal_sub_le_maxGreedyDepth_mul (isPosEdgeWeight_scaleWeight hα hw) hx
    (affineBellmanResidualReal_def G S w τ α β ▸ hres) hπ hacyc i
  rw [eikonalTimeReal_scaleWeight hw hα, Pi.smul_apply, smul_eq_mul] at hlow
  linarith

/-- **Sharp two-sided affine Bellman comparison principle**: for `τ` taking value `β` on `S`,
`0 < α`, `affineBellmanResidualReal G S w τ α β ≤ δ`, and an acyclic greedy predecessor map `π`
of `τ - β` under `scaleWeight α w`, `‖τ - (α • eikonalTimeReal G S w + β)‖` is bounded above by
`max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) * δ`. -/
theorem norm_sub_affine_eikonalTimeReal_le_max_depth_mul [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {τ : V → ℝ} {α β δ : ℝ}
    (hτS : ∀ s ∈ S, τ s = β) (hα : 0 < α)
    (hres : affineBellmanResidualReal G S w τ α β ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S (scaleWeight α w) (fun i ↦ τ i - β) π)
    (hacyc : IsAcyclicGreedyPred S π) :
    ‖τ - fun i ↦ α * eikonalTimeReal G S w i + β‖ ≤
      (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := by
  have hx : IsRealActivationField S (fun j ↦ τ j - β) := fun s hs ↦ sub_eq_zero.mpr (hτS s hs)
  have hnorm := norm_sub_eikonalTimeReal_le_max_depth_mul (isPosEdgeWeight_scaleWeight hα hw) hx
    (affineBellmanResidualReal_def G S w τ α β ▸ hres) hπ hacyc
  rw [eikonalTimeReal_scaleWeight hw hα, maxEikonalHopDepth_scaleWeight G S w hα] at hnorm
  have hdiff : (τ - fun i ↦ α * eikonalTimeReal G S w i + β) =
      (fun i ↦ τ i - β) - α • eikonalTimeReal G S w := by
    funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rwa [hdiff]

/-- Exact $m_{\max}\,\delta$ affine comparison corollary when `maxEikonalHopDepth G S w ≤
maxGreedyDepth S π hacyc`. -/
theorem norm_sub_affine_eikonalTimeReal_le_maxGreedyDepth_mul [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {τ : V → ℝ} {α β δ : ℝ}
    (hτS : ∀ s ∈ S, τ s = β) (hα : 0 < α)
    (hres : affineBellmanResidualReal G S w τ α β ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S (scaleWeight α w) (fun i ↦ τ i - β) π)
    (hacyc : IsAcyclicGreedyPred S π)
    (hdom : maxEikonalHopDepth G S w ≤ maxGreedyDepth S π hacyc) :
    ‖τ - fun i ↦ α * eikonalTimeReal G S w i + β‖ ≤ (maxGreedyDepth S π hacyc : ℝ) * δ := by
  have h := norm_sub_affine_eikonalTimeReal_le_max_depth_mul hw hτS hα hres hπ hacyc
  rwa [max_eq_left (Nat.cast_le.mpr hdom)] at h

/-- **Unconditional worst-case affine Bellman comparison bound**: on any nonempty finite graph,
`‖τ - (α • eikonalTimeReal G S w + β)‖ ≤ (Fintype.card V - 1) * δ`. -/
theorem norm_sub_affine_eikonalTimeReal_le_card_sub_one_mul [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {τ : V → ℝ} {α β δ : ℝ} (hτS : ∀ s ∈ S, τ s = β) (hα : 0 < α)
    (hres : affineBellmanResidualReal G S w τ α β ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S (scaleWeight α w) (fun i ↦ τ i - β) π)
    (hacyc : IsAcyclicGreedyPred S π) :
    ‖τ - fun i ↦ α * eikonalTimeReal G S w i + β‖ ≤ (Fintype.card V - 1 : ℝ) * δ := by
  have hx : IsRealActivationField S (fun j ↦ τ j - β) := fun s hs ↦ sub_eq_zero.mpr (hτS s hs)
  have hnorm := norm_sub_eikonalTimeReal_le_card_sub_one_mul (isPosEdgeWeight_scaleWeight hα hw)
    hx (affineBellmanResidualReal_def G S w τ α β ▸ hres) hπ hacyc
  rw [eikonalTimeReal_scaleWeight hw hα] at hnorm
  have hdiff : (τ - fun i ↦ α * eikonalTimeReal G S w i + β) =
      (fun i ↦ τ i - β) - α • eikonalTimeReal G S w := by
    funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rwa [hdiff]

/-! ### 5. End-to-End Certificate-to-Diagnostics and Certificate-to-ECG Propagation -/

/-- Propagation of the Bellman activation certificate to the ventricular `qrsDurationProxy`:
`|qrsDurationProxy x - qrsDurationProxy T| ≤ 2 * max (maxGreedyDepth) (maxEikonalHopDepth) * δ`. -/
theorem qrsDurationProxy_error_of_bellman_certificate [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (V_vent : Finset V)
    (hVent : V_vent.Nonempty) {x : V → ℝ} (hx : IsRealActivationField S x) {δ : ℝ}
    (hres : bellmanResidualReal G S w x ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S w x π) (hacyc : IsAcyclicGreedyPred S π) :
    |qrsDurationProxy V_vent hVent x - qrsDurationProxy V_vent hVent (eikonalTimeReal G S w)| ≤
      2 * (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := by
  have hnorm := norm_sub_eikonalTimeReal_le_max_depth_mul hw hx hres hπ hacyc
  have hpt : ∀ i ∈ V_vent, |x i - eikonalTimeReal G S w i| ≤
      (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := fun i _ ↦
    (Real.norm_eq_abs (x i - eikonalTimeReal G S w i)).symm.trans_le
      ((norm_le_pi_norm (x - eikonalTimeReal G S w) i).trans hnorm)
  exact (abs_qrsDurationProxy_sub_le V_vent hVent hpt).trans_eq (mul_assoc _ _ _).symm

/-- Propagation of the Bellman activation certificate to `prDelayProxy`. -/
theorem prDelayProxy_error_of_bellman_certificate [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (V_vent : Finset V)
    (hVent : V_vent.Nonempty) (V_atr : Finset V) (hAtr : V_atr.Nonempty) {x : V → ℝ}
    (hx : IsRealActivationField S x) {δ : ℝ} (hres : bellmanResidualReal G S w x ≤ δ)
    {π : V → V} (hπ : IsGreedyPredecessorReal G S w x π) (hacyc : IsAcyclicGreedyPred S π) :
    |prDelayProxy V_vent hVent V_atr hAtr x -
        prDelayProxy V_vent hVent V_atr hAtr (eikonalTimeReal G S w)| ≤
      2 * (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := by
  have hnorm := norm_sub_eikonalTimeReal_le_max_depth_mul hw hx hres hπ hacyc
  have hpt : ∀ i, |x i - eikonalTimeReal G S w i| ≤
      (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := fun i ↦
    (Real.norm_eq_abs (x i - eikonalTimeReal G S w i)).symm.trans_le
      ((norm_le_pi_norm (x - eikonalTimeReal G S w) i).trans hnorm)
  exact (abs_prDelayProxy_sub_le V_vent hVent V_atr hAtr hpt).trans_eq (mul_assoc _ _ _).symm

/-- Propagation of the affine-calibrated Bellman certificate to `qrsDurationProxy`, with exact
cancellation of the global source-time offset `β`. -/
theorem qrsDurationProxy_error_of_affine_certificate [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (V_vent : Finset V)
    (hVent : V_vent.Nonempty) {τ : V → ℝ} {α β δ : ℝ} (hτS : ∀ s ∈ S, τ s = β) (hα : 0 < α)
    (hres : affineBellmanResidualReal G S w τ α β ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S (scaleWeight α w) (fun i ↦ τ i - β) π)
    (hacyc : IsAcyclicGreedyPred S π) :
    |qrsDurationProxy V_vent hVent τ - α * qrsDurationProxy V_vent hVent (eikonalTimeReal G S w)| ≤
      2 * (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := by
  rw [← qrsDurationProxy_affine V_vent hVent hα.le β (eikonalTimeReal G S w)]
  have hnorm := norm_sub_affine_eikonalTimeReal_le_max_depth_mul hw hτS hα hres hπ hacyc
  have hpt : ∀ i ∈ V_vent, |τ i - (α * eikonalTimeReal G S w i + β)| ≤
      (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := fun i _ ↦
    (Real.norm_eq_abs (τ i - (α * eikonalTimeReal G S w i + β))).symm.trans_le
      ((norm_le_pi_norm (τ - fun j ↦ α * eikonalTimeReal G S w j + β) i).trans hnorm)
  exact (abs_qrsDurationProxy_sub_le V_vent hVent hpt).trans_eq (mul_assoc _ _ _).symm

/-- Propagation of the affine-calibrated Bellman certificate to `prDelayProxy`, with exact
cancellation of the global source-time offset `β`. -/
theorem prDelayProxy_error_of_affine_certificate [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (V_vent : Finset V)
    (hVent : V_vent.Nonempty) (V_atr : Finset V) (hAtr : V_atr.Nonempty) {τ : V → ℝ}
    {α β δ : ℝ} (hτS : ∀ s ∈ S, τ s = β) (hα : 0 < α)
    (hres : affineBellmanResidualReal G S w τ α β ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S (scaleWeight α w) (fun i ↦ τ i - β) π)
    (hacyc : IsAcyclicGreedyPred S π) :
    |prDelayProxy V_vent hVent V_atr hAtr τ -
        α * prDelayProxy V_vent hVent V_atr hAtr (eikonalTimeReal G S w)| ≤
      2 * (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := by
  rw [← prDelayProxy_affine V_vent hVent V_atr hAtr hα.le β (eikonalTimeReal G S w)]
  have hnorm := norm_sub_affine_eikonalTimeReal_le_max_depth_mul hw hτS hα hres hπ hacyc
  have hpt : ∀ i, |τ i - (α * eikonalTimeReal G S w i + β)| ≤
      (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := fun i ↦
    (Real.norm_eq_abs (τ i - (α * eikonalTimeReal G S w i + β))).symm.trans_le
      ((norm_le_pi_norm (τ - fun j ↦ α * eikonalTimeReal G S w j + β) i).trans hnorm)
  exact (abs_prDelayProxy_sub_le V_vent hVent V_atr hAtr hpt).trans_eq (mul_assoc _ _ _).symm

/-- Instantaneous `ℓ^∞` transmembrane error bound for the Eikonal-template (`ET`) backend driven by
a `K_A`-Lipschitz action-potential waveform `A` under the Bellman activation certificate. -/
theorem etTransmembrane_error_of_bellman_certificate [Fintype V] {G : SimpleGraph V}
    {S : Set V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {A : ℝ → ℝ} {K_A : ℝ≥0}
    (hLip : LipschitzWith K_A A) {x : V → ℝ} (hx : IsRealActivationField S x) {δ : ℝ}
    (hres : bellmanResidualReal G S w x ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal G S w x π) (hacyc : IsAcyclicGreedyPred S π) (t : ℝ) :
    ‖(fun i ↦ etTransmembrane A x i t) -
        (fun i ↦ etTransmembrane A (eikonalTimeReal G S w) i t)‖ ≤
      (K_A : ℝ) * (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ := by
  have hδ : 0 ≤ δ := (bellmanResidualReal_nonneg G S w x).trans hres
  have hnorm := norm_sub_eikonalTimeReal_le_max_depth_mul hw hx hres hπ hacyc
  have hnonneg :
      0 ≤ (K_A : ℝ) * (max (maxGreedyDepth S π hacyc) (maxEikonalHopDepth G S w) : ℝ) * δ :=
    mul_nonneg (mul_nonneg K_A.coe_nonneg (by positivity)) hδ
  refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_
  rw [Pi.sub_apply, etTransmembrane_apply, etTransmembrane_apply, Real.norm_eq_abs, ← Real.dist_eq]
  have hdist := hLip.dist_le_mul (t - x i) (t - eikonalTimeReal G S w i)
  have hsub : dist (t - x i) (t - eikonalTimeReal G S w i) = ‖(x - eikonalTimeReal G S w) i‖ := by
    rw [Real.dist_eq, Pi.sub_apply, Real.norm_eq_abs, ← abs_neg (x i - eikonalTimeReal G S w i)]
    congr 1; ring
  rw [hsub] at hdist
  exact (hdist.trans (mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm (x - eikonalTimeReal G S w) i).trans hnorm) K_A.coe_nonneg)).trans_eq
    (mul_assoc _ _ _).symm

/-- End-to-end 12-lead ECG waveform stability bound propagating the Bellman activation certificate
through `etTransmembrane` and the linear volume-conductor operator `forwardEcgLin`. -/
theorem forwardEcg12_et_error_of_bellman_certificate {U K : Type*} [Fintype V] [Fintype U]
    [Fintype K] (H : HeartGraph V) (hconn : H.condNet.Connected) (bdry : K → V)
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) (hg : IsBoundaryGrounded torsoNet)
    (elec : TorsoElectrode → U) {w : V → V → ℝ} (hw : H.graph.IsPosEdgeWeight w)
    {A : ℝ → ℝ} {K_A : ℝ≥0} (hLip : LipschitzWith K_A A) {x : V → ℝ}
    (hx : IsRealActivationField H.sources x) {δ : ℝ}
    (hres : bellmanResidualReal H.graph H.sources w x ≤ δ) {π : V → V}
    (hπ : IsGreedyPredecessorReal H.graph H.sources w x π)
    (hacyc : IsAcyclicGreedyPred H.sources π) (t : ℝ) :
    ‖forwardEcgLin H hconn bdry torsoNet hg elec (fun i ↦ etTransmembrane A x i t) -
        forwardEcgLin H hconn bdry torsoNet hg elec
          (fun i ↦ etTransmembrane A (eikonalTimeReal H.graph H.sources w) i t)‖ ≤
      ‖(forwardEcgLin H hconn bdry torsoNet hg elec).toContinuousLinearMap‖ *
        (K_A : ℝ) *
        (max (maxGreedyDepth H.sources π hacyc) (maxEikonalHopDepth H.graph H.sources w) : ℝ) *
        δ := by
  let L := (forwardEcgLin H hconn bdry torsoNet hg elec).toContinuousLinearMap
  have hVm := etTransmembrane_error_of_bellman_certificate hw hLip hx hres hπ hacyc t
  have hsub : forwardEcgLin H hconn bdry torsoNet hg elec (fun i ↦ etTransmembrane A x i t) -
      forwardEcgLin H hconn bdry torsoNet hg elec
        (fun i ↦ etTransmembrane A (eikonalTimeReal H.graph H.sources w) i t) =
      L ((fun i ↦ etTransmembrane A x i t) -
        (fun i ↦ etTransmembrane A (eikonalTimeReal H.graph H.sources w) i t)) := by
    simp [L, map_sub]
  rw [hsub]
  exact (L.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hVm (norm_nonneg L)).trans_eq (by ring))

end Papers.arxiv_2606_26580
