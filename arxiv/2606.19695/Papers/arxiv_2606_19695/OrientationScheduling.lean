module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Mahsa Ghasemi, Shreyas
   Sundaram, "A Unified Framework for Joint Sensor Placement and Scheduling for Intrusion
   Detection", arXiv:2606.19695 (v1), https://arxiv.org/abs/2606.19695. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.WeightedMajority
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sensor Orientation Scheduling as a Zero-Sum Game and Distributed Best-Response Decomposition

This module formalizes Section 2 (*Background and Preliminaries*), Section 3.1 (*Orientation
Scheduling as a Zero-Sum Game*), Section 3.2 (*Theorem 1: Distributed Best Response*), and
Appendix A (*Proof of Theorem 1*) of J. Bhargav, M. Ghasemi, and S. Sundaram,
*"A Unified Framework for Joint Sensor Placement and Scheduling for Intrusion Detection"*
(`arXiv:2606.19695v1`).

## Mathematical overview

1. **Environment, defender, sensing model, and intruder (`background.tex`)**:
   - The environment is modeled as a graph $G = (N, E)$ (`SimpleGraph N`), with candidate placement
     locations $\mathcal{L} \subseteq N$, available sensors $\mathcal{V}$, ground set of feasible
     sensor-location assignments $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$, and finite
     orientation action set $\Theta$.
   - For a deployed sensor placement $\mathcal{S} \subseteq \mathcal{Q}$, the defender's pure
     joint orientation space is $I(\mathcal{S}) = (\mathcal{S} \to \Theta)$ with cardinality
     $|I(\mathcal{S})| = |\Theta|^{|\mathcal{S}|}$ (`card_jointOrientations`).
   - Each sensor $q$ has a detection probability
     $p_{\mathrm{detect}, q} \in [p_{\min, q}, p_{\max, q}]$ with
     $0 < p_{\min, q} < p_{\max, q} < 1$ (`SensingModel`), and each pair of orientation
     $\theta \in \Theta$ and intruder path $j \in J$ determines the covered-node count
     $V^q_{\theta j} \in \mathbb{N}$ (specialized to graph walks via `graphWalkCoverageCount`).
2. **Missed detection probability, negative log-likelihood, and zero-sum game
   (`orientationScheduling.tex` §3.1)**:
   - Equation `(1)`:
     $p_{\mathrm{miss}}(i, j) =
      \prod_{q \in \mathcal{S}} (1 - p_{\mathrm{detect}, q})^{V^q_{i_q, j}}$
     (`missedDetectionProb`).
   - Equation `(2)`:
     $-\log(p_{\mathrm{miss}}(i, j)) =
      -\sum_{q \in \mathcal{S}} V^q_{i_q, j} \log(1 - p_{\mathrm{detect}, q})$
     (`neg_log_missedDetectionProb_eq_sum`), together with the strict order equivalence
     $p_{\mathrm{miss}}(i_1, j_1) \le p_{\mathrm{miss}}(i_2, j_2) \iff
      -\log p_{\mathrm{miss}}(i_2, j_2) \le -\log p_{\mathrm{miss}}(i_1, j_1)$
     (`missedDetectionProb_le_iff_neg_log_le`).
   - Payoff matrices $A^{\mathcal{S}}$ (`defenderPayoffMatrix`) and $B^{\mathcal{S}}$
     (`intruderPayoffMatrix`) satisfying $A^{\mathcal{S}} + B^{\mathcal{S}} = 0$, mixed strategy
     simplices $X = \Delta(\mathcal{S} \to \Theta)$ and $Y = \Delta(J)$, expected game payoff
     $x^\top A^{\mathcal{S}} y$ (`expectedGamePayoff`), Definition 1 (`IsZeroSumNashEquilibrium`),
     and Problem 1 (Equation `(3)`): existence of Nash
     equilibrium strategies $(x^\star, y^\star)$ and equality of the equilibrium value
     $v(\mathcal{S}) = x^{\star\top} A^{\mathcal{S}} y^\star =
      \max_{x \in X} \min_{y \in Y} x^\top A^{\mathcal{S}} y =
      \min_{y \in Y} \max_{x \in X} x^\top A^{\mathcal{S}} y$ (`schedulingGameValue`).
3. **Sub-game decomposition, marginalization, and Theorem 1
   (`orientationScheduling.tex` §3.2, Appendix A)**:
   - Equation `(4)`: per-sensor sub-game matrices
     $A^q_{k j} = -V^q_{k j} \log(1 - p_{\mathrm{detect}, q})$ (`subGameMatrix`).
   - Equation `(17)` (`appendix.tex:19-22`):
     $A^{\mathcal{S}}_{i j} = \sum_{q \in \mathcal{S}} A^q_{i_q, j}$
     (`defenderPayoffMatrix_eq_sum_subGameMatrix`).
   - Product mixed strategy $x = \bigotimes_{q \in \mathcal{S}} \sigma^q$ (`productMixedStrategy`)
     and coordinate marginal $\mu_q(x) \in \Delta(\Theta)$ (`marginalStrategy`), satisfying
     $\mu_q(\bigotimes_{s \in \mathcal{S}} \sigma^s) = \sigma^q$
     (`marginalStrategy_productMixedStrategy`) and the marginalization identity
     $x^\top A^{\mathcal{S}} y = \sum_{q \in \mathcal{S}} (\mu_q(x))^\top A^q y$
     (`expectedGamePayoff_eq_sum_marginalStrategy`).
   - **Theorem 1**: both the $\argmin$ best-response
     decomposition (`productMixedStrategy_isMin_of_subGame_isMin`) and the dual $\argmax$
     best-response decomposition used in Line 4 of Algorithm 1
     (`productMixedStrategy_isMax_of_subGame_isMax`).

## Main declarations

- `Papers.arxiv_2606_19695.SensingModel`,
  `Papers.arxiv_2606_19695.SensingModel.ofGraph`,
  `Papers.arxiv_2606_19695.graphWalkCoverageCount`,
  `Papers.arxiv_2606_19695.card_jointOrientations`
- `Papers.arxiv_2606_19695.missedDetectionProb`,
  `Papers.arxiv_2606_19695.neg_log_missedDetectionProb_eq_sum`,
  `Papers.arxiv_2606_19695.missedDetectionProb_le_iff_neg_log_le`
- `Papers.arxiv_2606_19695.defenderPayoffMatrix`,
  `Papers.arxiv_2606_19695.intruderPayoffMatrix`,
  `Papers.arxiv_2606_19695.expectedGamePayoff`,
  `Papers.arxiv_2606_19695.IsZeroSumNashEquilibrium`,
  `Papers.arxiv_2606_19695.matrixGameValue`,
  `Papers.arxiv_2606_19695.schedulingGameValue`,
  `Papers.arxiv_2606_19695.exists_isZeroSumNashEquilibrium_and_value`
- `Papers.arxiv_2606_19695.subGameMatrix`,
  `Papers.arxiv_2606_19695.defenderPayoffMatrix_eq_sum_subGameMatrix`,
  `Papers.arxiv_2606_19695.productMixedStrategy`,
  `Papers.arxiv_2606_19695.marginalStrategy`,
  `Papers.arxiv_2606_19695.marginalStrategy_productMixedStrategy`,
  `Papers.arxiv_2606_19695.expectedGamePayoff_eq_sum_marginalStrategy`,
  `Papers.arxiv_2606_19695.productMixedStrategy_isMin_of_subGame_isMin`,
  `Papers.arxiv_2606_19695.productMixedStrategy_isMax_of_subGame_isMax`

## Source correspondence

- `background.tex` (lines 5–19): environment graph, sensor-location
  ground set $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$, joint orientation space
  $m = |\Theta|^{|\mathcal{S}|}$, sensing model $0 < p_{\min, q} < p_{\max, q} < 1$.
- `orientationScheduling.tex`:
  - Equation `(1)` (lines 7–10), Equation `(2)` (lines 12–15)
  - Definition 1 (*Nash Equilibrium*, lines 24–26), Problem 1
    (Equation `(3)`, lines 30–40)
  - Equation `(4)` (lines 57–61)
  - Theorem 1 (lines 78–87), Appendix A
    (Equation `(17)`, `appendix.tex` lines 3–86)

## Formalization notes

None in the scope of this module (see `Papers/arxiv_2606_19695/EquilibriumSeeking.lean` and
`## Formalization Notes` in `README.md` for Algorithm 1 and Theorem 2).
-/

public section

namespace Papers.arxiv_2606_19695

/-! ### Finite standard-simplex constructor and basic utilities -/

section SimplexHelpers

/-- Construct a probability distribution in `Convexity.StdSimplex ℝ α` on a `Fintype` `α` from a
nonnegative weight function `w : α → ℝ` summing to `1`. -/
noncomputable abbrev mkStdSimplex {α : Type*} [Fintype α] (w : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) : Convexity.StdSimplex ℝ α :=
  GameTheory.mkStdSimplex w hnonneg hsum

/-- Definitional formula for `mkStdSimplex`. -/
theorem mkStdSimplex_def {α : Type*} [Fintype α] (w : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) :
    (mkStdSimplex w hnonneg hsum).weights =
      Finsupp.onFinset Finset.univ w (fun _ _ ↦ Finset.mem_univ _) :=
  GameTheory.mkStdSimplex_def w hnonneg hsum

@[simp, grind =]
theorem weights_mkStdSimplex_apply {α : Type*} [Fintype α] (w : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) (a : α) :
    (mkStdSimplex w hnonneg hsum).weights a = w a :=
  GameTheory.weights_mkStdSimplex_apply w hnonneg hsum a

/-- Normalize a strictly positive weight vector `w : α → ℝ` on a nonempty finite type `α` into a
mixed strategy in `Convexity.StdSimplex ℝ α` via $y(a) = w(a) / \sum_{b} w(b)$. -/
noncomputable abbrev normalizeWeights {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ)
    (hpos : ∀ a, 0 < w a) : Convexity.StdSimplex ℝ α :=
  GameTheory.normalizeWeights w hpos

/-- Definitional formula for `normalizeWeights`. -/
theorem normalizeWeights_def {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ)
    (hpos : ∀ a, 0 < w a) :
    (normalizeWeights w hpos).weights =
      Finsupp.onFinset Finset.univ (fun a ↦ w a / ∑ b : α, w b) (fun _ _ ↦ Finset.mem_univ _) :=
  GameTheory.normalizeWeights_def w hpos

@[simp, grind =]
theorem weights_normalizeWeights_apply {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ)
    (hpos : ∀ a, 0 < w a) (a : α) :
    (normalizeWeights w hpos).weights a = w a / ∑ b : α, w b :=
  GameTheory.weights_normalizeWeights_apply w hpos a

/-- Empirical average $\frac{1}{T} \sum_{t < T} z_t \in \Delta(\alpha)$ of a $T$-step sequence of
mixed strategies $z : \mathbb{N} \to \Delta(\alpha)$ for $T \ge 1$. -/
noncomputable abbrev empiricalStrategy {α : Type*} [Fintype α]
    (z : ℕ → Convexity.StdSimplex ℝ α) {T : ℕ} (hT : 1 ≤ T) :
    Convexity.StdSimplex ℝ α :=
  GameTheory.empiricalStrategy z hT

/-- Definitional formula for `empiricalStrategy`. -/
theorem empiricalStrategy_def {α : Type*} [Fintype α]
    (z : ℕ → Convexity.StdSimplex ℝ α) {T : ℕ} (hT : 1 ≤ T) :
    (empiricalStrategy z hT).weights =
      Finsupp.onFinset Finset.univ
        (fun a ↦ (∑ t ∈ Finset.range T, (z t).weights a) / (T : ℝ))
        (fun _ _ ↦ Finset.mem_univ _) :=
  GameTheory.empiricalStrategy_def z hT

@[simp, grind =]
theorem weights_empiricalStrategy_apply {α : Type*} [Fintype α]
    (z : ℕ → Convexity.StdSimplex ℝ α) {T : ℕ} (hT : 1 ≤ T) (a : α) :
    (empiricalStrategy z hT).weights a =
      (∑ t ∈ Finset.range T, (z t).weights a) / (T : ℝ) :=
  GameTheory.weights_empiricalStrategy_apply z hT a

end SimplexHelpers

/-! ### Section 2: Environment, defender, sensing model, and intruder -/

section BackgroundAndSensingModel

/-- For a deployed sensor set $\mathcal{S} \subseteq \mathcal{Q}$ and orientation space $\Theta$,
the defender's joint pure orientation strategy space $I(\mathcal{S}) = (\mathcal{S} \to \Theta)$ has
cardinality $|\Theta|^{|\mathcal{S}|}$ (`background.tex:11`). -/
theorem card_jointOrientations {Q Θ : Type*} [DecidableEq Q] [Fintype Θ] (S : Finset Q) :
    Fintype.card (S → Θ) = (Fintype.card Θ) ^ S.card := by
  simp

/-- Given an environment graph $G = (N, E)$ (`SimpleGraph N`), a sensor coverage map
`coveredRegions : Q → Θ → Finset N` assigning to each sensor $q \in \mathcal{Q}$ and orientation
$\theta \in \Theta$ the finite set of covered nodes in $N$, and a family of intruder walks
`pathWalk : ∀ j : J, G.Walk (orig j) (dest j)`, the graph-induced coverage count $V^q_{\theta j}$ is
the number of distinct environment nodes covered by sensor $q$ under orientation $\theta$ that lie
on intruder path $j$ (`background.tex:5-15`, `orientationScheduling.tex:6`). -/
@[expose] def graphWalkCoverageCount {N Q Θ J : Type*} [DecidableEq N] (G : SimpleGraph N)
    (coveredRegions : Q → Θ → Finset N) {orig dest : J → N}
    (pathWalk : ∀ j : J, G.Walk (orig j) (dest j)) (q : Q) (θ : Θ) (j : J) : ℕ :=
  ((coveredRegions q θ).filter (fun v ↦ v ∈ (pathWalk j).support)).card

/-- Definitional formula for `graphWalkCoverageCount`. -/
theorem graphWalkCoverageCount_def {N Q Θ J : Type*} [DecidableEq N] (G : SimpleGraph N)
    (coveredRegions : Q → Θ → Finset N) {orig dest : J → N}
    (pathWalk : ∀ j : J, G.Walk (orig j) (dest j)) (q : Q) (θ : Θ) (j : J) :
    graphWalkCoverageCount G coveredRegions pathWalk q θ j =
      ((coveredRegions q θ).filter (fun v ↦ v ∈ (pathWalk j).support)).card :=
  rfl

/-- `graphWalkCoverageCount` never exceeds the total number of regions covered by sensor $q$ in
orientation $\theta$. -/
theorem graphWalkCoverageCount_le_card {N Q Θ J : Type*} [DecidableEq N] (G : SimpleGraph N)
    (coveredRegions : Q → Θ → Finset N) {orig dest : J → N}
    (pathWalk : ∀ j : J, G.Walk (orig j) (dest j)) (q : Q) (θ : Θ) (j : J) :
    graphWalkCoverageCount G coveredRegions pathWalk q θ j ≤ (coveredRegions q θ).card :=
  Finset.card_filter_le _ _

/-- **Intrusion Detection Sensing Model (`background.tex:11-15`)**: over a candidate sensor-location
ground set `Q`, orientation action space `Θ`, and admissible intruder path space `J`, each sensor
$q \in Q$ has a detection probability $p_{\mathrm{detect}}(q) \in [p_{\min}(q), p_{\max}(q)]$
satisfying $0 < p_{\min}(q) < p_{\max}(q) < 1$ and an integer coverage count
$V^q_{k j} \in \mathbb{N}$ of nodes covered by sensor $q$ in orientation $\theta_k \in \Theta$ along
intruder path $j \in J$. -/
@[ext]
structure SensingModel (Q Θ J : Type*) where
  /-- Lower detection probability bound $p_{\min, q}$ for each sensor $q \in Q$. -/
  pMin : Q → ℝ
  /-- Upper detection probability bound $p_{\max, q}$ for each sensor $q \in Q$. -/
  pMax : Q → ℝ
  /-- Realized probability of detection $p_{\mathrm{detect}, q}$ for each sensor $q \in Q$. -/
  pDetect : Q → ℝ
  /-- Number of covered nodes $V^q_{k j} \in \mathbb{N}$ for sensor $q \in Q$, orientation
  $k \in \Theta$, and intruder path $j \in J$. -/
  coverageCount : Q → Θ → J → ℕ
  /-- Positivity $0 < p_{\min, q}$. -/
  pMin_pos : ∀ q, 0 < pMin q
  /-- Strict interval separation $p_{\min, q} < p_{\max, q}$. -/
  pMin_lt_pMax : ∀ q, pMin q < pMax q
  /-- Imperfect sensing upper bound $p_{\max, q} < 1$. -/
  pMax_lt_one : ∀ q, pMax q < 1
  /-- Lower interval membership $p_{\min, q} \le p_{\mathrm{detect}, q}$. -/
  pMin_le_pDetect : ∀ q, pMin q ≤ pDetect q
  /-- Upper interval membership $p_{\mathrm{detect}, q} \le p_{\max, q}$. -/
  pDetect_le_pMax : ∀ q, pDetect q ≤ pMax q

/-- Construct a `SensingModel Q Θ J` directly from an environment graph $G = (N, E)$, a sensor
coverage map `coveredRegions : Q → Θ → Finset N`, and a family of intruder walks
`pathWalk : ∀ j : J, G.Walk (orig j) (dest j)`, setting
`coverageCount := graphWalkCoverageCount G coveredRegions pathWalk`
(`background.tex:5-15`). -/
@[expose] def SensingModel.ofGraph {N Q Θ J : Type*} [DecidableEq N] (G : SimpleGraph N)
    (coveredRegions : Q → Θ → Finset N) {orig dest : J → N}
    (pathWalk : ∀ j : J, G.Walk (orig j) (dest j))
    (pMin pMax pDetect : Q → ℝ)
    (pMin_pos : ∀ q, 0 < pMin q)
    (pMin_lt_pMax : ∀ q, pMin q < pMax q)
    (pMax_lt_one : ∀ q, pMax q < 1)
    (pMin_le_pDetect : ∀ q, pMin q ≤ pDetect q)
    (pDetect_le_pMax : ∀ q, pDetect q ≤ pMax q) : SensingModel Q Θ J where
  pMin := pMin
  pMax := pMax
  pDetect := pDetect
  coverageCount := graphWalkCoverageCount G coveredRegions pathWalk
  pMin_pos := pMin_pos
  pMin_lt_pMax := pMin_lt_pMax
  pMax_lt_one := pMax_lt_one
  pMin_le_pDetect := pMin_le_pDetect
  pDetect_le_pMax := pDetect_le_pMax

@[simp]
theorem SensingModel.coverageCount_ofGraph {N Q Θ J : Type*} [DecidableEq N] (G : SimpleGraph N)
    (coveredRegions : Q → Θ → Finset N) {orig dest : J → N}
    (pathWalk : ∀ j : J, G.Walk (orig j) (dest j))
    (pMin pMax pDetect : Q → ℝ)
    (pMin_pos : ∀ q, 0 < pMin q)
    (pMin_lt_pMax : ∀ q, pMin q < pMax q)
    (pMax_lt_one : ∀ q, pMax q < 1)
    (pMin_le_pDetect : ∀ q, pMin q ≤ pDetect q)
    (pDetect_le_pMax : ∀ q, pDetect q ≤ pMax q) :
    (SensingModel.ofGraph G coveredRegions pathWalk pMin pMax pDetect
      pMin_pos pMin_lt_pMax pMax_lt_one pMin_le_pDetect pDetect_le_pMax).coverageCount =
      graphWalkCoverageCount G coveredRegions pathWalk :=
  rfl

variable {Q Θ J : Type*}

/-- Every sensor's detection probability $p_{\mathrm{detect}, q}$ is strictly positive. -/
theorem SensingModel.pDetect_pos (M : SensingModel Q Θ J) (q : Q) :
    0 < M.pDetect q :=
  (M.pMin_pos q).trans_le (M.pMin_le_pDetect q)

/-- Every sensor's detection probability $p_{\mathrm{detect}, q}$ is strictly less than $1$. -/
theorem SensingModel.pDetect_lt_one (M : SensingModel Q Θ J) (q : Q) :
    M.pDetect q < 1 :=
  (M.pDetect_le_pMax q).trans_lt (M.pMax_lt_one q)

/-- The per-visit missed detection probability $1 - p_{\mathrm{detect}, q}$ is strictly positive. -/
theorem SensingModel.one_sub_pDetect_pos (M : SensingModel Q Θ J) (q : Q) :
    0 < 1 - M.pDetect q :=
  sub_pos.mpr (M.pDetect_lt_one q)

/-- The per-visit missed detection probability $1 - p_{\mathrm{detect}, q}$ is strictly less than
$1$. -/
theorem SensingModel.one_sub_pDetect_lt_one (M : SensingModel Q Θ J) (q : Q) :
    1 - M.pDetect q < 1 :=
  sub_lt_self 1 (M.pDetect_pos q)

/-- Because $0 < 1 - p_{\mathrm{detect}, q} < 1$, we have $\log(1 - p_{\mathrm{detect}, q}) < 0$. -/
theorem SensingModel.log_one_sub_pDetect_neg (M : SensingModel Q Θ J) (q : Q) :
    Real.log (1 - M.pDetect q) < 0 :=
  Real.log_neg (M.one_sub_pDetect_pos q) (M.one_sub_pDetect_lt_one q)

/-- The single-node detection log-weight $-\log(1 - p_{\mathrm{detect}, q})$ is strictly
positive. -/
theorem SensingModel.neg_log_one_sub_pDetect_pos (M : SensingModel Q Θ J) (q : Q) :
    0 < -Real.log (1 - M.pDetect q) :=
  neg_pos.mpr (M.log_one_sub_pDetect_neg q)

end BackgroundAndSensingModel

/-! ### Section 3.1: Missed detection probability, negative log-likelihood, and zero-sum game -/

section SchedulingGameFormulation

variable {Q Θ J : Type*}

/-- **Overall probability of missed detection (Equation `(1)`,
`orientationScheduling.tex:8-10`)**: for a deployed sensor placement $\mathcal{S} \subseteq Q$, a
joint pure orientation strategy $i : \mathcal{S} \to \Theta$, and an intruder path $j \in J$,
$$p_{\mathrm{miss}}(i, j) = \prod_{q \in \mathcal{S}} (1 - p_{\mathrm{detect}, q})^{V^q_{i_q, j}}.$$
-/
@[expose] def missedDetectionProb (M : SensingModel Q Θ J) (S : Finset Q) (i : S → Θ) (j : J) :
    ℝ :=
  ∏ q : S, (1 - M.pDetect q.1) ^ (M.coverageCount q.1 (i q) j)

/-- Definitional formula for `missedDetectionProb`. -/
theorem missedDetectionProb_def (M : SensingModel Q Θ J) (S : Finset Q) (i : S → Θ) (j : J) :
    missedDetectionProb M S i j =
      ∏ q : S, (1 - M.pDetect q.1) ^ (M.coverageCount q.1 (i q) j) :=
  rfl

/-- `missedDetectionProb M S i j` is strictly positive for every pure profile $(i, j)$. -/
theorem missedDetectionProb_pos (M : SensingModel Q Θ J) (S : Finset Q) (i : S → Θ) (j : J) :
    0 < missedDetectionProb M S i j :=
  Finset.prod_pos fun q _ ↦ pow_pos (M.one_sub_pDetect_pos q.1) _

/-- **Equation `(4)` (`orientationScheduling.tex:57-61`)**: the sub-game
payoff matrix $A^q \in \mathbb{R}^{\Theta \times J}$ associated with sensor $q \in Q$ in isolation,
with entries
$$A^q_{k j} = -V^q_{k j} \log(1 - p_{\mathrm{detect}, q}).$$ -/
@[expose] noncomputable def subGameMatrix (M : SensingModel Q Θ J) (q : Q) (k : Θ) (j : J) : ℝ :=
  -(M.coverageCount q k j : ℝ) * Real.log (1 - M.pDetect q)

/-- Definitional formula for `subGameMatrix`. -/
theorem subGameMatrix_def (M : SensingModel Q Θ J) (q : Q) (k : Θ) (j : J) :
    subGameMatrix M q k j = -(M.coverageCount q k j : ℝ) * Real.log (1 - M.pDetect q) :=
  rfl

/-- Every entry $A^q_{k j}$ of a per-sensor sub-game matrix is nonnegative
(Equation `(19)`, `appendix.tex:428-433`). -/
theorem subGameMatrix_nonneg (M : SensingModel Q Θ J) (q : Q) (k : Θ) (j : J) :
    0 ≤ subGameMatrix M q k j := by
  have h1 : 0 ≤ (M.coverageCount q k j : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ -Real.log (1 - M.pDetect q) := (M.neg_log_one_sub_pDetect_pos q).le
  calc
    0 ≤ (M.coverageCount q k j : ℝ) * (-Real.log (1 - M.pDetect q)) := mul_nonneg h1 h2
    _ = subGameMatrix M q k j := by rw [subGameMatrix_def]; ring

/-- **Defender's game payoff matrix $A^{\mathcal{S}}$ (`orientationScheduling.tex:18`)**:
$$A^{\mathcal{S}}_{i j} = -\log(p_{\mathrm{miss}}(i, j)).$$ -/
@[expose] noncomputable def defenderPayoffMatrix (M : SensingModel Q Θ J) (S : Finset Q)
    (i : S → Θ) (j : J) : ℝ :=
  -Real.log (missedDetectionProb M S i j)

/-- Definitional formula for `defenderPayoffMatrix`. -/
theorem defenderPayoffMatrix_def (M : SensingModel Q Θ J) (S : Finset Q)
    (i : S → Θ) (j : J) :
    defenderPayoffMatrix M S i j = -Real.log (missedDetectionProb M S i j) :=
  rfl

/-- **Intruder's game payoff matrix $B^{\mathcal{S}}$ (`orientationScheduling.tex:18`)**:
$$B^{\mathcal{S}}_{i j} = \log(p_{\mathrm{miss}}(i, j)).$$ -/
@[expose] noncomputable def intruderPayoffMatrix (M : SensingModel Q Θ J) (S : Finset Q)
    (i : S → Θ) (j : J) : ℝ :=
  Real.log (missedDetectionProb M S i j)

/-- Definitional formula for `intruderPayoffMatrix`. -/
theorem intruderPayoffMatrix_def (M : SensingModel Q Θ J) (S : Finset Q)
    (i : S → Θ) (j : J) :
    intruderPayoffMatrix M S i j = Real.log (missedDetectionProb M S i j) :=
  rfl

/-- **Zero-sum identity (`orientationScheduling.tex:18`)**:
$A^{\mathcal{S}}_{i j} + B^{\mathcal{S}}_{i j} = 0$ for every pure strategy pair $(i, j)$. -/
@[simp, grind =]
theorem defenderPayoffMatrix_add_intruderPayoffMatrix (M : SensingModel Q Θ J) (S : Finset Q)
    (i : S → Θ) (j : J) :
    defenderPayoffMatrix M S i j + intruderPayoffMatrix M S i j = 0 :=
  neg_add_cancel (Real.log (missedDetectionProb M S i j))

/-- **Equation `(2)` (`orientationScheduling.tex:12-15`)**: negative
log-likelihood representation of the probability of missed detection:
$$-\log(p_{\mathrm{miss}}(i, j)) =
  -\sum_{q \in \mathcal{S}} V^q_{i_q, j} \log(1 - p_{\mathrm{detect}, q}).$$ -/
theorem neg_log_missedDetectionProb_eq_sum (M : SensingModel Q Θ J) (S : Finset Q)
    (i : S → Θ) (j : J) :
    -Real.log (missedDetectionProb M S i j) =
      -∑ q : S, (M.coverageCount q.1 (i q) j : ℝ) * Real.log (1 - M.pDetect q.1) := by
  rw [missedDetectionProb_def, Real.log_prod]
  · congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Real.log_pow]
  · intro q _
    exact (pow_pos (M.one_sub_pDetect_pos q.1) _).ne'

/-- **Equation `(17)` (`appendix.tex:19-22`)**: the entries of the
overall defender payoff matrix $A^{\mathcal{S}}$ decompose additively across the per-sensor
sub-game matrices $A^q$:
$$A^{\mathcal{S}}_{i j} = \sum_{q \in \mathcal{S}} A^q_{i_q, j}.$$ -/
theorem defenderPayoffMatrix_eq_sum_subGameMatrix (M : SensingModel Q Θ J) (S : Finset Q)
    (i : S → Θ) (j : J) :
    defenderPayoffMatrix M S i j = ∑ q : S, subGameMatrix M q.1 (i q) j := by
  rw [defenderPayoffMatrix_def M, neg_log_missedDetectionProb_eq_sum M, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [subGameMatrix_def M]
  ring

/-- Every entry of the defender payoff matrix $A^{\mathcal{S}}$ is nonnegative. -/
theorem defenderPayoffMatrix_nonneg (M : SensingModel Q Θ J) (S : Finset Q)
    (i : S → Θ) (j : J) :
    0 ≤ defenderPayoffMatrix M S i j := by
  rw [defenderPayoffMatrix_eq_sum_subGameMatrix]
  exact Finset.sum_nonneg fun q _ ↦ subGameMatrix_nonneg M q.1 (i q) j

/-- `missedDetectionProb M S i j` is at most $1$ for every pure profile $(i, j)$. -/
theorem missedDetectionProb_le_one (M : SensingModel Q Θ J) (S : Finset Q) (i : S → Θ) (j : J) :
    missedDetectionProb M S i j ≤ 1 := by
  have h := defenderPayoffMatrix_nonneg M S i j
  rw [defenderPayoffMatrix_def, neg_nonneg] at h
  exact (Real.log_nonpos_iff (missedDetectionProb_pos M S i j).le).mp h

/-- **Equivalence of minimizing $p_{\mathrm{miss}}$ and maximizing $-\log p_{\mathrm{miss}}$
(`orientationScheduling.tex:16`)**: for any two pure strategy pairs $(i_1, j_1)$ and $(i_2, j_2)$,
$p_{\mathrm{miss}}(i_1, j_1) \le p_{\mathrm{miss}}(i_2, j_2)$ if and only if
$A^{\mathcal{S}}_{i_2, j_2} \le A^{\mathcal{S}}_{i_1, j_1}$. -/
theorem missedDetectionProb_le_iff_neg_log_le (M : SensingModel Q Θ J) (S : Finset Q)
    (i₁ i₂ : S → Θ) (j₁ j₂ : J) :
    missedDetectionProb M S i₁ j₁ ≤ missedDetectionProb M S i₂ j₂ ↔
      defenderPayoffMatrix M S i₂ j₂ ≤ defenderPayoffMatrix M S i₁ j₁ := by
  rw [defenderPayoffMatrix_def, defenderPayoffMatrix_def, neg_le_neg_iff]
  exact (Real.log_le_log_iff (missedDetectionProb_pos M S i₁ j₁)
    (missedDetectionProb_pos M S i₂ j₂)).symm

/-- Expected bilinear payoff $x^\top A y = \sum_{i \in I} \sum_{j \in J} x_i A_{i j} y_j$ of a
zero-sum matrix game $A : I \to J \to \mathbb{R}$ for defender mixed strategy
$x \in \Delta(I)$ and intruder mixed strategy $y \in \Delta(J)$
(`orientationScheduling.tex:22`). -/
@[expose] noncomputable def expectedGamePayoff {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I) (y : Convexity.StdSimplex ℝ J) : ℝ :=
  GameTheory.matrixBilinearPayoff A x y

/-- Definitional formula for `expectedGamePayoff`. -/
theorem expectedGamePayoff_def {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I) (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff A x y = ∑ i : I, ∑ j : J, x.weights i * A i j * y.weights j :=
  rfl

/-- Swapping the players in `expectedGamePayoff` equals
`matrixBilinearPayoff (Function.swap A) y x`. -/
theorem expectedGamePayoff_eq_matrixBilinearPayoff_swap {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I) (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff A x y = GameTheory.matrixBilinearPayoff (Function.swap A) y x := by
  rw [expectedGamePayoff_def, GameTheory.matrixBilinearPayoff_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [Function.swap]
  ring

/-- Evaluating `expectedGamePayoff` at a pure defender strategy `StdSimplex.single i` gives
$\sum_{j \in J} A_{i j} y_j$. -/
@[simp, grind =]
theorem expectedGamePayoff_single_left {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (i : I) (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff A (Convexity.StdSimplex.single i) y = ∑ j : J, A i j * y.weights j :=
  GameTheory.matrixBilinearPayoff_single_left A i y

/-- Evaluating `expectedGamePayoff` at a pure intruder strategy `StdSimplex.single j` gives
$\sum_{i \in I} x_i A_{i j}$. -/
@[simp, grind =]
theorem expectedGamePayoff_single_right {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I) (j : J) :
    expectedGamePayoff A x (Convexity.StdSimplex.single j) = ∑ i : I, x.weights i * A i j :=
  GameTheory.matrixBilinearPayoff_single_right A x j

/-- **Definition 1 (`Nash Equilibrium (NE)`, `orientationScheduling.tex:24-26`)**: a pair of mixed
strategies $(x^\star, y^\star) \in \Delta(I) \times \Delta(J)$ is a Nash equilibrium of the
zero-sum game with payoff matrix $A : I \to J \to \mathbb{R}$ (where the defender $x$ maximizes
and the intruder $y$ minimizes) if
$$x^\top A y^\star \le x^{\star\top} A y^\star \quad \text{and} \quad
  x^{\star\top} A y^\star \le x^{\star\top} A y,
  \qquad \forall x \in \Delta(I), \; \forall y \in \Delta(J).$$
-/
@[expose] def IsZeroSumNashEquilibrium {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (xStar : Convexity.StdSimplex ℝ I)
    (yStar : Convexity.StdSimplex ℝ J) : Prop :=
  (∀ x : Convexity.StdSimplex ℝ I,
      expectedGamePayoff A x yStar ≤ expectedGamePayoff A xStar yStar) ∧
    (∀ y : Convexity.StdSimplex ℝ J,
      expectedGamePayoff A xStar yStar ≤ expectedGamePayoff A xStar y)

/-- Definitional formula for `IsZeroSumNashEquilibrium`. -/
theorem isZeroSumNashEquilibrium_def {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (xStar : Convexity.StdSimplex ℝ I) (yStar : Convexity.StdSimplex ℝ J) :
    IsZeroSumNashEquilibrium A xStar yStar =
      ((∀ x : Convexity.StdSimplex ℝ I,
          expectedGamePayoff A x yStar ≤ expectedGamePayoff A xStar yStar) ∧
        (∀ y : Convexity.StdSimplex ℝ J,
          expectedGamePayoff A xStar yStar ≤ expectedGamePayoff A xStar y)) :=
  rfl

@[simp, grind =]
theorem isZeroSumNashEquilibrium_iff {I J : Type*} [Fintype I] [Fintype J]
    {A : I → J → ℝ} {xStar : Convexity.StdSimplex ℝ I} {yStar : Convexity.StdSimplex ℝ J} :
    IsZeroSumNashEquilibrium A xStar yStar ↔
      (∀ x : Convexity.StdSimplex ℝ I,
          expectedGamePayoff A x yStar ≤ expectedGamePayoff A xStar yStar) ∧
        (∀ y : Convexity.StdSimplex ℝ J,
          expectedGamePayoff A xStar yStar ≤ expectedGamePayoff A xStar y) :=
  Iff.rfl

/-- `IsZeroSumNashEquilibrium A xStar yStar` is equivalent to `(yStar, xStar)` being a saddle point
of `matrixBilinearPayoff (Function.swap A)`. -/
theorem isZeroSumNashEquilibrium_iff_isSaddlePointOn_swap {I J : Type*} [Fintype I] [Fintype J]
    {A : I → J → ℝ} {xStar : Convexity.StdSimplex ℝ I} {yStar : Convexity.StdSimplex ℝ J} :
    IsZeroSumNashEquilibrium A xStar yStar ↔
      IsSaddlePointOn Set.univ Set.univ
        (GameTheory.matrixBilinearPayoff (Function.swap A)) yStar xStar := by
  constructor
  · rintro ⟨hx, hy⟩ y _ x _
    rw [← expectedGamePayoff_eq_matrixBilinearPayoff_swap,
      ← expectedGamePayoff_eq_matrixBilinearPayoff_swap]
    exact (hx x).trans (hy y)
  · intro hs
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have h := hs yStar (Set.mem_univ _) x (Set.mem_univ _)
      rwa [← expectedGamePayoff_eq_matrixBilinearPayoff_swap,
        ← expectedGamePayoff_eq_matrixBilinearPayoff_swap] at h
    · have h := hs y (Set.mem_univ _) xStar (Set.mem_univ _)
      rwa [← expectedGamePayoff_eq_matrixBilinearPayoff_swap,
        ← expectedGamePayoff_eq_matrixBilinearPayoff_swap] at h

/-- **Optimal game value (NE value)
$v(A) = \max_{x \in \Delta(I)} \min_{y \in \Delta(J)} x^\top A y$
(`orientationScheduling.tex:25,35-39`, `appendix.tex:368-370`)**: formulated via `sSup` and `sInf`
over the mixed strategy simplices. -/
@[expose] noncomputable def matrixGameValue {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) : ℝ :=
  sSup ((fun x : Convexity.StdSimplex ℝ I ↦
    sInf ((fun y : Convexity.StdSimplex ℝ J ↦ expectedGamePayoff A x y) '' Set.univ)) '' Set.univ)

/-- Definitional formula for `matrixGameValue`. -/
theorem matrixGameValue_def {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℝ) :
    matrixGameValue A =
      sSup ((fun x : Convexity.StdSimplex ℝ I ↦
        sInf ((fun y : Convexity.StdSimplex ℝ J ↦ expectedGamePayoff A x y) '' Set.univ)) ''
          Set.univ) :=
  rfl

/-- `matrixGameValue A` coincides with `GameTheory.maximinValue` of the transposed matrix
`Function.swap A`. -/
theorem matrixGameValue_eq_maximinValue_swap {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) :
    matrixGameValue A =
      GameTheory.maximinValue Set.univ Set.univ
        (GameTheory.matrixBilinearPayoff (Function.swap A)) := by
  rw [matrixGameValue_def, GameTheory.maximinValue_def]
  simp_rw [← expectedGamePayoff_eq_matrixBilinearPayoff_swap]

/-- **Existence of Nash Equilibrium and value equality for Problem 1 (Equation `(3)`,
`orientationScheduling.tex:30-40`)**: every finite zero-sum matrix game
$A : I \to J \to \mathbb{R}$ over nonempty finite strategy sets $I, J$ admits a Nash equilibrium
$(x^\star, y^\star) \in \Delta(I) \times \Delta(J)$, and every Nash equilibrium attains the optimal
game value
$$v(A) = x^{\star\top} A y^\star = \max_{x \in \Delta(I)} \min_{y \in \Delta(J)} x^\top A y
  = \min_{y \in \Delta(J)} \max_{x \in \Delta(I)} x^\top A y.$$ -/
theorem exists_isZeroSumNashEquilibrium_and_value {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (A : I → J → ℝ) :
    ∃ xStar : Convexity.StdSimplex ℝ I, ∃ yStar : Convexity.StdSimplex ℝ J,
      IsZeroSumNashEquilibrium A xStar yStar ∧
        matrixGameValue A = expectedGamePayoff A xStar yStar := by
  obtain ⟨yStar, xStar, hsaddle, hval₁, _⟩ :=
    GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff (Function.swap A)
  refine ⟨xStar, yStar, isZeroSumNashEquilibrium_iff_isSaddlePointOn_swap.mpr hsaddle, ?_⟩
  rw [matrixGameValue_eq_maximinValue_swap, hval₁,
    ← expectedGamePayoff_eq_matrixBilinearPayoff_swap]

/-- **Minimax equality for finite zero-sum matrix games (`orientationScheduling.tex:30-40`)**:
$$\max_{x \in \Delta(I)} \min_{y \in \Delta(J)} x^\top A y =
  \min_{y \in \Delta(J)} \max_{x \in \Delta(I)} x^\top A y.$$ -/
theorem matrixGameValue_eq_minimaxValue {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (A : I → J → ℝ) :
    matrixGameValue A =
      sInf ((fun y : Convexity.StdSimplex ℝ J ↦
        sSup ((fun x : Convexity.StdSimplex ℝ I ↦ expectedGamePayoff A x y) '' Set.univ)) ''
          Set.univ) := by
  rw [matrixGameValue_eq_maximinValue_swap, GameTheory.vonNeumann_minimax,
    GameTheory.minimaxValue_def]
  simp_rw [← expectedGamePayoff_eq_matrixBilinearPayoff_swap]

/-- At any Nash equilibrium $(x^\star, y^\star)$ of $A$, the equilibrium payoff
$x^{\star\top} A y^\star$ equals `matrixGameValue A`. -/
theorem matrixGameValue_eq_of_isZeroSumNashEquilibrium {I J : Type*} [Fintype I] [Fintype J]
    {A : I → J → ℝ} {xStar : Convexity.StdSimplex ℝ I} {yStar : Convexity.StdSimplex ℝ J}
    (hNE : IsZeroSumNashEquilibrium A xStar yStar) :
    matrixGameValue A = expectedGamePayoff A xStar yStar := by
  have hsaddle := isZeroSumNashEquilibrium_iff_isSaddlePointOn_swap.mp hNE
  rw [matrixGameValue_eq_maximinValue_swap,
    (GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn hsaddle).1,
    ← expectedGamePayoff_eq_matrixBilinearPayoff_swap]

/-- For any defender mixed strategy $x \in \Delta(I)$, its worst-case expected payoff against the
intruder reduces to the minimum over pure intruder paths $j \in J$ and never exceeds the game value
$v(A)$ (`orientationScheduling.tex:42`). -/
theorem inf_expectedGamePayoff_le_matrixGameValue {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (A : I → J → ℝ) (x : Convexity.StdSimplex ℝ I) :
    sInf ((fun y : Convexity.StdSimplex ℝ J ↦ expectedGamePayoff A x y) '' Set.univ) =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i : I, x.weights i * A i j) ∧
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i : I, x.weights i * A i j) ≤
      matrixGameValue A := by
  have hred :
      sInf ((fun y : Convexity.StdSimplex ℝ J ↦ expectedGamePayoff A x y) '' Set.univ) =
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ i : I, x.weights i * A i j) := by
    simp_rw [expectedGamePayoff_eq_matrixBilinearPayoff_swap]
    rw [GameTheory.sInf_matrixBilinearPayoff_eq_inf' (Function.swap A) x]
    congr 1
    ext j
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [Function.swap]
    ring
  refine ⟨hred, ?_⟩
  obtain ⟨xStar, yStar, hNE, hval⟩ := exists_isZeroSumNashEquilibrium_and_value A
  rw [hval]
  calc
    Finset.univ.inf' Finset.univ_nonempty (fun j' ↦ ∑ i : I, x.weights i * A i j')
        = ∑ j : J,
            (Finset.univ.inf' Finset.univ_nonempty (fun j' ↦ ∑ i : I, x.weights i * A i j')) *
              yStar.weights j := by
          rw [← Finset.mul_sum, yStar.total_of_fintype, mul_one]
    _ ≤ ∑ j : J, (∑ i : I, x.weights i * A i j) * yStar.weights j :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              (Finset.inf'_le (fun j' ↦ ∑ i : I, x.weights i * A i j') (Finset.mem_univ j))
              (yStar.weights_nonneg j)
    _ = expectedGamePayoff A x yStar := by
          rw [expectedGamePayoff_def, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
    _ ≤ expectedGamePayoff A xStar yStar := hNE.1 x

/-- For any intruder mixed strategy $y \in \Delta(J)$, the defender's best-response expected payoff
against $y$ reduces to the maximum over pure defender strategies $i \in I$ and is at least the game
value $v(A)$. -/
theorem matrixGameValue_le_sup_expectedGamePayoff {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (A : I → J → ℝ) (y : Convexity.StdSimplex ℝ J) :
    sSup ((fun x : Convexity.StdSimplex ℝ I ↦ expectedGamePayoff A x y) '' Set.univ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : J, A i j * y.weights j) ∧
    matrixGameValue A ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : J, A i j * y.weights j) := by
  have hred :
      sSup ((fun x : Convexity.StdSimplex ℝ I ↦ expectedGamePayoff A x y) '' Set.univ) =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : J, A i j * y.weights j) := by
    simp_rw [expectedGamePayoff_eq_matrixBilinearPayoff_swap]
    rw [GameTheory.sSup_matrixBilinearPayoff_eq_sup' (Function.swap A) y]
    congr 1
    ext i
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [Function.swap]
    ring
  refine ⟨hred, ?_⟩
  obtain ⟨xStar, yStar, hNE, hval⟩ := exists_isZeroSumNashEquilibrium_and_value A
  rw [hval]
  calc
    expectedGamePayoff A xStar yStar ≤ expectedGamePayoff A xStar y := hNE.2 y
    _ = ∑ i : I, xStar.weights i * (∑ j : J, A i j * y.weights j) := by
          rw [expectedGamePayoff_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ i : I, xStar.weights i *
          Finset.univ.sup' Finset.univ_nonempty (fun i' ↦ ∑ j : J, A i' j * y.weights j) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun i' ↦ ∑ j : J, A i' j * y.weights j) (Finset.mem_univ i))
              (xStar.weights_nonneg i)
    _ = Finset.univ.sup' Finset.univ_nonempty (fun i' ↦ ∑ j : J, A i' j * y.weights j) := by
          rw [← Finset.sum_mul, xStar.total_of_fintype, one_mul]

/-- **Optimal game value $v(\mathcal{S})$ of the `OrientationScheduling` problem
(Problem 1, `orientationScheduling.tex:30-40`)**: the Nash equilibrium
value of the zero-sum scheduling game with payoff matrix $A^{\mathcal{S}}$ induced by deployed
sensor placement $\mathcal{S} \subseteq \mathcal{Q}$. -/
@[expose] noncomputable def schedulingGameValue [DecidableEq Q] [Fintype Θ] [Fintype J]
    (M : SensingModel Q Θ J) (S : Finset Q) : ℝ :=
  matrixGameValue (defenderPayoffMatrix M S)

/-- Definitional formula for `schedulingGameValue`. -/
theorem schedulingGameValue_def [DecidableEq Q] [Fintype Θ] [Fintype J]
    (M : SensingModel Q Θ J) (S : Finset Q) :
    schedulingGameValue M S = matrixGameValue (defenderPayoffMatrix M S) :=
  rfl

end SchedulingGameFormulation

/-! ### Section 3.2 & Appendix A: Distributed best-response decomposition (Theorem 1) -/

section DistributedBestResponse

variable {Q Θ J : Type*} [DecidableEq Q] [Fintype Θ] [Fintype J]

/-- **Product mixed strategy $x = \bigotimes_{q \in \mathcal{S}} \sigma^q$
(`orientationScheduling.tex:69-70`, `appendix.tex:30`)**: given per-sensor orientation distributions
$\sigma^q \in \Delta(\Theta)$ for each $q \in \mathcal{S}$, the product distribution on
$I(\mathcal{S}) = (\mathcal{S} \to \Theta)$ assigns probability
$x(i) = \prod_{q \in \mathcal{S}} \sigma^q(i_q)$ to each joint orientation
$i : \mathcal{S} \to \Theta$. -/
@[expose] noncomputable def productMixedStrategy {S : Finset Q}
    (σ : S → Convexity.StdSimplex ℝ Θ) : Convexity.StdSimplex ℝ (S → Θ) :=
  mkStdSimplex (fun i : S → Θ ↦ ∏ q : S, (σ q).weights (i q))
    (fun i ↦ Finset.prod_nonneg fun q _ ↦ (σ q).weights_nonneg (i q))
    (by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun q _ ↦ (σ q).total_of_fintype)

/-- Definitional formula for `productMixedStrategy`. -/
theorem productMixedStrategy_def {S : Finset Q}
    (σ : S → Convexity.StdSimplex ℝ Θ) :
    (productMixedStrategy σ).weights =
      Finsupp.onFinset Finset.univ
        (fun i : S → Θ ↦ ∏ q : S, (σ q).weights (i q))
        (fun _ _ ↦ Finset.mem_univ _) :=
  rfl

@[simp, grind =]
theorem weights_productMixedStrategy_apply {S : Finset Q}
    (σ : S → Convexity.StdSimplex ℝ Θ) (i : S → Θ) :
    (productMixedStrategy σ).weights i = ∏ q : S, (σ q).weights (i q) :=
  rfl

/-- **Coordinate marginal distribution $\mu_q(x) \in \Delta(\Theta)$
(`appendix.tex:37-41`)**: for a joint mixed strategy $x \in \Delta(\mathcal{S} \to \Theta)$ and a
deployed sensor $q \in \mathcal{S}$,
$$\mu_q(x)(\theta) = \sum_{i \in \Theta^{\mathcal{S}} : i_q = \theta} x(i).$$ -/
@[expose] noncomputable def marginalStrategy {S : Finset Q} [DecidableEq Θ]
    (x : Convexity.StdSimplex ℝ (S → Θ)) (q : S) : Convexity.StdSimplex ℝ Θ :=
  mkStdSimplex
    (fun θ : Θ ↦ ∑ i ∈ Finset.univ.filter (fun i : S → Θ ↦ i q = θ), x.weights i)
    (fun _ ↦ Finset.sum_nonneg fun i _ ↦ x.weights_nonneg i)
    (by
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
      exact x.total_of_fintype)

/-- Definitional formula for `marginalStrategy`. -/
theorem marginalStrategy_def {S : Finset Q} [DecidableEq Θ]
    (x : Convexity.StdSimplex ℝ (S → Θ)) (q : S) :
    (marginalStrategy x q).weights =
      Finsupp.onFinset Finset.univ
        (fun θ : Θ ↦ ∑ i ∈ Finset.univ.filter (fun i : S → Θ ↦ i q = θ), x.weights i)
        (fun _ _ ↦ Finset.mem_univ _) :=
  rfl

@[simp, grind =]
theorem weights_marginalStrategy_apply {S : Finset Q} [DecidableEq Θ]
    (x : Convexity.StdSimplex ℝ (S → Θ)) (q : S) (θ : Θ) :
    (marginalStrategy x q).weights θ =
      ∑ i ∈ Finset.univ.filter (fun i : S → Θ ↦ i q = θ), x.weights i :=
  rfl

/-- Expectation of a single coordinate function $f(i_q)$ under any joint mixed strategy
$x \in \Delta(\mathcal{S} \to \Theta)$ equals its expectation under the marginal distribution
$\mu_q(x) \in \Delta(\Theta)$. -/
theorem sum_weights_mul_coord_eq_marginalStrategy {S : Finset Q} [DecidableEq Θ]
    (x : Convexity.StdSimplex ℝ (S → Θ)) (q : S) (f : Θ → ℝ) :
    ∑ i : S → Θ, x.weights i * f (i q) =
      ∑ θ : Θ, (marginalStrategy x q).weights θ * f θ := by
  simp only [weights_marginalStrategy_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : S → Θ ↦ i q) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Expectation of a single coordinate function $f(i_q)$ under a product distribution
$\bigotimes_{s \in \mathcal{S}} \sigma^s$ reduces to
$\sum_{\theta \in \Theta} \sigma^q(\theta) f(\theta)$. -/
theorem sum_productMixedStrategy_mul_coord {S : Finset Q}
    (σ : S → Convexity.StdSimplex ℝ Θ) (q : S) (f : Θ → ℝ) :
    ∑ i : S → Θ, (productMixedStrategy σ).weights i * f (i q) =
      ∑ θ : Θ, (σ q).weights θ * f θ := by
  classical
  let g : S → Θ → ℝ := fun s θ ↦
    if s = q then (σ s).weights θ * f θ else (σ s).weights θ
  have hprod : ∀ i : S → Θ, ∏ s : S, g s (i s) =
      (∏ s : S, (σ s).weights (i s)) * f (i q) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
      ← Finset.mul_prod_erase Finset.univ (fun s : S ↦ (σ s).weights (i s)) (Finset.mem_univ q)]
    have hq : g q (i q) = (σ q).weights (i q) * f (i q) := by simp [g]
    have hrest : ∏ s ∈ Finset.univ.erase q, g s (i s) =
        ∏ s ∈ Finset.univ.erase q, (σ s).weights (i s) := by
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hne : s ≠ q := (Finset.mem_erase.mp hs).1
      simp [g, hne]
    rw [hq, hrest]
    ring
  calc
    ∑ i : S → Θ, (productMixedStrategy σ).weights i * f (i q)
        = ∑ i : S → Θ, ∏ s : S, g s (i s) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [weights_productMixedStrategy_apply, ← hprod i]
    _ = ∏ s : S, ∑ θ : Θ, g s θ := (Fintype.prod_sum g).symm
    _ = (∑ θ : Θ, g q θ) * ∏ s ∈ Finset.univ.erase q, ∑ θ : Θ, g s θ :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)).symm
    _ = ∑ θ : Θ, (σ q).weights θ * f θ := by
          have hq : ∑ θ : Θ, g q θ = ∑ θ : Θ, (σ q).weights θ * f θ := by simp [g]
          have hrest : ∏ s ∈ Finset.univ.erase q, ∑ θ : Θ, g s θ = 1 := by
            refine Finset.prod_eq_one fun s hs ↦ ?_
            have hne : s ≠ q := (Finset.mem_erase.mp hs).1
            simp [g, hne, (σ s).total_of_fintype]
          rw [hq, hrest, mul_one]

/-- **Marginal of a product strategy (`appendix.tex:74`)**: the $q$-th coordinate marginal of the
product mixed strategy $x = \bigotimes_{s \in \mathcal{S}} \sigma^s$ is $\sigma^q$. -/
@[simp, grind =]
theorem marginalStrategy_productMixedStrategy {S : Finset Q} [DecidableEq Θ]
    (σ : S → Convexity.StdSimplex ℝ Θ) (q : S) :
    marginalStrategy (productMixedStrategy σ) q = σ q := by
  ext θ
  have h := sum_productMixedStrategy_mul_coord σ q (fun θ' ↦ if θ' = θ then (1 : ℝ) else 0)
  have hlhs := sum_weights_mul_coord_eq_marginalStrategy (productMixedStrategy σ) q
    (fun θ' ↦ if θ' = θ then (1 : ℝ) else 0)
  rw [hlhs] at h
  simpa using h

/-- **Appendix A Marginalization Identity (`appendix.tex:44-51`)**: for any joint defender mixed
strategy $x \in \Delta(\mathcal{S} \to \Theta)$ and intruder mixed strategy $y \in \Delta(J)$, the
overall expected payoff decomposes additively into the sum of per-sensor sub-game payoffs evaluated
at the coordinate marginals $\mu_q(x) \in \Delta(\Theta)$:
$$x^\top A^{\mathcal{S}} y = \sum_{q \in \mathcal{S}} (\mu_q(x))^\top A^q y.$$ -/
theorem expectedGamePayoff_eq_sum_marginalStrategy [DecidableEq Θ]
    (M : SensingModel Q Θ J) (S : Finset Q)
    (x : Convexity.StdSimplex ℝ (S → Θ)) (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff (defenderPayoffMatrix M S) x y =
      ∑ q : S, expectedGamePayoff (subGameMatrix M q.1) (marginalStrategy x q) y := by
  calc
    expectedGamePayoff (defenderPayoffMatrix M S) x y
        = ∑ i : S → Θ, ∑ j : J,
            x.weights i * (∑ q : S, subGameMatrix M q.1 (i q) j) * y.weights j := by
          rw [expectedGamePayoff_def]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [defenderPayoffMatrix_eq_sum_subGameMatrix]
    _ = ∑ q : S, ∑ i : S → Θ,
          x.weights i * (∑ j : J, subGameMatrix M q.1 (i q) j * y.weights j) := by
          have hinner : ∀ i : S → Θ,
              ∑ j : J, x.weights i * (∑ q : S, subGameMatrix M q.1 (i q) j) * y.weights j =
                ∑ q : S, x.weights i * (∑ j : J, subGameMatrix M q.1 (i q) j * y.weights j) := by
            intro i
            calc
              ∑ j : J, x.weights i * (∑ q : S, subGameMatrix M q.1 (i q) j) * y.weights j
                  = ∑ j : J, ∑ q : S, x.weights i * subGameMatrix M q.1 (i q) j * y.weights j := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Finset.mul_sum, Finset.sum_mul]
              _ = ∑ q : S, ∑ j : J, x.weights i * subGameMatrix M q.1 (i q) j * y.weights j :=
                    Finset.sum_comm
              _ = ∑ q : S, x.weights i * (∑ j : J, subGameMatrix M q.1 (i q) j * y.weights j) := by
                    refine Finset.sum_congr rfl fun q _ ↦ ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ ↦ by ring
          simp_rw [hinner]
          exact Finset.sum_comm
    _ = ∑ q : S, ∑ θ : Θ,
          (marginalStrategy x q).weights θ *
            (∑ j : J, subGameMatrix M q.1 θ j * y.weights j) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          exact sum_weights_mul_coord_eq_marginalStrategy x q
            (fun θ ↦ ∑ j : J, subGameMatrix M q.1 θ j * y.weights j)
    _ = ∑ q : S, expectedGamePayoff (subGameMatrix M q.1) (marginalStrategy x q) y := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [expectedGamePayoff_def]
          refine Finset.sum_congr rfl fun θ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Product strategy payoff decomposition (`appendix.tex:77-80`)**: under a product mixed strategy
$x = \bigotimes_{q \in \mathcal{S}} \sigma^q$, the overall expected payoff against any intruder
mixed strategy $y \in \Delta(J)$ equals $\sum_{q \in \mathcal{S}} \sigma^{q\top} A^q y$. -/
theorem expectedGamePayoff_productMixedStrategy
    (M : SensingModel Q Θ J) (S : Finset Q)
    (σ : S → Convexity.StdSimplex ℝ Θ) (y : Convexity.StdSimplex ℝ J) :
    expectedGamePayoff (defenderPayoffMatrix M S) (productMixedStrategy σ) y =
      ∑ q : S, expectedGamePayoff (subGameMatrix M q.1) (σ q) y := by
  classical
  rw [expectedGamePayoff_eq_sum_marginalStrategy M]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [marginalStrategy_productMixedStrategy]

/-- **Theorem 1 (`orientationScheduling.tex:78-87`, Appendix A
`appendix.tex:3-86`, $\argmin$ form)**: if for each sensor $q \in \mathcal{S}$,
$\sigma^{q\star} \in \argmin_{\sigma^q \in \Delta(\Theta)} \sigma^{q\top} A^q y$, then the joint
product mixed strategy $x^\star = \bigotimes_{q \in \mathcal{S}} \sigma^{q\star}$ satisfies
$$x^\star \in \argmin_{x \in \Delta(\mathcal{S} \to \Theta)} x^\top A^{\mathcal{S}} y.$$ -/
theorem productMixedStrategy_isMin_of_subGame_isMin
    (M : SensingModel Q Θ J) (S : Finset Q) (y : Convexity.StdSimplex ℝ J)
    (σStar : S → Convexity.StdSimplex ℝ Θ)
    (hmin : ∀ (q : S) (σ : Convexity.StdSimplex ℝ Θ),
      expectedGamePayoff (subGameMatrix M q.1) (σStar q) y ≤
        expectedGamePayoff (subGameMatrix M q.1) σ y)
    (x : Convexity.StdSimplex ℝ (S → Θ)) :
    expectedGamePayoff (defenderPayoffMatrix M S) (productMixedStrategy σStar) y ≤
      expectedGamePayoff (defenderPayoffMatrix M S) x y := by
  classical
  rw [expectedGamePayoff_productMixedStrategy M, expectedGamePayoff_eq_sum_marginalStrategy M]
  exact Finset.sum_le_sum fun q _ ↦ hmin q (marginalStrategy x q)

/-- **Theorem 1 (dual $\argmax$ form used in Line 4 of
Algorithm 1, `orientationScheduling.tex:67`, `algorithm1.tex:10`)**: if for each sensor
$q \in \mathcal{S}$,
$\sigma^{q\star} \in \argmax_{\sigma^q \in \Delta(\Theta)} \sigma^{q\top} A^q y$, then the joint
product mixed strategy $x^\star = \bigotimes_{q \in \mathcal{S}} \sigma^{q\star}$ satisfies
$$x^\star \in \argmax_{x \in \Delta(\mathcal{S} \to \Theta)} x^\top A^{\mathcal{S}} y.$$ -/
theorem productMixedStrategy_isMax_of_subGame_isMax
    (M : SensingModel Q Θ J) (S : Finset Q) (y : Convexity.StdSimplex ℝ J)
    (σStar : S → Convexity.StdSimplex ℝ Θ)
    (hmax : ∀ (q : S) (σ : Convexity.StdSimplex ℝ Θ),
      expectedGamePayoff (subGameMatrix M q.1) σ y ≤
        expectedGamePayoff (subGameMatrix M q.1) (σStar q) y)
    (x : Convexity.StdSimplex ℝ (S → Θ)) :
    expectedGamePayoff (defenderPayoffMatrix M S) x y ≤
      expectedGamePayoff (defenderPayoffMatrix M S) (productMixedStrategy σStar) y := by
  classical
  rw [expectedGamePayoff_productMixedStrategy M, expectedGamePayoff_eq_sum_marginalStrategy M]
  exact Finset.sum_le_sum fun q _ ↦ hmax q (marginalStrategy x q)

omit [DecidableEq Q] in
/-- **Canonical distributed per-sensor best response (Line 4 of Algorithm 1,
`algorithm1.tex:10`)**: for a sensor $q \in \mathcal{S}$ and intruder mixed strategy
$y \in \Delta(J)$, selects an orientation distribution in
$\argmax_{\sigma \in \Delta(\Theta)} \sigma^\top A^q y$. -/
@[expose] noncomputable def perSensorBestResponse [Nonempty Θ]
    (M : SensingModel Q Θ J) (q : Q) (y : Convexity.StdSimplex ℝ J) :
    Convexity.StdSimplex ℝ Θ :=
  Convexity.StdSimplex.single
    (Classical.choose
      (Finset.exists_max_image Finset.univ
        (fun k : Θ ↦ ∑ j : J, subGameMatrix M q k j * y.weights j)
        Finset.univ_nonempty))

omit [DecidableEq Q] in
/-- Definitional formula for `perSensorBestResponse`. -/
theorem perSensorBestResponse_def [Nonempty Θ]
    (M : SensingModel Q Θ J) (q : Q) (y : Convexity.StdSimplex ℝ J) :
    perSensorBestResponse M q y =
      Convexity.StdSimplex.single
        (Classical.choose
          (Finset.exists_max_image Finset.univ
            (fun k : Θ ↦ ∑ j : J, subGameMatrix M q k j * y.weights j)
            Finset.univ_nonempty)) :=
  rfl

omit [DecidableEq Q] in
/-- `perSensorBestResponse M q y` maximizes $\sigma^\top A^q y$ over all
$\sigma \in \Delta(\Theta)$. -/
theorem perSensorBestResponse_isMax [Nonempty Θ]
    (M : SensingModel Q Θ J) (q : Q) (y : Convexity.StdSimplex ℝ J)
    (σ : Convexity.StdSimplex ℝ Θ) :
    expectedGamePayoff (subGameMatrix M q) σ y ≤
      expectedGamePayoff (subGameMatrix M q) (perSensorBestResponse M q y) y := by
  let hmax := Finset.exists_max_image Finset.univ
    (fun k : Θ ↦ ∑ j : J, subGameMatrix M q k j * y.weights j) Finset.univ_nonempty
  have hspec := (Classical.choose_spec hmax).2
  have hrhs : expectedGamePayoff (subGameMatrix M q) (perSensorBestResponse M q y) y =
      ∑ j : J, subGameMatrix M q (Classical.choose hmax) j * y.weights j := by
    dsimp [perSensorBestResponse]
    exact expectedGamePayoff_single_left (subGameMatrix M q) _ y
  rw [hrhs]
  calc
    expectedGamePayoff (subGameMatrix M q) σ y
        = ∑ k : Θ, σ.weights k * (∑ j : J, subGameMatrix M q k j * y.weights j) := by
          rw [expectedGamePayoff_def]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ k : Θ, σ.weights k *
          (∑ j : J, subGameMatrix M q (Classical.choose hmax) j * y.weights j) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hspec k (Finset.mem_univ k)) (σ.weights_nonneg k)
    _ = ∑ j : J, subGameMatrix M q (Classical.choose hmax) j * y.weights j := by
          rw [← Finset.sum_mul, σ.total_of_fintype, one_mul]

/-- **Joint distributed best response (Lines 4–5 of Algorithm 1, `algorithm1.tex:10-14`)**: the
product of the per-sensor best responses `perSensorBestResponse M q.1 y` across
$q \in \mathcal{S}$. -/
@[expose] noncomputable def distributedBestResponse [Nonempty Θ]
    (M : SensingModel Q Θ J) (S : Finset Q) (y : Convexity.StdSimplex ℝ J) :
    Convexity.StdSimplex ℝ (S → Θ) :=
  productMixedStrategy (fun q : S ↦ perSensorBestResponse M q.1 y)

/-- By Theorem 1, `distributedBestResponse M S y` is a global best response in
$\argmax_{x \in \Delta(\mathcal{S} \to \Theta)} x^\top A^{\mathcal{S}} y$. -/
theorem distributedBestResponse_isMax [Nonempty Θ]
    (M : SensingModel Q Θ J) (S : Finset Q) (y : Convexity.StdSimplex ℝ J)
    (x : Convexity.StdSimplex ℝ (S → Θ)) :
    expectedGamePayoff (defenderPayoffMatrix M S) x y ≤
      expectedGamePayoff (defenderPayoffMatrix M S) (distributedBestResponse M S y) y :=
  productMixedStrategy_isMax_of_subGame_isMax M S y
    (fun q : S ↦ perSensorBestResponse M q.1 y)
    (fun q σ ↦ perSensorBestResponse_isMax M q.1 y σ) x

end DistributedBestResponse

attribute [nolint defsWithUnderscore]
  mkStdSimplex
  normalizeWeights
  empiricalStrategy
  graphWalkCoverageCount
  SensingModel.pMin
  SensingModel.pMax
  SensingModel.pDetect
  SensingModel.coverageCount
  SensingModel.ofGraph
  missedDetectionProb
  subGameMatrix
  defenderPayoffMatrix
  intruderPayoffMatrix
  expectedGamePayoff
  IsZeroSumNashEquilibrium
  matrixGameValue
  schedulingGameValue
  productMixedStrategy
  marginalStrategy
  perSensorBestResponse
  distributedBestResponse

end Papers.arxiv_2606_19695

end
