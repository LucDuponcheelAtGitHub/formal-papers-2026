module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Duong Khanh Ly, "Minimizing
   cumulative infections in SIS epidemic models over networks via an edge deletion algorithm",
   arXiv:2606.30142 (v1), https://arxiv.org/abs/2606.30142. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic SIS Network Model Definitions, Assumptions, and Objective Metrics

Defines the discrete-time Susceptible–Infected–Susceptible (SIS) network model, standing parameter
assumptions, edge-deletion operators, cumulative infection metrics, and linearized transition
matrices from Section 2 of Hoang Phi Dung and Duong Khanh Ly, *"Minimizing
cumulative infections in SIS epidemic models over networks via an edge deletion algorithm"*
(`arXiv:2606.30142v2`):

1. **Stochastic, mean-field, and deterministic SIS (D-SIS) recurrences (Section 2.1)**:
   - Susceptible-infected partition $S_i(t) = 1 - I_i(t)$ (`susceptibleState`), stochastic SIS
     updates (Equations (1)–(2), `stochasticSISStep`, `stochasticSISStepAlt`), mean-field update
     (Equation (3), `meanFieldSISStep`), deterministic D-SIS update (Equation (4), `dsisStep`),
     and iterated trajectory (`dsisTrajectory`).
2. **Edge deletion and standing assumptions**:
   - Edge-deleted infection matrix $\mathbf{B}_{-P}$ (`deleteEdgesB`), single-edge increment
     (`singleEdgeB`), edge-deleted trajectory $\mathbf{x}_P(t)$ (`deletedTrajectory`), standing
     assumptions `IsAdmissibleDSIS` (sampling step $h \in (0, 1]$, graph support of $\mathbf{B}$,
     Assumption 1, and Assumption 2), and forward invariance of $[0, 1]^V$ (`dsisStep_mem_Icc`,
     `dsisTrajectory_mem_Icc`, `deletedTrajectory_mem_Icc`).
3. **Infection metrics and Problem 1**:
   - Vector $\ell_1$ norm (`l1Norm`), peak infection vector $\mathbf{x}^*(P)$
     (`peakInfectionVector`), increased number of infections $\sigma(P)$ (Definition 1, `sigma`),
     finite- and infinite-horizon two-sided cumulative variation $\sigma'(P, t)$ and
     $\sigma'(P, \infty)$ (Definition 2, Equation (6), `sigmaPrime`, `sigmaPrimeInf`), positive
     cumulative variation (`sigmaPrimePos`, `sigmaPrimePosInf`), and Problem 1
     (`IsOptimalEdgeDeletion`, `exists_isOptimalEdgeDeletion`).
4. **Linearized transition matrices**:
   - State transition matrix $\mathbf{M} = \mathbf{I} - h \mathbf{D} + h \mathbf{B}$
     (`transitionMatrix`) and edge-deleted transition matrix $\mathbf{M}_{-P}$
     (`deletedTransitionMatrix`).

## Main declarations

* `Papers.arxiv_2606_30142.susceptibleState`, `Papers.arxiv_2606_30142.stochasticSISStep`,
  `Papers.arxiv_2606_30142.stochasticSISStepAlt`, `Papers.arxiv_2606_30142.meanFieldSISStep`
* `Papers.arxiv_2606_30142.dsisStep`, `Papers.arxiv_2606_30142.dsisTrajectory`,
  `Papers.arxiv_2606_30142.deleteEdgesB`, `Papers.arxiv_2606_30142.singleEdgeB`,
  `Papers.arxiv_2606_30142.deletedTrajectory`
* `Papers.arxiv_2606_30142.IsAdmissibleDSIS`, `Papers.arxiv_2606_30142.dsisStep_mem_Icc`,
  `Papers.arxiv_2606_30142.dsisTrajectory_mem_Icc`,
  `Papers.arxiv_2606_30142.deletedTrajectory_mem_Icc`
* `Papers.arxiv_2606_30142.l1Norm`, `Papers.arxiv_2606_30142.peakInfectionVector`,
  `Papers.arxiv_2606_30142.sigma`, `Papers.arxiv_2606_30142.sigmaPrime`,
  `Papers.arxiv_2606_30142.sigmaPrimeInf`, `Papers.arxiv_2606_30142.sigmaPrimePos`,
  `Papers.arxiv_2606_30142.sigmaPrimePosInf`, `Papers.arxiv_2606_30142.IsOptimalEdgeDeletion`,
  `Papers.arxiv_2606_30142.exists_isOptimalEdgeDeletion`
* `Papers.arxiv_2606_30142.transitionMatrix`, `Papers.arxiv_2606_30142.deletedTransitionMatrix`

## Source correspondence

* `ICMEET2026_Eng.tex`, Section 2.1 (lines 83–154), Section 2.2
  (line 166), and Section 3 (line 177).

## Formalization notes

In Equations (1)–(2) (lines 109 and 113), the product over $j$ prints $I_i(t)$ where Equation (3)
(line 118) prints the neighbor factor $E[I_j(t)]$; `stochasticSISStep` and `stochasticSISStepAlt`
use the neighbor factor `I j` matching Equations (3)–(4). See `## Formalization Notes` in
`Papers/arxiv_2606_30142/README.md` for the Theorem 2 cumulative-variation analysis.
-/

public section

namespace Papers.arxiv_2606_30142

open scoped Matrix BigOperators

/-! ### 1. Stochastic, Mean-Field, and Deterministic SIS (D-SIS) Recurrences -/

section Susceptible

variable {V : Type*}

/-- Susceptible state variable $S_i(t) = 1 - I_i(t)$ satisfying $S_i(t) + I_i(t) = 1$ (Section 2.1,
line 103). -/
def susceptibleState (I : V → ℝ) (i : V) : ℝ :=
  1 - I i

/-- Definitional expansion of `susceptibleState`. -/
theorem susceptibleState_def (I : V → ℝ) (i : V) :
    susceptibleState I i = 1 - I i := by rfl

/-- Partition identity $S_i(t) + I_i(t) = 1$ for every node $i \in V$. -/
@[simp, grind =]
theorem susceptibleState_add_self (I : V → ℝ) (i : V) :
    susceptibleState I i + I i = 1 :=
  by exact sub_add_cancel 1 (I i)

end Susceptible

section Recurrences

variable {V : Type*} [Fintype V]

/-- Individual discrete-time SIS update in terms of $S_i(t)$ and $I_i(t)$ (Equation (1), line 109):
$$I_i(t+1) = I_i(t) + h S_i(t)\left(1 - \prod_{j \in V} (1 - \beta_{ij}(t) I_j(t))\right)
  - h \delta_i(t) I_i(t).$$ -/
def stochasticSISStep (h : ℝ) (δ : V → ℝ) (β : Matrix V V ℝ) (S I : V → ℝ) (i : V) : ℝ :=
  I i + h * S i * (1 - ∏ j : V, (1 - β i j * I j)) - h * δ i * I i

/-- Definitional expansion of `stochasticSISStep`. -/
theorem stochasticSISStep_def (h : ℝ) (δ : V → ℝ) (β : Matrix V V ℝ) (S I : V → ℝ) (i : V) :
    stochasticSISStep h δ β S I i =
      I i + h * S i * (1 - ∏ j : V, (1 - β i j * I j)) - h * δ i * I i := by rfl

/-- Eliminated discrete-time SIS update after substituting $S_i(t) = 1 - I_i(t)$ (Equation (2),
line 113):
$$I_i(t+1) = (1 - h \delta_i(t)) I_i(t)
  + h (1 - I_i(t))\left(1 - \prod_{j \in V} (1 - \beta_{ij}(t) I_j(t))\right).$$ -/
def stochasticSISStepAlt (h : ℝ) (δ : V → ℝ) (β : Matrix V V ℝ) (I : V → ℝ) (i : V) : ℝ :=
  (1 - h * δ i) * I i + h * (1 - I i) * (1 - ∏ j : V, (1 - β i j * I j))

/-- Definitional expansion of `stochasticSISStepAlt`. -/
theorem stochasticSISStepAlt_def (h : ℝ) (δ : V → ℝ) (β : Matrix V V ℝ) (I : V → ℝ) (i : V) :
    stochasticSISStepAlt h δ β I i =
      (1 - h * δ i) * I i + h * (1 - I i) * (1 - ∏ j : V, (1 - β i j * I j)) := by rfl

/-- When $S_i(t) = 1 - I_i(t)$, Equations (1) and (2) coincide identically. -/
theorem stochasticSISStep_eq_stochasticSISStepAlt (h : ℝ) (δ : V → ℝ) (β : Matrix V V ℝ)
    (I : V → ℝ) (i : V) :
    stochasticSISStep h δ β (susceptibleState I) I i = stochasticSISStepAlt h δ β I i := by
  simp only [stochasticSISStep_def, stochasticSISStepAlt_def, susceptibleState_def]
  ring

/-- Mean-field discrete-time SIS recurrence for expected infection probabilities
$x_i(t) = E[I_i(t)]$ with expected healing rates $D_i = E[\delta_i(t)]$ and expected infection
rates $B_{ij} = E[\beta_{ij}(t)]$ (Equation (3), lines 117–118). -/
def meanFieldSISStep (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x : V → ℝ) (i : V) : ℝ :=
  (1 - h * D i) * x i + h * (1 - x i) * (1 - ∏ j : V, (1 - B i j * x j))

/-- Definitional expansion of `meanFieldSISStep`. -/
theorem meanFieldSISStep_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    meanFieldSISStep h D B x i =
      (1 - h * D i) * x i + h * (1 - x i) * (1 - ∏ j : V, (1 - B i j * x j)) := by rfl

/-- **Deterministic SIS (D-SIS) coordinate update** (Equation (4),
line 122):
$$x_i(t+1) = (1 - h D_i) x_i(t) + h (1 - x_i(t)) \sum_{j \in V} B_{ij} x_j(t).$$ -/
def dsisStep (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x : V → ℝ) (i : V) : ℝ :=
  (1 - h * D i) * x i + h * (1 - x i) * ∑ j : V, B i j * x j

/-- Definitional expansion of `dsisStep`. -/
theorem dsisStep_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x : V → ℝ) :
    dsisStep h D B x =
      fun i ↦ (1 - h * D i) * x i + h * (1 - x i) * ∑ j : V, B i j * x j := by rfl

/-- Evaluation of `dsisStep` at node $i \in V$. -/
@[simp, grind =]
theorem dsisStep_apply (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    dsisStep h D B x i = (1 - h * D i) * x i + h * (1 - x i) * ∑ j : V, B i j * x j := by rfl

/-- The disease-free state $\hat{\mathbf{x}} = \mathbf{0}$ is a fixed point of `dsisStep`. -/
@[simp, grind =]
theorem dsisStep_zero (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) :
    dsisStep h D B 0 = 0 := by
  ext i
  simp [dsisStep_apply]

/-- Iterated trajectory $\mathbf{x}(t)$ of the D-SIS dynamical system starting from initial state
$\mathbf{x}(0) = x_0$. -/
def dsisTrajectory (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℕ) : V → ℝ :=
  (dsisStep h D B)^[t] x₀

/-- Definitional expansion of `dsisTrajectory`. -/
theorem dsisTrajectory_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℕ) :
    dsisTrajectory h D B x₀ t = (dsisStep h D B)^[t] x₀ := by rfl

/-- Initial state $\mathbf{x}(0) = x_0$ of the D-SIS trajectory. -/
@[simp, grind =]
theorem dsisTrajectory_zero_time (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ) :
    dsisTrajectory h D B x₀ 0 = x₀ := by rfl

/-- Single-step evolution $\mathbf{x}(t+1) = \mathrm{dsisStep}(h, D, B, \mathbf{x}(t))$ of the
D-SIS trajectory. -/
@[simp, grind =]
theorem dsisTrajectory_succ (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℕ) :
    dsisTrajectory h D B x₀ (t + 1) = dsisStep h D B (dsisTrajectory h D B x₀ t) :=
  by exact Function.iterate_succ_apply' (dsisStep h D B) t x₀

/-- Starting from the disease-free equilibrium $\hat{\mathbf{x}} = \mathbf{0}$, the D-SIS trajectory
remains at $\mathbf{0}$ for all $t \ge 0$. -/
@[simp, grind =]
theorem dsisTrajectory_zero (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (t : ℕ) :
    dsisTrajectory h D B 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [dsisTrajectory_succ, ih, dsisStep_zero]

end Recurrences

/-! ### 2. Edge Deletion on Networks and Standing Parameter Assumptions -/

section EdgeDeletionMatrices

variable {V : Type*} [DecidableEq V]

/-- Infection rate matrix $\mathbf{B}_{-P}$ obtained after deleting a set of undirected edges
$P \subseteq E$ from the network (Section 3, line 177). -/
def deleteEdgesB (B : Matrix V V ℝ) (P : Finset (Sym2 V)) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if s(i, j) ∈ P then 0 else B i j

/-- Definitional expansion of `deleteEdgesB`. -/
theorem deleteEdgesB_def (B : Matrix V V ℝ) (P : Finset (Sym2 V)) :
    deleteEdgesB B P = Matrix.of fun i j ↦ if s(i, j) ∈ P then 0 else B i j := by rfl

/-- Entry evaluation of `deleteEdgesB`. -/
@[simp, grind =]
theorem deleteEdgesB_apply (B : Matrix V V ℝ) (P : Finset (Sym2 V)) (i j : V) :
    deleteEdgesB B P i j = if s(i, j) ∈ P then 0 else B i j := by rfl

/-- Deleting the empty set of edges leaves the infection matrix $\mathbf{B}$ unchanged. -/
@[simp, grind =]
theorem deleteEdgesB_empty (B : Matrix V V ℝ) :
    deleteEdgesB B ∅ = B := by
  ext i j
  simp

/-- Successive edge deletions compose via union of edge sets. -/
@[simp, grind =]
theorem deleteEdgesB_deleteEdgesB (B : Matrix V V ℝ) (P₁ P₂ : Finset (Sym2 V)) :
    deleteEdgesB (deleteEdgesB B P₁) P₂ = deleteEdgesB B (P₁ ∪ P₂) := by
  ext i j
  simp only [deleteEdgesB_apply, Finset.mem_union]
  by_cases h1 : s(i, j) ∈ P₁ <;> by_cases h2 : s(i, j) ∈ P₂ <;> simp [h1, h2]

/-- If $\mathbf{B}$ is entrywise nonnegative, then $\mathbf{B}_{-P}$ is entrywise nonnegative. -/
theorem deleteEdgesB_nonneg {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (P : Finset (Sym2 V)) (i j : V) :
    0 ≤ deleteEdgesB B P i j := by
  rw [deleteEdgesB_apply]
  split_ifs
  · exact le_rfl
  · exact hB i j

/-- If $\mathbf{B}$ is entrywise nonnegative and $P_1 \subseteq P_2$, then
$\mathbf{B}_{-P_2} \le \mathbf{B}_{-P_1}$ entrywise. -/
theorem deleteEdgesB_anti {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    {P₁ P₂ : Finset (Sym2 V)} (hP : P₁ ⊆ P₂) (i j : V) :
    deleteEdgesB B P₂ i j ≤ deleteEdgesB B P₁ i j := by
  simp only [deleteEdgesB_apply]
  by_cases h1 : s(i, j) ∈ P₁
  · simp [h1, hP h1]
  · by_cases h2 : s(i, j) ∈ P₂
    · simp [h1, h2, hB i j]
    · simp [h1, h2]

/-- Entrywise upper bound $\mathbf{B}_{-P} \le \mathbf{B}$ when $\mathbf{B} \ge 0$. -/
theorem deleteEdgesB_le_self {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (P : Finset (Sym2 V)) (i j : V) :
    deleteEdgesB B P i j ≤ B i j := by
  simpa using deleteEdgesB_anti hB (Finset.empty_subset P) i j

/-- If $\mathbf{B}$ has zero diagonal entries, so does $\mathbf{B}_{-P}$. -/
theorem deleteEdgesB_diag_zero {B : Matrix V V ℝ} (hB : ∀ i, B i i = 0)
    (P : Finset (Sym2 V)) (i : V) :
    deleteEdgesB B P i i = 0 := by
  simp [hB i]

/-- If $\mathbf{B}$ is supported on the edges of `G : SimpleGraph V`, then $\mathbf{B}_{-P}$ is
supported on the edges of `G.deleteEdges (P : Set (Sym2 V))`. -/
theorem deleteEdgesB_eq_zero_of_not_adj {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hsupp : ∀ i j, ¬ G.Adj i j → B i j = 0) (P : Finset (Sym2 V)) {i j : V}
    (hadj : ¬ (G.deleteEdges (P : Set (Sym2 V))).Adj i j) :
    deleteEdgesB B P i j = 0 := by
  rw [SimpleGraph.deleteEdges_adj, Finset.mem_coe, not_and_or, not_not] at hadj
  rw [deleteEdgesB_apply]
  rcases hadj with hnotG | hmemP
  · split_ifs
    · rfl
    · exact hsupp i j hnotG
  · simp [hmemP]

/-- The matrix increment of removing a single fresh edge $e \notin P$ from $\mathbf{B}_{-P}$:
only entries $(i, j)$ with $s(i, j) = e$ are zeroed out. -/
def singleEdgeB (B : Matrix V V ℝ) (e : Sym2 V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if s(i, j) = e then B i j else 0

/-- Definitional expansion of `singleEdgeB`. -/
theorem singleEdgeB_def (B : Matrix V V ℝ) (e : Sym2 V) :
    singleEdgeB B e = Matrix.of fun i j ↦ if s(i, j) = e then B i j else 0 := by rfl

/-- Entry evaluation of `singleEdgeB`. -/
@[simp, grind =]
theorem singleEdgeB_apply (B : Matrix V V ℝ) (e : Sym2 V) (i j : V) :
    singleEdgeB B e i j = if s(i, j) = e then B i j else 0 := by rfl

/-- If $\mathbf{B}$ is entrywise nonnegative, then `singleEdgeB B e` is entrywise nonnegative. -/
theorem singleEdgeB_nonneg {B : Matrix V V ℝ} (hB : ∀ i j, 0 ≤ B i j) (e : Sym2 V) (i j : V) :
    0 ≤ singleEdgeB B e i j := by
  rw [singleEdgeB_apply]
  split_ifs
  · exact hB i j
  · exact le_rfl

/-- For any $e \notin P$,
$\mathbf{B}_{-P} - \mathbf{B}_{-(P \cup \{e\})} = \mathrm{singleEdgeB}(B, e)$
independently of $P$. -/
theorem deleteEdgesB_sub_insert {B : Matrix V V ℝ} {P : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∉ P) :
    deleteEdgesB B P - deleteEdgesB B (insert e P) = singleEdgeB B e := by
  ext i j
  simp only [Matrix.sub_apply, deleteEdgesB_apply, singleEdgeB_apply, Finset.mem_insert]
  by_cases h1 : s(i, j) = e
  · subst h1
    simp [he]
  · simp [h1]

end EdgeDeletionMatrices

section EdgeDeletionAndAssumptions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- D-SIS trajectory $\mathbf{x}_P(t)$ after deleting the edge set $P \subseteq E$. -/
def deletedTrajectory (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (P : Finset (Sym2 V))
    (x₀ : V → ℝ) (t : ℕ) : V → ℝ :=
  dsisTrajectory h D (deleteEdgesB B P) x₀ t

/-- Definitional expansion of `deletedTrajectory`. -/
theorem deletedTrajectory_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (P : Finset (Sym2 V))
    (x₀ : V → ℝ) (t : ℕ) :
    deletedTrajectory h D B P x₀ t = dsisTrajectory h D (deleteEdgesB B P) x₀ t := by rfl

/-- Deleting $\emptyset$ recovers the original D-SIS trajectory. -/
@[simp, grind =]
theorem deletedTrajectory_empty (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ) (t : ℕ) :
    deletedTrajectory h D B ∅ x₀ t = dsisTrajectory h D B x₀ t := by
  simp [deletedTrajectory_def]

/-- Initial value $\mathbf{x}_P(0) = x_0$ of the edge-deleted trajectory. -/
@[simp, grind =]
theorem deletedTrajectory_zero_time (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) (x₀ : V → ℝ) :
    deletedTrajectory h D B P x₀ 0 = x₀ := by rfl

/-- Single-step evolution of `deletedTrajectory`. -/
@[simp, grind =]
theorem deletedTrajectory_succ (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) (x₀ : V → ℝ) (t : ℕ) :
    deletedTrajectory h D B P x₀ (t + 1) =
      dsisStep h D (deleteEdgesB B P) (deletedTrajectory h D B P x₀ t) :=
  by exact dsisTrajectory_succ h D (deleteEdgesB B P) x₀ t

/-- Standing parameter admissibility conditions of the D-SIS network model over an undirected
simple graph $G = (V, E)$ (Section 2.1, lines 103–127):
- sampling parameter $h \in (0, 1]$,
- $\mathbf{B}$ is supported on edges of $G$ (`¬ G.Adj i j → B i j = 0`),
- **Assumption 1 (`\label{assp1}`, line 105)**: $B_{ij} \ge 0$ and $D_i \ge 0$ for all $i, j \in V$,
- **Assumption 2 (`\label{assp2}`, line 126)**: $h D_i < 1$ and $h \sum_{j \ne i} B_{ij} < 1$ for
  all $i \in V$. -/
structure IsAdmissibleDSIS (G : SimpleGraph V) (h : ℝ) (D : V → ℝ)
    (B : Matrix V V ℝ) : Prop where
  /-- Sampling parameter $h > 0$. -/
  h_pos : 0 < h
  /-- Sampling parameter $h \le 1$. -/
  h_le_one : h ≤ 1
  /-- Infection matrix $\mathbf{B}$ is supported on the edges of $G$. -/
  B_eq_zero_of_not_adj : ∀ i j, ¬ G.Adj i j → B i j = 0
  /-- Assumption 1: $B_{ij} \ge 0$ for all $i, j \in V$. -/
  B_nonneg : ∀ i j, 0 ≤ B i j
  /-- Assumption 1: $D_i \ge 0$ for all $i \in V$. -/
  D_nonneg : ∀ i, 0 ≤ D i
  /-- Assumption 2: $h D_i < 1$ for all $i \in V$. -/
  hD_lt_one : ∀ i, h * D i < 1
  /-- Assumption 2: $h \sum_{j \ne i} B_{ij} < 1$ for all $i \in V$. -/
  hB_sum_lt_one : ∀ i, h * ∑ j ∈ Finset.univ.erase i, B i j < 1

/-- Under `IsAdmissibleDSIS`, all diagonal entries $B_{ii}$ vanish because the simple graph $G$ is
loopless. -/
theorem IsAdmissibleDSIS.B_diag_zero {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (i : V) :
    B i i = 0 :=
  hassp.B_eq_zero_of_not_adj i i (G.loopless.irrefl i)

/-- Under `IsAdmissibleDSIS`, the full row sum satisfies $h \sum_{j \in V} B_{ij} < 1$. -/
theorem IsAdmissibleDSIS.hB_full_sum_lt_one {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (i : V) :
    h * ∑ j : V, B i j < 1 := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ B i j) (Finset.mem_univ i),
    hassp.B_diag_zero i, zero_add]
  exact hassp.hB_sum_lt_one i

/-- Deleting any edge set $P$ preserves `IsAdmissibleDSIS` on the edge-deleted graph
`G.deleteEdges (P : Set (Sym2 V))` as well as on the ambient graph `G`. -/
theorem IsAdmissibleDSIS.deleteEdges {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V)) :
    IsAdmissibleDSIS (G.deleteEdges (P : Set (Sym2 V))) h D (deleteEdgesB B P) ∧
      IsAdmissibleDSIS G h D (deleteEdgesB B P) := by
  have hsum : ∀ i, h * ∑ j ∈ Finset.univ.erase i, deleteEdgesB B P i j < 1 := fun i ↦ by
    have hle : ∑ j ∈ Finset.univ.erase i, deleteEdgesB B P i j ≤
        ∑ j ∈ Finset.univ.erase i, B i j :=
      Finset.sum_le_sum fun j _ ↦ deleteEdgesB_le_self hassp.B_nonneg P i j
    exact (mul_le_mul_of_nonneg_left hle hassp.h_pos.le).trans_lt (hassp.hB_sum_lt_one i)
  refine ⟨⟨hassp.h_pos, hassp.h_le_one,
    fun i j ↦ deleteEdgesB_eq_zero_of_not_adj hassp.B_eq_zero_of_not_adj P,
    deleteEdgesB_nonneg hassp.B_nonneg P, hassp.D_nonneg, hassp.hD_lt_one, hsum⟩,
    ⟨hassp.h_pos, hassp.h_le_one, fun i j hadj ↦ ?_,
      deleteEdgesB_nonneg hassp.B_nonneg P, hassp.D_nonneg, hassp.hD_lt_one, hsum⟩⟩
  rw [deleteEdgesB_apply, hassp.B_eq_zero_of_not_adj i j hadj, ite_self]

/-- **Forward invariance of $[0, 1]^V$ under one D-SIS step**: under `IsAdmissibleDSIS`, if
$\mathbf{x} \in [0, 1]^V$, then $\mathrm{dsisStep}(h, D, B, \mathbf{x}) \in [0, 1]^V$. -/
theorem dsisStep_mem_Icc {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) {x : V → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (i : V) :
    dsisStep h D B x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, dsisStep_apply]
  have hx0 : 0 ≤ x i := (hx i).1
  have hx1 : x i ≤ 1 := (hx i).2
  have h1D : 0 < 1 - h * D i := sub_pos.mpr (hassp.hD_lt_one i)
  have hBx_nn : 0 ≤ ∑ j : V, B i j * x j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hassp.B_nonneg i j) (hx j).1
  have hBx_le : h * ∑ j : V, B i j * x j ≤ 1 := by
    have hsum_le : ∑ j : V, B i j * x j ≤ ∑ j : V, B i j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hassp.B_nonneg i j) (hx j).2
    exact (mul_le_mul_of_nonneg_left hsum_le hassp.h_pos.le).trans
      (hassp.hB_full_sum_lt_one i).le
  refine ⟨add_nonneg (mul_nonneg h1D.le hx0)
    (mul_nonneg (mul_nonneg hassp.h_pos.le (sub_nonneg.mpr hx1)) hBx_nn), ?_⟩
  have hprod_le : h * (1 - x i) * ∑ j : V, B i j * x j ≤ 1 - x i := by
    calc
      h * (1 - x i) * ∑ j : V, B i j * x j = (1 - x i) * (h * ∑ j : V, B i j * x j) := by ring
      _ ≤ (1 - x i) * 1 := mul_le_mul_of_nonneg_left hBx_le (sub_nonneg.mpr hx1)
      _ = 1 - x i := mul_one _
  have hD_nn : 0 ≤ h * D i * x i :=
    mul_nonneg (mul_nonneg hassp.h_pos.le (hassp.D_nonneg i)) hx0
  linarith

/-- **Forward invariance of $[0, 1]^V$ along the D-SIS trajectory** (used in Appendix line 335):
for any initial state $\mathbf{x}(0) \in [0, 1]^V$, $\mathbf{x}(t) \in [0, 1]^V$ for all
$t \in \mathbb{N}$. -/
theorem dsisTrajectory_mem_Icc {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    dsisTrajectory h D B x₀ t i ∈ Set.Icc (0 : ℝ) 1 := by
  induction t generalizing i with
  | zero => exact hx₀ i
  | succ t ih =>
    rw [dsisTrajectory_succ]
    exact dsisStep_mem_Icc hassp ih i

/-- **Forward invariance of $[0, 1]^V$ along any edge-deleted D-SIS trajectory**: for any
$P \subseteq E$ and $\mathbf{x}(0) \in [0, 1]^V$, $\mathbf{x}_P(t) \in [0, 1]^V$ for all
$t \in \mathbb{N}$. -/
theorem deletedTrajectory_mem_Icc {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V)) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    deletedTrajectory h D B P x₀ t i ∈ Set.Icc (0 : ℝ) 1 :=
  by exact dsisTrajectory_mem_Icc (hassp.deleteEdges P).2 hx₀ t i

end EdgeDeletionAndAssumptions

/-! ### 3. Definitions 1 & 2 and Problem 1 (Increased Infections and Cumulative Variation) -/

section L1Norm

variable {V : Type*} [Fintype V]

/-- Vector $\ell_1$ norm $\|v\|_1 = \sum_{i \in V} |v_i|$. -/
def l1Norm (v : V → ℝ) : ℝ :=
  ∑ i : V, |v i|

/-- Definitional expansion of `l1Norm`. -/
theorem l1Norm_def (v : V → ℝ) :
    l1Norm v = ∑ i : V, |v i| := by rfl

/-- The $\ell_1$ norm of the zero vector is $0$. -/
@[simp, grind =]
theorem l1Norm_zero : l1Norm (0 : V → ℝ) = 0 := by
  simp [l1Norm_def]

/-- The $\ell_1$ norm is always nonnegative. -/
theorem l1Norm_nonneg (v : V → ℝ) : 0 ≤ l1Norm v :=
  by exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)

/-- For an entrywise nonnegative vector $v \ge 0$, $\|v\|_1 = \sum_{i \in V} v_i$. -/
theorem l1Norm_of_nonneg {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    l1Norm v = ∑ i : V, v i :=
  by exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hv i)

/-- Triangle inequality for `l1Norm`: $\|u + v\|_1 \le \|u\|_1 + \|v\|_1$. -/
theorem l1Norm_add_le (u v : V → ℝ) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

/-- Symmetry of $\ell_1$ distance: $\|u - v\|_1 = \|v - u\|_1$. -/
theorem l1Norm_sub_comm (u v : V → ℝ) :
    l1Norm (u - v) = l1Norm (v - u) :=
  by exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (u i) (v i)

end L1Norm

section InfectionMetrics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Peak infection prevalence vector $\mathbf{x}^*(P)$ with entries
$x_i^*(P) := \sup_{t \in \mathbb{N}} x_{P, i}(t)$ (Section 2.1, line 136). -/
noncomputable def peakInfectionVector (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) (x₀ : V → ℝ) (i : V) : ℝ :=
  ⨆ t : ℕ, deletedTrajectory h D B P x₀ t i

/-- Definitional expansion of `peakInfectionVector`. -/
theorem peakInfectionVector_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) (x₀ : V → ℝ) (i : V) :
    peakInfectionVector h D B P x₀ i = ⨆ t : ℕ, deletedTrajectory h D B P x₀ t i := by rfl

/-- Under `IsAdmissibleDSIS` and $\mathbf{x}(0) \in [0, 1]^V$, the trajectory values at node $i$
are bounded above by $1$. -/
theorem bddAbove_range_deletedTrajectory {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    {x₀ : V → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (i : V) :
    BddAbove (Set.range fun t : ℕ ↦ deletedTrajectory h D B P x₀ t i) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (deletedTrajectory_mem_Icc hassp P hx₀ t i).2

/-- Under `IsAdmissibleDSIS` and $\mathbf{x}(0) \in [0, 1]^V$, every time-step infection value
$x_{P, i}(t)$ is at most the peak infection value $x_i^*(P)$. -/
theorem deletedTrajectory_le_peakInfectionVector {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    {x₀ : V → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : V) :
    deletedTrajectory h D B P x₀ t i ≤ peakInfectionVector h D B P x₀ i :=
  by exact le_ciSup (bddAbove_range_deletedTrajectory hassp P hx₀ i) t

/-- In particular, at $t = 0$, $x_i(0) \le x_i^*(P) \le 1$. -/
theorem init_le_peakInfectionVector {G : SimpleGraph V} {h : ℝ} {D : V → ℝ}
    {B : Matrix V V ℝ} (hassp : IsAdmissibleDSIS G h D B) (P : Finset (Sym2 V))
    {x₀ : V → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (i : V) :
    x₀ i ≤ peakInfectionVector h D B P x₀ i ∧ peakInfectionVector h D B P x₀ i ≤ 1 :=
  by exact ⟨by simpa using deletedTrajectory_le_peakInfectionVector hassp P hx₀ 0 i,
    ciSup_le fun t ↦ (deletedTrajectory_mem_Icc hassp P hx₀ t i).2⟩

/-- **Definition 1 (Section 2.1, lines 137–139)**: The *increased number of infections*
$\sigma(P) := \|\mathbf{x}^*(P) - \mathbf{x}(0)\|_1$ of the network after removing edge set $P$. -/
noncomputable def sigma (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) : ℝ :=
  l1Norm (peakInfectionVector h D B P x₀ - x₀)

/-- Definitional expansion of `sigma`. -/
theorem sigma_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) :
    sigma h D B x₀ P = l1Norm (peakInfectionVector h D B P x₀ - x₀) := by rfl

/-- Because $x_i^*(P) \ge x_i(0)$, $\sigma(P) = \sum_{i \in V} (x_i^*(P) - x_i(0))$. -/
theorem sigma_eq_sum_sub {G : SimpleGraph V} {h : ℝ} {D : V → ℝ} {B : Matrix V V ℝ}
    (hassp : IsAdmissibleDSIS G h D B) {x₀ : V → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) (P : Finset (Sym2 V)) :
    sigma h D B x₀ P = ∑ i : V, (peakInfectionVector h D B P x₀ i - x₀ i) := by
  have hnn : ∀ i, 0 ≤ (peakInfectionVector h D B P x₀ - x₀) i := fun i ↦
    sub_nonneg.mpr (init_le_peakInfectionVector hassp P hx₀ i).1
  exact l1Norm_of_nonneg hnn

/-- **Definition 2 (Section 2.1, Equation (6), lines 141–147)**:
The *cumulative infection variation* up to time $t$:
$$\sigma'(P, t) := \sum_{l=0}^{t-1} \|\mathbf{x}_P(l) - \mathbf{x}_P(l+1)\|_1.$$ -/
def sigmaPrime (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) (t : ℕ) : ℝ :=
  ∑ l ∈ Finset.range t,
    l1Norm (deletedTrajectory h D B P x₀ l - deletedTrajectory h D B P x₀ (l + 1))

/-- Definitional expansion of `sigmaPrime`. -/
theorem sigmaPrime_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) (t : ℕ) :
    sigmaPrime h D B x₀ P t =
      ∑ l ∈ Finset.range t,
        l1Norm (deletedTrajectory h D B P x₀ l - deletedTrajectory h D B P x₀ (l + 1)) := by rfl

/-- Infinite-horizon two-sided cumulative infection variation
$\sigma'(P, \infty) := \sum_{l=0}^\infty \|\mathbf{x}_P(l) - \mathbf{x}_P(l+1)\|_1$. -/
noncomputable def sigmaPrimeInf (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) : ℝ :=
  ∑' l : ℕ, l1Norm (deletedTrajectory h D B P x₀ l - deletedTrajectory h D B P x₀ (l + 1))

/-- Definitional expansion of `sigmaPrimeInf`. -/
theorem sigmaPrimeInf_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) :
    sigmaPrimeInf h D B x₀ P =
      ∑' l : ℕ, l1Norm (deletedTrajectory h D B P x₀ l - deletedTrajectory h D B P x₀ (l + 1)) :=
  by rfl

/-- Positive cumulative infection variation up to time $t$, summing the one-sided positive infection
increments $\|(\mathbf{x}_P(l+1) - \mathbf{x}_P(l))_+\|_1$ over $l = 0, \dots, t-1$. -/
def sigmaPrimePos (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) (t : ℕ) : ℝ :=
  ∑ l ∈ Finset.range t, ∑ i : V,
    max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0

/-- Definitional expansion of `sigmaPrimePos`. -/
theorem sigmaPrimePos_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) (t : ℕ) :
    sigmaPrimePos h D B x₀ P t =
      ∑ l ∈ Finset.range t, ∑ i : V,
        max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 := by rfl

/-- Infinite-horizon positive cumulative infection variation
$\sigma'_+(P) := \sum_{l=0}^\infty \sum_{i \in V} \max(x_{P, i}(l+1) - x_{P, i}(l), 0)$. -/
noncomputable def sigmaPrimePosInf (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) : ℝ :=
  ∑' l : ℕ, ∑ i : V,
    max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0

/-- Definitional expansion of `sigmaPrimePosInf`. -/
theorem sigmaPrimePosInf_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) :
    sigmaPrimePosInf h D B x₀ P =
      ∑' l : ℕ, ∑ i : V,
        max (deletedTrajectory h D B P x₀ (l + 1) i - deletedTrajectory h D B P x₀ l i) 0 := by rfl

/-- Every finite-horizon positive cumulative variation is bounded by the two-sided cumulative
variation $\sigma'(P, t)$. -/
theorem sigmaPrimePos_le_sigmaPrime (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (P : Finset (Sym2 V)) (t : ℕ) :
    sigmaPrimePos h D B x₀ P t ≤ sigmaPrime h D B x₀ P t := by
  rw [sigmaPrimePos_def, sigmaPrime_def]
  refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.sub_apply, abs_sub_comm]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- **Problem 1 (`\label{problem}`, Section 2.1, lines 149–152)**:
Given a candidate edge set $Q \subseteq E$ and budget $k$, an edge subset $P^* \subseteq Q$ is an
optimal $k$-edge deletion solution if $|P^*| = k$ and $\sigma(P^*) \le \sigma(P)$ for every
$P \subseteq Q$ with $|P| = k$. -/
def IsOptimalEdgeDeletion (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) (Pstar : Finset (Sym2 V)) : Prop :=
  Pstar ⊆ Q ∧ Pstar.card = k ∧
    ∀ P : Finset (Sym2 V), P ⊆ Q → P.card = k → sigma h D B x₀ Pstar ≤ sigma h D B x₀ P

/-- Definitional expansion of `IsOptimalEdgeDeletion`. -/
theorem isOptimalEdgeDeletion_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) (k : ℕ) (Pstar : Finset (Sym2 V)) :
    IsOptimalEdgeDeletion h D B x₀ Q k Pstar ↔
      Pstar ⊆ Q ∧ Pstar.card = k ∧
        ∀ P : Finset (Sym2 V), P ⊆ Q → P.card = k →
          sigma h D B x₀ Pstar ≤ sigma h D B x₀ P := by rfl

/-- Existence of an optimal solution $P^* \subseteq Q$ for Problem 1 whenever $k \le |Q|$. -/
theorem exists_isOptimalEdgeDeletion (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (x₀ : V → ℝ)
    (Q : Finset (Sym2 V)) {k : ℕ} (hk : k ≤ Q.card) :
    ∃ Pstar : Finset (Sym2 V), IsOptimalEdgeDeletion h D B x₀ Q k Pstar := by
  have hne : (Q.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  obtain ⟨Pstar, hmem, hmin⟩ :=
    Finset.exists_min_image (Q.powersetCard k) (sigma h D B x₀) hne
  rw [Finset.mem_powersetCard] at hmem
  refine ⟨Pstar, hmem.1, hmem.2, fun P hPQ hPcard ↦ ?_⟩
  exact hmin P (Finset.mem_powersetCard.mpr ⟨hPQ, hPcard⟩)

end InfectionMetrics

/-! ### 4. Linearized State Transition Matrices -/

section TransitionMatrixDefs

variable {V : Type*} [DecidableEq V]

/-- State transition matrix $\mathbf{M} := \mathbf{I} - h \mathbf{D} + h \mathbf{B}$ of the
linearized D-SIS model (Section 2.2, line 166). -/
def transitionMatrix (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) : Matrix V V ℝ :=
  1 - h • Matrix.diagonal D + h • B

/-- Definitional expansion of `transitionMatrix`. -/
theorem transitionMatrix_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) :
    transitionMatrix h D B = 1 - h • Matrix.diagonal D + h • B := by rfl

/-- Entry evaluation of `transitionMatrix`. -/
theorem transitionMatrix_apply (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) (i j : V) :
    transitionMatrix h D B i j = (if i = j then 1 - h * D i else 0) + h * B i j := by
  simp only [transitionMatrix_def, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

/-- State transition matrix $\mathbf{M}_{-P} := \mathbf{I} - h \mathbf{D} + h \mathbf{B}_{-P}$ of
the D-SIS model after deleting edge set $P \subseteq E$ (Section 3, line 177). -/
def deletedTransitionMatrix (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) : Matrix V V ℝ :=
  transitionMatrix h D (deleteEdgesB B P)

/-- Definitional expansion of `deletedTransitionMatrix` in terms of `transitionMatrix`. -/
theorem deletedTransitionMatrix_eq_transitionMatrix (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) :
    deletedTransitionMatrix h D B P = transitionMatrix h D (deleteEdgesB B P) := by rfl

/-- Explicit matrix expansion of `deletedTransitionMatrix`. -/
theorem deletedTransitionMatrix_def (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) :
    deletedTransitionMatrix h D B P = 1 - h • Matrix.diagonal D + h • deleteEdgesB B P := by rfl

/-- Deleting $\emptyset$ from the transition matrix recovers $\mathbf{M}$. -/
@[simp, grind =]
theorem deletedTransitionMatrix_empty (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ) :
    deletedTransitionMatrix h D B ∅ = transitionMatrix h D B := by
  simp [deletedTransitionMatrix_eq_transitionMatrix]

/-- Algebraic identity $\mathbf{M}_{-P} + h \mathbf{D} - \mathbf{I} = h \mathbf{B}_{-P}$ appearing
in Theorem 2 (Equation (9), line 185). -/
@[simp, grind =]
theorem deletedTransitionMatrix_add_diag_sub_one (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    (P : Finset (Sym2 V)) :
    deletedTransitionMatrix h D B P + h • Matrix.diagonal D - 1 = h • deleteEdgesB B P := by
  ext i j
  simp only [deletedTransitionMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
  ring

/-- For any $e \notin P$,
$\mathbf{M}_{-P} - \mathbf{M}_{-(P \cup \{e\})} = h \cdot \mathrm{singleEdgeB}(B, e)$
independently of $P$. -/
theorem deletedTransitionMatrix_sub_insert (h : ℝ) (D : V → ℝ) (B : Matrix V V ℝ)
    {P : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ P) :
    deletedTransitionMatrix h D B P - deletedTransitionMatrix h D B (insert e P) =
      h • singleEdgeB B e := by
  calc
    deletedTransitionMatrix h D B P - deletedTransitionMatrix h D B (insert e P) =
        h • (deleteEdgesB B P - deleteEdgesB B (insert e P)) := by
      ext i j
      simp only [deletedTransitionMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    _ = h • singleEdgeB B e := by rw [deleteEdgesB_sub_insert he]

end TransitionMatrixDefs

end Papers.arxiv_2606_30142
