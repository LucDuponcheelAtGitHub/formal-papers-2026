module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, "One if by Land, Two if by Sea,
   Three if by Four Seas, and More to Come -- Values of Perception, Prediction, Communication,
   and Common Sense in Decision Making", arXiv:2601.06077 (v2),
   https://arxiv.org/abs/2601.06077. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2601_06077.Defs

/-!
# Multi-Agent Extension, Agent Importance, and Sequential Ordering

This module formalizes Section 5 ("Extension to multi-agent settings and applications") of
Aolin Xu, *"One if by Land, Two if by Sea, Three if by Four Seas, and More to Come — Values of
Perception, Prediction, Communication, and Common Sense in Decision Making"*
(`arXiv:2601.06077v2`).

## Main definitions

- `singleAgentExpectedLoss`, `IsOptimalSingleAgentPolicy`, `singleAgentRisk`: expected loss,
  optimality predicate, and minimum achievable expected loss when observing and making predictions
  based on a single agent $i \in \iota$.
- `firstAgentValuePolicy`, `firstAgentValue`: the first definition of the importance of agent $i$
  when taken into account before any other agent (Eq. `(27)`).
- `restrictAgents`, `restrictSubset`, `subsetAgentExpectedLoss`, `IsOptimalSubsetAgentPolicy`,
  `subsetAgentRisk`: restriction of the observable state profile $X^n$ to a subset
  $S \subseteq \iota$ of agents, and the resulting expected loss and minimum risk.
- `IsOptimalFullAgentPolicy`, `fullAgentRisk`: optimal policy $\psi^{*n}$ and minimum risk when
  all agents $X^n$ are observed.
- `leaveOneOutAgentValuePolicy`, `leaveOneOutAgentValue`: the leave-one-out definition of the
  importance of agent $i$ when all other agents $X^{n \setminus i}$ are already taken into
  account.
- `incrementalAgentValuePolicy`, `incrementalAgentValue`: incremental value of adding agent $i$
  after subset $S$ has already been observed (Eq. `(31)`).
- `IsGreedyFirstAgent`, `IsGreedyNextAgent`, `prefixAgents`: greedy agent selection criteria
  (Eqs. `(28)`–`(30)`) and prefix subsets along an agent ordering.
- `subsetMarginalProb`, `condSubsetDist`: marginal probability of a partial observation
  $X_S = x_S$ and the conditional joint distribution given $X_S = x_S$.

## Main results

- `firstAgentValuePolicy_nonneg`, `firstAgentValue_nonneg`,
  `singleAgentRisk_le_iff_firstAgentValue_le`: nonnegativity of first-agent importance and
  equivalence between minimizing single-agent risk (Eq. `(28)`) and maximizing first-agent value
  (Eq. `(27)`).
- `subsetAgentRisk_anti`, `subsetAgentRisk_empty`, `subsetAgentRisk_singleton`,
  `subsetAgentRisk_univ`: monotonic risk reduction under enlarging the observed agent subset and
  boundary identities at $\emptyset$, $\{i\}$, and `Finset.univ`.
- `leaveOneOutAgentValuePolicy_nonneg`, `leaveOneOutAgentValue_nonneg`: nonnegativity of
  leave-one-out agent importance.
- `incrementalAgentValue_nonneg`, `subsetAgentRisk_insert_le_iff_incrementalAgentValue_le`,
  `isGreedyNextAgent_iff_max_incrementalAgentValue`, `exists_isGreedyNextAgent`,
  `exists_greedyAgentOrder`: nonnegativity of incremental agent value, equivalence between greedy
  risk minimization and incremental value maximization, and existence of a greedy ordering.
- `sum_incrementalAgentValue_prefixAgents`: telescoping chain rule showing that the sum of
  incremental agent values along any agent ordering $\sigma : \mathrm{Fin}\ n \simeq \iota$ equals
  the total multi-agent value of perception and prediction.
- `sum_subsetMarginalProb_mul_policyExpectedLoss`, `subsetAgentRisk_condSubsetDist_union`,
  `incrementalAgentValue_condSubsetDist_eq_zero_of_mem`,
  `firstAgentValue_ne_leaveOneOutAgentValue_example`: law of total expectation under conditional
  partial-observation updates, vanishing incremental value of already-observed agents, and a
  concrete two-agent witness where first-agent importance and leave-one-out importance differ.

## Source correspondence

- `arxiv.tex` (`arXiv:2601.06077v2`, Section 5):
  - Eq. `(27)`: `firstAgentValuePolicy`, `firstAgentValue`, `firstAgentValuePolicy_nonneg`,
    `firstAgentValue_nonneg`.
  - Eqs. `(28)`–`(30)`: `IsGreedyFirstAgent`, `singleAgentRisk_le_iff_firstAgentValue_le`,
    `IsOptimalSubsetAgentPolicy`, `IsGreedyNextAgent`, `exists_isGreedyFirstAgent`,
    `exists_isGreedyNextAgent`, `exists_greedyAgentOrder`.
  - Leave-one-out agent value: `leaveOneOutAgentValuePolicy`, `leaveOneOutAgentValue`,
    `leaveOneOutAgentValue_nonneg`.
  - Eq. `(31)`: `incrementalAgentValuePolicy`, `incrementalAgentValue`,
    `incrementalAgentValue_nonneg`, `subsetAgentRisk_insert_le_iff_incrementalAgentValue_le`,
    `isGreedyNextAgent_iff_max_incrementalAgentValue`, `sum_incrementalAgentValue_prefixAgents`.
  - Conditional update given $X_S = x_S$: `subsetMarginalProb`, `condSubsetDist`,
    `isProbDist_condSubsetDist`, `sum_subsetMarginalProb_mul_policyExpectedLoss`,
    `subsetAgentRisk_condSubsetDist_union`, `incrementalAgentValue_condSubsetDist_eq_zero_of_mem`.
  - Order-dependence witness: `redundantTwoAgentDist`, `redundantTwoAgentLoss`,
    `firstAgentValue_ne_leaveOneOutAgentValue_example`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2601_06077

open scoped BigOperators
open Finset Set
open ProbabilityTheory (IsProbDist isProbDist_iff)

variable {ι X Y U : Type*}

/-! ### Helper for finite minimization -/

private lemma exists_min_of_finite' {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ a₀ : α, ∀ a : α, f a₀ ≤ f a := by
  cases nonempty_fintype α
  obtain ⟨a₀, _, ha₀⟩ := exists_min_image univ f univ_nonempty
  exact ⟨a₀, fun a ↦ ha₀ a (mem_univ a)⟩

/-! ### Single-agent perception and prediction and first definition of agent importance -/

/-- Expected loss $\mathbb{E}[\ell(X^n, Y^n, \psi(X_i))]$ of a policy $\psi : \mathsf{X} \to
\mathsf{U}$ that observes only the $i$-th agent's observable state $X_i$. -/
def singleAgentExpectedLoss [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i : ι) (ψ : X → U) : ℝ :=
  policyExpectedLoss ℓ P (fun xVec ↦ ψ (xVec i))

lemma singleAgentExpectedLoss_def [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i : ι) (ψ : X → U) :
    singleAgentExpectedLoss ℓ P i ψ = policyExpectedLoss ℓ P (fun xVec ↦ ψ (xVec i)) := rfl

@[simp]
lemma singleAgentExpectedLoss_const [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i : ι) (u : U) :
    singleAgentExpectedLoss ℓ P i (fun _ ↦ u) = jointExpectedLoss ℓ P u := rfl

/-- Optimality predicate $\psi_i^* \in \mathrm{argmin}_{\psi : \mathsf{X} \to \mathsf{U}}
\mathbb{E}[\ell(X^n, Y^n, \psi(X_i))]$ for a policy observing only agent $i$. -/
def IsOptimalSingleAgentPolicy [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i : ι) (psi_i : X → U) :
    Prop :=
  ∀ ψ : X → U, singleAgentExpectedLoss ℓ P i psi_i ≤ singleAgentExpectedLoss ℓ P i ψ

/-- On a finite nonempty action space, an optimal single-agent policy $\psi_i^*$ exists. -/
theorem exists_isOptimalSingleAgentPolicy [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    (i : ι) :
    ∃ psi_i : X → U, IsOptimalSingleAgentPolicy ℓ P i psi_i :=
  exists_min_of_finite' (singleAgentExpectedLoss ℓ P i)

/-- Minimum achievable expected loss $\inf_{\psi : \mathsf{X} \to \mathsf{U}}
\mathbb{E}[\ell(X^n, Y^n, \psi(X_i))]$ when observing and predicting based on agent $i$ alone. -/
def singleAgentRisk [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i : ι) : ℝ :=
  ⨅ ψ : X → U, singleAgentExpectedLoss ℓ P i ψ

/-- When $\psi_i^*$ minimizes single-agent expected loss, `singleAgentRisk ℓ P i` equals
`singleAgentExpectedLoss ℓ P i psi_i`. -/
theorem IsOptimalSingleAgentPolicy.singleAgentRisk_eq
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    {ℓ : (ι → X) → (ι → Y) → U → ℝ} {P : (ι → X) × (ι → Y) → ℝ} {i : ι} {psi_i : X → U}
    (hpsi : IsOptimalSingleAgentPolicy ℓ P i psi_i) :
    singleAgentRisk ℓ P i = singleAgentExpectedLoss ℓ P i psi_i := by
  have : Nonempty (X → U) := ⟨psi_i⟩
  have hbdd : BddBelow (Set.range (singleAgentExpectedLoss ℓ P i)) := by
    refine ⟨singleAgentExpectedLoss ℓ P i psi_i, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact hpsi ψ
  exact le_antisymm (ciInf_le hbdd psi_i) (le_ciInf hpsi)

/-- Observing a single agent $i$ never gives higher minimum expected loss than taking a blind
constant action. -/
theorem singleAgentRisk_le_jointRisk [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    (i : ι) :
    singleAgentRisk ℓ P i ≤ jointRisk ℓ P := by
  obtain ⟨u_star, hu_star⟩ := exists_isOptimalJointAction ℓ P
  obtain ⟨psi_i, hpsi_i⟩ := exists_isOptimalSingleAgentPolicy ℓ P i
  rw [hu_star.jointRisk_eq, hpsi_i.singleAgentRisk_eq,
    ← singleAgentExpectedLoss_const ℓ P i u_star]
  exact hpsi_i (fun _ ↦ u_star)

/-- Policy-level first definition of the value (importance) of agent $i$:
$\mathbb{E}[\ell(X^n, Y^n, u^*)] - \mathbb{E}[\ell(X^n, Y^n, \psi_i^*(X_i))]$. -/
def firstAgentValuePolicy [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i : ι)
    (u_star : U) (psi_i : X → U) : ℝ :=
  jointExpectedLoss ℓ P u_star - singleAgentExpectedLoss ℓ P i psi_i

/-- Risk-functional first definition of the value (importance) of agent $i$:
$\inf_{u \in \mathsf{U}} \mathbb{E}[\ell(X^n, Y^n, u)] -
\inf_{\psi : \mathsf{X} \to \mathsf{U}} \mathbb{E}[\ell(X^n, Y^n, \psi(X_i))]$. -/
def firstAgentValue [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i : ι) : ℝ :=
  jointRisk ℓ P - singleAgentRisk ℓ P i

/-- When $u^*$ and $\psi_i^*$ are optimal, `firstAgentValue ℓ P i` equals
`firstAgentValuePolicy ℓ P i u_star psi_i`. -/
theorem IsOptimalSingleAgentPolicy.firstAgentValue_eq
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    {ℓ : (ι → X) → (ι → Y) → U → ℝ} {P : (ι → X) × (ι → Y) → ℝ} {i : ι}
    {u_star : U} {psi_i : X → U} (hu : IsOptimalJointAction ℓ P u_star)
    (hpsi : IsOptimalSingleAgentPolicy ℓ P i psi_i) :
    firstAgentValue ℓ P i = firstAgentValuePolicy ℓ P i u_star psi_i := by
  rw [firstAgentValue, firstAgentValuePolicy, hu.jointRisk_eq, hpsi.singleAgentRisk_eq]

/-- The first-agent importance $\mathbb{E}[\ell(X^n, Y^n, u^*)] -
\mathbb{E}[\ell(X^n, Y^n, \psi_i^*(X_i))]$ is always nonnegative. -/
theorem firstAgentValuePolicy_nonneg [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    {ℓ : (ι → X) → (ι → Y) → U → ℝ} {P : (ι → X) × (ι → Y) → ℝ} {i : ι}
    (u_star : U) {psi_i : X → U} (hpsi : IsOptimalSingleAgentPolicy ℓ P i psi_i) :
    0 ≤ firstAgentValuePolicy ℓ P i u_star psi_i := by
  rw [firstAgentValuePolicy, ← singleAgentExpectedLoss_const ℓ P i u_star]
  exact sub_nonneg.mpr (hpsi (fun _ ↦ u_star))

/-- On a finite nonempty action space, the risk-functional first-agent value `firstAgentValue` is
nonnegative. -/
theorem firstAgentValue_nonneg [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    (i : ι) :
    0 ≤ firstAgentValue ℓ P i :=
  sub_nonneg.mpr (singleAgentRisk_le_jointRisk ℓ P i)

/-- Equivalence between choosing the first agent $i_1$ to minimize the single-agent risk
$\mathbb{E}[\ell(X^n, Y^n, \psi_i^*(X_i))]$ and maximizing the first-agent value
$\mathbb{E}[\ell(X^n, Y^n, u^*)] - \mathbb{E}[\ell(X^n, Y^n, \psi_i^*(X_i))]$. -/
theorem singleAgentRisk_le_iff_firstAgentValue_le
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i₁ i₂ : ι) :
    singleAgentRisk ℓ P i₁ ≤ singleAgentRisk ℓ P i₂ ↔
      firstAgentValue ℓ P i₂ ≤ firstAgentValue ℓ P i₁ :=
  (sub_le_sub_iff_left (jointRisk ℓ P)).symm

/-- Policy-witness equivalence between comparing single-agent expected losses and comparing
first-agent values relative to a fixed action $u^*$. -/
theorem singleAgentExpectedLoss_le_iff_firstAgentValuePolicy_le
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (u_star : U)
    (i₁ i₂ : ι) (psi₁ psi₂ : X → U) :
    singleAgentExpectedLoss ℓ P i₁ psi₁ ≤ singleAgentExpectedLoss ℓ P i₂ psi₂ ↔
      firstAgentValuePolicy ℓ P i₂ u_star psi₂ ≤ firstAgentValuePolicy ℓ P i₁ u_star psi₁ :=
  (sub_le_sub_iff_left (jointExpectedLoss ℓ P u_star)).symm

/-! ### Subset-observation policies, leave-one-out agent value, and full-observation risk -/

/-- Restriction of a full observable state profile $x^n : \iota \to \mathsf{X}$ to a subset
$S : \mathrm{Finset}\ \iota$ of observed agents. -/
def restrictAgents (S : Finset ι) (xVec : ι → X) : S → X :=
  fun j ↦ xVec j.1

@[simp]
lemma restrictAgents_apply (S : Finset ι) (xVec : ι → X) (j : S) :
    restrictAgents S xVec j = xVec j.1 := rfl

/-- Restriction of a partial observation profile from $T$ to a subset $S \subseteq T$. -/
def restrictSubset {S T : Finset ι} (hST : S ⊆ T) (xT : T → X) : S → X :=
  fun j ↦ xT ⟨j.1, hST j.2⟩

@[simp]
lemma restrictSubset_apply {S T : Finset ι} (hST : S ⊆ T) (xT : T → X) (j : S) :
    restrictSubset hST xT j = xT ⟨j.1, hST j.2⟩ := rfl

@[simp]
lemma restrictSubset_restrictAgents {S T : Finset ι} (hST : S ⊆ T) (xVec : ι → X) :
    restrictSubset hST (restrictAgents T xVec) = restrictAgents S xVec := rfl

/-- Expected loss $\mathbb{E}[\ell(X^n, Y^n, \psi(X_S))]$ of a policy
$\psi : (S \to \mathsf{X}) \to \mathsf{U}$ that observes the states $(X_j)_{j \in S}$ of agents in
$S$. -/
def subsetAgentExpectedLoss [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι)
    (ψ : (S → X) → U) : ℝ :=
  policyExpectedLoss ℓ P (fun xVec ↦ ψ (restrictAgents S xVec))

lemma subsetAgentExpectedLoss_def [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι)
    (ψ : (S → X) → U) :
    subsetAgentExpectedLoss ℓ P S ψ =
      policyExpectedLoss ℓ P (fun xVec ↦ ψ (restrictAgents S xVec)) := rfl

@[simp]
lemma subsetAgentExpectedLoss_const [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι) (u : U) :
    subsetAgentExpectedLoss ℓ P S (fun _ ↦ u) = jointExpectedLoss ℓ P u := rfl

@[simp]
lemma subsetAgentExpectedLoss_comp_restrictSubset
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) {S T : Finset ι}
    (hST : S ⊆ T) (ψ : (S → X) → U) :
    subsetAgentExpectedLoss ℓ P T (fun xT ↦ ψ (restrictSubset hST xT)) =
      subsetAgentExpectedLoss ℓ P S ψ := rfl

/-- Optimality predicate $\psi_S^* \in \mathrm{argmin}_{\psi : \mathsf{X}^{|S|} \to
\mathsf{U}} \mathbb{E}[\ell(X^n, Y^n, \psi(X_S))]$ for a policy observing the subset $S$ of
agents. -/
def IsOptimalSubsetAgentPolicy [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι)
    (psi_S : (S → X) → U) : Prop :=
  ∀ ψ : (S → X) → U, subsetAgentExpectedLoss ℓ P S psi_S ≤ subsetAgentExpectedLoss ℓ P S ψ

/-- On a finite nonempty action space, an optimal subset-observation policy $\psi_S^*$ exists for
every subset $S$. -/
theorem exists_isOptimalSubsetAgentPolicy [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    (S : Finset ι) :
    ∃ psi_S : (S → X) → U, IsOptimalSubsetAgentPolicy ℓ P S psi_S :=
  exists_min_of_finite' (subsetAgentExpectedLoss ℓ P S)

/-- Minimum achievable expected loss $\inf_{\psi : (S \to \mathsf{X}) \to \mathsf{U}}
\mathbb{E}[\ell(X^n, Y^n, \psi(X_S))]$ when observing the subset $S$ of agents. -/
def subsetAgentRisk [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι) : ℝ :=
  ⨅ ψ : (S → X) → U, subsetAgentExpectedLoss ℓ P S ψ

/-- When $\psi_S^*$ minimizes subset expected loss, `subsetAgentRisk ℓ P S` equals
`subsetAgentExpectedLoss ℓ P S psi_S`. -/
theorem IsOptimalSubsetAgentPolicy.subsetAgentRisk_eq
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    {ℓ : (ι → X) → (ι → Y) → U → ℝ} {P : (ι → X) × (ι → Y) → ℝ} {S : Finset ι}
    {psi_S : (S → X) → U} (hpsi : IsOptimalSubsetAgentPolicy ℓ P S psi_S) :
    subsetAgentRisk ℓ P S = subsetAgentExpectedLoss ℓ P S psi_S := by
  have : Nonempty ((S → X) → U) := ⟨psi_S⟩
  have hbdd : BddBelow (Set.range (subsetAgentExpectedLoss ℓ P S)) := by
    refine ⟨subsetAgentExpectedLoss ℓ P S psi_S, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact hpsi ψ
  exact le_antisymm (ciInf_le hbdd psi_S) (le_ciInf hpsi)

/-- Enlarging the set of observed agents from $S$ to $T \supseteq S$ never increases the minimum
achievable expected loss (policy-witness version). -/
theorem IsOptimalSubsetAgentPolicy.le_of_subset
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    {ℓ : (ι → X) → (ι → Y) → U → ℝ} {P : (ι → X) × (ι → Y) → ℝ} {S T : Finset ι}
    (hST : S ⊆ T) (psi_S : (S → X) → U) {psi_T : (T → X) → U}
    (hpsi_T : IsOptimalSubsetAgentPolicy ℓ P T psi_T) :
    subsetAgentExpectedLoss ℓ P T psi_T ≤ subsetAgentExpectedLoss ℓ P S psi_S := by
  rw [← subsetAgentExpectedLoss_comp_restrictSubset ℓ P hST psi_S]
  exact hpsi_T (fun xT ↦ psi_S (restrictSubset hST xT))

/-- Enlarging the set of observed agents from $S$ to $T \supseteq S$ monotonically reduces the
subset observation risk. -/
theorem subsetAgentRisk_anti [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    {S T : Finset ι} (hST : S ⊆ T) :
    subsetAgentRisk ℓ P T ≤ subsetAgentRisk ℓ P S := by
  obtain ⟨psi_S, hpsi_S⟩ := exists_isOptimalSubsetAgentPolicy ℓ P S
  obtain ⟨psi_T, hpsi_T⟩ := exists_isOptimalSubsetAgentPolicy ℓ P T
  rw [hpsi_S.subsetAgentRisk_eq, hpsi_T.subsetAgentRisk_eq]
  exact hpsi_T.le_of_subset hST psi_S

/-- Observing no agents ($S = \emptyset$) reduces to the blind prior risk `jointRisk ℓ P`. -/
@[simp]
theorem subsetAgentRisk_empty [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) :
    subsetAgentRisk ℓ P ∅ = jointRisk ℓ P := by
  obtain ⟨psi_0, hpsi_0⟩ := exists_isOptimalSubsetAgentPolicy ℓ P ∅
  obtain ⟨u_star, hu_star⟩ := exists_isOptimalJointAction ℓ P
  rw [hpsi_0.subsetAgentRisk_eq, hu_star.jointRisk_eq]
  have h_const_eq : (fun xVec : ι → X ↦ psi_0 (restrictAgents ∅ xVec)) =
      fun _ ↦ psi_0 (fun j ↦ (Finset.notMem_empty j.1 j.2).elim) := by
    ext xVec
    congr 1
    ext j
    exact (Finset.notMem_empty j.1 j.2).elim
  have h_le : jointExpectedLoss ℓ P u_star ≤ subsetAgentExpectedLoss ℓ P ∅ psi_0 := by
    rw [subsetAgentExpectedLoss_def, h_const_eq, policyExpectedLoss_const]
    exact hu_star _
  have h_ge : subsetAgentExpectedLoss ℓ P ∅ psi_0 ≤ jointExpectedLoss ℓ P u_star := by
    rw [← subsetAgentExpectedLoss_const ℓ P ∅ u_star]
    exact hpsi_0 _
  exact le_antisymm h_ge h_le

/-- Observing a singleton subset $S = \{i\}$ reduces to `singleAgentRisk ℓ P i`. -/
@[simp]
theorem subsetAgentRisk_singleton [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    (i : ι) :
    subsetAgentRisk ℓ P {i} = singleAgentRisk ℓ P i := by
  obtain ⟨psi_s, hpsi_s⟩ := exists_isOptimalSubsetAgentPolicy ℓ P {i}
  obtain ⟨psi_i, hpsi_i⟩ := exists_isOptimalSingleAgentPolicy ℓ P i
  rw [hpsi_s.subsetAgentRisk_eq, hpsi_i.singleAgentRisk_eq]
  have h1 : singleAgentExpectedLoss ℓ P i (fun x ↦ psi_s (fun _ ↦ x)) =
      subsetAgentExpectedLoss ℓ P {i} psi_s := by
    rw [singleAgentExpectedLoss_def, subsetAgentExpectedLoss_def]
    congr 1
    ext xVec
    congr 1
    ext ⟨j, hj⟩
    cases Finset.mem_singleton.mp hj
    rfl
  have h2 :
      subsetAgentExpectedLoss ℓ P {i} (fun xS ↦ psi_i (xS ⟨i, Finset.mem_singleton_self i⟩)) =
        singleAgentExpectedLoss ℓ P i psi_i := rfl
  exact le_antisymm (h2 ▸ hpsi_s _) (h1 ▸ hpsi_i _)

/-- Optimality predicate $\psi^{*n} \in \mathrm{argmin}_{\psi : \mathsf{X}^n \to \mathsf{U}}
\mathbb{E}[\ell(X^n, Y^n, \psi(X^n))]$ for the full-observation multi-agent policy. -/
def IsOptimalFullAgentPolicy [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (psi_full : (ι → X) → U) :
    Prop :=
  ∀ ψ : (ι → X) → U, policyExpectedLoss ℓ P psi_full ≤ policyExpectedLoss ℓ P ψ

/-- On a finite nonempty action space, an optimal full-observation multi-agent policy
$\psi^{*n}$ exists. -/
theorem exists_isOptimalFullAgentPolicy [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) :
    ∃ psi_full : (ι → X) → U, IsOptimalFullAgentPolicy ℓ P psi_full :=
  exists_min_of_finite' (policyExpectedLoss ℓ P)

/-- Full-observation multi-agent risk
$\inf_{\psi : \mathsf{X}^n \to \mathsf{U}} \mathbb{E}[\ell(X^n, Y^n, \psi(X^n))]$. -/
def fullAgentRisk [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) : ℝ :=
  ⨅ ψ : (ι → X) → U, policyExpectedLoss ℓ P ψ

/-- When $\psi^{*n}$ minimizes full-observation expected loss, `fullAgentRisk ℓ P` equals
`policyExpectedLoss ℓ P psi_full`. -/
theorem IsOptimalFullAgentPolicy.fullAgentRisk_eq
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    {ℓ : (ι → X) → (ι → Y) → U → ℝ} {P : (ι → X) × (ι → Y) → ℝ} {psi_full : (ι → X) → U}
    (hpsi : IsOptimalFullAgentPolicy ℓ P psi_full) :
    fullAgentRisk ℓ P = policyExpectedLoss ℓ P psi_full := by
  have : Nonempty ((ι → X) → U) := ⟨psi_full⟩
  have hbdd : BddBelow (Set.range (policyExpectedLoss ℓ P)) := by
    refine ⟨policyExpectedLoss ℓ P psi_full, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact hpsi ψ
  exact le_antisymm (ciInf_le hbdd psi_full) (le_ciInf hpsi)

/-- Observing all agents ($S = \mathrm{Finset.univ}$) coincides with `fullAgentRisk ℓ P`. -/
@[simp]
theorem subsetAgentRisk_univ [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) :
    subsetAgentRisk ℓ P Finset.univ = fullAgentRisk ℓ P := by
  obtain ⟨psi_u, hpsi_u⟩ := exists_isOptimalSubsetAgentPolicy ℓ P Finset.univ
  obtain ⟨psi_full, hpsi_full⟩ := exists_isOptimalFullAgentPolicy ℓ P
  rw [hpsi_u.subsetAgentRisk_eq, hpsi_full.fullAgentRisk_eq]
  have h1 : policyExpectedLoss ℓ P (fun xVec ↦ psi_u (restrictAgents Finset.univ xVec)) =
      subsetAgentExpectedLoss ℓ P Finset.univ psi_u := rfl
  have h2 :
      subsetAgentExpectedLoss ℓ P Finset.univ
        (fun xS ↦ psi_full (fun i ↦ xS ⟨i, Finset.mem_univ i⟩)) =
        policyExpectedLoss ℓ P psi_full := rfl
  exact le_antisymm (h2 ▸ hpsi_u _) (h1 ▸ hpsi_full _)

/-- Policy-level leave-one-out value (importance) of agent $i$ when all other agents
$X^{n \setminus i}$ are already taken into account:
$\mathbb{E}[\ell(X^n, Y^n, \psi^{*n \setminus i}(X^{n \setminus i}))] -
\mathbb{E}[\ell(X^n, Y^n, \psi^{*n}(X^n))]$. -/
def leaveOneOutAgentValuePolicy [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i : ι)
    (psi_without_i : (↥(Finset.univ.erase i) → X) → U) (psi_full : (ι → X) → U) : ℝ :=
  subsetAgentExpectedLoss ℓ P (Finset.univ.erase i) psi_without_i -
    policyExpectedLoss ℓ P psi_full

/-- Risk-functional leave-one-out value (importance) of agent $i$:
`subsetAgentRisk ℓ P (Finset.univ.erase i) - subsetAgentRisk ℓ P Finset.univ`. -/
def leaveOneOutAgentValue [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i : ι) : ℝ :=
  subsetAgentRisk ℓ P (Finset.univ.erase i) - subsetAgentRisk ℓ P Finset.univ

/-- On a finite nonempty action space, `leaveOneOutAgentValue ℓ P i` equals
`subsetAgentRisk ℓ P (Finset.univ.erase i) - fullAgentRisk ℓ P`. -/
theorem leaveOneOutAgentValue_eq_sub_fullAgentRisk [Fintype ι] [DecidableEq ι]
    [Fintype X] [Fintype Y] [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ)
    (P : (ι → X) × (ι → Y) → ℝ) (i : ι) :
    leaveOneOutAgentValue ℓ P i =
      subsetAgentRisk ℓ P (Finset.univ.erase i) - fullAgentRisk ℓ P := by
  rw [leaveOneOutAgentValue, subsetAgentRisk_univ]

/-- The policy-level leave-one-out agent value is nonnegative whenever `psi_full` minimizes full
expected loss. -/
theorem leaveOneOutAgentValuePolicy_nonneg [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    {ℓ : (ι → X) → (ι → Y) → U → ℝ} {P : (ι → X) × (ι → Y) → ℝ} (i : ι)
    (psi_without_i : (↥(Finset.univ.erase i) → X) → U) {psi_full : (ι → X) → U}
    (hpsi_full : IsOptimalFullAgentPolicy ℓ P psi_full) :
    0 ≤ leaveOneOutAgentValuePolicy ℓ P i psi_without_i psi_full := by
  rw [leaveOneOutAgentValuePolicy, subsetAgentExpectedLoss]
  exact sub_nonneg.mpr (hpsi_full (fun xVec ↦ psi_without_i (restrictAgents _ xVec)))

/-- On a finite nonempty action space, the risk-functional leave-one-out agent value is
nonnegative. -/
theorem leaveOneOutAgentValue_nonneg [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    (i : ι) :
    0 ≤ leaveOneOutAgentValue ℓ P i :=
  sub_nonneg.mpr (subsetAgentRisk_anti ℓ P (Finset.subset_univ (Finset.univ.erase i)))

/-! ### Sequential / greedy ordering and incremental agent value -/

/-- Policy-level incremental value of adding agent $i$ when subset $S$ has already been taken into
account. -/
def incrementalAgentValuePolicy [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι) (i : ι)
    (psi_S : (S → X) → U) (psi_Si : (↥(insert i S) → X) → U) : ℝ :=
  subsetAgentExpectedLoss ℓ P S psi_S - subsetAgentExpectedLoss ℓ P (insert i S) psi_Si

/-- Risk-functional incremental value of adding agent $i$ when subset $S = \{i_1, \dots, i_{k-1}\}$
has already been taken into account:
$\mathbb{E}[\ell(X^n, Y^n, \psi^*_S(X_S))] -
\mathbb{E}[\ell(X^n, Y^n, \psi^*_{S \cup \{i\}}(X_S, X_i))]$. -/
def incrementalAgentValue [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι) (i : ι) : ℝ :=
  subsetAgentRisk ℓ P S - subsetAgentRisk ℓ P (insert i S)

/-- The policy-level incremental value is nonnegative whenever `psi_Si` is optimal for
`insert i S`. -/
theorem incrementalAgentValuePolicy_nonneg [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    {ℓ : (ι → X) → (ι → Y) → U → ℝ} {P : (ι → X) × (ι → Y) → ℝ} (S : Finset ι) (i : ι)
    (psi_S : (S → X) → U) {psi_Si : (↥(insert i S) → X) → U}
    (hpsi_Si : IsOptimalSubsetAgentPolicy ℓ P (insert i S) psi_Si) :
    0 ≤ incrementalAgentValuePolicy ℓ P S i psi_S psi_Si :=
  sub_nonneg.mpr (hpsi_Si.le_of_subset (Finset.subset_insert i S) psi_S)

/-- On a finite nonempty action space, the risk-functional incremental value `incrementalAgentValue`
is nonnegative. -/
theorem incrementalAgentValue_nonneg [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    (S : Finset ι) (i : ι) :
    0 ≤ incrementalAgentValue ℓ P S i :=
  sub_nonneg.mpr (subsetAgentRisk_anti ℓ P (Finset.subset_insert i S))

/-- Adding an agent already in $S$ has zero incremental value. -/
@[simp]
theorem incrementalAgentValue_of_mem [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) {S : Finset ι} {i : ι}
    (hi : i ∈ S) :
    incrementalAgentValue ℓ P S i = 0 := by
  simp [incrementalAgentValue, Finset.insert_eq_of_mem hi]

/-- At $S = \emptyset$, the incremental value of agent $i$ coincides with
`firstAgentValue ℓ P i`. -/
@[simp]
theorem incrementalAgentValue_empty [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    (i : ι) :
    incrementalAgentValue ℓ P ∅ i = firstAgentValue ℓ P i := by
  simp [incrementalAgentValue, firstAgentValue]

/-- At $S = \mathrm{Finset.univ.erase}\ i$, the incremental value of agent $i$ coincides with
`leaveOneOutAgentValue ℓ P i`. -/
@[simp]
theorem incrementalAgentValue_erase_univ [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i : ι) :
    incrementalAgentValue ℓ P (Finset.univ.erase i) i = leaveOneOutAgentValue ℓ P i := by
  simp [incrementalAgentValue, leaveOneOutAgentValue, Finset.insert_erase (Finset.mem_univ i)]

/-- For a fixed subset $S = \{i_1, \dots, i_{k-1}\}$ of already observed agents, minimizing the
$k$-agent risk $\mathbb{E}[\ell(X^n, Y^n, \psi^*_{S \cup \{i\}}(X_S, X_i))]$ over $i \notin S$
is equivalent to maximizing the incremental value of the $k$-th agent. -/
theorem subsetAgentRisk_insert_le_iff_incrementalAgentValue_le
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι) (i j : ι) :
    subsetAgentRisk ℓ P (insert i S) ≤ subsetAgentRisk ℓ P (insert j S) ↔
      incrementalAgentValue ℓ P S j ≤ incrementalAgentValue ℓ P S i :=
  (sub_le_sub_iff_left (subsetAgentRisk ℓ P S)).symm

/-- Greedy first-agent selection criterion $i_1 \in \mathrm{argmin}_{i \in [n]}
\mathbb{E}[\ell(X^n, Y^n, \psi_i^*(X_i))]$. -/
def IsGreedyFirstAgent [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i₁ : ι) : Prop :=
  ∀ j : ι, singleAgentRisk ℓ P i₁ ≤ singleAgentRisk ℓ P j

/-- An agent minimizes `singleAgentRisk` if and only if it maximizes `firstAgentValue`. -/
theorem isGreedyFirstAgent_iff_max_firstAgentValue
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (i₁ : ι) :
    IsGreedyFirstAgent ℓ P i₁ ↔ ∀ j : ι, firstAgentValue ℓ P j ≤ firstAgentValue ℓ P i₁ := by
  simp [IsGreedyFirstAgent, singleAgentRisk_le_iff_firstAgentValue_le]

/-- On finite nonempty agent and action spaces, a greedy first agent and its optimal single-agent
policy exist. -/
theorem exists_isGreedyFirstAgent [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) :
    ∃ (i₁ : ι) (psi_i : X → U),
      IsOptimalSingleAgentPolicy ℓ P i₁ psi_i ∧ IsGreedyFirstAgent ℓ P i₁ := by
  obtain ⟨i₁, hi₁⟩ := exists_min_of_finite' (singleAgentRisk ℓ P)
  obtain ⟨psi_i, hpsi_i⟩ := exists_isOptimalSingleAgentPolicy ℓ P i₁
  exact ⟨i₁, psi_i, hpsi_i, hi₁⟩

/-- Greedy $k$-th agent selection criterion
$i_k \in \mathrm{argmin}_{i \in [n] \setminus S}
\mathbb{E}[\ell(X^n, Y^n, \psi^*_{S \cup \{i\}}(X_S, X_i))]$. -/
def IsGreedyNextAgent [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι) (i : ι) :
    Prop :=
  i ∉ S ∧ ∀ j ∉ S, subsetAgentRisk ℓ P (insert i S) ≤ subsetAgentRisk ℓ P (insert j S)

/-- Choosing the next agent by minimizing $k$-agent risk is equivalent to maximizing the
incremental agent value among all remaining agents $j \notin S$. -/
theorem isGreedyNextAgent_iff_max_incrementalAgentValue
    [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι) (i : ι) :
    IsGreedyNextAgent ℓ P S i ↔
      i ∉ S ∧ ∀ j ∉ S, incrementalAgentValue ℓ P S j ≤ incrementalAgentValue ℓ P S i := by
  simp [IsGreedyNextAgent, subsetAgentRisk_insert_le_iff_incrementalAgentValue_le]

/-- At the empty subset $S = \emptyset$, greedy next-agent selection reduces to greedy
first-agent selection. -/
@[simp]
theorem isGreedyNextAgent_empty_iff [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    (i₁ : ι) :
    IsGreedyNextAgent ℓ P ∅ i₁ ↔ IsGreedyFirstAgent ℓ P i₁ := by
  simp [IsGreedyNextAgent, IsGreedyFirstAgent]

/-- For any proper subset $S \neq \mathrm{Finset.univ}$ of agents and finite nonempty action space,
a greedy next agent $i \notin S$ and optimal policy for `insert i S` exist. -/
theorem exists_isGreedyNextAgent [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ)
    {S : Finset ι} (hS : S ≠ Finset.univ) :
    ∃ (i : ι) (psi_Si : (↥(insert i S) → X) → U),
      IsGreedyNextAgent ℓ P S i ∧ IsOptimalSubsetAgentPolicy ℓ P (insert i S) psi_Si := by
  have h_compl : (Sᶜ : Finset ι).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
    exact hS
  obtain ⟨i, hi_mem, hi_min⟩ :=
    Finset.exists_min_image Sᶜ (fun j ↦ subsetAgentRisk ℓ P (insert j S)) h_compl
  obtain ⟨psi_Si, hpsi_Si⟩ := exists_isOptimalSubsetAgentPolicy ℓ P (insert i S)
  exact ⟨i, psi_Si,
    ⟨Finset.mem_compl.mp hi_mem, fun j hj ↦ hi_min j (Finset.mem_compl.mpr hj)⟩, hpsi_Si⟩

/-! ### Prefix agent subsets along an ordering and telescoping chain rule -/

/-- The prefix subset $\{i_1, \dots, i_k\}$ of the first $k$ agents along an ordering
$\sigma : \mathrm{Fin}\ n \simeq \iota$. -/
def prefixAgents {n : ℕ} (σ : Fin n ≃ ι) (k : ℕ) : Finset ι :=
  (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)).map σ.toEmbedding

@[simp]
lemma prefixAgents_zero {n : ℕ} (σ : Fin n ≃ ι) :
    prefixAgents σ 0 = ∅ := by
  ext i
  simp [prefixAgents]

@[simp]
lemma prefixAgents_length {n : ℕ} [Fintype ι] (σ : Fin n ≃ ι) :
    prefixAgents σ n = Finset.univ := by
  ext i
  simp only [prefixAgents, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, iff_true]
  exact ⟨σ.symm i, (σ.symm i).2, σ.apply_symm_apply i⟩

lemma notMem_prefixAgents_self {n : ℕ} (σ : Fin n ≃ ι) (k : Fin n) :
    σ k ∉ prefixAgents σ k.1 := by
  simp only [prefixAgents, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  exact Nat.lt_irrefl k.1

lemma prefixAgents_succ {n : ℕ} [DecidableEq ι] (σ : Fin n ≃ ι) (k : Fin n) :
    prefixAgents σ (k.1 + 1) = insert (σ k) (prefixAgents σ k.1) := by
  ext i
  simp only [prefixAgents, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inr ⟨j, hlt, rfl⟩
    · exact Or.inl (congrArg σ (Fin.ext heq))
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨k, Nat.lt_succ_self k.1, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

/-- Telescoping chain rule for incremental agent importance: along any agent ordering
$\sigma : \mathrm{Fin}\ n \simeq \iota$, the sum of the incremental values of adding $\sigma(k)$
after the first $k$ agents equals the total multi-agent value of perception and prediction
`jointRisk ℓ P - fullAgentRisk ℓ P`. -/
theorem sum_incrementalAgentValue_prefixAgents {n : ℕ} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Fintype Y] [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ)
    (P : (ι → X) × (ι → Y) → ℝ) (σ : Fin n ≃ ι) :
    (∑ k : Fin n, incrementalAgentValue ℓ P (prefixAgents σ k.1) (σ k)) =
      jointRisk ℓ P - fullAgentRisk ℓ P := by
  have h_step : ∀ k : Fin n,
      incrementalAgentValue ℓ P (prefixAgents σ k.1) (σ k) =
        subsetAgentRisk ℓ P (prefixAgents σ k.1) -
          subsetAgentRisk ℓ P (prefixAgents σ (k.1 + 1)) := by
    intro k
    rw [incrementalAgentValue, prefixAgents_succ]
  simp_rw [h_step]
  rw [Fin.sum_univ_eq_sum_range
    (fun m ↦ subsetAgentRisk ℓ P (prefixAgents σ m) -
      subsetAgentRisk ℓ P (prefixAgents σ (m + 1))) n]
  rw [Finset.sum_range_sub' (fun m ↦ subsetAgentRisk ℓ P (prefixAgents σ m)) n]
  rw [prefixAgents_zero, subsetAgentRisk_empty, prefixAgents_length, subsetAgentRisk_univ]

private lemma exists_greedyPrefixEmbedding [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) :
    ∀ k : ℕ, k ≤ Fintype.card ι →
      ∃ f : Fin k ↪ ι, ∀ j : Fin k,
        IsGreedyNextAgent ℓ P
          ((Finset.univ.filter fun r : Fin k ↦ r.1 < j.1).map f) (f j) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨⟨Fin.elim0, fun a _ ↦ a.elim0⟩, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hk)
    let S : Finset ι := Finset.univ.map f
    have hcard : S.card = k := by simp [S]
    have hS : S ≠ Finset.univ := by
      intro h_univ
      have h_eq : S.card = Fintype.card ι := by rw [h_univ, Finset.card_univ]
      omega
    obtain ⟨i, _, hi_greedy, _⟩ := exists_isGreedyNextAgent ℓ P hS
    have hi_not_mem : ∀ r : Fin k, f r ≠ i := by
      intro r hr
      exact hi_greedy.1 (hr ▸ Finset.mem_map_of_mem f (Finset.mem_univ r))
    let f' : Fin (k + 1) ↪ ι :=
      ⟨fun a ↦ if h : a.1 < k then f ⟨a.1, h⟩ else i, by
        intro a b hab
        by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
        · simp only [ha, hb, ↓reduceDIte] at hab
          have hfin := congrArg Fin.val (f.injective hab)
          exact Fin.ext hfin
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd hab (hi_not_mem ⟨a.1, ha⟩)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd hab.symm (hi_not_mem ⟨b.1, hb⟩)
        · exact Fin.ext (by omega)⟩
    have hf'_lt : ∀ (a : Fin (k + 1)) (ha : a.1 < k), f' a = f ⟨a.1, ha⟩ := by
      intro a ha
      change (if h : a.1 < k then f ⟨a.1, h⟩ else i) = f ⟨a.1, ha⟩
      simp [ha]
    have hf'_eq : ∀ (a : Fin (k + 1)), ¬a.1 < k → f' a = i := by
      intro a ha
      change (if h : a.1 < k then f ⟨a.1, h⟩ else i) = i
      simp [ha]
    refine ⟨f', fun j ↦ ?_⟩
    by_cases hj : j.1 < k
    · have hset : (Finset.univ.filter fun q : Fin (k + 1) ↦ q.1 < j.1).map f' =
          (Finset.univ.filter fun q : Fin k ↦ q.1 < j.1).map f := by
        ext a
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx' : x.1 < k := hx.trans hj
          exact ⟨⟨x.1, hx'⟩, hx, (hf'_lt x hx').symm⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.castSucc, hx, hf'_lt x.castSucc x.isLt⟩
      rw [hset, hf'_lt j hj]
      exact hf ⟨j.1, hj⟩
    · have hj_eq : j.1 = k := by omega
      have hset : (Finset.univ.filter fun q : Fin (k + 1) ↦ q.1 < j.1).map f' = S := by
        ext a
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx' : x.1 < k := by omega
          exact ⟨⟨x.1, hx'⟩, (hf'_lt x hx').symm⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x.castSucc, by dsimp [Fin.castSucc]; omega, hf'_lt x.castSucc x.isLt⟩
      rw [hset, hf'_eq j hj]
      exact hi_greedy

/-- For any finite multi-agent decision problem with finite nonempty action space, there exists a
greedy ordering $\sigma : \mathrm{Fin}\ |\iota| \simeq \iota$ of the agents satisfying the
sequential greedy selection criterion at every step. -/
theorem exists_greedyAgentOrder [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ) (P : (ι → X) × (ι → Y) → ℝ) :
    ∃ σ : Fin (Fintype.card ι) ≃ ι,
      ∀ k : Fin (Fintype.card ι), IsGreedyNextAgent ℓ P (prefixAgents σ k.1) (σ k) := by
  obtain ⟨f, hf⟩ := exists_greedyPrefixEmbedding ℓ P (Fintype.card ι) le_rfl
  let σ : Fin (Fintype.card ι) ≃ ι :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, Fintype.card_fin (Fintype.card ι)⟩)
  refine ⟨σ, fun k ↦ ?_⟩
  have h_emb : σ.toEmbedding = f := by
    ext x
    rfl
  have hpref : prefixAgents σ k.1 =
      (Finset.univ.filter fun r : Fin (Fintype.card ι) ↦ r.1 < k.1).map f := by
    rw [prefixAgents, h_emb]
  have hsig : σ k = f k := rfl
  rw [hpref, hsig]
  exact hf k

/-! ### Conditional distribution update given partial agent observations -/

/-- Marginal probability $P_{X_S}(x_S) = \sum_{(x^n, y^n) : x_S = x^n|_S} P_{X^n, Y^n}(x^n, y^n)$
of observing $X_S = x_S$ for a subset $S$ of agents. -/
def subsetMarginalProb [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y]
    (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι) (x_S : S → X) : ℝ :=
  ∑ z : (ι → X) × (ι → Y), if restrictAgents S z.1 = x_S then P z else 0

lemma subsetMarginalProb_nonneg
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y]
    {P : (ι → X) × (ι → Y) → ℝ} (hP : ∀ z, 0 ≤ P z) (S : Finset ι) (x_S : S → X) :
    0 ≤ subsetMarginalProb P S x_S :=
  sum_nonneg fun z _ ↦ by split_ifs <;> [exact hP z; exact le_rfl]

lemma sum_subsetMarginalProb [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y]
    (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι) :
    ∑ x_S : S → X, subsetMarginalProb P S x_S = ∑ z : (ι → X) × (ι → Y), P z := by
  unfold subsetMarginalProb
  rw [Finset.sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  simp

/-- Conditional joint distribution $P_{X^n, Y^n \mid X_S = x_S}$ obtained by conditioning on the
already observed states $X_S = x_S$ of the agents in $S$ (defaulting to $P$ when
$P_{X_S}(x_S) = 0$). -/
def condSubsetDist [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y]
    (P : (ι → X) × (ι → Y) → ℝ) (S : Finset ι) (x_S : S → X)
    (z : (ι → X) × (ι → Y)) : ℝ :=
  if subsetMarginalProb P S x_S = 0 then P z
  else if restrictAgents S z.1 = x_S then P z / subsetMarginalProb P S x_S else 0

/-- Conditioning a probability distribution $P$ on any partial observation $X_S = x_S$ produces a
probability distribution `condSubsetDist P S x_S`. -/
theorem isProbDist_condSubsetDist
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y]
    {P : (ι → X) × (ι → Y) → ℝ} (hP : IsProbDist P)
    (S : Finset ι) (x_S : S → X) :
    IsProbDist (condSubsetDist P S x_S) := by
  by_cases h0 : subsetMarginalProb P S x_S = 0
  · have h_eq : condSubsetDist P S x_S = P := by
      ext z
      simp [condSubsetDist, h0]
    rw [h_eq]
    exact hP
  · have h_pos : 0 < subsetMarginalProb P S x_S :=
      lt_of_le_of_ne (subsetMarginalProb_nonneg hP.nonneg S x_S) (Ne.symm h0)
    refine isProbDist_iff.mpr ⟨fun z ↦ ?_, ?_⟩
    · simp only [condSubsetDist, h0, ↓reduceIte]
      split_ifs
      · exact div_nonneg (hP.nonneg z) h_pos.le
      · exact le_rfl
    · have h_term : ∀ z : (ι → X) × (ι → Y),
          condSubsetDist P S x_S z =
            (if restrictAgents S z.1 = x_S then P z else 0) / subsetMarginalProb P S x_S := by
        intro z
        simp only [condSubsetDist, h0, ↓reduceIte]
        split_ifs <;> simp
      simp_rw [h_term, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ h0

/-- Law of total expectation under conditioning on partial agent observations $X_S = x_S$:
averaging the conditional policy expected loss under `condSubsetDist P S x_S` against
`subsetMarginalProb P S x_S` recovers the unconditional `policyExpectedLoss ℓ P ψ`. -/
theorem sum_subsetMarginalProb_mul_policyExpectedLoss
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y]
    (ℓ : (ι → X) → (ι → Y) → U → ℝ) {P : (ι → X) × (ι → Y) → ℝ} (hP : ∀ z, 0 ≤ P z)
    (S : Finset ι) (ψ : (ι → X) → U) :
    (∑ x_S : S → X,
        subsetMarginalProb P S x_S * policyExpectedLoss ℓ (condSubsetDist P S x_S) ψ) =
      policyExpectedLoss ℓ P ψ := by
  have h_term : ∀ x_S : S → X,
      subsetMarginalProb P S x_S * policyExpectedLoss ℓ (condSubsetDist P S x_S) ψ =
        ∑ z : (ι → X) × (ι → Y),
          if restrictAgents S z.1 = x_S then P z * ℓ z.1 z.2 (ψ z.1) else 0 := by
    intro x_S
    by_cases h0 : subsetMarginalProb P S x_S = 0
    · rw [h0, zero_mul]
      have h_all : ∀ z ∈ (univ : Finset ((ι → X) × (ι → Y))),
          (if restrictAgents S z.1 = x_S then P z else 0) = 0 :=
        (sum_eq_zero_iff_of_nonneg fun z _ ↦ by
          split_ifs <;> [exact hP z; exact le_rfl]).mp h0
      symm
      refine sum_eq_zero fun z hz ↦ ?_
      have hz0 := h_all z hz
      split_ifs with h_eq
      · simp only [h_eq, ↓reduceIte] at hz0
        rw [hz0, zero_mul]
      · rfl
    · rw [policyExpectedLoss_def, mul_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      simp only [condSubsetDist, h0, ↓reduceIte]
      split_ifs
      · rw [← mul_assoc, mul_div_cancel₀ _ h0]
      · simp
  simp_rw [h_term]
  rw [Finset.sum_comm, policyExpectedLoss_def]
  refine sum_congr rfl fun z _ ↦ ?_
  simp

/-- Conditioning on partial observations $X_S = x_S$ with $P_{X_S}(x_S) \neq 0$ makes the states
of agents in $S$ deterministic, so observing $S \cup T$ yields the same minimum risk as observing
$T$ alone. -/
theorem subsetAgentRisk_condSubsetDist_union
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ)
    {P : (ι → X) × (ι → Y) → ℝ} {S : Finset ι} {x_S : S → X}
    (h0 : subsetMarginalProb P S x_S ≠ 0) (T : Finset ι) :
    subsetAgentRisk ℓ (condSubsetDist P S x_S) (S ∪ T) =
      subsetAgentRisk ℓ (condSubsetDist P S x_S) T := by
  refine le_antisymm (subsetAgentRisk_anti ℓ (condSubsetDist P S x_S) Finset.subset_union_right) ?_
  obtain ⟨psi_ST, hpsi_ST⟩ := exists_isOptimalSubsetAgentPolicy ℓ (condSubsetDist P S x_S) (S ∪ T)
  obtain ⟨psi_T, hpsi_T⟩ := exists_isOptimalSubsetAgentPolicy ℓ (condSubsetDist P S x_S) T
  rw [hpsi_ST.subsetAgentRisk_eq, hpsi_T.subsetAgentRisk_eq]
  let ψ' : (T → X) → U := fun xT ↦
    psi_ST fun j ↦
      if hS : j.1 ∈ S then x_S ⟨j.1, hS⟩
      else xT ⟨j.1, (Finset.mem_union.mp j.2).resolve_left hS⟩
  refine le_trans (hpsi_T ψ') (le_of_eq ?_)
  rw [subsetAgentExpectedLoss_def, subsetAgentExpectedLoss_def,
    policyExpectedLoss_def, policyExpectedLoss_def]
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases hz : restrictAgents S z.1 = x_S
  · congr 2
    refine congrArg psi_ST ?_
    ext ⟨j, hj⟩
    dsimp only [restrictAgents_apply]
    split_ifs with hS
    · rw [← hz, restrictAgents_apply]
    · rfl
  · have hc0 : condSubsetDist P S x_S z = 0 := by
      simp [condSubsetDist, h0, hz]
    simp [hc0]

/-- Under the conditional distribution given $X_S = x_S$ with $P_{X_S}(x_S) \neq 0$, any
already-observed agent $i \in S$ has zero incremental value after any subset $T$. -/
theorem incrementalAgentValue_condSubsetDist_eq_zero_of_mem
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y]
    [Finite U] [Nonempty U] (ℓ : (ι → X) → (ι → Y) → U → ℝ)
    {P : (ι → X) × (ι → Y) → ℝ} {S : Finset ι} {x_S : S → X}
    (h0 : subsetMarginalProb P S x_S ≠ 0) (T : Finset ι) {i : ι} (hi : i ∈ S) :
    incrementalAgentValue ℓ (condSubsetDist P S x_S) T i = 0 := by
  rw [incrementalAgentValue]
  have h1 := subsetAgentRisk_condSubsetDist_union ℓ h0 T
  have h2 := subsetAgentRisk_condSubsetDist_union ℓ h0 (insert i T)
  have hST : S ∪ insert i T = S ∪ T := by
    ext j
    simp only [Finset.mem_union, Finset.mem_insert]
    exact ⟨fun h ↦ h.elim Or.inl (fun h' ↦ h'.elim (fun hij ↦ Or.inl (hij ▸ hi)) Or.inr),
      fun h ↦ h.elim Or.inl (fun hj ↦ Or.inr (Or.inr hj))⟩
  rw [hST] at h2
  rw [← h1, ← h2, sub_self]

/-! ### Order-dependence of agent importance: concrete two-agent witness -/

private def finTwoBoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext <;> rfl

private lemma sum_finTwo_bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, f x) =
      ∑ x0 : Bool, ∑ x1 : Bool, f (finTwoBoolEquiv.symm (x0, x1)) :=
  (Fintype.sum_equiv finTwoBoolEquiv f (fun p ↦ f (finTwoBoolEquiv.symm p)) fun x ↦ by
    rw [Equiv.symm_apply_apply]).trans
    (Fintype.sum_prod_type fun p ↦ f (finTwoBoolEquiv.symm p))

/-- Joint distribution of two redundant binary agents where
$X_0 = X_1 = Y_0 = Y_1 \in \mathrm{Bool}$ with probability $1/2$ on each of the two synchronized
states. -/
def redundantTwoAgentDist (z : (Fin 2 → Bool) × (Fin 2 → Bool)) : ℝ :=
  if (z.1 0 == z.1 1) && (z.1 0 == z.2 0) && (z.1 0 == z.2 1) then (1 / 2 : ℝ) else 0

/-- Prediction loss for the two-agent witness: $0$ if the action matches $Y_0$, and $1$
otherwise. -/
def redundantTwoAgentLoss (_ : Fin 2 → Bool) (y : Fin 2 → Bool) (u : Bool) : ℝ :=
  if u = y 0 then 0 else 1

/-- The synchronized two-agent witness distribution satisfies `IsProbDist`. -/
theorem isProbDist_redundantTwoAgentDist :
    IsProbDist redundantTwoAgentDist := by
  refine isProbDist_iff.mpr
    ⟨fun z ↦ by unfold redundantTwoAgentDist; split_ifs <;> norm_num, ?_⟩
  rw [Fintype.sum_prod_type, sum_finTwo_bool]
  simp only [sum_finTwo_bool, Fintype.sum_bool, finTwoBoolEquiv, redundantTwoAgentDist]
  norm_num

/-- In the redundant two-agent witness, the blind prior minimum expected loss is $1/2$. -/
theorem jointRisk_redundantTwoAgent :
    jointRisk redundantTwoAgentLoss redundantTwoAgentDist = 1 / 2 := by
  have h_loss : ∀ u : Bool,
      jointExpectedLoss redundantTwoAgentLoss redundantTwoAgentDist u = 1 / 2 := by
    intro u
    rw [jointExpectedLoss_def, Fintype.sum_prod_type, sum_finTwo_bool]
    cases u <;>
      simp only [sum_finTwo_bool, Fintype.sum_bool, finTwoBoolEquiv,
        redundantTwoAgentDist, redundantTwoAgentLoss] <;>
      norm_num
  have hu : IsOptimalJointAction redundantTwoAgentLoss redundantTwoAgentDist true := by
    intro u
    rw [h_loss true, h_loss u]
  rw [hu.jointRisk_eq, h_loss true]

/-- In the redundant two-agent witness, observing either agent alone reduces the minimum expected
loss to $0$. -/
theorem singleAgentRisk_redundantTwoAgent (i : Fin 2) :
    singleAgentRisk redundantTwoAgentLoss redundantTwoAgentDist i = 0 := by
  have h_id : singleAgentExpectedLoss redundantTwoAgentLoss redundantTwoAgentDist i id = 0 := by
    rw [singleAgentExpectedLoss_def, policyExpectedLoss_def, Fintype.sum_prod_type,
      sum_finTwo_bool]
    fin_cases i <;>
      simp only [sum_finTwo_bool, Fintype.sum_bool, finTwoBoolEquiv,
        redundantTwoAgentDist, redundantTwoAgentLoss] <;>
      norm_num
  have h_nonneg : ∀ ψ : Bool → Bool,
      0 ≤ singleAgentExpectedLoss redundantTwoAgentLoss redundantTwoAgentDist i ψ := by
    intro ψ
    rw [singleAgentExpectedLoss_def, policyExpectedLoss_def]
    refine sum_nonneg fun z _ ↦ mul_nonneg ?_ ?_
    · exact isProbDist_redundantTwoAgentDist.nonneg z
    · unfold redundantTwoAgentLoss
      split_ifs <;> norm_num
  have h_opt : IsOptimalSingleAgentPolicy redundantTwoAgentLoss redundantTwoAgentDist i id := by
    intro ψ
    rw [h_id]
    exact h_nonneg ψ
  rw [h_opt.singleAgentRisk_eq, h_id]

/-- In the redundant two-agent witness, the full-observation minimum expected loss is $0$. -/
theorem fullAgentRisk_redundantTwoAgent :
    fullAgentRisk redundantTwoAgentLoss redundantTwoAgentDist = 0 := by
  have h_le : fullAgentRisk redundantTwoAgentLoss redundantTwoAgentDist ≤
      singleAgentRisk redundantTwoAgentLoss redundantTwoAgentDist 0 := by
    rw [← subsetAgentRisk_univ, ← subsetAgentRisk_singleton]
    exact subsetAgentRisk_anti _ _ (Finset.subset_univ {0})
  have h_nonneg : 0 ≤ fullAgentRisk redundantTwoAgentLoss redundantTwoAgentDist := by
    obtain ⟨psi_full, hpsi_full⟩ :=
      exists_isOptimalFullAgentPolicy redundantTwoAgentLoss redundantTwoAgentDist
    rw [hpsi_full.fullAgentRisk_eq]
    refine sum_nonneg fun z _ ↦ mul_nonneg (isProbDist_redundantTwoAgentDist.nonneg z) ?_
    unfold redundantTwoAgentLoss
    split_ifs <;> norm_num
  linarith [singleAgentRisk_redundantTwoAgent 0]

/-- Concrete witness showing order dependence of agent importance: agent $0$ has first-agent
importance $1/2$ when observed first, but leave-one-out importance $0$ when agent $1$ is already
observed. -/
theorem firstAgentValue_ne_leaveOneOutAgentValue_example :
    firstAgentValue redundantTwoAgentLoss redundantTwoAgentDist 0 = 1 / 2 ∧
      leaveOneOutAgentValue redundantTwoAgentLoss redundantTwoAgentDist 0 = 0 ∧
      firstAgentValue redundantTwoAgentLoss redundantTwoAgentDist 0 ≠
        leaveOneOutAgentValue redundantTwoAgentLoss redundantTwoAgentDist 0 := by
  have h_first : firstAgentValue redundantTwoAgentLoss redundantTwoAgentDist 0 = 1 / 2 := by
    rw [firstAgentValue, jointRisk_redundantTwoAgent, singleAgentRisk_redundantTwoAgent 0,
      sub_zero]
  have h_erase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have h_loo : leaveOneOutAgentValue redundantTwoAgentLoss redundantTwoAgentDist 0 = 0 := by
    rw [leaveOneOutAgentValue_eq_sub_fullAgentRisk, h_erase, subsetAgentRisk_singleton,
      singleAgentRisk_redundantTwoAgent 1, fullAgentRisk_redundantTwoAgent, sub_zero]
  refine ⟨h_first, h_loo, ?_⟩
  rw [h_first, h_loo]
  norm_num

end Papers.arxiv_2601_06077
