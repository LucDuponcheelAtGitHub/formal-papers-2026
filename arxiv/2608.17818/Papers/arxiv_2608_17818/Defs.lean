module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anton Herrmann, "Integer Quadratic Programming is W[1]-Hard Parameterized by the Number of
Variables", arXiv:2608.17818 (v1), https://arxiv.org/abs/2608.17818. Original paper copyright
(c) 2026 Anton Herrmann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Matrix.Diagonal

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Computability.Machines.Turing.TM2.PolyTime
import CslibFrontier.Computability.Machines.Turing.TM2.Simulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Linear and Quadratic Programming and Parameterized Complexity Preliminaries

Formalizes Section 1 of Anton Herrmann, *Integer Quadratic Programming is W[1]-Hard Parameterized
by the Number of Variables* (`arXiv:2608.17818v1`, `main.tex`):

1. **Integer Linear Programming (`ILPInstance`)**: minimizing a linear objective $c^T x$ subject
   to linear constraints $Ax \le b$ over $x \in \mathbb{Z}^n$, where
   $A \in \mathbb{Z}^{m \times n}$, $c \in \mathbb{Z}^n$, and $b \in \mathbb{Z}^m$.
2. **Integer Quadratic Programming (`IQPInstance`, `IQPDecisionInstance`)**: minimizing a
   quadratic objective $x^T Q x + c^T x$ subject to linear constraints $Ax \le b$ over
   $x \in \mathbb{Z}^n$, where $Q \in \mathbb{Z}^{n \times n}$ is symmetric,
   $A \in \mathbb{Z}^{m \times n}$, $c \in \mathbb{Z}^n$, and $b \in \mathbb{Z}^m$; its decision
   version asking whether there exists $x \in \mathbb{Z}^n$ satisfying $x^T Q x + c^T x \le d$ and
   $Ax \le b$; the embedding of ILP into IQP (`ILPInstance.toIQP`); the maximum coefficient
   magnitude $\alpha$ (`maxCoeffAbs`); the separable concave condition (`IsSeparableConcave`); and
   an injective self-delimiting base-2 binary list encoding (`encodeIntToken`,
   `encodeIQPDecision`, `encIQPDecision`, `encodeIQPDecision_injective`).
3. **Parameterized Complexity (`ComputableInFPTTime`, `IsFPT`, `ParameterizedReduction`,
   `IsW1Hard`)**: fixed-parameter tractable runtime $f(k) \cdot |x|^{O(1)}$ and parameterized
   reductions reusing `PaperLib.Computability.ParameterizedComplexity.Basic`, together with
   $\mathrm{W}[1]$-hardness defined via weft-1 bounded-depth circuits
   (`Cslib.Complexity.WHard 1` / `Cslib.Complexity.W 1`) and `Cslib.Complexity.IndependentSet_wHard`
   from `CslibFrontier`.

## Main declarations

- **ILP and IQP carriers**: `Papers.arxiv_2608_17818.ILPInstance`,
  `Papers.arxiv_2608_17818.IQPInstance`,
  `Papers.arxiv_2608_17818.IQPDecisionInstance`,
  `Papers.arxiv_2608_17818.iqpDecisionLanguage`,
  `Papers.arxiv_2608_17818.ILPInstance.toIQP`,
  `Papers.arxiv_2608_17818.IQPInstance.maxCoeffAbs`,
  `Papers.arxiv_2608_17818.IQPInstance.IsSeparableConcave`.
- **Canonical base-2 binary encoding**: `Papers.arxiv_2608_17818.encodeIntToken`,
  `Papers.arxiv_2608_17818.length_encodeIntToken`,
  `Papers.arxiv_2608_17818.encodeIntToken_injective`,
  `Papers.arxiv_2608_17818.encodeIQPDecision`,
  `Papers.arxiv_2608_17818.encodeIQPDecision_injective`,
  `Papers.arxiv_2608_17818.encIQPDecision`,
  `Papers.arxiv_2608_17818.encFinGraph`,
  `Papers.arxiv_2608_17818.encIndependentSet`.
- **Parameterized complexity**: `Papers.arxiv_2608_17818.ComputableInFPTTime`,
  `Papers.arxiv_2608_17818.IsFPT`,
  `Papers.arxiv_2608_17818.ParameterizedReduction`,
  `Papers.arxiv_2608_17818.ParameterizedReduction.of_polyTime`,
  `Papers.arxiv_2608_17818.ParameterizedReduction.refl`,
  `Papers.arxiv_2608_17818.ParameterizedReduction.trans`,
  `Papers.arxiv_2608_17818.IsFPT.of_parameterizedReduction`,
  `Papers.arxiv_2608_17818.IsW1Hard`,
  `Papers.arxiv_2608_17818.independentSet_isW1Hard`,
  `Papers.arxiv_2608_17818.independentSetLanguage_isW1Hard`,
  `Papers.arxiv_2608_17818.IsW1Hard.of_cslibFPTReducible`,
  `Papers.arxiv_2608_17818.IsW1Hard.of_parameterizedReduction`,
  `Papers.arxiv_2608_17818.IsW1Hard.of_polyTimeReduction`,
  `Papers.arxiv_2608_17818.IsW1Hard.not_fpt_of_w1_ne_fpt`,
  `Papers.arxiv_2608_17818.IsW1Hard.not_fpt_of_not_fpt_independentSet`,
  `Papers.arxiv_2608_17818.IsW1Hard.not_isFPT`.

## Source correspondence

- `main.tex`, Section 1 (lines 65--132) and Section 2 remark on
  separable concave objectives (lines 168--170).
-/

public section

namespace Papers.arxiv_2608_17818

open Computability Matrix Turing

/-! ### Section 1: Integer Linear Programming (ILP) -/

/-- Canonical carrier for **Integer Linear Programming (ILP)**:
$$\min c^T x \quad \text{s.t. } Ax \le b, \quad x \in \mathbb{Z}^n,$$
where $A$ is an $m \times n$ integer matrix and $c \in \mathbb{Z}^n$, $b \in \mathbb{Z}^m$ are
integer vectors. -/
@[ext]
structure ILPInstance where
  /-- Number of integer decision variables $n$. -/
  numVars : ℕ
  /-- Number of linear inequality constraints $m$. -/
  numConstraints : ℕ
  /-- Constraint matrix $A \in \mathbb{Z}^{m \times n}$. -/
  A : Matrix (Fin numConstraints) (Fin numVars) ℤ
  /-- Linear objective vector $c \in \mathbb{Z}^n$. -/
  c : Fin numVars → ℤ
  /-- Right-hand side constraint vector $b \in \mathbb{Z}^m$. -/
  b : Fin numConstraints → ℤ

namespace ILPInstance

/-- The linear objective function $c^T x = \sum_{j=1}^n c_j x_j$ of an ILP instance `P`. -/
@[expose] def objective (P : ILPInstance) (x : Fin P.numVars → ℤ) : ℤ :=
  dotProduct P.c x

lemma objective_def (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.objective x = dotProduct P.c x := rfl

@[simp, grind =]
lemma objective_apply (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.objective x = ∑ j : Fin P.numVars, P.c j * x j := rfl

/-- Feasibility predicate $Ax \le b$ for an integer vector $x \in \mathbb{Z}^n$ in an ILP
instance `P`. -/
@[expose] def IsFeasible (P : ILPInstance) (x : Fin P.numVars → ℤ) : Prop :=
  ∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i

lemma isFeasible_def (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.IsFeasible x = (∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i) := rfl

@[simp, grind =]
lemma isFeasible_iff {P : ILPInstance} {x : Fin P.numVars → ℤ} :
    P.IsFeasible x ↔ ∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i := Iff.rfl

instance instDecidablePredIsFeasible (P : ILPInstance) : DecidablePred P.IsFeasible :=
  fun x ↦ inferInstanceAs (Decidable (∀ i : Fin P.numConstraints, (P.A.mulVec x i) ≤ P.b i))

/-- The feasible set $\{x \in \mathbb{Z}^n \mid Ax \le b\}$ of an ILP instance `P`. -/
@[expose] def feasibleSet (P : ILPInstance) : Set (Fin P.numVars → ℤ) :=
  {x | P.IsFeasible x}

lemma feasibleSet_def (P : ILPInstance) :
    P.feasibleSet = {x : Fin P.numVars → ℤ | P.IsFeasible x} := rfl

@[simp, grind =]
lemma mem_feasibleSet_iff {P : ILPInstance} {x : Fin P.numVars → ℤ} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- An integer point $x \in \mathbb{Z}^n$ is an optimal solution to an ILP instance `P` if $x$ is
feasible and minimizes $c^T x$ over all feasible integer vectors. -/
@[expose] def IsOptimal (P : ILPInstance) (x : Fin P.numVars → ℤ) : Prop :=
  P.IsFeasible x ∧ ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x'

lemma isOptimal_def (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.IsOptimal x =
      (P.IsFeasible x ∧
        ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x') := rfl

@[simp, grind =]
lemma isOptimal_iff {P : ILPInstance} {x : Fin P.numVars → ℤ} :
    P.IsOptimal x ↔
      P.IsFeasible x ∧
        ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x' := Iff.rfl

end ILPInstance

/-! ### Section 2: Integer Quadratic Programming (IQP) and Decision Formulation -/

/-- Canonical carrier for **Integer Quadratic Programming (IQP)**:
$$\min x^T Q x + c^T x \quad \text{s.t. } Ax \le b, \quad x \in \mathbb{Z}^n,$$
where $Q \in \mathbb{Z}^{n \times n}$ is a symmetric integer matrix,
$A \in \mathbb{Z}^{m \times n}$ is an integer constraint matrix, and $c \in \mathbb{Z}^n$,
$b \in \mathbb{Z}^m$ are integer vectors. -/
@[ext]
structure IQPInstance where
  /-- Number of integer decision variables $n$. -/
  numVars : ℕ
  /-- Number of linear inequality constraints $m$. -/
  numConstraints : ℕ
  /-- Quadratic objective matrix $Q \in \mathbb{Z}^{n \times n}$. -/
  Q : Matrix (Fin numVars) (Fin numVars) ℤ
  /-- Symmetry of the quadratic objective matrix ($Q^T = Q$). -/
  isSymm_Q : Q.IsSymm
  /-- Linear constraint matrix $A \in \mathbb{Z}^{m \times n}$. -/
  A : Matrix (Fin numConstraints) (Fin numVars) ℤ
  /-- Linear objective vector $c \in \mathbb{Z}^n$. -/
  c : Fin numVars → ℤ
  /-- Right-hand side constraint vector $b \in \mathbb{Z}^m$. -/
  b : Fin numConstraints → ℤ

namespace IQPInstance

/-- The quadratic objective function $x^T Q x + c^T x$ of an IQP instance `P`. -/
@[expose] def objective (P : IQPInstance) (x : Fin P.numVars → ℤ) : ℤ :=
  dotProduct x (P.Q.mulVec x) + dotProduct P.c x

lemma objective_def (P : IQPInstance) (x : Fin P.numVars → ℤ) :
    P.objective x = dotProduct x (P.Q.mulVec x) + dotProduct P.c x := rfl

/-- Feasibility predicate $Ax \le b$ for an integer vector $x \in \mathbb{Z}^n$ in an IQP
instance `P`. -/
@[expose] def IsFeasible (P : IQPInstance) (x : Fin P.numVars → ℤ) : Prop :=
  ∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i

lemma isFeasible_def (P : IQPInstance) (x : Fin P.numVars → ℤ) :
    P.IsFeasible x = (∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i) := rfl

@[simp, grind =]
lemma isFeasible_iff {P : IQPInstance} {x : Fin P.numVars → ℤ} :
    P.IsFeasible x ↔ ∀ i : Fin P.numConstraints, (P.A.mulVec x) i ≤ P.b i := Iff.rfl

instance instDecidablePredIsFeasible (P : IQPInstance) : DecidablePred P.IsFeasible :=
  fun x ↦ inferInstanceAs (Decidable (∀ i : Fin P.numConstraints, (P.A.mulVec x i) ≤ P.b i))

/-- The feasible set $\{x \in \mathbb{Z}^n \mid Ax \le b\}$ of an IQP instance `P`. -/
@[expose] def feasibleSet (P : IQPInstance) : Set (Fin P.numVars → ℤ) :=
  {x | P.IsFeasible x}

lemma feasibleSet_def (P : IQPInstance) :
    P.feasibleSet = {x : Fin P.numVars → ℤ | P.IsFeasible x} := rfl

@[simp, grind =]
lemma mem_feasibleSet_iff {P : IQPInstance} {x : Fin P.numVars → ℤ} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- An integer point $x \in \mathbb{Z}^n$ is an optimal solution to an IQP instance `P` if $x$ is
feasible and minimizes $x^T Q x + c^T x$ over all feasible integer vectors. -/
@[expose] def IsOptimal (P : IQPInstance) (x : Fin P.numVars → ℤ) : Prop :=
  P.IsFeasible x ∧ ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x'

lemma isOptimal_def (P : IQPInstance) (x : Fin P.numVars → ℤ) :
    P.IsOptimal x =
      (P.IsFeasible x ∧
        ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x') := rfl

@[simp, grind =]
lemma isOptimal_iff {P : IQPInstance} {x : Fin P.numVars → ℤ} :
    P.IsOptimal x ↔
      P.IsFeasible x ∧
        ∀ x' : Fin P.numVars → ℤ, P.IsFeasible x' → P.objective x ≤ P.objective x' := Iff.rfl

/-- `P.AttainsMinLe d` holds when `P` admits a feasible integer solution $x \in \mathbb{Z}^n$ with
objective value $x^T Q x + c^T x \le d$. -/
@[expose] def AttainsMinLe (P : IQPInstance) (d : ℤ) : Prop :=
  ∃ x : Fin P.numVars → ℤ, P.IsFeasible x ∧ P.objective x ≤ d

lemma attainsMinLe_def (P : IQPInstance) (d : ℤ) :
    P.AttainsMinLe d = (∃ x : Fin P.numVars → ℤ, P.IsFeasible x ∧ P.objective x ≤ d) := rfl

@[simp, grind =]
lemma attainsMinLe_iff {P : IQPInstance} {d : ℤ} :
    P.AttainsMinLe d ↔ ∃ x : Fin P.numVars → ℤ, P.IsFeasible x ∧ P.objective x ≤ d := Iff.rfl

/-- The largest absolute value $\alpha = \max(\max_{i,j} |Q_{i,j}|, \max_{r,j} |A_{r,j}|)$ of the
entries in the matrices $Q$ and $A$ of an IQP instance `P`. -/
@[expose] def maxCoeffAbs (P : IQPInstance) : ℕ :=
  max (Finset.univ.sup fun ij : Fin P.numVars × Fin P.numVars ↦ (P.Q ij.1 ij.2).natAbs)
    (Finset.univ.sup fun ij : Fin P.numConstraints × Fin P.numVars ↦ (P.A ij.1 ij.2).natAbs)

lemma maxCoeffAbs_def (P : IQPInstance) :
    P.maxCoeffAbs =
      max (Finset.univ.sup fun ij : Fin P.numVars × Fin P.numVars ↦ (P.Q ij.1 ij.2).natAbs)
        (Finset.univ.sup fun ij : Fin P.numConstraints × Fin P.numVars ↦
          (P.A ij.1 ij.2).natAbs) := rfl

/-- Every entry $Q_{i,j}$ of `P.Q` has absolute value at most `P.maxCoeffAbs`. -/
theorem natAbs_Q_le_maxCoeffAbs (P : IQPInstance) (i j : Fin P.numVars) :
    (P.Q i j).natAbs ≤ P.maxCoeffAbs := by
  refine le_trans ?_ (le_max_left _ _)
  exact Finset.le_sup (f := fun ij : Fin P.numVars × Fin P.numVars ↦ (P.Q ij.1 ij.2).natAbs)
    (Finset.mem_univ (i, j))

/-- Every entry $A_{r,j}$ of `P.A` has absolute value at most `P.maxCoeffAbs`. -/
theorem natAbs_A_le_maxCoeffAbs (P : IQPInstance) (r : Fin P.numConstraints)
    (j : Fin P.numVars) : (P.A r j).natAbs ≤ P.maxCoeffAbs := by
  refine le_trans ?_ (le_max_right _ _)
  exact Finset.le_sup
    (f := fun ij : Fin P.numConstraints × Fin P.numVars ↦ (P.A ij.1 ij.2).natAbs)
    (Finset.mem_univ (r, j))

/-- An IQP instance `P` has a **separable concave** objective function if $Q$ is a diagonal matrix
with nonpositive diagonal entries ($Q_{i,i} \le 0$ for all $i$), so that
$x^T Q x + c^T x = \sum_{i=1}^n (Q_{i,i} x_i^2 + c_i x_i)$ is a sum of univariate concave
quadratic functions. -/
@[expose] def IsSeparableConcave (P : IQPInstance) : Prop :=
  (∀ i j : Fin P.numVars, i ≠ j → P.Q i j = 0) ∧ ∀ i : Fin P.numVars, P.Q i i ≤ 0

lemma isSeparableConcave_def (P : IQPInstance) :
    P.IsSeparableConcave =
      ((∀ i j : Fin P.numVars, i ≠ j → P.Q i j = 0) ∧ ∀ i : Fin P.numVars, P.Q i i ≤ 0) := rfl

@[simp, grind =]
lemma isSeparableConcave_iff {P : IQPInstance} :
    P.IsSeparableConcave ↔
      (∀ i j : Fin P.numVars, i ≠ j → P.Q i j = 0) ∧ ∀ i : Fin P.numVars, P.Q i i ≤ 0 := Iff.rfl

/-- When `P.Q` is diagonal, the quadratic objective $x^T Q x + c^T x$ decomposes into the
coordinatewise separable sum $\sum_{i=1}^n (Q_{i,i} x_i^2 + c_i x_i)$. -/
theorem objective_eq_sum_of_isDiag {P : IQPInstance}
    (hD : ∀ i j : Fin P.numVars, i ≠ j → P.Q i j = 0)
    (x : Fin P.numVars → ℤ) :
    P.objective x = ∑ i : Fin P.numVars, (P.Q i i * (x i) ^ 2 + P.c i * x i) := by
  have hQ : P.Q = Matrix.diagonal (fun i ↦ P.Q i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal, hij, hD i j hij]
  rw [objective_def, hQ, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]
  ring

/-- For a separable concave IQP instance, the quadratic term $x^T Q x$ is nonpositive for every
$x \in \mathbb{Z}^n$. -/
theorem dotProduct_mulVec_nonpos_of_isSeparableConcave {P : IQPInstance}
    (hSC : P.IsSeparableConcave) (x : Fin P.numVars → ℤ) :
    dotProduct x (P.Q.mulVec x) ≤ 0 := by
  have hQ : P.Q = Matrix.diagonal (fun i ↦ P.Q i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal, hij, hSC.1 i j hij]
  rw [hQ, dotProduct]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_comm (x i) (P.Q i i), mul_assoc, ← sq]
  exact mul_nonpos_of_nonpos_of_nonneg (hSC.2 i) (sq_nonneg (x i))

end IQPInstance

/-- Canonical embedding of an `ILPInstance` into an `IQPInstance` by setting $Q = 0$, witnessing
that Integer Quadratic Programming generalizes Integer Linear Programming. -/
@[expose] def ILPInstance.toIQP (P : ILPInstance) : IQPInstance where
  numVars := P.numVars
  numConstraints := P.numConstraints
  Q := 0
  isSymm_Q := Matrix.isSymm_zero
  A := P.A
  c := P.c
  b := P.b

lemma ILPInstance.toIQP_eq (P : ILPInstance) :
    P.toIQP = ⟨P.numVars, P.numConstraints, 0, Matrix.isSymm_zero, P.A, P.c, P.b⟩ := rfl

@[simp, grind =]
lemma ILPInstance.toIQP_numVars (P : ILPInstance) : P.toIQP.numVars = P.numVars := rfl

@[simp, grind =]
lemma ILPInstance.toIQP_numConstraints (P : ILPInstance) :
    P.toIQP.numConstraints = P.numConstraints := rfl

@[simp, grind =]
lemma ILPInstance.toIQP_objective (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.toIQP.objective x = P.objective x := by
  change dotProduct x ((0 : Matrix (Fin P.numVars) (Fin P.numVars) ℤ).mulVec x) +
    dotProduct P.c x = dotProduct P.c x
  simp

@[simp, grind =]
lemma ILPInstance.toIQP_isFeasible_iff (P : ILPInstance) (x : Fin P.numVars → ℤ) :
    P.toIQP.IsFeasible x ↔ P.IsFeasible x := by rfl

/-- Every embedded ILP instance has a separable concave objective ($Q = 0$). -/
theorem ILPInstance.toIQP_isSeparableConcave (P : ILPInstance) :
    P.toIQP.IsSeparableConcave :=
  ⟨fun _ _ _ ↦ rfl, fun _ ↦ le_rfl⟩

/-- Canonical carrier for the **decision version of Integer Quadratic Programming**:
given $(Q, A, c, b)$ as in `IQPInstance` together with a target integer threshold
$d \in \mathbb{Z}$, decide whether there exists $x \in \mathbb{Z}^n$ satisfying
$$x^T Q x + c^T x \le d \quad \text{and} \quad Ax \le b.$$ -/
@[ext]
structure IQPDecisionInstance extends IQPInstance where
  /-- Target objective threshold $d \in \mathbb{Z}$. -/
  d : ℤ

namespace IQPDecisionInstance

/-- An integer vector $x \in \mathbb{Z}^n$ satisfies the IQP decision instance `I` if
$x^T Q x + c^T x \le d$ and $Ax \le b$. -/
@[expose] def IsSatisfied (I : IQPDecisionInstance) (x : Fin I.numVars → ℤ) : Prop :=
  I.objective x ≤ I.d ∧ I.IsFeasible x

lemma isSatisfied_def (I : IQPDecisionInstance) (x : Fin I.numVars → ℤ) :
    I.IsSatisfied x = (I.objective x ≤ I.d ∧ I.IsFeasible x) := rfl

@[simp, grind =]
lemma isSatisfied_iff {I : IQPDecisionInstance} {x : Fin I.numVars → ℤ} :
    I.IsSatisfied x ↔ I.objective x ≤ I.d ∧ I.IsFeasible x := Iff.rfl

instance instDecidablePredIsSatisfied (I : IQPDecisionInstance) :
    DecidablePred I.IsSatisfied :=
  fun x ↦ inferInstanceAs (Decidable (I.objective x ≤ I.d ∧ I.IsFeasible x))

/-- `I.IsYes` holds if there exists an integer vector $x \in \mathbb{Z}^n$ satisfying
$x^T Q x + c^T x \le d$ and $Ax \le b$. -/
@[expose] def IsYes (I : IQPDecisionInstance) : Prop :=
  ∃ x : Fin I.numVars → ℤ, I.IsSatisfied x

lemma isYes_def (I : IQPDecisionInstance) :
    I.IsYes = (∃ x : Fin I.numVars → ℤ, I.IsSatisfied x) := rfl

@[simp, grind =]
lemma isYes_iff {I : IQPDecisionInstance} :
    I.IsYes ↔ ∃ x : Fin I.numVars → ℤ, I.objective x ≤ I.d ∧ I.IsFeasible x := Iff.rfl

/-- Parameter of an IQP decision instance as studied in Theorem 1: the number of variables $n$. -/
@[expose] def numVarsParam (I : IQPDecisionInstance) : ℕ :=
  I.numVars

lemma numVarsParam_def (I : IQPDecisionInstance) : I.numVarsParam = I.numVars := rfl

@[simp, grind =]
lemma numVarsParam_apply (I : IQPDecisionInstance) : I.numVarsParam = I.numVars := rfl

end IQPDecisionInstance

/-- The canonical **Integer Quadratic Programming decision language** (`iqpDecisionLanguage`):
the set of IQP decision instances $(Q, A, c, b, d)$ for which there exists $x \in \mathbb{Z}^n$
with $x^T Q x + c^T x \le d$ and $Ax \le b$. -/
@[expose] def iqpDecisionLanguage : Set IQPDecisionInstance :=
  {I | I.IsYes}

lemma iqpDecisionLanguage_def :
    iqpDecisionLanguage = {I : IQPDecisionInstance | I.IsYes} := rfl

@[simp, grind =]
lemma mem_iqpDecisionLanguage_iff {I : IQPDecisionInstance} :
    I ∈ iqpDecisionLanguage ↔
      ∃ x : Fin I.numVars → ℤ, I.objective x ≤ I.d ∧ I.IsFeasible x := Iff.rfl

/-- `I ∈ iqpDecisionLanguage` if and only if the underlying optimization instance `I.toIQPInstance`
attains a feasible objective value of at most `I.d`. -/
theorem mem_iqpDecisionLanguage_iff_attainsMinLe (I : IQPDecisionInstance) :
    I ∈ iqpDecisionLanguage ↔ I.toIQPInstance.AttainsMinLe I.d := by
  simp only [mem_iqpDecisionLanguage_iff, IQPInstance.attainsMinLe_iff, and_comm]

/-! ### Section 3: Injective Base-2 Binary Finite-Alphabet Encoding of `IQPDecisionInstance` -/

/-- Self-delimiting prefix-free **base-2 binary** Boolean encoding of an integer $z \in \mathbb{Z}$:
`Turing.MultiTapeTM.frame (Turing.MultiTapeTM.encIntBin z)`, framing the sign bit
`decide (z < 0)` and the little-endian binary digits of `z.natAbs` in
$2 \cdot \mathrm{size}(|z|) + 3$ bits ($O(\log(|z| + 2))$). -/
@[expose] def encodeIntToken (z : ℤ) : List Bool :=
  Turing.MultiTapeTM.frame (Turing.MultiTapeTM.encIntBin z)

lemma encodeIntToken_def (z : ℤ) :
    encodeIntToken z = Turing.MultiTapeTM.frame (Turing.MultiTapeTM.encIntBin z) := rfl

@[simp, grind =]
lemma length_encodeIntToken (z : ℤ) : (encodeIntToken z).length = 2 * z.natAbs.size + 3 := by
  rw [encodeIntToken, Turing.MultiTapeTM.length_frame, Turing.MultiTapeTM.length_encIntBin]
  ring

/-- Prefix-code property of `encodeIntToken`: `encodeIntToken z₁ ++ l₁ = encodeIntToken z₂ ++ l₂`
if and only if `z₁ = z₂` and `l₁ = l₂`. -/
theorem encodeIntToken_append_inj {z₁ z₂ : ℤ} {l₁ l₂ : List Bool} :
    encodeIntToken z₁ ++ l₁ = encodeIntToken z₂ ++ l₂ ↔ z₁ = z₂ ∧ l₁ = l₂ := by
  constructor
  · intro h
    rcases Turing.MultiTapeTM.frame_append_inj h with ⟨henc, hl⟩
    exact ⟨Turing.MultiTapeTM.encIntBin.injective henc, hl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `encodeIntToken` is injective on `ℤ`. -/
theorem encodeIntToken_injective : Function.Injective encodeIntToken := by
  intro z₁ z₂ h
  have h' : encodeIntToken z₁ ++ [] = encodeIntToken z₂ ++ [] := by simp [h]
  exact (encodeIntToken_append_inj.mp h').1

private lemma flatMap_encodeIntToken_append_inj {α : Type*} (xs : List α) (f₁ f₂ : α → ℤ)
    {l₁ l₂ : List Bool}
    (h : (xs.flatMap fun a ↦ encodeIntToken (f₁ a)) ++ l₁ =
      (xs.flatMap fun a ↦ encodeIntToken (f₂ a)) ++ l₂) :
    (∀ a ∈ xs, f₁ a = f₂ a) ∧ l₁ = l₂ := by
  induction xs with
  | nil => exact ⟨(fun _ hmem ↦ nomatch hmem), by simpa using h⟩
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    rcases encodeIntToken_append_inj.mp h with ⟨ha, htl⟩
    rcases ih htl with ⟨hxs, hl⟩
    refine ⟨?_, hl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact hxs x hx'

private lemma finRange_flatMap_encodeIntToken_append_inj {N : ℕ} (f₁ f₂ : Fin N → ℤ)
    {l₁ l₂ : List Bool}
    (h : ((List.finRange N).flatMap fun i ↦ encodeIntToken (f₁ i)) ++ l₁ =
      ((List.finRange N).flatMap fun i ↦ encodeIntToken (f₂ i)) ++ l₂) :
    f₁ = f₂ ∧ l₁ = l₂ := by
  rcases flatMap_encodeIntToken_append_inj (List.finRange N) f₁ f₂ h with ⟨hf, hl⟩
  exact ⟨funext fun i ↦ hf i (List.mem_finRange i), hl⟩

private lemma rows_flatMap_encodeIntToken_append_inj {R C : ℕ}
    (rs : List (Fin R)) (M₁ M₂ : Matrix (Fin R) (Fin C) ℤ) {l₁ l₂ : List Bool}
    (h : (rs.flatMap fun r ↦
        (List.finRange C).flatMap fun c ↦ encodeIntToken (M₁ r c)) ++ l₁ =
      (rs.flatMap fun r ↦
        (List.finRange C).flatMap fun c ↦ encodeIntToken (M₂ r c)) ++ l₂) :
    (∀ r ∈ rs, M₁ r = M₂ r) ∧ l₁ = l₂ := by
  induction rs with
  | nil => exact ⟨(fun _ hm ↦ nomatch hm), by simpa using h⟩
  | cons r₀ rs₀ ih₀ =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    rcases finRange_flatMap_encodeIntToken_append_inj (M₁ r₀) (M₂ r₀) h with ⟨hr₀, htl₀⟩
    rcases ih₀ htl₀ with ⟨hrs₀, hl₀⟩
    refine ⟨?_, hl₀⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hr₀
    · exact hrs₀ x hx'

private lemma matrix_flatMap_encodeIntToken_append_inj {R C : ℕ}
    (M₁ M₂ : Matrix (Fin R) (Fin C) ℤ) {l₁ l₂ : List Bool}
    (h : ((List.finRange R).flatMap fun r ↦
        (List.finRange C).flatMap fun c ↦ encodeIntToken (M₁ r c)) ++ l₁ =
      ((List.finRange R).flatMap fun r ↦
        (List.finRange C).flatMap fun c ↦ encodeIntToken (M₂ r c)) ++ l₂) :
    M₁ = M₂ ∧ l₁ = l₂ := by
  rcases rows_flatMap_encodeIntToken_append_inj (List.finRange R) M₁ M₂ h with ⟨hM, hl⟩
  exact ⟨Matrix.ext fun i j ↦ congrFun (hM i (List.mem_finRange i)) j, hl⟩

/-- Canonical base-2 binary finite-alphabet encoding of an `IQPDecisionInstance` as a
self-delimiting Boolean bitstring (`List Bool`), serializing `numVars`, `numConstraints`, `d`,
`Q`, `c`, `A`, and `b` in row-major order via `encodeIntToken`. -/
@[expose] def encodeIQPDecision (I : IQPDecisionInstance) : List Bool :=
  encodeIntToken (I.numVars : ℤ) ++
    encodeIntToken (I.numConstraints : ℤ) ++
    encodeIntToken I.d ++
    ((List.finRange I.numVars).flatMap fun i ↦
      (List.finRange I.numVars).flatMap fun j ↦ encodeIntToken (I.Q i j)) ++
    ((List.finRange I.numVars).flatMap fun i ↦ encodeIntToken (I.c i)) ++
    ((List.finRange I.numConstraints).flatMap fun r ↦
      (List.finRange I.numVars).flatMap fun j ↦ encodeIntToken (I.A r j)) ++
    ((List.finRange I.numConstraints).flatMap fun r ↦ encodeIntToken (I.b r))

lemma encodeIQPDecision_def (I : IQPDecisionInstance) :
    encodeIQPDecision I =
      encodeIntToken (I.numVars : ℤ) ++
        encodeIntToken (I.numConstraints : ℤ) ++
        encodeIntToken I.d ++
        ((List.finRange I.numVars).flatMap fun i ↦
          (List.finRange I.numVars).flatMap fun j ↦ encodeIntToken (I.Q i j)) ++
        ((List.finRange I.numVars).flatMap fun i ↦ encodeIntToken (I.c i)) ++
        ((List.finRange I.numConstraints).flatMap fun r ↦
          (List.finRange I.numVars).flatMap fun j ↦ encodeIntToken (I.A r j)) ++
        ((List.finRange I.numConstraints).flatMap fun r ↦ encodeIntToken (I.b r)) := rfl

/-- `encodeIQPDecision` is injective on `IQPDecisionInstance`. -/
theorem encodeIQPDecision_injective : Function.Injective encodeIQPDecision := by
  rintro ⟨⟨n₁, m₁, Q₁, hQ₁, A₁, c₁, b₁⟩, d₁⟩ ⟨⟨n₂, m₂, Q₂, hQ₂, A₂, c₂, b₂⟩, d₂⟩ h
  simp only [encodeIQPDecision, List.append_assoc] at h
  rcases encodeIntToken_append_inj.mp h with ⟨hn_z, h1⟩
  have hn : n₁ = n₂ := Int.ofNat.inj hn_z
  subst hn
  rcases encodeIntToken_append_inj.mp h1 with ⟨hm_z, h2⟩
  have hm : m₁ = m₂ := Int.ofNat.inj hm_z
  subst hm
  rcases encodeIntToken_append_inj.mp h2 with ⟨hd, h3⟩
  subst hd
  rcases matrix_flatMap_encodeIntToken_append_inj Q₁ Q₂ h3 with ⟨hQ, h4⟩
  subst hQ
  rcases finRange_flatMap_encodeIntToken_append_inj c₁ c₂ h4 with ⟨hc, h5⟩
  subst hc
  rcases matrix_flatMap_encodeIntToken_append_inj A₁ A₂ h5 with ⟨hA, h6⟩
  subst hA
  have h6' : ((List.finRange m₁).flatMap fun r ↦ encodeIntToken (b₁ r)) ++ [] =
      ((List.finRange m₁).flatMap fun r ↦ encodeIntToken (b₂ r)) ++ [] := by simpa using h6
  rcases finRange_flatMap_encodeIntToken_append_inj b₁ b₂ h6' with ⟨hb, _⟩
  subst hb
  rfl

/-- Bundled binary embedding `IQPDecisionInstance ↪ List Bool` for `Cslib.Complexity`
parameterized complexity predicates. -/
@[expose] def encIQPDecision : IQPDecisionInstance ↪ List Bool :=
  ⟨encodeIQPDecision, encodeIQPDecision_injective⟩

@[simp, grind =]
lemma encIQPDecision_apply (I : IQPDecisionInstance) :
    encIQPDecision I = encodeIQPDecision I := rfl

/-! ### Section 4: Parameterized Complexity and Weft-1 Circuit $\mathrm{W}[1]$-Hardness -/

/-- **Fixed-Parameter Tractable (FPT) time computability** (`PaperLib`'s
`Computability.ComputableInFPTTime`): a map `R : α → β` is computable in time
$f(k) \cdot |x|^{O(1)}$ relative to encodings `(ea, eb)` and parameter `param : α → ℕ` for a
computable function $f : \mathbb{N} \to \mathbb{N}$. -/
abbrev ComputableInFPTTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (param : α → ℕ)
    (eb : β → List βΓ) (R : α → β) : Prop :=
  _root_.Computability.ComputableInFPTTime ea eb param R

lemma computableInFPTTime_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (param : α → ℕ)
    (eb : β → List βΓ) (R : α → β) :
    ComputableInFPTTime ea param eb R =
      _root_.Computability.ComputableInFPTTime ea eb param R := rfl

lemma computableInFPTTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {param : α → ℕ}
    {eb : β → List βΓ} {R : α → β} :
    ComputableInFPTTime ea param eb R ↔
      _root_.Computability.ComputableInFPTTime ea eb param R := Iff.rfl

/-- Every polynomial-time computable function (`ComputableInPolyTime ea eb R`) runs in FPT time
$f(k) \cdot |x|^{O(1)}$ with respect to any parameter `param : α → ℕ`. -/
theorem ComputableInPolyTime.computableInFPTTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {R : α → β}
    (hR : ComputableInPolyTime ea eb R) (param : α → ℕ) :
    ComputableInFPTTime ea param eb R :=
  _root_.Computability.ComputableInPolyTime.computableInFPTTime hR

/-- Composition of FPT-time computable functions under a computable parameter bound
`paramB (R x) ≤ g (paramA x)`. -/
theorem ComputableInFPTTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ} {eb : β → List βΓ} {paramB : β → ℕ}
    {ec : γ → List γΓ} {R : α → β} {S : β → γ}
    (hR : ComputableInFPTTime ea paramA eb R)
    (hS : ComputableInFPTTime eb paramB ec S)
    {g : ℕ → ℕ} (hg : Computable g) (hparam : ∀ x : α, paramB (R x) ≤ g (paramA x)) :
    ComputableInFPTTime ea paramA ec (S ∘ R) :=
  _root_.Computability.ComputableInFPTTime.comp hR hS ⟨g, hg, hparam⟩

/-- **Fixed-Parameter Tractability (`IsFPT`)** (`PaperLib`'s `Computability.InFPT`): a
parameterized problem `(L, param)` over encoding `ea : α → List αΓ` is fixed-parameter tractable
if it admits a Boolean decision indicator computable in FPT time $f(k) \cdot |x|^{O(1)}$ for some
computable function $f$. -/
abbrev IsFPT {α αΓ : Type} (ea : α → List αΓ) (param : α → ℕ) (L : Set α) : Prop :=
  _root_.Computability.InFPT ea param L

lemma isFPT_def {α αΓ : Type} (ea : α → List αΓ) (param : α → ℕ) (L : Set α) :
    IsFPT ea param L = _root_.Computability.InFPT ea param L := rfl

lemma isFPT_iff {α αΓ : Type} {ea : α → List αΓ} {param : α → ℕ} {L : Set α} :
    IsFPT ea param L ↔ _root_.Computability.InFPT ea param L := Iff.rfl

/-- Every polynomial-time decidable problem (`InP ea L`) is fixed-parameter tractable with respect
to any parameter `param : α → ℕ`. -/
theorem InP.isFPT {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InP ea L)
    (param : α → ℕ) : IsFPT ea param L :=
  _root_.Computability.InP.inFPT hL

/-- **Parameterized reduction** (`main.tex` lines 124--130, `PaperLib`'s
`Computability.FPTReducible`): a reduction from `(ea, paramA, LA)` to `(eb, paramB, LB)` with
computable parameter bound $k' \le g(k)$ and computable FPT runtime bound
$f(k) \cdot |x|^{O(1)}$. -/
abbrev ParameterizedReduction {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (paramA : α → ℕ)
    (eb : β → List βΓ) (paramB : β → ℕ)
    (LA : Set α) (LB : Set β) : Prop :=
  _root_.Computability.FPTReducible ea eb paramA paramB LA LB

lemma parameterizedReduction_def {α β αΓ βΓ : Type}
    (ea : α → List αΓ) (paramA : α → ℕ)
    (eb : β → List βΓ) (paramB : β → ℕ)
    (LA : Set α) (LB : Set β) :
    ParameterizedReduction ea paramA eb paramB LA LB =
      _root_.Computability.FPTReducible ea eb paramA paramB LA LB := rfl

lemma parameterizedReduction_iff {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ}
    {eb : β → List βΓ} {paramB : β → ℕ}
    {LA : Set α} {LB : Set β} :
    ParameterizedReduction ea paramA eb paramB LA LB ↔
      _root_.Computability.FPTReducible ea eb paramA paramB LA LB := Iff.rfl

/-- Every polynomial-time reduction `R : α → β` with a computable parameter bound
`paramB (R x) ≤ g (paramA x)` defines a valid `ParameterizedReduction`. -/
theorem ParameterizedReduction.of_polyTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ}
    {eb : β → List βΓ} {paramB : β → ℕ}
    {LA : Set α} {LB : Set β}
    (R : α → β)
    (hiff : ∀ x : α, x ∈ LA ↔ R x ∈ LB)
    {g : ℕ → ℕ} (hg : Computable g) (hparam : ∀ x : α, paramB (R x) ≤ g (paramA x))
    (hpoly : ComputableInPolyTime ea eb R) :
    ParameterizedReduction ea paramA eb paramB LA LB :=
  _root_.Computability.FPTReducible.of_polyTime hpoly hg hparam hiff

/-- Reflexivity of `ParameterizedReduction` over any finite alphabet. -/
theorem ParameterizedReduction.refl {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (param : α → ℕ) (L : Set α) :
    ParameterizedReduction ea param ea param L L :=
  _root_.Computability.FPTReducible.refl ea param L

/-- Transitivity of `ParameterizedReduction`. -/
theorem ParameterizedReduction.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ}
    {eb : β → List βΓ} {paramB : β → ℕ}
    {ec : γ → List γΓ} {paramC : γ → ℕ}
    {LA : Set α} {LB : Set β} {LC : Set γ}
    (hAB : ParameterizedReduction ea paramA eb paramB LA LB)
    (hBC : ParameterizedReduction eb paramB ec paramC LB LC) :
    ParameterizedReduction ea paramA ec paramC LA LC :=
  _root_.Computability.FPTReducible.trans hAB hBC

/-- Downward closure of `IsFPT` under `ParameterizedReduction`: if `(ea, paramA, LA)` admits a
parameterized reduction to `(eb, paramB, LB)` and `(eb, paramB, LB)` is fixed-parameter tractable,
then `(ea, paramA, LA)` is fixed-parameter tractable. -/
theorem IsFPT.of_parameterizedReduction {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {paramA : α → ℕ}
    {eb : β → List βΓ} {paramB : β → ℕ}
    {LA : Set α} {LB : Set β}
    (hred : ParameterizedReduction ea paramA eb paramB LA LB)
    (hB : IsFPT eb paramB LB) :
    IsFPT ea paramA LA :=
  _root_.Computability.InFPT.of_fptReducible hred hB

/-- Binary embedding of `SimpleGraph.FinGraph` via row-major adjacency bits
(`SimpleGraph.encodeFinGraph`). -/
@[expose] noncomputable def encFinGraph : SimpleGraph.FinGraph ↪ List Bool :=
  ⟨SimpleGraph.encodeFinGraph, SimpleGraph.encodeFinGraph_injective⟩

/-- Binary embedding of `IndependentSetInstance` pairing `encFinGraph` with `encUnary`. -/
noncomputable abbrev encIndependentSet : IndependentSetInstance ↪ List Bool :=
  Turing.MultiTapeTM.encPair encFinGraph Turing.MultiTapeTM.encUnary

/-- Target-size parameter $(G, k) \mapsto k$ for `IndependentSetInstance`. -/
@[expose] def independentSetParam (I : IndependentSetInstance) : ℕ :=
  I.2

lemma independentSetParam_def (I : IndependentSetInstance) :
    independentSetParam I = I.2 := rfl

@[simp, grind =]
lemma independentSetParam_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    independentSetParam (G, k) = k := rfl

/-- **$\mathrm{W}[1]$-hardness** (`main.tex` lines 123--132, 144): a parameterized problem
`(eb, paramB, LB)` over a binary embedding `eb : β ↪ List Bool` is $\mathrm{W}[1]$-hard
(`Cslib.Complexity.WHard 1`) when every problem in $\mathrm{W}[1]$ (defined via weighted
satisfiability `Cslib.Complexity.WCS 1 d` of weft-1 bounded-depth Boolean circuits) reduces to
`(eb, paramB, LB)` via an FPT-reduction. -/
abbrev IsW1Hard {β : Type} (eb : β ↪ List Bool) (paramB : β → ℕ) (LB : Set β) : Prop :=
  Cslib.Complexity.WHard 1 eb paramB LB

lemma isW1Hard_def {β : Type} (eb : β ↪ List Bool) (paramB : β → ℕ) (LB : Set β) :
    IsW1Hard eb paramB LB = Cslib.Complexity.WHard 1 eb paramB LB := rfl

/-- Weft-1 circuit characterization of `IsW1Hard` (`Cslib.Complexity.wHard_iff`):
`(eb, paramB, LB)` is $\mathrm{W}[1]$-hard iff `WCS 1 d` FPT-reduces to it for every depth
bound `d : ℕ`. -/
theorem isW1Hard_iff {β : Type} {eb : β ↪ List Bool} {paramB : β → ℕ} {LB : Set β} :
    IsW1Hard eb paramB LB ↔
      ∀ d : ℕ, Cslib.Complexity.FPTReducible (Cslib.Complexity.encWCS 1 d) eb
        Cslib.Complexity.WCSInstance.weight paramB (Cslib.Complexity.WCS 1 d) LB :=
  Cslib.Complexity.wHard_iff

/-- `Cslib.Complexity.IndependentSet` parameterized by target solution size `m` is
$\mathrm{W}[1]$-hard via weft-1 bounded-depth circuits (`Cslib.Complexity.IndependentSet_wHard`,
`main.tex` line 144). -/
theorem independentSet_isW1Hard :
    IsW1Hard Cslib.Complexity.encIndependentSetInstance (·.m)
      Cslib.Complexity.IndependentSet :=
  Cslib.Complexity.IndependentSet_wHard

private noncomputable abbrev finGraphOfCslibGraph
    (G : Cslib.Complexity.Graph) : SimpleGraph.FinGraph :=
  ⟨G.distinctVertices.length,
    { Adj := fun i j ↦ G.toSimpleGraph.Adj G.distinctVertices[i.1] G.distinctVertices[j.1]
      symm := ⟨fun _ _ h ↦ (G.toSimpleGraph.adj_comm _ _).mp h⟩
      loopless := ⟨fun _ h ↦ G.toSimpleGraph.loopless.irrefl _ h⟩ }⟩

private noncomputable def finGraphOfCslibGraphIso (G : Cslib.Complexity.Graph) :
    (finGraphOfCslibGraph G).2 ≃g G.induced where
  toEquiv := G.vertexEquiv
  map_rel_iff' {i j} := by
    change G.toSimpleGraph.Adj (G.vertexEquiv i : ℕ) (G.vertexEquiv j : ℕ) ↔
      G.toSimpleGraph.Adj G.distinctVertices[i.1] G.distinctVertices[j.1]
    have hi : (G.vertexEquiv i : ℕ) = G.distinctVertices[i.1] := by
      rw [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem?_getD]
      simp
    have hj : (G.vertexEquiv j : ℕ) = G.distinctVertices[j.1] := by
      rw [Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem?_getD]
      simp
    rw [hi, hj]

private lemma exists_isNIndepSet_finGraphOfCslibGraph_iff
    (G : Cslib.Complexity.Graph) (m : ℕ) :
    (∃ S : Finset (Fin G.distinctVertices.length),
        (finGraphOfCslibGraph G).2.IsNIndepSet m S) ↔
      ∃ S : Finset {v // v ∈ G.vertices}, G.induced.IsNIndepSet m S := by
  let e := finGraphOfCslibGraphIso G
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, ?_⟩
    rw [SimpleGraph.isNIndepSet_iff] at hS ⊢
    refine ⟨?_, by simp [hS.2]⟩
    intro u hu v hv huv
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h ↦ huv (congrArg e.toEquiv h)
    have hadj := hS.1 hi hj hij
    exact fun h ↦ hadj (e.map_rel_iff.mp h)
  · rintro ⟨S, hS⟩
    refine ⟨S.map e.symm.toEquiv.toEmbedding, ?_⟩
    rw [SimpleGraph.isNIndepSet_iff] at hS ⊢
    refine ⟨?_, by simp [hS.2]⟩
    intro i hi j hj hij
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hi) with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hj) with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hij (congrArg e.symm.toEquiv h)
    have hadj := hS.1 hu hv huv
    exact fun h ↦ hadj (e.symm.map_rel_iff.mp h)

/-- Canonical translation from `Cslib.Complexity.IndependentSetInstance` to `PaperLib`'s
`IndependentSetInstance`. -/
noncomputable def toFinIndependentSet
    (x : Cslib.Complexity.IndependentSetInstance) :
    _root_.Computability.IndependentSetInstance :=
  if x.m ≤ x.graph.distinctVertices.length then
    (finGraphOfCslibGraph x.graph, x.m)
  else
    (⟨0, ⊥⟩, 1)

/-- Membership equivalence for `toFinIndependentSet`. -/
theorem toFinIndependentSet_mem_iff (x : Cslib.Complexity.IndependentSetInstance) :
    x ∈ Cslib.Complexity.IndependentSet ↔
      toFinIndependentSet x ∈ independentSetLanguage := by
  by_cases hle : x.m ≤ x.graph.distinctVertices.length
  · simp only [toFinIndependentSet, hle, ↓reduceIte, mem_independentSetLanguage_iff]
    change (∃ S : Finset {v // v ∈ x.graph.vertices}, x.graph.induced.IsNIndepSet x.m S) ↔ _
    exact (exists_isNIndepSet_finGraphOfCslibGraph_iff x.graph x.m).symm
  · simp only [toFinIndependentSet, hle, ↓reduceIte, mem_independentSetLanguage_iff]
    constructor
    · rintro ⟨S, hS⟩
      exfalso
      have hcard : x.m ≤ x.graph.distinctVertices.length := by
        rw [Cslib.Complexity.Graph.length_distinctVertices,
          ← Cslib.Complexity.Graph.card_vertexSubtype, ← hS.2]
        exact S.card_le_univ
      exact hle hcard
    · rintro ⟨S, hS⟩
      exfalso
      have h0 : S.card = 0 := by rw [Finset.eq_empty_of_isEmpty S]; simp
      have h1 : S.card = 1 := hS.2
      omega

/-- Parameter bound for `toFinIndependentSet`. -/
theorem toFinIndependentSet_param_le (x : Cslib.Complexity.IndependentSetInstance) :
    (toFinIndependentSet x).2 ≤ x.m := by
  by_cases hle : x.m ≤ x.graph.distinctVertices.length
  · simp [toFinIndependentSet, hle]
  · simp only [toFinIndependentSet, hle, ↓reduceIte]
    omega

private lemma encodeFinGraph_finGraphOfCslibGraph (G : Cslib.Complexity.Graph) :
    SimpleGraph.encodeFinGraph (finGraphOfCslibGraph G) =
      G.distinctVertices.flatMap fun u ↦ G.distinctVertices.map fun v ↦ G.adjBool u v := by
  rw [SimpleGraph.encodeFinGraph_def]
  have hV : List.map (fun i : Fin G.distinctVertices.length ↦ G.distinctVertices[i.1])
      (List.finRange G.distinctVertices.length) = G.distinctVertices :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  conv_rhs => rw [← hV]
  rw [List.flatMap_map]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [List.map_map]
  refine List.map_congr_left fun j _ ↦ ?_
  dsimp [finGraphOfCslibGraph]
  let _ := Classical.decRel G.toSimpleGraph.Adj
  rw [Bool.eq_iff_iff]
  simp [Cslib.Complexity.Graph.adjBool_eq_true_iff]

/-- Polynomial-time computability of `toFinIndependentSet` from
`Cslib.Complexity.encIndependentSetInstance` to `encIndependentSet`. -/
theorem computableInPolyTime_toFinIndependentSet :
    Turing.MultiTapeTM.ComputableInPolyTime toFinIndependentSet
      Cslib.Complexity.encIndependentSetInstance encIndependentSet := by
  let encIn := Cslib.Complexity.encIndependentSetInstance
  have hm_nat : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦ x.m) encIn
      Turing.MultiTapeTM.encNat := by fun_prop
  have hG : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦ x.graph) encIn
      Cslib.Complexity.encGraph := by fun_prop
  have hV : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦ x.graph.distinctVertices) encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by fun_prop
  have hlen_unary : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIn Turing.MultiTapeTM.encUnary := by fun_prop
  have hlen_nat : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIn Turing.MultiTapeTM.encNat :=
    Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp hlen_unary
  have hcond : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦
        decide (x.m ≤ x.graph.distinctVertices.length))
      encIn Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_le' hm_nat hlen_nat
  have hrow : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : Cslib.Complexity.IndependentSetInstance × ℕ ↦
        p.1.graph.distinctVertices.map fun v ↦ p.1.graph.adjBool p.2 v)
      (Turing.MultiTapeTM.encPair encIn Turing.MultiTapeTM.encNat)
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) := by
    refine Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hp1 : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (Cslib.Complexity.IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.graph)
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encIn Turing.MultiTapeTM.encNat)
          Turing.MultiTapeTM.encNat)
        Cslib.Complexity.encGraph := by fun_prop
    have hu : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (Cslib.Complexity.IndependentSetInstance × ℕ) × ℕ ↦ q.1.2)
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encIn Turing.MultiTapeTM.encNat)
          Turing.MultiTapeTM.encNat)
        Turing.MultiTapeTM.encNat := by fun_prop
    have hv : Turing.MultiTapeTM.ComputableInPolyTime
        (fun q : (Cslib.Complexity.IndependentSetInstance × ℕ) × ℕ ↦ q.2)
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encIn Turing.MultiTapeTM.encNat)
          Turing.MultiTapeTM.encNat)
        Turing.MultiTapeTM.encNat := by fun_prop
    exact Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hp1 hu hv
  have hflat : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦
        x.graph.distinctVertices.flatMap fun u ↦ x.graph.distinctVertices.map fun v ↦
          x.graph.adjBool u v)
      encIn (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encBool) :=
    Turing.MultiTapeTM.ComputableInPolyTime.flatMapWithInput hV hrow
  have hbits_pos : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦
        x.graph.distinctVertices.flatMap fun u ↦ x.graph.distinctVertices.map fun v ↦
          x.graph.adjBool u v)
      encIn Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime Turing.MultiTapeTM.encBool).2.comp hflat
  have hbits_zero : Turing.MultiTapeTM.ComputableInPolyTime
      (fun _ : Cslib.Complexity.IndependentSetInstance ↦ ([] : List Bool))
      encIn Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.const []
  have hbits : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦
        SimpleGraph.encodeFinGraph (toFinIndependentSet x).1)
      encIn Turing.MultiTapeTM.encBits := by
    refine (Turing.MultiTapeTM.ComputableInPolyTime.ite hcond hbits_pos hbits_zero).of_enc_eq ?_
    intro x
    refine congrArg Turing.MultiTapeTM.encBits ?_
    by_cases hle : x.m ≤ x.graph.distinctVertices.length
    · simp [toFinIndependentSet, hle, encodeFinGraph_finGraphOfCslibGraph]
    · simp [toFinIndependentSet, hle, SimpleGraph.encodeFinGraph_def]
  have hfst : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦ (toFinIndependentSet x).1)
      encIn encFinGraph :=
    hbits.of_enc_eq fun _ ↦ rfl
  have hmin : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦
        min x.graph.distinctVertices.length x.m)
      encIn Turing.MultiTapeTM.encUnary :=
    Turing.MultiTapeTM.ComputableInPolyTime.binary_min_unary' hlen_unary hm_nat
  have hsnd : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : Cslib.Complexity.IndependentSetInstance ↦ (toFinIndependentSet x).2)
      encIn Turing.MultiTapeTM.encUnary := by
    refine (Turing.MultiTapeTM.ComputableInPolyTime.ite hcond hmin
      (Turing.MultiTapeTM.ComputableInPolyTime.const 1)).of_enc_eq ?_
    intro x
    refine congrArg Turing.MultiTapeTM.encUnary ?_
    by_cases hle : x.m ≤ x.graph.distinctVertices.length
    · simp [toFinIndependentSet, hle]
    · simp [toFinIndependentSet, hle]
  exact hfst.pair hsnd

/-- `independentSetLanguage` (under `encIndependentSet`) parameterized by the target solution
size $k$ is $\mathrm{W}[1]$-hard (`Cslib.Complexity.WHard 1`, via weft-1 bounded-depth circuits)
(`main.tex` line 144). -/
theorem independentSetLanguage_isW1Hard :
    IsW1Hard encIndependentSet independentSetParam independentSetLanguage :=
  independentSet_isW1Hard.trans
    (Cslib.Complexity.FPTReducible.of_computableInPolyTime (h := fun m ↦ m)
      computableInPolyTime_toFinIndependentSet toFinIndependentSet_param_le
      toFinIndependentSet_mem_iff)

/-- Upward transfer of $\mathrm{W}[1]$-hardness along `Cslib.Complexity.FPTReducible`
(`main.tex` line 131: *"if $A$ is W[1]-hard and there exists a parameterized reduction to $B$,
then $B$ is also W[1]-hard"*). -/
theorem IsW1Hard.of_cslibFPTReducible {α β : Type}
    {ea : α ↪ List Bool} {paramA : α → ℕ}
    {eb : β ↪ List Bool} {paramB : β → ℕ}
    {LA : Set α} {LB : Set β}
    (hA : IsW1Hard ea paramA LA)
    (hred : Cslib.Complexity.FPTReducible ea eb paramA paramB LA LB) :
    IsW1Hard eb paramB LB :=
  hA.trans hred

private def stmtPushed {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → ∀ k : K, Set (Γ k)
  | .push k' g q, k => (if h : k' = k then h ▸ Set.range g else ∅) ∪ stmtPushed q k
  | .peek _ _ q, k => stmtPushed q k
  | .pop _ _ q, k => stmtPushed q k
  | .load _ q, k => stmtPushed q k
  | .branch _ q₁ q₂, k => stmtPushed q₁ k ∪ stmtPushed q₂ k
  | .goto _, _ => ∅
  | .halt, _ => ∅

private lemma finite_stmtPushed {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    [Finite σ] (q : Turing.TM2.Stmt Γ Λ σ) (k : K) : (stmtPushed q k).Finite := by
  induction q with
  | push k' g q ih =>
    refine Set.Finite.union ?_ ih
    split_ifs with h
    · subst h; exact Set.finite_range g
    · exact Set.finite_empty
  | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ | halt => exact Set.finite_empty

private def activeSet (tm : Turing.FinTM2) (k : tm.K) : Set (tm.Γ k) :=
  let _ := tm.kDecidableEq
  (if k = tm.k₀ ∨ k = tm.k₁ then Set.univ else ∅) ∪ ⋃ l : tm.Λ, stmtPushed (tm.m l) k

private lemma finite_activeSet (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)] (k : tm.K) :
    (activeSet tm k).Finite := by
  let _ := tm.kDecidableEq; let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin
  refine Set.Finite.union ?_ (Set.finite_iUnion fun l ↦ finite_stmtPushed (tm.m l) k)
  split_ifs with h
  · rcases h with rfl | rfl <;> exact Set.finite_univ
  · exact Set.finite_empty

private def restrictStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (S : ∀ k, Set (Γ k)) :
    ∀ (q : Turing.TM2.Stmt Γ Λ σ), (∀ k, stmtPushed q k ⊆ S k) →
      Turing.TM2.Stmt (fun k ↦ {x : Γ k // x ∈ S k}) Λ σ
  | .push k' g q, hq =>
    .push k' (fun v ↦ ⟨g v, hq k' (Or.inl (by simp))⟩)
      (restrictStmt S q fun k x hx ↦ hq k (Or.inr hx))
  | .peek k' g q, hq => .peek k' (fun v o ↦ g v (o.map Subtype.val)) (restrictStmt S q hq)
  | .pop k' g q, hq => .pop k' (fun v o ↦ g v (o.map Subtype.val)) (restrictStmt S q hq)
  | .load g q, hq => .load g (restrictStmt S q hq)
  | .branch c q₁ q₂, hq =>
    .branch c (restrictStmt S q₁ fun k x hx ↦ hq k (Or.inl hx))
      (restrictStmt S q₂ fun k x hx ↦ hq k (Or.inr hx))
  | .goto l, _ => .goto l
  | .halt, _ => .halt

private noncomputable def restrictFinTM2 (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)] :
    Turing.FinTM2 where
  K := tm.K
  kDecidableEq := tm.kDecidableEq
  kFin := tm.kFin
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ := fun k ↦ {x : tm.Γ k // x ∈ activeSet tm k}
  Λ := tm.Λ
  main := tm.main
  ΛFin := tm.ΛFin
  σ := tm.σ
  initialState := tm.initialState
  σFin := tm.σFin
  Γk₀Fin := let _ := (finite_activeSet tm tm.k₀).to_subtype; Fintype.ofFinite _
  m l := restrictStmt (activeSet tm) (tm.m l) fun _ _ hx ↦
    Or.inr (Set.mem_iUnion.mpr ⟨l, hx⟩)

private lemma restrictFinTM2_finite_Γ (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)]
    (k : (restrictFinTM2 tm).K) : Finite ((restrictFinTM2 tm).Γ k) :=
  (finite_activeSet tm k).to_subtype

private def liftCfg (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)]
    (c : (restrictFinTM2 tm).Cfg) : tm.Cfg where
  l := c.l
  var := c.var
  stk k := (c.stk k).map Subtype.val

private lemma liftCfg_injective (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)] :
    Function.Injective (liftCfg tm) := by
  rintro ⟨l₁, v₁, s₁⟩ ⟨l₂, v₂, s₂⟩ h
  have hl : l₁ = l₂ := congrArg Turing.TM2.Cfg.l h
  have hv : v₁ = v₂ := congrArg Turing.TM2.Cfg.var h
  subst hl; subst hv
  have hs : s₁ = s₂ := funext fun k ↦
    (List.map_injective_iff.mpr Subtype.val_injective) (congrFun (congrArg Turing.TM2.Cfg.stk h) k)
  subst hs; rfl

private lemma stepAux_restrictStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (S : ∀ k, Set (Γ k)) (q : Turing.TM2.Stmt Γ Λ σ) (hq : ∀ k, stmtPushed q k ⊆ S k)
    (v : σ) (stk : ∀ k, List {x : Γ k // x ∈ S k}) :
    (let c' := Turing.TM2.stepAux (restrictStmt S q hq) v stk
     Turing.TM2.Cfg.mk c'.l c'.var (fun k ↦ (c'.stk k).map Subtype.val)) =
      Turing.TM2.stepAux q v (fun k ↦ (stk k).map Subtype.val) := by
  induction q generalizing v stk with
  | push k' g q ih =>
    have hstk : (fun k ↦ (Function.update stk k' (⟨g v, hq k' (Or.inl (by simp))⟩ :: stk k') k).map
        Subtype.val) =
        Function.update (fun k ↦ (stk k).map Subtype.val) k'
          (g v :: (stk k').map Subtype.val) := by
      funext k
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk]
    dsimp only [restrictStmt, Turing.TM2.stepAux]
    rw [ih (fun k x hx ↦ hq k (Or.inr hx)) v _, hstk]
  | peek k' g q ih =>
    have hhead : (stk k').head?.map Subtype.val = ((stk k').map Subtype.val).head? := by
      cases stk k' <;> rfl
    dsimp only [restrictStmt, Turing.TM2.stepAux]
    rw [ih hq _ stk, hhead]
  | pop k' g q ih =>
    have hhead : (stk k').head?.map Subtype.val = ((stk k').map Subtype.val).head? := by
      cases stk k' <;> rfl
    have hstk : (fun k ↦ (Function.update stk k' (stk k').tail k).map Subtype.val) =
        Function.update (fun k ↦ (stk k).map Subtype.val) k' ((stk k').map Subtype.val).tail := by
      funext k
      by_cases hk : k = k'
      · subst hk; simp [List.map_tail]
      · simp [hk]
    dsimp only [restrictStmt, Turing.TM2.stepAux]
    rw [ih hq _ _, hhead, hstk]
  | load g q ih => exact ih hq (g v) stk
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hc : c v <;> simp only [restrictStmt, Turing.TM2.stepAux, hc, Bool.cond_true,
      Bool.cond_false]
    · exact ih₂ (fun k x hx ↦ hq k (Or.inr hx)) v stk
    · exact ih₁ (fun k x hx ↦ hq k (Or.inl hx)) v stk
  | goto l => rfl
  | halt => rfl

private lemma step_restrictFinTM2 (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)]
    (c : (restrictFinTM2 tm).Cfg) :
    ((restrictFinTM2 tm).step c).map (liftCfg tm) = tm.step (liftCfg tm c) := by
  let _ := tm.kDecidableEq
  rcases c with ⟨_ | l, v, stk⟩
  · rfl
  · exact congrArg some (stepAux_restrictStmt (activeSet tm) (tm.m l) _ v stk)

private lemma iterate_step_restrictFinTM2 (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)]
    (s : ℕ) (c : (restrictFinTM2 tm).Cfg) :
    ((flip bind (restrictFinTM2 tm).step)^[s] (some c)).map (liftCfg tm) =
      (flip bind tm.step)^[s] (some (liftCfg tm c)) := by
  induction s generalizing c with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih c]
    cases (flip bind (restrictFinTM2 tm).step)^[s] (some c) with
    | none => rfl
    | some c' => exact step_restrictFinTM2 tm c'

private def restrictEquiv₀ (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)] :
    tm.Γ tm.k₀ ≃ (restrictFinTM2 tm).Γ (restrictFinTM2 tm).k₀ where
  toFun x := ⟨x, Or.inl (by
    let _ := tm.kDecidableEq
    change x ∈ (if tm.k₀ = tm.k₀ ∨ tm.k₀ = tm.k₁ then Set.univ else ∅); simp)⟩
  invFun y := y.1
  left_inv _ := rfl
  right_inv _ := rfl

private def restrictEquiv₁ (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)] :
    tm.Γ tm.k₁ ≃ (restrictFinTM2 tm).Γ (restrictFinTM2 tm).k₁ where
  toFun x := ⟨x, Or.inl (by
    let _ := tm.kDecidableEq
    change x ∈ (if tm.k₁ = tm.k₀ ∨ tm.k₁ = tm.k₁ then Set.univ else ∅); simp)⟩
  invFun y := y.1
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def tm2OutputsInTime_restrictFinTM2
    (tm : Turing.FinTM2) [Finite (tm.Γ tm.k₁)]
    (L : List (tm.Γ tm.k₀)) (L' : List (tm.Γ tm.k₁)) (t : ℕ)
    (h : Turing.TM2OutputsInTime tm L (some L') t) :
    Turing.TM2OutputsInTime (restrictFinTM2 tm)
      (L.map (restrictEquiv₀ tm)) (some (L'.map (restrictEquiv₁ tm))) t := by
  rcases h with ⟨⟨s, hs⟩, hle⟩
  refine ⟨⟨s, ?_⟩, hle⟩
  change (flip bind (restrictFinTM2 tm).step)^[s]
    (some (Turing.initList (restrictFinTM2 tm) (L.map (restrictEquiv₀ tm)))) =
    some (Turing.haltList (restrictFinTM2 tm) (L'.map (restrictEquiv₁ tm)))
  apply (Option.map_injective (liftCfg_injective tm))
  have hinit : liftCfg tm (Turing.initList (restrictFinTM2 tm) (L.map (restrictEquiv₀ tm))) =
      Turing.initList tm L := by
    let _ := tm.kDecidableEq
    refine Turing.TM2.Cfg.mk.injEq _ _ _ _ _ _ |>.mpr ⟨rfl, rfl, funext fun k ↦ ?_⟩
    change ((Turing.initList (restrictFinTM2 tm) (L.map (restrictEquiv₀ tm))).stk k).map
      Subtype.val = (Turing.initList tm L).stk k
    dsimp only [Turing.initList, restrictFinTM2]
    split_ifs with hk
    · subst hk; simp only [eq_mpr_eq_cast, cast_eq, List.map_map]
      exact (List.map_congr_left (g := id) fun _ _ ↦ rfl).trans (List.map_id L)
    · rfl
  have hhalt : liftCfg tm (Turing.haltList (restrictFinTM2 tm) (L'.map (restrictEquiv₁ tm))) =
      Turing.haltList tm L' := by
    let _ := tm.kDecidableEq
    refine Turing.TM2.Cfg.mk.injEq _ _ _ _ _ _ |>.mpr ⟨rfl, rfl, funext fun k ↦ ?_⟩
    change ((Turing.haltList (restrictFinTM2 tm) (L'.map (restrictEquiv₁ tm))).stk k).map
      Subtype.val = (Turing.haltList tm L').stk k
    dsimp only [Turing.haltList, restrictFinTM2]
    split_ifs with hk
    · subst hk; simp only [eq_mpr_eq_cast, cast_eq, List.map_map]
      exact (List.map_congr_left (g := id) fun _ _ ↦ rfl).trans (List.map_id L')
    · rfl
  have hstep := iterate_step_restrictFinTM2 tm s
    (Turing.initList (restrictFinTM2 tm) (L.map (restrictEquiv₀ tm)))
  rw [hinit] at hstep
  rw [Option.map_some, hhalt]
  exact hstep.trans hs

private def tm2Round {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) (o : Option (Turing.TM2.Cfg Γ Λ σ)) :
    Option (Turing.TM2.Cfg Γ Λ σ) :=
  o.elim none fun c ↦ if c.l.isSome then some (Turing.TM2.stepTotal M c) else none

private lemma tm2Round_polyTime {K : Type} [Fintype K] [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} [Finite Λ] [Finite σ] [∀ k, Finite (Γ k)]
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) :
    Turing.MultiTapeTM.ComputableInPolyTime (tm2Round M)
      (Turing.MultiTapeTM.encOption Turing.TM2.encCfg)
      (Turing.MultiTapeTM.encOption Turing.TM2.encCfg) := by
  let encC := (Turing.TM2.encCfg (K := K) (Γ := Γ) (Λ := Λ) (σ := σ))
  refine Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput
    (body := fun _ c ↦ if c.l.isSome then some (Turing.TM2.stepTotal M c) else none)
    Turing.MultiTapeTM.ComputableInPolyTime.id'
    (Turing.MultiTapeTM.ComputableInPolyTime.const none) ?_
  have hc := Turing.MultiTapeTM.ComputableInPolyTime.snd (Turing.MultiTapeTM.encOption encC) encC
  exact Turing.MultiTapeTM.ComputableInPolyTime.ite' (encC := Turing.MultiTapeTM.encBool)
    ((Turing.MultiTapeTM.ComputableInPolyTime.of_finite Option.isSome).comp
      (Turing.TM2.cfg_label.comp hc))
    ((Turing.MultiTapeTM.ComputableInPolyTime.optionSome encC).comp
      ((Turing.TM2.stepTotal_polyTime M).comp hc))
    (Turing.MultiTapeTM.ComputableInPolyTime.const none)

private lemma iterate_tm2Round {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → Turing.TM2.Stmt Γ Λ σ) {a : Turing.TM2.Cfg Γ Λ σ} {T : ℕ}
    (hlt : ∀ n < T, ((Turing.TM2.stepTotal M)^[n] a).l.isSome) :
    ∀ n ≤ T, (tm2Round M)^[n] (some a) = some ((Turing.TM2.stepTotal M)^[n] a) := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
    simp [tm2Round, hlt n (by omega)]

private lemma cslibComputableInFPTTime_of_tm2_finite {α β : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {κ : α → ℕ} {f : α → β}
    (M : Turing.TM2ComputableAux Bool Bool) [hfin : ∀ k, Finite (M.tm.Γ k)]
    {g : ℕ → ℕ} {c : ℕ}
    (hout : ∀ a, Turing.TM2OutputsInTime M.tm ((ea a).map M.inputAlphabet.invFun)
      (some ((eb (f a)).map M.outputAlphabet.invFun)) (g (κ a) * ((ea a).length + 1) ^ c)) :
    Cslib.Complexity.ComputableInFPTTime f ea eb κ := by
  let _ := M.tm.kFin; let _ := M.tm.kDecidableEq
  let _ := M.tm.ΛFin; let _ := M.tm.σFin; let _ := M.tm.Γk₀Fin
  let encC := (Turing.TM2.encCfg (K := M.tm.K) (Γ := M.tm.Γ) (Λ := M.tm.Λ) (σ := M.tm.σ))
  let init : α → Option (Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) :=
    fun a ↦ some (Turing.initList M.tm ((ea a).map M.inputAlphabet.symm))
  have hinit_in : Turing.MultiTapeTM.ComputableInPolyTime
      (fun a ↦ (ea a).map M.inputAlphabet.symm) ea
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encFinite (M.tm.Γ M.tm.k₀))) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.map
      (Turing.MultiTapeTM.ComputableInPolyTime.of_finite M.inputAlphabet.symm)).comp
      ((Turing.MultiTapeTM.bits_encList_polyTime Turing.MultiTapeTM.encBool).1.comp
        (Turing.MultiTapeTM.ComputableInPolyTime.of_eq
          (f := ea) (encIn := ea) (encOut := Turing.MultiTapeTM.encBits) fun _ ↦ rfl))
  have hinit : Turing.MultiTapeTM.ComputableInPolyTime init ea
      (Turing.MultiTapeTM.encOption encC) :=
    (Turing.MultiTapeTM.ComputableInPolyTime.optionSome encC).comp
      ((Turing.TM2.initList_polyTime M.tm).comp hinit_in)
  let read : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ → List Bool :=
    fun cfg ↦ (cfg.stk M.tm.k₁).map M.outputAlphabet
  have hread : Turing.MultiTapeTM.ComputableInPolyTime read encC Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.bits_encList_polyTime Turing.MultiTapeTM.encBool).2.comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.map
        (Turing.MultiTapeTM.ComputableInPolyTime.of_finite M.outputAlphabet)).comp
        ((Turing.MultiTapeTM.ComputableInPolyTime.dpi_apply
          (fun k ↦ Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encFinite (M.tm.Γ k)))
          M.tm.k₁).comp Turing.TM2.cfg_stacks))
  let fin : Option (Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ) → List Bool :=
    fun o ↦ (o.map read).getD []
  have hfin_poly : Turing.MultiTapeTM.ComputableInPolyTime fin
      (Turing.MultiTapeTM.encOption encC) Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.optionGetDWithInput
      (Turing.MultiTapeTM.ComputableInPolyTime.optionMapWithInput
        (f := fun _ x ↦ read x) Turing.MultiTapeTM.ComputableInPolyTime.id'
        (hread.comp (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _)))
      (Turing.MultiTapeTM.ComputableInPolyTime.const [])
  have heval_symm (a : α) :
      (Turing.TM2.stepTotal M.tm.m)^[g (κ a) * ((ea a).length + 1) ^ c]
        (Turing.initList M.tm ((ea a).map M.inputAlphabet.symm)) =
        Turing.haltList M.tm ((eb (f a)).map M.outputAlphabet.symm) := by
    simpa only [Equiv.invFun_as_coe] using
      Turing.TM2.iterate_stepTotal_of_evals M.tm _ _ _ (hout a)
  have hevals (a : α) : ∃ n, ((Turing.TM2.stepTotal M.tm.m)^[n]
      (Turing.initList M.tm ((ea a).map M.inputAlphabet.symm))).l = none :=
    ⟨g (κ a) * ((ea a).length + 1) ^ c, by rw [heval_symm a]; rfl⟩
  let r : α → ℕ := fun a ↦ Nat.find (hevals a)
  have hr_le (a : α) : r a ≤ g (κ a) * ((ea a).length + 1) ^ c :=
    Nat.find_min' (hevals a) (by rw [heval_symm a]; rfl)
  have hlt (a : α) : ∀ n < r a, ((Turing.TM2.stepTotal M.tm.m)^[n]
      (Turing.initList M.tm ((ea a).map M.inputAlphabet.symm))).l.isSome := by
    intro n hn
    have hnone := Nat.find_min (hevals a) hn
    cases hlbl : ((Turing.TM2.stepTotal M.tm.m)^[n]
      (Turing.initList M.tm ((ea a).map M.inputAlphabet.symm))).l <;> simp_all
  have hr_none (a : α) : ((Turing.TM2.stepTotal M.tm.m)^[r a]
      (Turing.initList M.tm ((ea a).map M.inputAlphabet.symm))).l = none :=
    Nat.find_spec (hevals a)
  have hr_eq (a : α) : (Turing.TM2.stepTotal M.tm.m)^[r a]
      (Turing.initList M.tm ((ea a).map M.inputAlphabet.symm)) =
      Turing.haltList M.tm ((eb (f a)).map M.outputAlphabet.symm) := by
    let cfg0 : Turing.TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ :=
      Turing.initList M.tm ((ea a).map M.inputAlphabet.symm)
    have hfixed : ∀ d, (Turing.TM2.stepTotal M.tm.m)^[r a + d] cfg0 =
        (Turing.TM2.stepTotal M.tm.m)^[r a] cfg0 := by
      intro d; induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simp [Turing.TM2.stepTotal, cfg0, hr_none a]
    have hs := hfixed (g (κ a) * ((ea a).length + 1) ^ c - r a)
    have hsum : r a + (g (κ a) * ((ea a).length + 1) ^ c - r a) =
        g (κ a) * ((ea a).length + 1) ^ c := Nat.add_sub_of_le (hr_le a)
    rw [hsum, heval_symm a] at hs; exact hs.symm
  obtain ⟨C_stk, hC_stk⟩ := Turing.TM2.stepTotal_stack_bound M.tm.m
  obtain ⟨C_cfg, hC_cfg⟩ :=
    Turing.TM2.length_encCfg_le (K := M.tm.K) (Γ := M.tm.Γ) (Λ := M.tm.Λ) (σ := M.tm.σ)
  let l : α → ℕ :=
    fun a ↦ C_cfg * ((ea a).length + C_stk * (g (κ a) * ((ea a).length + 1) ^ c) + 1) + 1
  have hl_bound (a : α) (n : ℕ) (hn : n ≤ r a) :
      (Turing.MultiTapeTM.encOption encC ((tm2Round M.tm.m)^[n] (init a))).length ≤ l a := by
    rw [iterate_tm2Round M.tm.m (hlt a) n hn, Turing.MultiTapeTM.encOption_some, List.length_cons]
    have hstk : ∀ k, (((Turing.TM2.stepTotal M.tm.m)^[n]
        (Turing.initList M.tm ((ea a).map M.inputAlphabet.symm))).stk k).length ≤
        (ea a).length + C_stk * (g (κ a) * ((ea a).length + 1) ^ c) := by
      intro k
      have h1 := Turing.TM2.iterate_stepTotal_stack_le M.tm hC_stk
        ((ea a).map M.inputAlphabet.symm) n k
      rw [List.length_map] at h1
      exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left C_stk (hn.trans (hr_le a))) _)
    exact Nat.succ_le_succ (hC_cfg _ _ hstk)
  have hne (a : α) (n : ℕ) (hn : n < r a) :
      Turing.MultiTapeTM.encOption encC ((tm2Round M.tm.m)^[n + 1] (init a)) ≠ [] := by
    rw [iterate_tm2Round M.tm.m (hlt a) (n + 1) (by omega), Turing.MultiTapeTM.encOption_some]
    exact List.cons_ne_nil _ _
  have hnil (a : α) :
      Turing.MultiTapeTM.encOption encC ((tm2Round M.tm.m)^[r a + 1] (init a)) = [] := by
    rw [Function.iterate_succ_apply', iterate_tm2Round M.tm.m (hlt a) (r a) le_rfl]
    simp [tm2Round, hr_none a]
  obtain ⟨c₀, d₀, hcomp⟩ := Turing.MultiTapeTM.exists_computableInTimeAndSpace_iterateWhile
    hinit (tm2Round_polyTime M.tm.m) hfin_poly hl_bound hne hnil
  have hval (a : α) : fin ((tm2Round M.tm.m)^[r a] (init a)) = eb (f a) := by
    rw [iterate_tm2Round M.tm.m (hlt a) (r a) le_rfl, hr_eq a]; simp [fin, read, Turing.haltList]
  have hcomp' : Turing.MultiTapeTM.ComputableInTimeAndSpace f ea eb
      (fun a ↦ c₀ * (r a + 1) * (l a + (ea a).length + 1) ^ d₀)
      (fun a ↦ c₀ * (l a + (ea a).length + 1) ^ d₀) := by
    rcases hcomp with ⟨k, State, hState, tm_mt, htm⟩
    refine ⟨k, State, hState, tm_mt, fun a ↦ ?_⟩
    have ha := htm a; dsimp only at ha
    rwa [Turing.MultiTapeTM.encBits_apply, hval a] at ha
  let F₁ : ℕ → ℕ := fun k ↦ C_cfg * (1 + C_stk * g k + 1) + 3
  have hpow_le (a : α) : ((ea a).length + 1) ^ c ≤ ((ea a).length + 1) ^ (c + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ c)
  have hlen_le (a : α) : (ea a).length + 1 ≤ ((ea a).length + 1) ^ (c + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero c) ((ea a).length + 1)
  have hl_le (a : α) : l a + (ea a).length + 1 ≤ F₁ (κ a) * ((ea a).length + 1) ^ (c + 1) := by
    have h1 : C_cfg * (ea a).length ≤ C_cfg * ((ea a).length + 1) ^ (c + 1) :=
      Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (hlen_le a))
    have h2 : C_cfg * C_stk * (g (κ a) * ((ea a).length + 1) ^ c) ≤
        C_cfg * C_stk * g (κ a) * ((ea a).length + 1) ^ (c + 1) := by
      rw [mul_assoc (C_cfg * C_stk)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpow_le a))
    have h3 : C_cfg ≤ C_cfg * ((ea a).length + 1) ^ (c + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
    have h4 : (ea a).length + 2 ≤ 3 * ((ea a).length + 1) ^ (c + 1) := by
      have := hlen_le a; omega
    have hl_simp : l a + (ea a).length + 1 =
        C_cfg * (ea a).length + C_cfg * C_stk * (g (κ a) * ((ea a).length + 1) ^ c) +
          C_cfg + ((ea a).length + 2) := by dsimp only [l]; ring
    have hF1 : F₁ (κ a) * ((ea a).length + 1) ^ (c + 1) =
        C_cfg * ((ea a).length + 1) ^ (c + 1) +
          C_cfg * C_stk * g (κ a) * ((ea a).length + 1) ^ (c + 1) +
          C_cfg * ((ea a).length + 1) ^ (c + 1) + 3 * ((ea a).length + 1) ^ (c + 1) := by
      dsimp only [F₁]; ring
    omega
  let F : ℕ → ℕ := fun k ↦ c₀ * (g k + 1) * (F₁ k) ^ d₀
  have htime_le (a : α) : c₀ * (r a + 1) * (l a + (ea a).length + 1) ^ d₀ ≤
      F (κ a) * ((ea a).length + 1) ^ (c + 1 + (c + 1) * d₀) := by
    have hr1 : r a + 1 ≤ (g (κ a) + 1) * ((ea a).length + 1) ^ (c + 1) := by
      have h1 : g (κ a) * ((ea a).length + 1) ^ c ≤ g (κ a) * ((ea a).length + 1) ^ (c + 1) :=
        Nat.mul_le_mul_left _ (hpow_le a)
      have h2 := hlen_le a; have h3 := hr_le a
      have hmul : (g (κ a) + 1) * ((ea a).length + 1) ^ (c + 1) =
          g (κ a) * ((ea a).length + 1) ^ (c + 1) + ((ea a).length + 1) ^ (c + 1) := by ring
      omega
    have hlpow : (l a + (ea a).length + 1) ^ d₀ ≤
        (F₁ (κ a)) ^ d₀ * (((ea a).length + 1) ^ (c + 1)) ^ d₀ := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (hl_le a) d₀
    rw [Nat.pow_add, Nat.pow_mul]
    calc c₀ * (r a + 1) * (l a + (ea a).length + 1) ^ d₀
        ≤ c₀ * ((g (κ a) + 1) * ((ea a).length + 1) ^ (c + 1)) *
            ((F₁ (κ a)) ^ d₀ * (((ea a).length + 1) ^ (c + 1)) ^ d₀) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c₀ hr1) hlpow
      _ = F (κ a) * (((ea a).length + 1) ^ (c + 1) * (((ea a).length + 1) ^ (c + 1)) ^ d₀) := by
          dsimp only [F]; ring
  have hspace_le (a : α) : c₀ * (l a + (ea a).length + 1) ^ d₀ ≤
      F (κ a) * ((ea a).length + 1) ^ (c + 1 + (c + 1) * d₀) := by
    calc c₀ * (l a + (ea a).length + 1) ^ d₀
        = c₀ * 1 * (l a + (ea a).length + 1) ^ d₀ := by ring
      _ ≤ c₀ * (r a + 1) * (l a + (ea a).length + 1) ^ d₀ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c₀ (Nat.succ_le_succ (Nat.zero_le _)))
      _ ≤ F (κ a) * ((ea a).length + 1) ^ (c + 1 + (c + 1) * d₀) := htime_le a
  exact (hcomp'.mono htime_le hspace_le).computableInFPTTime

private theorem cslibComputableInFPTTime_of_paperlib {α β : Type}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {κ : α → ℕ} {f : α → β}
    (hf : ComputableInFPTTime ea κ eb f) :
    Cslib.Complexity.ComputableInFPTTime f ea eb κ := by
  rw [computableInFPTTime_iff, _root_.Computability.computableInFPTTime_iff] at hf
  rcases hf with ⟨g, c, _, ⟨M⟩⟩
  have hfin1 : Finite (M.tm.Γ M.tm.k₁) := Finite.of_equiv Bool M.outputAlphabet.symm
  let _ := restrictFinTM2_finite_Γ M.tm
  let M' : Turing.TM2ComputableAux Bool Bool :=
    { tm := restrictFinTM2 M.tm
      inputAlphabet := (restrictEquiv₀ M.tm).symm.trans M.inputAlphabet
      outputAlphabet := (restrictEquiv₁ M.tm).symm.trans M.outputAlphabet }
  refine cslibComputableInFPTTime_of_tm2_finite M' (g := g) (c := c) fun a ↦ ?_
  have h := tm2OutputsInTime_restrictFinTM2 M.tm
    ((ea a).map M.inputAlphabet.invFun) ((eb (f a)).map M.outputAlphabet.invFun)
    (g (κ a) * ((ea a).length + 1) ^ c) (M.outputsFun a)
  simpa [M', Equiv.invFun_as_coe, List.map_map, Function.comp_def] using h

/-- Upward transfer of $\mathrm{W}[1]$-hardness along `ParameterizedReduction`
(`main.tex` line 131: *"if $A$ is W[1]-hard and there exists a parameterized reduction to $B$,
then $B$ is also W[1]-hard"*). -/
theorem IsW1Hard.of_parameterizedReduction {α β : Type}
    {ea : α ↪ List Bool} {paramA : α → ℕ}
    {eb : β ↪ List Bool} {paramB : β → ℕ}
    {LA : Set α} {LB : Set β}
    (hA : IsW1Hard ea paramA LA)
    (hred : ParameterizedReduction ea paramA eb paramB LA LB) :
    IsW1Hard eb paramB LB := by
  rw [parameterizedReduction_iff, _root_.Computability.fptReducible_iff] at hred
  rcases hred with ⟨r, g, hr, _, hparam, hiff⟩
  exact hA.trans ⟨r, ⟨cslibComputableInFPTTime_of_paperlib hr, g, hparam⟩, hiff⟩

/-- Upward transfer of $\mathrm{W}[1]$-hardness along a polynomial-time reduction
(`Turing.MultiTapeTM.ComputableInPolyTime R ea eb`) with parameter bound
`paramB (R x) ≤ g (paramA x)` (`main.tex` line 131). -/
theorem IsW1Hard.of_polyTimeReduction {α β : Type}
    {ea : α ↪ List Bool} {paramA : α → ℕ}
    {eb : β ↪ List Bool} {paramB : β → ℕ}
    {LA : Set α} {LB : Set β}
    (hA : IsW1Hard ea paramA LA)
    (R : α → β)
    (hpoly : Turing.MultiTapeTM.ComputableInPolyTime R ea eb)
    {g : ℕ → ℕ} (hparam : ∀ x : α, paramB (R x) ≤ g (paramA x))
    (hiff : ∀ x : α, x ∈ LA ↔ R x ∈ LB) :
    IsW1Hard eb paramB LB :=
  hA.trans (Cslib.Complexity.FPTReducible.of_computableInPolyTime hpoly hparam hiff)

/-- Under the standard parameterized complexity hypothesis $\mathrm{W}[1] \ne \mathrm{FPT}$
(`¬ ∀ α enc κ, Cslib.Complexity.W 1 enc κ = Cslib.Complexity.FPT enc κ`), no
$\mathrm{W}[1]$-hard problem `(eb, paramB, LB)` is fixed-parameter tractable (`main.tex`
lines 54--55, 110--111, 123). -/
theorem IsW1Hard.not_fpt_of_w1_ne_fpt {β : Type}
    {eb : β ↪ List Bool} {paramB : β → ℕ} {LB : Set β}
    (hW1 : IsW1Hard eb paramB LB)
    (hHyp : ¬ (∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (κ : α → ℕ),
      Cslib.Complexity.W 1 enc κ = Cslib.Complexity.FPT enc κ)) :
    LB ∉ Cslib.Complexity.FPT eb paramB := by
  intro hFPT
  apply hHyp
  intro α enc κ
  refine Set.Subset.antisymm ?_ (Cslib.Complexity.FPT_subset_W 1)
  exact hW1.subset_FPT hFPT

/-- Under the hypothesis `Cslib.Complexity.IndependentSet ∉ Cslib.Complexity.FPT ...`, no
$\mathrm{W}[1]$-hard problem `(eb, paramB, LB)` is fixed-parameter tractable. -/
theorem IsW1Hard.not_fpt_of_not_fpt_independentSet {β : Type}
    {eb : β ↪ List Bool} {paramB : β → ℕ} {LB : Set β}
    (hW1 : IsW1Hard eb paramB LB)
    (hHyp : Cslib.Complexity.IndependentSet ∉
      Cslib.Complexity.FPT Cslib.Complexity.encIndependentSetInstance (·.m)) :
    LB ∉ Cslib.Complexity.FPT eb paramB :=
  fun hFPT ↦ hHyp (hW1.subset_FPT hFPT (Cslib.Complexity.IndependentSet_mem_W))

/-- Under the standard parameterized complexity hypothesis $\mathrm{W}[1] \ne \mathrm{FPT}$
(`¬ ∀ α enc κ, Cslib.Complexity.W 1 enc κ = Cslib.Complexity.FPT enc κ`), no
$\mathrm{W}[1]$-hard problem `(eb, paramB, LB)` is fixed-parameter tractable in `IsFPT`
(`main.tex` lines 54--55, 110--111, 123). -/
theorem IsW1Hard.not_isFPT {β : Type}
    {eb : β ↪ List Bool} {paramB : β → ℕ} {LB : Set β}
    (hW1 : IsW1Hard eb paramB LB)
    (hHyp : ¬ (∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (κ : α → ℕ),
      Cslib.Complexity.W 1 enc κ = Cslib.Complexity.FPT enc κ)) :
    ¬ IsFPT eb paramB LB := by
  intro hFPT
  rw [isFPT_iff, _root_.Computability.inFPT_iff] at hFPT
  rcases hFPT with ⟨d, hd, hcomp⟩
  exact hW1.not_fpt_of_w1_ne_fpt hHyp
    (Cslib.Complexity.mem_FPT_iff_computableInFPTTime.mpr
      ⟨d, cslibComputableInFPTTime_of_paperlib hcomp, hd⟩)

end Papers.arxiv_2608_17818
