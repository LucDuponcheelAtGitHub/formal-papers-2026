module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilin Guan, Shuqing Luo, Pingzhi Li,
   Tianlong Chen, Kaidi Xu, "B$^3$-PWL: GPU-Batched Branch-and-Bound for Piecewise-Linear
   Optimization with SOS2 Constraints", arXiv:2608.28988, https://arxiv.org/abs/2608.28988.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Sos2.Basic
public import PaperLib.Optimization.IntegerProgramming.Sos2.Repair
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Optimization with SOS2 Constraints and Branch-and-Bound Formulation

Formalization of the SOS2 piecewise-linear (PWL) optimization problem formulation and
branch-and-bound (B&B) node subproblem and LP-relaxation theory from Guan, Luo, Li, Chen, and Xu,
*$\mathrm{B}^3$-PWL: GPU-Batched Branch-and-Bound for Piecewise-Linear Optimization with SOS2
Constraints* (`arXiv:2608.28988`):

1. **SOS2 PWL problem formulation**: `PwlProblem`, `PwlSolution`, `PwlProblem.objective`,
   `PwlProblem.nodeVal`, `PwlProblem.IsLinearBoxFeasible`, `PwlProblem.IsConvexLinkFeasible`,
   `PwlProblem.IsSos2Feasible`, and exact breakpoint-graph equivalences
   `isSos2Feasible_iff_isOnPwlGraph`, `PwlProblem.isSos2Feasible_iff_isOnPwlGraph`.
2. **Branch-and-bound node subproblems, LP relaxations, fathoming, and branching**: `BabNode`,
   `BabNode.root`, `BabNode.IsIntervalFeasible`, `BabNode.IsSubproblemFeasible`,
   `BabNode.IsLpRelaxFeasible`, `BabNode.isSubproblemFeasible_root_iff`,
   `BabNode.isLpRelaxFeasible_of_isSubproblemFeasible`,
   `BabNode.isSos2Feasible_of_isSubproblemFeasible`,
   `BabNode.isLpRelaxFeasible_root_of_isLpRelaxFeasible`,
   `BabNode.lpRelax_sInf_le_subproblem_sInf`, `BabNode.rootLpRelax_sInf_le_nodeLpRelax_sInf`,
   fathoming rules (`BabNode.not_isSubproblemFeasible_of_not_isLpRelaxFeasible`,
   `BabNode.fathom_by_bound_of_lpRelax`,
   `BabNode.subproblem_optimal_and_global_feasible_of_lp_sos2`), and Beale–Tomlin branching
   (`BabNode.branchLeft`, `BabNode.branchRight`, `BabNode.isSubproblemFeasible_branch_iff`,
   `BabNode.branch_width_lt`, `BabNode.isSubproblemFeasible_of_leaf_lp`).
3. **Intended-domain non-vacuity and relaxation-gap closure witness**: `witnessTentProblem`,
   `witnessTentProblem_sos2_nonempty`, `witnessTentProblem_sos2_unique_obj`,
   `witnessTentProblem_root_lp_witness`, `witnessTentProblem_root_lp_gap`, and
   `witnessTentProblem_branch_gap_closure`.

## Source correspondence

Anchored to `sections/preliminaries.tex`:
- Section 3
- Section 3.1
- Section 3.2

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2608_28988

/-! ### 1. PWL Problem Formulation with SOS2 Constraints -/

section PwlFormulation

/-- Piecewise-linear optimization problem in `n` variables, where the first `J ≤ n` components are
linked to continuous piecewise-linear functions over strictly increasing breakpoints, subject to
`m` linear inequality constraints and variable box bounds. -/
@[ext]
structure PwlProblem (n J m : ℕ) where
  /-- Bound `J ≤ n` ensuring the first `J` coordinates are PWL-linked. -/
  hJn : J ≤ n
  /-- Linear objective cost vector `c ∈ ℝ^n`. -/
  c : Fin n → ℝ
  /-- Linear objective cost vector `e ∈ ℝ^J` for PWL output variables `z`. -/
  e : Fin J → ℝ
  /-- Linear constraint matrix `A ∈ ℝ^(m × n)` multiplying `x`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Linear constraint matrix `G ∈ ℝ^(m × J)` multiplying `z`. -/
  G : Matrix (Fin m) (Fin J) ℝ
  /-- Linear inequality right-hand side vector `b ∈ ℝ^m`. -/
  b : Fin m → ℝ
  /-- Variable lower bounds `ℓ ∈ ℝ^n`. -/
  lx : Fin n → ℝ
  /-- Variable upper bounds `u ∈ ℝ^n`. -/
  ux : Fin n → ℝ
  /-- Number of linear pieces `T_j ≥ 1` for each PWL component `j`. -/
  segCount : Fin J → ℕ
  /-- Ordered breakpoints `d_{j,0} < ... < d_{j, T_j}` for each PWL component `j`. -/
  breakpoints : ∀ j : Fin J, Fin (segCount j + 1) → ℝ
  /-- Piecewise-linear target function `f_j : ℝ → ℝ` evaluated at breakpoints. -/
  funcVal : Fin J → ℝ → ℝ
  /-- Positivity of segment count `1 ≤ segCount j` for each PWL component `j`. -/
  hSeg : ∀ j : Fin J, 1 ≤ segCount j
  /-- Strict monotonicity of the breakpoints `breakpoints j` for each `j`. -/
  hMono : ∀ j : Fin J, StrictMono (breakpoints j)
  /-- Nonemptiness of the variable box `lx i ≤ ux i` for every `i`. -/
  hBox : ∀ i : Fin n, lx i ≤ ux i
  /-- Left breakpoint bound `breakpoints j 0 ≤ lx j`, ensuring the variable box lies inside the
  PWL breakpoint span `[breakpoints j 0, breakpoints j (segCount j)]`. -/
  hEndLeft : ∀ j : Fin J, breakpoints j 0 ≤ lx (Fin.castLE hJn j)
  /-- Right breakpoint bound `ux j ≤ breakpoints j (segCount j)`, ensuring the variable box lies
  inside the PWL breakpoint span `[breakpoints j 0, breakpoints j (segCount j)]`. -/
  hEndRight : ∀ j : Fin J,
    ux (Fin.castLE hJn j) ≤ breakpoints j ⟨segCount j, Nat.lt_succ_self _⟩

/-- Primal variable triple `(x, z, λ)` for a piecewise-linear optimization problem `P`. -/
@[ext]
structure PwlSolution {n J m : ℕ} (P : PwlProblem n J m) where
  /-- Primary decision vector `x ∈ ℝ^n`. -/
  x : Fin n → ℝ
  /-- Piecewise-linear output vector `z ∈ ℝ^J`. -/
  z : Fin J → ℝ
  /-- Convex-combination breakpoint weights `λ_{j,i}` for each PWL component `j`. -/
  lam : ∀ j : Fin J, Fin (P.segCount j + 1) → ℝ

/-- Objective value $c^\top x + e^\top z$ of `P` at `sol`. -/
@[expose] def PwlProblem.objective {n J m : ℕ} (P : PwlProblem n J m) (sol : PwlSolution P) : ℝ :=
  dotProduct P.c sol.x + dotProduct P.e sol.z

/-- Definitional equality for `PwlProblem.objective`. -/
lemma PwlProblem.objective_def {n J m : ℕ} (P : PwlProblem n J m) (sol : PwlSolution P) :
    P.objective sol = dotProduct P.c sol.x + dotProduct P.e sol.z :=
  rfl

/-- Unfolding equality for `PwlProblem.objective`. -/
@[simp, grind =]
lemma PwlProblem.objective_apply {n J m : ℕ} (P : PwlProblem n J m) (sol : PwlSolution P) :
    P.objective sol = dotProduct P.c sol.x + dotProduct P.e sol.z :=
  rfl

/-- Nodal function value $f_j(d_{j,i})$ at breakpoint `i` of PWL component `j`. -/
@[expose] def PwlProblem.nodeVal {n J m : ℕ} (P : PwlProblem n J m) (j : Fin J)
    (i : Fin (P.segCount j + 1)) : ℝ :=
  P.funcVal j (P.breakpoints j i)

/-- Definitional equality for `PwlProblem.nodeVal`. -/
lemma PwlProblem.nodeVal_def {n J m : ℕ} (P : PwlProblem n J m) (j : Fin J)
    (i : Fin (P.segCount j + 1)) :
    P.nodeVal j i = P.funcVal j (P.breakpoints j i) :=
  rfl

/-- Unfolding equality for `PwlProblem.nodeVal`. -/
@[simp, grind =]
lemma PwlProblem.nodeVal_apply {n J m : ℕ} (P : PwlProblem n J m) (j : Fin J)
    (i : Fin (P.segCount j + 1)) :
    P.nodeVal j i = P.funcVal j (P.breakpoints j i) :=
  rfl

/-- Linear inequality and variable box constraints $Ax + Gz \le b$ and $\ell \le x \le u$. -/
@[expose] def PwlProblem.IsLinearBoxFeasible {n J m : ℕ} (P : PwlProblem n J m)
    (sol : PwlSolution P) : Prop :=
  (∀ r : Fin m, (P.A *ᵥ sol.x) r + (P.G *ᵥ sol.z) r ≤ P.b r) ∧
    (∀ i : Fin n, P.lx i ≤ sol.x i ∧ sol.x i ≤ P.ux i)

/-- Definitional equality for `PwlProblem.IsLinearBoxFeasible`. -/
lemma PwlProblem.isLinearBoxFeasible_def {n J m : ℕ} (P : PwlProblem n J m)
    (sol : PwlSolution P) :
    P.IsLinearBoxFeasible sol =
      ((∀ r : Fin m, (P.A *ᵥ sol.x) r + (P.G *ᵥ sol.z) r ≤ P.b r) ∧
        (∀ i : Fin n, P.lx i ≤ sol.x i ∧ sol.x i ≤ P.ux i)) :=
  rfl

/-- Unfolding equivalence for `PwlProblem.IsLinearBoxFeasible`. -/
@[grind =]
lemma PwlProblem.isLinearBoxFeasible_iff {n J m : ℕ} (P : PwlProblem n J m)
    (sol : PwlSolution P) :
    P.IsLinearBoxFeasible sol ↔
      (∀ r : Fin m, (P.A *ᵥ sol.x) r + (P.G *ᵥ sol.z) r ≤ P.b r) ∧
        (∀ i : Fin n, P.lx i ≤ sol.x i ∧ sol.x i ≤ P.ux i) :=
  by rfl

/-- Nonnegativity, partition of unity, and breakpoint convex-combination linking constraints for
every PWL component `j`. -/
@[expose] def PwlProblem.IsConvexLinkFeasible {n J m : ℕ} (P : PwlProblem n J m)
    (sol : PwlSolution P) : Prop :=
  ∀ j : Fin J,
    (∀ i, 0 ≤ sol.lam j i) ∧
    (∑ i, sol.lam j i = 1) ∧
    Optimization.pwlEval (P.breakpoints j) (P.nodeVal j) (sol.lam j) =
      (sol.x (Fin.castLE P.hJn j), sol.z j)

/-- Definitional equality for `PwlProblem.IsConvexLinkFeasible`. -/
lemma PwlProblem.isConvexLinkFeasible_def {n J m : ℕ} (P : PwlProblem n J m)
    (sol : PwlSolution P) :
    P.IsConvexLinkFeasible sol =
      (∀ j : Fin J,
        (∀ i, 0 ≤ sol.lam j i) ∧
        (∑ i, sol.lam j i = 1) ∧
        Optimization.pwlEval (P.breakpoints j) (P.nodeVal j) (sol.lam j) =
          (sol.x (Fin.castLE P.hJn j), sol.z j)) :=
  rfl

/-- Unfolding equivalence for `PwlProblem.IsConvexLinkFeasible`. -/
@[grind =]
lemma PwlProblem.isConvexLinkFeasible_iff {n J m : ℕ} (P : PwlProblem n J m)
    (sol : PwlSolution P) :
    P.IsConvexLinkFeasible sol ↔
      ∀ j : Fin J,
        (∀ i, 0 ≤ sol.lam j i) ∧
        (∑ i, sol.lam j i = 1) ∧
        Optimization.pwlEval (P.breakpoints j) (P.nodeVal j) (sol.lam j) =
          (sol.x (Fin.castLE P.hJn j), sol.z j) :=
  by rfl

/-- Global SOS2-constrained piecewise-linear feasibility of `sol` for `P`. -/
@[expose] def PwlProblem.IsSos2Feasible {n J m : ℕ} (P : PwlProblem n J m)
    (sol : PwlSolution P) : Prop :=
  P.IsLinearBoxFeasible sol ∧ P.IsConvexLinkFeasible sol ∧
    ∀ j : Fin J, Optimization.IsSos2 (sol.lam j)

/-- Definitional equality for `PwlProblem.IsSos2Feasible`. -/
lemma PwlProblem.isSos2Feasible_def {n J m : ℕ} (P : PwlProblem n J m) (sol : PwlSolution P) :
    P.IsSos2Feasible sol =
      (P.IsLinearBoxFeasible sol ∧ P.IsConvexLinkFeasible sol ∧
        ∀ j : Fin J, Optimization.IsSos2 (sol.lam j)) :=
  rfl

/-- Unfolding equivalence for `PwlProblem.IsSos2Feasible`. -/
@[grind =]
lemma PwlProblem.isSos2Feasible_iff {n J m : ℕ} (P : PwlProblem n J m) (sol : PwlSolution P) :
    P.IsSos2Feasible sol ↔
      P.IsLinearBoxFeasible sol ∧ P.IsConvexLinkFeasible sol ∧
        ∀ j : Fin J, Optimization.IsSos2 (sol.lam j) :=
  by rfl

/-- Exact equivalence between existential SOS2 convex-combination feasibility and membership of
each `(x_j, z_j)` in the planar piecewise-linear breakpoint graph of `f_j`. -/
theorem isSos2Feasible_iff_isOnPwlGraph {n J m : ℕ} (P : PwlProblem n J m)
    (x : Fin n → ℝ) (z : Fin J → ℝ) :
    (∃ lam, P.IsSos2Feasible ⟨x, z, lam⟩) ↔
      (∀ r, (P.A *ᵥ x) r + (P.G *ᵥ z) r ≤ P.b r) ∧
      (∀ i, P.lx i ≤ x i ∧ x i ≤ P.ux i) ∧
      ∀ j : Fin J,
        Optimization.IsOnPwlGraph (P.breakpoints j) (P.nodeVal j)
          (x (Fin.castLE P.hJn j), z j) := by
  have hskolem :
      (∃ lam : ∀ j : Fin J, Fin (P.segCount j + 1) → ℝ,
        ∀ j : Fin J,
          (∀ i, 0 ≤ lam j i) ∧ (∑ i, lam j i = 1) ∧ Optimization.IsSos2 (lam j) ∧
          Optimization.pwlEval (P.breakpoints j) (P.nodeVal j) (lam j) =
            (x (Fin.castLE P.hJn j), z j)) ↔
      ∀ j : Fin J,
        Optimization.IsOnPwlGraph (P.breakpoints j) (P.nodeVal j)
          (x (Fin.castLE P.hJn j), z j) := by
    constructor
    · rintro ⟨lam, hlam⟩ j
      exact (Optimization.exists_isSos2_pwlEval_iff_isOnPwlGraph
        (P.breakpoints j) (P.nodeVal j) (x (Fin.castLE P.hJn j), z j)).mp ⟨lam j, hlam j⟩
    · intro hgraph
      exact Classical.axiomOfChoice fun j ↦
        (Optimization.exists_isSos2_pwlEval_iff_isOnPwlGraph
          (P.breakpoints j) (P.nodeVal j) (x (Fin.castLE P.hJn j), z j)).mpr (hgraph j)
  constructor
  · rintro ⟨lam, hlin, hconv, hsos⟩
    refine ⟨hlin.1, hlin.2, hskolem.mp ⟨lam, fun j ↦ ?_⟩⟩
    exact ⟨(hconv j).1, (hconv j).2.1, hsos j, (hconv j).2.2⟩
  · rintro ⟨hA, hbox, hgraph⟩
    obtain ⟨lam, hlam⟩ := hskolem.mpr hgraph
    exact ⟨lam, ⟨hA, hbox⟩, fun j ↦ ⟨(hlam j).1, (hlam j).2.1, (hlam j).2.2.2⟩,
      fun j ↦ (hlam j).2.2.1⟩

/-- Dot-notation form of `isSos2Feasible_iff_isOnPwlGraph`. -/
theorem PwlProblem.isSos2Feasible_iff_isOnPwlGraph {n J m : ℕ} (P : PwlProblem n J m)
    (x : Fin n → ℝ) (z : Fin J → ℝ) :
    (∃ lam, P.IsSos2Feasible ⟨x, z, lam⟩) ↔
      (∀ r, (P.A *ᵥ x) r + (P.G *ᵥ z) r ≤ P.b r) ∧
      (∀ i, P.lx i ≤ x i ∧ x i ≤ P.ux i) ∧
      ∀ j : Fin J,
        Optimization.IsOnPwlGraph (P.breakpoints j) (P.nodeVal j)
          (x (Fin.castLE P.hJn j), z j) :=
  Papers.arxiv_2608_28988.isSos2Feasible_iff_isOnPwlGraph P x z

end PwlFormulation

/-! ### 2. Branch-and-Bound Node Subproblems and LP Relaxations -/

section BranchAndBound

/-- Branch-and-bound search tree node for `P`, specifying admissible breakpoint index intervals
`[lower j, upper j] ⊆ [0, P.segCount j]` for each PWL component `j`. -/
@[ext]
structure BabNode {n J m : ℕ} (P : PwlProblem n J m) where
  /-- Lower admissible breakpoint index `L_j` for each PWL component `j`. -/
  lower : Fin J → ℕ
  /-- Upper admissible breakpoint index `U_j` for each PWL component `j`. -/
  upper : Fin J → ℕ
  /-- Interval nonemptiness `lower j ≤ upper j` for every PWL component `j`. -/
  lower_le_upper : ∀ j : Fin J, lower j ≤ upper j
  /-- Upper index bound `upper j ≤ P.segCount j` for every PWL component `j`. -/
  upper_le_segCount : ∀ j : Fin J, upper j ≤ P.segCount j

/-- Root branch-and-bound node admitting all breakpoints `[0, P.segCount j]` for every `j`. -/
@[expose] def BabNode.root {n J m : ℕ} (P : PwlProblem n J m) : BabNode P where
  lower := 0
  upper := P.segCount
  lower_le_upper := fun j ↦ Nat.zero_le (P.segCount j)
  upper_le_segCount := fun _ ↦ le_rfl

/-- Lower breakpoint bound at `BabNode.root P`. -/
@[simp, grind =]
lemma BabNode.root_lower {n J m : ℕ} (P : PwlProblem n J m) (j : Fin J) :
    (BabNode.root P).lower j = 0 :=
  rfl

/-- Upper breakpoint bound at `BabNode.root P`. -/
@[simp, grind =]
lemma BabNode.root_upper {n J m : ℕ} (P : PwlProblem n J m) (j : Fin J) :
    (BabNode.root P).upper j = P.segCount j :=
  rfl

/-- Node interval support restriction requiring `sol.lam j i = 0` outside
`[node.lower j, node.upper j]` for every PWL component `j`. -/
@[expose] def BabNode.IsIntervalFeasible {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (sol : PwlSolution P) : Prop :=
  ∀ j : Fin J, Optimization.IsSupportedInInterval (node.lower j) (node.upper j) (sol.lam j)

/-- Definitional equality for `BabNode.IsIntervalFeasible`. -/
lemma BabNode.isIntervalFeasible_def {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (sol : PwlSolution P) :
    node.IsIntervalFeasible sol =
      (∀ j : Fin J, Optimization.IsSupportedInInterval (node.lower j) (node.upper j) (sol.lam j)) :=
  rfl

/-- Unfolding equivalence for `BabNode.IsIntervalFeasible`. -/
@[grind =]
lemma BabNode.isIntervalFeasible_iff {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (sol : PwlSolution P) :
    node.IsIntervalFeasible sol ↔
      ∀ j : Fin J,
        Optimization.IsSupportedInInterval (node.lower j) (node.upper j) (sol.lam j) :=
  by rfl

/-- Node subproblem feasibility combining global SOS2 feasibility with node interval support. -/
@[expose] def BabNode.IsSubproblemFeasible {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (sol : PwlSolution P) : Prop :=
  P.IsSos2Feasible sol ∧ node.IsIntervalFeasible sol

/-- Definitional equality for `BabNode.IsSubproblemFeasible`. -/
lemma BabNode.isSubproblemFeasible_def {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (sol : PwlSolution P) :
    node.IsSubproblemFeasible sol = (P.IsSos2Feasible sol ∧ node.IsIntervalFeasible sol) :=
  rfl

/-- Unfolding equivalence for `BabNode.IsSubproblemFeasible`. -/
@[grind =]
lemma BabNode.isSubproblemFeasible_iff {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (sol : PwlSolution P) :
    node.IsSubproblemFeasible sol ↔ P.IsSos2Feasible sol ∧ node.IsIntervalFeasible sol :=
  by rfl

/-- Node LP-relaxation feasibility obtained by dropping the SOS2 constraints while retaining the
linear, box, convex-linking, and node interval restrictions. -/
@[expose] def BabNode.IsLpRelaxFeasible {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (sol : PwlSolution P) : Prop :=
  P.IsLinearBoxFeasible sol ∧ P.IsConvexLinkFeasible sol ∧ node.IsIntervalFeasible sol

/-- Definitional equality for `BabNode.IsLpRelaxFeasible`. -/
lemma BabNode.isLpRelaxFeasible_def {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (sol : PwlSolution P) :
    node.IsLpRelaxFeasible sol =
      (P.IsLinearBoxFeasible sol ∧ P.IsConvexLinkFeasible sol ∧ node.IsIntervalFeasible sol) :=
  rfl

/-- Unfolding equivalence for `BabNode.IsLpRelaxFeasible`. -/
@[grind =]
lemma BabNode.isLpRelaxFeasible_iff {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (sol : PwlSolution P) :
    node.IsLpRelaxFeasible sol ↔
      P.IsLinearBoxFeasible sol ∧ P.IsConvexLinkFeasible sol ∧ node.IsIntervalFeasible sol :=
  by rfl

/-- Root node subproblem feasibility coincides with global SOS2 feasibility. -/
theorem BabNode.isSubproblemFeasible_root_iff {n J m : ℕ} (P : PwlProblem n J m)
    (sol : PwlSolution P) :
    (BabNode.root P).IsSubproblemFeasible sol ↔ P.IsSos2Feasible sol := by
  rw [BabNode.isSubproblemFeasible_iff, BabNode.isIntervalFeasible_iff]
  exact and_iff_left fun j ↦ Optimization.isSupportedInInterval_zero_self (sol.lam j)

/-- Every subproblem-feasible solution at `node` is feasible for the node LP relaxation. -/
theorem BabNode.isLpRelaxFeasible_of_isSubproblemFeasible {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) {sol : PwlSolution P} (h : node.IsSubproblemFeasible sol) :
    node.IsLpRelaxFeasible sol :=
  ⟨h.1.1, h.1.2.1, h.2⟩

/-- Every subproblem-feasible solution at `node` is globally SOS2-feasible for `P`. -/
theorem BabNode.isSos2Feasible_of_isSubproblemFeasible {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) {sol : PwlSolution P} (h : node.IsSubproblemFeasible sol) :
    P.IsSos2Feasible sol :=
  ((BabNode.isSubproblemFeasible_iff node sol).mp h).1

/-- Every LP-relaxation feasible solution at `node` is feasible for the root LP relaxation. -/
theorem BabNode.isLpRelaxFeasible_root_of_isLpRelaxFeasible {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) {sol : PwlSolution P} (h : node.IsLpRelaxFeasible sol) :
    (BabNode.root P).IsLpRelaxFeasible sol :=
  ⟨h.1, h.2.1, fun j ↦ Optimization.isSupportedInInterval_zero_self (sol.lam j)⟩

/-- Node LP-relaxation optimal value is a lower bound on the node SOS2 subproblem optimal value. -/
theorem BabNode.lpRelax_sInf_le_subproblem_sInf {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (hne : ∃ sol, node.IsSubproblemFeasible sol)
    (hbdd : BddBelow (P.objective '' {sol | node.IsLpRelaxFeasible sol})) :
    sInf (P.objective '' {sol | node.IsLpRelaxFeasible sol}) ≤
      sInf (P.objective '' {sol | node.IsSubproblemFeasible sol}) := by
  obtain ⟨sol₀, hsol₀⟩ := hne
  refine le_csInf ⟨P.objective sol₀, sol₀, hsol₀, rfl⟩ ?_
  rintro y ⟨sol, hsol, rfl⟩
  exact csInf_le hbdd ⟨sol, node.isLpRelaxFeasible_of_isSubproblemFeasible hsol, rfl⟩

/-- Root LP-relaxation optimal value is a lower bound on every node's LP-relaxation optimal
value. -/
theorem BabNode.rootLpRelax_sInf_le_nodeLpRelax_sInf {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (hne : ∃ sol, node.IsLpRelaxFeasible sol)
    (hbdd : BddBelow (P.objective '' {sol | (BabNode.root P).IsLpRelaxFeasible sol})) :
    sInf (P.objective '' {sol | (BabNode.root P).IsLpRelaxFeasible sol}) ≤
      sInf (P.objective '' {sol | node.IsLpRelaxFeasible sol}) := by
  obtain ⟨sol₀, hsol₀⟩ := hne
  refine le_csInf ⟨P.objective sol₀, sol₀, hsol₀, rfl⟩ ?_
  rintro y ⟨sol, hsol, rfl⟩
  exact csInf_le hbdd ⟨sol, node.isLpRelaxFeasible_root_of_isLpRelaxFeasible hsol, rfl⟩

/-- Fathoming by infeasibility: if a solution is infeasible for the node LP relaxation, it is
infeasible for the node SOS2 subproblem. -/
theorem BabNode.not_isSubproblemFeasible_of_not_isLpRelaxFeasible {n J m : ℕ}
    {P : PwlProblem n J m} (node : BabNode P) {sol : PwlSolution P}
    (h : ¬ node.IsLpRelaxFeasible sol) :
    ¬ node.IsSubproblemFeasible sol :=
  fun hsub ↦ h (node.isLpRelaxFeasible_of_isSubproblemFeasible hsub)

/-- Fathoming by bound: any lower bound `upperBound` on the node LP relaxation objective is also a
lower bound on every node subproblem-feasible solution. -/
theorem BabNode.fathom_by_bound_of_lpRelax {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (upperBound : ℝ)
    (hlp : ∀ sol, node.IsLpRelaxFeasible sol → upperBound ≤ P.objective sol) :
    ∀ sol, node.IsSubproblemFeasible sol → upperBound ≤ P.objective sol :=
  fun sol hsub ↦ hlp sol (node.isLpRelaxFeasible_of_isSubproblemFeasible hsub)

/-- Fathoming by integrality (SOS2 satisfaction): if an optimal solution `solStar` to the node LP
relaxation satisfies `Optimization.IsSos2` for every PWL component, then `solStar` is globally
SOS2-feasible and optimal for the node subproblem. -/
theorem BabNode.subproblem_optimal_and_global_feasible_of_lp_sos2 {n J m : ℕ}
    {P : PwlProblem n J m} (node : BabNode P) (solStar : PwlSolution P)
    (hlp : node.IsLpRelaxFeasible solStar)
    (hopt : ∀ sol, node.IsLpRelaxFeasible sol → P.objective solStar ≤ P.objective sol)
    (hsos : ∀ j, Optimization.IsSos2 (solStar.lam j)) :
    P.IsSos2Feasible solStar ∧ node.IsSubproblemFeasible solStar ∧
      ∀ sol, node.IsSubproblemFeasible sol → P.objective solStar ≤ P.objective sol :=
  ⟨⟨hlp.1, hlp.2.1, hsos⟩, ⟨⟨hlp.1, hlp.2.1, hsos⟩, hlp.2.2⟩,
    fun sol hsub ↦ hopt sol (node.isLpRelaxFeasible_of_isSubproblemFeasible hsub)⟩

/-- Left child branch obtained by restricting component `j₀` to `[node.lower j₀, mid]` and
keeping all other component intervals unchanged. -/
@[expose] def BabNode.branchLeft {n J m : ℕ} {P : PwlProblem n J m} (node : BabNode P)
    (j₀ : Fin J) (mid : ℕ) (hlo : node.lower j₀ ≤ mid) (hhi : mid ≤ node.upper j₀) :
    BabNode P where
  lower := node.lower
  upper := fun j ↦ if j = j₀ then mid else node.upper j
  lower_le_upper j := by
    split_ifs with h
    · subst h; exact hlo
    · exact node.lower_le_upper j
  upper_le_segCount j := by
    split_ifs with h
    · subst h; exact hhi.trans (node.upper_le_segCount j)
    · exact node.upper_le_segCount j

/-- Right child branch obtained by restricting component `j₀` to `[mid, node.upper j₀]` and
keeping all other component intervals unchanged. -/
@[expose] def BabNode.branchRight {n J m : ℕ} {P : PwlProblem n J m} (node : BabNode P)
    (j₀ : Fin J) (mid : ℕ) (hhi : mid ≤ node.upper j₀) :
    BabNode P where
  lower := fun j ↦ if j = j₀ then mid else node.lower j
  upper := node.upper
  lower_le_upper j := by
    split_ifs with h
    · subst h; exact hhi
    · exact node.lower_le_upper j
  upper_le_segCount := node.upper_le_segCount

/-- Lower breakpoint bound of `BabNode.branchLeft`. -/
@[simp, grind =]
lemma BabNode.branchLeft_lower {n J m : ℕ} {P : PwlProblem n J m} (node : BabNode P)
    (j₀ : Fin J) (mid : ℕ) (hlo : node.lower j₀ ≤ mid) (hhi : mid ≤ node.upper j₀)
    (j : Fin J) :
    (node.branchLeft j₀ mid hlo hhi).lower j = node.lower j :=
  rfl

/-- Upper breakpoint bound of `BabNode.branchLeft`. -/
@[simp, grind =]
lemma BabNode.branchLeft_upper {n J m : ℕ} {P : PwlProblem n J m} (node : BabNode P)
    (j₀ : Fin J) (mid : ℕ) (hlo : node.lower j₀ ≤ mid) (hhi : mid ≤ node.upper j₀)
    (j : Fin J) :
    (node.branchLeft j₀ mid hlo hhi).upper j = if j = j₀ then mid else node.upper j :=
  rfl

/-- Lower breakpoint bound of `BabNode.branchRight`. -/
@[simp, grind =]
lemma BabNode.branchRight_lower {n J m : ℕ} {P : PwlProblem n J m} (node : BabNode P)
    (j₀ : Fin J) (mid : ℕ) (hhi : mid ≤ node.upper j₀) (j : Fin J) :
    (node.branchRight j₀ mid hhi).lower j = if j = j₀ then mid else node.lower j :=
  rfl

/-- Upper breakpoint bound of `BabNode.branchRight`. -/
@[simp, grind =]
lemma BabNode.branchRight_upper {n J m : ℕ} {P : PwlProblem n J m} (node : BabNode P)
    (j₀ : Fin J) (mid : ℕ) (hhi : mid ≤ node.upper j₀) (j : Fin J) :
    (node.branchRight j₀ mid hhi).upper j = node.upper j :=
  rfl

/-- Exact Beale–Tomlin branching partition: a solution is subproblem-feasible at `node` if and only
if it is subproblem-feasible at the left child `[lower j₀, mid]` or the right child
`[mid, upper j₀]`. -/
theorem BabNode.isSubproblemFeasible_branch_iff {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (j₀ : Fin J) (mid : ℕ)
    (hlo : node.lower j₀ ≤ mid) (hhi : mid ≤ node.upper j₀)
    (sol : PwlSolution P) :
    node.IsSubproblemFeasible sol ↔
      (node.branchLeft j₀ mid hlo hhi).IsSubproblemFeasible sol ∨
        (node.branchRight j₀ mid hhi).IsSubproblemFeasible sol := by
  constructor
  · rintro ⟨hsos, hsupp⟩
    have hsplit := (Optimization.isSos2_and_interval_split_iff hlo hhi (hsos.2.1 j₀).1).mp
      ⟨hsos.2.2 j₀, hsupp j₀⟩
    rcases hsplit with ⟨_, hL⟩ | ⟨_, hR⟩
    · refine Or.inl ⟨hsos, fun j ↦ ?_⟩
      by_cases hj : j = j₀
      · subst hj; simpa using hL
      · simpa [hj] using hsupp j
    · refine Or.inr ⟨hsos, fun j ↦ ?_⟩
      by_cases hj : j = j₀
      · subst hj; simpa using hR
      · simpa [hj] using hsupp j
  · rintro (⟨hsos, hsuppL⟩ | ⟨hsos, hsuppR⟩)
    · refine ⟨hsos, fun j ↦ ?_⟩
      by_cases hj : j = j₀
      · subst hj
        have hL : Optimization.IsSupportedInInterval (node.lower j) mid (sol.lam j) := by
          simpa using hsuppL j
        exact Optimization.isSupportedInInterval_mono le_rfl hhi hL
      · simpa [hj] using hsuppL j
    · refine ⟨hsos, fun j ↦ ?_⟩
      by_cases hj : j = j₀
      · subst hj
        have hR : Optimization.IsSupportedInInterval mid (node.upper j) (sol.lam j) := by
          simpa using hsuppR j
        exact Optimization.isSupportedInInterval_mono hlo le_rfl hR
      · simpa [hj] using hsuppR j

/-- Strict interval-width decrease along both branches when `node.lower j₀ < mid` and
`mid < node.upper j₀`. -/
theorem BabNode.branch_width_lt {n J m : ℕ} {P : PwlProblem n J m} (node : BabNode P)
    (j₀ : Fin J) (mid : ℕ) (hlo : node.lower j₀ < mid) (hhi : mid < node.upper j₀) :
    mid - node.lower j₀ < node.upper j₀ - node.lower j₀ ∧
      node.upper j₀ - mid < node.upper j₀ - node.lower j₀ := by
  have hlu := node.lower_le_upper j₀
  omega

/-- Leaf nodes (where every active interval has width at most one,
`node.upper j ≤ node.lower j + 1`) automatically enforce SOS2 on every LP-relaxation feasible
solution. -/
theorem BabNode.isSubproblemFeasible_of_leaf_lp {n J m : ℕ} {P : PwlProblem n J m}
    (node : BabNode P) (hleaf : ∀ j, node.upper j ≤ node.lower j + 1)
    {sol : PwlSolution P} (hlp : node.IsLpRelaxFeasible sol) :
    node.IsSubproblemFeasible sol :=
  ⟨⟨hlp.1, hlp.2.1, fun j ↦
    Optimization.isSos2_of_isSupportedInInterval_sub_le_one (hlp.2.2 j) (hleaf j)⟩, hlp.2.2⟩

end BranchAndBound

/-! ### 3. Concrete Intended-Domain Non-Vacuity and Gap Closure Witness -/

section Witnesses

/-- Concrete intended-domain PWL optimization problem (`n = 1, J = 1, m = 2`) minimizing $z_0$
subject to $x_0 = 1$, $x_0 \in [0, 2]$, and $z_0 = f_0(x_0)$ for the nonconvex tent function
$f_0(x) = 1 - |x - 1|$ over breakpoints $[0, 1, 2]$. -/
@[expose]
def witnessTentProblem : PwlProblem 1 1 2 where
  hJn := le_rfl
  c := ![0]
  e := ![1]
  A := ![![1], ![-1]]
  G := 0
  b := ![1, -1]
  lx := ![0]
  ux := ![2]
  segCount := fun _ ↦ 2
  breakpoints := fun _ ↦ ![0, 1, 2]
  funcVal := fun _ x ↦ 1 - |x - 1|
  hSeg := fun _ ↦ by decide
  hMono := fun _ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  hBox := fun i ↦ by fin_cases i; norm_num
  hEndLeft := fun j ↦ by fin_cases j; exact le_rfl
  hEndRight := fun j ↦ by fin_cases j; exact le_rfl

private lemma witnessTentProblem_c : witnessTentProblem.c = ![0] := rfl
private lemma witnessTentProblem_e : witnessTentProblem.e = ![1] := rfl
private lemma witnessTentProblem_A : witnessTentProblem.A = ![![1], ![-1]] := rfl
private lemma witnessTentProblem_G : witnessTentProblem.G = 0 := rfl
private lemma witnessTentProblem_b : witnessTentProblem.b = ![1, -1] := rfl
private lemma witnessTentProblem_lx : witnessTentProblem.lx = ![0] := rfl
private lemma witnessTentProblem_ux : witnessTentProblem.ux = ![2] := rfl
private lemma witnessTentProblem_breakpoints :
    witnessTentProblem.breakpoints = fun _ ↦ ![0, 1, 2] := rfl

private lemma witnessTentProblem_nodeVal (i : Fin 3) :
    witnessTentProblem.nodeVal 0 i = (![0, 1, 0] : Fin 3 → ℝ) i := by
  fin_cases i <;> simp [PwlProblem.nodeVal_apply, witnessTentProblem]; norm_num

private lemma witnessTentProblem_objective_eq (sol : PwlSolution witnessTentProblem) :
    witnessTentProblem.objective sol = sol.z 0 := by
  rw [PwlProblem.objective_apply, dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
    witnessTentProblem_c, witnessTentProblem_e]
  simp

private def witnessSos2Sol : PwlSolution witnessTentProblem where
  x := ![1]
  z := ![1]
  lam := fun _ i ↦ if (i : ℕ) = 1 then (1 : ℝ) else 0

private noncomputable def witnessRootLpSol : PwlSolution witnessTentProblem where
  x := ![1]
  z := ![0]
  lam := fun _ i ↦ if (i : ℕ) = 1 then 0 else (1 / 2 : ℝ)

private lemma witnessSos2Sol_feasible : witnessTentProblem.IsSos2Feasible witnessSos2Sol := by
  refine ⟨⟨fun r ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ⟨fun i ↦ ?_, ?_, ?_⟩, fun j ↦ ?_⟩
  · rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
      witnessTentProblem_A, witnessTentProblem_G, witnessTentProblem_b]
    fin_cases r <;> simp [witnessSos2Sol]
  · fin_cases i
    rw [witnessTentProblem_lx, witnessTentProblem_ux]
    simp [witnessSos2Sol]
  · dsimp [witnessSos2Sol]
    split_ifs <;> norm_num
  · obtain ⟨j, hj⟩ := j
    have hj0 : j = 0 := by omega
    subst hj0
    change ∑ i : Fin 3, (if (i : ℕ) = 1 then (1 : ℝ) else 0) = 1
    rw [Fin.sum_univ_three]
    norm_num
  · obtain ⟨j, hj⟩ := j
    have hj0 : j = 0 := by omega
    subst hj0
    rw [Optimization.pwlEval_apply]
    change (∑ i : Fin 3, witnessTentProblem.breakpoints 0 i *
        (if (i : ℕ) = 1 then (1 : ℝ) else 0),
      ∑ i : Fin 3, witnessTentProblem.nodeVal 0 i *
        (if (i : ℕ) = 1 then (1 : ℝ) else 0)) =
      (witnessSos2Sol.x 0, witnessSos2Sol.z 0)
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [witnessTentProblem_breakpoints, witnessTentProblem_nodeVal]
    norm_num [witnessSos2Sol]
  · obtain ⟨j, hj⟩ := j
    have hj0 : j = 0 := by omega
    subst hj0
    have hfun :
        (fun i : Fin 3 ↦ witnessSos2Sol.lam ⟨0, hj⟩ i) =
          fun i : Fin 3 ↦ if i = (1 : Fin 3) then (1 : ℝ) else 0 := by
      ext i
      dsimp [witnessSos2Sol]
      simp [Fin.ext_iff]
    change Optimization.IsSos2 (fun i : Fin 3 ↦ witnessSos2Sol.lam ⟨0, hj⟩ i)
    rw [hfun]
    exact Optimization.isSos2_single (1 : Fin 3)

private lemma witnessSos2Sol_objective :
    witnessTentProblem.objective witnessSos2Sol = 1 := by
  rw [witnessTentProblem_objective_eq]
  simp [witnessSos2Sol]

/-- Non-vacuity of `witnessTentProblem`: the global SOS2-feasible set is inhabited by `(1, 1)`
with unit weight on breakpoint `1`. -/
theorem witnessTentProblem_sos2_nonempty :
    ∃ sol : PwlSolution witnessTentProblem, witnessTentProblem.IsSos2Feasible sol :=
  ⟨witnessSos2Sol, witnessSos2Sol_feasible⟩

/-- Every globally SOS2-feasible solution of `witnessTentProblem` satisfies `x_0 = 1`, `z_0 = 1`,
and objective value `1`. -/
theorem witnessTentProblem_sos2_unique_obj (sol : PwlSolution witnessTentProblem)
    (h : witnessTentProblem.IsSos2Feasible sol) :
    sol.x 0 = 1 ∧ sol.z 0 = 1 ∧ witnessTentProblem.objective sol = 1 := by
  have hx_le : sol.x 0 ≤ 1 := by
    have hr := h.1.1 0
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
      witnessTentProblem_A, witnessTentProblem_G, witnessTentProblem_b] at hr
    simpa using hr
  have hx_ge : 1 ≤ sol.x 0 := by
    have hr := h.1.1 1
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
      witnessTentProblem_A, witnessTentProblem_G, witnessTentProblem_b] at hr
    simp at hr
    linarith
  have hx : sol.x 0 = 1 := le_antisymm hx_le hx_ge
  have hgraph :
      Optimization.IsOnPwlGraph (witnessTentProblem.breakpoints 0) (witnessTentProblem.nodeVal 0)
        (1, sol.z 0) := by
    refine (Optimization.exists_isSos2_pwlEval_iff_isOnPwlGraph _ _ _).mp
      ⟨sol.lam 0, (h.2.1 0).1, (h.2.1 0).2.1, h.2.2 0, ?_⟩
    rw [(h.2.1 0).2.2, Fin.castLE_zero, hx]
  have hgraph_ref :
      Optimization.IsOnPwlGraph (witnessTentProblem.breakpoints 0) (witnessTentProblem.nodeVal 0)
        (1, 1) := by
    refine (Optimization.exists_isSos2_pwlEval_iff_isOnPwlGraph _ _ _).mp
      ⟨witnessSos2Sol.lam 0, (witnessSos2Sol_feasible.2.1 0).1,
        (witnessSos2Sol_feasible.2.1 0).2.1, witnessSos2Sol_feasible.2.2 0, ?_⟩
    exact (witnessSos2Sol_feasible.2.1 0).2.2
  have hz : sol.z 0 = 1 :=
    Optimization.isOnPwlGraph_snd_eq_of_strictMono
      (witnessTentProblem.hMono 0) hgraph hgraph_ref rfl
  refine ⟨hx, hz, ?_⟩
  rw [witnessTentProblem_objective_eq, hz]

private lemma witnessRootLpSol_feasible :
    (BabNode.root witnessTentProblem).IsLpRelaxFeasible witnessRootLpSol := by
  refine ⟨⟨fun r ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ⟨fun i ↦ ?_, ?_, ?_⟩,
    fun j ↦ Optimization.isSupportedInInterval_zero_self _⟩
  · rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
      witnessTentProblem_A, witnessTentProblem_G, witnessTentProblem_b]
    fin_cases r <;> simp [witnessRootLpSol]
  · fin_cases i
    rw [witnessTentProblem_lx, witnessTentProblem_ux]
    simp [witnessRootLpSol]
  · dsimp [witnessRootLpSol]
    split_ifs <;> norm_num
  · obtain ⟨j, hj⟩ := j
    have hj0 : j = 0 := by omega
    subst hj0
    change ∑ i : Fin 3, (if (i : ℕ) = 1 then 0 else (1 / 2 : ℝ)) = 1
    rw [Fin.sum_univ_three]
    norm_num
  · obtain ⟨j, hj⟩ := j
    have hj0 : j = 0 := by omega
    subst hj0
    rw [Optimization.pwlEval_apply]
    change (∑ i : Fin 3, witnessTentProblem.breakpoints 0 i *
        (if (i : ℕ) = 1 then 0 else (1 / 2 : ℝ)),
      ∑ i : Fin 3, witnessTentProblem.nodeVal 0 i *
        (if (i : ℕ) = 1 then 0 else (1 / 2 : ℝ))) =
      (witnessRootLpSol.x 0, witnessRootLpSol.z 0)
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [witnessTentProblem_breakpoints, witnessTentProblem_nodeVal]
    norm_num [witnessRootLpSol]

private lemma witnessRootLpSol_objective :
    witnessTentProblem.objective witnessRootLpSol = 0 := by
  rw [witnessTentProblem_objective_eq]
  simp [witnessRootLpSol]

private lemma witnessRootLp_objective_nonneg (sol : PwlSolution witnessTentProblem)
    (h : (BabNode.root witnessTentProblem).IsLpRelaxFeasible sol) :
    0 ≤ witnessTentProblem.objective sol := by
  have hsnd := congrArg Prod.snd (h.2.1 0).2.2
  rw [Optimization.pwlEval_apply] at hsnd
  change ∑ i : Fin 3, witnessTentProblem.nodeVal 0 i * sol.lam 0 i = sol.z 0 at hsnd
  rw [Fin.sum_univ_three] at hsnd
  simp only [witnessTentProblem_nodeVal] at hsnd
  norm_num at hsnd
  rw [witnessTentProblem_objective_eq, ← hsnd]
  exact (h.2.1 0).1 1

/-- Explicit non-SOS2 root LP-relaxation witness on `witnessTentProblem` attaining objective value
`0` (while violating global SOS2 feasibility). -/
theorem witnessTentProblem_root_lp_witness :
    ∃ sol : PwlSolution witnessTentProblem,
      (BabNode.root witnessTentProblem).IsLpRelaxFeasible sol ∧
      ¬ witnessTentProblem.IsSos2Feasible sol ∧
      witnessTentProblem.objective sol = 0 := by
  refine ⟨witnessRootLpSol, witnessRootLpSol_feasible, fun hsos ↦ ?_,
    witnessRootLpSol_objective⟩
  have h1 := (witnessTentProblem_sos2_unique_obj _ hsos).2.2
  linarith [witnessRootLpSol_objective]

/-- Strict root LP-relaxation gap on `witnessTentProblem`: the root LP relaxation attains objective
value `0` at the non-SOS2 weight vector `![1 / 2, 0, 1 / 2]`, while every SOS2-feasible solution
has objective value `1`, giving `sInf(root LP) = 0 < 1 = sInf(SOS2)`. -/
theorem witnessTentProblem_root_lp_gap :
    sInf (witnessTentProblem.objective ''
      {sol | (BabNode.root witnessTentProblem).IsLpRelaxFeasible sol}) = 0 ∧
    sInf (witnessTentProblem.objective '' {sol | witnessTentProblem.IsSos2Feasible sol}) = 1 ∧
    sInf (witnessTentProblem.objective ''
      {sol | (BabNode.root witnessTentProblem).IsLpRelaxFeasible sol}) <
    sInf (witnessTentProblem.objective '' {sol | witnessTentProblem.IsSos2Feasible sol}) := by
  have hroot_le :
      sInf (witnessTentProblem.objective ''
        {sol | (BabNode.root witnessTentProblem).IsLpRelaxFeasible sol}) ≤ 0 :=
    csInf_le ⟨0, fun y ⟨sol, hsol, hy⟩ ↦ hy ▸ witnessRootLp_objective_nonneg sol hsol⟩
      ⟨witnessRootLpSol, witnessRootLpSol_feasible, witnessRootLpSol_objective⟩
  have hroot_ge :
      0 ≤ sInf (witnessTentProblem.objective ''
        {sol | (BabNode.root witnessTentProblem).IsLpRelaxFeasible sol}) :=
    le_csInf ⟨0, witnessRootLpSol, witnessRootLpSol_feasible, witnessRootLpSol_objective⟩
      fun y ⟨sol, hsol, hy⟩ ↦ hy ▸ witnessRootLp_objective_nonneg sol hsol
  have hroot_eq :
      sInf (witnessTentProblem.objective ''
        {sol | (BabNode.root witnessTentProblem).IsLpRelaxFeasible sol}) = 0 :=
    le_antisymm hroot_le hroot_ge
  have hsos_le :
      sInf (witnessTentProblem.objective '' {sol | witnessTentProblem.IsSos2Feasible sol}) ≤ 1 :=
    csInf_le
      ⟨1, fun y ⟨sol, hsol, hy⟩ ↦ hy ▸ (witnessTentProblem_sos2_unique_obj sol hsol).2.2.ge⟩
      ⟨witnessSos2Sol, witnessSos2Sol_feasible, witnessSos2Sol_objective⟩
  have hsos_ge :
      1 ≤ sInf (witnessTentProblem.objective '' {sol | witnessTentProblem.IsSos2Feasible sol}) :=
    le_csInf ⟨1, witnessSos2Sol, witnessSos2Sol_feasible, witnessSos2Sol_objective⟩
      fun y ⟨sol, hsol, hy⟩ ↦ hy ▸ (witnessTentProblem_sos2_unique_obj sol hsol).2.2.ge
  have hsos_eq :
      sInf (witnessTentProblem.objective '' {sol | witnessTentProblem.IsSos2Feasible sol}) = 1 :=
    le_antisymm hsos_le hsos_ge
  refine ⟨hroot_eq, hsos_eq, ?_⟩
  linarith

/-- Branching at `j₀ = 0, mid = 1` partitions `BabNode.root witnessTentProblem` into two leaf nodes
`[0, 1]` and `[1, 2]` whose LP relaxations both close the relaxation gap completely to `1`. -/
theorem witnessTentProblem_branch_gap_closure :
    let root := BabNode.root witnessTentProblem
    have hlo : root.lower 0 ≤ 1 := by norm_num [root]
    have hhi : 1 ≤ root.upper 0 := by norm_num [root, witnessTentProblem]
    let leftChild := root.branchLeft 0 1 hlo hhi
    let rightChild := root.branchRight 0 1 hhi
    (∀ sol, leftChild.IsLpRelaxFeasible sol →
      witnessTentProblem.IsSos2Feasible sol ∧ witnessTentProblem.objective sol = 1) ∧
    (∀ sol, rightChild.IsLpRelaxFeasible sol →
      witnessTentProblem.IsSos2Feasible sol ∧ witnessTentProblem.objective sol = 1) ∧
    sInf (witnessTentProblem.objective '' {sol | leftChild.IsLpRelaxFeasible sol}) = 1 ∧
    sInf (witnessTentProblem.objective '' {sol | rightChild.IsLpRelaxFeasible sol}) = 1 := by
  intro root hlo hhi leftChild rightChild
  have hleafL : ∀ j : Fin 1, leftChild.upper j ≤ leftChild.lower j + 1 := by
    intro j; rw [Fin.eq_zero j]; simp [leftChild, root]
  have hleafR : ∀ j : Fin 1, rightChild.upper j ≤ rightChild.lower j + 1 := by
    intro j; rw [Fin.eq_zero j]; simp [rightChild, root, witnessTentProblem]
  have hL : ∀ sol, leftChild.IsLpRelaxFeasible sol →
      witnessTentProblem.IsSos2Feasible sol ∧ witnessTentProblem.objective sol = 1 := by
    intro sol hlp
    have hsub := leftChild.isSubproblemFeasible_of_leaf_lp hleafL hlp
    exact ⟨hsub.1, (witnessTentProblem_sos2_unique_obj sol hsub.1).2.2⟩
  have hR : ∀ sol, rightChild.IsLpRelaxFeasible sol →
      witnessTentProblem.IsSos2Feasible sol ∧ witnessTentProblem.objective sol = 1 := by
    intro sol hlp
    have hsub := rightChild.isSubproblemFeasible_of_leaf_lp hleafR hlp
    exact ⟨hsub.1, (witnessTentProblem_sos2_unique_obj sol hsub.1).2.2⟩
  have hsos_left : leftChild.IsLpRelaxFeasible witnessSos2Sol := by
    refine ⟨witnessSos2Sol_feasible.1, witnessSos2Sol_feasible.2.1, fun j i hi ↦ ?_⟩
    rw [Fin.eq_zero j] at hi
    dsimp [witnessSos2Sol]
    split_ifs with h1
    · exfalso; apply hi; simp [leftChild, root, h1]
    · rfl
  have hsos_right : rightChild.IsLpRelaxFeasible witnessSos2Sol := by
    refine ⟨witnessSos2Sol_feasible.1, witnessSos2Sol_feasible.2.1, fun j i hi ↦ ?_⟩
    rw [Fin.eq_zero j] at hi
    dsimp [witnessSos2Sol]
    split_ifs with h1
    · exfalso; apply hi; simp [rightChild, root, witnessTentProblem, h1]
    · rfl
  refine ⟨hL, hR, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨1, fun y ⟨sol, hsol, hy⟩ ↦ hy ▸ (hL sol hsol).2.ge⟩
      ⟨witnessSos2Sol, hsos_left, witnessSos2Sol_objective⟩
  · exact le_csInf ⟨1, witnessSos2Sol, hsos_left, witnessSos2Sol_objective⟩
      fun y ⟨sol, hsol, hy⟩ ↦ hy ▸ (hL sol hsol).2.ge
  · exact csInf_le ⟨1, fun y ⟨sol, hsol, hy⟩ ↦ hy ▸ (hR sol hsol).2.ge⟩
      ⟨witnessSos2Sol, hsos_right, witnessSos2Sol_objective⟩
  · exact le_csInf ⟨1, witnessSos2Sol, hsos_right, witnessSos2Sol_objective⟩
      fun y ⟨sol, hsol, hy⟩ ↦ hy ▸ (hR sol hsol).2.ge

end Witnesses

end Papers.arxiv_2608_28988
