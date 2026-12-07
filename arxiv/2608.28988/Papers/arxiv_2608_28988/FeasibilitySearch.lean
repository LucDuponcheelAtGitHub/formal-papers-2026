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

public import Papers.arxiv_2608_28988.Formulation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Feasibility Search, Evaluation Metrics, and Batch-Saturation Sizing

Formalization of the unified feasibility-search module, evaluation metrics, and batch-saturation
sizing mechanisms from Guan, Luo, Li, Chen, and Xu, *$\mathrm{B}^3$-PWL: GPU-Batched
Branch-and-Bound for Piecewise-Linear Optimization with SOS2 Constraints* (`arXiv:2608.28988`):

1. **SOS2 repair primal heuristic**: coordinate clipping (`repairClipX`), canonical active-segment
   selection (`repairSegmentIndex`), barycentric weight reconstruction (`repairLam`), primal
   reconstruction (`repairX`, `repairZ`, `repairSolution`), nonnegativity, partition of unity,
   node interval support, SOS2 feasibility, convex-linking feasibility, clipped-abscissa recovery,
   interior-interval invariance, global SOS2 feasibility under linear/box satisfaction, exact
   idempotence on node-subproblem-feasible solutions, and the total degenerate-interval extension
   (`repairSolutionFull`).
2. **Batched feasibility pump (FP)**: geometric proximity-weight decay (`fpAlpha`), norm-ratio
   rescaling (`fpGamma`), combined FP objective (`fpObjective`), and simplex optimality of SOS2
   proximity targets (`fpProximity_simplex_optimality`, `fpProximity_sos2_peak_ge_half`).
3. **Evaluation metrics and batch-saturation sizing**: effective optimality (`isEffOpt`), shifted
   geometric mean runtime (`shiftedGeoMean`), geometric speedup ratio (`geoSpeedup`), multi-level
   preemptive split depth (`splitDepth`), and memory-capped adaptive batch sizing
   (`nextBatchSize`).
4. **Intended-domain non-vacuity and numerical witnesses**: repair of the fractional root LP
   solution on `witnessTentProblem` (`witnessTentProblem_repair_root_lp`) and concrete batching
   and adaptive-sizing calculations (`witnessBatching_calculations`).

## Source correspondence

Anchored to `sections/method.tex`, `sections/experiments.tex`, and
`sections/appendix.tex`:
- Section 4.4: SOS2 repair primal heuristic and batched feasibility pump.
- Section 5.1: Eff-Opt, shifted geometric mean runtime, and geometric-mean
  speedup.
- Appendix F: multi-level branching split depth and adaptive batch sizing.

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2608_28988

/-! ### 1. SOS2 Repair Primal Heuristic -/

section Sos2RepairHeuristic

/-- Clips `sol.x j` to the active breakpoint interval `[d_{j, lower j}, d_{j, upper j}]`. -/
@[expose] noncomputable def repairClipX {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (j : Fin J) : ℝ :=
  Optimization.clampToInterval
    (P.breakpoints j ⟨node.lower j,
      Nat.lt_succ_of_le ((node.lower_le_upper j).trans (node.upper_le_segCount j))⟩)
    (P.breakpoints j ⟨node.upper j, Nat.lt_succ_of_le (node.upper_le_segCount j)⟩)
    (sol.x (Fin.castLE P.hJn j))

lemma repairClipX_def {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (j : Fin J) :
    repairClipX P node sol j = Optimization.clampToInterval
      (P.breakpoints j ⟨node.lower j,
        Nat.lt_succ_of_le ((node.lower_le_upper j).trans (node.upper_le_segCount j))⟩)
      (P.breakpoints j ⟨node.upper j, Nat.lt_succ_of_le (node.upper_le_segCount j)⟩)
      (sol.x (Fin.castLE P.hJn j)) := rfl
@[simp, grind =] lemma repairClipX_apply {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (j : Fin J) :
    repairClipX P node sol j = Optimization.clampToInterval
      (P.breakpoints j ⟨node.lower j,
        Nat.lt_succ_of_le ((node.lower_le_upper j).trans (node.upper_le_segCount j))⟩)
      (P.breakpoints j ⟨node.upper j, Nat.lt_succ_of_le (node.upper_le_segCount j)⟩)
      (sol.x (Fin.castLE P.hJn j)) := rfl

/-- Canonical active segment index `k_j ∈ {node.lower j, ..., node.upper j - 1}` bracketing
`repairClipX P node sol j`. -/
@[expose] noncomputable def repairSegmentIndex {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j)
    (j : Fin J) : Fin (P.segCount j) :=
  Optimization.sos2RepairIndex (P.breakpoints j) (node.lower j) (node.upper j)
    (hStrict j) (node.upper_le_segCount j) (sol.x (Fin.castLE P.hJn j))

lemma repairSegmentIndex_def {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) (j : Fin J) :
    repairSegmentIndex P node sol hStrict j =
      Optimization.sos2RepairIndex (P.breakpoints j) (node.lower j) (node.upper j)
        (hStrict j) (node.upper_le_segCount j) (sol.x (Fin.castLE P.hJn j)) := rfl
@[simp, grind =] lemma repairSegmentIndex_apply {n J m : ℕ} (P : PwlProblem n J m)
    (node : BabNode P) (sol : PwlSolution P)
    (hStrict : ∀ j : Fin J, node.lower j < node.upper j) (j : Fin J) :
    repairSegmentIndex P node sol hStrict j =
      Optimization.sos2RepairIndex (P.breakpoints j) (node.lower j) (node.upper j)
        (hStrict j) (node.upper_le_segCount j) (sol.x (Fin.castLE P.hJn j)) := rfl

/-- Repaired SOS2 convex-combination weights on segment
`repairSegmentIndex P node sol hStrict j`. -/
@[expose] noncomputable def repairLam {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j)
    (j : Fin J) : Fin (P.segCount j + 1) → ℝ :=
  Optimization.sos2RepairWeights (P.breakpoints j)
    (repairSegmentIndex P node sol hStrict j) (repairClipX P node sol j)

lemma repairLam_def {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P) (sol : PwlSolution P)
    (hStrict : ∀ j : Fin J, node.lower j < node.upper j) (j : Fin J) :
    repairLam P node sol hStrict j = Optimization.sos2RepairWeights (P.breakpoints j)
      (repairSegmentIndex P node sol hStrict j) (repairClipX P node sol j) := rfl
@[simp, grind =] lemma repairLam_apply {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) (j : Fin J) :
    repairLam P node sol hStrict j = Optimization.sos2RepairWeights (P.breakpoints j)
      (repairSegmentIndex P node sol hStrict j) (repairClipX P node sol j) := rfl

/-- Repaired primal vector `x̃` obtained from `repairLam` on PWL coordinates and `sol.x` on
non-PWL coordinates. -/
@[expose] noncomputable def repairX {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) : Fin n → ℝ :=
  fun i : Fin n ↦ if h : (i : ℕ) < J then
    (Optimization.pwlEval (P.breakpoints ⟨i, h⟩) (P.nodeVal ⟨i, h⟩)
      (repairLam P node sol hStrict ⟨i, h⟩)).1 else sol.x i

lemma repairX_def {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P) (sol : PwlSolution P)
    (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    repairX P node sol hStrict = fun i : Fin n ↦ if h : (i : ℕ) < J then
      (Optimization.pwlEval (P.breakpoints ⟨i, h⟩) (P.nodeVal ⟨i, h⟩)
        (repairLam P node sol hStrict ⟨i, h⟩)).1 else sol.x i := rfl
@[simp, grind =] lemma repairX_apply {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) (i : Fin n) :
    repairX P node sol hStrict i = if h : (i : ℕ) < J then
      (Optimization.pwlEval (P.breakpoints ⟨i, h⟩) (P.nodeVal ⟨i, h⟩)
        (repairLam P node sol hStrict ⟨i, h⟩)).1 else sol.x i := rfl

/-- Repaired PWL output vector `z̃` evaluated at `repairLam`. -/
@[expose] noncomputable def repairZ {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) : Fin J → ℝ :=
  fun j ↦ (Optimization.pwlEval (P.breakpoints j) (P.nodeVal j)
    (repairLam P node sol hStrict j)).2

lemma repairZ_def {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P) (sol : PwlSolution P)
    (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    repairZ P node sol hStrict = fun j ↦
      (Optimization.pwlEval (P.breakpoints j) (P.nodeVal j)
        (repairLam P node sol hStrict j)).2 := rfl
@[simp, grind =] lemma repairZ_apply {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) (j : Fin J) :
    repairZ P node sol hStrict j =
      (Optimization.pwlEval (P.breakpoints j) (P.nodeVal j)
        (repairLam P node sol hStrict j)).2 := rfl

/-- Candidate primal solution `(x̃, z̃, λ̃)` produced by the SOS2 repair primal heuristic at
branch-and-bound node `node` when every active interval has positive width. -/
@[expose] noncomputable def repairSolution {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    PwlSolution P :=
  ⟨repairX P node sol hStrict, repairZ P node sol hStrict, repairLam P node sol hStrict⟩

lemma repairSolution_def {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    repairSolution P node sol hStrict =
      ⟨repairX P node sol hStrict, repairZ P node sol hStrict, repairLam P node sol hStrict⟩ := rfl
@[simp, grind =] lemma repairSolution_x {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    (repairSolution P node sol hStrict).x = repairX P node sol hStrict := rfl
@[simp, grind =] lemma repairSolution_z {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    (repairSolution P node sol hStrict).z = repairZ P node sol hStrict := rfl
@[simp, grind =] lemma repairSolution_lam {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    (repairSolution P node sol hStrict).lam = repairLam P node sol hStrict := rfl

/-- Total SOS2 repair primal heuristic at branch-and-bound node `node`, handling both positive-width
and singleton breakpoint intervals (`node.lower j = node.upper j`) without needing `hStrict`. -/
@[expose] noncomputable def repairSolutionFull {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) : PwlSolution P :=
  let lamFull : ∀ j : Fin J, Fin (P.segCount j + 1) → ℝ := fun j ↦
    if h : node.lower j < node.upper j then
      Optimization.sos2RepairWeights (P.breakpoints j)
        (Optimization.sos2RepairIndex (P.breakpoints j) (node.lower j) (node.upper j)
          h (node.upper_le_segCount j) (sol.x (Fin.castLE P.hJn j)))
        (repairClipX P node sol j)
    else
      fun i ↦ if i = ⟨node.lower j,
        Nat.lt_succ_of_le ((node.lower_le_upper j).trans (node.upper_le_segCount j))⟩
      then (1 : ℝ) else 0
  ⟨fun i : Fin n ↦ if h : (i : ℕ) < J then
      (Optimization.pwlEval (P.breakpoints ⟨i, h⟩) (P.nodeVal ⟨i, h⟩) (lamFull ⟨i, h⟩)).1
    else sol.x i,
   fun j ↦ (Optimization.pwlEval (P.breakpoints j) (P.nodeVal j) (lamFull j)).2,
   lamFull⟩

private lemma repairSolutionFull_lam_pos {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) {j : Fin J} (h : node.lower j < node.upper j) :
    (repairSolutionFull P node sol).lam j =
      Optimization.sos2RepairWeights (P.breakpoints j)
        (Optimization.sos2RepairIndex (P.breakpoints j) (node.lower j) (node.upper j)
          h (node.upper_le_segCount j) (sol.x (Fin.castLE P.hJn j)))
        (repairClipX P node sol j) :=
  dite_eq_left h

private lemma repairSolutionFull_lam_neg {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) {j : Fin J} (h : ¬ node.lower j < node.upper j) :
    (repairSolutionFull P node sol).lam j = fun i ↦
      if i = ⟨node.lower j,
        Nat.lt_succ_of_le ((node.lower_le_upper j).trans (node.upper_le_segCount j))⟩
      then (1 : ℝ) else 0 := dite_eq_right h

/-- When every active interval has positive width, `repairSolution` agrees with
`repairSolutionFull`. -/
theorem repairSolution_eq_repairSolutionFull {n J m : ℕ} (P : PwlProblem n J m)
    (node : BabNode P) (sol : PwlSolution P)
    (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    repairSolution P node sol hStrict = repairSolutionFull P node sol := by
  have hlam : ∀ j : Fin J,
      repairLam P node sol hStrict j = (repairSolutionFull P node sol).lam j := fun j ↦
    (repairSolutionFull_lam_pos P node sol (hStrict j)).symm
  apply PwlSolution.ext
  · ext i; rw [repairSolution_x, repairX_apply]
    change (if h : (i : ℕ) < J then _ else sol.x i) = if h : (i : ℕ) < J then
      (Optimization.pwlEval (P.breakpoints ⟨i, h⟩) (P.nodeVal ⟨i, h⟩)
        ((repairSolutionFull P node sol).lam ⟨i, h⟩)).1 else sol.x i
    split_ifs with hi
    · rw [hlam ⟨i, hi⟩]
    · rfl
  · ext j; rw [repairSolution_z, repairZ_apply, hlam j]; rfl
  · ext j i; exact congrFun (hlam j) i

/-- Every weight coordinate of `repairSolutionFull` is nonnegative. -/
theorem repairSolutionFull_lam_nonneg {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (j : Fin J) (i : Fin (P.segCount j + 1)) :
    0 ≤ (repairSolutionFull P node sol).lam j i := by
  by_cases h : node.lower j < node.upper j
  · rw [repairSolutionFull_lam_pos P node sol h]
    have hspec := Optimization.sos2RepairIndex_spec (P.hMono j).monotone
      (node.lower j) (node.upper j) h (node.upper_le_segCount j) (sol.x (Fin.castLE P.hJn j))
    dsimp only at hspec
    exact Optimization.sos2RepairWeights_nonneg ((P.hMono j) (Optimization.sos2RepairIndex
      (P.breakpoints j) (node.lower j) (node.upper j) h (node.upper_le_segCount j)
      (sol.x (Fin.castLE P.hJn j))).castSucc_lt_succ) hspec.2.2.1 hspec.2.2.2 i
  · rw [repairSolutionFull_lam_neg P node sol h]; dsimp only; split_ifs <;> norm_num

/-- Total repaired weights sum to `1` for every PWL component `j`. -/
theorem sum_repairSolutionFull_lam_eq_one {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (j : Fin J) :
    ∑ i : Fin (P.segCount j + 1), (repairSolutionFull P node sol).lam j i = 1 := by
  by_cases h : node.lower j < node.upper j
  · rw [repairSolutionFull_lam_pos P node sol h]
    exact Optimization.sum_sos2RepairWeights_eq_one (repairClipX P node sol j) ((P.hMono j)
      (Optimization.sos2RepairIndex (P.breakpoints j) (node.lower j) (node.upper j)
        h (node.upper_le_segCount j) (sol.x (Fin.castLE P.hJn j))).castSucc_lt_succ).ne
  · rw [repairSolutionFull_lam_neg P node sol h]; simp

/-- Total repaired weights are supported in `[node.lower j, node.upper j]` for every `j`. -/
theorem isSupportedInInterval_repairSolutionFull {n J m : ℕ} (P : PwlProblem n J m)
    (node : BabNode P) (sol : PwlSolution P) :
    node.IsIntervalFeasible (repairSolutionFull P node sol) := by
  intro j
  by_cases h : node.lower j < node.upper j
  · rw [repairSolutionFull_lam_pos P node sol h]
    have hspec := Optimization.sos2RepairIndex_spec (P.hMono j).monotone
      (node.lower j) (node.upper j) h (node.upper_le_segCount j) (sol.x (Fin.castLE P.hJn j))
    dsimp only at hspec
    exact Optimization.isSupportedInInterval_sos2RepairWeights (P.breakpoints j) _
      (repairClipX P node sol j) hspec.1 hspec.2.1
  · rw [repairSolutionFull_lam_neg P node sol h]
    have hEq : node.lower j = node.upper j :=
      Nat.le_antisymm (node.lower_le_upper j) (not_lt.mp h)
    intro i hi; dsimp only; split_ifs with hi0
    · exfalso; apply hi; subst hi0; exact ⟨le_rfl, hEq.le⟩
    · rfl

/-- Total repaired weights satisfy `Optimization.IsSos2` for every PWL component `j`. -/
theorem isSos2_repairSolutionFull {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) :
    ∀ j : Fin J, Optimization.IsSos2 ((repairSolutionFull P node sol).lam j) := by
  intro j
  by_cases h : node.lower j < node.upper j
  · rw [repairSolutionFull_lam_pos P node sol h]
    exact Optimization.isSos2_sos2RepairWeights (P.breakpoints j) _ (repairClipX P node sol j)
  · rw [repairSolutionFull_lam_neg P node sol h]; exact Optimization.isSos2_single _

private lemma pwlEval_repairSolutionFull_fst {n J m : ℕ} (P : PwlProblem n J m)
    (node : BabNode P) (sol : PwlSolution P) (j : Fin J) :
    (Optimization.pwlEval (P.breakpoints j) (P.nodeVal j)
      ((repairSolutionFull P node sol).lam j)).1 = repairClipX P node sol j := by
  by_cases h : node.lower j < node.upper j
  · rw [repairSolutionFull_lam_pos P node sol h]
    exact Optimization.pwlEval_sos2RepairWeights_fst (P.breakpoints j) (P.nodeVal j) _
      (repairClipX P node sol j) ((P.hMono j) (Optimization.sos2RepairIndex (P.breakpoints j)
        (node.lower j) (node.upper j) h (node.upper_le_segCount j)
        (sol.x (Fin.castLE P.hJn j))).castSucc_lt_succ).ne
  · rw [repairSolutionFull_lam_neg P node sol h, Optimization.pwlEval_single, repairClipX_apply]
    have hEq : node.lower j = node.upper j :=
      Nat.le_antisymm (node.lower_le_upper j) (not_lt.mp h)
    have hlt : node.lower j < P.segCount j + 1 :=
      Nat.lt_succ_of_le ((node.lower_le_upper j).trans (node.upper_le_segCount j))
    rw [show (⟨node.upper j, Nat.lt_succ_of_le (node.upper_le_segCount j)⟩ :
        Fin (P.segCount j + 1)) = ⟨node.lower j, hlt⟩ from Fin.ext hEq.symm]
    rcases le_total (sol.x (Fin.castLE P.hJn j)) (P.breakpoints j ⟨node.lower j, hlt⟩)
      with hle | hle
    · exact (Optimization.clampToInterval_eq_left le_rfl hle).symm
    · exact (Optimization.clampToInterval_eq_right le_rfl hle).symm

/-- On every PWL component `j`, `(repairSolutionFull P node sol).x j = repairClipX P node sol j`. -/
theorem repairSolutionFull_x_castLE {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (j : Fin J) :
    (repairSolutionFull P node sol).x (Fin.castLE P.hJn j) = repairClipX P node sol j := by
  have hj : (Fin.castLE P.hJn j : ℕ) < J := j.isLt
  change (if h : (Fin.castLE P.hJn j : ℕ) < J then _ else sol.x _) = _
  rw [dite_eq_left hj, show (⟨(Fin.castLE P.hJn j : ℕ), hj⟩ : Fin J) = j from Fin.ext rfl]
  exact pwlEval_repairSolutionFull_fst P node sol j

/-- Total repaired candidate `repairSolutionFull P node sol` satisfies all PWL convex-combination
linking constraints. -/
theorem isConvexLinkFeasible_repairSolutionFull {n J m : ℕ} (P : PwlProblem n J m)
    (node : BabNode P) (sol : PwlSolution P) :
    P.IsConvexLinkFeasible (repairSolutionFull P node sol) := by
  intro j
  refine ⟨repairSolutionFull_lam_nonneg P node sol j,
    sum_repairSolutionFull_lam_eq_one P node sol j, Prod.ext ?_ rfl⟩
  rw [repairSolutionFull_x_castLE P node sol j]; exact pwlEval_repairSolutionFull_fst P node sol j

/-- If `repairSolutionFull P node sol` satisfies `P.IsLinearBoxFeasible`, then it is both
node-subproblem feasible at `node` and globally SOS2-feasible for `P`. -/
theorem isNodeSubproblemFeasible_repairSolutionFull_of_linearBox {n J m : ℕ}
    (P : PwlProblem n J m) (node : BabNode P) (sol : PwlSolution P)
    (hlin : P.IsLinearBoxFeasible (repairSolutionFull P node sol)) :
    node.IsSubproblemFeasible (repairSolutionFull P node sol) ∧
      P.IsSos2Feasible (repairSolutionFull P node sol) := by
  have hsos : P.IsSos2Feasible (repairSolutionFull P node sol) := ⟨hlin,
    isConvexLinkFeasible_repairSolutionFull P node sol, isSos2_repairSolutionFull P node sol⟩
  exact ⟨⟨hsos, isSupportedInInterval_repairSolutionFull P node sol⟩, hsos⟩

/-- Exact idempotence of `repairSolutionFull` without strict interval width: if `sol` is
subproblem-feasible at `node`, then `repairSolutionFull P node sol = sol`. -/
theorem repairSolutionFull_eq_of_isNodeSubproblemFeasible {n J m : ℕ} (P : PwlProblem n J m)
    (node : BabNode P) (sol : PwlSolution P) (hsub : node.IsSubproblemFeasible sol) :
    repairSolutionFull P node sol = sol := by
  have hsos := hsub.1
  have hsupp := hsub.2
  have hlam_eq : ∀ j : Fin J, (repairSolutionFull P node sol).lam j = sol.lam j := by
    intro j
    have hconv := hsos.2.1 j
    by_cases h : node.lower j < node.upper j
    · rw [repairSolutionFull_lam_pos P node sol h]
      have hx_eq : (Optimization.pwlEval (P.breakpoints j) (P.nodeVal j) (sol.lam j)).1 =
          sol.x (Fin.castLE P.hJn j) := congrArg Prod.fst hconv.2.2
      obtain ⟨hx_mem, hw_eq⟩ := Optimization.sos2RepairWeights_eq_of_isSos2
        (P.hMono j) h (node.upper_le_segCount j) hconv.1 hconv.2.1 (hsos.2.2 j) (hsupp j)
      rw [hx_eq] at hx_mem hw_eq
      rw [show repairClipX P node sol j = sol.x (Fin.castLE P.hJn j) from
        Optimization.clampToInterval_eq_self hx_mem]
      exact hw_eq
    · rw [repairSolutionFull_lam_neg P node sol h]
      have hEq : node.lower j = node.upper j :=
        Nat.le_antisymm (node.lower_le_upper j) (not_lt.mp h)
      let i₀ : Fin (P.segCount j + 1) := ⟨node.lower j,
        Nat.lt_succ_of_le ((node.lower_le_upper j).trans (node.upper_le_segCount j))⟩
      have hzero : ∀ i : Fin (P.segCount j + 1), i ≠ i₀ → sol.lam j i = 0 := by
        intro i hi; refine hsupp j i fun hmem ↦ hi (Fin.ext ?_)
        change (i : ℕ) = node.lower j; omega
      have hsum_single : (∑ i : Fin (P.segCount j + 1), sol.lam j i) = sol.lam j i₀ := by
        have hpt : (fun i : Fin (P.segCount j + 1) ↦ sol.lam j i) =
            fun i ↦ if i = i₀ then sol.lam j i₀ else 0 := by
          ext i; by_cases hi : i = i₀ <;> simp [hi, hzero]
        rw [hpt]; simp
      have hi₀_eq : sol.lam j i₀ = 1 := hsum_single.symm.trans hconv.2.1
      ext i; change (if i = i₀ then (1 : ℝ) else 0) = sol.lam j i
      by_cases hi : i = i₀ <;> simp [hi, hi₀_eq, hzero]
  apply PwlSolution.ext
  · ext i
    change (if h : (i : ℕ) < J then (Optimization.pwlEval (P.breakpoints ⟨i, h⟩)
      (P.nodeVal ⟨i, h⟩) ((repairSolutionFull P node sol).lam ⟨i, h⟩)).1 else sol.x i) = sol.x i
    split_ifs with hi
    · rw [hlam_eq ⟨i, hi⟩, (hsos.2.1 ⟨i, hi⟩).2.2]; rfl
    · rfl
  · ext j
    change (Optimization.pwlEval (P.breakpoints j) (P.nodeVal j)
      ((repairSolutionFull P node sol).lam j)).2 = sol.z j
    rw [hlam_eq j, (hsos.2.1 j).2.2]
  · ext j i; exact congrFun (hlam_eq j) i

/-- Every repaired SOS2 weight coordinate is nonnegative. -/
theorem repairSolution_lam_nonneg {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j)
    (j : Fin J) (i : Fin (P.segCount j + 1)) :
    0 ≤ (repairSolution P node sol hStrict).lam j i := by
  rw [repairSolution_eq_repairSolutionFull]; exact repairSolutionFull_lam_nonneg P node sol j i

/-- Repaired SOS2 weights sum to `1` for every PWL component `j`. -/
theorem sum_repairSolution_lam_eq_one {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) (j : Fin J) :
    ∑ i : Fin (P.segCount j + 1), (repairSolution P node sol hStrict).lam j i = 1 := by
  rw [repairSolution_eq_repairSolutionFull]; exact sum_repairSolutionFull_lam_eq_one P node sol j

/-- Repaired SOS2 weights are supported in `[node.lower j, node.upper j]` for every `j`. -/
theorem isSupportedInInterval_repairSolution {n J m : ℕ} (P : PwlProblem n J m)
    (node : BabNode P) (sol : PwlSolution P)
    (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    node.IsIntervalFeasible (repairSolution P node sol hStrict) := by
  rw [repairSolution_eq_repairSolutionFull]
  exact isSupportedInInterval_repairSolutionFull P node sol

/-- Repaired weights satisfy the SOS2 adjacency condition for every PWL component `j`. -/
theorem isSos2_repairSolution {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    ∀ j : Fin J, Optimization.IsSos2 ((repairSolution P node sol hStrict).lam j) := by
  rw [repairSolution_eq_repairSolutionFull]; exact isSos2_repairSolutionFull P node sol

/-- On every PWL component `j`, `(repairSolution P node sol hStrict).x j` equals
`repairClipX P node sol j`. -/
theorem repairSolution_x_castLE {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) (j : Fin J) :
    (repairSolution P node sol hStrict).x (Fin.castLE P.hJn j) = repairClipX P node sol j := by
  rw [repairSolution_eq_repairSolutionFull]; exact repairSolutionFull_x_castLE P node sol j

/-- Repaired candidate `(x̃, z̃, λ̃)` satisfies all PWL convex-combination linking constraints. -/
theorem isConvexLinkFeasible_repairSolution {n J m : ℕ} (P : PwlProblem n J m)
    (node : BabNode P) (sol : PwlSolution P)
    (hStrict : ∀ j : Fin J, node.lower j < node.upper j) :
    P.IsConvexLinkFeasible (repairSolution P node sol hStrict) := by
  rw [repairSolution_eq_repairSolutionFull]
  exact isConvexLinkFeasible_repairSolutionFull P node sol

/-- When `sol.x j` already lies within `[d_{j, lower j}, d_{j, upper j}]`, SOS2 repair
preserves `sol.x j` unchanged. -/
theorem repairSolution_x_eq_of_mem_Icc {n J m : ℕ} (P : PwlProblem n J m) (node : BabNode P)
    (sol : PwlSolution P) (hStrict : ∀ j : Fin J, node.lower j < node.upper j) (j : Fin J)
    (hx : sol.x (Fin.castLE P.hJn j) ∈ Set.Icc
      (P.breakpoints j ⟨node.lower j,
        Nat.lt_succ_of_le ((node.lower_le_upper j).trans (node.upper_le_segCount j))⟩)
      (P.breakpoints j ⟨node.upper j, Nat.lt_succ_of_le (node.upper_le_segCount j)⟩)) :
    (repairSolution P node sol hStrict).x (Fin.castLE P.hJn j) = sol.x (Fin.castLE P.hJn j) := by
  rw [repairSolution_x_castLE P node sol hStrict j, repairClipX_apply,
    Optimization.clampToInterval_eq_self hx]

/-- If the repaired candidate satisfies `P.IsLinearBoxFeasible`, then it is both node-subproblem
feasible at `node` and globally SOS2-feasible for `P`. -/
theorem isNodeSubproblemFeasible_repairSolution_of_linearBox {n J m : ℕ}
    (P : PwlProblem n J m) (node : BabNode P) (sol : PwlSolution P)
    (hStrict : ∀ j : Fin J, node.lower j < node.upper j)
    (hlin : P.IsLinearBoxFeasible (repairSolution P node sol hStrict)) :
    node.IsSubproblemFeasible (repairSolution P node sol hStrict) ∧
      P.IsSos2Feasible (repairSolution P node sol hStrict) := by
  rw [repairSolution_eq_repairSolutionFull] at hlin ⊢
  exact isNodeSubproblemFeasible_repairSolutionFull_of_linearBox P node sol hlin

/-- Exact idempotence of SOS2 repair: if `sol` is already subproblem-feasible at `node`, then
`repairSolution P node sol hStrict = sol`. -/
theorem repairSolution_eq_of_isNodeSubproblemFeasible {n J m : ℕ} (P : PwlProblem n J m)
    (node : BabNode P) (sol : PwlSolution P)
    (hStrict : ∀ j : Fin J, node.lower j < node.upper j)
    (hsub : node.IsSubproblemFeasible sol) :
    repairSolution P node sol hStrict = sol := by
  rw [repairSolution_eq_repairSolutionFull]
  exact repairSolutionFull_eq_of_isNodeSubproblemFeasible P node sol hsub

end Sos2RepairHeuristic

/-! ### 2. Batched Feasibility-Pump (FP) Objective -/

section BatchedFeasibilityPump

/-- Geometric proximity-weight schedule `(9 / 10) ^ r` at feasibility-pump round `r`. -/
@[expose] noncomputable def fpAlpha (r : ℕ) : ℝ := (9 / 10 : ℝ) ^ r

lemma fpAlpha_def (r : ℕ) : fpAlpha r = (9 / 10 : ℝ) ^ r := rfl
@[simp, grind =] lemma fpAlpha_apply (r : ℕ) : fpAlpha r = (9 / 10 : ℝ) ^ r := rfl

/-- Initial proximity weight `fpAlpha 0 = 1`. -/
lemma fpAlpha_zero : fpAlpha 0 = 1 := by simp [fpAlpha_apply]

/-- Geometric decay recurrence `fpAlpha (r + 1) = (9 / 10) * fpAlpha r`. -/
lemma fpAlpha_succ (r : ℕ) : fpAlpha (r + 1) = (9 / 10 : ℝ) * fpAlpha r := by
  rw [fpAlpha_apply, pow_succ', fpAlpha_apply]

/-- Strict positivity of `fpAlpha r` for every round `r`. -/
lemma fpAlpha_pos (r : ℕ) : 0 < fpAlpha r := by rw [fpAlpha_apply]; positivity

/-- Upper bound `fpAlpha r ≤ 1` for every round `r`. -/
lemma fpAlpha_le_one (r : ℕ) : fpAlpha r ≤ 1 := by
  rw [fpAlpha_apply]; exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Strict monotonicity (antitone) of `fpAlpha` across feasibility-pump rounds. -/
theorem fpAlpha_strictAnti : StrictAnti fpAlpha := by
  intro a b hab; rw [fpAlpha_apply, fpAlpha_apply]
  exact (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 9 / 10)
    (by norm_num : (9 / 10 : ℝ) < 1)).mpr hab

/-- Convergence `fpAlpha r → 0` as `r → ∞`. -/
theorem fpAlpha_tendsto_zero : Filter.Tendsto fpAlpha Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Norm-ratio rescaling factor `normProx / (normOrig + eps)` aligning the proximity and original
objective magnitudes. -/
@[expose] noncomputable def fpGamma (normProx normOrig eps : ℝ) : ℝ := normProx / (normOrig + eps)

lemma fpGamma_def (normProx normOrig eps : ℝ) :
    fpGamma normProx normOrig eps = normProx / (normOrig + eps) := rfl
@[simp, grind =] lemma fpGamma_apply (normProx normOrig eps : ℝ) :
    fpGamma normProx normOrig eps = normProx / (normOrig + eps) := rfl

/-- Nonnegativity of `fpGamma` for nonnegative norms and regularization parameter `eps` with
`0 < normOrig + eps`. -/
lemma fpGamma_nonneg {normProx normOrig eps : ℝ}
    (hp : 0 ≤ normProx) (_ho : 0 ≤ normOrig) (hden : 0 < normOrig + eps) :
    0 ≤ fpGamma normProx normOrig eps := div_nonneg hp hden.le

/-- Strict sub-normalization `fpGamma normProx normOrig eps * normOrig < normProx` when
`0 < normProx` and `0 < eps`. -/
theorem fpGamma_mul_norm_lt {normProx normOrig eps : ℝ}
    (hp : 0 < normProx) (ho : 0 ≤ normOrig) (he : 0 < eps) :
    fpGamma normProx normOrig eps * normOrig < normProx := by
  rw [fpGamma_apply, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith

/-- Non-strict sub-normalization `fpGamma normProx normOrig eps * normOrig ≤ normProx` when
`0 ≤ normProx`, `0 ≤ normOrig`, `0 ≤ eps`, and `0 < normOrig + eps`. -/
theorem fpGamma_mul_norm_le {normProx normOrig eps : ℝ}
    (hp : 0 ≤ normProx) (_ho : 0 ≤ normOrig) (he : 0 ≤ eps) (hden : 0 < normOrig + eps) :
    fpGamma normProx normOrig eps * normOrig ≤ normProx := by
  rw [fpGamma_apply, div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith

/-- Combined feasibility-pump objective vector at round `r` blending proximity cost `cProx` and
rescaled original cost `cOrig`. -/
@[expose] noncomputable def fpObjective {N : ℕ} (cProx cOrig : Fin N → ℝ) (eps : ℝ) (r : ℕ) :
    Fin N → ℝ :=
  fun k ↦ fpAlpha r * cProx k +
    (1 - fpAlpha r) * fpGamma (√(∑ i, cProx i ^ 2)) (√(∑ i, cOrig i ^ 2)) eps * cOrig k

lemma fpObjective_def {N : ℕ} (cProx cOrig : Fin N → ℝ) (eps : ℝ) (r : ℕ) :
    fpObjective cProx cOrig eps r = fun k ↦ fpAlpha r * cProx k +
      (1 - fpAlpha r) * fpGamma (√(∑ i, cProx i ^ 2)) (√(∑ i, cOrig i ^ 2)) eps * cOrig k := rfl
@[simp, grind =] lemma fpObjective_apply {N : ℕ} (cProx cOrig : Fin N → ℝ) (eps : ℝ) (r : ℕ)
    (k : Fin N) : fpObjective cProx cOrig eps r k = fpAlpha r * cProx k +
      (1 - fpAlpha r) * fpGamma (√(∑ i, cProx i ^ 2)) (√(∑ i, cOrig i ^ 2)) eps * cOrig k := rfl

/-- At round `0`, `fpObjective` reduces purely to the proximity objective `cProx` (`0 < eps`). -/
theorem fpObjective_zero {N : ℕ} (cProx cOrig : Fin N → ℝ) {eps : ℝ} (_he : 0 < eps) :
    fpObjective cProx cOrig eps 0 = cProx := by ext k; simp [fpObjective_apply]

/-- Both blending weights in `fpObjective` are nonnegative (with the proximity weight strictly
positive) whenever `0 < eps`. -/
theorem fpObjective_nonneg_weights {N : ℕ} (cProx cOrig : Fin N → ℝ) {eps : ℝ}
    (he : 0 < eps) (r : ℕ) :
    0 < fpAlpha r ∧
      0 ≤ (1 - fpAlpha r) * fpGamma (√(∑ i, cProx i ^ 2)) (√(∑ i, cOrig i ^ 2)) eps :=
  ⟨fpAlpha_pos r, mul_nonneg (sub_nonneg.mpr (fpAlpha_le_one r))
    (fpGamma_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity))⟩

/-- Every nonnegative, sum-to-one SOS2 target `wBar : Fin (T + 1) → ℝ` has peak coordinate at
least `1 / 2`, so its simplex proximity minimum is at most `-1 / 2`. -/
theorem fpProximity_sos2_peak_ge_half {T : ℕ} (wBar : Fin (T + 1) → ℝ)
    (hwBar_nn : ∀ i, 0 ≤ wBar i) (hwBar_sum : ∑ i, wBar i = 1)
    (hwBar_sos : Optimization.IsSos2 wBar) :
    (1 / 2 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty wBar := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty wBar
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have h0 : wBar 0 = 1 := by simpa using hwBar_sum
    linarith [Finset.le_sup' wBar (Finset.mem_univ (0 : Fin 1))]
  · obtain ⟨k, hk⟩ := hwBar_sos.exists_adjacent_support hT hwBar_nn
    have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
    have hpair : wBar k.castSucc + wBar k.succ = 1 := by
      have hpt : (fun i : Fin (T + 1) ↦ wBar i) =
          fun i ↦ (if i = k.castSucc then wBar k.castSucc else 0) +
            (if i = k.succ then wBar k.succ else 0) := by
        ext i
        by_cases h1 : i = k.castSucc
        · subst h1; simp [hne]
        · by_cases h2 : i = k.succ
          · subst h2; simp [h1]
          · simp [h1, h2, hk i h1 h2]
      rw [← hwBar_sum, hpt, Finset.sum_add_distrib]; simp
    linarith [Finset.le_sup' wBar (Finset.mem_univ k.castSucc),
      Finset.le_sup' wBar (Finset.mem_univ k.succ)]

/-- Simplex optimality of the feasibility-pump proximity objective: for any SOS2 target `wBar` on
the standard simplex, `-dotProduct wBar w` is bounded below on the simplex by
`-(Finset.univ.sup' Finset.univ_nonempty wBar)` and attains this minimum (at most `-1 / 2`) at an
SOS2 unit basis vector. -/
theorem fpProximity_simplex_optimality {T : ℕ} (wBar : Fin (T + 1) → ℝ)
    (hwBar_nn : ∀ i, 0 ≤ wBar i) (hwBar_sum : ∑ i, wBar i = 1)
    (hwBar_sos : Optimization.IsSos2 wBar) :
    (∀ w : Fin (T + 1) → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      -(Finset.univ.sup' Finset.univ_nonempty wBar) ≤ -dotProduct wBar w) ∧
    (∃ wStar : Fin (T + 1) → ℝ,
      (∀ i, 0 ≤ wStar i) ∧ (∑ i, wStar i = 1) ∧ Optimization.IsSos2 wStar ∧
      -dotProduct wBar wStar = -(Finset.univ.sup' Finset.univ_nonempty wBar) ∧
      -dotProduct wBar wStar ≤ -(1 / 2 : ℝ)) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty wBar
  refine ⟨fun w hw_nn hw_sum ↦ ?_, ?_⟩
  · have hdot : dotProduct wBar w ≤ M := by
      rw [dotProduct]
      calc ∑ i : Fin (T + 1), wBar i * w i
          ≤ ∑ i : Fin (T + 1), M * w i :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (Finset.le_sup' wBar (Finset.mem_univ i)) (hw_nn i)
        _ = M * ∑ i : Fin (T + 1), w i := (Finset.mul_sum Finset.univ w M).symm
        _ = M := by rw [hw_sum, mul_one]
    linarith
  · obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty wBar
    have hdot : dotProduct wBar (fun i ↦ if i = iStar then (1 : ℝ) else 0) = M := by
      rw [dotProduct]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hiStar.symm
    have hhalf := fpProximity_sos2_peak_ge_half wBar hwBar_nn hwBar_sum hwBar_sos
    refine ⟨fun i ↦ if i = iStar then (1 : ℝ) else 0, fun i ↦ ?_, ?_,
      Optimization.isSos2_single iStar, by linarith, by linarith⟩
    · dsimp only; split_ifs <;> norm_num
    · simp

end BatchedFeasibilityPump

/-! ### 3. Evaluation Metrics and Batch-Saturation Sizing -/

section MetricsAndBatchSizing

/-- Effective optimality predicate (`Eff-Opt`): `z` lies within `1%` relative tolerance of
reference objective `zRef`, normalized by `max 1 |zRef|`. -/
@[expose] def isEffOpt (z zRef : ℝ) : Prop := |z - zRef| / max 1 |zRef| ≤ (1 : ℝ) / 100

lemma isEffOpt_def (z zRef : ℝ) :
    isEffOpt z zRef = (|z - zRef| / max 1 |zRef| ≤ (1 : ℝ) / 100) := rfl
@[simp, grind =] lemma isEffOpt_iff (z zRef : ℝ) :
    isEffOpt z zRef ↔ |z - zRef| / max 1 |zRef| ≤ (1 : ℝ) / 100 := Iff.rfl

/-- Multiplicative form of `isEffOpt`. -/
theorem isEffOpt_iff_mul_le (z zRef : ℝ) :
    isEffOpt z zRef ↔ |z - zRef| ≤ ((1 : ℝ) / 100) * max 1 |zRef| := by
  rw [isEffOpt_iff, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) |zRef|))]

/-- Reflexivity of `isEffOpt`. -/
theorem isEffOpt_self (zRef : ℝ) : isEffOpt zRef zRef := by
  rw [isEffOpt_iff, sub_self, abs_zero, zero_div]; norm_num

/-- Shifted geometric mean of runtime vector `t : Fin n → ℝ` with shift parameter `s`. -/
@[expose] noncomputable def shiftedGeoMean {n : ℕ} (s : ℝ) (t : Fin n → ℝ) : ℝ :=
  Real.exp ((∑ i : Fin n, Real.log (t i + s)) / n) - s

lemma shiftedGeoMean_def {n : ℕ} (s : ℝ) (t : Fin n → ℝ) :
    shiftedGeoMean s t = Real.exp ((∑ i : Fin n, Real.log (t i + s)) / n) - s := rfl
@[simp, grind =] lemma shiftedGeoMean_apply {n : ℕ} (s : ℝ) (t : Fin n → ℝ) :
    shiftedGeoMean s t = Real.exp ((∑ i : Fin n, Real.log (t i + s)) / n) - s := rfl

/-- On a constant runtime vector `fun _ ↦ c` with `1 ≤ n` and `0 < c + s`, `shiftedGeoMean`
returns `c`. -/
theorem shiftedGeoMean_const {n : ℕ} (hn : 1 ≤ n) (s c : ℝ) (hcs : 0 < c + s) :
    shiftedGeoMean s (fun _ : Fin n ↦ c) = c := by
  rw [shiftedGeoMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.exp_log hcs]
  exact add_sub_cancel_right c s

/-- Nonnegativity of `shiftedGeoMean` for nonnegative runtimes `0 ≤ t i` (`1 ≤ n`, `0 < s`). -/
theorem shiftedGeoMean_nonneg {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s)
    {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) : 0 ≤ shiftedGeoMean s t := by
  rw [shiftedGeoMean_apply, sub_nonneg]
  have hsum : (n : ℝ) * Real.log s ≤ ∑ i : Fin n, Real.log (t i + s) := by
    calc (n : ℝ) * Real.log s = ∑ _ : Fin n, Real.log s := by simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, Real.log (t i + s) :=
          Finset.sum_le_sum fun i _ ↦ Real.log_le_log hs (by linarith [ht i])
  have hdiv : Real.log s ≤ (∑ i : Fin n, Real.log (t i + s)) / n :=
    (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)
  calc s = Real.exp (Real.log s) := (Real.exp_log hs).symm
    _ ≤ Real.exp ((∑ i : Fin n, Real.log (t i + s)) / n) := Real.exp_le_exp.mpr hdiv

/-- Pointwise monotonicity of `shiftedGeoMean` when `1 ≤ n` and `0 < t₁ i + s` for all `i`. -/
theorem shiftedGeoMean_mono {n : ℕ} (_hn : 1 ≤ n) (s : ℝ) {t₁ t₂ : Fin n → ℝ}
    (ht₁ : ∀ i, 0 < t₁ i + s) (hle : ∀ i, t₁ i ≤ t₂ i) :
    shiftedGeoMean s t₁ ≤ shiftedGeoMean s t₂ := by
  rw [shiftedGeoMean_apply, shiftedGeoMean_apply]
  exact sub_le_sub_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ ↦ Real.log_le_log (ht₁ i) (by linarith [hle i]))
    (Nat.cast_nonneg n))) s

/-- Geometric mean of per-instance speedup ratios `a i / b i`. -/
@[expose] noncomputable def geoSpeedup {n : ℕ} (a b : Fin n → ℝ) : ℝ :=
  Real.exp ((∑ i : Fin n, Real.log (a i / b i)) / n)

lemma geoSpeedup_def {n : ℕ} (a b : Fin n → ℝ) :
    geoSpeedup a b = Real.exp ((∑ i : Fin n, Real.log (a i / b i)) / n) := rfl
@[simp, grind =] lemma geoSpeedup_apply {n : ℕ} (a b : Fin n → ℝ) :
    geoSpeedup a b = Real.exp ((∑ i : Fin n, Real.log (a i / b i)) / n) := rfl

/-- Strict positivity of `geoSpeedup` for `1 ≤ n` and positive runtimes. -/
theorem geoSpeedup_pos {n : ℕ} (_hn : 1 ≤ n) {a b : Fin n → ℝ}
    (_ha : ∀ i, 0 < a i) (_hb : ∀ i, 0 < b i) : 0 < geoSpeedup a b := Real.exp_pos _

/-- Reciprocal symmetry `geoSpeedup a b * geoSpeedup b a = 1` for positive runtimes. -/
theorem geoSpeedup_mul_symm {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : geoSpeedup a b * geoSpeedup b a = 1 := by
  rw [geoSpeedup_apply, geoSpeedup_apply, ← Real.exp_add]
  have hzero : ∑ i : Fin n, (Real.log (a i / b i) + Real.log (b i / a i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [Real.log_div (ha i).ne' (hb i).ne', Real.log_div (hb i).ne' (ha i).ne']; ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ((∑ i : Fin n, Real.log (a i / b i)) / n +
      (∑ i : Fin n, Real.log (b i / a i)) / n) * n = 0 := by
    rw [add_mul, div_mul_cancel₀ _ hn0, div_mul_cancel₀ _ hn0, ← Finset.sum_add_distrib, hzero]
  rw [(mul_eq_zero.mp hmul).resolve_right hn0, Real.exp_zero]

/-- Multi-level preemptive branching depth `⌈log₂((9 / 10) * B / max 1 q)⌉` used to saturate
a GPU batch of capacity `B` when the active queue has size `q`. -/
@[expose] noncomputable def splitDepth (B q : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 ((9 / 10 : ℝ) * B / max 1 q))

lemma splitDepth_def (B q : ℕ) :
    splitDepth B q = Nat.ceil (Real.logb 2 ((9 / 10 : ℝ) * B / max 1 q)) := rfl
@[simp, grind =] lemma splitDepth_apply (B q : ℕ) :
    splitDepth B q = Nat.ceil (Real.logb 2 ((9 / 10 : ℝ) * B / max 1 q)) := rfl

/-- Positivity of `splitDepth B q` whenever `max 1 q < (9 / 10) * B`. -/
theorem splitDepth_pos {B q : ℕ} (hq : max (1 : ℝ) q < (9 / 10 : ℝ) * B) :
    1 ≤ splitDepth B q := by
  simp only [splitDepth_apply, Nat.cast_max, Nat.cast_one]
  have hm_pos : (0 : ℝ) < max (1 : ℝ) q := lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) q)
  exact Nat.ceil_pos.mpr (Real.logb_pos (by norm_num) ((one_lt_div hm_pos).mpr hq))

/-- Batch saturation guarantee: expanding `q` seed nodes by `splitDepth B q` levels produces at
least `(9 / 10) * B` leaves whenever `1 ≤ q < (9 / 10) * B`. -/
theorem splitDepth_batch_saturation {B q : ℕ} (hq : (q : ℝ) < (9 / 10 : ℝ) * B) (hq1 : 1 ≤ q) :
    (9 / 10 : ℝ) * B ≤ (q : ℝ) * (2 : ℝ) ^ splitDepth B q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hm_eq : max (1 : ℝ) q = q := max_eq_right (Nat.one_le_cast.mpr hq1)
  have hr_pos : 0 < (9 / 10 : ℝ) * B / max (1 : ℝ) q := by
    rw [hm_eq]; exact div_pos (by linarith) hq_pos
  have hceil : Real.logb 2 ((9 / 10 : ℝ) * B / max (1 : ℝ) q) ≤ splitDepth B q := by
    simpa only [splitDepth_apply, Nat.cast_max, Nat.cast_one] using
      Nat.le_ceil (Real.logb 2 ((9 / 10 : ℝ) * B / max (1 : ℝ) q))
  have hrpow : (2 : ℝ) ^ Real.logb 2 ((9 / 10 : ℝ) * B / max (1 : ℝ) q) ≤
      (2 : ℝ) ^ (splitDepth B q : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
  rw [Real.rpow_logb (by norm_num) (by norm_num) hr_pos, Real.rpow_natCast, hm_eq] at hrpow
  rw [mul_comm (q : ℝ)]; exact (div_le_iff₀ hq_pos).mp hrpow

/-- Ceiling upper bound on `splitDepth B q` and generated leaf count when
`max 1 q ≤ (9 / 10) * B`. -/
theorem splitDepth_upper_bound {B q : ℕ} (hq : max (1 : ℝ) q ≤ (9 / 10 : ℝ) * B) :
    (splitDepth B q : ℝ) < Real.logb 2 ((9 / 10 : ℝ) * B / max (1 : ℝ) q) + 1 ∧
      (2 : ℝ) ^ splitDepth B q < 2 * ((9 / 10 : ℝ) * B / max (1 : ℝ) q) := by
  have hm_pos : (0 : ℝ) < max (1 : ℝ) q := lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) q)
  have h1 : 1 ≤ (9 / 10 : ℝ) * B / max (1 : ℝ) q := (one_le_div hm_pos).mpr hq
  have hr_pos : 0 < (9 / 10 : ℝ) * B / max (1 : ℝ) q := lt_of_lt_of_le zero_lt_one h1
  have hlt : (splitDepth B q : ℝ) < Real.logb 2 ((9 / 10 : ℝ) * B / max (1 : ℝ) q) + 1 := by
    simpa only [splitDepth_apply, Nat.cast_max, Nat.cast_one] using
      Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) h1)
  refine ⟨hlt, ?_⟩
  have hrpow : (2 : ℝ) ^ (splitDepth B q : ℝ) <
      (2 : ℝ) ^ (Real.logb 2 ((9 / 10 : ℝ) * B / max (1 : ℝ) q) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hr_pos, Real.rpow_one] at hrpow
  linarith

/-- Memory-capped adaptive batch size update `min (2 * B) ⌊(mTarget / mUsed) * B⌋`. -/
@[expose] noncomputable def nextBatchSize (B : ℕ) (mTarget mUsed : ℝ) : ℕ :=
  min (2 * B) (Nat.floor ((mTarget / mUsed) * B))

lemma nextBatchSize_def (B : ℕ) (mTarget mUsed : ℝ) :
    nextBatchSize B mTarget mUsed = min (2 * B) (Nat.floor ((mTarget / mUsed) * B)) := rfl
@[simp, grind =] lemma nextBatchSize_apply (B : ℕ) (mTarget mUsed : ℝ) :
    nextBatchSize B mTarget mUsed = min (2 * B) (Nat.floor ((mTarget / mUsed) * B)) := rfl

/-- Growth cap: `nextBatchSize B mTarget mUsed ≤ 2 * B` when `0 < mUsed` and `0 ≤ mTarget`. -/
theorem nextBatchSize_le_two_mul (B : ℕ) {mTarget mUsed : ℝ}
    (_hmUsed : 0 < mUsed) (_hmTarget : 0 ≤ mTarget) :
    nextBatchSize B mTarget mUsed ≤ 2 * B := Nat.min_le_left _ _

/-- Memory safety bound: `(nextBatchSize B mTarget mUsed : ℝ) * mUsed ≤ mTarget * B` whenever
`0 < mUsed` and `0 ≤ mTarget`. -/
theorem nextBatchSize_mul_le {B : ℕ} {mTarget mUsed : ℝ}
    (hmUsed : 0 < mUsed) (hmTarget : 0 ≤ mTarget) :
    (nextBatchSize B mTarget mUsed : ℝ) * mUsed ≤ mTarget * B := by
  have hle_floor : (nextBatchSize B mTarget mUsed : ℝ) ≤
      (Nat.floor ((mTarget / mUsed) * B) : ℝ) := Nat.cast_le.mpr (Nat.min_le_right _ _)
  have hfloor : (Nat.floor ((mTarget / mUsed) * B) : ℝ) ≤ (mTarget / mUsed) * B :=
    Nat.floor_le (mul_nonneg (div_nonneg hmTarget hmUsed.le) (Nat.cast_nonneg B))
  have hmul : (nextBatchSize B mTarget mUsed : ℝ) * mUsed ≤ ((mTarget / mUsed) * B) * mUsed :=
    mul_le_mul_of_nonneg_right (hle_floor.trans hfloor) hmUsed.le
  calc (nextBatchSize B mTarget mUsed : ℝ) * mUsed
      ≤ ((mTarget / mUsed) * B) * mUsed := hmul
    _ = mTarget * B := by rw [mul_right_comm, div_mul_cancel₀ _ hmUsed.ne']

end MetricsAndBatchSizing

/-! ### 4. Intended-Domain Non-Vacuity and Numerical Witnesses -/

section Witnesses

/-- Fractional root LP relaxation solution on `witnessTentProblem` (`x₀ = 1`, `z₀ = 0`,
`λ = ![1 / 2, 0, 1 / 2]`), which is LP-relaxation feasible yet violates SOS2. -/
@[expose] noncomputable def witnessFracRootSol : PwlSolution witnessTentProblem where
  x := ![1]
  z := ![0]
  lam := fun _ ↦ ![1 / 2, 0, 1 / 2]

private lemma wtp_c : witnessTentProblem.c = ![0] := rfl
private lemma wtp_e : witnessTentProblem.e = ![1] := rfl
private lemma wtp_A : witnessTentProblem.A = ![![1], ![-1]] := rfl
private lemma wtp_G : witnessTentProblem.G = 0 := rfl
private lemma wtp_b : witnessTentProblem.b = ![1, -1] := rfl
private lemma wtp_lx : witnessTentProblem.lx = ![0] := rfl
private lemma wtp_ux : witnessTentProblem.ux = ![2] := rfl
private lemma wtp_seg : witnessTentProblem.segCount = fun _ ↦ 2 := rfl
private lemma wtp_bp : witnessTentProblem.breakpoints = fun _ ↦ ![0, 1, 2] := rfl
private lemma wtp_nv (i : Fin 3) :
    witnessTentProblem.nodeVal 0 i = (![0, 1, 0] : Fin 3 → ℝ) i := by
  fin_cases i <;> [change 1 - |(0 : ℝ) - 1| = 0; change 1 - |(1 : ℝ) - 1| = 1;
    change 1 - |(2 : ℝ) - 1| = 0] <;> norm_num

/-- Repairing `witnessFracRootSol` at `BabNode.root witnessTentProblem` recovers an SOS2-feasible
and globally PWL-feasible incumbent `(1, 1)` with objective `1`. -/
theorem witnessTentProblem_repair_root_lp :
    let root := BabNode.root witnessTentProblem
    have hStrict : ∀ j : Fin 1, root.lower j < root.upper j := fun j ↦ by
      rw [Fin.eq_zero j, BabNode.root_lower, BabNode.root_upper, wtp_seg]; decide
    let repaired := repairSolution witnessTentProblem root witnessFracRootSol hStrict
    ¬ Optimization.IsSos2 (witnessFracRootSol.lam 0) ∧
      root.IsLpRelaxFeasible witnessFracRootSol ∧
      witnessTentProblem.objective witnessFracRootSol = 0 ∧
      (∀ j : Fin 1, Optimization.IsSos2 (repaired.lam j)) ∧
      witnessTentProblem.IsConvexLinkFeasible repaired ∧
      root.IsIntervalFeasible repaired ∧
      witnessTentProblem.IsLinearBoxFeasible repaired ∧
      root.IsSubproblemFeasible repaired ∧
      witnessTentProblem.IsSos2Feasible repaired ∧
      repaired.x 0 = 1 ∧ repaired.z 0 = 1 ∧
      witnessTentProblem.objective repaired = 1 := by
  intro root hStrict repaired
  have hnot_sos : ¬ Optimization.IsSos2 (witnessFracRootSol.lam 0) := by
    intro hsos
    have hadj := hsos (0 : Fin 3) (2 : Fin 3) (by norm_num [witnessFracRootSol])
      (by norm_num [witnessFracRootSol]) (Fin.ne_of_lt (by decide))
    simp at hadj
  have hlp : root.IsLpRelaxFeasible witnessFracRootSol := by
    refine ⟨⟨fun r ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ?_,
      fun j ↦ Optimization.isSupportedInInterval_zero_self _⟩
    · rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
        wtp_A, wtp_G, wtp_b]; fin_cases r <;> simp [witnessFracRootSol]
    · fin_cases i; rw [wtp_lx, wtp_ux]; simp [witnessFracRootSol]
    · obtain ⟨j, hj⟩ := j; have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨fun i ↦ ?_, ?_, ?_⟩
      · exact (by intro k; fin_cases k <;> norm_num :
          ∀ k : Fin 3, 0 ≤ (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) k) i
      · change ∑ i : Fin 3, (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) i = 1
        rw [Fin.sum_univ_three]; norm_num
      · rw [Optimization.pwlEval_apply]
        change (∑ i : Fin 3, witnessTentProblem.breakpoints 0 i *
              (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) i,
            ∑ i : Fin 3, witnessTentProblem.nodeVal 0 i *
              (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) i) =
          (witnessFracRootSol.x 0, witnessFracRootSol.z 0)
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [wtp_bp, wtp_nv]; norm_num [witnessFracRootSol]
  have hobj_frac : witnessTentProblem.objective witnessFracRootSol = 0 := by
    rw [PwlProblem.objective_apply, dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
      wtp_c, wtp_e]; simp [witnessFracRootSol]
  have hclip1 : repairClipX witnessTentProblem root witnessFracRootSol 0 = 1 := by
    rw [repairClipX_apply,
      show witnessTentProblem.breakpoints 0 ⟨root.lower 0, by decide⟩ = 0 from rfl,
      show witnessTentProblem.breakpoints 0 ⟨root.upper 0, by decide⟩ = 2 from rfl,
      show witnessFracRootSol.x (Fin.castLE witnessTentProblem.hJn 0) = 1 from rfl,
      Optimization.clampToInterval_eq_self (by norm_num)]
  have hk0 : repairSegmentIndex witnessTentProblem root witnessFracRootSol hStrict 0 =
      ⟨0, by decide⟩ := by
    refine Optimization.sos2RepairIndex_eq_of_lt_of_le (witnessTentProblem.hMono 0).monotone
      0 2 (by decide) (by decide) _ ⟨0, by decide⟩ (by decide) (by decide) ?_ ?_
    · have hlo :
          witnessTentProblem.breakpoints 0
            (⟨0, by decide⟩ : Fin (witnessTentProblem.segCount 0)).castSucc = 0 := rfl
      have hclip' : Optimization.clampToInterval
          (witnessTentProblem.breakpoints 0 ⟨0, by decide⟩)
          (witnessTentProblem.breakpoints 0 ⟨2, by decide⟩)
          (witnessFracRootSol.x (Fin.castLE witnessTentProblem.hJn 0)) = 1 := hclip1
      change witnessTentProblem.breakpoints 0
          (⟨0, by decide⟩ : Fin (witnessTentProblem.segCount 0)).castSucc <
        Optimization.clampToInterval
          (witnessTentProblem.breakpoints 0 ⟨0, by decide⟩)
          (witnessTentProblem.breakpoints 0 ⟨2, by decide⟩)
          (witnessFracRootSol.x (Fin.castLE witnessTentProblem.hJn 0))
      rw [hlo, hclip']
      norm_num
    · have hhi :
          witnessTentProblem.breakpoints 0
            (⟨0, by decide⟩ : Fin (witnessTentProblem.segCount 0)).succ = 1 := rfl
      have hclip' : Optimization.clampToInterval
          (witnessTentProblem.breakpoints 0 ⟨0, by decide⟩)
          (witnessTentProblem.breakpoints 0 ⟨2, by decide⟩)
          (witnessFracRootSol.x (Fin.castLE witnessTentProblem.hJn 0)) = 1 := hclip1
      change Optimization.clampToInterval
          (witnessTentProblem.breakpoints 0 ⟨0, by decide⟩)
          (witnessTentProblem.breakpoints 0 ⟨2, by decide⟩)
          (witnessFracRootSol.x (Fin.castLE witnessTentProblem.hJn 0)) ≤
        witnessTentProblem.breakpoints 0
          (⟨0, by decide⟩ : Fin (witnessTentProblem.segCount 0)).succ
      rw [hhi, hclip']
  have hrx : repaired.x 0 = 1 :=
    (repairSolution_x_castLE witnessTentProblem root witnessFracRootSol hStrict 0).trans hclip1
  have hrz : repaired.z 0 = 1 := by
    change (Optimization.pwlEval (witnessTentProblem.breakpoints 0) (witnessTentProblem.nodeVal 0)
      (repairLam witnessTentProblem root witnessFracRootSol hStrict 0)).2 = 1
    rw [repairLam_apply, hk0, hclip1, Optimization.pwlEval_apply]
    have hlam1 : Optimization.sos2RepairWeights (witnessTentProblem.breakpoints 0)
        ⟨0, by decide⟩ (1 : ℝ) = ![0, 1, 0] := by
      have hseg : witnessTentProblem.segCount 0 = 2 := rfl
      have h0 : witnessTentProblem.breakpoints 0
          (⟨0, by decide⟩ : Fin (witnessTentProblem.segCount 0)).castSucc = 0 := rfl
      have h1 : witnessTentProblem.breakpoints 0
          (⟨0, by decide⟩ : Fin (witnessTentProblem.segCount 0)).succ = 1 := rfl
      ext ⟨i, hi⟩
      rw [Optimization.sos2RepairWeights_apply, h0, h1]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · norm_num
      · simp [Fin.ext_iff]; rfl
      · simp [Fin.ext_iff]; rfl
    change ∑ i : Fin 3, witnessTentProblem.nodeVal 0 i *
      Optimization.sos2RepairWeights (witnessTentProblem.breakpoints 0) ⟨0, by decide⟩ 1 i = 1
    rw [hlam1, Fin.sum_univ_three]; simp only [wtp_nv]; norm_num
  have hlin : witnessTentProblem.IsLinearBoxFeasible repaired := by
    refine ⟨fun r ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
        wtp_A, wtp_G, wtp_b]; fin_cases r <;> simp [hrx]
    · fin_cases i; rw [wtp_lx, wtp_ux]; simp [hrx]
  obtain ⟨hsub, hsos⟩ := isNodeSubproblemFeasible_repairSolution_of_linearBox
    witnessTentProblem root witnessFracRootSol hStrict hlin
  have hobj_rep : witnessTentProblem.objective repaired = 1 := by
    rw [PwlProblem.objective_apply, dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
      wtp_c, wtp_e]; simp [hrz]
  exact ⟨hnot_sos, hlp, hobj_frac, isSos2_repairSolution _ _ _ hStrict,
    isConvexLinkFeasible_repairSolution _ _ _ hStrict,
    isSupportedInInterval_repairSolution _ _ _ hStrict, hlin, hsub, hsos, hrx, hrz, hobj_rep⟩

/-- Numerical verification of batch-saturation split depth (`splitDepth 64 1 = 6` achieving
`64 ≥ 57.6`) and memory-capped adaptive batch sizing
(`nextBatchSize 32 (85 / 100 * 96) 24 = 64`). -/
theorem witnessBatching_calculations :
    splitDepth 64 1 = 6 ∧ (9 / 10 : ℝ) * 64 ≤ (1 : ℝ) * (2 : ℝ) ^ splitDepth 64 1 ∧
      nextBatchSize 32 ((85 / 100 : ℝ) * 96) 24 = 64 := by
  have hlog_lo : (5 : ℝ) < Real.logb 2 (288 / 5) :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hdepth : splitDepth 64 1 = 6 := by
    rw [splitDepth_apply, show (9 / 10 : ℝ) * ((64 : ℕ) : ℝ) / ((max 1 1 : ℕ) : ℝ) = 288 / 5
      from by norm_num, Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by simpa using hlog_lo,
      (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).mpr (by norm_num)⟩
  have hfloor : Nat.floor ((((85 / 100 : ℝ) * 96) / 24) * ((32 : ℕ) : ℝ)) = 108 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  exact ⟨hdepth, by rw [hdepth]; norm_num, by rw [nextBatchSize_apply, hfloor]; norm_num⟩

end Witnesses

end Papers.arxiv_2608_28988
