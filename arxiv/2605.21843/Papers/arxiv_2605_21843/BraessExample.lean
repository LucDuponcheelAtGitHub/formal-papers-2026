module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debojjal Bagchi, Stephen D. Boyles,
   "Spectral analysis of the logit mapping and implications for stochastic user equilibrium
   algorithms", arXiv:2605.21843 (v2), https://arxiv.org/abs/2605.21843v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21843.GapFunctions
public import Papers.arxiv_2605_21843.GMRESNewton

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Worked Example on the Braess Network and Joint Algorithm Synthesis

Formalizes Appendix A of Bagchi and Boyles (`arXiv:2605.21843v2`) on the 5-link, single-OD,
3-path Braess network with total demand `6` and logit dispersion `theta = 1`, verifying the
closed-form path costs, Jacobian blocks (`C'`, `P'`, `H'_h`, `H'_p`, `S`, `K`), exact spectrum of
the reduced Jacobian `K(h^k)` at the sample iterate `h^k = (2, 2, 2)^T`, null space and
singularity of the full residual Jacobian `F'(h^k)`, closed-form inverse `(I - K(h^k))⁻¹`,
reduced Newton step `δ^k`, demand-preserving uniqueness, updated iterate `h^{k+1}`, updated path
costs `c(h^{k+1})`, strict single-step residual norm contraction `‖F(h^{k+1})‖ < (1 / 10) *
‖F(h^k)‖`, and joint non-vacuity of all equilibrium, `MSA`, `MSA-ACS`, reduced Newton, `GMRES`,
and `BB-Newton` convergence theorems under standard Lean axioms.

## Main declarations

- **Braess network**: `braessNetwork`, `braessNetwork_pathCost_apply`.
- **Sample iterate and spectrum**: `braessSampleFlow`, `braessSampleFlow_mem_feasibleSet`,
  `braessSampleFlow_mem_posUsedLinkFlowSet`, `braessNetwork_pathCost_sample`,
  `braessNetwork_pathCostJac_of_mem_nonnegLinkFlowSet`, `braessNetwork_pathCostJac_sample`,
  `braessNetwork_logitProb_sample`, `braessNetwork_logitProbJac_sample`,
  `braessNetwork_targetFlowJacH_sample`, `braessNetwork_targetFlowJacP_sample`,
  `braessNetwork_probCovarianceMatrix_sample`, `braessNetwork_ones_vecMul_probCovarianceMatrix`,
  `braessNetwork_reducedJac_sample`, `braessNetwork_spectrum_reducedJac_sample`,
  `braessNetwork_reducedJac_eigenvalues`, `braessNetwork_minEigenvalueReducedJac_sample`.
- **Newton system, inverse, and residual contraction**: `braessNetwork_residualMapJac_sample`,
  `braessNetwork_ones_vecMul_residualMapJac`, `braessNetwork_det_residualMapJac_eq_zero`,
  `braessNullDir`, `braessNetwork_residualMapJac_mulVec_eq_zero_iff`,
  `braessNetwork_sum_ne_zero_of_nullspace`, `braessNetwork_inv_one_sub_reducedJac_sample`,
  `braessNetwork_residualMap_sample`, `braessReducedNewtonStep`, `braessNetwork_fullNewtonStep_iff`,
  `braessNetwork_reducedNewtonStep_sample`, `braessNetwork_reducedNewtonStep_eq`,
  `braessNextFlow`, `braessNextFlow_eq`, `braessNextFlow_mem_feasibleSet`,
  `braessNetwork_pathCost_next`, `braessNetwork_norm_residualMap_next_lt`.
- **Joint equilibrium, regularity, and algorithm convergence witnesses**:
  `exists_braessNetwork_sue_and_regularity`, `exists_braessNetwork_algorithms_convergence`.

## Source correspondence

- `assignment_paper.tex` (`arXiv:2605.21843v2`):
  - `\label{app:braess}`, `\label{fig:braess_network}`: `braessNetwork`,
    `braessNetwork_pathCost_apply`, `exists_braessNetwork_sue_and_regularity`,
    `exists_braessNetwork_algorithms_convergence`.
  - `\label{app:braess_jacob}`: `braessSampleFlow` through
    `braessNetwork_minEigenvalueReducedJac_sample`.
  - `\label{app:braess_newton}`: `braessNetwork_residualMapJac_sample` through
    `braessNetwork_norm_residualMap_next_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_21843

open Set
open scoped Matrix NNReal

/-! ### 1. Braess Network Definition and Path Cost Formulas -/

/-- The 5-link, single-OD, 3-path Braess network (`0 = OA`, `1 = OB`, `2 = AD`, `3 = BD`,
`4 = AB`; `0 = O-A-D`, `1 = O-B-D`, `2 = O-A-B-D`) with demand `6` and `theta = 1`. -/
def braessNetwork : LogitNetwork (Fin 5) Unit (Fin 3) where
  odOfPath := fun _ ↦ ()
  odNonempty := fun _ ↦ ⟨0, rfl⟩
  usesLink
    | 0, 0 | 2, 0 => true
    | 1, 1 | 3, 1 => true
    | 0, 2 | 3, 2 | 4, 2 => true
    | _, _ => false
  demand := fun _ ↦ 6
  demand_nonneg := fun _ ↦ by norm_num
  theta := 1
  theta_pos := zero_lt_one
  linkCost
    | 0 => fun a ↦ a
    | 1 => fun _ ↦ 5
    | 2 => fun _ ↦ 5
    | 3 => fun a ↦ a
    | 4 => fun _ ↦ 0
  contDiffOn_linkCost l := by
    fin_cases l <;> dsimp only <;>
      [exact contDiffOn_id; exact contDiffOn_const; exact contDiffOn_const;
        exact contDiffOn_id; exact contDiffOn_const]
  monotoneOn_linkCost l := by
    fin_cases l <;> dsimp only <;>
      [exact monotone_id.monotoneOn _; exact monotone_const.monotoneOn _;
        exact monotone_const.monotoneOn _; exact monotone_id.monotoneOn _;
        exact monotone_const.monotoneOn _]

@[simp] lemma braessNetwork_odOfPath (i : Fin 3) : braessNetwork.odOfPath i = () := rfl
@[simp] lemma braessNetwork_demand (r : Unit) : braessNetwork.demand r = 6 := rfl
@[simp] lemma braessNetwork_theta : braessNetwork.theta = 1 := rfl

private lemma braess_filter_od (r : Unit) :
    Finset.univ.filter (fun i : Fin 3 ↦ braessNetwork.odOfPath i = r) = Finset.univ := by
  ext i; simp [Subsingleton.elim () r]

private lemma braessNetwork_odPathFlowSum_eq (h : EuclideanSpace ℝ (Fin 3)) (r : Unit) :
    braessNetwork.odPathFlowSum h r = h 0 + h 1 + h 2 := by
  rw [LogitNetwork.odPathFlowSum_def, braess_filter_od r, Fin.sum_univ_three]

private lemma braessNetwork_linkFlow_eq (h : EuclideanSpace ℝ (Fin 3)) :
    braessNetwork.linkFlow h 0 = h 0 + h 2 ∧ braessNetwork.linkFlow h 1 = h 1 ∧
    braessNetwork.linkFlow h 2 = h 0 ∧ braessNetwork.linkFlow h 3 = h 1 + h 2 ∧
    braessNetwork.linkFlow h 4 = h 2 := by
  simp only [LogitNetwork.linkFlow_apply, Fin.sum_univ_three, braessNetwork, ↓reduceIte,
    Bool.false_eq_true]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Explicit path cost formulas `c_0(h) = (h_0 + h_2) + 5`, `c_1(h) = 5 + (h_1 + h_2)`, and
`c_2(h) = (h_0 + h_2) + (h_1 + h_2)` on `braessNetwork`. -/
theorem braessNetwork_pathCost_apply (h : EuclideanSpace ℝ (Fin 3)) :
    braessNetwork.pathCost h 0 = (h 0 + h 2) + 5 ∧
    braessNetwork.pathCost h 1 = 5 + (h 1 + h 2) ∧
    braessNetwork.pathCost h 2 = (h 0 + h 2) + (h 1 + h 2) := by
  obtain ⟨hl0, _, _, hl3, _⟩ := braessNetwork_linkFlow_eq h
  simp only [LogitNetwork.pathCost_apply, Fin.sum_univ_five, hl0, hl3]
  simp only [braessNetwork, ↓reduceIte, Bool.false_eq_true]
  refine ⟨by ring, by ring, by ring⟩

/-! ### 2. Sample Iterate `h^k = (2, 2, 2)^T` and Jacobian Spectrum -/

private lemma two_add_exp_one_pos : 0 < 2 + Real.exp 1 := by positivity
private lemma eight_add_exp_one_pos : 0 < 8 + Real.exp 1 := by positivity
private lemma two_add_seven_exp_one_pos : 0 < 2 + 7 * Real.exp 1 := by positivity
private lemma quad_exp_one_pos : 0 < 4 + 10 * Real.exp 1 + Real.exp 1 ^ 2 := by positivity

/-- Uniform sample path flow iterate `h^k = (2, 2, 2)^T` on `braessNetwork`. -/
noncomputable def braessSampleFlow : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun _ : Fin 3 ↦ (2 : ℝ))

lemma braessSampleFlow_def :
    braessSampleFlow = WithLp.toLp 2 (fun _ : Fin 3 ↦ (2 : ℝ)) := rfl

@[simp] lemma braessSampleFlow_apply (i : Fin 3) : braessSampleFlow i = 2 := rfl

/-- The sample flow `braessSampleFlow = (2, 2, 2)^T` is feasible for `braessNetwork`. -/
theorem braessSampleFlow_mem_feasibleSet : braessSampleFlow ∈ braessNetwork.feasibleSet := by
  rw [LogitNetwork.mem_feasibleSet_iff, LogitNetwork.isFeasible_iff]
  refine ⟨fun _ ↦ by norm_num, fun r ↦ ?_⟩
  rw [braessNetwork_odPathFlowSum_eq]; norm_num

/-- The sample flow `braessSampleFlow = (2, 2, 2)^T` induces strictly positive flow on every link
used by `braessNetwork`. -/
theorem braessSampleFlow_mem_posUsedLinkFlowSet :
    braessSampleFlow ∈ braessNetwork.posUsedLinkFlowSet := by
  rw [LogitNetwork.mem_posUsedLinkFlowSet_iff]
  obtain ⟨hl0, hl1, hl2, hl3, hl4⟩ := braessNetwork_linkFlow_eq braessSampleFlow
  intro l _
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    [rw [hl0]; rw [hl1]; rw [hl2]; rw [hl3]; rw [hl4]] <;> norm_num

/-- At `braessSampleFlow = (2, 2, 2)^T`, the path cost vector equals `(9, 9, 8)^T`. -/
theorem braessNetwork_pathCost_sample :
    braessNetwork.pathCost braessSampleFlow = WithLp.toLp 2 ![(9 : ℝ), 9, 8] := by
  obtain ⟨hc0, hc1, hc2⟩ := braessNetwork_pathCost_apply braessSampleFlow
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] <;>
    [rw [hc0]; rw [hc1]; rw [hc2]] <;> norm_num

private lemma derivWithin_braessLinkCost {x : ℝ} (hx : 0 ≤ x) (l : Fin 5) :
    derivWithin (braessNetwork.linkCost l) (Set.Ici 0) x =
      match l with | 0 | 3 => 1 | 1 | 2 | 4 => 0 := by
  have hud : UniqueDiffWithinAt ℝ (Set.Ici 0) x := uniqueDiffOn_Ici 0 x hx
  fin_cases l <;> dsimp only [braessNetwork] <;>
    [exact (hasDerivWithinAt_id x (Set.Ici 0)).derivWithin hud;
      exact (hasDerivWithinAt_const x (Set.Ici 0) (5 : ℝ)).derivWithin hud;
      exact (hasDerivWithinAt_const x (Set.Ici 0) (5 : ℝ)).derivWithin hud;
      exact (hasDerivWithinAt_id x (Set.Ici 0)).derivWithin hud;
      exact (hasDerivWithinAt_const x (Set.Ici 0) (0 : ℝ)).derivWithin hud]

/-- For every `h ∈ braessNetwork.nonnegLinkFlowSet`, `J = C'(h)` has rows `(1, 0, 1)`,
`(0, 1, 1)`, and `(1, 1, 2)`. -/
theorem braessNetwork_pathCostJac_of_mem_nonnegLinkFlowSet {h : EuclideanSpace ℝ (Fin 3)}
    (hh : h ∈ braessNetwork.nonnegLinkFlowSet) :
    braessNetwork.pathCostJac h = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 2 := by
  ext i j
  rw [LogitNetwork.pathCostJac_apply, Fin.sum_univ_five,
    derivWithin_braessLinkCost (hh 0) 0, derivWithin_braessLinkCost (hh 1) 1,
    derivWithin_braessLinkCost (hh 2) 2, derivWithin_braessLinkCost (hh 3) 3,
    derivWithin_braessLinkCost (hh 4) 4]
  fin_cases i <;> fin_cases j <;> norm_num [braessNetwork]

/-- Path cost Jacobian `J = C'(h^k)` at `braessSampleFlow`, with rows `(1, 0, 1)`, `(0, 1, 1)`,
and `(1, 1, 2)`. -/
theorem braessNetwork_pathCostJac_sample :
    braessNetwork.pathCostJac braessSampleFlow = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 2 :=
  braessNetwork_pathCostJac_of_mem_nonnegLinkFlowSet
    (braessNetwork.feasibleSet_subset_nonnegLinkFlowSet braessSampleFlow_mem_feasibleSet)

/-- Logit path-choice probability vector `P(C(h^k)) = (1, 1, e)^T / (2 + e)` at
`braessSampleFlow`. -/
theorem braessNetwork_logitProb_sample :
    braessNetwork.logitProb (braessNetwork.pathCost braessSampleFlow) =
      WithLp.toLp 2
        ![1 / (2 + Real.exp 1), 1 / (2 + Real.exp 1), Real.exp 1 / (2 + Real.exp 1)] := by
  have hexp8 : Real.exp (-8 : ℝ) = Real.exp (-9 : ℝ) * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hsum : braessNetwork.odExpSum (braessNetwork.pathCost braessSampleFlow) () =
      Real.exp (-9 : ℝ) * (2 + Real.exp 1) := by
    rw [LogitNetwork.odExpSum_def, braess_filter_od (), Fin.sum_univ_three,
      braessNetwork_pathCost_sample, braessNetwork_theta]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, neg_one_mul, hexp8]
    ring
  have hexp9_ne : Real.exp (-9 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  ext i
  rw [LogitNetwork.logitProb_apply, braessNetwork_odOfPath, hsum, braessNetwork_pathCost_sample,
    braessNetwork_theta]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, neg_one_mul]
  · field_simp [hexp9_ne, hd_ne]
  · field_simp [hexp9_ne, hd_ne]
  · rw [hexp8]; field_simp [hexp9_ne, hd_ne]

/-- Logit choice-probability Jacobian `P'(C(h^k))` at `braessSampleFlow` (exact algebraic form of
`[[-0.17, 0.04, 0.12], [0.04, -0.17, 0.12], [0.12, 0.12, -0.24]]`). -/
theorem braessNetwork_logitProbJac_sample :
    braessNetwork.logitProbJac (braessNetwork.pathCost braessSampleFlow) =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => -((1 + Real.exp 1) / (2 + Real.exp 1) ^ 2)
        | 0, 1 => 1 / (2 + Real.exp 1) ^ 2
        | 0, 2 => Real.exp 1 / (2 + Real.exp 1) ^ 2
        | 1, 0 => 1 / (2 + Real.exp 1) ^ 2
        | 1, 1 => -((1 + Real.exp 1) / (2 + Real.exp 1) ^ 2)
        | 1, 2 => Real.exp 1 / (2 + Real.exp 1) ^ 2
        | 2, 0 => Real.exp 1 / (2 + Real.exp 1) ^ 2
        | 2, 1 => Real.exp 1 / (2 + Real.exp 1) ^ 2
        | 2, 2 => -(2 * Real.exp 1 / (2 + Real.exp 1) ^ 2) := by
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  ext i j
  rw [LogitNetwork.logitProbJac_apply, braessNetwork_odOfPath, ite_eq_left rfl,
    braessNetwork_theta, braessNetwork_logitProb_sample, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;>
    field_simp [hd_ne] <;> ring

/-- Partial Jacobian `H'_h(P(C(h^k)))` at `braessSampleFlow`, with constant rows equal to
`(1 / (2 + e), 1 / (2 + e), e / (2 + e))`. -/
theorem braessNetwork_targetFlowJacH_sample :
    braessNetwork.targetFlowJacH
        (braessNetwork.logitProb (braessNetwork.pathCost braessSampleFlow)) =
      Matrix.of fun i _ : Fin 3 ↦ match i with
        | 0 => 1 / (2 + Real.exp 1)
        | 1 => 1 / (2 + Real.exp 1)
        | 2 => Real.exp 1 / (2 + Real.exp 1) := by
  ext i j
  rw [LogitNetwork.targetFlowJacH_apply, braessNetwork_odOfPath, ite_eq_left rfl,
    braessNetwork_logitProb_sample, Matrix.of_apply]
  fin_cases i <;> rfl

/-- Partial Jacobian `H'_p(h^k) = 6 I` at `braessSampleFlow`. -/
theorem braessNetwork_targetFlowJacP_sample :
    braessNetwork.targetFlowJacP braessSampleFlow = (6 : ℝ) • 1 := by
  ext i j
  rw [LogitNetwork.targetFlowJacP_apply, braessNetwork_odOfPath, braessNetwork_odPathFlowSum_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, braessSampleFlow_apply] <;>
    norm_num

/-- Probability covariance matrix `S(h^k) = -H'_p(h^k) P'(C(h^k))` at `braessSampleFlow`. -/
theorem braessNetwork_probCovarianceMatrix_sample :
    braessNetwork.probCovarianceMatrix braessSampleFlow = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 6 * (1 + Real.exp 1) / (2 + Real.exp 1) ^ 2
      | 0, 1 => -(6 / (2 + Real.exp 1) ^ 2) | 0, 2 => -(6 * Real.exp 1 / (2 + Real.exp 1) ^ 2)
      | 1, 0 => -(6 / (2 + Real.exp 1) ^ 2)
      | 1, 1 => 6 * (1 + Real.exp 1) / (2 + Real.exp 1) ^ 2
      | 1, 2 => -(6 * Real.exp 1 / (2 + Real.exp 1) ^ 2)
      | 2, 0 => -(6 * Real.exp 1 / (2 + Real.exp 1) ^ 2)
      | 2, 1 => -(6 * Real.exp 1 / (2 + Real.exp 1) ^ 2)
      | 2, 2 => 12 * Real.exp 1 / (2 + Real.exp 1) ^ 2 := by
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  ext i j
  rw [LogitNetwork.probCovarianceMatrix_apply, braessNetwork_odOfPath, ite_eq_left rfl,
    braessNetwork_odPathFlowSum_eq, braessNetwork_theta, braessNetwork_logitProb_sample,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, braessSampleFlow_apply] <;>
    field_simp [hd_ne] <;> ring

/-- The all-ones vector lies in the left null space of `S(h^k)` on `braessNetwork`. -/
theorem braessNetwork_ones_vecMul_probCovarianceMatrix :
    (fun _ : Fin 3 ↦ (1 : ℝ)) ᵥ* braessNetwork.probCovarianceMatrix braessSampleFlow = 0 :=
  braessNetwork.ones_vecMul_probCovarianceMatrix braessSampleFlow

/-- Reduced Jacobian `K(h^k) = -S(h^k) J` at `braessSampleFlow`. -/
theorem braessNetwork_reducedJac_sample :
    braessNetwork.reducedJac braessSampleFlow = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => -(6 / (2 + Real.exp 1) ^ 2)
      | 0, 1 => 6 * (1 + Real.exp 1) / (2 + Real.exp 1) ^ 2
      | 0, 2 => 6 * Real.exp 1 / (2 + Real.exp 1) ^ 2
      | 1, 0 => 6 * (1 + Real.exp 1) / (2 + Real.exp 1) ^ 2
      | 1, 1 => -(6 / (2 + Real.exp 1) ^ 2)
      | 1, 2 => 6 * Real.exp 1 / (2 + Real.exp 1) ^ 2
      | 2, 0 => -(6 * Real.exp 1 / (2 + Real.exp 1) ^ 2)
      | 2, 1 => -(6 * Real.exp 1 / (2 + Real.exp 1) ^ 2)
      | 2, 2 => -(12 * Real.exp 1 / (2 + Real.exp 1) ^ 2) := by
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  rw [LogitNetwork.reducedJac_eq_neg_mul, braessNetwork_probCovarianceMatrix_sample,
    braessNetwork_pathCostJac_sample]
  ext i j
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> field_simp [hd_ne] <;> ring

private def braessEigenBasis : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1
    | 2, 0 => -1 | 2, 1 => 0 | 2, 2 => -2

private noncomputable def braessEigenBasisInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 1 / 2 | 1, 1 => -(1 / 2) | 1, 2 => 0
    | 2, 0 => -(1 / 2) | 2, 1 => -(1 / 2) | 2, 2 => -1

private lemma braessEigenBasisInv_mul_self : braessEigenBasisInv * braessEigenBasis = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, braessEigenBasisInv, braessEigenBasis,
    Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma braessEigenBasis_mul_inv : braessEigenBasis * braessEigenBasisInv = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, braessEigenBasisInv, braessEigenBasis,
    Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private noncomputable def braessReducedEigVec : Fin 3 → ℝ :=
  ![0, -(6 / (2 + Real.exp 1)), -(6 * Real.exp 1 / (2 + Real.exp 1) ^ 2)]

private lemma braessReducedJac_conj_diagonal :
    braessEigenBasisInv * braessNetwork.reducedJac braessSampleFlow * braessEigenBasis =
      Matrix.diagonal braessReducedEigVec := by
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  rw [braessNetwork_reducedJac_sample]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, braessEigenBasisInv, braessEigenBasis,
    Matrix.of_apply, Matrix.diagonal_apply, braessReducedEigVec]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;>
    field_simp [hd_ne] <;> ring

private lemma braess_resolvent_conj_diagonal (μ : ℝ) :
    braessEigenBasisInv *
        (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ -
          braessNetwork.reducedJac braessSampleFlow) *
        braessEigenBasis =
      Matrix.diagonal fun i : Fin 3 ↦ μ - braessReducedEigVec i := by
  have hscalar : braessEigenBasisInv *
      algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ * braessEigenBasis =
      Matrix.diagonal fun _ : Fin 3 ↦ μ := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      braessEigenBasisInv_mul_self]
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [Matrix.mul_sub, Matrix.sub_mul, hscalar, braessReducedJac_conj_diagonal]
  ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring

/-- Exact real spectrum `{0, -6 / (2 + e), -6 e / (2 + e)^2}` of the reduced Jacobian `K(h^k)` at
`braessSampleFlow` (exact algebraic form of `{0, -1.27, -0.73}`). -/
theorem braessNetwork_spectrum_reducedJac_sample :
    spectrum ℝ (braessNetwork.reducedJac braessSampleFlow) =
      {0, -(6 / (2 + Real.exp 1)), -(6 * Real.exp 1 / (2 + Real.exp 1) ^ 2)} := by
  let uP : (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    ⟨braessEigenBasis, braessEigenBasisInv, braessEigenBasis_mul_inv,
      braessEigenBasisInv_mul_self⟩
  let uQ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    ⟨braessEigenBasisInv, braessEigenBasis, braessEigenBasisInv_mul_self,
      braessEigenBasis_mul_inv⟩
  ext μ; rw [spectrum.mem_iff]
  have hunit_iff : IsUnit (algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) μ -
      braessNetwork.reducedJac braessSampleFlow) ↔
      IsUnit (Matrix.diagonal fun i : Fin 3 ↦ μ - braessReducedEigVec i) := by
    rw [← braess_resolvent_conj_diagonal μ, uP.isUnit.mul_right_iff, uQ.isUnit.mul_left_iff]
  have hdiag_iff : IsUnit (Matrix.diagonal fun i : Fin 3 ↦ μ - braessReducedEigVec i) ↔
      ∀ i : Fin 3, μ ≠ braessReducedEigVec i := by
    refine ⟨fun h i hμ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨U, hU⟩ := h.exists_left_inv
      have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M i i) hU
      simp [Matrix.mul_diagonal, hμ] at hentry
    · let Dinv := Matrix.diagonal fun i : Fin 3 ↦ (μ - braessReducedEigVec i)⁻¹
      have hmul1 : (Matrix.diagonal fun i : Fin 3 ↦ μ - braessReducedEigVec i) * Dinv = 1 := by
        rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2
        ext i; exact mul_inv_cancel₀ (sub_ne_zero.mpr (h i))
      have hmul2 : Dinv * (Matrix.diagonal fun i : Fin 3 ↦ μ - braessReducedEigVec i) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2
        ext i; exact inv_mul_cancel₀ (sub_ne_zero.mpr (h i))
      exact ⟨⟨_, Dinv, hmul1, hmul2⟩, rfl⟩
  rw [hunit_iff, hdiag_iff]; push Not
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [braessReducedEigVec], ?_⟩
  rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

/-- The three exact eigenvalues `0`, `-(6 / (2 + e))`, and `-(6 e / (2 + e)^2)` belong to
`spectrum ℝ (braessNetwork.reducedJac braessSampleFlow)`. -/
theorem braessNetwork_reducedJac_eigenvalues :
    (0 : ℝ) ∈ spectrum ℝ (braessNetwork.reducedJac braessSampleFlow) ∧
    -(6 / (2 + Real.exp 1)) ∈ spectrum ℝ (braessNetwork.reducedJac braessSampleFlow) ∧
    -(6 * Real.exp 1 / (2 + Real.exp 1) ^ 2) ∈
      spectrum ℝ (braessNetwork.reducedJac braessSampleFlow) := by
  rw [braessNetwork_spectrum_reducedJac_sample]; simp

/-- At `braessSampleFlow`, the smallest real eigenvalue of `K(h^k)` equals `-(6 / (2 + e))`. -/
theorem braessNetwork_minEigenvalueReducedJac_sample :
    braessNetwork.minEigenvalueReducedJac braessSampleFlow = -(6 / (2 + Real.exp 1)) := by
  have hleast := braessNetwork.isLeast_spectrum_real_reducedJac braessSampleFlow_mem_feasibleSet
  have hleast' : IsLeast (spectrum ℝ (braessNetwork.reducedJac braessSampleFlow))
      (-(6 / (2 + Real.exp 1))) := by
    rw [braessNetwork_spectrum_reducedJac_sample]; refine ⟨by simp, ?_⟩
    rintro μ (rfl | rfl | rfl)
    · exact neg_nonpos.mpr (by positivity)
    · exact le_rfl
    · have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hd_pos : 0 < 2 + Real.exp 1 := two_add_exp_one_pos
      rw [neg_le_neg_iff, div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]; nlinarith
  exact hleast.unique hleast'

/-! ### 3. Full vs. Reduced Newton System and Null Space on Braess -/

/-- Exact residual Jacobian `F'(h^k) = H'_h(P(C(h^k))) + K(h^k) - I` at `braessSampleFlow`. -/
theorem braessNetwork_residualMapJac_sample :
    braessNetwork.residualMapJac braessSampleFlow = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => (-8 - 3 * Real.exp 1 - Real.exp 1 ^ 2) / (2 + Real.exp 1) ^ 2
      | 0, 1 => (8 + 7 * Real.exp 1) / (2 + Real.exp 1) ^ 2
      | 0, 2 => (2 + 7 * Real.exp 1) / (2 + Real.exp 1) ^ 2
      | 1, 0 => (8 + 7 * Real.exp 1) / (2 + Real.exp 1) ^ 2
      | 1, 1 => (-8 - 3 * Real.exp 1 - Real.exp 1 ^ 2) / (2 + Real.exp 1) ^ 2
      | 1, 2 => (2 + 7 * Real.exp 1) / (2 + Real.exp 1) ^ 2
      | 2, 0 => (Real.exp 1 ^ 2 - 4 * Real.exp 1) / (2 + Real.exp 1) ^ 2
      | 2, 1 => (Real.exp 1 ^ 2 - 4 * Real.exp 1) / (2 + Real.exp 1) ^ 2
      | 2, 2 => (-4 - 14 * Real.exp 1) / (2 + Real.exp 1) ^ 2 := by
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  rw [LogitNetwork.residualMapJac_def, LogitNetwork.logitMapJac_def,
    braessNetwork_targetFlowJacH_sample, braessNetwork_reducedJac_sample]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply] <;>
    field_simp [hd_ne] <;> ring

/-- Column sums of `F'(h^k)` vanish (`1ᵀ F'(h^k) = 0ᵀ`) at `braessSampleFlow`. -/
theorem braessNetwork_ones_vecMul_residualMapJac :
    (fun _ : Fin 3 ↦ (1 : ℝ)) ᵥ* braessNetwork.residualMapJac braessSampleFlow = 0 := by
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  rw [braessNetwork_residualMapJac_sample]; ext j
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.of_apply, one_mul,
    Pi.zero_apply]
  fin_cases j <;> field_simp [hd_ne] <;> ring

/-- The full residual Jacobian `F'(h^k)` is singular (`det F'(h^k) = 0`) at `braessSampleFlow`. -/
theorem braessNetwork_det_residualMapJac_eq_zero :
    (braessNetwork.residualMapJac braessSampleFlow).det = 0 := by
  by_contra hdet
  have hu : IsUnit (braessNetwork.residualMapJac braessSampleFlow).det :=
    isUnit_iff_ne_zero.mpr hdet
  let M := braessNetwork.residualMapJac braessSampleFlow
  have hones : (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
    calc (fun _ : Fin 3 ↦ (1 : ℝ))
        = (fun _ : Fin 3 ↦ (1 : ℝ)) ᵥ* (M * M⁻¹) := by
          rw [Matrix.mul_nonsing_inv M hu, Matrix.vecMul_one]
      _ = ((fun _ : Fin 3 ↦ (1 : ℝ)) ᵥ* M) ᵥ* M⁻¹ := (Matrix.vecMul_vecMul _ M M⁻¹).symm
      _ = 0 := by rw [braessNetwork_ones_vecMul_residualMapJac, Matrix.zero_vecMul]
  exact one_ne_zero (congrFun hones 0)

/-- Spanning direction `(1, 1, (e^2 - 4 e) / (2 + 7 e))^T` of the null space of `F'(h^k)` at
`braessSampleFlow` (exact algebraic form of `(1, 1, -0.17)^T`). -/
noncomputable def braessNullDir : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 1, (Real.exp 1 ^ 2 - 4 * Real.exp 1) / (2 + 7 * Real.exp 1)]

lemma braessNullDir_def :
    braessNullDir =
      WithLp.toLp 2 ![1, 1, (Real.exp 1 ^ 2 - 4 * Real.exp 1) / (2 + 7 * Real.exp 1)] := rfl

private lemma braessNullDir_sum :
    ∑ i : Fin 3, braessNullDir i =
      (4 + 10 * Real.exp 1 + Real.exp 1 ^ 2) / (2 + 7 * Real.exp 1) := by
  have h7_ne : 2 + 7 * Real.exp 1 ≠ 0 := two_add_seven_exp_one_pos.ne'
  rw [Fin.sum_univ_three, braessNullDir_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  field_simp [h7_ne]; ring

private lemma residualMapJac_mulVec_braessNullDir :
    braessNetwork.residualMapJac braessSampleFlow *ᵥ braessNullDir.ofLp = 0 := by
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  have h7_ne : 2 + 7 * Real.exp 1 ≠ 0 := two_add_seven_exp_one_pos.ne'
  rw [braessNetwork_residualMapJac_sample, braessNullDir_def]
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Pi.zero_apply]
  fin_cases i <;> field_simp [hd_ne, h7_ne] <;> ring

/-- The right null space of `F'(h^k)` at `braessSampleFlow` is the line spanned by
`braessNullDir`. -/
theorem braessNetwork_residualMapJac_mulVec_eq_zero_iff (v : EuclideanSpace ℝ (Fin 3)) :
    braessNetwork.residualMapJac braessSampleFlow *ᵥ v.ofLp = 0 ↔
      ∃ t : ℝ, v = t • braessNullDir := by
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  have h7_ne : 2 + 7 * Real.exp 1 ≠ 0 := two_add_seven_exp_one_pos.ne'
  have h8_ne : 8 + Real.exp 1 ≠ 0 := eight_add_exp_one_pos.ne'
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have hv0 := congrFun hv 0; have hv1 := congrFun hv 1; have hv2 := congrFun hv 2
    rw [braessNetwork_residualMapJac_sample] at hv0 hv1 hv2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Pi.zero_apply] at hv0 hv1 hv2
    have hdiff : -((8 + Real.exp 1) / (2 + Real.exp 1)) * (v 0 - v 1) = 0 := by
      have hsub : ((-8 - 3 * Real.exp 1 - Real.exp 1 ^ 2) / (2 + Real.exp 1) ^ 2 * v 0 +
          (8 + 7 * Real.exp 1) / (2 + Real.exp 1) ^ 2 * v 1 +
          (2 + 7 * Real.exp 1) / (2 + Real.exp 1) ^ 2 * v 2) -
        ((8 + 7 * Real.exp 1) / (2 + Real.exp 1) ^ 2 * v 0 +
          (-8 - 3 * Real.exp 1 - Real.exp 1 ^ 2) / (2 + Real.exp 1) ^ 2 * v 1 +
          (2 + 7 * Real.exp 1) / (2 + Real.exp 1) ^ 2 * v 2) = 0 := by linarith
      convert hsub using 1; field_simp [hd_ne]; ring
    have hv01 : v 1 = v 0 := by
      rcases mul_eq_zero.mp hdiff with hcoef | hsub0
      · exact absurd hcoef (neg_ne_zero.mpr (div_ne_zero h8_ne hd_ne))
      · linarith
    have hv2_eq : v 2 = v 0 * ((Real.exp 1 ^ 2 - 4 * Real.exp 1) / (2 + 7 * Real.exp 1)) := by
      rw [hv01] at hv2
      have hrel : 2 * ((Real.exp 1 ^ 2 - 4 * Real.exp 1) * v 0 - (2 + 7 * Real.exp 1) * v 2) /
          (2 + Real.exp 1) ^ 2 = 0 := by convert hv2 using 1; field_simp [hd_ne]; ring
      have hmul := (div_eq_zero_iff.mp hrel).resolve_right (pow_ne_zero 2 hd_ne)
      rw [mul_div_assoc', eq_div_iff h7_ne]; linarith
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i
    · simp [braessNullDir_def]
    · simpa [braessNullDir_def] using hv01
    · simpa [braessNullDir_def] using hv2_eq
  · rintro ⟨t, rfl⟩
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, residualMapJac_mulVec_braessNullDir, smul_zero]

/-- Every nonzero vector in the null space of `F'(h^k)` has nonzero path-flow sum. -/
theorem braessNetwork_sum_ne_zero_of_nullspace {v : EuclideanSpace ℝ (Fin 3)}
    (hv : braessNetwork.residualMapJac braessSampleFlow *ᵥ v.ofLp = 0) (hv_ne : v ≠ 0) :
    ∑ i : Fin 3, v i ≠ 0 := by
  obtain ⟨t, rfl⟩ := (braessNetwork_residualMapJac_mulVec_eq_zero_iff v).mp hv
  have ht : t ≠ 0 := fun ht0 ↦ hv_ne (by simp [ht0])
  have hsum : ∑ i : Fin 3, (t • braessNullDir) i = t * ∑ i : Fin 3, braessNullDir i := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hsum, braessNullDir_sum]
  exact mul_ne_zero ht (div_ne_zero quad_exp_one_pos.ne' two_add_seven_exp_one_pos.ne')

/-- Fixed-point residual `F(h^k) = L(h^k) - h^k` at `braessSampleFlow` (exact algebraic form of
`(-0.73, -0.73, 1.46)^T`). -/
theorem braessNetwork_residualMap_sample :
    braessNetwork.residualMap braessSampleFlow =
      WithLp.toLp 2 ![(2 - 2 * Real.exp 1) / (2 + Real.exp 1),
        (2 - 2 * Real.exp 1) / (2 + Real.exp 1), (4 * Real.exp 1 - 4) / (2 + Real.exp 1)] := by
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  ext i
  rw [LogitNetwork.residualMap_apply, LogitNetwork.logitMap_apply, braessNetwork_odOfPath,
    braessNetwork_odPathFlowSum_eq, braessNetwork_logitProb_sample]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      braessSampleFlow_apply] <;>
    field_simp [hd_ne] <;> ring

/-- Exact reduced Newton step `δ^k = (I - K(h^k))⁻¹ F(h^k)` at `braessSampleFlow` (exact
algebraic form of `(-0.42, -0.42, 0.84)^T`). -/
noncomputable def braessReducedNewtonStep : EuclideanSpace ℝ (Fin 3) :=
  let s := (2 - 2 * Real.exp 1) * (2 + Real.exp 1) / (4 + 10 * Real.exp 1 + Real.exp 1 ^ 2)
  WithLp.toLp 2 ![s, s, -2 * s]

lemma braessReducedNewtonStep_def :
    braessReducedNewtonStep = WithLp.toLp 2
      ![(2 - 2 * Real.exp 1) * (2 + Real.exp 1) / (4 + 10 * Real.exp 1 + Real.exp 1 ^ 2),
        (2 - 2 * Real.exp 1) * (2 + Real.exp 1) / (4 + 10 * Real.exp 1 + Real.exp 1 ^ 2),
        -2 * ((2 - 2 * Real.exp 1) * (2 + Real.exp 1) /
          (4 + 10 * Real.exp 1 + Real.exp 1 ^ 2))] := rfl

private lemma one_sub_reducedJac_mulVec_braessReducedNewtonStep :
    (1 - braessNetwork.reducedJac braessSampleFlow) *ᵥ braessReducedNewtonStep.ofLp =
      (braessNetwork.residualMap braessSampleFlow).ofLp := by
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  have hq_ne : 4 + 10 * Real.exp 1 + Real.exp 1 ^ 2 ≠ 0 := quad_exp_one_pos.ne'
  rw [braessNetwork_reducedJac_sample, braessReducedNewtonStep_def,
    braessNetwork_residualMap_sample]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
    field_simp [hd_ne, hq_ne] <;> ring

private lemma braessReducedNewtonStep_mem_demandZeroSubspace :
    braessReducedNewtonStep ∈ braessNetwork.demandZeroSubspace := by
  rw [LogitNetwork.mem_demandZeroSubspace_iff]; intro r
  rw [braessNetwork_odPathFlowSum_eq, braessReducedNewtonStep_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

private lemma residualMapJac_mulVec_braessReducedNewtonStep :
    braessNetwork.residualMapJac braessSampleFlow *ᵥ braessReducedNewtonStep.ofLp =
      -(braessNetwork.residualMap braessSampleFlow).ofLp := by
  rw [braessNetwork.residualMapJac_mulVec_eq braessSampleFlow
      braessReducedNewtonStep_mem_demandZeroSubspace,
    show braessNetwork.reducedJac braessSampleFlow - 1 =
      -(1 - braessNetwork.reducedJac braessSampleFlow) by abel,
    Matrix.neg_mulVec, one_sub_reducedJac_mulVec_braessReducedNewtonStep]

/-- The full solution set of `F'(h^k) d = -F(h^k)` at `braessSampleFlow` is the affine line
`braessReducedNewtonStep + t • braessNullDir`. -/
theorem braessNetwork_fullNewtonStep_iff (d : EuclideanSpace ℝ (Fin 3)) :
    braessNetwork.residualMapJac braessSampleFlow *ᵥ d.ofLp =
        -(braessNetwork.residualMap braessSampleFlow).ofLp ↔
      ∃ t : ℝ, d = braessReducedNewtonStep + t • braessNullDir := by
  refine ⟨fun hd ↦ ?_, ?_⟩
  · have hker : braessNetwork.residualMapJac braessSampleFlow *ᵥ
        (d - braessReducedNewtonStep).ofLp = 0 := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, hd,
        residualMapJac_mulVec_braessReducedNewtonStep, sub_neg_eq_add, neg_add_cancel]
    obtain ⟨t, ht⟩ :=
      (braessNetwork_residualMapJac_mulVec_eq_zero_iff (d - braessReducedNewtonStep)).mp hker
    exact ⟨t, eq_add_of_sub_eq' ht⟩
  · rintro ⟨t, rfl⟩
    have hker : braessNetwork.residualMapJac braessSampleFlow *ᵥ (t • braessNullDir).ofLp = 0 :=
      (braessNetwork_residualMapJac_mulVec_eq_zero_iff (t • braessNullDir)).mpr ⟨t, rfl⟩
    rw [WithLp.ofLp_add, Matrix.mulVec_add, residualMapJac_mulVec_braessReducedNewtonStep, hker,
      add_zero]

/-- At `braessSampleFlow`, `braessReducedNewtonStep` equals `(I - K(h^k))⁻¹ F(h^k)`, preserves
total OD demand (`∑ i, δ^k_i = 0`), solves the full Newton system `F'(h^k) δ^k = -F(h^k)`, and
is the unique demand-preserving solution of the full Newton system. -/
theorem braessNetwork_reducedNewtonStep_sample :
    (1 - braessNetwork.reducedJac braessSampleFlow)⁻¹ *ᵥ
        (braessNetwork.residualMap braessSampleFlow).ofLp =
      braessReducedNewtonStep.ofLp ∧
    (∑ i : Fin 3, braessReducedNewtonStep i = 0) ∧
    braessNetwork.residualMapJac braessSampleFlow *ᵥ braessReducedNewtonStep.ofLp =
      -(braessNetwork.residualMap braessSampleFlow).ofLp ∧
    ∀ d : EuclideanSpace ℝ (Fin 3),
      (∑ i : Fin 3, d i = 0) →
      braessNetwork.residualMapJac braessSampleFlow *ᵥ d.ofLp =
        -(braessNetwork.residualMap braessSampleFlow).ofLp →
      d = braessReducedNewtonStep := by
  have hδ_sum : ∑ i : Fin 3, braessReducedNewtonStep i = 0 := by
    rw [Fin.sum_univ_three, ← braessNetwork_odPathFlowSum_eq _ ()]
    exact (LogitNetwork.mem_demandZeroSubspace_iff braessNetwork _).mp
      braessReducedNewtonStep_mem_demandZeroSubspace ()
  refine ⟨?_, hδ_sum, residualMapJac_mulVec_braessReducedNewtonStep, fun d hsum hd ↦ ?_⟩
  · have hu : IsUnit (1 - braessNetwork.reducedJac braessSampleFlow).det :=
      isUnit_iff_ne_zero.mpr
        (braessNetwork.det_one_sub_reducedJac_ne_zero braessSampleFlow_mem_feasibleSet)
    rw [← one_sub_reducedJac_mulVec_braessReducedNewtonStep, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · obtain ⟨t, rfl⟩ := (braessNetwork_fullNewtonStep_iff d).mp hd
    have ht0 : t = 0 := by
      by_contra hne
      have htnull : ∑ i : Fin 3, (t • braessNullDir) i ≠ 0 := by
        refine braessNetwork_sum_ne_zero_of_nullspace
          ((braessNetwork_residualMapJac_mulVec_eq_zero_iff _).mpr ⟨t, rfl⟩) fun hzero ↦ ?_
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hzero
        simp [braessNullDir_def, hne] at h0
      have hadd : ∑ i : Fin 3, (braessReducedNewtonStep + t • braessNullDir) i =
          (∑ i : Fin 3, braessReducedNewtonStep i) + ∑ i : Fin 3, (t • braessNullDir) i := by
        simp only [PiLp.add_apply, Finset.sum_add_distrib]
      rw [hadd, hδ_sum, zero_add] at hsum; exact htnull hsum
    simp [ht0]

/-- Updated path flow iterate `h^{k+1} = h^k + δ^k` after one reduced Newton step from
`braessSampleFlow`. -/
noncomputable def braessNextFlow : EuclideanSpace ℝ (Fin 3) :=
  braessSampleFlow + braessReducedNewtonStep

lemma braessNextFlow_def : braessNextFlow = braessSampleFlow + braessReducedNewtonStep := rfl

/-- Closed-form coordinates of `braessNextFlow = h^k + δ^k` (exact algebraic form of
`(1.58, 1.58, 2.84)^T`). -/
theorem braessNextFlow_eq :
    braessNextFlow = WithLp.toLp 2
      ![(12 + 18 * Real.exp 1) / (4 + 10 * Real.exp 1 + Real.exp 1 ^ 2),
        (12 + 18 * Real.exp 1) / (4 + 10 * Real.exp 1 + Real.exp 1 ^ 2),
        (24 * Real.exp 1 + 6 * Real.exp 1 ^ 2) / (4 + 10 * Real.exp 1 + Real.exp 1 ^ 2)] := by
  have hq_ne : 4 + 10 * Real.exp 1 + Real.exp 1 ^ 2 ≠ 0 := quad_exp_one_pos.ne'
  ext i
  rw [braessNextFlow_def, PiLp.add_apply, braessSampleFlow_apply, braessReducedNewtonStep_def]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    field_simp [hq_ne] <;> ring

/-- The updated iterate `braessNextFlow = h^k + δ^k` remains feasible for `braessNetwork`. -/
theorem braessNextFlow_mem_feasibleSet : braessNextFlow ∈ braessNetwork.feasibleSet := by
  have hq_pos : 0 < 4 + 10 * Real.exp 1 + Real.exp 1 ^ 2 := quad_exp_one_pos
  rw [LogitNetwork.mem_feasibleSet_iff, LogitNetwork.isFeasible_iff]
  refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
  · rw [braessNextFlow_eq]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
      positivity
  · rw [braessNetwork_odPathFlowSum_eq, braessNextFlow_eq, braessNetwork_demand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [hq_pos.ne']; ring

/-- Closed-form inverse `(I - K(h^k))⁻¹` at `braessSampleFlow` (exact algebraic form of
`[[0.93, 0.49, 0.42], [0.49, 0.93, 0.42], [-0.42, -0.42, 0.15]]`). -/
theorem braessNetwork_inv_one_sub_reducedJac_sample :
    let a := (2 + Real.exp 1) / (8 + Real.exp 1)
    let b := (2 + Real.exp 1) ^ 2 / (4 + 10 * Real.exp 1 + Real.exp 1 ^ 2)
    (1 - braessNetwork.reducedJac braessSampleFlow)⁻¹ = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1 + (a - b) / 2 | 0, 1 => 1 - (a + b) / 2 | 0, 2 => 1 - b
      | 1, 0 => 1 - (a + b) / 2 | 1, 1 => 1 + (a - b) / 2 | 1, 2 => 1 - b
      | 2, 0 => b - 1           | 2, 1 => b - 1           | 2, 2 => 2 * b - 1 := by
  intro a b
  have hd_ne : 2 + Real.exp 1 ≠ 0 := two_add_exp_one_pos.ne'
  have h8_ne : 8 + Real.exp 1 ≠ 0 := eight_add_exp_one_pos.ne'
  have hq_ne : 4 + 10 * Real.exp 1 + Real.exp 1 ^ 2 ≠ 0 := quad_exp_one_pos.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [braessNetwork_reducedJac_sample]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply, a, b]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hd_ne, h8_ne, hq_ne] <;> ring

/-- `braessNetwork.reducedNewtonStep braessSampleFlow` coincides with `braessReducedNewtonStep`. -/
theorem braessNetwork_reducedNewtonStep_eq :
    braessNetwork.reducedNewtonStep braessSampleFlow = braessReducedNewtonStep :=
  WithLp.ofLp_injective 2 braessNetwork_reducedNewtonStep_sample.1

/-- Closed-form path costs `c(h^{k+1})` at `braessNextFlow` (exact algebraic form of
`(9.42, 9.42, 8.84)^T`). -/
theorem braessNetwork_pathCost_next :
    let s := (2 - 2 * Real.exp 1) * (2 + Real.exp 1) / (4 + 10 * Real.exp 1 + Real.exp 1 ^ 2)
    braessNetwork.pathCost braessNextFlow = WithLp.toLp 2 ![9 - s, 9 - s, 8 - 2 * s] := by
  intro s
  obtain ⟨hc0, hc1, hc2⟩ := braessNetwork_pathCost_apply braessNextFlow
  have hq_ne : 4 + 10 * Real.exp 1 + Real.exp 1 ^ 2 ≠ 0 := quad_exp_one_pos.ne'
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    [rw [hc0]; rw [hc1]; rw [hc2]] <;>
    rw [braessNextFlow_eq] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, s] <;>
    field_simp [hq_ne] <;> ring

private lemma one_add_half_sq_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 2) ^ 2 ≤ Real.exp x := by
  have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have hsq : (1 + x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hexp : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add, add_halves]
  linarith

/-- One reduced Newton update from `braessSampleFlow` contracts the fixed-point residual norm by
more than a factor of `10`: `‖F(h^{k+1})‖ < (1 / 10) * ‖F(h^k)‖ < ‖F(h^k)‖`. -/
theorem braessNetwork_norm_residualMap_next_lt :
    ‖braessNetwork.residualMap braessNextFlow‖ <
      (1 / 10 : ℝ) * ‖braessNetwork.residualMap braessSampleFlow‖ ∧
    ‖braessNetwork.residualMap braessNextFlow‖ <
      ‖braessNetwork.residualMap braessSampleFlow‖ := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  set e := Real.exp 1
  set q := 4 + 10 * e + e ^ 2
  have hq_pos : 0 < q := quad_exp_one_pos
  set u := (2 * e - 2) * (2 + e) / q
  have hu_lo : (0.4203 : ℝ) < u := by
    rw [lt_div_iff₀ hq_pos]; dsimp only [q]
    nlinarith [sq_nonneg (e - 2.7182818283)]
  have hu_hi : u < (0.4204 : ℝ) := by
    rw [div_lt_iff₀ hq_pos]; dsimp only [q]
    nlinarith
  set E := Real.exp (1 - u)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_lo : (1.66 : ℝ) < E := by
    have hsq := one_add_half_sq_le_exp (x := 1 - u) (by linarith)
    nlinarith
  have hE_hi : E < (1.86 : ℝ) := by
    have hexp_u : (1.464 : ℝ) < Real.exp u := by
      have hsq := one_add_half_sq_le_exp (x := u) (by linarith)
      nlinarith
    have hdiv : E = e / Real.exp u := by
      dsimp only [E, e]; rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
    rw [hdiv, div_lt_iff₀ (Real.exp_pos u)]; nlinarith
  have hsum_next : braessNetwork.odExpSum (braessNetwork.pathCost braessNextFlow) () =
      Real.exp (-(9 + u)) * (2 + E) := by
    have hs_eq : (2 - 2 * e) * (2 + e) / q = -u := by dsimp only [u]; ring
    have hexp2 : Real.exp (-(8 + 2 * u)) = Real.exp (-(9 + u)) * E := by
      dsimp only [E]; rw [← Real.exp_add]; congr 1; ring
    rw [LogitNetwork.odExpSum_def, braess_filter_od (), Fin.sum_univ_three,
      braessNetwork_pathCost_next, braessNetwork_theta]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, neg_one_mul]
    change Real.exp (- (9 - (2 - 2 * e) * (2 + e) / q)) +
      Real.exp (- (9 - (2 - 2 * e) * (2 + e) / q)) +
      Real.exp (- (8 - 2 * ((2 - 2 * e) * (2 + e) / q))) = _
    rw [hs_eq, show (9 : ℝ) - -u = 9 + u by ring, show (8 : ℝ) - 2 * -u = 8 + 2 * u by ring,
      hexp2]
    ring
  have hp0 : braessNetwork.logitProb (braessNetwork.pathCost braessNextFlow) 0 = 1 / (2 + E) := by
    have hs_eq : (2 - 2 * e) * (2 + e) / q = -u := by dsimp only [u]; ring
    have hexp_ne : Real.exp (-(9 + u)) ≠ 0 := (Real.exp_pos _).ne'
    have h2E_ne : 2 + E ≠ 0 := by linarith
    rw [LogitNetwork.logitProb_apply, braessNetwork_odOfPath, hsum_next,
      braessNetwork_pathCost_next, braessNetwork_theta]
    simp only [Matrix.cons_val_zero, neg_one_mul]
    change Real.exp (- (9 - (2 - 2 * e) * (2 + e) / q)) / _ = _
    rw [hs_eq, show (9 : ℝ) - -u = 9 + u by ring]
    field_simp [hexp_ne, h2E_ne]
  have hp1 : braessNetwork.logitProb (braessNetwork.pathCost braessNextFlow) 1 = 1 / (2 + E) := by
    have hs_eq : (2 - 2 * e) * (2 + e) / q = -u := by dsimp only [u]; ring
    have hexp_ne : Real.exp (-(9 + u)) ≠ 0 := (Real.exp_pos _).ne'
    have h2E_ne : 2 + E ≠ 0 := by linarith
    rw [LogitNetwork.logitProb_apply, braessNetwork_odOfPath, hsum_next,
      braessNetwork_pathCost_next, braessNetwork_theta]
    simp only [Matrix.cons_val_one, neg_one_mul]
    change Real.exp (- (9 - (2 - 2 * e) * (2 + e) / q)) / _ = _
    rw [hs_eq, show (9 : ℝ) - -u = 9 + u by ring]
    field_simp [hexp_ne, h2E_ne]
  have hf_next0 : braessNetwork.residualMap braessNextFlow 0 = 6 / (2 + E) - (2 - u) := by
    have hn0 : braessNextFlow 0 = 2 - u := by
      rw [braessNextFlow_def, PiLp.add_apply, braessSampleFlow_apply, braessReducedNewtonStep_def]
      simp only [Matrix.cons_val_zero]; dsimp only [u, q, e]; ring
    rw [LogitNetwork.residualMap_apply, LogitNetwork.logitMap_apply, braessNetwork_odOfPath,
      braessNextFlow_mem_feasibleSet.2 (), braessNetwork_demand, hp0, hn0]
    ring
  have hf_next1 : braessNetwork.residualMap braessNextFlow 1 =
      braessNetwork.residualMap braessNextFlow 0 := by
    have hn01 : braessNextFlow 1 = braessNextFlow 0 := by
      rw [braessNextFlow_eq]; simp
    rw [LogitNetwork.residualMap_apply, LogitNetwork.residualMap_apply,
      LogitNetwork.logitMap_apply, LogitNetwork.logitMap_apply, braessNetwork_odOfPath,
      hp1, hp0, hn01]
  have hf_next2 : braessNetwork.residualMap braessNextFlow 2 =
      -2 * braessNetwork.residualMap braessNextFlow 0 := by
    have hsum0 : braessNetwork.odPathFlowSum (braessNetwork.residualMap braessNextFlow) () = 0 :=
      (braessNetwork.mem_demandZeroSubspace_iff _).mp
        (braessNetwork.residualMap_mem_demandZeroSubspace braessNextFlow_mem_feasibleSet) ()
    rw [braessNetwork_odPathFlowSum_eq, hf_next1] at hsum0
    linarith
  have hf0_abs : |braessNetwork.residualMap braessNextFlow 0| < 0.07 := by
    have h2E_pos : 0 < 2 + E := by linarith
    have hlo : (1.55 : ℝ) < 6 / (2 + E) := by rw [lt_div_iff₀ h2E_pos]; linarith
    have hhi : 6 / (2 + E) < (1.64 : ℝ) := by rw [div_lt_iff₀ h2E_pos]; linarith
    rw [hf_next0, abs_lt]; constructor <;> linarith
  have hnorm_next_sq : ‖braessNetwork.residualMap braessNextFlow‖ ^ 2 < 0.03 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hf_next1, hf_next2]
    have hsq0 : (braessNetwork.residualMap braessNextFlow 0) ^ 2 < 0.07 ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 0.07)])
    nlinarith
  have hnorm_samp_sq : (3 : ℝ) < ‖braessNetwork.residualMap braessSampleFlow‖ ^ 2 := by
    have hd_pos : 0 < 2 + e := two_add_exp_one_pos
    have hf_samp0 : (2 - 2 * e) / (2 + e) < (-0.72 : ℝ) := by
      rw [div_lt_iff₀ hd_pos]; linarith
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, braessNetwork_residualMap_sample]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    change 3 < ((2 - 2 * e) / (2 + e)) ^ 2 + ((2 - 2 * e) / (2 + e)) ^ 2 +
      ((4 * e - 4) / (2 + e)) ^ 2
    have h2_eq : (4 * e - 4) / (2 + e) = -2 * ((2 - 2 * e) / (2 + e)) := by ring
    rw [h2_eq]
    nlinarith
  have hlt_tenth : ‖braessNetwork.residualMap braessNextFlow‖ <
      (1 / 10 : ℝ) * ‖braessNetwork.residualMap braessSampleFlow‖ := by
    have hsq_lt : ‖braessNetwork.residualMap braessNextFlow‖ ^ 2 <
        ((1 / 10 : ℝ) * ‖braessNetwork.residualMap braessSampleFlow‖) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  exact ⟨hlt_tenth, by linarith [norm_nonneg (braessNetwork.residualMap braessSampleFlow)]⟩

/-! ### 4. Joint Equilibrium, Regularity, and Algorithm Convergence Synthesis -/

/-- Joint non-vacuity witness on `braessNetwork`: all OD demands are strictly positive, there
exists a unique logit SUE `hHat` lying in `braessNetwork.posUsedLinkFlowSet`, and `hHat` admits a
closed ball inside `braessNetwork.posUsedLinkFlowSet` on which `I - K(h)` is invertible and `K`,
`L'`, and `F'` are Lipschitz continuous. -/
theorem exists_braessNetwork_sue_and_regularity :
    (∀ r : Unit, 0 < braessNetwork.demand r) ∧
    ∃ hHat : EuclideanSpace ℝ (Fin 3),
      braessNetwork.IsLogitSUE hHat ∧
      (∀ h' : EuclideanSpace ℝ (Fin 3), braessNetwork.IsLogitSUE h' → h' = hHat) ∧
      hHat ∈ braessNetwork.posUsedLinkFlowSet ∧
      ∃ r > 0,
        Metric.closedBall hHat r ⊆ braessNetwork.posUsedLinkFlowSet ∧
        (∀ h ∈ Metric.closedBall hHat r, IsUnit (1 - braessNetwork.reducedJac h)) ∧
        (∃ K₁ : ℝ≥0, LipschitzOnWith K₁
          (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (braessNetwork.reducedJac h))
          (Metric.closedBall hHat r)) ∧
        (∃ K₂ : ℝ≥0, LipschitzOnWith K₂
          (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (braessNetwork.logitMapJac h))
          (Metric.closedBall hHat r)) ∧
        (∃ K₃ : ℝ≥0, LipschitzOnWith K₃
          (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (braessNetwork.residualMapJac h))
          (Metric.closedBall hHat r)) := by
  have hd : ∀ r : Unit, 0 < braessNetwork.demand r := fun _ ↦ by norm_num
  obtain ⟨hHat, hhHat⟩ := braessNetwork.exists_isLogitSUE
  have hpos : hHat ∈ braessNetwork.posUsedLinkFlowSet :=
    braessNetwork.isLogitSUE_mem_posUsedLinkFlowSet hd hhHat
  exact ⟨hd, hHat, hhHat, fun h' hh' ↦ braessNetwork.eq_of_isLogitSUE hh' hhHat, hpos,
    braessNetwork.exists_closedBall_newton_regularity hhHat.1 hpos⟩

/-- Joint synthesis of the paper's convergence theorems instantiated on `braessNetwork`:
existence of the unique logit SUE `hHat` together with global convergence of `MSA-ACS` driven by
`residualGap` from `braessSampleFlow`, local linear convergence of constant-step `MSA`, local
Q-quadratic convergence of exact `reducedNewtonIter`, and local Q-quadratic convergence of
matrix-free `gmresAdaptiveIter`. -/
theorem exists_braessNetwork_algorithms_convergence :
    ∃ hHat : EuclideanSpace ℝ (Fin 3),
      braessNetwork.IsLogitSUE hHat ∧
      Filter.Tendsto
        (braessNetwork.acsIter braessNetwork.residualGap 10 2 (1 / 100) braessSampleFlow)
        Filter.atTop (nhds hHat) ∧
      (0 < braessNetwork.msaExplicitStepBound hHat ∧
        ∀ s ∈ Set.Ioo (0 : ℝ) (braessNetwork.msaExplicitStepBound hHat), ∃ δ > 0,
          ∀ h₀ ∈ braessNetwork.feasibleSet ∩ Metric.closedBall hHat δ,
            Filter.Tendsto (braessNetwork.msaIter (fun _ ↦ s) h₀) Filter.atTop (nhds hHat) ∧
              ∀ r ∈ Set.Ioo (1 - s) 1, ∃ M > 0, ∀ k : ℕ,
                ‖braessNetwork.msaIter (fun _ ↦ s) h₀ k - hHat‖ ≤
                  M * r ^ k * ‖h₀ - hHat‖) ∧
      (∃ δ_N > 0, ∃ C_N ≥ 0,
        ∀ h₀ ∈ braessNetwork.feasibleSet ∩ Metric.closedBall hHat δ_N,
          (∀ k : ℕ, ‖braessNetwork.reducedNewtonIter h₀ (k + 1) - hHat‖ ≤
            C_N * ‖braessNetwork.reducedNewtonIter h₀ k - hHat‖ ^ 2) ∧
          Optimization.ConvergesQSuperlinearlyTo (braessNetwork.reducedNewtonIter h₀) hHat) ∧
      (∃ δ_G > 0, ∃ C_G ≥ 0,
        ∀ h₀ ∈ braessNetwork.feasibleSet ∩ Metric.closedBall hHat δ_G,
          (∀ k : ℕ, ‖braessNetwork.gmresAdaptiveIter (1 / 100) 1000 h₀ (k + 1) - hHat‖ ≤
            C_G * ‖braessNetwork.gmresAdaptiveIter (1 / 100) 1000 h₀ k - hHat‖ ^ 2) ∧
          Optimization.ConvergesQSuperlinearlyTo
            (braessNetwork.gmresAdaptiveIter (1 / 100) 1000 h₀) hHat) := by
  obtain ⟨hHat, hhHat⟩ := braessNetwork.exists_isLogitSUE
  have hacs := braessNetwork.acs_global_convergence_residualGap hhHat
    (I_s := 10) (q := 2) (ε := 1 / 100) (by omega) (by omega)
    ⟨by norm_num, by norm_num⟩ braessSampleFlow_mem_feasibleSet
  have hmsa_pos : 0 < braessNetwork.msaExplicitStepBound hHat :=
    braessNetwork.msaExplicitStepBound_pos hHat
  obtain ⟨δ_N, hδ_N, C_N, hC_N, hN_conv⟩ :=
    braessNetwork.reducedNewtonIter_quadratic_convergence hhHat
  obtain ⟨δ_G, hδ_G, C_G, hC_G, hG_conv⟩ :=
    braessNetwork.gmres_adaptive_quadratic_convergence hhHat
      (η_tol := 1 / 100) (ν₂ := 1000) (by norm_num) (by norm_num)
  refine ⟨hHat, hhHat, hacs, ⟨hmsa_pos, fun s hs ↦ ?_⟩,
    ⟨δ_N, hδ_N, C_N, hC_N, fun h₀ hh₀ ↦ ?_⟩,
    ⟨δ_G, hδ_G, C_G, hC_G, fun h₀ hh₀ ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hlin⟩ :=
      braessNetwork.msa_local_linear_convergence_of_lt_explicitStepBound hhHat hs.1 hs.2
    refine ⟨δ, hδ, fun h₀ hh₀ ↦ ?_⟩
    have h0 := hlin hh₀.1 hh₀.2
    exact ⟨h0.2.1, h0.2.2.2⟩
  · have hN := hN_conv h₀ hh₀
    exact ⟨hN.2.1, hN.2.2.2⟩
  · have hG := hG_conv h₀ hh₀
    exact ⟨hG.2.1, hG.2.2.2⟩

end Papers.arxiv_2605_21843
