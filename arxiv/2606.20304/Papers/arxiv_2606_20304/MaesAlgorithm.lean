module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki,
   "Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy Derivative-Free
   Optimization Problems in High Dimensions", arXiv:2606.20304,
   https://arxiv.org/abs/2606.20304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2606_20304.GeneralUpdate
public import Papers.arxiv_2606_20304.QuadraticCubicUpdates
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Diagonal Conjugacy-Based Mutation Scaling and Full MAES Algorithm

Formalization of Section 3 of Morteza Kimiaei and Saman Babaie-Kafaki, *Diagonal Hessian
Approximation Based on Conjugacy Condition for Noisy Derivative-Free Optimization Problems in
High Dimensions* (`arXiv:2606.20304`): cross-model consistency of quadratic, cubic, and general
diagonal updates (Eq. (3.12)), diagonal inverse-square-root scaling (Eq. (3.2)), Gaussian
mutation laws (Eq. (3.1), Eq. (3.3), Eq. (3.4)), rank-based selection, recombination, direction
recovery, cumulative step-size adaptation (Eq. (3.5)–Eq. (3.11)), the complete Algorithm 1 step
and time-varying multi-step trajectory, and concrete non-degenerate `Fin 2` witnesses.

## Main declarations

* **Cross-model consistency & candidate dispatch**: `generalUpdateVec_quad_eq`,
  `generalUpdateMat_quad_eq`, `generalUpdateVec_cubic_eq`,
  `Papers.arxiv_2606_20304.generalUpdateMat_cubic_eq`, `Papers.arxiv_2606_20304.rawAlgDiagVec`,
  `Papers.arxiv_2606_20304.rawAlgDiagVec_def`, `Papers.arxiv_2606_20304.rawAlgDiagMat`,
  `Papers.arxiv_2606_20304.rawAlgDiagMat_def`, `Papers.arxiv_2606_20304.rawAlgDiagMat_eq_diagonal`,
  `isDiag_rawAlgDiagMat`, `rawAlgDiagVec_eq_generalUpdateVec`,
  `Papers.arxiv_2606_20304.rawAlgDiagMat_eq_generalUpdateMat`,
  `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_rawAlgDiagMat`,
  `Papers.arxiv_2606_20304.eq_rawAlgDiagMat_of_isDiag_isMinOn`.
* **Diagonal inverse-square-root scaling**: `Papers.arxiv_2606_20304.diagInvSqrtVec`,
  `Papers.arxiv_2606_20304.diagInvSqrtVec_def`, `Papers.arxiv_2606_20304.diagInvSqrtVec_apply`,
  `Papers.arxiv_2606_20304.diagInvSqrtMat`, `Papers.arxiv_2606_20304.diagInvSqrtMat_def`,
  `diagInvSqrtMat_apply`, `diagInvSqrtMat_apply_diag`,
  `Papers.arxiv_2606_20304.isDiag_diagInvSqrtMat`, `Papers.arxiv_2606_20304.isSymm_diagInvSqrtMat`,
  `Papers.arxiv_2606_20304.diagInvSqrtMat_posDef`, `Papers.arxiv_2606_20304.diagInvSqrtMat_isUnit`,
  `diagInvSqrtMat_mul_self`, `diagInvSqrtMat_mul_diag_mul`,
  `diagInvSqrtMat_inv_eq`, `diagInvSqrtMat_diag_antitone`,
  `diagInvSqrtMat_safeguard_bounds`, `diagInvSqrtMat_cond_le`.
* **Gaussian mutation laws**: `Papers.arxiv_2606_20304.standardMaesMutation`,
  `Papers.arxiv_2606_20304.standardMaesMutation_def`, `Papers.arxiv_2606_20304.diagMutationDir`,
  `Papers.arxiv_2606_20304.diagMutationDir_def`, `Papers.arxiv_2606_20304.diagMutationDir_apply`,
  `Papers.arxiv_2606_20304.diagOffspring`, `Papers.arxiv_2606_20304.diagOffspring_def`,
  `diagOffspring_apply`, `diagOffspring_eq_standardMaesMutation`,
  `Papers.arxiv_2606_20304.law_standardMaesMutation`, `Papers.arxiv_2606_20304.law_diagMutationDir`,
  `law_diagOffspring`, `variance_diagMutationDir_coord`.
* **Selection, recombination, evolution path, and step-size adaptation**:
  `Papers.arxiv_2606_20304.selectSortPerm`, `Papers.arxiv_2606_20304.selectSortPerm_def`,
  `monotone_fNoisy_selectSortPerm`, `fNoisy_selected_le_unselected`,
  `Papers.arxiv_2606_20304.selectedCandidates`, `Papers.arxiv_2606_20304.selectedCandidates_def`,
  `recombPoint`, `recombPoint_def`, `recombPoint_apply`,
  `recombDir`, `recombDir_def`, `recombDir_apply`,
  `zRecomb`, `zRecomb_def`, `zRecomb_apply`,
  `recombPoint_diagOffspring_eq`, `recombDir_diagOffspring_eq`,
  `pSigmaUpdate`, `pSigmaUpdate_def`, `pSigmaUpdate_apply`,
  `expectedStdGaussianNorm`, `expectedStdGaussianNorm_def`,
  `integrable_norm_stdGaussian`, `expectedStdGaussianNorm_pos`,
  `Papers.arxiv_2606_20304.sigmaRawUpdate`, `Papers.arxiv_2606_20304.sigmaRawUpdate_def`,
  `Papers.arxiv_2606_20304.sigmaRawUpdate_pos`, `Papers.arxiv_2606_20304.sigmaRawUpdate_gt_iff`,
  `Papers.arxiv_2606_20304.sigmaRawUpdate_lt_iff`, `Papers.arxiv_2606_20304.sigmaRawUpdate_eq_iff`,
  `Papers.arxiv_2606_20304.sigmaSafeUpdate`, `Papers.arxiv_2606_20304.sigmaSafeUpdate_def`,
  `Papers.arxiv_2606_20304.sigmaSafeUpdate_mem_Icc`.
* **Algorithm 1 & time-varying trajectories**: `dmadfoStep`, `dmadfoStep_def`,
  `dmadfoStep_isInvariant`, `dmadfoTraj`, `dmadfoTraj_isInvariant`,
  `dmadfoTraj_dPrev_eq_diagMutationDir`, `dmadfoTraj_rawDiag_isUniqueMin`,
  `dmadfoTraj_offspring_law`, `dmadfoStep_iter_isInvariant`,
  `Papers.arxiv_2606_20304.dmadfoStep_dPrev_eq_diagMutationDir`,
  `dmadfoStep_rawDiag_isUniqueMin`, `dmadfoStep_selected_sorted`
  (operational complexity via `dmadfoStepBisectProg` lives in `AlgorithmComplexity.lean`).
* **Concrete `Fin 2` witnesses**: `finTwo_maesStateWitness_dmadfoStep_isInvariant`,
  `finTwoMaesStepState`, `finTwo_dmadfoStep_concrete_witness`,
  `finTwo_dmadfoTraj_witness`.

## Source correspondence

* `DMADFO.tex`, Section 3 (lines 823–1065):
  - Eq. (3.1) -> `Papers.arxiv_2606_20304.standardMaesMutation`,
    `Papers.arxiv_2606_20304.law_standardMaesMutation`
  - Eq. (3.2) -> `diagInvSqrtVec`, `diagInvSqrtMat`,
    `diagInvSqrtMat_posDef`, `diagInvSqrtMat_mul_self`,
    `diagInvSqrtMat_diag_antitone`, `diagInvSqrtMat_safeguard_bounds`,
    `Papers.arxiv_2606_20304.diagInvSqrtMat_cond_le`
  - Eq. (3.3) -> `Papers.arxiv_2606_20304.diagMutationDir`,
    `law_diagMutationDir`, `variance_diagMutationDir_coord`
  - Eq. (3.4) -> `Papers.arxiv_2606_20304.diagOffspring`,
    `diagOffspring_eq_standardMaesMutation`, `law_diagOffspring`
  - Eq. (3.5), Eq. (3.6) -> `Papers.arxiv_2606_20304.selectSortPerm`,
    `selectedCandidates`, `recombPoint`, `recombDir`,
    `recombPoint_diagOffspring_eq`, `recombDir_diagOffspring_eq`
  - Eq. (3.8), Eq. (3.9), Eq. (3.10), Eq. (3.11) -> `zRecomb`, `pSigmaUpdate`,
    `Papers.arxiv_2606_20304.expectedStdGaussianNorm`, `Papers.arxiv_2606_20304.sigmaRawUpdate`,
    `Papers.arxiv_2606_20304.sigmaSafeUpdate`
  - Eq. (3.12) -> `Papers.arxiv_2606_20304.generalUpdateVec_quad_eq`,
    `Papers.arxiv_2606_20304.generalUpdateVec_cubic_eq`, `Papers.arxiv_2606_20304.rawAlgDiagVec`,
    `rawAlgDiagMat`, `rawAlgDiagMat_eq_generalUpdateMat`,
    `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_rawAlgDiagMat`
  - Algorithm 1 (lines 1032–1064) -> `Papers.arxiv_2606_20304.dmadfoStep`,
    `dmadfoStep_isInvariant`, `dmadfoTraj`, `dmadfoTraj_isInvariant`,
    `dmadfoTraj_offspring_law`, `dmadfoStep_iter_isInvariant`,
    `Papers.arxiv_2606_20304.dmadfoStep_dPrev_eq_diagMutationDir`,
    `dmadfoStep_rawDiag_isUniqueMin`, `dmadfoStep_selected_sorted`
    (with operational `OpProg` cost in `AlgorithmComplexity.lean`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_20304

/-! ### Cross-model consistency and candidate rule dispatch -/

section CandidateRuleDispatch

variable {ι : Type*} [Fintype ι]

/-- When `0 ≤ rho` and `0 < mu`, the general conjugacy vector update at `(p, z) = (1, 0)` agrees
with the closed-form quadratic update `quadUpdateVec rho mu pCurr tau`. -/
theorem generalUpdateVec_quad_eq {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu)
    (pCurr tau : EuclideanSpace ℝ ι) :
    generalUpdateVec ⟨rho, mu, 1, 0⟩ pCurr tau = quadUpdateVec rho mu pCurr tau :=
  (eq_generalUpdateVec_of_isMinOn (PenaltyParams.isAdmissible_quad hrho hmu)
    (isMinOn_penaltyObj_quadUpdateVec hrho hmu pCurr tau)).symm

/-- When `0 ≤ rho` and `0 < mu`, the general conjugacy matrix update at `(p, z) = (1, 0)` agrees
with the closed-form quadratic diagonal matrix `quadUpdateMat rho mu pCurr tau`. -/
theorem generalUpdateMat_quad_eq [DecidableEq ι] {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu)
    (pCurr tau : EuclideanSpace ℝ ι) :
    generalUpdateMat ⟨rho, mu, 1, 0⟩ pCurr tau = quadUpdateMat rho mu pCurr tau := by
  rw [generalUpdateMat_eq_diagonal, quadUpdateMat_eq_diagonal,
    generalUpdateVec_quad_eq hrho hmu pCurr tau]

/-- When `0 ≤ rho` and `0 < mu`, the general conjugacy vector update at `(p, z) = (1, 1)` agrees
with the closed-form cubic update `cubicUpdateVec rho mu pCurr tau`. -/
theorem generalUpdateVec_cubic_eq {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu)
    (pCurr tau : EuclideanSpace ℝ ι) :
    generalUpdateVec ⟨rho, mu, 1, 1⟩ pCurr tau = cubicUpdateVec rho mu pCurr tau :=
  (eq_generalUpdateVec_of_isMinOn (PenaltyParams.isAdmissible_cubic hrho hmu)
    (isMinOn_penaltyObj_cubicUpdateVec hrho hmu pCurr tau)).symm

/-- When `0 ≤ rho` and `0 < mu`, the general conjugacy matrix update at `(p, z) = (1, 1)` agrees
with the closed-form cubic diagonal matrix `cubicUpdateMat rho mu pCurr tau`. -/
theorem generalUpdateMat_cubic_eq [DecidableEq ι] {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu)
    (pCurr tau : EuclideanSpace ℝ ι) :
    generalUpdateMat ⟨rho, mu, 1, 1⟩ pCurr tau = cubicUpdateMat rho mu pCurr tau := by
  rw [generalUpdateMat_eq_diagonal, cubicUpdateMat_eq_diagonal,
    generalUpdateVec_cubic_eq hrho hmu pCurr tau]

/-- Candidate raw diagonal vector update `p_{k+1}^{\mathrm{alg}}` dispatching across the
quadratic, cubic, and general conjugacy rules. -/
@[expose] noncomputable def rawAlgDiagVec (prm : PenaltyParams) (pCurr tau : EuclideanSpace ℝ ι) :
    ConjugacyRule → EuclideanSpace ℝ ι
  | .quad => quadUpdateVec prm.rho prm.mu pCurr tau
  | .cubic => cubicUpdateVec prm.rho prm.mu pCurr tau
  | .general _ _ => generalUpdateVec prm pCurr tau

/-- Definitional unfolding of `rawAlgDiagVec`. -/
theorem rawAlgDiagVec_def (prm : PenaltyParams) (pCurr tau : EuclideanSpace ℝ ι)
    (rule : ConjugacyRule) :
    rawAlgDiagVec prm pCurr tau rule =
      match rule with
      | .quad => quadUpdateVec prm.rho prm.mu pCurr tau
      | .cubic => cubicUpdateVec prm.rho prm.mu pCurr tau
      | .general _ _ => generalUpdateVec prm pCurr tau := by
  cases prm
  cases rule <;> rfl

/-- Evaluates `rawAlgDiagVec` on `ConjugacyRule.quad`. -/
@[simp, grind =]
theorem rawAlgDiagVec_quad (prm : PenaltyParams) (pCurr tau : EuclideanSpace ℝ ι) :
    rawAlgDiagVec prm pCurr tau .quad = quadUpdateVec prm.rho prm.mu pCurr tau :=
  rfl

/-- Evaluates `rawAlgDiagVec` on `ConjugacyRule.cubic`. -/
@[simp, grind =]
theorem rawAlgDiagVec_cubic (prm : PenaltyParams) (pCurr tau : EuclideanSpace ℝ ι) :
    rawAlgDiagVec prm pCurr tau .cubic = cubicUpdateVec prm.rho prm.mu pCurr tau :=
  rfl

/-- Evaluates `rawAlgDiagVec` on `ConjugacyRule.general p z`. -/
@[simp, grind =]
theorem rawAlgDiagVec_general (prm : PenaltyParams) (pCurr tau : EuclideanSpace ℝ ι)
    (p z : ℕ) :
    rawAlgDiagVec prm pCurr tau (.general p z) = generalUpdateVec prm pCurr tau :=
  rfl

/-- Candidate raw diagonal matrix update `P_{k+1}^{\mathrm{alg}}` dispatching across the
quadratic, cubic, and general conjugacy rules. -/
@[expose] noncomputable def rawAlgDiagMat [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) : ConjugacyRule → Matrix ι ι ℝ
  | .quad => quadUpdateMat prm.rho prm.mu pCurr tau
  | .cubic => cubicUpdateMat prm.rho prm.mu pCurr tau
  | .general _ _ => generalUpdateMat prm pCurr tau

/-- Definitional unfolding of `rawAlgDiagMat`. -/
theorem rawAlgDiagMat_def [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) (rule : ConjugacyRule) :
    rawAlgDiagMat prm pCurr tau rule =
      match rule with
      | .quad => quadUpdateMat prm.rho prm.mu pCurr tau
      | .cubic => cubicUpdateMat prm.rho prm.mu pCurr tau
      | .general _ _ => generalUpdateMat prm pCurr tau := by
  cases prm
  cases rule <;> rfl

/-- Evaluates `rawAlgDiagMat` on `ConjugacyRule.quad`. -/
@[simp, grind =]
theorem rawAlgDiagMat_quad [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) :
    rawAlgDiagMat prm pCurr tau .quad = quadUpdateMat prm.rho prm.mu pCurr tau :=
  rfl

/-- Evaluates `rawAlgDiagMat` on `ConjugacyRule.cubic`. -/
@[simp, grind =]
theorem rawAlgDiagMat_cubic [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) :
    rawAlgDiagMat prm pCurr tau .cubic = cubicUpdateMat prm.rho prm.mu pCurr tau :=
  rfl

/-- Evaluates `rawAlgDiagMat` on `ConjugacyRule.general p z`. -/
@[simp, grind =]
theorem rawAlgDiagMat_general [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) (p z : ℕ) :
    rawAlgDiagMat prm pCurr tau (.general p z) = generalUpdateMat prm pCurr tau :=
  rfl

/-- `rawAlgDiagMat prm pCurr tau rule` equals
`Matrix.diagonal (fun i ↦ rawAlgDiagVec prm pCurr tau rule i)` across all conjugacy rules. -/
theorem rawAlgDiagMat_eq_diagonal [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) (rule : ConjugacyRule) :
    rawAlgDiagMat prm pCurr tau rule =
      Matrix.diagonal (fun i ↦ rawAlgDiagVec prm pCurr tau rule i) := by
  cases rule
  · exact quadUpdateMat_eq_diagonal prm.rho prm.mu pCurr tau
  · exact cubicUpdateMat_eq_diagonal prm.rho prm.mu pCurr tau
  · exact generalUpdateMat_eq_diagonal prm pCurr tau

/-- Every matrix returned by `rawAlgDiagMat` is diagonal. -/
theorem isDiag_rawAlgDiagMat [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) (rule : ConjugacyRule) :
    (rawAlgDiagMat prm pCurr tau rule).IsDiag := by
  rw [rawAlgDiagMat_eq_diagonal prm pCurr tau rule]
  exact Matrix.isDiag_diagonal _

/-- When `rule.toPenaltyParams rho mu` is admissible, `rawAlgDiagVec` agrees with
`generalUpdateVec` for every conjugacy rule. -/
theorem rawAlgDiagVec_eq_generalUpdateVec {rho mu : ℝ} {rule : ConjugacyRule}
    (h : (rule.toPenaltyParams rho mu).IsAdmissible) (pCurr tau : EuclideanSpace ℝ ι) :
    rawAlgDiagVec (rule.toPenaltyParams rho mu) pCurr tau rule =
      generalUpdateVec (rule.toPenaltyParams rho mu) pCurr tau := by
  cases rule with
  | quad =>
    rw [ConjugacyRule.toPenaltyParams_quad, rawAlgDiagVec_quad]
    exact (generalUpdateVec_quad_eq h.rho_nonneg h.mu_pos pCurr tau).symm
  | cubic =>
    rw [ConjugacyRule.toPenaltyParams_cubic, rawAlgDiagVec_cubic]
    exact (generalUpdateVec_cubic_eq h.rho_nonneg h.mu_pos pCurr tau).symm
  | general p z =>
    rw [ConjugacyRule.toPenaltyParams_general, rawAlgDiagVec_general]

/-- When `rule.toPenaltyParams rho mu` is admissible, `rawAlgDiagMat` agrees with
`generalUpdateMat` for every conjugacy rule. -/
theorem rawAlgDiagMat_eq_generalUpdateMat [DecidableEq ι] {rho mu : ℝ} {rule : ConjugacyRule}
    (h : (rule.toPenaltyParams rho mu).IsAdmissible) (pCurr tau : EuclideanSpace ℝ ι) :
    rawAlgDiagMat (rule.toPenaltyParams rho mu) pCurr tau rule =
      generalUpdateMat (rule.toPenaltyParams rho mu) pCurr tau := by
  rw [rawAlgDiagMat_eq_diagonal, generalUpdateMat_eq_diagonal,
    rawAlgDiagVec_eq_generalUpdateVec h pCurr tau]

/-- When `rule.toPenaltyParams rho mu` is admissible and `pCurr` has nonzero entries,
`rawAlgDiagMat` globally minimizes `matrixPenaltyObj` over all diagonal matrices. -/
theorem isMinOn_matrixPenaltyObj_diag_rawAlgDiagMat [DecidableEq ι] {rho mu : ℝ}
    {rule : ConjugacyRule} (h : (rule.toPenaltyParams rho mu).IsAdmissible)
    {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0) (dPrev dCurr : EuclideanSpace ℝ ι) :
    IsMinOn (matrixPenaltyObj (rule.toPenaltyParams rho mu) pCurr dPrev dCurr)
      {Q : Matrix ι ι ℝ | Q.IsDiag}
      (rawAlgDiagMat (rule.toPenaltyParams rho mu) pCurr (hadamardProd dPrev dCurr) rule) := by
  rw [rawAlgDiagMat_eq_generalUpdateMat h]
  exact isMinOn_matrixPenaltyObj_diag_generalUpdateMat h hp dPrev dCurr

/-- When `rule.toPenaltyParams rho mu` is admissible and `pCurr` has nonzero entries, any
diagonal minimizer of `matrixPenaltyObj` equals `rawAlgDiagMat`. -/
theorem eq_rawAlgDiagMat_of_isDiag_isMinOn [DecidableEq ι] {rho mu : ℝ}
    {rule : ConjugacyRule} (h : (rule.toPenaltyParams rho mu).IsAdmissible)
    {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0) {dPrev dCurr : EuclideanSpace ℝ ι}
    {Q : Matrix ι ι ℝ} (hQ_diag : Q.IsDiag)
    (hQ_min : IsMinOn (matrixPenaltyObj (rule.toPenaltyParams rho mu) pCurr dPrev dCurr)
      {R : Matrix ι ι ℝ | R.IsDiag} Q) :
    Q = rawAlgDiagMat (rule.toPenaltyParams rho mu) pCurr (hadamardProd dPrev dCurr) rule := by
  rw [rawAlgDiagMat_eq_generalUpdateMat h]
  exact eq_generalUpdateMat_of_isDiag_isMinOn h hp hQ_diag hQ_min

end CandidateRuleDispatch

/-! ### Diagonal inverse-square-root scaling -/

section DiagInvSqrt

variable {ι : Type*}

/-- Coordinatewise inverse-square-root vector `(Real.sqrt (pVec i))⁻¹` on
`EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def diagInvSqrtVec (pVec : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (Real.sqrt (pVec i))⁻¹

/-- Definitional unfolding of `diagInvSqrtVec`. -/
theorem diagInvSqrtVec_def (pVec : EuclideanSpace ℝ ι) :
    diagInvSqrtVec pVec = WithLp.toLp 2 fun i ↦ (Real.sqrt (pVec i))⁻¹ :=
  rfl

/-- Evaluates the `i`-th coordinate of `diagInvSqrtVec pVec`. -/
@[simp, grind =]
theorem diagInvSqrtVec_apply (pVec : EuclideanSpace ℝ ι) (i : ι) :
    diagInvSqrtVec pVec i = (Real.sqrt (pVec i))⁻¹ :=
  rfl

variable [DecidableEq ι]

/-- Diagonal inverse-square-root scaling matrix
`D_k = \mathrm{diag}(1 / \sqrt{p_{1_k}}, \dots, 1 / \sqrt{p_{n_k}})`. -/
@[expose] noncomputable def diagInvSqrtMat (pVec : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (pVec i))⁻¹)

/-- Definitional unfolding of `diagInvSqrtMat`. -/
theorem diagInvSqrtMat_def (pVec : EuclideanSpace ℝ ι) :
    diagInvSqrtMat pVec = Matrix.diagonal (fun i ↦ (Real.sqrt (pVec i))⁻¹) :=
  rfl

/-- Evaluates the `(i, j)`-entry of `diagInvSqrtMat pVec`. -/
@[simp, grind =]
theorem diagInvSqrtMat_apply (pVec : EuclideanSpace ℝ ι) (i j : ι) :
    diagInvSqrtMat pVec i j = if i = j then (Real.sqrt (pVec i))⁻¹ else 0 :=
  Matrix.diagonal_apply (fun k ↦ (Real.sqrt (pVec k))⁻¹) i j

/-- Evaluates the diagonal entry `(i, i)` of `diagInvSqrtMat pVec`. -/
theorem diagInvSqrtMat_apply_diag (pVec : EuclideanSpace ℝ ι) (i : ι) :
    diagInvSqrtMat pVec i i = (Real.sqrt (pVec i))⁻¹ := by
  simp

/-- `diagInvSqrtMat pVec` is a diagonal matrix. -/
theorem isDiag_diagInvSqrtMat (pVec : EuclideanSpace ℝ ι) :
    (diagInvSqrtMat pVec).IsDiag := by
  rw [diagInvSqrtMat_def]
  exact Matrix.isDiag_diagonal _

/-- `diagInvSqrtMat pVec` is a symmetric matrix. -/
theorem isSymm_diagInvSqrtMat (pVec : EuclideanSpace ℝ ι) :
    (diagInvSqrtMat pVec).IsSymm := by
  rw [diagInvSqrtMat_def]
  exact Matrix.isSymm_diagonal _

/-- When every entry of `pVec` is strictly positive, `diagInvSqrtMat pVec` is positive
definite. -/
theorem diagInvSqrtMat_posDef {pVec : EuclideanSpace ℝ ι} (hp : ∀ i, 0 < pVec i) :
    (diagInvSqrtMat pVec).PosDef := by
  rw [diagInvSqrtMat_def]
  exact Matrix.PosDef.diagonal (fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hp i)))

/-- When every entry of `pVec` is strictly positive, `diagInvSqrtMat pVec` is invertible
(`IsUnit`). -/
theorem diagInvSqrtMat_isUnit [Fintype ι] {pVec : EuclideanSpace ℝ ι} (hp : ∀ i, 0 < pVec i) :
    IsUnit (diagInvSqrtMat pVec) :=
  (diagInvSqrtMat_posDef hp).isUnit

/-- When every entry of `pVec` is strictly positive,
`diagInvSqrtMat pVec * (diagInvSqrtMat pVec)ᵀ = (Matrix.diagonal (fun i ↦ pVec i))⁻¹`. -/
theorem diagInvSqrtMat_mul_self [Fintype ι] {pVec : EuclideanSpace ℝ ι} (hp : ∀ i, 0 < pVec i) :
    diagInvSqrtMat pVec * (diagInvSqrtMat pVec)ᵀ = (Matrix.diagonal (fun i ↦ pVec i))⁻¹ := by
  rw [diagInvSqrtMat_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal (fun i ↦ (Real.sqrt (pVec i))⁻¹ * (Real.sqrt (pVec i))⁻¹) =
      Matrix.diagonal (fun i ↦ invVec pVec i) := by
    congr 1
    ext i
    rw [invVec_apply, ← mul_inv, Real.mul_self_sqrt (hp i).le]
  rw [hdiag]
  exact diagonal_invVec_eq_inv (fun i ↦ (hp i).ne')

/-- Congruence identity `D_k P_k D_k = I` when every entry of `pVec` is strictly positive. -/
theorem diagInvSqrtMat_mul_diag_mul [Fintype ι] {pVec : EuclideanSpace ℝ ι}
    (hp : ∀ i, 0 < pVec i) :
    diagInvSqrtMat pVec * Matrix.diagonal (fun i ↦ pVec i) * diagInvSqrtMat pVec = 1 := by
  rw [diagInvSqrtMat_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  have hdiag :
      (fun i ↦ (Real.sqrt (pVec i))⁻¹ * pVec i * (Real.sqrt (pVec i))⁻¹) = fun _ ↦ (1 : ℝ) := by
    ext i
    have hs : Real.sqrt (pVec i) ≠ 0 := (Real.sqrt_pos.mpr (hp i)).ne'
    have hsq : Real.sqrt (pVec i) ^ 2 = pVec i := Real.sq_sqrt (hp i).le
    field_simp
    exact hsq.symm
  rw [hdiag, Matrix.diagonal_one]

/-- Explicit matrix inverse `(diagInvSqrtMat pVec)⁻¹ = Matrix.diagonal (fun i ↦ √(pVec i))` when
every entry of `pVec` is strictly positive. -/
theorem diagInvSqrtMat_inv_eq [Fintype ι] {pVec : EuclideanSpace ℝ ι} (hp : ∀ i, 0 < pVec i) :
    (diagInvSqrtMat pVec)⁻¹ = Matrix.diagonal (fun i ↦ Real.sqrt (pVec i)) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [diagInvSqrtMat_def, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i ↦ Real.sqrt (pVec i) * (Real.sqrt (pVec i))⁻¹) = fun _ ↦ (1 : ℝ) := by
    ext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp i)).ne'
  rw [hdiag, Matrix.diagonal_one]

/-- Strict coordinate antitonicity of diagonal scaling: larger estimated curvature `pVec i < pVec j`
yields smaller mutation scaling `diagInvSqrtMat pVec j j < diagInvSqrtMat pVec i i`. -/
theorem diagInvSqrtMat_diag_antitone (pVec : EuclideanSpace ℝ ι) {i j : ι}
    (hi : 0 < pVec i) (hij : pVec i < pVec j) :
    diagInvSqrtMat pVec j j < diagInvSqrtMat pVec i i := by
  rw [diagInvSqrtMat_apply_diag, diagInvSqrtMat_apply_diag]
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr hi) (Real.sqrt_lt_sqrt hi.le hij)

/-- Under admissible `cfg` and invariant state `st`, every diagonal entry of
`diagInvSqrtMat st.pVec` lies in `[(Real.sqrt cfg.pMax)⁻¹, (Real.sqrt cfg.pMin)⁻¹]`. -/
theorem diagInvSqrtMat_safeguard_bounds [Fintype ι] {mSel lam : ℕ} {cfg : MaesParams mSel lam}
    {st : MaesState ι} (hcfg : cfg.IsAdmissible) (hst : st.IsInvariant cfg) (i : ι) :
    (Real.sqrt cfg.pMax)⁻¹ ≤ diagInvSqrtMat st.pVec i i ∧
      diagInvSqrtMat st.pVec i i ≤ (Real.sqrt cfg.pMin)⁻¹ := by
  obtain ⟨hmin, hmax⟩ := hst.pVec_bounds i
  have hsqrtMin : 0 < Real.sqrt cfg.pMin := Real.sqrt_pos.mpr hcfg.pMin_pos
  have hsqrtP : 0 < Real.sqrt (st.pVec i) := Real.sqrt_pos.mpr (hcfg.pMin_pos.trans_le hmin)
  rw [diagInvSqrtMat_apply_diag]
  exact ⟨inv_anti₀ hsqrtP (Real.sqrt_le_sqrt hmax), inv_anti₀ hsqrtMin (Real.sqrt_le_sqrt hmin)⟩

/-- Condition-ratio bound across coordinates under admissible `cfg` and invariant state `st`:
`diagInvSqrtMat st.pVec i i / diagInvSqrtMat st.pVec j j ≤ Real.sqrt (cfg.pMax / cfg.pMin)`. -/
theorem diagInvSqrtMat_cond_le [Fintype ι] {mSel lam : ℕ} {cfg : MaesParams mSel lam}
    {st : MaesState ι} (hcfg : cfg.IsAdmissible) (hst : st.IsInvariant cfg) (i j : ι) :
    diagInvSqrtMat st.pVec i i / diagInvSqrtMat st.pVec j j ≤
      Real.sqrt (cfg.pMax / cfg.pMin) := by
  have hi := (diagInvSqrtMat_safeguard_bounds hcfg hst i).2
  have hj := (diagInvSqrtMat_safeguard_bounds hcfg hst j).1
  have hpMax : 0 < cfg.pMax := hcfg.pMin_pos.trans hcfg.pMin_lt_pMax
  have hsqrtMaxInv : 0 < (Real.sqrt cfg.pMax)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hpMax)
  calc
    diagInvSqrtMat st.pVec i i / diagInvSqrtMat st.pVec j j
        ≤ (Real.sqrt cfg.pMin)⁻¹ / (Real.sqrt cfg.pMax)⁻¹ :=
          div_le_div₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hi hsqrtMaxInv hj
    _ = Real.sqrt cfg.pMax / Real.sqrt cfg.pMin := by
          rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    _ = Real.sqrt (cfg.pMax / cfg.pMin) := (Real.sqrt_div hpMax.le cfg.pMin).symm

end DiagInvSqrt

/-! ### Gaussian mutation laws -/

section GaussianMutation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standard `MAES` affine mutation point
`x_k^{(r)} = x_k^{\mathrm{rec}} + \sigma_k A_k z_k^{(r)}`. -/
@[expose] noncomputable def standardMaesMutation (xRec : EuclideanSpace ℝ ι) (sigma : ℝ)
    (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  xRec + sigma • A.toEuclideanLin z

/-- Definitional unfolding of `standardMaesMutation`. -/
theorem standardMaesMutation_def (xRec : EuclideanSpace ℝ ι) (sigma : ℝ)
    (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    standardMaesMutation xRec sigma A z = xRec + sigma • A.toEuclideanLin z :=
  rfl

/-- Diagonal conjugacy-scaled mutation direction `y_k^{(r)} = D_k z_k^{(r)}`. -/
@[expose] noncomputable def diagMutationDir (pVec z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (diagInvSqrtMat pVec).toEuclideanLin z

/-- Definitional unfolding of `diagMutationDir`. -/
theorem diagMutationDir_def (pVec z : EuclideanSpace ℝ ι) :
    diagMutationDir pVec z = (diagInvSqrtMat pVec).toEuclideanLin z :=
  rfl

/-- Evaluates the `i`-th coordinate of `diagMutationDir pVec z`. -/
@[simp, grind =]
theorem diagMutationDir_apply (pVec z : EuclideanSpace ℝ ι) (i : ι) :
    diagMutationDir pVec z i = (Real.sqrt (pVec i))⁻¹ * z i := by
  rw [diagMutationDir_def]
  change ((diagInvSqrtMat pVec) *ᵥ z.ofLp) i = _
  rw [diagInvSqrtMat_def, Matrix.mulVec_diagonal]

/-- Diagonal `MAES` offspring `x_k^{(r)} = x_k^{\mathrm{rec}} + \sigma_k y_k^{(r)}`. -/
@[expose] noncomputable def diagOffspring (xRec : EuclideanSpace ℝ ι) (sigma : ℝ)
    (pVec z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  xRec + sigma • diagMutationDir pVec z

/-- Definitional unfolding of `diagOffspring`. -/
theorem diagOffspring_def (xRec : EuclideanSpace ℝ ι) (sigma : ℝ)
    (pVec z : EuclideanSpace ℝ ι) :
    diagOffspring xRec sigma pVec z = xRec + sigma • diagMutationDir pVec z :=
  rfl

/-- Evaluates the `i`-th coordinate of `diagOffspring xRec sigma pVec z`. -/
@[simp, grind =]
theorem diagOffspring_apply (xRec : EuclideanSpace ℝ ι) (sigma : ℝ)
    (pVec z : EuclideanSpace ℝ ι) (i : ι) :
    diagOffspring xRec sigma pVec z i = xRec i + sigma * ((Real.sqrt (pVec i))⁻¹ * z i) := by
  rw [diagOffspring_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMutationDir_apply]

/-- Identification of `diagOffspring` with `standardMaesMutation` using `diagInvSqrtMat pVec`. -/
theorem diagOffspring_eq_standardMaesMutation (xRec : EuclideanSpace ℝ ι) (sigma : ℝ)
    (pVec z : EuclideanSpace ℝ ι) :
    diagOffspring xRec sigma pVec z =
      standardMaesMutation xRec sigma (diagInvSqrtMat pVec) z :=
  rfl

/-- Distribution law of standard `MAES` mutations: pushing forward the standard Gaussian by
`standardMaesMutation xRec sigma A` yields `multivariateGaussian xRec ((sigma ^ 2) • (A * Aᵀ))`. -/
theorem law_standardMaesMutation (xRec : EuclideanSpace ℝ ι) (sigma : ℝ) (A : Matrix ι ι ℝ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
        (standardMaesMutation xRec sigma A) =
      ProbabilityTheory.multivariateGaussian xRec ((sigma ^ 2) • (A * Aᵀ)) := by
  have hfun : standardMaesMutation xRec sigma A =
      fun z ↦ (sigma • A).toEuclideanLin z + xRec := by
    ext z i
    simp [standardMaesMutation_def, add_comm]
  have hcov : (sigma • A) * (1 : Matrix ι ι ℝ) * (sigma • A)ᵀ = (sigma ^ 2) • (A * Aᵀ) := by
    rw [Matrix.mul_one, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  rw [hfun, ← ProbabilityTheory.multivariateGaussian_zero_one]
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (sigma • A) xRec
  simpa only [map_zero, zero_add, hcov] using h

/-- Distribution law of diagonal mutation directions: when `∀ i, 0 < pVec i`,
`diagMutationDir pVec` maps the standard Gaussian to
`multivariateGaussian 0 (Matrix.diagonal (fun i ↦ pVec i))⁻¹`. -/
theorem law_diagMutationDir {pVec : EuclideanSpace ℝ ι} (hp : ∀ i, 0 < pVec i) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map (diagMutationDir pVec) =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal (fun i ↦ pVec i))⁻¹ := by
  have hfun : diagMutationDir pVec = standardMaesMutation 0 1 (diagInvSqrtMat pVec) := by
    ext z i
    simp [standardMaesMutation_def, diagMutationDir_def]
  rw [hfun, law_standardMaesMutation, one_pow, one_smul, diagInvSqrtMat_mul_self hp]

/-- Distribution law of diagonal `MAES` offspring: when `∀ i, 0 < pVec i`,
`diagOffspring xRec sigma pVec` maps the standard Gaussian to
`multivariateGaussian xRec ((sigma ^ 2) • (Matrix.diagonal (fun i ↦ pVec i))⁻¹)`. -/
theorem law_diagOffspring (xRec : EuclideanSpace ℝ ι) (sigma : ℝ)
    {pVec : EuclideanSpace ℝ ι} (hp : ∀ i, 0 < pVec i) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
        (diagOffspring xRec sigma pVec) =
      ProbabilityTheory.multivariateGaussian xRec
        ((sigma ^ 2) • (Matrix.diagonal (fun i ↦ pVec i))⁻¹) := by
  have hfun : diagOffspring xRec sigma pVec =
      standardMaesMutation xRec sigma (diagInvSqrtMat pVec) :=
    rfl
  rw [hfun, law_standardMaesMutation, diagInvSqrtMat_mul_self hp]

/-- Coordinatewise variance of the diagonal mutation direction `y = D_k z` equals `(pVec i)⁻¹`
whenever every entry of `pVec` is strictly positive. -/
theorem variance_diagMutationDir_coord {pVec : EuclideanSpace ℝ ι} (hp : ∀ i, 0 < pVec i)
    (i : ι) :
    ProbabilityTheory.variance (fun y : EuclideanSpace ℝ ι ↦ y i)
        ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map (diagMutationDir pVec)) =
      (pVec i)⁻¹ := by
  have hS : ((Matrix.diagonal (fun j ↦ pVec j))⁻¹).PosSemidef :=
    (Matrix.PosSemidef.diagonal (fun j ↦ (hp j).le)).inv
  rw [law_diagMutationDir hp, ProbabilityTheory.variance_eval_multivariateGaussian hS i,
    ← diagonal_invVec_eq_inv (fun j ↦ (hp j).ne'), Matrix.diagonal_apply_eq, invVec_apply]

end GaussianMutation

/-! ### Selection, recombination, evolution path, and step-size update -/

section SelectionAndRecombination

variable {ι : Type*}

/-- Permutation of `Fin lam` sorting candidate offspring `x : Fin lam → EuclideanSpace ℝ ι` in
monotone nondecreasing order of `fNoisy`. -/
@[expose] noncomputable def selectSortPerm {lam : ℕ} (fNoisy : EuclideanSpace ℝ ι → ℝ)
    (x : Fin lam → EuclideanSpace ℝ ι) : Equiv.Perm (Fin lam) :=
  Tuple.sort (fun r ↦ fNoisy (x r))

/-- Definitional unfolding of `selectSortPerm`. -/
theorem selectSortPerm_def {lam : ℕ} (fNoisy : EuclideanSpace ℝ ι → ℝ)
    (x : Fin lam → EuclideanSpace ℝ ι) :
    selectSortPerm fNoisy x = Tuple.sort (fun r ↦ fNoisy (x r)) :=
  rfl

/-- Sorted objective values `r ↦ fNoisy (x (selectSortPerm fNoisy x r))` are monotone
nondecreasing. -/
theorem monotone_fNoisy_selectSortPerm {lam : ℕ} (fNoisy : EuclideanSpace ℝ ι → ℝ)
    (x : Fin lam → EuclideanSpace ℝ ι) :
    Monotone (fun r : Fin lam ↦ fNoisy (x (selectSortPerm fNoisy x r))) :=
  Tuple.monotone_sort (fun r ↦ fNoisy (x r))

/-- Every selected candidate (`r < mSel`) has objective value `≤` every unselected candidate
(`mSel ≤ s`). -/
theorem fNoisy_selected_le_unselected {lam mSel : ℕ} (fNoisy : EuclideanSpace ℝ ι → ℝ)
    (x : Fin lam → EuclideanSpace ℝ ι) {r s : Fin lam} (hr : (r : ℕ) < mSel)
    (hs : mSel ≤ (s : ℕ)) :
    fNoisy (x (selectSortPerm fNoisy x r)) ≤ fNoisy (x (selectSortPerm fNoisy x s)) :=
  monotone_fNoisy_selectSortPerm fNoisy x (Fin.le_def.mpr (hr.trans_le hs).le)

/-- Extracts the first `mSel` candidates under ranking permutation `perm : Equiv.Perm (Fin lam)`. -/
@[expose] def selectedCandidates {mSel lam : ℕ} {α : Type*} (hmSel : mSel ≤ lam)
    (perm : Equiv.Perm (Fin lam)) (x : Fin lam → α) (r : Fin mSel) : α :=
  x (perm (Fin.castLE hmSel r))

/-- Definitional unfolding of `selectedCandidates`. -/
theorem selectedCandidates_def {mSel lam : ℕ} {α : Type*} (hmSel : mSel ≤ lam)
    (perm : Equiv.Perm (Fin lam)) (x : Fin lam → α) (r : Fin mSel) :
    selectedCandidates hmSel perm x r = x (perm (Fin.castLE hmSel r)) :=
  rfl

/-- Weighted recombination point `x_{k+1}^{\mathrm{rec}} = \sum_{r=1}^{\mu_{\mathrm{sel}}}
w_r x_k^{(r:\lambda)}`. -/
@[expose] noncomputable def recombPoint {mSel : ℕ} (weights : Fin mSel → ℝ)
    (xSel : Fin mSel → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ r : Fin mSel, weights r • xSel r

/-- Definitional unfolding of `recombPoint`. -/
theorem recombPoint_def {mSel : ℕ} (weights : Fin mSel → ℝ)
    (xSel : Fin mSel → EuclideanSpace ℝ ι) :
    recombPoint weights xSel = ∑ r : Fin mSel, weights r • xSel r :=
  rfl

/-- Evaluates the `i`-th coordinate of `recombPoint weights xSel`. -/
@[simp, grind =]
theorem recombPoint_apply {mSel : ℕ} (weights : Fin mSel → ℝ)
    (xSel : Fin mSel → EuclideanSpace ℝ ι) (i : ι) :
    recombPoint weights xSel i = ∑ r : Fin mSel, weights r * xSel r i := by
  rw [recombPoint_def, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul]

/-- Normalized recombination displacement direction
`d_k = \sigma_k^{-1} (x_{k+1}^{\mathrm{rec}} - x_k^{\mathrm{rec}})`. -/
@[expose] noncomputable def recombDir (xRecNext xRec : EuclideanSpace ℝ ι) (sigma : ℝ) :
    EuclideanSpace ℝ ι :=
  sigma⁻¹ • (xRecNext - xRec)

/-- Definitional unfolding of `recombDir`. -/
theorem recombDir_def (xRecNext xRec : EuclideanSpace ℝ ι) (sigma : ℝ) :
    recombDir xRecNext xRec sigma = sigma⁻¹ • (xRecNext - xRec) :=
  rfl

/-- Evaluates the `i`-th coordinate of `recombDir xRecNext xRec sigma`. -/
@[simp, grind =]
theorem recombDir_apply (xRecNext xRec : EuclideanSpace ℝ ι) (sigma : ℝ) (i : ι) :
    recombDir xRecNext xRec sigma i = sigma⁻¹ * (xRecNext i - xRec i) :=
  rfl

/-- Recombination distribution direction `z_k^{\mathrm{rec}} = \sum_{r=1}^{\mu_{\mathrm{sel}}}
w_r z_k^{(r:\lambda)}`. -/
@[expose] noncomputable def zRecomb {mSel : ℕ} (weights : Fin mSel → ℝ)
    (zSel : Fin mSel → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∑ r : Fin mSel, weights r • zSel r

/-- Definitional unfolding of `zRecomb`. -/
theorem zRecomb_def {mSel : ℕ} (weights : Fin mSel → ℝ)
    (zSel : Fin mSel → EuclideanSpace ℝ ι) :
    zRecomb weights zSel = ∑ r : Fin mSel, weights r • zSel r :=
  rfl

/-- Evaluates the `i`-th coordinate of `zRecomb weights zSel`. -/
@[simp, grind =]
theorem zRecomb_apply {mSel : ℕ} (weights : Fin mSel → ℝ)
    (zSel : Fin mSel → EuclideanSpace ℝ ι) (i : ι) :
    zRecomb weights zSel i = ∑ r : Fin mSel, weights r * zSel r i := by
  rw [zRecomb_def, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul]

/-- Recombining diagonal offspring with weights summing to `1` recovers
`xRec + sigma • diagMutationDir pVec (zRecomb weights zSel)`. -/
theorem recombPoint_diagOffspring_eq [Fintype ι] [DecidableEq ι] {mSel : ℕ}
    {weights : Fin mSel → ℝ} (hw : ∑ r : Fin mSel, weights r = 1)
    (xRec : EuclideanSpace ℝ ι) (sigma : ℝ) (pVec : EuclideanSpace ℝ ι)
    (zSel : Fin mSel → EuclideanSpace ℝ ι) :
    recombPoint weights (fun r ↦ diagOffspring xRec sigma pVec (zSel r)) =
      xRec + sigma • diagMutationDir pVec (zRecomb weights zSel) := by
  ext i
  rw [recombPoint_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMutationDir_apply,
    zRecomb_apply]
  calc
    ∑ r : Fin mSel, weights r * diagOffspring xRec sigma pVec (zSel r) i
        = ∑ r : Fin mSel,
            (weights r * xRec i +
              sigma * ((Real.sqrt (pVec i))⁻¹ * (weights r * zSel r i))) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [diagOffspring_apply]
          ring
    _ = (∑ r : Fin mSel, weights r) * xRec i +
          sigma * ((Real.sqrt (pVec i))⁻¹ * ∑ r : Fin mSel, weights r * zSel r i) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    _ = xRec i + sigma * ((Real.sqrt (pVec i))⁻¹ * ∑ r : Fin mSel, weights r * zSel r i) := by
          rw [hw, one_mul]

/-- Normalized displacement direction of recombined diagonal offspring equals
`diagMutationDir pVec (zRecomb weights zSel)` when weights sum to `1` and `sigma ≠ 0`. -/
theorem recombDir_diagOffspring_eq [Fintype ι] [DecidableEq ι] {mSel : ℕ}
    {weights : Fin mSel → ℝ} (hw : ∑ r : Fin mSel, weights r = 1)
    (xRec : EuclideanSpace ℝ ι) {sigma : ℝ} (hsigma : sigma ≠ 0)
    (pVec : EuclideanSpace ℝ ι) (zSel : Fin mSel → EuclideanSpace ℝ ι) :
    recombDir (recombPoint weights (fun r ↦ diagOffspring xRec sigma pVec (zSel r))) xRec sigma =
      diagMutationDir pVec (zRecomb weights zSel) := by
  rw [recombDir_def, recombPoint_diagOffspring_eq hw, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hsigma, one_smul]

/-- Evolution path update
`p_{\sigma, k+1} = (1 - c_\sigma) p_{\sigma, k} + c_\sigma z_k^{\mathrm{rec}}`. -/
@[expose] noncomputable def pSigmaUpdate (cSigma : ℝ) (pSigma zRec : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (1 - cSigma) • pSigma + cSigma • zRec

/-- Definitional unfolding of `pSigmaUpdate`. -/
theorem pSigmaUpdate_def (cSigma : ℝ) (pSigma zRec : EuclideanSpace ℝ ι) :
    pSigmaUpdate cSigma pSigma zRec = (1 - cSigma) • pSigma + cSigma • zRec :=
  rfl

/-- Evaluates the `i`-th coordinate of `pSigmaUpdate cSigma pSigma zRec`. -/
@[simp, grind =]
theorem pSigmaUpdate_apply (cSigma : ℝ) (pSigma zRec : EuclideanSpace ℝ ι) (i : ι) :
    pSigmaUpdate cSigma pSigma zRec i = (1 - cSigma) * pSigma i + cSigma * zRec i :=
  rfl

end SelectionAndRecombination

section StepSizeUpdate

/-- Expected Euclidean norm `\mathbb{E} \|u\|` of a standard Gaussian vector
`u \sim \mathcal{N}(0, I)` in `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def expectedStdGaussianNorm (ι : Type*) [Fintype ι] : ℝ :=
  ∫ u : EuclideanSpace ℝ ι, ‖u‖ ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι))

/-- Definitional unfolding of `expectedStdGaussianNorm`. -/
theorem expectedStdGaussianNorm_def (ι : Type*) [Fintype ι] :
    expectedStdGaussianNorm ι =
      ∫ u : EuclideanSpace ℝ ι, ‖u‖ ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) :=
  rfl

/-- Integrability of `u ↦ ‖u‖` under the standard Gaussian measure on `EuclideanSpace ℝ ι`. -/
theorem integrable_norm_stdGaussian (ι : Type*) [Fintype ι] :
    MeasureTheory.Integrable (fun u : EuclideanSpace ℝ ι ↦ ‖u‖)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) :=
  ProbabilityTheory.IsGaussian.integrable_id.norm

/-- Strict positivity of `expectedStdGaussianNorm ι` whenever `Nonempty ι`. -/
theorem expectedStdGaussianNorm_pos (ι : Type*) [Fintype ι] [Nonempty ι] :
    0 < expectedStdGaussianNorm ι := by
  classical
  rw [expectedStdGaussianNorm_def]
  have hnonneg : 0 ≤ ∫ u : EuclideanSpace ℝ ι, ‖u‖
      ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) :=
    MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  refine lt_of_le_of_ne hnonneg (fun hzero ↦ ?_)
  have hae :
      (fun u : EuclideanSpace ℝ ι ↦ ‖u‖) =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)]
        0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (MeasureTheory.ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_norm_stdGaussian ι)).mp hzero.symm
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcoord_ae :
      (fun u : EuclideanSpace ℝ ι ↦ u i₀) =ᵐ[ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)]
        0 := by
    filter_upwards [hae] with u hu
    have hu0 : u = 0 := norm_eq_zero.mp hu
    simp [hu0]
  have hvar0 :
      ProbabilityTheory.variance (fun u : EuclideanSpace ℝ ι ↦ u i₀)
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
    rw [ProbabilityTheory.variance_congr hcoord_ae, ProbabilityTheory.variance_zero]
  have hvar1 :
      ProbabilityTheory.variance (fun u : EuclideanSpace ℝ ι ↦ u i₀)
          (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
    rw [← ProbabilityTheory.multivariateGaussian_zero_one,
      ProbabilityTheory.variance_eval_multivariateGaussian Matrix.PosSemidef.one i₀]
    simp
  linarith

/-- Unsafeguarded cumulative step-size update
`\sigma_k \exp((c_\sigma / d_\sigma) (\|p_{\sigma, k+1}\| / e_\sigma - 1))`. -/
@[expose] noncomputable def sigmaRawUpdate {ι : Type*} [Fintype ι] (sigma cSigma dSigma eSigma : ℝ)
    (pSigmaNext : EuclideanSpace ℝ ι) : ℝ :=
  sigma * Real.exp ((cSigma / dSigma) * (‖pSigmaNext‖ / eSigma - 1))

/-- Definitional unfolding of `sigmaRawUpdate`. -/
theorem sigmaRawUpdate_def {ι : Type*} [Fintype ι] (sigma cSigma dSigma eSigma : ℝ)
    (pSigmaNext : EuclideanSpace ℝ ι) :
    sigmaRawUpdate sigma cSigma dSigma eSigma pSigmaNext =
      sigma * Real.exp ((cSigma / dSigma) * (‖pSigmaNext‖ / eSigma - 1)) :=
  rfl

/-- Strict positivity of `sigmaRawUpdate` whenever `0 < sigma`. -/
theorem sigmaRawUpdate_pos {ι : Type*} [Fintype ι] {sigma : ℝ} (hsigma : 0 < sigma)
    (cSigma dSigma eSigma : ℝ) (pSigmaNext : EuclideanSpace ℝ ι) :
    0 < sigmaRawUpdate sigma cSigma dSigma eSigma pSigmaNext := by
  rw [sigmaRawUpdate_def]
  exact mul_pos hsigma (Real.exp_pos _)

/-- Step-size expansion characterization: under positive parameters,
`sigma < sigmaRawUpdate ...` if and only if `eSigma < ‖pSigmaNext‖`. -/
theorem sigmaRawUpdate_gt_iff {ι : Type*} [Fintype ι] {sigma cSigma dSigma eSigma : ℝ}
    (hsigma : 0 < sigma) (hc : 0 < cSigma) (hd : 0 < dSigma) (he : 0 < eSigma)
    (pSigmaNext : EuclideanSpace ℝ ι) :
    sigma < sigmaRawUpdate sigma cSigma dSigma eSigma pSigmaNext ↔ eSigma < ‖pSigmaNext‖ := by
  rw [sigmaRawUpdate_def, lt_mul_iff_one_lt_right hsigma, Real.one_lt_exp_iff,
    mul_pos_iff_of_pos_left (div_pos hc hd), sub_pos, one_lt_div he]

/-- Step-size contraction characterization: under positive parameters,
`sigmaRawUpdate ... < sigma` if and only if `‖pSigmaNext‖ < eSigma`. -/
theorem sigmaRawUpdate_lt_iff {ι : Type*} [Fintype ι] {sigma cSigma dSigma eSigma : ℝ}
    (hsigma : 0 < sigma) (hc : 0 < cSigma) (hd : 0 < dSigma) (he : 0 < eSigma)
    (pSigmaNext : EuclideanSpace ℝ ι) :
    sigmaRawUpdate sigma cSigma dSigma eSigma pSigmaNext < sigma ↔ ‖pSigmaNext‖ < eSigma := by
  have hcd : 0 < cSigma / dSigma := div_pos hc hd
  rw [sigmaRawUpdate_def, mul_lt_iff_lt_one_right hsigma, Real.exp_lt_one_iff]
  constructor
  · intro h
    have hsub : ‖pSigmaNext‖ / eSigma - 1 < 0 := by nlinarith
    rwa [sub_lt_zero, div_lt_one he] at hsub
  · intro h
    exact mul_neg_of_pos_of_neg hcd (sub_lt_zero.mpr ((div_lt_one he).mpr h))

/-- Step-size invariance characterization: under positive parameters,
`sigmaRawUpdate ... = sigma` if and only if `‖pSigmaNext‖ = eSigma`. -/
theorem sigmaRawUpdate_eq_iff {ι : Type*} [Fintype ι] {sigma cSigma dSigma eSigma : ℝ}
    (hsigma : 0 < sigma) (hc : 0 < cSigma) (hd : 0 < dSigma) (he : 0 < eSigma)
    (pSigmaNext : EuclideanSpace ℝ ι) :
    sigmaRawUpdate sigma cSigma dSigma eSigma pSigmaNext = sigma ↔ ‖pSigmaNext‖ = eSigma := by
  rw [sigmaRawUpdate_def, mul_eq_left₀ hsigma.ne', Real.exp_eq_one_iff,
    mul_eq_zero_iff_left (div_pos hc hd).ne', sub_eq_zero, div_eq_one_iff_eq he.ne']

/-- Safeguarded global step-size update projecting `sigmaRawUpdate` onto
`[cfg.sigmaMin, cfg.sigmaMax]`. -/
@[expose] noncomputable def sigmaSafeUpdate {ι : Type*} [Fintype ι] {mSel lam : ℕ}
    (cfg : MaesParams mSel lam) (sigma : ℝ) (pSigmaNext : EuclideanSpace ℝ ι) : ℝ :=
  safeguardEntry cfg.sigmaMin cfg.sigmaMax
    (sigmaRawUpdate sigma cfg.cSigma cfg.dSigma cfg.eSigma pSigmaNext)

/-- Definitional unfolding of `sigmaSafeUpdate`. -/
theorem sigmaSafeUpdate_def {ι : Type*} [Fintype ι] {mSel lam : ℕ}
    (cfg : MaesParams mSel lam) (sigma : ℝ) (pSigmaNext : EuclideanSpace ℝ ι) :
    sigmaSafeUpdate cfg sigma pSigmaNext =
      safeguardEntry cfg.sigmaMin cfg.sigmaMax
        (sigmaRawUpdate sigma cfg.cSigma cfg.dSigma cfg.eSigma pSigmaNext) :=
  rfl

/-- Under admissible `cfg`, `sigmaSafeUpdate` always lies in `[cfg.sigmaMin, cfg.sigmaMax]`. -/
theorem sigmaSafeUpdate_mem_Icc {ι : Type*} [Fintype ι] {mSel lam : ℕ}
    {cfg : MaesParams mSel lam} (hcfg : cfg.IsAdmissible) (sigma : ℝ)
    (pSigmaNext : EuclideanSpace ℝ ι) :
    sigmaSafeUpdate cfg sigma pSigmaNext ∈ Set.Icc cfg.sigmaMin cfg.sigmaMax := by
  rw [sigmaSafeUpdate_def]
  exact safeguardEntry_mem_Icc hcfg.sigmaMin_le_sigmaMax _

end StepSizeUpdate

/-! ### Full Algorithm 1 and time-varying multi-step trajectories -/

section AlgorithmOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One full iteration of the diagonal conjugacy-based `MAES` (`DMADFO`) method: diagonal
inverse-square-root mutation scaling, offspring generation, objective-value ranking and selection,
recombination, normalized direction computation, raw diagonal conjugacy update and safeguarding,
evolution-path update, and safeguarded step-size adaptation. -/
@[expose]
noncomputable def dmadfoStep {mSel lam : ℕ} (cfg : MaesParams mSel lam) (hmSel : mSel ≤ lam)
    (st : MaesState ι) (fNoisy : EuclideanSpace ℝ ι → ℝ)
    (z : Fin lam → EuclideanSpace ℝ ι) : MaesState ι :=
  let x : Fin lam → EuclideanSpace ℝ ι := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
  let perm := selectSortPerm fNoisy x
  let xSel : Fin mSel → EuclideanSpace ℝ ι := selectedCandidates hmSel perm x
  let xRecNext := recombPoint cfg.weights xSel
  let dCurr := recombDir xRecNext st.xRec st.sigma
  let tau := hadamardProd st.dPrev dCurr
  let pHat := rawAlgDiagVec cfg.penaltyParams st.pVec tau cfg.rule
  let pNext := componentwiseSafeguard cfg.pMin cfg.pMax pHat
  let zSel : Fin mSel → EuclideanSpace ℝ ι := selectedCandidates hmSel perm z
  let zRec := zRecomb cfg.weights zSel
  let pSigmaNext := pSigmaUpdate cfg.cSigma st.pSigma zRec
  let sigmaNext := sigmaSafeUpdate cfg st.sigma pSigmaNext
  { xRec := xRecNext
    sigma := sigmaNext
    pVec := pNext
    dPrev := dCurr
    pSigma := pSigmaNext }

/-- Definitional unfolding of `dmadfoStep`. -/
theorem dmadfoStep_def {mSel lam : ℕ} (cfg : MaesParams mSel lam) (hmSel : mSel ≤ lam)
    (st : MaesState ι) (fNoisy : EuclideanSpace ℝ ι → ℝ)
    (z : Fin lam → EuclideanSpace ℝ ι) :
    dmadfoStep cfg hmSel st fNoisy z =
      let x : Fin lam → EuclideanSpace ℝ ι :=
        fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
      let perm := selectSortPerm fNoisy x
      let xSel : Fin mSel → EuclideanSpace ℝ ι := selectedCandidates hmSel perm x
      let xRecNext := recombPoint cfg.weights xSel
      let dCurr := recombDir xRecNext st.xRec st.sigma
      let tau := hadamardProd st.dPrev dCurr
      let pHat := rawAlgDiagVec cfg.penaltyParams st.pVec tau cfg.rule
      let pNext := componentwiseSafeguard cfg.pMin cfg.pMax pHat
      let zSel : Fin mSel → EuclideanSpace ℝ ι := selectedCandidates hmSel perm z
      let zRec := zRecomb cfg.weights zSel
      let pSigmaNext := pSigmaUpdate cfg.cSigma st.pSigma zRec
      let sigmaNext := sigmaSafeUpdate cfg st.sigma pSigmaNext
      { xRec := xRecNext
        sigma := sigmaNext
        pVec := pNext
        dPrev := dCurr
        pSigma := pSigmaNext } :=
  rfl

/-- One iteration of `dmadfoStep` preserves `MaesState.IsInvariant`. -/
theorem dmadfoStep_isInvariant {mSel lam : ℕ} {cfg : MaesParams mSel lam} (hmSel : mSel ≤ lam)
    {st : MaesState ι} (hcfg : cfg.IsAdmissible) :
    st.IsInvariant cfg →
      ∀ (fNoisy : EuclideanSpace ℝ ι → ℝ) (z : Fin lam → EuclideanSpace ℝ ι),
        (dmadfoStep cfg hmSel st fNoisy z).IsInvariant cfg := by
  intro _ fNoisy z
  rw [dmadfoStep_def]
  dsimp only
  rw [sigmaSafeUpdate_def]
  exact MaesState.isInvariant_mk_of_safeguard hcfg _ _ _ _ _

/-- Time-varying multi-step `MAES` (`DMADFO`) trajectory generated by Algorithm 1 when step `t`
evaluates the noisy oracle `fNoisy t` on independent sample batch `z t`. -/
@[expose]
noncomputable def dmadfoTraj {mSel lam : ℕ} (cfg : MaesParams mSel lam) (hmSel : mSel ≤ lam)
    (st₀ : MaesState ι) (fNoisy : ℕ → EuclideanSpace ℝ ι → ℝ)
    (z : ℕ → Fin lam → EuclideanSpace ℝ ι) : ℕ → MaesState ι
  | 0 => st₀
  | t + 1 => dmadfoStep cfg hmSel (dmadfoTraj cfg hmSel st₀ fNoisy z t) (fNoisy t) (z t)

/-- Base case of `dmadfoTraj` at step `0`. -/
@[simp, grind =]
theorem dmadfoTraj_zero {mSel lam : ℕ} (cfg : MaesParams mSel lam) (hmSel : mSel ≤ lam)
    (st₀ : MaesState ι) (fNoisy : ℕ → EuclideanSpace ℝ ι → ℝ)
    (z : ℕ → Fin lam → EuclideanSpace ℝ ι) :
    dmadfoTraj cfg hmSel st₀ fNoisy z 0 = st₀ :=
  rfl

/-- Recursive step equation of `dmadfoTraj` at step `t + 1`. -/
@[simp, grind =]
theorem dmadfoTraj_succ {mSel lam : ℕ} (cfg : MaesParams mSel lam) (hmSel : mSel ≤ lam)
    (st₀ : MaesState ι) (fNoisy : ℕ → EuclideanSpace ℝ ι → ℝ)
    (z : ℕ → Fin lam → EuclideanSpace ℝ ι) (t : ℕ) :
    dmadfoTraj cfg hmSel st₀ fNoisy z (t + 1) =
      dmadfoStep cfg hmSel (dmadfoTraj cfg hmSel st₀ fNoisy z t) (fNoisy t) (z t) :=
  rfl

/-- Every state along `dmadfoTraj` preserves `MaesState.IsInvariant cfg` for arbitrary
time-varying noisy oracle evaluations `fNoisy : ℕ → _ → ℝ` and sample batches `z : ℕ → _`. -/
theorem dmadfoTraj_isInvariant {mSel lam : ℕ} {cfg : MaesParams mSel lam} (hmSel : mSel ≤ lam)
    {st₀ : MaesState ι} (hcfg : cfg.IsAdmissible) (hst₀ : st₀.IsInvariant cfg)
    (fNoisy : ℕ → EuclideanSpace ℝ ι → ℝ) (z : ℕ → Fin lam → EuclideanSpace ℝ ι) (t : ℕ) :
    (dmadfoTraj cfg hmSel st₀ fNoisy z t).IsInvariant cfg := by
  induction t with
  | zero => exact hst₀
  | succ t ih => exact dmadfoStep_isInvariant hmSel hcfg ih (fNoisy t) (z t)

/-- Constant-oracle, constant-batch specialization of `dmadfoTraj` agrees with `Function.iterate`
of `dmadfoStep`. -/
theorem dmadfoTraj_const_eq_iterate {mSel lam : ℕ} (cfg : MaesParams mSel lam)
    (hmSel : mSel ≤ lam) (st₀ : MaesState ι) (fNoisy : EuclideanSpace ℝ ι → ℝ)
    (z : Fin lam → EuclideanSpace ℝ ι) (k : ℕ) :
    dmadfoTraj cfg hmSel st₀ (fun _ ↦ fNoisy) (fun _ ↦ z) k =
      (fun s ↦ dmadfoStep cfg hmSel s fNoisy z)^[k] st₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dmadfoTraj_succ cfg hmSel, ih, Function.iterate_succ_apply']

/-- Iterating `dmadfoStep` `k` times with a fixed oracle and sample batch preserves
`MaesState.IsInvariant` (special case of `dmadfoTraj_isInvariant`). -/
theorem dmadfoStep_iter_isInvariant {mSel lam : ℕ} {cfg : MaesParams mSel lam}
    (hmSel : mSel ≤ lam) {st : MaesState ι} (hcfg : cfg.IsAdmissible)
    (hst : st.IsInvariant cfg) (fNoisy : EuclideanSpace ℝ ι → ℝ)
    (z : Fin lam → EuclideanSpace ℝ ι) (k : ℕ) :
    ((fun s ↦ dmadfoStep cfg hmSel s fNoisy z)^[k] st).IsInvariant cfg := by
  rw [← dmadfoTraj_const_eq_iterate]
  exact dmadfoTraj_isInvariant hmSel hcfg hst _ _ k

/-- Under admissible `cfg` and invariant `st`, the generated displacement direction `d_k` stored
in `(dmadfoStep cfg hmSel st fNoisy z).dPrev` equals `D_k z_k^{\mathrm{rec}}`. -/
theorem dmadfoStep_dPrev_eq_diagMutationDir {mSel lam : ℕ} {cfg : MaesParams mSel lam}
    (hmSel : mSel ≤ lam) {st : MaesState ι} (hcfg : cfg.IsAdmissible) (hst : st.IsInvariant cfg)
    (fNoisy : EuclideanSpace ℝ ι → ℝ) (z : Fin lam → EuclideanSpace ℝ ι) :
    (dmadfoStep cfg hmSel st fNoisy z).dPrev =
      diagMutationDir st.pVec
        (zRecomb cfg.weights
          (selectedCandidates hmSel
            (selectSortPerm fNoisy
              (fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)))
            z)) := by
  rw [dmadfoStep_def]
  dsimp only
  have hsel :
      selectedCandidates hmSel
          (selectSortPerm fNoisy (fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)))
          (fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)) =
        fun r ↦ diagOffspring st.xRec st.sigma st.pVec
          (selectedCandidates hmSel
            (selectSortPerm fNoisy (fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r))) z r) :=
    rfl
  rw [hsel]
  exact recombDir_diagOffspring_eq hcfg.sum_weights_eq_one st.xRec
    (hst.sigma_ne_zero hcfg) st.pVec _

/-- Along `dmadfoTraj`, the displacement direction generated at step `t` equals
`D_t z_t^{\mathrm{rec}}`. -/
theorem dmadfoTraj_dPrev_eq_diagMutationDir {mSel lam : ℕ} {cfg : MaesParams mSel lam}
    (hmSel : mSel ≤ lam) {st₀ : MaesState ι} (hcfg : cfg.IsAdmissible) (hst₀ : st₀.IsInvariant cfg)
    (fNoisy : ℕ → EuclideanSpace ℝ ι → ℝ) (z : ℕ → Fin lam → EuclideanSpace ℝ ι) (t : ℕ) :
    let st := dmadfoTraj cfg hmSel st₀ fNoisy z t
    (dmadfoTraj cfg hmSel st₀ fNoisy z (t + 1)).dPrev =
      diagMutationDir st.pVec
        (zRecomb cfg.weights
          (selectedCandidates hmSel
            (selectSortPerm (fNoisy t)
              (fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z t r)))
            (z t))) :=
  dmadfoStep_dPrev_eq_diagMutationDir hmSel hcfg
    (dmadfoTraj_isInvariant hmSel hcfg hst₀ fNoisy z t) (fNoisy t) (z t)

/-- Under admissible `cfg` and invariant `st`, the pre-safeguard matrix computed at step `k`
via `rawAlgDiagMat` is the unique diagonal global minimizer of `matrixPenaltyObj`. -/
theorem dmadfoStep_rawDiag_isUniqueMin {mSel lam : ℕ} {cfg : MaesParams mSel lam}
    (hmSel : mSel ≤ lam) {st : MaesState ι} (hcfg : cfg.IsAdmissible) (hst : st.IsInvariant cfg)
    (fNoisy : EuclideanSpace ℝ ι → ℝ) (z : Fin lam → EuclideanSpace ℝ ι) :
    let stNext := dmadfoStep cfg hmSel st fNoisy z
    let PAlg :=
      rawAlgDiagMat cfg.penaltyParams st.pVec (hadamardProd st.dPrev stNext.dPrev) cfg.rule
    PAlg.IsDiag ∧
      IsMinOn (matrixPenaltyObj cfg.penaltyParams st.pVec st.dPrev stNext.dPrev)
        {Q : Matrix ι ι ℝ | Q.IsDiag} PAlg ∧
      (∀ Q : Matrix ι ι ℝ, Q.IsDiag →
        IsMinOn (matrixPenaltyObj cfg.penaltyParams st.pVec st.dPrev stNext.dPrev)
          {R : Matrix ι ι ℝ | R.IsDiag} Q →
        Q = PAlg) := by
  intro stNext PAlg
  have hprm : (cfg.rule.toPenaltyParams cfg.rho cfg.mu).IsAdmissible := by
    rw [← MaesParams.penaltyParams_def]
    exact hcfg.penaltyParams_isAdmissible
  have hp : ∀ i, st.pVec i ≠ 0 := hst.pVec_ne_zero hcfg
  refine ⟨isDiag_rawAlgDiagMat _ _ _ _, ?_, ?_⟩
  · simpa only [PAlg, MaesParams.penaltyParams_def] using
      isMinOn_matrixPenaltyObj_diag_rawAlgDiagMat hprm hp st.dPrev stNext.dPrev
  · intro Q hQ_diag hQ_min
    have hQ_min' :
        IsMinOn (matrixPenaltyObj (cfg.rule.toPenaltyParams cfg.rho cfg.mu) st.pVec
          st.dPrev stNext.dPrev) {R : Matrix ι ι ℝ | R.IsDiag} Q := by
      simpa only [MaesParams.penaltyParams_def] using hQ_min
    simpa only [PAlg, MaesParams.penaltyParams_def] using
      eq_rawAlgDiagMat_of_isDiag_isMinOn hprm hp hQ_diag hQ_min'

/-- At every step `t` along `dmadfoTraj`, the pre-safeguard matrix computed via `rawAlgDiagMat`
is the unique diagonal global minimizer of `matrixPenaltyObj`. -/
theorem dmadfoTraj_rawDiag_isUniqueMin {mSel lam : ℕ} {cfg : MaesParams mSel lam}
    (hmSel : mSel ≤ lam) {st₀ : MaesState ι} (hcfg : cfg.IsAdmissible) (hst₀ : st₀.IsInvariant cfg)
    (fNoisy : ℕ → EuclideanSpace ℝ ι → ℝ) (z : ℕ → Fin lam → EuclideanSpace ℝ ι) (t : ℕ) :
    let st := dmadfoTraj cfg hmSel st₀ fNoisy z t
    let stNext := dmadfoTraj cfg hmSel st₀ fNoisy z (t + 1)
    let PAlg :=
      rawAlgDiagMat cfg.penaltyParams st.pVec (hadamardProd st.dPrev stNext.dPrev) cfg.rule
    PAlg.IsDiag ∧
      IsMinOn (matrixPenaltyObj cfg.penaltyParams st.pVec st.dPrev stNext.dPrev)
        {Q : Matrix ι ι ℝ | Q.IsDiag} PAlg ∧
      (∀ Q : Matrix ι ι ℝ, Q.IsDiag →
        IsMinOn (matrixPenaltyObj cfg.penaltyParams st.pVec st.dPrev stNext.dPrev)
          {R : Matrix ι ι ℝ | R.IsDiag} Q →
        Q = PAlg) :=
  dmadfoStep_rawDiag_isUniqueMin hmSel hcfg
    (dmadfoTraj_isInvariant hmSel hcfg hst₀ fNoisy z t) (fNoisy t) (z t)

/-- At every step `t` along `dmadfoTraj`, pushing forward the standard Gaussian by the step-`t`
diagonal offspring map yields `multivariateGaussian st.xRec ((st.sigma ^ 2) • diag(st.pVec)⁻¹)`. -/
theorem dmadfoTraj_offspring_law {mSel lam : ℕ} {cfg : MaesParams mSel lam}
    (hmSel : mSel ≤ lam) {st₀ : MaesState ι} (hcfg : cfg.IsAdmissible) (hst₀ : st₀.IsInvariant cfg)
    (fNoisy : ℕ → EuclideanSpace ℝ ι → ℝ) (z : ℕ → Fin lam → EuclideanSpace ℝ ι) (t : ℕ) :
    let st := dmadfoTraj cfg hmSel st₀ fNoisy z t
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
        (diagOffspring st.xRec st.sigma st.pVec) =
      ProbabilityTheory.multivariateGaussian st.xRec
        ((st.sigma ^ 2) • (Matrix.diagonal (fun i ↦ st.pVec i))⁻¹) :=
  law_diagOffspring _ _ ((dmadfoTraj_isInvariant hmSel hcfg hst₀ fNoisy z t).pVec_pos hcfg)

/-- Under rank-based selection via `selectSortPerm`, the selected offspring have monotone
nondecreasing `fNoisy` values and every selected offspring has `fNoisy` value `≤` every unselected
offspring. -/
theorem dmadfoStep_selected_sorted {mSel lam : ℕ} (hmSel : mSel ≤ lam)
    (st : MaesState ι) (fNoisy : EuclideanSpace ℝ ι → ℝ) (z : Fin lam → EuclideanSpace ℝ ι) :
    let x := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
    let perm := selectSortPerm fNoisy x
    Monotone (fun r : Fin mSel ↦ fNoisy (selectedCandidates hmSel perm x r)) ∧
      (∀ (r : Fin mSel) (s : Fin lam), mSel ≤ (s : ℕ) →
        fNoisy (selectedCandidates hmSel perm x r) ≤ fNoisy (x (perm s))) := by
  intro x perm
  refine ⟨fun r₁ r₂ hr ↦ ?_, fun r s hs ↦ ?_⟩
  · dsimp only
    rw [selectedCandidates_def, selectedCandidates_def]
    exact monotone_fNoisy_selectSortPerm fNoisy x (Fin.le_def.mpr hr)
  · rw [selectedCandidates_def]
    exact fNoisy_selected_le_unselected fNoisy x r.isLt hs

end AlgorithmOne

/-! ### Concrete non-degenerate `Fin 2` witnesses -/

section Witnesses

/-- Invariance of `dmadfoStep` on the imported `finTwoMaesParamsWitness` and
`finTwoMaesStateWitness` for arbitrary `fNoisy` and `z`. -/
theorem finTwo_maesStateWitness_dmadfoStep_isInvariant
    (fNoisy : EuclideanSpace ℝ (Fin 2) → ℝ) (z : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    (dmadfoStep finTwoMaesParamsWitness (by decide) finTwoMaesStateWitness fNoisy z).IsInvariant
      finTwoMaesParamsWitness :=
  dmadfoStep_isInvariant (by decide) finTwoMaesParamsWitness_isAdmissible
    finTwoMaesStateWitness_isInvariant fNoisy z

/-- Concrete `Fin 2` `MAES` state for `dmadfoStep` evaluation: `xRec = 0`, `sigma = 2`,
`pVec = ![1, 4]`, `dPrev = ![1, 1]`, and `pSigma = 0`. -/
@[expose] noncomputable def finTwoMaesStepState : MaesState (Fin 2) where
  xRec := 0
  sigma := 2
  pVec := WithLp.toLp 2 ![1, 4]
  dPrev := WithLp.toLp 2 ![1, 1]
  pSigma := 0

private lemma finTwoMaesStepState_isInvariant :
    finTwoMaesStepState.IsInvariant finTwoMaesParamsWitness := by
  rw [MaesState.isInvariant_iff]
  have hs : finTwoMaesStepState.sigma = 2 := rfl
  have hp0 : finTwoMaesStepState.pVec 0 = 1 := rfl
  have hp1 : finTwoMaesStepState.pVec 1 = 4 := rfl
  have hsMin : finTwoMaesParamsWitness.sigmaMin = 1 / 10 := rfl
  have hsMax : finTwoMaesParamsWitness.sigmaMax = 10 := rfl
  have hpMin : finTwoMaesParamsWitness.pMin = 1 / 4 := rfl
  have hpMax : finTwoMaesParamsWitness.pMax = 8 := rfl
  refine ⟨⟨?_, ?_⟩, fun i ↦ ?_⟩
  · linarith
  · linarith
  · fin_cases i <;> dsimp
    · constructor <;> linarith
    · constructor <;> linarith

private lemma finTwo_norm_sq_eq {x : EuclideanSpace ℝ (Fin 2)} :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private def finTwoWitnessPerm : Equiv.Perm (Fin 4) :=
  Equiv.mk ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)

/-- Concrete non-degenerate `Fin 2` witness exercising one complete `dmadfoStep` iteration on
`finTwoMaesParamsWitness` and `finTwoMaesStepState` with `fNoisy x = ‖x‖ ^ 2` and
`z = ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 4],
WithLp.toLp 2 ![2, 2]]`: verifies initial state invariance, exact offspring objective values
`4 < 16 < 20 < 36`, exact recombined mean `![4 / 3, 4 / 3]`, displacement `![2 / 3, 2 / 3]`,
evolution path `![1 / 3, 2 / 3]`, step-size contraction `sigmaNext < 2`, direction identity
`dCurr = D_k z_k^{\mathrm{rec}}`, unique diagonal minimality of the pre-safeguard matrix, and
preservation of `MaesState.IsInvariant`. -/
theorem finTwo_dmadfoStep_concrete_witness :
    let cfg := finTwoMaesParamsWitness
    let st := finTwoMaesStepState
    let fNoisy : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let z : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 4], WithLp.toLp 2 ![2, 2]]
    let x := fun r ↦ diagOffspring st.xRec st.sigma st.pVec (z r)
    let perm := selectSortPerm fNoisy x
    let stNext := dmadfoStep cfg (by decide) st fNoisy z
    let zRec := zRecomb cfg.weights (selectedCandidates (by decide) perm z)
    let PAlg :=
      rawAlgDiagMat cfg.penaltyParams st.pVec (hadamardProd st.dPrev stNext.dPrev) cfg.rule
    st.IsInvariant cfg ∧
      fNoisy (x (perm 0)) = 4 ∧
      fNoisy (x (perm 1)) = 16 ∧
      fNoisy (x (perm 2)) = 20 ∧
      fNoisy (x (perm 3)) = 36 ∧
      fNoisy (x (perm 0)) < fNoisy (x (perm 1)) ∧
      fNoisy (x (perm 1)) < fNoisy (x (perm 2)) ∧
      fNoisy (x (perm 2)) < fNoisy (x (perm 3)) ∧
      stNext.xRec = WithLp.toLp 2 ![4 / 3, 4 / 3] ∧
      stNext.dPrev = WithLp.toLp 2 ![2 / 3, 2 / 3] ∧
      stNext.pSigma = WithLp.toLp 2 ![1 / 3, 2 / 3] ∧
      stNext.sigma < 2 ∧
      stNext.dPrev = diagMutationDir st.pVec zRec ∧
      PAlg.IsDiag ∧
      IsMinOn (matrixPenaltyObj cfg.penaltyParams st.pVec st.dPrev stNext.dPrev)
        {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag} PAlg ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsDiag →
        IsMinOn (matrixPenaltyObj cfg.penaltyParams st.pVec st.dPrev stNext.dPrev)
          {R : Matrix (Fin 2) (Fin 2) ℝ | R.IsDiag} Q →
        Q = PAlg) ∧
      stNext.IsInvariant cfg := by
  intro cfg st fNoisy z x perm stNext zRec PAlg
  have hst_inv : st.IsInvariant cfg := finTwoMaesStepState_isInvariant
  have hcfg_adm : cfg.IsAdmissible := finTwoMaesParamsWitness_isAdmissible
  have hxRec0 : st.xRec = 0 := rfl
  have hsigma2 : st.sigma = 2 := rfl
  have hp0 : st.pVec 0 = 1 := rfl
  have hp1 : st.pVec 1 = 4 := rfl
  have hsqrt1 : Real.sqrt (st.pVec 0) = 1 := by rw [hp0, Real.sqrt_one]
  have hsqrt4 : Real.sqrt (st.pVec 1) = 2 := by
    rw [hp1, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw0 : cfg.weights 0 = 2 / 3 := rfl
  have hw1 : cfg.weights 1 = 1 / 3 := rfl
  have hcSigma : cfg.cSigma = 1 / 2 := rfl
  have hdSigma : cfg.dSigma = 2 := rfl
  have heSigma : cfg.eSigma = 1 := rfl
  have hsMin : cfg.sigmaMin = 1 / 10 := rfl
  have hsMax : cfg.sigmaMax = 10 := rfl
  have hx_vals : ∀ r : Fin 4, x r 0 = 2 * z r 0 ∧ x r 1 = z r 1 := by
    intro r
    constructor
    · change diagOffspring st.xRec st.sigma st.pVec (z r) 0 = 2 * z r 0
      rw [diagOffspring_apply, hxRec0, hsigma2, hsqrt1]
      simp
    · change diagOffspring st.xRec st.sigma st.pVec (z r) 1 = z r 1
      rw [diagOffspring_apply, hxRec0, hsigma2, hsqrt4]
      simp
  have hf_vals :
      fNoisy (x 0) = 36 ∧ fNoisy (x 1) = 4 ∧ fNoisy (x 2) = 16 ∧ fNoisy (x 3) = 20 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [fNoisy, finTwo_norm_sq_eq, (hx_vals _).1, (hx_vals _).2]
      norm_num [z]
  have hmono_sig : Monotone (fun r : Fin 4 ↦ fNoisy (x (finTwoWitnessPerm r))) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      dsimp only [Fin.reduceFinMk, Fin.isValue, finTwoWitnessPerm, Equiv.coe_fn_mk] <;>
      norm_num [hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2] at *
  have hinj_f : Function.Injective (fun r : Fin 4 ↦ fNoisy (x r)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [Fin.reduceFinMk, Fin.isValue] at hab
    all_goals
      first | rfl | (norm_num [hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2] at hab)
  have hperm : perm = finTwoWitnessPerm := by
    have hcomp :
        (fun r ↦ fNoisy (x r)) ∘ perm = (fun r ↦ fNoisy (x r)) ∘ finTwoWitnessPerm :=
      Tuple.unique_monotone (monotone_fNoisy_selectSortPerm fNoisy x) hmono_sig
    exact Equiv.ext (congr_fun (hinj_f.comp_left hcomp))
  have hp0_val : perm 0 = 1 := by rw [hperm]; decide
  have hp1_val : perm 1 = 2 := by rw [hperm]; decide
  have hp2_val : perm 2 = 3 := by rw [hperm]; decide
  have hp3_val : perm 3 = 0 := by rw [hperm]; decide
  have hfx0 : fNoisy (x (perm 0)) = 4 := by rw [hp0_val, hf_vals.2.1]
  have hfx1 : fNoisy (x (perm 1)) = 16 := by rw [hp1_val, hf_vals.2.2.1]
  have hfx2 : fNoisy (x (perm 2)) = 20 := by rw [hp2_val, hf_vals.2.2.2]
  have hfx3 : fNoisy (x (perm 3)) = 36 := by rw [hp3_val, hf_vals.1]
  have hx0_vec : x 1 = WithLp.toLp 2 ![2, 0] := by
    ext i
    fin_cases i <;> dsimp
    · rw [(hx_vals 1).1]; norm_num [z]
    · rw [(hx_vals 1).2]; norm_num [z]
  have hx1_vec : x 2 = WithLp.toLp 2 ![0, 4] := by
    ext i
    fin_cases i <;> dsimp
    · rw [(hx_vals 2).1]; norm_num [z]
    · rw [(hx_vals 2).2]; norm_num [z]
  have hmSel : (2 : ℕ) ≤ 4 := by decide
  have hsel_x0 : selectedCandidates hmSel perm x 0 = WithLp.toLp 2 ![2, 0] := by
    rw [selectedCandidates_def]
    exact (congrArg x (by simpa using hp0_val)).trans hx0_vec
  have hsel_x1 : selectedCandidates hmSel perm x 1 = WithLp.toLp 2 ![0, 4] := by
    rw [selectedCandidates_def]
    exact (congrArg x (by simpa using hp1_val)).trans hx1_vec
  have hxRecNext : stNext.xRec = WithLp.toLp 2 ![4 / 3, 4 / 3] := by
    change recombPoint cfg.weights (selectedCandidates hmSel perm x) = _
    ext i
    rw [recombPoint_apply, Fin.sum_univ_two, hsel_x0, hsel_x1, hw0, hw1]
    fin_cases i <;> norm_num
  have hdCurr : stNext.dPrev = WithLp.toLp 2 ![2 / 3, 2 / 3] := by
    change recombDir stNext.xRec st.xRec st.sigma = _
    ext i
    rw [recombDir_apply, hxRecNext, hxRec0, hsigma2]
    fin_cases i <;> norm_num
  have hsel_z0 : selectedCandidates hmSel perm z 0 = z 1 := by
    rw [selectedCandidates_def]
    exact congrArg z (by simpa using hp0_val)
  have hsel_z1 : selectedCandidates hmSel perm z 1 = z 2 := by
    rw [selectedCandidates_def]
    exact congrArg z (by simpa using hp1_val)
  have hpSigmaNext : stNext.pSigma = WithLp.toLp 2 ![1 / 3, 2 / 3] := by
    change pSigmaUpdate cfg.cSigma st.pSigma
      (zRecomb cfg.weights (selectedCandidates hmSel perm z)) = _
    have hpSigma0 : st.pSigma = 0 := rfl
    ext i
    rw [pSigmaUpdate_apply, hpSigma0, zRecomb_apply, Fin.sum_univ_two, hsel_z0, hsel_z1,
      hcSigma, hw0, hw1]
    fin_cases i <;> norm_num [z]
  have hnorm_pSigma : ‖stNext.pSigma‖ < 1 := by
    have hsq : ‖stNext.pSigma‖ ^ 2 < 1 ^ 2 := by
      rw [finTwo_norm_sq_eq, hpSigmaNext]
      norm_num
    nlinarith [norm_nonneg stNext.pSigma]
  have hsigmaRaw_lt :
      sigmaRawUpdate st.sigma cfg.cSigma cfg.dSigma cfg.eSigma stNext.pSigma < 2 := by
    rw [← hsigma2]
    exact (sigmaRawUpdate_lt_iff (by rw [hsigma2]; norm_num) (by rw [hcSigma]; norm_num)
      (by rw [hdSigma]; norm_num) (by rw [heSigma]; norm_num) stNext.pSigma).mpr
      (by rw [heSigma]; exact hnorm_pSigma)
  have hsigmaNext_lt : stNext.sigma < 2 := by
    change sigmaSafeUpdate cfg st.sigma stNext.pSigma < 2
    rw [sigmaSafeUpdate_def, safeguardEntry_def, hsMin, hsMax]
    exact lt_of_le_of_lt (min_le_right _ _) (max_lt (by norm_num) hsigmaRaw_lt)
  have hd_dir : stNext.dPrev = diagMutationDir st.pVec zRec :=
    dmadfoStep_dPrev_eq_diagMutationDir (by decide) hcfg_adm hst_inv fNoisy z
  obtain ⟨hPAlg_diag, hPAlg_min, hPAlg_uniq⟩ :=
    dmadfoStep_rawDiag_isUniqueMin (by decide) hcfg_adm hst_inv fNoisy z
  have hstNext_inv : stNext.IsInvariant cfg :=
    dmadfoStep_isInvariant (by decide) hcfg_adm hst_inv fNoisy z
  exact ⟨hst_inv, hfx0, hfx1, hfx2, hfx3, by linarith, by linarith, by linarith,
    hxRecNext, hdCurr, hpSigmaNext, hsigmaNext_lt, hd_dir, hPAlg_diag, hPAlg_min, hPAlg_uniq,
    hstNext_inv⟩

/-- Concrete non-degenerate `Fin 2` witness exercising two steps of the time-varying trajectory
`dmadfoTraj` with genuinely distinct noisy objectives (`fNoisy 0 ≠ fNoisy 1`) and distinct sample
batches (`z 0 ≠ z 1`): verifies step-wise invariance, displacement identity, and unique diagonal
optimality at `t = 0, 1, 2`. -/
theorem finTwo_dmadfoTraj_witness :
    let cfg := finTwoMaesParamsWitness
    let st₀ := finTwoMaesStepState
    let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 + 1
    let fNoisy : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦ if t = 0 then f0 else f1
    let z0 : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, 4], WithLp.toLp 2 ![2, 2]]
    let z1 : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
        WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 2]]
    let z : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then z0 else z1
    let traj := dmadfoTraj cfg (by decide) st₀ fNoisy z
    fNoisy 0 ≠ fNoisy 1 ∧
      z 0 ≠ z 1 ∧
      (∀ t ≤ 2, (traj t).IsInvariant cfg) ∧
      (traj 1).xRec = WithLp.toLp 2 ![4 / 3, 4 / 3] ∧
      (traj 2).dPrev = diagMutationDir (traj 1).pVec
        (zRecomb cfg.weights (selectedCandidates (by decide)
          (selectSortPerm (fNoisy 1)
            (fun r ↦ diagOffspring (traj 1).xRec (traj 1).sigma (traj 1).pVec (z 1 r)))
          (z 1))) := by
  intro cfg st₀ f0 f1 fNoisy z0 z1 z traj
  have hfn : fNoisy 0 ≠ fNoisy 1 := by
    intro h
    have h0 : fNoisy 0 0 = fNoisy 1 0 := congrFun h 0
    simp [fNoisy, f0, f1] at h0
  have hz : z 0 ≠ z 1 := by
    intro h
    have h0 : (z 0 0) 0 = (z 1 0) 0 := congrArg (fun fn ↦ fn 0 0) h
    norm_num [z, z0, z1] at h0
  have hinv : ∀ t ≤ 2, (traj t).IsInvariant cfg := fun t _ ↦
    dmadfoTraj_isInvariant (by decide) finTwoMaesParamsWitness_isAdmissible
      finTwoMaesStepState_isInvariant fNoisy z t
  have hx1 : (traj 1).xRec = WithLp.toLp 2 ![4 / 3, 4 / 3] := by
    simpa [traj, dmadfoTraj, fNoisy, f0, z, z0] using
      finTwo_dmadfoStep_concrete_witness.2.2.2.2.2.2.2.2.1
  have hd2 := dmadfoTraj_dPrev_eq_diagMutationDir (by decide)
    finTwoMaesParamsWitness_isAdmissible finTwoMaesStepState_isInvariant fNoisy z 1
  exact ⟨hfn, hz, hinv, hx1, hd2⟩

end Witnesses

end Papers.arxiv_2606_20304
