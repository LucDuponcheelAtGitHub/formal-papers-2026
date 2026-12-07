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

public import PaperLib.Analysis.Matrix.PsdProductSpectrum
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2605_21843.Network

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Jacobian Decomposition and Spectral Analysis of the Logit Mapping

Formalizes the Jacobian decomposition, demand-zero subspace invariance, positive semidefiniteness of
`S(h)` and `J(h)`, spectral characterization of the reduced Jacobian `K(h) = -S(h) J(h)`, and
invertibility of `I - c K(h)` for static stochastic user equilibrium (`SUE`) in Lean with standard
axioms.

## Main declarations

- **Jacobian matrices and regularity base set**: `linkCostJac`, `pathCostJac`, `logitProbJac`,
  `targetFlowJacH`, `targetFlowJacP`, `reducedJac`, `logitMapJac`, `residualMapJac`,
  `probCovarianceMatrix`, `reducedJac_eq_neg_mul`, `nonnegLinkFlowSet`,
  `feasibleSet_subset_nonnegLinkFlowSet` (in `Papers.arxiv_2605_21843.LogitNetwork`).
- **Structural and spectral theorems**:
  `targetFlowJacH_mulVec_eq_zero_of_mem_demandZeroSubspace`,
  `targetFlowJacH_mulVec_sub_eq_zero`, `logitMapJac_mulVec_eq_reducedJac`,
  `residualMapJac_mulVec_eq`, `odIndicator_vecMul_probCovarianceMatrix`,
  `ones_vecMul_probCovarianceMatrix`, `zero_mem_spectrum_real_reducedJac`,
  `isHermitian_probCovarianceMatrix`, `posSemidef_probCovarianceMatrix_of_nonneg`,
  `posSemidef_probCovarianceMatrix`, `posSemidef_pathCostJac_of_mem_nonnegLinkFlowSet`,
  `posSemidef_pathCostJac`, `l2_opNorm_probCovarianceMatrix_le`,
  `im_eq_zero_and_re_nonpos_of_mem_spectrum_complex_reducedJac`,
  `nonpos_of_mem_spectrum_real_reducedJac`, `isGreatest_spectrum_real_reducedJac_zero`,
  `neg_bound_le_of_mem_spectrum_real_reducedJac`, `minEigenvalueReducedJac`,
  `isLeast_spectrum_real_reducedJac`, `minEigenvalueReducedJac_nonpos`,
  `neg_bound_le_minEigenvalueReducedJac`.
- **Subspace invariance and invertibility**: `reducedJac_toEuclideanLin_mem_demandZeroSubspace`,
  `demandZeroSubspace_invariant_reducedJac`, `demandZeroSubspace_invariant_one_sub_reducedJac`,
  `demandZeroSubspace_invariant_probCovariance_mul_pathCostJac`,
  `demandZeroSubspace_invariant_affinePencil`, `isUnit_one_sub_smul_reducedJac_of_nonneg`,
  `isUnit_one_sub_smul_reducedJac`, `isUnit_one_sub_reducedJac_of_nonneg`,
  `isUnit_one_sub_reducedJac`, `det_one_sub_reducedJac_ne_zero`.

## Source correspondence

- `assignment_paper.tex` (`arXiv:2605.21843v2`):
  - `\label{subsec:3_Jacobian}`: `linkCostJac`, `pathCostJac`, `logitProbJac`, `targetFlowJacH`,
    `targetFlowJacP`, `reducedJac`, `logitMapJac`, `residualMapJac`,
    `targetFlowJacH_mulVec_sub_eq_zero`, `logitMapJac_mulVec_eq_reducedJac`.
  - `\label{subsec:3_evals}`: `probCovarianceMatrix`, `reducedJac_eq_neg_mul`,
    `odIndicator_vecMul_probCovarianceMatrix`, `ones_vecMul_probCovarianceMatrix`,
    `zero_mem_spectrum_real_reducedJac`, `isHermitian_probCovarianceMatrix`,
    `posSemidef_probCovarianceMatrix`, `posSemidef_pathCostJac`,
    `l2_opNorm_probCovarianceMatrix_le`,
    `im_eq_zero_and_re_nonpos_of_mem_spectrum_complex_reducedJac`,
    `nonpos_of_mem_spectrum_real_reducedJac`, `isGreatest_spectrum_real_reducedJac_zero`,
    `neg_bound_le_of_mem_spectrum_real_reducedJac`, `minEigenvalueReducedJac`,
    `isLeast_spectrum_real_reducedJac`, `neg_bound_le_minEigenvalueReducedJac`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_21843.LogitNetwork

open Filter Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

variable {L OD P : Type*} [Fintype L] [DecidableEq L] [Fintype OD] [DecidableEq OD]
  [Fintype P] [DecidableEq P]

/-! ### 1. Jacobian Matrices and Block Decomposition -/

/-- Diagonal matrix `T'(D h)` of marginal link costs evaluated on `[0, ∞)` at path flow `h`. -/
noncomputable def linkCostJac (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    Matrix L L ℝ :=
  Matrix.diagonal fun l ↦ derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l)

lemma linkCostJac_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.linkCostJac h =
      Matrix.diagonal fun l ↦ derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l) :=
  rfl

@[simp, grind =]
lemma linkCostJac_apply (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (l₁ l₂ : L) :
    N.linkCostJac h l₁ l₂ =
      if l₁ = l₂ then derivWithin (N.linkCost l₁) (Set.Ici 0) (N.linkFlow h l₁) else 0 := by
  simp [linkCostJac_def, Matrix.diagonal_apply]

/-- Path cost Jacobian matrix `J(h) = C'(h) = Dᵀ T'(D h) D`. -/
noncomputable def pathCostJac (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    Matrix P P ℝ :=
  N.incidenceMatrixᵀ * N.linkCostJac h * N.incidenceMatrix

lemma pathCostJac_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.pathCostJac h = N.incidenceMatrixᵀ * N.linkCostJac h * N.incidenceMatrix :=
  rfl

@[simp, grind =]
lemma pathCostJac_apply (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (i j : P) :
    N.pathCostJac h i j =
      ∑ l : L, (if N.usesLink l i then (1 : ℝ) else 0) *
        derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l) *
        (if N.usesLink l j then (1 : ℝ) else 0) := by
  rw [pathCostJac_def, linkCostJac_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, N.incidenceMatrix_apply,
    N.incidenceMatrix_apply]

/-- Logit path choice probability Jacobian matrix `P'(c)` at path cost vector `c`. -/
noncomputable def logitProbJac (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) :
    Matrix P P ℝ :=
  Matrix.of fun i j ↦
    if N.odOfPath i = N.odOfPath j then
      if i = j then -N.theta * N.logitProb c i * (1 - N.logitProb c i)
      else N.theta * N.logitProb c i * N.logitProb c j
    else 0

lemma logitProbJac_def (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) :
    N.logitProbJac c = Matrix.of fun i j ↦
      if N.odOfPath i = N.odOfPath j then
        if i = j then -N.theta * N.logitProb c i * (1 - N.logitProb c i)
        else N.theta * N.logitProb c i * N.logitProb c j
      else 0 :=
  rfl

@[simp, grind =]
lemma logitProbJac_apply (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) (i j : P) :
    N.logitProbJac c i j =
      if N.odOfPath i = N.odOfPath j then
        if i = j then -N.theta * N.logitProb c i * (1 - N.logitProb c i)
        else N.theta * N.logitProb c i * N.logitProb c j
      else 0 :=
  rfl

/-- Partial Jacobian `H'_h(p)` of target path flows with respect to path flows at fixed `p`. -/
def targetFlowJacH (N : LogitNetwork L OD P) (p : EuclideanSpace ℝ P) : Matrix P P ℝ :=
  Matrix.of fun i j ↦ if N.odOfPath i = N.odOfPath j then p i else 0

lemma targetFlowJacH_def (N : LogitNetwork L OD P) (p : EuclideanSpace ℝ P) :
    N.targetFlowJacH p =
      Matrix.of fun i j ↦ if N.odOfPath i = N.odOfPath j then p i else 0 :=
  rfl

@[simp, grind =]
lemma targetFlowJacH_apply (N : LogitNetwork L OD P) (p : EuclideanSpace ℝ P) (i j : P) :
    N.targetFlowJacH p i j = if N.odOfPath i = N.odOfPath j then p i else 0 :=
  rfl

/-- Partial Jacobian `H'_p(h)` of target path flows with respect to probabilities at fixed `h`. -/
noncomputable def targetFlowJacP (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    Matrix P P ℝ :=
  Matrix.diagonal fun i ↦ N.odPathFlowSum h (N.odOfPath i)

lemma targetFlowJacP_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.targetFlowJacP h = Matrix.diagonal fun i ↦ N.odPathFlowSum h (N.odOfPath i) :=
  rfl

@[simp, grind =]
lemma targetFlowJacP_apply (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (i j : P) :
    N.targetFlowJacP h i j =
      if i = j then N.odPathFlowSum h (N.odOfPath i) else 0 := by
  simp [targetFlowJacP_def, Matrix.diagonal_apply]

/-- Reduced Jacobian matrix `K(h) = H'_p(h) P'(C(h)) C'(h)`. -/
noncomputable def reducedJac (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    Matrix P P ℝ :=
  N.targetFlowJacP h * N.logitProbJac (N.pathCost h) * N.pathCostJac h

lemma reducedJac_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.reducedJac h = N.targetFlowJacP h * N.logitProbJac (N.pathCost h) * N.pathCostJac h :=
  rfl

/-- Full Jacobian matrix `L'(h) = H'_h(P(C(h))) + K(h)` of the logit mapping `N.logitMap`. -/
noncomputable def logitMapJac (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    Matrix P P ℝ :=
  N.targetFlowJacH (N.logitProb (N.pathCost h)) + N.reducedJac h

lemma logitMapJac_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.logitMapJac h = N.targetFlowJacH (N.logitProb (N.pathCost h)) + N.reducedJac h :=
  rfl

/-- Jacobian matrix `F'(h) = L'(h) - I` of the fixed-point residual `N.residualMap`. -/
noncomputable def residualMapJac (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    Matrix P P ℝ :=
  N.logitMapJac h - 1

lemma residualMapJac_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.residualMapJac h = N.logitMapJac h - 1 :=
  rfl

/-- Symmetric OD-block probability covariance matrix `S(h) = -H'_p(h) P'(C(h))`. -/
noncomputable def probCovarianceMatrix (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    Matrix P P ℝ :=
  -(N.targetFlowJacP h * N.logitProbJac (N.pathCost h))

lemma probCovarianceMatrix_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.probCovarianceMatrix h = -(N.targetFlowJacP h * N.logitProbJac (N.pathCost h)) :=
  rfl

@[simp, grind =]
lemma probCovarianceMatrix_apply (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P)
    (i j : P) :
    N.probCovarianceMatrix h i j =
      if N.odOfPath i = N.odOfPath j then
        N.odPathFlowSum h (N.odOfPath i) * N.theta *
          ((if i = j then N.logitProb (N.pathCost h) i else 0) -
            N.logitProb (N.pathCost h) i * N.logitProb (N.pathCost h) j)
      else 0 := by
  rw [probCovarianceMatrix_def, Matrix.neg_apply, targetFlowJacP_def, Matrix.diagonal_mul,
    logitProbJac_apply]
  split_ifs with hod hij
  · subst hij; ring
  · ring
  · ring

/-- Factorization `K(h) = -S(h) J(h)` of the reduced Jacobian into two symmetric matrices. -/
theorem reducedJac_eq_neg_mul (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.reducedJac h = -(N.probCovarianceMatrix h * N.pathCostJac h) := by
  rw [reducedJac_def, probCovarianceMatrix_def, Matrix.neg_mul, neg_neg]

/-- Set of path flow vectors inducing nonnegative link flows on every link. -/
def nonnegLinkFlowSet (N : LogitNetwork L OD P) : Set (EuclideanSpace ℝ P) :=
  {h | ∀ l : L, 0 ≤ N.linkFlow h l}

lemma nonnegLinkFlowSet_def (N : LogitNetwork L OD P) :
    N.nonnegLinkFlowSet = {h | ∀ l : L, 0 ≤ N.linkFlow h l} :=
  rfl

@[simp, grind =]
lemma mem_nonnegLinkFlowSet_iff (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    h ∈ N.nonnegLinkFlowSet ↔ ∀ l : L, 0 ≤ N.linkFlow h l :=
  Iff.rfl

/-- Every feasible path flow vector induces nonnegative link flows. -/
theorem feasibleSet_subset_nonnegLinkFlowSet (N : LogitNetwork L OD P) :
    N.feasibleSet ⊆ N.nonnegLinkFlowSet :=
  fun _ hh l ↦ N.linkFlow_nonneg_of_isFeasible hh l

/-! ### 2. Annihilation of Demand-Zero Perturbations and Left Null Space of `S(h)` -/

private lemma sum_od_filter (N : LogitNetwork L OD P) (f : P → ℝ) :
    ∑ r : OD, ∑ i : P with N.odOfPath i = r, f i = ∑ i : P, f i :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f

/-- `H'_h(p)` annihilates every vector in `N.demandZeroSubspace`. -/
theorem targetFlowJacH_mulVec_eq_zero_of_mem_demandZeroSubspace
    (N : LogitNetwork L OD P) (p : EuclideanSpace ℝ P) {v : EuclideanSpace ℝ P}
    (hv : v ∈ N.demandZeroSubspace) :
    N.targetFlowJacH p *ᵥ v = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hcongr : (∑ j : P, N.targetFlowJacH p i j * v j) =
      p i * ∑ j : P with N.odOfPath j = N.odOfPath i, v j := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [targetFlowJacH_apply]
    by_cases hij : N.odOfPath j = N.odOfPath i
    · simp [hij]
    · have hij' : N.odOfPath i ≠ N.odOfPath j := fun h ↦ hij h.symm
      simp [hij, hij']
  rw [hcongr, ← odPathFlowSum_def, (N.mem_demandZeroSubspace_iff v).mp hv (N.odOfPath i), mul_zero]

/-- `H'_h(p)` annihilates the difference of any two feasible path flow vectors. -/
theorem targetFlowJacH_mulVec_sub_eq_zero (N : LogitNetwork L OD P)
    (p : EuclideanSpace ℝ P) {h₁ h₂ : EuclideanSpace ℝ P}
    (hh₁ : h₁ ∈ N.feasibleSet) (hh₂ : h₂ ∈ N.feasibleSet) :
    N.targetFlowJacH p *ᵥ (h₁ - h₂) = 0 :=
  N.targetFlowJacH_mulVec_eq_zero_of_mem_demandZeroSubspace p
    (N.sub_mem_demandZeroSubspace hh₁ hh₂)

/-- On `N.demandZeroSubspace`, the full Jacobian `L'(h)` agrees with the reduced Jacobian `K(h)`. -/
theorem logitMapJac_mulVec_eq_reducedJac (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) {v : EuclideanSpace ℝ P}
    (hv : v ∈ N.demandZeroSubspace) :
    N.logitMapJac h *ᵥ v = N.reducedJac h *ᵥ v := by
  rw [logitMapJac_def, Matrix.add_mulVec,
    N.targetFlowJacH_mulVec_eq_zero_of_mem_demandZeroSubspace _ hv, zero_add]

/-- On `N.demandZeroSubspace`, the residual Jacobian `F'(h)` agrees with `K(h) - I`. -/
theorem residualMapJac_mulVec_eq (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) {v : EuclideanSpace ℝ P}
    (hv : v ∈ N.demandZeroSubspace) :
    N.residualMapJac h *ᵥ v = (N.reducedJac h - 1) *ᵥ v := by
  rw [residualMapJac_def, Matrix.sub_mulVec, Matrix.sub_mulVec,
    N.logitMapJac_mulVec_eq_reducedJac h hv]

/-- Linear-operator form of `targetFlowJacH_mulVec_eq_zero_of_mem_demandZeroSubspace`. -/
theorem targetFlowJacH_toEuclideanLin_eq_zero_of_mem_demandZeroSubspace
    (N : LogitNetwork L OD P) (p : EuclideanSpace ℝ P) {v : EuclideanSpace ℝ P}
    (hv : v ∈ N.demandZeroSubspace) :
    (N.targetFlowJacH p).toEuclideanLin v = 0 := by
  apply WithLp.ofLp_injective 2
  exact N.targetFlowJacH_mulVec_eq_zero_of_mem_demandZeroSubspace p hv

/-- Linear-operator form of `logitMapJac_mulVec_eq_reducedJac`. -/
theorem logitMapJac_toEuclideanLin_eq_reducedJac (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) {v : EuclideanSpace ℝ P}
    (hv : v ∈ N.demandZeroSubspace) :
    (N.logitMapJac h).toEuclideanLin v = (N.reducedJac h).toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  exact N.logitMapJac_mulVec_eq_reducedJac h hv

/-- Linear-operator form of `residualMapJac_mulVec_eq`. -/
theorem residualMapJac_toEuclideanLin_eq (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) {v : EuclideanSpace ℝ P}
    (hv : v ∈ N.demandZeroSubspace) :
    (N.residualMapJac h).toEuclideanLin v = (N.reducedJac h - 1).toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  exact N.residualMapJac_mulVec_eq h hv

/-- For each OD pair `r`, the OD indicator vector `1_{OD = r}` lies in the left null space of
`S(h)`. -/
theorem odIndicator_vecMul_probCovarianceMatrix (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) (r : OD) :
    (fun i : P ↦ if N.odOfPath i = r then (1 : ℝ) else 0) ᵥ*
      N.probCovarianceMatrix h = 0 := by
  ext j
  rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
  by_cases hj : N.odOfPath j = r
  · set p := N.logitProb (N.pathCost h)
    have hcongr : (∑ i : P, (if N.odOfPath i = r then (1 : ℝ) else 0) *
        N.probCovarianceMatrix h i j) =
        N.odPathFlowSum h r * N.theta *
          ((∑ i : P with N.odOfPath i = r, if i = j then p i else 0) -
            (∑ i : P with N.odOfPath i = r, p i) * p j) := by
      have hite : (∑ i : P, (if N.odOfPath i = r then (1 : ℝ) else 0) *
          N.probCovarianceMatrix h i j) =
          ∑ i : P with N.odOfPath i = r, N.probCovarianceMatrix h i j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      rw [hite, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : N.odOfPath i = r := (Finset.mem_filter.mp hi).2
      simp only [probCovarianceMatrix_apply, hir, hj, ↓reduceIte]
      split_ifs <;> ring
    have hdiag : (∑ i : P with N.odOfPath i = r, if i = j then p i else 0) = p j := by
      rw [Finset.sum_eq_single j
        (fun i _ hij ↦ by
          split_ifs with h_eq
          · exact absurd h_eq hij
          · rfl)
        (fun hj_mem ↦ absurd (by simp [hj] : j ∈ Finset.univ.filter fun i : P ↦ N.odOfPath i = r)
          hj_mem)]
      simp
    rw [hcongr, hdiag, N.sum_logitProb_eq_one (N.pathCost h) r, one_mul, sub_self, mul_zero]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hir : N.odOfPath i = r
    · have hrj : r ≠ N.odOfPath j := fun h ↦ hj h.symm
      simp [probCovarianceMatrix_apply, hir, hrj]
    · simp [hir]

/-- The all-ones vector `1` lies in the left null space of `S(h)`. -/
theorem ones_vecMul_probCovarianceMatrix (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) :
    (fun _ : P ↦ (1 : ℝ)) ᵥ* N.probCovarianceMatrix h = 0 := by
  ext j
  have hj := congrFun (N.odIndicator_vecMul_probCovarianceMatrix h (N.odOfPath j)) j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj ⊢
  rw [← hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : N.odOfPath i = N.odOfPath j
  · simp [hij]
  · simp [hij, probCovarianceMatrix_apply]

private lemma nonempty_path_of_nonempty_od (N : LogitNetwork L OD P) [Nonempty OD] :
    Nonempty P :=
  let ⟨r⟩ := ‹Nonempty OD›
  ⟨(N.odNonempty r).choose⟩

/-- `0` is a real eigenvalue of the reduced Jacobian `K(h)` whenever `P` is nonempty. -/
theorem zero_mem_spectrum_real_reducedJac (N : LogitNetwork L OD P) [Nonempty P]
    (h : EuclideanSpace ℝ P) :
    (0 : ℝ) ∈ spectrum ℝ (N.reducedJac h) := by
  obtain ⟨i₀⟩ := ‹Nonempty P›
  let v : P → ℝ := fun _ ↦ 1
  have hv_ne : v ≠ 0 := fun hv0 ↦ by simpa [v] using congrFun hv0 i₀
  have hAv : (N.probCovarianceMatrix h)ᵀ *ᵥ v = 0 := by
    rw [Matrix.mulVec_transpose]
    exact N.ones_vecMul_probCovarianceMatrix h
  rw [N.reducedJac_eq_neg_mul h]
  exact Matrix.zero_mem_spectrum_neg_mul_of_transpose_mulVec_eq_zero (N.pathCostJac h) hv_ne hAv

/-! ### 3. Symmetry, Positive Semidefiniteness, and Spectral Norm of `S(h)` and `J(h)` -/

/-- The probability covariance matrix `S(h)` is symmetric (`IsHermitian`). -/
theorem isHermitian_probCovarianceMatrix (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) :
    (N.probCovarianceMatrix h).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, probCovarianceMatrix_apply]
  by_cases hij : N.odOfPath j = N.odOfPath i
  · rw [hij]
    by_cases hji : j = i
    · subst hji; simp
    · have hji' : i ≠ j := Ne.symm hji
      simp [hji, hji', mul_comm]
  · have hij' : N.odOfPath i ≠ N.odOfPath j := fun h ↦ hij h.symm
    simp [hij, hij']

private lemma dotProduct_probCovarianceMatrix_mulVec (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) (x : P → ℝ) :
    x ⬝ᵥ (N.probCovarianceMatrix h *ᵥ x) =
      ∑ r : OD, N.odPathFlowSum h r * N.theta *
        ((∑ i : P with N.odOfPath i = r, N.logitProb (N.pathCost h) i * x i ^ 2) -
          (∑ i : P with N.odOfPath i = r, N.logitProb (N.pathCost h) i * x i) ^ 2) := by
  set p := N.logitProb (N.pathCost h)
  rw [dotProduct, ← N.sum_od_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hinner : ∀ i : P, N.odOfPath i = r →
      x i * (N.probCovarianceMatrix h *ᵥ x) i =
        N.odPathFlowSum h r * N.theta *
          (p i * x i ^ 2 - (p i * x i) * ∑ j : P with N.odOfPath j = r, p j * x j) := by
    intro i hir
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hfilter : (∑ j : P, x i * (N.probCovarianceMatrix h i j * x j)) =
        ∑ j : P with N.odOfPath j = r, x i * (N.probCovarianceMatrix h i j * x j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjr : N.odOfPath j = r
      · simp [hjr]
      · have hrj : r ≠ N.odOfPath j := fun h ↦ hjr h.symm
        simp [hjr, probCovarianceMatrix_apply, hir, hrj]
    have hterm : (∑ j : P with N.odOfPath j = r, x i * (N.probCovarianceMatrix h i j * x j)) =
        N.odPathFlowSum h r * N.theta *
          ((∑ j : P with N.odOfPath j = r, if i = j then p i * x i ^ 2 else 0) -
            (p i * x i) * ∑ j : P with N.odOfPath j = r, p j * x j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : N.odOfPath j = r := (Finset.mem_filter.mp hj).2
      dsimp only [p]
      simp only [probCovarianceMatrix_apply, hir, hjr, ↓reduceIte]
      split_ifs with hij
      · subst hij; ring
      · ring
    have hdiag : (∑ j : P with N.odOfPath j = r, if i = j then p i * x i ^ 2 else 0) =
        p i * x i ^ 2 := by
      rw [Finset.sum_eq_single i
        (fun j _ hij ↦ by
          split_ifs with h_eq
          · exact absurd h_eq hij.symm
          · rfl)
        (fun hi_mem ↦ absurd (by simp [hir] : i ∈ Finset.univ.filter fun j : P ↦ N.odOfPath j = r)
          hi_mem)]
      simp
    rw [hfilter, hterm, hdiag]
  rw [Finset.sum_congr rfl fun i hi ↦ hinner i (Finset.mem_filter.mp hi).2,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]

private lemma variance_sub_sq_nonneg {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) :
    0 ≤ (∑ i ∈ s, p i * x i ^ 2) - (∑ i ∈ s, p i * x i) ^ 2 := by
  set m := ∑ i ∈ s, p i * x i
  have hexp : (∑ i ∈ s, p i * (x i - m) ^ 2) = (∑ i ∈ s, p i * x i ^ 2) - m ^ 2 := by
    calc (∑ i ∈ s, p i * (x i - m) ^ 2)
        = ∑ i ∈ s, (p i * x i ^ 2 - 2 * m * (p i * x i) + m ^ 2 * p i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i ∈ s, p i * x i ^ 2) - 2 * m * (∑ i ∈ s, p i * x i) +
            m ^ 2 * (∑ i ∈ s, p i) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ i ∈ s, p i * x i ^ 2) - m ^ 2 := by
          rw [hp1, mul_one]; ring
  rw [← hexp]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp0 i hi) (sq_nonneg _)

/-- `S(h)` is positive semidefinite whenever every OD pair has nonnegative total path flow. -/
theorem posSemidef_probCovarianceMatrix_of_nonneg (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hd : ∀ r : OD, 0 ≤ N.odPathFlowSum h r) :
    (N.probCovarianceMatrix h).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨N.isHermitian_probCovarianceMatrix h, fun x ↦ ?_⟩
  simp only [star_trivial, N.dotProduct_probCovarianceMatrix_mulVec h x]
  refine Finset.sum_nonneg fun r _ ↦ mul_nonneg (mul_nonneg (hd r) N.theta_pos.le) ?_
  exact variance_sub_sq_nonneg (Finset.univ.filter fun i ↦ N.odOfPath i = r)
    (N.logitProb (N.pathCost h)) x (fun i _ ↦ N.logitProb_nonneg _ i)
    (N.sum_logitProb_eq_one (N.pathCost h) r)

/-- For any feasible path flow `h ∈ N.feasibleSet`, `S(h)` is positive semidefinite. -/
theorem posSemidef_probCovarianceMatrix (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    (N.probCovarianceMatrix h).PosSemidef :=
  N.posSemidef_probCovarianceMatrix_of_nonneg fun r ↦ (hh.2 r).symm ▸ N.demand_nonneg r

/-- For any path flow `h ∈ N.nonnegLinkFlowSet`, the path cost Jacobian `J(h)` is positive
semidefinite. -/
theorem posSemidef_pathCostJac_of_mem_nonnegLinkFlowSet (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.nonnegLinkFlowSet) :
    (N.pathCostJac h).PosSemidef := by
  have hdiag : (N.linkCostJac h).PosSemidef := Matrix.PosSemidef.diagonal fun l ↦ by
    have hdiff : HasDerivWithinAt (N.linkCost l)
        (derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l))
        (Set.Ici 0) (N.linkFlow h l) :=
      ((N.contDiffOn_linkCost l).differentiableOn (by norm_num) (N.linkFlow h l)
        (hh l)).hasDerivWithinAt
    have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hdiff
    have hmap : Tendsto (fun t : ℝ ↦ N.linkFlow h l + t) (𝓝[>] 0)
        (𝓝[Set.Ici (0 : ℝ) \ {N.linkFlow h l}] (N.linkFlow h l)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun t : ℝ ↦ N.linkFlow h l + t) 0 :=
          (continuous_const_add (N.linkFlow h l)).continuousAt
        have htend : Tendsto (fun t : ℝ ↦ N.linkFlow h l + t) (𝓝 0)
            (𝓝 (N.linkFlow h l + 0)) := hc.tendsto
        rw [add_zero] at htend
        exact htend.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
        refine ⟨le_add_of_nonneg_of_le (hh l) (le_of_lt ht), ?_⟩
        intro heq
        linarith [(add_eq_left.mp heq : t = 0), Set.mem_Ioi.mp ht]
    have hslope_nn : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ slope (N.linkCost l) (N.linkFlow h l) (N.linkFlow h l + t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field, add_sub_cancel_left]
      exact div_nonneg (sub_nonneg.mpr
        ((N.monotoneOn_linkCost l) (hh l) (le_add_of_nonneg_of_le (hh l) (le_of_lt ht))
          (le_add_of_nonneg_right (le_of_lt ht))))
        (le_of_lt ht)
    exact ge_of_tendsto (hsl.comp hmap) hslope_nn
  have htr : N.incidenceMatrixᵀ = N.incidenceMatrixᴴ := by
    ext i j; simp
  rw [pathCostJac_def, htr]
  exact hdiag.conjTranspose_mul_mul_same N.incidenceMatrix

/-- For any feasible path flow `h ∈ N.feasibleSet`, the path cost Jacobian `J(h)` is positive
semidefinite. -/
theorem posSemidef_pathCostJac (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    (N.pathCostJac h).PosSemidef :=
  N.posSemidef_pathCostJac_of_mem_nonnegLinkFlowSet
    (N.feasibleSet_subset_nonnegLinkFlowSet hh)

/-- Spectral norm upper bound `‖S(h)‖ ≤ θ max_{OD} d_{OD}` for feasible `h ∈ N.feasibleSet`. -/
theorem l2_opNorm_probCovarianceMatrix_le (N : LogitNetwork L OD P) [Nonempty OD]
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    ‖N.probCovarianceMatrix h‖ ≤ N.theta * N.maxDemand := by
  have hP_ne : Nonempty P := N.nonempty_path_of_nonempty_od
  set S := N.probCovarianceMatrix h
  have hS : S.PosSemidef := N.posSemidef_probCovarianceMatrix hh
  have hquad : ∀ x : EuclideanSpace ℝ P,
      ⟪x, S.toEuclideanLin x⟫_ℝ ≤ (N.theta * N.maxDemand) * ‖x‖ ^ 2 := by
    intro x
    have hinner : ⟪x, S.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner, N.dotProduct_probCovarianceMatrix_mulVec h x.ofLp]
    have hsum_le : (∑ r : OD, N.odPathFlowSum h r * N.theta *
        ((∑ i : P with N.odOfPath i = r, N.logitProb (N.pathCost h) i * x i ^ 2) -
          (∑ i : P with N.odOfPath i = r, N.logitProb (N.pathCost h) i * x i) ^ 2)) ≤
        ∑ r : OD, (N.theta * N.maxDemand) * ∑ i : P with N.odOfPath i = r, x i ^ 2 := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hdr : N.odPathFlowSum h r * N.theta ≤ N.theta * N.maxDemand := by
        rw [hh.2 r, mul_comm]
        exact mul_le_mul_of_nonneg_left (N.demand_le_maxDemand r) N.theta_pos.le
      have hvar_nn : 0 ≤ (∑ i : P with N.odOfPath i = r,
          N.logitProb (N.pathCost h) i * x i ^ 2) -
          (∑ i : P with N.odOfPath i = r, N.logitProb (N.pathCost h) i * x i) ^ 2 :=
        variance_sub_sq_nonneg (Finset.univ.filter fun i ↦ N.odOfPath i = r)
          (N.logitProb (N.pathCost h)) x.ofLp (fun i _ ↦ N.logitProb_nonneg _ i)
          (N.sum_logitProb_eq_one (N.pathCost h) r)
      have hvar_le : (∑ i : P with N.odOfPath i = r,
          N.logitProb (N.pathCost h) i * x i ^ 2) -
          (∑ i : P with N.odOfPath i = r, N.logitProb (N.pathCost h) i * x i) ^ 2 ≤
          ∑ i : P with N.odOfPath i = r, x i ^ 2 := by
        calc (∑ i : P with N.odOfPath i = r, N.logitProb (N.pathCost h) i * x i ^ 2) -
              (∑ i : P with N.odOfPath i = r, N.logitProb (N.pathCost h) i * x i) ^ 2
            ≤ ∑ i : P with N.odOfPath i = r, N.logitProb (N.pathCost h) i * x i ^ 2 :=
              sub_le_self _ (sq_nonneg _)
          _ ≤ ∑ i : P with N.odOfPath i = r, x i ^ 2 :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_of_le_one_left (sq_nonneg _) (N.logitProb_le_one _ i)
      exact mul_le_mul hdr hvar_le hvar_nn
        (mul_nonneg N.theta_pos.le N.maxDemand_nonneg)
    refine hsum_le.trans_eq ?_
    rw [← Finset.mul_sum, N.sum_od_filter, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card P))
  let idx0 : Fin (Fintype.card P) := ⟨0, Fintype.card_pos⟩
  let u : EuclideanSpace ℝ P := hS.isHermitian.eigenvectorBasis (e idx0)
  have hu_norm : ‖u‖ = 1 := hS.isHermitian.eigenvectorBasis.norm_eq_one (e idx0)
  have hu_eig : S.toEuclideanLin u = ‖S‖ • u := by
    rw [hS.l2_opNorm_eq_eigenvalues₀_zero]
    have heig : hS.isHermitian.eigenvalues₀ idx0 = hS.isHermitian.eigenvalues (e idx0) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [heig]
    exact hS.isHermitian.toEuclideanLin_eigenvectorBasis (e idx0)
  have hu_inner : ⟪u, S.toEuclideanLin u⟫_ℝ = ‖S‖ := by
    rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have hle := hquad u
  rw [hu_inner, hu_norm, one_pow, mul_one] at hle
  exact hle

/-! ### 4. Spectrum of `K(h)` and Subspace Invariance / Invertibility -/

/-- Every complex eigenvalue of `K(h)` is real and nonpositive for feasible `h ∈ N.feasibleSet`. -/
theorem im_eq_zero_and_re_nonpos_of_mem_spectrum_complex_reducedJac
    (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet)
    {z : ℂ} (hz : z ∈ spectrum ℂ ((N.reducedJac h).map Complex.ofReal)) :
    z.im = 0 ∧ z.re ≤ 0 := by
  rw [N.reducedJac_eq_neg_mul h] at hz
  exact Matrix.im_eq_zero_and_re_nonpos_of_mem_spectrum_complex_neg_mul
    (N.posSemidef_probCovarianceMatrix hh) (N.posSemidef_pathCostJac hh) hz

/-- Every real eigenvalue of `K(h)` is nonpositive for feasible `h ∈ N.feasibleSet`. -/
theorem nonpos_of_mem_spectrum_real_reducedJac
    (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (N.reducedJac h)) :
    μ ≤ 0 := by
  rw [N.reducedJac_eq_neg_mul h] at hμ
  exact Matrix.nonpos_of_mem_spectrum_real_neg_mul
    (N.posSemidef_probCovarianceMatrix hh) (N.posSemidef_pathCostJac hh) hμ

/-- `0` is the greatest real eigenvalue of `K(h)` for feasible `h ∈ N.feasibleSet`. -/
theorem isGreatest_spectrum_real_reducedJac_zero
    (N : LogitNetwork L OD P) [Nonempty OD] {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) :
    IsGreatest (spectrum ℝ (N.reducedJac h)) 0 := by
  have : Nonempty P := N.nonempty_path_of_nonempty_od
  exact ⟨N.zero_mem_spectrum_real_reducedJac h,
    fun _ hμ ↦ N.nonpos_of_mem_spectrum_real_reducedJac hh hμ⟩

/-- Smallest real eigenvalue `λ_min(K(h)) = -‖S(h)^{1/2} J(h) S(h)^{1/2}‖` of `K(h)`. -/
noncomputable def minEigenvalueReducedJac (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) : ℝ :=
  -‖Matrix.sqrtSandwich (N.probCovarianceMatrix h) (N.pathCostJac h)‖

lemma minEigenvalueReducedJac_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.minEigenvalueReducedJac h =
      -‖Matrix.sqrtSandwich (N.probCovarianceMatrix h) (N.pathCostJac h)‖ :=
  rfl

/-- `N.minEigenvalueReducedJac h` is the least real eigenvalue of `K(h)` for feasible `h`. -/
theorem isLeast_spectrum_real_reducedJac
    (N : LogitNetwork L OD P) [Nonempty OD] {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) :
    IsLeast (spectrum ℝ (N.reducedJac h)) (N.minEigenvalueReducedJac h) := by
  have : Nonempty P := N.nonempty_path_of_nonempty_od
  rw [minEigenvalueReducedJac_def, N.reducedJac_eq_neg_mul h]
  exact Matrix.isLeast_spectrum_real_neg_mul
    (N.posSemidef_probCovarianceMatrix hh) (N.posSemidef_pathCostJac hh)

/-- `N.minEigenvalueReducedJac h` is always nonpositive. -/
theorem minEigenvalueReducedJac_nonpos (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) :
    N.minEigenvalueReducedJac h ≤ 0 :=
  neg_nonpos.mpr (norm_nonneg _)

/-- Lower bound `-(θ max_{OD} d_{OD} ‖J(h)‖) ≤ N.minEigenvalueReducedJac h` for feasible `h`. -/
theorem neg_bound_le_minEigenvalueReducedJac
    (N : LogitNetwork L OD P) [Nonempty OD] {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) :
    -(N.theta * N.maxDemand * ‖N.pathCostJac h‖) ≤ N.minEigenvalueReducedJac h := by
  have hS := N.posSemidef_probCovarianceMatrix hh
  have hsand := Matrix.l2_opNorm_sqrtSandwich_le hS (N.pathCostJac h)
  have hnormS := N.l2_opNorm_probCovarianceMatrix_le hh
  have hmul : ‖Matrix.sqrtSandwich (N.probCovarianceMatrix h) (N.pathCostJac h)‖ ≤
      N.theta * N.maxDemand * ‖N.pathCostJac h‖ :=
    hsand.trans (mul_le_mul_of_nonneg_right hnormS (norm_nonneg _))
  rw [minEigenvalueReducedJac_def]
  linarith

/-- Every real eigenvalue `μ` of `K(h)` satisfies
`-(θ max_{OD} d_{OD} ‖J(h)‖) ≤ μ` for feasible `h ∈ N.feasibleSet`. -/
theorem neg_bound_le_of_mem_spectrum_real_reducedJac
    (N : LogitNetwork L OD P) [Nonempty OD] {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (N.reducedJac h)) :
    -(N.theta * N.maxDemand * ‖N.pathCostJac h‖) ≤ μ :=
  (N.neg_bound_le_minEigenvalueReducedJac hh).trans
    ((N.isLeast_spectrum_real_reducedJac hh).2 hμ)

/-- For every `h` and every `v : EuclideanSpace ℝ P`, `K(h) v` lies in `N.demandZeroSubspace`. -/
theorem reducedJac_toEuclideanLin_mem_demandZeroSubspace
    (N : LogitNetwork L OD P) (h v : EuclideanSpace ℝ P) :
    (N.reducedJac h).toEuclideanLin v ∈ N.demandZeroSubspace := by
  intro r
  rw [odPathFlowSum_def]
  have hact : ((N.reducedJac h).toEuclideanLin v).ofLp =
      -(N.probCovarianceMatrix h *ᵥ (N.pathCostJac h *ᵥ v.ofLp)) := by
    rw [Matrix.toLpLin_apply, N.reducedJac_eq_neg_mul h, Matrix.neg_mulVec,
      Matrix.mulVec_mulVec]
  have hsum : (∑ i : P with N.odOfPath i = r, ((N.reducedJac h).toEuclideanLin v) i) =
      -((fun i : P ↦ if N.odOfPath i = r then (1 : ℝ) else 0) ᵥ*
        N.probCovarianceMatrix h) ⬝ᵥ (N.pathCostJac h *ᵥ v.ofLp) := by
    rw [neg_dotProduct, ← Matrix.dotProduct_mulVec _ (N.probCovarianceMatrix h), dotProduct,
      Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_val : ((N.reducedJac h).toEuclideanLin v) i =
        -(N.probCovarianceMatrix h *ᵥ (N.pathCostJac h *ᵥ v.ofLp)) i :=
      congrFun hact i
    by_cases hir : N.odOfPath i = r
    · simp [hir, hi_val]
    · simp [hir]
  rw [hsum, N.odIndicator_vecMul_probCovarianceMatrix h r, neg_zero, zero_dotProduct]

/-- `N.demandZeroSubspace` is invariant under `K(h)`. -/
theorem demandZeroSubspace_invariant_reducedJac
    (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    ∀ v ∈ N.demandZeroSubspace,
      (N.reducedJac h).toEuclideanLin v ∈ N.demandZeroSubspace :=
  fun v _ ↦ N.reducedJac_toEuclideanLin_mem_demandZeroSubspace h v

/-- `N.demandZeroSubspace` is invariant under `I - K(h)`. -/
theorem demandZeroSubspace_invariant_one_sub_reducedJac
    (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    ∀ v ∈ N.demandZeroSubspace,
      (1 - N.reducedJac h).toEuclideanLin v ∈ N.demandZeroSubspace := by
  intro v hv
  have heq : (1 - N.reducedJac h).toEuclideanLin v = v - (N.reducedJac h).toEuclideanLin v := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.toLpLin_apply]
  rw [heq]
  exact N.demandZeroSubspace.sub_mem hv (N.reducedJac_toEuclideanLin_mem_demandZeroSubspace h v)

/-- `N.demandZeroSubspace` is invariant under `S(h) J(h)`. -/
theorem demandZeroSubspace_invariant_probCovariance_mul_pathCostJac
    (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    ∀ v ∈ N.demandZeroSubspace,
      (N.probCovarianceMatrix h * N.pathCostJac h).toEuclideanLin v ∈
        N.demandZeroSubspace := by
  intro v _
  have heq : (N.probCovarianceMatrix h * N.pathCostJac h).toEuclideanLin v =
      -(N.reducedJac h).toEuclideanLin v := by
    rw [N.reducedJac_eq_neg_mul h, map_neg, LinearMap.neg_apply, neg_neg]
  rw [heq]
  exact N.demandZeroSubspace.neg_mem (N.reducedJac_toEuclideanLin_mem_demandZeroSubspace h v)

/-- `N.demandZeroSubspace` is invariant under the MSA affine pencil `(1 - s) I + s K(h)`. -/
theorem demandZeroSubspace_invariant_affinePencil
    (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (s : ℝ) :
    ∀ v ∈ N.demandZeroSubspace,
      ((1 - s) • 1 + s • N.reducedJac h).toEuclideanLin v ∈ N.demandZeroSubspace := by
  intro v hv
  have heq : ((1 - s) • 1 + s • N.reducedJac h).toEuclideanLin v =
      (1 - s) • v + s • (N.reducedJac h).toEuclideanLin v := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.toLpLin_apply]
  rw [heq]
  exact N.demandZeroSubspace.add_mem (N.demandZeroSubspace.smul_mem (1 - s) hv)
    (N.demandZeroSubspace.smul_mem s (N.reducedJac_toEuclideanLin_mem_demandZeroSubspace h v))

/-- For any `c ≥ 0`, nonnegative link-flow vector `h ∈ N.nonnegLinkFlowSet`, and nonnegative OD
flow sums, `I - c K(h)` is invertible. -/
theorem isUnit_one_sub_smul_reducedJac_of_nonneg (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.nonnegLinkFlowSet)
    (hd : ∀ r : OD, 0 ≤ N.odPathFlowSum h r) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 - c • N.reducedJac h) := by
  rw [N.reducedJac_eq_neg_mul h]
  exact Matrix.isUnit_one_sub_smul_neg_mul
    (N.posSemidef_probCovarianceMatrix_of_nonneg hd)
    (N.posSemidef_pathCostJac_of_mem_nonnegLinkFlowSet hh) hc

/-- For any `c ≥ 0` and feasible `h ∈ N.feasibleSet`, `I - c K(h)` is invertible. -/
theorem isUnit_one_sub_smul_reducedJac (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 - c • N.reducedJac h) :=
  N.isUnit_one_sub_smul_reducedJac_of_nonneg
    (N.feasibleSet_subset_nonnegLinkFlowSet hh)
    (fun r ↦ (hh.2 r).symm ▸ N.demand_nonneg r) hc

/-- For any `h ∈ N.nonnegLinkFlowSet` with nonnegative OD flow sums, `I - K(h)` is invertible. -/
theorem isUnit_one_sub_reducedJac_of_nonneg (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.nonnegLinkFlowSet)
    (hd : ∀ r : OD, 0 ≤ N.odPathFlowSum h r) :
    IsUnit (1 - N.reducedJac h) := by
  simpa only [one_smul] using N.isUnit_one_sub_smul_reducedJac_of_nonneg hh hd zero_le_one

/-- For any feasible `h ∈ N.feasibleSet`, `I - K(h)` is invertible. -/
theorem isUnit_one_sub_reducedJac (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    IsUnit (1 - N.reducedJac h) := by
  simpa only [one_smul] using N.isUnit_one_sub_smul_reducedJac hh zero_le_one

private lemma isUnit_matrix_iff_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : IsUnit M ↔ M.det ≠ 0 := by
  refine ⟨fun hunit ↦ ?_, fun hdet ↦ ?_⟩
  · obtain ⟨U, hU⟩ := hunit.exists_right_inv
    have hdet := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  · have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    exact ⟨⟨M, M⁻¹, Matrix.mul_nonsing_inv M hu, Matrix.nonsing_inv_mul M hu⟩, rfl⟩

/-- For any feasible `h ∈ N.feasibleSet`, `det (I - K(h)) ≠ 0`. -/
theorem det_one_sub_reducedJac_ne_zero (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    (1 - N.reducedJac h).det ≠ 0 :=
  (isUnit_matrix_iff_det_ne_zero _).mp (N.isUnit_one_sub_reducedJac hh)

end Papers.arxiv_2605_21843.LogitNetwork
