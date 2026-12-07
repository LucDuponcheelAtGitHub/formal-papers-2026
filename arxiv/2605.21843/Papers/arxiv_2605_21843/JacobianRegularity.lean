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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2605_21843.JacobianSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Fréchet Differentiability and Neighborhood Regularity of the Logit Mapping

Formalizes Fréchet differentiability on `N.nonnegLinkFlowSet` (in particular on `N.feasibleSet`)
and on the open strictly positive used-link domain `N.posUsedLinkFlowSet`, continuity and
Lipschitz continuity of the reduced, logit, and residual Jacobians on bounded subsets of
`N.nonnegLinkFlowSet` (including `N.feasibleSet` and closed balls), quadratic Taylor remainder
bounds along `N.feasibleSet`, and local neighborhood regularity (invertibility of `I - K(h)` and
Lipschitz Jacobians) around equilibrium for static stochastic user equilibrium (`SUE`) under
standard Lean axioms.

## Main declarations

- **Open used-link domain**: `posUsedLinkFlowSet`, `posUsedLinkFlowSet_def`,
  `mem_posUsedLinkFlowSet_iff`, `posUsedLinkFlowSet_subset_nonnegLinkFlowSet`,
  `isOpen_posUsedLinkFlowSet`, `isLogitSUE_mem_posUsedLinkFlowSet` (in
  `Papers.arxiv_2605_21843.LogitNetwork`).
- **Fréchet differentiability**: `hasFDerivWithinAt_pathCost`, `hasFDerivAt_pathCost`,
  `hasFDerivAt_logitProb`, `hasFDerivWithinAt_logitMap`,
  `hasFDerivWithinAt_logitMap_of_mem_feasibleSet`, `hasFDerivAt_logitMap`,
  `hasFDerivWithinAt_residualMap`, `hasFDerivWithinAt_residualMap_of_mem_feasibleSet`,
  `hasFDerivAt_residualMap`.
- **Continuity, Lipschitz estimates, and Taylor bounds**: `continuousOn_reducedJac_clm`,
  `continuousOn_logitMapJac_clm`, `continuousOn_residualMapJac_clm`,
  `lipschitzOnWith_reducedJac_of_bounded`, `lipschitzOnWith_logitMapJac_of_bounded`,
  `lipschitzOnWith_residualMapJac_of_bounded`, `lipschitzOnWith_reducedJac_of_feasibleSet`,
  `lipschitzOnWith_reducedJac_of_closedBall`, `lipschitzOnWith_logitMapJac_of_closedBall`,
  `lipschitzOnWith_residualMapJac_of_closedBall`,
  `exists_closedBall_lipschitzOnWith_reducedJac`,
  `exists_closedBall_lipschitzOnWith_logitMapJac`,
  `exists_closedBall_lipschitzOnWith_residualMapJac`,
  `norm_logitMap_sub_linear_le_of_mem_feasibleSet`.
- **Neighborhood regularity**: `exists_closedBall_isUnit_one_sub_reducedJac_of_nonneg`,
  `exists_closedBall_isUnit_one_sub_reducedJac`, `exists_closedBall_newton_regularity`.

## Source correspondence

- `assignment_paper.tex` (`arXiv:2605.21843v2`):
  - `\label{sec:background}`, `\label{subsec:3_Jacobian}`: `hasFDerivWithinAt_pathCost`,
    `hasFDerivAt_pathCost`, `hasFDerivAt_logitProb`, `hasFDerivWithinAt_logitMap`,
    `hasFDerivAt_logitMap`, `hasFDerivWithinAt_residualMap`, `hasFDerivAt_residualMap`.
  - `\label{sec:bound}`, `\label{subsec:4_computation}`:
    `lipschitzOnWith_reducedJac_of_feasibleSet`, `norm_logitMap_sub_linear_le_of_mem_feasibleSet`,
    `exists_closedBall_isUnit_one_sub_reducedJac`, `exists_closedBall_newton_regularity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_21843.LogitNetwork

open Filter Set
open scoped InnerProductSpace Matrix NNReal Topology

variable {L OD P : Type*} [Fintype L] [DecidableEq L] [Fintype OD] [DecidableEq OD]
  [Fintype P] [DecidableEq P]

/-! ### 1. Open Strictly Positive Used-Link Domain and Continuous Linear Helpers -/

private noncomputable def linkFlowCoordCLM (N : LogitNetwork L OD P) (l : L) :
    EuclideanSpace ℝ P →L[ℝ] ℝ :=
  ∑ i : P, N.incidenceMatrix l i • PiLp.proj 2 (fun _ : P ↦ ℝ) i

private lemma linkFlowCoordCLM_apply (N : LogitNetwork L OD P) (l : L)
    (h : EuclideanSpace ℝ P) :
    N.linkFlowCoordCLM l h = N.linkFlow h l := by
  rw [linkFlowCoordCLM, sum_apply, linkFlow_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, PiLp.proj_apply, smul_eq_mul, N.incidenceMatrix_apply]

private noncomputable def odPathFlowSumCLM (N : LogitNetwork L OD P) (r : OD) :
    EuclideanSpace ℝ P →L[ℝ] ℝ :=
  ∑ i : P with N.odOfPath i = r, PiLp.proj 2 (fun _ : P ↦ ℝ) i

private lemma odPathFlowSumCLM_apply (N : LogitNetwork L OD P) (r : OD)
    (h : EuclideanSpace ℝ P) :
    N.odPathFlowSumCLM r h = N.odPathFlowSum h r := by
  simp [odPathFlowSumCLM, odPathFlowSum_def]

private noncomputable def euclideanPiEquiv (Q : Type*) :
    (Q → ℝ) ≃L[ℝ] EuclideanSpace ℝ Q :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Q ↦ ℝ)).symm

private lemma euclideanPiEquiv_apply (Q : Type*) (f : Q → ℝ) :
    euclideanPiEquiv Q f = WithLp.toLp 2 f :=
  rfl

private noncomputable def matrixEntryToEuclideanCLM (Q : Type*) [Fintype Q] [DecidableEq Q] :
    (Q → Q → ℝ) →L[ℝ] (EuclideanSpace ℝ Q →L[ℝ] EuclideanSpace ℝ Q) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of A)
      map_add' := fun A B ↦ by
        change Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of A + Matrix.of B) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of A) +
            Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of B)
        exact map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) (Matrix.of A) (Matrix.of B)
      map_smul' := fun c A ↦ by
        change Matrix.toEuclideanCLM (𝕜 := ℝ) (c • Matrix.of A) =
          c • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of A)
        exact map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) c (Matrix.of A) }

private lemma matrixEntryToEuclideanCLM_apply (Q : Type*) [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q ℝ) :
    matrixEntryToEuclideanCLM Q (fun i j ↦ M i j) = Matrix.toEuclideanCLM (𝕜 := ℝ) M :=
  rfl

/-- Open set of path flows inducing strictly positive link flow on every link traversed by at least
one path. Unused links automatically have link flow `0`. -/
def posUsedLinkFlowSet (N : LogitNetwork L OD P) : Set (EuclideanSpace ℝ P) :=
  {h | ∀ l : L, (∃ i : P, N.usesLink l i = true) → 0 < N.linkFlow h l}

lemma posUsedLinkFlowSet_def (N : LogitNetwork L OD P) :
    N.posUsedLinkFlowSet =
      {h | ∀ l : L, (∃ i : P, N.usesLink l i = true) → 0 < N.linkFlow h l} :=
  rfl

@[simp, grind =]
lemma mem_posUsedLinkFlowSet_iff (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    h ∈ N.posUsedLinkFlowSet ↔
      ∀ l : L, (∃ i : P, N.usesLink l i = true) → 0 < N.linkFlow h l :=
  Iff.rfl

/-- Every vector in `N.posUsedLinkFlowSet` lies in `N.nonnegLinkFlowSet`. -/
theorem posUsedLinkFlowSet_subset_nonnegLinkFlowSet (N : LogitNetwork L OD P) :
    N.posUsedLinkFlowSet ⊆ N.nonnegLinkFlowSet := by
  intro h hh l
  by_cases hl : ∃ i : P, N.usesLink l i = true
  · exact (hh l hl).le
  · push Not at hl
    have h0 : N.linkFlow h l = 0 := by
      rw [linkFlow_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : N.usesLink l i = false := Bool.eq_false_iff.mpr (hl i)
      simp [hi]
    rw [h0]

/-- `N.posUsedLinkFlowSet` is open in `EuclideanSpace ℝ P`. -/
theorem isOpen_posUsedLinkFlowSet (N : LogitNetwork L OD P) :
    IsOpen N.posUsedLinkFlowSet := by
  classical
  have heq : N.posUsedLinkFlowSet =
      ⋂ l ∈ Finset.univ.filter (fun l : L ↦ ∃ i : P, N.usesLink l i = true),
        {h : EuclideanSpace ℝ P | N.linkFlow h l ∈ Set.Ioi (0 : ℝ)} := by
    ext h
    simp [mem_posUsedLinkFlowSet_iff]
  rw [heq]
  refine isOpen_biInter_finset fun l _ ↦ isOpen_Ioi.preimage ?_
  exact (N.linkFlowCoordCLM l).continuous.congr fun h ↦ N.linkFlowCoordCLM_apply l h

/-- Any logit SUE lies in `N.posUsedLinkFlowSet` whenever every OD pair has positive demand. -/
theorem isLogitSUE_mem_posUsedLinkFlowSet (N : LogitNetwork L OD P)
    (hd : ∀ r : OD, 0 < N.demand r) {h : EuclideanSpace ℝ P} (hh : N.IsLogitSUE h) :
    h ∈ N.posUsedLinkFlowSet := by
  intro l ⟨i, hi⟩
  rw [linkFlow_apply]
  exact Finset.sum_pos'
    (fun j _ ↦ by
      split_ifs
      · simpa only [one_mul] using hh.1.1 j
      · simp)
    ⟨i, Finset.mem_univ i, by
      simpa [hi] using N.isLogitSUE_pos hh i (hd (N.odOfPath i))⟩

/-! ### 2. Fréchet Differentiability of Path Costs, Probabilities, Logit Map, and Residual -/

/-- Fréchet differentiability of `N.pathCost` within `N.nonnegLinkFlowSet`. -/
theorem hasFDerivWithinAt_pathCost (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.nonnegLinkFlowSet) :
    HasFDerivWithinAt N.pathCost (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h))
      N.nonnegLinkFlowSet h := by
  have hlink : ∀ l : L,
      HasFDerivWithinAt (fun x : EuclideanSpace ℝ P ↦ N.linkCost l (N.linkFlow x l))
        (derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l) • N.linkFlowCoordCLM l)
        N.nonnegLinkFlowSet h := by
    intro l
    have hdiff : HasDerivWithinAt (N.linkCost l)
        (derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l)) (Set.Ici 0)
        (N.linkFlow h l) :=
      (((N.contDiffOn_linkCost l).differentiableOn (by norm_num))
        (N.linkFlow h l) (hh l)).hasDerivWithinAt
    have hfl : HasFDerivWithinAt (fun x : EuclideanSpace ℝ P ↦ N.linkFlow x l)
        (N.linkFlowCoordCLM l) N.nonnegLinkFlowSet h :=
      (N.linkFlowCoordCLM l).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun x ↦ (N.linkFlowCoordCLM_apply l x).symm))
        (N.linkFlowCoordCLM_apply l h).symm
    exact hdiff.comp_hasFDerivWithinAt h hfl fun x hx ↦ hx l
  have hcoord : ∀ i : P, HasFDerivWithinAt
      (fun x : EuclideanSpace ℝ P ↦
        ∑ l : L, N.incidenceMatrix l i * N.linkCost l (N.linkFlow x l))
      (∑ l : L, N.incidenceMatrix l i •
        (derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l) • N.linkFlowCoordCLM l))
      N.nonnegLinkFlowSet h :=
    fun i ↦ HasFDerivWithinAt.fun_sum fun l _ ↦ (hlink l).const_mul (N.incidenceMatrix l i)
  have hpi : HasFDerivWithinAt N.pathCost
      ((euclideanPiEquiv P).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : P ↦ ∑ l : L, N.incidenceMatrix l i •
          (derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l) • N.linkFlowCoordCLM l)))
      N.nonnegLinkFlowSet h := by
    refine ((euclideanPiEquiv P).toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt h
      (hasFDerivWithinAt_pi.mpr hcoord)).congr_of_eventuallyEq
      (EventuallyEq.of_eq ?_) ?_
    · ext x i
      simp [euclideanPiEquiv_apply, pathCost_apply]
    · ext i
      simp [euclideanPiEquiv_apply, pathCost_apply]
  refine hpi.congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    euclideanPiEquiv_apply, ContinuousLinearMap.pi_apply, sum_apply, smul_apply, smul_eq_mul,
    N.linkFlowCoordCLM_apply, linkFlow_apply, Matrix.toEuclideanCLM_apply_apply,
    pathCostJac_apply, N.incidenceMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Ambient Fréchet differentiability of `N.pathCost` at any `h ∈ N.posUsedLinkFlowSet`. -/
theorem hasFDerivAt_pathCost (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.posUsedLinkFlowSet) :
    HasFDerivAt N.pathCost (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h)) h := by
  have hlink : ∀ i : P, ∀ l : L,
      HasFDerivAt
        (fun x : EuclideanSpace ℝ P ↦
          N.incidenceMatrix l i * N.linkCost l (N.linkFlow x l))
        (N.incidenceMatrix l i •
          (derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l) • N.linkFlowCoordCLM l))
        h := by
    intro i l
    by_cases hl : ∃ j : P, N.usesLink l j = true
    · have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 (N.linkFlow h l) := Ici_mem_nhds (hh l hl)
      have hderiv : HasDerivAt (N.linkCost l)
          (derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l)) (N.linkFlow h l) :=
        (((N.contDiffOn_linkCost l).differentiableOn (by norm_num) (N.linkFlow h l)
          (hh l hl).le).hasDerivWithinAt).hasDerivAt hnhds
      have hfl : HasFDerivAt (fun x : EuclideanSpace ℝ P ↦ N.linkFlow x l)
          (N.linkFlowCoordCLM l) h :=
        (N.linkFlowCoordCLM l).hasFDerivAt.congr_of_eventuallyEq
          (EventuallyEq.of_eq (funext fun x ↦ (N.linkFlowCoordCLM_apply l x).symm))
      exact (hderiv.comp_hasFDerivAt h hfl).const_mul (N.incidenceMatrix l i)
    · have hl_false : N.usesLink l i = false :=
        Bool.eq_false_iff.mpr fun htrue ↦ hl ⟨i, htrue⟩
      have h0 : N.incidenceMatrix l i = 0 := by simp [hl_false]
      rw [h0]
      simp only [zero_mul, zero_smul]
      exact hasFDerivAt_const (0 : ℝ) h
  have hcoord : ∀ i : P, HasFDerivAt
      (fun x : EuclideanSpace ℝ P ↦
        ∑ l : L, N.incidenceMatrix l i * N.linkCost l (N.linkFlow x l))
      (∑ l : L, N.incidenceMatrix l i •
        (derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l) • N.linkFlowCoordCLM l)) h :=
    fun i ↦ HasFDerivAt.fun_sum fun l _ ↦ hlink i l
  have hpi : HasFDerivAt N.pathCost
      ((euclideanPiEquiv P).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : P ↦ ∑ l : L, N.incidenceMatrix l i •
          (derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l) • N.linkFlowCoordCLM l))) h := by
    refine ((euclideanPiEquiv P).toContinuousLinearMap.hasFDerivAt.comp h
      (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq (EventuallyEq.of_eq ?_)
    ext x i
    simp [euclideanPiEquiv_apply, pathCost_apply]
  refine hpi.congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    euclideanPiEquiv_apply, ContinuousLinearMap.pi_apply, sum_apply, smul_apply, smul_eq_mul,
    N.linkFlowCoordCLM_apply, linkFlow_apply, Matrix.toEuclideanCLM_apply_apply,
    pathCostJac_apply, N.incidenceMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fréchet differentiability of the logit choice probability operator `N.logitProb` everywhere. -/
theorem hasFDerivAt_logitProb (N : LogitNetwork L OD P) (c : EuclideanSpace ℝ P) :
    HasFDerivAt N.logitProb (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac c)) c := by
  have hexp : ∀ j : P, HasFDerivAt (fun x : EuclideanSpace ℝ P ↦ Real.exp (-N.theta * x j))
      (Real.exp (-N.theta * c j) • (-N.theta • PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) j)) c :=
    fun j ↦ ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) j).hasFDerivAt.const_mul (-N.theta)).exp
  have hsum : ∀ r : OD, HasFDerivAt (fun x : EuclideanSpace ℝ P ↦ N.odExpSum x r)
      (∑ j ∈ Finset.univ.filter (fun j : P ↦ N.odOfPath j = r),
        Real.exp (-N.theta * c j) • (-N.theta • PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) j)) c := by
    intro r
    simpa only [odExpSum_def] using
      HasFDerivAt.fun_sum (u := Finset.univ.filter fun j : P ↦ N.odOfPath j = r)
        (A := fun j (x : EuclideanSpace ℝ P) ↦ Real.exp (-N.theta * x j))
        fun j _ ↦ hexp j
  let hcoord (i : P) :=
    (hexp i).fun_mul
      ((hasDerivAt_inv (N.odExpSum_pos c (N.odOfPath i)).ne').comp_hasFDerivAt
        c (hsum (N.odOfPath i)))
  have hpi : HasFDerivAt N.logitProb
      ((euclideanPiEquiv P).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : P ↦
          Real.exp (-N.theta * c i) •
            -(N.odExpSum c (N.odOfPath i) ^ 2)⁻¹ •
              ∑ j : P with N.odOfPath j = N.odOfPath i,
                Real.exp (-N.theta * c j) •
                  (-N.theta • PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) j) +
          (N.odExpSum c (N.odOfPath i))⁻¹ •
            Real.exp (-N.theta * c i) •
              (-N.theta • PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i))) c := by
    refine ((euclideanPiEquiv P).toContinuousLinearMap.hasFDerivAt.comp c
      (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq (EventuallyEq.of_eq ?_)
    ext x i
    simp [euclideanPiEquiv_apply, logitProb_apply, div_eq_mul_inv]
  refine hpi.congr_fderiv ?_
  ext v i
  set S := N.odExpSum c (N.odOfPath i)
  have hS_pos : 0 < S := N.odExpSum_pos c (N.odOfPath i)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    euclideanPiEquiv_apply, ContinuousLinearMap.pi_apply, add_apply, sum_apply, smul_apply,
    PiLp.proj_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply, logitProbJac_apply]
  have hsplit : (∑ j : P, (if N.odOfPath i = N.odOfPath j then
      (if i = j then -N.theta * N.logitProb c i * (1 - N.logitProb c i)
      else N.theta * N.logitProb c i * N.logitProb c j) else 0) * v j) =
      ∑ j : P with N.odOfPath j = N.odOfPath i,
        ((if i = j then -N.theta * N.logitProb c i else 0) +
          N.theta * N.logitProb c i * N.logitProb c j) * v j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : N.odOfPath j = N.odOfPath i
    · simp only [hij, ↓reduceIte]
      split_ifs with h_eq
      · subst h_eq; ring
      · ring
    · have hij' : N.odOfPath i ≠ N.odOfPath j := fun h ↦ hij h.symm
      simp [hij, hij']
  rw [hsplit, show ∑ j : P with N.odOfPath j = N.odOfPath i,
      ((if i = j then -N.theta * N.logitProb c i else 0) +
        N.theta * N.logitProb c i * N.logitProb c j) * v j =
      (∑ j : P with N.odOfPath j = N.odOfPath i,
        if i = j then -N.theta * N.logitProb c i * v j else 0) +
      ∑ j : P with N.odOfPath j = N.odOfPath i,
        N.theta * N.logitProb c i * N.logitProb c j * v j from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring]
  have hdiag : (∑ j : P with N.odOfPath j = N.odOfPath i,
      if i = j then -N.theta * N.logitProb c i * v j else 0) =
      -N.theta * N.logitProb c i * v i := by
    rw [Finset.sum_eq_single i (fun j _ hij ↦ by simp [hij.symm])
      (fun hi ↦ absurd (by simp : i ∈ Finset.univ.filter fun j : P ↦ N.odOfPath j = N.odOfPath i)
        hi)]
    simp
  rw [hdiag, logitProb_apply]
  have hsum_eq : (∑ j : P with N.odOfPath j = N.odOfPath i,
      N.theta * (Real.exp (-N.theta * c i) / S) * N.logitProb c j * v j) =
      Real.exp (-N.theta * c i) * (-(S ^ 2)⁻¹ *
        ∑ j : P with N.odOfPath j = N.odOfPath i,
          Real.exp (-N.theta * c j) * (-N.theta * v j)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [logitProb_apply, (Finset.mem_filter.mp hj).2]
    dsimp only [S]
    field_simp [hS_pos.ne']
  rw [hsum_eq]
  dsimp only [S] at hS_pos ⊢
  field_simp [hS_pos.ne']
  ring

private lemma logitMap_fderiv_congr (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    ((euclideanPiEquiv P).toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : P ↦
        N.odPathFlowSum h (N.odOfPath i) •
            ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).comp
              ((Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac (N.pathCost h))).comp
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h)))) +
          N.logitProb (N.pathCost h) i • N.odPathFlowSumCLM (N.odOfPath i))) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac h) := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    euclideanPiEquiv_apply, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
    PiLp.proj_apply, smul_eq_mul, N.odPathFlowSumCLM_apply, odPathFlowSum_def,
    logitMapJac_def, reducedJac_def, map_add, map_mul, mul_apply_eq_comp,
    PiLp.add_apply, Matrix.toEuclideanCLM_apply_apply]
  have hterm1 : (∑ j : P, N.targetFlowJacH (N.logitProb (N.pathCost h)) i j * v j) =
      N.logitProb (N.pathCost h) i * ∑ j : P with N.odOfPath j = N.odOfPath i, v j := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [targetFlowJacH_apply]
    by_cases hij : N.odOfPath j = N.odOfPath i
    · simp [hij, mul_comm]
    · have hij' : N.odOfPath i ≠ N.odOfPath j := fun h ↦ hij h.symm
      simp [hij, hij']
  have hterm2 : (∑ j : P, N.targetFlowJacP h i j *
      (∑ k : P, N.logitProbJac (N.pathCost h) j k * ∑ m : P, N.pathCostJac h k m * v m)) =
      N.odPathFlowSum h (N.odOfPath i) *
        ∑ k : P, N.logitProbJac (N.pathCost h) i k * ∑ m : P, N.pathCostJac h k m * v m := by
    rw [Finset.sum_eq_single i
      (fun j _ hij ↦ by simp [targetFlowJacP_apply, hij.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [targetFlowJacP_apply]
  rw [hterm1, hterm2, add_comm, odPathFlowSum_def]

/-- Fréchet differentiability of `N.logitMap` within `N.nonnegLinkFlowSet`. -/
theorem hasFDerivWithinAt_logitMap (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.nonnegLinkFlowSet) :
    HasFDerivWithinAt N.logitMap (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac h))
      N.nonnegLinkFlowSet h := by
  have hprob : HasFDerivWithinAt (fun x : EuclideanSpace ℝ P ↦ N.logitProb (N.pathCost x))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac (N.pathCost h))).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h))) N.nonnegLinkFlowSet h :=
    (N.hasFDerivAt_logitProb (N.pathCost h)).comp_hasFDerivWithinAt h
      (N.hasFDerivWithinAt_pathCost hh)
  have hcoord : ∀ i : P, HasFDerivWithinAt (fun x : EuclideanSpace ℝ P ↦ N.logitMap x i)
      (N.odPathFlowSum h (N.odOfPath i) •
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).comp
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac (N.pathCost h))).comp
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h)))) +
        N.logitProb (N.pathCost h) i • N.odPathFlowSumCLM (N.odOfPath i))
      N.nonnegLinkFlowSet h := by
    intro i
    have h1 : HasFDerivWithinAt (fun x : EuclideanSpace ℝ P ↦ N.odPathFlowSum x (N.odOfPath i))
        (N.odPathFlowSumCLM (N.odOfPath i)) N.nonnegLinkFlowSet h :=
      (N.odPathFlowSumCLM (N.odOfPath i)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun x ↦ (N.odPathFlowSumCLM_apply (N.odOfPath i) x).symm))
        (N.odPathFlowSumCLM_apply (N.odOfPath i) h).symm
    have h2 : HasFDerivWithinAt (fun x : EuclideanSpace ℝ P ↦ N.logitProb (N.pathCost x) i)
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).comp
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac (N.pathCost h))).comp
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h)))) N.nonnegLinkFlowSet h :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).hasFDerivAt.comp_hasFDerivWithinAt h
        hprob).congr_of_eventuallyEq (EventuallyEq.of_eq rfl) rfl
    simpa only [logitMap_apply] using h1.fun_mul h2
  have hpi : HasFDerivWithinAt N.logitMap
      ((euclideanPiEquiv P).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : P ↦
          N.odPathFlowSum h (N.odOfPath i) •
              ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).comp
                ((Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac (N.pathCost h))).comp
                  (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h)))) +
            N.logitProb (N.pathCost h) i • N.odPathFlowSumCLM (N.odOfPath i)))
      N.nonnegLinkFlowSet h := by
    refine ((euclideanPiEquiv P).toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt h
      (hasFDerivWithinAt_pi.mpr hcoord)).congr_of_eventuallyEq
      (EventuallyEq.of_eq ?_) ?_
    · ext x i; rfl
    · ext i; rfl
  exact hpi.congr_fderiv (N.logitMap_fderiv_congr h)

/-- Fréchet differentiability of `N.logitMap` within `N.feasibleSet`. -/
theorem hasFDerivWithinAt_logitMap_of_mem_feasibleSet (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    HasFDerivWithinAt N.logitMap (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac h))
      N.feasibleSet h :=
  (N.hasFDerivWithinAt_logitMap (N.feasibleSet_subset_nonnegLinkFlowSet hh)).mono
    N.feasibleSet_subset_nonnegLinkFlowSet

/-- Ambient Fréchet differentiability of `N.logitMap` at any `h ∈ N.posUsedLinkFlowSet`. -/
theorem hasFDerivAt_logitMap (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.posUsedLinkFlowSet) :
    HasFDerivAt N.logitMap (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac h)) h := by
  have hprob : HasFDerivAt (fun x : EuclideanSpace ℝ P ↦ N.logitProb (N.pathCost x))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac (N.pathCost h))).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h))) h :=
    (N.hasFDerivAt_logitProb (N.pathCost h)).comp h (N.hasFDerivAt_pathCost hh)
  have hcoord : ∀ i : P, HasFDerivAt (fun x : EuclideanSpace ℝ P ↦ N.logitMap x i)
      (N.odPathFlowSum h (N.odOfPath i) •
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).comp
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac (N.pathCost h))).comp
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h)))) +
        N.logitProb (N.pathCost h) i • N.odPathFlowSumCLM (N.odOfPath i)) h := by
    intro i
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ P ↦ N.odPathFlowSum x (N.odOfPath i))
        (N.odPathFlowSumCLM (N.odOfPath i)) h :=
      (N.odPathFlowSumCLM (N.odOfPath i)).hasFDerivAt.congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun x ↦ (N.odPathFlowSumCLM_apply (N.odOfPath i) x).symm))
    have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ P ↦ N.logitProb (N.pathCost x) i)
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).comp
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac (N.pathCost h))).comp
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h)))) h :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).hasFDerivAt.comp h hprob).congr_of_eventuallyEq
        (EventuallyEq.of_eq rfl)
    simpa only [logitMap_apply] using h1.fun_mul h2
  have hpi : HasFDerivAt N.logitMap
      ((euclideanPiEquiv P).toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : P ↦
          N.odPathFlowSum h (N.odOfPath i) •
              ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).comp
                ((Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac (N.pathCost h))).comp
                  (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.pathCostJac h)))) +
            N.logitProb (N.pathCost h) i • N.odPathFlowSumCLM (N.odOfPath i))) h := by
    refine ((euclideanPiEquiv P).toContinuousLinearMap.hasFDerivAt.comp h
      (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq (EventuallyEq.of_eq ?_)
    ext x i; rfl
  exact hpi.congr_fderiv (N.logitMap_fderiv_congr h)

/-- Fréchet differentiability of `N.residualMap` within `N.nonnegLinkFlowSet`. -/
theorem hasFDerivWithinAt_residualMap (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.nonnegLinkFlowSet) :
    HasFDerivWithinAt N.residualMap (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac h))
      N.nonnegLinkFlowSet h := by
  have hsub := (N.hasFDerivWithinAt_logitMap hh).sub (hasFDerivWithinAt_id h N.nonnegLinkFlowSet)
  refine hsub.congr_fderiv ?_
  rw [residualMapJac_def, map_sub, map_one]
  rfl

/-- Fréchet differentiability of `N.residualMap` within `N.feasibleSet`. -/
theorem hasFDerivWithinAt_residualMap_of_mem_feasibleSet (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    HasFDerivWithinAt N.residualMap (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac h))
      N.feasibleSet h :=
  (N.hasFDerivWithinAt_residualMap (N.feasibleSet_subset_nonnegLinkFlowSet hh)).mono
    N.feasibleSet_subset_nonnegLinkFlowSet

/-- Ambient Fréchet differentiability of `N.residualMap` at any `h ∈ N.posUsedLinkFlowSet`. -/
theorem hasFDerivAt_residualMap (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.posUsedLinkFlowSet) :
    HasFDerivAt N.residualMap (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac h)) h := by
  have hsub := (N.hasFDerivAt_logitMap hh).sub (hasFDerivAt_id h)
  refine hsub.congr_fderiv ?_
  rw [residualMapJac_def, map_sub, map_one]
  rfl

/-! ### 3. Continuity, Lipschitz Estimates on Bounded Sets, and Quadratic Taylor Bound -/

private lemma contDiffOn_one_derivWithin_linkCost (N : LogitNetwork L OD P) (l : L) :
    ContDiffOn ℝ 1 (derivWithin (N.linkCost l) (Set.Ici 0)) (Set.Ici 0) :=
  (N.contDiffOn_linkCost l).derivWithin (uniqueDiffOn_Ici 0) (by norm_num)

private lemma continuousOn_linkFlow_coord_nonneg (N : LogitNetwork L OD P) (l : L) :
    ContinuousOn (fun h : EuclideanSpace ℝ P ↦ N.linkFlow h l) N.nonnegLinkFlowSet :=
  (N.linkFlowCoordCLM l).continuous.continuousOn.congr fun h _ ↦
    (N.linkFlowCoordCLM_apply l h).symm

private lemma continuousOn_pathCost_nonneg (N : LogitNetwork L OD P) :
    ContinuousOn N.pathCost N.nonnegLinkFlowSet := by
  refine (euclideanPiEquiv P).continuous.continuousOn.comp
    (continuousOn_pi.mpr fun i ↦ ?_) (Set.mapsTo_univ _ _)
  exact continuousOn_finsetSum _ fun l _ ↦ ContinuousOn.mul continuousOn_const
    ((N.contDiffOn_linkCost l).continuousOn.comp
      (N.continuousOn_linkFlow_coord_nonneg l) fun h hh ↦ hh l)

private lemma continuousOn_logitProb_pathCost (N : LogitNetwork L OD P) (i : P) :
    ContinuousOn (fun h : EuclideanSpace ℝ P ↦ N.logitProb (N.pathCost h) i)
      N.nonnegLinkFlowSet :=
  ((PiLp.continuous_apply 2 (fun _ : P ↦ ℝ) i).comp N.continuous_logitProb).continuousOn.comp
    N.continuousOn_pathCost_nonneg (Set.mapsTo_univ _ _)

/-- Continuity of `h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h)` on `N.nonnegLinkFlowSet`. -/
theorem continuousOn_reducedJac_clm (N : LogitNetwork L OD P) :
    ContinuousOn (fun h : EuclideanSpace ℝ P ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h))
      N.nonnegLinkFlowSet := by
  have hderiv : ∀ l : L, ContinuousOn
      (fun h : EuclideanSpace ℝ P ↦ derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l))
      N.nonnegLinkFlowSet := fun l ↦
    (N.contDiffOn_one_derivWithin_linkCost l).continuousOn.comp
      (N.continuousOn_linkFlow_coord_nonneg l) fun h hh ↦ hh l
  have hp := N.continuousOn_logitProb_pathCost
  have hP' : ∀ i j : P,
      ContinuousOn (fun h ↦ N.logitProbJac (N.pathCost h) i j) N.nonnegLinkFlowSet := by
    intro i j
    simp only [logitProbJac_apply]
    split_ifs
    · exact ((continuousOn_const.mul (hp i)).mul (continuousOn_const.sub (hp i)))
    · exact ((continuousOn_const.mul (hp i)).mul (hp j))
    · exact continuousOn_const
  have hC' : ∀ i j : P, ContinuousOn (fun h ↦ N.pathCostJac h i j) N.nonnegLinkFlowSet := by
    intro i j
    simp only [pathCostJac_apply]
    exact continuousOn_finsetSum _ fun l _ ↦
      (continuousOn_const.mul (hderiv l)).mul continuousOn_const
  have hHp : ∀ i j : P, ContinuousOn (fun h ↦ N.targetFlowJacP h i j) N.nonnegLinkFlowSet := by
    intro i j
    simp only [targetFlowJacP_apply]
    split_ifs
    · exact (N.odPathFlowSumCLM (N.odOfPath i)).continuous.continuousOn.congr fun x _ ↦
        (N.odPathFlowSumCLM_apply (N.odOfPath i) x).symm
    · exact continuousOn_const
  have hK : ∀ i j : P, ContinuousOn (fun h ↦ N.reducedJac h i j) N.nonnegLinkFlowSet := by
    intro i j
    simp only [reducedJac_def, Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun k _ ↦
      (continuousOn_finsetSum _ fun m _ ↦ (hHp i m).mul (hP' m k)).mul (hC' k j)
  exact ((matrixEntryToEuclideanCLM P).continuous.continuousOn.comp
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hK i j)
    (Set.mapsTo_univ _ _)).congr fun h _ ↦ matrixEntryToEuclideanCLM_apply P (N.reducedJac h)

/-- Continuity of `h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac h)` on
`N.nonnegLinkFlowSet`. -/
theorem continuousOn_logitMapJac_clm (N : LogitNetwork L OD P) :
    ContinuousOn (fun h : EuclideanSpace ℝ P ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac h))
      N.nonnegLinkFlowSet := by
  have hHh : ∀ i j : P, ContinuousOn
      (fun h ↦ N.targetFlowJacH (N.logitProb (N.pathCost h)) i j) N.nonnegLinkFlowSet := by
    intro i j
    simp only [targetFlowJacH_apply]
    split_ifs
    · exact N.continuousOn_logitProb_pathCost i
    · exact continuousOn_const
  have hHh_clm : ContinuousOn
      (fun h : EuclideanSpace ℝ P ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (N.targetFlowJacH (N.logitProb (N.pathCost h))))
      N.nonnegLinkFlowSet :=
    ((matrixEntryToEuclideanCLM P).continuous.continuousOn.comp
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hHh i j)
      (Set.mapsTo_univ _ _)).congr fun h _ ↦
        matrixEntryToEuclideanCLM_apply P (N.targetFlowJacH (N.logitProb (N.pathCost h)))
  exact (hHh_clm.add N.continuousOn_reducedJac_clm).congr fun h _ ↦ by
    simp only [logitMapJac_def, map_add]
    rfl

/-- Continuity of `h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac h)` on
`N.nonnegLinkFlowSet`. -/
theorem continuousOn_residualMapJac_clm (N : LogitNetwork L OD P) :
    ContinuousOn (fun h : EuclideanSpace ℝ P ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac h))
      N.nonnegLinkFlowSet :=
  (N.continuousOn_logitMapJac_clm.sub continuousOn_const).congr fun h _ ↦ by
    simp only [residualMapJac_def, map_sub, map_one]
    rfl

private lemma lipschitzOnWith_of_contDiffOn_Ici {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Set.Ici 0))
    {R : ℝ} :
    ∃ K : ℝ≥0, LipschitzOnWith K g (Set.Icc 0 R) := by
  have hc0 : ContinuousOn (derivWithin g (Set.Ici 0)) (Set.Ici 0) :=
    (hg.derivWithin (uniqueDiffOn_Ici 0) (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hc0.mono Set.Icc_subset_Ici_self)
  let M : ℝ := max C 0
  have hM_nn : 0 ≤ M := le_max_right C 0
  have hdiff : ∀ x ∈ Set.Icc 0 R,
      HasDerivWithinAt g (derivWithin g (Set.Ici 0) x) (Set.Icc 0 R) x := fun x hx ↦
    ((hg.differentiableOn one_ne_zero x (Set.Icc_subset_Ici_self hx)).hasDerivWithinAt).mono
      Set.Icc_subset_Ici_self
  have hbound : ∀ x ∈ Set.Icc 0 R, ‖derivWithin g (Set.Ici 0) x‖ ≤ M := fun x hx ↦
    (hC x hx).trans (le_max_left C 0)
  refine ⟨⟨M, hM_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound hy hx

private lemma lipschitzOnWith_mul_of_bounded {E : Type*} [PseudoMetricSpace E] {s : Set E}
    {f g : E → ℝ} {Kf Kg : ℝ≥0} {Mf Mg : ℝ}
    (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hfb : ∀ x ∈ s, ‖f x‖ ≤ Mf) (hgb : ∀ x ∈ s, ‖g x‖ ≤ Mg)
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ f x * g x) s := by
  let K : ℝ≥0 := ⟨Mf * (Kg : ℝ) + (Kf : ℝ) * Mg, by positivity⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hcalc : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [dist_eq_norm, hcalc]
  calc ‖f x * (g x - g y) + (f x - f y) * g y‖
      ≤ ‖f x * (g x - g y)‖ + ‖(f x - f y) * g y‖ := norm_add_le _ _
    _ = ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ := by simp only [norm_mul]
    _ ≤ Mf * ((Kg : ℝ) * dist x y) + ((Kf : ℝ) * dist x y) * Mg := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (hfb x hx) (by simpa only [dist_eq_norm] using hg.dist_le_mul x hx y hy)
            (norm_nonneg _) hMf
        · exact mul_le_mul (by simpa only [dist_eq_norm] using hf.dist_le_mul x hx y hy)
            (hgb y hy) (norm_nonneg _) (by positivity)
    _ = (K : ℝ) * dist x y := by
        rw [show (K : ℝ) = Mf * (Kg : ℝ) + (Kf : ℝ) * Mg from rfl]
        ring

private lemma lipschitzOnWith_sum_real {E ι : Type*} [PseudoMetricSpace E] (s : Set E)
    (t : Finset ι) (f : ι → E → ℝ) (h : ∀ i ∈ t, ∃ K : ℝ≥0, LipschitzOnWith K (f i) s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨0, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by simp⟩
  | @insert a t ha ih =>
    obtain ⟨Ka, hKa⟩ := h a (Finset.mem_insert_self a t)
    obtain ⟨Kt, hKt⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    refine ⟨Ka + Kt, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simp only [Finset.sum_insert ha, dist_eq_norm]
    have hsub : f a x + ∑ i ∈ t, f i x - (f a y + ∑ i ∈ t, f i y) =
        (f a x - f a y) + (∑ i ∈ t, f i x - ∑ i ∈ t, f i y) := by ring
    rw [hsub]
    calc ‖(f a x - f a y) + (∑ i ∈ t, f i x - ∑ i ∈ t, f i y)‖
        ≤ ‖f a x - f a y‖ + ‖∑ i ∈ t, f i x - ∑ i ∈ t, f i y‖ := norm_add_le _ _
      _ ≤ (Ka : ℝ) * dist x y + (Kt : ℝ) * dist x y :=
          add_le_add (by simpa only [dist_eq_norm] using hKa.dist_le_mul x hx y hy)
            (by simpa only [dist_eq_norm] using hKt.dist_le_mul x hx y hy)
      _ = ((Ka + Kt : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

private lemma exists_norm_bound_on_bounded_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (hs : Bornology.IsBounded s) (φ : E →L[ℝ] ℝ) :
    ∃ M ≥ 0, ∀ x ∈ s, ‖φ x‖ ≤ M := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
  refine ⟨‖φ‖ * max R 0, mul_nonneg (norm_nonneg _) (le_max_right R 0), fun x hx ↦ ?_⟩
  calc ‖φ x‖ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
    _ ≤ ‖φ‖ * max R 0 :=
        mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left R 0)) (norm_nonneg _)

private lemma lipschitzOnWith_derivWithin_linkCost_on_bounded (N : LogitNetwork L OD P)
    {s : Set (EuclideanSpace ℝ P)} (hs_sub : s ⊆ N.nonnegLinkFlowSet)
    (hs_bdd : Bornology.IsBounded s) (l : L) :
    (∃ M ≥ 0, ∀ h ∈ s, ‖derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l)‖ ≤ M) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K
        (fun h : EuclideanSpace ℝ P ↦
          derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l)) s := by
  obtain ⟨R, -, hR⟩ := exists_norm_bound_on_bounded_clm s hs_bdd (N.linkFlowCoordCLM l)
  have hmaps : ∀ h ∈ s, N.linkFlow h l ∈ Set.Icc 0 R := by
    intro h hh
    refine ⟨hs_sub hh l, ?_⟩
    calc N.linkFlow h l ≤ ‖N.linkFlow h l‖ := Real.le_norm_self _
      _ = ‖N.linkFlowCoordCLM l h‖ := by rw [N.linkFlowCoordCLM_apply]
      _ ≤ R := hR h hh
  have hc1 := N.contDiffOn_one_derivWithin_linkCost l
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hc1.continuousOn.mono Set.Icc_subset_Ici_self)
  obtain ⟨Kg, hKg⟩ := lipschitzOnWith_of_contDiffOn_Ici hc1
  have hfl_lip : LipschitzWith ‖N.linkFlowCoordCLM l‖₊
      (fun h : EuclideanSpace ℝ P ↦ N.linkFlow h l) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [N.linkFlowCoordCLM_apply] using
        (N.linkFlowCoordCLM l).lipschitzWith.dist_le_mul x y
  refine ⟨⟨max M 0, le_max_right M 0, fun h hh ↦ (hM _ (hmaps h hh)).trans (le_max_left M 0)⟩,
    Kg * ‖N.linkFlowCoordCLM l‖₊, ?_⟩
  exact hKg.comp hfl_lip.lipschitzOnWith fun h hh ↦ hmaps h hh

private lemma lipschitzOnWith_logitProb_pathCost_on_bounded (N : LogitNetwork L OD P)
    {s : Set (EuclideanSpace ℝ P)} (hs_sub : s ⊆ N.nonnegLinkFlowSet)
    (hs_bdd : Bornology.IsBounded s) (i : P) :
    (∃ M ≥ 0, ∀ h ∈ s, ‖N.logitProb (N.pathCost h) i‖ ≤ M) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K
        (fun h : EuclideanSpace ℝ P ↦ N.logitProb (N.pathCost h) i) s := by
  have hbnd : ∀ h : EuclideanSpace ℝ P, ‖N.logitProb (N.pathCost h) i‖ ≤ 1 := fun h ↦ by
    rw [Real.norm_of_nonneg (N.logitProb_nonneg _ i)]
    exact N.logitProb_le_one _ i
  have hlink_lip : ∀ l : L, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun h : EuclideanSpace ℝ P ↦ N.linkCost l (N.linkFlow h l)) s := by
    intro l
    obtain ⟨R, -, hR⟩ := exists_norm_bound_on_bounded_clm s hs_bdd (N.linkFlowCoordCLM l)
    have hmaps : ∀ h ∈ s, N.linkFlow h l ∈ Set.Icc 0 R := fun h hh ↦
      ⟨hs_sub hh l, (Real.le_norm_self _).trans (by
        simpa only [N.linkFlowCoordCLM_apply] using hR h hh)⟩
    obtain ⟨Kg, hKg⟩ := lipschitzOnWith_of_contDiffOn_Ici
      ((N.contDiffOn_linkCost l).of_le (by norm_num))
    have hfl_lip : LipschitzWith ‖N.linkFlowCoordCLM l‖₊
        (fun h : EuclideanSpace ℝ P ↦ N.linkFlow h l) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [N.linkFlowCoordCLM_apply] using
          (N.linkFlowCoordCLM l).lipschitzWith.dist_le_mul x y
    exact ⟨Kg * ‖N.linkFlowCoordCLM l‖₊, hKg.comp hfl_lip.lipschitzOnWith fun h hh ↦ hmaps h hh⟩
  have hpath_coord_lip : ∀ j : P, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun h : EuclideanSpace ℝ P ↦ N.pathCost h j) s := by
    intro j
    simp only [pathCost_apply]
    refine lipschitzOnWith_sum_real s Finset.univ
      (fun l h ↦ (if N.usesLink l j then (1 : ℝ) else 0) * N.linkCost l (N.linkFlow h l))
      fun l _ ↦ ?_
    obtain ⟨Kl, hKl⟩ := hlink_lip l
    refine ⟨‖(if N.usesLink l j then (1 : ℝ) else 0)‖₊ * Kl, ?_⟩
    exact LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, ← mul_sub, norm_mul]
      calc ‖if N.usesLink l j then (1 : ℝ) else 0‖ * ‖N.linkCost l (N.linkFlow x l) -
            N.linkCost l (N.linkFlow y l)‖
          ≤ ‖if N.usesLink l j then (1 : ℝ) else 0‖ * ((Kl : ℝ) * dist x y) :=
            mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hKl.dist_le_mul x hx y hy)
              (norm_nonneg _)
        _ = ((‖if N.usesLink l j then (1 : ℝ) else 0‖₊ * Kl : ℝ≥0) : ℝ) * dist x y := by
            push_cast; simp [mul_assoc]
  choose Kc hKc using hpath_coord_lip
  have hpath_lip : ∃ K : ℝ≥0, LipschitzOnWith K N.pathCost s := by
    let Kp := ‖(euclideanPiEquiv P).toContinuousLinearMap‖₊
    have hpi_lip : LipschitzOnWith (Finset.univ.sup Kc) (fun h j ↦ N.pathCost h j) s :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [dist_pi_le_iff (mul_nonneg (Finset.univ.sup Kc).coe_nonneg dist_nonneg)]
        intro j
        exact (hKc j).dist_le_mul x hx y hy |>.trans (mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ j))) dist_nonneg)
    exact ⟨Kp * Finset.univ.sup Kc,
      (euclideanPiEquiv P).toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hpi_lip⟩
  obtain ⟨Kpath, hKpath⟩ := hpath_lip
  have hprob_lip : ∃ K : ℝ≥0, LipschitzWith K (fun c : EuclideanSpace ℝ P ↦ N.logitProb c i) := by
    have hder : ∀ c : EuclideanSpace ℝ P,
        HasFDerivAt (fun x : EuclideanSpace ℝ P ↦ N.logitProb x i)
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).comp
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac c))) c :=
      fun c ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).hasFDerivAt.comp c
        (N.hasFDerivAt_logitProb c)
    let B : ℝ := ‖matrixEntryToEuclideanCLM P‖ * N.theta
    have hB_nn : 0 ≤ B := mul_nonneg (norm_nonneg (matrixEntryToEuclideanCLM P)) N.theta_pos.le
    have hbound : ∀ c : EuclideanSpace ℝ P,
        ‖((PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).comp
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac c)))‖ ≤ B := by
      intro c
      have hproj : ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul, PiLp.proj_apply]
        exact PiLp.norm_apply_le v i
      have hmat : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac c)‖ ≤
          ‖matrixEntryToEuclideanCLM P‖ * N.theta := by
        calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac c)‖
            = ‖matrixEntryToEuclideanCLM P (fun a b ↦ N.logitProbJac c a b)‖ := rfl
          _ ≤ ‖matrixEntryToEuclideanCLM P‖ * ‖fun a b ↦ N.logitProbJac c a b‖ :=
              (matrixEntryToEuclideanCLM P).le_opNorm _
          _ ≤ ‖matrixEntryToEuclideanCLM P‖ * N.theta := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              rw [pi_norm_le_iff_of_nonneg N.theta_pos.le]
              intro a
              rw [pi_norm_le_iff_of_nonneg N.theta_pos.le]
              intro b
              rw [logitProbJac_apply]
              split_ifs
              · rw [show -N.theta * N.logitProb c a * (1 - N.logitProb c a) =
                    -(N.theta * N.logitProb c a * (1 - N.logitProb c a)) by ring, norm_neg,
                  Real.norm_of_nonneg (mul_nonneg (mul_nonneg N.theta_pos.le
                    (N.logitProb_nonneg c a)) (sub_nonneg.mpr (N.logitProb_le_one c a)))]
                calc N.theta * N.logitProb c a * (1 - N.logitProb c a)
                    ≤ N.theta * 1 * 1 := mul_le_mul
                        (mul_le_mul_of_nonneg_left (N.logitProb_le_one c a) N.theta_pos.le)
                        (sub_le_self 1 (N.logitProb_nonneg c a))
                        (sub_nonneg.mpr (N.logitProb_le_one c a))
                        (mul_nonneg N.theta_pos.le zero_le_one)
                  _ = N.theta := by ring
              · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg N.theta_pos.le
                    (N.logitProb_nonneg c a)) (N.logitProb_nonneg c b))]
                calc N.theta * N.logitProb c a * N.logitProb c b
                    ≤ N.theta * 1 * 1 := mul_le_mul
                        (mul_le_mul_of_nonneg_left (N.logitProb_le_one c a) N.theta_pos.le)
                        (N.logitProb_le_one c b)
                        (N.logitProb_nonneg c b)
                        (mul_nonneg N.theta_pos.le zero_le_one)
                  _ = N.theta := by ring
              · simp [N.theta_pos.le]
      calc ‖(PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i).comp
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac c))‖
          ≤ ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : P ↦ ℝ) i‖ *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitProbJac c)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖matrixEntryToEuclideanCLM P‖ * N.theta) :=
            mul_le_mul hproj hmat (norm_nonneg _) zero_le_one
        _ = B := one_mul _
    refine ⟨⟨B, hB_nn⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun c _ ↦ (hder c).hasFDerivWithinAt) (fun c _ ↦ hbound c)
      trivial trivial
  obtain ⟨Kprob, hKprob⟩ := hprob_lip
  exact ⟨⟨1, zero_le_one, fun h _ ↦ hbnd h⟩, Kprob * Kpath, hKprob.comp_lipschitzOnWith hKpath⟩

private lemma entry_lipschitzOnWith_of_bounded (N : LogitNetwork L OD P)
    {s : Set (EuclideanSpace ℝ P)} (hs_sub : s ⊆ N.nonnegLinkFlowSet)
    (hs_bdd : Bornology.IsBounded s) :
    (∀ i j : P, ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ N.reducedJac h i j) s) ∧
      (∀ i j : P, ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ N.logitMapJac h i j) s) := by
  let Kθ : ℝ≥0 := ⟨N.theta, N.theta_pos.le⟩
  have hp_info : ∀ i : P,
      (∃ M ≥ 0, ∀ h ∈ s, ‖N.logitProb (N.pathCost h) i‖ ≤ M) ∧
        ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ N.logitProb (N.pathCost h) i) s :=
    fun i ↦ N.lipschitzOnWith_logitProb_pathCost_on_bounded hs_sub hs_bdd i
  have hd_info : ∀ l : L,
      (∃ M ≥ 0, ∀ h ∈ s, ‖derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l)‖ ≤ M) ∧
        ∃ K : ℝ≥0, LipschitzOnWith K
          (fun h ↦ derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l)) s :=
    fun l ↦ N.lipschitzOnWith_derivWithin_linkCost_on_bounded hs_sub hs_bdd l
  have hP'_lip : ∀ i j : P,
      (∃ M ≥ 0, ∀ h ∈ s, ‖N.logitProbJac (N.pathCost h) i j‖ ≤ M) ∧
        ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ N.logitProbJac (N.pathCost h) i j) s := by
    intro i j
    simp only [logitProbJac_apply]
    split_ifs
    · obtain ⟨Mp, hMp_nn, hMp⟩ := (hp_info i).1
      obtain ⟨Kp, hKp⟩ := (hp_info i).2
      have hb_left : ∀ h ∈ s, ‖-N.theta * N.logitProb (N.pathCost h) i‖ ≤ N.theta * Mp := by
        intro h hh
        rw [norm_mul, norm_neg, Real.norm_of_nonneg N.theta_pos.le]
        exact mul_le_mul_of_nonneg_left (hMp h hh) N.theta_pos.le
      have hl_left : LipschitzOnWith (Kθ * Kp)
          (fun h ↦ -N.theta * N.logitProb (N.pathCost h) i) s :=
        LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
          rw [dist_eq_norm, ← mul_sub, norm_mul, norm_neg, Real.norm_of_nonneg N.theta_pos.le]
          change N.theta * ‖N.logitProb (N.pathCost x) i - N.logitProb (N.pathCost y) i‖ ≤
            (N.theta * (Kp : ℝ)) * dist x y
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [dist_eq_norm] using hKp.dist_le_mul x hx y hy) N.theta_pos.le
      have hb_right : ∀ h ∈ s, ‖1 - N.logitProb (N.pathCost h) i‖ ≤ 1 + Mp := fun h hh ↦
        (norm_sub_le 1 _).trans (add_le_add (by simp) (hMp h hh))
      have hl_right : LipschitzOnWith Kp (fun h ↦ 1 - N.logitProb (N.pathCost h) i) s :=
        LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
          rw [dist_eq_norm, show (1 - N.logitProb (N.pathCost x) i) -
              (1 - N.logitProb (N.pathCost y) i) =
            -(N.logitProb (N.pathCost x) i - N.logitProb (N.pathCost y) i) by ring, norm_neg]
          simpa only [dist_eq_norm] using hKp.dist_le_mul x hx y hy
      exact ⟨⟨N.theta * Mp * (1 + Mp),
          mul_nonneg (mul_nonneg N.theta_pos.le hMp_nn) (by linarith), fun h hh ↦ by
          rw [norm_mul]
          exact mul_le_mul (hb_left h hh) (hb_right h hh) (norm_nonneg _)
            (mul_nonneg N.theta_pos.le hMp_nn)⟩,
        lipschitzOnWith_mul_of_bounded (mul_nonneg N.theta_pos.le hMp_nn) (by linarith)
          hb_left hb_right hl_left hl_right⟩
    · obtain ⟨Mpi, hMpi_nn, hMpi⟩ := (hp_info i).1
      obtain ⟨Kpi, hKpi⟩ := (hp_info i).2
      obtain ⟨Mpj, hMpj_nn, hMpj⟩ := (hp_info j).1
      obtain ⟨Kpj, hKpj⟩ := (hp_info j).2
      have hb_left : ∀ h ∈ s, ‖N.theta * N.logitProb (N.pathCost h) i‖ ≤ N.theta * Mpi := by
        intro h hh
        rw [norm_mul, Real.norm_of_nonneg N.theta_pos.le]
        exact mul_le_mul_of_nonneg_left (hMpi h hh) N.theta_pos.le
      have hl_left : LipschitzOnWith (Kθ * Kpi)
          (fun h ↦ N.theta * N.logitProb (N.pathCost h) i) s :=
        LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
          rw [dist_eq_norm, ← mul_sub, norm_mul, Real.norm_of_nonneg N.theta_pos.le]
          change N.theta * ‖N.logitProb (N.pathCost x) i - N.logitProb (N.pathCost y) i‖ ≤
            (N.theta * (Kpi : ℝ)) * dist x y
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [dist_eq_norm] using hKpi.dist_le_mul x hx y hy) N.theta_pos.le
      exact ⟨⟨N.theta * Mpi * Mpj, mul_nonneg (mul_nonneg N.theta_pos.le hMpi_nn) hMpj_nn,
          fun h hh ↦ by
          rw [norm_mul]
          exact mul_le_mul (hb_left h hh) (hMpj h hh) (norm_nonneg _)
            (mul_nonneg N.theta_pos.le hMpi_nn)⟩,
        lipschitzOnWith_mul_of_bounded (mul_nonneg N.theta_pos.le hMpi_nn) hMpj_nn
          hb_left hMpj hl_left hKpj⟩
    · exact ⟨⟨0, le_rfl, fun _ _ ↦ by simp⟩,
        ⟨0, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩⟩
  have hC'_lip : ∀ i j : P,
      (∃ M ≥ 0, ∀ h ∈ s, ‖N.pathCostJac h i j‖ ≤ M) ∧
        ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ N.pathCostJac h i j) s := by
    intro i j
    simp only [pathCostJac_apply]
    have hterm_b : ∀ l : L, ∃ M ≥ 0, ∀ h ∈ s,
        ‖(if N.usesLink l i then (1 : ℝ) else 0) *
          derivWithin (N.linkCost l) (Set.Ici 0) (N.linkFlow h l) *
          (if N.usesLink l j then (1 : ℝ) else 0)‖ ≤ M := by
      intro l
      obtain ⟨Ml, hMl_nn, hMl⟩ := (hd_info l).1
      refine ⟨Ml, hMl_nn, fun h hh ↦ ?_⟩
      by_cases hi : N.usesLink l i <;> by_cases hj : N.usesLink l j
      · simpa only [hi, ↓reduceIte, hj, one_mul, mul_one] using hMl h hh
      · simp only [hi, ↓reduceIte, hj, Bool.false_eq_true, mul_zero, norm_zero]; exact hMl_nn
      · simp only [hi, Bool.false_eq_true, ↓reduceIte, zero_mul, norm_zero]; exact hMl_nn
      · simp only [hi, Bool.false_eq_true, ↓reduceIte, zero_mul, norm_zero]; exact hMl_nn
    choose Mtl hMtl_nn hMtl using hterm_b
    refine ⟨⟨∑ l : L, Mtl l, Finset.sum_nonneg fun l _ ↦ hMtl_nn l, fun h hh ↦
        (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun l _ ↦ hMtl l h hh)⟩,
      lipschitzOnWith_sum_real s Finset.univ _ fun l _ ↦ ?_⟩
    obtain ⟨Kl, hKl⟩ := (hd_info l).2
    refine ⟨Kl, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm]
    by_cases hi : N.usesLink l i <;> by_cases hj : N.usesLink l j
    · simpa only [hi, ↓reduceIte, hj, one_mul, mul_one, dist_eq_norm] using
        hKl.dist_le_mul x hx y hy
    · simp only [hi, ↓reduceIte, hj, Bool.false_eq_true, mul_zero, sub_self, norm_zero]
      positivity
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, zero_mul, sub_self, norm_zero]
      positivity
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, zero_mul, sub_self, norm_zero]
      positivity
  have hHp_lip : ∀ i j : P,
      (∃ M ≥ 0, ∀ h ∈ s, ‖N.targetFlowJacP h i j‖ ≤ M) ∧
        ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ N.targetFlowJacP h i j) s := by
    intro i j
    simp only [targetFlowJacP_apply]
    split_ifs
    · obtain ⟨Mr, hMr_nn, hMr⟩ :=
        exists_norm_bound_on_bounded_clm s hs_bdd (N.odPathFlowSumCLM (N.odOfPath i))
      have hMr' : ∀ h ∈ s, ‖N.odPathFlowSum h (N.odOfPath i)‖ ≤ Mr := fun h hh ↦ by
        simpa only [N.odPathFlowSumCLM_apply] using hMr h hh
      have hKr : LipschitzWith ‖N.odPathFlowSumCLM (N.odOfPath i)‖₊
          (fun h ↦ N.odPathFlowSum h (N.odOfPath i)) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          simpa only [N.odPathFlowSumCLM_apply] using
            (N.odPathFlowSumCLM (N.odOfPath i)).lipschitzWith.dist_le_mul x y
      exact ⟨⟨Mr, hMr_nn, hMr'⟩, ⟨_, hKr.lipschitzOnWith⟩⟩
    · exact ⟨⟨0, le_rfl, fun _ _ ↦ by simp⟩,
        ⟨0, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩⟩
  have hK_lip : ∀ i j : P, ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ N.reducedJac h i j) s := by
    intro i j
    simp only [reducedJac_def, Matrix.mul_apply]
    refine lipschitzOnWith_sum_real s Finset.univ _ fun k _ ↦ ?_
    have hmul1 : (∃ M ≥ 0, ∀ h ∈ s,
        ‖∑ m : P, N.targetFlowJacP h i m * N.logitProbJac (N.pathCost h) m k‖ ≤ M) ∧
        ∃ K : ℝ≥0, LipschitzOnWith K
          (fun h ↦ ∑ m : P, N.targetFlowJacP h i m * N.logitProbJac (N.pathCost h) m k) s := by
      have hb1 : ∀ m : P, ∃ M ≥ 0, ∀ h ∈ s,
          ‖N.targetFlowJacP h i m * N.logitProbJac (N.pathCost h) m k‖ ≤ M := by
        intro m
        obtain ⟨Ma, hMa_nn, hMa⟩ := (hHp_lip i m).1
        obtain ⟨Mb, hMb_nn, hMb⟩ := (hP'_lip m k).1
        exact ⟨Ma * Mb, mul_nonneg hMa_nn hMb_nn, fun h hh ↦ by
          rw [norm_mul]; exact mul_le_mul (hMa h hh) (hMb h hh) (norm_nonneg _) hMa_nn⟩
      choose M1 hM1_nn hM1 using hb1
      refine ⟨⟨∑ m : P, M1 m, Finset.sum_nonneg fun m _ ↦ hM1_nn m, fun h hh ↦
          (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun m _ ↦ hM1 m h hh)⟩,
        lipschitzOnWith_sum_real s Finset.univ _ fun m _ ↦ ?_⟩
      obtain ⟨Ma, hMa_nn, hMa⟩ := (hHp_lip i m).1
      obtain ⟨Mb, hMb_nn, hMb⟩ := (hP'_lip m k).1
      obtain ⟨Ka, hKa⟩ := (hHp_lip i m).2
      obtain ⟨Kb, hKb⟩ := (hP'_lip m k).2
      exact lipschitzOnWith_mul_of_bounded hMa_nn hMb_nn hMa hMb hKa hKb
    obtain ⟨M1, hM1_nn, hM1⟩ := hmul1.1
    obtain ⟨K1, hK1⟩ := hmul1.2
    obtain ⟨M2, hM2_nn, hM2⟩ := (hC'_lip k j).1
    obtain ⟨K2, hK2⟩ := (hC'_lip k j).2
    exact lipschitzOnWith_mul_of_bounded hM1_nn hM2_nn hM1 hM2 hK1 hK2
  refine ⟨hK_lip, fun i j ↦ ?_⟩
  simp only [logitMapJac_def, Matrix.add_apply, targetFlowJacH_apply]
  obtain ⟨Kk, hKk⟩ := hK_lip i j
  split_ifs
  · obtain ⟨Kp, hKp⟩ := (hp_info i).2
    refine ⟨Kp + Kk, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : N.logitProb (N.pathCost x) i + N.reducedJac x i j -
        (N.logitProb (N.pathCost y) i + N.reducedJac y i j) =
        (N.logitProb (N.pathCost x) i - N.logitProb (N.pathCost y) i) +
          (N.reducedJac x i j - N.reducedJac y i j) := by ring
    rw [hsub]
    calc ‖(N.logitProb (N.pathCost x) i - N.logitProb (N.pathCost y) i) +
            (N.reducedJac x i j - N.reducedJac y i j)‖
        ≤ ‖N.logitProb (N.pathCost x) i - N.logitProb (N.pathCost y) i‖ +
            ‖N.reducedJac x i j - N.reducedJac y i j‖ := norm_add_le _ _
      _ ≤ (Kp : ℝ) * dist x y + (Kk : ℝ) * dist x y :=
          add_le_add (by simpa only [dist_eq_norm] using hKp.dist_le_mul x hx y hy)
            (by simpa only [dist_eq_norm] using hKk.dist_le_mul x hx y hy)
      _ = ((Kp + Kk : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  · simpa only [zero_add] using ⟨Kk, hKk⟩

private lemma clm_lipschitzOnWith_of_entries {s : Set (EuclideanSpace ℝ P)}
    (M : EuclideanSpace ℝ P → Matrix P P ℝ)
    (h : ∀ i j : P, ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ M x i j) s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (M x)) s := by
  choose Kij hKij using h
  let Kentry : ℝ≥0 := Finset.univ.sup fun i ↦ Finset.univ.sup (Kij i)
  have hpi : LipschitzOnWith Kentry (fun x (i j : P) ↦ M x i j) s :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_pi_le_iff (mul_nonneg Kentry.coe_nonneg dist_nonneg)]
      intro i
      rw [dist_pi_le_iff (mul_nonneg Kentry.coe_nonneg dist_nonneg)]
      intro j
      exact (hKij i j).dist_le_mul x hx y hy |>.trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr ((Finset.le_sup (Finset.mem_univ j)).trans
          (Finset.le_sup (f := fun a ↦ Finset.univ.sup (Kij a)) (Finset.mem_univ i))))
        dist_nonneg)
  refine ⟨‖matrixEntryToEuclideanCLM P‖₊ * Kentry,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have h1 := ((matrixEntryToEuclideanCLM P).lipschitzWith.comp_lipschitzOnWith hpi).dist_le_mul
    x hx y hy
  simpa only [Function.comp_def, matrixEntryToEuclideanCLM_apply] using h1

/-- On any bounded subset `s ⊆ N.nonnegLinkFlowSet`, `h ↦ Matrix.toEuclideanCLM (N.reducedJac h)` is
Lipschitz continuous. -/
theorem lipschitzOnWith_reducedJac_of_bounded (N : LogitNetwork L OD P)
    {s : Set (EuclideanSpace ℝ P)} (hs_sub : s ⊆ N.nonnegLinkFlowSet)
    (hs_bdd : Bornology.IsBounded s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h)) s :=
  clm_lipschitzOnWith_of_entries N.reducedJac (N.entry_lipschitzOnWith_of_bounded hs_sub hs_bdd).1

/-- On any bounded subset `s ⊆ N.nonnegLinkFlowSet`, `h ↦ Matrix.toEuclideanCLM (N.logitMapJac h)`
is Lipschitz continuous. -/
theorem lipschitzOnWith_logitMapJac_of_bounded (N : LogitNetwork L OD P)
    {s : Set (EuclideanSpace ℝ P)} (hs_sub : s ⊆ N.nonnegLinkFlowSet)
    (hs_bdd : Bornology.IsBounded s) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac h)) s :=
  clm_lipschitzOnWith_of_entries N.logitMapJac (N.entry_lipschitzOnWith_of_bounded hs_sub hs_bdd).2

/-- On any bounded subset `s ⊆ N.nonnegLinkFlowSet`,
`h ↦ Matrix.toEuclideanCLM (N.residualMapJac h)` is Lipschitz continuous. -/
theorem lipschitzOnWith_residualMapJac_of_bounded (N : LogitNetwork L OD P)
    {s : Set (EuclideanSpace ℝ P)} (hs_sub : s ⊆ N.nonnegLinkFlowSet)
    (hs_bdd : Bornology.IsBounded s) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac h)) s := by
  obtain ⟨K, hK⟩ := N.lipschitzOnWith_logitMapJac_of_bounded hs_sub hs_bdd
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hsub : Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac x) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac y) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac x) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac y) := by
    simp only [residualMapJac_def, map_sub, map_one]
    abel
  rw [dist_eq_norm, hsub, ← dist_eq_norm]
  exact hK.dist_le_mul x hx y hy

/-- Global Lipschitz continuity of `h ↦ Matrix.toEuclideanCLM (N.reducedJac h)` on
`N.feasibleSet`. -/
theorem lipschitzOnWith_reducedJac_of_feasibleSet (N : LogitNetwork L OD P) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h)) N.feasibleSet :=
  N.lipschitzOnWith_reducedJac_of_bounded N.feasibleSet_subset_nonnegLinkFlowSet
    N.isCompact_feasibleSet.isBounded

/-- On any closed ball inside `N.nonnegLinkFlowSet`, `h ↦ Matrix.toEuclideanCLM (N.reducedJac h)`
is Lipschitz continuous. -/
theorem lipschitzOnWith_reducedJac_of_closedBall (N : LogitNetwork L OD P)
    (h₀ : EuclideanSpace ℝ P) (r : ℝ)
    (hr : Metric.closedBall h₀ r ⊆ N.nonnegLinkFlowSet) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h))
      (Metric.closedBall h₀ r) :=
  N.lipschitzOnWith_reducedJac_of_bounded hr Metric.isBounded_closedBall

/-- On any closed ball inside `N.nonnegLinkFlowSet`, `h ↦ Matrix.toEuclideanCLM (N.logitMapJac h)`
is Lipschitz continuous. -/
theorem lipschitzOnWith_logitMapJac_of_closedBall (N : LogitNetwork L OD P)
    (h₀ : EuclideanSpace ℝ P) (r : ℝ)
    (hr : Metric.closedBall h₀ r ⊆ N.nonnegLinkFlowSet) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac h))
      (Metric.closedBall h₀ r) :=
  N.lipschitzOnWith_logitMapJac_of_bounded hr Metric.isBounded_closedBall

/-- On any closed ball inside `N.nonnegLinkFlowSet`,
`h ↦ Matrix.toEuclideanCLM (N.residualMapJac h)` is Lipschitz continuous. -/
theorem lipschitzOnWith_residualMapJac_of_closedBall (N : LogitNetwork L OD P)
    (h₀ : EuclideanSpace ℝ P) (r : ℝ)
    (hr : Metric.closedBall h₀ r ⊆ N.nonnegLinkFlowSet) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac h))
      (Metric.closedBall h₀ r) :=
  N.lipschitzOnWith_residualMapJac_of_bounded hr Metric.isBounded_closedBall

/-- Local Lipschitz continuity of `h ↦ Matrix.toEuclideanCLM (N.reducedJac h)` on a closed ball
around any `h₀ ∈ N.posUsedLinkFlowSet`. -/
theorem exists_closedBall_lipschitzOnWith_reducedJac (N : LogitNetwork L OD P)
    {h₀ : EuclideanSpace ℝ P} (hh₀ : h₀ ∈ N.posUsedLinkFlowSet) :
    ∃ r > 0, Metric.closedBall h₀ r ⊆ N.posUsedLinkFlowSet ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h))
        (Metric.closedBall h₀ r) := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (N.isOpen_posUsedLinkFlowSet.mem_nhds hh₀)
  exact ⟨r, hr_pos, hr_sub, N.lipschitzOnWith_reducedJac_of_closedBall h₀ r
    (hr_sub.trans N.posUsedLinkFlowSet_subset_nonnegLinkFlowSet)⟩

/-- Local Lipschitz continuity of `h ↦ Matrix.toEuclideanCLM (N.logitMapJac h)` on a closed ball
around any `h₀ ∈ N.posUsedLinkFlowSet`. -/
theorem exists_closedBall_lipschitzOnWith_logitMapJac (N : LogitNetwork L OD P)
    {h₀ : EuclideanSpace ℝ P} (hh₀ : h₀ ∈ N.posUsedLinkFlowSet) :
    ∃ r > 0, Metric.closedBall h₀ r ⊆ N.posUsedLinkFlowSet ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac h))
        (Metric.closedBall h₀ r) := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (N.isOpen_posUsedLinkFlowSet.mem_nhds hh₀)
  exact ⟨r, hr_pos, hr_sub, N.lipschitzOnWith_logitMapJac_of_closedBall h₀ r
    (hr_sub.trans N.posUsedLinkFlowSet_subset_nonnegLinkFlowSet)⟩

/-- Local Lipschitz continuity of `h ↦ Matrix.toEuclideanCLM (N.residualMapJac h)` on a closed ball
around any `h₀ ∈ N.posUsedLinkFlowSet`. -/
theorem exists_closedBall_lipschitzOnWith_residualMapJac (N : LogitNetwork L OD P)
    {h₀ : EuclideanSpace ℝ P} (hh₀ : h₀ ∈ N.posUsedLinkFlowSet) :
    ∃ r > 0, Metric.closedBall h₀ r ⊆ N.posUsedLinkFlowSet ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac h))
        (Metric.closedBall h₀ r) := by
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (N.isOpen_posUsedLinkFlowSet.mem_nhds hh₀)
  exact ⟨r, hr_pos, hr_sub, N.lipschitzOnWith_residualMapJac_of_closedBall h₀ r
    (hr_sub.trans N.posUsedLinkFlowSet_subset_nonnegLinkFlowSet)⟩

/-- Quadratic Taylor remainder bound for `N.logitMap` along `N.feasibleSet`: there exists `C ≥ 0`
such that for all `h₁, h₂ ∈ N.feasibleSet`,
`‖N.logitMap h₁ - N.logitMap h₂ - (N.reducedJac h₂).toEuclideanLin (h₁ - h₂)‖ ≤ C * ‖h₁ - h₂‖ ^ 2`.
-/
theorem norm_logitMap_sub_linear_le_of_mem_feasibleSet (N : LogitNetwork L OD P) :
    ∃ C ≥ 0, ∀ h₁ ∈ N.feasibleSet, ∀ h₂ ∈ N.feasibleSet,
      ‖N.logitMap h₁ - N.logitMap h₂ - (N.reducedJac h₂).toEuclideanLin (h₁ - h₂)‖ ≤
        C * ‖h₁ - h₂‖ ^ 2 := by
  obtain ⟨K, hK⟩ := N.lipschitzOnWith_reducedJac_of_feasibleSet
  refine ⟨(K : ℝ), K.coe_nonneg, fun h₁ hh₁ h₂ hh₂ ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ P := fun t ↦ h₂ + t • (h₁ - h₂)
  let g : EuclideanSpace ℝ P → EuclideanSpace ℝ P :=
    fun x ↦ N.logitMap x - (N.reducedJac h₂).toEuclideanLin x
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ N.feasibleSet := by
    intro t ht
    have heq : γ t = (1 - t) • h₂ + t • h₁ := by
      dsimp only [γ]; module
    rw [heq]
    exact N.convex_feasibleSet hh₂ hh₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (h₁ - h₂) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ s • (h₁ - h₂)) ((1 : ℝ) • (h₁ - h₂)) t :=
      (hasDerivAt_id t).smul_const (h₁ - h₂)
    simpa only [γ, one_smul, zero_add] using (hasDerivAt_const t h₂).fun_add hline
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (g ∘ γ)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac (γ t)) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h₂)) (h₁ - h₂))
        (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have hg_at : HasFDerivWithinAt g
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac (γ t)) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h₂))
        N.feasibleSet (γ t) :=
      (N.hasFDerivWithinAt_logitMap_of_mem_feasibleSet (hγ_mem t ht)).sub
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h₂)).hasFDerivWithinAt
    have hcomp := hg_at.comp_hasDerivWithinAt t (hγ_deriv t).hasDerivWithinAt
      (fun u hu ↦ hγ_mem u hu)
    refine hcomp.congr_deriv ?_
    simp only [sub_apply]
    change (N.logitMapJac (γ t)).toEuclideanLin (h₁ - h₂) -
        (N.reducedJac h₂).toEuclideanLin (h₁ - h₂) =
      (N.reducedJac (γ t)).toEuclideanLin (h₁ - h₂) -
        (N.reducedJac h₂).toEuclideanLin (h₁ - h₂)
    rw [N.logitMapJac_toEuclideanLin_eq_reducedJac (γ t)
      (N.sub_mem_demandZeroSubspace hh₁ hh₂)]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac (γ t)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h₂)) (h₁ - h₂)‖ ≤
        (K : ℝ) * ‖h₁ - h₂‖ ^ 2 := by
    intro t ht
    have hlip := hK.dist_le_mul (γ t) (hγ_mem t ht) h₂ hh₂
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hnorm_t : ‖γ t - h₂‖ ≤ ‖h₁ - h₂‖ := by
      have heq : γ t - h₂ = t • (h₁ - h₂) := by dsimp only [γ]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac (γ t)) -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h₂)) (h₁ - h₂)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac (γ t)) -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h₂)‖ * ‖h₁ - h₂‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((K : ℝ) * ‖γ t - h₂‖) * ‖h₁ - h₂‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ ≤ ((K : ℝ) * ‖h₁ - h₂‖) * ‖h₁ - h₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnorm_t K.coe_nonneg) (norm_nonneg _)
      _ = (K : ℝ) * ‖h₁ - h₂‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  have heval : (g ∘ γ) 1 - (g ∘ γ) 0 =
      N.logitMap h₁ - N.logitMap h₂ - (N.reducedJac h₂).toEuclideanLin (h₁ - h₂) := by
    simp only [Function.comp_def, γ, g, one_smul, zero_smul, add_sub_cancel, add_zero,
      map_sub]
    abel
  rw [heval] at hmvt
  simpa only [sub_zero, norm_one, mul_one] using hmvt

/-! ### 4. Neighborhood Invertibility and Combined Newton Regularity -/

private lemma isUnit_matrix_iff_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : IsUnit M ↔ M.det ≠ 0 := by
  refine ⟨fun hunit ↦ ?_, fun hdet ↦ ?_⟩
  · obtain ⟨U, hU⟩ := hunit.exists_right_inv
    have hdet := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  · have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    exact ⟨⟨M, M⁻¹, Matrix.mul_nonsing_inv M hu, Matrix.nonsing_inv_mul M hu⟩, rfl⟩

/-- Around any `h₀ ∈ N.posUsedLinkFlowSet` with nonnegative OD flow sums, `I - K(h)` remains
invertible on a closed ball inside `N.posUsedLinkFlowSet`. -/
theorem exists_closedBall_isUnit_one_sub_reducedJac_of_nonneg (N : LogitNetwork L OD P)
    {h₀ : EuclideanSpace ℝ P} (hh₀ : h₀ ∈ N.posUsedLinkFlowSet)
    (hd : ∀ r : OD, 0 ≤ N.odPathFlowSum h₀ r) :
    ∃ r > 0, Metric.closedBall h₀ r ⊆ N.posUsedLinkFlowSet ∧
      ∀ h ∈ Metric.closedBall h₀ r, IsUnit (1 - N.reducedJac h) := by
  have hcont_clm : ContinuousOn
      (fun h : EuclideanSpace ℝ P ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (1 - N.reducedJac h))
      N.nonnegLinkFlowSet :=
    (continuousOn_const.sub N.continuousOn_reducedJac_clm).congr
      fun h _ ↦ by rw [map_sub, map_one]; rfl
  have hcont_mat : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ 1 - N.reducedJac h)
      N.nonnegLinkFlowSet := by
    have hcomp :=
      (Matrix.continuous_toEuclideanCLM_symm (𝕜 := ℝ) (ι := P)).comp_continuousOn hcont_clm
    simpa only [Function.comp_def, StarAlgEquiv.symm_apply_apply] using hcomp
  have hcont_entry : ∀ i j : P,
      ContinuousOn (fun h : EuclideanSpace ℝ P ↦ (1 - N.reducedJac h) i j)
        N.nonnegLinkFlowSet :=
    fun i j ↦ continuousOn_pi.mp (continuousOn_pi.mp hcont_mat i) j
  have hcont_det : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ (1 - N.reducedJac h).det)
      N.nonnegLinkFlowSet := by
    simp_rw [Matrix.det_apply']
    exact continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ ↦ hcont_entry (σ i) i)
  have hcont_pos : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ (1 - N.reducedJac h).det)
      N.posUsedLinkFlowSet :=
    hcont_det.mono N.posUsedLinkFlowSet_subset_nonnegLinkFlowSet
  have hdet_at : ContinuousAt (fun h : EuclideanSpace ℝ P ↦ (1 - N.reducedJac h).det) h₀ :=
    hcont_pos.continuousAt (N.isOpen_posUsedLinkFlowSet.mem_nhds hh₀)
  have hdet_ne : (1 - N.reducedJac h₀).det ≠ 0 :=
    (isUnit_matrix_iff_det_ne_zero _).mp
      (N.isUnit_one_sub_reducedJac_of_nonneg (N.posUsedLinkFlowSet_subset_nonnegLinkFlowSet hh₀) hd)
  have hev_det : ∀ᶠ h in 𝓝 h₀, (1 - N.reducedJac h).det ≠ 0 :=
    hdet_at (compl_singleton_mem_nhds hdet_ne)
  have hev_U : ∀ᶠ h in 𝓝 h₀, h ∈ N.posUsedLinkFlowSet :=
    N.isOpen_posUsedLinkFlowSet.mem_nhds hh₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hev_U.and hev_det)
  exact ⟨r, hr_pos, fun h hh ↦ (hr_sub hh).1,
    fun h hh ↦ (isUnit_matrix_iff_det_ne_zero _).mpr (hr_sub hh).2⟩

/-- Around any `h₀ ∈ N.feasibleSet ∩ N.posUsedLinkFlowSet`, `I - K(h)` remains invertible on a
closed ball inside `N.posUsedLinkFlowSet`. -/
theorem exists_closedBall_isUnit_one_sub_reducedJac (N : LogitNetwork L OD P)
    {h₀ : EuclideanSpace ℝ P} (hh₀ : h₀ ∈ N.feasibleSet) (hpos : h₀ ∈ N.posUsedLinkFlowSet) :
    ∃ r > 0, Metric.closedBall h₀ r ⊆ N.posUsedLinkFlowSet ∧
      ∀ h ∈ Metric.closedBall h₀ r, IsUnit (1 - N.reducedJac h) :=
  N.exists_closedBall_isUnit_one_sub_reducedJac_of_nonneg hpos
    fun r ↦ (hh₀.2 r).symm ▸ N.demand_nonneg r

/-- Combined neighborhood regularity around any `h₀ ∈ N.feasibleSet ∩ N.posUsedLinkFlowSet`:
the closed ball lies in `N.posUsedLinkFlowSet`, `I - K(h)` stays invertible, and `K(h)`, `L'(h)`,
and `F'(h)` are all Lipschitz continuous on that closed ball. -/
theorem exists_closedBall_newton_regularity (N : LogitNetwork L OD P)
    {h₀ : EuclideanSpace ℝ P} (hh₀ : h₀ ∈ N.feasibleSet) (hpos : h₀ ∈ N.posUsedLinkFlowSet) :
    ∃ r > 0,
      Metric.closedBall h₀ r ⊆ N.posUsedLinkFlowSet ∧
      (∀ h ∈ Metric.closedBall h₀ r, IsUnit (1 - N.reducedJac h)) ∧
      (∃ K₁ : ℝ≥0, LipschitzOnWith K₁
        (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.reducedJac h)) (Metric.closedBall h₀ r)) ∧
      (∃ K₂ : ℝ≥0, LipschitzOnWith K₂
        (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.logitMapJac h)) (Metric.closedBall h₀ r)) ∧
      (∃ K₃ : ℝ≥0, LipschitzOnWith K₃
        (fun h ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (N.residualMapJac h))
        (Metric.closedBall h₀ r)) := by
  obtain ⟨r, hr_pos, hr_U, hr_unit⟩ := N.exists_closedBall_isUnit_one_sub_reducedJac hh₀ hpos
  have hr_nn : Metric.closedBall h₀ r ⊆ N.nonnegLinkFlowSet :=
    hr_U.trans N.posUsedLinkFlowSet_subset_nonnegLinkFlowSet
  exact ⟨r, hr_pos, hr_U, hr_unit,
    N.lipschitzOnWith_reducedJac_of_closedBall h₀ r hr_nn,
    N.lipschitzOnWith_logitMapJac_of_closedBall h₀ r hr_nn,
    N.lipschitzOnWith_residualMapJac_of_closedBall h₀ r hr_nn⟩

end Papers.arxiv_2605_21843.LogitNetwork
