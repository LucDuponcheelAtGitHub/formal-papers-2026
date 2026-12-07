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

public import PaperLib.NumericalAnalysis.NonlinearEquations.BanachInexactNewton
public import Papers.arxiv_2605_21843.JacobianRegularity

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Full and Reduced Newton Methods for Logit Stochastic User Equilibrium

Formalizes Sections 6.1 and 6.2 of Bagchi and Boyles (`arXiv:2605.21843v2`): the full and reduced
Newton systems for logit stochastic user equilibrium (`SUE`), singularity of `F'(h)`, uniqueness
of the demand-preserving Newton step, projection-free local feasibility, and local Q-quadratic and
Q-superlinear convergence with Armijo residual decrease on `N.activeDemandZeroSubspace` under
standard Lean axioms. Matrix-free `GMRES` inexact Newton and globalized `BB-Newton` are formalized
in `Papers.arxiv_2605_21843.GMRESNewton`.

## Main declarations

- **Full & reduced Newton**: `IsFullNewtonStep`,
  `IsReducedNewtonStep`, `reducedNewtonStep`, `ones_vecMul_residualMapJac`,
  `det_residualMapJac_eq_zero`, `not_isUnit_residualMapJac`,
  `isFullNewtonStep_of_isReducedNewtonStep`, `unique_demandPreserving_fullNewtonStep`.
- **Active demand-zero subspace & convergence**:
  `activeDemandZeroSubspace`, `activeDemandZeroSubspace_eq_demandZeroSubspace`,
  `sub_mem_activeDemandZeroSubspace`, `reducedNewtonStep_mem_activeDemandZeroSubspace`,
  `reducedNewtonUpdate`, `reducedNewtonIter`, `exists_closedBall_reducedNewtonStep_feasible`,
  `exists_closedBall_adaptiveInexactNewton_armijo`, `exists_closedBall_reducedNewtonStep_armijo`,
  `adaptiveInexactNewton_local_quadratic_convergence`, `reducedNewtonIter_quadratic_convergence`,
  `exists_closedBall_reducedNewton_basin`.

## Source correspondence

- `assignment_paper.tex` (`arXiv:2605.21843v2`):
  - `\label{subsec:4_update}`,
    `\label{thm:4_demand_unique}`: `IsFullNewtonStep`, `IsReducedNewtonStep`, `reducedNewtonStep`,
    `ones_vecMul_residualMapJac`, `det_residualMapJac_eq_zero`, `not_isUnit_residualMapJac`,
    `isFullNewtonStep_of_isReducedNewtonStep`, `unique_demandPreserving_fullNewtonStep`.
  - `\label{subsec:4_convergence}`, `\eqref{eq:4_newton_update}`, `\eqref{eq:4_armijo}`:
    `activeDemandZeroSubspace`, `reducedNewtonUpdate`, `reducedNewtonIter`,
    `exists_closedBall_reducedNewtonStep_feasible`, `exists_closedBall_reducedNewtonStep_armijo`,
    `reducedNewtonIter_quadratic_convergence`, `exists_closedBall_reducedNewton_basin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_21843.LogitNetwork

open Filter Set NumericalAnalysis.NonlinearEquations
open scoped InnerProductSpace Matrix NNReal Topology

variable {L OD P : Type*} [Fintype L] [DecidableEq L] [Fintype OD] [DecidableEq OD]
  [Fintype P] [DecidableEq P]

/-! ### 1. Full Newton System, Singularity of `F'(h)`, and Reduced Newton System -/

/-- Full Newton equation `F'(h) δ = -F(h)` at path flow vector `h` for increment `δ`. -/
def IsFullNewtonStep (N : LogitNetwork L OD P) (h δ : EuclideanSpace ℝ P) : Prop :=
  N.residualMapJac h *ᵥ δ.ofLp = -(N.residualMap h).ofLp

lemma isFullNewtonStep_def (N : LogitNetwork L OD P) (h δ : EuclideanSpace ℝ P) :
    N.IsFullNewtonStep h δ = (N.residualMapJac h *ᵥ δ.ofLp = -(N.residualMap h).ofLp) := rfl

@[simp, grind =]
lemma isFullNewtonStep_iff (N : LogitNetwork L OD P) {h δ : EuclideanSpace ℝ P} :
    N.IsFullNewtonStep h δ ↔ N.residualMapJac h *ᵥ δ.ofLp = -(N.residualMap h).ofLp := Iff.rfl

/-- Block-decomposed form `(H'_h(P(C(h))) + K(h) - I) δ = -F(h)` of the full Newton system. -/
theorem isFullNewtonStep_iff_decomp (N : LogitNetwork L OD P) (h δ : EuclideanSpace ℝ P) :
    N.IsFullNewtonStep h δ ↔
      (N.targetFlowJacH (N.logitProb (N.pathCost h)) + N.reducedJac h - 1) *ᵥ δ.ofLp =
        -(N.residualMap h).ofLp := by
  rw [isFullNewtonStep_iff, residualMapJac_def, logitMapJac_def]

/-- Euclidean linear-operator form of `IsFullNewtonStep`. -/
theorem isFullNewtonStep_iff_toEuclideanLin (N : LogitNetwork L OD P)
    (h δ : EuclideanSpace ℝ P) :
    N.IsFullNewtonStep h δ ↔ (N.residualMapJac h).toEuclideanLin δ = -N.residualMap h := by
  rw [isFullNewtonStep_iff, ← (WithLp.ofLp_injective 2).eq_iff]; rfl

/-- Reduced Newton equation `(I - K(h)) δ = F(h)` obtained by dropping `H'_h(P(C(h)))`. -/
def IsReducedNewtonStep (N : LogitNetwork L OD P) (h δ : EuclideanSpace ℝ P) : Prop :=
  (1 - N.reducedJac h) *ᵥ δ.ofLp = (N.residualMap h).ofLp

lemma isReducedNewtonStep_def (N : LogitNetwork L OD P) (h δ : EuclideanSpace ℝ P) :
    N.IsReducedNewtonStep h δ = ((1 - N.reducedJac h) *ᵥ δ.ofLp = (N.residualMap h).ofLp) := rfl

@[simp, grind =]
lemma isReducedNewtonStep_iff (N : LogitNetwork L OD P) {h δ : EuclideanSpace ℝ P} :
    N.IsReducedNewtonStep h δ ↔ (1 - N.reducedJac h) *ᵥ δ.ofLp = (N.residualMap h).ofLp := Iff.rfl

/-- Euclidean linear-operator form of `IsReducedNewtonStep`. -/
theorem isReducedNewtonStep_iff_toEuclideanLin (N : LogitNetwork L OD P)
    (h δ : EuclideanSpace ℝ P) :
    N.IsReducedNewtonStep h δ ↔ (1 - N.reducedJac h).toEuclideanLin δ = N.residualMap h := by
  rw [isReducedNewtonStep_iff, ← (WithLp.ofLp_injective 2).eq_iff]; rfl

/-- Explicit reduced Newton step `δ(h) = (I - K(h))⁻¹ F(h)` in `EuclideanSpace ℝ P`. -/
noncomputable def reducedNewtonStep (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ P :=
  WithLp.toLp 2 ((1 - N.reducedJac h)⁻¹ *ᵥ (N.residualMap h).ofLp)

lemma reducedNewtonStep_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.reducedNewtonStep h =
      WithLp.toLp 2 ((1 - N.reducedJac h)⁻¹ *ᵥ (N.residualMap h).ofLp) := rfl

@[simp, grind =]
lemma ofLp_reducedNewtonStep (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    (N.reducedNewtonStep h).ofLp = (1 - N.reducedJac h)⁻¹ *ᵥ (N.residualMap h).ofLp := rfl

/-- For each OD pair `r`, the OD indicator vector `1_{OD = r}` is a left eigenvector of
`H'_h(P(c))` with eigenvalue `1`. -/
theorem odIndicator_vecMul_targetFlowJacH (N : LogitNetwork L OD P)
    (c : EuclideanSpace ℝ P) (r : OD) :
    (fun i : P ↦ if N.odOfPath i = r then (1 : ℝ) else 0) ᵥ*
        N.targetFlowJacH (N.logitProb c) =
      fun j : P ↦ if N.odOfPath j = r then (1 : ℝ) else 0 := by
  ext j; rw [Matrix.vecMul, dotProduct]
  by_cases hj : N.odOfPath j = r
  · simp only [hj, ↓reduceIte]
    have hcongr : (∑ i : P, (if N.odOfPath i = r then (1 : ℝ) else 0) *
        N.targetFlowJacH (N.logitProb c) i j) =
        ∑ i : P with N.odOfPath i = r, N.logitProb c i := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [targetFlowJacH_apply, hj]; by_cases hir : N.odOfPath i = r <;> simp [hir]
    rw [hcongr, N.sum_logitProb_eq_one c r]
  · simp only [hj, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [targetFlowJacH_apply]
    by_cases hir : N.odOfPath i = r
    · simp [hir, show r ≠ N.odOfPath j from fun h ↦ hj h.symm]
    · simp [hir]

/-- For each OD pair `r`, `1_{OD = r}` lies in the left null space of `K(h)`. -/
theorem odIndicator_vecMul_reducedJac (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) (r : OD) :
    (fun i : P ↦ if N.odOfPath i = r then (1 : ℝ) else 0) ᵥ* N.reducedJac h = 0 := by
  rw [N.reducedJac_eq_neg_mul h, Matrix.vecMul_neg, ← Matrix.vecMul_vecMul,
    N.odIndicator_vecMul_probCovarianceMatrix h r, Matrix.zero_vecMul, neg_zero]

/-- For each OD pair `r`, `1_{OD = r}` is a left eigenvector of `L'(h)` with eigenvalue `1`. -/
theorem odIndicator_vecMul_logitMapJac (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) (r : OD) :
    (fun i : P ↦ if N.odOfPath i = r then (1 : ℝ) else 0) ᵥ* N.logitMapJac h =
      fun j : P ↦ if N.odOfPath j = r then (1 : ℝ) else 0 := by
  rw [logitMapJac_def, Matrix.vecMul_add, N.odIndicator_vecMul_targetFlowJacH _ r,
    N.odIndicator_vecMul_reducedJac h r, add_zero]

/-- For each OD pair `r`, `1_{OD = r}` lies in the left null space of `F'(h) = L'(h) - I`. -/
theorem odIndicator_vecMul_residualMapJac (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) (r : OD) :
    (fun i : P ↦ if N.odOfPath i = r then (1 : ℝ) else 0) ᵥ* N.residualMapJac h = 0 := by
  rw [residualMapJac_def, Matrix.vecMul_sub, N.odIndicator_vecMul_logitMapJac h r,
    Matrix.vecMul_one, sub_self]

/-- The all-ones vector `1` lies in the left null space of `F'(h)`: `1ᵀ F'(h) = 0ᵀ`. -/
theorem ones_vecMul_residualMapJac (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    (fun _ : P ↦ (1 : ℝ)) ᵥ* N.residualMapJac h = 0 := by
  have hones : (fun _ : P ↦ (1 : ℝ)) =
      ∑ r : OD, fun i : P ↦ if N.odOfPath i = r then (1 : ℝ) else 0 := by
    ext i; simp [Finset.sum_apply, Finset.sum_ite_eq]
  rw [hones]; ext j; rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
  simp only [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun r _ ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun (N.odIndicator_vecMul_residualMapJac h r) j

/-- Whenever the network has at least one OD pair, `det F'(h) = 0`. -/
theorem det_residualMapJac_eq_zero (N : LogitNetwork L OD P) [Nonempty OD]
    (h : EuclideanSpace ℝ P) : (N.residualMapJac h).det = 0 := by
  by_contra hdet
  obtain ⟨r₀⟩ := ‹Nonempty OD›; obtain ⟨i₀, _⟩ := N.odNonempty r₀
  let ones : P → ℝ := fun _ ↦ 1
  have hu : IsUnit (N.residualMapJac h).det := isUnit_iff_ne_zero.mpr hdet
  have h1 : ones = ones ᵥ* 1 := (Matrix.vecMul_one ones).symm
  rw [← Matrix.mul_nonsing_inv (N.residualMapJac h) hu, ← Matrix.vecMul_vecMul,
    N.ones_vecMul_residualMapJac h, Matrix.zero_vecMul] at h1
  exact one_ne_zero (congrFun h1 i₀)

/-- Whenever the network has at least one OD pair, `F'(h)` is singular (`¬ IsUnit F'(h)`). -/
theorem not_isUnit_residualMapJac (N : LogitNetwork L OD P) [Nonempty OD]
    (h : EuclideanSpace ℝ P) : ¬ IsUnit (N.residualMapJac h) := by
  intro hunit; obtain ⟨U, hU⟩ := hunit.exists_right_inv
  have hdet := congrArg Matrix.det hU
  rw [Matrix.det_mul, N.det_residualMapJac_eq_zero h, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

/-- Every solution `δ` of the reduced Newton system `(I - K(h)) δ = F(h)` at `h ∈ N.feasibleSet`
lies in `N.demandZeroSubspace`, satisfies `H'_h(P(C(h))) δ = 0`, and solves `F'(h) δ = -F(h)`. -/
theorem isFullNewtonStep_of_isReducedNewtonStep (N : LogitNetwork L OD P)
    {h δ : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) (hred : N.IsReducedNewtonStep h δ) :
    δ ∈ N.demandZeroSubspace ∧
      N.targetFlowJacH (N.logitProb (N.pathCost h)) *ᵥ δ.ofLp = 0 ∧
      N.IsFullNewtonStep h δ := by
  have hlin : (1 - N.reducedJac h).toEuclideanLin δ = N.residualMap h :=
    (N.isReducedNewtonStep_iff_toEuclideanLin h δ).mp hred
  have hsplit : (1 - N.reducedJac h).toEuclideanLin δ =
      δ - (N.reducedJac h).toEuclideanLin δ := by
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hδ_mem : δ ∈ N.demandZeroSubspace := by
    rw [eq_add_of_sub_eq (hsplit.symm.trans hlin)]
    exact N.demandZeroSubspace.add_mem (N.residualMap_mem_demandZeroSubspace hh)
      (N.reducedJac_toEuclideanLin_mem_demandZeroSubspace h δ)
  refine ⟨hδ_mem, N.targetFlowJacH_mulVec_eq_zero_of_mem_demandZeroSubspace _ hδ_mem, ?_⟩
  rw [isFullNewtonStep_iff, N.residualMapJac_mulVec_eq h hδ_mem,
    show (N.reducedJac h - 1) *ᵥ δ.ofLp = -((1 - N.reducedJac h) *ᵥ δ.ofLp) by
      rw [← Matrix.neg_mulVec, neg_sub],
    N.isReducedNewtonStep_iff.mp hred]

/-- For `h ∈ N.feasibleSet`, `N.reducedNewtonStep h` solves `(I - K(h)) δ = F(h)`. -/
theorem isReducedNewtonStep_reducedNewtonStep (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    N.IsReducedNewtonStep h (N.reducedNewtonStep h) := by
  rw [isReducedNewtonStep_iff, ofLp_reducedNewtonStep, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (N.det_one_sub_reducedJac_ne_zero hh)),
    Matrix.one_mulVec]

/-- For `h ∈ N.feasibleSet`, `N.reducedNewtonStep h ∈ N.demandZeroSubspace`. -/
theorem reducedNewtonStep_mem_demandZeroSubspace (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    N.reducedNewtonStep h ∈ N.demandZeroSubspace :=
  (N.isFullNewtonStep_of_isReducedNewtonStep hh (N.isReducedNewtonStep_reducedNewtonStep hh)).1

/-- For `h ∈ N.feasibleSet`, `N.reducedNewtonStep h` solves `F'(h) δ = -F(h)`. -/
theorem isFullNewtonStep_reducedNewtonStep (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    N.IsFullNewtonStep h (N.reducedNewtonStep h) :=
  (N.isFullNewtonStep_of_isReducedNewtonStep hh
    (N.isReducedNewtonStep_reducedNewtonStep hh)).2.2

/-- On `N.feasibleSet`, `N.reducedNewtonStep h` is the unique reduced Newton solution. -/
theorem isReducedNewtonStep_iff_eq_reducedNewtonStep (N : LogitNetwork L OD P)
    {h δ : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    N.IsReducedNewtonStep h δ ↔ δ = N.reducedNewtonStep h := by
  refine ⟨fun hred ↦ ?_, fun h_eq ↦ h_eq ▸ N.isReducedNewtonStep_reducedNewtonStep hh⟩
  apply WithLp.ofLp_injective 2
  have hu : IsUnit (1 - N.reducedJac h).det :=
    isUnit_iff_ne_zero.mpr (N.det_one_sub_reducedJac_ne_zero hh)
  have hmul := congrArg ((1 - N.reducedJac h)⁻¹ *ᵥ ·) (N.isReducedNewtonStep_iff.mp hred)
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
    ofLp_reducedNewtonStep] using hmul

/-- Uniqueness of the reduced Newton step and of the demand-preserving full Newton step: for any
feasible path flow `h ∈ N.feasibleSet`, the reduced Newton system admits a unique solution, the
full Newton system admits a unique solution in `N.demandZeroSubspace`, and both coincide with
`N.reducedNewtonStep h`. -/
theorem unique_demandPreserving_fullNewtonStep (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    (∃! δ : EuclideanSpace ℝ P, N.IsReducedNewtonStep h δ) ∧
      (∃! δ : EuclideanSpace ℝ P, N.IsFullNewtonStep h δ ∧ δ ∈ N.demandZeroSubspace) ∧
      ∀ δ : EuclideanSpace ℝ P,
        (N.IsFullNewtonStep h δ ∧ δ ∈ N.demandZeroSubspace) ↔ δ = N.reducedNewtonStep h := by
  have hiff : ∀ δ : EuclideanSpace ℝ P,
      (N.IsFullNewtonStep h δ ∧ δ ∈ N.demandZeroSubspace) ↔ δ = N.reducedNewtonStep h := by
    intro δ
    refine ⟨fun ⟨hfull, hδ⟩ ↦ ?_, fun h_eq ↦ h_eq ▸
      ⟨N.isFullNewtonStep_reducedNewtonStep hh, N.reducedNewtonStep_mem_demandZeroSubspace hh⟩⟩
    let v := δ - N.reducedNewtonStep h
    have hv_mem : v ∈ N.demandZeroSubspace :=
      N.demandZeroSubspace.sub_mem hδ (N.reducedNewtonStep_mem_demandZeroSubspace hh)
    have hv_full : N.residualMapJac h *ᵥ v.ofLp = 0 := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, N.isFullNewtonStep_iff.mp hfull,
        N.isFullNewtonStep_iff.mp (N.isFullNewtonStep_reducedNewtonStep hh), sub_self]
    rw [N.residualMapJac_mulVec_eq h hv_mem] at hv_full
    have hv_red : (1 - N.reducedJac h) *ᵥ v.ofLp = 0 := by
      rw [show (1 - N.reducedJac h) *ᵥ v.ofLp = -((N.reducedJac h - 1) *ᵥ v.ofLp) by
        rw [← Matrix.neg_mulVec, neg_sub], hv_full, neg_zero]
    have hu : IsUnit (1 - N.reducedJac h).det :=
      isUnit_iff_ne_zero.mpr (N.det_one_sub_reducedJac_ne_zero hh)
    have hv0 : v.ofLp = 0 := by
      have hmul := congrArg ((1 - N.reducedJac h)⁻¹ *ᵥ ·) hv_red
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
        Matrix.mulVec_zero] using hmul
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 hv0)
  exact ⟨⟨N.reducedNewtonStep h, N.isReducedNewtonStep_reducedNewtonStep hh,
      fun δ hred ↦ (N.isReducedNewtonStep_iff_eq_reducedNewtonStep hh).mp hred⟩,
    ⟨N.reducedNewtonStep h, (hiff _).mpr rfl, fun δ hfd ↦ (hiff δ).mp hfd⟩, hiff⟩

/-- Updating `h ∈ N.feasibleSet` by `N.reducedNewtonStep h` preserves OD travel demands. -/
theorem odPathFlowSum_add_reducedNewtonStep (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) (r : OD) :
    N.odPathFlowSum (h + N.reducedNewtonStep h) r = N.demand r := by
  have hsum : N.odPathFlowSum (h + N.reducedNewtonStep h) r =
      N.odPathFlowSum h r + N.odPathFlowSum (N.reducedNewtonStep h) r := by
    simp only [odPathFlowSum_def, PiLp.add_apply, Finset.sum_add_distrib]
  rw [hsum, hh.2 r,
    (N.mem_demandZeroSubspace_iff _).mp (N.reducedNewtonStep_mem_demandZeroSubspace hh) r,
    add_zero]

/-! ### 2. Convergence Analysis on `N.demandZeroSubspace` and Armijo Residual Decrease -/

/-- Exact reduced Newton single-step update `h + N.reducedNewtonStep h`. -/
noncomputable def reducedNewtonUpdate (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    EuclideanSpace ℝ P :=
  h + N.reducedNewtonStep h

lemma reducedNewtonUpdate_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.reducedNewtonUpdate h = h + N.reducedNewtonStep h := rfl

@[simp, grind =]
lemma reducedNewtonUpdate_apply (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (i : P) :
    N.reducedNewtonUpdate h i = h i + N.reducedNewtonStep h i := rfl

/-- Exact reduced Newton iterate sequence starting at `h₀`. -/
noncomputable def reducedNewtonIter (N : LogitNetwork L OD P) (h₀ : EuclideanSpace ℝ P) :
    ℕ → EuclideanSpace ℝ P
  | 0 => h₀
  | k + 1 => N.reducedNewtonIter h₀ k + N.reducedNewtonStep (N.reducedNewtonIter h₀ k)

@[simp, grind =]
lemma reducedNewtonIter_zero (N : LogitNetwork L OD P) (h₀ : EuclideanSpace ℝ P) :
    N.reducedNewtonIter h₀ 0 = h₀ := rfl

@[simp, grind =]
lemma reducedNewtonIter_succ (N : LogitNetwork L OD P) (h₀ : EuclideanSpace ℝ P) (k : ℕ) :
    N.reducedNewtonIter h₀ (k + 1) =
      N.reducedNewtonIter h₀ k + N.reducedNewtonStep (N.reducedNewtonIter h₀ k) := rfl

/-- Subspace of path-flow perturbations `v` that preserve all OD demands and vanish on paths
whose OD pair has zero travel demand (`N.demand (N.odOfPath i) = 0 → v i = 0`). -/
def activeDemandZeroSubspace (N : LogitNetwork L OD P) : Submodule ℝ (EuclideanSpace ℝ P) where
  carrier := {v : EuclideanSpace ℝ P |
    (∀ r : OD, N.odPathFlowSum v r = 0) ∧ ∀ i : P, N.demand (N.odOfPath i) = 0 → v i = 0}
  add_mem' {a b} ha hb :=
    ⟨N.demandZeroSubspace.add_mem ha.1 hb.1,
      fun i hi ↦ by rw [PiLp.add_apply, ha.2 i hi, hb.2 i hi, add_zero]⟩
  zero_mem' := ⟨N.demandZeroSubspace.zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' c {a} ha :=
    ⟨N.demandZeroSubspace.smul_mem c ha.1,
      fun i hi ↦ by rw [PiLp.smul_apply, smul_eq_mul, ha.2 i hi, mul_zero]⟩

@[simp, grind =]
lemma mem_activeDemandZeroSubspace_iff (N : LogitNetwork L OD P) (v : EuclideanSpace ℝ P) :
    v ∈ N.activeDemandZeroSubspace ↔
      (∀ r : OD, N.odPathFlowSum v r = 0) ∧ ∀ i : P, N.demand (N.odOfPath i) = 0 → v i = 0 :=
  Iff.rfl

/-- `N.activeDemandZeroSubspace` is contained in `N.demandZeroSubspace`. -/
theorem activeDemandZeroSubspace_le_demandZeroSubspace (N : LogitNetwork L OD P) :
    N.activeDemandZeroSubspace ≤ N.demandZeroSubspace := fun _ hv ↦ hv.1

/-- When every OD pair has strictly positive demand, `N.activeDemandZeroSubspace` coincides with
`N.demandZeroSubspace`. -/
theorem activeDemandZeroSubspace_eq_demandZeroSubspace (N : LogitNetwork L OD P)
    (hd : ∀ r : OD, 0 < N.demand r) :
    N.activeDemandZeroSubspace = N.demandZeroSubspace := by
  ext v
  exact ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, fun i hi ↦ absurd hi (hd (N.odOfPath i)).ne'⟩⟩

private lemma apply_eq_zero_of_demand_zero_of_feasible (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {i : P}
    (hd : N.demand (N.odOfPath i) = 0) : h i = 0 := by
  have hle : h i ≤ N.demand (N.odOfPath i) := by
    rw [← hh.2 (N.odOfPath i), odPathFlowSum_def]
    exact Finset.single_le_sum (fun j _ ↦ hh.1 j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  linarith [hh.1 i]

/-- The difference of any two feasible path flow vectors belongs to
`N.activeDemandZeroSubspace`. -/
theorem sub_mem_activeDemandZeroSubspace (N : LogitNetwork L OD P)
    {h₁ h₂ : EuclideanSpace ℝ P} (hh₁ : h₁ ∈ N.feasibleSet) (hh₂ : h₂ ∈ N.feasibleSet) :
    h₁ - h₂ ∈ N.activeDemandZeroSubspace :=
  ⟨N.sub_mem_demandZeroSubspace hh₁ hh₂, fun i hi ↦ by
    rw [PiLp.sub_apply, apply_eq_zero_of_demand_zero_of_feasible N hh₁ hi,
      apply_eq_zero_of_demand_zero_of_feasible N hh₂ hi, sub_zero]⟩

private lemma residualMap_mem_demandZeroSubspace_everywhere (N : LogitNetwork L OD P)
    (x : EuclideanSpace ℝ P) :
    N.residualMap x ∈ N.demandZeroSubspace := by
  intro r
  have hsub : N.odPathFlowSum (N.residualMap x) r =
      N.odPathFlowSum (N.logitMap x) r - N.odPathFlowSum x r := by
    simp only [odPathFlowSum_def, residualMap_apply, Finset.sum_sub_distrib]
  rw [hsub, logitMap_def, N.odPathFlowSum_targetFlow x _ r (N.sum_logitProb_eq_one _ r), sub_self]

/-- At any feasible path flow `h ∈ N.feasibleSet`, `N.residualMap h` belongs to
`N.activeDemandZeroSubspace`. -/
theorem residualMap_mem_activeDemandZeroSubspace (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    N.residualMap h ∈ N.activeDemandZeroSubspace :=
  ⟨N.residualMap_mem_demandZeroSubspace hh, fun i hi ↦ by
    rw [residualMap_apply, logitMap_apply, hh.2 (N.odOfPath i), hi, zero_mul,
      apply_eq_zero_of_demand_zero_of_feasible N hh hi, sub_zero]⟩

private lemma reducedJac_toEuclideanLin_apply_eq_zero (N : LogitNetwork L OD P)
    (x u : EuclideanSpace ℝ P) {i : P} (hod : N.odPathFlowSum x (N.odOfPath i) = 0) :
    (N.reducedJac x).toEuclideanLin u i = 0 := by
  change (N.reducedJac x *ᵥ u.ofLp) i = 0
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [reducedJac_def, Matrix.mul_assoc, targetFlowJacP_def, Matrix.diagonal_mul, hod,
    zero_mul, zero_mul]

/-- Whenever `N.demand r = 0 → N.odPathFlowSum x r = 0` (in particular for `x ∈ N.feasibleSet`),
`(1 - N.reducedJac x).toEuclideanLin` leaves `N.activeDemandZeroSubspace` invariant. -/
theorem activeDemandZeroSubspace_invariant_one_sub_reducedJac (N : LogitNetwork L OD P)
    {x : EuclideanSpace ℝ P} (hsum : ∀ r : OD, N.demand r = 0 → N.odPathFlowSum x r = 0) :
    ∀ u ∈ N.activeDemandZeroSubspace,
      (1 - N.reducedJac x).toEuclideanLin u ∈ N.activeDemandZeroSubspace := by
  intro u hu
  refine ⟨N.demandZeroSubspace_invariant_one_sub_reducedJac x u hu.1, fun i hi ↦ ?_⟩
  have hsplit : (1 - N.reducedJac x).toEuclideanLin u =
      u - (N.reducedJac x).toEuclideanLin u := by
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hsplit, PiLp.sub_apply, hu.2 i hi,
    reducedJac_toEuclideanLin_apply_eq_zero N x u (hsum (N.odOfPath i) hi), sub_zero]

/-- For `h ∈ N.feasibleSet`, `N.reducedNewtonStep h` belongs to `N.activeDemandZeroSubspace`. -/
theorem reducedNewtonStep_mem_activeDemandZeroSubspace (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    N.reducedNewtonStep h ∈ N.activeDemandZeroSubspace := by
  refine ⟨N.reducedNewtonStep_mem_demandZeroSubspace hh, fun i hi ↦ ?_⟩
  have hlin : (1 - N.reducedJac h).toEuclideanLin (N.reducedNewtonStep h) = N.residualMap h :=
    (N.isReducedNewtonStep_iff_toEuclideanLin _ _).mp (N.isReducedNewtonStep_reducedNewtonStep hh)
  have hsplit : (1 - N.reducedJac h).toEuclideanLin (N.reducedNewtonStep h) =
      N.reducedNewtonStep h - (N.reducedJac h).toEuclideanLin (N.reducedNewtonStep h) := by
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [eq_add_of_sub_eq (hsplit.symm.trans hlin), PiLp.add_apply,
    (N.residualMap_mem_activeDemandZeroSubspace hh).2 i hi,
    reducedJac_toEuclideanLin_apply_eq_zero N h (N.reducedNewtonStep h)
      (by rw [hh.2 (N.odOfPath i), hi]), add_zero]

/-- Exact-step forcing bound on `N.activeDemandZeroSubspace`. -/
theorem exact_step_forcing_le (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) {η_tol ν₂ : ℝ} (hη : 0 ≤ η_tol) (hν₂ : 0 ≤ ν₂) :
    N.reducedNewtonStep h ∈ N.activeDemandZeroSubspace ∧
      ‖(1 - N.reducedJac h).toEuclideanLin (N.reducedNewtonStep h) - N.residualMap h‖ ≤
        min η_tol (ν₂ * ‖N.residualMap h‖) * ‖N.residualMap h‖ := by
  refine ⟨N.reducedNewtonStep_mem_activeDemandZeroSubspace hh, ?_⟩
  rw [(N.isReducedNewtonStep_iff_toEuclideanLin _ _).mp
    (N.isReducedNewtonStep_reducedNewtonStep hh), sub_self, norm_zero]
  exact mul_nonneg (le_min hη (mul_nonneg hν₂ (norm_nonneg _))) (norm_nonneg _)

private noncomputable def reducedSubspaceJacCLM (N : LogitNetwork L OD P)
    (x : EuclideanSpace ℝ P) : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ P :=
  Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ) (N.reducedJac x - 1)

private lemma reducedSubspaceJacCLM_mem (N : LogitNetwork L OD P) {x : EuclideanSpace ℝ P}
    (hsum : ∀ r : OD, N.demand r = 0 → N.odPathFlowSum x r = 0) :
    ∀ u ∈ N.activeDemandZeroSubspace,
      reducedSubspaceJacCLM N x u ∈ N.activeDemandZeroSubspace := by
  intro u hu
  have heq : reducedSubspaceJacCLM N x u = -(1 - N.reducedJac x).toEuclideanLin u := by
    rw [reducedSubspaceJacCLM, Matrix.toEuclideanCLM_apply,
      show N.reducedJac x - 1 = -(1 - N.reducedJac x) by abel, map_neg, LinearMap.neg_apply]
  rw [heq]
  exact N.activeDemandZeroSubspace.neg_mem
    (N.activeDemandZeroSubspace_invariant_one_sub_reducedJac hsum u hu)

private noncomputable def invOneSubReducedJacNegCLM (N : LogitNetwork L OD P)
    (x : EuclideanSpace ℝ P) : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ P :=
  -Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ) ((1 - N.reducedJac x)⁻¹)

private lemma invOneSubReducedJacNegCLM_mem (N : LogitNetwork L OD P) {x : EuclideanSpace ℝ P}
    (hx : x ∈ N.feasibleSet) :
    ∀ w ∈ N.activeDemandZeroSubspace,
      invOneSubReducedJacNegCLM N x w ∈ N.activeDemandZeroSubspace := by
  intro w hw
  set z := Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ) ((1 - N.reducedJac x)⁻¹) w
  have hz_eq : Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ) (1 - N.reducedJac x) z = w :=
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
      (N.det_one_sub_reducedJac_ne_zero hx) w
  have hz_split : Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ) (1 - N.reducedJac x) z =
      z - (N.reducedJac x).toEuclideanLin z := by
    rw [Matrix.toEuclideanCLM_apply]
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_sub, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hz_sum : z = w + (N.reducedJac x).toEuclideanLin z :=
    eq_add_of_sub_eq (hz_split.symm.trans hz_eq)
  have hz_mem : z ∈ N.activeDemandZeroSubspace := by
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hz_sum]
      exact N.demandZeroSubspace.add_mem hw.1
        (N.reducedJac_toEuclideanLin_mem_demandZeroSubspace x z)
    · rw [hz_sum, PiLp.add_apply, hw.2 i hi,
        reducedJac_toEuclideanLin_apply_eq_zero N x z (by rw [hx.2 (N.odOfPath i), hi]), add_zero]
  simpa only [invOneSubReducedJacNegCLM, neg_apply] using
    N.activeDemandZeroSubspace.neg_mem hz_mem

private noncomputable def feasibleSubspaceEquiv (N : LogitNetwork L OD P)
    {x : EuclideanSpace ℝ P} (hx : x ∈ N.feasibleSet) :
    N.activeDemandZeroSubspace ≃L[ℝ] N.activeDemandZeroSubspace := by
  let f := (reducedSubspaceJacCLM N x).restrict
    (reducedSubspaceJacCLM_mem N fun r hr ↦ by rw [hx.2 r, hr])
  let g := (invOneSubReducedJacNegCLM N x).restrict (invOneSubReducedJacNegCLM_mem N hx)
  have hdet : (1 - N.reducedJac x).det ≠ 0 := N.det_one_sub_reducedJac_ne_zero hx
  have hu : IsUnit (1 - N.reducedJac x).det := isUnit_iff_ne_zero.mpr hdet
  have hfg : ∀ w : N.activeDemandZeroSubspace, f (g w) = w := fun w ↦ by
    apply Subtype.ext
    change reducedSubspaceJacCLM N x (invOneSubReducedJacNegCLM N x w.1) = w.1
    rw [reducedSubspaceJacCLM, invOneSubReducedJacNegCLM, neg_apply, map_neg,
      show N.reducedJac x - 1 = -(1 - N.reducedJac x) by abel, map_neg, neg_apply, neg_neg,
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet]
  have hgf : ∀ u : N.activeDemandZeroSubspace, g (f u) = u := fun u ↦ by
    apply Subtype.ext
    change invOneSubReducedJacNegCLM N x (reducedSubspaceJacCLM N x u.1) = u.1
    rw [reducedSubspaceJacCLM, invOneSubReducedJacNegCLM, neg_apply,
      show N.reducedJac x - 1 = -(1 - N.reducedJac x) by abel, map_neg, neg_apply, map_neg,
      neg_neg, ← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul _ hu, map_one,
      one_apply_eq_self]
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap f.toLinearMap g.toLinearMap
        (LinearMap.ext hfg) (LinearMap.ext hgf)
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }

private lemma continuousOn_inv_one_sub_reducedJac_clm (N : LogitNetwork L OD P) :
    ContinuousOn
      (fun h : EuclideanSpace ℝ P ↦
        Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ) ((1 - N.reducedJac h)⁻¹))
      N.feasibleSet := by
  have hcont_clm : ContinuousOn
      (fun h : EuclideanSpace ℝ P ↦ Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ) (1 - N.reducedJac h))
      N.feasibleSet :=
    ((continuousOn_const.sub N.continuousOn_reducedJac_clm).congr fun h _ ↦ by
      rw [map_sub, map_one]; rfl).mono N.feasibleSet_subset_nonnegLinkFlowSet
  have hcont_mat : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ 1 - N.reducedJac h)
      N.feasibleSet := by
    have hcomp :=
      (Matrix.continuous_toEuclideanCLM_symm (𝕜 := ℝ) (ι := P)).comp_continuousOn hcont_clm
    simpa only [Function.comp_def, StarAlgEquiv.symm_apply_apply] using hcomp
  have hcont_entry : ∀ i j : P,
      ContinuousOn (fun h : EuclideanSpace ℝ P ↦ (1 - N.reducedJac h) i j) N.feasibleSet :=
    fun i j ↦ continuousOn_pi.mp (continuousOn_pi.mp hcont_mat i) j
  have hcont_det_any : ∀ B : EuclideanSpace ℝ P → Matrix P P ℝ,
      (∀ i j : P, ContinuousOn (fun h ↦ B h i j) N.feasibleSet) →
      ContinuousOn (fun h ↦ (B h).det) N.feasibleSet := fun B hB ↦ by
    simp_rw [Matrix.det_apply']
    exact continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ ↦ hB (σ i) i)
  have hcont_det : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ (1 - N.reducedJac h).det)
      N.feasibleSet := hcont_det_any _ hcont_entry
  have hcont_adj : ∀ i j : P,
      ContinuousOn (fun h : EuclideanSpace ℝ P ↦ (1 - N.reducedJac h).adjugate i j)
        N.feasibleSet := fun i j ↦ by
    simp_rw [Matrix.adjugate_apply]
    refine hcont_det_any (fun h ↦ (1 - N.reducedJac h).updateRow j (Pi.single i 1)) fun a b ↦ ?_
    simp_rw [Matrix.updateRow_apply]
    split_ifs
    · exact continuousOn_const
    · exact hcont_entry a b
  have hcont_inv_mat : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ (1 - N.reducedJac h)⁻¹)
      N.feasibleSet := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    exact (ContinuousOn.mul
      (hcont_det.inv₀ fun h hh ↦ N.det_one_sub_reducedJac_ne_zero hh)
      (hcont_adj i j)).congr fun h _ ↦ by
        rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]; rfl
  exact (Matrix.continuous_toEuclideanCLM (ι := P) (𝕜 := ℝ)).comp_continuousOn hcont_inv_mat

private lemma exists_bound_inv_one_sub_reducedJac_on_feasibleSet (N : LogitNetwork L OD P) :
    ∃ M ≥ 0, ∀ h ∈ N.feasibleSet,
      ‖Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ) ((1 - N.reducedJac h)⁻¹)‖ ≤ M := by
  obtain ⟨M, hM⟩ := N.isCompact_feasibleSet.exists_bound_of_continuousOn
    (continuousOn_inv_one_sub_reducedJac_clm N)
  exact ⟨max M 0, le_max_right M 0, fun h hh ↦ (hM h hh).trans (le_max_left M 0)⟩

private lemma exists_feasible_ball_in_activeDemandZeroSubspace (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat) :
    ∃ r₁ > 0, ∀ v ∈ Metric.ball (0 : N.activeDemandZeroSubspace) r₁,
      hHat + (v : EuclideanSpace ℝ P) ∈ N.feasibleSet := by
  let S_pos : Finset P := Finset.univ.filter fun i : P ↦ 0 < N.demand (N.odOfPath i)
  by_cases hne : S_pos.Nonempty
  · let ζ : ℝ := S_pos.inf' hne fun i : P ↦ hHat i
    have hζ_pos : 0 < ζ :=
      (Finset.lt_inf'_iff hne).mpr fun i hi ↦
        N.isLogitSUE_pos hhHat i (Finset.mem_filter.mp hi).2
    refine ⟨ζ, hζ_pos, fun v hv ↦ ⟨fun i ↦ ?_, fun r ↦ ?_⟩⟩
    · rcases eq_or_lt_of_le (N.demand_nonneg (N.odOfPath i)) with hdi0 | hdi_pos
      · rw [PiLp.add_apply, apply_eq_zero_of_demand_zero_of_feasible N hhHat.1 hdi0.symm,
          v.2.2 i hdi0.symm, add_zero]
      · have hv_lt : ‖(v : EuclideanSpace ℝ P)‖ < ζ := by
          simpa only [Metric.mem_ball, dist_zero_right, Submodule.norm_coe] using hv
        have hcoord : |(v : EuclideanSpace ℝ P) i| ≤ ‖(v : EuclideanSpace ℝ P)‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v : EuclideanSpace ℝ P) i
        have hhi : ζ ≤ hHat i := Finset.inf'_le (fun j : P ↦ hHat j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi_pos⟩)
        rw [PiLp.add_apply]
        linarith [(abs_le.mp hcoord).1]
    · have hadd : N.odPathFlowSum (hHat + (v : EuclideanSpace ℝ P)) r =
          N.odPathFlowSum hHat r + N.odPathFlowSum (v : EuclideanSpace ℝ P) r := by
        simp only [odPathFlowSum_def, PiLp.add_apply, Finset.sum_add_distrib]
      rw [hadd, hhHat.1.2 r, v.2.1 r, add_zero]
  · refine ⟨1, one_pos, fun v _ ↦ ⟨fun i ↦ ?_, fun r ↦ ?_⟩⟩
    · have hnot : ¬ 0 < N.demand (N.odOfPath i) := fun hp ↦
        hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩⟩
      have hdi0 : N.demand (N.odOfPath i) = 0 :=
        le_antisymm (not_lt.mp hnot) (N.demand_nonneg _)
      rw [PiLp.add_apply, apply_eq_zero_of_demand_zero_of_feasible N hhHat.1 hdi0,
        v.2.2 i hdi0, add_zero]
    · have hadd : N.odPathFlowSum (hHat + (v : EuclideanSpace ℝ P)) r =
          N.odPathFlowSum hHat r + N.odPathFlowSum (v : EuclideanSpace ℝ P) r := by
        simp only [odPathFlowSum_def, PiLp.add_apply, Finset.sum_add_distrib]
      rw [hadd, hhHat.1.2 r, v.2.1 r, add_zero]

private lemma odPathFlowSum_shifted_eq_zero (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : hHat ∈ N.feasibleSet)
    (v : N.activeDemandZeroSubspace) {r : OD} (hr : N.demand r = 0) :
    N.odPathFlowSum (hHat + (v : EuclideanSpace ℝ P)) r = 0 := by
  have hadd : N.odPathFlowSum (hHat + (v : EuclideanSpace ℝ P)) r =
      N.odPathFlowSum hHat r + N.odPathFlowSum (v : EuclideanSpace ℝ P) r := by
    simp only [odPathFlowSum_def, PiLp.add_apply, Finset.sum_add_distrib]
  rw [hadd, hhHat.2 r, hr, v.2.1 r, add_zero]

private lemma shiftedResidual_mem (N : LogitNetwork L OD P) {hHat : EuclideanSpace ℝ P}
    (hhHat : hHat ∈ N.feasibleSet) (v : N.activeDemandZeroSubspace) :
    N.residualMap (hHat + (v : EuclideanSpace ℝ P)) ∈ N.activeDemandZeroSubspace :=
  ⟨residualMap_mem_demandZeroSubspace_everywhere N (hHat + (v : EuclideanSpace ℝ P)),
    fun i hi ↦ by
      rw [residualMap_apply, logitMap_apply,
        odPathFlowSum_shifted_eq_zero N hhHat v hi, zero_mul, PiLp.add_apply,
        apply_eq_zero_of_demand_zero_of_feasible N hhHat hi, v.2.2 i hi, add_zero, sub_zero]⟩

private lemma shiftedJac_mem (N : LogitNetwork L OD P) {hHat : EuclideanSpace ℝ P}
    (hhHat : hHat ∈ N.feasibleSet) (v : N.activeDemandZeroSubspace) :
    ∀ u ∈ N.activeDemandZeroSubspace,
      reducedSubspaceJacCLM N (hHat + (v : EuclideanSpace ℝ P)) u ∈
        N.activeDemandZeroSubspace :=
  reducedSubspaceJacCLM_mem N fun _ hr ↦ odPathFlowSum_shifted_eq_zero N hhHat v hr

private lemma hasFDerivAt_shiftedSubspace_of_ball_feasible (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : hHat ∈ N.feasibleSet) {r₁ : ℝ}
    (hfeas : ∀ z ∈ Metric.ball (0 : N.activeDemandZeroSubspace) r₁,
      hHat + (z : EuclideanSpace ℝ P) ∈ N.feasibleSet)
    {y : N.activeDemandZeroSubspace}
    (hy : y ∈ Metric.ball (0 : N.activeDemandZeroSubspace) r₁) :
    HasFDerivAt
      (shiftedSubspaceMap N.activeDemandZeroSubspace hHat N.residualMap
        (shiftedResidual_mem N hhHat))
      (shiftedSubspaceOp N.activeDemandZeroSubspace hHat (reducedSubspaceJacCLM N)
        (shiftedJac_mem N hhHat) y) y := by
  let V := N.activeDemandZeroSubspace
  let ι : V →L[ℝ] EuclideanSpace ℝ P := V.subtypeL
  have hcomp_within := HasFDerivWithinAt.comp y
    (N.hasFDerivWithinAt_residualMap_of_mem_feasibleSet (hfeas y hy))
    ((ι.hasFDerivAt.const_add hHat).hasFDerivWithinAt (s := Metric.ball (0 : V) r₁))
    fun z hz ↦ hfeas z hz
  have hcomp_at : HasFDerivAt (fun z : V ↦ N.residualMap (hHat + (z : EuclideanSpace ℝ P)))
      (ι.comp (shiftedSubspaceOp V hHat (reducedSubspaceJacCLM N)
        (shiftedJac_mem N hhHat) y)) y := by
    refine (hcomp_within.hasFDerivAt (Metric.isOpen_ball.mem_nhds hy)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, V, ι, Submodule.subtypeL_apply,
      coe_shiftedSubspaceOp, reducedSubspaceJacCLM, Matrix.toEuclideanCLM_apply]
    exact N.residualMapJac_toEuclideanLin_eq (hHat + (y : EuclideanSpace ℝ P)) u.2.1
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hcomp_at ⊢
  exact Asymptotics.isLittleO_norm_left.mp
    ((Asymptotics.isLittleO_norm_left.mpr hcomp_at).congr'
      (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl)

private lemma exists_subspace_newton_setup (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat) :
    let V := N.activeDemandZeroSubspace
    let F_V := shiftedSubspaceMap V hHat N.residualMap (shiftedResidual_mem N hhHat.1)
    ∃ (r₀ M : ℝ) (L : ℝ≥0) (J_V : V → V ≃L[ℝ] V),
      0 < r₀ ∧ 0 ≤ M ∧ F_V 0 = 0 ∧
      (∀ y ∈ Metric.closedBall (0 : V) r₀, hHat + (y : EuclideanSpace ℝ P) ∈ N.feasibleSet) ∧
      (∀ y ∈ Metric.closedBall (0 : V) r₀,
        (J_V y : V →L[ℝ] V) = shiftedSubspaceOp V hHat (reducedSubspaceJacCLM N)
          (shiftedJac_mem N hhHat.1) y) ∧
      (∀ y ∈ Metric.closedBall (0 : V) r₀, HasFDerivAt F_V (J_V y : V →L[ℝ] V) y) ∧
      LipschitzOnWith L (fun y ↦ (J_V y : V →L[ℝ] V)) (Metric.closedBall (0 : V) r₀) ∧
      (∀ y ∈ Metric.closedBall (0 : V) r₀, ‖((J_V y).symm : V →L[ℝ] V)‖ ≤ M) := by
  classical
  intro V F_V
  obtain ⟨r₁, hr₁_pos, hball_feas⟩ := exists_feasible_ball_in_activeDemandZeroSubspace N hhHat
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hcball_sub_ball : Metric.closedBall (0 : V) r₀ ⊆ Metric.ball (0 : V) r₁ := fun y hy ↦
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr₁_pos))
  have hcball_feas : ∀ y ∈ Metric.closedBall (0 : V) r₀,
      hHat + (y : EuclideanSpace ℝ P) ∈ N.feasibleSet :=
    fun y hy ↦ hball_feas y (hcball_sub_ball hy)
  obtain ⟨M, hM_nn, hM_feas⟩ := exists_bound_inv_one_sub_reducedJac_on_feasibleSet N
  obtain ⟨L, hL_feas⟩ := N.lipschitzOnWith_reducedJac_of_feasibleSet
  let J_V : V → V ≃L[ℝ] V := fun y ↦
    if hy : hHat + (y : EuclideanSpace ℝ P) ∈ N.feasibleSet then feasibleSubspaceEquiv N hy
    else ContinuousLinearEquiv.refl ℝ V
  have hJ_def : ∀ (y : V) (hfy : hHat + (y : EuclideanSpace ℝ P) ∈ N.feasibleSet),
      J_V y = feasibleSubspaceEquiv N hfy := fun y hfy ↦ by simp only [J_V, hfy, ↓reduceDIte]
  have hJ_eq : ∀ y ∈ Metric.closedBall (0 : V) r₀,
      (J_V y : V →L[ℝ] V) = shiftedSubspaceOp V hHat (reducedSubspaceJacCLM N)
        (shiftedJac_mem N hhHat.1) y := fun y hy ↦ by rw [hJ_def y (hcball_feas y hy)]; ext u; rfl
  have hJ_symm : ∀ y ∈ Metric.closedBall (0 : V) r₀, ∀ w : V,
      (((J_V y).symm w : V) : EuclideanSpace ℝ P) =
        -Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ)
          ((1 - N.reducedJac (hHat + (y : EuclideanSpace ℝ P)))⁻¹) w.1 := fun y hy w ↦ by
    rw [hJ_def y (hcball_feas y hy)]; rfl
  have hF_deriv : ∀ y ∈ Metric.closedBall (0 : V) r₀,
      HasFDerivAt F_V (J_V y : V →L[ℝ] V) y := fun y hy ↦ by
    rw [hJ_eq y hy]
    exact hasFDerivAt_shiftedSubspace_of_ball_feasible N hhHat.1 hball_feas (hcball_sub_ball hy)
  have hG_lip : LipschitzOnWith L (reducedSubspaceJacCLM N)
      ((fun v : V ↦ hHat + (v : EuclideanSpace ℝ P)) '' Metric.closedBall (0 : V) r₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rcases hx₁ with ⟨v₁, hv₁, rfl⟩; rcases hx₂ with ⟨v₂, hv₂, rfl⟩
    have hsub_eq : reducedSubspaceJacCLM N (hHat + (v₁ : EuclideanSpace ℝ P)) -
        reducedSubspaceJacCLM N (hHat + (v₂ : EuclideanSpace ℝ P)) =
        Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ)
            (N.reducedJac (hHat + (v₁ : EuclideanSpace ℝ P))) -
          Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ)
            (N.reducedJac (hHat + (v₂ : EuclideanSpace ℝ P))) := by
      simp only [reducedSubspaceJacCLM, map_sub, map_one]; abel
    rw [dist_eq_norm, hsub_eq, ← dist_eq_norm]
    exact hL_feas.dist_le_mul _ (hcball_feas v₁ hv₁) _ (hcball_feas v₂ hv₂)
  have hJ_lip :
      LipschitzOnWith L (fun y ↦ (J_V y : V →L[ℝ] V)) (Metric.closedBall (0 : V) r₀) := by
    have hsub := lipschitzOnWith_shiftedSubspaceOp (hG := shiftedJac_mem N hhHat.1) hG_lip
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [hJ_eq x hx, hJ_eq y hy]; exact hsub.dist_le_mul x hx y hy
  have hM_bound : ∀ y ∈ Metric.closedBall (0 : V) r₀, ‖((J_V y).symm : V →L[ℝ] V)‖ ≤ M := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun w ↦ ?_
    rw [← Submodule.norm_coe, ContinuousLinearEquiv.coe_coe, hJ_symm y hy w, norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ w.1).trans
      (mul_le_mul_of_nonneg_right (hM_feas _ (hcball_feas y hy)) (norm_nonneg w))
  have hroot : F_V 0 = 0 := by
    rw [shiftedSubspaceMap_eq_zero_iff, ZeroMemClass.coe_zero, add_zero]
    exact (N.isLogitSUE_iff_residualMap_eq_zero hhHat.1).mp hhHat
  exact ⟨r₀, M, L, J_V, hr₀_pos, hM_nn, hroot, hcball_feas, hJ_eq, hF_deriv, hJ_lip, hM_bound⟩

private lemma inexactResidual_subspace_bridge (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : hHat ∈ N.feasibleSet)
    (v δ : N.activeDemandZeroSubspace) (η : ℝ) :
    ‖(1 - N.reducedJac (hHat + (v : EuclideanSpace ℝ P))).toEuclideanLin δ.1 -
        N.residualMap (hHat + (v : EuclideanSpace ℝ P))‖ ≤
      η * ‖N.residualMap (hHat + (v : EuclideanSpace ℝ P))‖ ↔
    IsInexactNewtonStep
      (shiftedSubspaceOp N.activeDemandZeroSubspace hHat (reducedSubspaceJacCLM N)
        (shiftedJac_mem N hhHat))
      (shiftedSubspaceMap N.activeDemandZeroSubspace hHat N.residualMap
        (shiftedResidual_mem N hhHat))
      η v δ := by
  rw [← isInexactNewtonStep_shiftedSubspace_iff]
  have hnorm_eq : ‖reducedSubspaceJacCLM N (hHat + (v : EuclideanSpace ℝ P)) δ.1 +
      N.residualMap (hHat + (v : EuclideanSpace ℝ P))‖ =
      ‖(1 - N.reducedJac (hHat + (v : EuclideanSpace ℝ P))).toEuclideanLin δ.1 -
        N.residualMap (hHat + (v : EuclideanSpace ℝ P))‖ := by
    rw [reducedSubspaceJacCLM, Matrix.toEuclideanCLM_apply,
      show N.reducedJac (hHat + (v : EuclideanSpace ℝ P)) - 1 =
        -(1 - N.reducedJac (hHat + (v : EuclideanSpace ℝ P))) by abel,
      map_neg, LinearMap.neg_apply, ← norm_neg]
    congr 1; abel
  rw [hnorm_eq]

/-- Unified convergence basin for single steps and trajectories of adaptive inexact Newton updates
in `N.activeDemandZeroSubspace` around a logit SUE `hHat`. -/
theorem adaptiveInexactNewton_basin_core (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat)
    {η_tol ν₁ ν₂ : ℝ} (hη : 0 ≤ η_tol) (hν₁ : ν₁ < 1) (hν₂ : 0 < ν₂) :
    ∃ δ > 0, ∃ C_quad ≥ 0,
      (∀ h ∈ N.feasibleSet ∩ Metric.closedBall hHat δ, ∀ d ∈ N.activeDemandZeroSubspace,
        ‖(1 - N.reducedJac h).toEuclideanLin d - N.residualMap h‖ ≤
          min η_tol (ν₂ * ‖N.residualMap h‖) * ‖N.residualMap h‖ →
        h + d ∈ N.feasibleSet ∧ h + d ∈ Metric.closedBall hHat δ ∧
          ‖(h + d) - hHat‖ ≤ C_quad * ‖h - hHat‖ ^ 2 ∧
          ‖N.residualMap (h + d)‖ ≤ (1 - ν₁) * ‖N.residualMap h‖) ∧
      (∀ h : ℕ → EuclideanSpace ℝ P,
        h 0 ∈ N.feasibleSet ∩ Metric.closedBall hHat δ →
        (∀ k : ℕ, h k ∈ N.feasibleSet →
          h (k + 1) - h k ∈ N.activeDemandZeroSubspace ∧
            ‖(1 - N.reducedJac (h k)).toEuclideanLin (h (k + 1) - h k) -
                N.residualMap (h k)‖ ≤
              min η_tol (ν₂ * ‖N.residualMap (h k)‖) * ‖N.residualMap (h k)‖) →
        (∀ k : ℕ, h k ∈ N.feasibleSet ∧ h k ∈ Metric.closedBall hHat δ) ∧
          (∀ k : ℕ, ‖h (k + 1) - hHat‖ ≤ C_quad * ‖h k - hHat‖ ^ 2) ∧
          (∀ k : ℕ, ‖N.residualMap (h (k + 1))‖ ≤ (1 - ν₁) * ‖N.residualMap (h k)‖) ∧
          Tendsto h atTop (𝓝 hHat) ∧ Optimization.ConvergesQSuperlinearlyTo h hHat) := by
  classical
  let V := N.activeDemandZeroSubspace
  let F_V := shiftedSubspaceMap V hHat N.residualMap (shiftedResidual_mem N hhHat.1)
  obtain ⟨r₀, M, L, J_V, hr₀_pos, _, hroot, hcball_feas, hJ_eq, hF_deriv, hJ_lip, hM_bound⟩ :=
    exists_subspace_newton_setup N hhHat
  obtain ⟨δ₁, hδ₁_pos, C_quad, hC_nn, hquad_thm⟩ :=
    adaptiveInexactNewton_quadratic_convergence hr₀_pos hη hν₂ hroot hF_deriv hJ_lip hM_bound
  obtain ⟨δ₂, hδ₂_pos, hdec_thm⟩ :=
    exists_closedBall_adaptiveInexactNewton_residual_decrease
      hr₀_pos hη hν₁ hν₂ hroot hF_deriv hJ_lip hM_bound
  let δ : ℝ := min (min δ₁ δ₂) (min r₀ (1 / (2 * (C_quad + 1))))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hr₀_pos (div_pos one_pos (by positivity)))
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_δ₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hCδ_half : C_quad * δ ≤ 1 / 2 := by
    have hδ_inv : δ ≤ 1 / (2 * (C_quad + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      C_quad * δ ≤ C_quad * (1 / (2 * (C_quad + 1))) := mul_le_mul_of_nonneg_left hδ_inv hC_nn
      _ = C_quad / (2 * (C_quad + 1)) := by ring
      _ ≤ (C_quad + 1) / (2 * (C_quad + 1)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp
  have htraj : ∀ h : ℕ → EuclideanSpace ℝ P,
      h 0 ∈ N.feasibleSet ∩ Metric.closedBall hHat δ →
      (∀ k : ℕ, h k ∈ N.feasibleSet →
        h (k + 1) - h k ∈ V ∧
          ‖(1 - N.reducedJac (h k)).toEuclideanLin (h (k + 1) - h k) - N.residualMap (h k)‖ ≤
            min η_tol (ν₂ * ‖N.residualMap (h k)‖) * ‖N.residualMap (h k)‖) →
      (∀ k : ℕ, h k ∈ N.feasibleSet ∧ h k ∈ Metric.closedBall hHat δ) ∧
        (∀ k : ℕ, ‖h (k + 1) - hHat‖ ≤ C_quad * ‖h k - hHat‖ ^ 2) ∧
        (∀ k : ℕ, ‖N.residualMap (h (k + 1))‖ ≤ (1 - ν₁) * ‖N.residualMap (h k)‖) ∧
        Tendsto h atTop (𝓝 hHat) ∧ Optimization.ConvergesQSuperlinearlyTo h hHat := by
    intro h ⟨hh0_feas, hh0_ball⟩ hstep
    let w0 : V := ⟨h 0 - hHat, N.sub_mem_activeDemandZeroSubspace hh0_feas hhHat.1⟩
    let stepW : ℕ → V → V := fun m wm ↦
      if hm : wm ∈ Metric.closedBall (0 : V) r₀ ∧ h m = hHat + (wm : EuclideanSpace ℝ P) then
        wm + ⟨h (m + 1) - h m, (hstep m (hm.2 ▸ hcball_feas wm hm.1)).1⟩
      else wm - (J_V wm).symm (F_V wm)
    obtain ⟨w, hw0_eq, hw_succ_def⟩ :
        ∃ w : ℕ → V, w 0 = w0 ∧ ∀ m : ℕ, w (m + 1) = stepW m (w m) :=
      ⟨fun k ↦ Nat.recOn k w0 stepW, rfl, fun _ ↦ rfl⟩
    have hw0_δ : ‖w 0 - 0‖ ≤ δ := by
      rw [hw0_eq, sub_zero, ← Submodule.norm_coe]; exact Metric.mem_closedBall.mp hh0_ball
    have hw0_δ₁ : w 0 ∈ Metric.closedBall (0 : V) δ₁ :=
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw0_δ.trans hδ_le_δ₁)
    have hw_inexact : ∀ k : ℕ,
        IsInexactNewtonStep (fun y ↦ (J_V y : V →L[ℝ] V)) F_V
          (min η_tol (ν₂ * ‖F_V (w k)‖)) (w k) (w (k + 1) - w k) := by
      intro k
      by_cases hk : w k ∈ Metric.closedBall (0 : V) r₀ ∧
          h k = hHat + ((w k : V) : EuclideanSpace ℝ P)
      · let dk : V := ⟨h (k + 1) - h k, (hstep k (hk.2 ▸ hcball_feas (w k) hk.1)).1⟩
        have hdef : w (k + 1) = w k + dk := by
          rw [hw_succ_def k]; exact dite_eq_left_of_eq_true (eq_true hk)
        have hdiff_eq : w (k + 1) - w k = dk := by rw [hdef, add_sub_cancel_left]
        have hbnd : ‖(1 - N.reducedJac (hHat + ((w k : V) : EuclideanSpace ℝ P))).toEuclideanLin
              dk.1 - N.residualMap (hHat + ((w k : V) : EuclideanSpace ℝ P))‖ ≤
            min η_tol (ν₂ * ‖N.residualMap (hHat + ((w k : V) : EuclideanSpace ℝ P))‖) *
              ‖N.residualMap (hHat + ((w k : V) : EuclideanSpace ℝ P))‖ := by
          change ‖(1 - N.reducedJac _).toEuclideanLin (h (k + 1) - h k) - _‖ ≤ _
          rw [← hk.2]; exact (hstep k (hk.2 ▸ hcball_feas (w k) hk.1)).2
        have hsub_step := (inexactResidual_subspace_bridge N hhHat.1 (w k) dk
          (min η_tol (ν₂ * ‖N.residualMap (hHat + ((w k : V) : EuclideanSpace ℝ P))‖))).mp hbnd
        rw [isInexactNewtonStep_iff, hdiff_eq, hJ_eq (w k) hk.1]
        simpa only [isInexactNewtonStep_iff, F_V, norm_shiftedSubspaceMap] using hsub_step
      · have hdef : w (k + 1) = w k - (J_V (w k)).symm (F_V (w k)) := by
          rw [hw_succ_def k]; exact dite_eq_right_of_eq_false (eq_false hk)
        have hdiff_eq : w (k + 1) - w k = -(J_V (w k)).symm (F_V (w k)) := by rw [hdef]; abel
        rw [isInexactNewtonStep_iff, hdiff_eq, map_neg, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, neg_add_cancel, norm_zero]
        exact mul_nonneg (le_min hη (mul_nonneg hν₂.le (norm_nonneg _))) (norm_nonneg _)
    rcases hquad_thm w hw0_δ₁ hw_inexact with ⟨hw_balls, hw_quad, -, hw_lim, hw_sup⟩
    have hw_eq_h : ∀ k : ℕ, h k = hHat + ((w k : V) : EuclideanSpace ℝ P) := by
      intro k
      induction k with
      | zero => rw [hw0_eq]; change h 0 = hHat + (h 0 - hHat); abel
      | succ k ih =>
        have hk_cond : w k ∈ Metric.closedBall (0 : V) r₀ ∧
            h k = hHat + ((w k : V) : EuclideanSpace ℝ P) := ⟨(hw_balls k).2, ih⟩
        have hdef : w (k + 1) =
            w k + ⟨h (k + 1) - h k, (hstep k (hk_cond.2 ▸ hcball_feas (w k) hk_cond.1)).1⟩ := by
          rw [hw_succ_def k]; exact dite_eq_left_of_eq_true (eq_true hk_cond)
        calc
          h (k + 1) = h k + (h (k + 1) - h k) := by abel
          _ = hHat + (((w k : V) : EuclideanSpace ℝ P) + (h (k + 1) - h k)) := by
                rw [ih, add_assoc]
          _ = hHat + ((w (k + 1) : V) : EuclideanSpace ℝ P) := by rw [hdef, Submodule.coe_add]
    have hw_in_δ : ∀ k : ℕ, ‖w k - 0‖ ≤ δ := by
      intro k
      induction k with
      | zero => exact hw0_δ
      | succ k ih =>
        have hC_wk : C_quad * ‖w k - 0‖ ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left ih hC_nn).trans hCδ_half
        calc
          ‖w (k + 1) - 0‖ ≤ C_quad * ‖w k - 0‖ ^ 2 := hw_quad k
          _ = (C_quad * ‖w k - 0‖) * ‖w k - 0‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖w k - 0‖ := mul_le_mul_of_nonneg_right hC_wk (norm_nonneg _)
          _ ≤ δ := by linarith [norm_nonneg (w k - 0)]
    have hnorm_sub : ∀ k : ℕ, ‖h k - hHat‖ = ‖w k - 0‖ := fun k ↦ by
      rw [hw_eq_h k, add_sub_cancel_left, sub_zero, Submodule.norm_coe]
    have hh_feas_ball : ∀ k : ℕ, h k ∈ N.feasibleSet ∧ h k ∈ Metric.closedBall hHat δ := fun k ↦
      ⟨by rw [hw_eq_h k]; exact hcball_feas (w k) (hw_balls k).2,
        by rw [Metric.mem_closedBall, dist_eq_norm, hnorm_sub k]; exact hw_in_δ k⟩
    have hh_quad : ∀ k : ℕ, ‖h (k + 1) - hHat‖ ≤ C_quad * ‖h k - hHat‖ ^ 2 := fun k ↦ by
      rw [hnorm_sub (k + 1), hnorm_sub k]; exact hw_quad k
    have hh_armijo : ∀ k : ℕ,
        ‖N.residualMap (h (k + 1))‖ ≤ (1 - ν₁) * ‖N.residualMap (h k)‖ := fun k ↦ by
      have hwk_δ₂ : w k ∈ Metric.closedBall (0 : V) δ₂ :=
        Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hw_in_δ k).trans hδ_le_δ₂)
      have hdec := hdec_thm (w k) hwk_δ₂ (w (k + 1) - w k) (hw_inexact k)
      rw [add_sub_cancel] at hdec
      simpa only [F_V, norm_shiftedSubspaceMap, ← hw_eq_h (k + 1), ← hw_eq_h k] using hdec
    have hh_lim : Tendsto h atTop (𝓝 hHat) := by
      have hsub_cont : Continuous (fun v : V ↦ hHat + (v : EuclideanSpace ℝ P)) :=
        continuous_const.add V.subtypeL.continuous
      have hlim0 := (hsub_cont.tendsto 0).comp hw_lim
      rw [ZeroMemClass.coe_zero, add_zero] at hlim0
      exact hlim0.congr fun k ↦ (hw_eq_h k).symm
    have hh_sup : Optimization.ConvergesQSuperlinearlyTo h hHat := by
      rw [Optimization.convergesQSuperlinearlyTo_iff]; intro r hr
      exact (Optimization.convergesQSuperlinearlyTo_iff.mp hw_sup r hr).mono fun k hk ↦ by
        simpa only [dist_eq_norm, hnorm_sub (k + 1), hnorm_sub k] using hk
    exact ⟨hh_feas_ball, hh_quad, hh_armijo, hh_lim, hh_sup⟩
  refine ⟨δ, hδ_pos, C_quad, hC_nn, fun h ⟨hh_feas, hh_ball⟩ d hd_mem hd_res ↦ ?_, htraj⟩
  let hSeq : ℕ → EuclideanSpace ℝ P := fun k ↦ Nat.casesOn k h (N.reducedNewtonIter (h + d))
  have hSeq_step : ∀ k : ℕ, hSeq k ∈ N.feasibleSet →
      hSeq (k + 1) - hSeq k ∈ V ∧
        ‖(1 - N.reducedJac (hSeq k)).toEuclideanLin (hSeq (k + 1) - hSeq k) -
            N.residualMap (hSeq k)‖ ≤
          min η_tol (ν₂ * ‖N.residualMap (hSeq k)‖) * ‖N.residualMap (hSeq k)‖ := by
    intro k hk_feas
    cases k with
    | zero =>
      change (h + d) - h ∈ V ∧
        ‖(1 - N.reducedJac h).toEuclideanLin ((h + d) - h) - N.residualMap h‖ ≤ _
      rw [add_sub_cancel_left]; exact ⟨hd_mem, hd_res⟩
    | succ m =>
      change (hSeq (m + 1) + N.reducedNewtonStep (hSeq (m + 1))) - hSeq (m + 1) ∈ V ∧
        ‖(1 - N.reducedJac (hSeq (m + 1))).toEuclideanLin
          ((hSeq (m + 1) + N.reducedNewtonStep (hSeq (m + 1))) - hSeq (m + 1)) - _‖ ≤ _
      rw [add_sub_cancel_left]; exact N.exact_step_forcing_le hk_feas hη hν₂.le
  rcases htraj hSeq ⟨hh_feas, hh_ball⟩ hSeq_step with ⟨hfb, hqd, harm, -, -⟩
  exact ⟨(hfb 1).1, (hfb 1).2, hqd 0, harm 0⟩

/-- Uniform local Armijo sufficient residual decrease and projection-free feasibility for adaptive
inexact Newton steps in `N.activeDemandZeroSubspace` under `0 ≤ η_tol`, `ν₁ < 1`, and `0 < ν₂`. -/
theorem exists_closedBall_adaptiveInexactNewton_armijo (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat)
    {η_tol ν₁ ν₂ : ℝ} (hη : 0 ≤ η_tol) (hν₁ : ν₁ < 1) (hν₂ : 0 < ν₂) :
    ∃ δ > 0, ∀ h ∈ N.feasibleSet ∩ Metric.closedBall hHat δ,
      ∀ d ∈ N.activeDemandZeroSubspace,
        ‖(1 - N.reducedJac h).toEuclideanLin d - N.residualMap h‖ ≤
          min η_tol (ν₂ * ‖N.residualMap h‖) * ‖N.residualMap h‖ →
        h + d ∈ N.feasibleSet ∧ ‖N.residualMap (h + d)‖ ≤ (1 - ν₁) * ‖N.residualMap h‖ := by
  obtain ⟨δ, hδ, _, _, hsingle, -⟩ := N.adaptiveInexactNewton_basin_core hhHat hη hν₁ hν₂
  exact ⟨δ, hδ, fun h hh d hd_mem hd_res ↦
    ⟨(hsingle h hh d hd_mem hd_res).1, (hsingle h hh d hd_mem hd_res).2.2.2⟩⟩

/-- Uniform local Armijo sufficient residual decrease and projection-free feasibility for the
exact reduced Newton step `N.reducedNewtonStep` for any `ν₁ < 1` (in particular `ν₁ ∈ (0, 1)`). -/
theorem exists_closedBall_reducedNewtonStep_armijo (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat) {ν₁ : ℝ} (hν₁ : ν₁ < 1) :
    ∃ δ > 0, ∀ h ∈ N.feasibleSet ∩ Metric.closedBall hHat δ,
      h + N.reducedNewtonStep h ∈ N.feasibleSet ∧
        ‖N.residualMap (h + N.reducedNewtonStep h)‖ ≤ (1 - ν₁) * ‖N.residualMap h‖ := by
  obtain ⟨δ, hδ, harm⟩ := N.exists_closedBall_adaptiveInexactNewton_armijo hhHat
    (η_tol := 0) (ν₂ := 1) le_rfl hν₁ one_pos
  exact ⟨δ, hδ, fun h hh ↦ harm h hh (N.reducedNewtonStep h)
    (N.exact_step_forcing_le hh.1 le_rfl zero_le_one).1
    (N.exact_step_forcing_le hh.1 le_rfl zero_le_one).2⟩

/-- Projection-free local feasibility of `N.reducedNewtonStep` around a logit SUE `hHat`. -/
theorem exists_closedBall_reducedNewtonStep_feasible (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat) :
    ∃ r > 0, ∀ h ∈ N.feasibleSet ∩ Metric.closedBall hHat r,
      h + N.reducedNewtonStep h ∈ N.feasibleSet := by
  obtain ⟨r, hr, harm⟩ := N.exists_closedBall_reducedNewtonStep_armijo hhHat
    (ν₁ := 1 / 2) (by norm_num)
  exact ⟨r, hr, fun h hh ↦ (harm h hh).1⟩

/-- Local Q-quadratic and Q-superlinear convergence of adaptive inexact Newton trajectories on
`N.feasibleSet` under forcing tolerance `η_k = min η_tol (ν₂ * ‖N.residualMap (h k)‖)`. -/
theorem adaptiveInexactNewton_local_quadratic_convergence (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat)
    {η_tol ν₂ : ℝ} (hη : 0 ≤ η_tol) (hν₂ : 0 < ν₂) :
    ∃ δ > 0, ∃ C_quad ≥ 0,
      ∀ h : ℕ → EuclideanSpace ℝ P,
        h 0 ∈ N.feasibleSet ∩ Metric.closedBall hHat δ →
        (∀ k : ℕ, h k ∈ N.feasibleSet →
          h (k + 1) - h k ∈ N.activeDemandZeroSubspace ∧
            ‖(1 - N.reducedJac (h k)).toEuclideanLin (h (k + 1) - h k) -
                N.residualMap (h k)‖ ≤
              min η_tol (ν₂ * ‖N.residualMap (h k)‖) * ‖N.residualMap (h k)‖) →
        (∀ k : ℕ, h k ∈ N.feasibleSet ∧ h k ∈ Metric.closedBall hHat δ) ∧
          (∀ k : ℕ, ‖h (k + 1) - hHat‖ ≤ C_quad * ‖h k - hHat‖ ^ 2) ∧
          Tendsto h atTop (𝓝 hHat) ∧
          Optimization.ConvergesQSuperlinearlyTo h hHat := by
  obtain ⟨δ, hδ, C_quad, hC, -, htraj⟩ :=
    N.adaptiveInexactNewton_basin_core hhHat hη (ν₁ := 1 / 2) (by norm_num) hν₂
  refine ⟨δ, hδ, C_quad, hC, fun h hh0 hstep ↦ ?_⟩
  rcases htraj h hh0 hstep with ⟨hfb, hqd, -, hlim, hsup⟩
  exact ⟨hfb, hqd, hlim, hsup⟩

/-- Local feasibility, Q-quadratic error bound, topological convergence, and Q-superlinear
convergence of the exact reduced Newton iteration `N.reducedNewtonIter` (`η = 0`). -/
theorem reducedNewtonIter_quadratic_convergence (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat) :
    ∃ δ > 0, ∃ C_quad ≥ 0,
      ∀ h₀ ∈ N.feasibleSet ∩ Metric.closedBall hHat δ,
        let h := N.reducedNewtonIter h₀
        (∀ k : ℕ, h k ∈ N.feasibleSet ∧ h k ∈ Metric.closedBall hHat δ) ∧
          (∀ k : ℕ, ‖h (k + 1) - hHat‖ ≤ C_quad * ‖h k - hHat‖ ^ 2) ∧
          Tendsto h atTop (𝓝 hHat) ∧
          Optimization.ConvergesQSuperlinearlyTo h hHat := by
  obtain ⟨δ, hδ, C_quad, hC, htraj⟩ :=
    N.adaptiveInexactNewton_local_quadratic_convergence hhHat (η_tol := 0) (ν₂ := 1)
      le_rfl one_pos
  refine ⟨δ, hδ, C_quad, hC, fun h₀ hh₀ ↦ htraj (N.reducedNewtonIter h₀) hh₀ fun k hk ↦ ?_⟩
  rw [reducedNewtonIter_succ, add_sub_cancel_left]
  exact N.exact_step_forcing_le hk le_rfl zero_le_one

/-- Combined exact reduced Newton convergence basin: feasibility, Armijo decrease, Q-quadratic
error bound, and Q-superlinear convergence of `N.reducedNewtonIter` for any `ν₁ < 1`. -/
theorem exists_closedBall_reducedNewton_basin (N : LogitNetwork L OD P)
    {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat) {ν₁ : ℝ} (hν₁ : ν₁ < 1) :
    ∃ δ > 0, ∃ C_quad ≥ 0,
      ∀ h₀ ∈ N.feasibleSet ∩ Metric.closedBall hHat δ,
        let h := N.reducedNewtonIter h₀
        (∀ k : ℕ, h k ∈ N.feasibleSet ∧ h k ∈ Metric.closedBall hHat δ) ∧
          (∀ k : ℕ, ‖h (k + 1) - hHat‖ ≤ C_quad * ‖h k - hHat‖ ^ 2) ∧
          (∀ k : ℕ, ‖N.residualMap (h (k + 1))‖ ≤ (1 - ν₁) * ‖N.residualMap (h k)‖) ∧
          Tendsto h atTop (𝓝 hHat) ∧
          Optimization.ConvergesQSuperlinearlyTo h hHat := by
  obtain ⟨δ, hδ, C_quad, hC, -, htraj⟩ :=
    N.adaptiveInexactNewton_basin_core hhHat (η_tol := 0) (ν₂ := 1) le_rfl hν₁ one_pos
  refine ⟨δ, hδ, C_quad, hC, fun h₀ hh₀ ↦ htraj (N.reducedNewtonIter h₀) hh₀ fun k hk ↦ ?_⟩
  rw [reducedNewtonIter_succ, add_sub_cancel_left]
  exact N.exact_step_forcing_le hk le_rfl zero_le_one

end Papers.arxiv_2605_21843.LogitNetwork
