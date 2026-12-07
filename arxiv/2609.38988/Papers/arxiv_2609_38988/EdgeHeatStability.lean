module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratibha Bhandari, Soumyendu Raha,
   "Community Detection using the Edge Laplacian Dynamics vis-a-vis Ricci Flow",
   arXiv:2609.38988v1, https://arxiv.org/abs/2609.38988v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2609_38988.DiscreteCalculusAndCurvature
public import Papers.arxiv_2609_38988.EdgeLaplacian
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.ODE.GeometricFlowDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Edge Heat Semigroup, Repaired Spectral Stability, and Algorithm 1

Formalization under standard Lean axioms of Section 4.4 (contraction semigroup generation,
spectral-gap exponential stability on `ker(L)ᗮ`, and curvature-free stability), Algorithm 1
(inverse-weight initialization, explicit Euler stability under `h * λ_max ≤ 2`, weight update and
max-normalization, and edge thresholding), and compiling Section 4.4 discrepancy counterexamples
from *Community Detection using the Edge Laplacian Dynamics vis-a-vis Ricci Flow*
(`arXiv:2609.38988v1`); see `AdjustedRandIndex` for Section 5.

## Main declarations

- **Semigroup generation**: `edgeLaplacianContractionSemigroup`,
  `edgeLaplacianContractionSemigroup_realOperator`, `edgeLaplacianContractionSemigroup_generator`,
  `isDissipative_generator_edgeLaplacian`, `isMDissipative_generator_edgeLaplacian`,
  `eq_contractionSemigroup_of_generator_eq` (in `Papers.arxiv_2609_38988`).
- **Spectral gap and stability**: `posEigenvalueSet`, `minPosEigenvalue`, `minPosEigenvalue_pos`,
  `minPosEigenvalue_mul_norm_sq_le_inner`, `mem_orthogonal_ker_of_hasDerivAt`,
  `norm_le_exp_neg_minPosEigenvalue_of_hasDerivAt`, `norm_semigroup_le_exp_neg_minPosEigenvalue`,
  `minPosEigenvalue_eq_eigenvalues₀`, `secondSmallestEigenvalue_eq_minPosEigenvalue_iff`,
  `norm_le_exp_neg_secondSmallestEigenvalue_of_finrank_ker_eq_one`,
  `exists_curvatureFree_stability_witness`.
- **Algorithm 1**: `algoInitInvEdgeWeights`, `algoInitPerturbation`, `eulerStepCLM`, `eulerStep`,
  `opNorm_eulerStepCLM_le_one`, `opNorm_eulerStepCLM_le_one_of_lt_two_div`, `algoUpdateWeights`,
  `algoNormalizeWeights`, `thresholdGraph`.
- **Section 4.4 discrepancy witnesses**: `pathThree_counterexample_errata`,
  `kFour_counterexample_errata`.

## Source correspondence

- Section 4.4 (`main.tex`, lines 468--501): semigroup generation, spectral gap decay on `ker(L)ᗮ`,
  and curvature-free stability contrast.
- Algorithm 1 (`main.tex`, lines 503--540): weight initialization, Euler perturbation step with
  `0 < h < 2 / λ_max(L)`, weight update, normalization, and thresholding.
- Section 5 (`main.tex`, lines 573--578): Adjusted Rand Index (formalized in
  `AdjustedRandIndex.lean`).

## Formalization Notes

In `main.tex` lines 472 and 481 of `arXiv:2609.38988v1`, the paper writes the spectrum of `L` in
ascending order as `0 = λ₁ ≤ λ₂ ≤ ... ≤ λ_|E|` and bounds solutions in `ker(L)ᗮ` by
`‖u(t)‖₂ ≤ exp (-λ₂ t) ‖u(0)‖₂`, where `λ₂` is intended to denote the smallest positive
eigenvalue. The formalization makes `[Nonempty G.edgeSet]` explicit so that `L` admits at least one
positive eigenvalue (`minPosEigenvalue_pos`; when `E = ∅`, `ℓ_h^2(E) = {0}` is trivial), and proves
in `secondSmallestEigenvalue_eq_minPosEigenvalue_iff` that for `2 ≤ |E|` the second-smallest
eigenvalue `λ₂` equals `minPosEigenvalue` (with `λ₁ = 0`) if and only if `dim ker(L) = 1`. Two
finite connected graphs with unit weights exhibit the remaining regimes:
- On `P₃` (`2` edges), `ker(L) = ⊥` and the eigenvalues of `L` are `1` and `3`, so `λ₁ = 1 ≠ 0`
  and `λ₂ = 3`; the eigenmode for `1` lies in `ker(L)ᗮ` and has
  `‖u(t)‖ = exp (-t) > exp (-3 t) ‖u(0)‖` for `t > 0` (`pathThree_counterexample_errata`).
- On `K₄` (`6` edges), `dim ker(L) = 3`, so `λ₁ = λ₂ = λ₃ = 0` (`kFour_counterexample_errata`).
-/

public section

noncomputable section

open Finset Matrix NormedSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_38988

/-! ### 1. Contraction Semigroup Generated by `-L` (Section 4.4) -/

section SemigroupGeneration

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (o : (Graph.ofSimpleGraph G).Orientation)

/-- The strongly continuous contraction semigroup on `EuclideanSpace ℝ G.edgeSet` generated by
`-edgeLaplacianCLM G o wV wE` for nonnegative vertex weights `wV`. -/
def edgeLaplacianContractionSemigroup {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v) (wE : G.edgeSet → ℝ) :
    TauCeti.Semigroups.ContractionSemigroup (EuclideanSpace ℝ G.edgeSet) where
  toStronglyContinuousSemigroup :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (-edgeLaplacianCLM G o wV wE)
  contracting t := by
    change ‖TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded
      (-edgeLaplacianCLM G o wV wE) t‖ ≤ 1
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply, edgeLaplacianCLM_def,
      ← map_neg, ← Matrix.toEuclideanCLM_exp_smul]
    exact (isDissipative_neg_edgeLaplacian G o hwV wE).norm_toEuclideanCLM_exp_smul_le_one
      t.coe_nonneg

/-- Unfolding characterization of `edgeLaplacianContractionSemigroup`. -/
theorem edgeLaplacianContractionSemigroup_def {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) :
    (edgeLaplacianContractionSemigroup G o hwV wE).toStronglyContinuousSemigroup =
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (-edgeLaplacianCLM G o wV wE) := by
  rw [edgeLaplacianContractionSemigroup]

/-- Evaluation of `edgeLaplacianContractionSemigroup` at `t : ℝ≥0`. -/
@[simp, grind =]
theorem edgeLaplacianContractionSemigroup_apply {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) (t : ℝ≥0) :
    edgeLaplacianContractionSemigroup G o hwV wE t =
      NormedSpace.exp ((t : ℝ) • (-edgeLaplacianCLM G o wV wE)) := by
  rw [← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    edgeLaplacianContractionSemigroup_def,
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply]

/-- For `0 ≤ t`, the real-time operator equals `NormedSpace.exp (t • (-edgeLaplacianCLM ...))`.
-/
theorem edgeLaplacianContractionSemigroup_realOperator {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (edgeLaplacianContractionSemigroup G o hwV wE).realOperator t =
      NormedSpace.exp (t • (-edgeLaplacianCLM G o wV wE)) := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    edgeLaplacianContractionSemigroup_apply, Real.coe_toNNReal t ht]

/-- Pointwise evaluation of `edgeLaplacianContractionSemigroup.realOperator` at `t ≥ 0`. -/
theorem edgeLaplacianContractionSemigroup_realOperator_apply {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) {t : ℝ} (ht : 0 ≤ t) (u₀ : EuclideanSpace ℝ G.edgeSet) :
    (edgeLaplacianContractionSemigroup G o hwV wE).realOperator t u₀ =
      NormedSpace.exp (t • (-edgeLaplacianCLM G o wV wE)) u₀ := by
  rw [edgeLaplacianContractionSemigroup_realOperator G o hwV wE ht]

/-- The generator domain of `edgeLaplacianContractionSemigroup` is `⊤`. -/
@[simp]
theorem edgeLaplacianContractionSemigroup_domain {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) :
    (edgeLaplacianContractionSemigroup G o hwV wE).toStronglyContinuousSemigroup.domain = ⊤ :=
  (edgeLaplacianContractionSemigroup_def G o hwV wE) ▸
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_domain_eq_top _

/-- The infinitesimal generator of `edgeLaplacianContractionSemigroup` is `-edgeLaplacianCLM`. -/
@[simp]
theorem edgeLaplacianContractionSemigroup_generator {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) :
    (edgeLaplacianContractionSemigroup G o hwV wE).toStronglyContinuousSemigroup.generator =
      ((-edgeLaplacianCLM G o wV wE :
        EuclideanSpace ℝ G.edgeSet →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet).toPMap ⊤) :=
  (edgeLaplacianContractionSemigroup_def G o hwV wE) ▸
    TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator _

/-- The infinitesimal generator of `edgeLaplacianContractionSemigroup` is dissipative. -/
theorem isDissipative_generator_edgeLaplacian {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) :
    TauCeti.Semigroups.IsDissipative
      (edgeLaplacianContractionSemigroup G o hwV wE).toStronglyContinuousSemigroup.generator :=
  (edgeLaplacianContractionSemigroup G o hwV wE).isDissipative_generator

/-- The infinitesimal generator of `edgeLaplacianContractionSemigroup` is m-dissipative. -/
theorem isMDissipative_generator_edgeLaplacian {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) :
    TauCeti.Semigroups.IsMDissipative
      (edgeLaplacianContractionSemigroup G o hwV wE).toStronglyContinuousSemigroup.generator :=
  (edgeLaplacianContractionSemigroup G o hwV wE).isMDissipative_generator

/-- Uniqueness of the C₀-semigroup generated by `-edgeLaplacianCLM G o wV wE`. -/
theorem eq_edgeLaplacianContractionSemigroup_of_generator_eq {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ)
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup (EuclideanSpace ℝ G.edgeSet)}
    (hgen : S.generator = ((-edgeLaplacianCLM G o wV wE :
      EuclideanSpace ℝ G.edgeSet →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet).toPMap ⊤)) :
    S = (edgeLaplacianContractionSemigroup G o hwV wE).toStronglyContinuousSemigroup := by
  rw [edgeLaplacianContractionSemigroup_def]
  exact TauCeti.Semigroups.StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq _ hgen

/-- Uniqueness of the contraction semigroup generated by `-edgeLaplacianCLM G o wV wE`. -/
theorem eq_contractionSemigroup_of_generator_eq {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ)
    {S : TauCeti.Semigroups.ContractionSemigroup (EuclideanSpace ℝ G.edgeSet)}
    (hgen : S.toStronglyContinuousSemigroup.generator = ((-edgeLaplacianCLM G o wV wE :
      EuclideanSpace ℝ G.edgeSet →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet).toPMap ⊤)) :
    S = edgeLaplacianContractionSemigroup G o hwV wE :=
  TauCeti.Semigroups.ContractionSemigroup.eq_of_generator_eq
    (hgen.trans (edgeLaplacianContractionSemigroup_generator G o hwV wE).symm)

/-- Every orbit `t ↦ S.realOperator t u₀` solves `du/dt = -L u` on `(0, ∞)`. -/
theorem hasDerivAt_edgeLaplacianContractionSemigroup_realOperator {wV : V → ℝ}
    (hwV : ∀ v, 0 ≤ wV v) (wE : G.edgeSet → ℝ) (u₀ : EuclideanSpace ℝ G.edgeSet) {t : ℝ}
    (ht : t ∈ Set.Ioi 0) :
    HasDerivAt
      (fun s : ℝ ↦ (edgeLaplacianContractionSemigroup G o hwV wE).realOperator s u₀)
      (-edgeLaplacianCLM G o wV wE
        ((edgeLaplacianContractionSemigroup G o hwV wE).realOperator t u₀)) t := by
  let A := -edgeLaplacianCLM G o wV wE
  have hd : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) u₀) (A (NormedSpace.exp (t • A) u₀))
      t := by
    have h1 := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t u₀)
    rw [ContinuousLinearMap.mul_def] at h1; simpa [ContinuousLinearMap.comp_apply] using h1
  have heq : ∀ᶠ s in 𝓝 t, (edgeLaplacianContractionSemigroup G o hwV wE).realOperator s u₀ =
      NormedSpace.exp (s • A) u₀ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact edgeLaplacianContractionSemigroup_realOperator_apply G o hwV wE (le_of_lt hs) u₀
  rw [edgeLaplacianContractionSemigroup_realOperator_apply G o hwV wE (le_of_lt ht) u₀]
  exact hd.congr_of_eventuallyEq heq

end SemigroupGeneration

/-! ### 2. Spectral Gap and Exponential Stability on `ker(L)ᗮ` (Section 4.4) -/

section SpectralGapStability

private lemma orientation_tail_val_ne_head_val {V : Type*} (G : SimpleGraph V)
    (o : (Graph.ofSimpleGraph G).Orientation) (e : G.edgeSet) :
    (o.tail e).1 ≠ (o.head e).1 := fun h ↦ by
  have hlink := o.isLink e; rw [h] at hlink; simp only [Graph.ofSimpleGraph_isLink] at hlink
  exact G.loopless.irrefl _ (by rw [← SimpleGraph.mem_edgeSet, ← hlink.1]; exact hlink.2)

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (o : (Graph.ofSimpleGraph G).Orientation)

/-- The set of strictly positive eigenvalues of `edgeLaplacian G o wV wE`. -/
def posEigenvalueSet (wV : V → ℝ) (wE : G.edgeSet → ℝ) : Set ℝ :=
  {r : ℝ | ∃ k : Fin (Fintype.card G.edgeSet),
    (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀ k = r ∧ 0 < r}

/-- Definitional equation for `posEigenvalueSet`. -/
theorem posEigenvalueSet_def (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    posEigenvalueSet G o wV wE =
      {r : ℝ | ∃ k : Fin (Fintype.card G.edgeSet),
        (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀ k = r ∧ 0 < r} := by
  rw [posEigenvalueSet]

/-- Membership characterization for `posEigenvalueSet`. -/
@[simp, grind =]
theorem mem_posEigenvalueSet_iff (wV : V → ℝ) (wE : G.edgeSet → ℝ) (r : ℝ) :
    r ∈ posEigenvalueSet G o wV wE ↔
      ∃ k : Fin (Fintype.card G.edgeSet),
        (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀ k = r ∧ 0 < r := by
  rw [posEigenvalueSet_def]; rfl

/-- `posEigenvalueSet G o wV wE` is finite. -/
theorem posEigenvalueSet_finite (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    (posEigenvalueSet G o wV wE).Finite :=
  (Set.finite_range (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀).subset fun _ hr ↦ by
    rcases (mem_posEigenvalueSet_iff G o wV wE _).mp hr with ⟨k, rfl, _⟩; exact ⟨k, rfl⟩

/-- `posEigenvalueSet G o wV wE` is bounded below by `0`. -/
theorem posEigenvalueSet_bddBelow (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    BddBelow (posEigenvalueSet G o wV wE) :=
  ⟨0, fun _ hr ↦ by rcases (mem_posEigenvalueSet_iff G o wV wE _).mp hr with ⟨_, _, h⟩; exact h.le⟩

/-- The smallest strictly positive eigenvalue of `edgeLaplacian G o wV wE`. -/
def minPosEigenvalue (wV : V → ℝ) (wE : G.edgeSet → ℝ) : ℝ := sInf (posEigenvalueSet G o wV wE)

/-- Definitional equation for `minPosEigenvalue`. -/
theorem minPosEigenvalue_def (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    minPosEigenvalue G o wV wE = sInf (posEigenvalueSet G o wV wE) := by rw [minPosEigenvalue]

/-- Exact diagonal entry formula for `edgeLaplacian` when `0 < wE e`. -/
theorem edgeLaplacian_diag_eq (wV : V → ℝ) {wE : G.edgeSet → ℝ} {e : G.edgeSet} (he : 0 < wE e) :
    edgeLaplacian G o wV wE e e = (wE e)⁻¹ * (wV (o.tail e).1 + wV (o.head e).1) := by
  rw [edgeLaplacian_apply]
  have hne := orientation_tail_val_ne_head_val G o e
  have hsum : (∑ v : V, edgeIncidenceMatrix G o e v * wV v * edgeIncidenceMatrix G o e v) =
      wV (o.tail e).1 + wV (o.head e).1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (o.tail e).1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.sum_eq_zero fun v hv ↦ by
        rw [edgeIncidenceMatrix_apply_of_ne G o
          (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1.symm
          (Finset.mem_erase.mp hv).1.symm]; ring,
      add_zero, edgeIncidenceMatrix_apply_tail, edgeIncidenceMatrix_apply_head]; ring
  rw [hsum, show (Real.sqrt (wE e))⁻¹ * (wV (o.tail e).1 + wV (o.head e).1) *
      (Real.sqrt (wE e))⁻¹ = ((Real.sqrt (wE e))⁻¹ * (Real.sqrt (wE e))⁻¹) *
        (wV (o.tail e).1 + wV (o.head e).1) by ring,
    ← mul_inv, Real.mul_self_sqrt he.le]

/-- If `G.edgeSet` is nonempty and weights are strictly positive, `posEigenvalueSet` is nonempty. -/
theorem posEigenvalueSet_nonempty [Nonempty G.edgeSet] {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    (posEigenvalueSet G o wV wE).Nonempty := by
  obtain ⟨e₀⟩ := ‹Nonempty G.edgeSet›
  have htrace_pos : 0 < (edgeLaplacian G o wV wE).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_pos' (fun e _ ↦ by
        rw [edgeLaplacian_diag_eq G o wV (hwE e)]
        exact mul_nonneg (inv_nonneg.mpr (hwE e).le) (add_nonneg (hwV _).le (hwV _).le))
      ⟨e₀, Finset.mem_univ e₀, by
        rw [edgeLaplacian_diag_eq G o wV (hwE e₀)]
        exact mul_pos (inv_pos.mpr (hwE e₀)) (add_pos (hwV _) (hwV _))⟩
  have hB := isHermitian_edgeLaplacian G o wV wE
  have htr_eig : (edgeLaplacian G o wV wE).trace = ∑ i : G.edgeSet, hB.eigenvalues i := by
    simpa using hB.trace_eq_sum_eigenvalues
  obtain ⟨i, hi⟩ : ∃ i : G.edgeSet, 0 < hB.eigenvalues i := by
    by_contra hno; push Not at hno
    linarith [show (edgeLaplacian G o wV wE).trace ≤ 0 from
      htr_eig ▸ Finset.sum_nonpos fun i _ ↦ hno i]
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card G.edgeSet))
  refine ⟨hB.eigenvalues₀ (eqv.symm i), (mem_posEigenvalueSet_iff G o wV wE _).mpr
    ⟨eqv.symm i, rfl, ?_⟩⟩
  rwa [← hB.eigenvalues_apply_equivOfCardEq (eqv.symm i), Equiv.apply_symm_apply]

/-- `minPosEigenvalue` belongs to `posEigenvalueSet` when `G.edgeSet` is nonempty and weights > 0.
-/
theorem minPosEigenvalue_mem_posEigenvalueSet [Nonempty G.edgeSet] {wV : V → ℝ}
    (hwV : ∀ v, 0 < wV v) {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    minPosEigenvalue G o wV wE ∈ posEigenvalueSet G o wV wE :=
  (minPosEigenvalue_def G o wV wE) ▸ (posEigenvalueSet_finite G o wV wE).isClosed.csInf_mem
    (posEigenvalueSet_nonempty G o hwV hwE) (posEigenvalueSet_bddBelow G o wV wE)

/-- **Positivity of the spectral gap**: `0 < minPosEigenvalue G o wV wE` when `G.edgeSet` is
nonempty and all weights are strictly positive. -/
theorem minPosEigenvalue_pos [Nonempty G.edgeSet] {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) : 0 < minPosEigenvalue G o wV wE := by
  rcases (mem_posEigenvalueSet_iff G o wV wE _).mp
    (minPosEigenvalue_mem_posEigenvalueSet G o hwV hwE) with ⟨_, _, hpos⟩
  exact hpos

/-- Every positive eigenvalue of `edgeLaplacian G o wV wE` is at least `minPosEigenvalue`. -/
theorem minPosEigenvalue_le_of_pos {wV : V → ℝ} {wE : G.edgeSet → ℝ}
    {k : Fin (Fintype.card G.edgeSet)}
    (hk : 0 < (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀ k) :
    minPosEigenvalue G o wV wE ≤ (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀ k :=
  (minPosEigenvalue_def G o wV wE) ▸ csInf_le (posEigenvalueSet_bddBelow G o wV wE)
    ((mem_posEigenvalueSet_iff G o wV wE _).mpr ⟨k, rfl, hk⟩)

/-- The spectral gap `minPosEigenvalue` is at most `λ_max`. -/
theorem minPosEigenvalue_le_eigenvalues₀_zero [Nonempty G.edgeSet] {wV : V → ℝ}
    (hwV : ∀ v, 0 < wV v) {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    minPosEigenvalue G o wV wE ≤
      (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rcases (mem_posEigenvalueSet_iff G o wV wE _).mp
    (minPosEigenvalue_mem_posEigenvalueSet G o hwV hwE) with ⟨k, hk, _⟩
  exact hk ▸ (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀_antitone (Fin.zero_le k)

/-- **Lower Rayleigh quotient bound on `ker(L)ᗮ`**: for nonnegative vertex weights `wV` and
`u ∈ ker(L)ᗮ`, `minPosEigenvalue G o wV wE * ‖u‖ ^ 2 ≤ ⟪u, L u⟫_ℝ`. -/
theorem minPosEigenvalue_mul_norm_sq_le_inner {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) {u : EuclideanSpace ℝ G.edgeSet}
    (hu : u ∈ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ) :
    minPosEigenvalue G o wV wE * ‖u‖ ^ 2 ≤ ⟪u, edgeLaplacianCLM G o wV wE u⟫_ℝ := by
  have hpsd := posSemidef_edgeLaplacian G o hwV wE
  have hB := isHermitian_edgeLaplacian G o wV wE
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hparseval : ∑ k : Fin (Fintype.card G.edgeSet), ‖b.repr u k‖ ^ 2 = ‖u‖ ^ 2 := by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right u
  have hdiag : ⟪u, edgeLaplacianCLM G o wV wE u⟫_ℝ =
      ∑ k : Fin (Fintype.card G.edgeSet), hB.eigenvalues₀ k * ‖b.repr u k‖ ^ 2 := by
    rw [edgeLaplacianCLM_apply, real_inner_comm]
    simpa only [RCLike.re_to_real, Matrix.IsHermitian.eigenvalues₀] using
      hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace u
  rw [hdiag, ← hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rcases (hpsd.eigenvalues₀_nonneg k).eq_or_lt with hzero | hpos
  · have hlam : hT.eigenvalues finrank_euclideanSpace k = 0 := hzero.symm
    have hker : b k ∈ LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, edgeLaplacianCLM_apply,
        hT.apply_eigenvectorBasis finrank_euclideanSpace k]; simp [hlam]
    have hcoeff : b.repr u k = 0 := by
      rw [b.repr_apply_apply]; exact (Submodule.mem_orthogonal _ _).mp hu (b k) hker
    simp [hcoeff]
  · exact mul_le_mul_of_nonneg_right (minPosEigenvalue_le_of_pos G o hpos) (sq_nonneg _)

/-- **`ker(L)ᗮ`-invariance of edge heat solutions**. -/
theorem mem_orthogonal_ker_of_hasDerivAt (wV : V → ℝ) (wE : G.edgeSet → ℝ)
    {u : ℝ → EuclideanSpace ℝ G.edgeSet}
    (hu0 : u 0 ∈ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ)
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt u (-edgeLaplacianCLM G o wV wE (u t)) t) :
    ∀ t ≥ 0, u t ∈ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ := by
  intro t ht k hk
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact hu0 k hk
  · let f : ℝ → ℝ := fun s ↦ ⟪k, u s⟫_ℝ
    have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
      continuousOn_const.inner (hu_cont.mono (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0))
    have hf_hasDeriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f 0 s := fun s hs ↦ by
      have hLk : edgeLaplacianCLM G o wV wE k = 0 := LinearMap.mem_ker.mp hk
      refine ((hasDerivAt_const s k).inner ℝ (hu_deriv s hs)).congr_deriv ?_
      simpa only [inner_zero_left, add_zero] using show ⟪k, -edgeLaplacianCLM G o wV wE (u s)⟫_ℝ = 0
        by rw [inner_neg_right, ← inner_edgeLaplacianCLM_symm, hLk, inner_zero_left, neg_zero]
    have hf_diff : DifferentiableOn ℝ f (interior (Set.Icc 0 t)) := by
      rw [interior_Icc]
      exact fun s hs ↦ (hf_hasDeriv s hs.1).differentiableAt.differentiableWithinAt
    have hft : f t = f 0 := le_antisymm
      (antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hf_cont hf_diff
        (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hf_hasDeriv s hs.1).deriv])
        ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le)
      (monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hf_cont hf_diff
        (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hf_hasDeriv s hs.1).deriv])
        ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le)
    change f t = 0; rw [hft]; exact hu0 k hk

/-- **Repaired exponential stability on `ker(L)ᗮ`**: any solution `u` of `du/dt = -L u` with
`u 0 ∈ ker(L)ᗮ` satisfies `‖u t‖ ≤ Real.exp (-minPosEigenvalue G o wV wE * t) * ‖u 0‖`. -/
theorem norm_le_exp_neg_minPosEigenvalue_of_hasDerivAt [Nonempty G.edgeSet]
    {wV : V → ℝ} (hwV : ∀ v, 0 < wV v) {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e)
    {u : ℝ → EuclideanSpace ℝ G.edgeSet}
    (hu0 : u 0 ∈ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ)
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt u (-edgeLaplacianCLM G o wV wE (u t)) t) :
    ∀ t ≥ 0, ‖u t‖ ≤ Real.exp (-minPosEigenvalue G o wV wE * t) * ‖u 0‖ := by
  intro t ht
  have horth := mem_orthogonal_ker_of_hasDerivAt G o wV wE hu0 hu_cont hu_deriv
  let A : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2
  have hA_eq : A = fun s ↦ ⟪u s, u s⟫_ℝ := funext fun s ↦ (real_inner_self_eq_norm_sq (u s)).symm
  have hA_cont : ContinuousOn A (Set.Icc 0 t) := by
    rw [hA_eq]; have hc := hu_cont.mono (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0)
    exact hc.inner hc
  have hA_hasDeriv : ∀ s ∈ Set.Ioi 0,
      HasDerivAt A (-2 * ⟪u s, edgeLaplacianCLM G o wV wE (u s)⟫_ℝ) s := fun s hs ↦ by
    rw [hA_eq]; refine ((hu_deriv s hs).inner ℝ (hu_deriv s hs)).congr_deriv ?_
    simp_rw [inner_neg_left, inner_neg_right]
    rw [real_inner_comm (edgeLaplacianCLM G o wV wE (u s)) (u s)]; ring
  have hbound := ODE.affine_ode_upper_bound ht
    (by linarith [minPosEigenvalue_pos G o hwV hwE] : 0 < 2 * minPosEigenvalue G o wV wE)
    hA_cont (fun s hs ↦ (hA_hasDeriv s hs.1).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by
      rw [(hA_hasDeriv s hs.1).deriv]
      have hray := minPosEigenvalue_mul_norm_sq_le_inner G o (fun v ↦ (hwV v).le) wE
        (horth s hs.1.le)
      change -2 * ⟪u s, edgeLaplacianCLM G o wV wE (u s)⟫_ℝ ≤
        0 - (2 * minPosEigenvalue G o wV wE) * ‖u s‖ ^ 2; linarith
  simp only [sub_zero, zero_div, zero_mul, add_zero] at hbound
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    (hbound.trans_eq (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring))

/-- `ker(L)ᗮ`-invariance for orbits of `edgeLaplacianContractionSemigroup`. -/
theorem mem_orthogonal_ker_semigroup {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v) (wE : G.edgeSet → ℝ)
    {u₀ : EuclideanSpace ℝ G.edgeSet}
    (hu₀ : u₀ ∈ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ)
    {t : ℝ} (ht : 0 ≤ t) :
    (edgeLaplacianContractionSemigroup G o hwV wE).realOperator t u₀ ∈
      (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ :=
  mem_orthogonal_ker_of_hasDerivAt G o wV wE
    (u := fun s ↦ (edgeLaplacianContractionSemigroup G o hwV wE).realOperator s u₀)
    (by simpa only [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero_apply]
      using hu₀)
    ((edgeLaplacianContractionSemigroup G o hwV wE).realOperator_continuousOn_Ici u₀)
    (fun s hs ↦ hasDerivAt_edgeLaplacianContractionSemigroup_realOperator G o hwV wE u₀ hs)
    t ht

/-- **Repaired exponential stability for `edgeLaplacianContractionSemigroup`**: for
`[Nonempty G.edgeSet]`, strictly positive weights, and `u₀ ∈ ker(L)ᗮ`,
`‖S.realOperator t u₀‖ ≤ Real.exp (-minPosEigenvalue G o wV wE * t) * ‖u₀‖` for all `t ≥ 0`. -/
theorem norm_semigroup_le_exp_neg_minPosEigenvalue [Nonempty G.edgeSet]
    {wV : V → ℝ} (hwV : ∀ v, 0 < wV v) {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e)
    {u₀ : EuclideanSpace ℝ G.edgeSet}
    (hu₀ : u₀ ∈ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(edgeLaplacianContractionSemigroup G o (fun v ↦ (hwV v).le) wE).realOperator t u₀‖ ≤
      Real.exp (-minPosEigenvalue G o wV wE * t) * ‖u₀‖ := by
  have hu0' :
      (edgeLaplacianContractionSemigroup G o (fun v ↦ (hwV v).le) wE).realOperator 0 u₀ ∈
        (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ := by
    simpa only [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero_apply] using hu₀
  simpa only [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero_apply] using
    norm_le_exp_neg_minPosEigenvalue_of_hasDerivAt G o hwV hwE hu0'
      ((edgeLaplacianContractionSemigroup G o (fun v ↦ (hwV v).le) wE).realOperator_continuousOn_Ici
        u₀)
      (fun s hs ↦ hasDerivAt_edgeLaplacianContractionSemigroup_realOperator G o
        (fun v ↦ (hwV v).le) wE u₀ hs) t ht

/-- Rank-nullity identity for `edgeLaplacian`: `rank(L) + dim ker(L) = |E|`. -/
theorem rank_edgeLaplacian_add_finrank_ker (wV : V → ℝ) (wE : G.edgeSet → ℝ) :
    (edgeLaplacian G o wV wE).rank +
        Module.finrank ℝ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap) =
      Fintype.card G.edgeSet := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (edgeLaplacianCLM G o wV wE).toLinearMap
  rw [finrank_euclideanSpace] at hrk
  have hlin : (edgeLaplacianCLM G o wV wE).toLinearMap =
      Matrix.toEuclideanLin (edgeLaplacian G o wV wE) := LinearMap.ext fun x ↦ by
    ext e; rw [ContinuousLinearMap.coe_coe, edgeLaplacianCLM_apply]
  have hrange : Module.finrank ℝ (LinearMap.range (edgeLaplacianCLM G o wV wE).toLinearMap) =
      (edgeLaplacian G o wV wE).rank := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hlin]
  omega

/-- For nonnegative vertex weights, the `i`-th descending eigenvalue of `edgeLaplacian` is `0`
if and only if `rank(L) ≤ i`. -/
theorem eigenvalues₀_eq_zero_iff_rank_le {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) (i : Fin (Fintype.card G.edgeSet)) :
    (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀ i = 0 ↔
      (edgeLaplacian G o wV wE).rank ≤ (i : ℕ) := by
  have hpsd := posSemidef_edgeLaplacian G o hwV wE
  have hB := isHermitian_edgeLaplacian G o wV wE
  set r := (edgeLaplacian G o wV wE).rank
  have hzero : ∀ j : Fin (Fintype.card G.edgeSet), r ≤ (j : ℕ) → hB.eigenvalues₀ j = 0 :=
    fun j hj ↦ hpsd.eigenvalues₀_eq_zero_of_rank_le le_rfl j hj
  refine ⟨fun hi ↦ ?_, hzero i⟩
  by_contra hlt
  have hir : (i : ℕ) < r := Nat.lt_of_not_le hlt
  have hcard_nz : Fintype.card {j : Fin (Fintype.card G.edgeSet) // hB.eigenvalues₀ j ≠ 0} = r :=
    hB.rank_eq_card_non_zero_eigenvalues₀.symm
  let f : {j : Fin (Fintype.card G.edgeSet) // hB.eigenvalues₀ j ≠ 0} → Fin r :=
    fun j ↦ ⟨j.1.1, lt_of_not_ge fun hj ↦ j.2 (hzero j.1 hj)⟩
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab ↦ Subtype.ext (Fin.ext (congrArg (fun x : Fin r ↦ (x : ℕ)) hab)),
      by rw [hcard_nz, Fintype.card_fin]⟩
  obtain ⟨⟨j, hj⟩, hjeq⟩ := hf_bij.2 ⟨i, hir⟩
  have hij : j = i := Fin.ext (congrArg (fun x : Fin r ↦ (x : ℕ)) hjeq)
  exact hj (hij ▸ hi)

/-- For nonnegative vertex weights, the `i`-th descending eigenvalue of `edgeLaplacian` is
strictly positive if and only if `i < rank(L)`. -/
theorem eigenvalues₀_pos_iff_lt_rank {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) (i : Fin (Fintype.card G.edgeSet)) :
    0 < (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀ i ↔
      (i : ℕ) < (edgeLaplacian G o wV wE).rank := by
  have hnonneg := (posSemidef_edgeLaplacian G o hwV wE).eigenvalues₀_nonneg i
  rw [← not_iff_not, not_lt, not_lt, ← eigenvalues₀_eq_zero_iff_rank_le G o hwV wE i]
  exact ⟨fun hle ↦ le_antisymm hle hnonneg, fun heq ↦ heq.le⟩

/-- When `G.edgeSet` is nonempty and weights are strictly positive, `rank(L) > 0` and
`minPosEigenvalue G o wV wE` equals the last positive descending eigenvalue
`eigenvalues₀ ⟨rank(L) - 1, _⟩`. -/
theorem minPosEigenvalue_eq_eigenvalues₀ [Nonempty G.edgeSet] {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    0 < (edgeLaplacian G o wV wE).rank ∧
      ∃ hlt : (edgeLaplacian G o wV wE).rank - 1 < Fintype.card G.edgeSet,
        minPosEigenvalue G o wV wE =
          (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀
            ⟨(edgeLaplacian G o wV wE).rank - 1, hlt⟩ := by
  have hB := isHermitian_edgeLaplacian G o wV wE
  have hwV0 : ∀ v, 0 ≤ wV v := fun v ↦ (hwV v).le
  have hrk := rank_edgeLaplacian_add_finrank_ker G o wV wE
  obtain ⟨k, hk, hpos⟩ := (mem_posEigenvalueSet_iff G o wV wE _).mp
    (minPosEigenvalue_mem_posEigenvalueSet G o hwV hwE)
  have hkr : (k : ℕ) < (edgeLaplacian G o wV wE).rank :=
    (eigenvalues₀_pos_iff_lt_rank G o hwV0 wE k).mp (hk.symm ▸ hpos)
  have hr_pos : 0 < (edgeLaplacian G o wV wE).rank := Nat.zero_lt_of_lt hkr
  have hlt : (edgeLaplacian G o wV wE).rank - 1 < Fintype.card G.edgeSet := by omega
  refine ⟨hr_pos, hlt, le_antisymm ?_ ?_⟩
  · have hidx_pos : 0 < hB.eigenvalues₀ ⟨(edgeLaplacian G o wV wE).rank - 1, hlt⟩ :=
      (eigenvalues₀_pos_iff_lt_rank G o hwV0 wE _).mpr (by dsimp only; omega)
    exact minPosEigenvalue_le_of_pos G o hidx_pos
  · exact hk ▸ hB.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp only; omega))

/-- **Exact characterization of the Section 4.4 `λ₂` indexing**: for a graph with `2 ≤ |E|` and
strictly positive weights, the ascending spectrum satisfies `λ₁ = 0` and `λ₂ = minPosEigenvalue`
if and only if `dim ker(L) = 1`. -/
theorem secondSmallestEigenvalue_eq_minPosEigenvalue_iff
    (hcard : 2 ≤ Fintype.card G.edgeSet) {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) :
    ((isHermitian_edgeLaplacian G o wV wE).eigenvalues₀
          ⟨Fintype.card G.edgeSet - 1, by omega⟩ = 0 ∧
        (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀
          ⟨Fintype.card G.edgeSet - 2, by omega⟩ = minPosEigenvalue G o wV wE) ↔
      Module.finrank ℝ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap) = 1 := by
  have _ : Nonempty G.edgeSet := Fintype.card_pos_iff.mp (by omega)
  have hwV0 : ∀ v, 0 ≤ wV v := fun v ↦ (hwV v).le
  have hrk := rank_edgeLaplacian_add_finrank_ker G o wV wE
  obtain ⟨hr_pos, hlt, hmin⟩ := minPosEigenvalue_eq_eigenvalues₀ G o hwV hwE
  constructor
  · rintro ⟨hlam1, hlam2⟩
    have h1 : (edgeLaplacian G o wV wE).rank ≤ Fintype.card G.edgeSet - 1 :=
      (eigenvalues₀_eq_zero_iff_rank_le G o hwV0 wE _).mp hlam1
    have h2 : Fintype.card G.edgeSet - 2 < (edgeLaplacian G o wV wE).rank :=
      (eigenvalues₀_pos_iff_lt_rank G o hwV0 wE _).mp
        (hlam2.symm ▸ minPosEigenvalue_pos G o hwV hwE)
    omega
  · intro hker
    refine ⟨(eigenvalues₀_eq_zero_iff_rank_le G o hwV0 wE _).mpr (by dsimp only; omega), ?_⟩
    rw [hmin]
    congr 1
    ext
    dsimp only
    omega

/-- **Literal Section 4.4 `λ₂` decay bound when `dim ker(L) = 1`**: whenever `2 ≤ |E|`, weights
are strictly positive, and `dim ker(L) = 1` (e.g., connected unicyclic graphs), the second-smallest
eigenvalue `λ₂ = eigenvalues₀ ⟨|E| - 2, _⟩` is strictly positive and governs exponential decay on
`ker(L)ᗮ`. -/
theorem norm_le_exp_neg_secondSmallestEigenvalue_of_finrank_ker_eq_one
    (hcard : 2 ≤ Fintype.card G.edgeSet) {wV : V → ℝ} (hwV : ∀ v, 0 < wV v)
    {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e)
    (hker : Module.finrank ℝ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap) = 1)
    {u : ℝ → EuclideanSpace ℝ G.edgeSet}
    (hu0 : u 0 ∈ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ)
    (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_deriv : ∀ t ∈ Set.Ioi 0, HasDerivAt u (-edgeLaplacianCLM G o wV wE (u t)) t) :
    ∀ t ≥ 0, ‖u t‖ ≤
      Real.exp (-((isHermitian_edgeLaplacian G o wV wE).eigenvalues₀
        ⟨Fintype.card G.edgeSet - 2, by omega⟩) * t) * ‖u 0‖ := by
  have _ : Nonempty G.edgeSet := Fintype.card_pos_iff.mp (by omega)
  have hlam2 := ((secondSmallestEigenvalue_eq_minPosEigenvalue_iff G o hcard hwV hwE).mpr hker).2
  rw [hlam2]
  exact norm_le_exp_neg_minPosEigenvalue_of_hasDerivAt G o hwV hwE hu0 hu_cont hu_deriv

end SpectralGapStability

section CurvatureFreeWitness

private lemma sum_ite_pair_fst {α : Type*} [Fintype α] [DecidableEq α] (a s t : α) (c : ℝ) :
    ∑ b : α, (if (a, b) = (s, t) then c else 0) = if a = s then c else 0 := by
  by_cases has : a = s
  · subst has; simp
  · simp [has]

private lemma sum_ite_pair_snd {α : Type*} [Fintype α] [DecidableEq α] (b s t : α) (c : ℝ) :
    ∑ a : α, (if (a, b) = (s, t) then c else 0) = if b = t then c else 0 := by
  by_cases hbt : b = t
  · subst hbt; simp
  · simp [hbt]

private lemma sum_mul_ite_pair {α : Type*} [Fintype α] [DecidableEq α] (d : α × α → ℝ)
    (s t : α) (c : ℝ) : ∑ q : α × α, d q * (if q = (s, t) then c else 0) = d (s, t) * c := by
  simp

private lemma neighborUniformPMF_toReal_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {v : V} (hv : 0 < G.degree v) (w : V) [Decidable (G.Adj v w)] :
    (G.neighborUniformPMF v hv w).toReal = if G.Adj v w then (G.degree v : ℝ)⁻¹ else 0 := by
  rw [G.neighborUniformPMF_apply_eq_ite]; by_cases h : G.Adj v w <;> simp [h]

private lemma wasserstein_le_of_realPlan {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {u v : V} (huv : G.Adj u v) {f : V × V → ℝ}
    (hf : f ∈ TauCeti.RealPlans (G.neighborUniformPMF u (G.degree_pos_of_adj huv))
      (G.neighborUniformPMF v (G.degree_pos_of_adj huv.symm))) :
    (TauCeti.wassersteinEDist 1
        (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal ≤
      ∑ q : V × V, (G.dist q.1 q.2 : ℝ) * f q := by
  rw [G.wassersteinEDist_neighborUniformMeasure_toReal_eq_sInf_transportMatrix huv]
  refine csInf_le ⟨0, ?_⟩ ⟨TauCeti.TransportMatrix.ofRealFun hf,
    TauCeti.TransportMatrix.cost_ofRealFun _ hf⟩
  rintro r ⟨B, rfl⟩; rw [TauCeti.TransportMatrix.cost_def]
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (B.toRealFun_nonneg q)

private lemma finFive_transport_bound_degTwo_degThree {G : SimpleGraph (Fin 5)}
    [G.LocallyFinite] {u v x y : Fin 5} (huv : G.Adj u v) (hux : G.Adj u x) (hvx : G.Adj v x)
    (hvy : G.Adj v y) (hdu : G.degree u = 2) (hdv : G.degree v = 3)
    (hx_ne_v : x ≠ v) (hy_ne_u : y ≠ u) (hy_ne_x : y ≠ x) :
    1 / 3 ≤ G.ollivierRicci u v := by
  classical
  let f : Fin 5 × Fin 5 → ℝ := fun q ↦
    (if q = (x, x) then 1 / 3 else 0) + (if q = (x, u) then 1 / 6 else 0) +
      (if q = (v, u) then 1 / 6 else 0) + (if q = (v, y) then 1 / 3 else 0)
  have hNu : G.neighborFinset u = {v, x} := (Finset.eq_of_subset_of_card_le
    (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]; exact ⟨huv, hux⟩)
    (by rw [G.card_neighborFinset_eq_degree, hdu, Finset.card_pair hx_ne_v.symm])).symm
  have hNv : G.neighborFinset v = {u, x, y} := (Finset.eq_of_subset_of_card_le
    (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]; exact ⟨huv.symm, hvx, hvy⟩)
    (by rw [G.card_neighborFinset_eq_degree, hdv,
      Finset.card_insert_of_notMem (by simp [hux.ne, hy_ne_u.symm]),
      Finset.card_pair hy_ne_x.symm])).symm
  have hf_nn : ∀ q, 0 ≤ f q := fun q ↦ by
    dsimp [f]; refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> split_ifs <;> norm_num
  have hrow : ∀ a, ∑ b : Fin 5, f (a, b) =
      (G.neighborUniformPMF u (G.degree_pos_of_adj huv) a).toReal := fun a ↦ by
    simp only [f, Finset.sum_add_distrib, sum_ite_pair_fst, neighborUniformPMF_toReal_eq]
    by_cases hax : a = x; · subst hax; simp [hux, hdu, hx_ne_v]; norm_num
    by_cases hav : a = v; · subst hav; simp [huv, hdu, hx_ne_v.symm]; norm_num
    have hna : ¬ G.Adj u a := fun h ↦ by
      have hm := (G.mem_neighborFinset u a).mpr h; rw [hNu] at hm; simp [hav, hax] at hm
    simp [hna, hax, hav]
  have hcol : ∀ b, ∑ a : Fin 5, f (a, b) =
      (G.neighborUniformPMF v (G.degree_pos_of_adj huv.symm) b).toReal := fun b ↦ by
    simp only [f, Finset.sum_add_distrib, sum_ite_pair_snd, neighborUniformPMF_toReal_eq]
    by_cases hbx : b = x; · subst hbx; simp [hvx, hdv, hux.ne.symm, hy_ne_x.symm]
    by_cases hbu : b = u; · subst hbu; simp [huv.symm, hdv, hux.ne, hy_ne_u.symm]; norm_num
    by_cases hby : b = y; · subst hby; simp [hvy, hdv, hy_ne_x, hy_ne_u]
    have hnb : ¬ G.Adj v b := fun h ↦ by
      have hm := (G.mem_neighborFinset v b).mpr h; rw [hNv] at hm; simp [hbu, hbx, hby] at hm
    simp [hnb, hbx, hbu, hby]
  have hW_le := wasserstein_le_of_realPlan G huv ⟨hf_nn, hrow, hcol⟩
  have hcost : ∑ q : Fin 5 × Fin 5, (G.dist q.1 q.2 : ℝ) * f q = 2 / 3 := by
    simp only [f, mul_add, Finset.sum_add_distrib, sum_mul_ite_pair, SimpleGraph.dist_self,
      SimpleGraph.dist_eq_one_iff_adj.mpr hux.symm, SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm,
      SimpleGraph.dist_eq_one_iff_adj.mpr hvy, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]
    norm_num
  rw [G.ollivierRicci_of_adj huv]; linarith

private lemma finFive_transport_bound_degThree_degThree {G : SimpleGraph (Fin 5)}
    [G.LocallyFinite] {u v x y : Fin 5} (huv : G.Adj u v) (hux : G.Adj u x) (huy : G.Adj u y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hdu : G.degree u = 3) (hdv : G.degree v = 3)
    (hx_ne_u : x ≠ u) (hx_ne_v : x ≠ v) (hy_ne_u : y ≠ u) (hy_ne_v : y ≠ v)
    (hy_ne_x : y ≠ x) : 2 / 3 ≤ G.ollivierRicci u v := by
  classical
  let f : Fin 5 × Fin 5 → ℝ := fun q ↦
    (if q = (x, x) then 1 / 3 else 0) + (if q = (y, y) then 1 / 3 else 0) +
      (if q = (v, u) then 1 / 3 else 0)
  have hNu : G.neighborFinset u = {v, x, y} := (Finset.eq_of_subset_of_card_le
    (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]; exact ⟨huv, hux, huy⟩)
    (by rw [G.card_neighborFinset_eq_degree, hdu,
      Finset.card_insert_of_notMem (by simp [hx_ne_v.symm, hy_ne_v.symm]),
      Finset.card_pair hy_ne_x.symm])).symm
  have hNv : G.neighborFinset v = {u, x, y} := (Finset.eq_of_subset_of_card_le
    (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]; exact ⟨huv.symm, hvx, hvy⟩)
    (by rw [G.card_neighborFinset_eq_degree, hdv,
      Finset.card_insert_of_notMem (by simp [hx_ne_u.symm, hy_ne_u.symm]),
      Finset.card_pair hy_ne_x.symm])).symm
  have hf_nn : ∀ q, 0 ≤ f q := fun q ↦ by
    dsimp [f]; refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> norm_num
  have hrow : ∀ a, ∑ b : Fin 5, f (a, b) =
      (G.neighborUniformPMF u (G.degree_pos_of_adj huv) a).toReal := fun a ↦ by
    simp only [f, Finset.sum_add_distrib, sum_ite_pair_fst, neighborUniformPMF_toReal_eq]
    by_cases hax : a = x; · subst hax; simp [hux, hdu, hy_ne_x.symm, hx_ne_v]
    by_cases hay : a = y; · subst hay; simp [huy, hdu, hy_ne_x, hy_ne_v]
    by_cases hav : a = v; · subst hav; simp [huv, hdu, hx_ne_v.symm, hy_ne_v.symm]
    have hna : ¬ G.Adj u a := fun h ↦ by
      have hm := (G.mem_neighborFinset u a).mpr h; rw [hNu] at hm; simp [hav, hax, hay] at hm
    simp [hna, hax, hay, hav]
  have hcol : ∀ b, ∑ a : Fin 5, f (a, b) =
      (G.neighborUniformPMF v (G.degree_pos_of_adj huv.symm) b).toReal := fun b ↦ by
    simp only [f, Finset.sum_add_distrib, sum_ite_pair_snd, neighborUniformPMF_toReal_eq]
    by_cases hbx : b = x; · subst hbx; simp [hvx, hdv, hy_ne_x.symm, hx_ne_u]
    by_cases hby : b = y; · subst hby; simp [hvy, hdv, hy_ne_x, hy_ne_u]
    by_cases hbu : b = u; · subst hbu; simp [huv.symm, hdv, hx_ne_u.symm, hy_ne_u.symm]
    have hnb : ¬ G.Adj v b := fun h ↦ by
      have hm := (G.mem_neighborFinset v b).mpr h; rw [hNv] at hm; simp [hbu, hbx, hby] at hm
    simp [hnb, hbx, hby, hbu]
  have hW_le := wasserstein_le_of_realPlan G huv ⟨hf_nn, hrow, hcol⟩
  have hcost : ∑ q : Fin 5 × Fin 5, (G.dist q.1 q.2 : ℝ) * f q = 1 / 3 := by
    simp only [f, mul_add, Finset.sum_add_distrib, sum_mul_ite_pair, SimpleGraph.dist_self,
      SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]
    norm_num
  rw [G.ollivierRicci_of_adj huv]; linarith

/-- Any graph on `Fin 5` having an edge with strictly negative Ollivier--Ricci curvature is
connected. -/
theorem connected_of_neg_ollivierRicci_finFive {G : SimpleGraph (Fin 5)} [G.LocallyFinite]
    {u v : Fin 5} (huv : G.Adj u v) (hneg : G.ollivierRicci u v < 0) : G.Connected := by
  classical
  by_contra hnc
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin 5, ¬ G.Reachable a b := by
    simpa [SimpleGraph.Preconnected] using fun hpre ↦ hnc ⟨hpre⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin 5, ¬ G.Reachable u z := by
    by_contra hall; push Not at hall; exact hab ((hall a).symm.trans (hall b))
  have hN_sub : ∀ w : Fin 5, G.Reachable u w →
      G.neighborFinset w ⊆ (Finset.univ.erase z).erase w := fun w hw q hq ↦ by
    have hwq := (G.mem_neighborFinset w q).mp hq
    exact Finset.mem_erase.mpr ⟨hwq.ne.symm,
      Finset.mem_erase.mpr ⟨fun h ↦ hz (hw.trans (h ▸ hwq.reachable)), Finset.mem_univ q⟩⟩
  have hcard_er_u : ∀ w : Fin 5, G.Reachable u w → ((Finset.univ.erase z).erase w).card = 3 :=
    fun w hw ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
          ⟨fun (h : w = z) ↦ hz (h ▸ hw), Finset.mem_univ w⟩),
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
  have hN_eq : ∀ w : Fin 5, G.Reachable u w → G.degree w = 3 →
      G.neighborFinset w = (Finset.univ.erase z).erase w := fun w hw hdw ↦
    Finset.eq_of_subset_of_card_le (hN_sub w hw)
      (by rw [hcard_er_u w hw, G.card_neighborFinset_eq_degree, hdw])
  have hdeg_le3 : ∀ w : Fin 5, G.Reachable u w → G.degree w ≤ 3 := fun w hw ↦ by
    have hcard := Finset.card_le_card (hN_sub w hw)
    rwa [hcard_er_u w hw, G.card_neighborFinset_eq_degree] at hcard
  have wlog_deg : ∀ {a b : Fin 5} (hab : G.Adj a b),
      G.ollivierRicci a b < 0 → G.Reachable u a → G.Reachable u b →
      G.degree a ≤ G.degree b → False := fun {a b} hab hneg_ab ha hb hle ↦ by
    have ha_pos := G.degree_pos_of_adj hab; have hb_pos := G.degree_pos_of_adj hab.symm
    have ha_le := hdeg_le3 a ha; have hb_le := hdeg_le3 b hb
    have hjl := G.jostLiu_lower_bound hab
    have hgt : 0 < 1 - (G.degree a : ℝ)⁻¹ - (G.degree b : ℝ)⁻¹ := by
      by_contra hle0; push Not at hle0; rw [max_eq_left hle0, mul_zero] at hjl; linarith
    have hcases : (G.degree a = 2 ∧ G.degree b = 3) ∨ (G.degree a = 3 ∧ G.degree b = 3) := by
      interval_cases hda : G.degree a <;> interval_cases hdb : G.degree b <;>
        first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | omega |
          (exfalso; norm_num at hgt)
    have hNb := hN_eq b hb (by rcases hcases with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h)
    have hcard_er : 1 ≤ ((G.neighborFinset a).erase b).card := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a b).mpr hab),
        G.card_neighborFinset_eq_degree]
      rcases hcases with ⟨hda, _⟩ | ⟨hda, _⟩ <;> omega
    obtain ⟨x, hx_er⟩ := Finset.card_pos.mp hcard_er
    have hx_ne_b : x ≠ b := (Finset.mem_erase.mp hx_er).1
    have hax : G.Adj a x := (G.mem_neighborFinset a x).mp (Finset.mem_erase.mp hx_er).2
    have hbx : G.Adj b x := by
      rw [← G.mem_neighborFinset, hNb]
      exact Finset.mem_erase.mpr ⟨hx_ne_b,
        Finset.mem_erase.mpr ⟨fun h ↦ hz (ha.trans (h ▸ hax.reachable)), Finset.mem_univ x⟩⟩
    have hcard_rest : (((G.neighborFinset b).erase a).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨hax.ne.symm, (G.mem_neighborFinset b x).mpr hbx⟩),
        Finset.card_erase_of_mem ((G.mem_neighborFinset b a).mpr hab.symm),
        G.card_neighborFinset_eq_degree]
      rcases hcases with ⟨_, hdb⟩ | ⟨_, hdb⟩ <;> omega
    obtain ⟨y, hy_mem⟩ :=
      Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset b).erase a).erase x).card)
    have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy_mem).1
    have hy_ne_a : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).1
    have hby : G.Adj b y :=
      (G.mem_neighborFinset b y).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).2
    rcases hcases with ⟨hda, hdb⟩ | ⟨hda, hdb⟩
    · linarith [finFive_transport_bound_degTwo_degThree hab hax hbx hby hda hdb
        hx_ne_b hy_ne_a hy_ne_x]
    · have hay : G.Adj a y := by
        rw [← G.mem_neighborFinset, hN_eq a ha hda]
        exact Finset.mem_erase.mpr ⟨hy_ne_a,
          Finset.mem_erase.mpr ⟨fun h ↦ hz (hb.trans (h ▸ hby.reachable)), Finset.mem_univ y⟩⟩
      linarith [finFive_transport_bound_degThree_degThree hab hax hay hbx hby hda hdb
        hax.ne.symm hx_ne_b hy_ne_a hby.ne.symm hy_ne_x]
  rcases le_total (G.degree u) (G.degree v) with hle | hle
  · exact wlog_deg huv hneg (SimpleGraph.Reachable.refl u) huv.reachable hle
  · exact wlog_deg huv.symm (by rwa [G.ollivierRicci_comm]) huv.reachable
      (SimpleGraph.Reachable.refl u) hle

/-- **Curvature-free stability witness**: there exists a finite connected graph `G` having an edge
`(u, v)` with `κ < 0`, yet positive spectral gap `minPosEigenvalue > 0` and exponential decay on
`ker(L)ᗮ`. -/
theorem exists_curvatureFree_stability_witness :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (_ : G.LocallyFinite)
      (_ : Nonempty G.edgeSet) (o : (Graph.ofSimpleGraph G).Orientation) (u v : Fin 5),
      G.Connected ∧ G.Adj u v ∧ G.ollivierRicci u v < 0 ∧
        generalizedOllivierRicci G 0 1 u v < 0 ∧
        0 < minPosEigenvalue G o (fun _ ↦ 1) (fun _ ↦ 1) ∧
        ∀ (u₀ : EuclideanSpace ℝ G.edgeSet),
          u₀ ∈ (LinearMap.ker (edgeLaplacianCLM G o (fun _ ↦ 1) (fun _ ↦ 1)).toLinearMap)ᗮ →
          ∀ t ≥ 0,
            ‖(edgeLaplacianContractionSemigroup G o (fun _ ↦ zero_le_one)
              (fun _ ↦ 1)).realOperator t u₀‖ ≤
              Real.exp (-minPosEigenvalue G o (fun _ ↦ 1) (fun _ ↦ 1) * t) * ‖u₀‖ := by
  classical
  obtain ⟨G, hloc, u, v, hadj, hneg⟩ := SimpleGraph.exists_neg_ollivierRicci_finFive
  let _ : G.LocallyFinite := hloc
  have hconn := connected_of_neg_ollivierRicci_finFive hadj hneg
  have hne : Nonempty G.edgeSet := ⟨⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr hadj⟩⟩
  let o := Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph G)
  have hgen : generalizedOllivierRicci G 0 1 u v < 0 := by rwa [generalizedOllivierRicci_zero_left]
  refine ⟨G, Classical.decRel G.Adj, hloc, hne, o, u, v, hconn, hadj, hneg, hgen,
    minPosEigenvalue_pos G o (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one), ?_⟩
  exact fun u₀ hu₀ t ht ↦ norm_semigroup_le_exp_neg_minPosEigenvalue G o
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hu₀ ht

end CurvatureFreeWitness

/-! ### 3. Algorithm 1: Perturbation Dynamics, Step-Size Stability, and Thresholding -/

section AlgorithmOneWeights

variable {V : Type*} (G : SimpleGraph V)

/-- Initial inverse edge weights `W_e ← 1_{|E|} / |E|` in Algorithm 1. -/
def algoInitInvEdgeWeights [Fintype G.edgeSet] : G.edgeSet → ℝ :=
  fun _ ↦ (Fintype.card G.edgeSet : ℝ)⁻¹

/-- Evaluation of `algoInitInvEdgeWeights` at any edge. -/
@[simp, grind =]
theorem algoInitInvEdgeWeights_apply [Fintype G.edgeSet] (e : G.edgeSet) :
    algoInitInvEdgeWeights G e = (Fintype.card G.edgeSet : ℝ)⁻¹ := by rw [algoInitInvEdgeWeights]

/-- Definitional equation for `algoInitInvEdgeWeights`. -/
theorem algoInitInvEdgeWeights_def [Fintype G.edgeSet] :
    algoInitInvEdgeWeights G = fun _ ↦ (Fintype.card G.edgeSet : ℝ)⁻¹ :=
  funext (algoInitInvEdgeWeights_apply G)

/-- When `G.edgeSet` is nonempty, `algoInitInvEdgeWeights` is strictly positive everywhere. -/
theorem algoInitInvEdgeWeights_pos [Fintype G.edgeSet] [Nonempty G.edgeSet] (e : G.edgeSet) :
    0 < algoInitInvEdgeWeights G e := by
  rw [algoInitInvEdgeWeights_apply]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- When `G.edgeSet` is nonempty, the initial inverse edge weights sum to `1`. -/
theorem sum_algoInitInvEdgeWeights [Fintype G.edgeSet] [Nonempty G.edgeSet] :
    ∑ e : G.edgeSet, algoInitInvEdgeWeights G e = 1 := by
  simp only [algoInitInvEdgeWeights_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := G.edgeSet)).ne')

/-- Initial perturbation vector `u₀ ← ε • W_e` in Algorithm 1. -/
def algoInitPerturbation (ε : ℝ) (wE : G.edgeSet → ℝ) : G.edgeSet → ℝ := ε • wE

/-- Definitional equation for `algoInitPerturbation`. -/
theorem algoInitPerturbation_def (ε : ℝ) (wE : G.edgeSet → ℝ) :
    algoInitPerturbation G ε wE = ε • wE := by rw [algoInitPerturbation]

/-- Pointwise evaluation of `algoInitPerturbation`. -/
@[simp, grind =]
theorem algoInitPerturbation_apply (ε : ℝ) (wE : G.edgeSet → ℝ) (e : G.edgeSet) :
    algoInitPerturbation G ε wE e = ε * wE e := by rw [algoInitPerturbation_def]; rfl

/-- Algorithm 1 edge-weight update `W_e ← W_e - u`. -/
def algoUpdateWeights (wE u : G.edgeSet → ℝ) : G.edgeSet → ℝ := wE - u

/-- Definitional equation for `algoUpdateWeights`. -/
theorem algoUpdateWeights_def (wE u : G.edgeSet → ℝ) :
    algoUpdateWeights G wE u = wE - u := by rw [algoUpdateWeights]

/-- Pointwise evaluation of `algoUpdateWeights`. -/
@[simp, grind =]
theorem algoUpdateWeights_apply (wE u : G.edgeSet → ℝ) (e : G.edgeSet) :
    algoUpdateWeights G wE u e = wE e - u e := by rw [algoUpdateWeights_def]; rfl

/-- Algorithm 1 edge-weight normalization `W_e ← W_e / max(W_e)` on a nonempty edge set. -/
def algoNormalizeWeights [Fintype G.edgeSet] [Nonempty G.edgeSet] (wE : G.edgeSet → ℝ) :
    G.edgeSet → ℝ := (Finset.univ.sup' Finset.univ_nonempty wE)⁻¹ • wE

/-- Definitional equation for `algoNormalizeWeights`. -/
theorem algoNormalizeWeights_def [Fintype G.edgeSet] [Nonempty G.edgeSet] (wE : G.edgeSet → ℝ) :
    algoNormalizeWeights G wE = (Finset.univ.sup' Finset.univ_nonempty wE)⁻¹ • wE := by
  rw [algoNormalizeWeights]

/-- Pointwise evaluation of `algoNormalizeWeights`. -/
@[simp, grind =]
theorem algoNormalizeWeights_apply [Fintype G.edgeSet] [Nonempty G.edgeSet] (wE : G.edgeSet → ℝ)
    (e : G.edgeSet) :
    algoNormalizeWeights G wE e = (Finset.univ.sup' Finset.univ_nonempty wE)⁻¹ * wE e := by
  rw [algoNormalizeWeights_def]; rfl

/-- When `0 < max wE`, every normalized weight is at most `1`. -/
theorem algoNormalizeWeights_le_one [Fintype G.edgeSet] [Nonempty G.edgeSet] {wE : G.edgeSet → ℝ}
    (hmax : 0 < Finset.univ.sup' Finset.univ_nonempty wE) (e : G.edgeSet) :
    algoNormalizeWeights G wE e ≤ 1 := by
  rw [algoNormalizeWeights_apply]
  exact (mul_le_mul_of_nonneg_left (Finset.le_sup' wE (Finset.mem_univ e))
    (inv_nonneg.mpr hmax.le)).trans_eq (inv_mul_cancel₀ hmax.ne')

/-- When `0 < max wE`, the maximum of `algoNormalizeWeights` is `1`. -/
theorem sup'_algoNormalizeWeights_eq_one [Fintype G.edgeSet] [Nonempty G.edgeSet]
    {wE : G.edgeSet → ℝ} (hmax : 0 < Finset.univ.sup' Finset.univ_nonempty wE) :
    Finset.univ.sup' Finset.univ_nonempty (algoNormalizeWeights G wE) = 1 := by
  refine le_antisymm (Finset.sup'_le _ _ fun e _ ↦ algoNormalizeWeights_le_one G hmax e) ?_
  obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty wE
  rw [← show algoNormalizeWeights G wE e₀ = 1 by
    rw [algoNormalizeWeights_apply, ← he₀, inv_mul_cancel₀ hmax.ne']]
  exact Finset.le_sup' (algoNormalizeWeights G wE) (Finset.mem_univ e₀)

/-- Strictly positive edge weights remain strictly positive under `algoNormalizeWeights`. -/
theorem algoNormalizeWeights_pos [Fintype G.edgeSet] [Nonempty G.edgeSet] {wE : G.edgeSet → ℝ}
    (hwE : ∀ e, 0 < wE e) (e : G.edgeSet) : 0 < algoNormalizeWeights G wE e := by
  obtain ⟨e₀⟩ := ‹Nonempty G.edgeSet›; rw [algoNormalizeWeights_apply]
  exact mul_pos (inv_pos.mpr (lt_of_lt_of_le (hwE e₀) (Finset.le_sup' wE (Finset.mem_univ e₀))))
    (hwE e)

/-- Thresholded subgraph `H` obtained by removing all edges with weight `> c`. -/
def thresholdGraph (wE : G.edgeSet → ℝ) (c : ℝ) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, wE ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr h⟩ ≤ c
  symm := ⟨fun _ _ ⟨h, hw⟩ ↦ ⟨h.symm, by simpa only [Subtype.ext_iff, Sym2.eq_swap] using hw⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩

/-- Adjacency characterization for `thresholdGraph`. -/
@[simp, grind =]
theorem thresholdGraph_adj (wE : G.edgeSet → ℝ) (c : ℝ) (u v : V) :
    (thresholdGraph G wE c).Adj u v ↔
      ∃ h : G.Adj u v, wE ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr h⟩ ≤ c := Iff.rfl

/-- On an edge `h : G.Adj u v`, adjacency in `thresholdGraph` holds iff `wE ⟨s(u, v), _⟩ ≤ c`. -/
theorem thresholdGraph_adj_iff_of_adj (wE : G.edgeSet → ℝ) (c : ℝ) {u v : V} (h : G.Adj u v) :
    (thresholdGraph G wE c).Adj u v ↔ wE ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr h⟩ ≤ c :=
  (thresholdGraph_adj G wE c u v).trans ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨h, hw⟩⟩

/-- Removing edges above a threshold always yields a subgraph of `G`. -/
theorem thresholdGraph_le (wE : G.edgeSet → ℝ) (c : ℝ) : thresholdGraph G wE c ≤ G :=
  fun u v h ↦ ((thresholdGraph_adj G wE c u v).mp h).1

/-- Larger thresholds retain more edges. -/
theorem thresholdGraph_mono (wE : G.edgeSet → ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    thresholdGraph G wE c₁ ≤ thresholdGraph G wE c₂ := fun u v huv ↦ by
  rcases (thresholdGraph_adj G wE c₁ u v).mp huv with ⟨h, hw⟩
  exact (thresholdGraph_adj G wE c₂ u v).mpr ⟨h, hw.trans hc⟩

/-- If every edge weight is at most `c`, then `thresholdGraph G wE c = G`. -/
theorem thresholdGraph_eq_self_of_le {wE : G.edgeSet → ℝ} {c : ℝ} (hle : ∀ e, wE e ≤ c) :
    thresholdGraph G wE c = G := by
  ext u v; rw [thresholdGraph_adj]; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hle _⟩⟩

/-- If every edge weight strictly exceeds `c`, then `thresholdGraph G wE c = ⊥`. -/
theorem thresholdGraph_eq_bot_of_lt {wE : G.edgeSet → ℝ} {c : ℝ} (hlt : ∀ e, c < wE e) :
    thresholdGraph G wE c = ⊥ := by
  ext u v; rw [thresholdGraph_adj, SimpleGraph.bot_adj]
  exact ⟨fun ⟨_, hw⟩ ↦ absurd hw (not_le_of_gt (hlt _)), False.elim⟩

end AlgorithmOneWeights

section AlgorithmOneEuler

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (o : (Graph.ofSimpleGraph G).Orientation)

/-- Explicit Euler iteration operator `I - h L` on `EuclideanSpace ℝ G.edgeSet` in Algorithm 1. -/
def eulerStepCLM (wV : V → ℝ) (wE : G.edgeSet → ℝ) (h : ℝ) :
    EuclideanSpace ℝ G.edgeSet →L[ℝ] EuclideanSpace ℝ G.edgeSet :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ G.edgeSet) - h • edgeLaplacianCLM G o wV wE

/-- Definitional equation for `eulerStepCLM`. -/
theorem eulerStepCLM_def (wV : V → ℝ) (wE : G.edgeSet → ℝ) (h : ℝ) :
    eulerStepCLM G o wV wE h =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ G.edgeSet) - h • edgeLaplacianCLM G o wV wE := by
  rw [eulerStepCLM]

/-- Explicit Euler update map `u ↦ (I - h L) u` in Algorithm 1. -/
def eulerStep (wV : V → ℝ) (wE : G.edgeSet → ℝ) (h : ℝ) (u : EuclideanSpace ℝ G.edgeSet) :
    EuclideanSpace ℝ G.edgeSet := eulerStepCLM G o wV wE h u

/-- Definitional equation for `eulerStep`. -/
theorem eulerStep_def (wV : V → ℝ) (wE : G.edgeSet → ℝ) (h : ℝ) (u : EuclideanSpace ℝ G.edgeSet) :
    eulerStep G o wV wE h u = eulerStepCLM G o wV wE h u := by rw [eulerStep]

/-- Application formula for `eulerStepCLM`. -/
@[simp, grind =]
theorem eulerStepCLM_apply (wV : V → ℝ) (wE : G.edgeSet → ℝ) (h : ℝ)
    (u : EuclideanSpace ℝ G.edgeSet) :
    eulerStepCLM G o wV wE h u = u - h • edgeLaplacianCLM G o wV wE u := by
  rw [eulerStepCLM_def]; rfl

/-- Application formula for `eulerStep`. -/
@[simp, grind =]
theorem eulerStep_apply (wV : V → ℝ) (wE : G.edgeSet → ℝ) (h : ℝ)
    (u : EuclideanSpace ℝ G.edgeSet) :
    eulerStep G o wV wE h u = u - h • edgeLaplacianCLM G o wV wE u := by
  rw [eulerStep_def, eulerStepCLM_apply]

/-- **Explicit Euler stability bound**: if `[Nonempty G.edgeSet]`, `∀ v, 0 ≤ wV v`, `0 ≤ h`, and
`h * λ_max(L) ≤ 2`, then `‖I - h L‖ ≤ 1`. -/
theorem opNorm_eulerStepCLM_le_one [Nonempty G.edgeSet] {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hstep : h * (posSemidef_edgeLaplacian G o hwV wE).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ 2) :
    ‖eulerStepCLM G o wV wE h‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  have hpsd := posSemidef_edgeLaplacian G o hwV wE
  have hB := isHermitian_edgeLaplacian G o wV wE
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hparseval : ∀ v : EuclideanSpace ℝ G.edgeSet,
      ∑ k : Fin (Fintype.card G.edgeSet), ‖b.repr v k‖ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    simpa only [b.repr_apply_apply] using b.sum_sq_norm_inner_right v
  have hcoord : ∀ k : Fin (Fintype.card G.edgeSet),
      b.repr (eulerStepCLM G o wV wE h u) k = (1 - h * hB.eigenvalues₀ k) * b.repr u k :=
    fun k ↦ by
      rw [eulerStepCLM_apply, b.repr_apply_apply, inner_sub_right, real_inner_smul_right,
        ← inner_edgeLaplacianCLM_symm,
        show edgeLaplacianCLM G o wV wE (b k) = hB.eigenvalues₀ k • b k from
          (edgeLaplacianCLM_apply G o wV wE (b k)).trans
            (hT.apply_eigenvectorBasis finrank_euclideanSpace k),
        real_inner_smul_left, ← b.repr_apply_apply]; ring
  have hsq : ‖eulerStepCLM G o wV wE h u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← hparseval (eulerStepCLM G o wV wE h u), ← hparseval u]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hcoord k, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hprod_nn : 0 ≤ h * hB.eigenvalues₀ k := mul_nonneg hh (hpsd.eigenvalues₀_nonneg k)
    have hprod_le : h * hB.eigenvalues₀ k ≤ 2 :=
      (mul_le_mul_of_nonneg_left (hB.eigenvalues₀_antitone (Fin.zero_le k)) hh).trans hstep
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (by nlinarith : (1 - h * hB.eigenvalues₀ k) ^ 2 ≤ 1)
        (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) hsq

/-- Under `0 < h < 2 / λ_max(L)` (Step 4 of Algorithm 1) and positive weights, `‖I - h L‖ ≤ 1`. -/
theorem opNorm_eulerStepCLM_le_one_of_lt_two_div [Nonempty G.edgeSet] {wV : V → ℝ}
    (hwV : ∀ v, 0 < wV v) {wE : G.edgeSet → ℝ} (hwE : ∀ e, 0 < wE e) {h : ℝ} (hh : 0 < h)
    (hlt : h < 2 / (posSemidef_edgeLaplacian G o (fun v ↦ (hwV v).le) wE).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩) :
    ‖eulerStepCLM G o wV wE h‖ ≤ 1 :=
  opNorm_eulerStepCLM_le_one G o (fun v ↦ (hwV v).le) wE hh.le
    ((lt_div_iff₀ (lt_of_lt_of_le (minPosEigenvalue_pos G o hwV hwE)
      (minPosEigenvalue_le_eigenvalues₀_zero G o hwV hwE))).mp hlt).le

/-- Pointwise norm contraction for `eulerStep` under `h * λ_max(L) ≤ 2`. -/
theorem norm_eulerStep_le [Nonempty G.edgeSet] {wV : V → ℝ} (hwV : ∀ v, 0 ≤ wV v)
    (wE : G.edgeSet → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hstep : h * (posSemidef_edgeLaplacian G o hwV wE).isHermitian.eigenvalues₀
      ⟨0, Fintype.card_pos⟩ ≤ 2) (u : EuclideanSpace ℝ G.edgeSet) :
    ‖eulerStep G o wV wE h u‖ ≤ ‖u‖ := by
  rw [eulerStep_def]
  exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
    (opNorm_eulerStepCLM_le_one G o hwV wE hh hstep) (norm_nonneg u)).trans_eq (one_mul _))

/-- `eulerStep` preserves `ker(L)ᗮ`. -/
theorem eulerStep_mem_orthogonal_ker (wV : V → ℝ) (wE : G.edgeSet → ℝ) (h : ℝ)
    {u : EuclideanSpace ℝ G.edgeSet}
    (hu : u ∈ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ) :
    eulerStep G o wV wE h u ∈ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap)ᗮ := by
  intro k hk; have hLk : edgeLaplacianCLM G o wV wE k = 0 := LinearMap.mem_ker.mp hk
  rw [eulerStep_apply, inner_sub_right, real_inner_smul_right, ← inner_edgeLaplacianCLM_symm,
    hLk, inner_zero_left, mul_zero, sub_zero]; exact hu k hk

end AlgorithmOneEuler

/-! ### 4. Section 4.4 Errata Counterexamples (`P₃` and `K₄`) -/

section Section44Errata

private lemma pathThree_edge_mem_iff (e : (SimpleGraph.pathGraph 3).edgeSet) :
    e.1 = s(0, 1) ∨ e.1 = s(1, 2) := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with
  | _ u v => rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
             fin_cases u <;> fin_cases v <;> simp_all

private lemma pathThree_card_edgeSet : Fintype.card (SimpleGraph.pathGraph 3).edgeSet = 2 := by
  let e₀ : (SimpleGraph.pathGraph 3).edgeSet := ⟨s(0, 1), by decide⟩
  let e₁ : (SimpleGraph.pathGraph 3).edgeSet := ⟨s(1, 2), by decide⟩
  have huniv : (Finset.univ : Finset (SimpleGraph.pathGraph 3).edgeSet) = {e₀, e₁} := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff]; exact pathThree_edge_mem_iff e
  rw [← Finset.card_univ, huniv, Finset.card_pair (by simp [e₀, e₁, Subtype.ext_iff])]

private lemma pathThree_edge_sign
    (o : (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).Orientation)
    (e : (SimpleGraph.pathGraph 3).edgeSet) {u v : Fin 3} (he : e.1 = s(u, v)) :
    (edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e u) ^ 2 = 1 ∧
      edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e v =
        -edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e u := by
  rcases Sym2.eq_iff.mp (he ▸ (o.isLink e).1.symm) with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · have hu := ht ▸ edgeIncidenceMatrix_apply_tail (SimpleGraph.pathGraph 3) o e
    have hv := hh ▸ edgeIncidenceMatrix_apply_head (SimpleGraph.pathGraph 3) o e
    exact ⟨by rw [hu]; norm_num, by rw [hu, hv]⟩
  · have hu := hh ▸ edgeIncidenceMatrix_apply_head (SimpleGraph.pathGraph 3) o e
    have hv := ht ▸ edgeIncidenceMatrix_apply_tail (SimpleGraph.pathGraph 3) o e
    exact ⟨by rw [hu]; norm_num, by rw [hu, hv]; ring⟩

private lemma pathThree_unit_entries
    (o : (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).Orientation)
    (e₀ e₁ : (SimpleGraph.pathGraph 3).edgeSet) (he₀ : e₀.1 = s(0, 1)) (he₁ : e₁.1 = s(1, 2)) :
    let s : ℝ := edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₀ 1 *
      edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₁ 1
    s ^ 2 = 1 ∧
      edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) e₀ e₀ = 2 ∧
      edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) e₁ e₁ = 2 ∧
      edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) e₀ e₁ = s ∧
      edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) e₁ e₀ = s := by
  have h0_2 : edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₀ 2 = 0 :=
    edgeIncidenceMatrix_apply_of_not_mem _ o (by rw [he₀, Sym2.mem_iff]; decide)
  have h1_0 : edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₁ 0 = 0 :=
    edgeIncidenceMatrix_apply_of_not_mem _ o (by rw [he₁, Sym2.mem_iff]; decide)
  obtain ⟨h0_sq, h0_1⟩ := pathThree_edge_sign o e₀ he₀
  obtain ⟨h1_sq, h1_2⟩ := pathThree_edge_sign o e₁ he₁
  have hL01 : edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) e₀ e₁ =
      edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₀ 1 *
        edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₁ 1 := by
    rw [edgeLaplacian_apply]; simp only [Real.sqrt_one, inv_one, one_mul, mul_one,
      Fin.sum_univ_three, h0_2, h1_0, zero_mul, mul_zero, add_zero, zero_add]
  refine ⟨by rw [mul_pow, h0_1, neg_sq, h0_sq, h1_sq, mul_one], ?_, ?_, hL01, ?_⟩
  · rw [edgeLaplacian_apply]; simp only [Real.sqrt_one, inv_one, one_mul, mul_one,
      Fin.sum_univ_three]; rw [h0_1, h0_2]; nlinarith [h0_sq]
  · rw [edgeLaplacian_apply]; simp only [Real.sqrt_one, inv_one, one_mul, mul_one,
      Fin.sum_univ_three]; rw [h1_0, h1_2]; nlinarith [h1_sq]
  · rw [(isSymm_edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1)).apply
      e₀ e₁, hL01]

private lemma pathThree_unit_eigenmode
    (o : (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).Orientation)
    (e₀ e₁ : (SimpleGraph.pathGraph 3).edgeSet) (he₀ : e₀.1 = s(0, 1)) (he₁ : e₁.1 = s(1, 2))
    (α : ℝ) (hα : α ^ 2 = 1) :
    let s : ℝ := edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₀ 1 *
      edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₁ 1
    let v : EuclideanSpace ℝ (SimpleGraph.pathGraph 3).edgeSet :=
      WithLp.toLp 2 (fun e ↦ if e = e₀ then (Real.sqrt 2)⁻¹ else α * s * (Real.sqrt 2)⁻¹)
    ‖v‖ = 1 ∧
      edgeLaplacianCLM (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) v = (2 + α) • v := by
  have he_ne : e₀ ≠ e₁ := fun h ↦ by
    have : (s(0, 1) : Sym2 (Fin 3)) = s(1, 2) :=
      he₀.symm.trans ((congrArg Subtype.val h).trans he₁)
    revert this; decide
  have huniv : (Finset.univ : Finset (SimpleGraph.pathGraph 3).edgeSet) = {e₀, e₁} := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, he₀, he₁]; exact pathThree_edge_mem_iff e
  obtain ⟨hs_sq, hL00, hL11, hL01, hL10⟩ := pathThree_unit_entries o e₀ e₁ he₀ he₁
  let s := edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₀ 1 *
    edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₁ 1
  let c := (Real.sqrt 2)⁻¹
  have hc_sq : c ^ 2 = 1 / 2 := by dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let v : EuclideanSpace ℝ (SimpleGraph.pathGraph 3).edgeSet :=
    WithLp.toLp 2 (fun e ↦ if e = e₀ then c else α * s * c)
  have hnorm : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_pair he_ne, one_pow]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [show v e₀ = c by simp [v], show v e₁ = α * s * c by simp [v, he_ne.symm],
      show c ^ 2 + (α * s * c) ^ 2 = c ^ 2 * (1 + α ^ 2 * s ^ 2) by ring, hc_sq, hα, hs_sq]
    norm_num
  refine ⟨hnorm, ?_⟩; ext e
  change (edgeLaplacianCLM (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) v).ofLp e =
    ((2 + α) • v).ofLp e
  rw [ofLp_edgeLaplacianCLM, Matrix.mulVec, PiLp.smul_apply, smul_eq_mul]
  change dotProduct (edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) e)
    v.ofLp = (2 + α) * v.ofLp e
  rw [dotProduct, huniv, Finset.sum_pair he_ne]
  have hv0 : v.ofLp e₀ = c := by simp [v]
  have hv1 : v.ofLp e₁ = α * s * c := by simp [v, he_ne.symm]
  rcases pathThree_edge_mem_iff e with he | he
  · rw [Subtype.ext (he.trans he₀.symm), hL00, hL01, hv0, hv1,
      show 2 * c + s * (α * s * c) = (2 + α * s ^ 2) * c by ring, hs_sq]; ring
  · rw [Subtype.ext (he.trans he₁.symm), hL10, hL11, hv0, hv1,
      show s * c + 2 * (α * s * c) = (1 + 2 * α) * s * c by ring, ← hα]; ring

/-- **Explicit spectrum of `P₃` with unit weights**: for any orientation `o`, the eigenvalues are
`3` and `1`, `minPosEigenvalue = 1`, and there is a unit eigenmode `u₀ ∈ ker(L)ᗮ` for `1`. -/
theorem pathThree_unit_spectrum
    (o : (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).Orientation) :
    (isHermitian_edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1)).eigenvalues₀
        ⟨0, by rw [pathThree_card_edgeSet]; omega⟩ = 3 ∧
      (isHermitian_edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1)).eigenvalues₀
        ⟨1, by rw [pathThree_card_edgeSet]; omega⟩ = 1 ∧
      minPosEigenvalue (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) = 1 ∧
      ∃ u₀ : EuclideanSpace ℝ (SimpleGraph.pathGraph 3).edgeSet,
        ‖u₀‖ = 1 ∧
        u₀ ∈ (LinearMap.ker (edgeLaplacianCLM (SimpleGraph.pathGraph 3) o
          (fun _ ↦ 1) (fun _ ↦ 1)).toLinearMap)ᗮ ∧
        edgeLaplacianCLM (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) u₀ = u₀ := by
  have hB := isHermitian_edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1)
  let e₀ : (SimpleGraph.pathGraph 3).edgeSet := ⟨s(0, 1), by decide⟩
  let e₁ : (SimpleGraph.pathGraph 3).edgeSet := ⟨s(1, 2), by decide⟩
  let _ : Nonempty (SimpleGraph.pathGraph 3).edgeSet := ⟨e₀⟩
  have he_ne : e₀ ≠ e₁ := by simp [e₀, e₁, Subtype.ext_iff]
  have huniv : (Finset.univ : Finset (SimpleGraph.pathGraph 3).edgeSet) = {e₀, e₁} := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff]; exact pathThree_edge_mem_iff e
  obtain ⟨hs_sq, hL00, hL11, hL01, hL10⟩ := pathThree_unit_entries o e₀ e₁ rfl rfl
  let s := edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₀ 1 *
    edgeIncidenceMatrix (SimpleGraph.pathGraph 3) o e₁ 1
  have hquad : ∀ x : EuclideanSpace ℝ (SimpleGraph.pathGraph 3).edgeSet,
      ⟪x, (edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1)).toEuclideanLin x⟫_ℝ =
        2 * x e₀ ^ 2 + 2 * s * x e₀ * x e₁ + 2 * x e₁ ^ 2 := fun x ↦ by
    rw [← edgeLaplacianCLM_apply, edgeLaplacianCLM_def, Matrix.inner_toEuclideanCLM, dotProduct]
    simp only [Matrix.mulVec, dotProduct]
    rw [huniv, Finset.sum_pair he_ne, Finset.sum_pair he_ne, Finset.sum_pair he_ne,
      hL00, hL01, hL10, hL11]
    change x.ofLp e₀ * (2 * x.ofLp e₀ + s * x.ofLp e₁) +
      x.ofLp e₁ * (s * x.ofLp e₀ + 2 * x.ofLp e₁) = _; ring
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (SimpleGraph.pathGraph 3).edgeSet,
      ‖x‖ ^ 2 = x e₀ ^ 2 + x e₁ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_pair he_ne]; simp [Real.norm_eq_abs, sq_abs]
  obtain ⟨hv₁_norm, hLv₁'⟩ := pathThree_unit_eigenmode o e₀ e₁ rfl rfl (-1) (by norm_num)
  obtain ⟨hv₂_norm, hLv₂'⟩ := pathThree_unit_eigenmode o e₀ e₁ rfl rfl 1 (by norm_num)
  set v₁ : EuclideanSpace ℝ (SimpleGraph.pathGraph 3).edgeSet :=
    WithLp.toLp 2 (fun e ↦ if e = e₀ then (Real.sqrt 2)⁻¹ else (-1) * s * (Real.sqrt 2)⁻¹)
  set v₂ : EuclideanSpace ℝ (SimpleGraph.pathGraph 3).edgeSet :=
    WithLp.toLp 2 (fun e ↦ if e = e₀ then (Real.sqrt 2)⁻¹ else 1 * s * (Real.sqrt 2)⁻¹)
  have hLv₁ : edgeLaplacianCLM (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) v₁ = v₁ := by
    simpa only [show (2 : ℝ) + (-1) = 1 by norm_num, one_smul] using hLv₁'
  have hLv₂ : edgeLaplacianCLM (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) v₂ =
      (3 : ℝ) • v₂ := by simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hLv₂'
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx0 : Fin (Fintype.card (SimpleGraph.pathGraph 3).edgeSet) :=
    ⟨0, by rw [pathThree_card_edgeSet]; omega⟩
  let idx1 : Fin (Fintype.card (SimpleGraph.pathGraph 3).edgeSet) :=
    ⟨1, by rw [pathThree_card_edgeSet]; omega⟩
  have hidx1_last : idx1 = ⟨Fintype.card (SimpleGraph.pathGraph 3).edgeSet - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    ext; change 1 = Fintype.card (SimpleGraph.pathGraph 3).edgeSet - 1; rw [pathThree_card_edgeSet]
  have hinner : ∀ k, ⟪b k, (edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1)
      (fun _ ↦ 1)).toEuclideanLin (b k)⟫_ℝ = hB.eigenvalues₀ k := fun k ↦ by
    rw [hT.apply_eigenvectorBasis finrank_euclideanSpace k, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]; rfl
  have hlam0_eq : hB.eigenvalues₀ idx0 = 3 := by
    refine le_antisymm ?_ ?_
    · have hle := show ⟪b idx0, (edgeLaplacian (SimpleGraph.pathGraph 3) o (fun _ ↦ 1)
          (fun _ ↦ 1)).toEuclideanLin (b idx0)⟫_ℝ ≤ 3 * ‖b idx0‖ ^ 2 by
        rw [hquad, hnorm_sq]; nlinarith [sq_nonneg (b idx0 e₀ - s * b idx0 e₁), hs_sq]
      rw [hinner idx0, b.orthonormal.1 idx0, one_pow, mul_one] at hle; exact hle
    · have hup := hB.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v₂
      rw [← edgeLaplacianCLM_apply, hLv₂, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hv₂_norm] at hup; simpa [idx0] using hup
  have hlam1_eq : hB.eigenvalues₀ idx1 = 1 := by
    refine le_antisymm ?_ ?_
    · have hlo := hB.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v₁
      rw [← edgeLaplacianCLM_apply, hLv₁, real_inner_self_eq_norm_sq, hv₁_norm, ← hidx1_last]
        at hlo; simpa using hlo
    · have hge := show ‖b idx1‖ ^ 2 ≤ ⟪b idx1, (edgeLaplacian (SimpleGraph.pathGraph 3) o
          (fun _ ↦ 1) (fun _ ↦ 1)).toEuclideanLin (b idx1)⟫_ℝ by
        rw [hquad, hnorm_sq]; nlinarith [sq_nonneg (b idx1 e₀ + s * b idx1 e₁), hs_sq]
      rw [hinner idx1, b.orthonormal.1 idx1, one_pow] at hge; exact hge
  have hmin_eq : minPosEigenvalue (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [hlam1_eq] using minPosEigenvalue_le_of_pos (SimpleGraph.pathGraph 3) o
        (wV := fun _ ↦ 1) (wE := fun _ ↦ 1) (k := idx1) (by rw [hlam1_eq]; exact zero_lt_one)
    · rcases (mem_posEigenvalueSet_iff (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) _).mp
        (minPosEigenvalue_mem_posEigenvalueSet (SimpleGraph.pathGraph 3) o (wV := fun _ ↦ 1)
          (fun _ ↦ zero_lt_one) (wE := fun _ ↦ 1) (fun _ ↦ zero_lt_one)) with ⟨k, hk, _⟩
      have hklt : (k : ℕ) < 2 := pathThree_card_edgeSet ▸ k.isLt
      exact calc 1 = hB.eigenvalues₀ idx1 := hlam1_eq.symm
        _ ≤ hB.eigenvalues₀ k := hB.eigenvalues₀_antitone
            (Fin.le_def.mpr (by change (k : ℕ) ≤ 1; omega))
        _ = minPosEigenvalue (SimpleGraph.pathGraph 3) o (fun _ ↦ 1) (fun _ ↦ 1) := hk
  have hv₁_orth : v₁ ∈ (LinearMap.ker (edgeLaplacianCLM (SimpleGraph.pathGraph 3) o
      (fun _ ↦ 1) (fun _ ↦ 1)).toLinearMap)ᗮ := by
    rw [ker_edgeLaplacianCLM_eq_bot_of_isAcyclic (SimpleGraph.pathGraph 3) o
      (SimpleGraph.isAcyclic_pathGraph 3) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one),
      Submodule.bot_orthogonal_eq_top]; trivial
  exact ⟨hlam0_eq, hlam1_eq, hmin_eq, v₁, hv₁_norm, hv₁_orth, hLv₁⟩

/-- **Section 4.4 erratum counterexample on `P₃`**: `SimpleGraph.pathGraph 3` is connected with
positive unit weights and `ker(L) = ⊥`, its eigenvalues are `1 ≠ 0` and `3`, and
`u(t) = exp (-t) u₀` satisfies `‖u(t)‖ > exp (-3 t) ‖u(0)‖` for all `t > 0`. -/
theorem pathThree_counterexample_errata :
    let G := SimpleGraph.pathGraph 3; let wV : Fin 3 → ℝ := fun _ ↦ 1
    let wE : G.edgeSet → ℝ := fun _ ↦ 1
    let hB := isHermitian_edgeLaplacian G pathThreeOrientation wV wE
    G.Connected ∧ (∀ v, 0 < wV v) ∧ (∀ e, 0 < wE e) ∧
      LinearMap.ker (edgeLaplacianCLM G pathThreeOrientation wV wE).toLinearMap = ⊥ ∧
      (∀ k, hB.eigenvalues₀ k ≠ 0) ∧
      hB.eigenvalues₀ ⟨0, by rw [pathThree_card_edgeSet]; omega⟩ = 3 ∧
      hB.eigenvalues₀ ⟨1, by rw [pathThree_card_edgeSet]; omega⟩ = 1 ∧
      minPosEigenvalue G pathThreeOrientation wV wE = 1 ∧
      ∃ u : ℝ → EuclideanSpace ℝ G.edgeSet,
        ‖u 0‖ = 1 ∧
        u 0 ∈ (LinearMap.ker (edgeLaplacianCLM G pathThreeOrientation wV wE).toLinearMap)ᗮ ∧
        (∀ t : ℝ, HasDerivAt u (-edgeLaplacianCLM G pathThreeOrientation wV wE (u t)) t) ∧
        (∀ t > 0, Real.exp (-3 * t) * ‖u 0‖ < ‖u t‖) := by
  dsimp only
  have hB := isHermitian_edgeLaplacian (SimpleGraph.pathGraph 3) pathThreeOrientation
    (fun _ ↦ 1) (fun _ ↦ 1)
  obtain ⟨h0, h1, hmin, u₀, hu₀_norm, hu₀_orth, hLu₀⟩ :=
    pathThree_unit_spectrum pathThreeOrientation
  have hker := ker_edgeLaplacianCLM_eq_bot_of_isAcyclic (SimpleGraph.pathGraph 3)
    pathThreeOrientation (SimpleGraph.isAcyclic_pathGraph 3)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
  have hne0 : ∀ k : Fin (Fintype.card (SimpleGraph.pathGraph 3).edgeSet),
      hB.eigenvalues₀ k ≠ 0 := fun k ↦ by
    have hklt : (k : ℕ) < 2 := pathThree_card_edgeSet ▸ k.isLt
    rcases (by omega : (k : ℕ) = 0 ∨ (k : ℕ) = 1) with hk0 | hk1
    · rw [show k = ⟨0, by rw [pathThree_card_edgeSet]; omega⟩ from Fin.ext hk0, h0]; norm_num
    · rw [show k = ⟨1, by rw [pathThree_card_edgeSet]; omega⟩ from Fin.ext hk1, h1]; norm_num
  let u : ℝ → EuclideanSpace ℝ (SimpleGraph.pathGraph 3).edgeSet := fun t ↦ Real.exp (-t) • u₀
  have hu0 : u 0 = u₀ := by simp [u]
  have hderiv : ∀ t : ℝ, HasDerivAt u (-edgeLaplacianCLM (SimpleGraph.pathGraph 3)
      pathThreeOrientation (fun _ ↦ 1) (fun _ ↦ 1) (u t)) t := fun t ↦ by
    refine ((by simpa using (hasDerivAt_id' t).neg.exp :
      HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t).smul_const u₀).congr_deriv ?_
    change (-Real.exp (-t)) • u₀ = -edgeLaplacianCLM (SimpleGraph.pathGraph 3)
      pathThreeOrientation (fun _ ↦ 1) (fun _ ↦ 1) (Real.exp (-t) • u₀)
    rw [map_smul, hLu₀, neg_smul]
  refine ⟨SimpleGraph.connected_pathGraph_add_one 2, (fun _ ↦ zero_lt_one), (fun _ ↦ zero_lt_one),
    hker, hne0, h0, h1, hmin, u, by rw [hu0, hu₀_norm], by rwa [hu0], hderiv, fun t ht ↦ ?_⟩
  rw [hu0, hu₀_norm, mul_one, show ‖u t‖ = Real.exp (-t) by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t)), hu₀_norm, mul_one],
    Real.exp_lt_exp]; linarith

/-- **Section 4.4 erratum counterexample on `K₄`**: `⊤ : SimpleGraph (Fin 4)` is connected with
`6` edges and positive unit weights, yet `dim ker(L) = 3`, so `λ₁ = λ₂ = λ₃ = 0`. -/
theorem kFour_counterexample_errata :
    let G := (⊤ : SimpleGraph (Fin 4))
    let wV : Fin 4 → ℝ := fun _ ↦ 1; let wE : G.edgeSet → ℝ := fun _ ↦ 1
    ∃ o : (Graph.ofSimpleGraph G).Orientation,
      G.Connected ∧ Fintype.card G.edgeSet = 6 ∧ (∀ v, 0 < wV v) ∧ (∀ e, 0 < wE e) ∧
        Module.finrank ℝ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap) = 3 ∧
        (∀ i : Fin (Fintype.card G.edgeSet), 3 ≤ (i : ℕ) →
          (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀ i = 0) ∧
        (∀ i : Fin (Fintype.card G.edgeSet), (i : ℕ) < 3 →
          0 < (isHermitian_edgeLaplacian G o wV wE).eigenvalues₀ i) ∧
        0 < minPosEigenvalue G o wV wE := by
  dsimp only
  let G := (⊤ : SimpleGraph (Fin 4)); let wV : Fin 4 → ℝ := fun _ ↦ 1
  let wE : G.edgeSet → ℝ := fun _ ↦ 1; let o := Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph G)
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    by_cases huv : u = v; · exact huv ▸ SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv
  have hE : Fintype.card G.edgeSet = 6 := by
    rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]; decide
  have hC : Fintype.card G.ConnectedComponent = 1 := by
    rw [← Nat.card_eq_fintype_card, SimpleGraph.card_connectedComponent_eq_one_iff]; exact hconn
  have hbetti := finrank_ker_edgeLaplacianCLM_add G o (wV := wV) (fun _ ↦ zero_lt_one)
    (wE := wE) (fun _ ↦ zero_lt_one)
  have hker_dim :
      Module.finrank ℝ (LinearMap.ker (edgeLaplacianCLM G o wV wE).toLinearMap) = 3 := by
    rw [Fintype.card_fin, hE, hC] at hbetti; omega
  have hrange :
      Module.finrank ℝ (LinearMap.range (edgeLaplacianCLM G o wV wE).toLinearMap) = 3 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (edgeLaplacianCLM G o wV wE).toLinearMap
    rw [finrank_euclideanSpace, hE, hker_dim] at hrk; omega
  have hrank : (edgeLaplacian G o wV wE).rank = 3 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin,
      ← show (edgeLaplacianCLM G o wV wE).toLinearMap = (edgeLaplacian G o wV wE).toEuclideanLin
        from LinearMap.ext fun x ↦ edgeLaplacianCLM_apply G o wV wE x, hrange]
  have hpsd := posSemidef_edgeLaplacian G o (fun _ ↦ zero_le_one) wE
  have hB := isHermitian_edgeLaplacian G o wV wE
  have hzero : ∀ i : Fin (Fintype.card G.edgeSet), 3 ≤ (i : ℕ) → hB.eigenvalues₀ i = 0 :=
    fun i hi ↦ hpsd.eigenvalues₀_eq_zero_of_rank_le hrank.le i hi
  have hpos : ∀ i : Fin (Fintype.card G.edgeSet), (i : ℕ) < 3 → 0 < hB.eigenvalues₀ i := by
    have hcard_nz : Fintype.card {i : Fin (Fintype.card G.edgeSet) // hB.eigenvalues₀ i ≠ 0} = 3 :=
      (hB.rank_eq_card_non_zero_eigenvalues₀).symm.trans hrank
    let f : {i : Fin (Fintype.card G.edgeSet) // hB.eigenvalues₀ i ≠ 0} → Fin 3 :=
      fun i ↦ ⟨i.1.1, lt_of_not_ge fun hi ↦ i.2 (hzero i.1 hi)⟩
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun a b hab ↦ Subtype.ext (Fin.ext (congrArg (fun x : Fin 3 ↦ (x : ℕ)) hab)),
        by rw [hcard_nz, Fintype.card_fin]⟩
    intro i hi; obtain ⟨⟨j, hj⟩, hjeq⟩ := hf_bij.2 ⟨i.1, hi⟩
    have hij : j = i := Fin.ext (congrArg (fun x : Fin 3 ↦ (x : ℕ)) hjeq)
    subst hij; exact lt_of_le_of_ne (hpsd.eigenvalues₀_nonneg j) (Ne.symm hj)
  have hne : Nonempty G.edgeSet := ⟨⟨s(0, 1), by decide⟩⟩
  exact ⟨o, hconn, hE, (fun _ ↦ zero_lt_one), (fun _ ↦ zero_lt_one), hker_dim, hzero, hpos,
    minPosEigenvalue_pos G o (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)⟩

end Section44Errata

end Papers.arxiv_2609_38988

end
