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

public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_2605_21843.JacobianRegularity

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Convergence Analysis of Constant-Step and Diminishing-Step MSA for Logit SUE

Formalizes the constant-step spectral radius and local linear convergence of the Method of
Successive Averages (`MSA`) together with Powell–Sheffi diminishing-step global convergence for
static logit stochastic user equilibrium (`SUE`) in Lean under standard Lean axioms.

## Main declarations

- **Constant-step MSA bounds & local linear convergence**: `msaStepBound`,
  `msaExplicitStepBound`, `msaExplicitStepBound_le_msaStepBound`, `msaLinearOp`,
  `msaLinearOp_mulVec_eq_logitMapJac`, `msaLinearOp_toEuclideanLin_eq_logitMapJac`,
  `spectralRadius_msaLinearOp`, `msaAdaptedNorm`, `msaAdaptedNorm_msaStep_le`,
  `msa_local_linear_convergence`, `msa_local_linear_convergence_of_lt_explicitStepBound`
  (in `Papers.arxiv_2605_21843.LogitNetwork`).
- **Diminishing-step MSA convergence**: `continuousOn_klDrift`, `isMinOn_fiskObjective_iff`,
  `tendsto_msaIter_of_not_summable_of_summable_sq`,
  `tendsto_msaIter_of_isRobbinsMonroStepSize`, `tendsto_msaIter_harmonic`.

## Source correspondence

- `assignment_paper.tex` (`arXiv:2605.21843v2`):
  - `\label{sec:bound}`, `\eqref{eq:step_size_b}`,
    `\eqref{eq:step_size_c}`, `\eqref{eq:conv_rate_def}`, `\eqref{eq:err_evol}`,
    `\eqref{eq:error_evolution}`: `msaStepBound`, `msaExplicitStepBound`,
    `msaExplicitStepBound_le_msaStepBound`, `msaLinearOp`,
    `msaLinearOp_mulVec_eq_logitMapJac`, `spectralRadius_msaLinearOp`,
    `msa_local_linear_convergence`, `msa_local_linear_convergence_of_lt_explicitStepBound`.
  - `\label{sec:background}`, `\label{sec:bound}` (Powell–Sheffi diminishing-step MSA):
    `continuousOn_klDrift`, `isMinOn_fiskObjective_iff`,
    `tendsto_msaIter_of_not_summable_of_summable_sq`,
    `tendsto_msaIter_of_isRobbinsMonroStepSize`, `tendsto_msaIter_harmonic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_21843.LogitNetwork

open Filter Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

section ClusterHelper

/-- If a sequence `x : ℕ → X` stays in `S`, `f` is continuous on `S` at `z ∈ S`, `f (x k) → v`,
and `z` is a cluster point of `x`, then `f z = v`. -/
theorem eq_of_mapClusterPt_continuousOn {X : Type*} [TopologicalSpace X] {S : Set X}
    {f : X → ℝ} {x : ℕ → X} {z : X} {v : ℝ}
    (hx : ∀ k : ℕ, x k ∈ S) (hz : z ∈ S)
    (hf : ContinuousOn f S) (hlim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 v))
    (hclus : MapClusterPt z atTop x) : f z = v := by
  have hmap : map x atTop ≤ 𝓟 S := le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hx))
  have hinf_eq : 𝓝[S] z ⊓ map x atTop = 𝓝 z ⊓ map x atTop := by
    rw [nhdsWithin, inf_assoc, inf_of_le_right hmap]
  exact tendsto_nhds_unique' (hinf_eq ▸ hclus)
    ((hf z hz).tendsto.mono_left inf_le_left)
    ((tendsto_map' hlim).mono_left inf_le_right)

end ClusterHelper

variable {L OD P : Type*} [Fintype L] [DecidableEq L] [Fintype OD] [DecidableEq OD]
  [Fintype P] [DecidableEq P]

/-! ### 1. Constant-Step MSA Step-Size Bounds, Spectral Radius, and Local Linear Convergence -/

/-- Every logit SUE path flow belongs to `N.feasibleSet`. -/
theorem IsLogitSUE.mem_feasibleSet {N : LogitNetwork L OD P} {h : EuclideanSpace ℝ P}
    (hh : N.IsLogitSUE h) : h ∈ N.feasibleSet :=
  (N.mem_feasibleSet_iff h).mpr ((N.isLogitSUE_iff h).mp hh).1

/-- Spectral step-size upper bound `s_g(h) = 2 / (2 - λ_min(K(h)))` for constant-step MSA. -/
noncomputable def msaStepBound (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) : ℝ :=
  2 / (2 - N.minEigenvalueReducedJac h)

lemma msaStepBound_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.msaStepBound h = 2 / (2 - N.minEigenvalueReducedJac h) := rfl

/-- The spectral step-size upper bound `N.msaStepBound h` is strictly positive. -/
theorem msaStepBound_pos (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    0 < N.msaStepBound h := by
  rw [msaStepBound_def]
  exact div_pos two_pos (by linarith [N.minEigenvalueReducedJac_nonpos h])

/-- The spectral step-size upper bound `N.msaStepBound h` never exceeds `1`. -/
theorem msaStepBound_le_one (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) :
    N.msaStepBound h ≤ 1 := by
  rw [msaStepBound_def, div_le_one (by linarith [N.minEigenvalueReducedJac_nonpos h])]
  linarith [N.minEigenvalueReducedJac_nonpos h]

/-- Explicit norm-based step-size upper bound `2 / (2 + θ max_{OD} d_{OD} ‖C'(h)‖)` for
constant-step MSA. -/
noncomputable def msaExplicitStepBound (N : LogitNetwork L OD P) [Nonempty OD]
    (h : EuclideanSpace ℝ P) : ℝ :=
  2 / (2 + N.theta * N.maxDemand * ‖N.pathCostJac h‖)

lemma msaExplicitStepBound_def (N : LogitNetwork L OD P) [Nonempty OD]
    (h : EuclideanSpace ℝ P) :
    N.msaExplicitStepBound h = 2 / (2 + N.theta * N.maxDemand * ‖N.pathCostJac h‖) := rfl

/-- The explicit norm-based step-size upper bound `N.msaExplicitStepBound h` is strictly
positive. -/
theorem msaExplicitStepBound_pos (N : LogitNetwork L OD P) [Nonempty OD]
    (h : EuclideanSpace ℝ P) :
    0 < N.msaExplicitStepBound h := by
  rw [msaExplicitStepBound_def]
  have hnn : 0 ≤ N.theta * N.maxDemand * ‖N.pathCostJac h‖ :=
    mul_nonneg (mul_nonneg N.theta_pos.le N.maxDemand_nonneg) (norm_nonneg _)
  exact div_pos two_pos (by linarith)

/-- On `N.feasibleSet`, the explicit bound `N.msaExplicitStepBound h` is at most the spectral
bound `N.msaStepBound h`. -/
theorem msaExplicitStepBound_le_msaStepBound (N : LogitNetwork L OD P) [Nonempty OD]
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    N.msaExplicitStepBound h ≤ N.msaStepBound h := by
  rw [msaExplicitStepBound_def, msaStepBound_def]
  exact div_le_div_of_nonneg_left zero_le_two
    (by linarith [N.minEigenvalueReducedJac_nonpos h])
    (by linarith [N.neg_bound_le_minEigenvalueReducedJac hh])

/-- Linearized MSA iteration matrix `(1 - s) I + s K(h)` using the reduced Jacobian `K(h)`. -/
noncomputable def msaLinearOp (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (s : ℝ) :
    Matrix P P ℝ :=
  (1 - s) • 1 + s • N.reducedJac h

lemma msaLinearOp_def (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P) (s : ℝ) :
    N.msaLinearOp h s = (1 - s) • 1 + s • N.reducedJac h := rfl

/-- On `N.demandZeroSubspace`, the full linearized MSA operator `(1 - s) I + s L'(h)` agrees with
`N.msaLinearOp h s = (1 - s) I + s K(h)`. -/
theorem msaLinearOp_mulVec_eq_logitMapJac (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P)
    (s : ℝ) {v : EuclideanSpace ℝ P} (hv : v ∈ N.demandZeroSubspace) :
    ((1 - s) • (1 : Matrix P P ℝ) + s • N.logitMapJac h) *ᵥ v =
      N.msaLinearOp h s *ᵥ v := by
  rw [msaLinearOp_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, N.logitMapJac_mulVec_eq_reducedJac h hv]

/-- Linear-operator form of `msaLinearOp_mulVec_eq_logitMapJac` on `N.demandZeroSubspace`. -/
theorem msaLinearOp_toEuclideanLin_eq_logitMapJac (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) (s : ℝ) {v : EuclideanSpace ℝ P} (hv : v ∈ N.demandZeroSubspace) :
    ((1 - s) • (1 : Matrix P P ℝ) + s • N.logitMapJac h).toEuclideanLin v =
      (N.msaLinearOp h s).toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  exact N.msaLinearOp_mulVec_eq_logitMapJac h s hv

/-- `N.demandZeroSubspace` is invariant under `N.msaLinearOp h s`. -/
theorem demandZeroSubspace_invariant_msaLinearOp (N : LogitNetwork L OD P)
    (h : EuclideanSpace ℝ P) (s : ℝ) :
    ∀ v ∈ N.demandZeroSubspace,
      (N.msaLinearOp h s).toEuclideanLin v ∈ N.demandZeroSubspace :=
  N.demandZeroSubspace_invariant_affinePencil h s

private lemma nonempty_path_of_nonempty_od (N : LogitNetwork L OD P) [Nonempty OD] :
    Nonempty P :=
  let ⟨r⟩ := ‹Nonempty OD›; ⟨(N.odNonempty r).choose⟩

private lemma mem_spectrum_msaLinearOp_iff (N : LogitNetwork L OD P) (h : EuclideanSpace ℝ P)
    {s : ℝ} (hs : s ≠ 0) (ν : ℝ) :
    ν ∈ spectrum ℝ (N.msaLinearOp h s) ↔
      (ν - (1 - s)) / s ∈ spectrum ℝ (N.reducedJac h) := by
  rw [spectrum.mem_iff, spectrum.mem_iff]
  refine not_iff_not.mpr ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have hprod := (RingHom.isUnit_map (algebraMap ℝ (Matrix P P ℝ))
      (Ne.isUnit (inv_ne_zero hs))).mul hu
    have heq : algebraMap ℝ (Matrix P P ℝ) s⁻¹ *
        (algebraMap ℝ (Matrix P P ℝ) ν - N.msaLinearOp h s) =
        algebraMap ℝ (Matrix P P ℝ) ((ν - (1 - s)) / s) - N.reducedJac h := by
      rw [← Algebra.smul_def]; ext i j
      simp only [msaLinearOp_def, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, div_eq_inv_mul]
      by_cases hij : i = j
      · simp [hij]; field_simp [hs]; ring
      · simp [hij]; field_simp [hs]
    rwa [heq] at hprod
  · have hprod := (RingHom.isUnit_map (algebraMap ℝ (Matrix P P ℝ)) (Ne.isUnit hs)).mul hu
    have heq : algebraMap ℝ (Matrix P P ℝ) s *
        (algebraMap ℝ (Matrix P P ℝ) ((ν - (1 - s)) / s) - N.reducedJac h) =
        algebraMap ℝ (Matrix P P ℝ) ν - N.msaLinearOp h s := by
      rw [← Algebra.smul_def]; ext i j
      simp only [msaLinearOp_def, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
      by_cases hij : i = j
      · simp [hij]; field_simp [hs]; ring
      · simp [hij]
    rwa [heq] at hprod

/-- Every real eigenvalue `ν` of `N.msaLinearOp h s` satisfies `|ν| ≤ 1 - s` whenever
`h ∈ N.feasibleSet`, `0 < s`, and `s < N.msaStepBound h`, with
`1 - s ∈ spectrum ℝ (N.msaLinearOp h s)`. -/
theorem abs_le_one_sub_of_mem_spectrum_msaLinearOp (N : LogitNetwork L OD P) [Nonempty OD]
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {s : ℝ} (hs0 : 0 < s)
    (hs : s < N.msaStepBound h) :
    (1 - s ∈ spectrum ℝ (N.msaLinearOp h s)) ∧
      ∀ ν ∈ spectrum ℝ (N.msaLinearOp h s), |ν| ≤ 1 - s := by
  have : Nonempty P := N.nonempty_path_of_nonempty_od
  refine ⟨(N.mem_spectrum_msaLinearOp_iff h hs0.ne' _).mpr (by
    simpa using N.zero_mem_spectrum_real_reducedJac h), fun ν hν ↦ ?_⟩
  have hμ := (N.mem_spectrum_msaLinearOp_iff h hs0.ne' ν).mp hν
  set μ := (ν - (1 - s)) / s
  have hν_eq : ν = 1 - s + s * μ := by dsimp [μ]; field_simp [hs0.ne']; ring
  have hμ_le := N.nonpos_of_mem_spectrum_real_reducedJac hh hμ
  have hμ_ge := (N.isLeast_spectrum_real_reducedJac hh).2 hμ
  have hs_mul : s * (2 - N.minEigenvalueReducedJac h) < 2 := by
    rwa [msaStepBound_def, lt_div_iff₀ (by linarith [N.minEigenvalueReducedJac_nonpos h])] at hs
  rw [hν_eq]
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hμ_ge hs0.le],
    by linarith [mul_nonpos_of_nonneg_of_nonpos hs0.le hμ_le]⟩

private lemma spectrum_toEuclideanCLM_eq (M : Matrix P P ℝ) :
    spectrum ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) M) = spectrum ℝ M := by
  let f := Matrix.toEuclideanCLM (n := P) (𝕜 := ℝ)
  ext ν; rw [spectrum.mem_iff, spectrum.mem_iff]; refine not_iff_not.mpr ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    show ν • (1 : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ P) - f M = f (ν • 1 - M) by
      rw [map_sub, map_smul, map_one]]
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.map f.toRingEquiv.toMonoidHom⟩
  have h1 := hu.map f.symm.toRingEquiv.toMonoidHom
  change IsUnit (f.symm (f (ν • 1 - M))) at h1; rwa [StarAlgEquiv.symm_apply_apply] at h1

/-- For feasible `h ∈ N.feasibleSet` and constant step size `0 < s < N.msaStepBound h`, the
spectral radius of `Matrix.toEuclideanCLM (𝕜 := ℝ) (N.msaLinearOp h s)` equals
`ENNReal.ofReal (1 - s)`. -/
theorem spectralRadius_msaLinearOp (N : LogitNetwork L OD P) [Nonempty OD]
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {s : ℝ} (hs0 : 0 < s)
    (hs : s < N.msaStepBound h) :
    spectralRadius ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (N.msaLinearOp h s)) =
      ENNReal.ofReal (1 - s) := by
  obtain ⟨hmem, hbnd⟩ := N.abs_le_one_sub_of_mem_spectrum_msaLinearOp hh hs0 hs
  have h1s_pos : 0 < 1 - s := sub_pos.mpr (hs.trans_le (N.msaStepBound_le_one h))
  rw [ENNReal.ofReal_eq_coe_nnreal h1s_pos.le, spectralRadius_eq_of_unital,
    spectrum_toEuclideanCLM_eq]
  refine le_antisymm (iSup₂_le fun ν hν ↦ ?_) (le_iSup₂_of_le (1 - s) hmem ?_)
  · rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs]
    exact hbnd ν hν
  · rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk, Real.norm_eq_abs,
      abs_of_pos h1s_pos]

/-- Adapted eigenbasis norm on `N.demandZeroSubspace` associated with `-K(h) = S(h) J(h)` at a
feasible path flow `h ∈ N.feasibleSet`. -/
noncomputable def msaAdaptedNorm (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) (v : N.demandZeroSubspace) : ℝ :=
  Matrix.adaptedEigenbasisNorm (N.posSemidef_probCovarianceMatrix hh)
    (N.posSemidef_pathCostJac hh)
    (N.demandZeroSubspace_invariant_probCovariance_mul_pathCostJac h) v

lemma msaAdaptedNorm_def (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) (v : N.demandZeroSubspace) :
    N.msaAdaptedNorm hh v =
      Matrix.adaptedEigenbasisNorm (N.posSemidef_probCovarianceMatrix hh)
        (N.posSemidef_pathCostJac hh)
        (N.demandZeroSubspace_invariant_probCovariance_mul_pathCostJac h) v := rfl

/-- Nonnegativity of `N.msaAdaptedNorm`. -/
theorem msaAdaptedNorm_nonneg (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) (v : N.demandZeroSubspace) : 0 ≤ N.msaAdaptedNorm hh v :=
  Matrix.adaptedEigenbasisNorm_nonneg _ _ _ v

/-- Triangle inequality for `N.msaAdaptedNorm`. -/
theorem msaAdaptedNorm_add_le (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) (u v : N.demandZeroSubspace) :
    N.msaAdaptedNorm hh (u + v) ≤ N.msaAdaptedNorm hh u + N.msaAdaptedNorm hh v :=
  Matrix.adaptedEigenbasisNorm_add_le _ _ _ u v

/-- Equivalence between `N.msaAdaptedNorm hh` and the Euclidean norm on `N.demandZeroSubspace`. -/
theorem exists_norm_equiv_msaAdaptedNorm (N : LogitNetwork L OD P) {h : EuclideanSpace ℝ P}
    (hh : h ∈ N.feasibleSet) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ v : N.demandZeroSubspace, c₁ * ‖v‖ ≤ N.msaAdaptedNorm hh v ∧
        N.msaAdaptedNorm hh v ≤ c₂ * ‖v‖ :=
  Matrix.exists_norm_equiv_adaptedEigenbasisNorm (N.posSemidef_probCovarianceMatrix hh)
    (N.posSemidef_pathCostJac hh)
    (N.demandZeroSubspace_invariant_probCovariance_mul_pathCostJac h)

private lemma msaAdaptedNorm_msaLinearOp_le (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ N.msaStepBound h) (v : N.demandZeroSubspace) :
    N.msaAdaptedNorm hh ⟨(N.msaLinearOp h s).toEuclideanLin v.1,
      N.demandZeroSubspace_invariant_msaLinearOp h s v.1 v.2⟩ ≤
      (1 - s) * N.msaAdaptedNorm hh v := by
  let hW := N.demandZeroSubspace_invariant_probCovariance_mul_pathCostJac h
  let hPs := Matrix.submodule_invariant_affinePencil hW s
  have hs_bound :
      s * (2 + ‖Matrix.sqrtSandwich (N.probCovarianceMatrix h) (N.pathCostJac h)‖) ≤ 2 := by
    rw [msaStepBound_def, minEigenvalueReducedJac_def, sub_neg_eq_add] at hs
    exact (le_div_iff₀ (by linarith [norm_nonneg (Matrix.sqrtSandwich (N.probCovarianceMatrix h)
      (N.pathCostJac h))])).mp hs
  have hsub_eq :
      (⟨(N.msaLinearOp h s).toEuclideanLin v.1,
        N.demandZeroSubspace_invariant_msaLinearOp h s v.1 v.2⟩ : N.demandZeroSubspace) =
      LinearMap.restrict ((1 - s) • (1 : Module.End ℝ (EuclideanSpace ℝ P)) -
        s • (N.probCovarianceMatrix h * N.pathCostJac h).toEuclideanLin) hPs v := by
    apply Subtype.ext; apply WithLp.ofLp_injective 2
    simp [msaLinearOp_def, N.reducedJac_eq_neg_mul h, Matrix.toLpLin_apply, sub_eq_add_neg]
  rw [msaAdaptedNorm_def, hsub_eq]
  exact Matrix.adaptedEigenbasisNorm_affinePencil_le (N.posSemidef_probCovarianceMatrix hh)
    (N.posSemidef_pathCostJac hh) hW hs0 hs_bound hPs v

/-- Global one-step contraction-perturbation inequality in `N.msaAdaptedNorm` for `N.msaStep`:
around a logit SUE `hHat`, there exists `K_quad ≥ 0` (independent of `s`) such that for every
feasible `h ∈ N.feasibleSet` and every `s ∈ Set.Icc (0 : ℝ) (N.msaStepBound hHat)`,
`N_W(msaStep s h - hHat) ≤ (1 - s + s * K_quad * ‖h - hHat‖) * N_W(h - hHat)`. -/
theorem msaAdaptedNorm_msaStep_le (N : LogitNetwork L OD P) {hHat : EuclideanSpace ℝ P}
    (hhHat : N.IsLogitSUE hHat) :
    ∃ K_quad ≥ 0, ∀ {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {s : ℝ}
      (hs : s ∈ Set.Icc (0 : ℝ) (N.msaStepBound hHat)),
      N.msaAdaptedNorm hhHat.mem_feasibleSet
        ⟨N.msaStep s h - hHat, N.sub_mem_demandZeroSubspace
          (N.isFeasible_msaStep hh ⟨hs.1, hs.2.trans (N.msaStepBound_le_one hHat)⟩)
          hhHat.mem_feasibleSet⟩ ≤
        (1 - s + s * K_quad * ‖h - hHat‖) *
          N.msaAdaptedNorm hhHat.mem_feasibleSet
            ⟨h - hHat, N.sub_mem_demandZeroSubspace hh hhHat.mem_feasibleSet⟩ := by
  have hhHat_feas := hhHat.mem_feasibleSet
  have hhHat_fix : N.logitMap hHat = hHat := ((N.isLogitSUE_iff hHat).mp hhHat).2
  obtain ⟨c₁, c₂, hc₁, hc₂, hequiv⟩ := N.exists_norm_equiv_msaAdaptedNorm hhHat_feas
  obtain ⟨C₀, hC₀_nn, htaylor⟩ := N.norm_logitMap_sub_linear_le_of_mem_feasibleSet
  let K_quad : ℝ := c₂ * C₀ / c₁
  refine ⟨K_quad, div_nonneg (mul_nonneg hc₂.le hC₀_nn) hc₁.le, fun {h} hh {s} hs ↦ ?_⟩
  have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (N.msaStepBound_le_one hHat)⟩
  set e : N.demandZeroSubspace := ⟨h - hHat, N.sub_mem_demandZeroSubspace hh hhHat_feas⟩
  set e_next : N.demandZeroSubspace :=
    ⟨N.msaStep s h - hHat,
      N.sub_mem_demandZeroSubspace (N.isFeasible_msaStep hh hs_icc) hhHat_feas⟩
  set lin_part : N.demandZeroSubspace :=
    ⟨(N.msaLinearOp hHat s).toEuclideanLin e.1,
      N.demandZeroSubspace_invariant_msaLinearOp hHat s e.1 e.2⟩
  set rem_part : N.demandZeroSubspace := e_next - lin_part
  have hrem_val : (rem_part : EuclideanSpace ℝ P) =
      s • (N.logitMap h - N.logitMap hHat - (N.reducedJac hHat).toEuclideanLin (h - hHat)) := by
    change (N.msaStep s h - hHat) - (N.msaLinearOp hHat s).toEuclideanLin (h - hHat) = _
    have hlin_val : (N.msaLinearOp hHat s).toEuclideanLin (h - hHat) =
        (1 - s) • (h - hHat) + s • (N.reducedJac hHat).toEuclideanLin (h - hHat) := by
      apply WithLp.ofLp_injective 2; simp [msaLinearOp_def, Matrix.toLpLin_apply]
    have hstep_sub : N.msaStep s h - hHat =
        (1 - s) • (h - hHat) + s • (N.logitMap h - N.logitMap hHat) := by
      rw [msaStep_def, hhHat_fix]; module
    rw [hstep_sub, hlin_val]; module
  have hnorm_e : ‖h - hHat‖ ≤ N.msaAdaptedNorm hhHat_feas e / c₁ := by
    rw [le_div_iff₀ hc₁, mul_comm]; exact (hequiv e).1
  have hrem_norm : ‖rem_part‖ ≤ s * (C₀ * ‖h - hHat‖ ^ 2) := by
    change ‖(rem_part : EuclideanSpace ℝ P)‖ ≤ _
    rw [hrem_val, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left (htaylor h hh hHat hhHat_feas) hs.1
  have hrem_adapted :
      N.msaAdaptedNorm hhHat_feas rem_part ≤
        (s * K_quad * ‖h - hHat‖) * N.msaAdaptedNorm hhHat_feas e :=
    calc N.msaAdaptedNorm hhHat_feas rem_part
        ≤ c₂ * ‖rem_part‖ := (hequiv rem_part).2
      _ ≤ c₂ * (s * (C₀ * ‖h - hHat‖ ^ 2)) := mul_le_mul_of_nonneg_left hrem_norm hc₂.le
      _ = (c₂ * s * C₀ * ‖h - hHat‖) * ‖h - hHat‖ := by ring
      _ ≤ (c₂ * s * C₀ * ‖h - hHat‖) * (N.msaAdaptedNorm hhHat_feas e / c₁) :=
            mul_le_mul_of_nonneg_left hnorm_e
              (mul_nonneg (mul_nonneg (mul_nonneg hc₂.le hs.1) hC₀_nn) (norm_nonneg _))
      _ = (s * K_quad * ‖h - hHat‖) * N.msaAdaptedNorm hhHat_feas e := by
            dsimp [K_quad]; field_simp [hc₁.ne']
  have hsplit_e : e_next = lin_part + rem_part := by dsimp [rem_part]; abel
  calc N.msaAdaptedNorm hhHat_feas e_next
      = N.msaAdaptedNorm hhHat_feas (lin_part + rem_part) := by rw [hsplit_e]
    _ ≤ N.msaAdaptedNorm hhHat_feas lin_part + N.msaAdaptedNorm hhHat_feas rem_part :=
          N.msaAdaptedNorm_add_le hhHat_feas lin_part rem_part
    _ ≤ (1 - s) * N.msaAdaptedNorm hhHat_feas e +
          (s * K_quad * ‖h - hHat‖) * N.msaAdaptedNorm hhHat_feas e :=
          add_le_add (N.msaAdaptedNorm_msaLinearOp_le hhHat_feas hs.1 hs.2 e) hrem_adapted
    _ = (1 - s + s * K_quad * ‖h - hHat‖) * N.msaAdaptedNorm hhHat_feas e := by ring

/-- **Local linear convergence of constant-step MSA**: for a logit SUE `hHat` and any constant
step size `0 < s < N.msaStepBound hHat`, there exist `δ > 0` and `C ≥ 0` such that for any
`h₀ ∈ N.feasibleSet` in `Metric.closedBall hHat δ`, the constant-step MSA iterates
`h k := N.msaIter (fun _ ↦ s) h₀ k` remain feasible, converge to `hHat`, satisfy the one-step
adapted-norm contraction
`N_W(h(k + 1) - hHat) ≤ ((1 - s) + C * ‖h k - hHat‖) * N_W(h k - hHat)`, converge Q-linearly in
`N.msaAdaptedNorm` at every rate `r ∈ Set.Ioo (1 - s) 1`, and satisfy an Euclidean geometric
bound `‖h k - hHat‖ ≤ M * r ^ k * ‖h₀ - hHat‖` for every `r ∈ Set.Ioo (1 - s) 1`. -/
theorem msa_local_linear_convergence (N : LogitNetwork L OD P) {hHat : EuclideanSpace ℝ P}
    (hhHat : N.IsLogitSUE hHat) {s : ℝ} (hs0 : 0 < s) (hs : s < N.msaStepBound hHat) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {h₀ : EuclideanSpace ℝ P} (hh₀_feas : h₀ ∈ N.feasibleSet),
      h₀ ∈ Metric.closedBall hHat δ →
      let hs_icc : ∀ _ : ℕ, s ∈ Set.Icc (0 : ℝ) 1 :=
        fun _ ↦ ⟨hs0.le, (hs.trans_le (N.msaStepBound_le_one hHat)).le⟩
      (∀ k : ℕ, N.msaIter (fun _ ↦ s) h₀ k ∈ N.feasibleSet) ∧
      Tendsto (N.msaIter (fun _ ↦ s) h₀) atTop (𝓝 hHat) ∧
      (∀ k : ℕ,
        N.msaAdaptedNorm hhHat.mem_feasibleSet
          ⟨N.msaIter (fun _ ↦ s) h₀ (k + 1) - hHat,
            N.sub_mem_demandZeroSubspace
              (N.isFeasible_msaIter hh₀_feas hs_icc (k + 1)) hhHat.mem_feasibleSet⟩ ≤
          ((1 - s) + C * ‖N.msaIter (fun _ ↦ s) h₀ k - hHat‖) *
            N.msaAdaptedNorm hhHat.mem_feasibleSet
              ⟨N.msaIter (fun _ ↦ s) h₀ k - hHat,
                N.sub_mem_demandZeroSubspace
                  (N.isFeasible_msaIter hh₀_feas hs_icc k) hhHat.mem_feasibleSet⟩) ∧
      (∀ r ∈ Set.Ioo (1 - s) 1,
        Optimization.ConvergesQLinearlyTo
          (fun k ↦ N.msaAdaptedNorm hhHat.mem_feasibleSet
            ⟨N.msaIter (fun _ ↦ s) h₀ k - hHat,
              N.sub_mem_demandZeroSubspace
                (N.isFeasible_msaIter hh₀_feas hs_icc k) hhHat.mem_feasibleSet⟩)
          0 r) ∧
      (∀ r ∈ Set.Ioo (1 - s) 1, ∃ M > 0, ∀ k : ℕ,
        ‖N.msaIter (fun _ ↦ s) h₀ k - hHat‖ ≤ M * r ^ k * ‖h₀ - hHat‖) := by
  have hhHat_feas := hhHat.mem_feasibleSet
  obtain ⟨c₁, c₂, hc₁, hc₂, hequiv⟩ := N.exists_norm_equiv_msaAdaptedNorm hhHat_feas
  obtain ⟨K_quad, hK_nn, hstep_le⟩ := N.msaAdaptedNorm_msaStep_le hhHat
  let C : ℝ := s * K_quad
  let δ : ℝ := c₁ / (2 * c₂ * (K_quad + 1))
  refine ⟨δ, div_pos hc₁ (by positivity), C, mul_nonneg hs0.le hK_nn,
    fun {h₀} hh₀_feas hh₀_ball ↦ ?_⟩
  intro hs_icc; set h := N.msaIter (fun _ ↦ s) h₀
  have hfeas : ∀ k : ℕ, h k ∈ N.feasibleSet := fun k ↦ N.isFeasible_msaIter hh₀_feas hs_icc k
  let eSub : ∀ k : ℕ, N.demandZeroSubspace :=
    fun k ↦ ⟨h k - hHat, N.sub_mem_demandZeroSubspace (hfeas k) hhHat_feas⟩
  let eNorm : ℕ → ℝ := fun k ↦ N.msaAdaptedNorm hhHat_feas (eSub k)
  have heNorm_nn : ∀ k : ℕ, 0 ≤ eNorm k := fun k ↦ N.msaAdaptedNorm_nonneg hhHat_feas _
  have hone_step : ∀ k : ℕ, eNorm (k + 1) ≤ ((1 - s) + C * ‖h k - hHat‖) * eNorm k := fun k ↦ by
    have hst := hstep_le (hfeas k) ⟨hs0.le, hs.le⟩
    have heSub_succ : eSub (k + 1) =
        ⟨N.msaStep s (h k) - hHat,
          N.sub_mem_demandZeroSubspace
            (N.isFeasible_msaStep (hfeas k) (hs_icc k)) hhHat_feas⟩ :=
      Subtype.ext rfl
    change N.msaAdaptedNorm hhHat_feas (eSub (k + 1)) ≤ _
    rw [heSub_succ]
    exact hst
  have hs1 : s < 1 := hs.trans_le (N.msaStepBound_le_one hHat)
  have hq_nn : 0 ≤ 1 - s / 2 := by linarith
  have hq_lt_one : 1 - s / 2 < 1 := by linarith
  have he0_c2 : eNorm 0 ≤ c₂ * ‖h₀ - hHat‖ := (hequiv (eSub 0)).2
  have he0_le : eNorm 0 ≤ c₂ * δ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hh₀_ball
    exact he0_c2.trans (mul_le_mul_of_nonneg_left hh₀_ball hc₂.le)
  have hind : ∀ k : ℕ, eNorm k ≤ (1 - s / 2) ^ k * eNorm 0 ∧ eNorm k ≤ c₂ * δ := by
    intro k; induction k with
    | zero => exact ⟨by simp, he0_le⟩
    | succ k ih =>
      have hk_norm : ‖h k - hHat‖ ≤ 1 / (2 * (K_quad + 1)) := by
        have h1 : c₁ * ‖h k - hHat‖ ≤ c₂ * δ := ((hequiv (eSub k)).1).trans ih.2
        exact le_of_mul_le_mul_left (h1.trans_eq (by dsimp [δ]; field_simp [hc₂.ne'])) hc₁
      have hCk : C * ‖h k - hHat‖ ≤ s / 2 := calc
        C * ‖h k - hHat‖ = s * (K_quad * ‖h k - hHat‖) := mul_assoc s K_quad _
        _ ≤ s * (K_quad * (1 / (2 * (K_quad + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_norm hK_nn) hs0.le
        _ ≤ s * ((K_quad + 1) * (1 / (2 * (K_quad + 1)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hs0.le
        _ = s / 2 := by field_simp
      have hstep_k : eNorm (k + 1) ≤ (1 - s / 2) * eNorm k :=
        (hone_step k).trans (mul_le_mul_of_nonneg_right (by linarith) (heNorm_nn k))
      exact ⟨(hstep_k.trans (mul_le_mul_of_nonneg_left ih.1 hq_nn)).trans_eq
        (by rw [pow_succ', mul_assoc]),
        (hstep_k.trans (mul_le_mul_of_nonneg_left ih.2 hq_nn)).trans
          ((mul_le_mul_of_nonneg_right hq_lt_one.le (by positivity)).trans_eq (one_mul _))⟩
  have heucl_le_eNorm : ∀ k : ℕ, ‖h k - hHat‖ ≤ (1 / c₁) * eNorm k := fun k ↦ by
    rw [one_div, le_inv_mul_iff₀ hc₁]; exact (hequiv (eSub k)).1
  have htendsto : Tendsto h atTop (𝓝 hHat) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (heucl_le_eNorm k).trans (mul_le_mul_of_nonneg_left (hind k).1 (by positivity)))
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt_one).mul_const
        (eNorm 0)).const_mul (1 / c₁))
  have hqlin : ∀ r ∈ Set.Ioo (1 - s) 1, Optimization.ConvergesQLinearlyTo eNorm 0 r := by
    intro r hr
    have hrate_lim : Tendsto (fun k ↦ (1 - s) + C * ‖h k - hHat‖) atTop (𝓝 (1 - s)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_iff_norm_sub_tendsto_zero.mp htendsto).const_mul C)
    refine ⟨(sub_pos.mpr hs1).trans hr.1, hr.2,
      (hrate_lim.eventually (gt_mem_nhds hr.1)).mono fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (heNorm_nn (k + 1)),
      Real.dist_eq, sub_zero, abs_of_nonneg (heNorm_nn k)]
    exact (hone_step k).trans (mul_le_mul_of_nonneg_right hk.le (heNorm_nn k))
  have hrlin : ∀ r ∈ Set.Ioo (1 - s) 1, ∃ M > 0, ∀ k : ℕ,
      ‖h k - hHat‖ ≤ M * r ^ k * ‖h₀ - hHat‖ := by
    intro r hr; have hr_pos := (sub_pos.mpr hs1).trans hr.1
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hqlin r hr).2.2
    have htail : ∀ m : ℕ, eNorm (N₀ + m) ≤ r ^ m * eNorm N₀ := fun m ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (heNorm_nn _)] using
        Optimization.dist_le_pow_mul_of_forall_ge hr_pos.le hN₀ m
    have he_le_e0 : ∀ j : ℕ, eNorm j ≤ eNorm 0 := fun j ↦
      ((hind j).1).trans ((mul_le_mul_of_nonneg_right
        (pow_le_one₀ hq_nn hq_lt_one.le) (heNorm_nn 0)).trans_eq (one_mul _))
    refine ⟨(c₂ / c₁) * (1 / r ^ N₀),
      mul_pos (div_pos hc₂ hc₁) (div_pos one_pos (pow_pos hr_pos N₀)), fun k ↦ ?_⟩
    have he_k : eNorm k ≤ (1 / r ^ N₀) * r ^ k * eNorm 0 := by
      by_cases hk : k < N₀
      · have hr_ge : 1 ≤ (1 / r ^ N₀) * r ^ k := by
          rw [one_div, le_inv_mul_iff₀ (pow_pos hr_pos N₀), mul_one]
          exact pow_le_pow_of_le_one hr_pos.le hr.2.le hk.le
        calc eNorm k ≤ 1 * eNorm 0 := by rw [one_mul]; exact he_le_e0 k
          _ ≤ ((1 / r ^ N₀) * r ^ k) * eNorm 0 :=
              mul_le_mul_of_nonneg_right hr_ge (heNorm_nn 0)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
        rw [pow_add, one_div, inv_mul_cancel_left₀ (pow_pos hr_pos N₀).ne']
        exact (htail m).trans (mul_le_mul_of_nonneg_left (he_le_e0 N₀) (pow_nonneg hr_pos.le m))
    calc ‖h k - hHat‖ ≤ (1 / c₁) * ((1 / r ^ N₀) * r ^ k * eNorm 0) :=
          (heucl_le_eNorm k).trans (mul_le_mul_of_nonneg_left he_k (by positivity))
      _ ≤ (1 / c₁) * ((1 / r ^ N₀) * r ^ k * (c₂ * ‖h₀ - hHat‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he0_c2 (by positivity))
              (by positivity)
      _ = (c₂ / c₁) * (1 / r ^ N₀) * r ^ k * ‖h₀ - hHat‖ := by ring
  exact ⟨hfeas, htendsto, hone_step, hqlin, hrlin⟩

/-- **Local linear convergence of constant-step MSA under the explicit norm bound**: whenever
`0 < s < N.msaExplicitStepBound hHat`, constant-step MSA converges locally linearly at rate
`1 - s`. -/
theorem msa_local_linear_convergence_of_lt_explicitStepBound (N : LogitNetwork L OD P)
    [Nonempty OD] {hHat : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat) {s : ℝ}
    (hs0 : 0 < s) (hs : s < N.msaExplicitStepBound hHat) :
    ∃ δ > 0, ∀ {h₀ : EuclideanSpace ℝ P} (hh₀_feas : h₀ ∈ N.feasibleSet),
      h₀ ∈ Metric.closedBall hHat δ →
      let hs_icc : ∀ _ : ℕ, s ∈ Set.Icc (0 : ℝ) 1 :=
        fun _ ↦ ⟨hs0.le, ((hs.trans_le
          (N.msaExplicitStepBound_le_msaStepBound hhHat.mem_feasibleSet)).trans_le
          (N.msaStepBound_le_one hHat)).le⟩
      (∀ k : ℕ, N.msaIter (fun _ ↦ s) h₀ k ∈ N.feasibleSet) ∧
      Tendsto (N.msaIter (fun _ ↦ s) h₀) atTop (𝓝 hHat) ∧
      (∀ r ∈ Set.Ioo (1 - s) 1,
        Optimization.ConvergesQLinearlyTo
          (fun k ↦ N.msaAdaptedNorm hhHat.mem_feasibleSet
            ⟨N.msaIter (fun _ ↦ s) h₀ k - hHat,
              N.sub_mem_demandZeroSubspace
                (N.isFeasible_msaIter hh₀_feas hs_icc k) hhHat.mem_feasibleSet⟩)
          0 r) ∧
      (∀ r ∈ Set.Ioo (1 - s) 1, ∃ M > 0, ∀ k : ℕ,
        ‖N.msaIter (fun _ ↦ s) h₀ k - hHat‖ ≤ M * r ^ k * ‖h₀ - hHat‖) := by
  obtain ⟨δ, hδ, _, _, hmain⟩ := N.msa_local_linear_convergence hhHat hs0
    (hs.trans_le (N.msaExplicitStepBound_le_msaStepBound hhHat.mem_feasibleSet))
  exact ⟨δ, hδ, fun hh₀_feas hh₀_ball ↦
    let ⟨h1, h2, _, h4, h5⟩ := hmain hh₀_feas hh₀_ball; ⟨h1, h2, h4, h5⟩⟩

/-! ### 2. Diminishing-Step MSA Global Convergence (Powell–Sheffi) -/

private lemma eq_zero_of_demand_zero_feasible (N : LogitNetwork L OD P)
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) {i : P}
    (hd : N.demand (N.odOfPath i) = 0) : h i = 0 := by
  have hfeas := (N.mem_feasibleSet_iff h).mp hh
  have hle : h i ≤ N.demand (N.odOfPath i) := by
    rw [← hfeas.2 (N.odOfPath i), odPathFlowSum_def]
    exact Finset.single_le_sum (fun j _ ↦ hfeas.1 j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  linarith [hfeas.1 i]

/-- The reverse Kullback–Leibler drift `N.klDrift` is continuous on `N.feasibleSet`. -/
theorem continuousOn_klDrift (N : LogitNetwork L OD P) :
    ContinuousOn N.klDrift N.feasibleSet := by
  have hterm : ∀ i : P, ContinuousOn
      (fun h : EuclideanSpace ℝ P ↦
        h i * Real.log (h i / N.logitMap h i) + N.logitMap h i - h i) N.feasibleSet := by
    intro i
    rcases eq_or_lt_of_le (N.demand_nonneg (N.odOfPath i)) with hdr0 | hdr_pos
    · refine continuousOn_const (c := (0 : ℝ)).congr fun h hh ↦ ?_
      have hi0 := N.eq_zero_of_demand_zero_feasible hh hdr0.symm
      have hL0 : N.logitMap h i = 0 := by
        rw [logitMap_apply, ((N.mem_feasibleSet_iff h).mp hh).2 (N.odOfPath i), ← hdr0, zero_mul]
      rw [hi0, hL0]; ring
    · have hLi_cont : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ N.logitMap h i) N.feasibleSet :=
        (PiLp.continuous_apply 2 (fun _ : P ↦ ℝ) i).continuousOn.comp
          N.continuousOn_logitMap (Set.mapsTo_univ _ _)
      have hLi_pos : ∀ h ∈ N.feasibleSet, 0 < N.logitMap h i := fun h hh ↦ by
        rw [logitMap_apply, ((N.mem_feasibleSet_iff h).mp hh).2 (N.odOfPath i)]
        exact mul_pos hdr_pos (N.logitProb_pos (N.pathCost h) i)
      have hhi_cont : ContinuousOn (fun h : EuclideanSpace ℝ P ↦ h i) N.feasibleSet :=
        (PiLp.continuous_apply 2 (fun _ : P ↦ ℝ) i).continuousOn
      refine ((((Real.continuous_mul_log.comp (PiLp.continuous_apply 2 _ i)).continuousOn.sub
        (hhi_cont.mul (hLi_cont.log fun h hh ↦ (hLi_pos h hh).ne'))).add hLi_cont).sub
        hhi_cont).congr fun h hh ↦ ?_
      rcases eq_or_lt_of_le (((N.mem_feasibleSet_iff h).mp hh).1 i) with hi0 | hi_pos
      · simp [← hi0]
      · rw [Real.log_div hi_pos.ne' (hLi_pos h hh).ne', mul_sub]; rfl
  exact (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦ hterm i)).congr
    fun h _ ↦ N.klDrift_def h

private lemma isLogitSUE_of_klDrift_eq_zero (N : LogitNetwork L OD P) [Nonempty OD]
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) (hkl : N.klDrift h = 0) :
    N.IsLogitSUE h := by
  have hsq : ‖N.residualMap h‖ ^ 2 ≤ 0 := by simpa [hkl] using N.norm_sq_residualMap_le_klDrift hh
  exact (N.isLogitSUE_iff_residualMap_eq_zero hh).mpr
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Variational characterization of logit SUE on `N.feasibleSet`: a feasible path flow `h`
minimizes `N.fiskObjective` over `N.feasibleSet` if and only if `N.IsLogitSUE h`. -/
theorem isMinOn_fiskObjective_iff (N : LogitNetwork L OD P) [Nonempty OD]
    {h : EuclideanSpace ℝ P} (hh : h ∈ N.feasibleSet) :
    IsMinOn N.fiskObjective N.feasibleSet h ↔ N.IsLogitSUE h := by
  have hmin_imp : ∀ {z : EuclideanSpace ℝ P}, z ∈ N.feasibleSet →
      IsMinOn N.fiskObjective N.feasibleSet z → N.IsLogitSUE z := by
    intro z hz hmin
    obtain ⟨C, hC_nn, hdesc⟩ := N.fiskObjective_convex_combination_sub_le
    refine N.isLogitSUE_of_klDrift_eq_zero hz ?_
    by_contra hne
    have hpos : 0 < N.klDrift z := lt_of_le_of_ne (N.klDrift_nonneg z hz) (Ne.symm hne)
    let s : ℝ := min 1 (N.klDrift z / (2 * (C + 1)))
    have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hpos (by linarith))
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_pos.le, min_le_left _ _⟩
    have hle1 : 0 ≤ N.fiskObjective ((1 - s) • z + s • N.logitMap z) - N.fiskObjective z :=
      sub_nonneg.mpr (hmin (N.isFeasible_msaStep hz hs_mem))
    have hle2 := hdesc z hz s hs_mem
    have hCs : C * s < N.klDrift z :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_nn).trans_lt <| by
        rw [show C * (N.klDrift z / (2 * (C + 1))) = (C / (2 * (C + 1))) * N.klDrift z by ring]
        exact (mul_lt_mul_of_pos_right (by rw [div_lt_one (by linarith)]; linarith) hpos).trans_eq
          (one_mul _)
    linarith [mul_lt_mul_of_pos_left hCs hs_pos]
  refine ⟨hmin_imp hh, fun hh_sue ↦ ?_⟩
  obtain ⟨hMin, hhMin, hMin_on⟩ := N.isCompact_feasibleSet.exists_isMinOn
    N.nonempty_feasibleSet N.continuousOn_fiskObjective
  rwa [N.eq_of_isLogitSUE hh_sue (hmin_imp hhMin hMin_on)]

/-- **Powell–Sheffi diminishing-step MSA global convergence**: if `h₀ ∈ N.feasibleSet`,
`∀ k, s k ∈ Set.Icc 0 1`, `¬ Summable s`, and `Summable (fun k ↦ s k ^ 2)`, then
`N.msaIter s h₀` converges to the unique logit SUE `hHat`. -/
theorem tendsto_msaIter_of_not_summable_of_summable_sq (N : LogitNetwork L OD P) [Nonempty OD]
    {hHat h₀ : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat) (hh₀ : h₀ ∈ N.feasibleSet)
    {s : ℕ → ℝ} (hs : ∀ k : ℕ, s k ∈ Set.Icc (0 : ℝ) 1) (hns : ¬ Summable s)
    (hsq : Summable (fun k ↦ s k ^ 2)) :
    Tendsto (N.msaIter s h₀) atTop (𝓝 hHat) := by
  set h := N.msaIter s h₀
  have hfeas : ∀ k : ℕ, h k ∈ N.feasibleSet := fun k ↦ N.isFeasible_msaIter hh₀ hs k
  have hmin_Hat := (N.isMinOn_fiskObjective_iff hhHat.mem_feasibleSet).mpr hhHat
  obtain ⟨C, hC_nn, hdesc⟩ := N.fiskObjective_convex_combination_sub_le
  let R : ℕ → ℝ := fun k ↦ ∑' m : ℕ, s (m + k) ^ 2
  have hR_step : ∀ k : ℕ, R k = s k ^ 2 + R (k + 1) := fun k ↦ by
    have hshift : (∑' m : ℕ, s ((m + 1) + k) ^ 2) = R (k + 1) :=
      tsum_congr fun m ↦ by rw [Nat.add_right_comm, Nat.add_assoc]
    simpa only [R, Nat.zero_add, hshift] using
      ((summable_nat_add_iff (f := fun n ↦ s n ^ 2) k).mpr hsq).tsum_eq_zero_add
  let V : ℕ → ℝ := fun k ↦ N.fiskObjective (h k) + C * R k
  have hV_step : ∀ k : ℕ, s k * N.klDrift (h k) ≤ V k - V (k + 1) := fun k ↦ by
    have hd := hdesc (h k) (hfeas k) (s k) (hs k)
    change s k * N.klDrift (h k) ≤
      (N.fiskObjective (h k) + C * R k) - (N.fiskObjective (N.msaStep (s k) (h k)) + C * R (k + 1))
    rw [msaStep_def, hR_step k]; linarith
  have hsk_kl_nn : ∀ k : ℕ, 0 ≤ s k * N.klDrift (h k) := fun k ↦
    mul_nonneg (hs k).1 (N.klDrift_nonneg (h k) (hfeas k))
  have hV_low : ∀ k : ℕ, N.fiskObjective hHat ≤ V k := fun k ↦ by
    have hfk : N.fiskObjective hHat ≤ N.fiskObjective (h k) := hmin_Hat (hfeas k)
    have hRk : 0 ≤ R k := tsum_nonneg fun _ ↦ sq_nonneg _
    dsimp only [V]
    linarith [mul_nonneg hC_nn hRk]
  let V_inf : ℝ := ⨅ k : ℕ, V k
  have hV_lim : Tendsto V atTop (𝓝 V_inf) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ by linarith [hV_step k, hsk_kl_nn k])
      ⟨N.fiskObjective hHat, by rintro _ ⟨k, rfl⟩; exact hV_low k⟩
  have hf_lim : Tendsto (fun k ↦ N.fiskObjective (h k)) atTop (𝓝 V_inf) := by
    have hsub := hV_lim.sub ((tendsto_sum_nat_add (fun n ↦ s n ^ 2)).const_mul C)
    rw [mul_zero, sub_zero] at hsub
    exact hsub.congr fun k ↦ by dsimp only [V, R]; ring
  have hsum_kl : Summable (fun k ↦ s k * N.klDrift (h k)) :=
    summable_of_sum_range_le hsk_kl_nn (c := V 0 - N.fiskObjective hHat) fun K ↦
      (Finset.sum_le_sum fun k _ ↦ hV_step k).trans
        ((by simpa only [sub_eq_neg_add] using Finset.sum_range_sub' V K :
          ∑ k ∈ Finset.range K, (V k - V (k + 1)) = V 0 - V K).trans_le
          (by linarith [hV_low K]))
  have hfreq_kl : ∀ n : ℕ, ∃ k ≥ n, N.klDrift (h k) < 1 / ((n : ℝ) + 1) := by
    intro n; by_contra hnot; push Not at hnot
    have htail_s : Summable (fun m : ℕ ↦ (1 / ((n : ℝ) + 1)) * s (m + n)) :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (hs (m + n)).1)
        (fun m ↦ by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hnot (m + n) (Nat.le_add_left n m)) (hs (m + n)).1)
        ((summable_nat_add_iff n).mpr hsum_kl)
    exact hns ((summable_nat_add_iff n).mp
      ((htail_s.mul_left ((n : ℝ) + 1)).congr fun m ↦ by field_simp))
  choose k_seq hk_ge hk_lt using hfreq_kl
  obtain ⟨y, hy_feas, ψ, hψ_mono, hy_lim⟩ :=
    N.isCompact_feasibleSet.tendsto_subseq fun n ↦ hfeas (k_seq n)
  have hy_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
    (Eventually.of_forall fun m ↦ hfeas (k_seq (ψ m)))
  have hkl_sub_zero : Tendsto (fun m ↦ N.klDrift (h (k_seq (ψ m)))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ N.klDrift_nonneg _ (hfeas _)) (fun m ↦ (hk_lt (ψ m)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
  have hy_eq : y = hHat := N.eq_of_isLogitSUE (N.isLogitSUE_of_klDrift_eq_zero hy_feas
    (tendsto_nhds_unique ((N.continuousOn_klDrift y hy_feas).tendsto.comp hy_within)
      hkl_sub_zero)) hhHat
  have hV_eq : V_inf = N.fiskObjective hHat := by
    rw [← hy_eq]
    exact tendsto_nhds_unique
      (hf_lim.comp ((Filter.tendsto_atTop_mono hk_ge tendsto_id).comp hψ_mono.tendsto_atTop))
      ((N.continuousOn_fiskObjective y hy_feas).tendsto.comp hy_within)
  rw [hV_eq] at hf_lim
  refine N.isCompact_feasibleSet.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hfeas) fun z hz hclus ↦ ?_
  have hfz := eq_of_mapClusterPt_continuousOn hfeas hz N.continuousOn_fiskObjective hf_lim hclus
  exact N.eq_of_isLogitSUE ((N.isMinOn_fiskObjective_iff hz).mp
    fun w hw ↦ by change N.fiskObjective z ≤ N.fiskObjective w; rw [hfz]; exact hmin_Hat hw) hhHat

/-- Robbins–Monro step-size formulation of diminishing-step MSA global convergence. -/
theorem tendsto_msaIter_of_isRobbinsMonroStepSize (N : LogitNetwork L OD P) [Nonempty OD]
    {hHat h₀ : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat) (hh₀ : h₀ ∈ N.feasibleSet)
    {s : ℕ → ℝ} (hs_rm : ProbabilityTheory.IsRobbinsMonroStepSize s)
    (hs_le : ∀ k : ℕ, s k ≤ 1) :
    Tendsto (N.msaIter s h₀) atTop (𝓝 hHat) :=
  N.tendsto_msaIter_of_not_summable_of_summable_sq hhHat hh₀
    (fun k ↦ ⟨hs_rm.nonneg k, hs_le k⟩) hs_rm.not_summable hs_rm.summable_sq

/-- Harmonic-step MSA (`s k = 1 / (k + 1)`) converges globally from any feasible flow to the
unique logit SUE `hHat`. -/
theorem tendsto_msaIter_harmonic (N : LogitNetwork L OD P) [Nonempty OD]
    {hHat h₀ : EuclideanSpace ℝ P} (hhHat : N.IsLogitSUE hHat) (hh₀ : h₀ ∈ N.feasibleSet) :
    Tendsto (N.msaIter (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) h₀) atTop (𝓝 hHat) :=
  N.tendsto_msaIter_of_isRobbinsMonroStepSize hhHat hh₀
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
    fun k ↦ div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

end Papers.arxiv_2605_21843.LogitNetwork
