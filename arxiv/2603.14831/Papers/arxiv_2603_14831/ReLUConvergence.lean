module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Bosca, Robert Ghrist, "Neural
   Networks as Local-to-Global Computations", arXiv:2603.14831,
   https://arxiv.org/abs/2603.14831v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cellular.SheafDiffusion
public import PaperLib.Analysis.ODE.InclusionLaSalle
public import Papers.arxiv_2603_14831.BlockLaplacianAndGap
public import Papers.arxiv_2603_14831.Defs
public import Papers.arxiv_2603_14831.HarmonicExtension
public import Papers.arxiv_2603_14831.LossAndPotentials

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Convergence of State-Dependent ReLU Sheaf Diffusion

Formalizes Section 4.1 (`thm:convergence`, `eq:neural-restricted`, `eq:lyapunov`) of
`arXiv:2603.14831` under standard Lean axioms for both `FreeCoords N.widths` and
`ReducedFreeCoords N.widths`, together with a concrete `k = 1` non-vacuity witness.
-/

public section

open CellularSheaf Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2603_14831

/-! ## 0. Shared Private Helpers -/

private lemma sum_neuralEdge_conv {k : ℕ} {M : Type*} [AddCommMonoid M] (f : NeuralEdge k → M) :
    ∑ e : NeuralEdge k, f e =
      (∑ ℓ : Fin (k + 1), f (.ew ℓ)) + (∑ ℓ : Fin k, f (.ea ℓ)) + f .ey := by
  let e : NeuralEdge k ≃ Fin (k + 1) ⊕ Fin k ⊕ Unit :=
    { toFun := fun | .ew ℓ => .inl ℓ | .ea ℓ => .inr (.inl ℓ) | .ey => .inr (.inr ())
      invFun := fun | .inl ℓ => .ew ℓ | .inr (.inl ℓ) => .ea ℓ | .inr (.inr ()) => .ey
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ℓ | ℓ | ⟨⟩ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun x ↦ congrArg f (e.left_inv x).symm)]
  simp [e, add_assoc]

private lemma sum_reducedEdge_conv {k : ℕ} {M : Type*} [AddCommMonoid M] (f : ReducedEdge k → M) :
    ∑ e : ReducedEdge k, f e = (∑ ℓ : Fin (k + 1), f (.rw ℓ)) + ∑ ℓ : Fin k, f (.ra ℓ) := by
  let e : ReducedEdge k ≃ Fin (k + 1) ⊕ Fin k :=
    { toFun := fun | .rw ℓ => .inl ℓ | .ra ℓ => .inr ℓ
      invFun := fun | .inl ℓ => .rw ℓ | .inr ℓ => .ra ℓ
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ℓ | ℓ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun x ↦ congrArg f (e.left_inv x).symm)]
  simp [e]

private lemma ac_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith (s := Set.uIcc a b)
        |>.absolutelyContinuousOnInterval
  | @insert x s hx ih =>
      have heq : (fun t ↦ ∑ i ∈ insert x s, f i t) = fun t ↦ f x t + ∑ i ∈ s, f i t :=
        funext fun t ↦ Finset.sum_insert hx
      rw [heq]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma deriv_reluScalar_comp_eq_heaviside {z : ℝ → ℝ} {z' t s : ℝ}
    (hz : HasDerivAt z z' t) (hr : DifferentiableAt ℝ (reluScalar ∘ z) t)
    (hs : s ∈ setValuedHeaviside (z t)) : deriv (reluScalar ∘ z) t = s * z' := by
  let r : ℝ → ℝ := reluScalar ∘ z
  rcases lt_trichotomy (z t) 0 with hzt | hzt | hzt
  · rw [setValuedHeaviside_of_neg hzt, Set.mem_singleton_iff] at hs; subst hs
    have hev : r =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      (hz.continuousAt.tendsto.eventually (Iio_mem_nhds hzt)).mono fun _ hu ↦ reluScalar_of_neg hu
    rw [hev.deriv_eq]; simp
  · have hmin0 : IsLocalMin r t := Filter.Eventually.of_forall fun u ↦ by
      change reluScalar (z t) ≤ reluScalar (z u); rw [hzt, reluScalar_zero]
      exact reluScalar_nonneg _
    have h0 : deriv r t = 0 := hmin0.hasDerivAt_eq_zero hr.hasDerivAt
    have hmin1 : IsLocalMin (fun u ↦ r u - z u) t := Filter.Eventually.of_forall fun u ↦ by
      change reluScalar (z t) - z t ≤ reluScalar (z u) - z u
      rw [hzt, reluScalar_zero, sub_zero, sub_nonneg, reluScalar_def]
      exact le_max_left (z u) 0
    have h1 : deriv r t - z' = 0 := hmin1.hasDerivAt_eq_zero (hr.hasDerivAt.sub hz)
    rw [h0, show z' = 0 by linarith, mul_zero]
  · rw [setValuedHeaviside_of_pos hzt, Set.mem_singleton_iff] at hs; subst hs
    have hev : r =ᶠ[𝓝 t] z := (hz.continuousAt.tendsto.eventually (Ioi_mem_nhds hzt)).mono
      fun _ hu ↦ reluScalar_of_nonneg hu.le
    rw [hev.deriv_eq, hz.deriv, one_mul]

private lemma isCompact_gateCube {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    IsCompact {s : GatePattern widths | IsGateInIcc s} := by
  have heq : {s : GatePattern widths | IsGateInIcc s} =
      Set.univ.pi fun (_ : Fin k) ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    ext s; exact ⟨fun h ℓ _ j _ ↦ (isGateInIcc_def s).mp h ℓ j,
      fun h ↦ (isGateInIcc_def s).mpr fun ℓ j ↦ h ℓ trivial j trivial⟩
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma embedState_eq_add {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (xIn : EuclideanSpace ℝ (Fin (widths 0))) (ω : FreeCoords widths) :
    embedState widths xIn ω = boundaryCochain widths xIn + freeInclude widths ω := by
  ext v : 1; cases v <;> simp [PiLp.add_apply, ← extVec_add]

private lemma reducedEmbedState_eq_add {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (ω : ReducedFreeCoords widths) :
    reducedEmbedState widths xIn yTarget ω =
      reducedBoundaryCochain widths xIn yTarget + reducedFreeInclude widths ω := by
  ext v : 1; cases v <;> simp [PiLp.add_apply, ← extVec_add]

private lemma inner_freeInclude_eq_extract {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (η : FreeCoords widths) (x : ZeroCochain (vertexStalk widths)) :
    ⟪freeInclude widths η, x⟫_ℝ = ⟪η, extractFreeCoords widths x⟫_ℝ := by
  have hmem : freeInclude widths η ∈ freeSubspace widths :=
    (mem_freeSubspace_iff _).mpr ⟨by simp, fun _ _ ↦ by simp⟩
  have horth : ⟪freeInclude widths η, x - (freeSubspace widths).starProjection x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal x) _ hmem
  rw [inner_sub_right, sub_eq_zero, starProjection_freeSubspace_eq,
    (freeInclude widths).inner_map_map] at horth
  exact horth

private lemma fullGateCoboundary_adjoint_coboundary {k : ℕ} (N : ReLUNetwork k)
    (s : GatePattern N.widths) (x : ZeroCochain (vertexStalk N.widths)) :
    (fullGateCoboundary N s).adjoint ((gateNeuralSheaf N s LinearMap.id).coboundary x) =
      extractFreeCoords N.widths ((gateNeuralSheaf N s LinearMap.id).laplacian x) := by
  refine ext_inner_left ℝ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, fullGateCoboundary_apply, Sheaf.laplacian_def,
    ContinuousLinearMap.comp_apply, ← inner_freeInclude_eq_extract,
    ContinuousLinearMap.adjoint_inner_right]

private lemma freeCoordsEquiv_extractFreeCoords {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (x : ZeroCochain (vertexStalk widths)) :
    freeCoordsEquiv widths (extractFreeCoords widths x) =
      (freeSubspace widths).orthogonalProjectionOnto x := by
  apply Subtype.ext; rw [coe_freeCoordsEquiv, ← starProjection_freeSubspace_eq]; rfl

private lemma reluLinear_patternOfFreeCoords {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ω : FreeCoords widths) (ℓ : Fin k) :
    reluLinear (patternOfFreeCoords ω ℓ) (ω (.ew ℓ.castSucc)) = reluVec (ω (.ew ℓ.castSucc)) := by
  let N0 : ReLUNetwork k := ⟨widths, fun _ ↦ 0, fun _ ↦ 0⟩
  have h1 := coboundary_stateNeuralSheaf_embedState_ea N0 LinearMap.id 0 ω ℓ
  rw [stateNeuralSheaf_def, patternOfCochain_embedState,
    coboundary_neuralSheaf_embedState_ea] at h1
  exact sub_right_inj.mp h1

private lemma patternOfFreeCoords_of_pos {k : ℕ} {widths : Fin (k + 2) → ℕ}
    {ω : FreeCoords widths} {ℓ : Fin k} {j : Fin (widths ℓ.castSucc.succ)}
    (h : 0 < (ω (.ew ℓ.castSucc)).ofLp j) : patternOfFreeCoords ω ℓ j = true := by
  have heq := congrArg (fun v : EuclideanSpace ℝ _ ↦ v.ofLp j)
    (reluLinear_patternOfFreeCoords ω ℓ)
  rw [reluLinear_apply, reluVec_apply, reluScalar_of_nonneg h.le] at heq
  cases hb : patternOfFreeCoords ω ℓ j
  · simp [hb] at heq; linarith
  · rfl

private lemma patternOfFreeCoords_of_neg {k : ℕ} {widths : Fin (k + 2) → ℕ}
    {ω : FreeCoords widths} {ℓ : Fin k} {j : Fin (widths ℓ.castSucc.succ)}
    (h : (ω (.ew ℓ.castSucc)).ofLp j < 0) : patternOfFreeCoords ω ℓ j = false := by
  have heq := congrArg (fun v : EuclideanSpace ℝ _ ↦ v.ofLp j)
    (reluLinear_patternOfFreeCoords ω ℓ)
  rw [reluLinear_apply, reluVec_apply, reluScalar_of_neg h] at heq
  cases hb : patternOfFreeCoords ω ℓ j
  · rfl
  · simp [hb] at heq; linarith

private lemma coboundary_gateNeuralSheaf_boundaryCochain_eq {k : ℕ} (N : ReLUNetwork k)
    (s₁ s₂ : GatePattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    (gateNeuralSheaf N s₁ LinearMap.id).coboundary (boundaryCochain N.widths xIn) =
      (gateNeuralSheaf N s₂ LinearMap.id).coboundary (boundaryCochain N.widths xIn) := by
  ext e : 1; cases e with
  | ew ℓ =>
      refine Fin.cases ?_ ?_ ℓ
      · rw [coboundary_gateNeuralSheaf_ew_zero, coboundary_gateNeuralSheaf_ew_zero]
      · intro j; rw [coboundary_gateNeuralSheaf_ew_succ, coboundary_gateNeuralSheaf_ew_succ]
  | ea ℓ =>
      rw [coboundary_gateNeuralSheaf_ea, coboundary_gateNeuralSheaf_ea,
        boundaryCochain_vz, map_zero, map_zero]
  | ey => rw [coboundary_gateNeuralSheaf_ey, coboundary_gateNeuralSheaf_ey]

/-! ## 1. Total ReLU Discord Lyapunov Potential (`eq:lyapunov`) -/

section FullPotential
variable {k : ℕ} (N : ReLUNetwork k) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))

/-- State-dependent ReLU sheaf coboundary residual `δ_{F(ω)}(u ⊕ ω) ∈ FreeCoords N.widths`. -/
noncomputable def reluResidual (ω : FreeCoords N.widths) : FreeCoords N.widths :=
  (stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id).coboundary
    (embedState N.widths xIn ω)

theorem reluResidual_def (ω : FreeCoords N.widths) :
    reluResidual N xIn ω = (stateNeuralSheaf N (embedState N.widths xIn ω)
      LinearMap.id).coboundary (embedState N.widths xIn ω) := by rfl

@[simp] theorem reluResidual_ew_zero (ω : FreeCoords N.widths) :
    reluResidual N xIn ω (.ew 0) =
      ω (.ew 0) - (WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0) := by
  rw [reluResidual_def, stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_zero]

@[simp] theorem reluResidual_ew_succ (ω : FreeCoords N.widths) (j : Fin k) :
    reluResidual N xIn ω (.ew j.succ) =
      ω (.ew j.succ) -
        (WithLp.toLp 2 (N.weights j.succ *ᵥ (ω (.ea j)).ofLp) + N.biases j.succ) := by
  rw [reluResidual_def, stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_succ]

@[simp] theorem reluResidual_ea (ω : FreeCoords N.widths) (ℓ : Fin k) :
    reluResidual N xIn ω (.ea ℓ) = ω (.ea ℓ) - reluVec (ω (.ew ℓ.castSucc)) := by
  rw [reluResidual_def, coboundary_stateNeuralSheaf_embedState_ea]

@[simp] theorem reluResidual_ey (ω : FreeCoords N.widths) :
    reluResidual N xIn ω .ey =
      ω .ey - castEuclid (congrArg N.widths (Fin.succ_last k)) (ω (.ew (Fin.last k))) := by
  rw [reluResidual_def, stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ey,
    LinearMap.id_apply]; ext i; simp

private noncomputable def reluEdgeVec (widths : Fin (k + 2) → ℕ) (ω : FreeCoords widths) :
    FreeCoords widths :=
  mkFreeCoords (fun _ ↦ 0) (fun ℓ ↦ reluVec (ω (.ew ℓ.castSucc))) 0

private lemma reluResidual_eq_affine_sub_relu (ω : FreeCoords N.widths) :
    reluResidual N xIn ω =
      fullGateCoboundary N 0 ω +
        (gateNeuralSheaf N 0 LinearMap.id).coboundary (boundaryCochain N.widths xIn) -
        reluEdgeVec N.widths ω := by
  have hlin : fullGateCoboundary N 0 ω +
      (gateNeuralSheaf N 0 LinearMap.id).coboundary (boundaryCochain N.widths xIn) =
      (gateNeuralSheaf N 0 LinearMap.id).coboundary (embedState N.widths xIn ω) := by
    rw [fullGateCoboundary_apply, ← map_add, embedState_eq_add,
      add_comm (freeInclude N.widths ω)]
  rw [hlin]; ext e : 1; rw [PiLp.sub_apply]; cases e with
  | ew ℓ =>
      refine Fin.cases ?_ ?_ ℓ
      · rw [reluResidual_ew_zero, coboundary_gateNeuralSheaf_embedState_ew_zero,
          reluEdgeVec, mkFreeCoords_ew, sub_zero]
      · intro j
        rw [reluResidual_ew_succ, coboundary_gateNeuralSheaf_embedState_ew_succ,
          reluEdgeVec, mkFreeCoords_ew, sub_zero]
  | ea ℓ =>
      rw [reluResidual_ea, coboundary_gateNeuralSheaf_embedState_ea, reluEdgeVec, mkFreeCoords_ea]
      have h0 : gateLinear ((0 : GatePattern N.widths) ℓ) (ω (.ew ℓ.castSucc)) = 0 := by
        ext i; simp [gateLinear_apply]
      rw [h0, sub_zero]
  | ey =>
      rw [reluResidual_ey, coboundary_gateNeuralSheaf_embedState_ey, LinearMap.id_apply,
        reluEdgeVec, mkFreeCoords_ey, sub_zero]; ext i; simp

private lemma reluResidual_forwardPassFreeCoords :
    reluResidual N xIn (forwardPassFreeCoords N xIn) = 0 := by
  ext e : 1; rw [PiLp.zero_apply]; cases e with
  | ew ℓ =>
      refine Fin.cases (by rw [reluResidual_ew_zero, forwardPassFreeCoords_ew,
        ReLUNetwork.layerPreAct_eq, ReLUNetwork.layerPostAct_zero, sub_self]) (fun j ↦ by
        rw [reluResidual_ew_succ, forwardPassFreeCoords_ew, forwardPassFreeCoords_ea,
          ReLUNetwork.layerPreAct_eq, sub_self]) ℓ
  | ea ℓ =>
      rw [reluResidual_ea, forwardPassFreeCoords_ea, forwardPassFreeCoords_ew,
        ReLUNetwork.layerPostAct_succ, sub_self]
  | ey =>
      rw [reluResidual_ey, forwardPassFreeCoords_ey, forwardPassFreeCoords_ew,
        ReLUNetwork.forwardPreOut_eq]; ext i; simp

/-- Continuity of the state-dependent residual `reluResidual N xIn`. -/
theorem continuous_reluResidual : Continuous (reluResidual N xIn) := by
  have heq : reluResidual N xIn = fun ω ↦ fullGateCoboundary N 0 ω +
      (gateNeuralSheaf N 0 LinearMap.id).coboundary (boundaryCochain N.widths xIn) -
      reluEdgeVec N.widths ω := funext (reluResidual_eq_affine_sub_relu N xIn)
  rw [heq]
  refine ((fullGateCoboundary N 0).continuous.add continuous_const).sub ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e ↦ ?_)
  cases e with
  | ew ℓ => exact continuous_const.congr fun ω ↦ (mkFreeCoords_ew _ _ _ ℓ).symm
  | ey => exact continuous_const.congr fun ω ↦ (mkFreeCoords_ey _ _ _).symm
  | ea ℓ =>
      exact (continuous_reluVec.comp (freeZCLM N.widths ℓ.castSucc).continuous).congr
        fun ω ↦ by
          dsimp only [reluEdgeVec, Function.comp_apply]
          rw [mkFreeCoords_ea, freeZCLM_apply]

/-- Total ReLU discord Lyapunov potential `(1 / 2) * ‖δ_{F(ω)}(u ⊕ ω)‖²` (`eq:lyapunov`). -/
noncomputable def reluDiscordEnergy (ω : FreeCoords N.widths) : ℝ :=
  (1 / 2 : ℝ) * (stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id).discord
    (embedState N.widths xIn ω)

theorem reluDiscordEnergy_def (ω : FreeCoords N.widths) :
    reluDiscordEnergy N xIn ω = (1 / 2 : ℝ) *
      (stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id).discord
        (embedState N.widths xIn ω) := by rfl

theorem reluDiscordEnergy_eq_half_norm_sq (ω : FreeCoords N.widths) :
    reluDiscordEnergy N xIn ω = (1 / 2 : ℝ) * ‖reluResidual N xIn ω‖ ^ 2 := by
  rw [reluDiscordEnergy_def, Sheaf.discord_def, reluResidual_def]

theorem reluDiscordEnergy_nonneg (ω : FreeCoords N.widths) : 0 ≤ reluDiscordEnergy N xIn ω := by
  rw [reluDiscordEnergy_eq_half_norm_sq]; positivity

theorem continuous_reluDiscordEnergy : Continuous (reluDiscordEnergy N xIn) :=
  (continuous_const.mul ((continuous_reluResidual N xIn).norm.pow 2)).congr
    fun ω ↦ (reluDiscordEnergy_eq_half_norm_sq N xIn ω).symm

/-- Exact quadratic-form identity (`eq:lyapunov`) inside activation region `σ`. -/
theorem reluDiscordEnergy_eq_quadratic (σ : ActPattern N.widths)
    {ω : FreeCoords N.widths} (hσ : patternOfFreeCoords ω = σ) :
    let F := neuralSheaf N σ LinearMap.id
    let δΩ := fullGateCoboundary N (boolToGatePattern σ)
    let u := boundaryCochain N.widths xIn
    reluDiscordEnergy N xIn ω =
      (1 / 2 : ℝ) * ⟪ω, δΩ.adjoint (δΩ ω)⟫_ℝ +
        ⟪ω, δΩ.adjoint (F.coboundary u)⟫_ℝ + (1 / 2 : ℝ) * F.discord u := by
  intro F δΩ u
  have hF : stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id = F := by
    rw [stateNeuralSheaf_def, patternOfCochain_embedState, hσ]
  have hδ : F.coboundary (embedState N.widths xIn ω) = δΩ ω + F.coboundary u := by
    rw [embedState_eq_add, map_add, add_comm]
    congr 1
    rw [show δΩ ω = (gateNeuralSheaf N (boolToGatePattern σ) LinearMap.id).coboundary
      (freeInclude N.widths ω) from fullGateCoboundary_apply N _ ω,
      gateNeuralSheaf_boolToGatePattern]
  have h1 : ⟪δΩ ω, δΩ ω⟫_ℝ = ⟪ω, δΩ.adjoint (δΩ ω)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right δΩ ω (δΩ ω)).symm
  have h2 : ⟪δΩ ω, F.coboundary u⟫_ℝ = ⟪ω, δΩ.adjoint (F.coboundary u)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right δΩ ω (F.coboundary u)).symm
  have hnorm : ‖δΩ ω + F.coboundary u‖ ^ 2 =
      ⟪ω, δΩ.adjoint (δΩ ω)⟫_ℝ + 2 * ⟪ω, δΩ.adjoint (F.coboundary u)⟫_ℝ + F.discord u := by
    rw [norm_add_sq_real, h2, ← Sheaf.discord_def, ← h1, real_inner_self_eq_norm_sq]
  rw [reluDiscordEnergy_def, hF, Sheaf.discord_def, hδ, hnorm]; ring

/-- Zero-locus characterization: `reluDiscordEnergy N xIn ω = 0 ↔ ω = forwardPassFreeCoords N xIn`.
-/
@[simp] theorem reluDiscordEnergy_eq_zero_iff (ω : FreeCoords N.widths) :
    reluDiscordEnergy N xIn ω = 0 ↔ ω = forwardPassFreeCoords N xIn := by
  rw [reluDiscordEnergy_eq_half_norm_sq]; constructor
  · intro h
    have hsq : ‖reluResidual N xIn ω‖ ^ 2 = 0 := by linarith
    exact eq_forwardPassFreeCoords_of_coboundary_stateNeuralSheaf_eq_zero N xIn ω
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl; simp [reluResidual_forwardPassFreeCoords N xIn]

@[simp] theorem reluDiscordEnergy_forwardPassFreeCoords :
    reluDiscordEnergy N xIn (forwardPassFreeCoords N xIn) = 0 :=
  (reluDiscordEnergy_eq_zero_iff N xIn _).mpr rfl

/-- Uniform quadratic coercivity of `reluDiscordEnergy` with constant `minFullSpectralGap N`. -/
theorem minFullSpectralGap_mul_norm_sq_le_reluDiscordEnergy (ω : FreeCoords N.widths) :
    let b0 := (gateNeuralSheaf N 0 LinearMap.id).coboundary (boundaryCochain N.widths xIn)
    minFullSpectralGap N * ‖ω‖ ^ 2 ≤ 4 * reluDiscordEnergy N xIn ω + 2 * ‖b0‖ ^ 2 := by
  intro b0; let s := boolToGatePattern (patternOfFreeCoords ω)
  have hgap := minFullSpectralGap_mul_norm_sq_le_coboundary N
    (isGateInIcc_boolToGatePattern (patternOfFreeCoords ω)) ω
  have hres : reluResidual N xIn ω = fullGateCoboundary N s ω + b0 := by
    rw [reluResidual_def, stateNeuralSheaf_def, patternOfCochain_embedState,
      ← gateNeuralSheaf_boolToGatePattern N LinearMap.id (patternOfFreeCoords ω),
      embedState_eq_add, map_add, add_comm, fullGateCoboundary_apply,
      coboundary_gateNeuralSheaf_boundaryCochain_eq N s 0 xIn]
  have htri : ‖fullGateCoboundary N s ω‖ ≤ ‖reluResidual N xIn ω‖ + ‖b0‖ := by
    rw [show fullGateCoboundary N s ω = reluResidual N xIn ω - b0 from by
      rw [hres, add_sub_cancel_right]]; exact norm_sub_le _ _
  have hsq : ‖fullGateCoboundary N s ω‖ ^ 2 ≤ 2 * ‖reluResidual N xIn ω‖ ^ 2 + 2 * ‖b0‖ ^ 2 := by
    nlinarith [sq_nonneg (‖reluResidual N xIn ω‖ - ‖b0‖), norm_nonneg (fullGateCoboundary N s ω)]
  rw [reluDiscordEnergy_eq_half_norm_sq]; linarith

/-- Every sublevel set `{ω | reluDiscordEnergy N xIn ω ≤ c}` is compact. -/
theorem isCompact_sublevel_reluDiscordEnergy (c : ℝ) :
    IsCompact {ω : FreeCoords N.widths | reluDiscordEnergy N xIn ω ≤ c} := by
  by_cases hnt : Nontrivial (FreeCoords N.widths)
  · have hpos : 0 < minFullSpectralGap N := minFullSpectralGap_pos N
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_reluDiscordEnergy N xIn) continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : FreeCoords N.widths)]
    let b0 := (gateNeuralSheaf N 0 LinearMap.id).coboundary (boundaryCochain N.widths xIn)
    refine ⟨Real.sqrt ((max 0 (4 * c + 2 * ‖b0‖ ^ 2)) / minFullSpectralGap N), fun ω hω ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoerc := minFullSpectralGap_mul_norm_sq_le_reluDiscordEnergy N xIn ω
    have hle : ‖ω‖ ^ 2 ≤ max 0 (4 * c + 2 * ‖b0‖ ^ 2) / minFullSpectralGap N := by
      rw [le_div_iff₀ hpos]; linarith [show reluDiscordEnergy N xIn ω ≤ c from hω,
        le_max_right (0 : ℝ) (4 * c + 2 * ‖b0‖ ^ 2)]
    exact (Real.le_sqrt (norm_nonneg ω) (by positivity)).mpr hle
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton

end FullPotential

/-! ## 2. Filippov/Clarke Conservative Gradient Field and PL Inequality -/

section FullFilippovField

/-- Gate compatibility predicate on `FreeCoords widths`. -/
def IsCompatibleGate {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ω : FreeCoords widths) (s : GatePattern widths) : Prop :=
  ∀ (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)),
    s ℓ j ∈ setValuedHeaviside ((ω (.ew ℓ.castSucc)).ofLp j)

@[simp] theorem isCompatibleGate_iff {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ω : FreeCoords widths) (s : GatePattern widths) :
    IsCompatibleGate ω s ↔ ∀ (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)),
      s ℓ j ∈ setValuedHeaviside ((ω (.ew ℓ.castSucc)).ofLp j) := by rfl

theorem IsCompatibleGate.isGateInIcc {k : ℕ} {widths : Fin (k + 2) → ℕ}
    {ω : FreeCoords widths} {s : GatePattern widths} (hs : IsCompatibleGate ω s) :
    IsGateInIcc s :=
  (isGateInIcc_def s).mpr fun ℓ j ↦ (mem_setValuedHeaviside_iff.mp (hs ℓ j)).1

theorem isCompatibleGate_boolToGatePattern {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ω : FreeCoords widths) : IsCompatibleGate ω (boolToGatePattern (patternOfFreeCoords ω)) := by
  intro ℓ j
  rcases lt_trichotomy ((ω (.ew ℓ.castSucc)).ofLp j) 0 with hlt | heq | hgt
  · rw [boolToGatePattern_apply, patternOfFreeCoords_of_neg hlt, setValuedHeaviside_of_neg hlt]
    simp
  · rw [heq, setValuedHeaviside_zero, boolToGatePattern_apply]
    cases patternOfFreeCoords ω ℓ j <;> simp
  · rw [boolToGatePattern_apply, patternOfFreeCoords_of_pos hgt, setValuedHeaviside_of_pos hgt]
    simp

variable {k : ℕ} (N : ReLUNetwork k) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))

/-- Filippov/Clarke conservative set-valued gradient field of `reluDiscordEnergy N xIn`. -/
noncomputable def reluFilippovField (ω : FreeCoords N.widths) : Set (FreeCoords N.widths) :=
  {ξ | ∃ s : GatePattern N.widths, IsCompatibleGate ω s ∧
    ξ = (fullGateCoboundary N s).adjoint (reluResidual N xIn ω)}

theorem reluFilippovField_def (ω : FreeCoords N.widths) :
    reluFilippovField N xIn ω = {ξ | ∃ s : GatePattern N.widths, IsCompatibleGate ω s ∧
      ξ = (fullGateCoboundary N s).adjoint (reluResidual N xIn ω)} := by rfl

@[simp] theorem mem_reluFilippovField_iff {ω ξ : FreeCoords N.widths} :
    ξ ∈ reluFilippovField N xIn ω ↔ ∃ s : GatePattern N.widths, IsCompatibleGate ω s ∧
      ξ = (fullGateCoboundary N s).adjoint (reluResidual N xIn ω) := by rfl

private noncomputable def gateUnitCLM (widths : Fin (k + 2) → ℕ)
    (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)) : FreeCoords widths →L[ℝ] FreeCoords widths :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun
        | .ea m => if h : m = ℓ then
            h ▸ WithLp.toLp 2 (fun i ↦ if i = j then (v (.ew ℓ.castSucc)).ofLp j else 0) else 0
        | _ => 0
      map_add' := fun u v ↦ by
        ext e : 1; cases e with
        | ew _ | ey => simp [PiLp.add_apply]
        | ea m =>
            by_cases h : m = ℓ
            · subst h; ext i; by_cases hi : i = j <;> simp [PiLp.add_apply, hi]
            · simp [PiLp.add_apply, h]
      map_smul' := fun c v ↦ by
        ext e : 1; cases e with
        | ew _ | ey => simp [PiLp.smul_apply]
        | ea m =>
            by_cases h : m = ℓ
            · subst h; ext i; by_cases hi : i = j <;> simp [PiLp.smul_apply, hi]
            · simp [PiLp.smul_apply, h] }

private lemma fullGateCoboundary_eq_affine (s : GatePattern N.widths) :
    fullGateCoboundary N s = fullGateCoboundary N 0 -
      ∑ ℓ : Fin k, ∑ j : Fin (N.widths ℓ.castSucc.succ), s ℓ j • gateUnitCLM N.widths ℓ j := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext e : 1; ext i
  simp only [FunLike.coe_sub, Pi.sub_apply, PiLp.sub_apply]
  have hsum_eval : ((∑ ℓ : Fin k, ∑ j : Fin (N.widths ℓ.castSucc.succ),
        s ℓ j • gateUnitCLM N.widths ℓ j) v e).ofLp i =
      ∑ ℓ : Fin k, ∑ j : Fin (N.widths ℓ.castSucc.succ),
        s ℓ j * ((gateUnitCLM N.widths ℓ j v) e).ofLp i := by
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul]
  rw [hsum_eval]
  cases e with
  | ew m =>
      have h0 : ∑ ℓ : Fin k, ∑ j : Fin (N.widths ℓ.castSucc.succ),
          s ℓ j * ((gateUnitCLM N.widths ℓ j v) (.ew m)).ofLp i = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ rfl
      rw [h0, sub_zero]
      induction m using Fin.cases with
      | zero => rw [fullGateCoboundary_ew_zero, fullGateCoboundary_ew_zero]
      | succ r => rw [fullGateCoboundary_ew_succ, fullGateCoboundary_ew_succ]
  | ey =>
      have h0 : ∀ ℓ j, ((gateUnitCLM N.widths ℓ j v) .ey).ofLp i = 0 := fun _ _ ↦ rfl
      simp [fullGateCoboundary_ey, h0]
  | ea m =>
      have hterm : ∀ ℓ : Fin k, ∀ j : Fin (N.widths ℓ.castSucc.succ),
          ((gateUnitCLM N.widths ℓ j v) (.ea m)).ofLp i =
            if h : m = ℓ then (if h ▸ i = j then (v (.ew ℓ.castSucc)).ofLp j else 0) else 0 := by
        intro ℓ j; by_cases h : m = ℓ
        · subst h; simp [gateUnitCLM]
        · simp [gateUnitCLM, h]
      have hsum : (∑ ℓ : Fin k, ∑ j : Fin (N.widths ℓ.castSucc.succ),
          s ℓ j * ((gateUnitCLM N.widths ℓ j v) (.ea m)).ofLp i) =
          s m i * (v (.ew m.castSucc)).ofLp i := by
        rw [Finset.sum_eq_single m (fun ℓ _ hℓ ↦ Finset.sum_eq_zero fun j _ ↦ by
            rw [hterm, dite_eq_right (Ne.symm hℓ), mul_zero])
          (fun h ↦ absurd (Finset.mem_univ m) h)]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by
            rw [hterm, dite_eq_left rfl, ite_eq_right (Ne.symm hj), mul_zero])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        rw [hterm, dite_eq_left rfl, ite_eq_left rfl]
      rw [hsum]; simp [gateLinear_apply]

private lemma continuous_fullGateCoboundary_adjoint :
    Continuous fun s : GatePattern N.widths ↦ (fullGateCoboundary N s).adjoint := by
  have hcont : Continuous fun s : GatePattern N.widths ↦ fullGateCoboundary N s := by
    rw [show (fun s : GatePattern N.widths ↦ fullGateCoboundary N s) =
        fun s ↦ fullGateCoboundary N 0 - ∑ ℓ : Fin k, ∑ j : Fin (N.widths ℓ.castSucc.succ),
          s ℓ j • gateUnitCLM N.widths ℓ j from funext (fullGateCoboundary_eq_affine N)]
    fun_prop
  exact ContinuousLinearMap.adjoint.continuous.comp hcont

/-- `reluFilippovField N xIn` is a Marchaud set-valued map on `FreeCoords N.widths`. -/
theorem isMarchaudMap_reluFilippovField : ODE.IsMarchaudMap (reluFilippovField N xIn) := by
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun ω ↦ ⟨_, boolToGatePattern (patternOfFreeCoords ω),
    isCompatibleGate_boolToGatePattern ω, rfl⟩, ?_, ?_, ?_⟩
  · intro ω ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
    obtain ⟨s₁, hs₁, rfl⟩ := (mem_reluFilippovField_iff N xIn).mp hξ₁
    obtain ⟨s₂, hs₂, rfl⟩ := (mem_reluFilippovField_iff N xIn).mp hξ₂
    refine ⟨fun ℓ j ↦ a * s₁ ℓ j + b * s₂ ℓ j, fun ℓ j ↦
      isMarchaudMap_setValuedHeaviside.convex _ (hs₁ ℓ j) (hs₂ ℓ j) ha hb hab, ?_⟩
    have haff : fullGateCoboundary N (fun ℓ j ↦ a * s₁ ℓ j + b * s₂ ℓ j) =
        a • fullGateCoboundary N s₁ + b • fullGateCoboundary N s₂ := by
      refine ContinuousLinearMap.ext fun v ↦ ?_; ext e : 1; cases e with
      | ew ℓ =>
          induction ℓ using Fin.cases with
          | zero =>
              simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
                Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, fullGateCoboundary_ew_zero]
              rw [← add_smul, hab, one_smul]
          | succ j =>
              simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
                Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, fullGateCoboundary_ew_succ]
              rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, ← add_smul, hab, one_smul,
                one_smul]
      | ea ℓ =>
          ext i
          simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
            Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, fullGateCoboundary_ea, PiLp.sub_apply,
            gateLinear_apply, smul_eq_mul]
          linear_combination -((v (.ea ℓ)).ofLp i) * hab
      | ey =>
          simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
            Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, fullGateCoboundary_ey]
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, ← add_smul, hab, one_smul,
            one_smul]
    rw [haff, map_add, map_smul, map_smul]; rfl
  · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    rintro p p₀ hp hlim
    have hω_lim := continuous_fst.continuousAt.tendsto.comp hlim
    have hξ_lim := continuous_snd.continuousAt.tendsto.comp hlim
    choose s hs hξ using fun n ↦ (mem_reluFilippovField_iff N xIn).mp (hp n)
    obtain ⟨s₀, hs₀_cube, φ, hφ_mono, hs_lim⟩ :=
      (isCompact_gateCube N.widths).tendsto_subseq fun n ↦ (hs n).isGateInIcc
    have hφ := hφ_mono.tendsto_atTop
    have hcompat : IsCompatibleGate p₀.1 s₀ := fun ℓ j ↦ by
      have hz : Tendsto (fun n ↦ ((p (φ n)).1 (.ew ℓ.castSucc)).ofLp j) atTop
          (𝓝 ((p₀.1 (.ew ℓ.castSucc)).ofLp j)) := by
        simpa only [Function.comp_def, ContinuousLinearMap.coe_comp, EuclideanSpace.coe_proj,
          freeZCLM_apply] using
          ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
            (freeZCLM N.widths ℓ.castSucc).continuous).continuousAt.tendsto.comp (hω_lim.comp hφ)
      have hsj : Tendsto (fun n ↦ s (φ n) ℓ j) atTop (𝓝 (s₀ ℓ j)) :=
        ((continuous_apply j).comp
          (continuous_apply ℓ :
            Continuous fun q : GatePattern N.widths ↦ q ℓ)).continuousAt.tendsto.comp hs_lim
      exact mem_setValuedHeaviside_iff.mpr ⟨(isGateInIcc_def s₀).mp hs₀_cube ℓ j,
        tendsto_nhds_unique ((hsj.mul hz).congr fun n ↦
          (mem_setValuedHeaviside_iff.mp (hs (φ n) ℓ j)).2)
          (continuous_reluScalar.continuousAt.tendsto.comp hz)⟩
    have hadj_lim := isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
      (((continuous_fullGateCoboundary_adjoint N).continuousAt.tendsto.comp hs_lim).prodMk_nhds
        ((continuous_reluResidual N xIn).continuousAt.tendsto.comp (hω_lim.comp hφ)))
    exact ⟨s₀, hcompat, tendsto_nhds_unique (hξ_lim.comp hφ)
      (hadj_lim.congr fun n ↦ (hξ (φ n)).symm)⟩
  · rw [ODE.isLocallyBoundedSetValued_iff]
    obtain ⟨C, hC⟩ := (isCompact_gateCube N.widths).exists_bound_of_continuousOn
      (continuous_fullGateCoboundary_adjoint N).continuousOn
    intro ω
    obtain ⟨M, hM⟩ := (isCompact_closedBall ω 1).exists_bound_of_continuousOn
      (continuous_reluResidual N xIn).continuousOn
    refine ⟨Metric.ball ω 1, Metric.ball_mem_nhds ω zero_lt_one, max 0 C * max 0 M, ?_⟩
    intro y hy ξ hξ
    obtain ⟨s, hs, rfl⟩ := (mem_reluFilippovField_iff N xIn).mp hξ
    exact ((fullGateCoboundary N s).adjoint.le_opNorm _).trans
      (mul_le_mul ((hC s hs.isGateInIcc).trans (le_max_right _ _))
        ((hM y (Metric.ball_subset_closedBall hy)).trans (le_max_right _ _))
        (norm_nonneg _) (le_max_left _ _))

/-- `reluFilippovField N xIn` is a Bolte–Pauwels conservative field for `reluDiscordEnergy N xIn`.
-/
theorem isConservativeField_reluDiscordEnergy :
    ODE.IsConservativeField (reluDiscordEnergy N xIn) (reluFilippovField N xIn) := by
  intro T hT γ v ⟨M, hM⟩ hv hrep
  let Mnn : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  have hγ_lip : LipschitzOnWith Mnn γ (Set.Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep
      (hM.mono fun _ ht ↦ ht.trans (le_max_right _ _))
  let b0 := (gateNeuralSheaf N 0 LinearMap.id).coboundary (boundaryCochain N.widths xIn)
  let coordCLM (e : NeuralEdge k) (i : EdgeStalkIdx N.widths e) : FreeCoords N.widths →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp (PiLp.proj (𝕜 := ℝ) 2 (edgeStalk N.widths) e)
  have hcoord (e : NeuralEdge k) (i : EdgeStalkIdx N.widths e) (ω : FreeCoords N.widths) :
      coordCLM e i ω = (ω e).ofLp i := rfl
  let zCoord (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)) : FreeCoords N.widths →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp (freeZCLM N.widths ℓ.castSucc)
  let rReLU (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)) : ℝ → ℝ :=
    reluScalar ∘ (zCoord ℓ j ∘ γ)
  have hr_ac : ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
      AbsolutelyContinuousOnInterval (rReLU ℓ j) 0 T := fun ℓ j ↦ by
    have h := lipschitzWith_reluScalar.comp_lipschitzOnWith
      ((zCoord ℓ j).lipschitzWith.comp_lipschitzOnWith hγ_lip)
    rw [← uIcc_of_le hT.le] at h; exact h.absolutelyContinuousOnInterval
  have hlin_ac : ∀ (e : NeuralEdge k) (i : EdgeStalkIdx N.widths e),
      AbsolutelyContinuousOnInterval
        (fun t ↦ (fullGateCoboundary N 0 (γ t) e).ofLp i + (b0 e).ofLp i) 0 T := fun e i ↦ by
    have h1 := ((coordCLM e i).comp (fullGateCoboundary N 0)).lipschitzWith.comp_lipschitzOnWith
      hγ_lip
    have h2 : LipschitzOnWith 0 (fun _ : ℝ ↦ (b0 e).ofLp i) (Set.Icc 0 T) :=
      (LipschitzWith.const _).lipschitzOnWith
    rw [← uIcc_of_le hT.le] at h1 h2
    exact h1.absolutelyContinuousOnInterval.add h2.absolutelyContinuousOnInterval
  have hres_ac : ∀ (e : NeuralEdge k) (i : EdgeStalkIdx N.widths e),
      AbsolutelyContinuousOnInterval (fun t ↦ (reluResidual N xIn (γ t) e).ofLp i) 0 T := by
    intro e i
    have heq : (fun t ↦ (reluResidual N xIn (γ t) e).ofLp i) = fun t ↦
        ((fullGateCoboundary N 0 (γ t) e).ofLp i + (b0 e).ofLp i) -
          (reluEdgeVec N.widths (γ t) e).ofLp i := funext fun t ↦ by
      rw [reluResidual_eq_affine_sub_relu]; simp [PiLp.sub_apply, PiLp.add_apply, b0]
    rw [heq]; refine (hlin_ac e i).sub ?_
    cases e with
    | ew _ | ey =>
        simpa [reluEdgeVec] using ((LipschitzWith.const (0 : ℝ)).lipschitzOnWith
          (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval
    | ea ℓ =>
        have h : (fun t ↦ (reluEdgeVec N.widths (γ t) (.ea ℓ)).ofLp i) = rReLU ℓ i :=
          funext fun t ↦ by simp [reluEdgeVec, reluVec_apply, rReLU, zCoord]
        rw [h]; exact hr_ac ℓ i
  have hE_eq : reluDiscordEnergy N xIn ∘ γ = fun t ↦
      (1 / 2 : ℝ) * ∑ e : NeuralEdge k, ∑ i : EdgeStalkIdx N.widths e,
        ((reluResidual N xIn (γ t) e).ofLp i) * ((reluResidual N xIn (γ t) e).ofLp i) := by
    ext t; simp only [Function.comp_apply, reluDiscordEnergy_eq_half_norm_sq,
      PiLp.norm_sq_eq_of_L2]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hE_ac : AbsolutelyContinuousOnInterval (reluDiscordEnergy N xIn ∘ γ) 0 T := by
    rw [hE_eq]
    exact (ac_finset_sum fun e _ ↦ ac_finset_sum fun i _ ↦
      (hres_ac e i).mul (hres_ac e i)).const_mul (1 / 2 : ℝ)
  refine ⟨deriv (reluDiscordEnergy N xIn ∘ γ), hE_ac.intervalIntegrable_deriv, fun t ht ↦ ?_, ?_⟩
  · have hsub := (hE_ac.mono (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc_right ht.2)).integral_deriv_eq_sub
    simp only [Function.comp_apply] at hsub; linarith
  · have hae_r : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)), DifferentiableAt ℝ (rReLU ℓ j) t := by
      rw [ae_all_iff]; intro ℓ; rw [ae_all_iff]; intro j
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(hr_ac ℓ j).ae_differentiableAt] with t ht _
      exact ht (by rwa [uIcc_of_le hT.le])
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hae_r]
      with t hγt hrt ξ hξ
    obtain ⟨s, hs, rfl⟩ := (mem_reluFilippovField_iff N xIn).mp hξ
    have hres_deriv : ∀ (e : NeuralEdge k) (i : EdgeStalkIdx N.widths e),
        HasDerivAt (fun u ↦ (reluResidual N xIn (γ u) e).ofLp i)
          ((fullGateCoboundary N s (v t) e).ofLp i) t := by
      intro e i
      have hlin := (((coordCLM e i).comp (fullGateCoboundary N 0)).hasFDerivAt.comp_hasDerivAt
        t hγt).add_const ((b0 e).ofLp i)
      have heq : (fun u ↦ (reluResidual N xIn (γ u) e).ofLp i) = fun u ↦
          (((coordCLM e i).comp (fullGateCoboundary N 0)) (γ u) + (b0 e).ofLp i) -
            (reluEdgeVec N.widths (γ u) e).ofLp i := funext fun u ↦ by
        rw [reluResidual_eq_affine_sub_relu]
        simp only [PiLp.sub_apply, PiLp.add_apply, ContinuousLinearMap.comp_apply, b0, hcoord]
      rw [heq]; cases e with
      | ew ℓ =>
          refine (hlin.sub (by simpa [reluEdgeVec] using hasDerivAt_const t (0 : ℝ))).congr_deriv ?_
          rw [ContinuousLinearMap.comp_apply, hcoord, sub_zero]
          induction ℓ using Fin.cases with
          | zero => simp [fullGateCoboundary_ew_zero]
          | succ j => simp [fullGateCoboundary_ew_succ]
      | ey =>
          refine (hlin.sub (by simpa [reluEdgeVec] using hasDerivAt_const t (0 : ℝ))).congr_deriv ?_
          rw [ContinuousLinearMap.comp_apply, hcoord, sub_zero, fullGateCoboundary_ey,
            fullGateCoboundary_ey]
      | ea ℓ =>
          have hz := (zCoord ℓ i).hasFDerivAt.comp_hasDerivAt t hγt
          have hr_d : HasDerivAt (rReLU ℓ i) (s ℓ i * ((v t) (.ew ℓ.castSucc)).ofLp i) t := by
            have h := (hrt ℓ i).hasDerivAt
            have hs' : s ℓ i ∈ setValuedHeaviside ((zCoord ℓ i ∘ γ) t) := by
              simpa [zCoord] using hs ℓ i
            have hd := deriv_reluScalar_comp_eq_heaviside hz (hrt ℓ i) hs'
            simpa [rReLU, zCoord, hd] using h
          have heq_sub : (fun u ↦ (((coordCLM (.ea ℓ) i).comp
              (fullGateCoboundary N 0)) (γ u) + (b0 (.ea ℓ)).ofLp i) -
              (reluEdgeVec N.widths (γ u) (.ea ℓ)).ofLp i) =
              ((fun x ↦ ((coordCLM (.ea ℓ) i).comp (fullGateCoboundary N 0)) (γ x) +
                (b0 (.ea ℓ)).ofLp i) - rReLU ℓ i) := funext fun u ↦ by
            simp [reluEdgeVec, reluVec_apply, rReLU, zCoord]
          rw [heq_sub]
          refine (hlin.sub hr_d).congr_deriv ?_
          rw [ContinuousLinearMap.comp_apply, hcoord, fullGateCoboundary_ea,
            fullGateCoboundary_ea, PiLp.sub_apply, PiLp.sub_apply, gateLinear_apply,
            gateLinear_apply]
          simp only [Pi.zero_apply, zero_mul, sub_zero]
    have hE_deriv : HasDerivAt (reluDiscordEnergy N xIn ∘ γ)
        (∑ e : NeuralEdge k, ∑ i : EdgeStalkIdx N.widths e,
          (reluResidual N xIn (γ t) e).ofLp i * (fullGateCoboundary N s (v t) e).ofLp i) t := by
      rw [hE_eq]
      have hsum : HasDerivAt (fun u ↦ ∑ e : NeuralEdge k, ∑ i : EdgeStalkIdx N.widths e,
          ((reluResidual N xIn (γ u) e).ofLp i) * ((reluResidual N xIn (γ u) e).ofLp i))
          (∑ e : NeuralEdge k, ∑ i : EdgeStalkIdx N.widths e,
            2 * ((reluResidual N xIn (γ t) e).ofLp i *
              (fullGateCoboundary N s (v t) e).ofLp i)) t :=
        HasDerivAt.fun_sum fun e _ ↦ HasDerivAt.fun_sum fun i _ ↦
          ((hres_deriv e i).mul (hres_deriv e i)).congr_deriv (by ring)
      refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hE_deriv.deriv, ContinuousLinearMap.adjoint_inner_left, OneCochain.inner_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- **Uniform Polyak–Łojasiewicz inequality**:
`2 * minFullSpectralGap N * reluDiscordEnergy N xIn ω ≤ ‖ξ‖ ^ 2`. -/
theorem pl_ineq_reluFilippovField (ω : FreeCoords N.widths) {ξ : FreeCoords N.widths}
    (hξ : ξ ∈ reluFilippovField N xIn ω) :
    2 * minFullSpectralGap N * reluDiscordEnergy N xIn ω ≤ ‖ξ‖ ^ 2 := by
  obtain ⟨s, hs, rfl⟩ := (mem_reluFilippovField_iff N xIn).mp hξ
  have h := minFullSpectralGap_mul_norm_sq_le_adjoint N hs.isGateInIcc (reluResidual N xIn ω)
  rw [reluDiscordEnergy_eq_half_norm_sq]; linarith

/-- **Unique Clarke critical point**: `0 ∈ reluFilippovField N xIn ω` iff
`ω = forwardPassFreeCoords N xIn` (unconditionally). -/
theorem zero_mem_reluFilippovField_iff (ω : FreeCoords N.widths) :
    (0 : FreeCoords N.widths) ∈ reluFilippovField N xIn ω ↔ ω = forwardPassFreeCoords N xIn := by
  constructor
  · intro h0
    obtain ⟨s, _, hs0⟩ := (mem_reluFilippovField_iff N xIn).mp h0
    have hr0 : reluResidual N xIn ω = 0 := by
      refine ext_inner_left ℝ fun η ↦ ?_
      obtain ⟨v, hv⟩ := (fullGateCoboundary_bijective N s).2 η
      rw [← hv, ← ContinuousLinearMap.adjoint_inner_right, ← hs0, inner_zero_right,
        inner_zero_right]
    exact eq_forwardPassFreeCoords_of_coboundary_stateNeuralSheaf_eq_zero N xIn ω hr0
  · rintro rfl
    refine ⟨boolToGatePattern (patternOfFreeCoords (forwardPassFreeCoords N xIn)),
      isCompatibleGate_boolToGatePattern _, ?_⟩
    rw [reluResidual_forwardPassFreeCoords N xIn, map_zero]

end FullFilippovField

/-! ## 3. Theorem 4.1 (`thm:convergence`): Global & Eventual Linear Convergence -/

section Theorem41

/-- Positive final-layer width ensures `FreeCoords widths` is nontrivial. -/
theorem nontrivial_freeCoords_of_pos {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (hpos : 0 < widths (Fin.last (k + 1))) : Nontrivial (FreeCoords widths) := by
  let e0 : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) := WithLp.toLp 2 (fun _ ↦ 1)
  refine ⟨⟨mkFreeCoords (fun _ ↦ 0) (fun _ ↦ 0) e0, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun ω : FreeCoords widths ↦ (ω .ey).ofLp ⟨0, hpos⟩) h
  simp [e0] at h1

/-- `minFullSpectralGap N` lower-bounds the restricted spectral gap of every frozen sheaf `F_σ`. -/
theorem minFullSpectralGap_le_restrictedSpectralGap {k : ℕ} (N : ReLUNetwork k)
    [Nontrivial (FreeCoords N.widths)] (σ : ActPattern N.widths) :
    minFullSpectralGap N ≤
      (neuralSheaf N σ LinearMap.id).restrictedSpectralGap (freeSubspace N.widths) := by
  let F := neuralSheaf N σ LinearMap.id
  let Ω := freeSubspace N.widths
  rw [F.restrictedSpectralGap_def Ω]
  have : Nontrivial Ω := (freeCoordsEquiv N.widths).symm.toEquiv.nontrivial
  have hker_orth : (LinearMap.ker (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω))ᗮ = ⊤ := by
    rw [F.ker_restrictedLaplacianOp_eq_ker_restrictedCoboundary Ω]
    have hbot : LinearMap.ker
        (F.restrictedCoboundary Ω : Ω →ₗ[ℝ] OneCochain (edgeStalk N.widths)) = ⊥ := by
      rw [LinearMap.ker_eq_bot]; intro x₁ x₂ h12
      apply Subtype.ext; rw [← sub_eq_zero]
      exact (Sheaf.subspaceRelativeCohomologyZero_iff F Ω).mp
        (subspaceRelativeCohomologyZero_neuralSheaf N σ) _ (Ω.sub_mem x₁.2 x₂.2) (by
          rw [map_sub, sub_eq_zero]
          simpa [Sheaf.restrictedCoboundary_apply] using h12)
    rw [hbot, Submodule.bot_orthogonal_eq_top]
  have hne : {μ : ℝ | ∃ v ∈ (LinearMap.ker (F.restrictedLaplacianOp Ω : Ω →ₗ[ℝ] Ω))ᗮ,
      ‖v‖ = 1 ∧ ⟪v, F.restrictedLaplacianOp Ω v⟫_ℝ = μ}.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Ω)
    refine ⟨⟪‖v‖⁻¹ • v, F.restrictedLaplacianOp Ω (‖v‖⁻¹ • v)⟫_ℝ, ‖v‖⁻¹ • v, by
        rw [hker_orth]; trivial, ?_, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine le_csInf hne ?_
  rintro r ⟨v, _, hv1, rfl⟩
  let ω : FreeCoords N.widths := (freeCoordsEquiv N.widths).symm v
  have hω_norm : ‖ω‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hv1]
  have hv_eq : (v : ZeroCochain (vertexStalk N.widths)) = freeInclude N.widths ω := by
    have hv' : (freeCoordsEquiv N.widths) ω = v := (freeCoordsEquiv N.widths).apply_symm_apply v
    rw [← hv', coe_freeCoordsEquiv]
  rw [F.inner_restrictedLaplacianOp_self Ω v, Sheaf.discord_def, hv_eq]
  change minFullSpectralGap N ≤ ‖(neuralSheaf N σ LinearMap.id).coboundary
    (freeInclude N.widths ω)‖ ^ 2
  rw [← gateNeuralSheaf_boolToGatePattern N LinearMap.id σ, ← fullGateCoboundary_apply]
  simpa [hω_norm] using minFullSpectralGap_mul_norm_sq_le_coboundary N
    (isGateInIcc_boolToGatePattern σ) ω

variable {k : ℕ} (N : ReLUNetwork k) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))

/-- **Global existence**: for every `ω₀` and `α > 0`, there exists a global Filippov solution. -/
theorem exists_relu_dynamics_sol {α : ℝ} (hα : 0 < α) (ω₀ : FreeCoords N.widths) :
    ∃ γ : ℝ → FreeCoords N.widths,
      γ 0 = ω₀ ∧ ODE.IsDiffInclusionSol (fun ω ↦ α • reluFilippovField N xIn ω) γ := by
  obtain ⟨γ, h0, hsol, _⟩ := ODE.exists_isDiffInclusionSol_of_isMarchaudMap_of_isCompact_sublevel
    (isMarchaudMap_reluFilippovField N xIn) (isConservativeField_reluDiscordEnergy N xIn) hα ω₀
    (isCompact_sublevel_reluDiscordEnergy N xIn (reluDiscordEnergy N xIn ω₀))
  exact ⟨γ, h0, hsol⟩

/-- **Global exponential energy decay**: along every Filippov solution `γ`,
`E(γ t) ≤ exp(-(2 * α * λ_min) * t) * E(γ 0)` for all `t ≥ 0`. -/
theorem reluDiscordEnergy_decay_of_sol {α : ℝ} (hα : 0 < α) {γ : ℝ → FreeCoords N.widths}
    (hγ : ODE.IsDiffInclusionSol (fun ω ↦ α • reluFilippovField N xIn ω) γ)
    {t : ℝ} (ht : 0 ≤ t) :
    reluDiscordEnergy N xIn (γ t) ≤
      Real.exp (-(2 * α * minFullSpectralGap N) * t) * reluDiscordEnergy N xIn (γ 0) := by
  have hdec := ODE.le_exp_mul_of_isConservativeField_pl
    (xStar := forwardPassFreeCoords N xIn) (isMarchaudMap_reluFilippovField N xIn).isLocallyBounded
    (isConservativeField_reluDiscordEnergy N xIn) hα
    (fun ω ξ hξ ↦ by
      rw [reluDiscordEnergy_forwardPassFreeCoords, sub_zero]
      exact pl_ineq_reluFilippovField N xIn ω hξ) hγ t ht
  simpa [reluDiscordEnergy_forwardPassFreeCoords, neg_mul, mul_assoc] using hdec

/-- **Global convergence**: every Filippov solution `γ` converges to `forwardPassFreeCoords N xIn`.
-/
theorem tendsto_forwardPassFreeCoords_of_sol {α : ℝ} (hα : 0 < α) {γ : ℝ → FreeCoords N.widths}
    (hγ : ODE.IsDiffInclusionSol (fun ω ↦ α • reluFilippovField N xIn ω) γ) :
    Tendsto γ atTop (𝓝 (forwardPassFreeCoords N xIn)) :=
  ODE.tendsto_of_isConservativeField_unique_zero
    (isMarchaudMap_reluFilippovField N xIn) (continuous_reluDiscordEnergy N xIn)
    (isConservativeField_reluDiscordEnergy N xIn) hα hγ
    (isCompact_sublevel_reluDiscordEnergy N xIn (reluDiscordEnergy N xIn (γ 0)))
    (fun t ht ↦ ODE.le_init_of_isConservativeField
      (isMarchaudMap_reluFilippovField N xIn).isLocallyBounded
      (isConservativeField_reluDiscordEnergy N xIn) hα hγ t ht)
    (fun ω _ h0 ↦ (zero_mem_reluFilippovField_iff N xIn ω).mp h0)

private def openActRegion {widths : Fin (k + 2) → ℕ} (σ : ActPattern widths) :
    Set (FreeCoords widths) :=
  {ω | ∀ (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)),
    if σ ℓ j then 0 < (ω (.ew ℓ.castSucc)).ofLp j else (ω (.ew ℓ.castSucc)).ofLp j < 0}

private lemma isOpen_openActRegion {widths : Fin (k + 2) → ℕ} (σ : ActPattern widths) :
    IsOpen (openActRegion σ) := by
  have heq : openActRegion σ =
      ⋂ (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)),
        (fun ω : FreeCoords widths ↦ (freeZCLM widths ℓ.castSucc ω).ofLp j) ⁻¹'
          (if σ ℓ j then Set.Ioi (0 : ℝ) else Set.Iio (0 : ℝ)) := by
    ext ω; simp only [openActRegion, Set.mem_iInter, Set.mem_preimage, freeZCLM_apply]
    exact forall₂_congr fun ℓ j ↦ by cases σ ℓ j <;> simp
  rw [heq]; refine isOpen_iInter_of_finite fun ℓ ↦ isOpen_iInter_of_finite fun j ↦ ?_
  have hcont : Continuous fun ω : FreeCoords widths ↦ (freeZCLM widths ℓ.castSucc ω).ofLp j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (freeZCLM widths ℓ.castSucc).continuous
  cases σ ℓ j
  · exact isOpen_Iio.preimage hcont
  · exact isOpen_Ioi.preimage hcont

private lemma patternOfFreeCoords_of_mem_openActRegion {widths : Fin (k + 2) → ℕ}
    {σ : ActPattern widths} {ω : FreeCoords widths} (hω : ω ∈ openActRegion σ) :
    patternOfFreeCoords ω = σ := by
  ext ℓ j; have h := hω ℓ j
  cases hσ : σ ℓ j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h
  · exact patternOfFreeCoords_of_neg h
  · exact patternOfFreeCoords_of_pos h

private lemma isCompatibleGate_eq_of_mem_openActRegion {widths : Fin (k + 2) → ℕ}
    {σ : ActPattern widths} {ω : FreeCoords widths} (hω : ω ∈ openActRegion σ)
    {s : GatePattern widths} (hs : IsCompatibleGate ω s) : s = boolToGatePattern σ := by
  ext ℓ j; have h := hω ℓ j; have hmem := hs ℓ j
  cases hσ : σ ℓ j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h
  · rw [setValuedHeaviside_of_neg h, Set.mem_singleton_iff] at hmem
    simp [boolToGatePattern_apply, hσ, hmem]
  · rw [setValuedHeaviside_of_pos h, Set.mem_singleton_iff] at hmem
    simp [boolToGatePattern_apply, hσ, hmem]

private lemma subspaceHarmonicShift_forwardPass :
    let ωStar := forwardPassFreeCoords N xIn
    let FStar := neuralSheaf N (patternOfFreeCoords ωStar) LinearMap.id
    FStar.subspaceHarmonicShift (freeSubspace N.widths) (boundaryCochain N.widths xIn) =
      freeCoordsEquiv N.widths ωStar := by
  intro ωStar FStar
  have hmem : xIn ∈ N.closedActivationRegion (patternOfFreeCoords ωStar) := by
    rw [ReLUNetwork.mem_closedActivationRegion_iff]; intro ℓ j
    rcases lt_trichotomy ((ωStar (.ew ℓ.castSucc)).ofLp j) 0 with hlt | heq | hgt
    · rw [patternOfFreeCoords_of_neg hlt]; simpa [ωStar] using hlt.le
    · have h0 : (N.layerPreAct xIn ℓ.castSucc).ofLp j = 0 := by simpa [ωStar] using heq
      cases patternOfFreeCoords ωStar ℓ j <;> simp [h0]
    · rw [patternOfFreeCoords_of_pos hgt]; simpa [ωStar] using hgt.le
  have h1 := N.subspaceHarmonicExtension_neuralSheaf_eq (patternOfFreeCoords ωStar) xIn
  rw [(N.frozenForwardFreeCoords_eq_forwardPassFreeCoords_iff _ xIn).mpr hmem,
    Sheaf.subspaceHarmonicExtension_def, embedState_eq_add] at h1
  apply Subtype.ext
  have h2 := congrArg (fun z : ZeroCochain (vertexStalk N.widths) ↦
    z - boundaryCochain N.widths xIn) h1
  simpa [coe_freeCoordsEquiv] using h2

/-- **Eventual linear regime**: when `ω* = forwardPassFreeCoords N xIn` lies in the interior of
its activation region `σ*`, every Filippov solution `γ` enters that open region in finite time `T`,
agrees with `restrictedFlow` for `t ≥ T`, and decays exponentially at rate `α * λ_*`. -/
theorem eventual_linear_regime_of_sol {α : ℝ} (hα : 0 < α)
    (hInt : ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
      (N.layerPreAct xIn ℓ.castSucc).ofLp j ≠ 0)
    {γ : ℝ → FreeCoords N.widths}
    (hγ : ODE.IsDiffInclusionSol (fun ω ↦ α • reluFilippovField N xIn ω) γ) :
    let ωStar := forwardPassFreeCoords N xIn
    let σStar := patternOfFreeCoords ωStar
    let FStar := neuralSheaf N σStar LinearMap.id
    ∃ T ≥ (0 : ℝ),
      (∀ t ≥ T, patternOfFreeCoords (γ t) = σStar) ∧
      (∀ t ≥ T, freeCoordsEquiv N.widths (γ t) =
        FStar.restrictedFlow (freeSubspace N.widths) α (t - T)
          (boundaryCochain N.widths xIn) (freeCoordsEquiv N.widths (γ T))) ∧
      (∀ t ≥ T, ‖γ t - ωStar‖ ≤
        Real.exp (-(α * FStar.restrictedSpectralGap (freeSubspace N.widths)) * (t - T)) *
          ‖γ T - ωStar‖) := by
  intro ωStar σStar FStar
  have hωStar_mem : ωStar ∈ openActRegion σStar := fun ℓ j ↦ by
    rcases lt_or_gt_of_ne (hInt ℓ j) with hlt | hgt
    · have hσ : σStar ℓ j = false := patternOfFreeCoords_of_neg (by simpa [ωStar] using hlt)
      simpa [hσ, ωStar] using hlt
    · have hσ : σStar ℓ j = true := patternOfFreeCoords_of_pos (by simpa [ωStar] using hgt)
      simpa [hσ, ωStar] using hgt
  have hev := (tendsto_forwardPassFreeCoords_of_sol N xIn hα hγ).eventually
    ((isOpen_openActRegion σStar).mem_nhds hωStar_mem)
  rw [Filter.eventually_atTop] at hev; obtain ⟨T₀, hT₀⟩ := hev
  let T : ℝ := max 0 T₀
  have hT : T ≥ 0 := le_max_left 0 T₀
  have hstay : ∀ t ≥ T, γ t ∈ openActRegion σStar := fun t ht ↦ hT₀ t ((le_max_right 0 T₀).trans ht)
  let g : FreeCoords N.widths → FreeCoords N.widths := fun ω ↦
    -(α • (fullGateCoboundary N (boolToGatePattern σStar)).adjoint (reluResidual N xIn ω))
  have hg_cont : Continuous g := Continuous.neg (Continuous.smul (f := fun _ ↦ α)
    (g := fun ω ↦ (fullGateCoboundary N (boolToGatePattern σStar)).adjoint (reluResidual N xIn ω))
    continuous_const
    ((fullGateCoboundary N (boolToGatePattern σStar)).adjoint.continuous.comp
      (continuous_reluResidual N xIn)))
  have hg_eq : ∀ ω ∈ openActRegion σStar,
      freeCoordsEquiv N.widths (g ω) =
        -(α • (freeSubspace N.widths).orthogonalProjectionOnto
          (FStar.laplacian (boundaryCochain N.widths xIn +
            (freeCoordsEquiv N.widths ω : ZeroCochain (vertexStalk N.widths))))) := fun ω hω ↦ by
    have hres : reluResidual N xIn ω =
        (gateNeuralSheaf N (boolToGatePattern σStar) LinearMap.id).coboundary
          (embedState N.widths xIn ω) := by
      rw [reluResidual_def, stateNeuralSheaf_def, patternOfCochain_embedState,
        patternOfFreeCoords_of_mem_openActRegion hω, gateNeuralSheaf_boolToGatePattern]
    have hg1 : g ω = -(α • extractFreeCoords N.widths
        (FStar.laplacian (embedState N.widths xIn ω))) := by
      dsimp only [g]; rw [hres, fullGateCoboundary_adjoint_coboundary,
        gateNeuralSheaf_boolToGatePattern]
    rw [hg1, map_neg, map_smul, freeCoordsEquiv_extractFreeCoords, embedState_eq_add,
      coe_freeCoordsEquiv]
  let η : ℝ → FreeCoords N.widths := fun s ↦ γ (s + T)
  have hη_sol : ODE.IsDiffInclusionSol (fun ω ↦ α • reluFilippovField N xIn ω) η := hγ.shift hT
  have hη_cont : ContinuousOn η (Set.Ici 0) := (ODE.isDiffInclusionSol_iff.mp hη_sol).1
  have hη_deriv : ∀ s ≥ (0 : ℝ), HasDerivWithinAt η (g (η s)) (Set.Ici s) s := by
    intro s hs; let R := s + 1
    obtain ⟨v, _, hv_rep, hv_mem⟩ := (ODE.isDiffInclusionSol_iff.mp hη_sol).2 R (by linarith)
    have hv_eq : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 R)), v u = g (η u) := by
      filter_upwards [hv_mem, ae_restrict_mem measurableSet_Icc] with u hu hu_mem
      obtain ⟨ξ, hξ, hneg⟩ := hu
      obtain ⟨s', hs', rfl⟩ := (mem_reluFilippovField_iff N xIn).mp hξ
      rw [isCompatibleGate_eq_of_mem_openActRegion (hstay (u + T) (by linarith [hu_mem.1])) hs']
        at hneg
      dsimp only at hneg
      calc v u = -(-v u) := (neg_neg (v u)).symm
        _ = g (η u) := congrArg Neg.neg hneg.symm
    have hrep_g : ∀ t ∈ Set.Icc 0 R, η t = η 0 + ∫ u in (0 : ℝ)..t, g (η u) := fun t ht ↦ by
      rw [hv_rep t ht]; congr 1
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [Set.uIoc_of_le ht.1]
      exact ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)) hv_eq
    have h_ftc : HasDerivWithinAt (fun t ↦ η 0 + ∫ u in (0 : ℝ)..t, g (η u))
        (g (η s)) (Set.Ici s) s := by
      have hcont_big : ContinuousOn (fun u ↦ g (η u)) (Set.Ici 0) :=
        hg_cont.comp_continuousOn hη_cont
      have hint_s : IntervalIntegrable (fun u ↦ g (η u)) volume 0 s :=
        (hcont_big.mono fun x hx ↦ by
          rw [Set.uIcc_of_le hs] at hx; exact hx.1).intervalIntegrable
      have hstr : StronglyMeasurableAtFilter (fun u ↦ g (η u)) (𝓝[>] s) volume :=
        ((hcont_big.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici s).filter_mono
          (nhdsWithin_mono s fun _ hx ↦ le_trans hs hx.le))
      have hcw : ContinuousWithinAt (fun u ↦ g (η u)) (Set.Ioi s) s :=
        (hcont_big.continuousWithinAt hs).mono fun _ hx ↦ le_trans hs hx.le
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint_s hstr hcw).const_add (η 0)
    exact h_ftc.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ico_mem_nhdsGE (by linarith : s < R))
        fun u hu ↦ hrep_g u ⟨by linarith [hu.1], hu.2.le⟩) (hrep_g s ⟨hs, by linarith⟩)
  let ψ : ℝ → freeSubspace N.widths := fun s ↦ freeCoordsEquiv N.widths (η s)
  have hψ_flow : ∀ s ≥ (0 : ℝ), ψ s = FStar.restrictedFlow (freeSubspace N.widths) α s
      (boundaryCochain N.widths xIn) (ψ 0) := fun s hs ↦
    FStar.eq_restrictedFlow_of_hasDerivWithinAt (freeSubspace N.widths)
      (boundaryCochain N.widths xIn)
      ((freeCoordsEquiv N.widths).continuous.comp_continuousOn hη_cont)
      (fun u hu ↦ by
        have hu0 : (0 : ℝ) ≤ u := Set.mem_Ici.mp hu
        have h1 : HasDerivWithinAt ψ (freeCoordsEquiv N.widths (g (η u))) (Set.Ici u) u :=
          (freeCoordsEquiv N.widths).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt u
            (hη_deriv u hu0)
        exact h1.congr_deriv (hg_eq (η u) (hstay (u + T) (by linarith)))) hs
  have hflow_T : ∀ t ≥ T, freeCoordsEquiv N.widths (γ t) =
      FStar.restrictedFlow (freeSubspace N.widths) α (t - T)
        (boundaryCochain N.widths xIn) (freeCoordsEquiv N.widths (γ T)) := fun t ht ↦ by
    simpa [ψ, η, sub_add_cancel] using hψ_flow (t - T) (sub_nonneg.mpr ht)
  refine ⟨T, hT, fun t ht ↦ patternOfFreeCoords_of_mem_openActRegion (hstay t ht), hflow_T, ?_⟩
  intro t ht
  have hsub := FStar.norm_restrictedFlow_sub_le (freeSubspace N.widths)
    (subspaceRelativeCohomologyZero_neuralSheaf N σStar) hα.le (sub_nonneg.mpr ht)
    (boundaryCochain N.widths xIn) (freeCoordsEquiv N.widths (γ T))
  rw [← hflow_T t ht, subspaceHarmonicShift_forwardPass N xIn, ← map_sub, ← map_sub,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at hsub
  simpa [neg_mul] using hsub

/-- **Theorem 4.1 (`thm:convergence`)**: global existence, exponential energy decay, asymptotic
convergence, eventual linear regime agreeing with `restrictedFlow`, and global exponential state
convergence of the state-dependent ReLU sheaf diffusion dynamics (`eq:neural-restricted`). -/
theorem relu_dynamics_convergence {α : ℝ} (hα : 0 < α) [Nontrivial (FreeCoords N.widths)]
    (hInt : ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
      (N.layerPreAct xIn ℓ.castSucc).ofLp j ≠ 0) :
    let ωStar := forwardPassFreeCoords N xIn
    let σStar := patternOfFreeCoords ωStar
    let FStar := neuralSheaf N σStar LinearMap.id
    (∀ ω₀ : FreeCoords N.widths, ∃ γ : ℝ → FreeCoords N.widths,
      γ 0 = ω₀ ∧ ODE.IsDiffInclusionSol (fun ω ↦ α • reluFilippovField N xIn ω) γ) ∧
    (∀ γ : ℝ → FreeCoords N.widths,
      ODE.IsDiffInclusionSol (fun ω ↦ α • reluFilippovField N xIn ω) γ →
        (∀ t ≥ (0 : ℝ), reluDiscordEnergy N xIn (γ t) ≤
          Real.exp (-(2 * α * minFullSpectralGap N) * t) * reluDiscordEnergy N xIn (γ 0)) ∧
        Tendsto γ atTop (𝓝 ωStar) ∧
        (∃ T ≥ (0 : ℝ),
          (∀ t ≥ T, patternOfFreeCoords (γ t) = σStar) ∧
          (∀ t ≥ T, freeCoordsEquiv N.widths (γ t) =
            FStar.restrictedFlow (freeSubspace N.widths) α (t - T)
              (boundaryCochain N.widths xIn) (freeCoordsEquiv N.widths (γ T))) ∧
          (∀ t ≥ T, ‖γ t - ωStar‖ ≤
            Real.exp (-(α * FStar.restrictedSpectralGap (freeSubspace N.widths)) * (t - T)) *
              ‖γ T - ωStar‖)) ∧
        (∃ C ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
          ‖γ t - ωStar‖ ≤ C * Real.exp (-(α * minFullSpectralGap N) * t))) := by
  intro ωStar σStar FStar
  refine ⟨fun ω₀ ↦ exists_relu_dynamics_sol N xIn hα ω₀, fun γ hγ ↦ ?_⟩
  obtain ⟨T, hT, hpat, hflow, hrate⟩ := eventual_linear_regime_of_sol N xIn hα hInt hγ
  refine ⟨fun t ht ↦ reluDiscordEnergy_decay_of_sol N xIn hα hγ ht,
    tendsto_forwardPassFreeCoords_of_sol N xIn hα hγ, ⟨T, hT, hpat, hflow, hrate⟩, ?_⟩
  have hgap_le := minFullSpectralGap_le_restrictedSpectralGap N σStar
  have hcont_norm : ContinuousOn (fun t ↦ ‖γ t - ωStar‖) (Set.Icc 0 T) :=
    ((ODE.isDiffInclusionSol_iff.mp hγ).1.mono fun _ (ht : _ ∈ Set.Icc 0 T) ↦ ht.1).sub
      continuousOn_const |>.norm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_norm
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  refine ⟨M * Real.exp (α * minFullSpectralGap N * T), by positivity, fun t ht ↦ ?_⟩
  by_cases htT : t ≤ T
  · have hnorm_le : ‖γ t - ωStar‖ ≤ M := by
      have h1 := hM₀ t ⟨ht, htT⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_right 0 M₀)
    have hexp : 1 ≤ Real.exp (α * minFullSpectralGap N * T) *
        Real.exp (-(α * minFullSpectralGap N) * t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [mul_nonneg hα.le (minFullSpectralGap_nonneg N)])
    calc ‖γ t - ωStar‖ ≤ M * 1 := by linarith
      _ ≤ M * (Real.exp (α * minFullSpectralGap N * T) *
          Real.exp (-(α * minFullSpectralGap N) * t)) := mul_le_mul_of_nonneg_left hexp hM_nn
      _ = M * Real.exp (α * minFullSpectralGap N * T) *
          Real.exp (-(α * minFullSpectralGap N) * t) := by ring
  · push Not at htT
    have hT_le : ‖γ T - ωStar‖ ≤ M := by
      have h1 := hM₀ T ⟨hT, le_rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_right 0 M₀)
    have hexp_le :
        Real.exp (-(α * FStar.restrictedSpectralGap (freeSubspace N.widths)) * (t - T)) ≤
          Real.exp (-(α * minFullSpectralGap N) * (t - T)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hgap_le hα.le, sub_pos.mpr htT])
    calc ‖γ t - ωStar‖
        ≤ Real.exp (-(α * FStar.restrictedSpectralGap (freeSubspace N.widths)) * (t - T)) *
            ‖γ T - ωStar‖ := hrate t htT.le
      _ ≤ Real.exp (-(α * minFullSpectralGap N) * (t - T)) * M :=
          mul_le_mul hexp_le hT_le (norm_nonneg _) (Real.exp_pos _).le
      _ = M * Real.exp (α * minFullSpectralGap N * T) *
          Real.exp (-(α * minFullSpectralGap N) * t) := by
          rw [mul_comm _ M, mul_assoc M, ← Real.exp_add]; congr 2; ring

end Theorem41

/-! ## 4. Reduced System on `ReducedFreeCoords N.widths` -/

section ReducedSystem

/-- Canonical isometric-embedding linear map from `ReducedFreeCoords widths` to `FreeCoords widths`
setting `yHat := z^{(k+1)}`. -/
noncomputable def embedReducedCLM {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    ReducedFreeCoords widths →L[ℝ] FreeCoords widths :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ω ↦ joinFreeCoords ω
        (castEuclid (congrArg widths (Fin.succ_last k)) (ω (.rw (Fin.last k))))
      map_add' := fun u v ↦ by
        ext e : 1; cases e with
        | ew _ => simp [PiLp.add_apply] | ea _ => simp [PiLp.add_apply]
        | ey => ext i; simp [PiLp.add_apply]
      map_smul' := fun c v ↦ by
        ext e : 1; cases e with
        | ew _ => simp [PiLp.smul_apply] | ea _ => simp [PiLp.smul_apply]
        | ey => ext i; simp [PiLp.smul_apply] }

@[simp] theorem embedReducedCLM_ew {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ω : ReducedFreeCoords widths) (ℓ : Fin (k + 1)) :
    embedReducedCLM widths ω (.ew ℓ) = ω (.rw ℓ) := by simp [embedReducedCLM]
@[simp] theorem embedReducedCLM_ea {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ω : ReducedFreeCoords widths) (ℓ : Fin k) :
    embedReducedCLM widths ω (.ea ℓ) = ω (.ra ℓ) := by simp [embedReducedCLM]
@[simp] theorem embedReducedCLM_ey {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ω : ReducedFreeCoords widths) :
    embedReducedCLM widths ω .ey =
      castEuclid (congrArg widths (Fin.succ_last k)) (ω (.rw (Fin.last k))) := by
  simp [embedReducedCLM]

@[simp] theorem reducedPartCLM_embedReducedCLM {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ω : ReducedFreeCoords widths) : reducedPartCLM widths (embedReducedCLM widths ω) = ω := by
  ext e : 1; cases e <;> simp [reducedPartCLM_rw, reducedPartCLM_ra]

private lemma embedReducedCLM_reducedPart_forwardPass {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    embedReducedCLM N.widths (reducedPartCLM N.widths (forwardPassFreeCoords N xIn)) =
      forwardPassFreeCoords N xIn := by
  ext e : 1; cases e with
  | ew ℓ => rw [embedReducedCLM_ew, reducedPartCLM_rw]
  | ea ℓ => rw [embedReducedCLM_ea, reducedPartCLM_ra]
  | ey =>
      rw [embedReducedCLM_ey, reducedPartCLM_rw, forwardPassFreeCoords_ew,
        forwardPassFreeCoords_ey, ReLUNetwork.forwardPreOut_eq]; ext i; simp

variable {k : ℕ} (N : ReLUNetwork k) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))

/-- State-dependent ReLU residual on `ReducedFreeCoords N.widths` (with `.ey` eliminated). -/
noncomputable def reducedReluResidual (ω : ReducedFreeCoords N.widths) :
    ReducedFreeCoords N.widths :=
  reducedPartCLM N.widths ((stateNeuralSheaf N (reducedEmbedState N.widths xIn 0 ω) 0).coboundary
    (reducedEmbedState N.widths xIn 0 ω))

theorem reducedReluResidual_def (ω : ReducedFreeCoords N.widths) :
    reducedReluResidual N xIn ω = reducedPartCLM N.widths
      ((stateNeuralSheaf N (reducedEmbedState N.widths xIn 0 ω) 0).coboundary
        (reducedEmbedState N.widths xIn 0 ω)) := by rfl

private lemma coboundary_reduced_eq_reluResidual (ω : ReducedFreeCoords N.widths) :
    (stateNeuralSheaf N (reducedEmbedState N.widths xIn 0 ω) 0).coboundary
        (reducedEmbedState N.widths xIn 0 ω) =
      reluResidual N xIn (embedReducedCLM N.widths ω) := by
  ext e : 1; cases e with
  | ew ℓ =>
      refine Fin.cases (by rw [stateNeuralSheaf_def, reducedEmbedState_eq_embedState,
        coboundary_neuralSheaf_embedState_ew_zero, reluResidual_ew_zero, embedReducedCLM_ew,
        joinFreeCoords_ew]) (fun j ↦ by rw [stateNeuralSheaf_def,
          reducedEmbedState_eq_embedState, coboundary_neuralSheaf_embedState_ew_succ,
          reluResidual_ew_succ, embedReducedCLM_ew, embedReducedCLM_ea, joinFreeCoords_ew,
          joinFreeCoords_ea]) ℓ
  | ea ℓ =>
      rw [reducedEmbedState_eq_embedState, coboundary_stateNeuralSheaf_embedState_ea,
        reluResidual_ea, embedReducedCLM_ea, embedReducedCLM_ew, joinFreeCoords_ea,
        joinFreeCoords_ew]
  | ey =>
      rw [stateNeuralSheaf_def, reducedEmbedState_eq_embedState,
        coboundary_neuralSheaf_embedState_ey, reluResidual_ey, embedReducedCLM_ey,
        embedReducedCLM_ew, joinFreeCoords_ey, joinFreeCoords_ew, LinearMap.zero_apply, sub_zero]
      exact (sub_self _).symm

/-- Total reduced ReLU discord Lyapunov potential `(1 / 2) * discord_{F_0(ω)}(u_0 ⊕ ω)`. -/
noncomputable def reducedReluDiscordEnergy (ω : ReducedFreeCoords N.widths) : ℝ :=
  (1 / 2 : ℝ) * (stateNeuralSheaf N (reducedEmbedState N.widths xIn 0 ω) 0).discord
    (reducedEmbedState N.widths xIn 0 ω)

theorem reducedReluDiscordEnergy_def (ω : ReducedFreeCoords N.widths) :
    reducedReluDiscordEnergy N xIn ω = (1 / 2 : ℝ) *
      (stateNeuralSheaf N (reducedEmbedState N.widths xIn 0 ω) 0).discord
        (reducedEmbedState N.widths xIn 0 ω) := by rfl

theorem reducedReluDiscordEnergy_eq_full (ω : ReducedFreeCoords N.widths) :
    reducedReluDiscordEnergy N xIn ω = reluDiscordEnergy N xIn (embedReducedCLM N.widths ω) := by
  rw [reducedReluDiscordEnergy_def, Sheaf.discord_def, coboundary_reduced_eq_reluResidual,
    reluDiscordEnergy_eq_half_norm_sq]

theorem reducedReluDiscordEnergy_eq_half_norm_sq (ω : ReducedFreeCoords N.widths) :
    reducedReluDiscordEnergy N xIn ω = (1 / 2 : ℝ) * ‖reducedReluResidual N xIn ω‖ ^ 2 := by
  rw [reducedReluDiscordEnergy_eq_full, reluDiscordEnergy_eq_half_norm_sq, norm_sq_freeCoords_eq,
    reducedReluResidual_def, coboundary_reduced_eq_reluResidual, reluResidual_ey,
    embedReducedCLM_ey, embedReducedCLM_ew, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]

/-- Exact quadratic-form identity (`eq:lyapunov`) on `ReducedFreeCoords N.widths`. -/
theorem reducedReluDiscordEnergy_eq_quadratic (σ : ActPattern N.widths)
    {ω : ReducedFreeCoords N.widths} (hσ : patternOfReduced ω = σ) :
    let F := neuralSheaf N σ 0
    let δΩ := redGateCoboundary N (boolToGatePattern σ)
    let u := reducedBoundaryCochain N.widths xIn 0
    let b := reducedPartCLM N.widths (F.coboundary u)
    reducedReluDiscordEnergy N xIn ω =
      (1 / 2 : ℝ) * ⟪ω, δΩ.adjoint (δΩ ω)⟫_ℝ + ⟪ω, δΩ.adjoint b⟫_ℝ + (1 / 2 : ℝ) * F.discord u := by
  intro F δΩ u b
  have hF : stateNeuralSheaf N (reducedEmbedState N.widths xIn 0 ω) 0 = F := by
    rw [stateNeuralSheaf_def, patternOfCochain_reducedEmbedState, hσ]
  have hres : reducedReluResidual N xIn ω = δΩ ω + b := by
    rw [reducedReluResidual_def, hF, reducedEmbedState_eq_add, map_add, map_add, add_comm]
    congr 1; dsimp only [δΩ]
    rw [redGateCoboundary_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, gateNeuralSheaf_boolToGatePattern]
  have hb_norm : ‖b‖ ^ 2 = F.discord u := by
    have hey : (F.coboundary u) .ey = 0 := by
      rw [coboundary_neuralSheaf_ey, reducedBoundaryCochain_vy, LinearMap.zero_apply, sub_zero]
    rw [Sheaf.discord_def, norm_sq_freeCoords_eq, hey, norm_zero, zero_pow two_ne_zero, add_zero]
  have h1 : ⟪δΩ ω, δΩ ω⟫_ℝ = ⟪ω, δΩ.adjoint (δΩ ω)⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right δΩ ω (δΩ ω)).symm
  have h2 : ⟪δΩ ω, b⟫_ℝ = ⟪ω, δΩ.adjoint b⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right δΩ ω b).symm
  have hnorm : ‖δΩ ω + b‖ ^ 2 =
      ⟪ω, δΩ.adjoint (δΩ ω)⟫_ℝ + 2 * ⟪ω, δΩ.adjoint b⟫_ℝ + F.discord u := by
    rw [norm_add_sq_real, hb_norm, h2, ← real_inner_self_eq_norm_sq, h1]
  rw [reducedReluDiscordEnergy_eq_half_norm_sq, hres, hnorm]; ring

@[simp] theorem reducedReluDiscordEnergy_eq_zero_iff (ω : ReducedFreeCoords N.widths) :
    reducedReluDiscordEnergy N xIn ω = 0 ↔
      ω = reducedPartCLM N.widths (forwardPassFreeCoords N xIn) := by
  rw [reducedReluDiscordEnergy_eq_full, reluDiscordEnergy_eq_zero_iff]
  constructor
  · intro h; simpa [reducedPartCLM_embedReducedCLM] using congrArg (reducedPartCLM N.widths) h
  · rintro rfl; rw [embedReducedCLM_reducedPart_forwardPass]

/-- Gate compatibility predicate on `ReducedFreeCoords widths`. -/
def IsCompatibleReducedGate {widths : Fin (k + 2) → ℕ}
    (ω : ReducedFreeCoords widths) (s : GatePattern widths) : Prop :=
  ∀ (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)),
    s ℓ j ∈ setValuedHeaviside ((ω (.rw ℓ.castSucc)).ofLp j)

/-- Filippov/Clarke conservative gradient field of `reducedReluDiscordEnergy N xIn`. -/
noncomputable def reducedReluFilippovField (ω : ReducedFreeCoords N.widths) :
    Set (ReducedFreeCoords N.widths) :=
  {ξ | ∃ s : GatePattern N.widths, IsCompatibleReducedGate ω s ∧
    ξ = (redGateCoboundary N s).adjoint (reducedReluResidual N xIn ω)}

@[simp] theorem mem_reducedReluFilippovField_iff {ω ξ : ReducedFreeCoords N.widths} :
    ξ ∈ reducedReluFilippovField N xIn ω ↔ ∃ s : GatePattern N.widths,
      IsCompatibleReducedGate ω s ∧
        ξ = (redGateCoboundary N s).adjoint (reducedReluResidual N xIn ω) := by rfl

private lemma reducedReluFilippovField_eq_image (ω : ReducedFreeCoords N.widths) :
    reducedReluFilippovField N xIn ω =
      (embedReducedCLM N.widths).adjoint '' reluFilippovField N xIn (embedReducedCLM N.widths ω)
        := by
  have hadj : ∀ s : GatePattern N.widths, (redGateCoboundary N s).adjoint
      (reducedReluResidual N xIn ω) = (embedReducedCLM N.widths).adjoint
        ((fullGateCoboundary N s).adjoint (reluResidual N xIn (embedReducedCLM N.widths ω))) := by
    intro s; refine ext_inner_left ℝ fun η ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, OneCochain.inner_eq_sum,
      sum_reducedEdge_conv, sum_neuralEdge_conv, reluResidual_ey, embedReducedCLM_ey,
      embedReducedCLM_ew, sub_self, inner_zero_right, add_zero]
    have hrew : ∀ ℓ : Fin (k + 1),
        inner ℝ (redGateCoboundary N s η (.rw ℓ)) (reducedReluResidual N xIn ω (.rw ℓ)) =
          inner ℝ (fullGateCoboundary N s (embedReducedCLM N.widths η) (.ew ℓ))
            (reluResidual N xIn (embedReducedCLM N.widths ω) (.ew ℓ)) := fun ℓ ↦ by
      rw [reducedReluResidual_def, coboundary_reduced_eq_reluResidual, reducedPartCLM_rw]
      refine Fin.cases (by rw [redGateCoboundary_rw_zero, fullGateCoboundary_ew_zero,
        embedReducedCLM_ew]) (fun j ↦ by rw [redGateCoboundary_rw_succ, fullGateCoboundary_ew_succ,
          embedReducedCLM_ew, embedReducedCLM_ea]) ℓ
    have hrea : ∀ ℓ : Fin k,
        inner ℝ (redGateCoboundary N s η (.ra ℓ)) (reducedReluResidual N xIn ω (.ra ℓ)) =
          inner ℝ (fullGateCoboundary N s (embedReducedCLM N.widths η) (.ea ℓ))
            (reluResidual N xIn (embedReducedCLM N.widths ω) (.ea ℓ)) := fun ℓ ↦ by
      rw [reducedReluResidual_def, coboundary_reduced_eq_reluResidual, reducedPartCLM_ra,
        redGateCoboundary_ra, fullGateCoboundary_ea, embedReducedCLM_ea, embedReducedCLM_ew]
    simp_rw [hrew, hrea]
  have hcomp : ∀ s : GatePattern N.widths,
      IsCompatibleReducedGate ω s ↔ IsCompatibleGate (embedReducedCLM N.widths ω) s := fun s ↦
    forall₂_congr fun _ _ ↦ by rw [embedReducedCLM_ew]
  ext ξ; simp only [mem_reducedReluFilippovField_iff, Set.mem_image, mem_reluFilippovField_iff]
  exact ⟨fun ⟨s, hs, hξ⟩ ↦ ⟨_, ⟨s, (hcomp s).mp hs, rfl⟩, (hξ.trans (hadj s)).symm⟩,
    fun ⟨_, ⟨s, hs, rfl⟩, hξ⟩ ↦ ⟨s, (hcomp s).mpr hs, hξ.symm.trans (hadj s).symm⟩⟩

theorem isCompact_sublevel_reducedReluDiscordEnergy (c : ℝ) :
    IsCompact {ω : ReducedFreeCoords N.widths | reducedReluDiscordEnergy N xIn ω ≤ c} := by
  have hpre : {ω : ReducedFreeCoords N.widths | reducedReluDiscordEnergy N xIn ω ≤ c} =
      reducedPartCLM N.widths ''
        ({z : FreeCoords N.widths | reluDiscordEnergy N xIn z ≤ c} ∩
          Set.range (embedReducedCLM N.widths)) := by
    ext ω; constructor
    · intro hω
      refine ⟨embedReducedCLM N.widths ω, ⟨?_, ⟨ω, rfl⟩⟩, reducedPartCLM_embedReducedCLM _ ω⟩
      change reluDiscordEnergy N xIn (embedReducedCLM N.widths ω) ≤ c
      rwa [← reducedReluDiscordEnergy_eq_full]
    · rintro ⟨z, ⟨hz, ⟨ω', rfl⟩⟩, hEq⟩
      rw [reducedPartCLM_embedReducedCLM] at hEq; subst hEq
      change reducedReluDiscordEnergy N xIn ω' ≤ c
      rw [reducedReluDiscordEnergy_eq_full]; exact hz
  rw [hpre]
  exact ((isCompact_sublevel_reluDiscordEnergy N xIn c).inter_right
    (LinearMap.range (embedReducedCLM N.widths).toLinearMap).isClosed_of_finiteDimensional).image
    (reducedPartCLM N.widths).continuous

theorem isMarchaudMap_reducedReluFilippovField :
    ODE.IsMarchaudMap (reducedReluFilippovField N xIn) := by
  have hfull := isMarchaudMap_reluFilippovField N xIn
  let ι := embedReducedCLM N.widths
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun ω ↦ ?_, ?_, ?_, ?_⟩
  · rw [reducedReluFilippovField_eq_image]
    obtain ⟨ξ, hξ⟩ := hfull.nonempty (ι ω); exact ⟨ι.adjoint ξ, ξ, hξ, rfl⟩
  · intro ω ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
    rw [reducedReluFilippovField_eq_image] at hξ₁ hξ₂ ⊢
    obtain ⟨η₁, hη₁, rfl⟩ := hξ₁; obtain ⟨η₂, hη₂, rfl⟩ := hξ₂
    exact ⟨a • η₁ + b • η₂, hfull.convex (ι ω) hη₁ hη₂ ha hb hab, by simp⟩
  · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    rintro p p₀ hp hlim
    have hω_lim := continuous_fst.continuousAt.tendsto.comp hlim
    have hξ_lim := continuous_snd.continuousAt.tendsto.comp hlim
    choose η hη hη_eq using fun n ↦ show ∃ η ∈ reluFilippovField N xIn (ι (p n).1),
      ι.adjoint η = (p n).2 by simpa [reducedReluFilippovField_eq_image, ι] using hp n
    obtain ⟨U, hU, M, hM⟩ := (ODE.isLocallyBoundedSetValued_iff.mp hfull.isLocallyBounded) (ι p₀.1)
    have hev := (ι.continuous.continuousAt.tendsto.comp hω_lim).eventually hU
    rw [Filter.eventually_atTop] at hev; obtain ⟨N₀, hN₀⟩ := hev
    obtain ⟨η₀, _, φ, hφ_mono, hη_lim⟩ :=
      (isCompact_closedBall (0 : FreeCoords N.widths) M).tendsto_subseq fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hM _ (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) _ (hη (n + N₀))
    have hshift : Tendsto (fun n ↦ φ n + N₀) atTop atTop :=
      (tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop
    have hη₀_mem : η₀ ∈ reluFilippovField N xIn (ι p₀.1) :=
      (ODE.hasClosedGraphSetValued_iff.mp hfull.hasClosedGraph).mem_of_tendsto
        ((ι.continuous.continuousAt.tendsto.comp (hω_lim.comp hshift)).prodMk_nhds hη_lim)
        (Filter.Eventually.of_forall fun n ↦ hη (φ n + N₀))
    change p₀.2 ∈ reducedReluFilippovField N xIn p₀.1
    rw [reducedReluFilippovField_eq_image]
    exact ⟨η₀, hη₀_mem, tendsto_nhds_unique
      (ι.adjoint.continuous.continuousAt.tendsto.comp hη_lim)
      ((hξ_lim.comp hshift).congr fun n ↦ (hη_eq (φ n + N₀)).symm)⟩
  · rw [ODE.isLocallyBoundedSetValued_iff]; intro ω
    obtain ⟨U, hU, M, hM⟩ := (ODE.isLocallyBoundedSetValued_iff.mp hfull.isLocallyBounded) (ι ω)
    refine ⟨ι ⁻¹' U, ι.continuous.continuousAt.preimage_mem_nhds hU,
      ‖ι.adjoint‖ * max 0 M, fun y hy ξ hξ ↦ ?_⟩
    rw [reducedReluFilippovField_eq_image] at hξ; obtain ⟨η, hη, rfl⟩ := hξ
    exact (ι.adjoint.le_opNorm η).trans
      (mul_le_mul_of_nonneg_left ((hM _ hy _ hη).trans (le_max_right _ _)) (norm_nonneg _))

theorem isConservativeField_reducedReluDiscordEnergy :
    ODE.IsConservativeField (reducedReluDiscordEnergy N xIn) (reducedReluFilippovField N xIn) := by
  intro T hT γ v ⟨M, hM⟩ hv hrep
  let ι := embedReducedCLM N.widths
  have hιγ_rep : ∀ t ∈ Set.Icc 0 T, ι (γ t) = ι (γ 0) + ∫ s in (0 : ℝ)..t, ι (v s) := fun t ht ↦ by
    rw [hrep t ht, map_add, ι.intervalIntegral_comp_comm (hv.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2))]
  obtain ⟨g, hg_int, hg_rep, hg_ae⟩ :=
    isConservativeField_reluDiscordEnergy N xIn T hT (ι ∘ γ) (fun t ↦ ι (v t))
      ⟨‖ι‖ * max 0 M, hM.mono fun t ht ↦ (ι.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ht.trans (le_max_right _ _)) (norm_nonneg _))⟩
      ⟨ι.integrable_comp hv.1, ι.integrable_comp hv.2⟩ hιγ_rep
  refine ⟨g, hg_int, fun t ht ↦ ?_, ?_⟩
  · rw [reducedReluDiscordEnergy_eq_full, reducedReluDiscordEnergy_eq_full]; exact hg_rep t ht
  · filter_upwards [hg_ae] with t ht ξ hξ
    rw [reducedReluFilippovField_eq_image] at hξ; obtain ⟨η, hη, rfl⟩ := hξ
    rw [ContinuousLinearMap.adjoint_inner_left]; exact ht η hη

theorem pl_ineq_reducedReluFilippovField (ω : ReducedFreeCoords N.widths)
    {ξ : ReducedFreeCoords N.widths} (hξ : ξ ∈ reducedReluFilippovField N xIn ω) :
    2 * minReducedSpectralGap N * reducedReluDiscordEnergy N xIn ω ≤ ‖ξ‖ ^ 2 := by
  obtain ⟨s, hs, rfl⟩ := (mem_reducedReluFilippovField_iff N xIn).mp hξ
  have hs_icc : IsGateInIcc s :=
    (isGateInIcc_def s).mpr fun ℓ j ↦ (mem_setValuedHeaviside_iff.mp (hs ℓ j)).1
  have h := minReducedSpectralGap_mul_norm_sq_le_adjoint N hs_icc (reducedReluResidual N xIn ω)
  rw [reducedReluDiscordEnergy_eq_half_norm_sq]; linarith

/-- **Unique Clarke critical point**: `0 ∈ reducedReluFilippovField N xIn ω` iff `ω` is the
reduced forward-pass state. -/
theorem zero_mem_reducedReluFilippovField_iff (ω : ReducedFreeCoords N.widths) :
    (0 : ReducedFreeCoords N.widths) ∈ reducedReluFilippovField N xIn ω ↔
      ω = reducedPartCLM N.widths (forwardPassFreeCoords N xIn) := by
  constructor
  · intro h0; obtain ⟨s, _, hs0⟩ := (mem_reducedReluFilippovField_iff N xIn).mp h0
    have hr0 : reducedReluResidual N xIn ω = 0 := by
      refine ext_inner_left ℝ fun η ↦ ?_
      obtain ⟨v, hv⟩ := (redGateCoboundary_bijective N s).2 η
      rw [← hv, ← ContinuousLinearMap.adjoint_inner_right, ← hs0, inner_zero_right,
        inner_zero_right]
    exact (reducedReluDiscordEnergy_eq_zero_iff N xIn ω).mp (by
      rw [reducedReluDiscordEnergy_eq_half_norm_sq, hr0, norm_zero]; ring)
  · rintro rfl; rw [reducedReluFilippovField_eq_image, embedReducedCLM_reducedPart_forwardPass]
    exact ⟨0, (zero_mem_reluFilippovField_iff N xIn _).mpr rfl, map_zero _⟩

/-- Global existence, exponential energy decay, and convergence of the reduced ReLU sheaf
diffusion dynamics on `ReducedFreeCoords N.widths`. -/
theorem reduced_relu_dynamics_convergence {α : ℝ} (hα : 0 < α) :
    let ωStar := reducedPartCLM N.widths (forwardPassFreeCoords N xIn)
    (∀ ω₀ : ReducedFreeCoords N.widths, ∃ γ : ℝ → ReducedFreeCoords N.widths,
      γ 0 = ω₀ ∧ ODE.IsDiffInclusionSol (fun ω ↦ α • reducedReluFilippovField N xIn ω) γ) ∧
    (∀ γ : ℝ → ReducedFreeCoords N.widths,
      ODE.IsDiffInclusionSol (fun ω ↦ α • reducedReluFilippovField N xIn ω) γ →
        (∀ t ≥ (0 : ℝ), reducedReluDiscordEnergy N xIn (γ t) ≤
          Real.exp (-(2 * α * minReducedSpectralGap N) * t) *
            reducedReluDiscordEnergy N xIn (γ 0)) ∧
        Tendsto γ atTop (𝓝 ωStar)) := by
  intro ωStar
  have hcont : Continuous (reducedReluDiscordEnergy N xIn) :=
    ((continuous_reluDiscordEnergy N xIn).comp (embedReducedCLM N.widths).continuous).congr
      fun ω ↦ (reducedReluDiscordEnergy_eq_full N xIn ω).symm
  refine ⟨fun ω₀ ↦ ?_, fun γ hγ ↦ ⟨fun t ht ↦ ?_, ?_⟩⟩
  · obtain ⟨γ, h0, hsol, _⟩ := ODE.exists_isDiffInclusionSol_of_isMarchaudMap_of_isCompact_sublevel
      (isMarchaudMap_reducedReluFilippovField N xIn)
      (isConservativeField_reducedReluDiscordEnergy N xIn) hα ω₀
      (isCompact_sublevel_reducedReluDiscordEnergy N xIn (reducedReluDiscordEnergy N xIn ω₀))
    exact ⟨γ, h0, hsol⟩
  · have hdec := ODE.le_exp_mul_of_isConservativeField_pl (xStar := ωStar)
      (isMarchaudMap_reducedReluFilippovField N xIn).isLocallyBounded
      (isConservativeField_reducedReluDiscordEnergy N xIn) hα (fun ω ξ hξ ↦ by
        rw [(reducedReluDiscordEnergy_eq_zero_iff N xIn ωStar).mpr rfl, sub_zero]
        exact pl_ineq_reducedReluFilippovField N xIn ω hξ) hγ t ht
    simpa [(reducedReluDiscordEnergy_eq_zero_iff N xIn ωStar).mpr rfl, neg_mul, mul_assoc]
      using hdec
  · exact ODE.tendsto_of_isConservativeField_unique_zero
      (isMarchaudMap_reducedReluFilippovField N xIn) hcont
      (isConservativeField_reducedReluDiscordEnergy N xIn) hα hγ
      (isCompact_sublevel_reducedReluDiscordEnergy N xIn (reducedReluDiscordEnergy N xIn (γ 0)))
      (fun t ht ↦ ODE.le_init_of_isConservativeField
        (isMarchaudMap_reducedReluFilippovField N xIn).isLocallyBounded
        (isConservativeField_reducedReluDiscordEnergy N xIn) hα hγ t ht)
      (fun ω _ h0 ↦ (zero_mem_reducedReluFilippovField_iff N xIn ω).mp h0)

end ReducedSystem

/-! ## 5. Non-Vacuity Witness for Theorem 4.1 -/

section NonVacuityWitness

/-- Concrete `1`-hidden-layer ReLU network with widths `![1, 1, 1]`, unit weights, and zero biases.
-/
noncomputable def witnessReLUNetwork : ReLUNetwork 1 where
  widths := ![1, 1, 1]
  weights := fun ℓ ↦ Fin.cases (Matrix.of fun _ _ ↦ (1 : ℝ))
    (fun _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)) ℓ
  biases := fun _ ↦ 0

/-- Non-vacuity witness instantiating every hypothesis of Theorem 4.1 (`relu_dynamics_convergence`)
on `witnessReLUNetwork` with input `xIn = ![1]` and step rate `α = 1`. -/
theorem witness_relu_dynamics_convergence :
    let xIn : EuclideanSpace ℝ (Fin (witnessReLUNetwork.widths 0)) := WithLp.toLp 2 (fun _ ↦ 1)
    let ωStar := forwardPassFreeCoords witnessReLUNetwork xIn
    0 < minFullSpectralGap witnessReLUNetwork ∧
    (∀ ω₀ : FreeCoords witnessReLUNetwork.widths, ∃ γ : ℝ → FreeCoords witnessReLUNetwork.widths,
      γ 0 = ω₀ ∧
      ODE.IsDiffInclusionSol (fun ω ↦ (1 : ℝ) • reluFilippovField witnessReLUNetwork xIn ω) γ ∧
      Tendsto γ atTop (𝓝 ωStar) ∧
      ∃ C ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
        ‖γ t - ωStar‖ ≤ C * Real.exp (-(minFullSpectralGap witnessReLUNetwork) * t)) := by
  intro xIn ωStar
  have : Nontrivial (FreeCoords witnessReLUNetwork.widths) :=
    nontrivial_freeCoords_of_pos (by decide : 0 < witnessReLUNetwork.widths (Fin.last 2))
  have hInt : ∀ (ℓ : Fin 1) (j : Fin (witnessReLUNetwork.widths ℓ.castSucc.succ)),
      (witnessReLUNetwork.layerPreAct xIn ℓ.castSucc).ofLp j ≠ 0 := by
    intro ℓ j; obtain rfl : ℓ = 0 := Subsingleton.elim ℓ 0
    have h1 : (WithLp.toLp 2 (witnessReLUNetwork.weights 0 *ᵥ xIn.ofLp)).ofLp j = 1 := by
      change ∑ i, witnessReLUNetwork.weights 0 j i * xIn.ofLp i = 1
      simp_rw [show ∀ a b, witnessReLUNetwork.weights 0 a b = 1 from fun _ _ ↦ rfl,
        show ∀ i, xIn.ofLp i = 1 from fun _ ↦ rfl, one_mul]
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card _ = 1 from rfl, one_smul]
    have heq : (witnessReLUNetwork.layerPreAct xIn 0).ofLp j = 1 := by
      rw [ReLUNetwork.layerPreAct_eq, ReLUNetwork.layerPostAct_zero, PiLp.add_apply, h1,
        show (witnessReLUNetwork.biases 0).ofLp j = 0 from rfl, add_zero]
    change (witnessReLUNetwork.layerPreAct xIn 0).ofLp j ≠ 0
    rw [heq]; exact one_ne_zero
  obtain ⟨hex, hall⟩ := relu_dynamics_convergence witnessReLUNetwork xIn zero_lt_one hInt
  refine ⟨minFullSpectralGap_pos witnessReLUNetwork, fun ω₀ ↦ ?_⟩
  obtain ⟨γ, hγ0, hγ⟩ := hex ω₀; obtain ⟨_, hconv, _, C, hC, hbd⟩ := hall γ hγ
  exact ⟨γ, hγ0, hγ, hconv, C, hC, fun t ht ↦ by simpa [one_mul] using hbd t ht⟩

end NonVacuityWitness

end Papers.arxiv_2603_14831
