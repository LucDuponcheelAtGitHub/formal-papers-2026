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

public import PaperLib.AlgebraicTopology.Cellular.GraphSheaf
public import PaperLib.AlgebraicTopology.Cellular.SheafDiffusion
public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_14831.BatchProcessing
public import Papers.arxiv_2603_14831.Defs
public import Papers.arxiv_2603_14831.HarmonicExtension
public import Papers.arxiv_2603_14831.LossAndPotentials
public import Papers.arxiv_2603_14831.ReluctanceSheaves

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Section 2 Recalls, Block Examples, and Nonlinear Regularization Instantiation

Explicit 1-to-1 recalls inside `namespace Papers.arxiv_2603_14831` for:
- Section 2.2 (`subsec:sheaves`): cellular sheaves, 0- and 1-cochains, coboundary, sheaf
  Laplacian, local action, global sections, sheaf heat equation (`thm:HG-heat`), and
  `U`-restricted diffusion (`thm:HG-restricted`).
- Equation `eq:delta-omega-k1`: explicit `4x4` block lower unitriangular matrix of
  `fullGateCoboundary` for `k = 1`.
- Proposition 3.4 (`prop:forward-pass`): unified forward-pass harmonic extension and self-consistent
  global section statement.
- Section 5.2 Note (*Nonlinear regularization*): `L¹` nonlinear reluctance energy and conservative
  set-valued Laplacian on `reluctanceStateSheaf`.

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  - `\label{def:cellular-sheaf}`: `CellularSheafObj`.
  - `\label{eq:cochains}`: `ZeroCochainSpace`, `OneCochainSpace`.
  - `\label{eq:coboundary}`: `sheafCoboundary`, `sheafCoboundary_apply`.
  - `\label{eq:laplacian}`, `\label{eq:laplacian-local}`: `sheafLaplacian`,
    `sheafLaplacian_eq_adjoint_comp`, `sheafLaplacian_local`.
  - `\label{eq:global-sections}`: `sheafGlobalSections`,
    `ker_laplacian_eq_globalSections_recall`.
  - `\label{thm:HG-heat}`, `\label{eq:heat}`: `sheaf_heat_flow_convergence`.
  - `\label{thm:HG-restricted}`, `\label{eq:U-restricted}`:
    `sheaf_restricted_diffusion_convergence`.
  - `\label{eq:delta-omega-k1}`: `fullGateCoboundary_k1_block`.
  - `\label{prop:forward-pass}`: `forward_pass_as_harmonic_extension`.
  - Note *Nonlinear regularization* (`sssec:regularization`): `l1ReluctanceEdgePotentials`,
    `l1ReluctanceStateEnergy`, `l1ReluctanceEdgeSetFields`, `l1ReluctanceLaplacianSet`,
    `mem_subdifferential_l1ReluctanceStateEnergy`,
    `isConservativeField_l1ReluctanceStateEnergy`.
-/

public section

open CellularSheaf Filter Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2603_14831

/-! ## 1. Section 2.2 (`subsec:sheaves`): Cellular Sheaves & Diffusion Recalls -/

section Section2Recalls

/-- Recall of Definition 2.1 (`def:cellular-sheaf`): a cellular sheaf on an oriented graph `G`. -/
public abbrev CellularSheafObj {V : Type*} {E : Type*} (G : OrientedGraph V E)
    (Fv : V → Type*) (Fe : E → Type*)
    [∀ v, AddCommGroup (Fv v)] [∀ v, Module ℝ (Fv v)]
    [∀ e, AddCommGroup (Fe e)] [∀ e, Module ℝ (Fe e)] :=
  Sheaf G Fv Fe

/-- Recall of `eq:cochains` (`C^0(G; F)`). -/
public abbrev ZeroCochainSpace {V : Type*} (Fv : V → Type*) := ZeroCochain Fv

/-- Recall of `eq:cochains` (`C^1(G; F)`). -/
public abbrev OneCochainSpace {E : Type*} (Fe : E → Type*) := OneCochain Fe

/-- Recall of `eq:coboundary` (`δ : C^0 →L[ℝ] C^1`). -/
noncomputable def sheafCoboundary {V E : Type*} {G : OrientedGraph V E}
    {Fv : V → Type*} {Fe : E → Type*} [Fintype V] [Fintype E]
    [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
    [∀ v, FiniteDimensional ℝ (Fv v)]
    [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
    (F : Sheaf G Fv Fe) : ZeroCochain Fv →L[ℝ] OneCochain Fe :=
  F.coboundary

/-- Evaluation of `sheafCoboundary` on an edge `e` (`eq:coboundary`). -/
theorem sheafCoboundary_apply {V E : Type*} {G : OrientedGraph V E}
    {Fv : V → Type*} {Fe : E → Type*} [Fintype V] [Fintype E]
    [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
    [∀ v, FiniteDimensional ℝ (Fv v)]
    [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
    (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) (e : E) :
    sheafCoboundary F x e = F.tgtMap e (x (G.tgt e)) - F.srcMap e (x (G.src e)) :=
  F.coboundary_apply x e

/-- Recall of `eq:laplacian` (`L_F = δ^* δ`). -/
noncomputable def sheafLaplacian {V E : Type*} {G : OrientedGraph V E}
    {Fv : V → Type*} {Fe : E → Type*} [Fintype V] [Fintype E]
    [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
    [∀ v, FiniteDimensional ℝ (Fv v)]
    [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
    [∀ e, CompleteSpace (Fe e)]
    (F : Sheaf G Fv Fe) : ZeroCochain Fv →L[ℝ] ZeroCochain Fv :=
  F.laplacian

/-- Recall expanding `sheafLaplacian` as `δ^* ∘ δ` (`eq:laplacian`). -/
theorem sheafLaplacian_eq_adjoint_comp {V E : Type*} {G : OrientedGraph V E}
    {Fv : V → Type*} {Fe : E → Type*} [Fintype V] [Fintype E]
    [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
    [∀ v, FiniteDimensional ℝ (Fv v)]
    [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
    [∀ e, CompleteSpace (Fe e)]
    (F : Sheaf G Fv Fe) :
    sheafLaplacian F = F.coboundary.adjoint.comp F.coboundary :=
  F.laplacian_def

/-- Recall of `eq:laplacian-local`: local vertexwise action of the sheaf Laplacian. -/
theorem sheafLaplacian_local {V E : Type*} {G : OrientedGraph V E}
    {Fv : V → Type*} {Fe : E → Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
    [∀ v, FiniteDimensional ℝ (Fv v)]
    [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
    [∀ e, CompleteSpace (Fe e)]
    (F : Sheaf G Fv Fe) (hG : G.IsLoopless) (x : ZeroCochain Fv) (v : V) :
    (F.laplacian x) v = ∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v ∨ G.src e = v),
      if G.tgt e = v then (F.tgtIncMap v e).adjoint (F.tgtIncMap v e (x v) -
        F.srcMap e (x (G.src e)))
      else (F.srcIncMap v e).adjoint (F.srcIncMap v e (x v) - F.tgtMap e (x (G.tgt e))) :=
  F.laplacian_apply_of_isLoopless hG x v

/-- Recall of `eq:global-sections` (`H^0(G; F)`). -/
noncomputable def sheafGlobalSections {V E : Type*} {G : OrientedGraph V E}
    {Fv : V → Type*} {Fe : E → Type*} [Fintype V] [Fintype E]
    [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
    [∀ v, FiniteDimensional ℝ (Fv v)]
    [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
    (F : Sheaf G Fv Fe) : Submodule ℝ (ZeroCochain Fv) :=
  F.globalSections

/-- Recall of `eq:global-sections`: `ker L_F = H^0(G; F)`. -/
theorem ker_laplacian_eq_globalSections_recall {V E : Type*} {G : OrientedGraph V E}
    {Fv : V → Type*} {Fe : E → Type*} [Fintype V] [Fintype E]
    [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
    [∀ v, FiniteDimensional ℝ (Fv v)]
    [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
    [∀ e, CompleteSpace (Fe e)]
    (F : Sheaf G Fv Fe) :
    LinearMap.ker (F.laplacian : ZeroCochain Fv →ₗ[ℝ] ZeroCochain Fv) = F.globalSections :=
  F.ker_laplacian_eq_globalSections

/-- Recall of Theorem 2.2 (`thm:HG-heat`, `eq:heat`): exponential convergence of sheaf heat
diffusion `ẋ = -α L_F x` to the orthogonal projection onto `H^0(G; F)`. -/
theorem sheaf_heat_flow_convergence {V E : Type*} {G : OrientedGraph V E}
    {Fv : V → Type*} {Fe : E → Type*} [Fintype V] [Fintype E]
    [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
    [∀ v, FiniteDimensional ℝ (Fv v)]
    [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
    [∀ e, CompleteSpace (Fe e)]
    (F : Sheaf G Fv Fe) {α : ℝ} (hα : 0 < α) (x₀ : ZeroCochain Fv) :
    (∀ t ≥ (0 : ℝ), HasDerivAt (fun s ↦ F.heatFlow α s x₀)
        (-(α • F.laplacian (F.heatFlow α t x₀))) t) ∧
    (∀ t ≥ (0 : ℝ), ‖F.heatFlow α t x₀ - F.globalSections.starProjection x₀‖ ≤
      Real.exp (-α * F.spectralGap * t) * ‖x₀ - F.globalSections.starProjection x₀‖) ∧
    Tendsto (fun t ↦ F.heatFlow α t x₀) atTop (𝓝 (F.globalSections.starProjection x₀)) :=
  ⟨fun t _ ↦ F.hasDerivAt_heatFlow α t x₀,
    fun _ ht ↦ F.norm_heatFlow_sub_starProjection_le hα.le ht x₀,
    F.tendsto_heatFlow_starProjection hα x₀⟩

/-- Recall of Theorem 2.3 (`thm:HG-restricted`, `eq:U-restricted`): unique harmonic extension and
exponential convergence of `U`-restricted diffusion when `H^0(G, U; F) = 0`. -/
theorem sheaf_restricted_diffusion_convergence {V E : Type*} {G : OrientedGraph V E}
    {Fv : V → Type*} {Fe : E → Type*} [Fintype V] [Fintype E]
    [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
    [∀ v, FiniteDimensional ℝ (Fv v)]
    [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
    [∀ e, CompleteSpace (Fe e)]
    (F : Sheaf G Fv Fe) (U : Set V) (hU : F.RelativeCohomologyZero U)
    {α : ℝ} (hα : 0 < α) (u : ZeroCochain Fv) (ω₀ : vertexFreeSubspace Fv U) :
    (∃! x : ZeroCochain Fv, F.IsHarmonicExtension U u x) ∧
    (∀ t ≥ (0 : ℝ), ‖(u + (F.restrictedFlow (vertexFreeSubspace Fv U) α t u ω₀ : ZeroCochain Fv)) -
        F.harmonicExtension U u‖ ≤
      Real.exp (-α * F.restrictedSpectralGap (vertexFreeSubspace Fv U) * t) *
        ‖(u + (ω₀ : ZeroCochain Fv)) - F.harmonicExtension U u‖) ∧
    Tendsto (fun t ↦ u + (F.restrictedFlow (vertexFreeSubspace Fv U) α t u ω₀ : ZeroCochain Fv))
      atTop (𝓝 (F.harmonicExtension U u)) := by
  have hSub : F.SubspaceRelativeCohomologyZero (vertexFreeSubspace Fv U) :=
    (F.subspaceRelativeCohomologyZero_iff (vertexFreeSubspace Fv U)).mpr fun x hx hδ ↦
      (F.relativeCohomologyZero_iff U).mp hU x hδ ((mem_vertexFreeSubspace_iff Fv U x).mp hx)
  refine ⟨F.existsUnique_isHarmonicExtension_of_relativeCohomologyZero U hU u,
    fun t ht ↦ ?_, F.tendsto_vertexRestrictedFlow_harmonicExtension U hU hα u ω₀⟩
  simpa only [F.harmonicExtension_def U u] using
    F.norm_add_restrictedFlow_sub_subspaceHarmonicExtension_le
      (vertexFreeSubspace Fv U) hSub hα.le ht u ω₀

end Section2Recalls

/-! ## 2. Explicit `k = 1` Coboundary Matrix (`eq:delta-omega-k1`) & Proposition 3.4 -/

section SingleHiddenLayerAndForwardPass

/-- Explicit `4`-block formula (`eq:delta-omega-k1`) for `fullGateCoboundary` when `k = 1`:
`(δ_Ω ω) = (z^{(1)}, a^{(1)} - R^{(1)} z^{(1)}, z^{(2)} - W^{(2)} a^{(1)}, yHat - z^{(2)})`. -/
theorem fullGateCoboundary_k1_block (N : ReLUNetwork 1) (s : GatePattern N.widths)
    (ω : FreeCoords N.widths) :
    fullGateCoboundary N s ω (.ew 0) = ω (.ew 0) ∧
    fullGateCoboundary N s ω (.ea 0) = ω (.ea 0) - gateLinear (s 0) (ω (.ew 0)) ∧
    fullGateCoboundary N s ω (.ew 1) =
      ω (.ew 1) - WithLp.toLp 2 (N.weights 1 *ᵥ (ω (.ea 0)).ofLp) ∧
    fullGateCoboundary N s ω .ey =
      ω .ey - castEuclid (congrArg N.widths (Fin.succ_last 1)) (ω (.ew 1)) :=
  ⟨fullGateCoboundary_ew_zero N s ω,
    fullGateCoboundary_ea N s ω 0,
    fullGateCoboundary_ew_succ N s ω 0,
    fullGateCoboundary_ey N s ω⟩

/-- **Proposition 3.4 (`prop:forward-pass`)**: for any frozen pattern `σ`, the unique harmonic
extension `x* = embedState xIn (frozenForwardFreeCoords σ xIn)` satisfies all frozen forward-pass
relations across every layer and is a global section of `stateNeuralSheaf` iff `xIn` lies in
`closedActivationRegion σ` (i.e., `frozenForwardFreeCoords σ xIn = forwardPassFreeCoords xIn`). -/
theorem forward_pass_as_harmonic_extension {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths) (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) :
    (neuralSheaf N σ LinearMap.id).subspaceHarmonicExtension (freeSubspace N.widths)
        (boundaryCochain N.widths xIn) =
      embedState N.widths xIn (N.frozenForwardFreeCoords σ xIn) ∧
    (∀ ℓ : Fin (k + 1),
      N.frozenForwardFreeCoords σ xIn (.ew ℓ) =
        WithLp.toLp 2 (N.weights ℓ *ᵥ (N.affineLayerPostAct σ ℓ xIn).ofLp) + N.biases ℓ) ∧
    (∀ ℓ : Fin k,
      N.frozenForwardFreeCoords σ xIn (.ea ℓ) =
        reluLinear (σ ℓ) (N.frozenForwardFreeCoords σ xIn (.ew ℓ.castSucc))) ∧
    N.frozenForwardFreeCoords σ xIn .ey = N.frozenForwardFreeCoords σ xIn (.ew (Fin.last k)) ∧
    (embedState N.widths xIn (N.frozenForwardFreeCoords σ xIn) ∈
        (stateNeuralSheaf N (embedState N.widths xIn (N.frozenForwardFreeCoords σ xIn))
          LinearMap.id).globalSections ↔
      xIn ∈ N.closedActivationRegion σ) := by
  refine ⟨N.subspaceHarmonicExtension_neuralSheaf_eq σ xIn,
    fun ℓ ↦ by rw [N.frozenForwardFreeCoords_ew, N.affineLayerPreAct_apply],
    fun ℓ ↦ by
      rw [N.frozenForwardFreeCoords_ea, N.frozenForwardFreeCoords_ew, N.affineLayerPostAct_succ]
      rfl,
    by rw [N.frozenForwardFreeCoords_ey, N.frozenForwardFreeCoords_ew, N.affineForwardPreOut_eq],
    ?_⟩
  rw [N.embedState_mem_stateNeuralSheaf_globalSections_iff,
    N.frozenForwardFreeCoords_eq_forwardPassFreeCoords_iff]

end SingleHiddenLayerAndForwardPass

/-! ## 3. Nonlinear `L¹` Reluctance Instantiation (Note: *Nonlinear regularization*) -/

section NonlinearRegularization

variable {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths) (lam : ℝ)

/-- Edge potentials on `reluctanceStateSheaf`: squared error on base network edges and `L¹` penalty
on each reluctance anchor edge `.inr r`. -/
noncomputable def l1ReluctanceEdgePotentials :
    ∀ e : ReluctanceStateEdge k, reluctanceStateEdgeStalk N.widths e → ℝ
  | .inl _, d => (1 / 2 : ℝ) * ‖d‖ ^ 2
  | .inr _, d => ∑ i, |d.ofLp i|

/-- Set-valued subdifferential fields for `l1ReluctanceEdgePotentials`: `{z}` on base edges and
`ODE.euclideanSetValuedSgn z` on reluctance edges. -/
noncomputable def l1ReluctanceEdgeSetFields :
    ∀ e : ReluctanceStateEdge k, reluctanceStateEdgeStalk N.widths e →
      Set (reluctanceStateEdgeStalk N.widths e)
  | .inl _, z => {z}
  | .inr _, z => ODE.euclideanSetValuedSgn z

/-- `L¹`-regularized state energy on `reluctanceStateSheaf`. -/
noncomputable def l1ReluctanceStateEnergy (x : ZeroCochain (reluctanceStateVertexStalk N.widths)) :
    ℝ :=
  nonlinearEnergy (reluctanceStateSheaf N σ LinearMap.id lam)
    (l1ReluctanceEdgePotentials N) x

/-- Set-valued nonlinear `L¹`-reluctance Laplacian on `reluctanceStateSheaf`. -/
noncomputable def l1ReluctanceLaplacianSet (x : ZeroCochain (reluctanceStateVertexStalk N.widths)) :
    Set (ZeroCochain (reluctanceStateVertexStalk N.widths)) :=
  nonlinearLaplacianSet (reluctanceStateSheaf N σ LinearMap.id lam)
    (l1ReluctanceEdgeSetFields N) x

/-- Every vector in `l1ReluctanceLaplacianSet` lies in the convex subdifferential of
`l1ReluctanceStateEnergy` (instantiating Note *Nonlinear regularization*). -/
theorem mem_subdifferential_l1ReluctanceStateEnergy
    {x η : ZeroCochain (reluctanceStateVertexStalk N.widths)}
    (hη : η ∈ l1ReluctanceLaplacianSet N σ lam x) :
    η ∈ TauCeti.subdifferential (innerₗ (ZeroCochain (reluctanceStateVertexStalk N.widths)))
      (fun u ↦ (l1ReluctanceStateEnergy N σ lam u : EReal)) x := by
  refine mem_subdifferential_nonlinearEnergy_of_mem_nonlinearLaplacianSet
    (reluctanceStateSheaf N σ LinearMap.id lam) (l1ReluctanceEdgePotentials N) ?_
  rw [l1ReluctanceLaplacianSet, mem_nonlinearLaplacianSet_iff] at hη
  rw [mem_nonlinearLaplacianSet_iff]
  obtain ⟨g, hg, rfl⟩ := hη
  refine ⟨g, fun e ↦ ?_, rfl⟩
  cases e with
  | inl e₀ =>
      have hge := hg (.inl e₀)
      change g (.inl e₀) =
        (reluctanceStateSheaf N σ LinearMap.id lam).coboundary x (.inl e₀) at hge
      rw [hge, TauCeti.mem_subdifferential_coe_iff]
      intro y
      let d := (reluctanceStateSheaf N σ LinearMap.id lam).coboundary x (.inl e₀)
      change (1 / 2 : ℝ) * ‖d‖ ^ 2 + innerₗ _ (y - d) d ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2
      have hsq : (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖d‖ ^ 2 - inner ℝ (y - d) d =
          (1 / 2 : ℝ) * ‖y - d‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]; ring
      rw [innerₗ_apply_apply]; linarith [sq_nonneg ‖y - d‖]
  | inr r =>
      have hge := hg (.inr r)
      change g (.inr r) ∈ ODE.euclideanSetValuedSgn
        ((reluctanceStateSheaf N σ LinearMap.id lam).coboundary x (.inr r)) at hge
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro y
      let d := (reluctanceStateSheaf N σ LinearMap.id lam).coboundary x (.inr r)
      change (∑ i, |d.ofLp i|) + innerₗ _ (y - d) (g (.inr r)) ≤ ∑ i, |y.ofLp i|
      rw [innerₗ_apply_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨habs, hmul⟩ := ODE.mem_setValuedSgn_iff.mp (hge i)
      rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, mul_sub,
        mul_comm ((g (.inr r)).ofLp i) (d.ofLp i), hmul]
      have hbd : (g (.inr r)).ofLp i * y.ofLp i ≤ |y.ofLp i| :=
        (le_abs_self _).trans <| by
          rw [abs_mul, mul_comm]; simpa using mul_le_mul_of_nonneg_left habs (abs_nonneg (y.ofLp i))
      linarith

/-- `l1ReluctanceLaplacianSet` is a Bolte–Pauwels conservative field for `l1ReluctanceStateEnergy`.
-/
theorem isConservativeField_l1ReluctanceStateEnergy :
    ODE.IsConservativeField (l1ReluctanceStateEnergy N σ lam)
      (l1ReluctanceLaplacianSet N σ lam) := by
  refine isConservativeField_nonlinearEnergy (reluctanceStateSheaf N σ LinearMap.id lam)
    (l1ReluctanceEdgePotentials N) (l1ReluctanceEdgeSetFields N) fun e ↦ ?_
  cases e with
  | inl e₀ =>
      refine ODE.isConservativeField_of_hasGradientAt (fun d ↦ ?_) continuous_id
      have hg := TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (0 : ℝ) d
      have hfn : (fun y : reluctanceStateEdgeStalk N.widths (.inl e₀) ↦
          (1 : ℝ) / 2 * ‖y‖ ^ 2 + (0 : ℝ)) = l1ReluctanceEdgePotentials N (.inl e₀) := by
        ext y; simp [l1ReluctanceEdgePotentials]
      rw [hfn, one_smul] at hg
      exact hg
  | inr r =>
      have hlip : ∀ d : reluctanceStateEdgeStalk N.widths (.inr r),
          ∃ rad > 0, ∃ L : ℝ≥0,
            LipschitzOnWith L (l1ReluctanceEdgePotentials N (.inr r)) (Metric.ball d rad) := by
        intro d
        refine ⟨1, zero_lt_one, Fintype.card (ReluctanceStateEdgeIdx N.widths (.inr r)),
          lipschitzOnWith_iff_dist_le_mul.mpr fun u _ v _ ↦ ?_⟩
        rw [Real.dist_eq, dist_eq_norm]
        change |((∑ i : ReluctanceStateEdgeIdx N.widths (.inr r), |u.ofLp i|) -
            ∑ i : ReluctanceStateEdgeIdx N.widths (.inr r), |v.ofLp i|)| ≤
          (Fintype.card (ReluctanceStateEdgeIdx N.widths (.inr r)) : ℝ) * ‖u - v‖
        rw [← Finset.sum_sub_distrib]
        calc |∑ i : ReluctanceStateEdgeIdx N.widths (.inr r), (|u.ofLp i| - |v.ofLp i|)|
            ≤ ∑ i : ReluctanceStateEdgeIdx N.widths (.inr r),
                |(|u.ofLp i| - |v.ofLp i|)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : ReluctanceStateEdgeIdx N.widths (.inr r), |u.ofLp i - v.ofLp i| :=
              Finset.sum_le_sum fun i _ ↦ abs_abs_sub_abs_le_abs_sub _ _
          _ ≤ ∑ _i : ReluctanceStateEdgeIdx N.widths (.inr r), ‖u - v‖ :=
              Finset.sum_le_sum fun i _ ↦ by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
          _ = (Fintype.card (ReluctanceStateEdgeIdx N.widths (.inr r)) : ℝ) * ‖u - v‖ := by
              simp [Finset.card_univ]
      refine (ODE.isConservativeField_subdifferential_of_convex hlip).mono fun d η hη ↦ ?_
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro y
      change (∑ i, |d.ofLp i|) + innerₗ _ (y - d) η ≤ ∑ i, |y.ofLp i|
      rw [innerₗ_apply_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨habs, hmul⟩ := ODE.mem_setValuedSgn_iff.mp (hη i)
      rw [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, mul_sub,
        mul_comm (η.ofLp i) (d.ofLp i), hmul]
      have hbd : η.ofLp i * y.ofLp i ≤ |y.ofLp i| :=
        (le_abs_self _).trans <| by
          rw [abs_mul, mul_comm]; simpa using mul_le_mul_of_nonneg_left habs (abs_nonneg (y.ofLp i))
      linarith

end NonlinearRegularization

end Papers.arxiv_2603_14831
