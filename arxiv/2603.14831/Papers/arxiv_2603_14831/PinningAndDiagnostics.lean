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
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_14831.Defs
public import Papers.arxiv_2603_14831.HarmonicExtension
public import Papers.arxiv_2603_14831.LossAndPotentials

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Pinned Neurons, Partial Clamping, and Per-Edge Discord Balance

Formalizes Section 5.1 (`subsec:pinning`), Remark 5.1 (`note:partial-clamping`), and Section 6.3
(`subsec:diagnostics`) of `arXiv:2603.14831` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_14831.pinProj`, `PinnedVertex`, `PinnedEdge`, `pinnedNeuralGraph`,
  `pinnedNeuralGraph_isLoopless`, `pinnedGateNeuralSheaf`, `pinnedNeuralSheaf`,
  `pinnedEmbedState`, `discord_pinnedNeuralSheaf_embedState`: augmented neural sheaf with stubborn
  pinning vertex `v_p` and penalty edge `e_p` (`eq:pinning-maps`, `fig:pin`).
- `Papers.arxiv_2603_14831.laplacian_pinnedNeuralSheaf_embedState_va`,
  `laplacian_pinnedNeuralSheaf_embedState_of_ne`, `extractPinnedFreeCoords_laplacian_ea`,
  `extractPinnedFreeCoords_laplacian_of_ne`: exact Laplacian action of the pinning penalty edge.
- `Papers.arxiv_2603_14831.subspaceRelativeCohomologyZero_pinnedNeuralSheaf`,
  `inner_pinnedRestrictedLaplacian_pos`, `softPinnedFreeCoords`,
  `existsUnique_softPinnedFreeCoords`, `hardPinFreeSubspace`, `hardPinnedFreeCoords`,
  `tendsto_softPinnedFreeCoords_hardPinned`, `tendsto_pinProj_softPinned_sub_target`: well-posedness
  and the hard-pinning limit `γ → +∞`.
- `Papers.arxiv_2603_14831.pinningWitnessNet`, `bidirectional_propagation_pinningWitnessNet`,
  `pinnedFilippovField`, `partialClampingEquilibrium`, `partialClamping_witness`: bidirectional
  propagation and partial-clamping ReLU-boundary equilibrium witnesses (`note:partial-clamping`).
- `Papers.arxiv_2603_14831.weightEdgePred`, `laplacian_neuralSheaf_vz_apply`,
  `perEdgeDiscordBalance_inactive`, `perEdgeDiscordBalance_active`,
  `perEdgeDiscordBalance_stateNeuralSheaf_active`: per-coordinate force balance and edgewise
  discord localization (`subsec:diagnostics`, `fig:discord-1H`).

## Source correspondence

- `main.tex` (`arXiv:2603.14831`): `\label{subsec:pinning}`, `\label{fig:discord-1H}`.
-/

public section

open CellularSheaf Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2603_14831

/-! ## 1. Coordinate Projection and Pinned Neural Cellular Sheaf -/

private def localNeuralEdgeEquiv (k : ℕ) : NeuralEdge k ≃ Fin (k + 1) ⊕ Fin k ⊕ Unit where
  toFun | .ew m => Sum.inl m | .ea m => Sum.inr (Sum.inl m) | .ey => Sum.inr (Sum.inr ())
  invFun | Sum.inl m => .ew m | Sum.inr (Sum.inl m) => .ea m | Sum.inr (Sum.inr ()) => .ey
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with m | (m | ⟨⟩) <;> rfl

private lemma sum_neuralEdge {k : ℕ} {M : Type*} [AddCommMonoid M] (f : NeuralEdge k → M) :
    ∑ e : NeuralEdge k, f e =
      (∑ m : Fin (k + 1), f (.ew m)) + (∑ m : Fin k, f (.ea m)) + f .ey := by
  rw [Fintype.sum_equiv (localNeuralEdgeEquiv k) f
    (fun s ↦ match s with
      | Sum.inl m => f (.ew m) | Sum.inr (Sum.inl m) => f (.ea m) | Sum.inr (Sum.inr ()) => f .ey)
    (fun e ↦ by cases e <;> rfl)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, add_assoc]

private lemma freeInclude_mem_freeSubspace {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ω : FreeCoords widths) : freeInclude widths ω ∈ freeSubspace widths :=
  (mem_freeSubspace_iff _).mpr ⟨freeInclude_vx widths ω, fun _ _ ↦ by simp [freeInclude_va]⟩

private lemma freeSubspace_eq_freeInclude {k : ℕ} {widths : Fin (k + 2) → ℕ}
    {x : ZeroCochain (vertexStalk widths)} (hx : x ∈ freeSubspace widths) :
    freeInclude widths (extractFreeCoords widths x) = x := by
  rw [← starProjection_freeSubspace_eq]; exact Submodule.starProjection_eq_self_iff.mpr hx

private lemma embedState_add_freeInclude {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (xIn : EuclideanSpace ℝ (Fin (widths 0))) (ω₁ ω₂ : FreeCoords widths) :
    embedState widths xIn ω₁ + freeInclude widths ω₂ = embedState widths xIn (ω₁ + ω₂) := by
  ext v : 1; cases v with
  | vx => simp [PiLp.add_apply]
  | vz _ => simp [PiLp.add_apply]
  | va _ => refine PiLp.ext fun i ↦ ?_; cases i <;> simp [PiLp.add_apply]
  | vy => simp [PiLp.add_apply]

private lemma embedState_sub_embedState {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (xIn : EuclideanSpace ℝ (Fin (widths 0))) (ω₁ ω₂ : FreeCoords widths) :
    embedState widths xIn ω₁ - embedState widths xIn ω₂ = freeInclude widths (ω₁ - ω₂) := by
  ext v : 1; cases v with
  | vx => simp [PiLp.sub_apply]
  | vz _ => simp [PiLp.sub_apply]
  | va _ => refine PiLp.ext fun i ↦ ?_; cases i <;> simp [PiLp.sub_apply]
  | vy => simp [PiLp.sub_apply]

/-- Coordinate projection `P_J : ℝ^n →L[ℝ] ℝ^J` onto a subset of neuron indices `J`. -/
noncomputable def pinProj {n : ℕ} (J : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ J :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun j : J ↦ v.ofLp j.1)
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }

theorem pinProj_def {n : ℕ} (J : Finset (Fin n)) :
    pinProj J = LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (fun j : J ↦ v.ofLp j.1)
        map_add' := fun _ _ ↦ by ext j; rfl
        map_smul' := fun _ _ ↦ by ext j; rfl } := by rfl

@[simp, grind =] theorem pinProj_apply {n : ℕ} (J : Finset (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (j : J) : (pinProj J v).ofLp j = v.ofLp j.1 := by rfl

/-- Coordinatewise formula for the adjoint `P_J^* : ℝ^J → ℝ^n`. -/
theorem pinProj_adjoint_apply {n : ℕ} (J : Finset (Fin n)) (u : EuclideanSpace ℝ J) (i : Fin n) :
    ((pinProj J).adjoint u).ofLp i = if hi : i ∈ J then u.ofLp ⟨i, hi⟩ else 0 := by
  let w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun k ↦ if hk : k ∈ J then u.ofLp ⟨k, hk⟩ else 0)
  have hw : (pinProj J).adjoint u = w := by
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, pinProj_apply, w]
    have hsub : (∑ k : Fin n, (if hk : k ∈ J then u.ofLp ⟨k, hk⟩ else 0) * v.ofLp k) =
        ∑ k ∈ J, (if hk : k ∈ J then u.ofLp ⟨k, hk⟩ else 0) * v.ofLp k :=
      (Finset.sum_subset (Finset.subset_univ J) fun k _ hk ↦ by simp [hk]).symm
    rw [hsub, ← Finset.sum_attach J]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [hw]

/-- Right inverse identity `P_J (P_J^* u) = u`. -/
@[simp] theorem pinProj_adjoint_self_apply {n : ℕ} (J : Finset (Fin n))
    (u : EuclideanSpace ℝ J) : pinProj J ((pinProj J).adjoint u) = u := by
  ext j; simp [pinProj_adjoint_apply, j.2]

/-- The adjoint `P_J^*` preserves Euclidean norms: `‖P_J^* u‖ = ‖u‖`. -/
@[simp] theorem norm_pinProj_adjoint {n : ℕ} (J : Finset (Fin n)) (u : EuclideanSpace ℝ J) :
    ‖(pinProj J).adjoint u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_left, pinProj_adjoint_self_apply]

/-- Vertices of the pinned neural graph: original vertices plus the stubborn vertex `v_p`. -/
inductive PinnedVertex (k : ℕ) : Type
  | base (v : NeuralVertex k) | vp
  deriving DecidableEq

/-- Edges of the pinned neural graph: original edges plus the penalty edge `e_p`. -/
inductive PinnedEdge (k : ℕ) : Type
  | base (e : NeuralEdge k) | ep
  deriving DecidableEq

/-- Equivalence packaging `PinnedVertex k` as `NeuralVertex k ⊕ Unit`. -/
def pinnedVertexEquiv (k : ℕ) : PinnedVertex k ≃ NeuralVertex k ⊕ Unit where
  toFun | .base v => Sum.inl v | .vp => Sum.inr ()
  invFun | Sum.inl v => .base v | Sum.inr () => .vp
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with v | ⟨⟩ <;> rfl

/-- Equivalence packaging `PinnedEdge k` as `NeuralEdge k ⊕ Unit`. -/
def pinnedEdgeEquiv (k : ℕ) : PinnedEdge k ≃ NeuralEdge k ⊕ Unit where
  toFun | .base e => Sum.inl e | .ep => Sum.inr ()
  invFun | Sum.inl e => .base e | Sum.inr () => .ep
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with e | ⟨⟩ <;> rfl

instance instFintypePinnedVertex (k : ℕ) : Fintype (PinnedVertex k) :=
  Fintype.ofEquiv _ (pinnedVertexEquiv k).symm

instance instFintypePinnedEdge (k : ℕ) : Fintype (PinnedEdge k) :=
  Fintype.ofEquiv _ (pinnedEdgeEquiv k).symm

private lemma sum_pinnedVertex {k : ℕ} {M : Type*} [AddCommMonoid M] (f : PinnedVertex k → M) :
    ∑ v : PinnedVertex k, f v = (∑ v : NeuralVertex k, f (.base v)) + f .vp := by
  rw [Fintype.sum_equiv (pinnedVertexEquiv k) f
    (fun s ↦ match s with | Sum.inl v => f (.base v) | Sum.inr () => f .vp)
    (fun v ↦ by cases v <;> rfl)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]

private lemma sum_pinnedEdge {k : ℕ} {M : Type*} [AddCommMonoid M] (f : PinnedEdge k → M) :
    ∑ e : PinnedEdge k, f e = (∑ e : NeuralEdge k, f (.base e)) + f .ep := by
  rw [Fintype.sum_equiv (pinnedEdgeEquiv k) f
    (fun s ↦ match s with | Sum.inl e => f (.base e) | Sum.inr () => f .ep)
    (fun e ↦ by cases e <;> rfl)]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]

/-- Augmented neural path graph with stubborn vertex `v_p` linked to `v_{a^{(ℓ)}}` via `e_p`. -/
@[expose] def pinnedNeuralGraph (k : ℕ) (ℓ : Fin k) :
    OrientedGraph (PinnedVertex k) (PinnedEdge k) where
  src | .base e => .base ((neuralGraph k).src e) | .ep => .vp
  tgt | .base e => .base ((neuralGraph k).tgt e) | .ep => .base (.va ℓ)

@[simp] theorem pinnedNeuralGraph_src_base (k : ℕ) (ℓ : Fin k) (e : NeuralEdge k) :
    (pinnedNeuralGraph k ℓ).src (.base e) = .base ((neuralGraph k).src e) := by rfl
@[simp] theorem pinnedNeuralGraph_tgt_base (k : ℕ) (ℓ : Fin k) (e : NeuralEdge k) :
    (pinnedNeuralGraph k ℓ).tgt (.base e) = .base ((neuralGraph k).tgt e) := by rfl
@[simp] theorem pinnedNeuralGraph_src_ep (k : ℕ) (ℓ : Fin k) :
    (pinnedNeuralGraph k ℓ).src .ep = .vp := by rfl
@[simp] theorem pinnedNeuralGraph_tgt_ep (k : ℕ) (ℓ : Fin k) :
    (pinnedNeuralGraph k ℓ).tgt .ep = .base (.va ℓ) := by rfl

/-- The augmented pinned neural graph has no self-loops. -/
theorem pinnedNeuralGraph_isLoopless (k : ℕ) (ℓ : Fin k) :
    (pinnedNeuralGraph k ℓ).IsLoopless := by
  rw [OrientedGraph.isLoopless_iff]; intro e h
  cases e with
  | base e₀ =>
      exact (OrientedGraph.isLoopless_iff _).mp (neuralGraph_isLoopless k) e₀
        (PinnedVertex.base.inj h)
  | ep => cases h

/-- Coordinate index type for each vertex stalk of the pinned neural sheaf. -/
abbrev PinnedVertexStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) : PinnedVertex k → Type
  | .base v => VertexStalkIdx widths v | .vp => J

/-- Coordinate index type for each edge stalk of the pinned neural sheaf. -/
abbrev PinnedEdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) : PinnedEdge k → Type
  | .base e => EdgeStalkIdx widths e | .ep => J

instance instFintypePinnedVertexStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) :
    ∀ v : PinnedVertex k, Fintype (PinnedVertexStalkIdx widths ℓ J v)
  | .base v₀ => inferInstanceAs (Fintype (VertexStalkIdx widths v₀))
  | .vp => inferInstanceAs (Fintype J)

instance instDecidableEqPinnedVertexStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) :
    ∀ v : PinnedVertex k, DecidableEq (PinnedVertexStalkIdx widths ℓ J v)
  | .base v₀ => inferInstanceAs (DecidableEq (VertexStalkIdx widths v₀))
  | .vp => inferInstanceAs (DecidableEq J)

instance instFintypePinnedEdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) :
    ∀ e : PinnedEdge k, Fintype (PinnedEdgeStalkIdx widths ℓ J e)
  | .base e₀ => inferInstanceAs (Fintype (EdgeStalkIdx widths e₀))
  | .ep => inferInstanceAs (Fintype J)

instance instDecidableEqPinnedEdgeStalkIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) :
    ∀ e : PinnedEdge k, DecidableEq (PinnedEdgeStalkIdx widths ℓ J e)
  | .base e₀ => inferInstanceAs (DecidableEq (EdgeStalkIdx widths e₀))
  | .ep => inferInstanceAs (DecidableEq J)

/-- Vertex stalks of the pinned neural sheaf. -/
abbrev pinnedVertexStalk {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) (v : PinnedVertex k) : Type :=
  EuclideanSpace ℝ (PinnedVertexStalkIdx widths ℓ J v)

/-- Edge stalks of the pinned neural sheaf. -/
abbrev pinnedEdgeStalk {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) (e : PinnedEdge k) : Type :=
  EuclideanSpace ℝ (PinnedEdgeStalkIdx widths ℓ J e)

/-- Gate-parameterized pinned neural sheaf with penalty strength `γ` on neuron subset `J` at
hidden layer `ℓ`. -/
noncomputable def pinnedGateNeuralSheaf {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths)
    (ℓ : Fin k) (J : Finset (Fin (N.widths ℓ.castSucc.succ))) (γ : ℝ) :
    Sheaf (pinnedNeuralGraph k ℓ) (pinnedVertexStalk N.widths ℓ J)
      (pinnedEdgeStalk N.widths ℓ J) where
  srcMap
    | .base e => (gateNeuralSheaf N s LinearMap.id).srcMap e
    | .ep => (Real.sqrt γ) • LinearMap.id
  tgtMap
    | .base e => (gateNeuralSheaf N s LinearMap.id).tgtMap e
    | .ep => (Real.sqrt γ) • ((pinProj J).toLinearMap.comp projFirstLinear)

/-- Boolean-pattern pinned neural sheaf obtained by specializing `pinnedGateNeuralSheaf`. -/
noncomputable def pinnedNeuralSheaf {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (ℓ : Fin k) (J : Finset (Fin (N.widths ℓ.castSucc.succ))) (γ : ℝ) :
    Sheaf (pinnedNeuralGraph k ℓ) (pinnedVertexStalk N.widths ℓ J)
      (pinnedEdgeStalk N.widths ℓ J) :=
  pinnedGateNeuralSheaf N (boolToGatePattern σ) ℓ J γ

theorem pinnedNeuralSheaf_def {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (ℓ : Fin k) (J : Finset (Fin (N.widths ℓ.castSucc.succ))) (γ : ℝ) :
    pinnedNeuralSheaf N σ ℓ J γ = pinnedGateNeuralSheaf N (boolToGatePattern σ) ℓ J γ := by rfl

section PinnedCoords
variable {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
variable (J : Finset (Fin (widths ℓ.castSucc.succ)))

/-- Restriction of a pinned `0`-cochain to the underlying unpinned neural path graph. -/
noncomputable def pinnedBaseCochain :
    ZeroCochain (pinnedVertexStalk widths ℓ J) →L[ℝ] ZeroCochain (vertexStalk widths) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun v ↦ x (.base v))
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }

@[simp] theorem pinnedBaseCochain_apply (x : ZeroCochain (pinnedVertexStalk widths ℓ J))
    (v : NeuralVertex k) : pinnedBaseCochain widths ℓ J x v = x (.base v) := by rfl

/-- Isometric embedding of `FreeCoords` into `ZeroCochain (pinnedVertexStalk widths ℓ J)`. -/
noncomputable def pinnedFreeInclude :
    FreeCoords widths →ₗᵢ[ℝ] ZeroCochain (pinnedVertexStalk widths ℓ J) where
  toLinearMap :=
    { toFun := fun ω ↦ WithLp.toLp 2 fun | .base v => freeInclude widths ω v | .vp => 0
      map_add' := fun _ _ ↦ by ext v : 1; cases v <;> simp [PiLp.add_apply]
      map_smul' := fun _ _ ↦ by ext v : 1; cases v <;> simp [PiLp.smul_apply] }
  norm_map' ω := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [ZeroCochain.norm_sq_eq_sum, sum_pinnedVertex]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ← ZeroCochain.norm_sq_eq_sum,
      LinearIsometry.norm_map]; simp

@[simp] theorem pinnedFreeInclude_base (ω : FreeCoords widths) (v : NeuralVertex k) :
    pinnedFreeInclude widths ℓ J ω (.base v) = freeInclude widths ω v := by rfl
@[simp] theorem pinnedFreeInclude_vp (ω : FreeCoords widths) :
    pinnedFreeInclude widths ℓ J ω .vp = 0 := by rfl
@[simp] theorem pinnedBaseCochain_pinnedFreeInclude (ω : FreeCoords widths) :
    pinnedBaseCochain widths ℓ J (pinnedFreeInclude widths ℓ J ω) = freeInclude widths ω := by
  ext v; rfl

/-- Orthogonal projection extracting `FreeCoords` from a pinned `0`-cochain. -/
noncomputable def extractPinnedFreeCoords :
    ZeroCochain (pinnedVertexStalk widths ℓ J) →L[ℝ] FreeCoords widths :=
  (extractFreeCoords widths).comp (pinnedBaseCochain widths ℓ J)

@[simp] theorem extractPinnedFreeCoords_apply (x : ZeroCochain (pinnedVertexStalk widths ℓ J)) :
    extractPinnedFreeCoords widths ℓ J x =
      extractFreeCoords widths (pinnedBaseCochain widths ℓ J x) := by rfl
theorem extractPinnedFreeCoords_pinnedFreeInclude (ω : FreeCoords widths) :
    extractPinnedFreeCoords widths ℓ J (pinnedFreeInclude widths ℓ J ω) = ω := by
  simp [extractPinnedFreeCoords]

/-- Subspace of free coordinates inside `ZeroCochain (pinnedVertexStalk widths ℓ J)`. -/
noncomputable def pinnedFreeSubspace :
    Submodule ℝ (ZeroCochain (pinnedVertexStalk widths ℓ J)) :=
  LinearMap.range (pinnedFreeInclude widths ℓ J).toLinearMap

/-- Isometric equivalence between `FreeCoords` and `pinnedFreeSubspace`. -/
noncomputable def pinnedFreeCoordsEquiv :
    FreeCoords widths ≃ₗᵢ[ℝ] pinnedFreeSubspace widths ℓ J :=
  (pinnedFreeInclude widths ℓ J).equivRange

theorem coe_pinnedFreeCoordsEquiv (ω : FreeCoords widths) :
    ((pinnedFreeCoordsEquiv widths ℓ J ω : pinnedFreeSubspace widths ℓ J) :
      ZeroCochain (pinnedVertexStalk widths ℓ J)) = pinnedFreeInclude widths ℓ J ω := by rfl

theorem mem_pinnedFreeSubspace_iff (x : ZeroCochain (pinnedVertexStalk widths ℓ J)) :
    x ∈ pinnedFreeSubspace widths ℓ J ↔
      pinnedBaseCochain widths ℓ J x ∈ freeSubspace widths ∧ x .vp = 0 := by
  constructor
  · rintro ⟨ω, rfl⟩; exact ⟨by simpa using freeInclude_mem_freeSubspace widths ω, rfl⟩
  · rintro ⟨hbase, hvp⟩
    refine ⟨extractFreeCoords widths (pinnedBaseCochain widths ℓ J x), ?_⟩
    have heq := freeSubspace_eq_freeInclude hbase
    ext v : 1; cases v with
    | base v₀ => exact congrArg (fun c : ZeroCochain (vertexStalk widths) ↦ c v₀) heq
    | vp => exact hvp.symm

/-- Boundary `0`-cochain holding input `xIn`, ones blocks, and pinned target `p` at `v_p`. -/
noncomputable def pinnedBoundaryCochain (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (p : EuclideanSpace ℝ J) : ZeroCochain (pinnedVertexStalk widths ℓ J) :=
  WithLp.toLp 2 fun | .base v => boundaryCochain widths xIn v | .vp => p

@[simp] theorem pinnedBoundaryCochain_base (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (p : EuclideanSpace ℝ J) (v : NeuralVertex k) :
    pinnedBoundaryCochain widths ℓ J xIn p (.base v) = boundaryCochain widths xIn v := by rfl
@[simp] theorem pinnedBoundaryCochain_vp (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (p : EuclideanSpace ℝ J) : pinnedBoundaryCochain widths ℓ J xIn p .vp = p := by rfl

/-- Full pinned `0`-cochain embedding `(xIn, p)` together with free state `ω`. -/
noncomputable def pinnedEmbedState (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (p : EuclideanSpace ℝ J) (ω : FreeCoords widths) :
    ZeroCochain (pinnedVertexStalk widths ℓ J) :=
  pinnedBoundaryCochain widths ℓ J xIn p + pinnedFreeInclude widths ℓ J ω

@[simp] theorem pinnedEmbedState_base (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (p : EuclideanSpace ℝ J) (ω : FreeCoords widths) (v : NeuralVertex k) :
    pinnedEmbedState widths ℓ J xIn p ω (.base v) = embedState widths xIn ω v := by
  rw [pinnedEmbedState, PiLp.add_apply, pinnedBoundaryCochain_base, pinnedFreeInclude_base]
  cases v with
  | vx => simp | vz _ => simp | vy => simp
  | va _ => refine PiLp.ext fun i ↦ ?_; cases i <;> simp [PiLp.add_apply]

@[simp] theorem pinnedEmbedState_vp (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (p : EuclideanSpace ℝ J) (ω : FreeCoords widths) :
    pinnedEmbedState widths ℓ J xIn p ω .vp = p := by
  rw [pinnedEmbedState, PiLp.add_apply, pinnedBoundaryCochain_vp, pinnedFreeInclude_vp, add_zero]

@[simp] theorem pinnedBaseCochain_pinnedEmbedState (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (p : EuclideanSpace ℝ J) (ω : FreeCoords widths) :
    pinnedBaseCochain widths ℓ J (pinnedEmbedState widths ℓ J xIn p ω) =
      embedState widths xIn ω := by ext v; simp

theorem extractPinnedFreeCoords_pinnedEmbedState (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (p : EuclideanSpace ℝ J) (ω : FreeCoords widths) :
    extractPinnedFreeCoords widths ℓ J (pinnedEmbedState widths ℓ J xIn p ω) = ω := by simp

theorem starProjection_pinnedFreeSubspace_eq (x : ZeroCochain (pinnedVertexStalk widths ℓ J)) :
    (pinnedFreeSubspace widths ℓ J).starProjection x =
      pinnedFreeInclude widths ℓ J (extractPinnedFreeCoords widths ℓ J x) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    ⟨extractPinnedFreeCoords widths ℓ J x, rfl⟩ ?_
  rw [Submodule.mem_orthogonal]; rintro y ⟨ω, rfl⟩
  change inner ℝ (pinnedFreeInclude widths ℓ J ω)
    (x - pinnedFreeInclude widths ℓ J (extractPinnedFreeCoords widths ℓ J x)) = 0
  rw [ZeroCochain.inner_eq_sum, sum_pinnedVertex]
  simp only [pinnedFreeInclude_base, pinnedFreeInclude_vp, PiLp.sub_apply, inner_zero_left,
    add_zero]
  have horth : pinnedBaseCochain widths ℓ J x -
      freeInclude widths (extractFreeCoords widths (pinnedBaseCochain widths ℓ J x)) ∈
        (freeSubspace widths)ᗮ := by
    rw [← starProjection_freeSubspace_eq]
    exact (freeSubspace widths).sub_starProjection_mem_orthogonal _
  simpa [ZeroCochain.inner_eq_sum] using
    horth (freeInclude widths ω) (freeInclude_mem_freeSubspace widths ω)

end PinnedCoords

/-! ## 2. Exact Discord Identity and Laplacian Action of Pinning -/

section PinnedDiscordAndLaplacian

variable {k : ℕ} (N : ReLUNetwork k) (s : GatePattern N.widths) (σ : ActPattern N.widths)
variable (ℓ : Fin k) (J : Finset (Fin (N.widths ℓ.castSucc.succ))) (γ : ℝ)

theorem coboundary_pinnedGateNeuralSheaf_base
    (x : ZeroCochain (pinnedVertexStalk N.widths ℓ J)) (e : NeuralEdge k) :
    (pinnedGateNeuralSheaf N s ℓ J γ).coboundary x (.base e) =
      (gateNeuralSheaf N s LinearMap.id).coboundary (pinnedBaseCochain N.widths ℓ J x) e := by
  rw [Sheaf.coboundary_apply, Sheaf.coboundary_apply]; rfl

theorem coboundary_pinnedGateNeuralSheaf_ep
    (x : ZeroCochain (pinnedVertexStalk N.widths ℓ J)) :
    (pinnedGateNeuralSheaf N s ℓ J γ).coboundary x .ep =
      Real.sqrt γ • (pinProj J (projFirstLinear (x (.base (.va ℓ)))) - x .vp) := by
  rw [Sheaf.coboundary_apply]
  change (Real.sqrt γ • ((pinProj J).toLinearMap.comp projFirstLinear)) (x (.base (.va ℓ))) -
      (Real.sqrt γ • (LinearMap.id : EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ J)) (x .vp) =
    Real.sqrt γ • (pinProj J (projFirstLinear (x (.base (.va ℓ)))) - x .vp)
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    LinearMap.id_apply, smul_sub]

/-- **Exact discord identity (continuous gates)**: pinning adds `γ * ‖P_J a^{(ℓ)} - p‖²` to the
unpinned sheaf discord. -/
theorem discord_pinnedGateNeuralSheaf_embedState {γ : ℝ} (hγ : 0 ≤ γ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J)
    (ω : FreeCoords N.widths) :
    (pinnedGateNeuralSheaf N s ℓ J γ).discord (pinnedEmbedState N.widths ℓ J xIn p ω) =
      (gateNeuralSheaf N s LinearMap.id).discord (embedState N.widths xIn ω) +
        γ * ‖pinProj J (ω (.ea ℓ)) - p‖ ^ 2 := by
  rw [Sheaf.discord_eq_sum, sum_pinnedEdge, Sheaf.discord_eq_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [coboundary_pinnedGateNeuralSheaf_base, pinnedBaseCochain_pinnedEmbedState]
  · rw [coboundary_pinnedGateNeuralSheaf_ep, pinnedEmbedState_base, pinnedEmbedState_vp,
      embedState_va, projFirstLinear_extVec, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg γ),
      mul_pow, Real.sq_sqrt hγ]

/-- **Exact discord identity**: the pinned neural sheaf discord equals the unpinned neural sheaf
discord plus `γ * ‖P_J a^{(ℓ)} - p‖²`. -/
theorem discord_pinnedNeuralSheaf_embedState {γ : ℝ} (hγ : 0 ≤ γ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J)
    (ω : FreeCoords N.widths) :
    (pinnedNeuralSheaf N σ ℓ J γ).discord (pinnedEmbedState N.widths ℓ J xIn p ω) =
      (neuralSheaf N σ LinearMap.id).discord (embedState N.widths xIn ω) +
        γ * ‖pinProj J (ω (.ea ℓ)) - p‖ ^ 2 := by
  rw [pinnedNeuralSheaf_def, discord_pinnedGateNeuralSheaf_embedState N _ ℓ J hγ,
    gateNeuralSheaf_boolToGatePattern]

/-- Vertexwise Laplacian action of `pinnedGateNeuralSheaf` on any base vertex `v`: only `v = va ℓ`
receives the pinning pull `extVec (γ • P_J^* (P_J (projFirst x_{va ℓ}) - x_{vp})) 0`. -/
theorem laplacian_pinnedGateNeuralSheaf_base {γ : ℝ} (hγ : 0 ≤ γ)
    (x : ZeroCochain (pinnedVertexStalk N.widths ℓ J)) (v : NeuralVertex k) :
    (pinnedGateNeuralSheaf N s ℓ J γ).laplacian x (.base v) =
      (gateNeuralSheaf N s LinearMap.id).laplacian (pinnedBaseCochain N.widths ℓ J x) v +
        if h : v = .va ℓ then
          h ▸ extVec (γ • (pinProj J).adjoint
            (pinProj J (projFirstLinear (x (.base (.va ℓ)))) - x .vp)) 0
        else 0 := by
  refine ext_inner_left ℝ fun u ↦ ?_
  let sxP : ZeroCochain (pinnedVertexStalk N.widths ℓ J) :=
    WithLp.toLp 2 (Pi.single (PinnedVertex.base v) u)
  let sxB : ZeroCochain (vertexStalk N.widths) := WithLp.toLp 2 (Pi.single v u)
  have hbase : pinnedBaseCochain N.widths ℓ J sxP = sxB := by
    ext w; by_cases hw : w = v
    · subst hw; simp [sxP, sxB]
    · simp [sxP, sxB, hw]
  have hL : inner ℝ u ((pinnedGateNeuralSheaf N s ℓ J γ).laplacian x (.base v)) =
      inner ℝ sxP ((pinnedGateNeuralSheaf N s ℓ J γ).laplacian x) := by
    conv_rhs => rw [ZeroCochain.inner_eq_sum]
    rw [Finset.sum_eq_single (PinnedVertex.base v)
      (fun w _ hw ↦ by rw [show sxP w = 0 by simp [sxP, hw], inner_zero_left])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [sxP]
  have hB : inner ℝ u ((gateNeuralSheaf N s LinearMap.id).laplacian
        (pinnedBaseCochain N.widths ℓ J x) v) =
      inner ℝ sxB ((gateNeuralSheaf N s LinearMap.id).laplacian
        (pinnedBaseCochain N.widths ℓ J x)) := by
    conv_rhs => rw [ZeroCochain.inner_eq_sum]
    rw [Finset.sum_eq_single v
      (fun w _ hw ↦ by rw [show sxB w = 0 by simp [sxB, hw], inner_zero_left])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [sxB]
  rw [hL, Sheaf.inner_laplacian_right, OneCochain.inner_eq_sum, sum_pinnedEdge, inner_add_right,
    hB, Sheaf.inner_laplacian_right, OneCochain.inner_eq_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [coboundary_pinnedGateNeuralSheaf_base, coboundary_pinnedGateNeuralSheaf_base, hbase]
  · rw [coboundary_pinnedGateNeuralSheaf_ep, coboundary_pinnedGateNeuralSheaf_ep]
    have hvp0 : sxP .vp = 0 := by simp [sxP]
    rw [hvp0, sub_zero]
    by_cases hv : v = .va ℓ
    · subst hv; simp only [↓reduceDIte, sxP, Pi.single_eq_same]
      rw [← PiLp.inner_apply, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        ← mul_assoc, Real.mul_self_sqrt hγ, ← ContinuousLinearMap.adjoint_inner_right,
        ← inner_smul_right]
      change inner ℝ (projFirstLinear.toContinuousLinearMap u) _ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, projFirstLinear_adjoint_apply]
    · have hne : (PinnedVertex.base (.va ℓ) : PinnedVertex k) ≠ .base v := fun h ↦
        hv (PinnedVertex.base.inj h).symm
      have hva0 : sxP (.base (.va ℓ)) = 0 := by simp [sxP, hne]
      simp [hv, hva0]

/-- Exact Laplacian action of `pinnedNeuralSheaf` at vertex `v_{a^{(ℓ)}}`. -/
theorem laplacian_pinnedNeuralSheaf_embedState_va {γ : ℝ} (hγ : 0 ≤ γ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J)
    (ω : FreeCoords N.widths) :
    (pinnedNeuralSheaf N σ ℓ J γ).laplacian (pinnedEmbedState N.widths ℓ J xIn p ω)
        (.base (.va ℓ)) =
      (neuralSheaf N σ LinearMap.id).laplacian (embedState N.widths xIn ω) (.va ℓ) +
        extVec (γ • (pinProj J).adjoint (pinProj J (ω (.ea ℓ)) - p)) 0 := by
  rw [pinnedNeuralSheaf_def, laplacian_pinnedGateNeuralSheaf_base N _ ℓ J hγ]
  simp [gateNeuralSheaf_boolToGatePattern]

/-- Exact Laplacian invariance of `pinnedNeuralSheaf` at every base vertex `v ≠ v_{a^{(ℓ)}}`. -/
theorem laplacian_pinnedNeuralSheaf_embedState_of_ne {γ : ℝ} (hγ : 0 ≤ γ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J)
    (ω : FreeCoords N.widths) {v : NeuralVertex k} (hv : v ≠ .va ℓ) :
    (pinnedNeuralSheaf N σ ℓ J γ).laplacian (pinnedEmbedState N.widths ℓ J xIn p ω) (.base v) =
      (neuralSheaf N σ LinearMap.id).laplacian (embedState N.widths xIn ω) v := by
  rw [pinnedNeuralSheaf_def, laplacian_pinnedGateNeuralSheaf_base N _ ℓ J hγ]
  simp [hv, gateNeuralSheaf_boolToGatePattern]

/-- Free-coordinate Laplacian at `.ea ℓ` receives the exact penalty term
`γ • P_J^* (P_J (ω (.ea ℓ)) - p)`. -/
theorem extractPinnedFreeCoords_laplacian_ea {γ : ℝ} (hγ : 0 ≤ γ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J)
    (ω : FreeCoords N.widths) :
    extractPinnedFreeCoords N.widths ℓ J
        ((pinnedNeuralSheaf N σ ℓ J γ).laplacian (pinnedEmbedState N.widths ℓ J xIn p ω))
        (.ea ℓ) =
      extractFreeCoords N.widths
        ((neuralSheaf N σ LinearMap.id).laplacian (embedState N.widths xIn ω)) (.ea ℓ) +
        γ • (pinProj J).adjoint (pinProj J (ω (.ea ℓ)) - p) := by
  simp [laplacian_pinnedNeuralSheaf_embedState_va N σ ℓ J hγ]

/-- Every free coordinate other than `.ea ℓ` has the exact same Laplacian action as in the unpinned
neural sheaf. -/
theorem extractPinnedFreeCoords_laplacian_of_ne {γ : ℝ} (hγ : 0 ≤ γ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J)
    (ω : FreeCoords N.widths) {e : NeuralEdge k} (he : e ≠ .ea ℓ) :
    extractPinnedFreeCoords N.widths ℓ J
        ((pinnedNeuralSheaf N σ ℓ J γ).laplacian (pinnedEmbedState N.widths ℓ J xIn p ω)) e =
      extractFreeCoords N.widths
        ((neuralSheaf N σ LinearMap.id).laplacian (embedState N.widths xIn ω)) e := by
  cases e with
  | ew m =>
      simp [laplacian_pinnedNeuralSheaf_embedState_of_ne N σ ℓ J hγ xIn p ω
        (show (NeuralVertex.vz m : NeuralVertex k) ≠ .va ℓ by intro h; cases h)]
  | ea m =>
      simp [laplacian_pinnedNeuralSheaf_embedState_of_ne N σ ℓ J hγ xIn p ω
        (show (NeuralVertex.va m : NeuralVertex k) ≠ .va ℓ from fun h ↦
          he (by rw [NeuralVertex.va.inj h]))]
  | ey =>
      simp [laplacian_pinnedNeuralSheaf_embedState_of_ne N σ ℓ J hγ xIn p ω
        (show (NeuralVertex.vy : NeuralVertex k) ≠ .va ℓ by intro h; cases h)]

end PinnedDiscordAndLaplacian

/-! ## 3. Well-Posedness, Soft-Pinned Equilibrium, and Hard-Pinning Limit -/

section SoftAndHardPinning

variable {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
variable (ℓ : Fin k) (J : Finset (Fin (N.widths ℓ.castSucc.succ)))

/-- Relative zeroth cohomology vanishes for the pinned neural sheaf for every `γ : ℝ`. -/
theorem subspaceRelativeCohomologyZero_pinnedNeuralSheaf (γ : ℝ) :
    (pinnedNeuralSheaf N σ ℓ J γ).SubspaceRelativeCohomologyZero
      (pinnedFreeSubspace N.widths ℓ J) := by
  rw [Sheaf.subspaceRelativeCohomologyZero_iff]; intro x hx hδ
  rw [mem_pinnedFreeSubspace_iff] at hx
  have hδbase : (neuralSheaf N σ LinearMap.id).coboundary (pinnedBaseCochain N.widths ℓ J x) = 0 :=
    by
      ext e : 1
      have he := congrArg (fun c : OneCochain (pinnedEdgeStalk N.widths ℓ J) ↦ c (.base e)) hδ
      rwa [pinnedNeuralSheaf_def, coboundary_pinnedGateNeuralSheaf_base,
        gateNeuralSheaf_boolToGatePattern, PiLp.zero_apply] at he
  have hbase0 : pinnedBaseCochain N.widths ℓ J x = 0 :=
    (Sheaf.subspaceRelativeCohomologyZero_iff _ _).mp
      (subspaceRelativeCohomologyZero_neuralSheaf N σ) _ hx.1 hδbase
  ext v : 1; cases v with
  | base v₀ => exact congrArg (fun c : ZeroCochain (vertexStalk N.widths) ↦ c v₀) hbase0
  | vp => exact hx.2

/-- Quadratic form decomposition of the pinned restricted Laplacian:
`L_pin(γ) = L_free + γ P_J^* P_J`. -/
theorem inner_pinnedRestrictedLaplacian_eq {γ : ℝ} (hγ : 0 ≤ γ) (ω : FreeCoords N.widths) :
    inner ℝ (pinnedFreeCoordsEquiv N.widths ℓ J ω)
        ((pinnedNeuralSheaf N σ ℓ J γ).restrictedLaplacianOp (pinnedFreeSubspace N.widths ℓ J)
          (pinnedFreeCoordsEquiv N.widths ℓ J ω)) =
      inner ℝ (freeCoordsEquiv N.widths ω)
        ((neuralSheaf N σ LinearMap.id).restrictedLaplacianOp (freeSubspace N.widths)
          (freeCoordsEquiv N.widths ω)) +
      γ * ‖pinProj J (ω (.ea ℓ))‖ ^ 2 := by
  rw [Sheaf.inner_restrictedLaplacianOp_self, Sheaf.inner_restrictedLaplacianOp_self,
    coe_pinnedFreeCoordsEquiv, coe_freeCoordsEquiv, Sheaf.discord_eq_sum, sum_pinnedEdge,
    Sheaf.discord_eq_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [pinnedNeuralSheaf_def, coboundary_pinnedGateNeuralSheaf_base,
      gateNeuralSheaf_boolToGatePattern, pinnedBaseCochain_pinnedFreeInclude]
  · rw [pinnedNeuralSheaf_def, coboundary_pinnedGateNeuralSheaf_ep, pinnedFreeInclude_base,
      pinnedFreeInclude_vp, sub_zero, freeInclude_va, projFirstLinear_extVec, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg γ), mul_pow, Real.sq_sqrt hγ]

/-- Strict positive definiteness of the pinned restricted Laplacian for all `γ ≥ 0`. -/
theorem inner_pinnedRestrictedLaplacian_pos {γ : ℝ} (hγ : 0 ≤ γ) {ω : FreeCoords N.widths}
    (hω : ω ≠ 0) :
    0 < inner ℝ (pinnedFreeCoordsEquiv N.widths ℓ J ω)
      ((pinnedNeuralSheaf N σ ℓ J γ).restrictedLaplacianOp (pinnedFreeSubspace N.widths ℓ J)
        (pinnedFreeCoordsEquiv N.widths ℓ J ω)) := by
  obtain ⟨μ, hμ, hcoerc⟩ := (neuralSheaf N σ LinearMap.id).exists_pos_inner_restrictedLaplacianOp
    (freeSubspace N.widths) (subspaceRelativeCohomologyZero_neuralSheaf N σ)
  have h1 := hcoerc (freeCoordsEquiv N.widths ω)
  rw [LinearIsometryEquiv.norm_map] at h1
  have hpos : 0 < μ * ‖ω‖ ^ 2 := mul_pos hμ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hω))
  rw [inner_pinnedRestrictedLaplacian_eq N σ ℓ J hγ ω]
  nlinarith [mul_nonneg hγ (sq_nonneg ‖pinProj J (ω (.ea ℓ))‖)]

/-- Free coordinates of the unique soft-pinned harmonic extension `ω_pin(γ)`. -/
noncomputable def softPinnedFreeCoords (γ : ℝ) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (p : EuclideanSpace ℝ J) : FreeCoords N.widths :=
  extractPinnedFreeCoords N.widths ℓ J
    ((pinnedNeuralSheaf N σ ℓ J γ).subspaceHarmonicExtension (pinnedFreeSubspace N.widths ℓ J)
      (pinnedBoundaryCochain N.widths ℓ J xIn p))

theorem pinnedEmbedState_softPinnedFreeCoords (γ : ℝ) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (p : EuclideanSpace ℝ J) :
    pinnedEmbedState N.widths ℓ J xIn p (softPinnedFreeCoords N σ ℓ J γ xIn p) =
      (pinnedNeuralSheaf N σ ℓ J γ).subspaceHarmonicExtension (pinnedFreeSubspace N.widths ℓ J)
        (pinnedBoundaryCochain N.widths ℓ J xIn p) := by
  let x := (pinnedNeuralSheaf N σ ℓ J γ).subspaceHarmonicExtension
    (pinnedFreeSubspace N.widths ℓ J) (pinnedBoundaryCochain N.widths ℓ J xIn p)
  rcases ((Sheaf.isSubspaceHarmonicExtension_def _ _ _ _).mp
    ((pinnedNeuralSheaf N σ ℓ J γ).isSubspaceHarmonicExtension_subspaceHarmonicExtension
      (pinnedFreeSubspace N.widths ℓ J) (pinnedBoundaryCochain N.widths ℓ J xIn p))).1 with ⟨ω, hω⟩
  have hω' : pinnedFreeInclude N.widths ℓ J ω = x - pinnedBoundaryCochain N.widths ℓ J xIn p := hω
  have hx : x = pinnedEmbedState N.widths ℓ J xIn p ω := by rw [pinnedEmbedState, hω']; abel
  have hsoft : softPinnedFreeCoords N σ ℓ J γ xIn p = ω := by
    rw [softPinnedFreeCoords]; change extractPinnedFreeCoords N.widths ℓ J x = ω
    rw [hx, extractPinnedFreeCoords_pinnedEmbedState]
  rw [hsoft, ← hx]

/-- `pinnedEmbedState xIn p (softPinnedFreeCoords ...)` is the unique `pinnedFreeSubspace`-harmonic
extension of the pinned boundary data. -/
theorem isSubspaceHarmonicExtension_softPinnedFreeCoords (γ : ℝ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J) :
    (pinnedNeuralSheaf N σ ℓ J γ).IsSubspaceHarmonicExtension (pinnedFreeSubspace N.widths ℓ J)
      (pinnedBoundaryCochain N.widths ℓ J xIn p)
      (pinnedEmbedState N.widths ℓ J xIn p (softPinnedFreeCoords N σ ℓ J γ xIn p)) := by
  rw [pinnedEmbedState_softPinnedFreeCoords]
  exact (pinnedNeuralSheaf N σ ℓ J γ).isSubspaceHarmonicExtension_subspaceHarmonicExtension _ _

/-- Existence and uniqueness of the soft-pinned free equilibrium for every `γ : ℝ`. -/
theorem existsUnique_softPinnedFreeCoords (γ : ℝ) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (p : EuclideanSpace ℝ J) :
    ∃! ω : FreeCoords N.widths,
      (pinnedNeuralSheaf N σ ℓ J γ).IsSubspaceHarmonicExtension (pinnedFreeSubspace N.widths ℓ J)
        (pinnedBoundaryCochain N.widths ℓ J xIn p)
        (pinnedEmbedState N.widths ℓ J xIn p ω) := by
  refine ⟨softPinnedFreeCoords N σ ℓ J γ xIn p,
    isSubspaceHarmonicExtension_softPinnedFreeCoords N σ ℓ J γ xIn p, fun ω hω ↦ ?_⟩
  have heq := (pinnedNeuralSheaf N σ ℓ J γ).unique_isSubspaceHarmonicExtension
    (pinnedFreeSubspace N.widths ℓ J) (subspaceRelativeCohomologyZero_pinnedNeuralSheaf N σ ℓ J γ)
    hω
  rw [← pinnedEmbedState_softPinnedFreeCoords] at heq
  simpa using congrArg (extractPinnedFreeCoords N.widths ℓ J) heq

/-- Optimality of `softPinnedFreeCoords`: it minimizes the penalized discord over all `ω`. -/
theorem softPinnedFreeCoords_isMin {γ : ℝ} (hγ : 0 ≤ γ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J)
    (ω : FreeCoords N.widths) :
    (neuralSheaf N σ LinearMap.id).discord
        (embedState N.widths xIn (softPinnedFreeCoords N σ ℓ J γ xIn p)) +
      γ * ‖pinProj J (softPinnedFreeCoords N σ ℓ J γ xIn p (.ea ℓ)) - p‖ ^ 2 ≤
    (neuralSheaf N σ LinearMap.id).discord (embedState N.widths xIn ω) +
      γ * ‖pinProj J (ω (.ea ℓ)) - p‖ ^ 2 := by
  rw [← discord_pinnedNeuralSheaf_embedState N σ ℓ J hγ,
    ← discord_pinnedNeuralSheaf_embedState N σ ℓ J hγ]
  have hmin := ((pinnedNeuralSheaf N σ ℓ J γ).isSubspaceHarmonicExtension_iff_isMinOn_discord
    (pinnedFreeSubspace N.widths ℓ J) (pinnedBoundaryCochain N.widths ℓ J xIn p)
    (pinnedEmbedState N.widths ℓ J xIn p (softPinnedFreeCoords N σ ℓ J γ xIn p))).mp
    (isSubspaceHarmonicExtension_softPinnedFreeCoords N σ ℓ J γ xIn p)
  exact hmin.2 (by
    change pinnedEmbedState N.widths ℓ J xIn p ω - pinnedBoundaryCochain N.widths ℓ J xIn p ∈
      pinnedFreeSubspace N.widths ℓ J
    rw [pinnedEmbedState, add_sub_cancel_left]; exact ⟨ω, rfl⟩)

/-- Canonical lift placing `P_J^* u` at free coordinate `.ea ℓ` and `0` elsewhere. -/
noncomputable def pinLiftCoords {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) (u : EuclideanSpace ℝ J) : FreeCoords widths :=
  mkFreeCoords (fun _ ↦ 0) (fun m ↦ if h : m = ℓ then h ▸ (pinProj J).adjoint u else 0) 0

@[simp] theorem pinLiftCoords_ea_self {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) (u : EuclideanSpace ℝ J) :
    pinLiftCoords widths ℓ J u (.ea ℓ) = (pinProj J).adjoint u := by simp [pinLiftCoords]

@[simp] theorem norm_pinLiftCoords {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) (u : EuclideanSpace ℝ J) :
    ‖pinLiftCoords widths ℓ J u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [OneCochain.norm_sq_eq_sum, sum_neuralEdge]
  simp only [pinLiftCoords, mkFreeCoords_ew, mkFreeCoords_ea, mkFreeCoords_ey, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single ℓ (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- Subspace of free `0`-cochains whose pinned coordinates at `v_{a^{(ℓ)}}` vanish. -/
noncomputable def hardPinFreeSubspace {k : ℕ} (widths : Fin (k + 2) → ℕ) (ℓ : Fin k)
    (J : Finset (Fin (widths ℓ.castSucc.succ))) :
    Submodule ℝ (ZeroCochain (vertexStalk widths)) :=
  freeSubspace widths ⊓
    LinearMap.ker (((pinProj J).comp (freeACLM widths ℓ)).comp (extractFreeCoords widths) :
      ZeroCochain (vertexStalk widths) →ₗ[ℝ] EuclideanSpace ℝ J)

theorem mem_hardPinFreeSubspace_iff {k : ℕ} {widths : Fin (k + 2) → ℕ} {ℓ : Fin k}
    {J : Finset (Fin (widths ℓ.castSucc.succ))} (x : ZeroCochain (vertexStalk widths)) :
    x ∈ hardPinFreeSubspace widths ℓ J ↔
      x ∈ freeSubspace widths ∧ pinProj J (projFirstLinear (x (.va ℓ))) = 0 := by
  simp [hardPinFreeSubspace, LinearMap.mem_ker]

theorem subspaceRelativeCohomologyZero_hardPin :
    (neuralSheaf N σ LinearMap.id).SubspaceRelativeCohomologyZero
      (hardPinFreeSubspace N.widths ℓ J) := by
  rw [Sheaf.subspaceRelativeCohomologyZero_iff]; intro x hx hδ
  exact (Sheaf.subspaceRelativeCohomologyZero_iff _ _).mp
    (subspaceRelativeCohomologyZero_neuralSheaf N σ) x ((mem_hardPinFreeSubspace_iff x).mp hx).1 hδ

/-- Free coordinates of the unique hard-pinned harmonic extension `ω_hard` minimizing unpinned
discord subject to `P_J a^{(ℓ)} = p`. -/
noncomputable def hardPinnedFreeCoords (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (p : EuclideanSpace ℝ J) : FreeCoords N.widths :=
  extractFreeCoords N.widths
    ((neuralSheaf N σ LinearMap.id).subspaceHarmonicExtension (hardPinFreeSubspace N.widths ℓ J)
      (embedState N.widths xIn (pinLiftCoords N.widths ℓ J p)))

theorem embedState_hardPinnedFreeCoords (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (p : EuclideanSpace ℝ J) :
    embedState N.widths xIn (hardPinnedFreeCoords N σ ℓ J xIn p) =
      (neuralSheaf N σ LinearMap.id).subspaceHarmonicExtension (hardPinFreeSubspace N.widths ℓ J)
        (embedState N.widths xIn (pinLiftCoords N.widths ℓ J p)) := by
  let u := embedState N.widths xIn (pinLiftCoords N.widths ℓ J p)
  let x := (neuralSheaf N σ LinearMap.id).subspaceHarmonicExtension
    (hardPinFreeSubspace N.widths ℓ J) u
  have hmem := ((Sheaf.isSubspaceHarmonicExtension_def _ _ _ _).mp
    ((neuralSheaf N σ LinearMap.id).isSubspaceHarmonicExtension_subspaceHarmonicExtension
      (hardPinFreeSubspace N.widths ℓ J) u)).1
  let δ := extractFreeCoords N.widths (x - u)
  have hδ : freeInclude N.widths δ = x - u :=
    freeSubspace_eq_freeInclude ((mem_hardPinFreeSubspace_iff _).mp hmem).1
  have hx : x = embedState N.widths xIn (pinLiftCoords N.widths ℓ J p + δ) := by
    rw [← embedState_add_freeInclude, hδ]; abel
  have hhard : hardPinnedFreeCoords N σ ℓ J xIn p = pinLiftCoords N.widths ℓ J p + δ := by
    rw [hardPinnedFreeCoords]; change extractFreeCoords N.widths x = _
    rw [hx, extractFreeCoords_embedState]
  rw [hhard, ← hx]

/-- The hard-pinned equilibrium satisfies the exact constraint `P_J a^{(ℓ)} = p`. -/
@[simp] theorem pinProj_hardPinnedFreeCoords (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (p : EuclideanSpace ℝ J) :
    pinProj J (hardPinnedFreeCoords N σ ℓ J xIn p (.ea ℓ)) = p := by
  have hmem := ((Sheaf.isSubspaceHarmonicExtension_def _ _ _ _).mp
    ((neuralSheaf N σ LinearMap.id).isSubspaceHarmonicExtension_subspaceHarmonicExtension
      (hardPinFreeSubspace N.widths ℓ J)
      (embedState N.widths xIn (pinLiftCoords N.widths ℓ J p)))).1
  rw [← embedState_hardPinnedFreeCoords] at hmem
  have h0 := ((mem_hardPinFreeSubspace_iff _).mp hmem).2
  simp only [PiLp.sub_apply, embedState_va, map_sub, projFirstLinear_extVec,
    pinLiftCoords_ea_self, pinProj_adjoint_self_apply, sub_eq_zero] at h0
  exact h0

/-- Variational characterization: `hardPinnedFreeCoords` is the unique minimizer of unpinned
discord on `{ω | P_J (ω (.ea ℓ)) = p}`. -/
theorem hardPinnedFreeCoords_isMin (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (p : EuclideanSpace ℝ J) {ω : FreeCoords N.widths} (hω : pinProj J (ω (.ea ℓ)) = p) :
    (neuralSheaf N σ LinearMap.id).discord
        (embedState N.widths xIn (hardPinnedFreeCoords N σ ℓ J xIn p)) ≤
      (neuralSheaf N σ LinearMap.id).discord (embedState N.widths xIn ω) := by
  let u := embedState N.widths xIn (pinLiftCoords N.widths ℓ J p)
  rw [embedState_hardPinnedFreeCoords]
  have hmin := ((neuralSheaf N σ LinearMap.id).isSubspaceHarmonicExtension_iff_isMinOn_discord
    (hardPinFreeSubspace N.widths ℓ J) u
    ((neuralSheaf N σ LinearMap.id).subspaceHarmonicExtension
      (hardPinFreeSubspace N.widths ℓ J) u)).mp
    ((neuralSheaf N σ LinearMap.id).isSubspaceHarmonicExtension_subspaceHarmonicExtension _ _)
  refine hmin.2 ?_
  rw [Set.mem_ofPred_eq, mem_hardPinFreeSubspace_iff]
  exact ⟨by rw [embedState_sub_embedState]; exact freeInclude_mem_freeSubspace _ _,
    by simp [u, PiLp.sub_apply, hω]⟩

private lemma discord_add_expand {F : Sheaf (neuralGraph k) (vertexStalk N.widths)
    (edgeStalk N.widths)} (x v : ZeroCochain (vertexStalk N.widths)) :
    F.discord (x + v) = F.discord x + 2 * inner ℝ (F.laplacian x) v + F.discord v := by
  rw [← F.inner_laplacian_self, ← F.inner_laplacian_self x, ← F.inner_laplacian_self v, map_add,
    inner_add_left, inner_add_right, inner_add_right, ← F.isSymmetric_laplacian.apply_clm x v,
    real_inner_comm v (F.laplacian x)]; ring

/-- Quantitative `O(1/γ)` penalty-error and `O(1/√γ)` state-error bounds comparing
`softPinnedFreeCoords` to `hardPinnedFreeCoords`. -/
theorem norm_softPinned_sub_hardPinned_bounds (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (p : EuclideanSpace ℝ J) :
    ∃ C > 0, ∀ {γ : ℝ}, 0 < γ →
      ‖pinProj J (softPinnedFreeCoords N σ ℓ J γ xIn p (.ea ℓ)) - p‖ ≤ C / γ ∧
      ‖softPinnedFreeCoords N σ ℓ J γ xIn p - hardPinnedFreeCoords N σ ℓ J xIn p‖ ^ 2 ≤
        C / γ := by
  let F := neuralSheaf N σ LinearMap.id
  let ωH := hardPinnedFreeCoords N σ ℓ J xIn p
  let xH := embedState N.widths xIn ωH
  obtain ⟨μ, hμ, hcoerc⟩ := F.exists_pos_inner_restrictedLaplacianOp (freeSubspace N.widths)
    (subspaceRelativeCohomologyZero_neuralSheaf N σ)
  let M : ℝ := ‖F.laplacian xH‖
  let C : ℝ := max (2 * M + 1) (4 * M ^ 2 / μ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * M + 1) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {γ} hγ ↦ ?_⟩
  let ωγ := softPinnedFreeCoords N σ ℓ J γ xIn p
  let d := ωγ - ωH
  let rVec := pinLiftCoords N.widths ℓ J (pinProj J (ωγ (.ea ℓ)) - p)
  let hVec := d - rVec
  have hpin_d : pinProj J (d (.ea ℓ)) = pinProj J (ωγ (.ea ℓ)) - p := by
    simp [d, PiLp.sub_apply, ωH]
  have hh_mem : freeInclude N.widths hVec ∈ hardPinFreeSubspace N.widths ℓ J := by
    rw [mem_hardPinFreeSubspace_iff]
    exact ⟨freeInclude_mem_freeSubspace _ _, by simp [hVec, rVec, PiLp.sub_apply, hpin_d]⟩
  have hperp : inner ℝ (F.laplacian xH) (freeInclude N.widths hVec) = 0 := by
    have hhar := ((Sheaf.isSubspaceHarmonicExtension_def _ _ _ _).mp
      (F.isSubspaceHarmonicExtension_subspaceHarmonicExtension
        (hardPinFreeSubspace N.widths ℓ J)
        (embedState N.widths xIn (pinLiftCoords N.widths ℓ J p)))).2
    rw [← embedState_hardPinnedFreeCoords] at hhar
    have hmem_orth : F.laplacian xH ∈ (hardPinFreeSubspace N.widths ℓ J)ᗮ := by
      rw [← Submodule.ker_starProjection]
      exact hhar
    exact inner_eq_zero_symm.mp (hmem_orth _ hh_mem)
  have hxγ_eq : embedState N.widths xIn ωγ = xH + freeInclude N.widths d := by
    rw [embedState_add_freeInclude]; simp [d]
  have hopt := softPinnedFreeCoords_isMin N σ ℓ J hγ.le xIn p ωH
  simp only [ωH, pinProj_hardPinnedFreeCoords, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero] at hopt
  have hexp : F.discord (embedState N.widths xIn ωγ) =
      F.discord xH + 2 * inner ℝ (F.laplacian xH) (freeInclude N.widths rVec) +
        F.discord (freeInclude N.widths d) := by
    rw [hxγ_eq, discord_add_expand, show d = hVec + rVec by simp [hVec], map_add, inner_add_right,
      hperp, zero_add]
  have hcs : -inner ℝ (F.laplacian xH) (freeInclude N.widths rVec) ≤
      M * ‖pinProj J (ωγ (.ea ℓ)) - p‖ :=
    (neg_le_abs _).trans <| (abs_real_inner_le_norm _ _).trans <| by
      rw [LinearIsometry.norm_map, norm_pinLiftCoords]
  have hmain : F.discord (freeInclude N.widths d) + γ * ‖pinProj J (ωγ (.ea ℓ)) - p‖ ^ 2 ≤
      2 * M * ‖pinProj J (ωγ (.ea ℓ)) - p‖ := by linarith
  have hpen : ‖pinProj J (ωγ (.ea ℓ)) - p‖ ≤ 2 * M / γ := by
    have hq : γ * ‖pinProj J (ωγ (.ea ℓ)) - p‖ ^ 2 ≤ 2 * M * ‖pinProj J (ωγ (.ea ℓ)) - p‖ := by
      linarith [F.discord_nonneg (freeInclude N.widths d)]
    by_cases hr0 : ‖pinProj J (ωγ (.ea ℓ)) - p‖ = 0
    · rw [hr0]; positivity
    · rw [le_div_iff₀ hγ]
      exact le_of_mul_le_mul_left (by linarith :
        ‖pinProj J (ωγ (.ea ℓ)) - p‖ * (‖pinProj J (ωγ (.ea ℓ)) - p‖ * γ) ≤
          ‖pinProj J (ωγ (.ea ℓ)) - p‖ * (2 * M))
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0))
  have hd_bound : ‖d‖ ^ 2 ≤ 4 * M ^ 2 / μ / γ := by
    have hco := hcoerc (freeCoordsEquiv N.widths d)
    rw [LinearIsometryEquiv.norm_map, Sheaf.inner_restrictedLaplacianOp_self,
      coe_freeCoordsEquiv] at hco
    have hdisc : μ * ‖d‖ ^ 2 ≤ 2 * M * (2 * M / γ) :=
      (by nlinarith [sq_nonneg ‖pinProj J (ωγ (.ea ℓ)) - p‖] :
        μ * ‖d‖ ^ 2 ≤ 2 * M * ‖pinProj J (ωγ (.ea ℓ)) - p‖).trans
        (mul_le_mul_of_nonneg_left hpen (by positivity))
    rw [le_div_iff₀ hγ, le_div_iff₀ hμ]
    have hmul := mul_le_mul_of_nonneg_right hdisc hγ.le
    have hsimp : 2 * M * (2 * M / γ) * γ = 4 * M ^ 2 := by field_simp [hγ.ne']; ring
    linarith
  exact ⟨hpen.trans (div_le_div_of_nonneg_right
      ((by linarith : 2 * M ≤ 2 * M + 1).trans (le_max_left _ _)) hγ.le),
    hd_bound.trans (div_le_div_of_nonneg_right
      ((by linarith : 4 * M ^ 2 / μ ≤ 4 * M ^ 2 / μ + 1).trans (le_max_right _ _)) hγ.le)⟩

/-- **Hard-pinning constraint satisfaction**: `‖P_J (ω_pin(γ)_{a^{(ℓ)}}) - p‖ → 0` as `γ → +∞`. -/
theorem tendsto_pinProj_softPinned_sub_target (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (p : EuclideanSpace ℝ J) :
    Tendsto (fun γ ↦ ‖pinProj J (softPinnedFreeCoords N σ ℓ J γ xIn p (.ea ℓ)) - p‖)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := norm_softPinned_sub_hardPinned_bounds N σ ℓ J xIn p
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun γ hγ ↦ (hC hγ).1)

/-- **Hard-pinning limit**: as `γ → +∞`, the soft-pinned equilibrium `ω_pin(γ)` converges to the
hard-pinned harmonic extension `ω_hard`. -/
theorem tendsto_softPinnedFreeCoords_hardPinned (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (p : EuclideanSpace ℝ J) :
    Tendsto (fun γ ↦ softPinnedFreeCoords N σ ℓ J γ xIn p)
      atTop (𝓝 (hardPinnedFreeCoords N σ ℓ J xIn p)) := by
  obtain ⟨C, _, hC⟩ := norm_softPinned_sub_hardPinned_bounds N σ ℓ J xIn p
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun γ : ℝ ↦
      ‖softPinnedFreeCoords N σ ℓ J γ xIn p - hardPinnedFreeCoords N σ ℓ J xIn p‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun γ hγ ↦ (hC hγ).2)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun γ ↦ Real.sqrt_sq (norm_nonneg _)

end SoftAndHardPinning

/-! ## 4. Bidirectional Propagation and Partial Clamping Witnesses -/

section ConcreteWitnesses

/-- Scalar `1`-hidden-layer ReLU network with widths `[1, 1, 1]`, unit weights, and zero biases. -/
noncomputable abbrev pinningWitnessNet : ReLUNetwork 1 where
  widths := fun _ ↦ 1
  weights _ := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  biases _ := 0

/-- All-active Boolean activation pattern on `pinningWitnessNet`. -/
def allActivePattern : ActPattern pinningWitnessNet.widths := fun _ _ ↦ true

private noncomputable def mk1DCoords (z₁ a₁ z₂ yHat : ℝ) : FreeCoords pinningWitnessNet.widths :=
  mkFreeCoords (fun | ⟨0, _⟩ => WithLp.toLp 2 (fun _ ↦ z₁) | ⟨1, _⟩ => WithLp.toLp 2 (fun _ ↦ z₂))
    (fun _ ↦ WithLp.toLp 2 (fun _ ↦ a₁)) (WithLp.toLp 2 (fun _ ↦ yHat))

private lemma coboundary_pinningWitnessNet_gate (s : GatePattern pinningWitnessNet.widths)
    (ω : FreeCoords pinningWitnessNet.widths) :
    let F := gateNeuralSheaf pinningWitnessNet s LinearMap.id
    let x := embedState pinningWitnessNet.widths 0 ω
    ((F.coboundary x) (.ew 0)).ofLp 0 = (ω (.ew 0)).ofLp 0 ∧
    ((F.coboundary x) (.ea 0)).ofLp 0 = (ω (.ea 0)).ofLp 0 - s 0 0 * (ω (.ew 0)).ofLp 0 ∧
    ((F.coboundary x) (.ew 1)).ofLp 0 = (ω (.ew 1)).ofLp 0 - (ω (.ea 0)).ofLp 0 ∧
    ((F.coboundary x) .ey).ofLp 0 = (ω .ey).ofLp 0 - (ω (.ew 1)).ofLp 0 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coboundary_gateNeuralSheaf_embedState_ew_zero]; simp
  · rw [coboundary_gateNeuralSheaf_embedState_ea]; simp
  · change ((gateNeuralSheaf pinningWitnessNet s LinearMap.id).coboundary
      (embedState pinningWitnessNet.widths 0 ω) (.ew (0 : Fin 1).succ)).ofLp 0 = _
    rw [coboundary_gateNeuralSheaf_embedState_ew_succ]; simp
  · rw [coboundary_gateNeuralSheaf_embedState_ey]; simp

private lemma discord_pinningWitnessNet_gate (s : GatePattern pinningWitnessNet.widths)
    (ω : FreeCoords pinningWitnessNet.widths) :
    (gateNeuralSheaf pinningWitnessNet s LinearMap.id).discord
        (embedState pinningWitnessNet.widths 0 ω) =
      ((ω (.ew 0)).ofLp 0) ^ 2 + ((ω (.ea 0)).ofLp 0 - s 0 0 * (ω (.ew 0)).ofLp 0) ^ 2 +
      ((ω (.ew 1)).ofLp 0 - (ω (.ea 0)).ofLp 0) ^ 2 +
        ((ω .ey).ofLp 0 - (ω (.ew 1)).ofLp 0) ^ 2 := by
  have ⟨h0, ha, h1, hy⟩ := coboundary_pinningWitnessNet_gate s ω
  rw [Sheaf.discord_eq_sum, sum_neuralEdge, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  let F := gateNeuralSheaf pinningWitnessNet s LinearMap.id
  let x := embedState pinningWitnessNet.widths 0 ω
  change ((F.coboundary x (.ew 0)).ofLp 0 ^ 2 + (F.coboundary x (.ew 1)).ofLp 0 ^ 2) +
    (F.coboundary x (.ea 0)).ofLp 0 ^ 2 + (F.coboundary x .ey).ofLp 0 ^ 2 = _
  rw [h0, ha, h1, hy]; ring

private lemma norm_sq_pinProj_singleton (p : ℝ) (ω : FreeCoords pinningWitnessNet.widths) :
    let J : Finset (Fin 1) := {0}
    let pVec : EuclideanSpace ℝ J := WithLp.toLp 2 (fun _ ↦ p)
    ‖pinProj J (ω (.ea 0)) - pVec‖ ^ 2 = ((ω (.ea 0)).ofLp 0 - p) ^ 2 := by
  intro J pVec; rw [EuclideanSpace.norm_sq_eq]
  have huniq : (Finset.univ : Finset J) = {⟨0, Finset.mem_singleton_self 0⟩} := by
    ext ⟨j, hj⟩; have hj0 : j = 0 := Finset.mem_singleton.mp hj; subst hj0
    simp only [Finset.mem_univ, Finset.mem_singleton]
  rw [huniq, Finset.sum_singleton]; simp [pVec, Real.norm_eq_abs, sq_abs]

/-- **Bidirectional propagation**: pinning hidden neuron `a^{(1)}` of `pinningWitnessNet` to any
`p > 0` with strength `γ > 0` yields the explicit equilibrium `z^{(1)} = (γ / (2 γ + 1)) p > 0`,
which strictly differs from the unpinned forward-pass pre-activation `z^{(1)} = 0`. -/
theorem bidirectional_propagation_pinningWitnessNet {γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p) :
    let J : Finset (Fin (pinningWitnessNet.widths (0 : Fin 1).castSucc.succ)) := {0}
    let pVec : EuclideanSpace ℝ J := WithLp.toLp 2 (fun _ ↦ p)
    let ωPin := softPinnedFreeCoords pinningWitnessNet allActivePattern 0 J γ 0 pVec
    (ωPin (.ew 0)).ofLp 0 = (γ / (2 * γ + 1)) * p ∧
    (ωPin (.ea 0)).ofLp 0 = (2 * γ / (2 * γ + 1)) * p ∧
    (forwardPassFreeCoords pinningWitnessNet 0 (.ew 0)).ofLp 0 = 0 ∧
    ωPin (.ew 0) ≠ forwardPassFreeCoords pinningWitnessNet 0 (.ew 0) := by
  intro J pVec ωPin
  have hden : 2 * γ + 1 ≠ 0 := by linarith
  let z₁ := (γ / (2 * γ + 1)) * p; let a₁ := (2 * γ / (2 * γ + 1)) * p
  let ω₀ : FreeCoords pinningWitnessNet.widths := mk1DCoords z₁ a₁ a₁ a₁
  have hω₀ : (ω₀ (.ew 0)).ofLp 0 = z₁ ∧ (ω₀ (.ea 0)).ofLp 0 = a₁ ∧
      (ω₀ (.ew 1)).ofLp 0 = a₁ ∧ (ω₀ .ey).ofLp 0 = a₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ω₀, mk1DCoords]
  have hmin : ∀ ω : FreeCoords pinningWitnessNet.widths,
      (pinnedNeuralSheaf pinningWitnessNet allActivePattern 0 J γ).discord
          (pinnedEmbedState pinningWitnessNet.widths 0 J 0 pVec ω₀) ≤
        (pinnedNeuralSheaf pinningWitnessNet allActivePattern 0 J γ).discord
          (pinnedEmbedState pinningWitnessNet.widths 0 J 0 pVec ω) := fun ω ↦ by
    rw [discord_pinnedNeuralSheaf_embedState pinningWitnessNet allActivePattern 0 J hγ.le,
      discord_pinnedNeuralSheaf_embedState pinningWitnessNet allActivePattern 0 J hγ.le,
      ← gateNeuralSheaf_boolToGatePattern, discord_pinningWitnessNet_gate,
      discord_pinningWitnessNet_gate, norm_sq_pinProj_singleton p ω₀, norm_sq_pinProj_singleton p ω]
    rw [hω₀.1, hω₀.2.1, hω₀.2.2.1, hω₀.2.2.2]
    simp only [boolToGatePattern_apply, allActivePattern, ↓reduceIte, one_mul]
    set x1 := (ω (.ew 0)).ofLp 0; set x2 := (ω (.ea 0)).ofLp 0
    set x3 := (ω (.ew 1)).ofLp 0; set x4 := (ω .ey).ofLp 0
    have hid : x1 ^ 2 + (x2 - x1) ^ 2 + (x3 - x2) ^ 2 + (x4 - x3) ^ 2 + γ * (x2 - p) ^ 2 -
        (z₁ ^ 2 + (a₁ - z₁) ^ 2 + (a₁ - a₁) ^ 2 + (a₁ - a₁) ^ 2 + γ * (a₁ - p) ^ 2) =
        2 * (x1 - x2 / 2) ^ 2 + (1 / 2 + γ) * (x2 - a₁) ^ 2 + (x3 - x2) ^ 2 +
          (x4 - x3) ^ 2 := by dsimp only [z₁, a₁]; field_simp [hden]; ring
    nlinarith [sq_nonneg (x1 - x2 / 2), sq_nonneg (x2 - a₁), sq_nonneg (x3 - x2),
      sq_nonneg (x4 - x3)]
  have hhar :
      (pinnedNeuralSheaf pinningWitnessNet allActivePattern 0 J γ).IsSubspaceHarmonicExtension
        (pinnedFreeSubspace pinningWitnessNet.widths 0 J)
        (pinnedBoundaryCochain pinningWitnessNet.widths 0 J 0 pVec)
        (pinnedEmbedState pinningWitnessNet.widths 0 J 0 pVec ω₀) := by
    rw [Sheaf.isSubspaceHarmonicExtension_iff_isMinOn_discord]
    refine ⟨by rw [pinnedEmbedState, add_sub_cancel_left]; exact ⟨ω₀, rfl⟩, fun y hy ↦ ?_⟩
    rcases hy with ⟨ω, hω⟩
    have hy_eq : y = pinnedEmbedState pinningWitnessNet.widths 0 J 0 pVec ω := by
      have hω' : (pinnedFreeInclude pinningWitnessNet.widths 0 J) ω =
          y - pinnedBoundaryCochain pinningWitnessNet.widths 0 J 0 pVec := hω
      rw [pinnedEmbedState, hω']; abel
    rw [hy_eq]; exact hmin ω
  have hωeq : ωPin = ω₀ :=
    (existsUnique_softPinnedFreeCoords pinningWitnessNet allActivePattern 0 J γ 0 pVec).unique
      (isSubspaceHarmonicExtension_softPinnedFreeCoords pinningWitnessNet allActivePattern 0 J γ 0
        pVec) hhar
  have hfwd : (forwardPassFreeCoords pinningWitnessNet 0 (.ew 0)).ofLp 0 = 0 := by
    rw [forwardPassFreeCoords_ew, ReLUNetwork.layerPreAct_eq]; simp
  have hzpos : 0 < z₁ := by positivity
  refine ⟨by rw [hωeq, hω₀.1], by rw [hωeq, hω₀.2.1], hfwd, fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
  rw [hωeq, hω₀.1, hfwd] at h0; exact hzpos.ne' h0

/-- Filippov set-valued Laplacian field of the pinned ReLU neural sheaf, collecting all
`pinnedGateNeuralSheaf` free-coordinate Laplacians over selections `s m j ∈ setValuedHeaviside z`.
-/
def pinnedFilippovField {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin k)
    (J : Finset (Fin (N.widths ℓ.castSucc.succ))) (γ : ℝ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J)
    (ω : FreeCoords N.widths) : Set (FreeCoords N.widths) :=
  {g | ∃ s : GatePattern N.widths,
    (∀ (m : Fin k) (j : Fin (N.widths m.castSucc.succ)),
      s m j ∈ setValuedHeaviside ((ω (.ew m.castSucc)).ofLp j)) ∧
    g = extractPinnedFreeCoords N.widths ℓ J
      ((pinnedGateNeuralSheaf N s ℓ J γ).laplacian
        (pinnedEmbedState N.widths ℓ J xIn p ω))}

theorem pinnedFilippovField_def {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin k)
    (J : Finset (Fin (N.widths ℓ.castSucc.succ))) (γ : ℝ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J)
    (ω : FreeCoords N.widths) :
    pinnedFilippovField N ℓ J γ xIn p ω =
      {g | ∃ s : GatePattern N.widths,
        (∀ (m : Fin k) (j : Fin (N.widths m.castSucc.succ)),
          s m j ∈ setValuedHeaviside ((ω (.ew m.castSucc)).ofLp j)) ∧
        g = extractPinnedFreeCoords N.widths ℓ J
          ((pinnedGateNeuralSheaf N s ℓ J γ).laplacian
            (pinnedEmbedState N.widths ℓ J xIn p ω))} := by rfl

@[simp, grind =] theorem mem_pinnedFilippovField_iff {k : ℕ} (N : ReLUNetwork k) (ℓ : Fin k)
    (J : Finset (Fin (N.widths ℓ.castSucc.succ))) (γ : ℝ)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (p : EuclideanSpace ℝ J)
    (ω g : FreeCoords N.widths) :
    g ∈ pinnedFilippovField N ℓ J γ xIn p ω ↔
      ∃ s : GatePattern N.widths,
        (∀ (m : Fin k) (j : Fin (N.widths m.castSucc.succ)),
          s m j ∈ setValuedHeaviside ((ω (.ew m.castSucc)).ofLp j)) ∧
        g = extractPinnedFreeCoords N.widths ℓ J
          ((pinnedGateNeuralSheaf N s ℓ J γ).laplacian
            (pinnedEmbedState N.widths ℓ J xIn p ω)) := Iff.rfl

/-- Explicit ReLU-boundary equilibrium `z^{(1)} = 0`, `a^{(1)} = z^{(2)} = yHat = (γ/(γ+1)) p`
witnessing partial clamping. -/
noncomputable def partialClampingEquilibrium (γ p : ℝ) : FreeCoords pinningWitnessNet.widths :=
  let a₁ := (γ / (γ + 1)) * p
  mk1DCoords 0 a₁ a₁ a₁

private lemma reluLinear_patternOfFreeCoords_eq {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin k) :
    reluLinear (patternOfFreeCoords ω ℓ) (ω (.ew ℓ.castSucc)) = reluVec (ω (.ew ℓ.castSucc)) := by
  have h1 := coboundary_stateNeuralSheaf_embedState_ea N LinearMap.id xIn ω ℓ
  rw [stateNeuralSheaf_def, patternOfCochain_embedState,
    coboundary_neuralSheaf_embedState_ea] at h1
  exact sub_right_inj.mp h1

/-- **Partial clamping witness**: for any `γ > 0` and negative target `p < 0`,
`partialClampingEquilibrium γ p` lies on the ReLU boundary (`z^{(1)} = 0`), violates the ReLU
activation relation (`a^{(1)} = (γ / (γ + 1)) p ≠ ReLU(z^{(1)})`), is a Filippov stationary point
(`0 ∈ pinnedFilippovField`), is a global minimizer of the pinned state-dependent ReLU discord, and
has strictly positive total discord (hence is not a global section). -/
theorem partialClamping_witness {γ p : ℝ} (hγ : 0 < γ) (hp : p < 0) :
    let J : Finset (Fin (pinningWitnessNet.widths (0 : Fin 1).castSucc.succ)) := {0}
    let pVec : EuclideanSpace ℝ J := WithLp.toLp 2 (fun _ ↦ p)
    let ωStar := partialClampingEquilibrium γ p
    let energy : FreeCoords pinningWitnessNet.widths → ℝ := fun ω ↦
      (pinnedNeuralSheaf pinningWitnessNet (patternOfFreeCoords ω) 0 J γ).discord
        (pinnedEmbedState pinningWitnessNet.widths 0 J 0 pVec ω)
    (ωStar (.ew 0)).ofLp 0 = 0 ∧
    (ωStar (.ea 0)).ofLp 0 = (γ / (γ + 1)) * p ∧
    (ωStar (.ea 0)).ofLp 0 ≠ reluScalar ((ωStar (.ew 0)).ofLp 0) ∧
    (0 : FreeCoords pinningWitnessNet.widths) ∈
      pinnedFilippovField pinningWitnessNet 0 J γ 0 pVec ωStar ∧
    IsMinOn energy Set.univ ωStar ∧
    0 < energy ωStar ∧
    embedState pinningWitnessNet.widths 0 ωStar ∉
      (stateNeuralSheaf pinningWitnessNet (embedState pinningWitnessNet.widths 0 ωStar)
        LinearMap.id).globalSections := by
  intro J pVec ωStar energy
  have hden : γ + 1 ≠ 0 := by linarith
  have ha_val : (ωStar (.ea 0)).ofLp 0 = (γ / (γ + 1)) * p := by
    simp [ωStar, partialClampingEquilibrium, mk1DCoords]
  have hz_val : (ωStar (.ew 0)).ofLp 0 = 0 := by
    simp [ωStar, partialClampingEquilibrium, mk1DCoords]
  have ha_neg : (ωStar (.ea 0)).ofLp 0 < 0 := by
    rw [ha_val]; exact mul_neg_of_pos_of_neg (div_pos hγ (by linarith)) hp
  have henergy : ∀ ω : FreeCoords pinningWitnessNet.widths,
      energy ω = ((ω (.ew 0)).ofLp 0) ^ 2 +
        ((ω (.ea 0)).ofLp 0 - reluScalar ((ω (.ew 0)).ofLp 0)) ^ 2 +
        ((ω (.ew 1)).ofLp 0 - (ω (.ea 0)).ofLp 0) ^ 2 +
        ((ω .ey).ofLp 0 - (ω (.ew 1)).ofLp 0) ^ 2 +
        γ * ((ω (.ea 0)).ofLp 0 - p) ^ 2 := fun ω ↦ by
    dsimp only [energy]
    rw [discord_pinnedNeuralSheaf_embedState pinningWitnessNet _ 0 J hγ.le,
      ← gateNeuralSheaf_boolToGatePattern, discord_pinningWitnessNet_gate,
      norm_sq_pinProj_singleton p ω]
    have hrelu : boolToGatePattern (patternOfFreeCoords ω) 0 0 * (ω (.ew 0)).ofLp 0 =
        reluScalar ((ω (.ew 0)).ofLp 0) := by
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
        (reluLinear_patternOfFreeCoords_eq pinningWitnessNet 0 ω 0)
      rw [reluLinear_apply, reluVec_apply, show (0 : Fin 1).castSucc = 0 from rfl] at hcoord
      rw [boolToGatePattern_apply, ← hcoord]; cases patternOfFreeCoords ω 0 0 <;> simp
    rw [hrelu]
  have hstar_energy : energy ωStar = (γ / (γ + 1)) * p ^ 2 := by
    rw [henergy ωStar]
    have hz1_val : (ωStar (.ew 1)).ofLp 0 = (γ / (γ + 1)) * p := by
      simp [ωStar, partialClampingEquilibrium, mk1DCoords]
    have hy_val : (ωStar .ey).ofLp 0 = (γ / (γ + 1)) * p := by
      simp [ωStar, partialClampingEquilibrium, mk1DCoords]
    rw [hz_val, ha_val, hz1_val, hy_val, reluScalar_zero]
    field_simp [hden]; ring
  have hfilippov : (0 : FreeCoords pinningWitnessNet.widths) ∈
      pinnedFilippovField pinningWitnessNet 0 J γ 0 pVec ωStar := by
    refine (mem_pinnedFilippovField_iff pinningWitnessNet 0 J γ 0 pVec ωStar 0).mpr
      ⟨fun _ _ ↦ 0, fun m j ↦ ?_, ?_⟩
    · fin_cases m; fin_cases j; simp [hz_val]
    · let F0 := pinnedGateNeuralSheaf pinningWitnessNet (fun _ _ ↦ 0) 0 J γ
      let x0 := pinnedEmbedState pinningWitnessNet.widths 0 J 0 pVec ωStar
      have hL0 : F0.laplacian x0 ∈ (pinnedFreeSubspace pinningWitnessNet.widths 0 J)ᗮ := by
        rw [Submodule.mem_orthogonal]; rintro y ⟨η, rfl⟩
        rw [F0.inner_laplacian_right, OneCochain.inner_eq_sum, sum_pinnedEdge]
        have hbase : (∑ e : NeuralEdge 1, inner ℝ ((F0.coboundary (pinnedFreeInclude _ 0 J η))
              (.base e)) ((F0.coboundary x0) (.base e))) =
            (η (.ea 0)).ofLp 0 * ((γ / (γ + 1)) * p) := by
          let Fb := gateNeuralSheaf pinningWitnessNet (fun _ _ ↦ 0) LinearMap.id
          let xη := freeInclude pinningWitnessNet.widths η
          let xω := embedState pinningWitnessNet.widths 0 ωStar
          rw [sum_neuralEdge]
          simp only [Fin.sum_univ_one, F0, x0, coboundary_pinnedGateNeuralSheaf_base,
            pinnedBaseCochain_pinnedFreeInclude, pinnedBaseCochain_pinnedEmbedState,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          rw [Fin.sum_univ_two]
          have ⟨c0, ca, c1, cy⟩ := coboundary_pinningWitnessNet_gate (fun _ _ ↦ 0) ωStar
          change (((Fb.coboundary xω (.ew 0)).ofLp 0 * (Fb.coboundary xη (.ew 0)).ofLp 0 +
              (Fb.coboundary xω (.ew 1)).ofLp 0 * (Fb.coboundary xη (.ew 1)).ofLp 0) +
            (Fb.coboundary xω (.ea 0)).ofLp 0 * (Fb.coboundary xη (.ea 0)).ofLp 0) +
            (Fb.coboundary xω .ey).ofLp 0 * (Fb.coboundary xη .ey).ofLp 0 = _
          rw [c0, ca, c1, cy]
          have hηa : (Fb.coboundary xη (.ea 0)).ofLp 0 = (η (.ea 0)).ofLp 0 := by
            rw [coboundary_gateNeuralSheaf_ea]; simp [xη]
          have hzy : (ωStar (.ew 1)).ofLp 0 = (γ / (γ + 1)) * p ∧
              (ωStar .ey).ofLp 0 = (γ / (γ + 1)) * p := by
            constructor <;> simp [ωStar, partialClampingEquilibrium, mk1DCoords]
          rw [hηa, hz_val, ha_val, hzy.1, hzy.2]
          simp only [zero_mul, sub_zero, sub_self, mul_zero, add_zero, zero_add]; ring
        have hep : inner ℝ ((F0.coboundary (pinnedFreeInclude _ 0 J η)) .ep)
              ((F0.coboundary x0) .ep) =
            γ * ((η (.ea 0)).ofLp 0 * ((γ / (γ + 1)) * p - p)) := by
          simp only [F0, x0, coboundary_pinnedGateNeuralSheaf_ep, pinnedFreeInclude_base,
            pinnedFreeInclude_vp, sub_zero, freeInclude_va, projFirstLinear_extVec,
            pinnedEmbedState_base, pinnedEmbedState_vp, embedState_va, inner_smul_left,
            inner_smul_right, starRingEnd_apply, star_trivial, ← mul_assoc,
            Real.mul_self_sqrt hγ.le, PiLp.inner_apply, RCLike.inner_apply]
          have huniq : (Finset.univ : Finset J) = {⟨0, Finset.mem_singleton_self 0⟩} := by
            ext ⟨j, hj⟩; have hj0 : j = 0 := Finset.mem_singleton.mp hj; subst hj0
            simp only [Finset.mem_univ, Finset.mem_singleton]
          rw [huniq, Finset.sum_singleton]; simp [pVec, ha_val]; ring
        change (∑ e : NeuralEdge 1, inner ℝ ((F0.coboundary (pinnedFreeInclude _ 0 J η))
            (.base e)) ((F0.coboundary x0) (.base e))) +
          inner ℝ ((F0.coboundary (pinnedFreeInclude _ 0 J η)) .ep) ((F0.coboundary x0) .ep) = 0
        rw [hbase, hep]; field_simp [hden]; ring
      have hproj : (pinnedFreeSubspace pinningWitnessNet.widths 0 J).starProjection
          (F0.laplacian x0) = 0 :=
        Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) (by simpa using hL0)
      rw [starProjection_pinnedFreeSubspace_eq] at hproj
      exact ((pinnedFreeInclude _ 0 J).injective (hproj.trans (map_zero _).symm)).symm
  refine ⟨hz_val, ha_val, by rw [hz_val, reluScalar_zero]; exact ha_neg.ne, hfilippov,
    fun ω _ ↦ ?_, by rw [hstar_energy]; exact mul_pos (div_pos hγ (by linarith)) (sq_pos_of_neg hp),
    fun hsec ↦ ?_⟩
  · change energy ωStar ≤ energy ω; rw [hstar_energy, henergy ω]
    set z₁ := (ω (.ew 0)).ofLp 0; set a₁ := (ω (.ea 0)).ofLp 0
    set z₂ := (ω (.ew 1)).ofLp 0; set yHat := (ω .ey).ofLp 0; set r := reluScalar z₁
    have hcomp : (a₁ - r) ^ 2 + γ * (a₁ - p) ^ 2 =
        (γ + 1) * (a₁ - (r + γ * p) / (γ + 1)) ^ 2 + (γ / (γ + 1)) * (r - p) ^ 2 := by
      field_simp [hden]; ring
    have hrp : p ^ 2 ≤ (r - p) ^ 2 := by nlinarith [reluScalar_nonneg z₁]
    have hfrac : (γ / (γ + 1)) * p ^ 2 ≤ (γ / (γ + 1)) * (r - p) ^ 2 :=
      mul_le_mul_of_nonneg_left hrp (div_nonneg hγ.le (by linarith))
    nlinarith [sq_nonneg z₁, sq_nonneg (z₂ - a₁), sq_nonneg (yHat - z₂),
      sq_nonneg (a₁ - (r + γ * p) / (γ + 1))]
  · have hδ := (Sheaf.mem_globalSections_iff _ _).mp hsec
    have hea := congrArg (fun c : OneCochain (edgeStalk pinningWitnessNet.widths) ↦
      (c (.ea 0)).ofLp 0) hδ
    rw [coboundary_stateNeuralSheaf_embedState_ea, PiLp.zero_apply, PiLp.zero_apply,
      PiLp.sub_apply, reluVec_apply] at hea
    change (ωStar (.ea 0)).ofLp 0 - reluScalar ((ωStar (.ew 0)).ofLp 0) = 0 at hea
    rw [hz_val, reluScalar_zero, sub_zero] at hea; exact ha_neg.ne hea

end ConcreteWitnesses

/-! ## 5. Per-Edge Discord Balance Diagnostics -/

section PerEdgeDiscordBalance

/-- Weight-edge forward prediction `(W^{(ℓ)} a^{(ℓ-1)} + b^{(ℓ)})` entering `v_{z^{(ℓ)}}`. -/
noncomputable def weightEdgePred {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (N.widths ℓ.succ)) :=
  Fin.cases (motive := fun m : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin (N.widths m.succ)))
    (WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0)
    (fun m ↦ WithLp.toLp 2 (N.weights m.succ *ᵥ (ω (.ea m)).ofLp) + N.biases m.succ)
    ℓ

@[simp] theorem weightEdgePred_zero {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) :
    weightEdgePred N xIn ω 0 = WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0 := by rfl

@[simp] theorem weightEdgePred_succ {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (m : Fin k) :
    weightEdgePred N xIn ω m.succ =
      WithLp.toLp 2 (N.weights m.succ *ᵥ (ω (.ea m)).ofLp) + N.biases m.succ := by rfl

/-- Weight-edge coboundary equals `ω (.ew ℓ) - weightEdgePred N xIn ω ℓ`. -/
theorem coboundary_neuralSheaf_embedState_ew {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin (k + 1)) :
    ((neuralSheaf N σ φOut).coboundary (embedState N.widths xIn ω)) (.ew ℓ) =
      ω (.ew ℓ) - weightEdgePred N xIn ω ℓ := by
  induction ℓ using Fin.cases with
  | zero => exact coboundary_neuralSheaf_embedState_ew_zero N σ φOut xIn ω
  | succ m => exact coboundary_neuralSheaf_embedState_ew_succ N σ φOut xIn ω m

/-- Exact vector Laplacian action of `neuralSheaf N σ LinearMap.id` at a hidden pre-activation
vertex `v_{z^{(ℓ)}}` (`ℓ : Fin k`). -/
theorem laplacian_neuralSheaf_vz {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin k) :
    (neuralSheaf N σ LinearMap.id).laplacian (embedState N.widths xIn ω) (.vz ℓ.castSucc) =
      (ω (.ew ℓ.castSucc) - weightEdgePred N xIn ω ℓ.castSucc) -
        reluLinear (σ ℓ) (ω (.ea ℓ) - reluLinear (σ ℓ) (ω (.ew ℓ.castSucc))) := by
  let x := embedState N.widths xIn ω; let F := neuralSheaf N σ LinearMap.id
  refine ext_inner_left ℝ fun u ↦ ?_
  let sx : ZeroCochain (vertexStalk N.widths) :=
    WithLp.toLp 2 (Pi.single (NeuralVertex.vz ℓ.castSucc) u)
  have hL : inner ℝ u ((F.laplacian x) (.vz ℓ.castSucc)) = inner ℝ sx (F.laplacian x) := by
    conv_rhs => rw [ZeroCochain.inner_eq_sum]
    rw [Finset.sum_eq_single (NeuralVertex.vz ℓ.castSucc)
      (fun v _ hv ↦ by rw [show sx v = 0 by simp [sx, hv], inner_zero_left])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [sx]
  rw [hL, Sheaf.inner_laplacian_right, OneCochain.inner_eq_sum, sum_neuralEdge]
  have hsrc_ew : ∀ m : Fin (k + 1), sx ((neuralGraph k).src (.ew m)) = 0 := fun m ↦ by
    refine Fin.cases ?_ (fun r ↦ ?_) m <;> simp [sx]
  have hsx_vz_self : sx (.vz ℓ.castSucc) = u := by simp [sx]
  have hew_sum : (∑ m : Fin (k + 1), inner ℝ ((F.coboundary sx) (.ew m))
        ((F.coboundary x) (.ew m))) =
      inner ℝ u (ω (.ew ℓ.castSucc) - weightEdgePred N xIn ω ℓ.castSucc) := by
    rw [Finset.sum_eq_single ℓ.castSucc]
    · have hsx_ew : (F.coboundary sx) (.ew ℓ.castSucc) = u := by
        rw [Sheaf.coboundary_apply]
        change (F.tgtMap (.ew ℓ.castSucc)) (sx (.vz ℓ.castSucc)) -
          (F.srcMap (.ew ℓ.castSucc)) (sx ((neuralGraph k).src (.ew ℓ.castSucc))) = u
        rw [hsrc_ew ℓ.castSucc, map_zero, sub_zero, neuralSheaf_ew_tgtMap]
        exact hsx_vz_self
      rw [hsx_ew, coboundary_neuralSheaf_embedState_ew]
    · intro m _ hm
      have hne : (NeuralVertex.vz m : NeuralVertex k) ≠ .vz ℓ.castSucc := fun h ↦
        hm (NeuralVertex.vz.inj h)
      have hsx_m : sx (.vz m) = 0 := by simp [sx, hne]
      have hsx0 : (F.coboundary sx) (.ew m) = 0 := by
        rw [Sheaf.coboundary_apply]
        change (F.tgtMap (.ew m)) (sx (.vz m)) -
          (F.srcMap (.ew m)) (sx ((neuralGraph k).src (.ew m))) = 0
        rw [hsrc_ew m, map_zero, sub_zero, neuralSheaf_ew_tgtMap]
        exact hsx_m
      rw [hsx0, inner_zero_left]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hea_sum : (∑ m : Fin k, inner ℝ ((F.coboundary sx) (.ea m))
        ((F.coboundary x) (.ea m))) =
      inner ℝ u (-reluLinear (σ ℓ) (ω (.ea ℓ) - reluLinear (σ ℓ) (ω (.ew ℓ.castSucc)))) := by
    rw [Finset.sum_eq_single ℓ]
    · have hsx_va : sx (.va ℓ) = 0 := by simp [sx]
      have hsx_ea : (F.coboundary sx) (.ea ℓ) = -reluLinear (σ ℓ) u := by
        rw [Sheaf.coboundary_apply]
        have h1 : F.tgtMap (.ea ℓ) (sx ((neuralGraph k).tgt (.ea ℓ))) = 0 := by
          rw [show sx ((neuralGraph k).tgt (.ea ℓ)) = 0 from hsx_va, map_zero]
        have h2 : F.srcMap (.ea ℓ) (sx ((neuralGraph k).src (.ea ℓ))) = reluLinear (σ ℓ) u := by
          change (neuralSheaf N σ LinearMap.id).srcMap (.ea ℓ) (sx (.vz ℓ.castSucc)) = _
          rw [hsx_vz_self, neuralSheaf_ea_srcMap]; rfl
        rw [h1, h2, zero_sub]
      rw [hsx_ea, coboundary_neuralSheaf_embedState_ea, inner_neg_left, inner_neg_right]
      congr 1; change inner ℝ ((reluLinear (σ ℓ)).toContinuousLinearMap u) _ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, reluLinear_adjoint]; rfl
    · intro m _ hm
      have hne : (NeuralVertex.vz m.castSucc : NeuralVertex k) ≠ .vz ℓ.castSucc := fun h ↦
        hm (Fin.castSucc_inj.mp (NeuralVertex.vz.inj h))
      have hsx_va : sx (.va m) = 0 := by simp [sx]
      have hsx_vz : sx (.vz m.castSucc) = 0 := by simp [sx, hne]
      have hsx0 : (F.coboundary sx) (.ea m) = 0 := by
        rw [Sheaf.coboundary_apply, show sx ((neuralGraph k).tgt (.ea m)) = 0 from hsx_va,
          show sx ((neuralGraph k).src (.ea m)) = 0 from hsx_vz, map_zero, map_zero, sub_zero]
      rw [hsx0, inner_zero_left]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hey0 : (F.coboundary sx) .ey = 0 := by
    have hne : (NeuralVertex.vz (Fin.last k) : NeuralVertex k) ≠ .vz ℓ.castSucc := fun h ↦
      (Fin.castSucc_lt_last ℓ).ne (NeuralVertex.vz.inj h).symm
    have hsx_vy : sx .vy = 0 := by simp [sx]
    have hsx_vz : sx (.vz (Fin.last k)) = 0 := by simp [sx, hne]
    rw [Sheaf.coboundary_apply, show sx ((neuralGraph k).tgt .ey) = 0 from hsx_vy,
      show sx ((neuralGraph k).src .ey) = 0 from hsx_vz, map_zero, map_zero, sub_zero]
  rw [hew_sum, hea_sum, hey0, inner_zero_left, add_zero, ← inner_add_right, ← sub_eq_add_neg]

/-- Coordinatewise Laplacian action of `neuralSheaf N σ LinearMap.id` at hidden pre-activation
vertex `v_{z^{(ℓ)}}` and neuron index `j`. -/
theorem laplacian_neuralSheaf_vz_apply {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin k)
    (j : Fin (N.widths ℓ.castSucc.succ)) :
    let z := (ω (.ew ℓ.castSucc)).ofLp j
    let a := (ω (.ea ℓ)).ofLp j
    let pred := (weightEdgePred N xIn ω ℓ.castSucc).ofLp j
    ((neuralSheaf N σ LinearMap.id).laplacian (embedState N.widths xIn ω) (.vz ℓ.castSucc)).ofLp
        j =
      if σ ℓ j then (z - pred) + (z - a) else z - pred := by
  dsimp only
  rw [laplacian_neuralSheaf_vz, PiLp.sub_apply, PiLp.sub_apply, reluLinear_apply]
  cases h : σ ℓ j
  · simp
  · simp only [↓reduceIte, PiLp.sub_apply, reluLinear_apply, h]; ring

/-- Exact vector Laplacian action of `stateNeuralSheaf` at a hidden pre-activation vertex. -/
theorem laplacian_stateNeuralSheaf_vz {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin k) :
    (stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id).laplacian
        (embedState N.widths xIn ω) (.vz ℓ.castSucc) =
      (ω (.ew ℓ.castSucc) - weightEdgePred N xIn ω ℓ.castSucc) -
        reluLinear (patternOfFreeCoords ω ℓ) (ω (.ea ℓ) - reluVec (ω (.ew ℓ.castSucc))) := by
  rw [stateNeuralSheaf_def, patternOfCochain_embedState, laplacian_neuralSheaf_vz,
    reluLinear_patternOfFreeCoords_eq N xIn ω ℓ]

private lemma patternOfFreeCoords_eq_false_of_neg {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin k)
    (j : Fin (N.widths ℓ.castSucc.succ)) (hz : (ω (.ew ℓ.castSucc)).ofLp j < 0) :
    patternOfFreeCoords ω ℓ j = false := by
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (N.widths ℓ.castSucc.succ)) ↦ v.ofLp j)
    (reluLinear_patternOfFreeCoords_eq N xIn ω ℓ)
  rw [reluLinear_apply, reluVec_apply, reluScalar_of_neg hz] at hcoord
  cases h : patternOfFreeCoords ω ℓ j
  · rfl
  · simp only [h, ↓reduceIte] at hcoord; exact absurd hcoord hz.ne

private lemma patternOfFreeCoords_eq_true_of_pos {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin k)
    (j : Fin (N.widths ℓ.castSucc.succ)) (hz : 0 < (ω (.ew ℓ.castSucc)).ofLp j) :
    patternOfFreeCoords ω ℓ j = true := by
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (N.widths ℓ.castSucc.succ)) ↦ v.ofLp j)
    (reluLinear_patternOfFreeCoords_eq N xIn ω ℓ)
  rw [reluLinear_apply, reluVec_apply, reluScalar_of_nonneg hz.le] at hcoord
  cases h : patternOfFreeCoords ω ℓ j
  · simp only [h] at hcoord; exact absurd hcoord.symm hz.ne'
  · rfl

/-- **Per-edge discord balance (inactive neuron, `z_j < 0`)**: on `stateNeuralSheaf`, the ReLU
edge exerts zero force on `z_j`, so the Laplacian coordinate equals `z_j - pred_j`. At equilibrium,
`z_j = pred_j`, weight-edge discord vanishes, and ReLU-edge discord equals `-a_j`. -/
theorem perEdgeDiscordBalance_inactive {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin k)
    (j : Fin (N.widths ℓ.castSucc.succ)) (hz : (ω (.ew ℓ.castSucc)).ofLp j < 0) :
    let z := (ω (.ew ℓ.castSucc)).ofLp j
    let a := (ω (.ea ℓ)).ofLp j
    let pred := (weightEdgePred N xIn ω ℓ.castSucc).ofLp j
    let Lz := ((stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id).laplacian
      (embedState N.widths xIn ω) (.vz ℓ.castSucc)).ofLp j
    Lz = z - pred ∧ (Lz = 0 → z = pred ∧ pred - z = 0 ∧ reluScalar z - a = -a) := by
  dsimp only
  have hL : ((stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id).laplacian
      (embedState N.widths xIn ω) (.vz ℓ.castSucc)).ofLp j =
      (ω (.ew ℓ.castSucc)).ofLp j - (weightEdgePred N xIn ω ℓ.castSucc).ofLp j := by
    rw [stateNeuralSheaf_def, patternOfCochain_embedState, laplacian_neuralSheaf_vz_apply,
      patternOfFreeCoords_eq_false_of_neg N xIn ω ℓ j hz]; simp
  refine ⟨hL, fun h0 ↦ ?_⟩
  rw [hL, sub_eq_zero] at h0
  exact ⟨h0, by linarith, by rw [reluScalar_of_neg hz]; ring⟩

/-- **Per-edge discord balance (active neuron, `0 ≤ z_j`)**: under the canonical activation pattern
`patternOfPreAct (fun m ↦ ω (.ew m.castSucc))`, both incident edges pull on `z_j`, so the Laplacian
coordinate equals `(z_j - pred_j) + (z_j - a_j)`. At equilibrium, `z_j = (pred_j + a_j) / 2` and
both edges carry equal-magnitude discord `(pred_j - a_j) / 2`. -/
theorem perEdgeDiscordBalance_active {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin k)
    (j : Fin (N.widths ℓ.castSucc.succ)) (hz : 0 ≤ (ω (.ew ℓ.castSucc)).ofLp j) :
    let σ : ActPattern N.widths := patternOfPreAct (fun m ↦ ω (.ew m.castSucc))
    let z := (ω (.ew ℓ.castSucc)).ofLp j
    let a := (ω (.ea ℓ)).ofLp j
    let pred := (weightEdgePred N xIn ω ℓ.castSucc).ofLp j
    let Lz := ((neuralSheaf N σ LinearMap.id).laplacian
      (embedState N.widths xIn ω) (.vz ℓ.castSucc)).ofLp j
    Lz = (z - pred) + (z - a) ∧
    (Lz = 0 → z = (pred + a) / 2 ∧ pred - z = (pred - a) / 2 ∧
      reluScalar z - a = (pred - a) / 2 ∧ |pred - z| = |reluScalar z - a|) := by
  dsimp only
  have hL : ((neuralSheaf N (patternOfPreAct (fun m ↦ ω (.ew m.castSucc))) LinearMap.id).laplacian
      (embedState N.widths xIn ω) (.vz ℓ.castSucc)).ofLp j =
      ((ω (.ew ℓ.castSucc)).ofLp j - (weightEdgePred N xIn ω ℓ.castSucc).ofLp j) +
        ((ω (.ew ℓ.castSucc)).ofLp j - (ω (.ea ℓ)).ofLp j) := by
    rw [laplacian_neuralSheaf_vz_apply, patternOfPreAct_apply]; simp [hz]
  refine ⟨hL, fun h0 ↦ ?_⟩
  rw [hL] at h0
  have hrel : reluScalar ((ω (.ew ℓ.castSucc)).ofLp j) = (ω (.ew ℓ.castSucc)).ofLp j :=
    reluScalar_of_nonneg hz
  exact ⟨by linarith, by linarith, by rw [hrel]; linarith, by rw [hrel]; congr 1; linarith⟩

/-- **Per-edge discord balance (strictly active neuron, `0 < z_j`)**: directly on
`stateNeuralSheaf`, both incident edges pull on `z_j`, yielding midpoint equilibrium and equal
edgewise discord magnitudes. -/
theorem perEdgeDiscordBalance_stateNeuralSheaf_active {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0))) (ω : FreeCoords N.widths) (ℓ : Fin k)
    (j : Fin (N.widths ℓ.castSucc.succ)) (hz : 0 < (ω (.ew ℓ.castSucc)).ofLp j) :
    let z := (ω (.ew ℓ.castSucc)).ofLp j
    let a := (ω (.ea ℓ)).ofLp j
    let pred := (weightEdgePred N xIn ω ℓ.castSucc).ofLp j
    let Lz := ((stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id).laplacian
      (embedState N.widths xIn ω) (.vz ℓ.castSucc)).ofLp j
    Lz = (z - pred) + (z - a) ∧
    (Lz = 0 → z = (pred + a) / 2 ∧ pred - z = (pred - a) / 2 ∧
      reluScalar z - a = (pred - a) / 2 ∧ |pred - z| = |reluScalar z - a|) := by
  dsimp only
  have hL : ((stateNeuralSheaf N (embedState N.widths xIn ω) LinearMap.id).laplacian
      (embedState N.widths xIn ω) (.vz ℓ.castSucc)).ofLp j =
      ((ω (.ew ℓ.castSucc)).ofLp j - (weightEdgePred N xIn ω ℓ.castSucc).ofLp j) +
        ((ω (.ew ℓ.castSucc)).ofLp j - (ω (.ea ℓ)).ofLp j) := by
    rw [stateNeuralSheaf_def, patternOfCochain_embedState, laplacian_neuralSheaf_vz_apply,
      patternOfFreeCoords_eq_true_of_pos N xIn ω ℓ j hz]; simp
  refine ⟨hL, fun h0 ↦ ?_⟩
  rw [hL] at h0
  have hrel : reluScalar ((ω (.ew ℓ.castSucc)).ofLp j) = (ω (.ew ℓ.castSucc)).ofLp j :=
    reluScalar_of_nonneg hz.le
  exact ⟨by linarith, by linarith, by rw [hrel]; linarith, by rw [hrel]; congr 1; linarith⟩

end PerEdgeDiscordBalance

end Papers.arxiv_2603_14831
