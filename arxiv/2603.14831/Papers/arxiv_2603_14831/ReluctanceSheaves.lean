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
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_14831.Defs
public import Papers.arxiv_2603_14831.JointTraining

import Mathlib.Data.Fintype.Sum
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Reluctance Sheaf Augmentation (`ℱ^{Ω,λ}` and `ℋ^{W,μ}`)

Formalizes Appendix B.2 (`ap:regularization`, `fig:regularization`) of `arXiv:2603.14831`, showing
that `L²` state and weight regularization (with arbitrary reference anchors `(ω₀, P₀)` or zero)
is exact unregularized sheaf diffusion on reluctance-augmented state and parameter sheaves:

1. **State reluctance sheaf** `reluctanceStateSheaf` on `reluctanceStateGraph`: one anchor vertex
   and reluctance edge per reduced free coordinate (`fig:reg-opinion`), with exact discord identity
   `discord_reluctanceStateSheaf` and gradient equivalence
   `extractReducedFreeCoords_laplacian_reluctanceStateSheaf`.
2. **Parameter reluctance sheaf** `reluctanceParamSheaf` on `reluctanceParamGraph`: one anchor
   vertex and reluctance edge per trainable weight block (`fig:reg-structure`), with exact discord
   identities (`discord_reluctanceParamSheaf_general`, `discord_reluctanceParamSheaf`) and
   projected Laplacian equivalence `projParamTrainable_laplacian_reluctanceParamSheaf`.

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  `\label{ap:regularization}`,
  `\label{eq:regularized-general-dynamics}`.

## Formalization Notes

None.
-/

public section

open CellularSheaf Filter Function Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2603_14831

section ReluctanceSheaves

/-- Vertices of the state reluctance sheaf: original neural graph vertices plus one anchor
vertex per reduced free coordinate (`fig:reg-opinion`). -/
abbrev ReluctanceStateVertex (k : ℕ) : Type := NeuralVertex k ⊕ ReducedEdge k

/-- Edges of the state reluctance sheaf: original neural graph edges plus one reluctance edge
per reduced free coordinate (`fig:reg-opinion`). -/
abbrev ReluctanceStateEdge (k : ℕ) : Type := NeuralEdge k ⊕ ReducedEdge k

/-- Dynamic vertex of `neuralGraph k` corresponding to each reduced free coordinate. -/
abbrev reducedEdgeDynVertex {k : ℕ} : ReducedEdge k → NeuralVertex k
  | .rw ℓ => .vz ℓ
  | .ra ℓ => .va ℓ

/-- Oriented graph of the reluctance-augmented state sheaf (`fig:reg-opinion`). -/
@[expose] def reluctanceStateGraph (k : ℕ) :
    OrientedGraph (ReluctanceStateVertex k) (ReluctanceStateEdge k) where
  src | .inl e => .inl ((neuralGraph k).src e) | .inr r => .inr r
  tgt | .inl e => .inl ((neuralGraph k).tgt e) | .inr r => .inl (reducedEdgeDynVertex r)

@[simp] theorem reluctanceStateGraph_src_inl (k : ℕ) (e : NeuralEdge k) :
    (reluctanceStateGraph k).src (.inl e) = .inl ((neuralGraph k).src e) := by rfl
@[simp] theorem reluctanceStateGraph_tgt_inl (k : ℕ) (e : NeuralEdge k) :
    (reluctanceStateGraph k).tgt (.inl e) = .inl ((neuralGraph k).tgt e) := by rfl
@[simp] theorem reluctanceStateGraph_src_inr (k : ℕ) (r : ReducedEdge k) :
    (reluctanceStateGraph k).src (.inr r) = .inr r := by rfl
@[simp] theorem reluctanceStateGraph_tgt_inr (k : ℕ) (r : ReducedEdge k) :
    (reluctanceStateGraph k).tgt (.inr r) = .inl (reducedEdgeDynVertex r) := by rfl

/-- The reluctance-augmented state graph is loopless. -/
theorem reluctanceStateGraph_isLoopless (k : ℕ) : (reluctanceStateGraph k).IsLoopless := by
  rw [OrientedGraph.isLoopless_iff]; intro e h
  rcases e with e | r
  · exact (OrientedGraph.isLoopless_iff _).mp (neuralGraph_isLoopless k) e (Sum.inl.inj h)
  · cases h

/-- Coordinate index type for vertex stalks of `reluctanceStateSheaf`. -/
abbrev ReluctanceStateVertexIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    ReluctanceStateVertex k → Type
  | .inl v => VertexStalkIdx widths v
  | .inr r => EdgeStalkIdx widths r.toNeuralEdge

/-- Coordinate index type for edge stalks of `reluctanceStateSheaf`. -/
abbrev ReluctanceStateEdgeIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    ReluctanceStateEdge k → Type
  | .inl e => EdgeStalkIdx widths e
  | .inr r => EdgeStalkIdx widths r.toNeuralEdge

instance instFintypeReluctanceStateVertexIdx {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (v : ReluctanceStateVertex k) : Fintype (ReluctanceStateVertexIdx widths v) :=
  match v with
  | .inl v => inferInstanceAs (Fintype (VertexStalkIdx widths v))
  | .inr r => inferInstanceAs (Fintype (EdgeStalkIdx widths r.toNeuralEdge))

instance instDecidableEqReluctanceStateVertexIdx {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (v : ReluctanceStateVertex k) : DecidableEq (ReluctanceStateVertexIdx widths v) :=
  match v with
  | .inl v => inferInstanceAs (DecidableEq (VertexStalkIdx widths v))
  | .inr r => inferInstanceAs (DecidableEq (EdgeStalkIdx widths r.toNeuralEdge))

instance instFintypeReluctanceStateEdgeIdx {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (e : ReluctanceStateEdge k) : Fintype (ReluctanceStateEdgeIdx widths e) :=
  match e with
  | .inl e => inferInstanceAs (Fintype (EdgeStalkIdx widths e))
  | .inr r => inferInstanceAs (Fintype (EdgeStalkIdx widths r.toNeuralEdge))

instance instDecidableEqReluctanceStateEdgeIdx {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (e : ReluctanceStateEdge k) : DecidableEq (ReluctanceStateEdgeIdx widths e) :=
  match e with
  | .inl e => inferInstanceAs (DecidableEq (EdgeStalkIdx widths e))
  | .inr r => inferInstanceAs (DecidableEq (EdgeStalkIdx widths r.toNeuralEdge))

/-- Vertex stalks of the state reluctance sheaf. -/
abbrev reluctanceStateVertexStalk {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (v : ReluctanceStateVertex k) : Type :=
  EuclideanSpace ℝ (ReluctanceStateVertexIdx widths v)

/-- Edge stalks of the state reluctance sheaf. -/
abbrev reluctanceStateEdgeStalk {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (e : ReluctanceStateEdge k) : Type :=
  EuclideanSpace ℝ (ReluctanceStateEdgeIdx widths e)

/-- Reluctance-augmented state sheaf `ℱ^{Ω,λ}` (`ap:regularization`, `fig:reg-opinion`), adding
one anchor vertex and reluctance edge per free coordinate with restriction maps `√λ I` (or
`√λ P`) at the dynamic vertex and `√λ I` at the anchor vertex. -/
noncomputable def reluctanceStateSheaf {k : ℕ} (N : ReLUNetwork k) (σ : ActPattern N.widths)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))) (lam : ℝ) :
    Sheaf (reluctanceStateGraph k) (reluctanceStateVertexStalk N.widths)
      (reluctanceStateEdgeStalk N.widths) where
  srcMap
    | .inl e => (neuralSheaf N σ φOut).srcMap e
    | .inr _ => Real.sqrt lam • LinearMap.id
  tgtMap
    | .inl e => (neuralSheaf N σ φOut).tgtMap e
    | .inr r => match r with
        | .rw _ => Real.sqrt lam • LinearMap.id
        | .ra _ => Real.sqrt lam • projFirstLinear

/-- Assemble a `0`-cochain on `reluctanceStateGraph k` from a base `0`-cochain `x` and anchor
values `ω₀`. -/
noncomputable def joinStateCochain {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (ω₀ : ReducedFreeCoords widths) :
    ZeroCochain (reluctanceStateVertexStalk widths) :=
  WithLp.toLp 2 fun | .inl v => x v | .inr r => ω₀ r

/-- Extract the base neural-graph `0`-cochain from a `0`-cochain on `reluctanceStateGraph k`. -/
noncomputable def baseStateCochain {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (reluctanceStateVertexStalk widths)) :
    ZeroCochain (vertexStalk widths) :=
  WithLp.toLp 2 fun v ↦ x (.inl v)

/-- Embed boundary data `(xIn, yTarget)`, free state `ω`, and anchor `ω₀` into the reluctance
state sheaf. -/
noncomputable def reluctanceEmbedState {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (ω ω₀ : ReducedFreeCoords widths) :
    ZeroCochain (reluctanceStateVertexStalk widths) :=
  joinStateCochain (reducedEmbedState widths xIn yTarget ω) ω₀

@[simp] theorem joinStateCochain_inl {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (ω₀ : ReducedFreeCoords widths)
    (v : NeuralVertex k) : joinStateCochain x ω₀ (.inl v) = x v := by rfl

@[simp] theorem joinStateCochain_inr {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (ω₀ : ReducedFreeCoords widths)
    (r : ReducedEdge k) : joinStateCochain x ω₀ (.inr r) = ω₀ r := by rfl

@[simp] theorem baseStateCochain_apply {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (reluctanceStateVertexStalk widths)) (v : NeuralVertex k) :
    baseStateCochain x v = x (.inl v) := by rfl

@[simp] theorem baseStateCochain_joinStateCochain {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (ω₀ : ReducedFreeCoords widths) :
    baseStateCochain (joinStateCochain x ω₀) = x := by ext v : 1; rfl

theorem reluctanceEmbedState_def {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (ω ω₀ : ReducedFreeCoords widths) :
    reluctanceEmbedState widths xIn yTarget ω ω₀ =
      joinStateCochain (reducedEmbedState widths xIn yTarget ω) ω₀ := by
  rfl

private lemma coboundary_reluctanceStateSheaf_inl {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (lam : ℝ) (x : ZeroCochain (vertexStalk N.widths)) (ω₀ : ReducedFreeCoords N.widths)
    (e : NeuralEdge k) :
    ((reluctanceStateSheaf N σ φOut lam).coboundary (joinStateCochain x ω₀)) (.inl e) =
      ((neuralSheaf N σ φOut).coboundary x) e := by
  rw [Sheaf.coboundary_apply, Sheaf.coboundary_apply]; rfl

private lemma coboundary_reluctanceStateSheaf_inr_embed {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (lam : ℝ) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (ω ω₀ : ReducedFreeCoords N.widths) (r : ReducedEdge k) :
    ((reluctanceStateSheaf N σ φOut lam).coboundary
        (reluctanceEmbedState N.widths xIn yTarget ω ω₀)) (.inr r) =
      Real.sqrt lam • (ω r - ω₀ r) := by
  rw [Sheaf.coboundary_apply]
  cases r with
  | rw ℓ =>
      ext i
      change (Real.sqrt lam • reducedEmbedState N.widths xIn yTarget ω (.vz ℓ)).ofLp i -
          (Real.sqrt lam • ω₀ (.rw ℓ)).ofLp i =
        (Real.sqrt lam • (ω (.rw ℓ) - ω₀ (.rw ℓ))).ofLp i
      simp [PiLp.sub_apply, PiLp.smul_apply]; ring
  | ra ℓ =>
      ext i
      change (Real.sqrt lam • projFirstLinear
          (reducedEmbedState N.widths xIn yTarget ω (.va ℓ))).ofLp i -
          (Real.sqrt lam • ω₀ (.ra ℓ)).ofLp i =
        (Real.sqrt lam • (ω (.ra ℓ) - ω₀ (.ra ℓ))).ofLp i
      simp [PiLp.sub_apply, PiLp.smul_apply]; ring

private lemma coboundary_reluctanceStateSheaf_inr_freeInclude {k : ℕ} (N : ReLUNetwork k)
    (σ : ActPattern N.widths)
    (φOut : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (lam : ℝ) (h : ReducedFreeCoords N.widths) (r : ReducedEdge k) :
    ((reluctanceStateSheaf N σ φOut lam).coboundary
        (joinStateCochain (reducedFreeInclude N.widths h) 0)) (.inr r) =
      Real.sqrt lam • h r := by
  rw [Sheaf.coboundary_apply]
  cases r with
  | rw ℓ =>
      ext i
      change (Real.sqrt lam • reducedFreeInclude N.widths h (.vz ℓ)).ofLp i -
          (Real.sqrt lam • ((0 : ReducedFreeCoords N.widths) (.rw ℓ))).ofLp i =
        (Real.sqrt lam • h (.rw ℓ)).ofLp i
      simp [reducedFreeInclude_vz]
  | ra ℓ =>
      ext i
      change (Real.sqrt lam • projFirstLinear (reducedFreeInclude N.widths h (.va ℓ))).ofLp i -
          (Real.sqrt lam • ((0 : ReducedFreeCoords N.widths) (.ra ℓ))).ofLp i =
        (Real.sqrt lam • h (.ra ℓ)).ofLp i
      simp [reducedFreeInclude_va, projFirstLinear_extVec]

private lemma discord_reluctanceStateSheaf_net {k : ℕ} (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (σ : ActPattern N.widths) {lam : ℝ} (hlam : 0 ≤ lam)
    (ω ω₀ : ReducedFreeCoords N.widths) :
    (1 / 2 : ℝ) * (reluctanceStateSheaf N σ LinearMap.id lam).discord
        (reluctanceEmbedState N.widths xIn yTarget ω ω₀) =
      (1 / 2 : ℝ) * (neuralSheaf N σ LinearMap.id).discord
          (reducedEmbedState N.widths xIn yTarget ω) +
        (lam / 2 : ℝ) * ‖ω - ω₀‖ ^ 2 := by
  let G := reluctanceStateSheaf N σ LinearMap.id lam
  let x := reluctanceEmbedState N.widths xIn yTarget ω ω₀
  rw [G.discord_eq_sum, Fintype.sum_sum_type]
  have h1 : (∑ e : NeuralEdge k, ‖(G.coboundary x) (.inl e)‖ ^ 2) =
      (neuralSheaf N σ LinearMap.id).discord (reducedEmbedState N.widths xIn yTarget ω) := by
    rw [Sheaf.discord_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only [x]; rw [reluctanceEmbedState_def, coboundary_reluctanceStateSheaf_inl]
  have h2 : (∑ r : ReducedEdge k, ‖(G.coboundary x) (.inr r)‖ ^ 2) = lam * ‖ω - ω₀‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change ‖(G.coboundary x) (.inr r)‖ ^ 2 = lam * ‖ω r - ω₀ r‖ ^ 2
    rw [coboundary_reluctanceStateSheaf_inr_embed, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hlam]
  rw [h1, h2, mul_add]
  ring

/-- Half-discord of `reluctanceStateSheaf` at `(xIn, yTarget, ω, ω₀)` equals
`jointTrainingEnergy + (λ / 2) ‖ω - ω₀‖²` (`ap:regularization`). -/
theorem discord_reluctanceStateSheaf {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (P : TrainableParams widths)
    {lam : ℝ} (hlam : 0 ≤ lam) (ω ω₀ : ReducedFreeCoords widths) :
    (1 / 2 : ℝ) * (reluctanceStateSheaf P.toReLUNetwork σ LinearMap.id lam).discord
        (reluctanceEmbedState widths xIn yTarget ω ω₀) =
      jointTrainingEnergy xIn yTarget σ ω P + (lam / 2 : ℝ) * ‖ω - ω₀‖ ^ 2 := by
  refine (discord_reluctanceStateSheaf_net P.toReLUNetwork xIn yTarget σ hlam ω ω₀).trans ?_
  rw [jointTrainingEnergy_def]; rfl

private lemma extractReducedFreeCoords_laplacian_reluctanceStateSheaf_net {k : ℕ}
    (N : ReLUNetwork k)
    (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
    (σ : ActPattern N.widths) {lam : ℝ} (hlam : 0 ≤ lam)
    (ω ω₀ : ReducedFreeCoords N.widths) :
    extractReducedFreeCoords N.widths (baseStateCochain
        ((reluctanceStateSheaf N σ LinearMap.id lam).laplacian
          (reluctanceEmbedState N.widths xIn yTarget ω ω₀))) =
      extractReducedFreeCoords N.widths
        ((neuralSheaf N σ LinearMap.id).laplacian
          (reducedEmbedState N.widths xIn yTarget ω)) + lam • (ω - ω₀) := by
  let G := reluctanceStateSheaf N σ LinearMap.id lam
  let F := neuralSheaf N σ LinearMap.id
  let x := reducedEmbedState N.widths xIn yTarget ω
  let xAug := reluctanceEmbedState N.widths xIn yTarget ω ω₀
  refine ext_inner_right ℝ fun h ↦ ?_
  let hAug : ZeroCochain (reluctanceStateVertexStalk N.widths) :=
    joinStateCochain (reducedFreeInclude N.widths h) 0
  have hl : inner ℝ (extractReducedFreeCoords N.widths (baseStateCochain (G.laplacian xAug))) h =
      inner ℝ (G.laplacian xAug) hAug := by
    rw [← reducedFreeInclude_adjoint_eq, ContinuousLinearMap.adjoint_inner_left,
      LinearIsometry.coe_toContinuousLinearMap, ZeroCochain.inner_eq_sum, ZeroCochain.inner_eq_sum,
      Fintype.sum_sum_type]
    have hzero : (∑ r : ReducedEdge k, inner ℝ (G.laplacian xAug (.inr r)) (hAug (.inr r))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [hAug]
    rw [hzero, add_zero]
    rfl
  have hr : inner ℝ (extractReducedFreeCoords N.widths (F.laplacian x) + lam • (ω - ω₀)) h =
      inner ℝ (F.laplacian x) (reducedFreeInclude N.widths h) + lam * inner ℝ (ω - ω₀) h := by
    rw [inner_add_left, real_inner_smul_left, ← reducedFreeInclude_adjoint_eq,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
  rw [hl, hr, G.inner_laplacian_left, F.inner_laplacian_left, OneCochain.inner_eq_sum,
    OneCochain.inner_eq_sum, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only [xAug]
    rw [reluctanceEmbedState_def, coboundary_reluctanceStateSheaf_inl,
      coboundary_reluctanceStateSheaf_inl]
  · rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coboundary_reluctanceStateSheaf_inr_embed, coboundary_reluctanceStateSheaf_inr_freeInclude,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hlam]
    rfl

/-- Extracting the reduced free coordinates of the Laplacian of `reluctanceStateSheaf` yields
`∇_ω Ψ(ω, P) + λ (ω - ω₀)` (`eq:regularized-general-dynamics` line 1). -/
theorem extractReducedFreeCoords_laplacian_reluctanceStateSheaf {k : ℕ}
    {widths : Fin (k + 2) → ℕ}
    (xIn : EuclideanSpace ℝ (Fin (widths 0)))
    (yTarget : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))
    (σ : ActPattern widths) (P : TrainableParams widths)
    {lam : ℝ} (hlam : 0 ≤ lam) (ω ω₀ : ReducedFreeCoords widths) :
    extractReducedFreeCoords widths (baseStateCochain
        ((reluctanceStateSheaf P.toReLUNetwork σ LinearMap.id lam).laplacian
          (reluctanceEmbedState widths xIn yTarget ω ω₀))) =
      extractReducedFreeCoords widths
        ((neuralSheaf P.toReLUNetwork σ LinearMap.id).laplacian
          (reducedEmbedState widths xIn yTarget ω)) + lam • (ω - ω₀) :=
  extractReducedFreeCoords_laplacian_reluctanceStateSheaf_net
    P.toReLUNetwork xIn yTarget σ hlam ω ω₀

/-- Vertices of the parameter reluctance sheaf: original neural vertices plus one anchor vertex
per trainable weight layer (`fig:reg-structure`). -/
abbrev ReluctanceParamVertex (k : ℕ) : Type := NeuralVertex k ⊕ Fin (k + 1)

/-- Edges of the parameter reluctance sheaf: original neural edges plus one reluctance edge per
trainable weight layer (`fig:reg-structure`). -/
abbrev ReluctanceParamEdge (k : ℕ) : Type := NeuralEdge k ⊕ Fin (k + 1)

/-- Oriented graph of the reluctance-augmented parameter sheaf (`fig:reg-structure`). -/
@[expose] def reluctanceParamGraph (k : ℕ) :
    OrientedGraph (ReluctanceParamVertex k) (ReluctanceParamEdge k) where
  src | .inl e => .inl ((neuralGraph k).src e) | .inr ℓ => .inr ℓ
  tgt | .inl e => .inl ((neuralGraph k).tgt e) | .inr ℓ => .inl ((neuralGraph k).src (.ew ℓ))

@[simp] theorem reluctanceParamGraph_src_inl (k : ℕ) (e : NeuralEdge k) :
    (reluctanceParamGraph k).src (.inl e) = .inl ((neuralGraph k).src e) := by rfl
@[simp] theorem reluctanceParamGraph_tgt_inl (k : ℕ) (e : NeuralEdge k) :
    (reluctanceParamGraph k).tgt (.inl e) = .inl ((neuralGraph k).tgt e) := by rfl
@[simp] theorem reluctanceParamGraph_src_inr (k : ℕ) (ℓ : Fin (k + 1)) :
    (reluctanceParamGraph k).src (.inr ℓ) = .inr ℓ := by rfl
@[simp] theorem reluctanceParamGraph_tgt_inr (k : ℕ) (ℓ : Fin (k + 1)) :
    (reluctanceParamGraph k).tgt (.inr ℓ) = .inl ((neuralGraph k).src (.ew ℓ)) := by rfl

/-- The reluctance-augmented parameter graph is loopless. -/
theorem reluctanceParamGraph_isLoopless (k : ℕ) : (reluctanceParamGraph k).IsLoopless := by
  rw [OrientedGraph.isLoopless_iff]; intro e h
  rcases e with e | ℓ
  · exact (OrientedGraph.isLoopless_iff _).mp (neuralGraph_isLoopless k) e (Sum.inl.inj h)
  · cases h

/-- Block index type at each vertex of `reluctanceParamGraph k`. -/
abbrev ReluctanceParamIncIdx {k : ℕ} : ReluctanceParamVertex k → Type
  | .inl v => {e : NeuralEdge k // (neuralGraph k).src e = v ∨ (neuralGraph k).tgt e = v}
  | .inr _ => Unit

/-- Coordinate index type for each vertex-stalk block of `reluctanceParamGraph k`. -/
abbrev ReluctanceParamBlockIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    ∀ v : ReluctanceParamVertex k, ReluctanceParamIncIdx v → Type
  | .inl v, e => EdgeStalkIdx widths e.1 × VertexStalkIdx widths v
  | .inr ℓ, _ =>
      EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))

/-- Coordinate index type for edge stalks of `reluctanceParamGraph k`. -/
abbrev ReluctanceParamEdgeIdx {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    ReluctanceParamEdge k → Type
  | .inl e => ParamEdgeStalkIdx widths e
  | .inr ℓ =>
      EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))

instance instFintypeReluctanceParamIncIdx {k : ℕ} (v : ReluctanceParamVertex k) :
    Fintype (ReluctanceParamIncIdx v) :=
  match v with
  | .inl v => inferInstanceAs (Fintype
      {e : NeuralEdge k // (neuralGraph k).src e = v ∨ (neuralGraph k).tgt e = v})
  | .inr _ => inferInstanceAs (Fintype Unit)

instance instDecidableEqReluctanceParamIncIdx {k : ℕ} (v : ReluctanceParamVertex k) :
    DecidableEq (ReluctanceParamIncIdx v) :=
  match v with
  | .inl v => inferInstanceAs (DecidableEq
      {e : NeuralEdge k // (neuralGraph k).src e = v ∨ (neuralGraph k).tgt e = v})
  | .inr _ => inferInstanceAs (DecidableEq Unit)

instance instFintypeReluctanceParamBlockIdx {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (v : ReluctanceParamVertex k) (i : ReluctanceParamIncIdx v) :
    Fintype (ReluctanceParamBlockIdx widths v i) :=
  match v, i with
  | .inl v, e => inferInstanceAs (Fintype (EdgeStalkIdx widths e.1 × VertexStalkIdx widths v))
  | .inr ℓ, _ => inferInstanceAs (Fintype
      (EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))))

instance instFintypeReluctanceParamEdgeIdx {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (e : ReluctanceParamEdge k) : Fintype (ReluctanceParamEdgeIdx widths e) :=
  match e with
  | .inl e => inferInstanceAs (Fintype (ParamEdgeStalkIdx widths e))
  | .inr ℓ => inferInstanceAs (Fintype
      (EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))))

/-- Vertex stalks of the parameter reluctance sheaf (`ℋ^{W,μ}`). -/
abbrev reluctanceParamVertexStalk {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (v : ReluctanceParamVertex k) : Type :=
  PiLp 2 (fun i : ReluctanceParamIncIdx v ↦
    EuclideanSpace ℝ (ReluctanceParamBlockIdx widths v i))

/-- Edge stalks of the parameter reluctance sheaf (`ℋ^{W,μ}`). -/
abbrev reluctanceParamEdgeStalk {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (e : ReluctanceParamEdge k) : Type :=
  EuclideanSpace ℝ (ReluctanceParamEdgeIdx widths e)

/-- Reluctance-augmented parameter sheaf `ℋ^{W,μ}` (`ap:regularization`, `fig:reg-structure`),
adding one anchor vertex and reluctance edge per weight layer `ℓ` with restriction maps
`√μ P` (extracting the `.ew ℓ` block at `src (.ew ℓ)`) and `√μ I` at the anchor vertex. -/
noncomputable def reluctanceParamSheaf {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (mu : ℝ) :
    Sheaf (reluctanceParamGraph k) (reluctanceParamVertexStalk widths)
      (reluctanceParamEdgeStalk widths) where
  srcMap
    | .inl e => (paramSheaf x).srcMap e
    | .inr ℓ => Real.sqrt mu • (PiLp.proj (𝕜 := ℝ) 2
        (fun _ : Unit ↦ EuclideanSpace ℝ
          (EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))))
        ()).toLinearMap
  tgtMap
    | .inl e => (paramSheaf x).tgtMap e
    | .inr ℓ => Real.sqrt mu • (PiLp.proj (𝕜 := ℝ) 2
        (fun e' : {e' : NeuralEdge k //
            (neuralGraph k).src e' = (neuralGraph k).src (.ew ℓ) ∨
              (neuralGraph k).tgt e' = (neuralGraph k).src (.ew ℓ)} ↦
          EuclideanSpace ℝ
            (EdgeStalkIdx widths e'.1 × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))))
        ⟨.ew ℓ, Or.inl rfl⟩).toLinearMap

/-- Assemble a `0`-cochain on `reluctanceParamGraph k` from a base parameter cochain `ρ` and
layerwise anchor matrix blocks `anc`. -/
noncomputable def joinParamCochain {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ρ : ZeroCochain (ParamVertexStalk widths))
    (anc : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ
      (EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ)))) :
    ZeroCochain (reluctanceParamVertexStalk widths) :=
  WithLp.toLp 2 fun | .inl v => ρ v | .inr ℓ => WithLp.toLp 2 (fun _ : Unit ↦ anc ℓ)

/-- Extract the base parameter `0`-cochain from a `0`-cochain on `reluctanceParamGraph k`. -/
noncomputable def baseParamCochain {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ρ : ZeroCochain (reluctanceParamVertexStalk widths)) :
    ZeroCochain (ParamVertexStalk widths) :=
  WithLp.toLp 2 fun v ↦ ρ (.inl v)

/-- Layerwise extended weight-bias matrix block `(W^{(ℓ+1)} | b^{(ℓ+1)})` viewed in the
incident block stalk at `src (.ew ℓ)`. -/
noncomputable def weightSrcBlock {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) (ℓ : Fin (k + 1)) :
    EuclideanSpace ℝ
      (EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))) :=
  Fin.cases (motive := fun ℓ : Fin (k + 1) ↦ EuclideanSpace ℝ
      (EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))))
    (matrixToBlock (extWeightMatrix (P 0).ofLp.1 (P 0).ofLp.2))
    (fun j ↦ matrixToBlock (extWeightMatrix (P j.succ).ofLp.1 (P j.succ).ofLp.2))
    ℓ

@[simp] theorem weightSrcBlock_zero {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) :
    weightSrcBlock P 0 = matrixToBlock (extWeightMatrix (P 0).ofLp.1 (P 0).ofLp.2) := by rfl

@[simp] theorem weightSrcBlock_succ {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) (j : Fin k) :
    weightSrcBlock P j.succ =
      matrixToBlock (extWeightMatrix (P j.succ).ofLp.1 (P j.succ).ofLp.2) := by rfl

/-- Embed trainable parameters `P` (with pattern `σ`) and reference parameters `P₀` into the
reluctance parameter sheaf. -/
noncomputable def reluctanceParamCochain {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P P₀ : TrainableParams widths) (σ : ActPattern widths) :
    ZeroCochain (reluctanceParamVertexStalk widths) :=
  joinParamCochain (paramsToParamCochain P σ) (weightSrcBlock P₀)

@[simp] theorem joinParamCochain_inl {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ρ : ZeroCochain (ParamVertexStalk widths))
    (anc : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ
      (EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))))
    (v : NeuralVertex k) : joinParamCochain ρ anc (.inl v) = ρ v := by rfl

@[simp] theorem joinParamCochain_inr {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ρ : ZeroCochain (ParamVertexStalk widths))
    (anc : ∀ ℓ : Fin (k + 1), EuclideanSpace ℝ
      (EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))))
    (ℓ : Fin (k + 1)) :
    joinParamCochain ρ anc (.inr ℓ) () = anc ℓ := by rfl

@[simp] theorem baseParamCochain_apply {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (ρ : ZeroCochain (reluctanceParamVertexStalk widths)) (v : NeuralVertex k) :
    baseParamCochain ρ v = ρ (.inl v) := by rfl

theorem reluctanceParamCochain_def {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P P₀ : TrainableParams widths) (σ : ActPattern widths) :
    reluctanceParamCochain P P₀ σ =
      joinParamCochain (paramsToParamCochain P σ) (weightSrcBlock P₀) := by
  rfl

private lemma paramsToParamCochain_ew_src {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P : TrainableParams widths) (σ : ActPattern widths) (ℓ : Fin (k + 1)) :
    (paramsToParamCochain P σ ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩ =
      weightSrcBlock P ℓ := by
  induction ℓ using Fin.cases with
  | zero => exact paramsToParamCochain_vx_ew_zero P σ
  | succ j => exact paramsToParamCochain_va_ew_succ P σ j

private lemma inner_matrixToBlock {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    inner ℝ (matrixToBlock A) (matrixToBlock B) = inner ℝ A B := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma extWeightMatrix_sub {m n : ℕ} (W₁ W₀ : Matrix (Fin n) (Fin m) ℝ)
    (b₁ b₀ : EuclideanSpace ℝ (Fin n)) :
    extWeightMatrix (W₁ - W₀) (b₁ - b₀) = extWeightMatrix W₁ b₁ - extWeightMatrix W₀ b₀ := by
  ext i (k | i')
  · simp
  · simp only [extWeightMatrix_apply_inr, Matrix.sub_apply, PiLp.sub_apply]; split_ifs <;> ring

private lemma matrixToBlock_sub {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    matrixToBlock (A - B) = matrixToBlock A - matrixToBlock B := by
  ext ⟨i, j⟩; simp [PiLp.sub_apply]

private lemma weightSrcBlock_sub {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P₁ P₀ : TrainableParams widths) (ℓ : Fin (k + 1)) :
    weightSrcBlock (P₁ - P₀) ℓ = weightSrcBlock P₁ ℓ - weightSrcBlock P₀ ℓ := by
  induction ℓ using Fin.cases with
  | zero =>
      rw [weightSrcBlock_zero, weightSrcBlock_zero, weightSrcBlock_zero]
      exact (congrArg matrixToBlock (extWeightMatrix_sub _ _ _ _)).trans (matrixToBlock_sub _ _)
  | succ j =>
      rw [weightSrcBlock_succ, weightSrcBlock_succ, weightSrcBlock_succ]
      exact (congrArg matrixToBlock (extWeightMatrix_sub _ _ _ _)).trans (matrixToBlock_sub _ _)

private lemma inner_weightSrcBlock_sub {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P₁ P₀ h : TrainableParams widths) (ℓ : Fin (k + 1)) :
    inner ℝ (weightSrcBlock P₁ ℓ - weightSrcBlock P₀ ℓ) (weightSrcBlock h ℓ) =
      inner ℝ (P₁ ℓ - P₀ ℓ) (h ℓ) := by
  rw [← weightSrcBlock_sub P₁ P₀ ℓ]
  induction ℓ using Fin.cases with
  | zero =>
      exact (inner_matrixToBlock _ _).trans
        ((inner_extWeightMatrix _ _ _ _).trans (WithLp.prod_inner_apply _ _).symm)
  | succ j =>
      exact (inner_matrixToBlock _ _).trans
        ((inner_extWeightMatrix _ _ _ _).trans (WithLp.prod_inner_apply _ _).symm)

private lemma norm_sq_weightSrcBlock_sub {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (P P₀ : TrainableParams widths) (ℓ : Fin (k + 1)) :
    ‖weightSrcBlock P ℓ - weightSrcBlock P₀ ℓ‖ ^ 2 = ‖P ℓ - P₀ ℓ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have h := inner_weightSrcBlock_sub P P₀ (P - P₀) ℓ
  rw [weightSrcBlock_sub P P₀ ℓ] at h
  exact h.trans (real_inner_self_eq_norm_sq ((P - P₀) ℓ))

private lemma coboundary_reluctanceParamSheaf_inl {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (mu : ℝ)
    (ρ : ZeroCochain (reluctanceParamVertexStalk widths)) (e : NeuralEdge k) :
    ((reluctanceParamSheaf x mu).coboundary ρ) (.inl e) =
      ((paramSheaf x).coboundary (baseParamCochain ρ)) e := by
  rw [Sheaf.coboundary_apply, Sheaf.coboundary_apply]; rfl

private lemma coboundary_reluctanceParamSheaf_inr {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) (mu : ℝ)
    (ρ : ZeroCochain (reluctanceParamVertexStalk widths)) (ℓ : Fin (k + 1)) :
    ((reluctanceParamSheaf x mu).coboundary ρ) (.inr ℓ) =
      Real.sqrt mu • ((baseParamCochain ρ ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩ -
        ρ (.inr ℓ) ()) := by
  rw [Sheaf.coboundary_apply]
  change Real.sqrt mu • (PiLp.proj (𝕜 := ℝ) 2
        (fun e' : {e' : NeuralEdge k //
            (neuralGraph k).src e' = (neuralGraph k).src (.ew ℓ) ∨
              (neuralGraph k).tgt e' = (neuralGraph k).src (.ew ℓ)} ↦
          EuclideanSpace ℝ
            (EdgeStalkIdx widths e'.1 × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))))
        ⟨.ew ℓ, Or.inl rfl⟩) (ρ (.inl ((neuralGraph k).src (.ew ℓ)))) -
      Real.sqrt mu • (PiLp.proj (𝕜 := ℝ) 2
        (fun _ : Unit ↦ EuclideanSpace ℝ
          (EdgeStalkIdx widths (.ew ℓ) × VertexStalkIdx widths ((neuralGraph k).src (.ew ℓ))))
        ()) (ρ (.inr ℓ)) = _
  rw [PiLp.proj_apply, PiLp.proj_apply, smul_sub, baseParamCochain_apply]

/-- General half-discord decomposition of `reluctanceParamSheaf` (`ap:regularization`). -/
theorem discord_reluctanceParamSheaf_general {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) {mu : ℝ} (hmu : 0 ≤ mu)
    (ρ : ZeroCochain (reluctanceParamVertexStalk widths)) :
    (1 / 2 : ℝ) * (reluctanceParamSheaf x mu).discord ρ =
      (1 / 2 : ℝ) * (paramSheaf x).discord (baseParamCochain ρ) +
        (mu / 2 : ℝ) * ∑ ℓ : Fin (k + 1),
          ‖(baseParamCochain ρ ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩ -
            ρ (.inr ℓ) ()‖ ^ 2 := by
  let H := reluctanceParamSheaf x mu
  rw [H.discord_eq_sum, Fintype.sum_sum_type]
  have h1 : (∑ e : NeuralEdge k, ‖(H.coboundary ρ) (.inl e)‖ ^ 2) =
      (paramSheaf x).discord (baseParamCochain ρ) := by
    rw [Sheaf.discord_eq_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [coboundary_reluctanceParamSheaf_inl]
  have h2 : (∑ ℓ : Fin (k + 1), ‖(H.coboundary ρ) (.inr ℓ)‖ ^ 2) =
      mu * ∑ ℓ : Fin (k + 1),
        ‖(baseParamCochain ρ ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩ -
          ρ (.inr ℓ) ()‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [coboundary_reluctanceParamSheaf_inr, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hmu]
  rw [h1, h2, mul_add]
  ring

/-- Half-discord of `reluctanceParamSheaf` at `(P, P₀)` equals
`(1 / 2) * (paramSheaf x).discord (paramsToParamCochain P σ) + (μ / 2) ‖P - P₀‖²`
(`ap:regularization`). -/
theorem discord_reluctanceParamSheaf {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : ZeroCochain (vertexStalk widths)) {mu : ℝ} (hmu : 0 ≤ mu)
    (P P₀ : TrainableParams widths) (σ : ActPattern widths) :
    (1 / 2 : ℝ) * (reluctanceParamSheaf x mu).discord (reluctanceParamCochain P P₀ σ) =
      (1 / 2 : ℝ) * (paramSheaf x).discord (paramsToParamCochain P σ) +
        (mu / 2 : ℝ) * ‖P - P₀‖ ^ 2 := by
  rw [discord_reluctanceParamSheaf_general x hmu]
  have hbase : baseParamCochain (reluctanceParamCochain P P₀ σ) = paramsToParamCochain P σ := by
    ext v : 1; rfl
  rw [hbase]
  congr 2
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [reluctanceParamCochain_def, joinParamCochain_inr, paramsToParamCochain_ew_src,
    norm_sq_weightSrcBlock_sub]
  rfl

private noncomputable def trainableParamToBaseCochainEntry {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (h : TrainableParams widths) (v : NeuralVertex k) :
    ∀ e' : NeuralEdge k,
      EuclideanSpace ℝ (EdgeStalkIdx widths e' × VertexStalkIdx widths v)
  | .ew ℓ => if hv : (neuralGraph k).src (.ew ℓ) = v then hv ▸ weightSrcBlock h ℓ else 0
  | .ea _ => 0
  | .ey => 0

private noncomputable def trainableParamToBaseCochain {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (h : TrainableParams widths) : ZeroCochain (ParamVertexStalk widths) :=
  WithLp.toLp 2 fun v ↦ WithLp.toLp 2 fun e ↦
    trainableParamToBaseCochainEntry widths h v e.1

private lemma trainableParamToBaseCochain_src_ew {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (h : TrainableParams widths) (ℓ : Fin (k + 1)) :
    (trainableParamToBaseCochain widths h ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩ =
      weightSrcBlock h ℓ := by
  simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]

private lemma inner_blockToMatrix_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ (ι × κ)) (B : Matrix ι κ ℝ) :
    inner ℝ (blockToMatrix A) B = inner ℝ A (matrixToBlock B) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [blockToMatrix_apply, matrixToBlock_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_projParamTrainable_eq {k : ℕ} (widths : Fin (k + 2) → ℕ)
    (ρ : ZeroCochain (ParamVertexStalk widths)) (h : TrainableParams widths) :
    inner ℝ (projParamTrainable widths ρ) h =
      inner ℝ ρ (trainableParamToBaseCochain widths h) := by
  rw [PiLp.inner_apply, ZeroCochain.inner_eq_sum]
  have hL : (∑ ℓ : Fin (k + 1), inner ℝ (projParamTrainable widths ρ ℓ) (h ℓ)) =
      ∑ ℓ : Fin (k + 1), inner ℝ
        ((ρ ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩) (weightSrcBlock h ℓ) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    induction ℓ using Fin.cases with
    | zero =>
        rw [projParamTrainable_zero]
        refine (inner_projTrainableWeightBias_eq _ (h 0)).trans ?_
        rw [extWeightFrobIsometry_apply]
        exact (inner_blockToMatrix_eq _ _).trans
          (congrArg (inner ℝ ((ρ ((neuralGraph k).src (.ew 0))) ⟨.ew 0, Or.inl rfl⟩))
            (weightSrcBlock_zero h).symm)
    | succ j =>
        rw [projParamTrainable_succ]
        refine (inner_projTrainableWeightBias_eq _ (h j.succ)).trans ?_
        rw [extWeightFrobIsometry_apply]
        exact (inner_blockToMatrix_eq _ _).trans
          (congrArg (inner ℝ ((ρ ((neuralGraph k).src (.ew j.succ))) ⟨.ew j.succ, Or.inl rfl⟩))
            (weightSrcBlock_succ h j).symm)
  have hR : (∑ v : NeuralVertex k, inner ℝ (ρ v) (trainableParamToBaseCochain widths h v)) =
      ∑ ℓ : Fin (k + 1), inner ℝ
        ((ρ ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩) (weightSrcBlock h ℓ) := by
    have hv_term : ∀ v : NeuralVertex k,
        inner ℝ (ρ v) (trainableParamToBaseCochain widths h v) =
          match v with
          | .vx => inner ℝ ((ρ .vx) ⟨.ew 0, Or.inl rfl⟩) (weightSrcBlock h 0)
          | .vz _ => 0
          | .va j => inner ℝ ((ρ (.va j)) ⟨.ew j.succ, Or.inl rfl⟩) (weightSrcBlock h j.succ)
          | .vy => 0 := by
      intro v; rw [PiLp.inner_apply]
      cases v with
      | vx =>
          rw [Finset.sum_eq_single ⟨.ew 0, Or.inl rfl⟩]
          · simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
          · intro e _ he; rcases e with ⟨e', he'⟩
            cases e' with
            | ew ℓ =>
                induction ℓ using Fin.cases with
                | zero => exact absurd rfl he
                | succ j =>
                    simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
            | ea _ => simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
            | ey => simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      | vz ℓ =>
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          rcases e with ⟨e', _⟩; cases e' with
          | ew m =>
              have hne : (neuralGraph k).src (.ew m) ≠ .vz ℓ := by
                induction m using Fin.cases <;> simp
              simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry, hne]
          | ea _ => simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
          | ey => simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
      | va j =>
          rw [Finset.sum_eq_single ⟨.ew j.succ, Or.inl rfl⟩]
          · simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
          · intro e _ he; rcases e with ⟨e', he'⟩
            cases e' with
            | ew ℓ =>
                induction ℓ using Fin.cases with
                | zero =>
                    simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
                | succ j' =>
                    by_cases hjj : j' = j
                    · subst hjj; exact absurd rfl he
                    · simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry, hjj]
            | ea _ => simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
            | ey => simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
          · intro hm; exact absurd (Finset.mem_univ _) hm
      | vy =>
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          rcases e with ⟨e', _⟩; cases e' with
          | ew m =>
              have hne : (neuralGraph k).src (.ew m) ≠ .vy := by
                induction m using Fin.cases <;> simp
              simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry, hne]
          | ea _ => simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
          | ey => simp [trainableParamToBaseCochain, trainableParamToBaseCochainEntry]
    let eV : NeuralVertex k ≃ Unit ⊕ Fin (k + 1) ⊕ Fin k ⊕ Unit :=
      { toFun := fun v ↦ match v with
          | .vx => .inl ()
          | .vz ℓ => .inr (.inl ℓ)
          | .va ℓ => .inr (.inr (.inl ℓ))
          | .vy => .inr (.inr (.inr ()))
        invFun := fun s ↦ match s with
          | .inl () => .vx
          | .inr (.inl ℓ) => .vz ℓ
          | .inr (.inr (.inl ℓ)) => .va ℓ
          | .inr (.inr (.inr ())) => .vy
        left_inv v := by cases v <;> rfl
        right_inv s := by rcases s with ⟨⟩ | ℓ | ℓ | ⟨⟩ <;> rfl }
    let gV : Unit ⊕ Fin (k + 1) ⊕ Fin k ⊕ Unit → ℝ
      | .inl () => inner ℝ ((ρ .vx) ⟨.ew 0, Or.inl rfl⟩) (weightSrcBlock h 0)
      | .inr (.inl _) => 0
      | .inr (.inr (.inl j)) =>
          inner ℝ ((ρ (.va j)) ⟨.ew j.succ, Or.inl rfl⟩) (weightSrcBlock h j.succ)
      | .inr (.inr (.inr ())) => 0
    simp_rw [hv_term]
    rw [Fintype.sum_equiv eV _ gV (fun v ↦ by cases v <;> rfl)]
    simp only [gV, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, Finset.sum_const_zero, add_zero, zero_add]
    rw [Fin.sum_univ_succ]; rfl
  exact hL.trans hR.symm

/-- **Reluctance parameter-sheaf Laplacian identity (`eq:regularized-general-dynamics` line 2)**:
applying `projParamTrainable` to the base part of `(reluctanceParamSheaf x μ).laplacian` at
`reluctanceParamCochain P P₀ σ` equals `∇_P Ψ + μ (P - P₀)`. -/
theorem projParamTrainable_laplacian_reluctanceParamSheaf {k : ℕ}
    {widths : Fin (k + 2) → ℕ} (x : ZeroCochain (vertexStalk widths))
    {mu : ℝ} (hmu : 0 ≤ mu) (P P₀ : TrainableParams widths) (σ : ActPattern widths) :
    projParamTrainable widths (baseParamCochain
        ((reluctanceParamSheaf x mu).laplacian (reluctanceParamCochain P P₀ σ))) =
      trainableDeltaGrad x ((neuralSheaf P.toReLUNetwork σ LinearMap.id).coboundary x) +
        mu • (P - P₀) := by
  rw [← projParamTrainable_laplacian_networkToParamCochain x σ P]
  refine ext_inner_right ℝ fun h ↦ ?_
  let H := reluctanceParamSheaf x mu
  let F := paramSheaf x
  let ρAug := reluctanceParamCochain P P₀ σ
  let u := trainableParamToBaseCochain widths h
  let uAug : ZeroCochain (reluctanceParamVertexStalk widths) := joinParamCochain u 0
  have hl : inner ℝ (projParamTrainable widths (baseParamCochain (H.laplacian ρAug))) h =
      inner ℝ (H.laplacian ρAug) uAug := by
    rw [inner_projParamTrainable_eq, ZeroCochain.inner_eq_sum, ZeroCochain.inner_eq_sum,
      Fintype.sum_sum_type]
    have hz : (∑ ℓ : Fin (k + 1), inner ℝ (H.laplacian ρAug (.inr ℓ)) (uAug (.inr ℓ))) = 0 :=
      Finset.sum_eq_zero fun ℓ _ ↦ by
        rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun unitVal _ ↦ ?_
        rcases unitVal with ⟨⟩; simp [uAug]
    rw [hz, add_zero]
    rfl
  have hsmul : inner ℝ (mu • (P - P₀)) h = mu * inner ℝ (P - P₀) h := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [PiLp.smul_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply, mul_add]
    congr 1
    · simpa [conj_trivial] using
        Matrix.frobenius_inner_smul_left mu ((P - P₀) ℓ).ofLp.1 (h ℓ).ofLp.1
    · exact real_inner_smul_left ((P - P₀) ℓ).ofLp.2 (h ℓ).ofLp.2 mu
  have hr : inner ℝ (projParamTrainable widths (F.laplacian (paramsToParamCochain P σ)) +
        mu • (P - P₀)) h =
      inner ℝ (F.laplacian (paramsToParamCochain P σ)) u + mu * inner ℝ (P - P₀) h := by
    rw [inner_add_left, hsmul, inner_projParamTrainable_eq]
  change inner ℝ (projParamTrainable widths (baseParamCochain (H.laplacian ρAug))) h =
    inner ℝ (projParamTrainable widths (F.laplacian (paramsToParamCochain P σ)) +
      mu • (P - P₀)) h
  rw [hl, hr, H.inner_laplacian_left, F.inner_laplacian_left, OneCochain.inner_eq_sum,
    OneCochain.inner_eq_sum, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [coboundary_reluctanceParamSheaf_inl, coboundary_reluctanceParamSheaf_inl]
    rfl
  · rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [coboundary_reluctanceParamSheaf_inr, coboundary_reluctanceParamSheaf_inr]
    have h1 : (baseParamCochain ρAug ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩ -
        ρAug (.inr ℓ) () = weightSrcBlock P ℓ - weightSrcBlock P₀ ℓ := by
      change (paramsToParamCochain P σ ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩ -
          weightSrcBlock P₀ ℓ = _
      rw [paramsToParamCochain_ew_src]
    have h2 : (baseParamCochain uAug ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩ -
        uAug (.inr ℓ) () = weightSrcBlock h ℓ := by
      change (u ((neuralGraph k).src (.ew ℓ))) ⟨.ew ℓ, Or.inl rfl⟩ - 0 = _
      rw [sub_zero, trainableParamToBaseCochain_src_ew]
    rw [h1, h2, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hmu,
      inner_weightSrcBlock_sub]
    rfl

end ReluctanceSheaves

end Papers.arxiv_2603_14831
