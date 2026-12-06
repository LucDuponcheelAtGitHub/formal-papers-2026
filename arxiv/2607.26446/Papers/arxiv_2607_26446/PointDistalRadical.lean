module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Hanfeng Li, Ruiwen Li, "On the
   denseness of distal points", arXiv:2607.26446v1, https://arxiv.org/abs/2607.26446v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Minimal.Equicontinuous.Basic
public import PaperLib.Dynamics.Minimal.StrictlyAI
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Papers.arxiv_2607_26446.Defs
public import TauCeti.Topology.Algebra.UnitaryGroup

import PaperLib.Dynamics.Topological.Minimal.VeechStructure
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.Compact
import Papers.arxiv_2607_26446.IPStarRecurrence
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.RepresentationTheory.Compact.UnitaryModel

/-!
# Section 5: Point-Distal Radicals

This module formalizes Section 5 and the main radical criterion of Su Gao, Hanfeng Li, and Ruiwen
Li, *On the denseness of distal points* (`arXiv:2607.26446v1`), under standard Lean axioms
together with the Veech–Ellis structure pillar
(`PaperLib.MulAction.exists_isStrictlyAI_almostOneToOneFactor`):

- **Homomorphism spaces** (`HomSpace H Γ`): compact metrizable topology of pointwise convergence
  and continuous conjugation action $(g \cdot \phi)(h) = \phi(g^{-1} h g)$ for normal subgroups
  $H \trianglelefteq G$.
- **$G$-point-distal homomorphisms and extensions** (`IsGPointDistalHom`,
  `IsGPointDistalHom.of_extends`): homomorphisms extending to $G \to \Gamma$ have uniformly
  equicontinuous hence distal orbit closures.
- **Point-distal kernel and Peter–Weyl characterization** (`pointDistalKernel`,
  `mem_pointDistalKernel_iff_unitaryGroup`, `pointDistalKernel_le_inf`): unitary-group reduction
  via the Peter–Weyl theorem and restriction monotonicity for nested normal subgroups.
- **Transfinite point-distal series, stopping ordinal, and radical** (`pointDistalSeries`,
  `pointDistalStoppingOrdinal`, `pointDistalRadical`, `pointDistalKernel_pointDistalRadical`,
  `le_pointDistalRadical_of_pointDistalKernel_eq`, `pointDistalRadical_eq_bot_iff`), together with
  the distal and Bohr kernels and radicals (`IsGDistalHom`, `distalKernel`, `distalRadical`,
  `bohrKernel`, `bohrRadical`).
- **Strictly AI actions and triviality of the point-distal radical**
  (`exists_isDistalPoint_of_isStrictlyAI`, `trivial_action_of_isStrictlyAI_of_pointDistalKernel_eq`,
  `pointDistalRadical_eq_bot_of_dense_isDistalPoint`): every normal subgroup $H$ with
  $H^{\{G\}} = H$ acts trivially on every minimal compact metrizable strictly AI $G$-space, whence
  denseness of distal points in $(2^G, G)$ forces the point-distal radical of $G$ to be trivial.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Uniformity

namespace Papers.arxiv_2607_26446

universe u v w

/-! ### 1. Homomorphism Spaces and Conjugation Actions -/

private theorem metrizableSpace_pi_countable {ι : Type*} {A : ι → Type*} [Countable ι]
    [∀ i, TopologicalSpace (A i)] [∀ i, MetrizableSpace (A i)] : MetrizableSpace (∀ i, A i) := by
  let _ := fun i ↦ TopologicalSpace.pseudoMetrizableSpaceUniformity (A i)
  have _ := fun i ↦ TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (A i)
  infer_instance

/-- The space $\mathrm{Hom}(H, \Gamma)$ of group homomorphisms $H \to \Gamma$, equipped with the
pointwise topology and uniform structure inherited from $\Gamma^H$. -/
structure HomSpace (H : Type u) (Γ : Type v) [Group H] [Group Γ] where
  /-- Underlying group homomorphism $H \to* \Gamma$. -/
  toMonoidHom : H →* Γ

/-- Function coercion on `HomSpace H Γ`. -/
instance instFunLikeHomSpace (H : Type u) (Γ : Type v) [Group H] [Group Γ] :
    FunLike (HomSpace H Γ) H Γ where
  coe φ := ⇑φ.toMonoidHom
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

/-- Multiplicative homomorphism class instance on `HomSpace H Γ`. -/
instance instMonoidHomClassHomSpace (H : Type u) (Γ : Type v) [Group H] [Group Γ] :
    MonoidHomClass (HomSpace H Γ) H Γ where
  map_mul φ := φ.toMonoidHom.map_mul
  map_one φ := φ.toMonoidHom.map_one

section HomSpaceBasic
variable {H : Type u} {Γ : Type v} [Group H] [Group Γ]

/-- Evaluation of `HomSpace.toMonoidHom`. -/
@[simp, grind =] theorem HomSpace.toMonoidHom_apply (φ : HomSpace H Γ) (h : H) :
    φ.toMonoidHom h = φ h := by rfl
/-- Evaluation of a constructed homomorphism `HomSpace.mk f`. -/
@[simp, grind =] theorem HomSpace.mk_apply (f : H →* Γ) (h : H) : (HomSpace.mk f) h = f h := by rfl
/-- Pointwise extensionality on `HomSpace H Γ`. -/
@[ext] theorem HomSpace.ext {φ ψ : HomSpace H Γ} (h : ∀ x : H, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h
/-- Trivial group homomorphism in `HomSpace H Γ`. -/
instance instOneHomSpace : One (HomSpace H Γ) := ⟨⟨1⟩⟩
/-- Pointwise evaluation of `(1 : HomSpace H Γ)`. -/
@[simp, grind =] theorem HomSpace.one_apply (h : H) : (1 : HomSpace H Γ) h = 1 := by rfl
/-- Inhabited instance on `HomSpace H Γ` via the trivial homomorphism. -/
instance instInhabitedHomSpace : Inhabited (HomSpace H Γ) := ⟨1⟩

/-- Uniformity (and induced topology) of pointwise convergence on `HomSpace H Γ` inherited from
`H → Γ`. -/
instance instUniformSpaceHomSpace [UniformSpace Γ] : UniformSpace (HomSpace H Γ) :=
  UniformSpace.comap (fun φ : HomSpace H Γ ↦ (⇑φ : H → Γ)) inferInstance

/-- Coercion `HomSpace H Γ → (H → Γ)` is a uniform inducing map. -/
theorem HomSpace.isUniformInducing_coe [UniformSpace Γ] :
    IsUniformInducing (fun φ : HomSpace H Γ ↦ (⇑φ : H → Γ)) := ⟨rfl⟩
/-- Coercion `HomSpace H Γ → (H → Γ)` is a topological inducing map. -/
theorem HomSpace.isInducing_coe [UniformSpace Γ] :
    Topology.IsInducing (fun φ : HomSpace H Γ ↦ (⇑φ : H → Γ)) :=
  HomSpace.isUniformInducing_coe.isInducing
/-- Coercion `HomSpace H Γ → (H → Γ)` is a topological embedding. -/
theorem HomSpace.isEmbedding_coe [UniformSpace Γ] :
    Topology.IsEmbedding (fun φ : HomSpace H Γ ↦ (⇑φ : H → Γ)) :=
  ⟨HomSpace.isInducing_coe, DFunLike.coe_injective⟩
/-- Coordinate evaluation `φ ↦ φ h` on `HomSpace H Γ` is continuous. -/
theorem HomSpace.continuous_eval [UniformSpace Γ] (h : H) :
    Continuous (fun φ : HomSpace H Γ ↦ φ h) :=
  (continuous_apply h).comp HomSpace.isInducing_coe.continuous
/-- Characterization of continuity into `HomSpace H Γ` by coordinate evaluations. -/
theorem HomSpace.continuous_iff {X : Type w} [UniformSpace Γ] [TopologicalSpace X]
    {f : X → HomSpace H Γ} : Continuous f ↔ ∀ h : H, Continuous (fun x : X ↦ f x h) := by
  rw [HomSpace.isInducing_coe.continuous_iff, continuous_pi_iff]; rfl

/-- When `Γ` is a Hausdorff topological magma, `HomSpace H Γ` embeds as a closed subset of
`H → Γ`. -/
theorem HomSpace.isClosedEmbedding_coe [UniformSpace Γ] [ContinuousMul Γ] [T2Space Γ] :
    Topology.IsClosedEmbedding (fun φ : HomSpace H Γ ↦ (⇑φ : H → Γ)) := by
  refine ⟨HomSpace.isEmbedding_coe, ?_⟩
  have hrange : Set.range (fun φ : HomSpace H Γ ↦ (⇑φ : H → Γ)) =
      ⋂ p : H × H, {f : H → Γ | f (p.1 * p.2) = f p.1 * f p.2} := by
    ext f; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall]
    refine ⟨fun ⟨φ, hφ⟩ a b ↦ by rw [← hφ]; exact map_mul φ a b, fun hmul ↦ ?_⟩
    exact ⟨⟨{ toFun := f, map_one' := mul_left_cancel ((hmul 1 1).symm.trans (by simp)),
              map_mul' := hmul }⟩, rfl⟩
  rw [hrange]
  exact isClosed_iInter fun p ↦ isClosed_eq (continuous_apply (p.1 * p.2))
    ((continuous_apply p.1).mul (continuous_apply p.2))

/-- Hausdorff separation of `HomSpace H Γ` when `Γ` is Hausdorff. -/
instance instT2SpaceHomSpace [UniformSpace Γ] [T2Space Γ] : T2Space (HomSpace H Γ) :=
  HomSpace.isEmbedding_coe.t2Space

/-- Compactness of `HomSpace H Γ` when `Γ` is a compact Hausdorff group with continuous
multiplication. -/
instance instCompactSpaceHomSpace [UniformSpace Γ] [ContinuousMul Γ] [CompactSpace Γ] [T2Space Γ] :
    CompactSpace (HomSpace H Γ) := by
  have hc : IsCompact ((fun φ : HomSpace H Γ ↦ (⇑φ : H → Γ)) '' Set.univ) := by
    rw [Set.image_univ]
    exact (HomSpace.isClosedEmbedding_coe (H := H) (Γ := Γ)).isClosed_range.isCompact
  exact ⟨(HomSpace.isEmbedding_coe (H := H) (Γ := Γ)).isCompact_iff.mpr hc⟩

/-- Metrizability of `HomSpace H Γ` for countable `H` and metrizable `Γ`. -/
instance instMetrizableSpaceHomSpace [Countable H] [UniformSpace Γ] [MetrizableSpace Γ] :
    MetrizableSpace (HomSpace H Γ) := by
  have _ : MetrizableSpace (H → Γ) := metrizableSpace_pi_countable
  exact HomSpace.isEmbedding_coe.metrizableSpace

end HomSpaceBasic

/-- Conjugation action $(g \cdot \phi)(h) = \phi(g^{-1} h g)$ of $G$ on $\mathrm{Hom}(H, \Gamma)$
for a normal subgroup $H \trianglelefteq G$. -/
def HomSpace.conjSMul {G : Type u} [Group G] {H : Subgroup G} [hN : H.Normal] {Γ : Type v}
    [Group Γ] (g : G) (φ : HomSpace H Γ) : HomSpace H Γ where
  toMonoidHom :=
    { toFun h := φ ⟨g⁻¹ * h.1 * g, by simpa using hN.conj_mem h.1 h.2 g⁻¹⟩
      map_one' := by
        rw [show (⟨g⁻¹ * (1 : H).1 * g, _⟩ : H) = 1 from Subtype.ext (by simp), map_one]
      map_mul' a b := (congrArg (fun x : H ↦ φ x)
        (Subtype.ext (by simp only [Subgroup.coe_mul]; group))).trans (map_mul φ _ _) }

/-- Scalar multiplication instance on `HomSpace H Γ` for a normal subgroup $H \trianglelefteq G$. -/
instance instSMulHomSpace {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {Γ : Type v}
    [Group Γ] : SMul G (HomSpace H Γ) := ⟨HomSpace.conjSMul⟩
/-- Pointwise formula $(g \cdot \phi)(h) = \phi(g^{-1} h g)$ for the conjugation action on
`HomSpace H Γ`. -/
@[simp, grind =] theorem HomSpace.smul_apply {G : Type u} [Group G] {H : Subgroup G}
    [hN : H.Normal] {Γ : Type v} [Group Γ] (g : G) (φ : HomSpace H Γ) (h : H) :
    (g • φ) h = φ ⟨g⁻¹ * h.1 * g, by simpa using hN.conj_mem h.1 h.2 g⁻¹⟩ := by rfl
/-- Left group action of $G$ on `HomSpace H Γ` via conjugation. -/
instance instMulActionHomSpace {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {Γ : Type v}
    [Group Γ] : MulAction G (HomSpace H Γ) where
  one_smul φ := by ext h; simp
  mul_smul g₁ g₂ φ := by ext h; simp only [HomSpace.smul_apply]; congr 1; ext; group
/-- The trivial homomorphism `1 : HomSpace H Γ` is fixed by the conjugation action of $G$. -/
theorem HomSpace.smul_one {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {Γ : Type v}
    [Group Γ] (g : G) : g • (1 : HomSpace H Γ) = 1 := by ext h; simp
/-- Continuity of each conjugation map $\phi \mapsto g \cdot \phi$ on `HomSpace H Γ`. -/
instance instContinuousConstSMulHomSpace {G : Type u} [Group G] {H : Subgroup G} [hN : H.Normal]
    {Γ : Type v} [Group Γ] [UniformSpace Γ] : ContinuousConstSMul G (HomSpace H Γ) where
  continuous_const_smul g := HomSpace.continuous_iff.mpr fun h ↦
    HomSpace.continuous_eval (⟨g⁻¹ * h.1 * g, by simpa using hN.conj_mem h.1 h.2 g⁻¹⟩ : H)

/-- Postcomposition map $\theta_* : \mathrm{Hom}(H, \Gamma_1) \to \mathrm{Hom}(H, \Gamma_2)$
sending $\psi \mapsto \theta \circ \psi$. -/
def HomSpace.postcomp {H : Type u} {Γ₁ : Type v} {Γ₂ : Type w} [Group H] [Group Γ₁] [Group Γ₂]
    (θ : Γ₁ →* Γ₂) (ψ : HomSpace H Γ₁) : HomSpace H Γ₂ := ⟨θ.comp ψ.toMonoidHom⟩
/-- Evaluation of `HomSpace.postcomp`. -/
@[simp, grind =] theorem HomSpace.postcomp_apply {H : Type u} {Γ₁ : Type v} {Γ₂ : Type w}
    [Group H] [Group Γ₁] [Group Γ₂] (θ : Γ₁ →* Γ₂) (ψ : HomSpace H Γ₁) (h : H) :
    HomSpace.postcomp θ ψ h = θ (ψ h) := by rfl
/-- Continuity of `HomSpace.postcomp θ` for a continuous homomorphism `θ`. -/
theorem HomSpace.continuous_postcomp {H : Type u} {Γ₁ : Type v} {Γ₂ : Type w} [Group H] [Group Γ₁]
    [Group Γ₂] [UniformSpace Γ₁] [UniformSpace Γ₂] {θ : Γ₁ →* Γ₂} (hθ : Continuous θ) :
    Continuous (HomSpace.postcomp (H := H) θ) :=
  HomSpace.continuous_iff.mpr fun h ↦ hθ.comp (HomSpace.continuous_eval h)
/-- $G$-equivariance of `HomSpace.postcomp θ`. -/
theorem HomSpace.postcomp_smul {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {Γ₁ : Type v} {Γ₂ : Type w} [Group Γ₁] [Group Γ₂] (θ : Γ₁ →* Γ₂) (g : G) (ψ : HomSpace H Γ₁) :
    HomSpace.postcomp θ (g • ψ) = g • HomSpace.postcomp θ ψ := by ext h; simp

/-- Restriction map $\mathrm{Hom}(H_2, \Gamma) \to \mathrm{Hom}(H_1, \Gamma)$ for normal subgroups
$H_1 \le H_2$ of $G$. -/
def HomSpace.restrictSubgroup {G : Type u} [Group G] {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂)
    {Γ : Type v} [Group Γ] (φ : HomSpace H₂ Γ) : HomSpace H₁ Γ :=
  ⟨φ.toMonoidHom.comp (Subgroup.inclusion hle)⟩
/-- Evaluation of `HomSpace.restrictSubgroup`. -/
@[simp, grind =] theorem HomSpace.restrictSubgroup_apply {G : Type u} [Group G]
    {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂) {Γ : Type v} [Group Γ] (φ : HomSpace H₂ Γ) (h : H₁) :
    HomSpace.restrictSubgroup hle φ h = φ ⟨h.1, hle h.2⟩ := by rfl
/-- Continuity of `HomSpace.restrictSubgroup`. -/
theorem HomSpace.continuous_restrictSubgroup {G : Type u} [Group G] {H₁ H₂ : Subgroup G}
    (hle : H₁ ≤ H₂) {Γ : Type v} [Group Γ] [UniformSpace Γ] :
    Continuous (HomSpace.restrictSubgroup (Γ := Γ) hle) :=
  HomSpace.continuous_iff.mpr fun h ↦ HomSpace.continuous_eval (⟨h.1, hle h.2⟩ : H₂)
/-- $G$-equivariance of `HomSpace.restrictSubgroup`. -/
theorem HomSpace.restrictSubgroup_smul {G : Type u} [Group G] {H₁ H₂ : Subgroup G}
    [H₁.Normal] [H₂.Normal] (hle : H₁ ≤ H₂) {Γ : Type v} [Group Γ] (g : G) (φ : HomSpace H₂ Γ) :
    HomSpace.restrictSubgroup hle (g • φ) = g • HomSpace.restrictSubgroup hle φ := by ext h; simp

/-! ### 2. $G$-Point-Distal and $G$-Distal Homomorphisms and Extensions -/

/-- A homomorphism $\phi \in \mathrm{Hom}(H, \Gamma)$ is *$G$-point-distal* if $\phi$ is distal in
its orbit closure under the conjugation action of $G$. -/
def IsGPointDistalHom (G : Type u) [Group G] {H : Subgroup G} [H.Normal] {Γ : Type v}
    [Group Γ] [UniformSpace Γ] (φ : HomSpace H Γ) : Prop := IsDistalPoint G φ
/-- Definitional unfolding of `IsGPointDistalHom`. -/
theorem isGPointDistalHom_def (G : Type u) [Group G] {H : Subgroup G} [H.Normal] {Γ : Type v}
    [Group Γ] [UniformSpace Γ] (φ : HomSpace H Γ) :
    IsGPointDistalHom G φ = IsDistalPoint G φ := by rfl
/-- Characterization of `IsGPointDistalHom` via `IsDistalPoint`. -/
@[simp, grind =] theorem isGPointDistalHom_iff {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {Γ : Type v} [Group Γ] [UniformSpace Γ] {φ : HomSpace H Γ} :
    IsGPointDistalHom G φ ↔ IsDistalPoint G φ := by rfl
/-- Equivalence between `IsGPointDistalHom` and `MulAction.IsOrbitDistalPt`. -/
theorem isGPointDistalHom_iff_isOrbitDistalPt {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {Γ : Type v} [Group Γ] [UniformSpace Γ] {φ : HomSpace H Γ} :
    IsGPointDistalHom G φ ↔ MulAction.IsOrbitDistalPt G φ := by
  rw [isGPointDistalHom_iff, isDistalPoint_iff, MulAction.isOrbitDistalPt_iff]
/-- Conjugation invariance of `IsGPointDistalHom`. -/
theorem IsGPointDistalHom.smul {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {Γ : Type v}
    [Group Γ] [UniformSpace Γ] (g : G) {φ : HomSpace H Γ} (hφ : IsGPointDistalHom G φ) :
    IsGPointDistalHom G (g • φ) :=
  isGPointDistalHom_iff.mpr ((isGPointDistalHom_iff.mp hφ).smul g)
/-- Postcomposition persistence of `IsGPointDistalHom` along continuous homomorphisms between
compact Hausdorff topological groups. -/
theorem IsGPointDistalHom.postcomp {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {Γ₁ : Type v} {Γ₂ : Type w} [Group Γ₁] [UniformSpace Γ₁] [ContinuousMul Γ₁] [CompactSpace Γ₁]
    [T2Space Γ₁] [Group Γ₂] [UniformSpace Γ₂] [ContinuousMul Γ₂] [CompactSpace Γ₂] [T2Space Γ₂]
    {θ : Γ₁ →* Γ₂} (hθ : Continuous θ) {ψ : HomSpace H Γ₁} (hψ : IsGPointDistalHom G ψ) :
    IsGPointDistalHom G (HomSpace.postcomp θ ψ) := by
  rw [isGPointDistalHom_iff_isOrbitDistalPt] at hψ ⊢
  exact hψ.map_of_continuous (HomSpace.continuous_postcomp hθ) (HomSpace.postcomp_smul θ)
/-- Restriction persistence of `IsGPointDistalHom` to smaller normal subgroups $H_1 \le H_2$. -/
theorem IsGPointDistalHom.restrictSubgroup {G : Type u} [Group G] {H₁ H₂ : Subgroup G} [H₁.Normal]
    [H₂.Normal] (hle : H₁ ≤ H₂) {Γ : Type v} [Group Γ] [UniformSpace Γ] [ContinuousMul Γ]
    [CompactSpace Γ] [T2Space Γ] {φ : HomSpace H₂ Γ} (hφ : IsGPointDistalHom G φ) :
    IsGPointDistalHom G (HomSpace.restrictSubgroup hle φ) := by
  rw [isGPointDistalHom_iff_isOrbitDistalPt] at hφ ⊢
  exact hφ.map_of_continuous (HomSpace.continuous_restrictSubgroup hle)
    (HomSpace.restrictSubgroup_smul hle)

/-- The orbit closure $\overline{G \cdot \phi}$ of $\phi \in \mathrm{Hom}(H, \Gamma)$ viewed as a
$G$-invariant subspace of $\mathrm{Hom}(H, \Gamma)$. -/
def HomSpace.orbitClosureSubaction (G : Type u) [Group G] {H : Subgroup G} [H.Normal]
    {Γ : Type v} [Group Γ] [UniformSpace Γ] (φ : HomSpace H Γ) :
    SubMulAction G (HomSpace H Γ) where
  carrier := closure (MulAction.orbit G φ)
  smul_mem' g ψ hψ := by
    refine closure_mono ?_
      (image_closure_subset_closure_image (continuous_const_smul g) ⟨ψ, hψ, rfl⟩)
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨g * m, mul_smul g m φ⟩
/-- Compactness of the orbit closure `HomSpace.orbitClosureSubaction G φ` when `Γ` is a compact
Hausdorff topological group. -/
instance instCompactSpaceOrbitClosureSubaction {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {Γ : Type v} [Group Γ] [UniformSpace Γ] [ContinuousMul Γ] [CompactSpace Γ]
    [T2Space Γ] (φ : HomSpace H Γ) : CompactSpace (HomSpace.orbitClosureSubaction G φ) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- A homomorphism $\phi \in \mathrm{Hom}(H, \Gamma)$ is *$G$-distal* if the $G$-action on its
orbit closure $\overline{G \cdot \phi}$ is distal. -/
def IsGDistalHom (G : Type u) [Group G] {H : Subgroup G} [H.Normal] {Γ : Type v}
    [Group Γ] [UniformSpace Γ] (φ : HomSpace H Γ) : Prop :=
  MulAction.IsDistal G (HomSpace.orbitClosureSubaction G φ)
/-- Definitional unfolding of `IsGDistalHom`. -/
theorem isGDistalHom_def (G : Type u) [Group G] {H : Subgroup G} [H.Normal] {Γ : Type v}
    [Group Γ] [UniformSpace Γ] (φ : HomSpace H Γ) :
    IsGDistalHom G φ = MulAction.IsDistal G (HomSpace.orbitClosureSubaction G φ) := by rfl
/-- Characterization of `IsGDistalHom`. -/
@[simp, grind =] theorem isGDistalHom_iff {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {Γ : Type v} [Group Γ] [UniformSpace Γ] {φ : HomSpace H Γ} :
    IsGDistalHom G φ ↔ MulAction.IsDistal G (HomSpace.orbitClosureSubaction G φ) := by rfl
/-- Every $G$-distal homomorphism is $G$-point-distal. -/
theorem IsGDistalHom.isGPointDistalHom {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {Γ : Type v} [Group Γ] [UniformSpace Γ] {φ : HomSpace H Γ} (hφ : IsGDistalHom G φ) :
    IsGPointDistalHom G φ := by
  rw [isGPointDistalHom_iff, isDistalPoint_iff]; intro ψ hψ hprox
  have hprox₀ : MulAction.Proximal G
      (⟨φ, subset_closure (MulAction.mem_orbit_self φ)⟩ : HomSpace.orbitClosureSubaction G φ)
      ⟨ψ, hψ⟩ := by
    rw [MulAction.proximal_iff] at hprox ⊢; intro V hV
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp hV
    obtain ⟨g, hg⟩ := hprox U hU; exact ⟨g, hUV hg⟩
  exact congrArg Subtype.val (MulAction.isDistal_iff.mp (isGDistalHom_iff.mp hφ) hprox₀).symm
/-- Conjugation invariance of `IsGDistalHom`. -/
theorem IsGDistalHom.smul {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {Γ : Type v}
    [Group Γ] [UniformSpace Γ] (g : G) {φ : HomSpace H Γ} (hφ : IsGDistalHom G φ) :
    IsGDistalHom G (g • φ) := by
  have hsub_eq : HomSpace.orbitClosureSubaction G (g • φ) =
      HomSpace.orbitClosureSubaction G φ := by
    ext x; simp [HomSpace.orbitClosureSubaction, MulAction.orbit_smul g φ]
  rw [isGDistalHom_iff] at hφ ⊢; rwa [hsub_eq]

/-- If $\phi \in \mathrm{Hom}(H, \Gamma)$ extends to a group homomorphism $\phi' : G \to \Gamma$
into a compact Hausdorff topological group $\Gamma$, then the conjugation action of $G$ on
$\overline{G \cdot \phi}$ is uniformly equicontinuous. -/
theorem isUniformEquicontinuous_orbitClosure_of_extends {G : Type u} [Group G] {H : Subgroup G}
    [H.Normal] {Γ : Type v} [Group Γ] [UniformSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [T2Space Γ] {φ : HomSpace H Γ} (φ' : G →* Γ) (hext : ∀ h : H, φ h = φ' h.1) :
    MulAction.IsUniformEquicontinuous G (HomSpace.orbitClosureSubaction G φ) := by
  let F : Γ → HomSpace H Γ := fun γ ↦
    ⟨{ toFun h := γ⁻¹ * φ h * γ, map_one' := by simp, map_mul' a b := by simp [mul_assoc] }⟩
  have hF_cont : Continuous F := HomSpace.continuous_iff.mpr fun h ↦
    (continuous_inv.mul continuous_const).mul continuous_id
  have hF_equiv : ∀ (g : G) (γ : Γ), g • F γ = F (φ' g * γ) := fun g γ ↦ by
    ext h; simp [F, hext, mul_assoc]
  have hF_one : F 1 = φ := by ext h; simp [F]
  let K : Subgroup Γ := φ'.range.topologicalClosure
  have _ : CompactSpace K :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure φ'.range).isCompact
  have hFK_sub : ∀ k : K, F k.1 ∈ (HomSpace.orbitClosureSubaction G φ : Set (HomSpace H Γ)) := by
    intro k; refine closure_mono ?_ (image_closure_subset_closure_image hF_cont ⟨k.1, k.2, rfl⟩)
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, by change g • φ = F (φ' g); rw [← hF_one, hF_equiv, mul_one]⟩
  let X := HomSpace.orbitClosureSubaction G φ
  let q : K → X := fun k ↦ ⟨F k.1, hFK_sub k⟩
  have hq_cont : Continuous q := Continuous.subtype_mk (hF_cont.comp continuous_subtype_val) _
  have hq_surj : Surjective q := fun x ↦ by
    have horb_sub : MulAction.orbit G φ ⊆ Subtype.val '' Set.range q := by
      rintro _ ⟨g, rfl⟩; refine ⟨q ⟨φ' g, subset_closure ⟨g, rfl⟩⟩, ⟨_, rfl⟩, ?_⟩
      change F (φ' g) = g • φ; rw [← hF_one, hF_equiv, mul_one]
    obtain ⟨_, ⟨k, rfl⟩, hyx⟩ := closure_minimal horb_sub
      ((isCompact_range hq_cont).image continuous_subtype_val).isClosed x.2
    exact ⟨k, Subtype.ext hyx⟩
  let liftG : G → K := fun g ↦ ⟨φ' g, subset_closure ⟨g, rfl⟩⟩
  have hq_smul : ∀ (g : G) (k : K), g • q k = q (liftG g * k) := fun g k ↦
    Subtype.ext (hF_equiv g k.1)
  have hd_lift : DenseRange liftG := fun k ↦ mem_closure_iff.mpr fun U hUo hkU ↦ by
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨_, hW, g, rfl⟩ := mem_closure_iff.mp k.2 W hWo hkU
    exact ⟨liftG g, hW, ⟨g, rfl⟩⟩
  have hq_fib : ∀ (a b : K), q a = q b → ∀ k : K, q (k * a) = q (k * b) := fun a b hab ↦
    congrFun <| hd_lift.equalizer (hq_cont.comp (continuous_id.mul continuous_const))
      (hq_cont.comp (continuous_id.mul continuous_const)) <| funext fun g ↦ by
        simp only [Function.comp_apply, ← hq_smul, hab]
  rw [MulAction.isUniformEquicontinuous_iff_entourage]; intro V hV
  let V₀ : Set (X × X) := interior V
  have hV_nhdsSet : V ∈ 𝓝ˢ (Set.diagonal X) := by rwa [nhdsSet_diagonal_eq_uniformity]
  have hV₀_diag : ∀ x : X, (x, x) ∈ V₀ := fun x ↦
    mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet (rfl : (x, x) ∈ Set.diagonal X) hV_nhdsSet)
  let Ω : Set (K × (K × K)) := {r | (q (r.1 * r.2.1), q (r.1 * r.2.2)) ∈ V₀}
  have hΩ_open : IsOpen Ω := isOpen_interior.preimage
    ((hq_cont.comp (continuous_fst.mul (continuous_fst.comp continuous_snd))).prodMk
      (hq_cont.comp (continuous_fst.mul (continuous_snd.comp continuous_snd))))
  let C : Set (K × K) := {p | ∃ k : K, (q (k * p.1), q (k * p.2)) ∉ V₀}
  have hC_closed : IsClosed C := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro p₀ hp₀
    have hsub : (Set.univ : Set K) ×ˢ ({p₀} : Set (K × K)) ⊆ Ω := by
      rintro ⟨k, p⟩ ⟨-, rfl⟩; exact by_contra fun hnot ↦ hp₀ ⟨k, hnot⟩
    obtain ⟨u, v, -, hvo, huK, hvp, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hΩ_open hsub
    refine Filter.mem_of_superset (hvo.mem_nhds (hvp rfl)) fun p hp ⟨k, hk⟩ ↦ ?_
    have hmemΩ : (k, p) ∈ Ω := huv ⟨huK (Set.mem_univ k), hp⟩; exact hk hmemΩ
  let D : Set (X × X) := Prod.map q q '' C
  have hD_closed : IsClosed D := (hC_closed.isCompact.image (hq_cont.prodMap hq_cont)).isClosed
  have hDc_mem : Dᶜ ∈ 𝓤 X := by
    rw [← nhdsSet_diagonal_eq_uniformity]; refine hD_closed.isOpen_compl.mem_nhdsSet.mpr ?_
    rintro ⟨x, y⟩ hxy ⟨⟨a, b⟩, ⟨k, hk⟩, hqa⟩; cases hxy
    have hab : q a = q b := (congrArg Prod.fst hqa).trans (congrArg Prod.snd hqa).symm
    exact hk (by rw [hq_fib a b hab k]; exact hV₀_diag (q (k * b)))
  refine ⟨Dᶜ, hDc_mem, fun x₁ x₂ hx₁₂ g ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hq_surj x₁; obtain ⟨b, rfl⟩ := hq_surj x₂; rw [hq_smul, hq_smul]
  exact interior_subset (by_contra fun hn ↦ hx₁₂ ⟨(a, b), ⟨liftG g, hn⟩, rfl⟩)

/-- **Remark**: If $\phi \in \mathrm{Hom}(H, \Gamma)$ extends to a group homomorphism
$G \to \Gamma$ into a compact Hausdorff topological group $\Gamma$, then $\phi$ is $G$-distal. -/
theorem IsGDistalHom.of_extends {G : Type u} [Group G] {H : Subgroup G} [H.Normal] {Γ : Type v}
    [Group Γ] [UniformSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    {φ : HomSpace H Γ} (φ' : G →* Γ) (hext : ∀ h : H, φ h = φ' h.1) : IsGDistalHom G φ :=
  isGDistalHom_iff.mpr (isUniformEquicontinuous_orbitClosure_of_extends (H := H) φ' hext).isDistal
/-- **Remark**: If $\phi \in \mathrm{Hom}(H, \Gamma)$ extends to a group homomorphism
$G \to \Gamma$ into a compact Hausdorff topological group $\Gamma$, then $\phi$ is
$G$-point-distal. -/
theorem IsGPointDistalHom.of_extends {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {Γ : Type v} [Group Γ] [UniformSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    {φ : HomSpace H Γ} (φ' : G →* Γ) (hext : ∀ h : H, φ h = φ' h.1) : IsGPointDistalHom G φ :=
  (IsGDistalHom.of_extends φ' hext).isGPointDistalHom
/-- Every homomorphism $\phi \in \mathrm{Hom}(\top, \Gamma)$ on the full group $G$ into a compact
Hausdorff topological group $\Gamma$ is $G$-distal. -/
theorem isGDistalHom_top {G : Type u} [Group G] {Γ : Type v} [Group Γ] [UniformSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] (φ : HomSpace (⊤ : Subgroup G) Γ) :
    IsGDistalHom G φ :=
  IsGDistalHom.of_extends (φ.toMonoidHom.comp Subgroup.topEquiv.symm.toMonoidHom) fun h ↦ by
    cases h; rfl
/-- Every homomorphism $\phi \in \mathrm{Hom}(\top, \Gamma)$ on the full group $G$ into a compact
Hausdorff topological group $\Gamma$ is $G$-point-distal. -/
theorem isGPointDistalHom_top {G : Type u} [Group G] {Γ : Type v} [Group Γ] [UniformSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] (φ : HomSpace (⊤ : Subgroup G) Γ) :
    IsGPointDistalHom G φ := (isGDistalHom_top φ).isGPointDistalHom

/-! ### 3. Point-Distal Kernel, Unitary Reduction (Peter–Weyl), and Restriction -/

private def mkHomKernel (G : Type u) [Group G]
    (P : ∀ {H : Subgroup G} [H.Normal] {Γ : Type} [Group Γ] [UniformSpace Γ], HomSpace H Γ → Prop)
    (H : Subgroup G) [H.Normal] : Subgroup G where
  carrier := {g : G | ∃ hg : g ∈ H,
    ∀ {Γ : Type} [Group Γ] [UniformSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
      [MetrizableSpace Γ] (φ : HomSpace H Γ), P φ → φ ⟨g, hg⟩ = 1}
  one_mem' := ⟨H.one_mem, fun φ _ ↦ map_one φ⟩
  mul_mem' := by
    rintro a b ⟨ha, hφa⟩ ⟨hb, hφb⟩; refine ⟨H.mul_mem ha hb, fun φ hφ ↦ ?_⟩
    change φ (⟨a, ha⟩ * ⟨b, hb⟩) = 1; rw [map_mul, hφa φ hφ, hφb φ hφ, mul_one]
  inv_mem' := by
    rintro a ⟨ha, hφa⟩; refine ⟨H.inv_mem ha, fun φ hφ ↦ ?_⟩
    change φ ⟨a, ha⟩⁻¹ = 1; rw [map_inv, hφa φ hφ, inv_one]
private theorem mkHomKernel_le {G : Type u} [Group G]
    {P : ∀ {H : Subgroup G} [H.Normal] {Γ : Type} [Group Γ] [UniformSpace Γ], HomSpace H Γ → Prop}
    {H : Subgroup G} [H.Normal] : mkHomKernel G P H ≤ H := fun _ h ↦ h.1
private theorem mkHomKernel_normal {G : Type u} [Group G]
    {P : ∀ {H : Subgroup G} [H.Normal] {Γ : Type} [Group Γ] [UniformSpace Γ], HomSpace H Γ → Prop}
    (hsmul : ∀ {H : Subgroup G} [H.Normal] {Γ : Type} [Group Γ] [UniformSpace Γ] (g : G)
      (φ : HomSpace H Γ), P φ → P (g • φ))
    {H : Subgroup G} [hN : H.Normal] : (mkHomKernel G P H).Normal :=
  ⟨fun x ⟨hxH, hxK⟩ g ↦ ⟨hN.conj_mem x hxH g, fun φ hφ ↦ by
    simpa using hxK (g⁻¹ • φ) (hsmul g⁻¹ φ hφ)⟩⟩
private theorem mkHomKernel_le_inf {G : Type u} [Group G]
    {P : ∀ {H : Subgroup G} [H.Normal] {Γ : Type} [Group Γ] [UniformSpace Γ], HomSpace H Γ → Prop}
    (hres : ∀ {H₁ H₂ : Subgroup G} [H₁.Normal] [H₂.Normal] {Γ : Type} [Group Γ]
      [UniformSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [MetrizableSpace Γ]
      (hle : H₁ ≤ H₂) (φ : HomSpace H₂ Γ), P φ → P (HomSpace.restrictSubgroup hle φ))
    {H₁ H₂ : Subgroup G} [H₁.Normal] [H₂.Normal] (hle : H₁ ≤ H₂) :
    mkHomKernel G P H₁ ≤ H₁ ⊓ mkHomKernel G P H₂ :=
  fun _ ⟨hg₁, hgK₁⟩ ↦
    ⟨hg₁, hle hg₁, fun φ hφ ↦ hgK₁ (HomSpace.restrictSubgroup hle φ) (hres hle φ hφ)⟩

/-- The *point-distal kernel* $H^{\{G\}} = \bigcap_\phi \ker \phi \le G$ of a normal subgroup
$H \trianglelefteq G$, intersected over all $G$-point-distal homomorphisms of $H$ into compact
metrizable groups. -/
def pointDistalKernel (G : Type u) [Group G] (H : Subgroup G) [H.Normal] : Subgroup G :=
  mkHomKernel G (fun φ ↦ IsGPointDistalHom G φ) H
/-- Membership characterization for `pointDistalKernel G H`. -/
@[simp, grind =] theorem mem_pointDistalKernel_iff {G : Type u} [Group G] {H : Subgroup G}
    [H.Normal] {g : G} :
    g ∈ pointDistalKernel G H ↔ ∃ hg : g ∈ H,
      ∀ {Γ : Type} [Group Γ] [UniformSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
        [MetrizableSpace Γ] (φ : HomSpace H Γ), IsGPointDistalHom G φ → φ ⟨g, hg⟩ = 1 := by rfl
/-- The point-distal kernel $H^{\{G\}}$ is contained in $H$. -/
theorem pointDistalKernel_le (G : Type u) [Group G] (H : Subgroup G) [H.Normal] :
    pointDistalKernel G H ≤ H := mkHomKernel_le
/-- Normality of $H^{\{G\}}$ in $G$. -/
instance instNormalPointDistalKernel (G : Type u) [Group G] (H : Subgroup G) [H.Normal] :
    (pointDistalKernel G H).Normal := mkHomKernel_normal fun g _ hφ ↦ hφ.smul g

private theorem exists_continuous_hom_unitaryGroup_apply_ne_one {Γ : Type w} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {γ : Γ} (hγ : γ ≠ 1) :
    ∃ (n : ℕ) (θ : Γ →* Matrix.unitaryGroup (Fin n) ℂ), Continuous θ ∧ θ γ ≠ 1 := by
  obtain ⟨f, hf, hne⟩ := TauCeti.exists_isRepresentative_apply_ne (𝕜 := ℂ) γ 1 hγ
  obtain ⟨n, π, hπ, hu, v, w, rfl⟩ := TauCeti.isRepresentative_iff_exists_isUnitary.mp hf
  have hrep_ne : π γ ≠ 1 := fun hrep1 ↦ hne (by
    rw [ContRepresentation.matrixCoeff_apply, ContRepresentation.matrixCoeff_apply, hrep1, map_one])
  let eSymm := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm
  have hmemU : ∀ g : Γ, eSymm (π g) ∈ Matrix.unitaryGroup (Fin n) ℂ := fun g ↦ by
    rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM]; intro x y
    rw [StarAlgEquiv.apply_symm_apply]; exact hu.inner_map_map g x y
  let θ : Γ →* Matrix.unitaryGroup (Fin n) ℂ :=
    { toFun g := ⟨eSymm (π g), hmemU g⟩, map_one' := Subtype.ext (by simp),
      map_mul' a b := Subtype.ext (by simp) }
  exact ⟨n, θ, Continuous.subtype_mk (Matrix.continuous_toEuclideanCLM_symm.comp hπ) _,
    fun hθ1 ↦ hrep_ne (eSymm.injective ((congrArg Subtype.val hθ1).trans (map_one eSymm).symm))⟩
private theorem metrizableSpace_unitaryGroup (n : ℕ) :
    MetrizableSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  have _ : MetrizableSpace (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (MetrizableSpace (Fin n → Fin n → ℂ))
  exact Topology.IsEmbedding.subtypeVal.metrizableSpace

/-- Universe-polymorphic evaluation property of `pointDistalKernel G H`: every element of
$H^{\{G\}}$ lies in the kernel of every $G$-point-distal homomorphism into a compact Hausdorff
topological group $\Gamma$ in any universe. -/
theorem apply_eq_one_of_mem_pointDistalKernel {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {g : G} (hg : g ∈ pointDistalKernel G H) {Γ : Type w} [Group Γ] [UniformSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] {ψ : HomSpace H Γ}
    (hψ : IsGPointDistalHom G ψ) : ψ ⟨g, pointDistalKernel_le G H hg⟩ = 1 := by
  obtain ⟨hgH, hgK⟩ := mem_pointDistalKernel_iff.mp hg; by_contra hne
  obtain ⟨n, θ, hθc, hθne⟩ := exists_continuous_hom_unitaryGroup_apply_ne_one hne
  have _ := metrizableSpace_unitaryGroup n
  exact hθne (hgK (HomSpace.postcomp θ ψ) (hψ.postcomp hθc))

/-- **Lemma**: For any normal subgroup $H \trianglelefteq G$, the point-distal kernel $H^{\{G\}}$
coincides with the intersection of kernels of all $G$-point-distal homomorphisms
$H \to U_n = \mathrm{U}(\mathrm{Fin}\,n, \mathbb{C})$ over $n \in \mathbb{N}$. -/
theorem mem_pointDistalKernel_iff_unitaryGroup {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {g : G} :
    g ∈ pointDistalKernel G H ↔ ∃ hg : g ∈ H,
      ∀ (n : ℕ) (φ : HomSpace H (Matrix.unitaryGroup (Fin n) ℂ)),
        IsGPointDistalHom G φ → φ ⟨g, hg⟩ = 1 := by
  refine ⟨fun hg ↦ ⟨pointDistalKernel_le G H hg, fun n φ hφ ↦
    apply_eq_one_of_mem_pointDistalKernel hg hφ⟩, fun ⟨hgH, hU⟩ ↦
    mem_pointDistalKernel_iff.mpr ⟨hgH, fun ψ hψ ↦ by_contra fun hne ↦ ?_⟩⟩
  obtain ⟨n, θ, hθc, hθne⟩ := exists_continuous_hom_unitaryGroup_apply_ne_one hne
  exact hθne (hU n (HomSpace.postcomp θ ψ) (hψ.postcomp hθc))

/-- **Lemma**: For normal subgroups $H_1 \le H_2$ of $G$,
$(H_1)^{\{G\}} \le H_1 \sqcap (H_2)^{\{G\}}$. -/
theorem pointDistalKernel_le_inf {G : Type u} [Group G] {H₁ H₂ : Subgroup G} [H₁.Normal]
    [H₂.Normal] (hle : H₁ ≤ H₂) : pointDistalKernel G H₁ ≤ H₁ ⊓ pointDistalKernel G H₂ :=
  mkHomKernel_le_inf (fun hle' _ hφ ↦ hφ.restrictSubgroup hle') hle
/-- Monotonicity of `pointDistalKernel G` on normal subgroups $H_1 \le H_2$. -/
theorem pointDistalKernel_mono {G : Type u} [Group G] {H₁ H₂ : Subgroup G} [H₁.Normal] [H₂.Normal]
    (hle : H₁ ≤ H₂) : pointDistalKernel G H₁ ≤ pointDistalKernel G H₂ :=
  (pointDistalKernel_le_inf hle).trans inf_le_right

/-! ### 4. Transfinite Point-Distal, Distal, and Bohr Series and Radicals -/

private structure NormalKernelOp (G : Type u) [Group G] where
  step : ∀ (H : Subgroup G) [H.Normal], Subgroup G
  step_le : ∀ (H : Subgroup G) [H.Normal], step H ≤ H
  step_normal : ∀ (H : Subgroup G) [H.Normal], (step H).Normal
  step_mono : ∀ ⦃H₁ H₂ : Subgroup G⦄ [H₁.Normal] [H₂.Normal], H₁ ≤ H₂ → step H₁ ≤ step H₂
private noncomputable def NormalKernelOp.seriesAux {G : Type u} [Group G] (K : NormalKernelOp G)
    (α : Ordinal.{0}) : {H : Subgroup G // H.Normal} :=
  Ordinal.limitRecOn α ⟨⊤, inferInstance⟩
    (fun _ ih ↦ let _ : ih.1.Normal := ih.2; ⟨K.step ih.1, K.step_normal ih.1⟩)
    (fun β _ ih ↦ ⟨⨅ γ : Set.Iio β, (ih γ.1 γ.2).1,
      ⟨fun x hx g ↦ Subgroup.mem_iInf.mpr fun γ ↦
        (ih γ.1 γ.2).2.conj_mem x (Subgroup.mem_iInf.mp hx γ) g⟩⟩)
private noncomputable def NormalKernelOp.series {G : Type u} [Group G] (K : NormalKernelOp G)
    (α : Ordinal.{0}) : Subgroup G := (K.seriesAux α).1
private theorem NormalKernelOp.series_normal {G : Type u} [Group G] (K : NormalKernelOp G)
    (α : Ordinal.{0}) : (K.series α).Normal := (K.seriesAux α).2
private theorem NormalKernelOp.series_zero {G : Type u} [Group G] (K : NormalKernelOp G) :
    K.series 0 = ⊤ := by
  change (K.seriesAux 0).1 = ⊤; unfold seriesAux; rw [Ordinal.limitRecOn_zero]
private theorem NormalKernelOp.series_succ {G : Type u} [Group G] (K : NormalKernelOp G)
    (α : Ordinal.{0}) :
    K.series (Order.succ α) = @NormalKernelOp.step G _ K (K.series α) (K.series_normal α) := by
  change (K.seriesAux (Order.succ α)).1 = _; unfold seriesAux
  rw [Order.succ_eq_add_one, Ordinal.limitRecOn_add_one]; rfl
private theorem NormalKernelOp.series_limit {G : Type u} [Group G] (K : NormalKernelOp G)
    {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β) :
    K.series β = ⨅ γ : Set.Iio β, K.series γ.1 := by
  change (K.seriesAux β).1 = _; unfold seriesAux; rw [Ordinal.limitRecOn_limit _ _ _ _ hβ]; rfl
private theorem NormalKernelOp.series_antitone {G : Type u} [Group G] (K : NormalKernelOp G) :
    Antitone K.series := fun α β hαβ ↦ by
  refine SuccOrder.limitRecOn (motive := fun β ↦ α ≤ β → K.series β ≤ K.series α) β
    ?_ ?_ ?_ hαβ
  · intro β₀ hmin hle; have h0 : β₀ = 0 := by simpa using IsMin.eq_bot hmin
    subst h0; rw [le_antisymm hle zero_le]
  · intro γ _ ih hle; rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · let _ := K.series_normal γ
      exact (K.series_succ γ).le.trans
        ((K.step_le (K.series γ)).trans (ih (Order.le_of_lt_succ hlt)))
  · intro δ hlim _ hle; rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · rw [K.series_limit hlim]; exact iInf_le (fun γ : Set.Iio δ ↦ K.series γ.1) ⟨α, hlt⟩
private theorem NormalKernelOp.exists_lt_aleph_one_stabilizes {G : Type u} [Group G] [Countable G]
    (K : NormalKernelOp G) :
    ∃ κ : Ordinal.{0}, κ < (Cardinal.aleph 1).ord ∧ K.series κ = K.series (Order.succ κ) := by
  classical
  by_contra! hne; let T : Type := ((Cardinal.aleph 1).ord).ToType
  have hex : ∀ α : T,
      ∃ g : G, g ∈ K.series α.toOrd.1 ∧ g ∉ K.series (Order.succ α.toOrd.1) := fun α ↦
    Set.not_subset.mp (lt_of_le_of_ne (K.series_antitone (Order.le_succ α.toOrd.1))
      (hne α.toOrd.1 α.toOrd.2).symm).not_ge
  choose f hf_in hf_out using hex
  have hfinj : Injective f := fun α₁ α₂ hfeq ↦ by
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · exact False.elim (hf_out α₁ (hfeq ▸ K.series_antitone
        (Order.succ_le_of_lt (Ordinal.ToType.mk.symm.lt_iff_lt.mpr hlt)) (hf_in α₂)))
    · rfl
    · exact False.elim (hf_out α₂ (hfeq.symm ▸ K.series_antitone
        (Order.succ_le_of_lt (Ordinal.ToType.mk.symm.lt_iff_lt.mpr hgt)) (hf_in α₁)))
  have _ : Countable T := hfinj.countable
  have hcard_le : Cardinal.mk T ≤ Cardinal.aleph 0 := by
    rw [Cardinal.aleph_zero]; exact Cardinal.mk_le_aleph0
  have hcard_eq : Cardinal.mk T = Cardinal.aleph 1 := by
    rw [← Ordinal.card_type (α := T) (· < ·),
      Ordinal.type_toType ((Cardinal.aleph 1).ord), Cardinal.card_ord]
  exact not_lt_of_ge (hcard_eq ▸ hcard_le) (Cardinal.aleph_lt_aleph.mpr zero_lt_one)
private noncomputable def NormalKernelOp.stoppingOrdinal {G : Type u} [Group G]
    (K : NormalKernelOp G) : Ordinal.{0} :=
  sInf {κ : Ordinal.{0} | K.series κ = K.series (Order.succ κ)}
private theorem NormalKernelOp.stoppingOrdinal_spec {G : Type u} [Group G] [Countable G]
    (K : NormalKernelOp G) :
    K.stoppingOrdinal < (Cardinal.aleph 1).ord ∧
      K.series K.stoppingOrdinal = K.series (Order.succ K.stoppingOrdinal) ∧
      ∀ α < K.stoppingOrdinal, K.series α ≠ K.series (Order.succ α) := by
  obtain ⟨κ₀, hκ₀_lt, hκ₀_eq⟩ := K.exists_lt_aleph_one_stabilizes
  let S : Set Ordinal.{0} := {κ : Ordinal.{0} | K.series κ = K.series (Order.succ κ)}
  have hmem : sInf S ∈ S := csInf_mem ⟨κ₀, hκ₀_eq⟩
  exact ⟨(csInf_le' (s := S) hκ₀_eq).trans_lt hκ₀_lt, hmem,
    fun α hα hαeq ↦ not_le_of_gt hα (csInf_le' (s := S) hαeq)⟩
private theorem NormalKernelOp.step_series_stoppingOrdinal {G : Type u} [Group G] [Countable G]
    (K : NormalKernelOp G) :
    @NormalKernelOp.step G _ K (K.series K.stoppingOrdinal)
      (K.series_normal K.stoppingOrdinal) = K.series K.stoppingOrdinal := by
  rw [← K.series_succ]; exact K.stoppingOrdinal_spec.2.1.symm
private theorem NormalKernelOp.le_series_of_step_eq {G : Type u} [Group G] (K : NormalKernelOp G)
    {H : Subgroup G} [H.Normal] (hH : K.step H = H) (α : Ordinal.{0}) : H ≤ K.series α := by
  refine SuccOrder.limitRecOn α ?_ ?_ ?_
  · intro β₀ hmin; have h0 : β₀ = 0 := by simpa using IsMin.eq_bot hmin
    subst h0; rw [K.series_zero]; exact le_top
  · intro γ _ ih; let _ := K.series_normal γ; rw [K.series_succ, ← hH]; exact K.step_mono ih
  · intro δ hlim ih; rw [K.series_limit hlim]; exact le_iInf fun γ ↦ ih γ.1 γ.2
private def pointDistalKernelOp (G : Type u) [Group G] : NormalKernelOp G where
  step H _ := pointDistalKernel G H; step_le H _ := pointDistalKernel_le G H
  step_normal _ _ := inferInstance; step_mono _ _ _ _ hle := pointDistalKernel_mono hle

/-- The transfinite *point-distal series* $(H_\alpha)_{\alpha \in \mathrm{Ord}}$ of a group $G$:
$H_0 = \top$, $H_{\alpha+1} = (H_\alpha)^{\{G\}}$, and $H_\beta = \bigcap_{\gamma < \beta}
H_\gamma$ at limit ordinals $\beta$. -/
noncomputable def pointDistalSeries (G : Type u) [Group G] (α : Ordinal.{0}) : Subgroup G :=
  (pointDistalKernelOp G).series α
/-- Normality of each term `pointDistalSeries G α` in `G`. -/
instance instNormalPointDistalSeries (G : Type u) [Group G] (α : Ordinal.{0}) :
    (pointDistalSeries G α).Normal := (pointDistalKernelOp G).series_normal α
/-- Base stage $H_0 = \top$ of `pointDistalSeries`. -/
@[simp, grind =] theorem pointDistalSeries_zero (G : Type u) [Group G] :
    pointDistalSeries G 0 = ⊤ := (pointDistalKernelOp G).series_zero
/-- Successor stage $H_{\alpha+1} = (H_\alpha)^{\{G\}}$ of `pointDistalSeries`. -/
@[simp, grind =] theorem pointDistalSeries_add_one (G : Type u) [Group G] (α : Ordinal.{0}) :
    pointDistalSeries G (α + 1) = pointDistalKernel G (pointDistalSeries G α) := by
  rw [← Order.succ_eq_add_one]; exact (pointDistalKernelOp G).series_succ α
/-- `Order.succ` form of `pointDistalSeries_add_one`. -/
theorem pointDistalSeries_succ (G : Type u) [Group G] (α : Ordinal.{0}) :
    pointDistalSeries G (Order.succ α) = pointDistalKernel G (pointDistalSeries G α) :=
  (pointDistalKernelOp G).series_succ α
/-- Limit stage $H_\beta = \bigcap_{\gamma < \beta} H_\gamma$ of `pointDistalSeries`. -/
theorem pointDistalSeries_limit (G : Type u) [Group G] {β : Ordinal.{0}}
    (hβ : Order.IsSuccLimit β) :
    pointDistalSeries G β = ⨅ γ : Set.Iio β, pointDistalSeries G γ.1 :=
  (pointDistalKernelOp G).series_limit hβ
/-- Antitonicity $H_\beta \le H_\alpha$ for $\alpha \le \beta$ of `pointDistalSeries`. -/
theorem pointDistalSeries_antitone (G : Type u) [Group G] : Antitone (pointDistalSeries G) :=
  (pointDistalKernelOp G).series_antitone
/-- The smallest ordinal $\kappa$ satisfying $H_\kappa = H_{\kappa+1}$ in `pointDistalSeries G`. -/
noncomputable def pointDistalStoppingOrdinal (G : Type u) [Group G] : Ordinal.{0} :=
  (pointDistalKernelOp G).stoppingOrdinal
/-- For countable $G$, `pointDistalStoppingOrdinal G` is countable (`< ω₁`), stabilizes
`pointDistalSeries G`, and is minimal with this property. -/
theorem pointDistalStoppingOrdinal_spec (G : Type u) [Group G] [Countable G] :
    pointDistalStoppingOrdinal G < (Cardinal.aleph 1).ord ∧
      pointDistalSeries G (pointDistalStoppingOrdinal G) =
        pointDistalSeries G (Order.succ (pointDistalStoppingOrdinal G)) ∧
      ∀ α < pointDistalStoppingOrdinal G,
        pointDistalSeries G α ≠ pointDistalSeries G (Order.succ α) :=
  (pointDistalKernelOp G).stoppingOrdinal_spec

/-- The *point-distal radical* of a countable group $G$, defined as the stabilizing term
$H_\kappa$ of the transfinite point-distal series. -/
noncomputable def pointDistalRadical (G : Type u) [Group G] : Subgroup G :=
  pointDistalSeries G (pointDistalStoppingOrdinal G)
/-- Definitional unfolding of `pointDistalRadical`. -/
theorem pointDistalRadical_def (G : Type u) [Group G] :
    pointDistalRadical G = pointDistalSeries G (pointDistalStoppingOrdinal G) := by rfl
/-- Normality of `pointDistalRadical G` in `G`. -/
instance instNormalPointDistalRadical (G : Type u) [Group G] : (pointDistalRadical G).Normal :=
  instNormalPointDistalSeries G (pointDistalStoppingOrdinal G)
/-- **Proposition (Fixed-Point Property)**: For a countable group $G$, the point-distal radical
satisfies $(H_\kappa)^{\{G\}} = H_\kappa$. -/
theorem pointDistalKernel_pointDistalRadical (G : Type u) [Group G] [Countable G] :
    pointDistalKernel G (pointDistalRadical G) = pointDistalRadical G :=
  (pointDistalKernelOp G).step_series_stoppingOrdinal
/-- **Proposition (Maximality)**: Every normal subgroup $H \trianglelefteq G$ satisfying
$H^{\{G\}} = H$ is contained in `pointDistalRadical G`. -/
theorem le_pointDistalRadical_of_pointDistalKernel_eq {G : Type u} [Group G] {H : Subgroup G}
    [H.Normal] (hH : pointDistalKernel G H = H) : H ≤ pointDistalRadical G :=
  (pointDistalKernelOp G).le_series_of_step_eq hH (pointDistalStoppingOrdinal G)
/-- **Proposition**: For a countable group $G$, `pointDistalRadical G` is the largest normal
subgroup $H \trianglelefteq G$ satisfying $H^{\{G\}} = H$. -/
theorem isGreatest_pointDistalRadical (G : Type u) [Group G] [Countable G] :
    pointDistalKernel G (pointDistalRadical G) = pointDistalRadical G ∧
      ∀ (H : Subgroup G) [H.Normal], pointDistalKernel G H = H → H ≤ pointDistalRadical G :=
  ⟨pointDistalKernel_pointDistalRadical G, fun _ _ hH ↦
    le_pointDistalRadical_of_pointDistalKernel_eq hH⟩
/-- **Corollary**: For a countable group $G$, every nontrivial normal subgroup $H \neq \bot$
satisfies $H^{\{G\}} \neq H$ if and only if `pointDistalRadical G = ⊥`. -/
theorem pointDistalRadical_eq_bot_iff (G : Type u) [Group G] [Countable G] :
    (∀ (H : Subgroup G) [H.Normal], H ≠ ⊥ → pointDistalKernel G H ≠ H) ↔
      pointDistalRadical G = ⊥ :=
  ⟨fun h ↦ by_contra fun hne ↦
      h (pointDistalRadical G) hne (pointDistalKernel_pointDistalRadical G),
    fun hbot _ _ hHne hHeq ↦
      hHne (le_bot_iff.mp (hbot ▸ le_pointDistalRadical_of_pointDistalKernel_eq hHeq))⟩

/-! ### 5. Distal Radical and Bohr Radical Comparisons -/

/-- Restriction persistence of `IsGDistalHom` to normal subgroups $H_1 \le H_2$. -/
theorem IsGDistalHom.restrictSubgroup {G : Type u} [Group G] {H₁ H₂ : Subgroup G} [H₁.Normal]
    [H₂.Normal] (hle : H₁ ≤ H₂) {Γ : Type v} [Group Γ] [UniformSpace Γ] [ContinuousMul Γ]
    [CompactSpace Γ] [T2Space Γ] {φ : HomSpace H₂ Γ} (hφ : IsGDistalHom G φ) :
    IsGDistalHom G (HomSpace.restrictSubgroup hle φ) := by
  have _ : MulAction.IsDistal G (HomSpace.orbitClosureSubaction G φ) := isGDistalHom_iff.mp hφ
  let X := HomSpace.orbitClosureSubaction G φ
  let Y := HomSpace.orbitClosureSubaction G (HomSpace.restrictSubgroup hle φ)
  let r := HomSpace.restrictSubgroup (Γ := Γ) hle
  have hr_cont : Continuous r := HomSpace.continuous_restrictSubgroup hle
  have hr_sub : ∀ x : X, r x.1 ∈ (Y : Set (HomSpace H₁ Γ)) := fun x ↦ by
    refine closure_mono ?_ (image_closure_subset_closure_image hr_cont ⟨x.1, x.2, rfl⟩)
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, (HomSpace.restrictSubgroup_smul hle g φ).symm⟩
  let f : X → Y := fun x ↦ ⟨r x.1, hr_sub x⟩
  have hf_cont : Continuous f := Continuous.subtype_mk (hr_cont.comp continuous_subtype_val) _
  have hf_smul : ∀ (g : G) (x : X), f (g • x) = g • f x := fun g x ↦
    Subtype.ext (HomSpace.restrictSubgroup_smul hle g x.1)
  have hf_surj : Surjective f := fun y ↦ by
    have horb : MulAction.orbit G (r φ) ⊆ Subtype.val '' Set.range f := by
      rintro _ ⟨g, rfl⟩
      exact ⟨f ⟨g • φ, subset_closure ⟨g, rfl⟩⟩, ⟨_, rfl⟩, HomSpace.restrictSubgroup_smul hle g φ⟩
    obtain ⟨_, ⟨x, rfl⟩, hxy⟩ := closure_minimal horb
      ((isCompact_range hf_cont).image continuous_subtype_val).isClosed y.2
    exact ⟨x, Subtype.ext hxy⟩
  have _ : MulAction.IsMinimal G X := by
    have hmin_set := (isGPointDistalHom_iff.mp hφ.isGPointDistalHom).isMinimalSet_closure_orbit
    have hall := (MulAction.isMinimalSet_iff_forall_closure_orbit_eq.mp hmin_set).2.2.2
    refine ⟨fun x ↦ dense_iff_inter_open.mpr fun U hUo ⟨z, hzU⟩ ↦ ?_⟩
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
    have hz_cl : z.1 ∈ closure (MulAction.orbit G x.1) := by rw [hall x.1 x.2]; exact z.2
    obtain ⟨_, hwW, g, rfl⟩ := mem_closure_iff.mp hz_cl W hWo hzU; exact ⟨g • x, hwW, ⟨g, rfl⟩⟩
  have _ : MulAction.IsMinimal G Y :=
    (MulAction.isFactorMap_iff.mpr ⟨hf_cont, hf_surj, hf_smul⟩ :
      MulAction.IsFactorMap G f).isMinimal
  rw [isGDistalHom_iff, MulAction.isDistal_iff_forall_isDistalPt]; intro y
  obtain ⟨x, rfl⟩ := hf_surj y
  exact MulAction.isOrbitDistalPt_iff_isDistalPt.mp
    ((MulAction.IsDistal.isDistalPt x).isOrbitDistalPt.map_of_continuous hf_cont hf_smul)

/-- The *distal kernel* $H^{(G)} = \bigcap_\phi \ker \phi \le G$ of a normal subgroup
$H \trianglelefteq G$, intersected over all $G$-distal homomorphisms of $H$ into compact
metrizable groups. -/
def distalKernel (G : Type u) [Group G] (H : Subgroup G) [H.Normal] : Subgroup G :=
  mkHomKernel G (fun φ ↦ IsGDistalHom G φ) H
/-- Membership characterization for `distalKernel G H`. -/
@[simp, grind =] theorem mem_distalKernel_iff {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {g : G} :
    g ∈ distalKernel G H ↔ ∃ hg : g ∈ H,
      ∀ {Γ : Type} [Group Γ] [UniformSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
        [MetrizableSpace Γ] (φ : HomSpace H Γ), IsGDistalHom G φ → φ ⟨g, hg⟩ = 1 := by rfl
/-- Containment $H^{(G)} \le H$. -/
theorem distalKernel_le (G : Type u) [Group G] (H : Subgroup G) [H.Normal] :
    distalKernel G H ≤ H := mkHomKernel_le
/-- Normality of `distalKernel G H` in `G`. -/
instance instNormalDistalKernel (G : Type u) [Group G] (H : Subgroup G) [H.Normal] :
    (distalKernel G H).Normal := mkHomKernel_normal fun g _ hφ ↦ hφ.smul g
/-- Restriction monotonicity $(H_1)^{(G)} \le H_1 \sqcap (H_2)^{(G)}$ for `distalKernel`. -/
theorem distalKernel_le_inf {G : Type u} [Group G] {H₁ H₂ : Subgroup G} [H₁.Normal] [H₂.Normal]
    (hle : H₁ ≤ H₂) : distalKernel G H₁ ≤ H₁ ⊓ distalKernel G H₂ :=
  mkHomKernel_le_inf (fun hle' _ hφ ↦ hφ.restrictSubgroup hle') hle
private def distalKernelOp (G : Type u) [Group G] : NormalKernelOp G where
  step H _ := distalKernel G H; step_le H _ := distalKernel_le G H; step_normal _ _ := inferInstance
  step_mono _ _ _ _ hle := (distalKernel_le_inf hle).trans inf_le_right
/-- The *distal radical* of a countable group $G$. -/
noncomputable def distalRadical (G : Type u) [Group G] : Subgroup G :=
  (distalKernelOp G).series (distalKernelOp G).stoppingOrdinal
/-- Normality of `distalRadical G` in `G`. -/
instance instNormalDistalRadical (G : Type u) [Group G] : (distalRadical G).Normal :=
  (distalKernelOp G).series_normal _
/-- Fixed-point and maximality properties of `distalRadical G`. -/
theorem isGreatest_distalRadical (G : Type u) [Group G] [Countable G] :
    distalKernel G (distalRadical G) = distalRadical G ∧
      ∀ (H : Subgroup G) [H.Normal], distalKernel G H = H → H ≤ distalRadical G :=
  ⟨(distalKernelOp G).step_series_stoppingOrdinal,
    fun _ _ hH ↦ (distalKernelOp G).le_series_of_step_eq hH _⟩
/-- Triviality characterization of `distalRadical G`. -/
theorem distalRadical_eq_bot_iff (G : Type u) [Group G] [Countable G] :
    (∀ (H : Subgroup G) [H.Normal], H ≠ ⊥ → distalKernel G H ≠ H) ↔ distalRadical G = ⊥ := by
  obtain ⟨hfix, hmax⟩ := isGreatest_distalRadical G
  exact ⟨fun h ↦ by_contra fun hne ↦ h (distalRadical G) hne hfix,
    fun hbot H _ hHne hHeq ↦ hHne (le_bot_iff.mp (hbot ▸ hmax H hHeq))⟩

/-- The *Bohr kernel* $\widetilde{H} = \bigcap_\phi \ker \phi \le G$ of a normal subgroup
$H \trianglelefteq G$, intersected over all group homomorphisms of $H$ into compact metrizable
groups. -/
def bohrKernel (G : Type u) [Group G] (H : Subgroup G) [H.Normal] : Subgroup G :=
  mkHomKernel G (fun _ ↦ True) H
/-- Membership characterization for `bohrKernel G H`. -/
@[simp, grind =] theorem mem_bohrKernel_iff {G : Type u} [Group G] {H : Subgroup G} [H.Normal]
    {g : G} :
    g ∈ bohrKernel G H ↔ ∃ hg : g ∈ H,
      ∀ {Γ : Type} [Group Γ] [UniformSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
        [MetrizableSpace Γ] (φ : HomSpace H Γ), φ ⟨g, hg⟩ = 1 := by
  simp [bohrKernel, mkHomKernel]
/-- Containment $\widetilde{H} \le H$. -/
theorem bohrKernel_le (G : Type u) [Group G] (H : Subgroup G) [H.Normal] :
    bohrKernel G H ≤ H := mkHomKernel_le
/-- Normality of `bohrKernel G H` in `G`. -/
instance instNormalBohrKernel (G : Type u) [Group G] (H : Subgroup G) [H.Normal] :
    (bohrKernel G H).Normal := mkHomKernel_normal fun _ _ _ ↦ trivial
/-- Restriction monotonicity $\widetilde{H_1} \le H_1 \sqcap \widetilde{H_2}$ for `bohrKernel`. -/
theorem bohrKernel_le_inf {G : Type u} [Group G] {H₁ H₂ : Subgroup G} [H₁.Normal] [H₂.Normal]
    (hle : H₁ ≤ H₂) : bohrKernel G H₁ ≤ H₁ ⊓ bohrKernel G H₂ :=
  mkHomKernel_le_inf (fun _ _ _ ↦ trivial) hle
private def bohrKernelOp (G : Type u) [Group G] : NormalKernelOp G where
  step H _ := bohrKernel G H; step_le H _ := bohrKernel_le G H; step_normal _ _ := inferInstance
  step_mono _ _ _ _ hle := (bohrKernel_le_inf hle).trans inf_le_right
/-- The *Bohr radical* of a countable group $G$. -/
noncomputable def bohrRadical (G : Type u) [Group G] : Subgroup G :=
  (bohrKernelOp G).series (bohrKernelOp G).stoppingOrdinal
/-- Normality of `bohrRadical G` in `G`. -/
instance instNormalBohrRadical (G : Type u) [Group G] : (bohrRadical G).Normal :=
  (bohrKernelOp G).series_normal _
/-- Fixed-point and maximality properties of `bohrRadical G`. -/
theorem isGreatest_bohrRadical (G : Type u) [Group G] [Countable G] :
    bohrKernel G (bohrRadical G) = bohrRadical G ∧
      ∀ (H : Subgroup G) [H.Normal], bohrKernel G H = H → H ≤ bohrRadical G :=
  ⟨(bohrKernelOp G).step_series_stoppingOrdinal,
    fun _ _ hH ↦ (bohrKernelOp G).le_series_of_step_eq hH _⟩
/-- Triviality characterization of `bohrRadical G`. -/
theorem bohrRadical_eq_bot_iff (G : Type u) [Group G] [Countable G] :
    (∀ (H : Subgroup G) [H.Normal], H ≠ ⊥ → bohrKernel G H ≠ H) ↔ bohrRadical G = ⊥ := by
  obtain ⟨hfix, hmax⟩ := isGreatest_bohrRadical G
  exact ⟨fun h ↦ by_contra fun hne ↦ h (bohrRadical G) hne hfix,
    fun hbot H _ hHne hHeq ↦ hHne (le_bot_iff.mp (hbot ▸ hmax H hHeq))⟩

/-- Inclusion $\widetilde{H} \le H^{\{G\}}$ for every normal subgroup $H \trianglelefteq G$. -/
theorem bohrKernel_le_pointDistalKernel (G : Type u) [Group G] (H : Subgroup G) [H.Normal] :
    bohrKernel G H ≤ pointDistalKernel G H := fun _ h ↦ by
  obtain ⟨hg, hK⟩ := mem_bohrKernel_iff.mp h
  exact mem_pointDistalKernel_iff.mpr ⟨hg, fun φ _ ↦ hK φ⟩
/-- Inclusion $H^{\{G\}} \le H^{(G)}$ for every normal subgroup $H \trianglelefteq G$. -/
theorem pointDistalKernel_le_distalKernel (G : Type u) [Group G] (H : Subgroup G) [H.Normal] :
    pointDistalKernel G H ≤ distalKernel G H := fun _ h ↦ by
  obtain ⟨hg, hK⟩ := mem_pointDistalKernel_iff.mp h
  exact mem_distalKernel_iff.mpr ⟨hg, fun φ hφ ↦ hK φ hφ.isGPointDistalHom⟩
/-- Inclusion `bohrRadical G ≤ pointDistalRadical G` for any countable group $G$. -/
theorem bohrRadical_le_pointDistalRadical (G : Type u) [Group G] [Countable G] :
    bohrRadical G ≤ pointDistalRadical G :=
  le_pointDistalRadical_of_pointDistalKernel_eq <|
    le_antisymm (pointDistalKernel_le G _)
      ((isGreatest_bohrRadical G).1.symm.le.trans (bohrKernel_le_pointDistalKernel G _))
/-- Inclusion `pointDistalRadical G ≤ distalRadical G` for any countable group $G$. -/
theorem pointDistalRadical_le_distalRadical (G : Type u) [Group G] [Countable G] :
    pointDistalRadical G ≤ distalRadical G :=
  (isGreatest_distalRadical G).2 _ <| le_antisymm (distalKernel_le G _)
    ((pointDistalKernel_pointDistalRadical G).symm.le.trans
      (pointDistalKernel_le_distalKernel G _))
/-- Equality $\widetilde{G} = G^{\{G\}}$ on the full group $\top \le G$. -/
theorem bohrKernel_top_eq_pointDistalKernel_top (G : Type u) [Group G] :
    bohrKernel G ⊤ = pointDistalKernel G ⊤ :=
  le_antisymm (bohrKernel_le_pointDistalKernel G ⊤) fun _ h ↦ by
    obtain ⟨hg, hK⟩ := mem_pointDistalKernel_iff.mp h
    exact mem_bohrKernel_iff.mpr ⟨hg, fun φ ↦ hK φ (isGPointDistalHom_top φ)⟩
/-- Equality $G^{\{G\}} = G^{(G)}$ on the full group $\top \le G$. -/
theorem pointDistalKernel_top_eq_distalKernel_top (G : Type u) [Group G] :
    pointDistalKernel G ⊤ = distalKernel G ⊤ :=
  le_antisymm (pointDistalKernel_le_distalKernel G ⊤) fun _ h ↦ by
    obtain ⟨hg, hK⟩ := mem_distalKernel_iff.mp h
    exact mem_pointDistalKernel_iff.mpr ⟨hg, fun φ _ ↦ hK φ (isGDistalHom_top φ)⟩

/-! ### 6. Strictly AI Actions and Triviality of the Point-Distal Radical -/

/-- **Lemma**: Every strictly almost-isometric (`IsStrictlyAI`) group action possesses a distal
point (both globally distal and distal in its orbit closure). -/
theorem exists_isDistalPoint_of_isStrictlyAI {G : Type u} {X : Type v} [Group G] [UniformSpace X]
    [MulAction G X] (h : MulAction.IsStrictlyAI G X) :
    ∃ x : X, IsDistalPoint G x := by
  obtain ⟨x, hx⟩ := h.exists_isDistalPt
  exact ⟨x, (isAbsolutelyDistalPoint_iff_isDistalPt.mpr hx).isDistalPoint⟩

private def truncateStrictlyAITower {G : Type u} {X : Type v} [Group G] [UniformSpace X]
    [MulAction G X] (T : MulAction.StrictlyAITower G X) (β : Ordinal.{0}) (hβ : β ≤ T.α) :
    MulAction.StrictlyAITower G (T.space ⟨β, hβ⟩) where
  α := β; space i := T.space ⟨i.1, i.2.trans hβ⟩
  instUniform _ := inferInstance; instCompact _ := inferInstance; instMetrizable _ := inferInstance
  instAction _ := inferInstance; instContSMul _ := inferInstance; instMinimal _ := inferInstance
  proj ⦃i j⦄ hij := T.proj (show (⟨i.1, i.2.trans hβ⟩ : Set.Iic T.α) ≤ ⟨j.1, j.2.trans hβ⟩ from hij)
  isFactorMap_proj ⦃i j⦄ hij := T.isFactorMap_proj
    (show (⟨i.1, i.2.trans hβ⟩ : Set.Iic T.α) ≤ ⟨j.1, j.2.trans hβ⟩ from hij)
  proj_refl i x := T.proj_refl ⟨i.1, i.2.trans hβ⟩ x
  proj_comp ⦃i j k⦄ hij hjk x := T.proj_comp
    (show (⟨i.1, i.2.trans hβ⟩ : Set.Iic T.α) ≤ ⟨j.1, j.2.trans hβ⟩ from hij)
    (show (⟨j.1, j.2.trans hβ⟩ : Set.Iic T.α) ≤ ⟨k.1, k.2.trans hβ⟩ from hjk) x
  step γ hγ := T.step γ (hγ.trans_le hβ)
  limit_bijective γ hγ hlim := T.limit_bijective γ (hγ.trans hβ) hlim
  nonempty_zero := T.nonempty_zero; subsingleton_zero := T.subsingleton_zero
  topHomeomorph := Homeomorph.refl _; topHomeomorph_smul _ _ := rfl

private theorem bijective_of_isometry_compact {M : Type v} [MetricSpace M] [CompactSpace M]
    {f : M → M} (hf : Isometry f) : Bijective f := by
  refine ⟨hf.injective, fun y ↦ by_contra fun hy ↦ ?_⟩
  have hnotcl : y ∉ closure (Set.range f) := by
    rwa [(isCompact_range hf.continuous).isClosed.closure_eq]
  rw [Metric.mem_closure_iff] at hnotcl; push Not at hnotcl
  obtain ⟨r, hr, hdist_ge⟩ := hnotcl
  obtain ⟨_, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n : ℕ ↦ f^[n] y) (fun _ ↦ Set.mem_univ _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq r hr
  have hlt : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
  have hclose : dist (f^[φ N] y) (f^[φ (N + 1)] y) < r := hN N le_rfl (N + 1) (Nat.le_succ N)
  let k : ℕ := φ (N + 1) - φ N
  have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt)
  have hiter : f^[φ (N + 1)] y = f^[φ N] (f^[k] y) := by
    rw [(Nat.add_sub_of_le hlt.le).symm, Function.iterate_add_apply]
  have hisoN : dist (f^[φ N] y) (f^[φ N] (f^[k] y)) = dist y (f^[k] y) := by
    induction φ N with
    | zero => rfl
    | succ m ih => simpa [Function.iterate_succ_apply'] using (hf.dist_eq _ _).trans ih
  have hfk_mem : f^[k] y ∈ Set.range f := ⟨f^[k - 1] y, by
    rw [← Function.iterate_succ_apply' f (k - 1) y, Nat.succ_eq_add_one, Nat.sub_add_cancel hk_pos]⟩
  linarith [hdist_ge (f^[k] y) hfk_mem, hiter ▸ hclose]

@[ext] private structure CompactIsomGroup (F : Type v) [MetricSpace F] where
  toEquiv : F ≃ᵢ F
private instance instGroupCompactIsomGroup (F : Type v) [MetricSpace F] :
    Group (CompactIsomGroup F) where
  mul a b := ⟨b.toEquiv.trans a.toEquiv⟩; one := ⟨IsometryEquiv.refl F⟩; inv a := ⟨a.toEquiv.symm⟩
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
  inv_mul_cancel a := CompactIsomGroup.ext (IsometryEquiv.ext fun x ↦ a.toEquiv.symm_apply_apply x)
private instance instUniformSpaceCompactIsomGroup (F : Type v) [MetricSpace F] :
    UniformSpace (CompactIsomGroup F) :=
  UniformSpace.comap (fun e : CompactIsomGroup F ↦ (⇑e.toEquiv : F → F)) inferInstance
private theorem CompactIsomGroup.isInducing_coe {F : Type v} [MetricSpace F] :
    Topology.IsInducing (fun e : CompactIsomGroup F ↦ (⇑e.toEquiv : F → F)) := ⟨rfl⟩
private theorem CompactIsomGroup.isEmbedding_coe {F : Type v} [MetricSpace F] :
    Topology.IsEmbedding (fun e : CompactIsomGroup F ↦ (⇑e.toEquiv : F → F)) :=
  ⟨CompactIsomGroup.isInducing_coe, fun _ _ h ↦ CompactIsomGroup.ext (DFunLike.coe_injective h)⟩
private instance instIsTopologicalGroupCompactIsomGroup (F : Type v) [MetricSpace F] :
    IsTopologicalGroup (CompactIsomGroup F) where
  continuous_mul := by
    rw [CompactIsomGroup.isInducing_coe.continuous_iff, continuous_pi_iff]; intro y
    refine continuous_iff_continuousAt.mpr fun ⟨a₀, b₀⟩ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    let Ua : Set (CompactIsomGroup F) :=
      {a | dist (a.toEquiv (b₀.toEquiv y)) (a₀.toEquiv (b₀.toEquiv y)) < ε / 2}
    let Ub : Set (CompactIsomGroup F) := {b | dist (b.toEquiv y) (b₀.toEquiv y) < ε / 2}
    have hUao : IsOpen Ua := Metric.isOpen_ball.preimage ((continuous_apply (b₀.toEquiv y)).comp
      CompactIsomGroup.isInducing_coe.continuous)
    have hUbo : IsOpen Ub := Metric.isOpen_ball.preimage ((continuous_apply y).comp
      CompactIsomGroup.isInducing_coe.continuous)
    refine Filter.mem_of_superset
      (prod_mem_nhds (hUao.mem_nhds (by simp [Ua, hε2])) (hUbo.mem_nhds (by simp [Ub, hε2])))
      fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_
    change dist (a.toEquiv (b.toEquiv y)) (a₀.toEquiv (b₀.toEquiv y)) < ε
    have htri := dist_triangle (a.toEquiv (b.toEquiv y)) (a.toEquiv (b₀.toEquiv y))
      (a₀.toEquiv (b₀.toEquiv y))
    rw [a.toEquiv.isometry.dist_eq] at htri
    change dist (b.toEquiv y) (b₀.toEquiv y) < ε / 2 at hb
    change dist (a.toEquiv (b₀.toEquiv y)) (a₀.toEquiv (b₀.toEquiv y)) < ε / 2 at ha; linarith
  continuous_inv := by
    rw [CompactIsomGroup.isInducing_coe.continuous_iff, continuous_pi_iff]; intro y
    refine continuous_iff_continuousAt.mpr fun a₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let x₀ : F := a₀.toEquiv.symm y
    let U : Set (CompactIsomGroup F) := {a | dist (a.toEquiv x₀) (a₀.toEquiv x₀) < ε}
    have hUo : IsOpen U := Metric.isOpen_ball.preimage ((continuous_apply x₀).comp
      CompactIsomGroup.isInducing_coe.continuous)
    refine Filter.mem_of_superset (hUo.mem_nhds (by simp [U, hε])) fun a ha ↦ ?_
    change dist (a.toEquiv.symm y) x₀ < ε
    rw [← a.toEquiv.isometry.dist_eq, a.toEquiv.apply_symm_apply, dist_comm]
    have ha' : dist (a.toEquiv x₀) (a₀.toEquiv x₀) < ε := ha
    rwa [a₀.toEquiv.apply_symm_apply y] at ha'
private instance instCompactSpaceCompactIsomGroup (F : Type v) [MetricSpace F] [CompactSpace F] :
    CompactSpace (CompactIsomGroup F) := by
  have hcl : IsClosed (Set.range (fun e : CompactIsomGroup F ↦ (⇑e.toEquiv : F → F))) := by
    have hrange : Set.range (fun e : CompactIsomGroup F ↦ (⇑e.toEquiv : F → F)) =
        ⋂ p : F × F, {f : F → F | dist (f p.1) (f p.2) = dist p.1 p.2} := by
      ext f; simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall]
      refine ⟨fun ⟨e, he⟩ a b ↦ by rw [← he]; exact e.toEquiv.isometry.dist_eq a b, fun hdist ↦ ?_⟩
      have hiso : Isometry f := Isometry.of_dist_eq hdist
      exact ⟨⟨{ Equiv.ofBijective f (bijective_of_isometry_compact hiso) with
        isometry_toFun := hiso }⟩, rfl⟩
    rw [hrange]; exact isClosed_iInter fun p ↦
      isClosed_eq ((continuous_apply p.1).dist (continuous_apply p.2)) continuous_const
  have hc : IsCompact ((fun e : CompactIsomGroup F ↦ (⇑e.toEquiv : F → F)) '' Set.univ) := by
    rw [Set.image_univ]; exact hcl.isCompact
  exact ⟨CompactIsomGroup.isEmbedding_coe.isCompact_iff.mpr hc⟩
private instance instMetrizableSpaceCompactIsomGroup (F : Type v) [MetricSpace F]
    [CompactSpace F] : MetrizableSpace (CompactIsomGroup F) := by
  let toC : CompactIsomGroup F → C(F, F) := fun e ↦ ⟨e.toEquiv, e.toEquiv.continuous⟩
  have htoC_inj : Injective toC := fun a b h ↦
    CompactIsomGroup.ext (IsometryEquiv.ext fun x ↦ congrFun (congrArg DFunLike.coe h) x)
  have htoC_cont : Continuous toC := by
    refine continuous_iff_continuousAt.mpr fun e₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun x : F ↦ Metric.ball x (ε / 3))
      (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε3⟩)
    let U : Set (CompactIsomGroup F) := ⋂ x ∈ s, {e | dist (e.toEquiv x) (e₀.toEquiv x) < ε / 3}
    have hUo : IsOpen U := isOpen_biInter_finset fun x _ ↦ Metric.isOpen_ball.preimage
      ((continuous_apply x).comp CompactIsomGroup.isInducing_coe.continuous)
    refine Filter.mem_of_superset
      (hUo.mem_nhds (Set.mem_iInter₂.mpr fun x _ ↦ by simp [hε3])) fun e he ↦
      (ContinuousMap.dist_lt_iff hε).mpr fun y ↦ ?_
    obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ y))
    have hex : dist (e.toEquiv x) (e₀.toEquiv x) < ε / 3 := Set.mem_iInter₂.mp he x hxs
    have h1 : dist (e.toEquiv y) (e.toEquiv x) < ε / 3 := by
      rw [e.toEquiv.isometry.dist_eq]; exact hyx
    have h2 : dist (e₀.toEquiv x) (e₀.toEquiv y) < ε / 3 := by
      rw [e₀.toEquiv.isometry.dist_eq, dist_comm]; exact hyx
    have htri1 := dist_triangle (e.toEquiv y) (e.toEquiv x) (e₀.toEquiv y)
    have htri2 := dist_triangle (e.toEquiv x) (e₀.toEquiv x) (e₀.toEquiv y)
    change dist (e.toEquiv y) (e₀.toEquiv y) < ε; linarith
  exact (htoC_cont.isClosedEmbedding htoC_inj).isEmbedding.metrizableSpace

@[ext] private structure FiberMetCopy {Z Y : Type v} (π : Z → Y) (x₀ : Y) where
  val : {z : Z // π z = x₀}
@[ext] private structure AmbientMetCopy (Z : Type v) where
  val : Z
private theorem trivial_of_isIsometricFactor {G : Type u} {Z Y : Type v} [Group G]
    [UniformSpace Z] [CompactSpace Z] [MetrizableSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
    [MulAction.IsMinimal G Z] [UniformSpace Y] [MetrizableSpace Y] [MulAction G Y]
    {H : Subgroup G} [hHN : H.Normal] (hHK : pointDistalKernel G H = H)
    (hH_Y : ∀ h ∈ H, ∀ y : Y, h • y = y) {x₀ : Y} (hx₀ : MulAction.IsDistalPt G x₀)
    {π : Z → Y} (hπ : MulAction.IsIsometricFactor G π) : ∀ h ∈ H, ∀ z : Z, h • z = z := by
  obtain ⟨hfac, d, hd_cont, hd_nonneg, hd_refl, hd_eq, hd_symm, hd_tri, hd_inv⟩ :=
    MulAction.isIsometricFactor_iff.mp hπ
  have hfib_open := MulAction.isOpen_subtype_fiber_iff_of_fiberMetric hfac.continuous hd_cont
    hd_refl hd_eq hd_symm hd_tri
  let msF : MetricSpace (FiberMetCopy π x₀) :=
    { dist a b := d ⟨(a.val.1, b.val.1), a.val.2.trans b.val.2.symm⟩, dist_self a := hd_refl a.val.1
      dist_comm a b := by simpa using (hd_symm ⟨(a.val.1, b.val.1), _⟩).symm
      dist_triangle a b c := hd_tri a.val.1 b.val.1 c.val.1 _ _
      eq_of_dist_eq_zero {a b} h := FiberMetCopy.ext (Subtype.ext (hd_eq _ h)) }
  let _ := msF
  have _ : CompactSpace {z : Z // π z = x₀} :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hfac.continuous).isCompact
  let eF : {z : Z // π z = x₀} ≃ FiberMetCopy π x₀ :=
    ⟨FiberMetCopy.mk, FiberMetCopy.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heF_cont : Continuous eF := continuous_iff_continuousAt.mpr fun a₀ ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦
      ((hd_cont.comp (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const)
        _)).isOpen_preimage (Set.Iio ε) isOpen_Iio).mem_nhds
        (by change d ⟨(a₀.1, a₀.1), _⟩ < ε; simpa [hd_refl a₀.1] using hε)
  have _ : CompactSpace (FiberMetCopy π x₀) := heF_cont.homeoOfEquivCompactToT2.compactSpace
  obtain ⟨z₀_raw, hz₀_raw⟩ := hfac.surjective x₀
  let y₀ : FiberMetCopy π x₀ := ⟨⟨z₀_raw, hz₀_raw⟩⟩
  let msZ₀ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  let msZM : MetricSpace (AmbientMetCopy Z) :=
    { dist a b := @dist Z msZ₀.toDist a.val b.val
      dist_self a := @dist_self Z msZ₀.toPseudoMetricSpace a.val
      dist_comm a b := @dist_comm Z msZ₀.toPseudoMetricSpace a.val b.val
      dist_triangle a b c := @dist_triangle Z msZ₀.toPseudoMetricSpace a.val b.val c.val
      eq_of_dist_eq_zero {a b} h := AmbientMetCopy.ext (@eq_of_dist_eq_zero Z msZ₀ _ _ h) }
  let _ := msZM
  let homeoZ : Z ≃ₜ AmbientMetCopy Z :=
    { toFun := AmbientMetCopy.mk, invFun := AmbientMetCopy.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_iff_continuousAt.mpr fun z₁ ↦
        Metric.tendsto_nhds.mpr fun ε hε ↦ @Metric.ball_mem_nhds Z msZ₀.toPseudoMetricSpace z₁ ε hε
      continuous_invFun := continuous_iff_continuousAt.mpr fun z₁ ↦ by
        change Tendsto AmbientMetCopy.val (𝓝 z₁)
          (@nhds Z msZ₀.toUniformSpace.toTopologicalSpace z₁.val)
        exact (@Metric.tendsto_nhds _ _ msZ₀.toPseudoMetricSpace _ _).mpr fun ε hε ↦
          Metric.ball_mem_nhds z₁ hε }
  have _ : CompactSpace (AmbientMetCopy Z) := homeoZ.compactSpace
  let E := MulAction.EllisSemigroup G Z
  let toE : G → E := MulAction.EllisSemigroup.toEllisSemigroup (M := G) (X := Z)
  have hE_fib : ∀ (t : E) {z₁ z₂ : Z}, π z₁ = π z₂ → π (t z₁) = π (t z₂) := fun t {z₁ z₂} h₁₂ ↦ by
    refine closure_minimal ?_
      (isClosed_eq (hfac.continuous.comp (continuous_apply z₁))
        (hfac.continuous.comp (continuous_apply z₂))) t.coe_mem_ellisSemigroupSet
    rintro _ ⟨g, rfl⟩; change π (g • z₁) = π (g • z₂); rw [hfac.map_smul, hfac.map_smul, h₁₂]
  have hE_iso : ∀ (t : E) {z₁ z₂ : Z} (h₁₂ : π z₁ = π z₂),
      d ⟨(t z₁, t z₂), hE_fib t h₁₂⟩ = d ⟨(z₁, z₂), h₁₂⟩ := fun t {z₁ z₂} h₁₂ ↦ by
    let Fset : Set (Z × Z) := {p | π p.1 = π p.2}
    have hFcl : IsClosed Fset :=
      isClosed_eq (hfac.continuous.comp continuous_fst) (hfac.continuous.comp continuous_snd)
    have hCcl : IsClosed (Subtype.val '' {q : Fset | d q = d ⟨(z₁, z₂), h₁₂⟩}) :=
      hFcl.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq hd_cont continuous_const)
    have hmem := closure_minimal ?_
      (hCcl.preimage ((continuous_apply z₁).prodMk (continuous_apply z₂)))
      t.coe_mem_ellisSemigroupSet
    · obtain ⟨⟨_, htz⟩, hdt, heq_pair⟩ := hmem; cases heq_pair; exact hdt
    · rintro _ ⟨g, rfl⟩
      exact ⟨⟨(g • z₁, g • z₂), by dsimp [Fset]; rw [hfac.map_smul, hfac.map_smul, h₁₂]⟩,
        hd_inv g z₁ z₂ h₁₂ _, rfl⟩
  let res : E → C(FiberMetCopy π x₀, AmbientMetCopy Z) := fun t ↦
    { toFun a := homeoZ (t a.val.1)
      continuous_toFun := by
        let x₁ : Y := π (t y₀.val.1)
        let f_sub : FiberMetCopy π x₀ → {z : Z // π z = x₁} :=
          fun a ↦ ⟨t a.val.1, hE_fib t (a.val.2.trans y₀.val.2.symm)⟩
        have hf_sub_cont : Continuous f_sub := continuous_def.mpr fun s hs ↦
          Metric.isOpen_iff.mpr fun a ha ↦ by
            obtain ⟨r, hr, hball⟩ := (hfib_open x₁ s).mp hs (f_sub a) ha
            refine ⟨r, hr, fun b hb ↦ hball (f_sub b) ?_⟩
            simpa [f_sub, dist] using (hE_iso t (b.val.2.trans a.val.2.symm)).trans_lt hb
        exact homeoZ.continuous.comp (continuous_subtype_val.comp hf_sub_cont) }
  have hunif_d_to_Z : ∀ ε > 0, ∃ δ > 0, ∀ p : {q : Z × Z // π q.1 = π q.2},
      d p < δ → dist (homeoZ p.1.1) (homeoZ p.1.2) < ε := fun ε hε ↦ by
    have _ : CompactSpace {q : Z × Z // π q.1 = π q.2} := isCompact_iff_compactSpace.mp
      (isClosed_eq (hfac.continuous.comp continuous_fst)
        (hfac.continuous.comp continuous_snd)).isCompact
    let Kε : Set {q : Z × Z // π q.1 = π q.2} := {p | ε ≤ dist (homeoZ p.1.1) (homeoZ p.1.2)}
    have hKε_cpt : IsCompact Kε := (isClosed_le continuous_const
      ((homeoZ.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
        (homeoZ.continuous.comp (continuous_snd.comp continuous_subtype_val)))).isCompact
    rcases Kε.eq_empty_or_nonempty with hEmpty | hNe
    · refine ⟨1, zero_lt_one, fun p _ ↦ by_contra fun hge ↦ ?_⟩
      have hpK : p ∈ Kε := not_lt.mp hge; rw [hEmpty] at hpK; exact hpK
    · obtain ⟨p₀, hp₀K, hp₀_min⟩ := hKε_cpt.exists_isMinOn hNe hd_cont.continuousOn
      refine ⟨d p₀, lt_of_le_of_ne (hd_nonneg p₀) fun h0 ↦ ?_,
        fun p hlt ↦ by_contra fun hge ↦ not_le_of_gt hlt (hp₀_min (not_lt.mp hge))⟩
      have hdist0 : dist (homeoZ p₀.1.1) (homeoZ p₀.1.2) = 0 := by
        rw [hd_eq p₀ h0.symm, dist_self]
      linarith [show ε ≤ 0 from hdist0 ▸ hp₀K]
  have hres_cont : Continuous res := by
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hdZ⟩ := hunif_d_to_Z (ε / 4) (by positivity)
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun a : FiberMetCopy π x₀ ↦ Metric.ball a δ) (fun _ ↦ Metric.isOpen_ball)
      (fun a _ ↦ Set.mem_iUnion.mpr ⟨a, Metric.mem_ball_self hδ⟩)
    let W : Set E := ⋂ a ∈ s, {t : E | dist (homeoZ (t a.val.1)) (homeoZ (t₀ a.val.1)) < ε / 4}
    have hWo : IsOpen W := isOpen_biInter_finset fun a _ ↦ Metric.isOpen_ball.preimage
      (homeoZ.continuous.comp (MulAction.EllisSemigroup.continuous_eval a.val.1))
    refine Filter.mem_of_superset
      (hWo.mem_nhds (Set.mem_iInter₂.mpr fun a _ ↦ by
        change dist (homeoZ (t₀ a.val.1)) (homeoZ (t₀ a.val.1)) < ε / 4
        rw [dist_self]; positivity)) fun t ht ↦
      (ContinuousMap.dist_lt_iff hε).mpr fun b ↦ ?_
    obtain ⟨a, has, hba⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ b))
    have hta : dist (homeoZ (t a.val.1)) (homeoZ (t₀ a.val.1)) < ε / 4 :=
      Set.mem_iInter₂.mp ht a has
    have h1 : dist (homeoZ (t b.val.1)) (homeoZ (t a.val.1)) < ε / 4 :=
      hdZ ⟨(t b.val.1, t a.val.1), hE_fib t (b.val.2.trans a.val.2.symm)⟩
        (by rw [hE_iso]; exact Metric.mem_ball.mp hba)
    have h2 : dist (homeoZ (t₀ a.val.1)) (homeoZ (t₀ b.val.1)) < ε / 4 :=
      hdZ ⟨(t₀ a.val.1, t₀ b.val.1), hE_fib t₀ (a.val.2.trans b.val.2.symm)⟩
        (by rw [hE_iso]; exact Metric.mem_ball'.mp hba)
    have htri1 := dist_triangle (homeoZ (t b.val.1)) (homeoZ (t a.val.1)) (homeoZ (t₀ b.val.1))
    have htri2 := dist_triangle (homeoZ (t a.val.1)) (homeoZ (t₀ a.val.1)) (homeoZ (t₀ b.val.1))
    change dist (homeoZ (t b.val.1)) (homeoZ (t₀ b.val.1)) < ε; linarith
  let ISpace : Set C(FiberMetCopy π x₀, AmbientMetCopy Z) := Set.range res
  have _ : CompactSpace ISpace := isCompact_iff_compactSpace.mp (isCompact_range hres_cont)
  let postG : G → C(AmbientMetCopy Z, AmbientMetCopy Z) := fun g ↦
    ⟨fun z ↦ homeoZ (g • z.val),
      homeoZ.continuous.comp ((continuous_const_smul g).comp homeoZ.symm.continuous)⟩
  let actI : MulAction G ISpace :=
    { smul g φ := ⟨(postG g).comp φ.1, by
        obtain ⟨t, ht⟩ := φ.2; refine ⟨toE g * t, ContinuousMap.ext fun a ↦ ?_⟩
        have hta : φ.1 a = homeoZ (t a.val.1) := congrFun (congrArg DFunLike.coe ht.symm) a
        exact AmbientMetCopy.ext (by
          change (toE g * t) a.val.1 = g • (φ.1 a).val
          rw [MulAction.EllisSemigroup.mul_apply, hta]; rfl)⟩
      one_smul φ := Subtype.ext (ContinuousMap.ext fun a ↦ AmbientMetCopy.ext (one_smul G _))
      mul_smul g₁ g₂ φ :=
        Subtype.ext (ContinuousMap.ext fun a ↦ AmbientMetCopy.ext (mul_smul g₁ g₂ _)) }
  let _ := actI
  have _ : ContinuousConstSMul G ISpace := ⟨fun g ↦ Continuous.subtype_mk
    ((ContinuousMap.continuous_postcomp (postG g)).comp continuous_subtype_val) _⟩
  have hres_smul : ∀ (g : G) (t : E),
      g • (⟨res t, t, rfl⟩ : ISpace) = ⟨res (toE g * t), _, rfl⟩ :=
    fun g t ↦ Subtype.ext (ContinuousMap.ext fun a ↦
      AmbientMetCopy.ext (MulAction.EllisSemigroup.mul_apply (toE g) t a.val.1).symm)
  have hI_bij : ∀ φ : ISpace,
      (∀ a : FiberMetCopy π x₀, π (φ.1 a).val = π (φ.1 y₀).val) ∧
      (∀ a b : FiberMetCopy π x₀,
        d ⟨((φ.1 a).val, (φ.1 b).val),
          by obtain ⟨t, ht⟩ := φ.2; rw [← ht]; exact hE_fib t (a.val.2.trans b.val.2.symm)⟩ =
          dist a b) ∧
      ∀ z : Z, π z = π (φ.1 y₀).val → ∃! a : FiberMetCopy π x₀, (φ.1 a).val = z := by
    intro φ; obtain ⟨t, ht⟩ := φ.2
    have hval : ∀ a : FiberMetCopy π x₀, (φ.1 a).val = t a.val.1 := fun a ↦
      congrArg AmbientMetCopy.val (congrFun (congrArg DFunLike.coe ht.symm) a)
    have hfib_eq : ∀ a : FiberMetCopy π x₀, π (φ.1 a).val = π (φ.1 y₀).val := fun a ↦ by
      rw [hval a, hval y₀]; exact hE_fib t (a.val.2.trans y₀.val.2.symm)
    have hiso_eq : ∀ a b : FiberMetCopy π x₀,
        d ⟨((φ.1 a).val, (φ.1 b).val), (hfib_eq a).trans (hfib_eq b).symm⟩ = dist a b :=
      fun a b ↦ by simp_rw [hval]; exact hE_iso t (a.val.2.trans b.val.2.symm)
    refine ⟨hfib_eq, fun a b ↦ hiso_eq a b, fun z hz ↦ ?_⟩
    have horb_dense : closure (MulAction.orbit G (t y₀.val.1)) = Set.univ :=
      (MulAction.dense_orbit G (t y₀.val.1)).closure_eq
    rw [MulAction.closure_orbit_eq_range_ellisSemigroup] at horb_dense
    obtain ⟨s, hs_y₀⟩ : ∃ s : E, s (t y₀.val.1) = y₀.val.1 :=
      Set.eq_univ_iff_forall.mp horb_dense y₀.val.1
    have hst_fib : ∀ a : FiberMetCopy π x₀, π ((s * t) a.val.1) = x₀ := fun a ↦ by
      rw [MulAction.EllisSemigroup.mul_apply]
      exact (hE_fib s (hE_fib t (a.val.2.trans y₀.val.2.symm))).trans
        ((congrArg π hs_y₀).trans y₀.val.2)
    let stF : FiberMetCopy π x₀ → FiberMetCopy π x₀ := fun a ↦ ⟨⟨(s * t) a.val.1, hst_fib a⟩⟩
    have hstF_bij : Bijective stF := bijective_of_isometry_compact
      (Isometry.of_dist_eq fun a b ↦ hE_iso (s * t) (a.val.2.trans b.val.2.symm))
    have hsz_fib : π (s z) = x₀ :=
      (hE_fib s (hz.trans (congrArg π (hval y₀)))).trans ((congrArg π hs_y₀).trans y₀.val.2)
    obtain ⟨a, ha⟩ := hstF_bij.2 ⟨⟨s z, hsz_fib⟩⟩
    have hs_eq : s (t a.val.1) = s z := congrArg (fun p : FiberMetCopy π x₀ ↦ p.val.1) ha
    have htz_fib : π (t a.val.1) = π z :=
      (hE_fib t (a.val.2.trans y₀.val.2.symm)).trans ((congrArg π (hval y₀)).symm.trans hz.symm)
    have hta_z : (φ.1 a).val = z := by
      rw [hval a]
      exact hd_eq ⟨(t a.val.1, z), htz_fib⟩ (by rw [← hE_iso s htz_fib]; simp [hs_eq, hd_refl])
    refine ⟨a, hta_z, fun b hb ↦ eq_of_dist_eq_zero ?_⟩
    rw [← hiso_eq b a]; exact (congrArg d (Subtype.ext (Prod.ext hb hta_z))).trans (hd_refl z)
  have _ : MulAction.IsMinimal G ISpace := by
    obtain ⟨L, hL⟩ := MulAction.EllisSemigroup.exists_isMinimalLeftIdeal (M := G) (X := Z)
    obtain ⟨u, huL, hu_idem, huy₀⟩ :=
      MulAction.EllisSemigroup.exists_isIdempotentElem_eval_eq_self_of_isMinimalSet hL
        (MulAction.isMinimalSet_univ_iff.mpr ⟨⟨z₀_raw⟩, inferInstance⟩) (Set.mem_univ y₀.val.1)
    have hu_fib : ∀ a : FiberMetCopy π x₀, π (u a.val.1) = x₀ := fun a ↦
      (hE_fib u (a.val.2.trans y₀.val.2.symm)).trans ((congrArg π huy₀).trans y₀.val.2)
    let uF : FiberMetCopy π x₀ → FiberMetCopy π x₀ := fun a ↦ ⟨⟨u a.val.1, hu_fib a⟩⟩
    have huF_bij : Bijective uF := bijective_of_isometry_compact
      (Isometry.of_dist_eq fun a b ↦ hE_iso u (a.val.2.trans b.val.2.symm))
    have hu_id : ∀ a : FiberMetCopy π x₀, u a.val.1 = a.val.1 := fun a ↦ by
      have huu : uF (uF a) = uF a := FiberMetCopy.ext <| Subtype.ext <| by
        change u (u a.val.1) = u a.val.1; rw [← MulAction.EllisSemigroup.mul_apply, hu_idem.eq]
      exact congrArg (fun p : FiberMetCopy π x₀ ↦ p.val.1) (huF_bij.1 huu)
    refine ⟨fun φ ↦ ?_⟩; obtain ⟨t, ht⟩ := φ.2; let p : E := t * u
    have hpL : p ∈ L := hL.mul_mem t huL
    have hresp_eq : (⟨res p, p, rfl⟩ : ISpace) = φ := Subtype.ext <| ContinuousMap.ext fun a ↦ by
      rw [← ht]; exact AmbientMetCopy.ext
        ((MulAction.EllisSemigroup.mul_apply t u a.val.1).trans (congrArg t (hu_id a)))
    rw [← hresp_eq]; refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun ψ ↦ ?_)
    obtain ⟨s, hs⟩ := ψ.2
    have hLp : (· * p) '' Set.univ = L :=
      MulAction.EllisSemigroup.principal_eq_of_isMinimalLeftIdeal hL hpL
    have hsu_mem : s * u ∈ (· * p) '' Set.univ := by rw [hLp]; exact hL.mul_mem s huL
    obtain ⟨r, -, hrp⟩ := hsu_mem; have hrp' : r * p = s * u := hrp
    let mulRes : E → ISpace := fun q ↦ ⟨res (q * p), q * p, rfl⟩
    have hmulRes_cont : Continuous mulRes :=
      Continuous.subtype_mk (hres_cont.comp (MulAction.EllisSemigroup.continuous_mul_right p)) _
    have himg : mulRes r ∈ mulRes '' closure (Set.range toE) := by
      rw [MulAction.EllisSemigroup.denseRange_toEllisSemigroup.closure_eq]
      exact ⟨r, Set.mem_univ r, rfl⟩
    have hψ_eq : mulRes r = ψ := Subtype.ext <| ContinuousMap.ext fun a ↦ by
      rw [← hs]; exact AmbientMetCopy.ext (by
        change (r * p) a.val.1 = s a.val.1; rw [hrp', MulAction.EllisSemigroup.mul_apply, hu_id a])
    rw [← hψ_eq]; refine closure_mono ?_ (image_closure_subset_closure_image hmulRes_cont himg)
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, (hres_smul g p).symm⟩
  let idF₀ : ISpace := ⟨res 1, 1, rfl⟩
  have hid_dist : MulAction.IsDistalPt G idF₀ := by
    rw [MulAction.isDistalPt_iff]; intro φ hprox
    let qI : ISpace → Y := fun ψ ↦ π (ψ.1 y₀).val
    have hqI_cont : Continuous qI := hfac.continuous.comp (homeoZ.symm.continuous.comp
      (continuous_eval.comp (continuous_subtype_val.prodMk continuous_const)))
    have hq_prox : MulAction.Proximal G (qI idF₀) (qI φ) :=
      hprox.map_of_uniformContinuous (CompactSpace.uniformContinuous_of_continuous hqI_cont)
        fun g ψ ↦ hfac.map_smul g (ψ.1 y₀).val
    have hqid : qI idF₀ = x₀ := y₀.val.2
    have hqφ : qI φ = x₀ := by
      rw [hqid] at hq_prox; exact (MulAction.isDistalPt_iff.mp hx₀ _ hq_prox).symm
    obtain ⟨ψ, hψ_mem⟩ := MulAction.proximal_iff_exists_mem_closure_orbit_diagonal.mp hprox
    obtain ⟨tφ, htφ⟩ := φ.2
    let pairFn : E → ISpace × ISpace := fun t ↦ (⟨res t, t, rfl⟩, ⟨res (t * tφ), t * tφ, rfl⟩)
    have hpair_cont : Continuous pairFn := (Continuous.subtype_mk hres_cont _).prodMk
      (Continuous.subtype_mk (hres_cont.comp (MulAction.EllisSemigroup.continuous_mul_right tφ)) _)
    have horb_sub : MulAction.orbit G (idF₀, φ) ⊆ Set.range pairFn := by
      rintro _ ⟨g, rfl⟩
      refine ⟨toE g, Prod.ext (by simpa [idF₀] using (hres_smul g 1).symm) ?_⟩
      rw [show φ = ⟨res tφ, tφ, rfl⟩ from Subtype.ext htφ.symm]; exact (hres_smul g tφ).symm
    obtain ⟨t, ht_eq⟩ := closure_minimal horb_sub (isCompact_range hpair_cont).isClosed hψ_mem
    have ht_same : res t = res (t * tφ) :=
      congrArg Subtype.val ((congrArg Prod.fst ht_eq).trans (congrArg Prod.snd ht_eq).symm)
    refine Subtype.ext (ContinuousMap.ext fun a ↦ ?_)
    have h_eval : t a.val.1 = t (tφ a.val.1) :=
      (congrArg AmbientMetCopy.val (congrFun (congrArg DFunLike.coe ht_same) a)).trans
        (MulAction.EllisSemigroup.mul_apply t tφ a.val.1)
    have htφ_val : tφ a.val.1 = (φ.1 a).val :=
      congrArg AmbientMetCopy.val (congrFun (congrArg DFunLike.coe htφ) a)
    have htφ_fib : π (tφ a.val.1) = x₀ := by rw [htφ_val, (hI_bij φ).1 a]; exact hqφ
    have ha_eq : a.val.1 = tφ a.val.1 :=
      hd_eq ⟨(a.val.1, tφ a.val.1), a.val.2.trans htφ_fib.symm⟩ <| by
        rw [← hE_iso t (a.val.2.trans htφ_fib.symm)]
        have hsub_eq : (⟨(t a.val.1, t (tφ a.val.1)), hE_fib t (a.val.2.trans htφ_fib.symm)⟩ :
            {p : Z × Z // π p.1 = π p.2}) = ⟨(t (tφ a.val.1), t (tφ a.val.1)), rfl⟩ :=
          Subtype.ext (Prod.ext h_eval rfl)
        rw [hsub_eq]; exact hd_refl _
    exact AmbientMetCopy.ext (ha_eq.trans htφ_val)
  have hinvAct_fib : ∀ (φ : ISpace) (h : H) (a : FiberMetCopy π x₀),
      π (h.1 • (φ.1 a).val) = π (φ.1 y₀).val := fun φ h a ↦ by
    rw [hfac.map_smul, hH_Y h.1 h.2, (hI_bij φ).1 a]
  let invAct : ISpace → H → FiberMetCopy π x₀ → FiberMetCopy π x₀ := fun φ h a ↦
    Classical.choose ((hI_bij φ).2.2 (h.1 • (φ.1 a).val) (hinvAct_fib φ h a))
  have hinvAct_spec : ∀ (φ : ISpace) (h : H) (a : FiberMetCopy π x₀),
      (φ.1 (invAct φ h a)).val = h.1 • (φ.1 a).val := fun φ h a ↦
    (Classical.choose_spec ((hI_bij φ).2.2 (h.1 • (φ.1 a).val) (hinvAct_fib φ h a))).1
  have hinvAct_uniq : ∀ (φ : ISpace) (h : H) (a c : FiberMetCopy π x₀),
      (φ.1 c).val = h.1 • (φ.1 a).val → c = invAct φ h a := fun φ h a c hc ↦
    (Classical.choose_spec ((hI_bij φ).2.2 (h.1 • (φ.1 a).val) (hinvAct_fib φ h a))).2 c hc
  have hinvAct_iso : ∀ (φ : ISpace) (h : H), Isometry (invAct φ h) := fun φ h ↦
    Isometry.of_dist_eq fun a b ↦ by
      rw [← (hI_bij φ).2.1 (invAct φ h a) (invAct φ h b)]; simp_rw [hinvAct_spec]
      rw [hd_inv h.1 _ _ ((hI_bij φ).1 a |>.trans ((hI_bij φ).1 b).symm)]
      exact (hI_bij φ).2.1 a b
  let toIsom : ∀ (φ : ISpace) (h : H), CompactIsomGroup (FiberMetCopy π x₀) := fun φ h ↦
    ⟨{ Equiv.ofBijective (invAct φ h) (bijective_of_isometry_compact (hinvAct_iso φ h)) with
       isometry_toFun := hinvAct_iso φ h }⟩
  let Ψ : ISpace → HomSpace H (CompactIsomGroup (FiberMetCopy π x₀)) := fun φ ↦
    ⟨{ toFun h := toIsom φ h
       map_one' := CompactIsomGroup.ext (IsometryEquiv.ext fun a ↦
         (hinvAct_uniq φ 1 a a (by simp)).symm)
       map_mul' h₁ h₂ := CompactIsomGroup.ext <| IsometryEquiv.ext fun a ↦ by
         refine (hinvAct_uniq φ (h₁ * h₂) a (invAct φ h₁ (invAct φ h₂ a)) ?_).symm
         rw [hinvAct_spec, hinvAct_spec, Subgroup.coe_mul, mul_smul] }⟩
  have hΨ_cont : Continuous Ψ := by
    refine HomSpace.continuous_iff.mpr fun h ↦ ?_
    rw [CompactIsomGroup.isInducing_coe.continuous_iff, continuous_pi_iff]; intro a
    refine continuous_iff_continuousAt.mpr fun φ₀ ↦ continuousAt_iff_ultrafilter.mpr fun ℱ hℱ ↦ ?_
    obtain ⟨c₀, -, hc₀⟩ := isCompact_univ.ultrafilter_le_nhds
      (ℱ.map (fun φ : ISpace ↦ invAct φ h a)) (le_principal_iff.mpr Filter.univ_mem)
    have heval_cont : Continuous (fun p : ISpace × FiberMetCopy π x₀ ↦ (p.1.1 p.2).val) :=
      homeoZ.symm.continuous.comp
        (continuous_eval.comp (continuous_subtype_val.prodMap continuous_id))
    have hlim_lhs : Tendsto (fun φ : ISpace ↦ (φ.1 (invAct φ h a)).val) ℱ (𝓝 (φ₀.1 c₀).val) :=
      (heval_cont.tendsto (φ₀, c₀)).comp ((show Tendsto id (↑ℱ) (𝓝 φ₀) from hℱ).prodMk_nhds hc₀)
    have hlim_rhs : Tendsto (fun φ : ISpace ↦ h.1 • (φ.1 a).val) ℱ (𝓝 (h.1 • (φ₀.1 a).val)) :=
      ((continuous_const_smul h.1).comp
        (heval_cont.comp (continuous_id.prodMk continuous_const))).tendsto φ₀ |>.comp hℱ
    have hlim_eq : Tendsto (fun φ : ISpace ↦ (φ.1 (invAct φ h a)).val) ℱ
        (𝓝 (h.1 • (φ₀.1 a).val)) := by simpa [hinvAct_spec] using hlim_rhs
    rwa [hinvAct_uniq φ₀ h a c₀ (tendsto_nhds_unique hlim_lhs hlim_eq)] at hc₀
  have hΨ_smul : ∀ (g : G) (φ : ISpace), Ψ (g • φ) = g • Ψ φ := fun g φ ↦ HomSpace.ext fun h ↦
    CompactIsomGroup.ext <| IsometryEquiv.ext fun a ↦ by
      have hg_val : ∀ b : FiberMetCopy π x₀, ((g • φ).1 b).val = g • (φ.1 b).val := fun _ ↦ rfl
      have hconj_mem : g⁻¹ * h.1 * g ∈ H := by simpa using hHN.conj_mem h.1 h.2 g⁻¹
      refine (hinvAct_uniq (g • φ) h a (invAct φ ⟨g⁻¹ * h.1 * g, hconj_mem⟩ a) ?_).symm
      rw [hg_val, hg_val, hinvAct_spec]; simp [mul_smul]
  have hΨ_dist : IsGPointDistalHom G (Ψ idF₀) :=
    isGPointDistalHom_iff_isOrbitDistalPt.mpr
      (hid_dist.isOrbitDistalPt.map_of_continuous hΨ_cont hΨ_smul)
  have hfix_F₀ : ∀ h ∈ H, ∀ a : FiberMetCopy π x₀, h • a.val.1 = a.val.1 := fun h hh a ↦ by
    have h1 := apply_eq_one_of_mem_pointDistalKernel (hHK.symm ▸ hh) hΨ_dist
    have ha_eq : invAct idF₀ ⟨h, hh⟩ a = a :=
      congrFun (congrArg (fun e : CompactIsomGroup _ ↦ ⇑e.toEquiv) h1) a
    have hspec := hinvAct_spec idF₀ ⟨h, hh⟩ a; rw [ha_eq] at hspec; exact hspec.symm
  intro h hh z
  have hfix_sub : MulAction.orbit G y₀.val.1 ⊆ {w : Z | h • w = w} := by
    rintro _ ⟨g, rfl⟩; have hconj : g⁻¹ * h * g ∈ H := by simpa using hHN.conj_mem h hh g⁻¹
    calc h • (g • y₀.val.1) = g • ((g⁻¹ * h * g) • y₀.val.1) := by simp [mul_smul]
      _ = g • y₀.val.1 := by rw [hfix_F₀ _ hconj y₀]
  have huniv_fix := closure_minimal hfix_sub (isClosed_eq (continuous_const_smul h) continuous_id)
  rw [(MulAction.dense_orbit G y₀.val.1).closure_eq] at huniv_fix; exact huniv_fix (Set.mem_univ z)

/-- **Lemma**: Let a group $G$ act continuously and minimally on a compact metrizable uniform space
$X$ such that $(X, G)$ is strictly almost-isometric (`MulAction.IsStrictlyAI G X`). If
$H \trianglelefteq G$ is a normal subgroup satisfying $H^{\{G\}} = H$, then $H$ acts trivially on
$X$. -/
theorem trivial_action_of_isStrictlyAI_of_pointDistalKernel_eq {G : Type u} {X : Type v}
    [Group G] [UniformSpace X] [MulAction G X] (hAI : MulAction.IsStrictlyAI G X)
    {H : Subgroup G} [hHN : H.Normal] (hHK : pointDistalKernel G H = H) :
    ∀ h ∈ H, ∀ x : X, h • x = x := by
  obtain ⟨T⟩ := MulAction.isStrictlyAI_iff.mp hAI
  have hstage : ∀ (β : Ordinal.{0}) (hβ : β ≤ T.α),
      ∀ h ∈ H, ∀ z : T.space ⟨β, hβ⟩, h • z = z := fun β ↦ by
    refine SuccOrder.limitRecOn β ?_ ?_ ?_
    · intro β₀ hmin hβ h _ z; have h0 : β₀ = 0 := by simpa using IsMin.eq_bot hmin
      subst h0; exact T.subsingleton_zero.elim (h • z) z
    · intro γ _ ih hsucc; have hγ_lt : γ < T.α := (Order.lt_succ γ).trans_le hsucc
      have ihγ := ih hγ_lt.le
      let i₀ : Set.Iic T.α := ⟨γ, hγ_lt.le⟩; let i₁ : Set.Iic T.α := ⟨Order.succ γ, hsucc⟩
      let π := T.proj (show i₀ ≤ i₁ from Order.le_succ γ)
      rcases T.step γ hγ_lt with halm | hiso
      · obtain ⟨hfac, _, z₀, rfl, huniq⟩ := MulAction.isAlmostOneToOneFactor_iff.mp halm
        have hfix_z₀ : ∀ h ∈ H, h • z₀ = z₀ := fun h hh ↦
          huniq (h • z₀) ((hfac.map_smul h z₀).trans (ihγ h hh (π z₀)))
        intro h hh z; have hfix_sub : MulAction.orbit G z₀ ⊆ {w | h • w = w} := by
          rintro _ ⟨g, rfl⟩; have hconj : g⁻¹ * h * g ∈ H := by simpa using hHN.conj_mem h hh g⁻¹
          calc h • (g • z₀) = g • ((g⁻¹ * h * g) • z₀) := by simp [mul_smul]
            _ = g • z₀ := by rw [hfix_z₀ _ hconj]
        have huniv := closure_minimal hfix_sub
          (isClosed_eq (continuous_const_smul h) continuous_id)
        rw [(MulAction.dense_orbit G z₀).closure_eq] at huniv; exact huniv (Set.mem_univ z)
      · have hAI_γ : MulAction.IsStrictlyAI G (T.space i₀) :=
          MulAction.isStrictlyAI_iff.mpr ⟨truncateStrictlyAITower T γ hγ_lt.le⟩
        obtain ⟨x₀, hx₀⟩ := hAI_γ.exists_isDistalPt
        exact trivial_of_isIsometricFactor hHK ihγ hx₀ hiso
    · intro δ hlim ih hδ h hh z
      refine (T.limit_bijective δ hδ hlim).injective (Subtype.ext (funext fun γ ↦ ?_))
      change T.proj _ (h • z) = T.proj _ z
      rw [(T.isFactorMap_proj _).map_smul]; exact ih γ.1 γ.2 (γ.2.le.trans hδ) h hh _
  intro h hh x; obtain ⟨z, rfl⟩ := T.topHomeomorph.surjective x
  rw [← T.topHomeomorph_smul, hstage T.α le_rfl h hh z]

/-- Every normal subgroup $H \trianglelefteq G$ of a countable group $G$ satisfying
$H^{\{G\}} = H$ acts trivially on every minimal compact metrizable point-distal $G$-space. -/
theorem trivial_action_of_isPointDistal_of_pointDistalKernel_eq {G : Type u} {X : Type v}
    [Group G] [Countable G] [UniformSpace X] [CompactSpace X] [MetrizableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    (hdist : ∃ x₀ : X, MulAction.IsDistalPt G x₀) {H : Subgroup G} [H.Normal]
    (hHK : pointDistalKernel G H = H) : ∀ h ∈ H, ∀ x : X, h • x = x := by
  obtain ⟨Y, uY, cptY, metY, actY, contY, _, hAIY, π, hπ⟩ :=
    PaperLib.MulAction.exists_isStrictlyAI_almostOneToOneFactor hdist
  let _ := uY; let _ := cptY; let _ := metY; let _ := actY; let _ := contY
  have hfac := (MulAction.isAlmostOneToOneFactor_iff.mp hπ).1
  have htrivY := trivial_action_of_isStrictlyAI_of_pointDistalKernel_eq hAIY hHK
  intro h hh x; obtain ⟨y, rfl⟩ := hfac.surjective x; rw [← hfac.map_smul, htrivY h hh y]

/-- If a countable group $G$ admits an effective point-distal continuous action on a compact
metrizable uniform space, then `pointDistalRadical G = ⊥`. -/
theorem pointDistalRadical_eq_bot_of_isEffectiveAction_of_isPointDistalAction {G : Type u}
    {X : Type v} [Group G] [Countable G] [UniformSpace X] [CompactSpace X] [MetrizableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (heff : IsEffectiveAction G X)
    (hpd : IsPointDistalAction G X) : pointDistalRadical G = ⊥ := by
  have _ : MulAction.IsMinimal G X := hpd.isMinimal
  obtain ⟨x₀, -, hx₀⟩ := isPointDistalAction_iff.mp hpd
  have hx₀_pt : MulAction.IsDistalPt G x₀ := MulAction.isOrbitDistalPt_iff_isDistalPt.mp
    (MulAction.isOrbitDistalPt_iff.mpr (isDistalPoint_iff.mp hx₀))
  refine (pointDistalRadical_eq_bot_iff G).mp fun H _ hHne hHK ↦ ?_
  have htriv := trivial_action_of_isPointDistal_of_pointDistalKernel_eq ⟨x₀, hx₀_pt⟩ hHK
  refine hHne ((Subgroup.eq_bot_iff_forall H).mpr fun h hh ↦ by_contra fun hne1 ↦ ?_)
  obtain ⟨x, hx⟩ := isEffectiveAction_iff.mp heff h hne1; exact hx (htriv h hh x)

private theorem isDistalPoint_pi {G : Type u} {ι : Type w} {X : ι → Type v} [Group G]
    [∀ i, UniformSpace (X i)] [∀ i, MulAction G (X i)]
    {x : ∀ i, X i} (hx : ∀ i, IsDistalPoint G (x i)) : IsDistalPoint G x := by
  rw [isDistalPoint_iff]; intro y hy hprox; funext i
  have hyi : y i ∈ closure (MulAction.orbit G (x i)) := by
    refine closure_mono ?_ (image_closure_subset_closure_image (continuous_apply i) ⟨y, hy, rfl⟩)
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩
  exact isDistalPoint_iff.mp (hx i) (y i) hyi
    (hprox.map_of_uniformContinuous (Pi.uniformContinuous_proj _ i) (fun _ _ ↦ rfl))

/-- **Theorem**: For a countable group $G$, if the set of distal points in $(2^G, G)$ is dense,
then the point-distal radical of $G$ is trivial (`pointDistalRadical G = ⊥`). -/
theorem pointDistalRadical_eq_bot_of_dense_isDistalPoint {G : Type u} [Group G] [Countable G]
    (hdense : Dense {x : BernoulliShift G | IsDistalPoint G x}) : pointDistalRadical G = ⊥ := by
  classical
  let NonOne := {g : G // g ≠ 1}
  have hex : ∀ g : NonOne, ∃ x : BernoulliShift G, IsDistalPoint G x ∧ g.1 • x ≠ x := fun g ↦ by
    let F : Finset G := {1, g.1}; let pat : F → Bool := fun k ↦ decide (k.1 = 1)
    obtain ⟨x, hxC, hxD⟩ := hdense.inter_open_nonempty (ShiftSpace.cylinder F pat)
      (ShiftSpace.isOpen_cylinder F pat) (ShiftSpace.nonempty_cylinder F pat)
    refine ⟨x, hxD, fun heq ↦ ?_⟩
    have hx1 : x 1 = true := by
      simpa [pat] using ShiftSpace.mem_cylinder_iff.mp hxC ⟨1, by simp [F]⟩
    have hxg : x g.1 = false := by
      simpa [pat, g.2] using ShiftSpace.mem_cylinder_iff.mp hxC ⟨g.1, by simp [F]⟩
    have hsmul1 : (g.1 • x) 1 = false := by simp [hxg]
    rw [heq, hx1] at hsmul1; cases hsmul1
  choose xFam hxFam_dist hxFam_ne using hex
  have _ : MetrizableSpace (NonOne → BernoulliShift G) := metrizableSpace_pi_countable
  have hxFam_pi : IsDistalPoint G xFam := isDistalPoint_pi hxFam_dist
  let S : SubMulAction G (NonOne → BernoulliShift G) :=
    { carrier := closure (MulAction.orbit G xFam)
      smul_mem' g y hy := by
        refine closure_mono ?_
          (image_closure_subset_closure_image (continuous_const_smul g) ⟨y, hy, rfl⟩)
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨g * m, mul_smul g m xFam⟩ }
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have _ : MetrizableSpace S := Topology.IsEmbedding.subtypeVal.metrizableSpace
  let x₀ : S := ⟨xFam, subset_closure (MulAction.mem_orbit_self xFam)⟩
  have hdenseS : Dense (MulAction.orbit G x₀) :=
    dense_iff_inter_open.mpr fun U hUo ⟨z, hzU⟩ ↦ by
      obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
      obtain ⟨_, hwW, g, rfl⟩ := mem_closure_iff.mp z.2 W hWo hzU; exact ⟨g • x₀, hwW, ⟨g, rfl⟩⟩
  have hx₀_dist : IsDistalPoint G x₀ := isDistalPoint_iff.mpr fun y _ hprox ↦ Subtype.ext
    (isDistalPoint_iff.mp hxFam_pi y.1 y.2
      (hprox.map_of_uniformContinuous uniformContinuous_subtype_val (fun _ _ ↦ rfl)))
  have heffS : IsEffectiveAction G S := isEffectiveAction_iff.mpr fun g hg ↦
    ⟨x₀, fun heq ↦ hxFam_ne ⟨g, hg⟩ (congrFun (congrArg Subtype.val heq) ⟨g, hg⟩)⟩
  exact pointDistalRadical_eq_bot_of_isEffectiveAction_of_isPointDistalAction heffS
    (isPointDistalAction_iff.mpr ⟨x₀, hdenseS, hx₀_dist⟩)

end Papers.arxiv_2607_26446
