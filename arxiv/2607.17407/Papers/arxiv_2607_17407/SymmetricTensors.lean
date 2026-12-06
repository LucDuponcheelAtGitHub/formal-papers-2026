module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.Defs

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth Contravariant Symmetric Tensor Fields, Covariant Derivatives, and Obstruction Tensors

Coordinate-free calculus of smooth contravariant `(k, 0)`-tensor fields on `Q` and `(Q, g)` for
`arXiv:2607.17407v2`: `ContravariantTensor`, tensoriality and coframe smoothness, symmetry and
symmetrization, contraction, homogeneous functions `T^{\mathrm{hom}}`, bundle maps `Ψ_T`, Lie and
Levi-Civita covariant derivatives, Killing tensors, and obstruction tensors `R_{T_0}`, `R_T`.

## Main declarations

- `Papers.arxiv_2607_17407.ContravariantTensor`, `Papers.arxiv_2607_17407.evalForms`,
  `Papers.arxiv_2607_17407.ContravariantTensor.ofMultilinearForms`,
  `Papers.arxiv_2607_17407.ContravariantTensor.contMDiffAt_apply`
- `Papers.arxiv_2607_17407.ofFunction`, `Papers.arxiv_2607_17407.ofVectorField`,
  `Papers.arxiv_2607_17407.ContravariantTensor.IsSymmetric`,
  `Papers.arxiv_2607_17407.symmetrize`, `Papers.arxiv_2607_17407.contractFirst`,
  `Papers.arxiv_2607_17407.hom`, `Papers.arxiv_2607_17407.dualMetricTensor`,
  `Papers.arxiv_2607_17407.bundleMapOfTensor`
- `Papers.arxiv_2607_17407.lieDerivTensor`, `Papers.arxiv_2607_17407.sharpOneForm`,
  `Papers.arxiv_2607_17407.flatVectorField`, `Papers.arxiv_2607_17407.covDerivOneForm`,
  `Papers.arxiv_2607_17407.covDerivTensor`, `Papers.arxiv_2607_17407.totalCovDerivTensor`,
  `Papers.arxiv_2607_17407.IsKillingTensor`, `Papers.arxiv_2607_17407.vectorObstruction`,
  `Papers.arxiv_2607_17407.foulingObstruction`

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): Section 2
  (lines 186–287) and Section 4 (lines 488–754).
-/

public section
noncomputable section
namespace Papers.arxiv_2607_17407

open Bundle Set Manifold TauCeti
open scoped ContDiff Manifold Topology

/-! ### Smooth contravariant `(k, 0)`-tensor fields -/

/-- Smooth contravariant `(k, 0)`-tensor field on a smooth manifold `Q`. -/
@[ext]
structure ContravariantTensor {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (Q : Type*) [TopologicalSpace Q]
    [ChartedSpace H Q] [IsManifold I ∞ Q] (k : ℕ) where
  /-- Pointwise continuous `k`-multilinear form on `T_q^*Q`. -/
  toFun : (q : Q) → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace I q →L[ℝ] ℝ) ℝ
  /-- Smoothness when evaluated on any `k`-tuple of smooth `1`-forms `α₁, …, α_k ∈ Ω¹(Q)`. -/
  contMDiff_eval : ∀ α : Fin k → SmoothForm I Q ℝ 1,
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun q : Q ↦ toFun q (fun i ↦ SmoothForm.degreeOneEquiv (α i) q))

section AlgebraAndBridges

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] {k : ℕ}

local notation "𝔛Q" => Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯
local notation "Ω¹Q" => SmoothForm I Q ℝ 1
local notation "𝒯" => ContravariantTensor I Q

/-- Coercion of a `ContravariantTensor` to its pointwise continuous multilinear form family. -/
instance instCoeFunContravariantTensor : CoeFun (𝒯 k)
    (fun _ ↦ (q : Q) → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ TangentSpace I q →L[ℝ] ℝ) ℝ) :=
  ⟨ContravariantTensor.toFun⟩
/-- Zero contravariant `(k, 0)`-tensor field. -/
instance instZeroContravariantTensor : Zero (𝒯 k) := ⟨⟨0, fun _ ↦ contMDiff_const⟩⟩
/-- Pointwise sum of two contravariant `(k, 0)`-tensor fields. -/
instance instAddContravariantTensor : Add (𝒯 k) :=
  ⟨fun S T ↦ ⟨fun q ↦ S q + T q, fun α ↦ (S.contMDiff_eval α).add (T.contMDiff_eval α)⟩⟩
/-- Pointwise negation of a contravariant `(k, 0)`-tensor field. -/
instance instNegContravariantTensor : Neg (𝒯 k) :=
  ⟨fun T ↦ ⟨fun q ↦ -T q, fun α ↦ (T.contMDiff_eval α).neg⟩⟩
/-- Pointwise difference of two contravariant `(k, 0)`-tensor fields. -/
instance instSubContravariantTensor : Sub (𝒯 k) :=
  ⟨fun S T ↦ ⟨fun q ↦ S q - T q, fun α ↦ (S.contMDiff_eval α).sub (T.contMDiff_eval α)⟩⟩
/-- Pointwise real scalar multiplication on contravariant `(k, 0)`-tensor fields. -/
instance instSMulRealContravariantTensor : SMul ℝ (𝒯 k) :=
  ⟨fun c T ↦ ⟨fun q ↦ c • T q, fun α ↦ (contMDiff_const (c := c)).mul (T.contMDiff_eval α)⟩⟩
/-- Pointwise `C^∞(Q)`-scalar multiplication on contravariant `(k, 0)`-tensor fields. -/
instance instSMulContMDiffMapContravariantTensor : SMul C^∞⟮I, Q; ℝ⟯ (𝒯 k) :=
  ⟨fun f T ↦ ⟨fun q ↦ f q • T q, fun α ↦ f.contMDiff.mul (T.contMDiff_eval α)⟩⟩

@[simp] theorem ContravariantTensor.zero_apply (q : Q) : (0 : 𝒯 k) q = 0 := by rfl
@[simp] theorem ContravariantTensor.add_apply (S T : 𝒯 k) (q : Q) : (S + T) q = S q + T q := by rfl
@[simp] theorem ContravariantTensor.neg_apply (T : 𝒯 k) (q : Q) : (-T) q = -T q := by rfl
@[simp] theorem ContravariantTensor.sub_apply (S T : 𝒯 k) (q : Q) : (S - T) q = S q - T q := by rfl
@[simp] theorem ContravariantTensor.smul_apply (c : ℝ) (T : 𝒯 k) (q : Q) :
    (c • T) q = c • T q := by rfl
@[simp] theorem ContravariantTensor.smul_contMDiffMap_apply (f : C^∞⟮I, Q; ℝ⟯) (T : 𝒯 k) (q : Q) :
    (f • T) q = f q • T q := by rfl

/-- Additive commutative group structure on `ContravariantTensor I Q k`. -/
instance instAddCommGroupContravariantTensor : AddCommGroup (𝒯 k) :=
  { add_assoc _ _ _ := ContravariantTensor.ext <| funext fun _ ↦ add_assoc _ _ _
    zero_add _ := ContravariantTensor.ext <| funext fun _ ↦ zero_add _
    add_zero _ := ContravariantTensor.ext <| funext fun _ ↦ add_zero _
    nsmul := nsmulRec, zsmul := zsmulRec
    sub_eq_add_neg _ _ := ContravariantTensor.ext <| funext fun _ ↦ sub_eq_add_neg _ _
    neg_add_cancel _ := ContravariantTensor.ext <| funext fun _ ↦ neg_add_cancel _
    add_comm _ _ := ContravariantTensor.ext <| funext fun _ ↦ add_comm _ _ }

/-- Real vector space structure on `ContravariantTensor I Q k`. -/
instance instModuleRealContravariantTensor : Module ℝ (𝒯 k) :=
  { one_smul _ := ContravariantTensor.ext <| funext fun _ ↦ one_smul ℝ _
    mul_smul _ _ _ := ContravariantTensor.ext <| funext fun _ ↦ mul_smul _ _ _
    smul_zero _ := ContravariantTensor.ext <| funext fun _ ↦ smul_zero _
    smul_add _ _ _ := ContravariantTensor.ext <| funext fun _ ↦ smul_add _ _ _
    add_smul _ _ _ := ContravariantTensor.ext <| funext fun _ ↦ add_smul _ _ _
    zero_smul _ := ContravariantTensor.ext <| funext fun _ ↦ zero_smul ℝ _ }

/-- `C^∞(Q)`-module structure on `ContravariantTensor I Q k`. -/
instance instModuleContMDiffMapContravariantTensor : Module C^∞⟮I, Q; ℝ⟯ (𝒯 k) :=
  { one_smul _ := ContravariantTensor.ext <| funext fun _ ↦ one_smul ℝ _
    mul_smul _ _ _ := ContravariantTensor.ext <| funext fun _ ↦ mul_smul _ _ _
    smul_zero _ := ContravariantTensor.ext <| funext fun _ ↦ smul_zero _
    smul_add _ _ _ := ContravariantTensor.ext <| funext fun _ ↦ smul_add _ _ _
    add_smul _ _ _ := ContravariantTensor.ext <| funext fun _ ↦ add_smul _ _ _
    zero_smul _ := ContravariantTensor.ext <| funext fun _ ↦ zero_smul ℝ _ }

@[simp] theorem ContravariantTensor.sum_apply {ι : Type*} (s : Finset ι) (F : ι → 𝒯 k) (q : Q) :
    (∑ i ∈ s, F i) q = ∑ i ∈ s, F i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

/-- Smooth function `q ↦ T_q(α₁|_q, …, α_k|_q)` obtained by evaluating `T` on smooth `1`-forms. -/
def evalForms (T : 𝒯 k) (α : Fin k → Ω¹Q) : C^∞⟮I, Q; ℝ⟯ :=
  ⟨fun q ↦ T q (fun i ↦ SmoothForm.degreeOneEquiv (α i) q), T.contMDiff_eval α⟩

@[simp] theorem evalForms_apply (T : 𝒯 k) (α : Fin k → Ω¹Q) (q : Q) :
    evalForms T α q = T q (fun i ↦ SmoothForm.degreeOneEquiv (α i) q) := by rfl
@[simp] theorem evalForms_zero (α : Fin k → Ω¹Q) : evalForms (0 : 𝒯 k) α = 0 := by ext q; simp
@[simp] theorem evalForms_add (S T : 𝒯 k) (α : Fin k → Ω¹Q) :
    evalForms (S + T) α = evalForms S α + evalForms T α := by ext q; simp
@[simp] theorem evalForms_neg (T : 𝒯 k) (α : Fin k → Ω¹Q) :
    evalForms (-T) α = -evalForms T α := by ext q; simp
@[simp] theorem evalForms_sub (S T : 𝒯 k) (α : Fin k → Ω¹Q) :
    evalForms (S - T) α = evalForms S α - evalForms T α := by ext q; simp
@[simp] theorem evalForms_smul (c : ℝ) (T : 𝒯 k) (α : Fin k → Ω¹Q) :
    evalForms (c • T) α = c • evalForms T α := by ext q; simp
@[simp] theorem evalForms_smul_contMDiffMap (f : C^∞⟮I, Q; ℝ⟯) (T : 𝒯 k) (α : Fin k → Ω¹Q) :
    evalForms (f • T) α = f * evalForms T α := by ext q; simp
@[simp] theorem evalForms_sum {ι : Type*} (s : Finset ι) (F : ι → 𝒯 k) (α : Fin k → Ω¹Q) :
    evalForms (∑ i ∈ s, F i) α = ∑ i ∈ s, evalForms (F i) α := by ext q; simp

private theorem degreeOneEquiv_update (α : Fin k → Ω¹Q) (i : Fin k) (γ : Ω¹Q) (q : Q) :
    (fun j ↦ SmoothForm.degreeOneEquiv (Function.update α i γ j) q) =
      Function.update (fun j ↦ SmoothForm.degreeOneEquiv (α j) q) i
        (SmoothForm.degreeOneEquiv γ q) := by ext j; by_cases hj : j = i <;> simp [hj]

/-- Slotwise additivity of `evalForms`. -/
theorem evalForms_update_add (T : 𝒯 k) (α : Fin k → Ω¹Q) (i : Fin k) (β₁ β₂ : Ω¹Q) :
    evalForms T (Function.update α i (β₁ + β₂)) =
      evalForms T (Function.update α i β₁) + evalForms T (Function.update α i β₂) := by
  ext q; simp [degreeOneEquiv_update]

/-- Slotwise `C^∞(Q)`-linearity of `evalForms`. -/
theorem evalForms_update_smul_contMDiffMap (T : 𝒯 k) (α : Fin k → Ω¹Q) (i : Fin k)
    (f : C^∞⟮I, Q; ℝ⟯) (β : Ω¹Q) :
    evalForms T (Function.update α i (f • β)) = f * evalForms T (Function.update α i β) := by
  ext q; simp [degreeOneEquiv_update]

/-- Linear equivalence identifying smooth functions `C^∞(Q)` with `(0, 0)`-tensor fields. -/
def ofFunction : C^∞⟮I, Q; ℝ⟯ ≃ₗ[ℝ] 𝒯 0 where
  toFun f := ⟨fun q ↦ ContinuousMultilinearMap.uncurry0 ℝ (TangentSpace I q →L[ℝ] ℝ) (f q),
    fun _ ↦ f.contMDiff⟩
  invFun T := evalForms T 0
  left_inv _ := by ext q; rfl
  right_inv _ := ContravariantTensor.ext <| funext fun _ ↦ by simp
  map_add' _ _ := ContravariantTensor.ext <| funext fun _ ↦ ContinuousMultilinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := ContravariantTensor.ext <| funext fun _ ↦
    ContinuousMultilinearMap.ext fun _ ↦ rfl

@[simp] theorem ofFunction_apply (f : C^∞⟮I, Q; ℝ⟯) (q : Q) (ξ : Fin 0 → TangentSpace I q →L[ℝ] ℝ) :
    ofFunction f q ξ = f q := by rfl

/-- Linear embedding sending a smooth vector field `Y ∈ 𝔛(Q)` to the `(1, 0)`-tensor `α ↦ α₀(Y)`. -/
def ofVectorField : 𝔛Q →ₗ[ℝ] 𝒯 1 where
  toFun Y := ⟨fun q ↦
    { toMultilinearMap :=
        { toFun := fun ξ ↦ ξ 0 (Y q)
          map_update_add' := fun {inst} ξ i x y ↦ by
            cases Subsingleton.elim inst (instDecidableEqFin 1); fin_cases i; simp
          map_update_smul' := fun {inst} ξ i c x ↦ by
            cases Subsingleton.elim inst (instDecidableEqFin 1); fin_cases i; simp }
      cont := (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (Y q)).continuous.comp
        (continuous_apply 0) },
    fun α ↦ ((α 0).evalVectorField Y).contMDiff.congr fun q ↦
      (SmoothForm.evalVectorField_apply (α 0) Y q).symm⟩
  map_add' Y₁ Y₂ := ContravariantTensor.ext <| funext fun q ↦ ContinuousMultilinearMap.ext
    fun ξ ↦ map_add (ξ 0) (Y₁ q) (Y₂ q)
  map_smul' c Y := ContravariantTensor.ext <| funext fun q ↦ ContinuousMultilinearMap.ext
    fun ξ ↦ map_smul (ξ 0) c (Y q)

@[simp] theorem ofVectorField_apply (Y : 𝔛Q) (q : Q) (ξ : Fin 1 → TangentSpace I q →L[ℝ] ℝ) :
    ofVectorField Y q ξ = ξ 0 (Y q) := by rfl
@[simp] theorem evalForms_ofVectorField (Y : 𝔛Q) (α : Fin 1 → Ω¹Q) :
    evalForms (ofVectorField Y) α = SmoothForm.evalVectorField (α 0) Y := by ext q; simp

end AlgebraAndBridges

/-! ### Tensoriality constructor and local coframe smoothness -/

section TensorialityAndSmoothness

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]

private theorem contMDiff_cutoff_mul {u : Set Q} (hu : IsOpen u) {ρ a : Q → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ u) (ha : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ a u) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ρ y * a y) := fun x ↦ by
  by_cases hx : x ∈ u
  · exact hρ.contMDiffAt.mul ((ha x hx).contMDiffAt (hu.mem_nhds hx))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ hx (hsupp hm))] with y hy
    simp [hy]

variable [FiniteDimensional ℝ E] [T2Space Q] [IsManifold I ∞ Q] {k : ℕ}

local notation "Ω¹Q" => SmoothForm I Q ℝ 1
local notation "𝒯" => ContravariantTensor I Q

private def liftCovector (q : Q) (ξ : TangentSpace I q →L[ℝ] ℝ) : Ω¹Q :=
  SmoothForm.degreeOneEquiv.symm (Classical.choose
    (ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
      (V := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) ∞ q ξ))

private theorem degreeOneEquiv_liftCovector (q : Q) (ξ : TangentSpace I q →L[ℝ] ℝ) :
    SmoothForm.degreeOneEquiv (liftCovector q ξ) q = ξ := by
  rw [liftCovector, SmoothForm.degreeOneEquiv.apply_symm_apply,
    ← ContMDiffSection.evalLinearMap_apply (I := I) (F := E →L[ℝ] ℝ) (n := ∞)
      (V := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) q]
  exact Classical.choose_spec (ContMDiffSection.evalLinearMap_surjective (I := I)
    (F := E →L[ℝ] ℝ) (V := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) ∞ q ξ)

/-- Two contravariant `(k, 0)`-tensor fields agree iff they agree on all smooth `1`-forms. -/
theorem ContravariantTensor.ext_evalForms {S T : 𝒯 k} :
    S = T ↔ ∀ α : Fin k → Ω¹Q, evalForms S α = evalForms T α := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ContravariantTensor.ext <| funext fun q ↦ ?_⟩; ext ξ
  simpa only [evalForms_apply, degreeOneEquiv_liftCovector] using
    congrArg (· q) (h fun i ↦ liftCovector q (ξ i))

private theorem multilinear_eq_zero_of_eq_zero (Φ : (Fin k → Ω¹Q) → C^∞⟮I, Q; ℝ⟯)
    (h_add : ∀ α i β₁ β₂, Φ (Function.update α i (β₁ + β₂)) =
      Φ (Function.update α i β₁) + Φ (Function.update α i β₂))
    (h_smul : ∀ α i (f : C^∞⟮I, Q; ℝ⟯) β,
      Φ (Function.update α i (f • β)) = f * Φ (Function.update α i β))
    (α : Fin k → Ω¹Q) (i : Fin k) {δ : Ω¹Q} {q₀ : Q} (hδ : SmoothForm.degreeOneEquiv δ q₀ = 0) :
    Φ (Function.update α i δ) q₀ = 0 := by
  let F := E →L[ℝ] ℝ; let V : Q → Type _ := fun y ↦ TangentSpace I y →L[ℝ] ℝ
  set e := trivializationAt F V q₀
  have hnhds : e.baseSet ∈ 𝓝 q₀ := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V q₀)
  obtain ⟨ρ, hρsupp, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hnhds).mem_iff.mp hnhds
  let ρMap : C^∞⟮I, Q; ℝ⟯ := ⟨ρ, ρ.contMDiff⟩
  let B := Module.finBasis ℝ F; let s := SmoothForm.degreeOneEquiv δ
  let θ : Fin (Module.finrank ℝ F) → Ω¹Q := fun j ↦ SmoothForm.degreeOneEquiv.symm
    ⟨(ρ : Q → ℝ) • e.localFrame B j, ρ.contMDiff.contMDiffOn.smul_section_of_tsupport
      e.open_baseSet hρsupp (e.contMDiffOn_localFrame_baseSet _ B j)⟩
  let c : Fin (Module.finrank ℝ F) → C^∞⟮I, Q; ℝ⟯ := fun j ↦
    ⟨fun y ↦ ρ y * e.localFrameCoeff I B j y (s y), contMDiff_cutoff_mul e.open_baseSet
      ρ.contMDiff hρsupp (contMDiffOn_baseSet_localFrameCoeff B s.contMDiff.contMDiffOn j)⟩
  have hexpand : (ρMap * ρMap) • δ = ∑ j, c j • θ j := by
    apply SmoothForm.degreeOneEquiv.injective; ext y v
    have hsum_deg : ∀ S : Finset (Fin (Module.finrank ℝ F)),
        SmoothForm.degreeOneEquiv (∑ j ∈ S, c j • θ j) y v =
          ∑ j ∈ S, c j y * (ρ y * e.localFrame B j y v) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih =>
          rw [Finset.sum_insert hj, map_add, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
            ContMDiffSection.coe_add, Pi.add_apply, add_apply, ContMDiffSection.smul_apply,
            smul_apply, ih, Finset.sum_insert hj]
          simp [θ, smul_eq_mul]
    rw [hsum_deg, SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply]
    change ρ y * ρ y * s y v =
      ∑ j, (ρ y * e.localFrameCoeff I B j y (s y)) * (ρ y * e.localFrame B j y v)
    by_cases hy : y ∈ e.baseSet
    · let ev := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) v
      have hsum := congrArg ev (e.eq_sum_localFrameCoeff_smul (I := I) (b := B) (s := s) hy)
      simp only [ev, map_sum, map_smul, ContinuousLinearMap.applyₗ_apply_apply,
        smul_eq_mul] at hsum
      rw [hsum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [image_eq_zero_of_notMem_tsupport (f := (ρ : Q → ℝ)) (fun hm ↦ hy (hρsupp hm))]
  have hsum_Φ : ∀ S : Finset (Fin (Module.finrank ℝ F)),
      Φ (Function.update α i (∑ j ∈ S, c j • θ j)) =
        ∑ j ∈ S, c j * Φ (Function.update α i (θ j)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simpa using h_smul α i 0 0
    | insert j S hj ih => rw [Finset.sum_insert hj, h_add, h_smul, ih, Finset.sum_insert hj]
  have hlhs : Φ (Function.update α i ((ρMap * ρMap) • δ)) q₀ = Φ (Function.update α i δ) q₀ := by
    rw [h_smul]; change (ρ q₀ * ρ q₀) * Φ (Function.update α i δ) q₀ = _; simp
  rw [← hlhs, hexpand, hsum_Φ]
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcj : c j q₀ = 0 := by
    change ρ q₀ * e.localFrameCoeff I B j q₀ (s q₀) = 0; rw [show s q₀ = 0 from hδ, map_zero]; ring
  rw [hcj, zero_mul]

private theorem multilinear_congr_pointwise (Φ : (Fin k → Ω¹Q) → C^∞⟮I, Q; ℝ⟯)
    (h_add : ∀ α i β₁ β₂, Φ (Function.update α i (β₁ + β₂)) =
      Φ (Function.update α i β₁) + Φ (Function.update α i β₂))
    (h_smul : ∀ α i (f : C^∞⟮I, Q; ℝ⟯) β,
      Φ (Function.update α i (f • β)) = f * Φ (Function.update α i β))
    {α₁ α₂ : Fin k → Ω¹Q} {q : Q}
    (h : ∀ i : Fin k, SmoothForm.degreeOneEquiv (α₁ i) q = SmoothForm.degreeOneEquiv (α₂ i) q) :
    Φ α₁ q = Φ α₂ q := by
  have hslot : ∀ α i (β₁ β₂ : Ω¹Q), SmoothForm.degreeOneEquiv β₁ q =
      SmoothForm.degreeOneEquiv β₂ q → Φ (Function.update α i β₁) q =
        Φ (Function.update α i β₂) q := fun α i β₁ β₂ hβ ↦ by
    have hsub := sub_add_cancel β₁ β₂ ▸ h_add α i (β₁ - β₂) β₂
    have hz := multilinear_eq_zero_of_eq_zero Φ h_add h_smul α i (δ := β₁ - β₂) (q₀ := q)
      (by simp [hβ])
    simpa [hz] using congrArg (· q) hsub
  suffices ∀ (S : Finset (Fin k)) (γ : Fin k → Ω¹Q), (∀ i ∉ S, γ i = α₂ i) →
      (∀ i ∈ S, SmoothForm.degreeOneEquiv (γ i) q = SmoothForm.degreeOneEquiv (α₂ i) q) →
        Φ γ q = Φ α₂ q from
    this Finset.univ α₁ (fun i hi ↦ absurd (Finset.mem_univ i) hi) fun i _ ↦ h i
  intro S; induction S using Finset.induction_on with
  | empty => exact fun γ hout _ ↦ congrArg (Φ · q) (funext fun i ↦ hout i (Finset.notMem_empty i))
  | insert i S hi ih =>
      intro γ hout hin
      rw [show Φ γ q = Φ (Function.update γ i (α₂ i)) q by
        simpa only [Function.update_eq_self] using
          hslot γ i (γ i) (α₂ i) (hin i (Finset.mem_insert_self i S))]
      refine ih (Function.update γ i (α₂ i)) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · by_cases hji : j = i
        · simp [hji]
        · rw [Function.update_of_ne hji]; exact hout j (by simp [hji, hj])
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hin j (Finset.mem_insert_of_mem hj)

/-- Multilinear tensoriality constructor from a `C^∞(Q)`-multilinear map `Φ : Ω¹(Q)^k → C^∞(Q)`. -/
def ContravariantTensor.ofMultilinearForms (Φ : (Fin k → Ω¹Q) → C^∞⟮I, Q; ℝ⟯)
    (h_add : ∀ α i β₁ β₂, Φ (Function.update α i (β₁ + β₂)) =
      Φ (Function.update α i β₁) + Φ (Function.update α i β₂))
    (h_smul : ∀ α i (f : C^∞⟮I, Q; ℝ⟯) β,
      Φ (Function.update α i (f • β)) = f * Φ (Function.update α i β)) : 𝒯 k where
  toFun q :=
    have hcongr (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ) (i : Fin k)
        (z : TangentSpace I q →L[ℝ] ℝ) (β : Ω¹Q) (hz : SmoothForm.degreeOneEquiv β q = z) :
        Φ (fun j ↦ liftCovector q (Function.update ξ i z j)) q =
          Φ (Function.update (fun j ↦ liftCovector q (ξ j)) i β) q :=
      multilinear_congr_pointwise Φ h_add h_smul fun j ↦ by
        by_cases hj : j = i <;> simp [hj, hz, degreeOneEquiv_liftCovector]
    let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ TangentSpace I q →L[ℝ] ℝ) ℝ :=
      { toFun := fun ξ ↦ Φ (fun i ↦ liftCovector q (ξ i)) q
        map_update_add' := fun {inst} ξ i x y ↦ by
          cases Subsingleton.elim inst (instDecidableEqFin k)
          rw [hcongr ξ i (x + y) (liftCovector q x + liftCovector q y)
              (by simp [degreeOneEquiv_liftCovector]),
            hcongr ξ i x (liftCovector q x) (degreeOneEquiv_liftCovector q x),
            hcongr ξ i y (liftCovector q y) (degreeOneEquiv_liftCovector q y)]
          exact congrArg (· q) (h_add _ i _ _)
        map_update_smul' := fun {inst} ξ i c x ↦ by
          cases Subsingleton.elim inst (instDecidableEqFin k)
          let cMap : C^∞⟮I, Q; ℝ⟯ := ⟨fun _ ↦ c, contMDiff_const⟩
          rw [hcongr ξ i (c • x) (cMap • liftCovector q x) (by
              rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
                degreeOneEquiv_liftCovector]; rfl),
            hcongr ξ i x (liftCovector q x) (degreeOneEquiv_liftCovector q x)]
          exact congrArg (· q) (h_smul _ i cMap _) }
    { toMultilinearMap := M, cont := MultilinearMap.continuous_of_finiteDimensional M }
  contMDiff_eval α := (Φ α).contMDiff.congr fun q ↦ multilinear_congr_pointwise Φ h_add h_smul
    fun i ↦ degreeOneEquiv_liftCovector q (SmoothForm.degreeOneEquiv (α i) q)

@[simp] theorem evalForms_ofMultilinearForms (Φ : (Fin k → Ω¹Q) → C^∞⟮I, Q; ℝ⟯)
    (h_add : ∀ α i β₁ β₂, Φ (Function.update α i (β₁ + β₂)) =
      Φ (Function.update α i β₁) + Φ (Function.update α i β₂))
    (h_smul : ∀ α i (f : C^∞⟮I, Q; ℝ⟯) β,
      Φ (Function.update α i (f • β)) = f * Φ (Function.update α i β)) (α : Fin k → Ω¹Q) :
    evalForms (ContravariantTensor.ofMultilinearForms Φ h_add h_smul) α = Φ α := by
  ext q; exact multilinear_congr_pointwise Φ h_add h_smul fun i ↦
    degreeOneEquiv_liftCovector q (SmoothForm.degreeOneEquiv (α i) q)

/-- Smoothness of `T` along any smooth base map `b : X → Q` and smooth covector families `η_i`. -/
theorem ContravariantTensor.contMDiffAt_apply {EX HX X : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    [TopologicalSpace X] [ChartedSpace HX X] (T : 𝒯 k) {b : X → Q}
    {η : Fin k → (z : X) → TangentSpace I (b z) →L[ℝ] ℝ} {z₀ : X} (hb : ContMDiffAt IX I ∞ b z₀)
    (hη : ∀ i : Fin k, ContMDiffAt IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) (b z) (η i z)) z₀) :
    ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun z ↦ T (b z) (fun i ↦ η i z)) z₀ := by
  let F := E →L[ℝ] ℝ; let V : Q → Type _ := fun y ↦ TangentSpace I y →L[ℝ] ℝ
  set e := trivializationAt F V (b z₀)
  have hbz₀ : b z₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V (b z₀)
  let B := Module.finBasis ℝ F
  obtain ⟨frameSec, hSmooth, hEq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) B hbz₀
  let θ : Fin (Module.finrank ℝ F) → Ω¹Q := fun j ↦
    SmoothForm.degreeOneEquiv.symm ⟨frameSec j, hSmooth j⟩
  let a : Fin k → Fin (Module.finrank ℝ F) → X → ℝ := fun i j z ↦ B.coord j (e ⟨b z, η i z⟩).2
  have ha : ∀ i j, ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (a i j) z₀ := fun i j ↦
    ((B.coord j).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt).comp z₀
      (Bundle.contMDiffAt_totalSpace_iff.mp (hη i)).2
  have hterm : ∀ r : Fin k → Fin (Module.finrank ℝ F), ContMDiffAt IX 𝓘(ℝ, ℝ) ∞
      (fun z ↦ (∏ i : Fin k, a i (r i) z) * evalForms T (fun i ↦ θ (r i)) (b z)) z₀ := fun r ↦ by
    have hprod : ∀ S : Finset (Fin k),
        ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun z ↦ ∏ i ∈ S, a i (r i) z) z₀ := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simpa using contMDiffAt_const (c := (1 : ℝ))
      | insert i S hi ih =>
          have hfn : (fun z ↦ ∏ j ∈ insert i S, a j (r j) z) =
              fun z ↦ a i (r i) z * ∏ j ∈ S, a j (r j) z := funext fun _ ↦ Finset.prod_insert hi
          exact hfn ▸ (ha i (r i)).mul ih
    exact (hprod Finset.univ).mul (((evalForms T fun i ↦ θ (r i)).contMDiff (b z₀)).comp z₀ hb)
  have hsum : ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun z ↦ ∑ r : Fin k → Fin (Module.finrank ℝ F),
      (∏ i : Fin k, a i (r i) z) * evalForms T (fun i ↦ θ (r i)) (b z)) z₀ := by
    have hfin : ∀ R : Finset (Fin k → Fin (Module.finrank ℝ F)), ContMDiffAt IX 𝓘(ℝ, ℝ) ∞
        (fun z ↦ ∑ r ∈ R, (∏ i : Fin k, a i (r i) z) * evalForms T (fun i ↦ θ (r i)) (b z)) z₀ :=
      fun R ↦ by
        classical
        induction R using Finset.induction_on with
        | empty => simpa using contMDiffAt_const (c := (0 : ℝ))
        | insert r R hr ih =>
            have hfn : (fun z ↦ ∑ s ∈ insert r R,
                  (∏ i : Fin k, a i (s i) z) * evalForms T (fun i ↦ θ (s i)) (b z)) =
                fun z ↦ (∏ i : Fin k, a i (r i) z) * evalForms T (fun i ↦ θ (r i)) (b z) +
                  ∑ s ∈ R, (∏ i : Fin k, a i (s i) z) * evalForms T (fun i ↦ θ (s i)) (b z) :=
              funext fun _ ↦ Finset.sum_insert hr
            exact hfn ▸ (hterm r).add ih
    exact hfin Finset.univ
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hb.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbz₀),
    Filter.eventually_all.mpr fun j ↦ hb.continuousAt.eventually (hEq j)] with z hzb hzθ
  have hη_eq : (fun i ↦ η i z) = fun i ↦ ∑ j, a i j z • SmoothForm.degreeOneEquiv (θ j) (b z) := by
    classical
    ext i v
    let sLoc : (y : Q) → V y := fun y ↦ if hy : y = b z then hy ▸ η i z else 0
    let ev := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) v
    have hexp := congrArg ev (e.eq_sum_localFrameCoeff_smul (I := I) (b := B) (s := sLoc) hzb)
    simp only [sLoc, dite_true, ev, map_sum, map_smul,
      ContinuousLinearMap.applyₗ_apply_apply] at hexp
    have hcoeff : ∀ j, e.localFrameCoeff I B j (b z) (η i z) = a i j z := fun j ↦ by
      simpa only [sLoc, dite_true, a, Module.Basis.coord_apply] using
        e.localFrameCoeff_eq_coeff (I := I) (b := B) (s := sLoc) hzb (i := j)
    have hsum_θ : (∑ j, a i j z • SmoothForm.degreeOneEquiv (θ j) (b z)) v =
        ∑ j, a i j z • frameSec j (b z) v := by simp [θ]
    rw [hsum_θ, hexp]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j, hzθ j]
  rw [hη_eq, ContinuousMultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [(T (b z)).map_smul_univ]; rfl

end TensorialityAndSmoothness

/-! ### Symmetry, symmetrization, contraction, homogeneous functions, and bundle maps -/

section SymmetryAndHomogeneous

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] {k : ℕ}

local notation "𝔛Q" => Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯
local notation "Ω¹Q" => SmoothForm I Q ℝ 1
local notation "𝒯" => ContravariantTensor I Q

/-- Permutation action `(T.domDomCongr σ)_q(ξ₁, …, ξ_k) = T_q(ξ_{σ(1)}, …, ξ_{σ(k)})`. -/
def ContravariantTensor.domDomCongr (σ : Equiv.Perm (Fin k)) (T : 𝒯 k) : 𝒯 k :=
  ⟨fun q ↦ (T q).domDomCongr σ, fun α ↦ T.contMDiff_eval (α ∘ σ)⟩

@[simp] theorem ContravariantTensor.domDomCongr_apply (σ : Equiv.Perm (Fin k)) (T : 𝒯 k) (q : Q)
    (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ) : T.domDomCongr σ q ξ = T q (ξ ∘ σ) := by rfl
@[simp] theorem evalForms_domDomCongr (σ : Equiv.Perm (Fin k)) (T : 𝒯 k) (α : Fin k → Ω¹Q) :
    evalForms (T.domDomCongr σ) α = evalForms T (α ∘ σ) := by rfl

/-- A `(k, 0)`-tensor field is symmetric if it is invariant under permuting its `k` covectors. -/
def ContravariantTensor.IsSymmetric (T : 𝒯 k) : Prop :=
  ∀ (q : Q) (σ : Equiv.Perm (Fin k)) (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ), T q (ξ ∘ σ) = T q ξ

@[simp] theorem ContravariantTensor.isSymmetric_iff (T : 𝒯 k) : T.IsSymmetric ↔
    ∀ (q : Q) (σ : Equiv.Perm (Fin k)) (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ),
      T q (ξ ∘ σ) = T q ξ := by rfl

/-- The zero `(k, 0)`-tensor field is symmetric. -/
theorem ContravariantTensor.isSymmetric_zero : (0 : 𝒯 k).IsSymmetric := by intro _ _ _; simp
/-- Symmetry is closed under addition. -/
theorem ContravariantTensor.IsSymmetric.add {S T : 𝒯 k} (hS : S.IsSymmetric) (hT : T.IsSymmetric) :
    (S + T).IsSymmetric := by intro q σ ξ; simp [hS q σ ξ, hT q σ ξ]
/-- Symmetry is closed under negation. -/
theorem ContravariantTensor.IsSymmetric.neg {T : 𝒯 k} (hT : T.IsSymmetric) : (-T).IsSymmetric := by
  intro q σ ξ; simp [hT q σ ξ]
/-- Symmetry is closed under subtraction. -/
theorem ContravariantTensor.IsSymmetric.sub {S T : 𝒯 k} (hS : S.IsSymmetric) (hT : T.IsSymmetric) :
    (S - T).IsSymmetric := by intro q σ ξ; simp [hS q σ ξ, hT q σ ξ]
/-- Symmetry is closed under real scalar multiplication. -/
theorem ContravariantTensor.IsSymmetric.smul {T : 𝒯 k} (hT : T.IsSymmetric) (c : ℝ) :
    (c • T).IsSymmetric := by intro q σ ξ; simp [hT q σ ξ]
/-- Every `(k, 0)`-tensor field of degree `k ≤ 1` is automatically symmetric. -/
theorem ContravariantTensor.isSymmetric_of_le_one (hk : k ≤ 1) (T : 𝒯 k) : T.IsSymmetric := by
  intro q σ ξ
  have : Subsingleton (Fin k) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  exact congrArg (T q) (funext fun i ↦ congrArg ξ (Subsingleton.elim (σ i) i))

/-- Symmetrization `\mathrm{Sym}(T) = (1 / k!) ∑_{σ ∈ S_k} σ · T` of a `(k, 0)`-tensor field. -/
def symmetrize (T : 𝒯 k) : 𝒯 k := ((k.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin k), T.domDomCongr σ

theorem symmetrize_apply (T : 𝒯 k) (q : Q) (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ) :
    symmetrize T q ξ = ((k.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin k), T q (ξ ∘ σ) := by
  simp [symmetrize]

/-- The symmetrization of any `(k, 0)`-tensor field is symmetric. -/
theorem isSymmetric_symmetrize (T : 𝒯 k) : (symmetrize T).IsSymmetric := by
  intro q τ ξ; simp only [symmetrize_apply]; congr 1
  simpa only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_assoc] using
    Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin k) ↦ T q (ξ ∘ σ))

/-- Symmetrizing an already symmetric `(k, 0)`-tensor field leaves it unchanged. -/
theorem symmetrize_eq_self_of_isSymmetric {T : 𝒯 k} (hT : T.IsSymmetric) : symmetrize T = T := by
  ext q ξ
  have hcard : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) = k.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp_rw [symmetrize_apply, fun σ ↦ hT q σ ξ]; simp [hcard, inv_mul_cancel_left₀ hne]

@[simp] theorem symmetrize_apply_const (T : 𝒯 k) (q : Q) (ξ : TangentSpace I q →L[ℝ] ℝ) :
    symmetrize T q (fun _ ↦ ξ) = T q (fun _ ↦ ξ) := by
  have hcard : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) = k.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp [symmetrize_apply, Function.comp_def, hcard, inv_mul_cancel_left₀ hne]

/-- Contraction `i_θ T` of a `(k + 1, 0)`-tensor field in slot `0` with a smooth `1`-form `θ`. -/
def contractFirst (θ : Ω¹Q) (T : 𝒯 (k + 1)) : 𝒯 k where
  toFun q :=
    { toMultilinearMap := (T q).toMultilinearMap.curryLeft (SmoothForm.degreeOneEquiv θ q)
      cont := (T q).cont.comp (continuous_pi <| Fin.cases continuous_const fun i ↦
        continuous_apply i) }
  contMDiff_eval α := (T.contMDiff_eval (Fin.cons θ α)).congr fun q ↦
    congrArg (T q) (funext <| Fin.cases rfl fun _ ↦ rfl)

@[simp] theorem contractFirst_apply (θ : Ω¹Q) (T : 𝒯 (k + 1)) (q : Q)
    (ξ : Fin k → TangentSpace I q →L[ℝ] ℝ) :
    contractFirst θ T q ξ = T q (Fin.cons (SmoothForm.degreeOneEquiv θ q) ξ) := by rfl
@[simp] theorem evalForms_contractFirst (θ : Ω¹Q) (T : 𝒯 (k + 1)) (α : Fin k → Ω¹Q) :
    evalForms (contractFirst θ T) α = evalForms T (Fin.cons θ α) := by
  ext q; exact congrArg (T q) (funext <| Fin.cases rfl fun _ ↦ rfl)
@[simp] theorem contractFirst_add_left (θ₁ θ₂ : Ω¹Q) (T : 𝒯 (k + 1)) :
    contractFirst (θ₁ + θ₂) T = contractFirst θ₁ T + contractFirst θ₂ T := by
  ext q ξ; simp [ContinuousMultilinearMap.cons_add]
@[simp] theorem contractFirst_smul_left (c : ℝ) (θ : Ω¹Q) (T : 𝒯 (k + 1)) :
    contractFirst (c • θ) T = c • contractFirst θ T := by
  ext q ξ; simp [ContinuousMultilinearMap.cons_smul]
@[simp] theorem contractFirst_smul_contMDiffMap_left (f : C^∞⟮I, Q; ℝ⟯) (θ : Ω¹Q) (T : 𝒯 (k + 1)) :
    contractFirst (f • θ) T = f • contractFirst θ T := by
  ext q ξ; simp [ContinuousMultilinearMap.cons_smul]
@[simp] theorem contractFirst_add_right (θ : Ω¹Q) (S T : 𝒯 (k + 1)) :
    contractFirst θ (S + T) = contractFirst θ S + contractFirst θ T := by ext q ξ; simp
@[simp] theorem contractFirst_smul_right (θ : Ω¹Q) (c : ℝ) (T : 𝒯 (k + 1)) :
    contractFirst θ (c • T) = c • contractFirst θ T := by ext q ξ; simp

/-- Contracting a symmetric `(k + 1, 0)`-tensor field in slot `0` yields a symmetric tensor. -/
theorem ContravariantTensor.IsSymmetric.contractFirst {T : 𝒯 (k + 1)} (hT : T.IsSymmetric)
    (θ : Ω¹Q) : (_root_.Papers.arxiv_2607_17407.contractFirst θ T).IsSymmetric := by
  intro q σ ξ
  let σ' : Equiv.Perm (Fin (k + 1)) :=
    { toFun := Fin.cases 0 fun i ↦ (σ i).succ, invFun := Fin.cases 0 fun i ↦ (σ.symm i).succ
      left_inv := fun j ↦ by cases j using Fin.cases <;> simp
      right_inv := fun j ↦ by cases j using Fin.cases <;> simp }
  have hcons : Fin.cons (SmoothForm.degreeOneEquiv θ q) (ξ ∘ σ) =
      Fin.cons (SmoothForm.degreeOneEquiv θ q) ξ ∘ σ' := by ext j; cases j using Fin.cases <;> rfl
  simp only [contractFirst_apply, hcons, hT q σ']

section MusicalIsomorphisms

variable (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))

/-- Musical isomorphism `♭ : 𝔛(Q) → Ω¹(Q)` induced by a semi-Riemannian metric `g`. -/
def flatVectorField (Y : 𝔛Q) : Ω¹Q :=
  SmoothForm.degreeOneEquiv.symm
    ⟨fun q ↦ g q (Y q), fun q ↦ (g.contMDiff q).clm_bundle_apply (Y.contMDiff q)⟩

@[simp] theorem degreeOneEquiv_flatVectorField (Y : 𝔛Q) (q : Q) :
    SmoothForm.degreeOneEquiv (flatVectorField g Y) q = g q (Y q) := by
  rw [flatVectorField, SmoothForm.degreeOneEquiv.apply_symm_apply]; rfl
theorem evalVectorField_flatVectorField (Y Z : 𝔛Q) (q : Q) :
    SmoothForm.evalVectorField (flatVectorField g Y) Z q = g q (Y q) (Z q) := by simp
@[simp] theorem flatVectorField_add (X Y : 𝔛Q) :
    flatVectorField g (X + Y) = flatVectorField g X + flatVectorField g Y := by
  apply SmoothForm.degreeOneEquiv.injective; ext q v; simp
@[simp] theorem flatVectorField_smul_contMDiffMap (f : C^∞⟮I, Q; ℝ⟯) (Y : 𝔛Q) :
    flatVectorField g (f • Y) = f • flatVectorField g Y := by
  apply SmoothForm.degreeOneEquiv.injective; ext q v; simp

variable [FiniteDimensional ℝ E]

/-- Musical isomorphism `♯ : Ω¹(Q) → 𝔛(Q)` induced by a semi-Riemannian metric `g`. -/
def sharpOneForm (α : Ω¹Q) : 𝔛Q :=
  ⟨fun q ↦ (g q).inverse (SmoothForm.degreeOneEquiv α q), fun q ↦
    (g.contMDiff_inverse q).clm_bundle_apply ((SmoothForm.degreeOneEquiv α).contMDiff q)⟩

@[simp] theorem sharpOneForm_apply (α : Ω¹Q) (q : Q) :
    sharpOneForm g α q = (g q).inverse (SmoothForm.degreeOneEquiv α q) := by rfl
@[simp] theorem sharpOneForm_flatVectorField (Y : 𝔛Q) :
    sharpOneForm g (flatVectorField g Y) = Y := by
  ext q; simp [(g.isInvertible q).inverse_apply_self]
@[simp] theorem flatVectorField_sharpOneForm (α : Ω¹Q) :
    flatVectorField g (sharpOneForm g α) = α := by
  apply SmoothForm.degreeOneEquiv.injective; ext q v; simp
theorem evalVectorField_sharpOneForm (α β : Ω¹Q) (q : Q) :
    SmoothForm.evalVectorField β (sharpOneForm g α) q =
      dualMetric g q (SmoothForm.degreeOneEquiv α q) (SmoothForm.degreeOneEquiv β q) := by
  rw [SmoothForm.evalVectorField_apply, sharpOneForm_apply, dualMetric_def]
@[simp] theorem sharpOneForm_add (α β : Ω¹Q) :
    sharpOneForm g (α + β) = sharpOneForm g α + sharpOneForm g β := by ext q; simp
@[simp] theorem sharpOneForm_smul_contMDiffMap (f : C^∞⟮I, Q; ℝ⟯) (α : Ω¹Q) :
    sharpOneForm g (f • α) = f • sharpOneForm g α := by ext q; simp

/-- Dual metric `(2, 0)`-tensor field `g^*` on `Q` sending `(α, β)` to `g^*_q(α, β)`. -/
def dualMetricTensor : 𝒯 2 where
  toFun q :=
    let M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ TangentSpace I q →L[ℝ] ℝ) ℝ :=
      { toFun := fun ξ ↦ dualMetric g q (ξ 0) (ξ 1)
        map_update_add' := fun {inst} ξ i x y ↦ by
          cases Subsingleton.elim inst (instDecidableEqFin 2)
          fin_cases i <;> simp [dualMetric_def, map_add]
        map_update_smul' := fun {inst} ξ i c x ↦ by
          cases Subsingleton.elim inst (instDecidableEqFin 2)
          fin_cases i <;> simp [dualMetric_def, map_smul] }
    { toMultilinearMap := M, cont := MultilinearMap.continuous_of_finiteDimensional M }
  contMDiff_eval α := (SmoothForm.evalVectorField (α 1) (sharpOneForm g (α 0))).contMDiff.congr
    fun q ↦ (evalVectorField_sharpOneForm g (α 0) (α 1) q).symm

@[simp] theorem dualMetricTensor_apply (q : Q) (ξ : Fin 2 → TangentSpace I q →L[ℝ] ℝ) :
    dualMetricTensor g q ξ = dualMetric g q (ξ 0) (ξ 1) := by rfl

/-- The dual metric `(2, 0)`-tensor field `g^*` is symmetric. -/
theorem isSymmetric_dualMetricTensor : (dualMetricTensor g).IsSymmetric := by
  intro q σ ξ; simp only [dualMetricTensor_apply, Function.comp_apply]
  have h01 : (σ 0).val ≠ (σ 1).val := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
  have hlt0 := (σ 0).isLt; have hlt1 := (σ 1).isLt
  rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with h0 | h0
  · have h0' : σ 0 = 0 := Fin.ext h0; have h1' : σ 1 = 1 := Fin.ext (by omega); rw [h0', h1']
  · have h0' : σ 0 = 1 := Fin.ext h0; have h1' : σ 1 = 0 := Fin.ext (by omega)
    rw [h0', h1', dualMetric_symm]

end MusicalIsomorphisms

section FiniteDimHomogeneous

variable [FiniteDimensional ℝ E] [T2Space Q]

/-- Symmetry characterization in terms of global `1`-form evaluations. -/
theorem ContravariantTensor.isSymmetric_iff_evalForms (T : 𝒯 k) :
    T.IsSymmetric ↔ ∀ (σ : Equiv.Perm (Fin k)) (α : Fin k → Ω¹Q),
      evalForms T (α ∘ σ) = evalForms T α := by
  refine ⟨fun hT σ α ↦ by ext q; exact hT q σ (fun i ↦ SmoothForm.degreeOneEquiv (α i) q), ?_⟩
  intro h q σ ξ
  have heq : T.domDomCongr σ = T := ContravariantTensor.ext_evalForms.mpr fun α ↦ h σ α
  exact congrArg (fun S : 𝒯 k ↦ S q ξ) heq

/-- Homogeneous function `T^{\mathrm{hom}}(α_q) = (1 / k!) T_q(α_q, …, α_q)` on `T^*Q`. -/
def hom (T : 𝒯 k) : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯ :=
  ⟨fun α ↦ ((k.factorial : ℝ)⁻¹) * T α.proj (fun _ ↦ α.2), fun α ↦ contMDiffAt_const.mul <|
    T.contMDiffAt_apply (Bundle.contMDiff_proj _ α) (fun _ ↦ contMDiffAt_id)⟩

@[simp] theorem hom_apply (T : 𝒯 k) (α : CotangentBundle I Q) :
    hom T α = ((k.factorial : ℝ)⁻¹) * T α.proj (fun _ ↦ α.2) := by rfl
@[simp] theorem hom_zero : hom (0 : 𝒯 k) = 0 := by ext α; simp
@[simp] theorem hom_add (S T : 𝒯 k) : hom (S + T) = hom S + hom T := by ext α; simp [mul_add]
@[simp] theorem hom_neg (T : 𝒯 k) : hom (-T) = -hom T := by ext α; simp
@[simp] theorem hom_sub (S T : 𝒯 k) : hom (S - T) = hom S - hom T := by ext α; simp [mul_sub]
@[simp] theorem hom_smul (c : ℝ) (T : 𝒯 k) : hom (c • T) = c • hom T := by
  ext α; simp [mul_left_comm]
@[simp] theorem hom_sum {ι : Type*} (s : Finset ι) (F : ι → 𝒯 k) :
    hom (∑ i ∈ s, F i) = ∑ i ∈ s, hom (F i) := by ext α; simp [Finset.mul_sum]
/-- Symmetrizing a tensor field does not change its induced homogeneous function on `T^*Q`. -/
@[simp] theorem hom_symmetrize (T : 𝒯 k) : hom (symmetrize T) = hom T := by ext α; simp
/-- The homogeneous function of `ofFunction f` is the basic function `f ∘ π_Q`. -/
@[simp] theorem hom_ofFunction (f : C^∞⟮I, Q; ℝ⟯) : hom (ofFunction f) = basicFunction f := by
  ext α; simp
/-- The homogeneous function of `ofVectorField Y` is the linear momentum function `Y^ℓ`. -/
@[simp] theorem hom_ofVectorField (Y : 𝔛Q) : hom (ofVectorField Y) = linearFunction Y := by
  ext α; simp

private theorem update_snoc_last {β : Type*} {n : ℕ} (f : Fin n → β) (z w : β) :
    Function.update (Fin.snoc (α := fun _ ↦ β) f z) (Fin.last n) w =
      Fin.snoc (α := fun _ ↦ β) f w := by ext i; cases i using Fin.lastCases <;> simp

variable (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))

/-- The homogeneous function `(g^*)^{\mathrm{hom}}` equals the kinetic energy `K`. -/
@[simp] theorem hom_dualMetricTensor : hom (dualMetricTensor g) = kineticEnergy g := by
  ext α; simp [Nat.factorial]

/-- Smooth `k`-homogeneous bundle map `Ψ_T : T^*Q → T^*Q` over the identity for `(Q, g)`. -/
def bundleMapOfTensor (T : 𝒯 (k + 1)) : BundleMapOverId I Q where
  fiberMap α := ((k.factorial : ℝ)⁻¹) •
    (((T α.proj).toContinuousLinearMap
      (Fin.snoc (α := fun _ ↦ TangentSpace I α.proj →L[ℝ] ℝ) (fun _ : Fin k ↦ α.2) 0)
      (Fin.last k)).comp (g α.proj))
  contMDiff_toMap := fun α₀ ↦ by
    set e := trivializationAt E (TangentSpace I) α₀.proj
    set e' := trivializationAt ℝ (Bundle.Trivial Q ℝ) α₀.proj
    let B := Module.finBasis ℝ E; let u : Set (CotangentBundle I Q) := TotalSpace.proj ⁻¹' e.baseSet
    have hu_open : IsOpen u := e.open_baseSet.preimage (FiberBundle.continuous_proj _ _)
    have hα₀ : α₀ ∈ u := mem_baseSet_trivializationAt E (TangentSpace I) α₀.proj
    have hmaps : MapsTo (TotalSpace.proj : CotangentBundle I Q → Q) u (e.baseSet ∩ e'.baseSet) :=
      fun α hα ↦ ⟨hα, by simp [e', Trivial.fiberBundle_trivializationAt']⟩
    refine ((Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (n := ∞) (e := e) (e' := e') (b := B) (f := TotalSpace.proj) (u := u)
      (Bundle.contMDiff_proj _).contMDiffOn hmaps (fun j α hα ↦ ?_)) α₀ hα₀).contMDiffAt
      (hu_open.mem_nhds hα₀)
    refine ContMDiffAt.contMDiffWithinAt (Bundle.contMDiffAt_totalSpace_iff.mpr
      ⟨Bundle.contMDiff_proj _ α, ?_⟩)
    have hid : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun z : CotangentBundle I Q ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) z.proj z.2) α := contMDiffAt_id
    have hframe : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun z : CotangentBundle I Q ↦ TotalSpace.mk' E z.proj (e.localFrame B j z.proj)) α :=
      (contMDiffAt_localFrame_of_mem ∞ e B j hα).comp α (Bundle.contMDiff_proj _ α)
    have hflat : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun z : CotangentBundle I Q ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) z.proj
          (g z.proj (e.localFrame B j z.proj))) α :=
      ((g.contMDiff α.proj).comp α (Bundle.contMDiff_proj _ α)).clm_bundle_apply hframe
    have hval : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : CotangentBundle I Q ↦ ((k.factorial : ℝ)⁻¹) *
          T z.proj (Fin.snoc (α := fun _ ↦ TangentSpace I z.proj →L[ℝ] ℝ)
            (fun _ : Fin k ↦ z.2) (g z.proj (e.localFrame B j z.proj)))) α :=
      contMDiffAt_const.mul <| T.contMDiffAt_apply (Bundle.contMDiff_proj _ α) fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using hflat
        | cast m => simpa only [Fin.snoc_castSucc] using hid
    refine hval.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
      update_snoc_last, smul_eq_mul]

@[simp] theorem bundleMapOfTensor_fiberMap_apply (T : 𝒯 (k + 1)) (α : CotangentBundle I Q)
    (v : TangentSpace I α.proj) : (bundleMapOfTensor g T).fiberMap α v =
      ((k.factorial : ℝ)⁻¹) * T α.proj (Fin.snoc (fun _ : Fin k ↦ α.2) (g α.proj v)) := by
  simp only [bundleMapOfTensor, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.toContinuousLinearMap_apply, update_snoc_last, smul_eq_mul]
@[simp] theorem bundleMapOfTensor_zero : bundleMapOfTensor g (0 : 𝒯 (k + 1)) = 0 := by
  ext α v; simp
@[simp] theorem bundleMapOfTensor_add (S T : 𝒯 (k + 1)) :
    bundleMapOfTensor g (S + T) = bundleMapOfTensor g S + bundleMapOfTensor g T := by
  ext α v; simp [mul_add]
@[simp] theorem bundleMapOfTensor_smul (c : ℝ) (T : 𝒯 (k + 1)) :
    bundleMapOfTensor g (c • T) = c • bundleMapOfTensor g T := by ext α v; simp [mul_left_comm]
@[simp] theorem bundleMapOfTensor_sum {ι : Type*} (s : Finset ι) (F : ι → 𝒯 (k + 1)) :
    bundleMapOfTensor g (∑ i ∈ s, F i) = ∑ i ∈ s, bundleMapOfTensor g (F i) := by
  ext α v; simp [Finset.mul_sum]

/-- For a vector field `T₀ ∈ 𝔛(Q)`, `Ψ_{T_0}` sends every covector `α_q` to `g_q(T₀(q), ·)`. -/
@[simp] theorem bundleMapOfTensor_ofVectorField (T₀ : 𝔛Q) (α : CotangentBundle I Q) :
    (bundleMapOfTensor g (ofVectorField T₀)).fiberMap α = g α.proj (T₀ α.proj) := by
  ext v; rw [bundleMapOfTensor_fiberMap_apply, ofVectorField_apply]
  change ((Nat.factorial 0 : ℝ)⁻¹) * ((Fin.snoc (α := fun _ ↦ TangentSpace I α.proj →L[ℝ] ℝ)
    (fun _ : Fin 0 ↦ α.2) (g α.proj v) (Fin.last 0)) (T₀ α.proj)) = g α.proj (T₀ α.proj) v
  rw [Fin.snoc_last]; simp [g.apply_comm α.proj v (T₀ α.proj)]

end FiniteDimHomogeneous
end SymmetryAndHomogeneous

/-! ### Lie derivative, Levi-Civita covariant derivative, Killing tensors, and obstructions -/

section DerivativesAndObstructions

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

local notation "𝔛Q" => Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯
local notation "Ω¹Q" => SmoothForm I Q ℝ 1
local notation "𝒯" => ContravariantTensor I Q

private theorem evalVectorField_mextDeriv_ofFunction_eq_vectorFieldDerivation
    (Y : 𝔛Q) (f : C^∞⟮I, Q; ℝ⟯) :
    SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) Y =
      vectorFieldDerivation Y f := by
  ext q; rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    ContMDiffSection.vectorFieldDerivation_apply_apply]

section CovDerivOneForm

variable [FiniteDimensional ℝ E] (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))

private def covDerivSection (X Y : 𝔛Q) : 𝔛Q :=
  ⟨fun q ↦ g.leviCivitaConnection Y q (X q), fun q ↦
    (contMDiffOn_univ.mp (g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn (n := ∞) le_rfl
      isOpen_univ (by simpa using Y.contMDiff.contMDiffOn)) q).clm_bundle_apply (X.contMDiff q)⟩

@[simp] private theorem covDerivSection_apply (X Y : 𝔛Q) (q : Q) :
    covDerivSection g X Y q = g.leviCivitaConnection Y q (X q) := by rfl

/-- Levi-Civita covariant derivative `∇_X α := ♭(∇_X(♯α))` of a smooth `1`-form `α ∈ Ω¹(Q)`. -/
def covDerivOneForm (X : 𝔛Q) (α : Ω¹Q) : Ω¹Q :=
  flatVectorField g (covDerivSection g X (sharpOneForm g α))

@[simp] theorem degreeOneEquiv_covDerivOneForm (X : 𝔛Q) (α : Ω¹Q) (q : Q) :
    SmoothForm.degreeOneEquiv (covDerivOneForm g X α) q =
      g q (g.leviCivitaConnection (sharpOneForm g α) q (X q)) := by
  rw [covDerivOneForm, degreeOneEquiv_flatVectorField, covDerivSection_apply]

/-- Raising the index commutes with Levi-Civita covariant differentiation: `♯(∇_X α) = ∇_X(♯α)`. -/
theorem sharpOneForm_covDerivOneForm (X : 𝔛Q) (α : Ω¹Q) (q : Q) :
    sharpOneForm g (covDerivOneForm g X α) q =
      g.leviCivitaConnection (sharpOneForm g α) q (X q) := by
  rw [covDerivOneForm, sharpOneForm_flatVectorField, covDerivSection_apply]

/-- Dual connection Leibniz formula `(∇_X α)(Z) = X(α(Z)) - α(∇_X Z)`. -/
theorem evalVectorField_covDerivOneForm (X Z : 𝔛Q) (α : Ω¹Q) (q : Q) :
    SmoothForm.evalVectorField (covDerivOneForm g X α) Z q =
      mvfderiv I (SmoothForm.evalVectorField α Z) q (X q) -
        SmoothForm.degreeOneEquiv α q (g.leviCivitaConnection Z q (X q)) := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    ((sharpOneForm g α).contMDiff.mdifferentiableAt (by simp))
    (Z.contMDiff.mdifferentiableAt (by simp)) (X q)
  have hfun : (fun y ↦ g y (sharpOneForm g α y) (Z y)) = SmoothForm.evalVectorField α Z := by
    ext y; simp
  have hterm : g q (sharpOneForm g α q) (g.leviCivitaConnection Z q (X q)) =
      SmoothForm.degreeOneEquiv α q (g.leviCivitaConnection Z q (X q)) := by simp
  rw [covDerivOneForm, evalVectorField_flatVectorField, covDerivSection_apply]
  linarith [hfun ▸ hmc]

@[simp] theorem covDerivOneForm_add_left (X₁ X₂ : 𝔛Q) (α : Ω¹Q) :
    covDerivOneForm g (X₁ + X₂) α = covDerivOneForm g X₁ α + covDerivOneForm g X₂ α := by
  rw [covDerivOneForm, covDerivOneForm, covDerivOneForm, ← flatVectorField_add]; congr 1; ext q
  simp
/-- `C^∞(Q)`-linearity of `∇_X α` in the direction vector field `X`. -/
@[simp] theorem covDerivOneForm_smul_left (f : C^∞⟮I, Q; ℝ⟯) (X : 𝔛Q) (α : Ω¹Q) :
    covDerivOneForm g (f • X) α = f • covDerivOneForm g X α := by
  rw [covDerivOneForm, covDerivOneForm, ← flatVectorField_smul_contMDiffMap]; congr 1; ext q; simp
@[simp] theorem covDerivOneForm_add_right (X : 𝔛Q) (α β : Ω¹Q) :
    covDerivOneForm g X (α + β) = covDerivOneForm g X α + covDerivOneForm g X β := by
  rw [covDerivOneForm, covDerivOneForm, covDerivOneForm, ← flatVectorField_add]; congr 1; ext q
  rw [covDerivSection_apply, sharpOneForm_add, ContMDiffSection.coe_add,
    ContMDiffSection.coe_add, Pi.add_apply, covDerivSection_apply, covDerivSection_apply]
  exact congrArg (· (X q)) <| g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
    ((sharpOneForm g α).contMDiff.mdifferentiableAt (by simp))
    ((sharpOneForm g β).contMDiff.mdifferentiableAt (by simp)) (Set.mem_univ q)

/-- Leibniz rule `∇_X (f • α) = f • ∇_X α + (X f) • α` for smooth `1`-forms. -/
theorem covDerivOneForm_smul_right (X : 𝔛Q) (f : C^∞⟮I, Q; ℝ⟯) (α : Ω¹Q) :
    covDerivOneForm g X (f • α) = f • covDerivOneForm g X α + (vectorFieldDerivation X f) • α := by
  have hsec : covDerivSection g X (sharpOneForm g (f • α)) =
      f • covDerivSection g X (sharpOneForm g α) +
        (vectorFieldDerivation X f) • sharpOneForm g α := by
    ext q
    rw [covDerivSection_apply, sharpOneForm_smul_contMDiffMap,
      show (⇑(f • sharpOneForm g α) : (y : Q) → TangentSpace I y) = ⇑f • ⇑(sharpOneForm g α) from
        funext fun y ↦ ContMDiffSection.smul_apply f (sharpOneForm g α) y,
      ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      ContMDiffSection.smul_apply, covDerivSection_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply]
    exact g.leviCivitaConnection.covariantDerivative_smul_section_apply
      (f.contMDiff.mdifferentiableAt (by simp))
      ((sharpOneForm g α).contMDiff.mdifferentiableAt (by simp)) (X q)
  rw [covDerivOneForm, hsec, flatVectorField_add, flatVectorField_smul_contMDiffMap,
    flatVectorField_smul_contMDiffMap, flatVectorField_sharpOneForm]; rfl

private def covDerivOneFormₗ (X : 𝔛Q) : Ω¹Q →ₗ[ℝ] Ω¹Q where
  toFun := covDerivOneForm g X
  map_add' := covDerivOneForm_add_right g X
  map_smul' c α := by
    let cMap : C^∞⟮I, Q; ℝ⟯ := ⟨fun _ ↦ c, contMDiff_const⟩
    have hc (β : Ω¹Q) : c • β = cMap • β := by
      apply SmoothForm.degreeOneEquiv.injective
      rw [map_smul, SmoothForm.degreeOneEquiv_smul_contMDiffMap]
      ext q v; rw [ContMDiffSection.coe_smul, Pi.smul_apply, ContMDiffSection.smul_apply]; rfl
    have hder : vectorFieldDerivation X cMap = 0 := by
      ext q; rw [ContMDiffSection.vectorFieldDerivation_apply_apply]
      change (mfderiv I 𝓘(ℝ, ℝ) (fun _ : Q ↦ c) q) (X q) = 0; rw [mfderiv_const]; rfl
    rw [RingHom.id_apply, hc α, covDerivOneForm_smul_right, ← hc (covDerivOneForm g X α),
      hder, zero_smul, add_zero]

end CovDerivOneForm

section TensorDerivs

variable [FiniteDimensional ℝ E] [T2Space Q] {k : ℕ}

private def tensorDerivOfFormDeriv (X : 𝔛Q) (D : Ω¹Q →ₗ[ℝ] Ω¹Q)
    (hD : ∀ (f : C^∞⟮I, Q; ℝ⟯) (β : Ω¹Q), D (f • β) = f • D β + (vectorFieldDerivation X f) • β)
    (T : 𝒯 k) : 𝒯 k :=
  ContravariantTensor.ofMultilinearForms
    (fun α ↦ vectorFieldDerivation X (evalForms T α) -
      ∑ i : Fin k, evalForms T (Function.update α i (D (α i))))
    (fun α j β₁ β₂ ↦ by
      rw [evalForms_update_add, map_add]
      have hsum : ∀ i : Fin k, evalForms T (Function.update (Function.update α j (β₁ + β₂)) i
            (D (Function.update α j (β₁ + β₂) i))) =
          evalForms T (Function.update (Function.update α j β₁) i
            (D (Function.update α j β₁ i))) +
          evalForms T (Function.update (Function.update α j β₂) i
            (D (Function.update α j β₂ i))) := fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [map_add, evalForms_update_add]
        · rw [Function.update_of_ne hij, Function.update_of_ne hij, Function.update_of_ne hij,
            Function.update_comm (Ne.symm hij), Function.update_comm (Ne.symm hij),
            Function.update_comm (Ne.symm hij), evalForms_update_add]
      simp_rw [hsum, Finset.sum_add_distrib]; abel)
    (fun α j f β ↦ by
      let α' := Function.update α j β
      have hα' : Function.update α' j β = α' := by ext m; by_cases hm : m = j <;> simp [hm, α']
      have hα'j : α' j = β := Function.update_self j β α
      rw [show Function.update α j (f • β) = Function.update α' j (f • β) by simp [α'],
        evalForms_update_smul_contMDiffMap, Derivation.leibniz, hα']
      classical
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ (fun i ↦ evalForms T (Function.update α' i (D (α' i))))
          (Finset.mem_univ j)]
      have hdiag : evalForms T (Function.update (Function.update α' j (f • β)) j
            (D (Function.update α' j (f • β) j))) =
          vectorFieldDerivation X f * evalForms T α' +
            f * evalForms T (Function.update α' j (D (α' j))) := by
        simp only [Function.update_idem, Function.update_self, hD, evalForms_update_add,
          evalForms_update_smul_contMDiffMap, hα'j, hα']; ring
      have hoff : ∑ i ∈ Finset.univ.erase j,
            evalForms T (Function.update (Function.update α' j (f • β)) i
              (D (Function.update α' j (f • β) i))) =
          f * ∑ i ∈ Finset.univ.erase j, evalForms T (Function.update α' i (D (α' i))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        rw [Function.update_of_ne hij, Function.update_comm (Ne.symm hij),
          evalForms_update_smul_contMDiffMap]; congr 2; ext m
        by_cases hm : m = j
        · subst hm; simp [Function.update_of_ne (Ne.symm hij), hα'j]
        · simp [hm]
      rw [hdiag, hoff]; ext q
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]; ring)

private theorem evalForms_tensorDerivOfFormDeriv (X : 𝔛Q) (D : Ω¹Q →ₗ[ℝ] Ω¹Q)
    (hD : ∀ (f : C^∞⟮I, Q; ℝ⟯) (β : Ω¹Q), D (f • β) = f • D β + (vectorFieldDerivation X f) • β)
    (T : 𝒯 k) (α : Fin k → Ω¹Q) : evalForms (tensorDerivOfFormDeriv X D hD T) α =
      vectorFieldDerivation X (evalForms T α) -
        ∑ i : Fin k, evalForms T (Function.update α i (D (α i))) := by
  exact evalForms_ofMultilinearForms _ _ _ α

private theorem isSymmetric_tensorDerivOfFormDeriv (X : 𝔛Q) (D : Ω¹Q →ₗ[ℝ] Ω¹Q)
    (hD : ∀ (f : C^∞⟮I, Q; ℝ⟯) (β : Ω¹Q), D (f • β) = f • D β + (vectorFieldDerivation X f) • β)
    {T : 𝒯 k} (hT : T.IsSymmetric) : (tensorDerivOfFormDeriv X D hD T).IsSymmetric := by
  rw [ContravariantTensor.isSymmetric_iff_evalForms]; intro σ α
  have hT' := (ContravariantTensor.isSymmetric_iff_evalForms T).mp hT
  rw [evalForms_tensorDerivOfFormDeriv, evalForms_tensorDerivOfFormDeriv, hT' σ α]; congr 1
  have hterm : ∀ i : Fin k, evalForms T (Function.update (α ∘ σ) i (D ((α ∘ σ) i))) =
      evalForms T (Function.update α (σ i) (D (α (σ i)))) := fun i ↦ by
    have hcomp : Function.update (α ∘ σ) i (D (α (σ i))) =
        Function.update α (σ i) (D (α (σ i))) ∘ σ := by
      ext j; by_cases hji : j = i
      · subst hji; simp
      · simp [hji, σ.injective.ne hji]
    simpa only [Function.comp_apply, hcomp] using hT' σ (Function.update α (σ i) (D (α (σ i))))
  simp_rw [hterm]; exact Equiv.sum_comp σ fun j ↦ evalForms T (Function.update α j (D (α j)))

/-- Lie derivative `L_Y T` of a contravariant `(k, 0)`-tensor field along `Y ∈ 𝔛(Q)`. -/
def lieDerivTensor (Y : 𝔛Q) (T : 𝒯 k) : 𝒯 k :=
  tensorDerivOfFormDeriv Y (SmoothForm.lieDeriv Y) (SmoothForm.lieDeriv_smul_contMDiffMap Y) T

@[simp] theorem evalForms_lieDerivTensor (Y : 𝔛Q) (T : 𝒯 k) (α : Fin k → Ω¹Q) :
    evalForms (lieDerivTensor Y T) α =
      SmoothForm.evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction (evalForms T α))) Y -
        ∑ i : Fin k, evalForms T (Function.update α i (SmoothForm.lieDeriv Y (α i))) := by
  rw [lieDerivTensor, evalForms_tensorDerivOfFormDeriv,
    evalVectorField_mextDeriv_ofFunction_eq_vectorFieldDerivation]
@[simp] theorem lieDerivTensor_zero_right (Y : 𝔛Q) : lieDerivTensor Y (0 : 𝒯 k) = 0 := by
  rw [ContravariantTensor.ext_evalForms]; intro α
  simp [evalVectorField_mextDeriv_ofFunction_eq_vectorFieldDerivation]
@[simp] theorem lieDerivTensor_add_right (Y : 𝔛Q) (S T : 𝒯 k) :
    lieDerivTensor Y (S + T) = lieDerivTensor Y S + lieDerivTensor Y T := by
  rw [ContravariantTensor.ext_evalForms]; intro α
  simp only [evalForms_lieDerivTensor, evalForms_add,
    evalVectorField_mextDeriv_ofFunction_eq_vectorFieldDerivation, map_add, Finset.sum_add_distrib]
  abel
@[simp] theorem lieDerivTensor_smul_right (Y : 𝔛Q) (c : ℝ) (T : 𝒯 k) :
    lieDerivTensor Y (c • T) = c • lieDerivTensor Y T := by
  rw [ContravariantTensor.ext_evalForms]; intro α
  simp only [evalForms_lieDerivTensor, evalForms_smul,
    evalVectorField_mextDeriv_ofFunction_eq_vectorFieldDerivation,
    (vectorFieldDerivation Y).map_smul, ← Finset.smul_sum, smul_sub]

/-- The Lie derivative preserves symmetry of `(k, 0)`-tensor fields. -/
theorem ContravariantTensor.IsSymmetric.lieDerivTensor {T : 𝒯 k} (hT : T.IsSymmetric) (Y : 𝔛Q) :
    (_root_.Papers.arxiv_2607_17407.lieDerivTensor Y T).IsSymmetric := by
  exact isSymmetric_tensorDerivOfFormDeriv Y (SmoothForm.lieDeriv Y)
    (SmoothForm.lieDeriv_smul_contMDiffMap Y) hT

variable (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))

/-- Levi-Civita covariant derivative `∇_X T` of a contravariant `(k, 0)`-tensor field. -/
def covDerivTensor (X : 𝔛Q) (T : 𝒯 k) : 𝒯 k :=
  tensorDerivOfFormDeriv X (covDerivOneFormₗ g X) (covDerivOneForm_smul_right g X) T

@[simp] theorem evalForms_covDerivTensor (X : 𝔛Q) (T : 𝒯 k) (α : Fin k → Ω¹Q) :
    evalForms (covDerivTensor g X T) α = vectorFieldDerivation X (evalForms T α) -
      ∑ i : Fin k, evalForms T (Function.update α i (covDerivOneForm g X (α i))) := by
  exact evalForms_tensorDerivOfFormDeriv X (covDerivOneFormₗ g X) (covDerivOneForm_smul_right g X)
    T α
@[simp] theorem covDerivTensor_add_left (X₁ X₂ : 𝔛Q) (T : 𝒯 k) :
    covDerivTensor g (X₁ + X₂) T = covDerivTensor g X₁ T + covDerivTensor g X₂ T := by
  rw [ContravariantTensor.ext_evalForms]; intro α
  simp only [evalForms_covDerivTensor, evalForms_add, map_add, add_apply,
    covDerivOneForm_add_left, evalForms_update_add, Finset.sum_add_distrib]; abel
@[simp] theorem covDerivTensor_smul_left (f : C^∞⟮I, Q; ℝ⟯) (X : 𝔛Q) (T : 𝒯 k) :
    covDerivTensor g (f • X) T = f • covDerivTensor g X T := by
  rw [ContravariantTensor.ext_evalForms]; intro α
  have hvf : vectorFieldDerivation (f • X) (evalForms T α) =
      f * vectorFieldDerivation X (evalForms T α) := by
    ext q; rw [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.smul_apply,
      map_smul, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply, smul_eq_mul]
  simp only [evalForms_covDerivTensor, evalForms_smul_contMDiffMap, hvf, covDerivOneForm_smul_left,
    evalForms_update_smul_contMDiffMap, ← Finset.mul_sum, mul_sub]
@[simp] theorem covDerivTensor_zero_right (X : 𝔛Q) : covDerivTensor g X (0 : 𝒯 k) = 0 := by
  rw [ContravariantTensor.ext_evalForms]; intro α; simp
@[simp] theorem covDerivTensor_add_right (X : 𝔛Q) (S T : 𝒯 k) :
    covDerivTensor g X (S + T) = covDerivTensor g X S + covDerivTensor g X T := by
  rw [ContravariantTensor.ext_evalForms]; intro α
  simp only [evalForms_covDerivTensor, evalForms_add, map_add, Finset.sum_add_distrib]; abel
@[simp] theorem covDerivTensor_smul_right (X : 𝔛Q) (c : ℝ) (T : 𝒯 k) :
    covDerivTensor g X (c • T) = c • covDerivTensor g X T := by
  rw [ContravariantTensor.ext_evalForms]; intro α
  simp only [evalForms_covDerivTensor, evalForms_smul, (vectorFieldDerivation X).map_smul,
    ← Finset.smul_sum, smul_sub]

/-- On `(1, 0)`-tensors `ofVectorField T₀`, `∇_X` agrees with the Levi-Civita connection. -/
theorem evalForms_covDerivTensor_ofVectorField (X T₀ : 𝔛Q) (α : Fin 1 → Ω¹Q) (q : Q) :
    evalForms (covDerivTensor g X (ofVectorField T₀)) α q =
      SmoothForm.degreeOneEquiv (α 0) q (g.leviCivitaConnection T₀ q (X q)) := by
  rw [evalForms_covDerivTensor, Fin.sum_univ_one]
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply, Function.update_self, evalForms_ofVectorField,
    ContMDiffSection.vectorFieldDerivation_apply_apply, evalVectorField_covDerivOneForm]; ring

/-- Levi-Civita covariant differentiation preserves symmetry of `(k, 0)`-tensor fields. -/
theorem ContravariantTensor.IsSymmetric.covDerivTensor {T : 𝒯 k} (hT : T.IsSymmetric) (X : 𝔛Q) :
    (_root_.Papers.arxiv_2607_17407.covDerivTensor g X T).IsSymmetric := by
  exact isSymmetric_tensorDerivOfFormDeriv X (covDerivOneFormₗ g X)
    (covDerivOneForm_smul_right g X) hT

/-- Total covariant derivative `∇ T` with `(∇ T)(α₀, α₁, …, α_k) = (∇_{♯α₀} T)(α₁, …, α_k)`. -/
def totalCovDerivTensor (T : 𝒯 k) : 𝒯 (k + 1) :=
  ContravariantTensor.ofMultilinearForms
    (fun α ↦ evalForms (covDerivTensor g (sharpOneForm g (α 0)) T) (Fin.tail α))
    (fun α j β₁ β₂ ↦ by
      cases j using Fin.cases with
      | zero => simp [Fin.tail_update_zero]
      | succ i => simp [Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
          evalForms_update_add])
    (fun α j f β ↦ by
      cases j using Fin.cases with
      | zero => simp [Fin.tail_update_zero]
      | succ i => simp [Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
          evalForms_update_smul_contMDiffMap])

@[simp] theorem evalForms_totalCovDerivTensor (T : 𝒯 k) (α : Fin (k + 1) → Ω¹Q) :
    evalForms (totalCovDerivTensor g T) α =
      evalForms (covDerivTensor g (sharpOneForm g (α 0)) T) (Fin.tail α) := by
  exact evalForms_ofMultilinearForms _ _ _ α
@[simp] theorem contractFirst_totalCovDerivTensor (θ : Ω¹Q) (T : 𝒯 k) :
    contractFirst θ (totalCovDerivTensor g T) = covDerivTensor g (sharpOneForm g θ) T := by
  rw [ContravariantTensor.ext_evalForms]; intro α; simp

/-- A `(k, 0)`-tensor field `T` on `(Q, g)` is a Killing tensor if `\mathrm{Sym}(∇ T) = 0`. -/
def IsKillingTensor (T : 𝒯 k) : Prop := symmetrize (totalCovDerivTensor g T) = 0
@[simp] theorem isKillingTensor_iff (T : 𝒯 k) :
    IsKillingTensor g T ↔ symmetrize (totalCovDerivTensor g T) = 0 := by rfl

/-- Skew-symmetric `(2, 0)`-obstruction tensor `R_{T_0}(α, β) = (∇_{♯α} T₀)(β) - (∇_{♯β} T₀)(α)`. -/
def vectorObstruction (T₀ : 𝔛Q) : 𝒯 2 :=
  totalCovDerivTensor g (ofVectorField T₀) -
    (totalCovDerivTensor g (ofVectorField T₀)).domDomCongr (Equiv.swap 0 1)

@[simp] theorem evalForms_vectorObstruction (T₀ : 𝔛Q) (α : Fin 2 → Ω¹Q) :
    evalForms (vectorObstruction g T₀) α =
      evalForms (covDerivTensor g (sharpOneForm g (α 0)) (ofVectorField T₀)) (Fin.tail α) -
        evalForms (covDerivTensor g (sharpOneForm g (α 1)) (ofVectorField T₀))
          (Fin.tail (α ∘ Equiv.swap 0 1)) := by simp [vectorObstruction]

/-- Pointwise evaluation formula for `R_{T_0}` via the Levi-Civita connection. -/
theorem evalForms_vectorObstruction_apply (T₀ : 𝔛Q) (α β : Ω¹Q) (q : Q) :
    evalForms (vectorObstruction g T₀) ![α, β] q =
      SmoothForm.degreeOneEquiv β q (g.leviCivitaConnection T₀ q (sharpOneForm g α q)) -
        SmoothForm.degreeOneEquiv α q (g.leviCivitaConnection T₀ q (sharpOneForm g β q)) := by
  rw [evalForms_vectorObstruction, ContMDiffMap.coe_sub, Pi.sub_apply,
    evalForms_covDerivTensor_ofVectorField, evalForms_covDerivTensor_ofVectorField]; rfl

/-- General `(k + 2, 0)`-obstruction tensor `R_{T_k}` for a `(k + 1, 0)`-tensor field `T`. -/
def foulingObstruction (T : 𝒯 (k + 1)) : 𝒯 (k + 2) :=
  (∑ i : Fin (k + 1), (totalCovDerivTensor g T).domDomCongr (Equiv.swap 0 i.succ)) -
    totalCovDerivTensor g T

@[simp] theorem evalForms_foulingObstruction (T : 𝒯 (k + 1)) (α : Fin (k + 2) → Ω¹Q) :
    evalForms (foulingObstruction g T) α =
      (∑ i : Fin (k + 1), evalForms (covDerivTensor g (sharpOneForm g (α i.succ)) T)
          (Function.update (Fin.tail α) i (α 0))) -
        evalForms (covDerivTensor g (sharpOneForm g (α 0)) T) (Fin.tail α) := by
  simp only [foulingObstruction, evalForms_sub, evalForms_sum, evalForms_domDomCongr,
    evalForms_totalCovDerivTensor, Function.comp_apply, Equiv.swap_apply_left]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; funext j
  by_cases hji : j = i
  · subst hji; simp [Fin.tail]
  · simp only [Fin.tail, Function.comp_apply, Function.update_of_ne hji]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) ((Fin.succ_injective _).ne hji)]

/-- Contracting `R_T` in slot `0` yields a symmetric tensor whenever `T` is symmetric. -/
theorem ContravariantTensor.IsSymmetric.contractFirst_foulingObstruction
    {T : 𝒯 (k + 1)} (hT : T.IsSymmetric) (θ : Ω¹Q) :
    (_root_.Papers.arxiv_2607_17407.contractFirst θ (foulingObstruction g T)).IsSymmetric := by
  let nabla := _root_.Papers.arxiv_2607_17407.covDerivTensor (k := k + 1) g
  rw [ContravariantTensor.isSymmetric_iff_evalForms]; intro σ β
  simp only [evalForms_contractFirst, evalForms_foulingObstruction, Fin.cons_zero, Fin.cons_succ,
    Fin.tail_cons, Function.comp_apply]
  have hcov := hT.covDerivTensor g
  rw [(ContravariantTensor.isSymmetric_iff_evalForms _).mp (hcov _) σ β]; congr 1
  have h1 : ∀ i : Fin (k + 1),
      evalForms (nabla (sharpOneForm g (β (σ i))) T) (Function.update (β ∘ σ) i θ) =
        evalForms (nabla (sharpOneForm g (β (σ i))) T) (Function.update β (σ i) θ) := fun i ↦ by
    have hup : Function.update (β ∘ σ) i θ = Function.update β (σ i) θ ∘ σ := by
      ext j; by_cases hji : j = i
      · subst hji; simp
      · simp [hji, σ.injective.ne hji]
    rw [hup]; exact (ContravariantTensor.isSymmetric_iff_evalForms _).mp (hcov _) σ _
  dsimp only [nabla] at h1; simp_rw [h1]
  exact Equiv.sum_comp σ fun j ↦ evalForms (nabla (sharpOneForm g (β j)) T) (Function.update β j θ)

/-- At `k = 0`, `foulingObstruction g (ofVectorField T₀)` equals `-vectorObstruction g T₀`. -/
theorem foulingObstruction_ofVectorField (T₀ : 𝔛Q) :
    foulingObstruction g (ofVectorField T₀) = -vectorObstruction g T₀ := by
  rw [foulingObstruction, Fin.sum_univ_one, Fin.succ_zero_eq_one, vectorObstruction]; abel

end TensorDerivs
end DerivativesAndObstructions
end Papers.arxiv_2607_17407
