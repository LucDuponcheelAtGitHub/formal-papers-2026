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

public import PaperLib.Geometry.Manifold.CartanCalculus
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import TauCeti.Geometry.Manifold.DifferentialForm.Closed

/-!
# Core Definitions for Fouling Maps and Mechanical Hamiltonian Systems

This module establishes the foundational geometric objects on the cotangent bundle `T*Q`
(`TauCeti.CotangentBundle I Q`) of a smooth manifold `Q` for `arXiv:2607.17407v2`:

1. **Bundle maps over the identity and semi-basic one-forms**: `IsBundleMapOverId`, the fiberwise
   `ℝ`-vector space `BundleMapOverId`, `IsSemiBasicOneForm`, `pulledBackLiouvilleForm`, and
   `pulledBackSymplecticForm`.
2. **Fouling maps and the induced `(1, 1)`-tensor field**: `hamiltonianSection`, `IsFoulingMap`,
   `CotangentEndField` (smooth `(1, 1)`-tensor fields `T : T*M → T*M`), composition/powers,
   `actOneForm`, `IsLieDerivZeroEnd`, `traceCotangentEnd`, and `foulingOperator`
   (`L_Ψ = ♭_{ω_Ψ} ∘ #_{ω_Q}`).
3. **Basic, linear, and mechanical Hamiltonians**: `basicFunction` (`f ∘ π_Q`), `linearFunction`
   (`Y^ℓ`), `dualMetric` (`g*`), `kineticEnergy` (`(g*)^{hom}`), and `mechanicalHamiltonian`
   (`H = (g*)^{hom} + V ∘ π_Q`).

## Main declarations

- `Papers.arxiv_2607_17407.IsBundleMapOverId`, `Papers.arxiv_2607_17407.BundleMapOverId`
- `Papers.arxiv_2607_17407.IsSemiBasicOneForm`
- `Papers.arxiv_2607_17407.pulledBackLiouvilleForm`,
  `Papers.arxiv_2607_17407.pulledBackSymplecticForm`
- `Papers.arxiv_2607_17407.hamiltonianSection`, `Papers.arxiv_2607_17407.IsFoulingMap`
- `Papers.arxiv_2607_17407.CotangentEndField`, `Papers.arxiv_2607_17407.cotangentEndPow`,
  `Papers.arxiv_2607_17407.actOneForm`, `Papers.arxiv_2607_17407.IsLieDerivZeroEnd`,
  `Papers.arxiv_2607_17407.traceCotangentEnd`, `Papers.arxiv_2607_17407.foulingOperator`
- `Papers.arxiv_2607_17407.basicFunction`, `Papers.arxiv_2607_17407.linearFunction`,
  `Papers.arxiv_2607_17407.dualMetric`, `Papers.arxiv_2607_17407.kineticEnergy`,
  `Papers.arxiv_2607_17407.mechanicalHamiltonian`

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`):
  - Section 2 (lines 186–246): kinetic energy `K` and fiberwise linear momentum functions.
  - Section 3 (lines 293–394): bundle maps
    over the identity, semi-basic `1`-forms, fouling maps, basic/linear functions, and `L_Ψ`.
  - Section 4 (lines 488–580): mechanical Hamiltonian functions and
    semi-Riemannian musical isomorphisms / dual metric.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Set Manifold TauCeti
open scoped ContDiff Manifold Topology

/-! ### Bundle maps over the identity and semi-basic 1-forms -/

/-- Predicate characterizing smooth maps `Ψ : T*Q → T*Q` that commute with the bundle projection
`π_Q : T*Q → Q`. -/
def IsBundleMapOverId {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ Q] (Ψ : CotangentBundle I Q → CotangentBundle I Q) : Prop :=
  ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ Ψ ∧
    ∀ α : CotangentBundle I Q, (Ψ α).proj = α.proj

/-- Smooth bundle map `Ψ : T*Q → T*Q` over the identity on `Q`, equipped with fiberwise vector
space operations on `T_q*Q`. -/
@[ext]
structure BundleMapOverId {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (Q : Type*) [TopologicalSpace Q]
    [ChartedSpace H Q] [IsManifold I ∞ Q] where
  /-- Fiberwise covector image `Ψ(α) ∈ T_{π_Q(α)}*Q` at each `α ∈ T*Q`. -/
  fiberMap : (α : CotangentBundle I Q) → TangentSpace I α.proj →L[ℝ] ℝ
  /-- Smoothness of the induced total-space map `α ↦ ⟨α.proj, fiberMap α⟩` on `T*Q`. -/
  contMDiff_toMap : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
    (fun α : CotangentBundle I Q ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj (fiberMap α))

section BundleMaps

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem isBundleMapOverId_def (Ψ : CotangentBundle I Q → CotangentBundle I Q) :
    IsBundleMapOverId I Ψ =
      (ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ Ψ ∧
        ∀ α : CotangentBundle I Q, (Ψ α).proj = α.proj) := by rfl

@[simp]
theorem isBundleMapOverId_iff (Ψ : CotangentBundle I Q → CotangentBundle I Q) :
    IsBundleMapOverId I Ψ ↔
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ Ψ ∧
        ∀ α : CotangentBundle I Q, (Ψ α).proj = α.proj := by rfl

/-- Coercion of a `BundleMapOverId` to the underlying map `T*Q → T*Q`. -/
instance instCoeFunBundleMapOverId :
    CoeFun (BundleMapOverId I Q) (fun _ ↦ CotangentBundle I Q → CotangentBundle I Q) where
  coe Ψ α :=
    TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj (Ψ.fiberMap α)

theorem BundleMapOverId.coe_def (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    Ψ α = TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj
      (Ψ.fiberMap α) := by rfl

@[simp]
theorem BundleMapOverId.proj_apply (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    (Ψ α).proj = α.proj := by rfl

@[simp]
theorem BundleMapOverId.snd_apply (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    (Ψ α).2 = Ψ.fiberMap α := by rfl

/-- Every `BundleMapOverId` is smooth on `T*Q`. -/
theorem BundleMapOverId.contMDiff (Ψ : BundleMapOverId I Q) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ Ψ :=
  Ψ.contMDiff_toMap

/-- Every `BundleMapOverId` satisfies `IsBundleMapOverId`. -/
theorem BundleMapOverId.isBundleMapOverId (Ψ : BundleMapOverId I Q) :
    IsBundleMapOverId I Ψ :=
  ⟨Ψ.contMDiff, Ψ.proj_apply⟩

omit [IsManifold I ∞ Q] in
private theorem totalSpace_mk_eq_of_proj_eq {x : CotangentBundle I Q} {q : Q} (h : x.proj = q) :
    TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) q (h ▸ x.2) = x := by
  cases x
  dsimp at h ⊢
  subst h
  rfl

private theorem contMDiff_mk_add
    {f₁ f₂ : (α : CotangentBundle I Q) → TangentSpace I α.proj →L[ℝ] ℝ}
    (h₁ : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun α ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj
        (f₁ α)))
    (h₂ : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun α ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj
        (f₂ α))) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun α ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj
        (f₁ α + f₂ α)) := fun α₀ ↦ by
  have h₁' := Bundle.contMDiffAt_totalSpace_iff.mp (h₁ α₀)
  have h₂' := Bundle.contMDiffAt_totalSpace_iff.mp (h₂ α₀)
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨h₁'.1, ?_⟩
  set e := trivializationAt (E →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α₀.proj
  have hmem : TotalSpace.proj ⁻¹' e.baseSet ∈ 𝓝 α₀ :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ)
      (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ)).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ α₀.proj))
  refine (h₁'.2.add h₂'.2).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with α hα
  exact (e.linear ℝ hα).1 (f₁ α) (f₂ α)

private theorem contMDiff_mk_smul (c : ℝ)
    {f : (α : CotangentBundle I Q) → TangentSpace I α.proj →L[ℝ] ℝ}
    (hf : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun α ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj
        (f α))) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun α ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α.proj
        (c • f α)) := fun α₀ ↦ by
  have hf' := Bundle.contMDiffAt_totalSpace_iff.mp (hf α₀)
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨hf'.1, ?_⟩
  set e := trivializationAt (E →L[ℝ] ℝ) (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) α₀.proj
  have hmem : TotalSpace.proj ⁻¹' e.baseSet ∈ 𝓝 α₀ :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ)
      (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ)).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ α₀.proj))
  refine ((contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hf'.2).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with α hα
  exact (e.linear ℝ hα).2 c (f α)

/-- Construct a `BundleMapOverId` from a map `Ψ : T*Q → T*Q` satisfying `IsBundleMapOverId`. -/
def BundleMapOverId.ofMap (Ψ : CotangentBundle I Q → CotangentBundle I Q)
    (hΨ : IsBundleMapOverId I Ψ) : BundleMapOverId I Q where
  fiberMap α := hΨ.2 α ▸ (Ψ α).2
  contMDiff_toMap := hΨ.1.congr fun α ↦ totalSpace_mk_eq_of_proj_eq (hΨ.2 α)

theorem BundleMapOverId.coe_ofMap (Ψ : CotangentBundle I Q → CotangentBundle I Q)
    (hΨ : IsBundleMapOverId I Ψ) : (BundleMapOverId.ofMap Ψ hΨ : CotangentBundle I Q → _) = Ψ :=
  funext fun α ↦ totalSpace_mk_eq_of_proj_eq (hΨ.2 α)

theorem BundleMapOverId.ofMap_apply (Ψ : CotangentBundle I Q → CotangentBundle I Q)
    (hΨ : IsBundleMapOverId I Ψ) (α : CotangentBundle I Q) :
    BundleMapOverId.ofMap Ψ hΨ α = Ψ α :=
  totalSpace_mk_eq_of_proj_eq (hΨ.2 α)

/-- Zero bundle map over the identity (sending every covector to `0` in the same fiber). -/
instance instZeroBundleMapOverId : Zero (BundleMapOverId I Q) where
  zero :=
    { fiberMap := fun _ ↦ 0
      contMDiff_toMap := by
        exact (Bundle.contMDiff_zeroSection ℝ (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ)).comp
          (Bundle.contMDiff_proj (fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ)) }

@[simp]
theorem BundleMapOverId.zero_fiberMap (α : CotangentBundle I Q) :
    (0 : BundleMapOverId I Q).fiberMap α = 0 := by rfl

/-- Fiberwise sum of two bundle maps over the identity. -/
instance instAddBundleMapOverId : Add (BundleMapOverId I Q) where
  add Ψ₁ Ψ₂ :=
    { fiberMap := fun α ↦ Ψ₁.fiberMap α + Ψ₂.fiberMap α
      contMDiff_toMap := by exact contMDiff_mk_add Ψ₁.contMDiff Ψ₂.contMDiff }

@[simp]
theorem BundleMapOverId.add_fiberMap (Ψ₁ Ψ₂ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    (Ψ₁ + Ψ₂).fiberMap α = Ψ₁.fiberMap α + Ψ₂.fiberMap α := by rfl

/-- Fiberwise real scalar multiplication of a bundle map over the identity. -/
instance instSMulRealBundleMapOverId : SMul ℝ (BundleMapOverId I Q) where
  smul c Ψ :=
    { fiberMap := fun α ↦ c • Ψ.fiberMap α
      contMDiff_toMap := by exact contMDiff_mk_smul c Ψ.contMDiff }

@[simp]
theorem BundleMapOverId.smul_fiberMap (c : ℝ) (Ψ : BundleMapOverId I Q)
    (α : CotangentBundle I Q) : (c • Ψ).fiberMap α = c • Ψ.fiberMap α := by rfl

/-- Fiberwise negation of a bundle map over the identity. -/
instance instNegBundleMapOverId : Neg (BundleMapOverId I Q) where
  neg Ψ :=
    { fiberMap := fun α ↦ -Ψ.fiberMap α
      contMDiff_toMap := by
        exact (contMDiff_mk_smul (-1 : ℝ) Ψ.contMDiff).congr fun α ↦
          congrArg (TotalSpace.mk' (E →L[ℝ] ℝ) α.proj) (neg_one_smul ℝ (Ψ.fiberMap α)).symm }

@[simp]
theorem BundleMapOverId.neg_fiberMap (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    (-Ψ).fiberMap α = -Ψ.fiberMap α := by rfl

/-- Fiberwise difference of two bundle maps over the identity. -/
instance instSubBundleMapOverId : Sub (BundleMapOverId I Q) where
  sub Ψ₁ Ψ₂ := Ψ₁ + -Ψ₂

@[simp]
theorem BundleMapOverId.sub_fiberMap (Ψ₁ Ψ₂ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    (Ψ₁ - Ψ₂).fiberMap α = Ψ₁.fiberMap α - Ψ₂.fiberMap α :=
  (sub_eq_add_neg (Ψ₁.fiberMap α) (Ψ₂.fiberMap α)).symm

/-- Fiberwise additive commutative group structure on `BundleMapOverId I Q`. -/
instance instAddCommGroupBundleMapOverId : AddCommGroup (BundleMapOverId I Q) where
  add_assoc _ _ _ := BundleMapOverId.ext <| funext fun _ ↦ add_assoc _ _ _
  zero_add _ := BundleMapOverId.ext <| funext fun _ ↦ zero_add _
  add_zero _ := BundleMapOverId.ext <| funext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel _ := BundleMapOverId.ext <| funext fun _ ↦ neg_add_cancel _
  add_comm _ _ := BundleMapOverId.ext <| funext fun _ ↦ add_comm _ _

/-- Fiberwise real vector space structure on `BundleMapOverId I Q`. -/
instance instModuleRealBundleMapOverId : Module ℝ (BundleMapOverId I Q) where
  one_smul _ := BundleMapOverId.ext <| funext fun _ ↦ one_smul ℝ _
  mul_smul _ _ _ := BundleMapOverId.ext <| funext fun _ ↦ mul_smul _ _ _
  smul_zero _ := BundleMapOverId.ext <| funext fun _ ↦ smul_zero _
  smul_add _ _ _ := BundleMapOverId.ext <| funext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := BundleMapOverId.ext <| funext fun _ ↦ add_smul _ _ _
  zero_smul _ := BundleMapOverId.ext <| funext fun _ ↦ zero_smul ℝ _

/-- Identity bundle map `id : T*Q → T*Q` as a `BundleMapOverId`. -/
def BundleMapOverId.idMap : BundleMapOverId I Q where
  fiberMap α := α.2
  contMDiff_toMap := contMDiff_id

@[simp]
theorem BundleMapOverId.idMap_fiberMap (α : CotangentBundle I Q) :
    (BundleMapOverId.idMap (I := I) (Q := Q)).fiberMap α = α.2 := by rfl

theorem BundleMapOverId.coe_idMap :
    ((BundleMapOverId.idMap (I := I) (Q := Q)) : CotangentBundle I Q → _) = id := by rfl

@[simp]
theorem BundleMapOverId.sum_fiberMap {ι : Type*} (s : Finset ι) (F : ι → BundleMapOverId I Q)
    (α : CotangentBundle I Q) :
    (∑ i ∈ s, F i).fiberMap α = ∑ i ∈ s, (F i).fiberMap α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, BundleMapOverId.add_fiberMap, ih, Finset.sum_insert hi]

end BundleMaps

/-! ### Semi-basic 1-forms, pulled-back forms, and fouling maps -/

section SymplecticAndFouling

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

/-- A smooth `1`-form `Θ` on `T*Q` is semi-basic if it vanishes on every vertical tangent vector
`X ∈ ker(T_α π_Q)`. -/
def IsSemiBasicOneForm
    (Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1) : Prop :=
  ∀ (α : CotangentBundle I Q) (X : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α),
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α X = 0 → Θ.1 α ![X] = 0

theorem isSemiBasicOneForm_def
    (Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1) :
    IsSemiBasicOneForm Θ =
      ∀ (α : CotangentBundle I Q) (X : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α),
        mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α X = 0 → Θ.1 α ![X] = 0 := by rfl

@[simp]
theorem isSemiBasicOneForm_iff
    (Θ : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1) :
    IsSemiBasicOneForm Θ ↔
      ∀ (α : CotangentBundle I Q) (X : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α),
        mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α X = 0 → Θ.1 α ![X] = 0 := by rfl

/-- Pullback `Ψ* Θ_Q` of the canonical Liouville `1`-form along a bundle map `Ψ` over the
identity. -/
def pulledBackLiouvilleForm (Ψ : BundleMapOverId I Q) :
    SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 :=
  SmoothForm.mpullback Ψ Ψ.contMDiff (CotangentBundle.liouvilleForm I Q)

theorem pulledBackLiouvilleForm_def (Ψ : BundleMapOverId I Q) :
    pulledBackLiouvilleForm Ψ =
      SmoothForm.mpullback Ψ Ψ.contMDiff (CotangentBundle.liouvilleForm I Q) := by rfl

/-- Pullback `ω_Ψ = Ψ* ω_Q` of the canonical symplectic `2`-form along a bundle map `Ψ` over the
identity. -/
def pulledBackSymplecticForm (Ψ : BundleMapOverId I Q) :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) :=
  SmoothForm.mpullback Ψ Ψ.contMDiff (CotangentBundle.symplecticForm I Q)

theorem pulledBackSymplecticForm_def (Ψ : BundleMapOverId I Q) :
    pulledBackSymplecticForm Ψ =
      SmoothForm.mpullback Ψ Ψ.contMDiff (CotangentBundle.symplecticForm I Q) := by rfl

/-- The pulled-back two-form `ω_Ψ = Ψ* ω_Q` is closed. -/
theorem isClosed_pulledBackSymplecticForm (Ψ : BundleMapOverId I Q) :
    (pulledBackSymplecticForm Ψ).IsClosed :=
  (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isClosed.mpullback Ψ Ψ.contMDiff

section FiniteDimSymplectic

variable [FiniteDimensional ℝ E]

/-- Smooth Hamiltonian vector field `X_H ∈ 𝔛(T*Q)` associated with a smooth Hamiltonian function
`H ∈ C^∞(T*Q)` via `i_{X_H} ω_Q = dH`. -/
def hamiltonianSection
    (H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯) :
    Cₛ^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ); E × (E →L[ℝ] ℝ),
      (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) : CotangentBundle I Q → Type _)⟯ :=
  ⟨(CotangentBundle.symplecticForm I Q).hamiltonianVectorField H,
    (CotangentBundle.isSymplectic_symplecticForm (I := I)
      (M := Q)).isNondegenerate.contMDiff_hamiltonianVectorField le_rfl
      (H.contMDiff.of_le (by simp))⟩

@[simp]
theorem hamiltonianSection_apply
    (H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯) (α : CotangentBundle I Q) :
    hamiltonianSection H α =
      (CotangentBundle.symplecticForm I Q).hamiltonianVectorField H α := by rfl

/-- A smooth bundle map `Ψ : T*Q → T*Q` over the identity is a fouling map for a smooth
Hamiltonian `H ∈ C^∞(T*Q)` if `L_{X_H} ω_Ψ = 0`, where `ω_Ψ = Ψ* ω_Q`. -/
def IsFoulingMap (H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯)
    (Ψ : BundleMapOverId I Q) : Prop :=
  SmoothForm.lieDeriv (hamiltonianSection H) (pulledBackSymplecticForm Ψ) = 0

theorem isFoulingMap_def (H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯)
    (Ψ : BundleMapOverId I Q) :
    IsFoulingMap H Ψ =
      (SmoothForm.lieDeriv (hamiltonianSection H) (pulledBackSymplecticForm Ψ) = 0) := by rfl

@[simp]
theorem isFoulingMap_iff (H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯)
    (Ψ : BundleMapOverId I Q) :
    IsFoulingMap H Ψ ↔
      SmoothForm.lieDeriv (hamiltonianSection H) (pulledBackSymplecticForm Ψ) = 0 := by rfl

/-- Since `ω_Ψ = Ψ* ω_Q` is closed, Cartan's formula yields `L_{X_H} ω_Ψ = d(i_{X_H} ω_Ψ)`, so `Ψ`
is a fouling map for `H` if and only if `d(i_{X_H} ω_Ψ) = 0`. -/
theorem isFoulingMap_iff_mextDeriv_interior_eq_zero
    (H : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯) (Ψ : BundleMapOverId I Q) :
    IsFoulingMap H Ψ ↔
      mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
        ((pulledBackSymplecticForm Ψ).interior (hamiltonianSection H)) = 0 := by
  rw [isFoulingMap_iff,
    SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed (hamiltonianSection H)
      (isClosed_pulledBackSymplecticForm Ψ)]

end FiniteDimSymplectic

end SymplecticAndFouling

/-! ### Smooth `(1, 1)`-tensor fields on a manifold, Lie invariance, and trace -/

/-- Smooth `(1, 1)`-tensor field `T : T*M → T*M` on a manifold `M`, acting fiberwise continuously
and linearly on `T_x*M` and carrying smooth `1`-forms to smooth `1`-forms. -/
@[ext]
structure CotangentEndField {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (JM : ModelWithCorners ℝ EM HM) (M : Type*) [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold JM ∞ M] where
  /-- Pointwise continuous linear endomorphism `T_x : T_x*M →L[ℝ] T_x*M`. -/
  toFun : (x : M) → (TangentSpace JM x →L[ℝ] ℝ) →L[ℝ] (TangentSpace JM x →L[ℝ] ℝ)
  /-- Smoothness of `x ↦ T_x(α_x)` in `T*M` for every smooth `1`-form `α ∈ Ω¹(M)`. -/
  contMDiff_act : ∀ α : SmoothForm JM M ℝ 1,
    ContMDiff JM (JM.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (EM →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace JM y →L[ℝ] ℝ) x
        (toFun x (SmoothForm.degreeOneEquiv α x)))

section CotangentEndFields

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold JM ∞ M]

/-- Coercion of a `CotangentEndField` to its pointwise endomorphism family. -/
instance instCoeFunCotangentEndField :
    CoeFun (CotangentEndField JM M)
      (fun _ ↦ (x : M) → (TangentSpace JM x →L[ℝ] ℝ) →L[ℝ] (TangentSpace JM x →L[ℝ] ℝ)) where
  coe := CotangentEndField.toFun

/-- Action of a smooth `(1, 1)`-tensor field `T : T*M → T*M` on smooth `1`-forms `Ω¹(M)`. -/
def actOneForm (T : CotangentEndField JM M) :
    SmoothForm JM M ℝ 1 →ₗ[ℝ] SmoothForm JM M ℝ 1 where
  toFun α := SmoothForm.degreeOneEquiv.symm
    ⟨fun x ↦ T x (SmoothForm.degreeOneEquiv α x), T.contMDiff_act α⟩
  map_add' α β := by
    apply SmoothForm.degreeOneEquiv.injective
    ext x v
    simp only [SmoothForm.degreeOneEquiv.apply_symm_apply, map_add]
    exact congrArg (· v) (map_add (T x) (SmoothForm.degreeOneEquiv α x)
      (SmoothForm.degreeOneEquiv β x))
  map_smul' c α := by
    apply SmoothForm.degreeOneEquiv.injective
    ext x v
    simp only [SmoothForm.degreeOneEquiv.apply_symm_apply, map_smul, RingHom.id_apply]
    exact congrArg (· v) (map_smul (T x) c (SmoothForm.degreeOneEquiv α x))

@[simp]
theorem degreeOneEquiv_actOneForm (T : CotangentEndField JM M) (α : SmoothForm JM M ℝ 1)
    (x : M) :
    SmoothForm.degreeOneEquiv (actOneForm T α) x = T x (SmoothForm.degreeOneEquiv α x) := by
  simp only [actOneForm, LinearMap.coe_mk, AddHom.coe_mk,
    SmoothForm.degreeOneEquiv.apply_symm_apply]
  rfl

@[simp]
theorem actOneForm_apply (T : CotangentEndField JM M) (α : SmoothForm JM M ℝ 1) (x : M)
    (v : TangentSpace JM x) :
    (actOneForm T α).1 x ![v] = T x (SmoothForm.degreeOneEquiv α x) v := by
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, degreeOneEquiv_actOneForm]

/-- Identity `(1, 1)`-tensor field `id : T*M → T*M`. -/
def cotangentEndId : CotangentEndField JM M where
  toFun x := ContinuousLinearMap.id ℝ (TangentSpace JM x →L[ℝ] ℝ)
  contMDiff_act α := (SmoothForm.degreeOneEquiv α).contMDiff

@[simp]
theorem cotangentEndId_apply (x : M) :
    cotangentEndId (JM := JM) (M := M) x =
      ContinuousLinearMap.id ℝ (TangentSpace JM x →L[ℝ] ℝ) := by rfl

/-- Composition `S ∘ T` of two smooth `(1, 1)`-tensor fields on `M`. -/
def CotangentEndField.comp (S T : CotangentEndField JM M) : CotangentEndField JM M where
  toFun x := (S x).comp (T x)
  contMDiff_act α := by
    simpa only [ContinuousLinearMap.comp_apply, degreeOneEquiv_actOneForm] using
      S.contMDiff_act (actOneForm T α)

@[simp]
theorem CotangentEndField.comp_apply (S T : CotangentEndField JM M) (x : M) :
    S.comp T x = (S x).comp (T x) := by rfl

/-- Iterated composition power `T^l = T ∘ ⋯ ∘ T` of a `(1, 1)`-tensor field `T : T*M → T*M`. -/
def cotangentEndPow (T : CotangentEndField JM M) : ℕ → CotangentEndField JM M
  | 0 => cotangentEndId
  | l + 1 => T.comp (cotangentEndPow T l)

@[simp]
theorem cotangentEndPow_zero (T : CotangentEndField JM M) :
    cotangentEndPow T 0 = cotangentEndId := by rfl

@[simp]
theorem cotangentEndPow_succ (T : CotangentEndField JM M) (l : ℕ) :
    cotangentEndPow T (l + 1) = T.comp (cotangentEndPow T l) := by rfl

theorem cotangentEndPow_one_apply (T : CotangentEndField JM M) (x : M) :
    cotangentEndPow T 1 x = T x := by
  ext α v
  simp [cotangentEndPow]

/-- Lie derivative operator `(L_X T)(α) = L_X (T α) - T (L_X α)` on `1`-forms along `X ∈ 𝔛(M)`. -/
def lieDerivEndAction (X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯)
    (T : CotangentEndField JM M) : SmoothForm JM M ℝ 1 →ₗ[ℝ] SmoothForm JM M ℝ 1 :=
  SmoothForm.lieDeriv X ∘ₗ actOneForm T - actOneForm T ∘ₗ SmoothForm.lieDeriv X

@[simp]
theorem lieDerivEndAction_apply (X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯)
    (T : CotangentEndField JM M) (α : SmoothForm JM M ℝ 1) :
    lieDerivEndAction X T α =
      SmoothForm.lieDeriv X (actOneForm T α) - actOneForm T (SmoothForm.lieDeriv X α) := by rfl

/-- Vanishing of the Lie derivative `L_X T = 0` of a `(1, 1)`-tensor field `T : T*M → T*M` along a
smooth vector field `X ∈ 𝔛(M)`, i.e. `L_X ∘ T = T ∘ L_X` on `Ω¹(M)`. -/
def IsLieDerivZeroEnd (X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯)
    (T : CotangentEndField JM M) : Prop :=
  lieDerivEndAction X T = 0

theorem isLieDerivZeroEnd_def (X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯)
    (T : CotangentEndField JM M) :
    IsLieDerivZeroEnd X T = (lieDerivEndAction X T = 0) := by rfl

@[simp]
theorem isLieDerivZeroEnd_iff (X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯)
    (T : CotangentEndField JM M) :
    IsLieDerivZeroEnd X T ↔
      ∀ α : SmoothForm JM M ℝ 1,
        SmoothForm.lieDeriv X (actOneForm T α) = actOneForm T (SmoothForm.lieDeriv X α) := by
  rw [IsLieDerivZeroEnd, LinearMap.ext_iff]
  exact forall_congr' fun α ↦ sub_eq_zero

/-- Pointwise trace `x ↦ Tr(T_x)` of a `(1, 1)`-tensor field `T : T*M → T*M`. -/
def traceCotangentEnd (T : CotangentEndField JM M) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace JM x →L[ℝ] ℝ) (T x).toLinearMap

theorem traceCotangentEnd_def (T : CotangentEndField JM M) (x : M) :
    traceCotangentEnd T x = LinearMap.trace ℝ (TangentSpace JM x →L[ℝ] ℝ) (T x).toLinearMap := by
  rfl

end CotangentEndFields

/-! ### Basic, fiberwise linear, and dual-metric operations -/

section BasicLinearAndDualMetric

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

omit [IsManifold I ∞ Q] in
private theorem contMDiffAt_trivial_snd {EX HX X : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    [TopologicalSpace X] [ChartedSpace HX X] {b : X → Q} {f : X → ℝ} {x : X}
    (h : ContMDiffAt IX (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : X ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial Q ℝ) (b z) (f z)) x) :
    ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ f x :=
  ((Bundle.contMDiffAt_totalSpace_iff.mp h).2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ by simp [Trivial.fiberBundle_trivializationAt'])

/-- Basic function `f ∘ π_Q ∈ C^∞(T*Q)` lifted from `f ∈ C^∞(Q)`. -/
def basicFunction (f : C^∞⟮I, Q; ℝ⟯) :
    C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯ :=
  ⟨fun α ↦ f α.proj, f.contMDiff.comp (Bundle.contMDiff_proj _)⟩

@[simp]
theorem basicFunction_apply (f : C^∞⟮I, Q; ℝ⟯) (α : CotangentBundle I Q) :
    basicFunction f α = f α.proj := by rfl

/-- Fiberwise linear function `Y^ℓ ∈ C^∞(T*Q)` induced by a smooth vector field `Y ∈ 𝔛(Q)` via
`Y^ℓ(α) = α(Y(π_Q(α)))`. -/
def linearFunction (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯ :=
  ⟨fun α ↦ α.2 (Y α.proj), fun α ↦ by
    have hid : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun z : CotangentBundle I Q ↦
          TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) z.proj z.2)
        α := contMDiffAt_id
    have hY : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun z : CotangentBundle I Q ↦
          TotalSpace.mk' E (E := TangentSpace I) z.proj (Y z.proj)) α :=
      (Y.contMDiff α.proj).comp α (Bundle.contMDiff_proj _ α)
    exact contMDiffAt_trivial_snd (hid.clm_bundle_apply (E₂ := Bundle.Trivial Q ℝ) hY)⟩

@[simp]
theorem linearFunction_apply (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
    (α : CotangentBundle I Q) : linearFunction Y α = α.2 (Y α.proj) := by rfl

/-- Dual metric `g*_q(α, β) = β(#_g α)` on the cotangent fiber `T_q*Q` induced by a
semi-Riemannian metric `g` on `Q`. -/
def dualMetric (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (q : Q)
    (α β : TangentSpace I q →L[ℝ] ℝ) : ℝ :=
  β ((g q).inverse α)

theorem dualMetric_def (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (q : Q)
    (α β : TangentSpace I q →L[ℝ] ℝ) :
    dualMetric g q α β = β ((g q).inverse α) := by rfl

end BasicLinearAndDualMetric

/-! ### Induced `(1, 1)`-operator `L_Ψ = ♭_{ω_Ψ} ∘ #_{ω_Q}` and mechanical Hamiltonians -/

section FoulingOperatorAndMechanical

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q]

/-- The `(1, 1)`-tensor field `L_Ψ = ♭_{ω_Ψ} ∘ #_{ω_Q} : T*(T*Q) → T*(T*Q)` induced by a bundle
map `Ψ : T*Q → T*Q` over the identity. -/
def foulingOperator (Ψ : BundleMapOverId I Q) :
    CotangentEndField (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) where
  toFun α := ((pulledBackSymplecticForm Ψ).flat α).comp
    (((CotangentBundle.symplecticForm I Q).flat α).inverse)
  contMDiff_act η := by
    have hη := (SmoothForm.degreeOneEquiv
      ((pulledBackSymplecticForm Ψ).interiorₗ
        ((CotangentBundle.isSymplectic_symplecticForm (I := I)
          (M := Q)).isNondegenerate.interiorEquiv.symm η))).contMDiff
    refine hη.congr fun α ↦ ?_
    congr 1
    rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, ContinuousLinearMap.comp_apply,
      SmoothTwoForm.IsNondegenerate.interiorEquiv_symm_apply]

@[simp]
theorem foulingOperator_apply (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    foulingOperator Ψ α =
      ((pulledBackSymplecticForm Ψ).flat α).comp
        (((CotangentBundle.symplecticForm I Q).flat α).inverse) := by rfl

/-- On smooth `1`-forms on `T*Q`, `L_Ψ` acts as `♭_{ω_Ψ} ∘ #_{ω_Q}`
(`interiorₗ` composed with `interiorEquiv.symm`). -/
theorem actOneForm_foulingOperator (Ψ : BundleMapOverId I Q)
    (η : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1) :
    actOneForm (foulingOperator Ψ) η =
      (pulledBackSymplecticForm Ψ).interiorₗ
        ((CotangentBundle.isSymplectic_symplecticForm (I := I)
          (M := Q)).isNondegenerate.interiorEquiv.symm η) := by
  apply SmoothForm.degreeOneEquiv.injective
  ext α v
  rw [degreeOneEquiv_actOneForm, SmoothTwoForm.degreeOneEquiv_interiorₗ, foulingOperator_apply,
    ContinuousLinearMap.comp_apply, SmoothTwoForm.IsNondegenerate.interiorEquiv_symm_apply]

/-- In terms of `g.sharp`, `dualMetric g q α β = β (g.sharp q α)`. -/
theorem dualMetric_eq_sharp (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (q : Q)
    (α β : TangentSpace I q →L[ℝ] ℝ) :
    dualMetric g q α β = β (g.sharp q α) := by
  rw [dualMetric_def, g.inverse_apply]

/-- Symmetry `g*_q(α, β) = g*_q(β, α)` of the dual metric. -/
theorem dualMetric_symm (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (q : Q)
    (α β : TangentSpace I q →L[ℝ] ℝ) :
    dualMetric g q α β = dualMetric g q β α := by
  rw [dualMetric_def, dualMetric_def]
  have hβ : g q ((g q).inverse β) = β := (g.isInvertible q).self_apply_inverse β
  have hα : g q ((g q).inverse α) = α := (g.isInvertible q).self_apply_inverse α
  calc β ((g q).inverse α)
      = g q ((g q).inverse β) ((g q).inverse α) := by rw [hβ]
    _ = g q ((g q).inverse α) ((g q).inverse β) := g.apply_comm q _ _
    _ = α ((g q).inverse β) := by rw [hα]

@[simp]
theorem dualMetric_metric_apply (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (q : Q) (v w : TangentSpace I q) :
    dualMetric g q (g q v) (g q w) = g q v w := by
  rw [dualMetric_def, (g.isInvertible q).inverse_apply_self, g.apply_comm]

/-- Kinetic energy function `K(α_q) = (g*)^{hom}(α_q) = (1 / 2) g*_q(α_q, α_q)` on `T*Q` induced
by a semi-Riemannian metric `g` on `Q`. -/
def kineticEnergy (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) :
    C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯ :=
  ⟨fun α ↦ (2⁻¹ : ℝ) * dualMetric g α.proj α.2 α.2, fun α ↦ by
    have hid : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun z : CotangentBundle I Q ↦
          TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) z.proj z.2)
        α := contMDiffAt_id
    have hsharp : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun z : CotangentBundle I Q ↦
          TotalSpace.mk' E (E := TangentSpace I) z.proj ((g z.proj).inverse z.2)) α :=
      (g.contMDiff_inverse.contMDiffAt.comp α
        (Bundle.contMDiff_proj _ α)).clm_bundle_apply hid
    have hpair : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : CotangentBundle I Q ↦ dualMetric g z.proj z.2 z.2) α :=
      contMDiffAt_trivial_snd (hid.clm_bundle_apply (E₂ := Bundle.Trivial Q ℝ) hsharp)
    exact contMDiffAt_const.mul hpair⟩

@[simp]
theorem kineticEnergy_apply (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (α : CotangentBundle I Q) :
    kineticEnergy g α = (2⁻¹ : ℝ) * dualMetric g α.proj α.2 α.2 := by rfl

/-- Mechanical Hamiltonian function `H = (g*)^{hom} + V ∘ π_Q ∈ C^∞(T*Q)` on a semi-Riemannian
manifold `(Q, g)` with potential `V ∈ C^∞(Q)`. -/
def mechanicalHamiltonian (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (V : C^∞⟮I, Q; ℝ⟯) :
    C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯ :=
  kineticEnergy g + basicFunction V

theorem mechanicalHamiltonian_def (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (V : C^∞⟮I, Q; ℝ⟯) :
    mechanicalHamiltonian g V = kineticEnergy g + basicFunction V := by rfl

@[simp]
theorem mechanicalHamiltonian_apply (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (V : C^∞⟮I, Q; ℝ⟯) (α : CotangentBundle I Q) :
    mechanicalHamiltonian g V α =
      (2⁻¹ : ℝ) * dualMetric g α.proj α.2 α.2 + V α.proj := by rfl

@[simp]
theorem mechanicalHamiltonian_zero_potential
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) :
    mechanicalHamiltonian g 0 = kineticEnergy g := by
  ext α
  simp

end FoulingOperatorAndMechanical

end Papers.arxiv_2607_17407
