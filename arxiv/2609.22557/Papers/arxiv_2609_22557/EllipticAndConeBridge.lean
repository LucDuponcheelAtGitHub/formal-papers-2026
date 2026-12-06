module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22557.CurveNormalization
public import Papers.arxiv_2609_22557.HyperellipticSetup
public import Papers.arxiv_2609_22557.ProjectiveModelBridge
public import Papers.arxiv_2609_22557.SingularCurves

import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Category.TopCat.Basic
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Regular
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.FieldTheory.FunctionField.Consequences.StrongApproximation
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Image-Curve Local Ring, Gorenstein, and Affine Engine

Shared local-ring, branch, smoothness, non-split node, Gorenstein conductor, and hyperelliptic
affine-ring infrastructure supporting the modified elliptic projection and Rosa–Stöhr cone model
constructions in `Papers.arxiv_2609_22557.EllipticAndCone`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace Papers.arxiv_2609_22557

universe u u₂

/-! ### Section 1: Local Conductor and Gorenstein Points -/

section Gorenstein

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- The local conductor ideal `𝔠_Q = (𝒪_{X,Q} : 𝒪̃_Q)` as a `k`-submodule of
`integralClosureLocal k X Q`. -/
def conductorSubmodule [IsIntegral X] (Q : CodimensionOnePoint X) :
    Submodule k (integralClosureLocal k X Q) where
  carrier := {a | ∀ b : integralClosureLocal k X Q,
    (a.1 * b.1 : X.functionField) ∈ localSubring k X Q}
  zero_mem' := fun b ↦ by
    change (0 : X.functionField) * b.1 ∈ localSubring k X Q
    rw [zero_mul]; exact zero_mem _
  add_mem' := fun {a₁ a₂} ha₁ ha₂ b ↦ by
    change (a₁.1 + a₂.1) * b.1 ∈ localSubring k X Q
    rw [add_mul]; exact add_mem (ha₁ b) (ha₂ b)
  smul_mem' := fun c {a} ha b ↦ by
    change (c • a.1) * b.1 ∈ localSubring k X Q
    rw [smul_mul_assoc]; exact (localSubring k X Q).smul_mem (ha b) c

theorem mem_conductorSubmodule_iff [IsIntegral X] (Q : CodimensionOnePoint X)
    (a : integralClosureLocal k X Q) :
    a ∈ conductorSubmodule k X Q ↔
      ∀ b : integralClosureLocal k X Q, (a.1 * b.1 : X.functionField) ∈ localSubring k X Q :=
  Iff.rfl

/-- A codimension-one point `Q` of an integral curve `X` over `k` is **Gorenstein** when its
local conductor satisfies the Rosenlicht–Serre symmetry `dim_k(𝒪̃_Q / 𝔠_Q) = 2 δ_Q`. -/
def IsGorensteinPoint [IsIntegral X] (Q : CodimensionOnePoint X) : Prop :=
  Module.finrank k ((integralClosureLocal k X Q) ⧸ conductorSubmodule k X Q) =
    2 * singularityDegree k X Q

theorem isGorensteinPoint_iff [IsIntegral X] (Q : CodimensionOnePoint X) :
    IsGorensteinPoint k X Q ↔
      Module.finrank k ((integralClosureLocal k X Q) ⧸ conductorSubmodule k X Q) =
        2 * singularityDegree k X Q :=
  Iff.rfl

/-- Every smooth point (`δ_Q = 0`) is Gorenstein (`𝔠_Q = 𝒪̃_Q`). -/
theorem isGorensteinPoint_of_singularityDegree_eq_zero [X.IsCurveOver k] (Q : CodimensionOnePoint X)
    (h0 : singularityDegree k X Q = 0) : IsGorensteinPoint k X Q := by
  rw [isGorensteinPoint_iff, h0, mul_zero]
  have htop : conductorSubmodule k X Q = ⊤ := eq_top_iff.mpr fun a _ b ↦ by
    rw [(singularityDegree_eq_zero_iff Q).mp h0]; exact mul_mem a.2 b.2
  have : Subsingleton ((integralClosureLocal k X Q) ⧸ conductorSubmodule k X Q) := by
    rw [htop]; infer_instance
  exact Module.finrank_zero_of_subsingleton

end Gorenstein

/-! ### Section 2: Birational Chart Bridge on `imageCurve` -/

/-- A projective coordinate tuple `s : Fin (n + 1) → F` has a birational chart at index `i₀` when
`s i₀ ≠ 0` and the affine ratios `s j / s i₀` generate `F` over `k`. -/
def IsBirationalChart {k F : Type u} [Field k] [Field F] [Algebra k F]
    {n : ℕ} (s : Fin (n + 1) → F) (i₀ : Fin (n + 1)) : Prop :=
  s i₀ ≠ 0 ∧ IntermediateField.adjoin k
    (Set.range fun j : Fin n ↦ s (i₀.succAbove j) / s i₀) = ⊤

theorem isBirationalChart_iff {k F : Type u} [Field k] [Field F] [Algebra k F]
    {n : ℕ} (s : Fin (n + 1) → F) (i₀ : Fin (n + 1)) :
    IsBirationalChart (k := k) s i₀ ↔
      s i₀ ≠ 0 ∧ IntermediateField.adjoin k
        (Set.range fun j : Fin n ↦ s (i₀.succAbove j) / s i₀) = ⊤ :=
  Iff.rfl

namespace IsBirationalChart

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  {n : ℕ} {s : Fin (n + 1) → F} {i₀ : Fin (n + 1)}

theorem hs₀ (h : IsBirationalChart (k := k) s i₀) : s i₀ ≠ 0 := h.1

theorem hbir (h : IsBirationalChart (k := k) s i₀) :
    IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i₀.succAbove j) / s i₀) = ⊤ := h.2

variable (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)

/-- The function-field isomorphism `k(imageCurve) ≃ₐ[k] F`. -/
abbrev eC (h : IsBirationalChart (k := k) s i₀) :
    (imageCurve hF hx hxt s i₀).functionField ≃ₐ[k] F :=
  imageCurveFunctionFieldEquiv hF hx hxt s h.hs₀ h.hs₀ h.hbir

theorem isCurveOver (h : IsBirationalChart (k := k) s i₀) :
    (imageCurve hF hx hxt s i₀).IsCurveOver k :=
  isCurveOver_imageCurve hF hx hxt s h.1 h.1 h.2

theorem isRegular_twoChart : IsRegular (twoChartModel hF hx) :=
  have : IsNoetherian (twoChartModel hF hx) := twoChartModel.isNoetherian
  ⟨twoChartModel.isRegularLocalRing_stalk⟩

theorem bijective_ff (h : IsBirationalChart (k := k) s i₀) :
    Function.Bijective (toImageCurve hF hx hxt s i₀).functionFieldMap := by
  let eX := twoChartModel.functionFieldEquiv (hF := hF) (hx := hx) hxt
  have hcomp : ⇑(toImageCurve hF hx hxt s i₀).functionFieldMap =
      ⇑((h.eC hF hx hxt).trans eX.symm) :=
    funext fun a ↦ eX.injective (by
      rw [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, eC, imageCurveFunctionFieldEquiv_apply,
        imageCurveFunctionFieldHom_apply,
        (toImageCurve hF hx hxt s i₀).functionFieldAlgHom_apply k])
  rw [hcomp]; exact ((h.eC hF hx hxt).trans eX.symm).bijective

theorem isoNorm_comp (h : IsBirationalChart (k := k) s i₀) :
    let _ : (imageCurve hF hx hxt s i₀).IsCurveOver k := h.isCurveOver hF hx hxt
    ((twoChartModelIsoNormalization hF hx hxt s h.hs₀ h.hs₀ h.hbir).trans
        (curveNormalizationIso (imageCurve hF hx hxt s i₀)).symm).hom ≫
        curveNormalizationHom (imageCurve hF hx hxt s i₀) =
      toImageCurve hF hx hxt s i₀ := by
  intro _; dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, show (curveNormalizationIso (imageCurve hF hx hxt s i₀)).inv ≫
      curveNormalizationHom (imageCurve hF hx hxt s i₀) =
      ((imageCurve hF hx hxt s i₀).fromSpecStalk
        (genericPoint (imageCurve hF hx hxt s i₀))).fromNormalization by
    rw [← curveNormalizationIso_hom_fromNormalization _, Iso.inv_hom_id_assoc]]
  exact twoChartModelIsoNormalization_hom_fromNormalization hF hx hxt s h.hs₀ h.hs₀ h.hbir

/-- The codimension-one point of `imageCurve` underlying a place `R` of `F`. -/
def pt (h : IsBirationalChart (k := k) s i₀) (R : Place k F) :
    CodimensionOnePoint (imageCurve hF hx hxt s i₀) :=
  let _ : (imageCurve hF hx hxt s i₀).IsCurveOver k := h.isCurveOver hF hx hxt
  let iso := (twoChartModelIsoNormalization hF hx hxt s h.hs₀ h.hs₀ h.hbir).trans
    (curveNormalizationIso (imageCurve hF hx hxt s i₀)).symm
  let p := (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm R
  ⟨toImageCurve hF hx hxt s i₀ (p : twoChartModel hF hx), by
    rw [← h.isoNorm_comp hF hx hxt, Scheme.Hom.comp_apply]
    exact coheight_curveNormalizationHom_eq_one (k := k) (X := imageCurve hF hx hxt s i₀) _
      ((coheight_eq_of_isOpenImmersion iso.hom).trans p.2)⟩

theorem pt_coe (h : IsBirationalChart (k := k) s i₀) (R : Place k F) :
    (h.pt hF hx hxt R : imageCurve hF hx hxt s i₀) =
      toImageCurve hF hx hxt s i₀
        ((twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm R : _) := by rfl

/-- The local stalk subalgebra of `imageCurve` inside `F` at the image of `R`. -/
def st (h : IsBirationalChart (k := k) s i₀) (R : Place k F) : Subalgebra k F :=
  stalkSubalgebra hF hx hxt s i₀ (h.pt hF hx hxt R : _)

theorem st_def (h : IsBirationalChart (k := k) s i₀) (R : Place k F) :
    h.st hF hx hxt R = stalkSubalgebra hF hx hxt s i₀ (h.pt hF hx hxt R : _) := by rfl

theorem pt_surj (h : IsBirationalChart (k := k) s i₀) :
    Function.Surjective (h.pt hF hx hxt) := fun Q ↦ by
  let _ : (imageCurve hF hx hxt s i₀).IsCurveOver k := h.isCurveOver hF hx hxt
  obtain ⟨p, hp⟩ := surjective_toImageCurve hF hx hxt s i₀ (Q : imageCurve hF hx hxt s i₀)
  have hQne : (Q : imageCurve hF hx hxt s i₀) ≠ genericPoint (imageCurve hF hx hxt s i₀) :=
    (Scheme.coheight_eq_one_iff_ne_genericPoint
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := _)).le).mp Q.2
  have hpne : p ≠ genericPoint (twoChartModel hF hx) := fun h0 ↦
    hQne (by rw [← hp, h0, Scheme.Hom.genericPoint_eq_of_isDominant (toImageCurve hF hx hxt s i₀)])
  refine ⟨twoChartModel.equivPlace (hF := hF) (hx := hx) hxt
    ⟨p, (Scheme.coheight_eq_one_iff_ne_genericPoint
      (twoChartModel.topologicalKrullDim_eq_one hxt).le).mpr hpne⟩, Subtype.ext ?_⟩
  rw [pt_coe, Equiv.symm_apply_apply]; exact hp

theorem mem_stalk_iff (h : IsBirationalChart (k := k) s i₀)
    (Q : CodimensionOnePoint (imageCurve hF hx hxt s i₀))
    (z : (imageCurve hF hx hxt s i₀).functionField) :
    h.eC hF hx hxt z ∈ stalkSubalgebra hF hx hxt s i₀ (Q : imageCurve hF hx hxt s i₀) ↔
      z ∈ localSubring k (imageCurve hF hx hxt s i₀) Q := by
  rw [mem_stalkSubalgebra_iff, mem_localSubring_iff, eC, imageCurveFunctionFieldEquiv_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, imageCurveFunctionFieldHom_injective hF hx hxt s i₀ ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, congrArg _ ha⟩⟩

theorem map_mem_branches (h : IsBirationalChart (k := k) s i₀) (R : Place k F) :
    let _ : (imageCurve hF hx hxt s i₀).IsCurveOver k := h.isCurveOver hF hx hxt
    R.map (h.eC hF hx hxt).symm ∈ branches k (imageCurve hF hx hxt s i₀) (h.pt hF hx hxt R) := by
  intro _; let _ : IsRegular (twoChartModel hF hx) := isRegular_twoChart hF hx
  let _ : IsFinite (toImageCurve hF hx hxt s i₀) :=
    isFinite_toImageCurve hF hx hxt s h.1 h.1 h.2
  let p := (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm R
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk (X := twoChartModel hF hx) p
  let eX := twoChartModel.functionFieldEquiv (hF := hF) (hx := hx) hxt
  let eν := AlgEquiv.ofBijective ((toImageCurve hF hx hxt s i₀).functionFieldAlgHom k)
    (bijective_functionFieldAlgHom (toImageCurve hF hx hxt s i₀) (h.bijective_ff hF hx hxt))
  have heq : R.map (h.eC hF hx hxt).symm = (branchesEquivFiberOfRegularFiniteBirational (k := k)
      (toImageCurve hF hx hxt s i₀) (h.bijective_ff hF hx hxt) (h.pt hF hx hxt R) ⟨p, rfl⟩).1 := by
    rw [branchesEquivFiberOfRegularFiniteBirational_apply]
    have hR : R = ((twoChartModel hF hx).toPlace (k := k) (p : _)).map eX := by
      rw [← twoChartModel.equivPlace_apply hxt p]; exact (Equiv.apply_symm_apply _ R).symm
    conv_lhs => rw [hR, Place.map_map]
    congr 1
    apply AlgEquiv.ext; intro w; apply eν.injective; rw [AlgEquiv.apply_symm_apply]
    apply eX.injective; rw [AlgEquiv.trans_apply]
    change eX ((toImageCurve hF hx hxt s i₀).functionFieldAlgHom k
      ((h.eC hF hx hxt).symm (eX w))) = eX w
    rw [← imageCurveFunctionFieldHom_apply,
      ← imageCurveFunctionFieldEquiv_apply hF hx hxt s h.1 h.1 h.2]
    exact (h.eC hF hx hxt).apply_symm_apply (eX w)
  rw [heq]; exact (branchesEquivFiberOfRegularFiniteBirational (k := k)
    (toImageCurve hF hx hxt s i₀) (h.bijective_ff hF hx hxt) (h.pt hF hx hxt R) ⟨p, rfl⟩).2

theorem branches_eq_singleton (h : IsBirationalChart (k := k) s i₀) (R : Place k F)
    (huni : ∀ R', h.pt hF hx hxt R' = h.pt hF hx hxt R → R' = R) :
    let _ : (imageCurve hF hx hxt s i₀).IsCurveOver k := h.isCurveOver hF hx hxt
    branches k (imageCurve hF hx hxt s i₀) (h.pt hF hx hxt R) =
      {R.map (h.eC hF hx hxt).symm} := by
  intro _; let _ : IsRegular (twoChartModel hF hx) := isRegular_twoChart hF hx
  let _ : IsFinite (toImageCurve hF hx hxt s i₀) :=
    isFinite_toImageCurve hF hx hxt s h.1 h.1 h.2
  let eB := branchesEquivFiberOfRegularFiniteBirational (k := k)
    (toImageCurve hF hx hxt s i₀) (h.bijective_ff hF hx hxt) (h.pt hF hx hxt R)
  have hsub : (branches k (imageCurve hF hx hxt s i₀) (h.pt hF hx hxt R)).Subsingleton :=
    fun B₁ hB₁ B₂ hB₂ ↦ by
      obtain ⟨⟨p₁, hp₁⟩, h₁⟩ := eB.surjective ⟨B₁, hB₁⟩
      obtain ⟨⟨p₂, hp₂⟩, h₂⟩ := eB.surjective ⟨B₂, hB₂⟩
      have hR₁ := huni (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt p₁)
        (Subtype.ext (by rw [pt_coe, Equiv.symm_apply_apply]; exact hp₁))
      have hR₂ := huni (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt p₂)
        (Subtype.ext (by rw [pt_coe, Equiv.symm_apply_apply]; exact hp₂))
      have h12 : (⟨p₁, hp₁⟩ : {p : CodimensionOnePoint _ |
          toImageCurve hF hx hxt s i₀ (p : _) = (h.pt hF hx hxt R : _)}) = ⟨p₂, hp₂⟩ :=
        Subtype.ext ((twoChartModel.equivPlace hxt).injective (hR₁.trans hR₂.symm))
      exact (congrArg Subtype.val h₁).symm.trans
        ((congrArg (fun a ↦ (eB a).1) h12).trans (congrArg Subtype.val h₂))
  exact Set.Subset.antisymm (fun _ hB ↦ hsub hB (h.map_mem_branches hF hx hxt R))
    (Set.singleton_subset_iff.mpr (h.map_mem_branches hF hx hxt R))

theorem val_lt_one_iff (h : IsBirationalChart (k := k) s i₀) {R R' : Place k F}
    (heq : h.pt hF hx hxt R = h.pt hF hx hxt R') {z : F} (hz : z ∈ h.st hF hx hxt R) :
    R.valuation z < 1 ↔ R'.valuation z < 1 := by
  let _ : (imageCurve hF hx hxt s i₀).IsCurveOver k := h.isCurveOver hF hx hxt
  have hw := (h.mem_stalk_iff hF hx hxt (h.pt hF hx hxt R) ((h.eC hF hx hxt).symm z)).mp
    (by rwa [AlgEquiv.apply_symm_apply])
  have h1 := ((mem_branches_iff (h.pt hF hx hxt R) (R.map (h.eC hF hx hxt).symm)).mp
    (h.map_mem_branches hF hx hxt R)).2 _ hw
  have h2 := ((mem_branches_iff (h.pt hF hx hxt R) (R'.map (h.eC hF hx hxt).symm)).mp
    (heq ▸ h.map_mem_branches hF hx hxt R')).2 _ hw
  rw [Place.valuation_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply] at h1 h2
  exact h1.trans h2.symm

theorem inv_mem_st (h : IsBirationalChart (k := k) s i₀) {R : Place k F} {v : F}
    (hv0 : v ≠ 0) (hv : v ∈ h.st hF hx hxt R) (hord : R.ord v = 0) :
    v⁻¹ ∈ h.st hF hx hxt R := by
  let _ : (imageCurve hF hx hxt s i₀).IsCurveOver k := h.isCurveOver hF hx hxt
  have hw := (h.mem_stalk_iff hF hx hxt (h.pt hF hx hxt R) ((h.eC hF hx hxt).symm v)).mp
    (by rwa [AlgEquiv.apply_symm_apply])
  have hdom := ((mem_branches_iff (h.pt hF hx hxt R) (R.map (h.eC hF hx hxt).symm)).mp
    (h.map_mem_branches hF hx hxt R)).2 _ hw
  rw [Place.valuation_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply] at hdom
  obtain ⟨u, hu_eq⟩ := not_not.mp (mt hdom.mpr fun hlt ↦ by
    have := (R.valuation_lt_one_iff_ord_pos hv0).mp hlt; omega)
  have hmul : ((h.eC hF hx hxt).symm v) * u.inv.1 = 1 := by
    have := congrArg Subtype.val u.val_inv; rwa [hu_eq] at this
  have hst := (h.mem_stalk_iff hF hx hxt (h.pt hF hx hxt R) _).mpr
    (((map_inv₀ (h.eC hF hx hxt).symm v).symm ▸ (eq_inv_of_mul_eq_one_right hmul).symm) ▸ u.inv.2)
  rwa [AlgEquiv.apply_symm_apply] at hst

theorem chart_le_st (h : IsBirationalChart (k := k) s i₀) {i : Fin (n + 1)} (hsi : s i ≠ 0)
    {R : Place k F} (hmem : (h.pt hF hx hxt R : imageCurve hF hx hxt s i₀) ∈
      chartOpenOnImageCurve hF hx hxt s i₀ i)
    {a : F} (ha : a ∈ chartSubalgebra (k := k) s i) : a ∈ h.st hF hx hxt R :=
  (mem_stalkSubalgebra_iff_exists_div hF hx hxt s h.1 hsi hmem rfl a).mpr
    ⟨a, ha, 1, one_mem _, one_ne_zero, Place.ord_one R, (div_one a).symm⟩

theorem exists_cond (h : IsBirationalChart (k := k) s i₀) {i : Fin (n + 1)} (hsi : s i ≠ 0)
    (hbiri : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤)
    {R : Place k F} (hmem : (h.pt hF hx hxt R : imageCurve hF hx hxt s i₀) ∈
      chartOpenOnImageCurve hF hx hxt s i₀ i)
    (huni : ∀ R', h.pt hF hx hxt R' = h.pt hF hx hxt R → R' = R) :
    ∃ c : ℕ, ∀ z : F, z ≠ 0 → (c : ℤ) ≤ R.ord z → z ∈ h.st hF hx hxt R :=
  exists_conductor_stalkSubalgebra_of_unibranch hF hx hxt s h.1 hsi hbiri hmem rfl
    fun p' hp' ↦ (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).injective <|
      (huni (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt p')
        (Subtype.ext (by rw [pt_coe, Equiv.symm_apply_apply]; exact hp'))).trans
        (Equiv.apply_symm_apply _ R).symm

theorem st_eq_integers_of_deg1 (h : IsBirationalChart (k := k) s i₀) {i : Fin (n + 1)}
    (hsi : s i ≠ 0)
    (hbiri : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤)
    {R : Place k F} (hdeg1 : R.degree = 1)
    (hmem : (h.pt hF hx hxt R : imageCurve hF hx hxt s i₀) ∈
      chartOpenOnImageCurve hF hx hxt s i₀ i)
    (huni : ∀ R', h.pt hF hx hxt R' = h.pt hF hx hxt R → R' = R)
    {π : F} (hπ_ch : π ∈ chartSubalgebra (k := k) s i) (hπ_ord : R.ord π = 1) :
    ∀ z : F, z ∈ h.st hF hx hxt R ↔ z ∈ R.integers :=
  eq_integers_of_uniformizer_and_residue_surj R (h.st hF hx hxt R)
    (fun _ hr ↦ stalkSubalgebra_le_integers hF hx hxt s i₀ rfl hr)
    (h.exists_cond hF hx hxt hsi hbiri hmem huni)
    (fun w ↦ ⟨algebraMap k F ((R.residueFieldEquivOfDegreeEqOne hdeg1).symm w),
      Subalgebra.algebraMap_mem _ _, by
        rw [show (⟨algebraMap k F _, _⟩ : R.integers) = algebraMap k R.integers _ from
          Subtype.ext rfl, ← Place.algebraMap_residueField,
          ← Place.residueFieldEquivOfDegreeEqOne_apply R hdeg1]
        exact (R.residueFieldEquivOfDegreeEqOne hdeg1).apply_symm_apply w⟩)
    ⟨π, h.chart_le_st hF hx hxt hsi hmem hπ_ch, hπ_ord⟩

theorem st_eq_nonSplit_of_chart (h : IsBirationalChart (k := k) s i₀) {i : Fin (n + 1)}
    (hsi : s i ≠ 0)
    (hbiri : IntermediateField.adjoin k (Set.range fun j : Fin n ↦ s (i.succAbove j) / s i) = ⊤)
    {R : Place k F} (hdeg : R.degree = 2)
    (hmem : (h.pt hF hx hxt R : imageCurve hF hx hxt s i₀) ∈
      chartOpenOnImageCurve hF hx hxt s i₀ i)
    (huni : ∀ R', h.pt hF hx hxt R' = h.pt hF hx hxt R → R' = R)
    (hgen_ge : ∀ j : Fin n, s (i.succAbove j) / s i ≠ 0 → 1 ≤ R.ord (s (i.succAbove j) / s i))
    {u t z' : F} (hu : u ∈ chartSubalgebra (k := k) s i) (huord : R.ord u = 1)
    (ht : t ∈ chartSubalgebra (k := k) s i) (htord : R.ord t = 1)
    (hz' : z' ∈ chartSubalgebra (k := k) s i) (hz't : z' / t ∈ R.integers)
    (hnonrat : IsLocalRing.residue R.integers ⟨z' / t, hz't⟩ ∉
      Set.range (algebraMap k R.ResidueField)) :
    h.st hF hx hxt R = nonSplitNodeSubalgebra R := by
  have hR_le : h.st hF hx hxt R ≤ nonSplitNodeSubalgebra R := fun g hg ↦ by
    obtain ⟨a, ha, b, hb, hb0, hbord, rfl⟩ :=
      (mem_stalkSubalgebra_iff_exists_div hF hx hxt s h.1 hsi hmem rfl g).mp hg
    rw [chartSubalgebra_def] at ha hb
    refine (mem_nonSplitNodeSubalgebra_iff_exists_const R (a / b)).mpr ?_
    exact exists_const_sub_ord_ge_of_generators_ord_ge R (m := 1) le_rfl
      (by rintro _ ⟨j, rfl⟩ h0; exact hgen_ge j h0) ha hb hb0 hbord
  exact eq_constants_add_maxIdeal_of_uniformizers_and_nonrational_ratio R _ hdeg hR_le
    (h.exists_cond hF hx hxt hsi hbiri hmem huni) (h.chart_le_st hF hx hxt hsi hmem hu) huord
    (h.chart_le_st hF hx hxt hsi hmem ht) htord (h.chart_le_st hF hx hxt hsi hmem hz') hz't hnonrat

theorem smooth_of_st_eq_integers (h : IsBirationalChart (k := k) s i₀) (R : Place k F)
    (heq : ∀ z, z ∈ h.st hF hx hxt R ↔ z ∈ R.integers) :
    let _ : (imageCurve hF hx hxt s i₀).IsCurveOver k := h.isCurveOver hF hx hxt
    singularityDegree k (imageCurve hF hx hxt s i₀) (h.pt hF hx hxt R) = 0 := by
  intro _; rw [singularityDegree_eq_zero_iff]
  refine le_antisymm (localSubring_le_integralClosureLocal (h.pt hF hx hxt R)) fun z hz ↦ ?_
  rw [← h.mem_stalk_iff hF hx hxt (h.pt hF hx hxt R) z, ← st_def, heq]
  have hz' := (mem_integralClosureLocal_iff_forall_branches (h.pt hF hx hxt R) z).mp hz _
    (h.map_mem_branches hF hx hxt R)
  rwa [Place.mem_integers_map_iff, AlgEquiv.symm_symm] at hz'

theorem isIso_stalkMap (h : IsBirationalChart (k := k) s i₀) (R : Place k F)
    (heq : ∀ z, z ∈ h.st hF hx hxt R ↔ z ∈ R.integers) :
    IsIso ((toImageCurve hF hx hxt s i₀).stalkMap
      ((twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm R : _)) := by
  let C := imageCurve hF hx hxt s i₀; let ν := toImageCurve hF hx hxt s i₀
  let p := (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm R
  let eX := twoChartModel.functionFieldEquiv (hF := hF) (hx := hx) hxt
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk (X := twoChartModel hF hx) p
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b hab ↦
    IsFractionRing.injective (C.presheaf.stalk (ν (p : _))) C.functionField <|
      ν.functionFieldMap.hom.injective (by
        rw [Scheme.Hom.functionFieldMap_algebraMap_stalk,
          Scheme.Hom.functionFieldMap_algebraMap_stalk, hab]), fun b ↦ ?_⟩
  have hb_int : eX (algebraMap ((twoChartModel hF hx).presheaf.stalk (p : _))
      (twoChartModel hF hx).functionField b) ∈ R.integers :=
    (Equiv.apply_symm_apply _ R : twoChartModel.equivPlace (hF := hF) (hx := hx) hxt p = R) ▸
      (twoChartModel.mem_integers_equivPlace_iff hxt p _).mpr ⟨b, rfl⟩
  obtain ⟨a, ha⟩ := (mem_stalkSubalgebra_iff hF hx hxt s i₀ (ν (p : _)) _).mp ((heq _).mpr hb_int)
  refine ⟨a, IsFractionRing.injective ((twoChartModel hF hx).presheaf.stalk (p : _))
    (twoChartModel hF hx).functionField (eX.injective ?_)⟩
  rw [← Scheme.Hom.functionFieldMap_algebraMap_stalk, ← ν.functionFieldAlgHom_apply k,
    ← imageCurveFunctionFieldHom_apply]; exact ha

/-- At a unibranch point with degree-2 branch `R` and stalk `k + 𝔪_R`, the point is a non-split
singularity (`δ = 1`) and is Gorenstein with conductor `𝔠_Q = 𝔪_R`. -/
theorem isNonSplit_and_gorenstein_of_st_eq (h : IsBirationalChart (k := k) s i₀) (R : Place k F)
    (hdeg : R.degree = 2) (huni : ∀ R', h.pt hF hx hxt R' = h.pt hF hx hxt R → R' = R)
    (heq : h.st hF hx hxt R = nonSplitNodeSubalgebra R) :
    let C := imageCurve hF hx hxt s i₀
    let _ : C.IsCurveOver k := h.isCurveOver hF hx hxt
    let Q := h.pt hF hx hxt R
    IsNonSplitSingularity k C Q ∧ IsGorensteinPoint k C Q ∧
      (∀ a : integralClosureLocal k C Q,
        a ∈ conductorSubmodule k C Q ↔
          h.eC hF hx hxt a.1 = 0 ∨ 1 ≤ R.ord (h.eC hF hx hxt a.1)) := by
  intro C _ Q; let e := h.eC hF hx hxt
  have hbr : branches k C Q = {R.map e.symm} := h.branches_eq_singleton hF hx hxt R huni
  have hic : ∀ z : C.functionField, z ∈ integralClosureLocal k C Q ↔ e z ∈ R.integers :=
    fun z ↦ by
      rw [mem_integralClosureLocal_iff_forall_branches, hbr]
      simp only [Set.mem_singleton_iff, forall_eq, Place.mem_integers_map_iff, AlgEquiv.symm_symm]
  have hloc : ∀ z, z ∈ localSubring k C Q ↔ e z ∈ nonSplitNodeSubalgebra R :=
    fun z ↦ by rw [← h.mem_stalk_iff hF hx hxt Q z, ← st_def, heq]
  have hrat : IsRationalPoint k C Q := by
    rw [isRationalPoint_iff, pointDegree_def, Scheme.residueDegree_over_eq_finrank]
    have hsurj : Function.Surjective (Algebra.ofId k (C.residueField (Q : C))) := fun y ↦ by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := C.presheaf.stalk (Q : C)) y
      obtain ⟨c, hc⟩ := (mem_nonSplitNodeSubalgebra_iff_exists_const R _).mp
        ((hloc _).mp ((mem_localSubring_iff Q _).mpr ⟨a, rfl⟩))
      refine ⟨c, ?_⟩
      change algebraMap k (C.residueField (Q : C)) c = IsLocalRing.residue _ a
      rw [IsScalarTower.algebraMap_apply k (C.presheaf.stalk (Q : C)) (C.residueField (Q : C)) c]
      change IsLocalRing.residue _ (algebraMap k _ c) = IsLocalRing.residue _ a
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hlt : R.valuation (e (algebraMap (C.presheaf.stalk (Q : C))
          C.functionField (algebraMap k _ c - a))) < 1 := by
        rw [map_sub, ← IsScalarTower.algebraMap_apply k _ C.functionField, map_sub,
          AlgEquiv.commutes, ← neg_sub, Valuation.map_neg]
        rcases hc with h0 | hpos
        · rw [h0, map_zero]; exact zero_lt_one
        · exact (R.valuation_lt_one_iff_ord_pos fun h0 ↦ by rw [h0, R.ord_zero] at hpos; omega).mpr
            hpos
      have hdom := ((mem_branches_iff Q (R.map e.symm)).mp (h.map_mem_branches hF hx hxt R)).2 _
        ((mem_localSubring_iff Q _).mpr ⟨algebraMap k _ c - a, rfl⟩)
      rw [Place.valuation_map, AlgEquiv.symm_symm] at hdom
      have hEq : stalkEquivLocalSubring k C Q (algebraMap k _ c - a) =
          ⟨algebraMap _ C.functionField (algebraMap k _ c - a),
            (mem_localSubring_iff Q _).mpr ⟨_, rfl⟩⟩ := Subtype.ext (coe_stalkEquivLocalSubring Q _)
      exact hdom.mp hlt (hEq ▸ hu.map (stalkEquivLocalSubring k C Q).toRingHom)
    exact (AlgEquiv.ofBijective (Algebra.ofId k (C.residueField (Q : C)))
      ⟨RingHom.injective (Algebra.ofId k _).toRingHom, hsurj⟩).symm.toLinearEquiv.finrank_eq.trans
      (Module.finrank_self k)
  let eIC : (integralClosureLocal k C Q).toSubmodule ≃ₗ[k] R.integers :=
    { toFun := fun z ↦ ⟨e z.1, (hic z.1).mp z.2⟩
      invFun := fun z ↦ ⟨e.symm z.1, (hic _).mpr (by simp [z.2])⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun c z ↦ Subtype.ext (by
        simp only [RingHom.id_apply, Algebra.smul_def, MulMemClass.coe_mul]
        change e (algebraMap k C.functionField c * z.1) = algebraMap k F c * e z.1
        rw [map_mul, e.commutes]) }
  let resLin := (IsScalarTower.toAlgHom k R.integers R.ResidueField).toLinearMap
  have : Module.Finite k R.ResidueField := R.finiteDimensional_residueField hF
  have hrg1 : Module.finrank k (LinearMap.range (Algebra.linearMap k R.ResidueField)) = 1 := by
    rw [LinearMap.finrank_range_of_inj
      (RingHom.injective (Algebra.ofId k R.ResidueField).toRingHom), Module.finrank_self]
  have hδ : singularityDegree k C Q = 1 := by
    let W : Submodule k R.integers :=
      (LinearMap.range (Algebra.linearMap k R.ResidueField)).comap resLin
    let heqv := Submodule.Quotient.equiv
      ((localSubring k C Q).toSubmodule.comap (integralClosureLocal k C Q).toSubmodule.subtype)
      W eIC (Submodule.ext fun w ↦ by
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          Subalgebra.mem_toSubmodule, LinearEquiv.coe_coe]
        exact ⟨fun ⟨u, hu, huw⟩ ↦ ((mem_nonSplitNodeSubalgebra_iff R w.1).mp
            ((congrArg Subtype.val huw).symm ▸ (hloc u.1).mp hu)).2,
          fun hw ↦ ⟨eIC.symm w, by
            rw [hloc]; change e (e.symm w.1) ∈ nonSplitNodeSubalgebra R
            rw [AlgEquiv.apply_symm_apply]; exact (mem_nonSplitNodeSubalgebra_iff R w.1).mpr
              ⟨w.2, hw⟩, eIC.apply_symm_apply w⟩⟩)
    rw [singularityDegree_def, heqv.finrank_eq]
    let ψ := (LinearMap.range (Algebra.linearMap k R.ResidueField)).mkQ.comp resLin
    have hker : LinearMap.ker ψ = W := by
      ext w; simp [ψ, W, resLin, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
    have hqeq := (Submodule.quotEquivOfEq W (LinearMap.ker ψ) hker.symm).trans
      (ψ.quotKerEquivOfSurjective
        ((Submodule.mkQ_surjective _).comp IsLocalRing.residue_surjective))
    have hadd :=
      Submodule.finrank_quotient_add_finrank (LinearMap.range (Algebra.linearMap k R.ResidueField))
    rw [← hqeq.finrank_eq, ← R.degree_eq_finrank, hdeg] at hadd; omega
  have hcond_map : (conductorSubmodule k C Q).map eIC.toLinearMap = LinearMap.ker resLin := by
    ext w; simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker]
    refine ⟨fun ⟨a, ha, haw⟩ ↦ by_contra fun hne ↦ ?_, fun hw0 ↦ ⟨eIC.symm w, fun b ↦ ?_,
      eIC.apply_symm_apply w⟩⟩
    · have hne_top : LinearMap.range (Algebra.linearMap k R.ResidueField) ≠ ⊤ := fun htop ↦ by
        have := congrArg (fun S : Submodule k R.ResidueField ↦ Module.finrank k S) htop
        rw [hrg1, finrank_top, ← R.degree_eq_finrank, hdeg] at this; omega
      obtain ⟨γ, hγ⟩ : ∃ γ : R.ResidueField, γ ∉ Set.range (algebraMap k R.ResidueField) := by
        by_contra hall; push Not at hall
        exact hne_top (eq_top_iff.mpr fun γ _ ↦ hall γ)
      obtain ⟨b₀, hb₀⟩ := IsLocalRing.residue_surjective ((resLin w)⁻¹ * γ)
      have hwb := (hloc _).mp (ha (eIC.symm b₀))
      have heab : e (a.1 * (eIC.symm b₀).1) = w.1 * b₀.1 := by
        rw [map_mul, ← congrArg Subtype.val haw]; change e a.1 * e (e.symm b₀.1) = e a.1 * b₀.1
        rw [AlgEquiv.apply_symm_apply]
      rw [heab, mem_nonSplitNodeSubalgebra_iff] at hwb
      obtain ⟨c, hc⟩ := hwb.2
      have hres_mul : IsLocalRing.residue R.integers (w * b₀) = γ := by
        rw [map_mul, hb₀]; change resLin w * ((resLin w)⁻¹ * γ) = γ; field_simp [hne]
      exact hγ ⟨c, hc.trans hres_mul⟩
    · rw [hloc, map_mul]
      change e (e.symm w.1) * e b.1 ∈ nonSplitNodeSubalgebra R
      rw [AlgEquiv.apply_symm_apply, mem_nonSplitNodeSubalgebra_iff]
      refine ⟨mul_mem w.2 ((hic b.1).mp b.2), ⟨0, ?_⟩⟩
      rw [map_zero, show (⟨w.1 * e b.1, _⟩ : R.integers) = w * ⟨e b.1, (hic b.1).mp b.2⟩ from rfl,
        map_mul]; change 0 = resLin w * _; rw [hw0, zero_mul]
  have hgor : IsGorensteinPoint k C Q := by
    rw [isGorensteinPoint_iff, hδ, mul_one]
    let heqv := (Submodule.Quotient.equiv (conductorSubmodule k C Q) (LinearMap.ker resLin)
      eIC hcond_map).trans (resLin.quotKerEquivOfSurjective IsLocalRing.residue_surjective)
    rw [heqv.finrank_eq, ← R.degree_eq_finrank, hdeg]
  have hcond_ord : ∀ a : integralClosureLocal k C Q,
      a ∈ conductorSubmodule k C Q ↔ e a.1 = 0 ∨ 1 ≤ R.ord (e a.1) := fun a ↦ by
    have hmem : a ∈ conductorSubmodule k C Q ↔ eIC a ∈ LinearMap.ker resLin := by
      rw [← hcond_map, Submodule.mem_map]; exact ⟨fun ha ↦ ⟨a, ha, rfl⟩,
        fun ⟨a', ha', h'⟩ ↦ eIC.injective h' ▸ ha'⟩
    rw [hmem, LinearMap.mem_ker]; change IsLocalRing.residue R.integers ⟨e a.1, _⟩ = 0 ↔ _
    by_cases h0 : e a.1 = 0
    · simp only [h0, true_or, iff_true]
      rw [show (⟨0, _⟩ : R.integers) = 0 from rfl, map_zero]
    · simp only [h0, false_or]
      rw [R.residue_eq_zero_iff_ord_pos (f := ⟨e a.1, (hic a.1).mp a.2⟩) h0]; dsimp only; omega
  exact ⟨(isNonSplitSingularity_iff Q).mpr ⟨hrat, hδ, (isUnibranch_def Q).mpr
    ⟨by rw [hbr]; exact Set.subsingleton_singleton,
      by rw [hbr]; exact Set.singleton_nonempty _⟩, fun B hB ↦ by
    rw [hbr, Set.mem_singleton_iff] at hB; rw [hB, Place.degree_map, hdeg]⟩, hgor, hcond_ord⟩

theorem singleton_invariants (h : IsBirationalChart (k := k) s i₀) [Finite k] {g : ℕ}
    (hg : genus k F = g) (Q₀ : CodimensionOnePoint (imageCurve hF hx hxt s i₀))
    (hns : let _ : (imageCurve hF hx hxt s i₀).IsCurveOver k := h.isCurveOver hF hx hxt
      IsNonSplitSingularity k (imageCurve hF hx hxt s i₀) Q₀)
    (hsmooth : let _ : (imageCurve hF hx hxt s i₀).IsCurveOver k := h.isCurveOver hF hx hxt
      ∀ Q : CodimensionOnePoint (imageCurve hF hx hxt s i₀), Q ≠ Q₀ →
        singularityDegree k (imageCurve hF hx hxt s i₀) Q = 0) :
    let C := imageCurve hF hx hxt s i₀; let _ : C.IsCurveOver k := h.isCurveOver hF hx hxt
    singularLocus k C = {Q₀} ∧ geometricGenus k C = g ∧ arithmeticGenus k C = g + 1 ∧
      (C ↘ Spec (.of k)).numberOfRationalPoints k =
        Nat.card {R : Place k F | R.degree = 1} + 1 ∧
      (Nat.card {R : Place k F | R.degree = 1} =
          Nat.card k + 1 + g * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) →
        IsMaximalCurve k C) := by
  classical
  intro C _; obtain ⟨_, hδQ₀, _, _⟩ := (isNonSplitSingularity_iff Q₀).mp hns
  have hsing : singularLocus k C = {Q₀} := by
    ext Q; simp only [mem_singularLocus_iff, Set.mem_singleton_iff]
    exact ⟨fun hpos ↦ by_contra fun hne ↦ by
      have h0 : singularityDegree k C Q = 0 := hsmooth Q hne; omega,
      fun h0 ↦ h0 ▸ hδQ₀ ▸ Nat.one_pos⟩
  have hgeom : geometricGenus k C = g := by
    rw [geometricGenus_def, ← hg]
    exact TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl k) (h.eC hF hx hxt).symm.toRingEquiv
      fun c ↦ (h.eC hF hx hxt).symm.commutes c
  have htot : totalSingularityDegree k C = 1 := by
    rw [totalSingularityDegree_eq_sum]
    have hfin : (finite_singularLocus (k := k) (X := C)).toFinset = {Q₀} := by ext Q; simp [hsing]
    rw [hfin, Finset.sum_singleton]; exact hδQ₀
  have harith : arithmeticGenus k C = g + 1 := by rw [arithmeticGenus_def, hgeom, htot]
  have hplaces : Nat.card {P : Place k C.functionField | P.degree = 1} =
      Nat.card {R : Place k F | R.degree = 1} :=
    Nat.card_congr ((Place.mapEquiv (h.eC hF hx hxt)).subtypeEquiv fun P ↦ by
      simp [Place.degree_map])
  have hpts : (C ↘ Spec (.of k)).numberOfRationalPoints k =
      Nat.card {R : Place k F | R.degree = 1} + 1 := by
    rw [numberOfRationalPoints_of_forall_isNonSplit (fun Q hQ ↦ by
      rw [hsing, Set.mem_singleton_iff] at hQ; exact hQ ▸ hns), hplaces, hsing, Set.ncard_singleton]
  exact ⟨hsing, hgeom, harith, hpts, fun hmax ↦ by
    rw [isMaximalCurve_iff, hpts, hgeom, harith, hmax]; omega⟩

theorem isIso_away_from (h : IsBirationalChart (k := k) s i₀)
    (Q₀ : CodimensionOnePoint (imageCurve hF hx hxt s i₀))
    (haway : ∀ R : Place k F, h.pt hF hx hxt R ≠ Q₀ →
      (∀ R', h.pt hF hx hxt R' = h.pt hF hx hxt R → R' = R) ∧
      (∀ z, z ∈ h.st hF hx hxt R ↔ z ∈ R.integers)) :
    let C := imageCurve hF hx hxt s i₀; let _ : C.IsCurveOver k := h.isCurveOver hF hx hxt
    have hcl : IsClosed ({(Q₀ : C)} : Set C) :=
      TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
        (Scheme.IsCurveOver.coheight_le_one (k := k)) Q₀.2
    IsIso ((toImageCurve hF hx hxt s i₀) ∣_ (⟨{(Q₀ : C)}ᶜ, hcl.isOpen_compl⟩ : C.Opens)) := by
  intro C _ hcl; let U : C.Opens := ⟨{(Q₀ : C)}ᶜ, hcl.isOpen_compl⟩
  let ν := toImageCurve hF hx hxt s i₀
  have hval : ∀ y : (ν ⁻¹ᵁ U).toScheme, U.ι ((ν ∣_ U) y) = ν ((ν ⁻¹ᵁ U).ι y) := fun y ↦ by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun f : _ ⟶ C ↦ f y) (morphismRestrict_ι ν U)
  have hXdim : topologicalKrullDim (twoChartModel hF hx) ≤ 1 :=
    (twoChartModel.topologicalKrullDim_eq_one hxt).le
  have hCdim : topologicalKrullDim C ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (k := k) (X := C)).le
  have hη : ∀ p : twoChartModel hF hx, ν p = genericPoint C ↔ p = genericPoint _ := fun p ↦
    ⟨fun hp ↦ by_contra fun hpne ↦ (Scheme.coheight_eq_one_iff_ne_genericPoint hCdim).mp
        (h.pt hF hx hxt (twoChartModel.equivPlace (hF := hF) (hx := hx) hxt
          ⟨p, (Scheme.coheight_eq_one_iff_ne_genericPoint hXdim).mpr hpne⟩)).2
        (by rw [pt_coe, Equiv.symm_apply_apply]; exact hp),
      fun hp ↦ hp ▸ Scheme.Hom.genericPoint_eq_of_isDominant ν⟩
  have hbij : Function.Bijective (ν ∣_ U).base := by
    refine ⟨fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq ↦ Subtype.ext ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hν : ν p₁ = ν p₂ :=
        (hval ⟨p₁, hp₁⟩).symm.trans ((congrArg U.ι heq).trans (hval ⟨p₂, hp₂⟩))
      by_cases h1 : p₁ = genericPoint (twoChartModel hF hx)
      · subst h1; exact ((hη p₂).mp (hν.symm.trans ((hη _).mpr rfl))).symm
      · have h2 : p₂ ≠ genericPoint _ := fun h0 ↦ h1 ((hη p₁).mp (hν.trans ((hη _).mpr h0)))
        let p₁' : CodimensionOnePoint _ :=
          ⟨p₁, (Scheme.coheight_eq_one_iff_ne_genericPoint hXdim).mpr h1⟩
        let p₂' : CodimensionOnePoint _ :=
          ⟨p₂, (Scheme.coheight_eq_one_iff_ne_genericPoint hXdim).mpr h2⟩
        let R₁ := twoChartModel.equivPlace (hF := hF) (hx := hx) hxt p₁'
        let R₂ := twoChartModel.equivPlace (hF := hF) (hx := hx) hxt p₂'
        have hR₁ne : h.pt hF hx hxt R₁ ≠ Q₀ := fun h0 ↦
          hp₁ (by simpa [pt_coe, R₁, p₁'] using congrArg Subtype.val h0)
        have hR2eq : h.pt hF hx hxt R₂ = h.pt hF hx hxt R₁ := Subtype.ext (by
          rw [pt_coe, pt_coe, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hν.symm)
        exact congrArg (fun a : CodimensionOnePoint _ ↦ (a : twoChartModel hF hx))
          (((twoChartModel.equivPlace hxt).injective ((haway R₁ hR₁ne).1 R₂ hR2eq)).symm)
    · obtain ⟨p, rfl⟩ := surjective_toImageCurve hF hx hxt s i₀ q
      exact ⟨⟨p, hq⟩, Subtype.ext (hval ⟨p, hq⟩)⟩
  have hiso_base : IsIso (ν ∣_ U).base := by
    let eEq := Equiv.ofBijective (ν ∣_ U).base hbij
    let eH : ((ν ⁻¹ᵁ U).toScheme : Type u) ≃ₜ (U.toScheme : Type u) :=
      { eEq with
        continuous_toFun := (ν ∣_ U).base.hom.continuous
        continuous_invFun := continuous_iff_isClosed.mpr fun Z hZ ↦ by
          change IsClosed (eEq.symm ⁻¹' Z)
          rw [show eEq.symm ⁻¹' Z = (ν ∣_ U).base '' Z by
            ext y; exact ⟨fun hy ↦ ⟨eEq.symm y, hy, eEq.apply_symm_apply y⟩,
              fun ⟨a, ha, hay⟩ ↦ by
                have h1 : eEq.symm y = a := eEq.symm_apply_eq.mpr hay.symm
                change eEq.symm y ∈ Z; rwa [h1]⟩]
          obtain ⟨K, hKclosed, rfl⟩ := isClosed_induced_iff.mp hZ
          have hpre : (ν ∣_ U).base '' (Subtype.val ⁻¹' K) = Subtype.val ⁻¹' (ν '' K) := by
            ext ⟨q, hq⟩
            exact ⟨fun ⟨⟨p, hpU⟩, hpK, hpq⟩ ↦
                ⟨p, hpK, (hval ⟨p, hpU⟩).symm.trans (congrArg Subtype.val hpq)⟩,
              fun ⟨p, hpK, hpq⟩ ↦
                ⟨⟨p, show ν p ∈ U by rwa [hpq]⟩, hpK, Subtype.ext ((hval ⟨p, _⟩).trans hpq)⟩⟩
          rw [hpre]; exact isClosed_induced_iff.mpr ⟨ν '' K, ν.isClosedMap K hKclosed, rfl⟩ }
    have heq : (ν ∣_ U).base = (TopCat.isoOfHomeo eH).hom := rfl
    rw [heq]; infer_instance
  rw [AlgebraicGeometry.isIso_iff_isIso_stalkMap]
  refine ⟨hiso_base, fun ⟨p, hpU⟩ ↦ (MorphismProperty.arrow_mk_iso_iff
    (MorphismProperty.isomorphisms _) (morphismRestrictStalkMap ν U ⟨p, hpU⟩)).mpr ?_⟩
  change IsIso (ν.stalkMap p)
  by_cases hp : p = genericPoint (twoChartModel hF hx)
  · subst hp; rw [ConcreteCategory.isIso_iff_bijective]
    have hηeq : ν (genericPoint _) = genericPoint C := ν.genericPoint_eq_of_isDominant
    refine ⟨fun a b hab ↦
      IsFractionRing.injective (C.presheaf.stalk (ν (genericPoint _))) C.functionField <|
        ν.functionFieldMap.hom.injective (by
          rw [Scheme.Hom.functionFieldMap_algebraMap_stalk,
            Scheme.Hom.functionFieldMap_algebraMap_stalk, hab]), fun b ↦ ?_⟩
    obtain ⟨z, hz⟩ := (h.bijective_ff hF hx hxt).2 (b : (twoChartModel hF hx).functionField)
    let a : C.presheaf.stalk (ν (genericPoint _)) :=
      C.presheaf.stalkSpecializes (specializes_of_eq hηeq) z
    refine ⟨a, ?_⟩
    have hnat := Scheme.Hom.functionFieldMap_algebraMap_stalk ν (genericPoint _) a
    have hb : (twoChartModel hF hx).presheaf.stalkSpecializes
        ((genericPoint_spec _).specializes trivial) (ν.stalkMap (genericPoint _) a) =
        ν.stalkMap (genericPoint _) a := by
      rw [TopCat.Presheaf.stalkSpecializes_refl]; rfl
    have ha : algebraMap (C.presheaf.stalk (ν (genericPoint _))) C.functionField a = z := by
      change C.presheaf.stalkSpecializes ((genericPoint_spec C).specializes trivial)
        (C.presheaf.stalkSpecializes (specializes_of_eq hηeq) z) = z
      rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp,
        TopCat.Presheaf.stalkSpecializes_refl]; rfl
    exact hb.symm.trans (hnat.symm.trans ((congrArg ν.functionFieldMap ha).trans hz))
  · let p' : CodimensionOnePoint _ := ⟨p, (Scheme.coheight_eq_one_iff_ne_genericPoint hXdim).mpr hp⟩
    let R := twoChartModel.equivPlace (hF := hF) (hx := hx) hxt p'
    have hRne : h.pt hF hx hxt R ≠ Q₀ := fun h0 ↦
      hpU (by simpa [pt_coe, R, p'] using congrArg Subtype.val h0)
    have hstR := h.isIso_stalkMap hF hx hxt R (haway R hRne).2
    have hpeq : ((twoChartModel.equivPlace hxt).symm R : twoChartModel hF hx) = p :=
      congrArg Subtype.val (Equiv.symm_apply_apply _ p')
    rwa [hpeq] at hstR

end IsBirationalChart

/-! ### Section 3: Hyperelliptic Affine Engine -/

section HyperellipticAffineEngine

variable {k F : Type u} [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
variable {f : k[X]} {y : F} (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hodd : Odd f.natDegree)
  (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
include hodd hgen hy

omit [IsScalarTower k (RatFunc k) F] hodd hgen hy in
theorem polyToF_mem_subalgebra {A : Subalgebra k F} (hxA : coordX k F ∈ A) (p : k[X]) :
    polyToF k F p ∈ A := by
  rw [polyToF_apply]
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C]; exact A.algebraMap_mem c
  | add p₁ p₂ h₁ h₂ => rw [map_add]; exact A.add_mem h₁ h₂
  | monomial n c _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]; exact A.mul_mem (A.algebraMap_mem c) (A.pow_mem hxA _)

omit hodd hy in
theorem intermediateField_eq_top_of_coordX_y_mem {L : IntermediateField k F}
    (hxL : coordX k F ∈ L) (hyL : y ∈ L) : L = ⊤ := by
  have hrat : ∀ r : RatFunc k, algebraMap (RatFunc k) F r ∈ L := fun r ↦ by
    rw [← RatFunc.num_div_denom r, map_div₀, ← polyToF_eq_algebraMap, ← polyToF_eq_algebraMap]
    exact L.div_mem (polyToF_mem_subalgebra (A := L.toSubalgebra) hxL r.num)
      (polyToF_mem_subalgebra (A := L.toSubalgebra) hxL r.denom)
  let L' : IntermediateField (RatFunc k) F := { L.toSubfield with algebraMap_mem' := hrat }
  exact eq_top_iff.mpr fun _ _ ↦
    (IntermediateField.adjoin_simple_le_iff.mpr hyL : (RatFunc k)⟮y⟯ ≤ L')
      (hgen ▸ IntermediateField.mem_top)

private theorem exists_add_mul_y (w : F) :
    ∃ a b : RatFunc k, w = algebraMap (RatFunc k) F a + algebraMap (RatFunc k) F b * y := by
  let L : IntermediateField (RatFunc k) F :=
    { carrier := {w | ∃ a b : RatFunc k,
        w = algebraMap (RatFunc k) F a + algebraMap (RatFunc k) F b * y}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
                     exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ + b₁ * b₂ * algebraMap k[X] (RatFunc k) f, a₁ * b₂ + b₁ * a₂, ?_⟩
        simp only [map_add, map_mul]
        linear_combination (algebraMap (RatFunc k) F b₁ * algebraMap (RatFunc k) F b₂) * hy
      algebraMap_mem' := fun a ↦ ⟨a, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        by_cases h0 : algebraMap (RatFunc k) F a + algebraMap (RatFunc k) F b * y = 0
        · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
        · have hconj : algebraMap (RatFunc k) F a - algebraMap (RatFunc k) F b * y ≠ 0 := fun hc ↦
            h0 (by simpa [hyperellipticInvolution_algebraMap_ratFunc, hyperellipticInvolution_y,
              sub_neg_eq_add] using congrArg (hyperellipticInvolution hodd hgen hy) hc)
          let d := a ^ 2 - b ^ 2 * algebraMap k[X] (RatFunc k) f
          have hprod : (algebraMap (RatFunc k) F a + algebraMap (RatFunc k) F b * y) *
              (algebraMap (RatFunc k) F a - algebraMap (RatFunc k) F b * y) =
              algebraMap (RatFunc k) F d := by
            dsimp only [d]; simp only [map_sub, map_pow, map_mul]
            linear_combination -(algebraMap (RatFunc k) F b ^ 2) * hy
          have hd : algebraMap (RatFunc k) F d ≠ 0 := hprod ▸ mul_ne_zero h0 hconj
          refine ⟨a / d, -b / d, (eq_inv_of_mul_eq_one_right ?_).symm⟩
          rw [map_div₀, map_div₀, map_neg]; field_simp [hd]; linear_combination hprod }
  exact (IntermediateField.adjoin_simple_le_iff.mpr ⟨0, 1, by simp⟩ : (RatFunc k)⟮y⟯ ≤ L)
    (hgen ▸ IntermediateField.mem_top)

include h2 hf in
/-- The affine coordinate ring `⋂_{P ≠ P_∞} 𝒪_P` of an odd hyperelliptic curve equals `k[x, y]`. -/
theorem exists_poly_add_poly_mul_y_of_forall_ne_placeInfty_integers
    [FiniteDimensional (RatFunc k) F] {w : F}
    (hw : ∀ P : Place k F, P ≠ placeInfty hodd hgen hy → w ∈ P.integers) :
    ∃ p₁ p₂ : k[X], w = polyToF k F p₁ + polyToF k F p₂ * y := by
  have hF := isFunctionField_of_oddModel hodd hgen hy
  have hf0 : f ≠ 0 := fun h0 ↦ Nat.not_odd_zero (by rwa [h0, Polynomial.natDegree_zero] at hodd)
  have hrf_inj : Function.Injective (algebraMap k[X] (RatFunc k)) :=
    IsFractionRing.injective k[X] (RatFunc k)
  obtain ⟨a, b, rfl⟩ := exists_add_mul_y hodd hgen hy w
  have hord_ge : ∀ (r : RatFunc k) {q : k[X]} (hq : Irreducible q),
      (∀ P ≠ placeInfty hodd hgen hy, algebraMap (RatFunc k) F r ∈ P.integers) →
      0 ≤ (Place.adicOfIrreducible hq).ord r := fun r q hq hr ↦ by
    obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc k) hF
      (Place.adicOfIrreducible hq)
    dsimp only at hP
    have hPinf : P ≠ placeInfty hodd hgen hy := fun h ↦ by
      rw [h, restrict_placeInfty] at hP; exact Place.adicOfIrreducible_ne_infty hq hP.symm
    have hnn := P.mem_integers_iff_ord_nonneg.mp (hr P hPinf)
    rw [Place.ord_algebraMap_restrict k (RatFunc k), hP] at hnn
    have := Place.ramificationIdx_pos (RatFunc k) P; nlinarith
  have hpoly_of_ord : ∀ r : RatFunc k,
      (∀ (q : k[X]) (hq : Irreducible q), 0 ≤ (Place.adicOfIrreducible hq).ord r) →
      ∃ p : k[X], r = algebraMap k[X] (RatFunc k) p := fun r hr ↦ by
    have hunit : IsUnit r.denom := by
      by_contra hnu
      obtain ⟨q, hq, hqdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu (RatFunc.denom_ne_zero r)
      have hord := hr q hq
      have hnum0 : r.num ≠ 0 := fun h0 ↦ hnu <| by
        have h1 : r = 0 := by rw [← RatFunc.num_div_denom r, h0, map_zero, zero_div]
        rw [h1, RatFunc.denom_zero]; exact isUnit_one
      have hqndvd : ¬ q ∣ r.num := fun hd ↦ hq.not_isUnit (isUnit_of_dvd_one
        ((RatFunc.isCoprime_num_denom r).isUnit_of_dvd' hd hqdvd |> IsUnit.dvd))
      rw [← RatFunc.num_div_denom r,
        (Place.adicOfIrreducible hq).ord_div
          (fun h ↦ hnum0 (hrf_inj (h.trans (map_zero _).symm)))
          (fun h ↦ RatFunc.denom_ne_zero r (hrf_inj (h.trans (map_zero _).symm))),
        Place.ord_adicOfIrreducible_algebraMap hq, Place.ord_adicOfIrreducible_algebraMap hq,
        multiplicity_eq_zero_of_not_dvd hqndvd] at hord
      have := multiplicity_pos_of_dvd hqdvd
        (FiniteMultiplicity.of_not_isUnit hq.not_isUnit (RatFunc.denom_ne_zero r)); omega
    have hden1 : r.denom = 1 := by
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      have hlc : r.denom.coeff 0 = 1 := by
        have := (RatFunc.monic_denom r).leadingCoeff; rwa [Polynomial.leadingCoeff, h0] at this
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hlc, map_one]
    exact ⟨r.num, by conv_lhs => rw [← RatFunc.num_div_denom r, hden1, map_one, div_one]⟩
  have hconj_int : ∀ P ≠ placeInfty hodd hgen hy,
      algebraMap (RatFunc k) F a - algebraMap (RatFunc k) F b * y ∈ P.integers := fun P hP ↦ by
    have hPc : conjugatePlace hodd hgen hy P ≠ placeInfty hodd hgen hy := fun h ↦ hP <| by
      have := congrArg (conjugatePlace hodd hgen hy) h
      rwa [conjugatePlace_invol, conjugatePlace_placeInfty] at this
    have h1 := (conjugatePlace hodd hgen hy P).mem_integers_iff_ord_nonneg.mp (hw _ hPc)
    rw [ord_conjugatePlace, map_add, map_mul, hyperellipticInvolution_algebraMap_ratFunc,
      hyperellipticInvolution_algebraMap_ratFunc, hyperellipticInvolution_y, mul_neg,
      ← sub_eq_add_neg] at h1
    exact P.mem_integers_iff_ord_nonneg.mpr h1
  obtain ⟨p₁, rfl⟩ := hpoly_of_ord a fun q hq ↦ hord_ge a hq fun P hP ↦ by
    have h2' : algebraMap k F (2 : k) ≠ 0 := (_root_.map_ne_zero _).mpr h2
    rw [show algebraMap (RatFunc k) F a = algebraMap k F (2 : k)⁻¹ *
      ((algebraMap (RatFunc k) F a + algebraMap (RatFunc k) F b * y) +
        (algebraMap (RatFunc k) F a - algebraMap (RatFunc k) F b * y)) by
      rw [map_inv₀]; field_simp [h2']; rw [map_ofNat]; ring]
    exact mul_mem (P.algebraMap_mem_integers _) (add_mem (hw P hP) (hconj_int P hP))
  obtain ⟨p₂, rfl⟩ := hpoly_of_ord b fun q hq ↦ by
    by_cases hb0 : b = 0
    · rw [hb0, Place.ord_zero]
    · have hbf := hord_ge (b ^ 2 * algebraMap k[X] (RatFunc k) f) hq fun P hP ↦ by
        have hby : algebraMap (RatFunc k) F b * y ∈ P.integers := by
          have := sub_mem (hw P hP) (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hP p₁)
          rwa [← polyToF_eq_algebraMap, add_sub_cancel_left] at this
        rw [show algebraMap (RatFunc k) F (b ^ 2 * algebraMap k[X] (RatFunc k) f) =
          (algebraMap (RatFunc k) F b * y) ^ 2 by rw [map_mul, map_pow, ← hy]; ring]
        exact pow_mem hby 2
      rw [(Place.adicOfIrreducible hq).ord_mul (pow_ne_zero 2 hb0)
          (fun h ↦ hf0 (hrf_inj (h.trans (map_zero _).symm))), Place.ord_pow,
        Place.ord_adicOfIrreducible_algebraMap hq] at hbf
      have hm_le : multiplicity q f ≤ 1 := by_contra fun hgt ↦ hq.not_isUnit (hf q (sq q ▸
        (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hf0).pow_dvd_iff_le_multiplicity.mpr
          (by omega)))
      omega
  exact ⟨p₁, p₂, by rw [polyToF_eq_algebraMap, polyToF_eq_algebraMap]⟩

include h2 hf in
/-- If `x` and `y` lie in the local stalk at an affine place `R ≠ P_∞`, then `R` is separated from
all other affine places and its stalk equals `𝒪_R`. -/
theorem unique_and_st_eq_integers_of_coordX_y_mem [FiniteDimensional (RatFunc k) F]
    {n : ℕ} {s : Fin (n + 1) → F} {i₀ : Fin (n + 1)} (h : IsBirationalChart (k := k) s i₀)
    {R : Place k F} (hRinf : R ≠ placeInfty hodd hgen hy)
    (hxS : coordX k F ∈ h.st (isFunctionField_of_oddModel hodd hgen hy) (coordX_ne_zero (k := k))
      transcendental_coordX R)
    (hyS : y ∈ h.st (isFunctionField_of_oddModel hodd hgen hy) (coordX_ne_zero (k := k))
      transcendental_coordX R) :
    let hF := isFunctionField_of_oddModel hodd hgen hy
    (∀ R' ≠ placeInfty hodd hgen hy,
      h.pt hF (coordX_ne_zero (k := k)) transcendental_coordX R' =
        h.pt hF (coordX_ne_zero (k := k)) transcendental_coordX R → R' = R) ∧
      (∀ z : F,
        z ∈ h.st hF (coordX_ne_zero (k := k)) transcendental_coordX R ↔ z ∈ R.integers) := by
  classical
  intro hF; have hex := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  let Pinf := placeInfty hodd hgen hy; let Sfin : Set (Place k F) := {P | P ≠ Pinf}
  have hSfin : Sfin ≠ Set.univ := fun h0 ↦ (h0.symm ▸ Set.mem_univ Pinf : Pinf ∈ Sfin) rfl
  let St := h.st hF (coordX_ne_zero (k := k)) transcendental_coordX R
  have hH_le : ∀ w : F, (∀ P ≠ Pinf, w ∈ P.integers) → w ∈ St := fun w hw ↦ by
    obtain ⟨p₁, p₂, rfl⟩ :=
      exists_poly_add_poly_mul_y_of_forall_ne_placeInfty_integers h2 hf hodd hgen hy hw
    exact Subalgebra.add_mem _ (polyToF_mem_subalgebra hxS p₁)
      (Subalgebra.mul_mem _ (polyToF_mem_subalgebra hxS p₂) hyS)
  refine ⟨fun R' hR'inf heq ↦ by_contra fun hne ↦ ?_, fun z ↦
    ⟨fun hz ↦ stalkSubalgebra_le_integers hF (coordX_ne_zero (k := k)) transcendental_coordX s i₀
      rfl hz, fun hz ↦ ?_⟩⟩
  · obtain ⟨w, hws, hwint⟩ := Place.exists_forall_mem_ord_sub_eq_and_forall_mem_integers hF hex
      hSfin (s := {R, R'}) (by intro P hP; simp only [Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hP; rcases hP with rfl | rfl <;> assumption)
      (fun _ ↦ 0) (fun P ↦ if P = R then 1 else 0)
    have hRw : R.ord w = 1 := by simpa using hws R (by simp)
    have hR'w : R'.ord w = 0 := by simpa [hne] using hws R' (by simp)
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hRw; omega
    have hwSt : w ∈ St := hH_le w fun P hP ↦ by
      by_cases hPm : P ∈ ({R, R'} : Finset (Place k F))
      · rcases Finset.mem_insert.mp hPm with rfl | hPm'
        · rw [P.mem_integers_iff_ord_nonneg]; omega
        · rw [Finset.mem_singleton.mp hPm', R'.mem_integers_iff_ord_nonneg]; omega
      · exact hwint P hP hPm
    have hval := (h.val_lt_one_iff hF (coordX_ne_zero (k := k)) transcendental_coordX
      heq.symm hwSt).mp ((R.valuation_lt_one_iff_ord_pos hw0).mpr (by omega))
    have := (R'.valuation_lt_one_iff_ord_pos hw0).mp hval; omega
  · by_cases hz0 : z = 0
    · exact hz0 ▸ Subalgebra.zero_mem _
    · let T : Finset (Place k F) := (Divisor.poles hF (Units.mk0 z hz0)).support.erase Pinf
      by_cases hTe : T = ∅
      · exact hH_le z fun P hP ↦ by_contra fun hnot ↦ by
          have hlt : P.ord z < 0 := by rw [P.mem_integers_iff_ord_nonneg] at hnot; omega
          have hmem : P ∈ T := Finset.mem_erase.mpr
            ⟨hP, (Divisor.mem_support_poles_iff hF).mpr hlt⟩
          rw [hTe] at hmem; exact Finset.notMem_empty P hmem
      · obtain ⟨Q, hQ⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
        obtain ⟨v, hvs, hvint⟩ := Place.exists_forall_mem_ord_sub_eq_and_forall_mem_integers hF hex
          hSfin (s := insert R T) (by
            intro P hP; simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, T,
              Finset.mem_erase] at hP; rcases hP with rfl | ⟨hPne, _⟩ <;> assumption)
          (fun _ ↦ 0) (fun P ↦ if P = R then 0 else -P.ord z)
        have hRv : R.ord v = 0 := by simpa using hvs R (Finset.mem_insert_self R T)
        have hTord : ∀ P ∈ T, P ≠ R ∧ P.ord z < 0 ∧ P.ord v = -P.ord z := fun P hPT ↦ by
          have hlt : P.ord z < 0 := by
            simpa using (Divisor.mem_support_poles_iff hF).mp (Finset.mem_erase.mp hPT).2
          have hPnR : P ≠ R := fun h0 ↦ by
            have := R.mem_integers_iff_ord_nonneg.mp hz; rw [h0] at hlt; omega
          exact ⟨hPnR, hlt, by simpa [hPnR] using hvs P (Finset.mem_insert_of_mem hPT)⟩
        have hv0 : v ≠ 0 := fun h0 ↦ by
          obtain ⟨_, _, hQv⟩ := hTord Q hQ; rw [h0, Place.ord_zero] at hQv; omega
        have hvSt : v ∈ St := hH_le v fun P hP ↦ by
          by_cases hPm : P ∈ insert R T
          · rcases Finset.mem_insert.mp hPm with rfl | hPT
            · rw [P.mem_integers_iff_ord_nonneg]; omega
            · obtain ⟨_, hlt, hPv⟩ := hTord P hPT; rw [P.mem_integers_iff_ord_nonneg]; omega
          · exact hvint P hP hPm
        have hvzSt : v * z ∈ St := hH_le (v * z) fun P hP ↦ by
          by_cases hPm : P ∈ insert R T
          · rcases Finset.mem_insert.mp hPm with rfl | hPT
            · exact mul_mem (P.mem_integers_iff_ord_nonneg.mpr (by omega)) hz
            · obtain ⟨_, _, hPv⟩ := hTord P hPT
              rw [P.mem_integers_iff_ord_nonneg, P.ord_mul hv0 hz0, hPv]; omega
          · exact mul_mem (hvint P hP hPm) (by_contra fun hnot ↦ by
              have hlt : P.ord z < 0 := by rw [P.mem_integers_iff_ord_nonneg] at hnot; omega
              exact hPm (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hP, (Divisor.mem_support_poles_iff hF).mpr hlt⟩)))
        exact (show v * z * v⁻¹ = z by field_simp [hv0]) ▸
          Subalgebra.mul_mem _ hvzSt (h.inv_mem_st hF (coordX_ne_zero (k := k))
            transcendental_coordX hv0 hvSt hRv)

end HyperellipticAffineEngine

/-! ### Section 4: Shifted-Coordinate Orders and Pencil Stalks -/

section ShiftedOrders

variable {k F : Type u} {k₂ : Type u₂} [Field k] [Finite k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

/-- General order of `t = y - λ(x)` at `P_∞` for any `g ≥ 1`: `v_{P_∞}(t) = -(2g + 1)`. -/
theorem ord_placeInfty_shiftedY_eq (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy).ord (shiftedY hfin hα β y) =
      -(2 * (g : ℤ) + 1) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg; rw [shiftedY_def, sub_eq_add_neg]
  by_cases hlam : polyToF k F (interpPoly hfin hα β) = 0
  · rw [hlam, neg_zero, add_zero]; exact ord_placeInfty_y hdeg hgen hy
  · have hord_lam : -2 ≤ (placeInfty hodd hgen hy).ord (polyToF k F (interpPoly hfin hα β)) := by
      rw [ord_placeInfty_polyToF hodd hgen hy]; have := natDegree_interpPoly_le_one hfin hα β; omega
    rw [(placeInfty hodd hgen hy).ord_add_eq_min_of_ord_ne (y_ne_zero_of_oddModel hodd hy)
        (neg_ne_zero.mpr hlam) (by rw [ord_placeInfty_y hdeg hgen hy, Place.ord_neg]; omega),
      ord_placeInfty_y hdeg hgen hy, Place.ord_neg]; omega

theorem shiftedY_ne_zero (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    shiftedY hfin hα β y ≠ 0 := fun h0 ↦ by
  have h := ord_placeInfty_shiftedY_eq hfin hα hg hdeg β hgen hy
  rw [h0, Place.ord_zero] at h; omega

/-- If `v_R(φ(x)) > 0` at a finite place `R ≠ P_∞`, then `R ∈ {P, P⁻}`. -/
theorem eq_or_eq_conjugatePlace_of_ord_minpoly_pos [FiniteDimensional (RatFunc k) F]
    (h2 : (2 : k) ≠ 0) (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) {f : k[X]} (hf : Squarefree f)
    (hdeg : f.natDegree = 2 * g + 1) {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f)
    (hfα : Polynomial.aeval α f ≠ 0) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    {R : Place k F} (hRinf : R ≠ placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (hRu : 0 < R.ord (polyToF k F (minpoly k α))) :
    R = P ∨ R = conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (R.restrict k (RatFunc k)) with
    hinf | ⟨q, hq, hRq⟩
  · exact absurd (eq_placeInfty_of_restrict_eq_infty hodd hgen hy R hinf) hRinf
  rw [polyToF_eq_algebraMap, Place.ord_algebraMap_eq_of_restrict_eq hq hRq] at hRu
  have hRφ : R.restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    rw [hRq, Place.adicOfIrreducible_eq_adicOfIrreducible_iff]
    exact hq.associated_of_dvd (irreducible_minpoly_quad hfin α)
      (dvd_of_multiplicity_pos (by have := Place.ramificationIdx_pos (RatFunc k) R; nlinarith))
  exact (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).2 R hRφ

end ShiftedOrders

section PencilStalk

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- The local stalk `ℱ_Q = 𝒪_{X,Q} + z · 𝒪_{X,Q} ⊆ K(X)` of the rank-one torsion-free sheaf
generated by the pencil `⟨1, z⟩` on `X`. -/
def pencilStalk [IsIntegral X] (z : X.functionField) (Q : CodimensionOnePoint X) :
    Submodule k X.functionField :=
  (localSubring k X Q).toSubmodule ⊔
    LinearMap.range ((LinearMap.mulLeft k z).comp (localSubring k X Q).toSubmodule.subtype)

theorem mem_pencilStalk_iff [IsIntegral X] (z : X.functionField) (Q : CodimensionOnePoint X)
    (w : X.functionField) :
    w ∈ pencilStalk k X z Q ↔
      ∃ a b : X.functionField, a ∈ localSubring k X Q ∧ b ∈ localSubring k X Q ∧
        w = a + z * b := by
  rw [pencilStalk, Submodule.mem_sup]
  refine ⟨fun ⟨a, ha, c, ⟨⟨b, hb⟩, hbc⟩, hac⟩ ↦ ⟨a, b, ha, hb, ?_⟩,
    fun ⟨a, b, ha, hb, hw⟩ ↦ ⟨a, ha, z * b, ⟨⟨b, hb⟩, rfl⟩, hw.symm⟩⟩
  rw [← hac, ← hbc]; rfl

theorem localSubring_le_pencilStalk [IsIntegral X] (z : X.functionField)
    (Q : CodimensionOnePoint X) :
    (localSubring k X Q).toSubmodule ≤ pencilStalk k X z Q :=
  le_sup_left

/-- The local contribution `dim_k(ℱ_Q / 𝒪_{X,Q})` of `Q` to the degree of the pencil `⟨1, z⟩`
(Rosenlicht–Stöhr degree formula `deg ℱ = ∑_Q dim_k(ℱ_Q / 𝒪_{X,Q})`). -/
def pencilStalkLocalDeg [IsIntegral X] (z : X.functionField) (Q : CodimensionOnePoint X) : ℕ :=
  Module.finrank k
    ((pencilStalk k X z Q) ⧸
      ((localSubring k X Q).toSubmodule.comap (pencilStalk k X z Q).subtype))

/-- `ℱ_Q` is a principal (invertible) `𝒪_{X,Q}`-module, i.e., `Q` is not a base point of the
pencil `⟨1, z⟩`. -/
def IsPrincipalPencilStalk [IsIntegral X] (z : X.functionField) (Q : CodimensionOnePoint X) :
    Prop :=
  ∃ u : X.functionField, u ≠ 0 ∧
    ∀ w : X.functionField, w ∈ pencilStalk k X z Q ↔ ∃ r ∈ localSubring k X Q, w = u * r

theorem isPrincipalPencilStalk_iff [IsIntegral X] (z : X.functionField)
    (Q : CodimensionOnePoint X) :
    IsPrincipalPencilStalk k X z Q ↔ ∃ u : X.functionField, u ≠ 0 ∧
      ∀ w : X.functionField, w ∈ pencilStalk k X z Q ↔ ∃ r ∈ localSubring k X Q, w = u * r :=
  Iff.rfl

/-- At any point `Q` where `z ∈ 𝒪_{X,Q}`, `ℱ_Q = 𝒪_{X,Q}`, so its local degree is `0` and `ℱ_Q`
is principal (generated by `1`). -/
theorem pencilStalk_of_mem_localSubring [IsIntegral X] {z : X.functionField}
    {Q : CodimensionOnePoint X} (hz : z ∈ localSubring k X Q) :
    pencilStalk k X z Q = (localSubring k X Q).toSubmodule ∧
      pencilStalkLocalDeg k X z Q = 0 ∧ IsPrincipalPencilStalk k X z Q := by
  have heq : pencilStalk k X z Q = (localSubring k X Q).toSubmodule :=
    le_antisymm (fun w hw ↦ by
      obtain ⟨a, b, ha, hb, rfl⟩ := (mem_pencilStalk_iff k X z Q w).mp hw
      change a + z * b ∈ localSubring k X Q; exact add_mem ha (mul_mem hz hb))
      (localSubring_le_pencilStalk k X z Q)
  refine ⟨heq, ?_, 1, one_ne_zero, fun w ↦ ?_⟩
  · rw [pencilStalkLocalDeg, heq]
    have htop : (localSubring k X Q).toSubmodule.comap (localSubring k X Q).toSubmodule.subtype =
        ⊤ := eq_top_iff.mpr fun a _ ↦ a.2
    have : Subsingleton ((localSubring k X Q).toSubmodule ⧸
        (localSubring k X Q).toSubmodule.comap (localSubring k X Q).toSubmodule.subtype) := by
      rw [htop]; infer_instance
    exact Module.finrank_zero_of_subsingleton
  · rw [heq, Subalgebra.mem_toSubmodule]
    exact ⟨fun hw ↦ ⟨w, hw, (one_mul w).symm⟩, fun ⟨r, hr, hw⟩ ↦ by rwa [hw, one_mul]⟩

end PencilStalk

section PencilStalkImageCurve

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {s : Fin (n + 1) → F} {i₀ : Fin (n + 1)} (h : IsBirationalChart (k := k) s i₀)
  (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) (hxt : Transcendental k x)

theorem IsBirationalChart.mem_chartOpen_of_projMorphism {i : Fin (n + 1)} {R : Place k F}
    (hmem : projMorphismOfTuple hF hx hxt s i₀
        ((twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm R : _) ∈
      projectiveSpaceBasicOpen k n i) :
    (h.pt hF hx hxt R : imageCurve hF hx hxt s i₀) ∈ chartOpenOnImageCurve hF hx hxt s i₀ i := by
  rw [h.pt_coe, chartOpenOnImageCurve_def]
  change imageCurveι hF hx hxt s i₀ (toImageCurve hF hx hxt s i₀ _) ∈
    projectiveSpaceBasicOpen k n i
  rw [← Scheme.Hom.comp_apply, toImageCurve_comp_imageCurveι]
  exact hmem

/-- At a non-split node `Q` over a degree-two place `P`, if `z_F ∈ 𝒪_P` has non-rational residue
in `κ(P)`, then the pencil stalk `ℱ_Q = 𝒪_Q + z · 𝒪_Q` equals the integral closure `𝒪̃_Q`, has
local degree `1`, and is not principal (`Q` is a base point). -/
theorem IsBirationalChart.pencilStalk_nonSplit_node {P : Place k F}
    (hPdeg : P.degree = 2)
    (huni : ∀ R', h.pt hF hx hxt R' = h.pt hF hx hxt P → R' = P)
    (hst : h.st hF hx hxt P = nonSplitNodeSubalgebra P)
    {zF : F} (hz_int : zF ∈ P.integers)
    (hnonrat : IsLocalRing.residue P.integers ⟨zF, hz_int⟩ ∉
      Set.range (algebraMap k P.ResidueField)) :
    let C := imageCurve hF hx hxt s i₀
    let _ : C.IsCurveOver k := h.isCurveOver hF hx hxt
    let Q := h.pt hF hx hxt P
    let z := (h.eC hF hx hxt).symm zF
    pencilStalk k C z Q = (integralClosureLocal k C Q).toSubmodule ∧
      pencilStalkLocalDeg k C z Q = 1 ∧ ¬ IsPrincipalPencilStalk k C z Q := by
  classical
  intro C _ Q z
  let eC := h.eC hF hx hxt
  have hez : eC z = zF := eC.apply_symm_apply zF
  have hbr : branches k C Q = {P.map eC.symm} := h.branches_eq_singleton hF hx hxt P huni
  have hic : ∀ w, w ∈ integralClosureLocal k C Q ↔ eC w ∈ P.integers := fun w ↦ by
    rw [mem_integralClosureLocal_iff_forall_branches, hbr]
    simp only [Set.mem_singleton_iff, forall_eq, Place.mem_integers_map_iff, AlgEquiv.symm_symm]
  have hloc : ∀ w, w ∈ localSubring k C Q ↔ eC w ∈ nonSplitNodeSubalgebra P := fun w ↦ by
    rw [← h.mem_stalk_iff hF hx hxt Q w, ← h.st_def hF hx hxt P, hst]
  have hpen_eq : pencilStalk k C z Q = (integralClosureLocal k C Q).toSubmodule := by
    ext w; rw [mem_pencilStalk_iff, Subalgebra.mem_toSubmodule, hic]
    refine ⟨fun ⟨a, b, ha, hb, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rw [hw, map_add, map_mul, hez]
      exact add_mem ((mem_nonSplitNodeSubalgebra_iff P _).mp ((hloc a).mp ha)).1
        (mul_mem hz_int ((mem_nonSplitNodeSubalgebra_iff P _).mp ((hloc b).mp hb)).1)
    · let resZ : P.ResidueField := IsLocalRing.residue P.integers ⟨zF, hz_int⟩
      have hlin2 : LinearIndependent k ![((1 : P.ResidueField)), resZ] := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have hsum : algebraMap k P.ResidueField (c 0) +
            algebraMap k P.ResidueField (c 1) * resZ = 0 := by
          simpa [Fin.sum_univ_two, Algebra.smul_def] using hc
        have hc1 : c 1 = 0 := by
          by_contra h1; apply hnonrat; refine ⟨-(c 0 / c 1), ?_⟩
          have h1' : algebraMap k P.ResidueField (c 1) ≠ 0 :=
            fun h0 ↦ h1 ((algebraMap k P.ResidueField).injective (by simpa using h0))
          rw [map_neg, map_div₀]; field_simp [h1']; linear_combination -hsum
        have hc0 : c 0 = 0 := (algebraMap k P.ResidueField).injective (by simpa [hc1] using hsum)
        fin_cases i <;> assumption
      have : Module.Finite k P.ResidueField := P.finiteDimensional_residueField hF
      have htop2 : Submodule.span k (Set.range ![((1 : P.ResidueField)), resZ]) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hlin2, Fintype.card_fin, ← P.degree_eq_finrank, hPdeg])
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k
        (x := IsLocalRing.residue P.integers ⟨eC w, hw⟩)).mp (htop2.symm ▸ Submodule.mem_top)
      have hres_eq : IsLocalRing.residue P.integers ⟨eC w, hw⟩ =
          algebraMap k P.ResidueField (c 0) + algebraMap k P.ResidueField (c 1) * resZ := by
        rw [← hc, Fin.sum_univ_two]; simp [Algebra.smul_def]
      let aF := eC w - algebraMap k F (c 1) * zF
      have haF_int : aF ∈ P.integers := sub_mem hw (mul_mem (P.algebraMap_mem_integers _) hz_int)
      have haF_ns : aF ∈ nonSplitNodeSubalgebra P := (mem_nonSplitNodeSubalgebra_iff P aF).mpr
        ⟨haF_int, ⟨c 0, by
          rw [show (⟨aF, haF_int⟩ : P.integers) = ⟨eC w, hw⟩ - algebraMap k P.integers (c 1) *
              ⟨zF, hz_int⟩ from Subtype.ext rfl, map_sub, map_mul, hres_eq,
            ← Place.algebraMap_residueField]
          change _ = _ + _ * resZ - _ * resZ; ring⟩⟩
      refine ⟨eC.symm aF, algebraMap k C.functionField (c 1), (hloc _).mpr (by simpa using haF_ns),
        Subalgebra.algebraMap_mem _ _, eC.injective ?_⟩
      rw [map_add, map_mul, hez, AlgEquiv.apply_symm_apply, eC.commutes]; dsimp only [aF]; ring
  have hdeg1 : pencilStalkLocalDeg k C z Q = 1 := by
    have hns := (h.isNonSplit_and_gorenstein_of_st_eq hF hx hxt P hPdeg huni hst).1
    have h2' := ((isNonSplitSingularity_iff Q).mp hns).2.1
    rw [singularityDegree_def] at h2'
    rw [pencilStalkLocalDeg, hpen_eq]; exact h2'
  refine ⟨hpen_eq, hdeg1, ?_⟩
  rintro ⟨u, hu0, hu⟩
  have hu_pen : u ∈ pencilStalk k C z Q := (hu u).mpr ⟨1, one_mem _, (mul_one u).symm⟩
  rw [hpen_eq, Subalgebra.mem_toSubmodule, hic] at hu_pen
  obtain ⟨r₁, hr₁, h1eq⟩ := (hu 1).mp (by rw [hpen_eq, Subalgebra.mem_toSubmodule]; exact one_mem _)
  have hr₁_int : eC r₁ ∈ P.integers :=
    ((mem_nonSplitNodeSubalgebra_iff P _).mp ((hloc r₁).mp hr₁)).1
  obtain ⟨r₂, hr₂, hzeq⟩ := (hu z).mp (by
    rw [hpen_eq, Subalgebra.mem_toSubmodule, hic, hez]; exact hz_int)
  obtain ⟨c₁, hc₁⟩ := ((mem_nonSplitNodeSubalgebra_iff P _).mp ((hloc r₁).mp hr₁)).2
  obtain ⟨c₂, hc₂⟩ := ((mem_nonSplitNodeSubalgebra_iff P _).mp ((hloc r₂).mp hr₂)).2
  have hmul_res : IsLocalRing.residue P.integers ⟨eC u, hu_pen⟩ *
      algebraMap k P.ResidueField c₁ = 1 := by
    rw [hc₁, ← map_mul, show (⟨eC u, hu_pen⟩ * ⟨eC r₁, hr₁_int⟩ : P.integers) = 1 from
      Subtype.ext (by change eC u * eC r₁ = 1; rw [← map_mul, ← h1eq, map_one]), map_one]
  have hc₁0 : c₁ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, mul_zero] at hmul_res; exact zero_ne_one hmul_res
  have hres_u : IsLocalRing.residue P.integers ⟨eC u, hu_pen⟩ =
      (algebraMap k P.ResidueField c₁)⁻¹ := eq_inv_of_mul_eq_one_left hmul_res
  have hz_sub : (⟨zF, hz_int⟩ : P.integers) = ⟨eC u, hu_pen⟩ *
      ⟨eC r₂, ((mem_nonSplitNodeSubalgebra_iff P _).mp ((hloc r₂).mp hr₂)).1⟩ :=
    Subtype.ext (by change zF = eC u * eC r₂; rw [← map_mul, ← hzeq, hez])
  refine hnonrat ⟨c₂ / c₁, ?_⟩
  rw [hz_sub, map_mul, hres_u, ← hc₂, map_div₀]; ring

/-- At a smooth rational place `P` (`deg P = 1`, `𝒪_Q = 𝒪_P`) where `v_P(zF) = -2`, the pencil
stalk `ℱ_Q = 𝒪_Q + z · 𝒪_Q` is principal (generated by `z`) and has local degree `2`. -/
theorem IsBirationalChart.pencilStalk_smooth_ord_neg_two {P : Place k F}
    (hdeg1 : P.degree = 1) (hst : ∀ w : F, w ∈ h.st hF hx hxt P ↔ w ∈ P.integers)
    {zF π : F} (hz0 : zF ≠ 0) (hz_ord : P.ord zF = -2) (hπ_ord : P.ord π = 1) :
    let C := imageCurve hF hx hxt s i₀
    let _ : C.IsCurveOver k := h.isCurveOver hF hx hxt
    let Q := h.pt hF hx hxt P
    let z := (h.eC hF hx hxt).symm zF
    pencilStalkLocalDeg k C z Q = 2 ∧ IsPrincipalPencilStalk k C z Q := by
  classical
  intro C _ Q z
  let eC := h.eC hF hx hxt
  have hez : eC z = zF := eC.apply_symm_apply zF
  have hπ0 : π ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hπ_ord; omega
  have hloc : ∀ w : C.functionField, w ∈ localSubring k C Q ↔ eC w ∈ P.integers := fun w ↦ by
    rw [← h.mem_stalk_iff hF hx hxt Q w, ← h.st_def hF hx hxt P]; exact hst (eC w)
  have hprin : IsPrincipalPencilStalk k C z Q := by
    refine ⟨z, fun h0 ↦ hz0 (hez ▸ h0 ▸ map_zero eC), fun w ↦ ?_⟩
    rw [mem_pencilStalk_iff]
    refine ⟨fun ⟨a, b, ha, hb, hw⟩ ↦ ⟨eC.symm (eC a / zF) + b,
        add_mem ((hloc _).mpr ?_) hb, ?_⟩,
      fun ⟨r, hr, hw⟩ ↦ ⟨0, r, zero_mem _, hr, by rw [zero_add, hw]⟩⟩
    · rw [AlgEquiv.apply_symm_apply]
      by_cases ha0 : eC a = 0
      · rw [ha0, zero_div]; exact zero_mem _
      · rw [P.mem_integers_iff_ord_nonneg, P.ord_div ha0 hz0, hz_ord]
        have := P.mem_integers_iff_ord_nonneg.mp ((hloc a).mp ha); omega
    · apply eC.injective
      rw [hw, map_add, map_mul, map_mul, map_add, hez, AlgEquiv.apply_symm_apply]
      field_simp [hz0]
  let M : Submodule k F :=
    { carrier := {w | w = 0 ∨ -2 ≤ P.ord w}
      zero_mem' := Or.inl rfl
      add_mem' := fun {a b} ha hb ↦ by
        by_cases hab : a + b = 0
        · exact Or.inl hab
        · rcases ha with rfl | ha
          · simpa using hb
          · rcases hb with rfl | hb
            · simpa using Or.inr ha
            · exact Or.inr ((le_min ha hb).trans (P.min_ord_le_ord_add hab))
      smul_mem' := fun c {a} ha ↦ by
        by_cases hca : c • a = 0
        · exact Or.inl hca
        · rcases ha with rfl | ha
          · simp at hca
          · right; rw [Algebra.smul_def, P.ord_mul ((_root_.map_ne_zero _).mpr fun h0 ↦
              hca (by simp [h0])) (fun h0 ↦ hca (by simp [h0])), P.ord_algebraMap, zero_add]
            exact ha }
  let O : Submodule k F :=
    { carrier := P.integers
      zero_mem' := zero_mem _
      add_mem' := fun ha hb ↦ add_mem ha hb
      smul_mem' := fun c _ ha ↦ by
        rw [Algebra.smul_def]; exact mul_mem (P.algebraMap_mem_integers c) ha }
  have hpen_iff : ∀ w : C.functionField, w ∈ pencilStalk k C z Q ↔ eC w ∈ M := fun w ↦ by
    rw [mem_pencilStalk_iff]
    refine ⟨fun ⟨a, b, ha, hb, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rw [hw, map_add, map_mul, hez]
      have haM : eC a ∈ M := by
        by_cases h0 : eC a = 0
        · exact Or.inl h0
        · exact Or.inr (by have := P.mem_integers_iff_ord_nonneg.mp ((hloc a).mp ha); omega)
      have hbM : zF * eC b ∈ M := by
        by_cases h0 : eC b = 0
        · rw [h0, mul_zero]; exact Or.inl rfl
        · right; rw [P.ord_mul hz0 h0, hz_ord]
          have := P.mem_integers_iff_ord_nonneg.mp ((hloc b).mp hb); omega
      exact M.add_mem haM hbM
    · refine ⟨0, eC.symm (eC w / zF), zero_mem _, (hloc _).mpr ?_, ?_⟩
      · rw [AlgEquiv.apply_symm_apply]
        rcases hw with h0 | hord
        · rw [h0, zero_div]; exact zero_mem _
        · by_cases hw0 : eC w = 0
          · rw [hw0, zero_div]; exact zero_mem _
          · rw [P.mem_integers_iff_ord_nonneg, P.ord_div hw0 hz0, hz_ord]; omega
      · apply eC.injective; rw [zero_add, map_mul, hez, AlgEquiv.apply_symm_apply]; field_simp [hz0]
  let eM : (pencilStalk k C z Q) ≃ₗ[k] M :=
    { toFun := fun w ↦ ⟨eC w.1, (hpen_iff w.1).mp w.2⟩
      invFun := fun w ↦ ⟨eC.symm w.1, (hpen_iff _).mpr (by simp [w.2])⟩
      left_inv := fun _ ↦ Subtype.ext (eC.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (eC.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eC _ _)
      map_smul' := fun c w ↦ Subtype.ext (by
        change eC (c • w.1) = c • eC w.1; exact map_smul eC c w.1) }
  let heqv := Submodule.Quotient.equiv
    ((localSubring k C Q).toSubmodule.comap (pencilStalk k C z Q).subtype)
    (O.comap M.subtype) eM (Submodule.ext fun w ↦ by
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        Subalgebra.mem_toSubmodule, LinearEquiv.coe_coe]
      exact ⟨fun ⟨u, hu, huw⟩ ↦ (congrArg Subtype.val huw).symm ▸ (hloc u.1).mp hu,
        fun hw ↦ ⟨eM.symm w, (hloc _).mpr (by
          change eC (eC.symm w.1) ∈ P.integers; rw [eC.apply_symm_apply]; exact hw),
          eM.apply_symm_apply w⟩⟩)
  refine ⟨?_, hprin⟩
  rw [pencilStalkLocalDeg, heqv.finrank_eq]
  have hzM : zF ∈ M := Or.inr (by omega)
  have hzπM : zF * π ∈ M := Or.inr (by rw [P.ord_mul hz0 hπ0, hz_ord, hπ_ord]; norm_num)
  let q := (O.comap M.subtype).mkQ
  let v : Fin 2 → M ⧸ O.comap M.subtype := ![q ⟨zF, hzM⟩, q ⟨zF * π, hzπM⟩]
  have hv_lin : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmem : c 0 • zF + c 1 • (zF * π) ∈ P.integers := by
      have h0 : q (c 0 • ⟨zF, hzM⟩ + c 1 • ⟨zF * π, hzπM⟩) = 0 := by
        rw [map_add, map_smul, map_smul]; simpa [v, Fin.sum_univ_two] using hc
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    have hnn := P.mem_integers_iff_ord_nonneg.mp hmem
    have hc0 : c 0 = 0 := by
      by_contra hne
      have ho0 : P.ord (c 0 • zF) = -2 := by
        rw [Algebra.smul_def, P.ord_mul ((_root_.map_ne_zero _).mpr hne) hz0,
          P.ord_algebraMap, hz_ord]; norm_num
      by_cases hc1 : c 1 = 0
      · simp only [hc1, zero_smul, add_zero] at hnn; omega
      · have ho1 : P.ord (c 1 • (zF * π)) = -1 := by
          rw [Algebra.smul_def, P.ord_mul ((_root_.map_ne_zero _).mpr hc1) (mul_ne_zero hz0 hπ0),
            P.ord_algebraMap, P.ord_mul hz0 hπ0, hz_ord, hπ_ord]; norm_num
        rw [P.ord_add_eq_min_of_ord_ne (smul_ne_zero hne hz0)
          (smul_ne_zero hc1 (mul_ne_zero hz0 hπ0)) (by omega), ho0, ho1] at hnn; omega
    have hc1 : c 1 = 0 := by
      by_contra hne; simp only [hc0, zero_smul, zero_add] at hnn
      rw [Algebra.smul_def, P.ord_mul ((_root_.map_ne_zero _).mpr hne) (mul_ne_zero hz0 hπ0),
        P.ord_algebraMap, P.ord_mul hz0 hπ0, hz_ord, hπ_ord] at hnn; omega
    intro i; fin_cases i <;> assumption
  have hv_span : Submodule.span k (Set.range v) = ⊤ := by
    rw [eq_top_iff]; rintro w _; obtain ⟨⟨u, huM⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have hres_const : ∀ t : F, t ∈ P.integers →
        ∃ a : k, t - algebraMap k F a = 0 ∨ 1 ≤ P.ord (t - algebraMap k F a) := fun t ht ↦ by
      let a :=
        (P.residueFieldEquivOfDegreeEqOne hdeg1).symm (IsLocalRing.residue P.integers ⟨t, ht⟩)
      refine ⟨a, ?_⟩
      by_cases h0 : t - algebraMap k F a = 0
      · exact Or.inl h0
      · right
        have hsub : t - algebraMap k F a ∈ P.integers := sub_mem ht (P.algebraMap_mem_integers a)
        have hres0 : IsLocalRing.residue P.integers ⟨t - algebraMap k F a, hsub⟩ = 0 := by
          rw [show (⟨t - algebraMap k F a, hsub⟩ : P.integers) =
              ⟨t, ht⟩ - algebraMap k P.integers a from Subtype.ext rfl, map_sub,
            ← Place.algebraMap_residueField, ← Place.residueFieldEquivOfDegreeEqOne_apply P hdeg1]
          simp [a]
        have := (P.residue_eq_zero_iff_ord_pos (f := ⟨t - algebraMap k F a, hsub⟩) h0).mp hres0
        dsimp only at this; omega
    have huz : u / zF ∈ P.integers := by
      rcases huM with rfl | huord
      · rw [zero_div]; exact zero_mem _
      · by_cases hu0 : u = 0
        · rw [hu0, zero_div]; exact zero_mem _
        · rw [P.mem_integers_iff_ord_nonneg, P.ord_div hu0 hz0, hz_ord]; omega
    obtain ⟨a₀, ha₀⟩ := hres_const (u / zF) huz
    let u₁ := u - a₀ • zF
    have hu₁ : u₁ / (zF * π) ∈ P.integers := by
      have hfac : u₁ = zF * (u / zF - algebraMap k F a₀) := by
        dsimp only [u₁]; rw [Algebra.smul_def]; field_simp [hz0]
      rcases ha₀ with h0 | hpos
      · rw [hfac, h0, mul_zero, zero_div]; exact zero_mem _
      · have hu₁0 : u₁ ≠ 0 := by
          rw [hfac]; exact mul_ne_zero hz0 fun hc ↦ by rw [hc, Place.ord_zero] at hpos; omega
        rw [P.mem_integers_iff_ord_nonneg, P.ord_div hu₁0 (mul_ne_zero hz0 hπ0),
          hfac, P.ord_mul hz0 (fun hc ↦ by rw [hc, Place.ord_zero] at hpos; omega),
          P.ord_mul hz0 hπ0, hz_ord, hπ_ord]; omega
    obtain ⟨a₁, ha₁⟩ := hres_const (u₁ / (zF * π)) hu₁
    have hrem : u - (a₀ • zF + a₁ • (zF * π)) ∈ P.integers := by
      have hfac : u - (a₀ • zF + a₁ • (zF * π)) =
          (zF * π) * (u₁ / (zF * π) - algebraMap k F a₁) := by
        dsimp only [u₁]; rw [Algebra.smul_def, Algebra.smul_def]; field_simp [hz0, hπ0]; ring
      rcases ha₁ with h0 | hpos
      · rw [hfac, h0, mul_zero]; exact zero_mem _
      · rw [P.mem_integers_iff_ord_nonneg, hfac,
          P.ord_mul (mul_ne_zero hz0 hπ0) (fun hc ↦ by rw [hc, Place.ord_zero] at hpos; omega),
          P.ord_mul hz0 hπ0, hz_ord, hπ_ord]; omega
    have hq_eq : q ⟨u, huM⟩ = a₀ • v 0 + a₁ • v 1 := by
      apply sub_eq_zero.mp
      have h0 : q (⟨u, huM⟩ - (a₀ • ⟨zF, hzM⟩ + a₁ • ⟨zF * π, hzπM⟩)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hrem
      rw [map_sub, map_add, map_smul, map_smul] at h0; exact h0
    change q ⟨u, huM⟩ ∈ Submodule.span k (Set.range v); rw [hq_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [← finrank_top, ← hv_span, finrank_span_eq_card hv_lin, Fintype.card_fin]

end PencilStalkImageCurve

attribute [nolint defsWithUnderscore] conductorSubmodule IsGorensteinPoint IsBirationalChart
  IsBirationalChart.eC IsBirationalChart.pt IsBirationalChart.st pencilStalk pencilStalkLocalDeg
  IsPrincipalPencilStalk
end Papers.arxiv_2609_22557
