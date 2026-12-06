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

public import Papers.arxiv_2607_26446.IPStarRecurrence
public import Papers.arxiv_2607_26446.ZeroDimExtension

import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Section 4 (Part 2): Characterizations of Denseness of Distal Points

This module formalizes Theorem 4.5 and Theorem 1.4 of Su Gao, Hanfeng Li, and Ruiwen Li, *On the
denseness of distal points* (`arXiv:2607.26446v1`), under standard Lean axioms:

- **Theorem 4.5** (`tfae_dense_isDistalPoint_shiftSpace`,
  `dense_isDistalPoint_shiftSpace_iff_exists_effective_pointDistal`,
  `dense_isDistalPoint_shiftSpace_iff_exists_isMinimal_trivialStabilizer`,
  `dense_isDistalPoint_shiftSpace_iff_exists_zeroDim_isMinimal_trivialStabilizer`): for any
  countable discrete group $G$ and any finite discrete alphabet $A$ with $|A| \ge 2$, equivalence
  of the six characterizations of denseness of distal points in $(A^G, G)$.
- **Theorem 1.4** (`dense_isDistalPoint_bernoulliShift_iff`): specialization to the Bernoulli
  shift $(2^G, G)$ for countable (in particular countably infinite) groups $G$.
-/

public section

open Filter Function Set Topology
open scoped Uniformity

namespace Papers.arxiv_2607_26446

universe u v

/-! ### Internal Orbit-Closure and Clopen-Separation Helpers -/

private def orbitClosureSubMulAction (G : Type u) {Z : Type u} [Group G] [TopologicalSpace Z]
    [MulAction G Z] [ContinuousConstSMul G Z] (z : Z) : SubMulAction G Z where
  carrier := closure (MulAction.orbit G z)
  smul_mem' h w hw := by
    have himg : h • w ∈ (h • ·) '' closure (MulAction.orbit G z) := ⟨w, hw, rfl⟩
    have hsub := image_closure_subset_closure_image (continuous_const_smul h) himg
    refine closure_mono ?_ hsub
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨h * g, mul_smul h g z⟩

private theorem metrizableSpace_countable_pi {ι : Type*} [Countable ι] {A : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace.MetrizableSpace (A i)] :
    TopologicalSpace.MetrizableSpace (∀ i, A i) :=
  let _ : ∀ i, UniformSpace (A i) := fun i ↦ TopologicalSpace.pseudoMetrizableSpaceUniformity (A i)
  have _ : ∀ i, IsCountablyGenerated (𝓤 (A i)) :=
    fun i ↦ TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (A i)
  inferInstance

private theorem orbitClosure_properties {G : Type u} {Z : Type u} [Group G] [UniformSpace Z]
    [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z] [MulAction G Z]
    [ContinuousConstSMul G Z] {z : Z} (hz : IsDistalPoint G z) :
    let Y : Type u := ↥(orbitClosureSubMulAction G z)
    let z₀ : Y := ⟨z, subset_closure (MulAction.mem_orbit_self z)⟩
    CompactSpace Y ∧ TopologicalSpace.MetrizableSpace Y ∧ ContinuousConstSMul G Y ∧
      Dense (MulAction.orbit G z₀) ∧ IsDistalPoint G z₀ ∧
      IsPointDistalAction G Y ∧ MulAction.IsMinimal G Y := by
  intro Y z₀
  have hKcpt : CompactSpace Y := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hMet : TopologicalSpace.MetrizableSpace Y :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  have hCS : ContinuousConstSMul G Y :=
    ⟨fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩
  have hDense : Dense (MulAction.orbit G z₀) := by
    rw [dense_iff_inter_open]
    intro W hWo ⟨y, hyW⟩
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hWo
    obtain ⟨w, hwV, ⟨g, rfl⟩⟩ := mem_closure_iff.mp y.2 V hVo hyW
    exact ⟨g • z₀, hwV, ⟨g, rfl⟩⟩
  have hDist : IsDistalPoint G z₀ := by
    rw [isDistalPoint_iff]
    intro y _ hprox
    have hproxZ : MulAction.Proximal G z y.1 :=
      hprox.map_of_uniformContinuous uniformContinuous_subtype_val (fun _ _ ↦ rfl)
    exact Subtype.ext (isDistalPoint_iff.mp hz y.1 y.2 hproxZ)
  have hPD : IsPointDistalAction G Y := isPointDistalAction_iff.mpr ⟨z₀, hDense, hDist⟩
  have hMin : MulAction.IsMinimal G Y := hPD.isMinimal
  exact ⟨hKcpt, hMet, hCS, hDense, hDist, hPD, hMin⟩

private theorem exists_pairwiseDisjoint_isClopen_of_injective {X ι : Type*} [Finite ι]
    [TopologicalSpace X] [T2Space X] [ZeroDimensionalSpace X] {f : ι → X} (hf : Injective f) :
    ∃ C : ι → Set X, (∀ i, IsClopen (C i)) ∧ (∀ i, f i ∈ C i) ∧
      ∀ i j, i ≠ j → Disjoint (C i) (C j) := by
  have hexD : ∀ i : ι, ∃ D : Set X, IsClopen D ∧ f i ∈ D ∧ ∀ j : ι, j ≠ i → f j ∉ D := by
    intro i
    let O : Set X := (⋃ (j : ι) (_ : j ≠ i), ({f j} : Set X))ᶜ
    have hOo : IsOpen O := by
      refine (isClosed_iUnion_of_finite fun j ↦ ?_).isOpen_compl
      exact isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton
    have hfiO : f i ∈ O := by
      intro hmem
      obtain ⟨j, hji, hfj⟩ := mem_iUnion₂.mp hmem
      exact hji (hf (mem_singleton_iff.mp hfj).symm)
    obtain ⟨D, hDcl, hfiD, hDO⟩ := exists_isClopen_mem_of_isOpen hOo hfiO
    refine ⟨D, hDcl, hfiD, fun j hji hfjD ↦ ?_⟩
    exact hDO hfjD (mem_iUnion₂.mpr ⟨j, hji, rfl⟩)
  choose D hDcl hfiD hnavoid using hexD
  let C : ι → Set X := fun i ↦ D i ∩ ⋂ (j : ι) (_ : j ≠ i), (D j)ᶜ
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    refine (hDcl i).inter ?_
    exact isClopen_iInter_of_finite fun j ↦ isClopen_iInter_of_finite fun _ ↦ (hDcl j).compl
  · intro i
    exact ⟨hfiD i, mem_iInter₂.mpr fun j hji ↦ hnavoid j i hji.symm⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
    exact mem_iInter₂.mp hzj.2 i hij hzi.1

private theorem diagProd_isMinimal_trivialStabilizer {G I : Type u} [Group G] [Countable I]
    (Xf : I → Type u) [∀ i, UniformSpace (Xf i)] [∀ i, CompactSpace (Xf i)]
    [∀ i, TopologicalSpace.MetrizableSpace (Xf i)] [∀ i, MulAction G (Xf i)]
    [∀ i, ContinuousConstSMul G (Xf i)] (xf : ∀ i : I, Xf i)
    (hxf_dist : ∀ i : I, IsDistalPoint G (xf i))
    (hstab : ∀ g : G, g ≠ 1 → ∃ i : I, g • xf i ≠ xf i) :
    ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X),
      MulAction.IsMinimal G X ∧ ∃ x : X, IsDistalPoint G x ∧ HasTrivialStabilizer G x := by
  let P : Type u := ∀ i : I, Xf i
  have _ : TopologicalSpace.MetrizableSpace P := metrizableSpace_countable_pi
  have _ : ContinuousConstSMul G P :=
    ⟨fun g ↦ continuous_pi fun i ↦ (continuous_const_smul g).comp (continuous_apply i)⟩
  have hDist_P : IsDistalPoint G (xf : P) := by
    rw [isDistalPoint_iff]
    intro y hy hprox
    funext i
    have hy_i : y i ∈ closure (MulAction.orbit G (xf i)) := by
      have himg : y i ∈ (fun z : P ↦ z i) '' closure (MulAction.orbit G (xf : P)) := ⟨y, hy, rfl⟩
      have hsub := image_closure_subset_closure_image (continuous_apply i) himg
      refine closure_mono ?_ hsub
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    have hprox_i : MulAction.Proximal G (xf i) (y i) :=
      hprox.map_of_uniformContinuous (Pi.uniformContinuous_proj Xf i) (fun _ _ ↦ rfl)
    exact isDistalPoint_iff.mp (hxf_dist i) (y i) hy_i hprox_i
  have hStab_P : HasTrivialStabilizer G (xf : P) := by
    rw [hasTrivialStabilizer_iff]
    intro g hg heq
    obtain ⟨i, hne⟩ := hstab g hg
    exact hne (congrFun heq i)
  obtain ⟨hKcpt, hMet, hCS, -, hDist₀, -, hMin⟩ := orbitClosure_properties hDist_P
  let Y : Type u := ↥(orbitClosureSubMulAction G (xf : P))
  let y₀ : Y := ⟨xf, subset_closure (MulAction.mem_orbit_self (xf : P))⟩
  have hStab₀ : HasTrivialStabilizer G y₀ :=
    hasTrivialStabilizer_iff.mpr fun g hg h ↦
      hasTrivialStabilizer_iff.mp hStab_P g hg (congrArg Subtype.val h)
  exact ⟨Y, inferInstance, hKcpt, hMet, inferInstance, hCS, hMin, ⟨y₀, hDist₀, hStab₀⟩⟩

private theorem exists_zeroDim_of_metric {G X : Type u} [Group G] [Countable G]
    [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsMinimal G X] {x : X} (hx_ip : IsIPStarRecurrentPt G x)
    (hx_stab : HasTrivialStabilizer G x) :
    ∃ (Y : Type u) (_ : UniformSpace Y) (_ : CompactSpace Y)
      (_ : TopologicalSpace.MetrizableSpace Y) (_ : ZeroDimensionalSpace Y) (_ : MulAction G Y)
      (_ : ContinuousConstSMul G Y),
      MulAction.IsMinimal G Y ∧ ∃ y : Y, IsDistalPoint G y ∧ HasTrivialStabilizer G y := by
  have hx_dist : IsDistalPoint G x := isDistalPoint_iff_isIPStarRecurrentPt.mpr hx_ip
  obtain ⟨U, hU, horb⟩ := exists_isZeroDimOpenSeq_avoid_orbit (MulAction.dense_orbit G x)
  have hπ : MulAction.IsFactorMap G (zeroDimExtFactor G hU) :=
    isFactorMap_zeroDimExtFactor G hU
  obtain ⟨z, hz_eq, hz_pre⟩ := preimage_zeroDimExtFactor_eq_singleton hU horb
  have hz_pre' : zeroDimExtFactor G hU ⁻¹' {zeroDimExtFactor G hU z} = {z} := by rwa [hz_eq]
  have hz_dist_π : IsDistalPoint G (zeroDimExtFactor G hU z) := by rwa [hz_eq]
  have hz_dist : IsDistalPoint G z :=
    isDistalPoint_of_preimage_singleton hπ hz_pre' hz_dist_π
  have hz_stab : HasTrivialStabilizer G z := by
    rw [hasTrivialStabilizer_iff]
    intro g hg hgz
    have hgx : g • x = x := by
      rw [← hz_eq, ← hπ.map_smul g z, hgz]
    exact hasTrivialStabilizer_iff.mp hx_stab g hg hgx
  obtain ⟨hKcptY, hMetY, hCSY, -, hDistY, -, hMinY⟩ := orbitClosure_properties hz_dist
  let Y : Type u := ↥(orbitClosureSubMulAction G z)
  let y₀ : Y := ⟨z, subset_closure (MulAction.mem_orbit_self z)⟩
  have hZDY : ZeroDimensionalSpace Y :=
    Topology.IsInducing.subtypeVal.hasSmallInductiveDimensionLT inferInstance
  have hStabY : HasTrivialStabilizer G y₀ :=
    hasTrivialStabilizer_iff.mpr fun g hg h ↦
      hasTrivialStabilizer_iff.mp hz_stab g hg (congrArg Subtype.val h)
  exact ⟨Y, inferInstance, hKcptY, hMetY, hZDY, inferInstance, hCSY, hMinY,
    ⟨y₀, hDistY, hStabY⟩⟩

/-! ### Individual Implications for the Six-Way Equivalence -/

/-- Implication `(1) ⇒ (3)`: if distal points are dense in $(A^G, G)$ for finite discrete $A$ with
$|A| \ge 2$, then for every $g \in G \setminus \{1\}$ there exist a compact metrizable
point-distal $G$-space $X$ and a point $x \in X$ with $gx \neq x$. -/
theorem forall_ne_one_exists_pointDistal_of_dense_shiftSpace {G : Type u} {A : Type v}
    [Group G] [Countable G] [UniformSpace A] [DiscreteTopology A] [Finite A]
    (hA : 2 ≤ Nat.card A) (hdense : Dense {x : ShiftSpace G A | IsDistalPoint G x}) :
    ∀ g : G, g ≠ 1 →
      ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
        (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
        (_ : ContinuousConstSMul G X),
        IsPointDistalAction G X ∧ ∃ x : X, g • x ≠ x := by
  classical
  let e : A ≃ Fin (Nat.card A) := Finite.equivFin A
  let a₀ : A := e.symm ⟨0, by omega⟩
  let a₁ : A := e.symm ⟨1, by omega⟩
  have ha₀₁ : a₀ ≠ a₁ := fun h ↦ by
    have hfin : (⟨0, by omega⟩ : Fin (Nat.card A)) = ⟨1, by omega⟩ := e.symm.injective h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val hfin
    omega
  have _ : Nonempty A := ⟨a₀⟩
  let toBool : A → Bool := fun a ↦ decide (a = a₀)
  let Φ : ShiftSpace G A → BernoulliShift G := fun x ↦ ⟨fun h ↦ toBool (x h)⟩
  have hΦ_cont : Continuous Φ :=
    ShiftSpace.continuous_iff.mpr fun h ↦
      (continuous_of_discreteTopology (f := toBool)).comp (ShiftSpace.continuous_eval h)
  have hΦ_smul : ∀ (h : G) (x : ShiftSpace G A), Φ (h • x) = h • Φ x := fun _ _ ↦ rfl
  intro g hg
  let F : Finset G := {1, g}
  let p : F → A := fun k ↦ if k.1 = 1 then a₀ else a₁
  obtain ⟨x, hx_dist, hx_cyl⟩ :=
    (ShiftSpace.dense_iff_forall_cylinder_nonempty.mp hdense) F p
  have hx1 : x 1 = a₀ := by
    simpa [p] using ShiftSpace.mem_cylinder_iff.mp hx_cyl ⟨1, by simp [F]⟩
  have hxg : x g = a₁ := by
    have hval := ShiftSpace.mem_cylinder_iff.mp hx_cyl ⟨g, by simp [F]⟩
    simpa [p, hg] using hval
  let y : BernoulliShift G := Φ x
  have hy_dist : IsDistalPoint G y :=
    isDistalPoint_iff_isOrbitDistalPt.mpr
      ((isDistalPoint_iff_isOrbitDistalPt.mp hx_dist).map_of_continuous hΦ_cont hΦ_smul)
  have hgy_ne : g • y ≠ y := by
    intro heq
    have h1 : decide (x (1 * g) = a₀) = decide (x 1 = a₀) :=
      congrArg (fun z : BernoulliShift G ↦ z 1) heq
    rw [one_mul, hxg, hx1, decide_eq_true rfl] at h1
    exact ha₀₁ (of_decide_eq_true h1).symm
  obtain ⟨hKcpt, hMet, hCS, -, -, hPD, -⟩ := orbitClosure_properties hy_dist
  let Y : Type u := ↥(orbitClosureSubMulAction G y)
  let y₀ : Y := ⟨y, subset_closure (MulAction.mem_orbit_self y)⟩
  exact ⟨Y, inferInstance, hKcpt, hMet, inferInstance, hCS, hPD,
    ⟨y₀, fun h ↦ hgy_ne (congrArg Subtype.val h)⟩⟩

/-- Implication `(3) ⇒ (4)`: in any compact metrizable point-distal $G$-space where $g$ acts
nontrivially, $g$ moves some distal point. -/
theorem forall_ne_one_exists_pointDistal_distalPt_of_exists_pt {G : Type u} [Group G]
    (h3 : ∀ g : G, g ≠ 1 →
      ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
        (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
        (_ : ContinuousConstSMul G X),
        IsPointDistalAction G X ∧ ∃ x : X, g • x ≠ x) :
    ∀ g : G, g ≠ 1 →
      ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
        (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
        (_ : ContinuousConstSMul G X),
        IsPointDistalAction G X ∧ ∃ x : X, IsDistalPoint G x ∧ g • x ≠ x := by
  intro g hg
  obtain ⟨X, iU, iC, iM, iA, iCS, hPD, ⟨x, hgx⟩⟩ := h3 g hg
  obtain ⟨x₀, hdense₀, hdist₀⟩ := isPointDistalAction_iff.mp hPD
  have hex_h : ∃ h : G, g • (h • x₀) ≠ h • x₀ := by
    by_contra! hall
    have hcl : IsClosed {z : X | g • z = z} :=
      isClosed_eq (continuous_const_smul g) continuous_id
    have horb : MulAction.orbit G x₀ ⊆ {z : X | g • z = z} := by
      rintro _ ⟨h, rfl⟩
      exact hall h
    have huniv : {z : X | g • z = z} = Set.univ :=
      Subset.antisymm (subset_univ _) (hdense₀.closure_eq ▸ closure_minimal horb hcl)
    have hx_fix : x ∈ {z : X | g • z = z} := huniv.symm ▸ mem_univ x
    exact hgx hx_fix
  obtain ⟨h, hgh⟩ := hex_h
  exact ⟨X, iU, iC, iM, iA, iCS, hPD, ⟨h • x₀, hdist₀.smul h, hgh⟩⟩

/-- Implication `(4) ⇒ (5)`: countable diagonal product construction producing a minimal compact
metrizable $G$-space with a distal point having trivial stabilizer. -/
theorem exists_isMinimal_trivialStabilizer_of_forall_ne_one {G : Type u} [Group G] [Countable G]
    (h4 : ∀ g : G, g ≠ 1 →
      ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
        (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
        (_ : ContinuousConstSMul G X),
        IsPointDistalAction G X ∧ ∃ x : X, IsDistalPoint G x ∧ g • x ≠ x) :
    ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X),
      MulAction.IsMinimal G X ∧ ∃ x : X, IsDistalPoint G x ∧ HasTrivialStabilizer G x := by
  by_cases hsub : Subsingleton G
  · let x₀ : ShiftSpace G Unit := default
    have hMin₀ : MulAction.IsMinimal G (ShiftSpace G Unit) :=
      ⟨fun _ ↦ dense_iff_closure_eq.mpr
        (eq_univ_of_forall fun _ ↦ subset_closure ⟨1, Subsingleton.elim _ _⟩)⟩
    have hDist₀ : IsDistalPoint G x₀ :=
      isDistalPoint_iff.mpr fun y _ _ ↦ Subsingleton.elim y x₀
    have hStab₀ : HasTrivialStabilizer G x₀ :=
      hasTrivialStabilizer_iff.mpr fun g hg ↦ absurd (hsub.elim g 1) hg
    exact ⟨ShiftSpace G Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hMin₀, ⟨x₀, hDist₀, hStab₀⟩⟩
  · let I : Type u := {g : G // g ≠ 1}
    have _ : Countable I := Subtype.countable
    choose Xf iUf iCf iMf iAf iCSf hSpec using fun i : I ↦ h4 i.1 i.2
    choose xf hxf_dist hxf_ne using fun i : I ↦ (hSpec i).2
    exact @diagProd_isMinimal_trivialStabilizer G I _ _ Xf iUf iCf iMf iAf iCSf xf hxf_dist
      fun g hg ↦ ⟨⟨g, hg⟩, hxf_ne ⟨g, hg⟩⟩

/-- Implication `(5) ⇒ (6)`: zero-dimensional extension lifting of a minimal compact metrizable
$G$-space with a distal point of trivial stabilizer to a zero-dimensional minimal compact
metrizable $G$-space. -/
theorem exists_zeroDim_isMinimal_trivialStabilizer_of_exists_isMinimal {G : Type u} [Group G]
    [Countable G]
    (h5 : ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X),
      MulAction.IsMinimal G X ∧ ∃ x : X, IsDistalPoint G x ∧ HasTrivialStabilizer G x) :
    ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : ZeroDimensionalSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X),
      MulAction.IsMinimal G X ∧ ∃ x : X, IsDistalPoint G x ∧ HasTrivialStabilizer G x := by
  obtain ⟨X, iU, iC, iM, iA, iCS, hMin, ⟨x, hx_dist, hx_stab⟩⟩ := h5
  have hx_ip : IsIPStarRecurrentPt G x := isDistalPoint_iff_isIPStarRecurrentPt.mp hx_dist
  exact @exists_zeroDim_of_metric G X _ _ (TopologicalSpace.metrizableSpaceMetric X)
    iC iA iCS hMin x hx_ip hx_stab

/-- Implication `(6) ⇒ (1)`: clopen coding from a zero-dimensional minimal compact metrizable
$G$-space with a distal point of trivial stabilizer into $(A^G, G)$ yields dense distal points. -/
theorem dense_isDistalPoint_shiftSpace_of_exists_zeroDim {G : Type u} {A : Type v}
    [Group G] [UniformSpace A] [DiscreteTopology A] [Finite A] (hA : 2 ≤ Nat.card A)
    (h6 : ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : ZeroDimensionalSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X),
      MulAction.IsMinimal G X ∧ ∃ x : X, IsDistalPoint G x ∧ HasTrivialStabilizer G x) :
    Dense {y : ShiftSpace G A | IsDistalPoint G y} := by
  classical
  obtain ⟨X, iU, iC, iM, iZD, iA, iCS, -, ⟨x, hx_dist, hx_stab⟩⟩ := h6
  let e : A ≃ Fin (Nat.card A) := Finite.equivFin A
  let a₀ : A := e.symm ⟨0, by omega⟩
  have _ : Nonempty A := ⟨a₀⟩
  rw [ShiftSpace.dense_iff_forall_cylinder_nonempty]
  intro F p
  have hinj : Injective (fun g : F ↦ g.1 • x) := by
    intro g₁ g₂ heq
    change g₁.1 • x = g₂.1 • x at heq
    ext1
    by_contra hne
    have h1 : g₂.1⁻¹ * g₁.1 ≠ 1 := fun hm ↦ hne (inv_mul_eq_one.mp hm).symm
    have hfix : (g₂.1⁻¹ * g₁.1) • x = x := by
      rw [mul_smul, heq, inv_smul_smul]
    exact hasTrivialStabilizer_iff.mp hx_stab _ h1 hfix
  obtain ⟨C, hC_clopen, hxC, hC_disj⟩ :=
    exists_pairwiseDisjoint_isClopen_of_injective hinj
  let label : X → A := fun z ↦
    if h : ∃ g : F, z ∈ C g then p (Classical.choose h) else a₀
  have hlabel_eq : ∀ (g : F) {z : X}, z ∈ C g → label z = p g := by
    intro g z hz
    dsimp only [label]
    split_ifs with hex
    · congr 1
      by_contra hne
      exact Set.disjoint_left.mp (hC_disj (Classical.choose hex) g hne)
        (Classical.choose_spec hex) hz
    · exact absurd ⟨g, hz⟩ hex
  have hlabel_cont : Continuous label := by
    rw [continuous_iff_continuousAt]
    intro z₀
    rw [ContinuousAt, nhds_discrete A, tendsto_pure]
    by_cases hz : ∃ g : F, z₀ ∈ C g
    · obtain ⟨g, hzCg⟩ := hz
      refine Filter.mem_of_superset ((hC_clopen g).isOpen.mem_nhds hzCg) fun z hz' ↦ ?_
      change label z = label z₀
      rw [hlabel_eq g hz', hlabel_eq g hzCg]
    · let U₀ : Set X := (⋃ g : F, C g)ᶜ
      have hU₀o : IsOpen U₀ :=
        (isClosed_iUnion_of_finite fun g ↦ (hC_clopen g).isClosed).isOpen_compl
      have hzU₀ : z₀ ∈ U₀ := fun hmem ↦ hz (mem_iUnion.mp hmem)
      refine Filter.mem_of_superset (hU₀o.mem_nhds hzU₀) fun z hz' ↦ ?_
      have hnot : ¬ ∃ g : F, z ∈ C g := fun ⟨g, hg⟩ ↦ hz' (mem_iUnion.mpr ⟨g, hg⟩)
      change label z = label z₀
      dsimp only [label]
      split_ifs
      rfl
  let π : X → ShiftSpace G A := fun z ↦ ⟨fun g ↦ label (g • z)⟩
  have hπ_cont : Continuous π :=
    ShiftSpace.continuous_iff.mpr fun g ↦ hlabel_cont.comp (continuous_const_smul g)
  have hπ_smul : ∀ (h : G) (z : X), π (h • z) = h • π z := by
    intro h z
    ext g
    change label (g • (h • z)) = label ((g * h) • z)
    rw [mul_smul]
  have hπx_dist : IsDistalPoint G (π x) :=
    isDistalPoint_iff_isOrbitDistalPt.mpr
      ((isDistalPoint_iff_isOrbitDistalPt.mp hx_dist).map_of_continuous hπ_cont hπ_smul)
  have hπx_cyl : π x ∈ ShiftSpace.cylinder F p := by
    rw [ShiftSpace.mem_cylinder_iff]
    intro g
    exact hlabel_eq g (hxC g)
  exact ⟨π x, hπx_dist, hπx_cyl⟩

/-- Implication `(5) ⇒ (2)`: any minimal action with a distal point of trivial stabilizer is both
effective and point-distal. -/
theorem exists_effective_pointDistal_of_exists_isMinimal {G : Type u} [Group G]
    (h5 : ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X),
      MulAction.IsMinimal G X ∧ ∃ x : X, IsDistalPoint G x ∧ HasTrivialStabilizer G x) :
    ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X),
      IsEffectiveAction G X ∧ IsPointDistalAction G X := by
  obtain ⟨X, iU, iC, iM, iA, iCS, hMin, ⟨x, hx_dist, hx_stab⟩⟩ := h5
  refine ⟨X, iU, iC, iM, iA, iCS, ?_, ?_⟩
  · exact isEffectiveAction_iff.mpr fun g hg ↦ ⟨x, hasTrivialStabilizer_iff.mp hx_stab g hg⟩
  · exact isPointDistalAction_iff.mpr ⟨x, MulAction.dense_orbit G x, hx_dist⟩

/-- Implication `(2) ⇒ (3)`: an effective point-distal action witnesses point-distal separation of
every non-identity group element. -/
theorem forall_ne_one_exists_pointDistal_of_exists_effective {G : Type u} [Group G]
    (h2 : ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
      (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X),
      IsEffectiveAction G X ∧ IsPointDistalAction G X) :
    ∀ g : G, g ≠ 1 →
      ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
        (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
        (_ : ContinuousConstSMul G X),
        IsPointDistalAction G X ∧ ∃ x : X, g • x ≠ x := by
  obtain ⟨X, iU, iC, iM, iA, iCS, hEff, hPD⟩ := h2
  intro g hg
  exact ⟨X, iU, iC, iM, iA, iCS, hPD, isEffectiveAction_iff.mp hEff g hg⟩

/-! ### Main Equivalence Theorems -/

/-- **Six-Way Equivalence for Denseness of Distal Points**: for a countable discrete group $G$ and
a finite discrete alphabet $A$ with $|A| \ge 2$, the following six conditions are equivalent:
1. Distal points are dense in $(A^G, G)$.
2. $G$ admits an effective point-distal continuous action on a compact metrizable space.
3. For every $g \in G \setminus \{1\}$, $G$ admits a point-distal continuous action on a compact
   metrizable space $X$ with $gx \neq x$ for some $x \in X$.
4. For every $g \in G \setminus \{1\}$, $G$ admits a point-distal continuous action on a compact
   metrizable space $X$ with $gx \neq x$ for some distal point $x \in X$.
5. $G$ admits a minimal continuous action on a compact metrizable space $X$ possessing a distal
   point with trivial stabilizer.
6. $G$ admits a minimal continuous action on a zero-dimensional compact metrizable space $X$
   possessing a distal point with trivial stabilizer. -/
theorem tfae_dense_isDistalPoint_shiftSpace (G : Type u) (A : Type v) [Group G] [Countable G]
    [UniformSpace A] [DiscreteTopology A] [Finite A] (hA : 2 ≤ Nat.card A) :
    [Dense {x : ShiftSpace G A | IsDistalPoint G x},
     ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
       (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
       (_ : ContinuousConstSMul G X),
       IsEffectiveAction G X ∧ IsPointDistalAction G X,
     ∀ g : G, g ≠ 1 →
       ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
         (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
         (_ : ContinuousConstSMul G X),
         IsPointDistalAction G X ∧ ∃ x : X, g • x ≠ x,
     ∀ g : G, g ≠ 1 →
       ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
         (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
         (_ : ContinuousConstSMul G X),
         IsPointDistalAction G X ∧ ∃ x : X, IsDistalPoint G x ∧ g • x ≠ x,
     ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
       (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
       (_ : ContinuousConstSMul G X),
       MulAction.IsMinimal G X ∧ ∃ x : X, IsDistalPoint G x ∧ HasTrivialStabilizer G x,
     ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
       (_ : TopologicalSpace.MetrizableSpace X) (_ : ZeroDimensionalSpace X) (_ : MulAction G X)
       (_ : ContinuousConstSMul G X),
       MulAction.IsMinimal G X ∧ ∃ x : X, IsDistalPoint G x ∧ HasTrivialStabilizer G x].TFAE := by
  tfae_have 1 → 3 := forall_ne_one_exists_pointDistal_of_dense_shiftSpace hA
  tfae_have 3 → 4 := forall_ne_one_exists_pointDistal_distalPt_of_exists_pt
  tfae_have 4 → 5 := exists_isMinimal_trivialStabilizer_of_forall_ne_one
  tfae_have 5 → 6 := exists_zeroDim_isMinimal_trivialStabilizer_of_exists_isMinimal
  tfae_have 6 → 1 := dense_isDistalPoint_shiftSpace_of_exists_zeroDim hA
  tfae_have 5 → 2 := exists_effective_pointDistal_of_exists_isMinimal
  tfae_have 2 → 3 := forall_ne_one_exists_pointDistal_of_exists_effective
  tfae_finish

/-- Equivalence `(1) ↔ (2)`: for a countable group $G$ and finite discrete $A$ with $|A| \ge 2$,
distal points are dense in $(A^G, G)$ if and only if $G$ admits an effective point-distal
continuous action on some compact metrizable space. -/
theorem dense_isDistalPoint_shiftSpace_iff_exists_effective_pointDistal (G : Type u) (A : Type v)
    [Group G] [Countable G] [UniformSpace A] [DiscreteTopology A] [Finite A]
    (hA : 2 ≤ Nat.card A) :
    Dense {x : ShiftSpace G A | IsDistalPoint G x} ↔
      ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
        (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
        (_ : ContinuousConstSMul G X),
        IsEffectiveAction G X ∧ IsPointDistalAction G X :=
  (tfae_dense_isDistalPoint_shiftSpace G A hA).out 1 2

/-- Equivalence `(1) ↔ (5)`: distal points are dense in $(A^G, G)$ if and only if $G$ admits a
minimal continuous action on a compact metrizable space with a distal point having trivial
stabilizer. -/
theorem dense_isDistalPoint_shiftSpace_iff_exists_isMinimal_trivialStabilizer (G : Type u)
    (A : Type v) [Group G] [Countable G] [UniformSpace A] [DiscreteTopology A] [Finite A]
    (hA : 2 ≤ Nat.card A) :
    Dense {x : ShiftSpace G A | IsDistalPoint G x} ↔
      ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
        (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
        (_ : ContinuousConstSMul G X),
        MulAction.IsMinimal G X ∧ ∃ x : X, IsDistalPoint G x ∧ HasTrivialStabilizer G x :=
  (tfae_dense_isDistalPoint_shiftSpace G A hA).out 1 5

/-- Equivalence `(1) ↔ (6)`: distal points are dense in $(A^G, G)$ if and only if $G$ admits a
minimal continuous action on a zero-dimensional compact metrizable space with a distal point
having trivial stabilizer. -/
theorem dense_isDistalPoint_shiftSpace_iff_exists_zeroDim_isMinimal_trivialStabilizer (G : Type u)
    (A : Type v) [Group G] [Countable G] [UniformSpace A] [DiscreteTopology A] [Finite A]
    (hA : 2 ≤ Nat.card A) :
    Dense {x : ShiftSpace G A | IsDistalPoint G x} ↔
      ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
        (_ : TopologicalSpace.MetrizableSpace X) (_ : ZeroDimensionalSpace X) (_ : MulAction G X)
        (_ : ContinuousConstSMul G X),
        MulAction.IsMinimal G X ∧ ∃ x : X, IsDistalPoint G x ∧ HasTrivialStabilizer G x :=
  (tfae_dense_isDistalPoint_shiftSpace G A hA).out 1 6

/-- **Characterization of Denseness of Distal Points in the Bernoulli Shift**: for any countable
(in particular any countably infinite) discrete group $G$, the set of all distal points is dense
in $(2^G, G)$ if and only if $G$ admits an effective point-distal continuous action on some
compact metrizable space. -/
theorem dense_isDistalPoint_bernoulliShift_iff (G : Type u) [Group G] [Countable G] :
    Dense {x : BernoulliShift G | IsDistalPoint G x} ↔
      ∃ (X : Type u) (_ : UniformSpace X) (_ : CompactSpace X)
        (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
        (_ : ContinuousConstSMul G X),
        IsEffectiveAction G X ∧ IsPointDistalAction G X :=
  dense_isDistalPoint_shiftSpace_iff_exists_effective_pointDistal G Bool (by simp)

end Papers.arxiv_2607_26446
