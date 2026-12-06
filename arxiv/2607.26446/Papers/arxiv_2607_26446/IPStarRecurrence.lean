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

public import PaperLib.Dynamics.Minimal.EllisSemigroup.AuslanderEllis
public import Papers.arxiv_2607_26446.Defs

import Mathlib.Algebra.Ring.Int.Defs

/-!
# Section 2: Distal Points and IP*-Recurrence

This module formalizes Section 2 of Su Gao, Hanfeng Li, and Ruiwen Li, *On the denseness of distal
points* (`arXiv:2607.26446v1`), under standard Lean axioms:

- Automorphism and conjugation invariance and duality of topological syndetic and thick sets.
- Proposition 2.3 (`isUniformlyRecurrentPt_of_isMinimal`,
  `IsUniformlyRecurrentPt.isMinimalSet_closure_orbit`,
  `IsUniformlyRecurrentPt.isMinimalSet_closure_orbit_of_discrete`): equivalence between minimality
  and uniform recurrence.
- Theorem 2.4 (`auslander_ellis_uniformlyRecurrentPt`): every point is proximal to a uniformly
  recurrent point in its orbit closure.
- Comparison and $G$-invariance of distal and absolutely distal points
  (`IsAbsolutelyDistalPoint.isDistalPoint`, `exists_isDistalPoint_not_isAbsolutelyDistalPoint`,
  `IsDistalPoint.smul`, `IsAbsolutelyDistalPoint.smul`), and Corollary 2.6
  (`IsDistalPoint.isUniformlyRecurrentPt`, `IsDistalPoint.isMinimalSet_closure_orbit`).
- Proposition 2.10 (`isDistalPoint_iff_isIPStarRecurrentPt`): a point in a compact Hausdorff
  uniform system over a monoid is distal if and only if it is IP*-recurrent.
- Proposition 2.11 (`IsIPSet.ramsey`, `IsIPSet.exists_subset_of_finite_cover`): the Ramsey
  property of IP-sets on arbitrary semigroups.
- Proposition 2.12 (`IsIPStarSet.inter`) and the IP*-filter (`ipStarFilter`).
- Left/right translation characterizations of TIP*-sets, Lemma 2.14 (Boolean algebra closure of
  `IsTIPStarSet`), and Lemma 2.15 (`bernoulliShift_isDistalPoint_iff_isTIPStarSet`): a point
  $x \in 2^G$ is distal if and only if $\{g \in G : x(g) = x(e_G)\}$ is a TIP*-set.
-/

public section

open Filter Topology
open scoped Uniformity

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

namespace Papers.arxiv_2607_26446

universe u v

/-! ### Section 2.1: Syndetic/Thick Invariance, Duality, Uniform Recurrence, and Distality -/

/-- Continuous multiplicative-equivalence invariance of `IsTopSyndetic`. -/
theorem IsTopSyndetic.image_mulEquiv {G H : Type*} [Mul G] [Mul H]
    [TopologicalSpace G] [TopologicalSpace H] {S : Set G} (hS : IsTopSyndetic S)
    (π : G ≃* H) (hπ : Continuous π) : IsTopSyndetic (π '' S) := by
  obtain ⟨K, hKne, hKcpt, hK⟩ := isTopSyndetic_iff.mp hS
  refine isTopSyndetic_iff.mpr ⟨π '' K, hKne.image π, hKcpt.image hπ, fun h ↦ ?_⟩
  obtain ⟨k, hkK, hkg⟩ := hK (π.symm h)
  exact ⟨π k, Set.mem_image_of_mem π hkK, ⟨k * π.symm h, hkg, by simp⟩⟩

/-- Topological-automorphism invariance of `IsTopThick`. -/
theorem IsTopThick.image_mulEquiv {G H : Type*} [Mul G] [Mul H]
    [TopologicalSpace G] [TopologicalSpace H] {S : Set G} (hS : IsTopThick S)
    (π : G ≃* H) (hπ_symm : Continuous π.symm) : IsTopThick (π '' S) := by
  rw [isTopThick_iff] at hS ⊢
  intro K hKne hKcpt
  obtain ⟨g, hg⟩ := hS (π.symm '' K) (hKne.image π.symm) (hKcpt.image hπ_symm)
  refine ⟨π g, fun k hk ↦ ?_⟩
  have hk' : π.symm k * g ∈ S := hg (π.symm k) (Set.mem_image_of_mem π.symm hk)
  exact ⟨π.symm k * g, hk', by simp⟩

/-- Conjugation invariance $S \mapsto h^{-1} S h$ of `IsTopSyndetic` in a topological group. -/
theorem IsTopSyndetic.conj {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {S : Set G} (hS : IsTopSyndetic S) (h : G) :
    IsTopSyndetic ((fun g : G ↦ h⁻¹ * g * h) '' S) := by
  have heq : (fun g : G ↦ h⁻¹ * g * h) = ⇑(MulAut.conj h⁻¹) := by ext g; simp
  rw [heq]
  exact hS.image_mulEquiv (MulAut.conj h⁻¹) (by rw [← heq]; fun_prop)

/-- Conjugation invariance $S \mapsto h^{-1} S h$ of `IsTopThick` in a topological group. -/
theorem IsTopThick.conj {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {S : Set G} (hS : IsTopThick S) (h : G) :
    IsTopThick ((fun g : G ↦ h⁻¹ * g * h) '' S) := by
  have heq : (fun g : G ↦ h⁻¹ * g * h) = ⇑(MulAut.conj h⁻¹) := by ext g; simp
  have heq_symm : (fun g : G ↦ h * g * h⁻¹) = ⇑(MulAut.conj h⁻¹).symm := by ext g; simp
  rw [heq]
  exact hS.image_mulEquiv (MulAut.conj h⁻¹) (by rw [← heq_symm]; fun_prop)

/-- Every syndetic subset meets every thick subset in a topological magma/semigroup. -/
theorem IsTopSyndetic.inter_nonempty_of_isTopThick {G : Type u} [Mul G] [TopologicalSpace G]
    {S A : Set G} (hS : IsTopSyndetic S) (hA : IsTopThick A) : (S ∩ A).Nonempty := by
  obtain ⟨K, hKne, hKcpt, hK⟩ := isTopSyndetic_iff.mp hS
  obtain ⟨g, hg⟩ := isTopThick_iff.mp hA K hKne hKcpt
  obtain ⟨k, hkK, hkgS⟩ := hK g
  exact ⟨k * g, hkgS, hg k hkK⟩

/-- Complement duality between `IsTopSyndetic` and `IsTopThick`: $S$ is syndetic if and only if
$G \setminus S$ is not thick. -/
theorem isTopSyndetic_iff_not_isTopThick_compl {G : Type u} [Mul G] [TopologicalSpace G]
    {S : Set G} : IsTopSyndetic S ↔ ¬ IsTopThick Sᶜ := by
  rw [isTopSyndetic_iff, isTopThick_iff]
  push Not
  simp

/-- Complement duality: $S$ is thick if and only if $G \setminus S$ is not syndetic. -/
theorem isTopThick_iff_not_isTopSyndetic_compl {G : Type u} [Mul G] [TopologicalSpace G]
    {S : Set G} : IsTopThick S ↔ ¬ IsTopSyndetic Sᶜ := by
  rw [isTopSyndetic_iff_not_isTopThick_compl, compl_compl, Classical.not_not]

/-- Duality characterization of `IsTopSyndetic`: $S$ is syndetic if and only if $S \cap A \neq
\varnothing$ for every thick subset $A \subseteq G$. -/
theorem isTopSyndetic_iff_forall_isTopThick_inter_nonempty {G : Type u} [Mul G]
    [TopologicalSpace G] {S : Set G} :
    IsTopSyndetic S ↔ ∀ A : Set G, IsTopThick A → (S ∩ A).Nonempty := by
  refine ⟨fun hS A hA ↦ hS.inter_nonempty_of_isTopThick hA, fun h ↦ ?_⟩
  by_contra hnot
  have hcompl : IsTopThick Sᶜ := by
    rwa [isTopSyndetic_iff_not_isTopThick_compl, Classical.not_not] at hnot
  obtain ⟨x, hxS, hxSc⟩ := h Sᶜ hcompl
  exact hxSc hxS

/-- Dual characterization of `IsTopThick`: $A$ is thick if and only if $S \cap A \neq \varnothing$
for every syndetic subset $S \subseteq G$. -/
theorem isTopThick_iff_forall_isTopSyndetic_inter_nonempty {G : Type u} [Mul G]
    [TopologicalSpace G] {A : Set G} :
    IsTopThick A ↔ ∀ S : Set G, IsTopSyndetic S → (S ∩ A).Nonempty := by
  refine ⟨fun hA S hS ↦ hS.inter_nonempty_of_isTopThick hA, fun h ↦ ?_⟩
  by_contra hnot
  have hcompl : IsTopSyndetic Aᶜ := by
    rwa [isTopThick_iff_not_isTopSyndetic_compl, Classical.not_not] at hnot
  obtain ⟨x, hxAc, hxA⟩ := h Aᶜ hcompl
  exact hxAc hxA

/-- In a minimal compact dynamical system $(X, G)$, every point $x \in X$ is uniformly recurrent. -/
theorem isUniformlyRecurrentPt_of_isMinimal {G : Type u} {X : Type v} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] (x : X) :
    IsUniformlyRecurrentPt G x := by
  have hmin := (MulAction.isMinimal_iff_forall_isSyndeticSet_returnTimes (M := G) (X := X)).mp ‹_›
  refine isUniformlyRecurrentPt_iff.mpr fun U hUo hxU ↦ ?_
  have hsyn : Set.IsSyndeticSet {g : G | g • x ∈ U} := by
    rw [← MulAction.returnTimes_def]
    exact hmin x hUo ⟨x, hxU⟩
  exact IsTopSyndetic.of_isSyndeticSet hsyn

/-- If $x \in X$ is uniformly recurrent under a jointly continuous action on a regular space $X$,
then its orbit closure $\overline{Gx}$ is a minimal $G$-invariant closed subset of $X$. -/
theorem IsUniformlyRecurrentPt.isMinimalSet_closure_orbit {G : Type u} {X : Type v} [Monoid G]
    [TopologicalSpace G] [TopologicalSpace X] [RegularSpace X] [MulAction G X]
    [ContinuousSMul G X] {x : X} (hx : IsUniformlyRecurrentPt G x) :
    MulAction.IsMinimalSet G (closure (MulAction.orbit G x)) := by
  rw [MulAction.isMinimalSet_iff]
  refine ⟨⟨x, subset_closure (MulAction.mem_orbit_self x)⟩, isClosed_closure, ?_, ?_⟩
  · intro g y hy
    rcases hy with ⟨z, hz, rfl⟩
    have himg : g • z ∈ (g • ·) '' closure (MulAction.orbit G x) := ⟨z, hz, rfl⟩
    have hsub : (g • ·) '' closure (MulAction.orbit G x) ⊆
        closure ((g • ·) '' MulAction.orbit G x) :=
      image_closure_subset_closure_image (continuous_const_smul g)
    refine closure_mono ?_ (hsub himg)
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨g * m, mul_smul g m x⟩
  · intro L hLK hLne hLcl hLinv
    refine subset_antisymm hLK ?_
    by_cases hxL : x ∈ L
    · refine closure_minimal ?_ hLcl
      rintro _ ⟨g, rfl⟩
      exact hLinv g ⟨x, hxL, rfl⟩
    · exfalso
      obtain ⟨F, ⟨hFnhds, hFcl⟩, hFLc⟩ :=
        (closed_nhds_basis x).mem_iff.mp (hLcl.isOpen_compl.mem_nhds hxL)
      obtain ⟨V, hVF, hVo, hxV⟩ := mem_nhds_iff.mp hFnhds
      obtain ⟨K, -, hKcpt, hK⟩ :=
        isTopSyndetic_iff.mp (isUniformlyRecurrentPt_iff.mp hx V hVo hxV)
      let W : Set X := {z : X | ∃ k ∈ K, k • z ∈ F}
      have hWcl : IsClosed W := by
        rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro z₀ hz₀
        let Ω : Set (G × X) := {p : G × X | p.1 • p.2 ∈ Fᶜ}
        have hΩo : IsOpen Ω := hFcl.isOpen_compl.preimage continuous_smul
        have hsub : K ×ˢ ({z₀} : Set X) ⊆ Ω := by
          rintro ⟨k, z⟩ ⟨hkK, rfl⟩ hkF
          exact hz₀ ⟨k, hkK, hkF⟩
        obtain ⟨u, v, -, hvo, huK, hvz, huv⟩ :=
          generalized_tube_lemma hKcpt isCompact_singleton hΩo hsub
        refine Filter.mem_of_superset (hvo.mem_nhds (hvz rfl)) ?_
        rintro z hzv ⟨k, hkK, hkF⟩
        have hmemΩ : (k, z) ∈ Ω := huv ⟨huK hkK, hzv⟩
        exact hmemΩ hkF
      have horbW : MulAction.orbit G x ⊆ W := by
        rintro _ ⟨g, rfl⟩
        obtain ⟨k, hkK, hkgV⟩ := hK g
        exact ⟨k, hkK, hVF (by simpa [mul_smul] using hkgV)⟩
      have hMW : closure (MulAction.orbit G x) ⊆ W := closure_minimal horbW hWcl
      obtain ⟨y₀, hy₀L⟩ := hLne
      obtain ⟨k, -, hkF⟩ := hMW (hLK hy₀L)
      exact hFLc hkF (hLinv k ⟨y₀, hy₀L, rfl⟩)

/-- Discrete-group specialization: if $x \in X$ is uniformly recurrent under a discrete monoid $G$
acting by continuous maps on a regular space $X$, then $\overline{Gx}$ is minimal. -/
theorem IsUniformlyRecurrentPt.isMinimalSet_closure_orbit_of_discrete {G : Type u} {X : Type v}
    [Monoid G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X] [RegularSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {x : X} (hx : IsUniformlyRecurrentPt G x) :
    MulAction.IsMinimalSet G (closure (MulAction.orbit G x)) :=
  (isUniformlyRecurrentPt_iff_isAlmostPeriodicPt.mp hx).isMinimalSet_closure_orbit

/-- **Auslander–Ellis theorem** for uniform recurrence: in a compact Hausdorff uniform dynamical
system $(X, G)$ over a topological monoid $G$, every point $x \in X$ is proximal to a uniformly
recurrent point $y \in \overline{Gx}$. -/
theorem auslander_ellis_uniformlyRecurrentPt {G : Type u} {X : Type v} [Monoid G]
    [TopologicalSpace G] [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousConstSMul G X] (x : X) :
    ∃ y ∈ closure (MulAction.orbit G x),
      IsUniformlyRecurrentPt G y ∧ MulAction.Proximal G x y := by
  obtain ⟨y, hy_mem, hy_ap, hxy⟩ := MulAction.auslander_ellis (M := G) x
  exact ⟨y, hy_mem, IsUniformlyRecurrentPt.of_isAlmostPeriodicPt hy_ap, hxy⟩

/-- Every absolutely distal point is distal in its orbit closure. -/
theorem IsAbsolutelyDistalPoint.isDistalPoint {G : Type u} {X : Type v} [UniformSpace X]
    [SMul G X] {x : X} (hx : IsAbsolutelyDistalPoint G x) : IsDistalPoint G x :=
  isDistalPoint_iff.mpr fun y _ hxy ↦ (isAbsolutelyDistalPoint_iff.mp hx y hxy).symm

/-- The orbit of the constant configuration $\overline{0} \in 2^G$ under a monoid $G$ is the
singleton $\{\overline{0}\}$. -/
theorem orbit_constZero {G : Type u} [Monoid G] :
    MulAction.orbit G (constZero G) = {constZero G} := by
  ext y
  simp [MulAction.mem_orbit_iff, eq_comm]

/-- The orbit of the constant configuration $\overline{1} \in 2^G$ under a monoid $G$ is the
singleton $\{\overline{1}\}$. -/
theorem orbit_constOne {G : Type u} [Monoid G] :
    MulAction.orbit G (constOne G) = {constOne G} := by
  ext y
  simp [MulAction.mem_orbit_iff, eq_comm]

/-- For any monoid $G$, the constant configuration $\overline{0} \in 2^G$ is distal. -/
theorem isDistalPoint_constZero {G : Type u} [Monoid G] :
    IsDistalPoint G (constZero G) := by
  rw [isDistalPoint_iff, orbit_constZero, closure_singleton]
  intro y hy _
  exact hy

/-- For any monoid $G$, the constant configuration $\overline{1} \in 2^G$ is distal. -/
theorem isDistalPoint_constOne {G : Type u} [Monoid G] :
    IsDistalPoint G (constOne G) := by
  rw [isDistalPoint_iff, orbit_constOne, closure_singleton]
  intro y hy _
  exact hy

/-- For any infinite group $G$, the constant configuration $\overline{0} \in 2^G$ is *not*
absolutely distal, as it is proximal to the single-spike configuration $1_{\{e_G\}}$. -/
theorem not_isAbsolutelyDistalPoint_constZero {G : Type u} [Group G] [Infinite G] :
    ¬ IsAbsolutelyDistalPoint G (constZero G) := by
  classical
  rw [isAbsolutelyDistalPoint_iff]
  push Not
  let y : BernoulliShift G := ⟨fun h ↦ decide (h = 1)⟩
  refine ⟨y, ?_, fun heq ↦ ?_⟩
  · rw [MulAction.proximal_iff_exists_mem_closure_orbit_diagonal]
    refine ⟨constZero G, ?_⟩
    rw [mem_closure_iff]
    intro W hWo hxW
    have hpre : IsOpen ((fun z : BernoulliShift G ↦ (constZero G, z)) ⁻¹' W) :=
      hWo.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨F, hFsub⟩ := ShiftSpace.exists_cylinder_subset_of_isOpen hpre hxW
    obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset (F.image (·⁻¹))
    have hgy : g • y ∈ ShiftSpace.cylinder F (fun g' : F ↦ constZero G g'.1) := by
      rw [ShiftSpace.mem_cylinder_iff]
      rintro ⟨h, hhF⟩
      have hne : h * g ≠ 1 := by
        intro heq
        have hginv : g = h⁻¹ := eq_inv_of_mul_eq_one_right heq
        exact hg (Finset.mem_image.mpr ⟨h, hhF, hginv.symm⟩)
      simp [y, hne]
    exact ⟨(constZero G, g • y), hFsub hgy, ⟨g, by ext <;> simp⟩⟩
  · have := congr_arg (fun z : BernoulliShift G ↦ z 1) heq
    simp [y] at this

/-- Witness that the converse of `IsAbsolutelyDistalPoint.isDistalPoint` is false: on
$(2^{\mathbb{Z}}, \mathbb{Z})$, $\overline{0}$ is distal in its orbit closure but not absolutely
distal in $2^{\mathbb{Z}}$. -/
theorem exists_isDistalPoint_not_isAbsolutelyDistalPoint :
    ∃ (G X : Type) (_ : Group G) (_ : Countable G) (_ : Infinite G) (_ : UniformSpace X)
      (_ : CompactSpace X) (_ : TopologicalSpace.MetrizableSpace X) (_ : MulAction G X)
      (_ : ContinuousConstSMul G X) (x : X),
      IsDistalPoint G x ∧ ¬ IsAbsolutelyDistalPoint G x := by
  have _ : Countable (Multiplicative ℤ) := Multiplicative.ofAdd.symm.injective.countable
  have _ : Infinite (Multiplicative ℤ) := Infinite.of_injective Multiplicative.ofAdd fun _ _ h ↦ h
  exact ⟨Multiplicative ℤ, BernoulliShift (Multiplicative ℤ), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    constZero (Multiplicative ℤ), isDistalPoint_constZero,
    not_isAbsolutelyDistalPoint_constZero⟩

/-- Group-invariance of `IsAbsolutelyDistalPoint`. -/
theorem IsAbsolutelyDistalPoint.smul {G : Type u} {X : Type v} [Group G] [UniformSpace X]
    [MulAction G X] (g : G) {x : X} (hx : IsAbsolutelyDistalPoint G x) :
    IsAbsolutelyDistalPoint G (g • x) :=
  isAbsolutelyDistalPoint_iff_isDistalPt.mpr
    ((isAbsolutelyDistalPoint_iff_isDistalPt.mp hx).smul g)

/-- Equivalence `IsAbsolutelyDistalPoint G (g • x) ↔ IsAbsolutelyDistalPoint G x` for a group
action. -/
theorem isAbsolutelyDistalPoint_smul_iff {G : Type u} {X : Type v} [Group G] [UniformSpace X]
    [MulAction G X] (g : G) {x : X} :
    IsAbsolutelyDistalPoint G (g • x) ↔ IsAbsolutelyDistalPoint G x :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩

/-- Group-invariance of `IsDistalPoint` under continuous group actions. -/
theorem IsDistalPoint.smul {G : Type u} {X : Type v} [Group G] [UniformSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) {x : X} (hx : IsDistalPoint G x) :
    IsDistalPoint G (g • x) := by
  rw [isDistalPoint_iff] at hx ⊢
  intro y hy hprox
  have horb : MulAction.orbit G (g • x) = MulAction.orbit G x := MulAction.orbit_smul g x
  rw [horb] at hy
  have hy' : g⁻¹ • y ∈ closure (MulAction.orbit G x) := by
    have himg : g⁻¹ • y ∈ (g⁻¹ • ·) '' closure (MulAction.orbit G x) := ⟨y, hy, rfl⟩
    have hsub := image_closure_subset_closure_image (continuous_const_smul (g⁻¹ : G)) himg
    refine closure_mono ?_ hsub
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨g⁻¹ * m, mul_smul g⁻¹ m x⟩
  have hprox' : MulAction.Proximal G x (g⁻¹ • y) := by
    rw [← MulAction.proximal_smul_iff g, smul_inv_smul]
    exact hprox
  have heq : g⁻¹ • y = x := hx (g⁻¹ • y) hy' hprox'
  rw [← heq, smul_inv_smul]

/-- Equivalence `IsDistalPoint G (g • x) ↔ IsDistalPoint G x` under a continuous group action. -/
theorem isDistalPoint_smul_iff {G : Type u} {X : Type v} [Group G] [UniformSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) {x : X} :
    IsDistalPoint G (g • x) ↔ IsDistalPoint G x :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩

/-- Every distal point in a compact Hausdorff uniform dynamical system is almost periodic. -/
theorem IsDistalPoint.isAlmostPeriodicPt {G : Type u} {X : Type v} [Monoid G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] {x : X}
    (hx : IsDistalPoint G x) : MulAction.IsAlmostPeriodicPt G x := by
  obtain ⟨y, hy_mem, hy_ap, hxy⟩ := MulAction.auslander_ellis (M := G) x
  have hyx : y = x := isDistalPoint_iff.mp hx y hy_mem hxy
  rwa [hyx] at hy_ap

/-- **Corollary**: Every distal point is uniformly recurrent. -/
theorem IsDistalPoint.isUniformlyRecurrentPt {G : Type u} {X : Type v} [Monoid G]
    [TopologicalSpace G] [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousConstSMul G X] {x : X} (hx : IsDistalPoint G x) :
    IsUniformlyRecurrentPt G x :=
  IsUniformlyRecurrentPt.of_isAlmostPeriodicPt hx.isAlmostPeriodicPt

/-- The orbit closure $\overline{Gx}$ of any distal point $x \in X$ in a compact Hausdorff uniform
dynamical system is a minimal $G$-invariant subset of $X$. -/
theorem IsDistalPoint.isMinimalSet_closure_orbit {G : Type u} {X : Type v} [Monoid G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    {x : X} (hx : IsDistalPoint G x) :
    MulAction.IsMinimalSet G (closure (MulAction.orbit G x)) :=
  hx.isAlmostPeriodicPt.isMinimalSet_closure_orbit

/-- Every point-distal continuous action on a compact Hausdorff uniform space is minimal. -/
theorem IsPointDistalAction.isMinimal {G : Type u} {X : Type v} [Monoid G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    (h : IsPointDistalAction G X) : MulAction.IsMinimal G X := by
  obtain ⟨x, hdense, hx⟩ := isPointDistalAction_iff.mp h
  have hK := hx.isMinimalSet_closure_orbit
  rw [hdense.closure_eq] at hK
  rw [MulAction.isMinimalSet_iff] at hK
  refine ⟨fun y ↦ ?_⟩
  have hycl : closure (MulAction.orbit G y) = Set.univ := by
    refine hK.2.2.2 (Set.subset_univ _) ⟨y, subset_closure (MulAction.mem_orbit_self y)⟩
      isClosed_closure fun g z hz ↦ ?_
    rcases hz with ⟨w, hw, rfl⟩
    have himg : g • w ∈ (g • ·) '' closure (MulAction.orbit G y) := ⟨w, hw, rfl⟩
    have hsub := image_closure_subset_closure_image (continuous_const_smul g) himg
    refine closure_mono ?_ hsub
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨g * m, mul_smul g m y⟩
  exact dense_iff_closure_eq.mpr hycl

/-! ### Section 2.2: IP-Sets, IP*-Sets, IP*-Recurrence, and Hindman / Ellis Duality -/

private theorem semigroupConsProd_map_mulHom {G H : Type*} [Semigroup G] [Semigroup H]
    (φ : G →ₙ* H) :
    ∀ (l : List G) (g : G),
      semigroupConsProd (φ g) (l.map φ) = φ (semigroupConsProd g l)
  | [], g => by simp
  | h :: t, g => by
    rw [List.map_cons, semigroupConsProd_cons, semigroupConsProd_cons, map_mul,
      semigroupConsProd_map_mulHom φ t h]

private theorem semigroupConsProd_append_singleton {G : Type u} [Semigroup G] (last : G) :
    ∀ (l : List G) (g : G),
      semigroupConsProd g (l ++ [last]) = semigroupConsProd g l * last
  | [], g => by simp
  | h :: t, g => by
    rw [List.cons_append, semigroupConsProd_cons, semigroupConsProd_cons,
      semigroupConsProd_append_singleton last t h, mul_assoc]

/-- Image of `finNonemptyProd` under a semigroup homomorphism `φ : G →ₙ* H`. -/
theorem map_finNonemptyProd {G H : Type*} [Semigroup G] [Semigroup H] (φ : G →ₙ* H)
    (f : ℕ → G) (α : FinNonemptyNat) :
    φ (finNonemptyProd f α) = finNonemptyProd (φ ∘ f) α := by
  have hne : α.1.sort (· ≤ ·) ≠ [] := finNonempty_sort_ne_nil α
  cases hl : α.1.sort (· ≤ ·) with
  | nil => exact absurd hl hne
  | cons i is =>
    rw [finNonemptyProd_eq_of_sort_eq_cons f hl, finNonemptyProd_eq_of_sort_eq_cons (φ ∘ f) hl,
      ← List.map_map]
    exact (semigroupConsProd_map_mulHom φ (is.map f) (f i)).symm

/-- Every IP-set is nonempty. -/
theorem IsIPSet.nonempty {G : Type u} [Semigroup G] {A : Set G} (hA : IsIPSet A) :
    A.Nonempty := by
  obtain ⟨x, -, rfl⟩ := isIPSet_iff.mp hA
  exact ⟨x (finSingleton 0), finSingleton 0, rfl⟩

/-- Homomorphic image of an IP-set under a semigroup homomorphism `φ : G →ₙ* H` is an IP-set. -/
theorem IsIPSet.image_mulHom {G H : Type*} [Semigroup G] [Semigroup H] (φ : G →ₙ* H)
    {A : Set G} (hA : IsIPSet A) : IsIPSet (φ '' A) := by
  obtain ⟨x, hx, rfl⟩ := isIPSet_iff.mp hA
  rw [isIPSystem_iff] at hx
  let f : ℕ → G := fun n ↦ x (finSingleton n)
  refine isIPSet_iff.mpr ⟨finNonemptyProd (φ ∘ f), isIPSystem_finNonemptyProd (φ ∘ f), ?_⟩
  ext y
  simp only [Set.mem_image, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
    exact ⟨α, by rw [hx α, map_finNonemptyProd]⟩
  · rintro ⟨α, rfl⟩
    exact ⟨x α, ⟨α, rfl⟩, by rw [hx α, map_finNonemptyProd]⟩

/-- Automorphism invariance of IP-sets under a multiplicative equivalence `π : G ≃* H`. -/
theorem IsIPSet.image_mulEquiv {G H : Type*} [Semigroup G] [Semigroup H] (π : G ≃* H)
    {A : Set G} (hA : IsIPSet A) : IsIPSet (π '' A) :=
  hA.image_mulHom π.toMulHom

/-- Conjugation invariance $A \mapsto h^{-1} A h$ of IP-sets in a group $G$. -/
theorem IsIPSet.conj {G : Type u} [Group G] {A : Set G} (hA : IsIPSet A) (h : G) :
    IsIPSet ((fun g : G ↦ h⁻¹ * g * h) '' A) := by
  have heq : (fun g : G ↦ h⁻¹ * g * h) = ⇑(MulAut.conj h⁻¹) := by ext g; simp
  rw [heq]
  exact hA.image_mulEquiv (MulAut.conj h⁻¹)

/-- Preimage of an IP*-set under any semigroup homomorphism `φ : G →ₙ* H` is an IP*-set. -/
theorem IsIPStarSet.preimage_mulHom {G H : Type*} [Semigroup G] [Semigroup H] (φ : G →ₙ* H)
    {S : Set H} (hS : IsIPStarSet S) : IsIPStarSet (φ ⁻¹' S) := by
  refine isIPStarSet_iff.mpr fun A hA ↦ ?_
  obtain ⟨_, hyS, a, haA, rfl⟩ := isIPStarSet_iff.mp hS (φ '' A) (hA.image_mulHom φ)
  exact ⟨a, hyS, haA⟩

/-- Automorphism invariance of IP*-sets under a multiplicative equivalence `π : G ≃* H`. -/
theorem IsIPStarSet.image_mulEquiv {G H : Type*} [Semigroup G] [Semigroup H] (π : G ≃* H)
    {S : Set G} (hS : IsIPStarSet S) : IsIPStarSet (π '' S) := by
  have heq : π '' S = π.symm.toMulHom ⁻¹' S := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨π.symm y, hy, π.apply_symm_apply y⟩⟩
  rw [heq]
  exact hS.preimage_mulHom π.symm.toMulHom

/-- Conjugation invariance $S \mapsto h^{-1} S h$ of IP*-sets in a group $G$. -/
theorem IsIPStarSet.conj {G : Type u} [Group G] {S : Set G} (hS : IsIPStarSet S) (h : G) :
    IsIPStarSet ((fun g : G ↦ h⁻¹ * g * h) '' S) := by
  have heq : (fun g : G ↦ h⁻¹ * g * h) = ⇑(MulAut.conj h⁻¹) := by ext g; simp
  rw [heq]
  exact hS.image_mulEquiv (MulAut.conj h⁻¹)

private theorem semigroupConsProd_const_one {G : Type u} [Monoid G] :
    ∀ l : List G, (∀ x ∈ l, x = (1 : G)) → semigroupConsProd (1 : G) l = 1
  | [], _ => by simp
  | h :: t, hl => by
    rw [semigroupConsProd_cons, hl h (by simp), one_mul]
    exact semigroupConsProd_const_one t fun x hx ↦ hl x (by simp [hx])

/-- In any monoid $G$, the singleton $\{1\}$ is an IP-set (generated by the constant-$1$
IP-system). -/
theorem isIPSet_singleton_one {G : Type u} [Monoid G] : IsIPSet ({1} : Set G) := by
  refine isIPSet_iff.mpr
    ⟨finNonemptyProd (fun _ : ℕ ↦ (1 : G)), isIPSystem_finNonemptyProd _, ?_⟩
  ext g
  simp only [Set.mem_singleton_iff, Set.mem_range]
  refine ⟨fun hg ↦ ⟨finSingleton 0, by simp [hg]⟩, ?_⟩
  rintro ⟨α, rfl⟩
  have hne : α.1.sort (· ≤ ·) ≠ [] := finNonempty_sort_ne_nil α
  cases hl : α.1.sort (· ≤ ·) with
  | nil => exact absurd hl hne
  | cons i is =>
    rw [finNonemptyProd_eq_of_sort_eq_cons (fun _ : ℕ ↦ (1 : G)) hl]
    exact semigroupConsProd_const_one _ fun _ hmem ↦ by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hmem; rfl

/-- In any monoid $G$, every IP*-set contains the identity element $1$. -/
theorem IsIPStarSet.one_mem {G : Type u} [Monoid G] {S : Set G} (hS : IsIPStarSet S) :
    (1 : G) ∈ S := by
  obtain ⟨x, hxS, hx1⟩ := isIPStarSet_iff.mp hS {1} isIPSet_singleton_one
  rwa [Set.mem_singleton_iff.mp hx1] at hxS

/-- Every left-thick subset `Set.IsThickSet T` of a monoid $G$ contains an IP-set. -/
theorem exists_isIPSet_subset_of_isThickSet {G : Type u} [Monoid G] {T : Set G}
    (hT : Set.IsThickSet T) : ∃ A : Set G, IsIPSet A ∧ A ⊆ T := by
  classical
  let Step := {p : G × Finset G // p.1 ∈ p.2 ∧ (p.2 : Set G) ⊆ T}
  obtain ⟨g₀, hg₀'⟩ := Set.isThickSet_iff.mp hT {1}
  have hg₀ : g₀ ∈ T := by simpa using hg₀' 1 (Finset.mem_singleton_self 1)
  let init : Step := ⟨(g₀, {g₀}), Finset.mem_singleton_self g₀, by simp [hg₀]⟩
  have hstep : ∀ p : Step, ∃ p' : Step,
      p.1.2 ⊆ p'.1.2 ∧ ∀ q ∈ p.1.2, q * p'.1.1 ∈ p'.1.2 := by
    intro p
    obtain ⟨g', hg'⟩ := Set.isThickSet_iff.mp hT (insert 1 p.1.2)
    let P' : Finset G := p.1.2 ∪ {g'} ∪ p.1.2.image (· * g')
    refine ⟨⟨(g', P'), by simp [P'], ?_⟩, fun z hz ↦ by simp [P', hz],
      fun q hq ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)⟩
    intro z hz
    simp only [P', Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_image] at hz
    rcases hz with (hzP | rfl) | ⟨q, hqP, rfl⟩
    · exact p.2.2 hzP
    · simpa using hg' 1 (Finset.mem_insert_self 1 p.1.2)
    · exact hg' q (Finset.mem_insert_of_mem hqP)
  let next : Step → Step := fun p ↦ Classical.choose (hstep p)
  have hnext (p : Step) : p.1.2 ⊆ (next p).1.2 ∧ ∀ q ∈ p.1.2, q * (next p).1.1 ∈ (next p).1.2 :=
    Classical.choose_spec (hstep p)
  let seq : ℕ → Step := fun n ↦ next^[n] init
  have hseq_succ (n : ℕ) : seq (n + 1) = next (seq n) := Function.iterate_succ_apply' next n init
  have hP_mono : ∀ {m n : ℕ}, m ≤ n → (seq m).1.2 ⊆ (seq n).1.2 := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | @step k _ ih =>
      refine ih.trans ?_
      rw [hseq_succ]
      exact (hnext (seq k)).1
  let f : ℕ → G := fun n ↦ (seq n).1.1
  have hmul_step (k : ℕ) {q : G} (hq : q ∈ (seq k).1.2) :
      q * f (k + 1) ∈ (seq (k + 1)).1.2 := by
    change q * (seq (k + 1)).1.1 ∈ (seq (k + 1)).1.2
    rw [hseq_succ k]
    exact (hnext (seq k)).2 q hq
  have hprod_mem : ∀ (is : List ℕ) (i : ℕ),
      (i :: is).Pairwise (· < ·) →
      ∃ m ∈ i :: is, semigroupConsProd (f i) (is.map f) ∈ (seq m).1.2 := by
    intro is
    induction is using List.reverseRecOn with
    | nil =>
      intro i _
      refine ⟨i, List.mem_singleton_self i, ?_⟩
      simpa using (seq i).2.1
    | append_singleton initL last ih =>
      intro i hpw
      have heq_list : (i :: (initL ++ [last])) = (i :: initL) ++ [last] := rfl
      rw [heq_list, List.pairwise_append] at hpw
      obtain ⟨m, hm_mem, hp_mem⟩ := ih i hpw.1
      have hm_lt : m < last := hpw.2.2 m hm_mem last (List.mem_singleton_self last)
      have hlast_pos : 1 ≤ last := by omega
      have hm_le : m ≤ last - 1 := Nat.le_sub_one_of_lt hm_lt
      have hp_prev : semigroupConsProd (f i) (initL.map f) ∈ (seq (last - 1)).1.2 :=
        hP_mono hm_le hp_mem
      have hp_next := hmul_step (last - 1) hp_prev
      have hlast_eq : last - 1 + 1 = last := Nat.sub_add_cancel hlast_pos
      rw [hlast_eq] at hp_next
      refine ⟨last, by simp, ?_⟩
      rw [List.map_append, List.map_singleton, semigroupConsProd_append_singleton]
      exact hp_next
  refine ⟨Set.range (finNonemptyProd f),
    isIPSet_iff.mpr ⟨finNonemptyProd f, isIPSystem_finNonemptyProd f, rfl⟩, ?_⟩
  rintro _ ⟨α, rfl⟩
  have hne : α.1.sort (· ≤ ·) ≠ [] := finNonempty_sort_ne_nil α
  have hpw : (α.1.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort α.1).pairwise
  cases hl : α.1.sort (· ≤ ·) with
  | nil => exact absurd hl hne
  | cons i is =>
    rw [hl] at hpw
    obtain ⟨m, -, hm_mem⟩ := hprod_mem is i hpw
    rw [finNonemptyProd_eq_of_sort_eq_cons f hl]
    exact (seq m).2.2 hm_mem

/-- Every IP*-set in a monoid $G$ is combinatorially left-syndetic (`Set.IsSyndeticSet`). -/
theorem IsIPStarSet.isSyndeticSet {G : Type u} [Monoid G] {S : Set G} (hS : IsIPStarSet S) :
    Set.IsSyndeticSet S := by
  rw [Set.isSyndeticSet_iff_forall_isThickSet_inter_nonempty]
  intro T hT
  obtain ⟨A, hA, hAT⟩ := exists_isIPSet_subset_of_isThickSet hT
  obtain ⟨g, hgS, hgA⟩ := isIPStarSet_iff.mp hS A hA
  exact ⟨g, hgS, hAT hgA⟩

/-- Every IP*-recurrent point under a monoid action is almost periodic
(`MulAction.IsAlmostPeriodicPt`). -/
theorem IsIPStarRecurrentPt.isAlmostPeriodicPt {G : Type u} {X : Type v} [Monoid G]
    [TopologicalSpace X] [SMul G X] {x : X} (hx : IsIPStarRecurrentPt G x) :
    MulAction.IsAlmostPeriodicPt G x := by
  rw [MulAction.isAlmostPeriodicPt_iff_isOpen]
  intro U hUo hxU
  rw [MulAction.returnTimes_def]
  exact (isIPStarRecurrentPt_iff.mp hx U hUo hxU).isSyndeticSet

private theorem exists_isIPSet_in_eval_open_of_idempotent {G : Type u} {X : Type v} [Monoid G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {u : MulAction.EllisSemigroup G X} (hu : IsIdempotentElem u) {x : X} {V : Set X}
    (hVo : IsOpen V) (huxV : u x ∈ V) :
    ∃ A : Set G, IsIPSet A ∧ A ⊆ {g : G | g • x ∈ V} := by
  classical
  let E := MulAction.EllisSemigroup G X
  let OpenNbhd := {W : Set E // IsOpen W ∧ u ∈ W}
  let W₀ : OpenNbhd :=
    ⟨{p : E | p x ∈ V}, hVo.preimage (MulAction.EllisSemigroup.continuous_eval x), huxV⟩
  have hex_step (W : OpenNbhd) :
      ∃ g : G, MulAction.EllisSemigroup.toEllisSemigroup g ∈ W.1 ∧
        MulAction.EllisSemigroup.toEllisSemigroup g * u ∈ W.1 := by
    let W' : Set E := W.1 ∩ {p : E | p * u ∈ W.1}
    have hW'o : IsOpen W' :=
      W.2.1.inter (W.2.1.preimage (MulAction.EllisSemigroup.continuous_mul_right u))
    have huW' : u ∈ W' := ⟨W.2.2, by change (u * u) ∈ W.1; rw [hu.eq]; exact W.2.2⟩
    obtain ⟨g, hgW'⟩ :=
      MulAction.EllisSemigroup.denseRange_toEllisSemigroup.exists_mem_open hW'o ⟨u, huW'⟩
    exact ⟨g, hgW'.1, hgW'.2⟩
  let pickG (W : OpenNbhd) : G := Classical.choose (hex_step W)
  have hpickG (W : OpenNbhd) :
      MulAction.EllisSemigroup.toEllisSemigroup (pickG W) ∈ W.1 ∧
        MulAction.EllisSemigroup.toEllisSemigroup (pickG W) * u ∈ W.1 :=
    Classical.choose_spec (hex_step W)
  let nextW (W : OpenNbhd) : OpenNbhd :=
    ⟨W.1 ∩ {q : E | MulAction.EllisSemigroup.toEllisSemigroup (pickG W) * q ∈ W.1},
      W.2.1.inter
        (W.2.1.preimage (MulAction.EllisSemigroup.continuous_toEllisSemigroup_mul (pickG W))),
      ⟨W.2.2, (hpickG W).2⟩⟩
  let Wn : ℕ → OpenNbhd := fun n ↦ nextW^[n] W₀
  have hWn_succ (n : ℕ) : Wn (n + 1) = nextW (Wn n) :=
    Function.iterate_succ_apply' nextW n W₀
  have hWn_anti : ∀ {m n : ℕ}, m ≤ n → (Wn n).1 ⊆ (Wn m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih =>
      refine Set.Subset.trans ?_ ih
      rw [hWn_succ k]
      exact Set.inter_subset_left
  let gn : ℕ → G := fun n ↦ pickG (Wn n)
  have hprod_in_Wn : ∀ (is : List ℕ) (i : ℕ),
      (i :: is).Pairwise (· < ·) →
      MulAction.EllisSemigroup.toEllisSemigroup (semigroupConsProd (gn i) (is.map gn)) ∈
        (Wn i).1 := by
    intro is
    induction is with
    | nil =>
      intro i _
      simpa using (hpickG (Wn i)).1
    | cons j js ih =>
      intro i hpw
      rw [List.pairwise_cons] at hpw
      have hij : i + 1 ≤ j := Nat.succ_le_of_lt (hpw.1 j (by simp))
      have hih := ih j hpw.2
      have hsub := hWn_anti hij hih
      rw [hWn_succ i] at hsub
      rw [List.map_cons, semigroupConsProd_cons, MulAction.EllisSemigroup.toEllisSemigroup_mul]
      exact hsub.2
  refine ⟨Set.range (finNonemptyProd gn),
    isIPSet_iff.mpr ⟨finNonemptyProd gn, isIPSystem_finNonemptyProd gn, rfl⟩, ?_⟩
  rintro _ ⟨α, rfl⟩
  have hne : α.1.sort (· ≤ ·) ≠ [] := finNonempty_sort_ne_nil α
  have hpw : (α.1.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort α.1).pairwise
  cases hl : α.1.sort (· ≤ ·) with
  | nil => exact absurd hl hne
  | cons i is =>
    rw [hl] at hpw
    have hin : MulAction.EllisSemigroup.toEllisSemigroup (finNonemptyProd gn α) ∈ W₀.1 := by
      rw [finNonemptyProd_eq_of_sort_eq_cons gn hl]
      exact hWn_anti (Nat.zero_le i) (hprod_in_Wn is i hpw)
    have hin' : (MulAction.EllisSemigroup.toEllisSemigroup (finNonemptyProd gn α)) x ∈ V := hin
    rwa [MulAction.EllisSemigroup.toEllisSemigroup_apply] at hin'

/-- Every distal point in a compact Hausdorff uniform dynamical system over a monoid $G$ is
IP*-recurrent. -/
theorem IsDistalPoint.isIPStarRecurrentPt {G : Type u} {X : Type v} [Monoid G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    {x : X} (hx : IsDistalPoint G x) : IsIPStarRecurrentPt G x := by
  refine isIPStarRecurrentPt_iff.mpr fun U hUo hxU ↦ isIPStarSet_iff.mpr fun A hA ↦ ?_
  obtain ⟨a, rfl⟩ := isIPSet_iff_exists_stream_fp.mp hA
  obtain ⟨ℱ, hℱ_idem, hℱ_FP⟩ := Hindman.exists_idempotent_ultrafilter_le_FP a
  let E := MulAction.EllisSemigroup G X
  let ι : G → E := MulAction.EllisSemigroup.toEllisSemigroup
  obtain ⟨p, -, hp_le⟩ :=
    isCompact_univ.ultrafilter_le_nhds (ℱ.map ι) (le_principal_iff.mpr Filter.univ_mem)
  have hp : Tendsto ι ℱ (𝓝 p) := hp_le
  have hp2 : Tendsto ι ℱ (𝓝 (p * p)) := by
    intro W hW
    obtain ⟨W₀, hW₀W, hW₀o, hpW₀⟩ := mem_nhds_iff.mp hW
    have h_right : {r : E | r * p ∈ W₀} ∈ 𝓝 p :=
      (MulAction.EllisSemigroup.continuous_mul_right p).tendsto p (hW₀o.mem_nhds hpW₀)
    have h_outer : ∀ᶠ m in (ℱ : Filter G), ι m * p ∈ W₀ := hp h_right
    have h_both : ∀ᶠ m in (ℱ : Filter G), ∀ᶠ m' in (ℱ : Filter G), ι (m * m') ∈ W := by
      refine h_outer.mono fun m hm ↦ ?_
      have h_left : {q : E | ι m * q ∈ W₀} ∈ 𝓝 p :=
        (MulAction.EllisSemigroup.continuous_toEllisSemigroup_mul m).tendsto p
          (hW₀o.mem_nhds hm)
      have h_inner : ∀ᶠ m' in (ℱ : Filter G), ι m * ι m' ∈ W₀ := hp h_left
      refine h_inner.mono fun m' hm' ↦ hW₀W ?_
      change MulAction.EllisSemigroup.toEllisSemigroup (m * m') ∈ W₀
      rw [MulAction.EllisSemigroup.toEllisSemigroup_mul]
      exact hm'
    have h_mul : ∀ᶠ g in ((ℱ * ℱ : Ultrafilter G) : Filter G), ι g ∈ W :=
      (Ultrafilter.eventually_mul ℱ ℱ fun g ↦ ι g ∈ W).mpr h_both
    rwa [hℱ_idem] at h_mul
  have hp_idem : p * p = p := tendsto_nhds_unique hp2 hp
  have hp_orb : p x ∈ closure (MulAction.orbit G x) := by
    rw [MulAction.EllisSemigroup.closure_orbit_eq_range]
    exact ⟨p, rfl⟩
  have hp_prox : MulAction.Proximal G x (p x) := by
    rw [MulAction.proximal_iff_exists_ellisSemigroup_eq]
    refine ⟨p, ?_⟩
    rw [← MulAction.EllisSemigroup.mul_apply, hp_idem]
  have hpx : p x = x := isDistalPoint_iff.mp hx (p x) hp_orb hp_prox
  have heval : Tendsto (fun g : G ↦ g • x) ℱ (𝓝 x) := by
    have hcont := (MulAction.EllisSemigroup.continuous_eval (M := G) (X := X) x).tendsto p
    rw [hpx] at hcont
    exact hcont.comp hp
  have hU_mem : {g : G | g • x ∈ U} ∈ (ℱ : Filter G) := heval (hUo.mem_nhds hxU)
  exact Ultrafilter.nonempty_of_mem (Filter.inter_mem hU_mem hℱ_FP)

/-- Every IP*-recurrent point in a compact Hausdorff uniform dynamical system over a monoid $G$ is
distal. -/
theorem IsIPStarRecurrentPt.isDistalPoint {G : Type u} {X : Type v} [Monoid G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    {x : X} (hx : IsIPStarRecurrentPt G x) : IsDistalPoint G x := by
  refine isDistalPoint_iff.mpr fun y hy hxy ↦ ?_
  by_contra hne
  have hK : MulAction.IsMinimalSet G (closure (MulAction.orbit G x)) :=
    hx.isAlmostPeriodicPt.isMinimalSet_closure_orbit
  obtain ⟨L, hL, hL_eq⟩ :=
    MulAction.proximal_iff_exists_isMinimalLeftIdeal_forall_eq.mp hxy
  obtain ⟨u, huL, hu_idem, huy⟩ :=
    MulAction.EllisSemigroup.exists_isIdempotentElem_eval_eq_self_of_isMinimalSet hL hK hy
  have hux : u x = y := (hL_eq u huL).trans huy
  obtain ⟨Ux, Uy, hUxo, hUyo, hxUx, hyUy, hdisj⟩ := t2_separation (Ne.symm hne)
  obtain ⟨A, hA_ip, hA_sub⟩ :=
    exists_isIPSet_in_eval_open_of_idempotent hu_idem hUyo (hux.symm ▸ hyUy)
  have hUx_ipstar : IsIPStarSet {g : G | g • x ∈ Ux} :=
    isIPStarRecurrentPt_iff.mp hx Ux hUxo hxUx
  obtain ⟨g, hgUx, hgA⟩ := isIPStarSet_iff.mp hUx_ipstar A hA_ip
  exact Set.disjoint_left.mp hdisj hgUx (hA_sub hgA)

/-- **Proposition**: In a compact Hausdorff uniform dynamical system $(X, G)$ over a monoid $G$, a
point $x \in X$ is distal if and only if $x$ is IP*-recurrent. -/
theorem isDistalPoint_iff_isIPStarRecurrentPt {G : Type u} {X : Type v} [Monoid G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    {x : X} : IsDistalPoint G x ↔ IsIPStarRecurrentPt G x :=
  ⟨IsDistalPoint.isIPStarRecurrentPt, IsIPStarRecurrentPt.isDistalPoint⟩

/-! ### Ramsey Property of IP-Sets and Filter Structure of IP*-Sets -/

/-- Strong finite-cover Ramsey property of IP-sets on any semigroup $G$: if an IP-set $S$ is
covered by finitely many sets $\mathcal{C}$, some $C \in \mathcal{C}$ contains an IP-subset of
$S$. -/
theorem IsIPSet.exists_subset_of_finite_cover {G : Type u} [Semigroup G] {S : Set G}
    (hS : IsIPSet S) {𝒞 : Set (Set G)} (h𝒞fin : 𝒞.Finite) (hcov : S ⊆ ⋃₀ 𝒞) :
    ∃ C ∈ 𝒞, ∃ A : Set G, IsIPSet A ∧ A ⊆ S ∩ C := by
  obtain ⟨a, rfl⟩ := isIPSet_iff_exists_stream_fp.mp hS
  let 𝒞' : Set (Set G) := (fun C ↦ {m : G | Hindman.FP a m} ∩ C) '' 𝒞
  have hcov' : ∀ m : G, Hindman.FP a m → m ∈ ⋃₀ 𝒞' := by
    intro m hm
    obtain ⟨C, hC, hmC⟩ := Set.mem_sUnion.mp (hcov hm)
    exact Set.mem_sUnion.mpr ⟨_, ⟨C, hC, rfl⟩, hm, hmC⟩
  obtain ⟨D, ⟨C, hC, rfl⟩, b, hb⟩ :=
    Hindman.FP_partition_regular a 𝒞' (h𝒞fin.image _) hcov'
  exact ⟨C, hC, {m : G | Hindman.FP b m}, isIPSet_iff_exists_stream_fp.mpr ⟨b, rfl⟩,
    fun m hm ↦ hb m hm⟩

/-- Binary cover Ramsey property of IP-sets on any semigroup $G$: if $S \subseteq S_1 \cup S_2$ for
an IP-set $S$, then either $S \cap S_1$ or $S \cap S_2$ contains an IP-set. -/
theorem IsIPSet.exists_subset_of_subset_union {G : Type u} [Semigroup G] {S S₁ S₂ : Set G}
    (hS : IsIPSet S) (hsub : S ⊆ S₁ ∪ S₂) :
    (∃ A : Set G, IsIPSet A ∧ A ⊆ S ∩ S₁) ∨ (∃ A : Set G, IsIPSet A ∧ A ⊆ S ∩ S₂) := by
  have hcov : S ⊆ ⋃₀ ({S₁, S₂} : Set (Set G)) := by simpa using hsub
  obtain ⟨C, hC, A, hA, hAC⟩ :=
    hS.exists_subset_of_finite_cover (Set.toFinite ({S₁, S₂} : Set (Set G))) hcov
  rcases Set.mem_insert_iff.mp hC with rfl | hC₂
  · exact Or.inl ⟨A, hA, hAC⟩
  · rw [Set.mem_singleton_iff.mp hC₂] at hAC
    exact Or.inr ⟨A, hA, hAC⟩

/-- **Ramsey property of IP-sets**: on any semigroup $G$, if $S$ is an IP-set and
$S = S_1 \cup S_2$, then either $S_1$ or $S_2$ contains an IP-set. -/
theorem IsIPSet.ramsey {G : Type u} [Semigroup G] {S S₁ S₂ : Set G}
    (hS : IsIPSet S) (heq : S = S₁ ∪ S₂) :
    (∃ A : Set G, IsIPSet A ∧ A ⊆ S₁) ∨ (∃ A : Set G, IsIPSet A ∧ A ⊆ S₂) := by
  rcases hS.exists_subset_of_subset_union heq.subset with ⟨A, hA, hAS₁⟩ | ⟨A, hA, hAS₂⟩
  · exact Or.inl ⟨A, hA, hAS₁.trans Set.inter_subset_right⟩
  · exact Or.inr ⟨A, hA, hAS₂.trans Set.inter_subset_right⟩

/-- Superset closure of IP*-sets on any semigroup $G$. -/
theorem IsIPStarSet.mono {G : Type u} [Semigroup G] {S T : Set G} (hS : IsIPStarSet S)
    (hST : S ⊆ T) : IsIPStarSet T :=
  isIPStarSet_iff.mpr fun A hA ↦
    (isIPStarSet_iff.mp hS A hA).mono (Set.inter_subset_inter_left A hST)

/-- The whole semigroup `Set.univ` is an IP*-set. -/
theorem isIPStarSet_univ (G : Type u) [Semigroup G] : IsIPStarSet (Set.univ : Set G) :=
  isIPStarSet_iff.mpr fun A hA ↦ by simpa using hA.nonempty

/-- In a nonempty semigroup $G$, every IP*-set is nonempty. -/
theorem IsIPStarSet.nonempty {G : Type u} [Semigroup G] [Nonempty G] {S : Set G}
    (hS : IsIPStarSet S) : S.Nonempty := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  have hA : IsIPSet (Set.range (finNonemptyProd fun _ ↦ g₀)) :=
    isIPSet_iff.mpr ⟨_, isIPSystem_finNonemptyProd _, rfl⟩
  obtain ⟨x, hxS, -⟩ := isIPStarSet_iff.mp hS _ hA
  exact ⟨x, hxS⟩

/-- In a nonempty semigroup $G$, the empty set is not an IP*-set. -/
theorem not_isIPStarSet_empty {G : Type u} [Semigroup G] [Nonempty G] :
    ¬ IsIPStarSet (∅ : Set G) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- If $S$ is an IP*-set and $A$ is an IP-set on a semigroup $G$, then $S \cap A$ contains an
IP-set. -/
theorem IsIPStarSet.inter_isIPSet_contains_isIPSet {G : Type u} [Semigroup G] {S A : Set G}
    (hS : IsIPStarSet S) (hA : IsIPSet A) : ∃ B : Set G, IsIPSet B ∧ B ⊆ S ∩ A := by
  have hunion : A ⊆ S ∪ Sᶜ := fun _ _ ↦ em _
  rcases hA.exists_subset_of_subset_union hunion with ⟨B, hB, hBS⟩ | ⟨B, hB, hBSc⟩
  · exact ⟨B, hB, fun x hx ↦ ⟨(hBS hx).2, (hBS hx).1⟩⟩
  · exfalso
    obtain ⟨x, hxS, hxB⟩ := isIPStarSet_iff.mp hS B hB
    exact (hBSc hxB).2 hxS

/-- **Intersection closure of IP*-sets**: on any semigroup $G$, if $S_1$ and $S_2$ are IP*-sets,
then $S_1 \cap S_2$ is an IP*-set. -/
theorem IsIPStarSet.inter {G : Type u} [Semigroup G] {S₁ S₂ : Set G}
    (hS₁ : IsIPStarSet S₁) (hS₂ : IsIPStarSet S₂) : IsIPStarSet (S₁ ∩ S₂) := by
  refine isIPStarSet_iff.mpr fun A hA ↦ ?_
  obtain ⟨B, hB, hBS₁A⟩ := hS₁.inter_isIPSet_contains_isIPSet hA
  obtain ⟨x, hxS₂, hxB⟩ := isIPStarSet_iff.mp hS₂ B hB
  exact ⟨x, ⟨(hBS₁A hxB).1, hxS₂⟩, (hBS₁A hxB).2⟩

/-- The filter of IP*-sets on a semigroup $G$. -/
def ipStarFilter (G : Type u) [Semigroup G] : Filter G where
  sets := {S : Set G | IsIPStarSet S}
  univ_sets := isIPStarSet_univ G
  sets_of_superset hS hST := hS.mono hST
  inter_sets hS₁ hS₂ := hS₁.inter hS₂

/-- Definitional unfolding of `ipStarFilter` membership. -/
theorem mem_ipStarFilter_def {G : Type u} [Semigroup G] (S : Set G) :
    (S ∈ ipStarFilter G) = IsIPStarSet S := by rfl

/-- Membership characterization for `ipStarFilter G`. -/
@[simp, grind =]
theorem mem_ipStarFilter_iff {G : Type u} [Semigroup G] {S : Set G} :
    S ∈ ipStarFilter G ↔ IsIPStarSet S := by rfl

/-- On any nonempty semigroup $G$, `ipStarFilter G` is a proper (`NeBot`) filter. -/
instance instNeBotIpStarFilter {G : Type u} [Semigroup G] [Nonempty G] :
    (ipStarFilter G).NeBot := by
  rw [Filter.neBot_iff]
  intro hempty
  have : (∅ : Set G) ∈ ipStarFilter G := hempty ▸ Filter.mem_bot
  exact not_isIPStarSet_empty (mem_ipStarFilter_iff.mp this)

/-- Finite indexed intersections of IP*-sets on a semigroup $G$ are IP*-sets. -/
theorem isIPStarSet_biInter {G : Type u} [Semigroup G] {ι : Type*} (F : Finset ι)
    {S : ι → Set G} (hS : ∀ i ∈ F, IsIPStarSet (S i)) :
    IsIPStarSet (⋂ i ∈ F, S i) := by
  rw [← mem_ipStarFilter_iff, Filter.biInter_finset_mem]
  intro i hi
  exact mem_ipStarFilter_iff.mpr (hS i hi)

/-! ### TIP*-Sets, Boolean Algebra Closure, and Distal Points in the Bernoulli Shift -/

/-- Left-translate and right-translate IP*-properties coincide via conjugation
$Ag = g^{-1}(gA)g$. -/
theorem isIPStarSet_leftMul_iff_rightMul {G : Type u} [Group G] (A : Set G) (g : G) :
    IsIPStarSet ((g * ·) '' A) ↔ IsIPStarSet ((· * g) '' A) := by
  constructor
  · intro h
    have hconj := h.conj g
    have heq : (fun x : G ↦ g⁻¹ * x * g) '' ((g * ·) '' A) = (· * g) '' A := by
      ext x
      simp only [Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, by simp⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨g * a, ⟨a, ha, rfl⟩, by simp⟩
    rwa [heq] at hconj
  · intro h
    have hconj := h.conj g⁻¹
    have heq : (fun x : G ↦ g⁻¹⁻¹ * x * g⁻¹) '' ((· * g) '' A) = (g * ·) '' A := by
      ext x
      simp only [Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, by simp [mul_assoc]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a * g, ⟨a, ha, rfl⟩, by simp [mul_assoc]⟩
    rwa [heq] at hconj

/-- Complemented left/right translate IP*-equivalence: $G \setminus gA$ is IP* if and only if
$G \setminus Ag$ is IP*. -/
theorem isIPStarSet_compl_leftMul_iff_compl_rightMul {G : Type u} [Group G] (A : Set G) (g : G) :
    IsIPStarSet (((g * ·) '' A)ᶜ) ↔ IsIPStarSet (((· * g) '' A)ᶜ) := by
  have hl : ((g * ·) '' A)ᶜ = (g * ·) '' (Aᶜ) := by ext x; simp
  have hr : ((· * g) '' A)ᶜ = (· * g) '' (Aᶜ) := by ext x; simp
  rw [hl, hr]
  exact isIPStarSet_leftMul_iff_rightMul Aᶜ g

/-- Left-multiplication characterization of `IsTIPStarSet`: $A$ is a TIP*-set if and only if for
every $g \in G$, either $gA$ or $G \setminus gA$ is an IP*-set. -/
theorem isTIPStarSet_iff_leftMul {G : Type u} [Group G] {A : Set G} :
    IsTIPStarSet A ↔
      ∀ g : G, IsIPStarSet ((g * ·) '' A) ∨ IsIPStarSet (((g * ·) '' A)ᶜ) := by
  rw [isTIPStarSet_iff]
  refine forall_congr' fun g ↦ ?_
  rw [isIPStarSet_leftMul_iff_rightMul, isIPStarSet_compl_leftMul_iff_compl_rightMul]

/-- For a TIP*-set $A \subseteq G$ and $g \in G$, $gA$ is an IP*-set if and only if
$g^{-1} \in A$. -/
theorem IsTIPStarSet.isIPStarSet_leftMul_iff {G : Type u} [Group G] {A : Set G}
    (hA : IsTIPStarSet A) (g : G) :
    IsIPStarSet ((g * ·) '' A) ↔ g⁻¹ ∈ A := by
  refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
  · have h1 : (1 : G) ∈ (g * ·) '' A := h.one_mem
    rw [image_mul_left_eq_setOf, Set.mem_ofPred_eq, mul_one] at h1
    exact h1
  · rcases isTIPStarSet_iff_leftMul.mp hA g with h | hcompl
    · exact h
    · exfalso
      have h1 : (1 : G) ∈ ((g * ·) '' A)ᶜ := hcompl.one_mem
      exact h1 ⟨g⁻¹, hmem, mul_inv_cancel g⟩

/-- For a TIP*-set $A \subseteq G$ and $g \in G$, $G \setminus gA$ is an IP*-set if and only if
$g^{-1} \notin A$. -/
theorem IsTIPStarSet.isIPStarSet_compl_leftMul_iff {G : Type u} [Group G] {A : Set G}
    (hA : IsTIPStarSet A) (g : G) :
    IsIPStarSet (((g * ·) '' A)ᶜ) ↔ g⁻¹ ∉ A := by
  refine ⟨fun h hmem ↦ ?_, fun hnot ↦ ?_⟩
  · exact h.one_mem ⟨g⁻¹, hmem, mul_inv_cancel g⟩
  · rcases isTIPStarSet_iff_leftMul.mp hA g with h | hcompl
    · exact absurd ((hA.isIPStarSet_leftMul_iff g).mp h) hnot
    · exact hcompl

/-- For a TIP*-set $A \subseteq G$ and $g \in G$, $Ag$ is an IP*-set if and only if
$g^{-1} \in A$. -/
theorem IsTIPStarSet.isIPStarSet_rightMul_iff {G : Type u} [Group G] {A : Set G}
    (hA : IsTIPStarSet A) (g : G) :
    IsIPStarSet ((· * g) '' A) ↔ g⁻¹ ∈ A := by
  rw [← isIPStarSet_leftMul_iff_rightMul]
  exact hA.isIPStarSet_leftMul_iff g

/-- A TIP*-set $A \subseteq G$ is an IP*-set if and only if $1 \in A$. -/
theorem IsTIPStarSet.isIPStarSet_iff_one_mem {G : Type u} [Group G] {A : Set G}
    (hA : IsTIPStarSet A) : IsIPStarSet A ↔ (1 : G) ∈ A := by
  have h := hA.isIPStarSet_leftMul_iff 1
  simpa using h

/-- Preimage of a TIP*-set under any group homomorphism `φ : H →* G` is a TIP*-set. -/
theorem IsTIPStarSet.preimage_monoidHom {G H : Type*} [Group G] [Group H] (φ : H →* G)
    {A : Set G} (hA : IsTIPStarSet A) : IsTIPStarSet (φ ⁻¹' A) := by
  rw [isTIPStarSet_iff_setOf] at hA ⊢
  intro h
  rcases hA (φ h) with hip | hcomp
  · left
    have hpre := hip.preimage_mulHom φ.toMulHom
    convert hpre using 1
    ext x; simp
  · right
    have hpre := hcomp.preimage_mulHom φ.toMulHom
    convert hpre using 1
    ext x; simp

/-- `Set.univ` is a TIP*-set in any group $G$. -/
theorem isTIPStarSet_univ (G : Type u) [Group G] : IsTIPStarSet (Set.univ : Set G) := by
  rw [isTIPStarSet_iff_setOf]
  intro _
  exact Or.inl (isIPStarSet_univ G)

/-- The empty set `∅` is a TIP*-set in any group $G$. -/
theorem isTIPStarSet_empty (G : Type u) [Group G] : IsTIPStarSet (∅ : Set G) := by
  rw [isTIPStarSet_iff_setOf]
  intro _
  right
  simpa using isIPStarSet_univ G

/-- **Boolean algebra closure (complementation)**: the complement of a TIP*-set is a TIP*-set. -/
theorem IsTIPStarSet.compl {G : Type u} [Group G] {A : Set G} (hA : IsTIPStarSet A) :
    IsTIPStarSet Aᶜ := by
  rw [isTIPStarSet_iff_setOf] at hA ⊢
  intro g
  have hc : ({x : G | x * g⁻¹ ∈ Aᶜ} : Set G) = ({x : G | x * g⁻¹ ∈ A}ᶜ) := rfl
  rw [hc, compl_compl]
  exact (hA g).symm

/-- Equivalence `IsTIPStarSet Aᶜ ↔ IsTIPStarSet A`. -/
theorem isTIPStarSet_compl_iff {G : Type u} [Group G] {A : Set G} :
    IsTIPStarSet Aᶜ ↔ IsTIPStarSet A :=
  ⟨fun h ↦ compl_compl A ▸ h.compl, IsTIPStarSet.compl⟩

/-- **Boolean algebra closure (intersection)**: the intersection of two TIP*-sets is a TIP*-set. -/
theorem IsTIPStarSet.inter {G : Type u} [Group G] {A B : Set G}
    (hA : IsTIPStarSet A) (hB : IsTIPStarSet B) : IsTIPStarSet (A ∩ B) := by
  rw [isTIPStarSet_iff_setOf] at hA hB ⊢
  intro g
  have heq : {x : G | x * g⁻¹ ∈ A ∩ B} =
      {x : G | x * g⁻¹ ∈ A} ∩ {x : G | x * g⁻¹ ∈ B} := rfl
  rw [heq]
  rcases hA g with hAg | hAgc
  · rcases hB g with hBg | hBgc
    · exact Or.inl (hAg.inter hBg)
    · exact Or.inr (hBgc.mono fun x hx h ↦ hx h.2)
  · exact Or.inr (hAgc.mono fun x hx h ↦ hx h.1)

/-- **Boolean algebra closure (union)**: the union of two TIP*-sets is a TIP*-set. -/
theorem IsTIPStarSet.union {G : Type u} [Group G] {A B : Set G}
    (hA : IsTIPStarSet A) (hB : IsTIPStarSet B) : IsTIPStarSet (A ∪ B) := by
  have heq : A ∪ B = (Aᶜ ∩ Bᶜ)ᶜ := by ext x; simp
  rw [heq]
  exact (hA.compl.inter hB.compl).compl

/-- **Boolean algebra closure (set difference)**: the difference of two TIP*-sets is a TIP*-set. -/
theorem IsTIPStarSet.sdiff {G : Type u} [Group G] {A B : Set G}
    (hA : IsTIPStarSet A) (hB : IsTIPStarSet B) : IsTIPStarSet (A \ B) :=
  hA.inter hB.compl

/-- Characterization of IP*-recurrent points in the Bernoulli shift $2^G$: $x \in 2^G$ is
IP*-recurrent if and only if $\{g \in G : x(g) = x(e_G)\}$ is a TIP*-set. -/
theorem bernoulliShift_isIPStarRecurrentPt_iff_isTIPStarSet {G : Type u} [Group G]
    {x : BernoulliShift G} :
    IsIPStarRecurrentPt G x ↔ IsTIPStarSet {g : G | x g = x 1} := by
  let A : Set G := {g : G | x g = x 1}
  constructor
  · intro hx_ip
    have hx_dist : IsDistalPoint G x := hx_ip.isDistalPoint
    rw [isTIPStarSet_iff_setOf]
    intro g
    let g₀ : G := g⁻¹
    have hg₀_ip : IsIPStarRecurrentPt G (g₀ • x) := (hx_dist.smul g₀).isIPStarRecurrentPt
    let U₀ : Set (BernoulliShift G) := {y | y 1 = x 1}
    let U₁ : Set (BernoulliShift G) := {y | y 1 ≠ x 1}
    have hU₀o : IsOpen U₀ :=
      (isOpen_discrete ({x 1} : Set Bool)).preimage (ShiftSpace.continuous_eval 1)
    have hU₁o : IsOpen U₁ :=
      (isOpen_discrete ({x 1}ᶜ : Set Bool)).preimage (ShiftSpace.continuous_eval 1)
    by_cases heq : x g₀ = x 1
    · left
      have hmem : g₀ • x ∈ U₀ := by simp [U₀, heq]
      have hret := isIPStarRecurrentPt_iff.mp hg₀_ip U₀ hU₀o hmem
      convert hret using 1
      ext h
      simp [U₀, g₀]
    · right
      have hmem : g₀ • x ∈ U₁ := by simp [U₁, heq]
      have hret := isIPStarRecurrentPt_iff.mp hg₀_ip U₁ hU₁o hmem
      convert hret using 1
      ext h
      simp [U₁, g₀]
  · intro hA
    refine isIPStarRecurrentPt_iff.mpr fun U hUo hxU ↦ ?_
    obtain ⟨F, hFU⟩ := ShiftSpace.exists_cylinder_subset_of_isOpen hUo hxU
    let B : G → Set G := fun g₀ ↦ {g : G | x (g₀ * g) = x g₀}
    have hB_ipstar : ∀ g₀ ∈ F, IsIPStarSet (B g₀) := by
      intro g₀ _
      by_cases heq : x g₀ = x 1
      · have hmem : (g₀⁻¹)⁻¹ ∈ A := by simpa [A] using heq
        have hip : IsIPStarSet ((g₀⁻¹ * ·) '' A) :=
          (hA.isIPStarSet_leftMul_iff g₀⁻¹).mpr hmem
        convert hip using 1
        ext g
        simp [B, A, heq]
      · have hnot : (g₀⁻¹)⁻¹ ∉ A := by simpa [A] using heq
        have hip : IsIPStarSet (((g₀⁻¹ * ·) '' A)ᶜ) :=
          (hA.isIPStarSet_compl_leftMul_iff g₀⁻¹).mpr hnot
        have hbool : ∀ b : Bool, (b = x g₀ ↔ b ≠ x 1) := by
          revert heq
          cases x g₀ <;> cases x 1 <;> decide
        convert hip using 1
        ext g
        simp [B, A, hbool (x (g₀ * g))]
    have hInter : IsIPStarSet (⋂ g₀ ∈ F, B g₀) := isIPStarSet_biInter F hB_ipstar
    refine hInter.mono fun g hg ↦ hFU ?_
    rw [ShiftSpace.mem_cylinder_iff]
    rintro ⟨g₀, hg₀F⟩
    exact Set.mem_iInter₂.mp hg g₀ hg₀F

/-- **Characterization of distal points in the Bernoulli shift**: a point $x \in 2^G$ is distal if
and only if $\{g \in G : x(g) = x(e_G)\}$ is a TIP*-set. -/
theorem bernoulliShift_isDistalPoint_iff_isTIPStarSet {G : Type u} [Group G]
    {x : BernoulliShift G} :
    IsDistalPoint G x ↔ IsTIPStarSet {g : G | x g = x 1} :=
  isDistalPoint_iff_isIPStarRecurrentPt.trans bernoulliShift_isIPStarRecurrentPt_iff_isTIPStarSet

end Papers.arxiv_2607_26446
