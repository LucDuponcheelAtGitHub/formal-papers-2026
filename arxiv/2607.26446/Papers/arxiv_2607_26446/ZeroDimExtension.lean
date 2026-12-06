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

public import PaperLib.Dynamics.Minimal.StrictlyAI
public import Papers.arxiv_2607_26446.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.DiscreteUniformity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Section 4 (Part 1): Zero-Dimensional Extensions and Orbit-Avoiding Partitions

This module formalizes Lemmas 4.1–4.4 of Su Gao, Hanfeng Li, and Ruiwen Li, *On the denseness of
distal points* (`arXiv:2607.26446v1`), under standard Lean axioms:

- Bridges (`isDistalPoint_iff_isOrbitDistalPt`, `isPointDistalAction_iff_isPointDistal`) and
  refining open-family sequences (`familyMesh`, `IsZeroDimOpenSeq`, `OpenFamilyElem`).
- **Lemma 4.1** (`isClosed_subshiftSet`, `smul_mem_subshiftSet`, `SubshiftZ`,
  `isFactorMap_subshiftProj`, `ZeroDimExt`, `singleton_zeroDimExtFactor_eq_iInter`,
  `isFactorMap_zeroDimExtFactor`): closed $G$-invariant subshifts $Z_n \subseteq (\mathcal{U}_n)^G$,
  bonding factor maps $\pi_n : Z_{n+1} \to Z_n$, zero-dimensional limit $Z = \varprojlim Z_n$,
  Equation (4.1), and the factor map $\pi : Z \to X$.
- **Lemma 4.2** (`existsUnique_zeroDimExtFactor_eq`, `preimage_zeroDimExtFactor_eq_singleton`):
  singleton fiber $|\pi^{-1}(x)| = 1$ whenever $Gx \subseteq \bigcup \mathcal{U}_n$ for all $n$.
- **Lemma 4.3** (`exists_isZeroDimOpenSeq_avoid_orbit`): refining open-family sequence with
  vanishing mesh whose unions contain a given dense orbit $Gx$.
- **Lemma 4.4** (`isDistalPoint_of_preimage_singleton`): lifting distal points at singleton fibers.
-/

public section

open Filter Function Set Topology
open scoped Pointwise Uniformity

namespace Papers.arxiv_2607_26446
universe u v w

/-! ### Orbit-Distality Bridges, Mesh, and Refining Open-Family Sequences -/
/-- Equivalence between `IsDistalPoint` and `MulAction.IsOrbitDistalPt`. -/
theorem isDistalPoint_iff_isOrbitDistalPt {G : Type u} {X : Type v} [UniformSpace X] [SMul G X]
    {x : X} : IsDistalPoint G x ↔ MulAction.IsOrbitDistalPt G x := by
  rw [isDistalPoint_iff, MulAction.isOrbitDistalPt_iff]
/-- Equivalence between `IsPointDistalAction` and `MulAction.IsPointDistal`. -/
theorem isPointDistalAction_iff_isPointDistal {G : Type u} {X : Type v} [UniformSpace X]
    [SMul G X] : IsPointDistalAction G X ↔ MulAction.IsPointDistal G X := by
  rw [isPointDistalAction_iff, MulAction.isPointDistal_iff]
  simp_rw [isDistalPoint_iff_isOrbitDistalPt]

/-- Any finite family of subsets whose union is dense in a nonempty space is nonempty. -/
theorem nonempty_finset_of_dense_biUnion {X : Type v} [TopologicalSpace X] [Nonempty X]
    {𝒜 : Finset (Set X)} (hd : Dense (⋃ V ∈ 𝒜, V)) : 𝒜.Nonempty := by
  by_contra! hempty; subst hempty; obtain ⟨_, hx⟩ := hd.nonempty; simp at hx

/-- Mesh $\mathrm{mesh}(\mathcal{A}) := \max_{V \in \mathcal{A}} \mathrm{diam}(V)$ of a nonempty
finite family $\mathcal{A}$. -/
noncomputable def familyMesh {X : Type v} [PseudoMetricSpace X] (𝒜 : Finset (Set X))
    (h𝒜 : 𝒜.Nonempty) : ℝ := 𝒜.sup' h𝒜 Metric.diam
/-- Definitional unfolding of `familyMesh`. -/
theorem familyMesh_def {X : Type v} [PseudoMetricSpace X] (𝒜 : Finset (Set X))
    (h𝒜 : 𝒜.Nonempty) : familyMesh 𝒜 h𝒜 = 𝒜.sup' h𝒜 Metric.diam := by rfl
/-- Upper-bound characterization of `familyMesh`. -/
@[simp, grind =] theorem familyMesh_le_iff {X : Type v} [PseudoMetricSpace X] {𝒜 : Finset (Set X)}
    (h𝒜 : 𝒜.Nonempty) {r : ℝ} : familyMesh 𝒜 h𝒜 ≤ r ↔ ∀ V ∈ 𝒜, Metric.diam V ≤ r :=
  Finset.sup'_le_iff h𝒜 Metric.diam
/-- Diameter of any member of $\mathcal{A}$ is bounded by `familyMesh 𝒜 h𝒜`. -/
theorem diam_le_familyMesh {X : Type v} [PseudoMetricSpace X] {𝒜 : Finset (Set X)}
    (h𝒜 : 𝒜.Nonempty) {V : Set X} (hV : V ∈ 𝒜) : Metric.diam V ≤ familyMesh 𝒜 h𝒜 :=
  Finset.le_sup' Metric.diam hV
/-- Nonnegativity of `familyMesh`. -/
theorem familyMesh_nonneg {X : Type v} [PseudoMetricSpace X] {𝒜 : Finset (Set X)}
    (h𝒜 : 𝒜.Nonempty) : 0 ≤ familyMesh 𝒜 h𝒜 :=
  let ⟨_, hV⟩ := h𝒜; Metric.diam_nonneg.trans (diam_le_familyMesh h𝒜 hV)

/-- A sequence $\{\mathcal{U}_n\}_{n \in \mathbb{N}}$ of finite families of subsets of a metric
space $X$ is a *zero-dimensional extension open-family sequence* if each $\mathcal{U}_n$ is a
nonempty pairwise-disjoint family of nonempty open sets with dense union, $\mathcal{U}_{n+1}$
refines $\mathcal{U}_n$, and $\mathrm{mesh}(\mathcal{U}_n) \to 0$ as $n \to \infty$. -/
def IsZeroDimOpenSeq {X : Type v} [MetricSpace X] (U : ℕ → Finset (Set X)) : Prop :=
  ∃ hne : ∀ n : ℕ, (U n).Nonempty, (∀ n : ℕ, ∀ V ∈ U n, IsOpen V ∧ V.Nonempty) ∧
    (∀ n : ℕ, (U n : Set (Set X)).PairwiseDisjoint id) ∧ (∀ n : ℕ, Dense (⋃ V ∈ U n, V)) ∧
    (∀ n : ℕ, ∀ W ∈ U (n + 1), ∃ V ∈ U n, W ⊆ V) ∧
    Tendsto (fun n ↦ familyMesh (U n) (hne n)) atTop (𝓝 0)
/-- Definitional unfolding of `IsZeroDimOpenSeq`. -/
theorem isZeroDimOpenSeq_def {X : Type v} [MetricSpace X] (U : ℕ → Finset (Set X)) :
    IsZeroDimOpenSeq U = (∃ hne : ∀ n : ℕ, (U n).Nonempty,
      (∀ n : ℕ, ∀ V ∈ U n, IsOpen V ∧ V.Nonempty) ∧
      (∀ n : ℕ, (U n : Set (Set X)).PairwiseDisjoint id) ∧ (∀ n : ℕ, Dense (⋃ V ∈ U n, V)) ∧
      (∀ n : ℕ, ∀ W ∈ U (n + 1), ∃ V ∈ U n, W ⊆ V) ∧
      Tendsto (fun n ↦ familyMesh (U n) (hne n)) atTop (𝓝 0)) := by rfl
/-- Characterization of `IsZeroDimOpenSeq`. -/
@[simp, grind =] theorem isZeroDimOpenSeq_iff {X : Type v} [MetricSpace X]
    {U : ℕ → Finset (Set X)} : IsZeroDimOpenSeq U ↔ ∃ hne : ∀ n : ℕ, (U n).Nonempty,
      (∀ n : ℕ, ∀ V ∈ U n, IsOpen V ∧ V.Nonempty) ∧
      (∀ n : ℕ, (U n : Set (Set X)).PairwiseDisjoint id) ∧ (∀ n : ℕ, Dense (⋃ V ∈ U n, V)) ∧
      (∀ n : ℕ, ∀ W ∈ U (n + 1), ∃ V ∈ U n, W ⊆ V) ∧
      Tendsto (fun n ↦ familyMesh (U n) (hne n)) atTop (𝓝 0) := by rfl

namespace IsZeroDimOpenSeq
variable {X : Type v} [MetricSpace X] {U : ℕ → Finset (Set X)}
/-- Nonemptiness of each finite family $\mathcal{U}_n$. -/
theorem nonempty_finset (hU : IsZeroDimOpenSeq U) (n : ℕ) : (U n).Nonempty := hU.1 n
/-- Openness of every member $V \in \mathcal{U}_n$. -/
theorem isOpen (hU : IsZeroDimOpenSeq U) {n : ℕ} {V : Set X} (hV : V ∈ U n) : IsOpen V :=
  (hU.2.1 n V hV).1
/-- Nonemptiness of every member $V \in \mathcal{U}_n$. -/
theorem nonempty_mem (hU : IsZeroDimOpenSeq U) {n : ℕ} {V : Set X} (hV : V ∈ U n) : V.Nonempty :=
  (hU.2.1 n V hV).2
/-- Pairwise disjointness of $\mathcal{U}_n$. -/
theorem pairwiseDisjoint (hU : IsZeroDimOpenSeq U) (n : ℕ) :
    (U n : Set (Set X)).PairwiseDisjoint id := hU.2.2.1 n
/-- Density of $\bigcup_{V \in \mathcal{U}_n} V$ in $X$. -/
theorem dense_biUnion (hU : IsZeroDimOpenSeq U) (n : ℕ) : Dense (⋃ V ∈ U n, V) := hU.2.2.2.1 n
/-- Refinement property: every $W \in \mathcal{U}_{n+1}$ lies in some $V \in \mathcal{U}_n$. -/
theorem refines (hU : IsZeroDimOpenSeq U) (n : ℕ) {W : Set X} (hW : W ∈ U (n + 1)) :
    ∃ V ∈ U n, W ⊆ V := hU.2.2.2.2.1 n W hW
/-- Vanishing mesh $\mathrm{mesh}(\mathcal{U}_n) \to 0$ as $n \to \infty$. -/
theorem tendsto_mesh (hU : IsZeroDimOpenSeq U) :
    Tendsto (fun n ↦ familyMesh (U n) (hU.nonempty_finset n)) atTop (𝓝 0) := hU.2.2.2.2.2
/-- Nonemptiness of the ambient space $X$. -/
theorem nonempty_space (hU : IsZeroDimOpenSeq U) : Nonempty X :=
  let ⟨_, hV⟩ := hU.nonempty_finset 0; let ⟨x, _⟩ := hU.nonempty_mem hV; ⟨x⟩
/-- Union of closures $\bigcup_{V \in \mathcal{U}_n} \overline{V} = X$. -/
theorem biUnion_closure_eq_univ (hU : IsZeroDimOpenSeq U) (n : ℕ) :
    (⋃ V ∈ U n, closure V) = Set.univ := by
  rw [← Finset.closure_biUnion]; exact (hU.dense_biUnion n).closure_eq

/-- Closure refinement formula: for every $V \in \mathcal{U}_n$,
$\overline{V} = \bigcup_{W \in \mathcal{U}_{n+1},\, W \subseteq V} \overline{W}$. -/
theorem closure_eq_biUnion_closure (hU : IsZeroDimOpenSeq U) {n : ℕ} {V : Set X} (hV : V ∈ U n) :
    closure V = ⋃ (W ∈ U (n + 1)) (_ : W ⊆ V), closure W := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun _ _ ↦ iUnion_subset fun hWV ↦ closure_mono hWV)
  refine closure_minimal (fun x hxV ↦ ?_) ((U (n + 1)).finite_toSet.isClosed_biUnion fun _ _ ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
  have hx_all : x ∈ ⋃ W ∈ U (n + 1), closure W := by
    rw [hU.biUnion_closure_eq_univ (n + 1)]; exact mem_univ x
  obtain ⟨W, hW_mem, hx_clW⟩ := mem_iUnion₂.mp hx_all
  obtain ⟨V', hV'_mem, hWV'⟩ := hU.refines n hW_mem
  have hVV' : V = V' := by_contra fun hne ↦ Set.disjoint_left.mp
    ((hU.pairwiseDisjoint n hV hV'_mem hne).closure_right (hU.isOpen hV)) hxV
    (closure_mono hWV' hx_clW)
  subst hVV'; exact mem_iUnion₂.mpr ⟨W, hW_mem, mem_iUnion.mpr ⟨hWV', hx_clW⟩⟩

end IsZeroDimOpenSeq

/-! ### Discrete Finite Alphabet $\mathcal{U}_n$ and Subshifts $Z_n$ -/

/-- Discrete finite alphabet of members of the $n$-th open family $\mathcal{U}_n$. -/
structure OpenFamilyElem {X : Type v} (U : ℕ → Finset (Set X)) (n : ℕ) where
  /-- Underlying subset $V \subseteq X$. -/
  val : Set X
  /-- Membership proof $V \in \mathcal{U}_n$. -/
  property : val ∈ U n

/-- Extensionality for `OpenFamilyElem`. -/
@[ext] theorem OpenFamilyElem.ext {X : Type v} {U : ℕ → Finset (Set X)} {n : ℕ}
    {a b : OpenFamilyElem U n} (h : a.val = b.val) : a = b := by cases a; cases b; congr

/-- Finite-type instance on `OpenFamilyElem U n`. -/
instance instFiniteOpenFamilyElem {X : Type v} (U : ℕ → Finset (Set X)) (n : ℕ) :
    Finite (OpenFamilyElem U n) :=
  Finite.of_injective (fun a : OpenFamilyElem U n ↦ (⟨a.val, a.property⟩ : ↥(U n)))
    fun _ _ h ↦ OpenFamilyElem.ext (congrArg Subtype.val h)

/-- Discrete uniform structure on `OpenFamilyElem U n`. -/
instance instUniformSpaceOpenFamilyElem {X : Type v} (U : ℕ → Finset (Set X)) (n : ℕ) :
    UniformSpace (OpenFamilyElem U n) := ⊥
/-- Discrete uniformity instance on `OpenFamilyElem U n`. -/
instance instDiscreteUniformityOpenFamilyElem {X : Type v} (U : ℕ → Finset (Set X)) (n : ℕ) :
    DiscreteUniformity (OpenFamilyElem U n) := ⟨rfl⟩

/-- The subset $Z_n \subseteq (\mathcal{U}_n)^G$ of configurations $z$ with
$\bigcap_{g \in G} g^{-1} \overline{z_g} \neq \varnothing$. -/
def subshiftSet (G : Type u) {X : Type v} [Group G] [TopologicalSpace X] [MulAction G X]
    (U : ℕ → Finset (Set X)) (n : ℕ) : Set (ShiftSpace G (OpenFamilyElem U n)) :=
  {z | (⋂ g : G, g⁻¹ • closure (z g).val).Nonempty}

/-- Definitional unfolding of `subshiftSet`. -/
theorem subshiftSet_def (G : Type u) {X : Type v} [Group G] [TopologicalSpace X] [MulAction G X]
    (U : ℕ → Finset (Set X)) (n : ℕ) :
    subshiftSet G U n = {z | (⋂ g : G, g⁻¹ • closure (z g).val).Nonempty} := by rfl

/-- Membership characterization for `subshiftSet`. -/
@[simp, grind =] theorem mem_subshiftSet_iff {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace X] [MulAction G X] {U : ℕ → Finset (Set X)} {n : ℕ}
    {z : ShiftSpace G (OpenFamilyElem U n)} :
    z ∈ subshiftSet G U n ↔ (⋂ g : G, g⁻¹ • closure (z g).val).Nonempty := by rfl

/-- Pointwise membership reformulation: $z \in Z_n$ iff $\exists x \in X, \forall g, gx \in
\overline{z_g}$. -/
theorem mem_subshiftSet_iff_exists_forall_smul_mem {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace X] [MulAction G X] {U : ℕ → Finset (Set X)} {n : ℕ}
    {z : ShiftSpace G (OpenFamilyElem U n)} :
    z ∈ subshiftSet G U n ↔ ∃ x : X, ∀ g : G, g • x ∈ closure (z g).val := by
  rw [mem_subshiftSet_iff, Set.nonempty_iInter]; simp_rw [Set.mem_inv_smul_set_iff]

/-- Finite-intersection characterization of $Z_n$ on a compact space $X$. -/
theorem mem_subshiftSet_iff_forall_finset_nonempty {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {U : ℕ → Finset (Set X)} {n : ℕ} {z : ShiftSpace G (OpenFamilyElem U n)} :
    z ∈ subshiftSet G U n ↔ ∀ F : Finset G, (⋂ g ∈ F, g⁻¹ • closure (z g).val).Nonempty := by
  rw [mem_subshiftSet_iff]
  refine ⟨fun ⟨x, hx⟩ F ↦ ⟨x, mem_iInter₂.mpr fun g _ ↦ mem_iInter.mp hx g⟩, fun h ↦ ?_⟩
  by_contra! hempty
  have hcl : ∀ g : G, IsClosed (g⁻¹ • closure (z g).val) := fun g ↦ by
    rw [show g⁻¹ • closure (z g).val = (g • ·) ⁻¹' closure (z g).val by
      ext; exact Set.mem_inv_smul_set_iff]
    exact isClosed_closure.preimage (continuous_const_smul g)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subfamily_closed _ hcl (by simp [hempty])
  obtain ⟨x, hx⟩ := h F; exact Set.disjoint_left.mp hF (mem_univ x) hx

/-- For a continuous action on a compact space $X$, $Z_n$ is closed in $(\mathcal{U}_n)^G$. -/
theorem isClosed_subshiftSet (G : Type u) {X : Type v} [Group G] [TopologicalSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (U : ℕ → Finset (Set X)) (n : ℕ) :
    IsClosed (subshiftSet G U n) := by
  have heq : subshiftSet G U n = ⋂ F : Finset G,
      (fun z : ShiftSpace G (OpenFamilyElem U n) ↦ fun g : F ↦ z g.1) ⁻¹'
        {p : F → OpenFamilyElem U n | (⋂ g : F, g.1⁻¹ • closure (p g).val).Nonempty} := by
    ext z; rw [mem_subshiftSet_iff_forall_finset_nonempty, mem_iInter]
    refine forall_congr' fun F ↦ ?_
    rw [show (⋂ g ∈ F, g⁻¹ • closure (z g).val) = ⋂ g : F, g.1⁻¹ • closure (z g.1).val by
      ext; simp]; rfl
  rw [heq]; exact isClosed_iInter fun F ↦
    (isClosed_discrete _).preimage (continuous_pi fun g : F ↦ ShiftSpace.continuous_eval g.1)

/-- $G$-invariance of $Z_n$ under the right-shift action on $(\mathcal{U}_n)^G$. -/
theorem smul_mem_subshiftSet {G : Type u} {X : Type v} [Group G] [TopologicalSpace X]
    [MulAction G X] {U : ℕ → Finset (Set X)} {n : ℕ} (h : G)
    {z : ShiftSpace G (OpenFamilyElem U n)} (hz : z ∈ subshiftSet G U n) :
    h • z ∈ subshiftSet G U n := by
  obtain ⟨x, hx⟩ := mem_subshiftSet_iff_exists_forall_smul_mem.mp hz
  refine mem_subshiftSet_iff_exists_forall_smul_mem.mpr ⟨h • x, fun g ↦ ?_⟩
  rw [ShiftSpace.smul_apply, ← mul_smul]; exact hx (g * h)

/-- The $G$-invariant subshift $Z_n \subseteq (\mathcal{U}_n)^G$ packaged as a `SubMulAction`. -/
def subshiftSubMulAction (G : Type u) {X : Type v} [Group G] [TopologicalSpace X] [MulAction G X]
    (U : ℕ → Finset (Set X)) (n : ℕ) : SubMulAction G (ShiftSpace G (OpenFamilyElem U n)) where
  carrier := subshiftSet G U n
  smul_mem' h _ hz := smul_mem_subshiftSet h hz

/-- Carrier type $Z_n$ of the $n$-th subshift in the zero-dimensional extension tower. -/
abbrev SubshiftZ (G : Type u) {X : Type v} [Group G] [TopologicalSpace X] [MulAction G X]
    (U : ℕ → Finset (Set X)) (n : ℕ) : Type (max u v) := ↥(subshiftSubMulAction G U n)

/-- Compactness of $Z_n$ when $X$ is compact. -/
instance instCompactSpaceSubshiftZ {G : Type u} {X : Type v} [Group G] [TopologicalSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] (U : ℕ → Finset (Set X)) (n : ℕ) :
    CompactSpace (SubshiftZ G U n) :=
  isCompact_iff_compactSpace.mp (isClosed_subshiftSet G U n).isCompact
/-- Zero-dimensionality of the subshift $Z_n$. -/
instance instZeroDimensionalSpaceSubshiftZ {G : Type u} {X : Type v} [Group G] [TopologicalSpace X]
    [MulAction G X] (U : ℕ → Finset (Set X)) (n : ℕ) : ZeroDimensionalSpace (SubshiftZ G U n) :=
  Topology.IsInducing.subtypeVal.hasSmallInductiveDimensionLT inferInstance
/-- Metrizability of the subshift $Z_n$ for countable $G$. -/
instance instMetrizableSpaceSubshiftZ {G : Type u} {X : Type v} [Group G] [Countable G]
    [TopologicalSpace X] [MulAction G X] (U : ℕ → Finset (Set X)) (n : ℕ) :
    TopologicalSpace.MetrizableSpace (SubshiftZ G U n) :=
  Topology.IsEmbedding.subtypeVal.metrizableSpace
/-- Continuity of each group translation on $Z_n$. -/
instance instContinuousConstSMulSubshiftZ {G : Type u} {X : Type v} [Group G] [TopologicalSpace X]
    [MulAction G X] (U : ℕ → Finset (Set X)) (n : ℕ) :
    ContinuousConstSMul G (SubshiftZ G U n) :=
  ⟨fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩

/-! ### Parent Alphabet Map and Bonding Factor Maps $\pi_n : Z_{n+1} \to Z_n$ -/

private theorem existsUnique_parent_openFamilyElem {X : Type v} [MetricSpace X]
    {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) (n : ℕ) (w : OpenFamilyElem U (n + 1)) :
    ∃! v : OpenFamilyElem U n, w.val ⊆ v.val := by
  obtain ⟨V, hV, hwV⟩ := hU.refines n w.property
  refine ⟨⟨V, hV⟩, hwV, fun v' hv' ↦ OpenFamilyElem.ext (by_contra fun hne ↦ ?_)⟩
  obtain ⟨y, hy⟩ := hU.nonempty_mem w.property
  exact Set.disjoint_left.mp (hU.pairwiseDisjoint n v'.property hV hne) (hv' hy) (hwV hy)

/-- Unique parent open set in $\mathcal{U}_n$ containing $w \in \mathcal{U}_{n+1}$. -/
noncomputable def parentOpenElem {X : Type v} [MetricSpace X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) (n : ℕ) (w : OpenFamilyElem U (n + 1)) : OpenFamilyElem U n :=
  Classical.choose (existsUnique_parent_openFamilyElem hU n w)

/-- Every $w \in \mathcal{U}_{n+1}$ is contained in `parentOpenElem hU n w`. -/
theorem subset_parentOpenElem {X : Type v} [MetricSpace X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) (n : ℕ) (w : OpenFamilyElem U (n + 1)) :
    w.val ⊆ (parentOpenElem hU n w).val :=
  (Classical.choose_spec (existsUnique_parent_openFamilyElem hU n w)).1

/-- Uniqueness characterization of `parentOpenElem`: $v = \mathrm{parentOpenElem}(w)$ iff
$w \subseteq v$. -/
theorem parentOpenElem_eq_iff {X : Type v} [MetricSpace X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) {n : ℕ} {w : OpenFamilyElem U (n + 1)} {v : OpenFamilyElem U n} :
    parentOpenElem hU n w = v ↔ w.val ⊆ v.val :=
  ⟨fun h ↦ h ▸ subset_parentOpenElem hU n w,
    fun h ↦ ((Classical.choose_spec (existsUnique_parent_openFamilyElem hU n w)).2 v h).symm⟩

/-- The bonding map $\pi_n : Z_{n+1} \to Z_n$ characterized coordinatewise by
$\pi_n(z)_g \supseteq z_g$. -/
noncomputable def subshiftProj (G : Type u) {X : Type v} [Group G] [MetricSpace X] [MulAction G X]
    {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) (n : ℕ) (z : SubshiftZ G U (n + 1)) :
    SubshiftZ G U n :=
  ⟨⟨fun g ↦ parentOpenElem hU n (z.1 g)⟩, by
    obtain ⟨x, hx⟩ := mem_subshiftSet_iff_exists_forall_smul_mem.mp z.2
    exact mem_subshiftSet_iff_exists_forall_smul_mem.mpr
      ⟨x, fun g ↦ closure_mono (subset_parentOpenElem hU n (z.1 g)) (hx g)⟩⟩

/-- Coordinate evaluation of `subshiftProj`. -/
@[simp, grind =] theorem subshiftProj_apply_coe {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) (n : ℕ)
    (z : SubshiftZ G U (n + 1)) (g : G) :
    (subshiftProj G hU n z).1 g = parentOpenElem hU n (z.1 g) := by rfl

/-- Coordinatewise inclusion $z_g \subseteq \pi_n(z)_g$ for all $z \in Z_{n+1}$ and $g \in G$. -/
theorem subset_subshiftProj_apply {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) (n : ℕ)
    (z : SubshiftZ G U (n + 1)) (g : G) :
    (z.1 g).val ⊆ ((subshiftProj G hU n z).1 g).val := subset_parentOpenElem hU n (z.1 g)

/-- Unique characterization of $\pi_n(z) = y$ via $z_g \subseteq y_g$ for all $g \in G$. -/
theorem subshiftProj_eq_iff {G : Type u} {X : Type v} [Group G] [MetricSpace X] [MulAction G X]
    {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) {n : ℕ} {z : SubshiftZ G U (n + 1)}
    {y : SubshiftZ G U n} : subshiftProj G hU n z = y ↔ ∀ g : G, (z.1 g).val ⊆ (y.1 g).val :=
  ⟨fun h g ↦ h ▸ subset_subshiftProj_apply hU n z g,
    fun h ↦ Subtype.ext (ShiftSpace.ext fun g ↦ (parentOpenElem_eq_iff hU).mpr (h g))⟩

/-- Continuity of the bonding map $\pi_n : Z_{n+1} \to Z_n$. -/
theorem continuous_subshiftProj (G : Type u) {X : Type v} [Group G] [MetricSpace X] [MulAction G X]
    {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) (n : ℕ) :
    Continuous (subshiftProj G hU n) :=
  Continuous.subtype_mk (ShiftSpace.continuous_iff.mpr fun g ↦
    (continuous_of_discreteTopology (f := parentOpenElem hU n)).comp
      ((ShiftSpace.continuous_eval g).comp continuous_subtype_val)) _

/-- $G$-equivariance of $\pi_n : Z_{n+1} \to Z_n$. -/
theorem subshiftProj_smul {G : Type u} {X : Type v} [Group G] [MetricSpace X] [MulAction G X]
    {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) (n : ℕ) (h : G)
    (z : SubshiftZ G U (n + 1)) : subshiftProj G hU n (h • z) = h • subshiftProj G hU n z :=
  Subtype.ext (ShiftSpace.ext fun _ ↦ rfl)

private theorem exists_step_lift {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) (n : ℕ) {x : X}
    {y : SubshiftZ G U n} (hy : ∀ g : G, g • x ∈ closure (y.1 g).val) :
    ∃ z : SubshiftZ G U (n + 1),
      subshiftProj G hU n z = y ∧ ∀ g : G, g • x ∈ closure (z.1 g).val := by
  have hex : ∀ g : G, ∃ w : OpenFamilyElem U (n + 1),
      w.val ⊆ (y.1 g).val ∧ g • x ∈ closure w.val := fun g ↦ by
    have hmem : g • x ∈ ⋃ (W ∈ U (n + 1)) (_ : W ⊆ (y.1 g).val), closure W := by
      rw [← hU.closure_eq_biUnion_closure (y.1 g).property]; exact hy g
    obtain ⟨W, hW_mem, hsub_cl⟩ := mem_iUnion₂.mp hmem
    obtain ⟨hW_sub, hgxW⟩ := mem_iUnion.mp hsub_cl; exact ⟨⟨W, hW_mem⟩, hW_sub, hgxW⟩
  choose w hw_sub hw_cl using hex
  exact ⟨⟨⟨w⟩, mem_subshiftSet_iff_exists_forall_smul_mem.mpr ⟨x, hw_cl⟩⟩,
    (subshiftProj_eq_iff hU).mpr hw_sub, hw_cl⟩

/-- Surjectivity of $\pi_n : Z_{n+1} \to Z_n$. -/
theorem surjective_subshiftProj (G : Type u) {X : Type v} [Group G] [MetricSpace X] [MulAction G X]
    {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) (n : ℕ) :
    Surjective (subshiftProj G hU n) := fun y ↦ by
  obtain ⟨x, hx⟩ := mem_subshiftSet_iff_exists_forall_smul_mem.mp y.2
  obtain ⟨z, hz, -⟩ := exists_step_lift hU n hx; exact ⟨z, hz⟩

/-- Each bonding map $\pi_n : Z_{n+1} \to Z_n$ is a factor map. -/
theorem isFactorMap_subshiftProj (G : Type u) {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) (n : ℕ) :
    MulAction.IsFactorMap G (subshiftProj G hU n) :=
  MulAction.isFactorMap_iff.mpr
    ⟨continuous_subshiftProj G hU n, surjective_subshiftProj G hU n, subshiftProj_smul hU n⟩

/-! ### Projective Limit $Z = \varprojlim Z_n$ and Factor Map $\pi : Z \to X$ -/

/-- Closedness of the projective-limit thread set inside $\prod_{n \in \mathbb{N}} Z_n$. -/
theorem isClosed_zeroDimExtThreads (G : Type u) {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) :
    IsClosed {z : ∀ n : ℕ, SubshiftZ G U n | ∀ n : ℕ, subshiftProj G hU n (z (n + 1)) = z n} := by
  rw [show {z : ∀ n : ℕ, SubshiftZ G U n | ∀ n : ℕ, subshiftProj G hU n (z (n + 1)) = z n} =
    ⋂ n : ℕ, {z | subshiftProj G hU n (z (n + 1)) = z n} by ext; simp]
  exact isClosed_iInter fun n ↦
    isClosed_eq ((continuous_subshiftProj G hU n).comp (continuous_apply (n + 1)))
      (continuous_apply n)

/-- The projective limit $Z = \varprojlim Z_n$ as a `SubMulAction` of $\prod_{n \in \mathbb{N}}
Z_n$. -/
noncomputable def zeroDimExtSubMulAction (G : Type u) {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) :
    SubMulAction G (∀ n : ℕ, SubshiftZ G U n) where
  carrier := {z | ∀ n : ℕ, subshiftProj G hU n (z (n + 1)) = z n}
  smul_mem' h z hz n := by
    change subshiftProj G hU n (h • z (n + 1)) = h • z n; rw [subshiftProj_smul, hz n]

/-- Carrier space $Z = \varprojlim_{n \to \infty} Z_n$ of the zero-dimensional extension. -/
abbrev ZeroDimExt (G : Type u) {X : Type v} [Group G] [MetricSpace X] [MulAction G X]
    {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) : Type (max u v) :=
  ↥(zeroDimExtSubMulAction G hU)

/-- Compactness of $Z = \varprojlim Z_n$ when $X$ is compact. -/
instance instCompactSpaceZeroDimExt {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) : CompactSpace (ZeroDimExt G hU) :=
  isCompact_iff_compactSpace.mp (isClosed_zeroDimExtThreads G hU).isCompact
/-- Zero-dimensionality of $Z = \varprojlim Z_n$. -/
instance instZeroDimensionalSpaceZeroDimExt {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) :
    ZeroDimensionalSpace (ZeroDimExt G hU) :=
  Topology.IsInducing.subtypeVal.hasSmallInductiveDimensionLT inferInstance

private theorem metrizableSpace_pi_countable {ι : Type*} [Countable ι] {A : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace.MetrizableSpace (A i)] :
    TopologicalSpace.MetrizableSpace (∀ i, A i) :=
  let _ : ∀ i, UniformSpace (A i) := fun i ↦ TopologicalSpace.pseudoMetrizableSpaceUniformity (A i)
  have _ : ∀ i, IsCountablyGenerated (𝓤 (A i)) :=
    fun i ↦ TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated (A i)
  inferInstance

/-- Metrizability of $Z = \varprojlim Z_n$ for countable $G$. -/
instance instMetrizableSpaceZeroDimExt {G : Type u} {X : Type v} [Group G] [Countable G]
    [MetricSpace X] [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) :
    TopologicalSpace.MetrizableSpace (ZeroDimExt G hU) :=
  have _ : TopologicalSpace.MetrizableSpace (∀ n : ℕ, SubshiftZ G U n) :=
    metrizableSpace_pi_countable
  Topology.IsEmbedding.subtypeVal.metrizableSpace
/-- Continuity of each group translation on $Z = \varprojlim Z_n$. -/
instance instContinuousConstSMulZeroDimExt {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) :
    ContinuousConstSMul G (ZeroDimExt G hU) :=
  ⟨fun g ↦ Continuous.subtype_mk (continuous_pi fun n ↦
    (continuous_const_smul g).comp ((continuous_apply n).comp continuous_subtype_val)) _⟩

/-- Antitonicity $z_{n+1, g} \subseteq z_{n, g}$ along any thread $z \in Z$. -/
theorem subset_succ_zeroDimExt {G : Type u} {X : Type v} [Group G] [MetricSpace X] [MulAction G X]
    {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) (z : ZeroDimExt G hU) (n : ℕ) (g : G) :
    ((z.1 (n + 1)).1 g).val ⊆ ((z.1 n).1 g).val := (subshiftProj_eq_iff hU).mp (z.2 n) g

private theorem existsUnique_mem_iInter_closure_one {G : Type u} {X : Type v} [Group G]
    [MetricSpace X] [CompactSpace X] [MulAction G X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) (z : ZeroDimExt G hU) :
    ∃! x : X, x ∈ ⋂ n : ℕ, closure ((z.1 n).1 1).val := by
  let K : ℕ → Set X := fun n ↦ closure ((z.1 n).1 1).val
  have hK_cl : ∀ n : ℕ, IsClosed (K n) := fun _ ↦ isClosed_closure
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n ↦ closure_mono (subset_succ_zeroDimExt hU z n 1))
    (fun n ↦ (hU.nonempty_mem ((z.1 n).1 1).property).closure) (hK_cl 0).isCompact hK_cl
  refine ⟨x, hx, fun y hy ↦ eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)⟩
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hU.tendsto_mesh fun n ↦ ?_
  calc dist y x ≤ Metric.diam (K n) := Metric.dist_le_diam_of_mem (hK_cl n).isCompact.isBounded
          (mem_iInter.mp hy n) (mem_iInter.mp hx n)
    _ = Metric.diam ((z.1 n).1 1).val := Metric.diam_closure _
    _ ≤ familyMesh (U n) (hU.nonempty_finset n) :=
        diam_le_familyMesh (hU.nonempty_finset n) ((z.1 n).1 1).property

/-- The canonical factor map $\pi : Z = \varprojlim Z_n \to X$ sending $z$ to the unique point in
$\bigcap_{n \in \mathbb{N}} \overline{z_{n, e_G}}$. -/
noncomputable def zeroDimExtFactor (G : Type u) {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U)
    (z : ZeroDimExt G hU) : X := Classical.choose (existsUnique_mem_iInter_closure_one hU z)

/-- For every $z \in Z$ and $n \in \mathbb{N}$, $\pi(z) \in \overline{z_{n, e_G}}$. -/
theorem zeroDimExtFactor_mem_closure_one {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U)
    (z : ZeroDimExt G hU) (n : ℕ) : zeroDimExtFactor G hU z ∈ closure ((z.1 n).1 1).val :=
  mem_iInter.mp (Classical.choose_spec (existsUnique_mem_iInter_closure_one hU z)).1 n

/-- Singleton characterization $\{\pi(z)\} = \bigcap_{n \in \mathbb{N}} \overline{z_{n, e_G}}$. -/
theorem singleton_zeroDimExtFactor_eq_iInter_one {G : Type u} {X : Type v} [Group G]
    [MetricSpace X] [CompactSpace X] [MulAction G X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) (z : ZeroDimExt G hU) :
    ({zeroDimExtFactor G hU z} : Set X) = ⋂ n : ℕ, closure ((z.1 n).1 1).val := by
  ext y; simp only [mem_singleton_iff]
  exact ⟨fun hy ↦ hy ▸ (Classical.choose_spec (existsUnique_mem_iInter_closure_one hU z)).1,
    (Classical.choose_spec (existsUnique_mem_iInter_closure_one hU z)).2 y⟩

/-- Global intersection identity $\{\pi(z)\} = \bigcap_{n \in \mathbb{N}} \bigcap_{g \in G}
g^{-1} \overline{z_{n, g}}$ for all $z \in Z$. -/
theorem singleton_zeroDimExtFactor_eq_iInter {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) (z : ZeroDimExt G hU) :
    ({zeroDimExtFactor G hU z} : Set X) =
      ⋂ n : ℕ, ⋂ g : G, g⁻¹ • closure ((z.1 n).1 g).val := by
  let M : ℕ → Set X := fun n ↦ ⋂ g : G, g⁻¹ • closure ((z.1 n).1 g).val
  have hM_cl : ∀ n : ℕ, IsClosed (M n) := fun n ↦ isClosed_iInter fun g ↦ by
    rw [show g⁻¹ • closure ((z.1 n).1 g).val = (g • ·) ⁻¹' closure ((z.1 n).1 g).val by
      ext; exact Set.mem_inv_smul_set_iff]
    exact isClosed_closure.preimage (continuous_const_smul g)
  obtain ⟨y₀, hy₀⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed M
    (fun n _ hy ↦ mem_iInter.mpr fun g ↦
      Set.smul_set_mono (closure_mono (subset_succ_zeroDimExt hU z n g)) (mem_iInter.mp hy g))
    (fun n ↦ (z.1 n).2) (hM_cl 0).isCompact hM_cl
  have hsub : (⋂ n : ℕ, M n) ⊆ ({zeroDimExtFactor G hU z} : Set X) := by
    rw [singleton_zeroDimExtFactor_eq_iInter_one]
    exact fun _ hy ↦ mem_iInter.mpr fun n ↦ by simpa using mem_iInter.mp (mem_iInter.mp hy n) 1
  refine Subset.antisymm ?_ hsub
  obtain rfl : y₀ = zeroDimExtFactor G hU z := mem_singleton_iff.mp (hsub hy₀)
  exact singleton_subset_iff.mpr hy₀

/-- For every $z \in Z$, $n \in \mathbb{N}$, and $g \in G$,
$g \cdot \pi(z) \in \overline{z_{n, g}}$. -/
theorem smul_zeroDimExtFactor_mem_closure {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) (z : ZeroDimExt G hU) (n : ℕ) (g : G) :
    g • zeroDimExtFactor G hU z ∈ closure ((z.1 n).1 g).val := by
  have hmem : zeroDimExtFactor G hU z ∈ ⋂ m : ℕ, ⋂ h : G, h⁻¹ • closure ((z.1 m).1 h).val := by
    rw [← singleton_zeroDimExtFactor_eq_iInter hU z]; exact rfl
  exact Set.mem_inv_smul_set_iff.mp (mem_iInter.mp (mem_iInter.mp hmem n) g)

/-- Continuity of the factor map $\pi : Z \to X$. -/
theorem continuous_zeroDimExtFactor (G : Type u) {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) :
    Continuous (zeroDimExtFactor G hU) := by
  rw [continuous_iff_continuousAt]; intro z; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨n, hn⟩ := (hU.tendsto_mesh.eventually (gt_mem_nhds hε)).exists
  let evalOne : ZeroDimExt G hU → OpenFamilyElem U n := fun w ↦ (w.1 n).1 1
  have heval_cont : Continuous evalOne := (ShiftSpace.continuous_eval 1).comp
    (continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val))
  refine Filter.mem_of_superset (((isOpen_discrete {evalOne z}).preimage heval_cont).mem_nhds rfl)
    fun w (hw : (w.1 n).1 1 = (z.1 n).1 1) ↦ ?_
  calc dist (zeroDimExtFactor G hU w) (zeroDimExtFactor G hU z)
      ≤ Metric.diam (closure ((z.1 n).1 1).val) :=
        Metric.dist_le_diam_of_mem isClosed_closure.isCompact.isBounded
          (hw ▸ zeroDimExtFactor_mem_closure_one hU w n) (zeroDimExtFactor_mem_closure_one hU z n)
    _ = Metric.diam ((z.1 n).1 1).val := Metric.diam_closure _
    _ ≤ familyMesh (U n) (hU.nonempty_finset n) :=
        diam_le_familyMesh (hU.nonempty_finset n) ((z.1 n).1 1).property
    _ < ε := hn

/-- $G$-equivariance of $\pi : Z \to X$. -/
theorem zeroDimExtFactor_smul {G : Type u} {X : Type v} [Group G] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U)
    (h : G) (z : ZeroDimExt G hU) :
    zeroDimExtFactor G hU (h • z) = h • zeroDimExtFactor G hU z := by
  symm; rw [← mem_singleton_iff, singleton_zeroDimExtFactor_eq_iInter hU (h • z)]
  refine mem_iInter.mpr fun n ↦ mem_iInter.mpr fun g ↦ Set.mem_inv_smul_set_iff.mpr ?_
  change g • (h • zeroDimExtFactor G hU z) ∈ closure ((z.1 n).1 (g * h)).val
  rw [← mul_smul]; exact smul_zeroDimExtFactor_mem_closure hU z n (g * h)

/-- Surjectivity of $\pi : Z \to X$. -/
theorem surjective_zeroDimExtFactor (G : Type u) {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] {U : ℕ → Finset (Set X)} (hU : IsZeroDimOpenSeq U) :
    Surjective (zeroDimExtFactor G hU) := fun x ↦ by
  have h0 : ∀ g : G, ∃ v : OpenFamilyElem U 0, g • x ∈ closure v.val := fun g ↦ by
    have hmem : g • x ∈ ⋃ V ∈ U 0, closure V := by
      rw [hU.biUnion_closure_eq_univ 0]; exact mem_univ _
    obtain ⟨V, hV, hgx⟩ := mem_iUnion₂.mp hmem; exact ⟨⟨V, hV⟩, hgx⟩
  choose v0 hv0 using h0
  let seq : ∀ n : ℕ, {z : SubshiftZ G U n // ∀ g : G, g • x ∈ closure (z.1 g).val} :=
    Nat.rec ⟨⟨⟨v0⟩, mem_subshiftSet_iff_exists_forall_smul_mem.mpr ⟨x, hv0⟩⟩, hv0⟩
      (fun n zn ↦ ⟨Classical.choose (exists_step_lift hU n zn.2),
        (Classical.choose_spec (exists_step_lift hU n zn.2)).2⟩)
  let z : ZeroDimExt G hU :=
    ⟨fun n ↦ (seq n).1, fun n ↦ (Classical.choose_spec (exists_step_lift hU n (seq n).2)).1⟩
  refine ⟨z, Eq.symm ?_⟩
  rw [← mem_singleton_iff, singleton_zeroDimExtFactor_eq_iInter_one hU z]
  exact mem_iInter.mpr fun n ↦ by simpa using (seq n).2 (1 : G)

/-- **Zero-Dimensional Extension Factor Theorem**: $\pi : Z = \varprojlim Z_n \to X$ is a factor
map. -/
theorem isFactorMap_zeroDimExtFactor (G : Type u) {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) : MulAction.IsFactorMap G (zeroDimExtFactor G hU) :=
  MulAction.isFactorMap_iff.mpr
    ⟨continuous_zeroDimExtFactor G hU, surjective_zeroDimExtFactor G hU, zeroDimExtFactor_smul hU⟩

/-! ### Singleton Fibers over Orbit-Covered Points -/

/-- If $Gx \subseteq \bigcup_{V \in \mathcal{U}_n} V$ for all $n \in \mathbb{N}$, then $x$ has a
unique preimage under $\pi : Z \to X$. -/
theorem existsUnique_zeroDimExtFactor_eq {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) {x : X} (horb : ∀ n : ℕ, MulAction.orbit G x ⊆ ⋃ V ∈ U n, V) :
    ∃! z : ZeroDimExt G hU, zeroDimExtFactor G hU z = x := by
  obtain ⟨z₀, hz₀⟩ := surjective_zeroDimExtFactor G hU x
  refine ⟨z₀, hz₀, fun z hz ↦ Subtype.ext (funext fun n ↦ Subtype.ext (ShiftSpace.ext fun g ↦
    OpenFamilyElem.ext ?_))⟩
  obtain ⟨V, hV, hgxV⟩ := mem_iUnion₂.mp (horb n ⟨g, rfl⟩)
  have heq_V : ∀ w : OpenFamilyElem U n, g • x ∈ closure w.val → w.val = V := fun w hcl ↦
    by_contra fun hne ↦ Set.disjoint_left.mp
      ((hU.pairwiseDisjoint n hV w.property (Ne.symm hne)).closure_right (hU.isOpen hV)) hgxV hcl
  exact (heq_V ((z.1 n).1 g) (hz ▸ smul_zeroDimExtFactor_mem_closure hU z n g)).trans
    (heq_V ((z₀.1 n).1 g) (hz₀ ▸ smul_zeroDimExtFactor_mem_closure hU z₀ n g)).symm

/-- Singleton-preimage reformulation $\pi^{-1}(\{x\}) = \{z\}$ when
$Gx \subseteq \bigcup_{V \in \mathcal{U}_n} V$ for all $n \in \mathbb{N}$. -/
theorem preimage_zeroDimExtFactor_eq_singleton {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {U : ℕ → Finset (Set X)}
    (hU : IsZeroDimOpenSeq U) {x : X} (horb : ∀ n : ℕ, MulAction.orbit G x ⊆ ⋃ V ∈ U n, V) :
    ∃ z : ZeroDimExt G hU, zeroDimExtFactor G hU z = x ∧ zeroDimExtFactor G hU ⁻¹' {x} = {z} := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_zeroDimExtFactor_eq hU horb
  refine ⟨z, hz, Set.ext fun w ↦ ⟨fun hw ↦ huniq w hw, fun hw ↦ ?_⟩⟩
  rw [mem_singleton_iff.mp hw]; exact hz

/-! ### Orbit-Avoiding Refining Open-Family Construction -/
private theorem exists_ball_closure_subset_open_disjoint_closed {X : Type v} [MetricSpace X]
    {y : X} {Ω F : Set X} (hΩ : IsOpen Ω) (hyΩ : y ∈ Ω) (hF : IsClosed F) (hyF : y ∉ F) :
    ∃ r > 0, closure (Metric.ball y r) ⊆ Ω ∧ Disjoint (closure (Metric.ball y r)) F := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hΩ.inter hF.isOpen_compl) y ⟨hyΩ, hyF⟩
  refine ⟨ε / 2, half_pos hε, Metric.closure_ball_subset_closedBall.trans fun z hz ↦
    (hball (lt_of_le_of_lt hz (half_lt_self hε))).1, Set.disjoint_left.mpr fun z hz hzF ↦ ?_⟩
  exact (hball (lt_of_le_of_lt (Metric.closure_ball_subset_closedBall hz) (half_lt_self hε))).2
    hzF
private abbrev OrbitAvoidStep {X : Type v} [MetricSpace X] (D : ℝ) (x : X)
    (G : Type u) [Group G] [MulAction G X] (n : ℕ) :=
  {fam : Finset (Set X) // ∃ hne : fam.Nonempty, (∀ V ∈ fam, IsOpen V ∧ V.Nonempty) ∧
    (fam : Set (Set X)).PairwiseDisjoint id ∧ Dense (⋃ V ∈ fam, V) ∧
    familyMesh fam hne ≤ D / (2 : ℝ) ^ n ∧ MulAction.orbit G x ⊆ ⋃ V ∈ fam, V}
private abbrev InnerStep {X : Type v} (A : Type v) [PseudoMetricSpace X]
    (owner : A → Set X) (center : A → X) (rn : ℝ) (xSeq : ℕ → X) (j : ℕ) :=
  {sets : A → Set X // (∀ b : A, IsOpen (sets b)) ∧
    (∀ b : A, closure (sets b) ⊆ owner b ∩ Metric.ball (center b) rn) ∧
    (∀ b₁ b₂ : A, b₁ ≠ b₂ → Disjoint (closure (sets b₁)) (closure (sets b₂))) ∧
    xSeq j ∈ ⋃ b : A, sets b}
private theorem exists_orbitAvoidNext {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [CompactSpace X] [MulAction G X] {D : ℝ} (hD : 0 < D) {x : X}
    (hdense : Dense (MulAction.orbit G x)) {xSeq : ℕ → X}
    (hxSeq : MulAction.orbit G x = Set.range xSeq) {n : ℕ} (prev : OrbitAvoidStep D x G n) :
    ∃ next : OrbitAvoidStep D x G (n + 1), ∀ W ∈ next.1, ∃ V ∈ prev.1, W ⊆ V := by
  classical
  obtain ⟨prevFam, _, hprev_open, hprev_disj, -, -, hprev_orb⟩ := prev
  let rn : ℝ := D / (2 : ℝ) ^ (n + 2); have hrn : 0 < rn := by positivity
  have hnet : ∀ U : ↥prevFam, ∃ AU : Finset X,
      (AU : Set X) ⊆ U.1 ∧ U.1 ⊆ ⋃ a ∈ AU, Metric.ball a rn := fun U ↦ by
    obtain ⟨t, htU, htfin, hcov⟩ := Metric.finite_approx_of_totallyBounded
      (isCompact_univ.totallyBounded.subset (subset_univ U.1)) rn hrn
    refine ⟨htfin.toFinset, by simpa using htU, fun y hy ↦ ?_⟩
    obtain ⟨a, hat, hy_ball⟩ := mem_iUnion₂.mp (hcov hy)
    exact mem_iUnion₂.mpr ⟨a, htfin.mem_toFinset.mpr hat, hy_ball⟩
  choose AU hAU_sub hAU_cov using hnet; let A : Finset X := Finset.univ.biUnion AU
  have howner_ex : ∀ a : ↥A, ∃ U ∈ prevFam, a.1 ∈ U := fun a ↦ by
    obtain ⟨U, -, haAU⟩ := Finset.mem_biUnion.mp a.2; exact ⟨U.1, U.2, hAU_sub U haAU⟩
  let owner : ↥A → Set X := fun a ↦ Classical.choose (howner_ex a)
  have howner_mem : ∀ a : ↥A, owner a ∈ prevFam ∧ a.1 ∈ owner a :=
    fun a ↦ Classical.choose_spec (howner_ex a)
  have howner_eq : ∀ (a : ↥A) {U : Set X}, U ∈ prevFam → a.1 ∈ U → owner a = U :=
    fun a _ hU_mem haU ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (hprev_disj (howner_mem a).1 hU_mem hne) (howner_mem a).2 haU
  have horb_ball : ∀ k : ℕ, ∃ a : ↥A, xSeq k ∈ owner a ∩ Metric.ball a.1 rn := fun k ↦ by
    obtain ⟨U, hU_mem, hxkU⟩ := mem_iUnion₂.mp (hprev_orb (hxSeq ▸ mem_range_self k))
    obtain ⟨a, haAU, hxk_ball⟩ := mem_iUnion₂.mp (hAU_cov ⟨U, hU_mem⟩ hxkU)
    have haA : a ∈ A := Finset.mem_biUnion.mpr ⟨⟨U, hU_mem⟩, Finset.mem_univ _, haAU⟩
    exact ⟨⟨a, haA⟩, howner_eq ⟨a, haA⟩ hU_mem (hAU_sub ⟨U, hU_mem⟩ haAU) ▸ hxkU, hxk_ball⟩
  have hbase : Nonempty (InnerStep ↥A owner Subtype.val rn xSeq 0) := by
    obtain ⟨a₀, hx0_mem⟩ := horb_ball 0
    obtain ⟨r, hr, hcl_sub, -⟩ := exists_ball_closure_subset_open_disjoint_closed
      ((hprev_open (owner a₀) (howner_mem a₀).1).1.inter Metric.isOpen_ball) hx0_mem
      isClosed_empty (notMem_empty _)
    let initSets : ↥A → Set X := fun b ↦ if b = a₀ then Metric.ball (xSeq 0) r else ∅
    refine ⟨⟨initSets, ?_, ?_, ?_, mem_iUnion.mpr ⟨a₀, by
      simp [initSets, Metric.mem_ball_self hr]⟩⟩⟩
    · intro _; dsimp only [initSets]; split_ifs <;> [exact Metric.isOpen_ball; exact isOpen_empty]
    · intro _; dsimp only [initSets]; split_ifs with hb <;> [exact hb ▸ hcl_sub; simp]
    · intro _ _ hne; dsimp only [initSets]
      split_ifs with hb₁ hb₂ <;> [exact absurd (hb₁.trans hb₂.symm) hne; simp; simp; simp]
  have hstep : ∀ (j : ℕ) (cur : InnerStep ↥A owner Subtype.val rn xSeq j),
      ∃ nxt : InnerStep ↥A owner Subtype.val rn xSeq (j + 1),
        ∀ b : ↥A, cur.1 b ⊆ nxt.1 b := fun j ⟨cSets, hcOpen, hcSub, hcDisj, _⟩ ↦ by
    let y : X := xSeq (j + 1)
    by_cases hCaseI : y ∈ ⋃ b : ↥A, cSets b
    · exact ⟨⟨cSets, hcOpen, hcSub, hcDisj, hCaseI⟩, fun _ ↦ Subset.rfl⟩
    · have hex_a : ∃ a : ↥A, y ∈ owner a ∩ Metric.ball a.1 rn ∧
          ∀ b : ↥A, b ≠ a → y ∉ closure (cSets b) := by
        by_cases hCaseII : y ∈ ⋃ b : ↥A, closure (cSets b)
        · obtain ⟨a, hya⟩ := mem_iUnion.mp hCaseII
          exact ⟨a, hcSub a hya, fun b hba hyb ↦
            Set.disjoint_left.mp (hcDisj a b hba.symm) hya hyb⟩
        · obtain ⟨a, hya⟩ := horb_ball (j + 1)
          exact ⟨a, hya, fun b _ hyb ↦ hCaseII (mem_iUnion.mpr ⟨b, hyb⟩)⟩
      obtain ⟨a, hy_in, hy_not⟩ := hex_a
      let F : Set X := ⋃ b ∈ ({b : ↥A | b ≠ a} : Set ↥A), closure (cSets b)
      obtain ⟨r, hr, hcl_sub, hdisj_F⟩ := exists_ball_closure_subset_open_disjoint_closed (F := F)
        ((hprev_open (owner a) (howner_mem a).1).1.inter Metric.isOpen_ball) hy_in
        ((Set.toFinite _).isClosed_biUnion fun _ _ ↦ isClosed_closure)
        (fun hy_mem ↦ let ⟨b, hb_ne, hyb⟩ := mem_iUnion₂.mp hy_mem; hy_not b hb_ne hyb)
      let nxtSets : ↥A → Set X := fun b ↦ if b = a then Metric.ball y r ∪ cSets a else cSets b
      refine ⟨⟨nxtSets, fun b ↦ ?_, fun b ↦ ?_, fun b₁ b₂ hne ↦ ?_, ?_⟩, fun b ↦ ?_⟩
      · dsimp only [nxtSets]
        split_ifs <;> [exact Metric.isOpen_ball.union (hcOpen a); exact hcOpen b]
      · dsimp only [nxtSets]; split_ifs with hb
        · subst hb; rw [closure_union]; exact union_subset hcl_sub (hcSub b)
        · exact hcSub b
      · dsimp only [nxtSets]; split_ifs with hb₁ hb₂
        · exact absurd (hb₁.trans hb₂.symm) hne
        · rw [closure_union]
          exact Disjoint.union_left (hdisj_F.mono_right fun _ hz ↦ mem_iUnion₂.mpr ⟨b₂, hb₂, hz⟩)
            (hcDisj a b₂ (Ne.symm hb₂))
        · rw [closure_union]
          exact Disjoint.union_right
            (hdisj_F.mono_right fun _ hz ↦ mem_iUnion₂.mpr ⟨b₁, hb₁, hz⟩).symm (hcDisj b₁ a hb₁)
        · exact hcDisj b₁ b₂ hne
      · refine mem_iUnion.mpr ⟨a, ?_⟩; dsimp only [nxtSets]; split_ifs with ha
        · exact mem_union_left _ (Metric.mem_ball_self hr)
        · exact absurd rfl ha
      · dsimp only [nxtSets]; split_ifs with hb
        · exact hb ▸ subset_union_right
        · exact Subset.rfl
  let seqJ : ∀ j : ℕ, InnerStep ↥A owner Subtype.val rn xSeq j :=
    Nat.rec (Classical.choice hbase) (fun j cur ↦ Classical.choose (hstep j cur))
  have hmonoJ : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → ∀ b : ↥A, (seqJ j₁).1 b ⊆ (seqJ j₂).1 b := by
    intro j₁ j₂ hle b; induction hle with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans (Classical.choose_spec (hstep k (seqJ k)) b)
  let Vlim : ↥A → Set X := fun a ↦ ⋃ j : ℕ, (seqJ j).1 a
  have hVlim_sub : ∀ a : ↥A, Vlim a ⊆ owner a ∩ Metric.ball a.1 rn :=
    fun a ↦ iUnion_subset fun j ↦ subset_closure.trans ((seqJ j).2.2.1 a)
  have hVlim_disj : ∀ {a₁ a₂ : ↥A}, a₁ ≠ a₂ → Disjoint (Vlim a₁) (Vlim a₂) := fun hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      obtain ⟨j₁, hzj₁⟩ := mem_iUnion.mp hz₁; obtain ⟨j₂, hzj₂⟩ := mem_iUnion.mp hz₂
      exact Set.disjoint_left.mp ((seqJ (max j₁ j₂)).2.2.2.1 _ _ hne)
        (subset_closure (hmonoJ (le_max_left j₁ j₂) _ hzj₁))
        (subset_closure (hmonoJ (le_max_right j₁ j₂) _ hzj₂))
  let nextFam : Finset (Set X) := (Finset.univ.image Vlim).filter Set.Nonempty
  have horb_next : MulAction.orbit G x ⊆ ⋃ W ∈ nextFam, W := by
    rw [hxSeq]; rintro _ ⟨j, rfl⟩; obtain ⟨a, hxa⟩ := mem_iUnion.mp (seqJ j).2.2.2.2
    have hxa_lim : xSeq j ∈ Vlim a := mem_iUnion.mpr ⟨j, hxa⟩
    exact mem_iUnion₂.mpr ⟨Vlim a, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem Vlim (Finset.mem_univ a), ⟨xSeq j, hxa_lim⟩⟩, hxa_lim⟩
  have hdense_next : Dense (⋃ W ∈ nextFam, W) := hdense.mono horb_next
  have _ : Nonempty X := ⟨x⟩
  have hne_next : nextFam.Nonempty := nonempty_finset_of_dense_biUnion hdense_next
  refine ⟨⟨nextFam, ⟨hne_next, ?_, ?_, hdense_next, ?_, horb_next⟩⟩, ?_⟩
  · intro W hW; obtain ⟨hW_img, hW_ne⟩ := Finset.mem_filter.mp hW
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hW_img
    exact ⟨isOpen_iUnion fun j ↦ (seqJ j).2.1 a, hW_ne⟩
  · intro W₁ hW₁ W₂ hW₂ hne
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hW₁).1
    obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hW₂).1
    exact hVlim_disj fun heq ↦ hne (congrArg Vlim heq)
  · rw [familyMesh_le_iff]; intro W hW
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hW).1
    exact (Metric.diam_mono ((hVlim_sub a).trans inter_subset_right) Metric.isBounded_ball).trans
      ((Metric.diam_ball hrn.le).trans_eq (by dsimp only [rn]; ring))
  · intro W hW; obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hW).1
    exact ⟨owner a, (howner_mem a).1, (hVlim_sub a).trans inter_subset_left⟩
/-- **Orbit-Avoiding Open-Family Construction**: for any action of a countable group $G$ on a
compact metric space $X$ and $x \in X$ with dense orbit, there exists an `IsZeroDimOpenSeq U`
satisfying $Gx \subseteq \bigcup_{V \in \mathcal{U}_n} V$ for all $n \in \mathbb{N}$. -/
theorem exists_isZeroDimOpenSeq_avoid_orbit {G : Type u} {X : Type v} [Group G] [Countable G]
    [MetricSpace X] [CompactSpace X] [MulAction G X] {x : X}
    (hdense : Dense (MulAction.orbit G x)) :
    ∃ U : ℕ → Finset (Set X),
      IsZeroDimOpenSeq U ∧ ∀ n : ℕ, MulAction.orbit G x ⊆ ⋃ V ∈ U n, V := by
  classical
  by_cases hfin : Finite X
  · have _ : Fintype X := Fintype.ofFinite X
    have _ : DiscreteTopology X := Finite.instDiscreteTopology
    let U : ℕ → Finset (Set X) := fun _ ↦ Finset.univ.image (fun y : X ↦ ({y} : Set X))
    have hne : ∀ n : ℕ, (U n).Nonempty :=
      fun _ ↦ ⟨{x}, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    have huniv : ∀ n : ℕ, (⋃ V ∈ U n, V) = Set.univ := fun _ ↦ eq_univ_of_forall fun y ↦
      mem_iUnion₂.mpr ⟨{y}, Finset.mem_image_of_mem _ (Finset.mem_univ y), rfl⟩
    refine ⟨U, ⟨hne, ?_, ?_, fun n ↦ by rw [huniv n]; exact dense_univ,
      fun _ W hW ↦ ⟨W, hW, Subset.rfl⟩, ?_⟩, fun n ↦ by rw [huniv n]; exact subset_univ _⟩
    · intro _ V hV; obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hV
      exact ⟨isOpen_discrete {y}, singleton_nonempty y⟩
    · intro _ V₁ hV₁ V₂ hV₂ hne_V
      obtain ⟨y₁, -, rfl⟩ := Finset.mem_image.mp hV₁
      obtain ⟨y₂, -, rfl⟩ := Finset.mem_image.mp hV₂
      exact disjoint_singleton.mpr fun hy ↦ hne_V (by rw [hy])
    · have hzero : (fun n ↦ familyMesh (U n) (hne n)) = fun _ ↦ (0 : ℝ) := funext fun n ↦
        le_antisymm ((familyMesh_le_iff (hne n)).mpr fun V hV ↦ by
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hV; simp) (familyMesh_nonneg (hne n))
      rw [hzero]; exact tendsto_const_nhds
  · have _ : Infinite X := not_finite_iff_infinite.mp hfin
    obtain ⟨y₁, y₂, hy₁₂⟩ := exists_pair_ne X; let D : ℝ := Metric.diam (Set.univ : Set X)
    have hD : 0 < D := lt_of_lt_of_le (dist_pos.mpr hy₁₂)
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y₁) (mem_univ y₂))
    obtain ⟨xSeq, hxSeq⟩ := (Set.countable_range (fun g : G ↦ g • x)).exists_eq_range
      ⟨x, MulAction.mem_orbit_self x⟩
    let base : OrbitAvoidStep D x G 0 := ⟨{Set.univ}, ⟨Finset.singleton_nonempty Set.univ,
      fun V hV ↦ by rw [Finset.mem_singleton.mp hV]; exact ⟨isOpen_univ, ⟨x, mem_univ x⟩⟩,
      fun _ hV₁ _ hV₂ hne ↦
        absurd ((Finset.mem_singleton.mp hV₁).trans (Finset.mem_singleton.mp hV₂).symm) hne,
      by simp, (familyMesh_le_iff _).mpr fun V hV ↦ by rw [Finset.mem_singleton.mp hV]; simp [D],
      by simp⟩⟩
    let chain : ∀ n : ℕ, OrbitAvoidStep D x G n :=
      Nat.rec base (fun _ prev ↦ Classical.choose (exists_orbitAvoidNext hD hdense hxSeq prev))
    choose hne hopen hdisj hden hmesh horb using fun n ↦ (chain n).2
    refine ⟨fun n ↦ (chain n).1, ⟨hne, hopen, hdisj, hden, fun n ↦
      Classical.choose_spec (exists_orbitAvoidNext hD hdense hxSeq (chain n)), ?_⟩, horb⟩
    have hpow : Tendsto (fun n : ℕ ↦ D * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 (D * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul D
    rw [mul_zero] at hpow
    exact squeeze_zero (fun n ↦ familyMesh_nonneg (hne n)) hmesh
      (hpow.congr fun _ ↦ by rw [one_div, inv_pow, div_eq_mul_inv])
/-! ### Lifting Distal Points across Singleton Fibers -/
/-- **Singleton-Fiber Distality Lifting**: for any factor map $\pi : Z \to X$ from a compact
uniform $G$-space $Z$ onto a uniform $G$-space $X$, if $\pi^{-1}(\{\pi(z)\}) = \{z\}$ and $\pi(z)$
is a distal point in $X$, then $z$ is a distal point in $Z$. -/
theorem isDistalPoint_of_preimage_singleton {G : Type u} {Z : Type v} {X : Type w}
    [UniformSpace Z] [CompactSpace Z] [UniformSpace X] [SMul G Z] [SMul G X] {π : Z → X}
    (hπ : MulAction.IsFactorMap G π) {z : Z} (huniq : π ⁻¹' {π z} = {z})
    (hdist : IsDistalPoint G (π z)) : IsDistalPoint G z := by
  rw [isDistalPoint_iff_isOrbitDistalPt] at hdist ⊢
  refine MulAction.IsOrbitDistalPt.of_singleton_fiber hπ.continuous hπ.map_smul (fun y hy ↦ ?_)
    hdist
  have hmem : y ∈ π ⁻¹' {π z} := hy; rwa [huniq, mem_singleton_iff] at hmem

end Papers.arxiv_2607_26446
