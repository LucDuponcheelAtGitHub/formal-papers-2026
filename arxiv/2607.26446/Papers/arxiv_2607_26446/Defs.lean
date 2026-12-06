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

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Dynamics.Minimal.Gottschalk
public import PaperLib.Dynamics.Minimal.ProximalDistal
public import PaperLib.Topology.Dimension.InductiveDimension
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UniformSpace.Pi

/-!
# Definitions for Distal Points, IP*-Recurrence, and Bernoulli Right-Shifts

This module defines the topological-dynamical and combinatorial carriers and predicates studied in
Su Gao, Hanfeng Li, and Ruiwen Li, *On the denseness of distal points* (`arXiv:2607.26446v1`),
under standard Lean axioms:

- **Bernoulli right-shift spaces** (`ShiftSpace G A`, `BernoulliShift G`, `constZero`, `constOne`)
  with product topology, product uniformity, metrizability, zero-dimensionality, cylinder sets,
  and the right-shift action `(g • x) h = x (h * g)`.
- **Topological syndeticity, thickness, uniform recurrence, and distality** (`IsTopSyndetic`,
  `IsTopThick`, `IsUniformlyRecurrentPt`, `IsDistalPoint`, `IsAbsolutelyDistalPoint`).
- **IP-systems, IP-sets, IP*-sets, IP*-recurrence, and TIP*-sets** (`FinNonemptyNat`,
  `IsIPSystem`, `IsIPSet`, `IsIPStarSet`, `IsIPStarRecurrentPt`, `IsTIPStarSet`).
- **Difference sets, $\Delta^*$-recurrence, and almost automorphic points** (`IsDeltaSet`,
  `IsDeltaStarSet`, `IsTDeltaStarSet`, `IsDeltaStarRecurrentPt`, `IsAlmostAutomorphicPt`).
- **Maximally and minimally almost periodic groups and action predicates** (`IsMAP`, `IsMinAP`,
  `IsEffectiveAction`, `HasTrivialStabilizer`, `IsPointDistalAction`).
-/

public section

open Filter Topology
open scoped Uniformity

namespace Papers.arxiv_2607_26446

universe u v w

/-! ### Bernoulli Right-Shift Space -/

/-- The shift configuration space $A^G$ of functions from $G$ to an alphabet $A$, equipped with
the right-shift action $(g \cdot x)(h) = x(hg)$. -/
structure ShiftSpace (G : Type u) (A : Type v) where
  /-- Underlying configuration map $G \to A$. -/
  toFun : G → A

/-- Function coercion on `ShiftSpace G A`. -/
instance instFunLikeShiftSpace (G : Type u) (A : Type v) : FunLike (ShiftSpace G A) G A where
  coe := ShiftSpace.toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Simplification of `ShiftSpace.toFun` to function coercion. -/
@[simp, grind =]
theorem ShiftSpace.toFun_eq_coe {G : Type u} {A : Type v} (x : ShiftSpace G A) :
    x.toFun = ⇑x := by rfl

/-- Coercion of a constructed configuration `ShiftSpace.mk f`. -/
@[simp, grind =]
theorem ShiftSpace.coe_mk {G : Type u} {A : Type v} (f : G → A) :
    ⇑(ShiftSpace.mk f) = f := by rfl

/-- Pointwise evaluation of `ShiftSpace.mk f`. -/
@[simp, grind =]
theorem ShiftSpace.mk_apply {G : Type u} {A : Type v} (f : G → A) (g : G) :
    (ShiftSpace.mk f) g = f g := by rfl

/-- Pointwise extensionality for `ShiftSpace G A`. -/
@[ext]
theorem ShiftSpace.ext {G : Type u} {A : Type v} {x y : ShiftSpace G A}
    (h : ∀ g : G, x g = y g) : x = y :=
  DFunLike.ext x y h

/-- Equivalence between `ShiftSpace G A` and the function type `G → A`. -/
def ShiftSpace.toPiEquiv (G : Type u) (A : Type v) : ShiftSpace G A ≃ (G → A) where
  toFun x := ⇑x
  invFun f := ⟨f⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Evaluation of `ShiftSpace.toPiEquiv`. -/
@[simp, grind =]
theorem ShiftSpace.toPiEquiv_apply {G : Type u} {A : Type v} (x : ShiftSpace G A) :
    ShiftSpace.toPiEquiv G A x = ⇑x := by rfl

/-- Evaluation of `(ShiftSpace.toPiEquiv G A).symm`. -/
@[simp, grind =]
theorem ShiftSpace.toPiEquiv_symm_apply {G : Type u} {A : Type v} (f : G → A) :
    (ShiftSpace.toPiEquiv G A).symm f = ⟨f⟩ := by rfl

/-- Product topology on `ShiftSpace G A` induced from `G → A`. -/
instance instTopologicalSpaceShiftSpace {G : Type u} {A : Type v} [TopologicalSpace A] :
    TopologicalSpace (ShiftSpace G A) :=
  TopologicalSpace.induced (fun x : ShiftSpace G A ↦ (x : G → A)) inferInstance

/-- Product uniform structure on `ShiftSpace G A` induced from `G → A`. -/
instance instUniformSpaceShiftSpace {G : Type u} {A : Type v} [UniformSpace A] :
    UniformSpace (ShiftSpace G A) :=
  UniformSpace.comap (fun x : ShiftSpace G A ↦ (x : G → A)) inferInstance

/-- Coercion `ShiftSpace G A → (G → A)` is a topological inducing map. -/
theorem ShiftSpace.isInducing_coe {G : Type u} {A : Type v} [TopologicalSpace A] :
    Topology.IsInducing (fun x : ShiftSpace G A ↦ (x : G → A)) := ⟨rfl⟩

/-- Coercion `ShiftSpace G A → (G → A)` is a uniform inducing map. -/
theorem ShiftSpace.isUniformInducing_coe {G : Type u} {A : Type v} [UniformSpace A] :
    IsUniformInducing (fun x : ShiftSpace G A ↦ (x : G → A)) := ⟨rfl⟩

/-- Homeomorphism between `ShiftSpace G A` and `G → A` with the product topology. -/
def ShiftSpace.toPiHomeomorph (G : Type u) (A : Type v) [TopologicalSpace A] :
    ShiftSpace G A ≃ₜ (G → A) where
  toEquiv := ShiftSpace.toPiEquiv G A
  continuous_toFun := ShiftSpace.isInducing_coe.continuous
  continuous_invFun := ShiftSpace.isInducing_coe.continuous_iff.mpr continuous_id

/-- Coercion of `ShiftSpace.toPiHomeomorph` to a function. -/
@[simp, grind =]
theorem ShiftSpace.toPiHomeomorph_apply {G : Type u} {A : Type v} [TopologicalSpace A]
    (x : ShiftSpace G A) : ShiftSpace.toPiHomeomorph G A x = ⇑x := by rfl

/-- Coercion of `(ShiftSpace.toPiHomeomorph G A).symm` to a function. -/
@[simp, grind =]
theorem ShiftSpace.toPiHomeomorph_symm_apply {G : Type u} {A : Type v} [TopologicalSpace A]
    (f : G → A) : (ShiftSpace.toPiHomeomorph G A).symm f = ⟨f⟩ := by rfl

/-- Uniform equivalence between `ShiftSpace G A` and `G → A` with the product uniformity. -/
def ShiftSpace.toPiUniformEquiv (G : Type u) (A : Type v) [UniformSpace A] :
    ShiftSpace G A ≃ᵤ (G → A) where
  toEquiv := ShiftSpace.toPiEquiv G A
  uniformContinuous_toFun := ShiftSpace.isUniformInducing_coe.uniformContinuous
  uniformContinuous_invFun :=
    ShiftSpace.isUniformInducing_coe.uniformContinuous_iff.mpr uniformContinuous_id

/-- Evaluation of `ShiftSpace.toPiUniformEquiv`. -/
@[simp, grind =]
theorem ShiftSpace.toPiUniformEquiv_apply {G : Type u} {A : Type v} [UniformSpace A]
    (x : ShiftSpace G A) : ShiftSpace.toPiUniformEquiv G A x = ⇑x := by rfl

/-- Evaluation of `(ShiftSpace.toPiUniformEquiv G A).symm`. -/
@[simp, grind =]
theorem ShiftSpace.toPiUniformEquiv_symm_apply {G : Type u} {A : Type v} [UniformSpace A]
    (f : G → A) : (ShiftSpace.toPiUniformEquiv G A).symm f = ⟨f⟩ := by rfl

/-- Continuity of coercion `ShiftSpace G A → (G → A)`. -/
theorem ShiftSpace.continuous_coe {G : Type u} {A : Type v} [TopologicalSpace A] :
    Continuous (fun x : ShiftSpace G A ↦ (x : G → A)) :=
  ShiftSpace.isInducing_coe.continuous

/-- Coordinate evaluation `x ↦ x g` on `ShiftSpace G A` is continuous. -/
theorem ShiftSpace.continuous_eval {G : Type u} {A : Type v} [TopologicalSpace A] (g : G) :
    Continuous (fun x : ShiftSpace G A ↦ x g) :=
  (continuous_apply g).comp ShiftSpace.continuous_coe

/-- A map into `ShiftSpace G A` is continuous if and only if all coordinate projections are
continuous. -/
theorem ShiftSpace.continuous_iff {G : Type u} {A : Type v} [TopologicalSpace A]
    {Y : Type w} [TopologicalSpace Y] {f : Y → ShiftSpace G A} :
    Continuous f ↔ ∀ g : G, Continuous (fun y : Y ↦ f y g) := by
  rw [ShiftSpace.isInducing_coe.continuous_iff, continuous_pi_iff]; rfl

/-- Inhabited instance on `ShiftSpace G A`. -/
instance instInhabitedShiftSpace {G : Type u} {A : Type v} [Inhabited A] :
    Inhabited (ShiftSpace G A) := ⟨⟨fun _ ↦ default⟩⟩

/-- Nonemptiness of `ShiftSpace G A` when `A` is nonempty. -/
instance instNonemptyShiftSpace {G : Type u} {A : Type v} [Nonempty A] :
    Nonempty (ShiftSpace G A) := ⟨⟨fun _ ↦ Classical.arbitrary A⟩⟩

/-- Subsingleton instance on `ShiftSpace G A` when `A` is a subsingleton. -/
instance instSubsingletonShiftSpace {G : Type u} {A : Type v} [Subsingleton A] :
    Subsingleton (ShiftSpace G A) :=
  (ShiftSpace.toPiEquiv G A).injective.subsingleton

/-- Nontriviality of `ShiftSpace G A` when `G` is nonempty and `A` is nontrivial. -/
instance instNontrivialShiftSpace {G : Type u} {A : Type v} [Nonempty G] [Nontrivial A] :
    Nontrivial (ShiftSpace G A) := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  obtain ⟨a₁, a₂, hne⟩ := ‹Nontrivial A›
  exact ⟨⟨fun _ ↦ a₁⟩, ⟨fun _ ↦ a₂⟩, fun h ↦ hne (congr_arg (fun x : ShiftSpace G A ↦ x g₀) h)⟩

/-- Tychonoff compactness of `ShiftSpace G A` when `A` is compact. -/
instance instCompactSpaceShiftSpace {G : Type u} {A : Type v} [TopologicalSpace A]
    [CompactSpace A] : CompactSpace (ShiftSpace G A) :=
  (ShiftSpace.toPiHomeomorph G A).symm.compactSpace

/-- Hausdorff separation of `ShiftSpace G A` when `A` is Hausdorff. -/
instance instT2SpaceShiftSpace {G : Type u} {A : Type v} [TopologicalSpace A] [T2Space A] :
    T2Space (ShiftSpace G A) :=
  (ShiftSpace.toPiHomeomorph G A).isEmbedding.t2Space

/-- Zero-dimensionality of `ShiftSpace G A` when `A` is zero-dimensional. -/
instance instZeroDimensionalSpaceShiftSpace {G : Type u} {A : Type v} [TopologicalSpace A]
    [ZeroDimensionalSpace A] : ZeroDimensionalSpace (ShiftSpace G A) := by
  rw [zeroDimensionalSpace_iff_forall_isOpen]
  intro x U hUo hxU
  have hxU' : (ShiftSpace.toPiHomeomorph G A x) ∈ (ShiftSpace.toPiHomeomorph G A).symm ⁻¹' U := by
    cases x; exact hxU
  obtain ⟨V, hVclopen, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen
    ((ShiftSpace.toPiHomeomorph G A).symm.isOpen_preimage.mpr hUo) hxU'
  refine ⟨(ShiftSpace.toPiHomeomorph G A) ⁻¹' V,
    hVclopen.preimage (ShiftSpace.toPiHomeomorph G A).continuous, hxV, fun y hy ↦ ?_⟩
  have hy' := hVU hy; cases y; exact hy'

/-- Metrizability of `ShiftSpace G A` for countable `G` and metrizable `A`. -/
instance instMetrizableSpaceShiftSpace {G : Type u} {A : Type v} [Countable G]
    [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A] :
    TopologicalSpace.MetrizableSpace (ShiftSpace G A) := by
  have _ : TopologicalSpace.MetrizableSpace (G → A) := by
    let _ : UniformSpace A := TopologicalSpace.pseudoMetrizableSpaceUniformity A
    have _ : (𝓤 A).IsCountablyGenerated :=
      TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated A
    infer_instance
  exact (ShiftSpace.toPiHomeomorph G A).isEmbedding.metrizableSpace

/-- Right-shift scalar multiplication $(g \cdot x)(h) = x(hg)$ on `ShiftSpace G A`. -/
instance instSMulShiftSpace {G : Type u} {A : Type v} [Mul G] : SMul G (ShiftSpace G A) where
  smul g x := ⟨fun h ↦ x (h * g)⟩

/-- Pointwise formula for the right-shift action on `ShiftSpace G A`. -/
@[simp, grind =]
theorem ShiftSpace.smul_apply {G : Type u} {A : Type v} [Mul G]
    (g : G) (x : ShiftSpace G A) (h : G) : (g • x) h = x (h * g) := by rfl

/-- Function coercion formula for the right-shift action on `ShiftSpace G A`. -/
theorem ShiftSpace.coe_smul {G : Type u} {A : Type v} [Mul G] (g : G) (x : ShiftSpace G A) :
    ⇑(g • x) = fun h ↦ x (h * g) := by rfl

/-- Left monoid action of `G` on `ShiftSpace G A` via right-shift. -/
instance instMulActionShiftSpace {G : Type u} {A : Type v} [Monoid G] :
    MulAction G (ShiftSpace G A) where
  one_smul x := by ext h; simp
  mul_smul g₁ g₂ x := by ext h; simp [mul_assoc]

/-- Continuity of each right-shift map $x \mapsto g \cdot x$ on `ShiftSpace G A`. -/
instance instContinuousConstSMulShiftSpace {G : Type u} {A : Type v} [Mul G]
    [TopologicalSpace A] : ContinuousConstSMul G (ShiftSpace G A) where
  continuous_const_smul g :=
    ShiftSpace.continuous_iff.mpr fun h ↦ ShiftSpace.continuous_eval (h * g)

/-- Joint continuity of the right-shift action when `G` has the discrete topology. -/
instance instContinuousSMulShiftSpaceDiscrete {G : Type u} {A : Type v} [Mul G]
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace A] :
    ContinuousSMul G (ShiftSpace G A) where
  continuous_smul := continuous_prod_of_discrete_left.mpr continuous_const_smul

/-- The cylinder subset $\{y \in A^G : \forall g \in F, y(g) = p(g)\}$ determined by a finite set
$F \subseteq G$ and a pattern $p : F \to A$. -/
def ShiftSpace.cylinder {G : Type u} {A : Type v} (F : Finset G) (p : F → A) :
    Set (ShiftSpace G A) :=
  {y : ShiftSpace G A | ∀ g : F, y g.1 = p g}

/-- Definitional unfolding of `ShiftSpace.cylinder`. -/
theorem ShiftSpace.cylinder_def {G : Type u} {A : Type v} (F : Finset G) (p : F → A) :
    ShiftSpace.cylinder F p = {y : ShiftSpace G A | ∀ g : F, y g.1 = p g} := by rfl

/-- Membership characterization for `ShiftSpace.cylinder`. -/
@[simp, grind =]
theorem ShiftSpace.mem_cylinder_iff {G : Type u} {A : Type v} {F : Finset G} {p : F → A}
    {y : ShiftSpace G A} :
    y ∈ ShiftSpace.cylinder F p ↔ ∀ g : F, y g.1 = p g := by rfl

/-- Every cylinder set in `ShiftSpace G A` over a discrete alphabet `A` is clopen. -/
theorem ShiftSpace.isClopen_cylinder {G : Type u} {A : Type v} [TopologicalSpace A]
    [DiscreteTopology A] (F : Finset G) (p : F → A) :
    IsClopen (ShiftSpace.cylinder F p) := by
  have heq : ShiftSpace.cylinder F p =
      ⋂ g : F, (fun y : ShiftSpace G A ↦ y g.1) ⁻¹' ({p g} : Set A) := by ext y; simp
  rw [heq]
  exact isClopen_iInter_of_finite fun g ↦
    (isClopen_discrete ({p g} : Set A)).preimage (ShiftSpace.continuous_eval g.1)

/-- Every cylinder set in `ShiftSpace G A` over a discrete alphabet `A` is open. -/
theorem ShiftSpace.isOpen_cylinder {G : Type u} {A : Type v} [TopologicalSpace A]
    [DiscreteTopology A] (F : Finset G) (p : F → A) :
    IsOpen (ShiftSpace.cylinder F p) :=
  (ShiftSpace.isClopen_cylinder F p).isOpen

/-- Every cylinder set in `ShiftSpace G A` over a nonempty alphabet `A` is nonempty. -/
theorem ShiftSpace.nonempty_cylinder {G : Type u} {A : Type v} [Nonempty A]
    (F : Finset G) (p : F → A) : (ShiftSpace.cylinder F p).Nonempty := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨⟨fun g ↦ if hg : g ∈ F then p ⟨g, hg⟩ else a₀⟩, ?_⟩
  rw [ShiftSpace.mem_cylinder_iff]; rintro ⟨g, hg⟩; simp [hg]

/-- In `ShiftSpace G A`, every open neighborhood of `x` contains a cylinder set around `x`. -/
theorem ShiftSpace.exists_cylinder_subset_of_isOpen {G : Type u} {A : Type v}
    [TopologicalSpace A] {U : Set (ShiftSpace G A)} (hU : IsOpen U)
    {x : ShiftSpace G A} (hx : x ∈ U) :
    ∃ F : Finset G, ShiftSpace.cylinder F (fun g : F ↦ x g.1) ⊆ U := by
  have hx' : (⇑x : G → A) ∈ (ShiftSpace.toPiHomeomorph G A).symm ⁻¹' U := by cases x; exact hx
  have hnhds : ((ShiftSpace.toPiHomeomorph G A).symm ⁻¹' U) ∈ 𝓝 (⇑x) :=
    ((ShiftSpace.toPiHomeomorph G A).symm.isOpen_preimage.mpr hU).mem_nhds hx'
  rw [nhds_pi, Filter.mem_pi] at hnhds
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hnhds
  refine ⟨hIfin.toFinset, fun y hy ↦ ?_⟩
  rw [ShiftSpace.mem_cylinder_iff] at hy
  have hmem : (⇑y : G → A) ∈ Set.pi I t := fun g hg ↦ by
    rw [hy ⟨g, hIfin.mem_toFinset.mpr hg⟩]; exact mem_of_mem_nhds (ht g)
  have hout := hsub hmem; cases y; exact hout

/-- Characterization of dense subsets of `ShiftSpace G A` (for discrete nonempty `A`) via
nonempty intersection with all finite-pattern cylinders. -/
theorem ShiftSpace.dense_iff_forall_cylinder_nonempty {G : Type u} {A : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Nonempty A] {S : Set (ShiftSpace G A)} :
    Dense S ↔ ∀ (F : Finset G) (p : F → A), (S ∩ ShiftSpace.cylinder F p).Nonempty := by
  rw [dense_iff_inter_open]
  refine ⟨fun h F p ↦ ?_, fun h U hUo ⟨x, hxU⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h _ (ShiftSpace.isOpen_cylinder F p) (ShiftSpace.nonempty_cylinder F p)
    exact ⟨x, hx.2, hx.1⟩
  · obtain ⟨F, hFU⟩ := ShiftSpace.exists_cylinder_subset_of_isOpen hUo hxU
    obtain ⟨y, hyS, hyF⟩ := h F (fun g : F ↦ x g.1)
    exact ⟨y, hFU hyF, hyS⟩

/-- The Bernoulli right-shift space $2^G = \mathrm{Bool}^G$. -/
abbrev BernoulliShift (G : Type u) : Type u := ShiftSpace G Bool

/-- The constant-`false` configuration $\overline{0} \in 2^G$. -/
def constZero (G : Type u) : BernoulliShift G := ⟨fun _ ↦ false⟩

/-- Definitional unfolding of `constZero`. -/
theorem constZero_def (G : Type u) : constZero G = ⟨fun _ ↦ false⟩ := by rfl

/-- Coordinate evaluation of `constZero`. -/
@[simp, grind =]
theorem constZero_apply {G : Type u} (g : G) : constZero G g = false := by rfl

/-- The constant-`true` configuration $\overline{1} \in 2^G$. -/
def constOne (G : Type u) : BernoulliShift G := ⟨fun _ ↦ true⟩

/-- Definitional unfolding of `constOne`. -/
theorem constOne_def (G : Type u) : constOne G = ⟨fun _ ↦ true⟩ := by rfl

/-- Coordinate evaluation of `constOne`. -/
@[simp, grind =]
theorem constOne_apply {G : Type u} (g : G) : constOne G g = true := by rfl

/-- For nonempty `G`, the constant configurations $\overline{0}$ and $\overline{1}$ are distinct. -/
theorem constZero_ne_constOne {G : Type u} [Nonempty G] : constZero G ≠ constOne G := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  intro h; have := congr_arg (fun x : BernoulliShift G ↦ x g₀) h; simp at this

/-- Right-shift invariance of `constZero`. -/
@[simp, grind =]
theorem smul_constZero {G : Type u} [Mul G] (g : G) : g • constZero G = constZero G := by
  ext h; simp

/-- Right-shift invariance of `constOne`. -/
@[simp, grind =]
theorem smul_constOne {G : Type u} [Mul G] (g : G) : g • constOne G = constOne G := by
  ext h; simp

/-! ### Topological Syndeticity, Thickness, Uniform Recurrence, and Distality -/

/-- A subset $S \subseteq G$ of a topological magma/semigroup is *(left) syndetic* if there exists
a nonempty compact subset $K \subseteq G$ such that for every $g \in G$, some $k \in K$ satisfies
$kg \in S$. -/
def IsTopSyndetic {G : Type u} [Mul G] [TopologicalSpace G] (S : Set G) : Prop :=
  ∃ K : Set G, K.Nonempty ∧ IsCompact K ∧ ∀ g : G, ∃ k ∈ K, k * g ∈ S

/-- Definitional unfolding of `IsTopSyndetic`. -/
theorem isTopSyndetic_def {G : Type u} [Mul G] [TopologicalSpace G] (S : Set G) :
    IsTopSyndetic S = (∃ K : Set G, K.Nonempty ∧ IsCompact K ∧ ∀ g : G, ∃ k ∈ K, k * g ∈ S) := by
  rfl

/-- Characterization of `IsTopSyndetic`. -/
@[simp, grind =]
theorem isTopSyndetic_iff {G : Type u} [Mul G] [TopologicalSpace G] {S : Set G} :
    IsTopSyndetic S ↔ ∃ K : Set G, K.Nonempty ∧ IsCompact K ∧ ∀ g : G, ∃ k ∈ K, k * g ∈ S := by
  rfl

/-- Every combinatorially left-syndetic subset `Set.IsSyndeticSet S` of a nonempty topological
semigroup `G` is topologically syndetic (`IsTopSyndetic S`). -/
theorem IsTopSyndetic.of_isSyndeticSet {G : Type u} [Semigroup G] [TopologicalSpace G]
    [Nonempty G] {S : Set G} (hS : Set.IsSyndeticSet S) : IsTopSyndetic S := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  obtain ⟨F, hF⟩ := Set.isSyndeticSet_iff.mp hS
  obtain ⟨k₀, hk₀, -⟩ := hF g₀
  exact isTopSyndetic_iff.mpr ⟨(F : Set G), ⟨k₀, hk₀⟩, F.finite_toSet.isCompact, fun g ↦ hF g⟩

/-- Over a nonempty discrete semigroup `G`, topological syndeticity coincides with
`Set.IsSyndeticSet`. -/
theorem isTopSyndetic_iff_isSyndeticSet {G : Type u} [Semigroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Nonempty G] {S : Set G} :
    IsTopSyndetic S ↔ Set.IsSyndeticSet S := by
  refine ⟨fun h ↦ ?_, IsTopSyndetic.of_isSyndeticSet⟩
  obtain ⟨K, -, hKcpt, hK⟩ := isTopSyndetic_iff.mp h
  have hKfin : K.Finite := isCompact_iff_finite.mp hKcpt
  refine Set.isSyndeticSet_iff.mpr ⟨hKfin.toFinset, fun g ↦ ?_⟩
  obtain ⟨k, hkK, hkg⟩ := hK g
  exact ⟨k, hKfin.mem_toFinset.mpr hkK, hkg⟩

/-- A subset $S \subseteq G$ of a topological magma/semigroup is *thick* if for every nonempty
compact subset $K \subseteq G$ there exists $g \in G$ such that $Kg \subseteq S$. -/
def IsTopThick {G : Type u} [Mul G] [TopologicalSpace G] (S : Set G) : Prop :=
  ∀ K : Set G, K.Nonempty → IsCompact K → ∃ g : G, ∀ k ∈ K, k * g ∈ S

/-- Definitional unfolding of `IsTopThick`. -/
theorem isTopThick_def {G : Type u} [Mul G] [TopologicalSpace G] (S : Set G) :
    IsTopThick S = (∀ K : Set G, K.Nonempty → IsCompact K → ∃ g : G, ∀ k ∈ K, k * g ∈ S) := by rfl

/-- Characterization of `IsTopThick`. -/
@[simp, grind =]
theorem isTopThick_iff {G : Type u} [Mul G] [TopologicalSpace G] {S : Set G} :
    IsTopThick S ↔ ∀ K : Set G, K.Nonempty → IsCompact K → ∃ g : G, ∀ k ∈ K, k * g ∈ S := by rfl

/-- Over a nonempty discrete semigroup `G`, topological thickness coincides with
`Set.IsThickSet`. -/
theorem isTopThick_iff_isThickSet {G : Type u} [Semigroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Nonempty G] {S : Set G} :
    IsTopThick S ↔ Set.IsThickSet S := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  rw [isTopThick_iff, Set.isThickSet_iff]
  refine ⟨fun h F ↦ ?_, fun h K _ hKcpt ↦ ?_⟩
  · rcases F.eq_empty_or_nonempty with rfl | hFne
    · exact ⟨g₀, by simp⟩
    · obtain ⟨g, hg⟩ := h (F : Set G) (by simpa using hFne) F.finite_toSet.isCompact
      exact ⟨g, fun k hk ↦ hg k hk⟩
  · have hKfin : K.Finite := isCompact_iff_finite.mp hKcpt
    obtain ⟨g, hg⟩ := h hKfin.toFinset
    exact ⟨g, fun k hk ↦ hg k (hKfin.mem_toFinset.mpr hk)⟩

/-- A point $x \in X$ in a topological dynamical system $(X, G)$ is *uniformly recurrent* if for
every open neighborhood $U$ of $x$, the return-time set $\{g \in G : gx \in U\}$ is syndetic. -/
def IsUniformlyRecurrentPt (G : Type u) {X : Type v} [Mul G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → IsTopSyndetic {g : G | g • x ∈ U}

/-- Definitional unfolding of `IsUniformlyRecurrentPt`. -/
theorem isUniformlyRecurrentPt_def (G : Type u) {X : Type v} [Mul G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] (x : X) :
    IsUniformlyRecurrentPt G x =
      (∀ U : Set X, IsOpen U → x ∈ U → IsTopSyndetic {g : G | g • x ∈ U}) := by rfl

/-- Characterization of `IsUniformlyRecurrentPt`. -/
@[simp, grind =]
theorem isUniformlyRecurrentPt_iff {G : Type u} {X : Type v} [Mul G] [TopologicalSpace G]
    [TopologicalSpace X] [SMul G X] {x : X} :
    IsUniformlyRecurrentPt G x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → IsTopSyndetic {g : G | g • x ∈ U} := by rfl

/-- Every almost periodic point `MulAction.IsAlmostPeriodicPt G x` under a nonempty topological
semigroup `G` is uniformly recurrent (`IsUniformlyRecurrentPt G x`). -/
theorem IsUniformlyRecurrentPt.of_isAlmostPeriodicPt {G : Type u} {X : Type v} [Semigroup G]
    [TopologicalSpace G] [Nonempty G] [TopologicalSpace X] [SMul G X] {x : X}
    (hx : MulAction.IsAlmostPeriodicPt G x) : IsUniformlyRecurrentPt G x := by
  rw [MulAction.isAlmostPeriodicPt_iff_isOpen] at hx
  refine isUniformlyRecurrentPt_iff.mpr fun U hUo hxU ↦ IsTopSyndetic.of_isSyndeticSet ?_
  rw [← MulAction.returnTimes_def]; exact hx U hUo hxU

/-- Over a nonempty discrete semigroup `G`, `IsUniformlyRecurrentPt G x` coincides with
`MulAction.IsAlmostPeriodicPt G x`. -/
theorem isUniformlyRecurrentPt_iff_isAlmostPeriodicPt {G : Type u} {X : Type v} [Semigroup G]
    [TopologicalSpace G] [DiscreteTopology G] [Nonempty G] [TopologicalSpace X] [SMul G X]
    {x : X} :
    IsUniformlyRecurrentPt G x ↔ MulAction.IsAlmostPeriodicPt G x := by
  rw [isUniformlyRecurrentPt_iff, MulAction.isAlmostPeriodicPt_iff_isOpen]
  refine forall₃_congr fun U _ _ ↦ ?_
  rw [isTopSyndetic_iff_isSyndeticSet, MulAction.returnTimes_def]

/-- A point $x \in X$ is *distal* (in its orbit closure) if it is not proximal to any other point
$y \in \overline{Gx}$. -/
def IsDistalPoint (G : Type u) {X : Type v} [UniformSpace X] [SMul G X] (x : X) : Prop :=
  ∀ y ∈ closure (MulAction.orbit G x), MulAction.Proximal G x y → y = x

/-- Definitional unfolding of `IsDistalPoint`. -/
theorem isDistalPoint_def (G : Type u) {X : Type v} [UniformSpace X] [SMul G X] (x : X) :
    IsDistalPoint G x =
      (∀ y ∈ closure (MulAction.orbit G x), MulAction.Proximal G x y → y = x) := by rfl

/-- Characterization of `IsDistalPoint`. -/
@[simp, grind =]
theorem isDistalPoint_iff {G : Type u} {X : Type v} [UniformSpace X] [SMul G X] {x : X} :
    IsDistalPoint G x ↔
      ∀ y ∈ closure (MulAction.orbit G x), MulAction.Proximal G x y → y = x := by rfl

/-- A point $x \in X$ is *absolutely distal* if it is not proximal to any other point $y \in X$. -/
def IsAbsolutelyDistalPoint (G : Type u) {X : Type v} [UniformSpace X] [SMul G X] (x : X) : Prop :=
  MulAction.IsDistalPt G x

/-- Definitional unfolding of `IsAbsolutelyDistalPoint` to `MulAction.IsDistalPt`. -/
theorem isAbsolutelyDistalPoint_def (G : Type u) {X : Type v} [UniformSpace X] [SMul G X] (x : X) :
    IsAbsolutelyDistalPoint G x = MulAction.IsDistalPt G x := by rfl

/-- Equivalence between `IsAbsolutelyDistalPoint` and `MulAction.IsDistalPt`. -/
theorem isAbsolutelyDistalPoint_iff_isDistalPt {G : Type u} {X : Type v} [UniformSpace X]
    [SMul G X] {x : X} :
    IsAbsolutelyDistalPoint G x ↔ MulAction.IsDistalPt G x := by rfl

/-- Characterization of `IsAbsolutelyDistalPoint` by absence of distinct proximal points in $X$. -/
@[simp, grind =]
theorem isAbsolutelyDistalPoint_iff {G : Type u} {X : Type v} [UniformSpace X] [SMul G X]
    {x : X} :
    IsAbsolutelyDistalPoint G x ↔ ∀ y : X, MulAction.Proximal G x y → x = y := by
  rw [isAbsolutelyDistalPoint_iff_isDistalPt, MulAction.isDistalPt_iff]

/-! ### IP-Systems, IP-Sets, IP*-Sets, IP*-Recurrence, and TIP*-Sets -/

/-- The index set $\mathcal{F} = [\mathbb{N}]^{<\omega} \setminus \{\varnothing\}$ of finite
nonempty subsets of $\mathbb{N}$. -/
abbrev FinNonemptyNat : Type := {α : Finset ℕ // α.Nonempty}

/-- Singleton element $\{n\} \in \mathcal{F}$. -/
def finSingleton (n : ℕ) : FinNonemptyNat := ⟨{n}, Finset.singleton_nonempty n⟩

/-- Definitional unfolding of `finSingleton`. -/
theorem finSingleton_def (n : ℕ) : finSingleton n = ⟨{n}, Finset.singleton_nonempty n⟩ := by rfl

/-- Underlying finite set of `finSingleton n`. -/
@[simp, grind =]
theorem coe_finSingleton (n : ℕ) : (finSingleton n).1 = {n} := by rfl

/-- Right-associated product $g \cdot g_1 \cdots g_k$ of a head element $g$ and tail list $gs$ in
a magma/semigroup $G$, requiring no multiplicative identity element. -/
def semigroupConsProd {G : Type u} [Mul G] (g : G) : List G → G
  | [] => g
  | h :: t => g * semigroupConsProd h t

/-- Base case of `semigroupConsProd` on the empty tail. -/
@[simp, grind =]
theorem semigroupConsProd_nil {G : Type u} [Mul G] (g : G) : semigroupConsProd g [] = g := by rfl

/-- Recursive step of `semigroupConsProd` on a nonempty tail. -/
@[simp, grind =]
theorem semigroupConsProd_cons {G : Type u} [Mul G] (g h : G) (t : List G) :
    semigroupConsProd g (h :: t) = g * semigroupConsProd h t := by rfl

/-- Product of a nonempty list in a magma/semigroup $G$, requiring no identity element. -/
def nonemptyListProd {G : Type u} [Mul G] : (l : List G) → l ≠ [] → G
  | [], h => absurd rfl h
  | g :: gs, _ => semigroupConsProd g gs

/-- Evaluation of `nonemptyListProd` on `g :: gs`. -/
@[simp, grind =]
theorem nonemptyListProd_cons {G : Type u} [Mul G] (g : G) (gs : List G) (h : g :: gs ≠ []) :
    nonemptyListProd (g :: gs) h = semigroupConsProd g gs := by rfl

/-- Sorting a finite nonempty subset of $\mathbb{N}$ yields a nonempty list. -/
theorem finNonempty_sort_ne_nil (α : FinNonemptyNat) : α.1.sort (· ≤ ·) ≠ [] :=
  List.ne_nil_of_length_pos (by rw [Finset.length_sort]; exact Finset.card_pos.mpr α.2)

/-- Mapping a sorted finite nonempty subset of $\mathbb{N}$ yields a nonempty list. -/
theorem finNonempty_map_sort_ne_nil {G : Type u} (f : ℕ → G) (α : FinNonemptyNat) :
    (α.1.sort (· ≤ ·)).map f ≠ [] :=
  List.map_eq_nil_iff.not.mpr (finNonempty_sort_ne_nil α)

/-- Ordered product $f(i_1) f(i_2) \cdots f(i_k)$ over $\alpha = \{i_1 < i_2 < \dots < i_k\} \in
\mathcal{F}$ in a semigroup $G$. -/
def finNonemptyProd {G : Type u} [Mul G] (f : ℕ → G) (α : FinNonemptyNat) : G :=
  nonemptyListProd ((α.1.sort (· ≤ ·)).map f) (finNonempty_map_sort_ne_nil f α)

/-- Definitional unfolding of `finNonemptyProd`. -/
theorem finNonemptyProd_def {G : Type u} [Mul G] (f : ℕ → G) (α : FinNonemptyNat) :
    finNonemptyProd f α =
      nonemptyListProd ((α.1.sort (· ≤ ·)).map f) (finNonempty_map_sort_ne_nil f α) := by rfl

/-- Evaluation of `finNonemptyProd` on a singleton `{n}` recovers `f n`. -/
@[simp, grind =]
theorem finNonemptyProd_finSingleton {G : Type u} [Mul G] (f : ℕ → G) (n : ℕ) :
    finNonemptyProd f (finSingleton n) = f n := by simp [finNonemptyProd_def]

/-- When `α.1.sort (· ≤ ·) = i :: is`, `finNonemptyProd f α` equals
`semigroupConsProd (f i) (is.map f)`. -/
theorem finNonemptyProd_eq_of_sort_eq_cons {G : Type u} [Mul G] (f : ℕ → G)
    {α : FinNonemptyNat} {i : ℕ} {is : List ℕ} (hl : α.1.sort (· ≤ ·) = i :: is) :
    finNonemptyProd f α = semigroupConsProd (f i) (is.map f) := by
  rw [finNonemptyProd_def]
  have h1 := finNonempty_map_sort_ne_nil f α
  have h2 : (i :: is).map f ≠ [] := List.cons_ne_nil _ _
  have hmap : (α.1.sort (· ≤ ·)).map f = (i :: is).map f := by rw [hl]
  have heq : nonemptyListProd ((α.1.sort (· ≤ ·)).map f) h1 =
      nonemptyListProd ((i :: is).map f) h2 := by
    revert h1 h2
    rw [hmap]
    intro _ _
    rfl
  rw [heq]
  rfl

/-- An $\mathcal{F}$-sequence $x : \mathcal{F} \to G$ in a semigroup $G$ is an *IP-system* if for
every $\alpha = \{i_1 < i_2 < \dots < i_k\} \in \mathcal{F}$,
$x_\alpha = x_{\{i_1\}} x_{\{i_2\}} \cdots x_{\{i_k\}}$. -/
def IsIPSystem {G : Type u} [Semigroup G] (x : FinNonemptyNat → G) : Prop :=
  ∀ α : FinNonemptyNat, x α = finNonemptyProd (fun n ↦ x (finSingleton n)) α

/-- Definitional unfolding of `IsIPSystem`. -/
theorem isIPSystem_def {G : Type u} [Semigroup G] (x : FinNonemptyNat → G) :
    IsIPSystem x =
      (∀ α : FinNonemptyNat, x α = finNonemptyProd (fun n ↦ x (finSingleton n)) α) := by rfl

/-- Characterization of `IsIPSystem`. -/
@[simp, grind =]
theorem isIPSystem_iff {G : Type u} [Semigroup G] {x : FinNonemptyNat → G} :
    IsIPSystem x ↔
      ∀ α : FinNonemptyNat, x α = finNonemptyProd (fun n ↦ x (finSingleton n)) α := by rfl

/-- For any sequence $f : \mathbb{N} \to G$ in a semigroup $G$, `finNonemptyProd f` is an
IP-system. -/
theorem isIPSystem_finNonemptyProd {G : Type u} [Semigroup G] (f : ℕ → G) :
    IsIPSystem (finNonemptyProd f) := by rw [isIPSystem_iff]; intro α; simp

/-- A subset $A \subseteq G$ of a semigroup $G$ is an *IP-set* if $A$ is the range of an IP-system
on $G$. -/
def IsIPSet {G : Type u} [Semigroup G] (A : Set G) : Prop :=
  ∃ x : FinNonemptyNat → G, IsIPSystem x ∧ A = Set.range x

/-- Definitional unfolding of `IsIPSet`. -/
theorem isIPSet_def {G : Type u} [Semigroup G] (A : Set G) :
    IsIPSet A = (∃ x : FinNonemptyNat → G, IsIPSystem x ∧ A = Set.range x) := by rfl

/-- Characterization of `IsIPSet`. -/
@[simp, grind =]
theorem isIPSet_iff {G : Type u} [Semigroup G] {A : Set G} :
    IsIPSet A ↔ ∃ x : FinNonemptyNat → G, IsIPSystem x ∧ A = Set.range x := by rfl

private theorem fp_of_pairwise_lt {G : Type u} [Semigroup G] :
    ∀ (is : List ℕ) (a : Stream' G) (i : ℕ),
      (i :: is).Pairwise (· < ·) →
      Hindman.FP a (semigroupConsProd (a.get i) (is.map a.get))
  | [], a, i, _ => Hindman.FP.singleton a i
  | j :: js, a, i, hpw => by
    rw [List.pairwise_cons] at hpw
    have hgt : ∀ k ∈ j :: js, i + 1 ≤ k := fun k hk ↦ Nat.succ_le_of_lt (hpw.1 k hk)
    let d : ℕ := j - (i + 1)
    let ds : List ℕ := js.map (fun k ↦ k - (i + 1))
    have hlen : ds.length < (j :: js).length := by simp [ds]
    have hpw_sub : (d :: ds).Pairwise (· < ·) := by
      have hmap : (d :: ds) = (j :: js).map (fun k ↦ k - (i + 1)) := rfl
      rw [hmap, List.pairwise_map]
      refine hpw.2.imp_of_mem fun {u v} hu hv huv ↦ ?_
      have hu' := hgt u hu; have hv' := hgt v hv; omega
    have hih := fp_of_pairwise_lt ds (a.drop (i + 1)) d hpw_sub
    have heq_head : (a.drop (i + 1)).get d = a.get j := by
      rw [Stream'.get_drop]; congr 1; have hj := hgt j (by simp); omega
    have heq_tail : ds.map (a.drop (i + 1)).get = js.map a.get := by
      simp only [ds, List.map_map]
      refine List.map_congr_left fun k hk ↦ ?_
      simp only [Function.comp_apply, Stream'.get_drop]
      congr 1; have hk' := hgt k (by simp [hk]); omega
    rw [heq_head, heq_tail] at hih
    refine Hindman.FP_drop_subset_FP a i ?_
    rw [List.map_cons, semigroupConsProd_cons, ← Stream'.head_drop]
    apply Hindman.FP.cons
    rwa [Stream'.tail_eq_drop, Stream'.drop_drop]
termination_by is => is.length

private theorem nonemptyListProd_congr {G : Type u} [Mul G] {l₁ l₂ : List G}
    (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    nonemptyListProd l₁ h₁ = nonemptyListProd l₂ h₂ := by subst h; rfl

private theorem exists_finNonemptyProd_of_fp {G : Type u} [Semigroup G] {a : Stream' G} {m : G}
    (hm : Hindman.FP a m) : ∃ α : FinNonemptyNat, finNonemptyProd a.get α = m := by
  induction hm with
  | head b => exact ⟨finSingleton 0, finNonemptyProd_finSingleton b.get 0⟩
  | of_tail b y _ ih =>
    obtain ⟨α, rfl⟩ := ih
    let emb : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h ↦ Nat.succ.inj h⟩
    let α' : FinNonemptyNat := ⟨α.1.map emb, α.2.map⟩
    refine ⟨α', ?_⟩
    have hsort : α'.1.sort (· ≤ ·) = (α.1.sort (· ≤ ·)).map emb :=
      (Finset.map_sort emb α.1 (· ≤ ·) (· ≤ ·) fun _ _ _ _ ↦ (Nat.add_le_add_iff_right).symm).symm
    have hmap : (α'.1.sort (· ≤ ·)).map b.get = (α.1.sort (· ≤ ·)).map b.tail.get := by
      rw [hsort, List.map_map]; rfl
    rw [finNonemptyProd_def, finNonemptyProd_def]
    exact nonemptyListProd_congr hmap _ _
  | cons b y _ ih =>
    obtain ⟨α, rfl⟩ := ih
    let emb : ℕ ↪ ℕ := ⟨(· + 1), fun _ _ h ↦ Nat.succ.inj h⟩
    let β : Finset ℕ := α.1.map emb
    let α'' : FinNonemptyNat := ⟨insert 0 β, Finset.insert_nonempty 0 β⟩
    refine ⟨α'', ?_⟩
    have h0 : 0 ∉ β := by simp [β, emb]
    have hsort_β : β.sort (· ≤ ·) = (α.1.sort (· ≤ ·)).map emb :=
      (Finset.map_sort emb α.1 (· ≤ ·) (· ≤ ·) fun _ _ _ _ ↦ (Nat.add_le_add_iff_right).symm).symm
    have hsort : α''.1.sort (· ≤ ·) = 0 :: β.sort (· ≤ ·) :=
      Finset.sort_insert (· ≤ ·) (fun _ _ ↦ Nat.zero_le _) h0
    have hβne : β.sort (· ≤ ·) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [Finset.length_sort]; exact Finset.card_pos.mpr α.2.map)
    cases hβl : β.sort (· ≤ ·) with
    | nil => exact absurd hβl hβne
    | cons k ks =>
      have htail : (α.1.sort (· ≤ ·)).map b.tail.get = (k :: ks).map b.get := by
        have : (β.sort (· ≤ ·)).map b.get = (α.1.sort (· ≤ ·)).map b.tail.get := by
          rw [hsort_β, List.map_map]; rfl
        rw [← this, hβl]
      have hprod_tail :
          finNonemptyProd b.tail.get α = semigroupConsProd (b.get k) (ks.map b.get) := by
        rw [finNonemptyProd_def,
          nonemptyListProd_congr htail _ (List.cons_ne_nil (b.get k) (ks.map b.get))]
        rfl
      have hmap_all : (α''.1.sort (· ≤ ·)).map b.get = (0 :: k :: ks).map b.get := by
        rw [hsort, hβl]
      have hprod_all :
          finNonemptyProd b.get α'' =
            b.get 0 * semigroupConsProd (b.get k) (ks.map b.get) := by
        rw [finNonemptyProd_def,
          nonemptyListProd_congr hmap_all _
            (List.cons_ne_nil (b.get 0) ((k :: ks).map b.get))]
        rfl
      rw [hprod_all, hprod_tail]

/-- For any stream $a : \mathrm{Stream}'\,G$ in a semigroup $G$, the finite-products predicate
`Hindman.FP a` coincides with the range of `finNonemptyProd a.get`. -/
theorem setOf_fp_eq_range_finNonemptyProd {G : Type u} [Semigroup G] (a : Stream' G) :
    {m : G | Hindman.FP a m} = Set.range (finNonemptyProd a.get) := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨exists_finNonemptyProd_of_fp, ?_⟩
  rintro ⟨α, rfl⟩
  have hne : α.1.sort (· ≤ ·) ≠ [] := finNonempty_sort_ne_nil α
  have hpw : (α.1.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort α.1).pairwise
  cases hl : α.1.sort (· ≤ ·) with
  | nil => exact absurd hl hne
  | cons i is =>
    rw [hl] at hpw
    have hmap : (α.1.sort (· ≤ ·)).map a.get = (i :: is).map a.get := by rw [hl]
    have hprod : finNonemptyProd a.get α = semigroupConsProd (a.get i) (is.map a.get) := by
      rw [finNonemptyProd_def,
        nonemptyListProd_congr hmap _ (List.cons_ne_nil (a.get i) (is.map a.get))]
      rfl
    rw [hprod]
    exact fp_of_pairwise_lt is a i hpw

/-- Equivalence between `IsIPSet A` and Hindman finite-product sets `{m : G | Hindman.FP a m}`. -/
theorem isIPSet_iff_exists_stream_fp {G : Type u} [Semigroup G] {A : Set G} :
    IsIPSet A ↔ ∃ a : Stream' G, A = {m : G | Hindman.FP a m} := by
  rw [isIPSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [isIPSystem_iff] at hx
    let a : Stream' G := fun n ↦ x (finSingleton n)
    exact ⟨a, by rw [setOf_fp_eq_range_finNonemptyProd, show x = finNonemptyProd a.get from
      funext hx]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨finNonemptyProd a.get, isIPSystem_finNonemptyProd a.get,
      setOf_fp_eq_range_finNonemptyProd a⟩

/-- A subset $S \subseteq G$ of a semigroup $G$ is an *IP\*-set* if $S \cap A \neq \varnothing$ for
every IP-set $A \subseteq G$. -/
def IsIPStarSet {G : Type u} [Semigroup G] (S : Set G) : Prop :=
  ∀ A : Set G, IsIPSet A → (S ∩ A).Nonempty

/-- Definitional unfolding of `IsIPStarSet`. -/
theorem isIPStarSet_def {G : Type u} [Semigroup G] (S : Set G) :
    IsIPStarSet S = (∀ A : Set G, IsIPSet A → (S ∩ A).Nonempty) := by rfl

/-- Characterization of `IsIPStarSet`. -/
@[simp, grind =]
theorem isIPStarSet_iff {G : Type u} [Semigroup G] {S : Set G} :
    IsIPStarSet S ↔ ∀ A : Set G, IsIPSet A → (S ∩ A).Nonempty := by rfl

/-- A point $x \in X$ in a dynamical system $(X, G)$ is *IP\*-recurrent* if for every open
neighborhood $U$ of $x$, the return-time set $\{g \in G : gx \in U\}$ is an IP*-set. -/
def IsIPStarRecurrentPt (G : Type u) {X : Type v} [Semigroup G] [TopologicalSpace X] [SMul G X]
    (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → IsIPStarSet {g : G | g • x ∈ U}

/-- Definitional unfolding of `IsIPStarRecurrentPt`. -/
theorem isIPStarRecurrentPt_def (G : Type u) {X : Type v} [Semigroup G] [TopologicalSpace X]
    [SMul G X] (x : X) :
    IsIPStarRecurrentPt G x =
      (∀ U : Set X, IsOpen U → x ∈ U → IsIPStarSet {g : G | g • x ∈ U}) := by rfl

/-- Characterization of `IsIPStarRecurrentPt`. -/
@[simp, grind =]
theorem isIPStarRecurrentPt_iff {G : Type u} {X : Type v} [Semigroup G] [TopologicalSpace X]
    [SMul G X] {x : X} :
    IsIPStarRecurrentPt G x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → IsIPStarSet {g : G | g • x ∈ U} := by rfl

/-- Right-translate image characterization `(· * g) '' A = {x : G | x * g⁻¹ ∈ A}` in a group. -/
theorem image_mul_right_eq_setOf {G : Type u} [Group G] (A : Set G) (g : G) :
    (· * g) '' A = {x : G | x * g⁻¹ ∈ A} := by ext x; simp

/-- Left-translate image characterization `(g * ·) '' A = {x : G | g⁻¹ * x ∈ A}` in a group. -/
theorem image_mul_left_eq_setOf {G : Type u} [Group G] (A : Set G) (g : G) :
    (g * ·) '' A = {x : G | g⁻¹ * x ∈ A} := by ext x; simp

/-- A subset $A \subseteq G$ of a group $G$ is a *translational IP\*-set* (*TIP\*-set*) if for
every $g \in G$, either $Ag$ or $G \setminus Ag$ is an IP*-set. -/
def IsTIPStarSet {G : Type u} [Group G] (A : Set G) : Prop :=
  ∀ g : G, IsIPStarSet ((· * g) '' A) ∨ IsIPStarSet (((· * g) '' A)ᶜ)

/-- Definitional unfolding of `IsTIPStarSet`. -/
theorem isTIPStarSet_def {G : Type u} [Group G] (A : Set G) :
    IsTIPStarSet A =
      (∀ g : G, IsIPStarSet ((· * g) '' A) ∨ IsIPStarSet (((· * g) '' A)ᶜ)) := by rfl

/-- Characterization of `IsTIPStarSet`. -/
@[simp, grind =]
theorem isTIPStarSet_iff {G : Type u} [Group G] {A : Set G} :
    IsTIPStarSet A ↔
      ∀ g : G, IsIPStarSet ((· * g) '' A) ∨ IsIPStarSet (((· * g) '' A)ᶜ) := by rfl

/-- Reformulation of `IsTIPStarSet A` via preimage sets `{x : G | x * g⁻¹ ∈ A}`. -/
theorem isTIPStarSet_iff_setOf {G : Type u} [Group G] {A : Set G} :
    IsTIPStarSet A ↔
      ∀ g : G, IsIPStarSet {x : G | x * g⁻¹ ∈ A} ∨ IsIPStarSet ({x : G | x * g⁻¹ ∈ A}ᶜ) := by
  simp_rw [isTIPStarSet_iff, image_mul_right_eq_setOf]

/-! ### Difference Sets, $\Delta^*$-Recurrence, and Almost Automorphic Points -/

/-- A subset $A \subseteq G$ of a group $G$ is a *$\Delta$-set* if there exists a sequence
$(g_n)_{n \in \mathbb{N}}$ in $G$ such that $A = \{g_n^{-1} g_m : n < m\}$. -/
def IsDeltaSet {G : Type u} [Group G] (A : Set G) : Prop :=
  ∃ g : ℕ → G, A = {x : G | ∃ n m : ℕ, n < m ∧ x = (g n)⁻¹ * g m}

/-- Definitional unfolding of `IsDeltaSet`. -/
theorem isDeltaSet_def {G : Type u} [Group G] (A : Set G) :
    IsDeltaSet A = (∃ g : ℕ → G, A = {x : G | ∃ n m : ℕ, n < m ∧ x = (g n)⁻¹ * g m}) := by rfl

/-- Characterization of `IsDeltaSet`. -/
@[simp, grind =]
theorem isDeltaSet_iff {G : Type u} [Group G] {A : Set G} :
    IsDeltaSet A ↔ ∃ g : ℕ → G, A = {x : G | ∃ n m : ℕ, n < m ∧ x = (g n)⁻¹ * g m} := by rfl

/-- A subset $S \subseteq G$ of a group $G$ is a *$\Delta^*$-set* if $S \cap A \neq \varnothing$
for every $\Delta$-set $A \subseteq G$. -/
def IsDeltaStarSet {G : Type u} [Group G] (S : Set G) : Prop :=
  ∀ A : Set G, IsDeltaSet A → (S ∩ A).Nonempty

/-- Definitional unfolding of `IsDeltaStarSet`. -/
theorem isDeltaStarSet_def {G : Type u} [Group G] (S : Set G) :
    IsDeltaStarSet S = (∀ A : Set G, IsDeltaSet A → (S ∩ A).Nonempty) := by rfl

/-- Characterization of `IsDeltaStarSet`. -/
@[simp, grind =]
theorem isDeltaStarSet_iff {G : Type u} [Group G] {S : Set G} :
    IsDeltaStarSet S ↔ ∀ A : Set G, IsDeltaSet A → (S ∩ A).Nonempty := by rfl

/-- A subset $S \subseteq G$ of a group $G$ is a *translational $\Delta^*$-set* (*T$\Delta^*$-set*)
if for every $g \in G$, either $Sg$ or $G \setminus Sg$ is a $\Delta^*$-set. -/
def IsTDeltaStarSet {G : Type u} [Group G] (S : Set G) : Prop :=
  ∀ g : G, IsDeltaStarSet ((· * g) '' S) ∨ IsDeltaStarSet (((· * g) '' S)ᶜ)

/-- Definitional unfolding of `IsTDeltaStarSet`. -/
theorem isTDeltaStarSet_def {G : Type u} [Group G] (S : Set G) :
    IsTDeltaStarSet S =
      (∀ g : G, IsDeltaStarSet ((· * g) '' S) ∨ IsDeltaStarSet (((· * g) '' S)ᶜ)) := by rfl

/-- Characterization of `IsTDeltaStarSet`. -/
@[simp, grind =]
theorem isTDeltaStarSet_iff {G : Type u} [Group G] {S : Set G} :
    IsTDeltaStarSet S ↔
      ∀ g : G, IsDeltaStarSet ((· * g) '' S) ∨ IsDeltaStarSet (((· * g) '' S)ᶜ) := by rfl

/-- Reformulation of `IsTDeltaStarSet S` via preimage sets `{x : G | x * g⁻¹ ∈ S}`. -/
theorem isTDeltaStarSet_iff_setOf {G : Type u} [Group G] {S : Set G} :
    IsTDeltaStarSet S ↔
      ∀ g : G, IsDeltaStarSet {x : G | x * g⁻¹ ∈ S} ∨
        IsDeltaStarSet ({x : G | x * g⁻¹ ∈ S}ᶜ) := by
  simp_rw [isTDeltaStarSet_iff, image_mul_right_eq_setOf]

/-- A point $x \in X$ in a dynamical system $(X, G)$ is *$\Delta^*$-recurrent* if for every open
neighborhood $U$ of $x$, the return-time set $\{g \in G : gx \in U\}$ is a $\Delta^*$-set. -/
def IsDeltaStarRecurrentPt (G : Type u) {X : Type v} [Group G] [TopologicalSpace X] [SMul G X]
    (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → IsDeltaStarSet {g : G | g • x ∈ U}

/-- Definitional unfolding of `IsDeltaStarRecurrentPt`. -/
theorem isDeltaStarRecurrentPt_def (G : Type u) {X : Type v} [Group G] [TopologicalSpace X]
    [SMul G X] (x : X) :
    IsDeltaStarRecurrentPt G x =
      (∀ U : Set X, IsOpen U → x ∈ U → IsDeltaStarSet {g : G | g • x ∈ U}) := by rfl

/-- Characterization of `IsDeltaStarRecurrentPt`. -/
@[simp, grind =]
theorem isDeltaStarRecurrentPt_iff {G : Type u} {X : Type v} [Group G] [TopologicalSpace X]
    [SMul G X] {x : X} :
    IsDeltaStarRecurrentPt G x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → IsDeltaStarSet {g : G | g • x ∈ U} := by rfl

/-- A point $x \in X$ in a dynamical system $(X, G)$ is an *almost automorphic point* if for every
sequence $(g_n)_{n \in \mathbb{N}}$ in $G$ and $y \in X$, $g_n x \to y$ implies
$g_n^{-1} y \to x$. -/
def IsAlmostAutomorphicPt (G : Type u) {X : Type v} [Group G] [TopologicalSpace X] [SMul G X]
    (x : X) : Prop :=
  ∀ (g : ℕ → G) (y : X),
    Tendsto (fun n ↦ g n • x) atTop (𝓝 y) →
    Tendsto (fun n ↦ (g n)⁻¹ • y) atTop (𝓝 x)

/-- Definitional unfolding of `IsAlmostAutomorphicPt`. -/
theorem isAlmostAutomorphicPt_def (G : Type u) {X : Type v} [Group G] [TopologicalSpace X]
    [SMul G X] (x : X) :
    IsAlmostAutomorphicPt G x =
      (∀ (g : ℕ → G) (y : X),
        Tendsto (fun n ↦ g n • x) atTop (𝓝 y) →
        Tendsto (fun n ↦ (g n)⁻¹ • y) atTop (𝓝 x)) := by rfl

/-- Characterization of `IsAlmostAutomorphicPt`. -/
@[simp, grind =]
theorem isAlmostAutomorphicPt_iff {G : Type u} {X : Type v} [Group G] [TopologicalSpace X]
    [SMul G X] {x : X} :
    IsAlmostAutomorphicPt G x ↔
      ∀ (g : ℕ → G) (y : X),
        Tendsto (fun n ↦ g n • x) atTop (𝓝 y) →
        Tendsto (fun n ↦ (g n)⁻¹ • y) atTop (𝓝 x) := by rfl

/-! ### Maximally / Minimally Almost Periodic Groups and Action Predicates -/

/-- A topological group $G$ is *maximally almost periodic* (*MAP*) if continuous homomorphisms from
$G$ into compact Hausdorff topological groups separate the points of $G$. -/
def IsMAP (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g₁ g₂ : G, g₁ ≠ g₂ →
    ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
      (_ : CompactSpace K) (_ : T2Space K) (φ : G →* K),
      Continuous φ ∧ φ g₁ ≠ φ g₂

/-- Definitional unfolding of `IsMAP`. -/
theorem isMAP_def (G : Type u) [Group G] [TopologicalSpace G] :
    IsMAP G =
      (∀ g₁ g₂ : G, g₁ ≠ g₂ →
        ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
          (_ : CompactSpace K) (_ : T2Space K) (φ : G →* K),
          Continuous φ ∧ φ g₁ ≠ φ g₂) := by rfl

/-- Characterization of `IsMAP` by separation of distinct elements. -/
@[simp, grind =]
theorem isMAP_iff {G : Type u} [Group G] [TopologicalSpace G] :
    IsMAP G ↔
      ∀ g₁ g₂ : G, g₁ ≠ g₂ →
        ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
          (_ : CompactSpace K) (_ : T2Space K) (φ : G →* K),
          Continuous φ ∧ φ g₁ ≠ φ g₂ := by rfl

/-- Equivalence of `IsMAP G` with separating every non-identity element $g \neq 1$ from $1$. -/
theorem isMAP_iff_forall_ne_one {G : Type u} [Group G] [TopologicalSpace G] :
    IsMAP G ↔
      ∀ g : G, g ≠ 1 →
        ∃ (K : Type u) (_ : Group K) (_ : TopologicalSpace K) (_ : IsTopologicalGroup K)
          (_ : CompactSpace K) (_ : T2Space K) (φ : G →* K),
          Continuous φ ∧ φ g ≠ 1 := by
  rw [isMAP_iff]
  refine ⟨fun h g hg ↦ ?_, fun h g₁ g₂ hne ↦ ?_⟩
  · obtain ⟨K, iG, iT, iTG, iC, iT2, φ, hφc, hφne⟩ := h g 1 hg
    exact ⟨K, iG, iT, iTG, iC, iT2, φ, hφc, by simpa using hφne⟩
  · obtain ⟨K, iG, iT, iTG, iC, iT2, φ, hφc, hφne⟩ :=
      h (g₁ * g₂⁻¹) (fun heq ↦ hne (mul_inv_eq_one.mp heq))
    refine ⟨K, iG, iT, iTG, iC, iT2, φ, hφc, fun heq ↦ hφne ?_⟩
    rw [map_mul, map_inv, heq, mul_inv_cancel]

/-- A topological group $G$ is *minimally almost periodic* (*MinAP*) if every continuous group
homomorphism from $G$ into a compact Hausdorff topological group is trivial. -/
def IsMinAP (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (φ : G →* K),
    Continuous φ → ∀ g : G, φ g = 1

/-- Definitional unfolding of `IsMinAP`. -/
theorem isMinAP_def (G : Type u) [Group G] [TopologicalSpace G] :
    IsMinAP G =
      (∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
        [CompactSpace K] [T2Space K] (φ : G →* K),
        Continuous φ → ∀ g : G, φ g = 1) := by rfl

/-- Characterization of `IsMinAP`. -/
@[simp, grind =]
theorem isMinAP_iff {G : Type u} [Group G] [TopologicalSpace G] :
    IsMinAP G ↔
      ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
        [CompactSpace K] [T2Space K] (φ : G →* K),
        Continuous φ → ∀ g : G, φ g = 1 := by rfl

/-- An action of a group $G$ on $X$ is *effective* (faithful) if for every $g \in G \setminus \{1\}$
there exists $x \in X$ with $gx \neq x$. -/
def IsEffectiveAction (G : Type u) (X : Type v) [Group G] [SMul G X] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ x : X, g • x ≠ x

/-- Definitional unfolding of `IsEffectiveAction`. -/
theorem isEffectiveAction_def (G : Type u) (X : Type v) [Group G] [SMul G X] :
    IsEffectiveAction G X = (∀ g : G, g ≠ 1 → ∃ x : X, g • x ≠ x) := by rfl

/-- Characterization of `IsEffectiveAction`. -/
@[simp, grind =]
theorem isEffectiveAction_iff {G : Type u} {X : Type v} [Group G] [SMul G X] :
    IsEffectiveAction G X ↔ ∀ g : G, g ≠ 1 → ∃ x : X, g • x ≠ x := by rfl

/-- A point $x \in X$ has *trivial stabilizer* under $G$ if $gx \neq x$ for every
$g \in G \setminus \{1\}$. -/
def HasTrivialStabilizer (G : Type u) {X : Type v} [Group G] [SMul G X] (x : X) : Prop :=
  ∀ g : G, g ≠ 1 → g • x ≠ x

/-- Definitional unfolding of `HasTrivialStabilizer`. -/
theorem hasTrivialStabilizer_def (G : Type u) {X : Type v} [Group G] [SMul G X] (x : X) :
    HasTrivialStabilizer G x = (∀ g : G, g ≠ 1 → g • x ≠ x) := by rfl

/-- Characterization of `HasTrivialStabilizer`. -/
@[simp, grind =]
theorem hasTrivialStabilizer_iff {G : Type u} {X : Type v} [Group G] [SMul G X] {x : X} :
    HasTrivialStabilizer G x ↔ ∀ g : G, g ≠ 1 → g • x ≠ x := by rfl

/-- An action of $G$ on $X$ is *point-distal* if there exists a distal point $x \in X$ with dense
orbit in $X$. -/
def IsPointDistalAction (G : Type u) (X : Type v) [UniformSpace X] [SMul G X] : Prop :=
  ∃ x : X, Dense (MulAction.orbit G x) ∧ IsDistalPoint G x

/-- Definitional unfolding of `IsPointDistalAction`. -/
theorem isPointDistalAction_def (G : Type u) (X : Type v) [UniformSpace X] [SMul G X] :
    IsPointDistalAction G X = (∃ x : X, Dense (MulAction.orbit G x) ∧ IsDistalPoint G x) := by rfl

/-- Characterization of `IsPointDistalAction`. -/
@[simp, grind =]
theorem isPointDistalAction_iff {G : Type u} {X : Type v} [UniformSpace X] [SMul G X] :
    IsPointDistalAction G X ↔ ∃ x : X, Dense (MulAction.orbit G x) ∧ IsDistalPoint G x := by rfl

end Papers.arxiv_2607_26446
