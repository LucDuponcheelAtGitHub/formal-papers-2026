module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othman Q. Malhas, Bacim Alali, "Quantum
   uncertainty in a macroscopic domain", arXiv:2608.09262 (v1),
   https://arxiv.org/abs/2608.09262v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09262.Prerequisites.Logic.Propositional.Lindenbaum
public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra

/-!
# Core of a Theory, Induced Theory, and Core Representation

This module formalizes the general core construction for classical propositional theories, the
induced theory `𝒯_g` associated to a map `g : U → V` into a partial Boolean algebra `V`, cluster
semantics and completeness, the canonical partial Boolean algebra structure on the core of `𝒯_g`,
and the order comparison between Lindenbaum operations and core operations from
`arXiv:2608.09262v1`, using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **General core of a theory**: `Core hT`, `Core.mk hT`, inherited subtype order, and reduction
   of core order and equality to material implication and biconditional membership in `T`.
2. **Induced theory and clusters**: `CompatInitial`, `InducedAxiom` (`g1`–`g4`), `inducedAxioms`,
   `inducedTheory`, `IsCluster`, and `clusterStar`.
3. **Models and core representation**: cluster extension to models
   (`IsCluster.isModel_clusterStar`), consistency of `inducedTheory` under surjectivity
   (`isTheory_inducedTheory`), characterization of models as fixed-point clusters
   (`isModel_inducedTheory_iff`), implication and orthogonality reflection
   (`imp_mem_inducedTheory_iff`, `imp_neg_mem_inducedTheory_iff`), the canonical bijection
   `coreToBase`, transported structure `corePBA`, isomorphism `coreIso`, and uniqueness
   `corePBA_unique`.
4. **Lindenbaum vs. core comparison**: `[p] ∨ [q] ≤ [p] ⊔ [q]`, `[p] ⊓ [q] ≤ [p] ∧ [q]`, and the
   orthocomplement-negation characterization (`core_compl_le_lindenbaum_neg`,
   `le_core_compl_of_le_lindenbaum_neg`).
-/

public section

namespace Papers.arxiv_2608_09262

open PropositionalLogic PartialBooleanAlgebra

universe u v

/-! ### 1. General Core of a Theory -/

section CoreOfTheory

variable {U : Type u} {T : Set (PropFormula U)}

/-- The **core** `ℂ(T)` of a consistent propositional theory `T`, consisting of all
equivalence classes of initial formulas (propositional variables) in `Lindenbaum hT`. -/
@[expose, reducible] def Core (hT : IsTheory T) : Type u :=
  {x : Lindenbaum hT // ∃ p : U, x = Lindenbaum.mk hT (.var p)}

/-- Definitional expansion of `Core hT`. -/
theorem core_def (hT : IsTheory T) :
    Core hT = {x : Lindenbaum hT // ∃ p : U, x = Lindenbaum.mk hT (.var p)} := by
  rfl

/-- Canonical embedding of an initial formula `p : U` as its core class `[p] : Core hT`. -/
@[expose] def Core.mk (hT : IsTheory T) (p : U) : Core hT :=
  ⟨Lindenbaum.mk hT (.var p), p, rfl⟩

/-- Coercing `Core.mk hT p` to `Lindenbaum hT` recovers `Lindenbaum.mk hT (.var p)`. -/
@[simp, grind =]
theorem Core.coe_mk (hT : IsTheory T) (p : U) :
    ((Core.mk hT p : Core hT) : Lindenbaum hT) = Lindenbaum.mk hT (.var p) := by
  rfl

/-- Every element of `Core hT` is of the form `Core.mk hT p` for some initial formula `p : U`. -/
theorem Core.exists_mk {hT : IsTheory T} (x : Core hT) : ∃ p : U, x = Core.mk hT p :=
  let ⟨p, hp⟩ := x.2
  ⟨p, Subtype.ext hp⟩

/-- Induction principle on `Core hT` reducing to initial-formula representatives `Core.mk hT p`. -/
@[elab_as_elim]
protected theorem Core.ind {hT : IsTheory T} {motive : Core hT → Prop}
    (h : ∀ p : U, motive (Core.mk hT p)) (x : Core hT) : motive x :=
  let ⟨p, hp⟩ := Core.exists_mk x
  hp ▸ h p

/-- Two-argument induction principle on `Core hT`. -/
@[elab_as_elim]
protected theorem Core.ind₂ {hT : IsTheory T} {motive : Core hT → Core hT → Prop}
    (h : ∀ p q : U, motive (Core.mk hT p) (Core.mk hT q)) (x y : Core hT) : motive x y := by
  induction x using Core.ind with | h p =>
  induction y using Core.ind with | h q =>
  exact h p q

/-- Extensionality for `Core hT`: elements equal in `Lindenbaum hT` are equal in `Core hT`. -/
@[ext]
theorem Core.ext {hT : IsTheory T} {x y : Core hT}
    (h : (x : Lindenbaum hT) = (y : Lindenbaum hT)) : x = y :=
  Subtype.ext h

/-- The subtype order on `Core hT` agrees with the ambient order in `Lindenbaum hT`. -/
theorem core_le_iff_coe {hT : IsTheory T} {x y : Core hT} :
    x ≤ y ↔ (x : Lindenbaum hT) ≤ (y : Lindenbaum hT) :=
  Subtype.coe_le_coe.symm

/-- Order on initial-formula classes `[p] ≤ [q]` in `Core hT` holds iff `p → q ∈ T`. -/
theorem core_mk_le_iff {hT : IsTheory T} {p q : U} :
    Core.mk hT p ≤ Core.mk hT q ↔ imp (.var p) (.var q) ∈ T := by
  rw [core_le_iff_coe, Core.coe_mk, Core.coe_mk, Lindenbaum.mk_le_mk_iff]

/-- Equality of initial-formula classes `[p] = [q]` in `Core hT` holds iff `p ↔ q ∈ T`. -/
theorem core_mk_eq_iff {hT : IsTheory T} {p q : U} :
    Core.mk hT p = Core.mk hT q ↔ iff (.var p) (.var q) ∈ T := by
  rw [← Subtype.coe_inj, Core.coe_mk, Core.coe_mk, Lindenbaum.mk_eq_mk_iff]

/-- The class `Core.mk hT p` coerces to `⊤ : Lindenbaum hT` iff `.var p ∈ T`. -/
theorem core_mk_coe_eq_top_iff {hT : IsTheory T} {p : U} :
    ((Core.mk hT p : Core hT) : Lindenbaum hT) = ⊤ ↔ .var p ∈ T := by
  rw [Core.coe_mk, Lindenbaum.mk_eq_top_iff]

/-- The class `Core.mk hT p` coerces to `⊥ : Lindenbaum hT` iff `.neg (.var p) ∈ T`. -/
theorem core_mk_coe_eq_bot_iff {hT : IsTheory T} {p : U} :
    ((Core.mk hT p : Core hT) : Lindenbaum hT) = ⊥ ↔ .neg (.var p) ∈ T := by
  rw [Core.coe_mk, Lindenbaum.mk_eq_bot_iff]

end CoreOfTheory

/-! ### 2. Induced Theory `𝒯_g`, Compatibility, and Clusters -/

section InducedTheoryDefs

variable {U : Type u} {V : Type v} [PartialBooleanAlgebra V]

/-- Compatibility of initial formulas `p, q : U` relative to `g : U → V`: `g p` and `g q` belong
to a common Boolean component of `V`. -/
@[expose] def CompatInitial (g : U → V) (p q : U) : Prop :=
  Compatible (g p) (g q)

/-- Definitional expansion of `CompatInitial`. -/
theorem compatInitial_def (g : U → V) (p q : U) :
    CompatInitial g p q = Compatible (g p) (g q) := by
  rfl

/-- Characterization of `CompatInitial` via compatibility in `V`. -/
@[simp, grind =]
theorem compatInitial_iff (g : U → V) (p q : U) :
    CompatInitial g p q ↔ Compatible (g p) (g q) :=
  Iff.rfl

/-- Reflexivity of `CompatInitial`. -/
theorem compatInitial_refl (g : U → V) (p : U) : CompatInitial g p p :=
  Compatible.refl (g p)

/-- Symmetry of `CompatInitial`. -/
theorem CompatInitial.symm {g : U → V} {p q : U} (h : CompatInitial g p q) :
    CompatInitial g q p :=
  Compatible.symm h

/-- Symmetry equivalence for `CompatInitial`. -/
theorem compatInitial_comm (g : U → V) (p q : U) :
    CompatInitial g p q ↔ CompatInitial g q p :=
  compatible_comm (g p) (g q)

/-- Any initial formula mapped to `⊥` is compatible with every initial formula. -/
theorem compatInitial_bot {g : U → V} {p q : U} (hp : g p = ⊥) : CompatInitial g p q := by
  rw [compatInitial_iff, hp]; exact compatible_bot_left (g q)

/-- Any initial formula is compatible with any initial formula mapped to `⊥`. -/
theorem compatInitial_bot_right {g : U → V} {p q : U} (hq : g q = ⊥) : CompatInitial g p q :=
  (compatInitial_bot hq).symm

/-- Any initial formula mapped to `⊤` is compatible with every initial formula. -/
theorem compatInitial_top {g : U → V} {p q : U} (hp : g p = ⊤) : CompatInitial g p q := by
  rw [compatInitial_iff, hp]; exact compatible_top_left (g q)

/-- Any initial formula is compatible with any initial formula mapped to `⊤`. -/
theorem compatInitial_top_right {g : U → V} {p q : U} (hq : g q = ⊤) : CompatInitial g p q :=
  (compatInitial_top hq).symm

/-- Mutually orthogonal initial formulas are compatible. -/
theorem compatInitial_of_orthogonal {g : U → V} {p q : U} (h : Orthogonal (g p) (g q)) :
    CompatInitial g p q :=
  h.compatible

/-- The four axiom schemata `(g1)`–`(g4)` induced by a map `g : U → V` into a partial Boolean
algebra `V`. -/
inductive InducedAxiom (g : U → V) : PropFormula U → Prop
  /-- Axiom `(g1)`: `var p` whenever `g p = ⊤`. -/
  | g1 {p : U} : g p = ⊤ → InducedAxiom g (.var p)
  /-- Axiom `(g2)`: `neg (var p)` whenever `g p = ⊥`. -/
  | g2 {p : U} : g p = ⊥ → InducedAxiom g (.neg (.var p))
  /-- Axiom `(g3)`: `imp (var p) (var q)` whenever `g p ≤ g q`. -/
  | g3 {p q : U} : g p ≤ g q → InducedAxiom g (imp (.var p) (.var q))
  /-- Axiom `(g4)`: `imp (var p) (neg (var q))` whenever `Orthogonal (g p) (g q)`. -/
  | g4 {p q : U} : Orthogonal (g p) (g q) → InducedAxiom g (imp (.var p) (.neg (.var q)))

/-- The axiom set `{φ | InducedAxiom g φ}` induced by `g : U → V`. -/
def inducedAxioms (g : U → V) : Set (PropFormula U) :=
  {φ | InducedAxiom g φ}

/-- Definitional expansion of `inducedAxioms`. -/
theorem inducedAxioms_def (g : U → V) :
    inducedAxioms g = {φ | InducedAxiom g φ} := by
  rfl

/-- Membership in `inducedAxioms g` is equivalent to `InducedAxiom g`. -/
@[simp, grind =]
theorem mem_inducedAxioms_iff {g : U → V} {φ : PropFormula U} :
    φ ∈ inducedAxioms g ↔ InducedAxiom g φ :=
  Iff.rfl

/-- The propositional theory `𝒯_g` generated by the induced axioms of `g : U → V`. -/
def inducedTheory (g : U → V) : Set (PropFormula U) :=
  theoryClosure (inducedAxioms g)

/-- Definitional expansion of `inducedTheory`. -/
theorem inducedTheory_def (g : U → V) :
    inducedTheory g = theoryClosure (inducedAxioms g) := by
  rfl

/-- Membership in `inducedTheory g` is semantic consequence from `inducedAxioms g`. -/
@[simp, grind =]
theorem mem_inducedTheory_iff {g : U → V} {φ : PropFormula U} :
    φ ∈ inducedTheory g ↔ SemConseq (inducedAxioms g) φ := by
  rw [inducedTheory_def, mem_theoryClosure_iff]

/-- Every induced axiom belongs to `inducedTheory g`. -/
theorem subset_inducedTheory (g : U → V) : inducedAxioms g ⊆ inducedTheory g :=
  subset_theoryClosure (inducedAxioms g)

/-- A valuation `M : Set U` models `inducedTheory g` iff it models `inducedAxioms g`. -/
theorem isModel_inducedTheory_iff_inducedAxioms {g : U → V} {M : Set U} :
    IsModel M (inducedTheory g) ↔ IsModel M (inducedAxioms g) := by
  rw [inducedTheory_def, isModel_theoryClosure_iff]

/-- A **cluster** for `g : U → V` is a nonempty subset `C ⊆ U` containing no mutually orthogonal
pair `p, q ∈ C` (allowing `p = q`, which excludes `g p = ⊥`). -/
def IsCluster (g : U → V) (C : Set U) : Prop :=
  C.Nonempty ∧ ∀ p ∈ C, ∀ q ∈ C, ¬ Orthogonal (g p) (g q)

/-- Definitional expansion of `IsCluster`. -/
theorem isCluster_def (g : U → V) (C : Set U) :
    IsCluster g C = (C.Nonempty ∧ ∀ p ∈ C, ∀ q ∈ C, ¬ Orthogonal (g p) (g q)) := by
  rfl

/-- Characterization of `IsCluster`. -/
@[simp, grind =]
theorem isCluster_iff {g : U → V} {C : Set U} :
    IsCluster g C ↔ C.Nonempty ∧ ∀ p ∈ C, ∀ q ∈ C, ¬ Orthogonal (g p) (g q) :=
  Iff.rfl

/-- A cluster is nonempty. -/
theorem IsCluster.nonempty {g : U → V} {C : Set U} (hC : IsCluster g C) : C.Nonempty :=
  hC.1

/-- No two elements of a cluster map to orthogonal elements of `V`. -/
theorem IsCluster.not_orthogonal {g : U → V} {C : Set U} (hC : IsCluster g C) {p q : U}
    (hp : p ∈ C) (hq : q ∈ C) : ¬ Orthogonal (g p) (g q) :=
  hC.2 p hp q hq

/-- Upward closure `C* = {q | ∃ r ∈ C, g r ≤ g q}` of a subset `C ⊆ U`. -/
def clusterStar (g : U → V) (C : Set U) : Set U :=
  {q : U | ∃ r ∈ C, g r ≤ g q}

/-- Definitional expansion of `clusterStar`. -/
theorem clusterStar_def (g : U → V) (C : Set U) :
    clusterStar g C = {q : U | ∃ r ∈ C, g r ≤ g q} := by
  rfl

/-- Membership characterization of `clusterStar g C`. -/
@[simp, grind =]
theorem mem_clusterStar_iff {g : U → V} {C : Set U} {q : U} :
    q ∈ clusterStar g C ↔ ∃ r ∈ C, g r ≤ g q :=
  Iff.rfl

/-- Every set `C ⊆ U` is contained in `clusterStar g C`. -/
theorem subset_clusterStar (g : U → V) (C : Set U) : C ⊆ clusterStar g C :=
  fun p hp ↦ mem_clusterStar_iff.mpr ⟨p, hp, le_rfl⟩

end InducedTheoryDefs

/-! ### 3. Models of `𝒯_g` and Clusters -/

section ModelsAndClusters

variable {U : Type u} {V : Type v} [PartialBooleanAlgebra V] {g : U → V}

/-- If `M` contains two elements mapped to orthogonal vertices, then `M` is not a model of
`inducedAxioms g`. -/
theorem not_isModel_inducedAxioms_of_mem_orthogonal {M : Set U} {p q : U}
    (hp : p ∈ M) (hq : q ∈ M) (horth : Orthogonal (g p) (g q)) :
    ¬ IsModel M (inducedAxioms g) := by
  intro hM
  have hax : imp (.var p) (.neg (.var q)) ∈ inducedAxioms g := InducedAxiom.g4 horth
  have hev := hM.eval_eq_true hax
  simp [hp, hq] at hev

/-- If `M` contains two elements mapped to orthogonal vertices, then `M` is not a model of
`inducedTheory g`. -/
theorem not_isModel_of_mem_orthogonal {M : Set U} {p q : U}
    (hp : p ∈ M) (hq : q ∈ M) (horth : Orthogonal (g p) (g q)) :
    ¬ IsModel M (inducedTheory g) :=
  fun hM ↦ not_isModel_inducedAxioms_of_mem_orthogonal hp hq horth
    (isModel_inducedTheory_iff_inducedAxioms.mp hM)

/-- No element mapped to `⊥` can belong to a cluster. -/
theorem notMem_of_isCluster_eq_bot {C : Set U} (hC : IsCluster g C) {p : U} (hp : g p = ⊥) :
    p ∉ C := by
  intro hpC
  exact hC.not_orthogonal hpC hpC (by rw [hp]; exact orthogonal_bot_left ⊥)

/-- The upward closure `clusterStar g C` of a cluster `C` is again a cluster. -/
theorem IsCluster.clusterStar {C : Set U} (hC : IsCluster g C) :
    IsCluster g (arxiv_2608_09262.clusterStar g C) := by
  refine ⟨?_, fun p₀ hp₀ q₀ hq₀ horth ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hC.nonempty
    exact ⟨r, subset_clusterStar g C hr⟩
  · obtain ⟨r₁, hr₁, hr₁p⟩ := mem_clusterStar_iff.mp hp₀
    obtain ⟨r₂, hr₂, hr₂q⟩ := mem_clusterStar_iff.mp hq₀
    exact hC.not_orthogonal hr₁ hr₂ ((horth.of_le_left hr₁p).of_le_right hr₂q)

/-- If `C` is a cluster, then `clusterStar g C` models `inducedAxioms g`. -/
theorem IsCluster.isModel_inducedAxioms_clusterStar {C : Set U} (hC : IsCluster g C) :
    IsModel (arxiv_2608_09262.clusterStar g C) (inducedAxioms g) := by
  rw [isModel_iff]
  intro φ hφ
  rcases mem_inducedAxioms_iff.mp hφ with
    @⟨p, htop⟩ | @⟨p, hbot⟩ | @⟨p, q, hle⟩ | @⟨p, q, horth⟩
  · obtain ⟨r, hr⟩ := hC.nonempty
    have hp : p ∈ arxiv_2608_09262.clusterStar g C :=
      mem_clusterStar_iff.mpr ⟨r, hr, htop ▸ le_top⟩
    simp [hp]
  · have hp : p ∉ arxiv_2608_09262.clusterStar g C := by
      rintro hp'
      obtain ⟨r, hr, hrp⟩ := mem_clusterStar_iff.mp hp'
      exact notMem_of_isCluster_eq_bot hC (le_bot_iff.mp (hbot ▸ hrp)) hr
    simp [hp]
  · simp only [eval_imp, eval_var, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hp : p ∈ arxiv_2608_09262.clusterStar g C
    · right
      obtain ⟨r, hr, hrp⟩ := mem_clusterStar_iff.mp hp
      exact (charVal_eq_true_iff _ _).mpr (mem_clusterStar_iff.mpr ⟨r, hr, hrp.trans hle⟩)
    · left
      exact (charVal_eq_false_iff _ _).mpr hp
  · simp only [eval_imp, eval_var, eval_neg, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hp : p ∈ arxiv_2608_09262.clusterStar g C
    · right
      refine (charVal_eq_false_iff _ _).mpr fun hq ↦ ?_
      exact hC.clusterStar.not_orthogonal hp hq horth
    · left
      exact (charVal_eq_false_iff _ _).mpr hp

/-- If `C` is a cluster, then `clusterStar g C` is a model of `inducedTheory g`. -/
theorem IsCluster.isModel_clusterStar {C : Set U} (hC : IsCluster g C) :
    IsModel (arxiv_2608_09262.clusterStar g C) (inducedTheory g) :=
  isModel_inducedTheory_iff_inducedAxioms.mpr hC.isModel_inducedAxioms_clusterStar

/-- Any element `p : U` with `g p ≠ ⊥` forms a singleton cluster `{p}`. -/
theorem isCluster_singleton_of_ne_bot {p : U} (hp : g p ≠ ⊥) : IsCluster g {p} := by
  refine ⟨⟨p, Set.mem_singleton p⟩, fun x hx y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst hx; subst hy
  rwa [orthogonal_self_iff]

/-- Any pair `{p, q}` with `¬ Orthogonal (g p) (g q)` forms a cluster. -/
theorem isCluster_pair_of_not_orthogonal {p q : U} (h : ¬ Orthogonal (g p) (g q)) :
    IsCluster g {p, q} := by
  refine ⟨⟨p, Set.mem_insert p _⟩, fun x hx y hy horth ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact h ((orthogonal_self_iff.mp horth) ▸ orthogonal_bot_left (g q))
  · exact h horth
  · exact h horth.symm
  · exact h ((orthogonal_self_iff.mp horth) ▸ orthogonal_bot_right (g p))

/-- When `g : U → V` is surjective, at least one cluster exists (namely `{p}` for `g p = ⊤`). -/
theorem exists_isCluster (hg : Function.Surjective g) : ∃ C : Set U, IsCluster g C := by
  obtain ⟨p, hp⟩ := hg ⊤
  exact ⟨{p}, isCluster_singleton_of_ne_bot (hp ▸ (PartialBooleanAlgebra.bot_ne_top V).symm)⟩

/-- When `g : U → V` is surjective, `inducedAxioms g` is consistent. -/
theorem consistent_inducedAxioms (hg : Function.Surjective g) : Consistent (inducedAxioms g) := by
  obtain ⟨C, hC⟩ := exists_isCluster hg
  exact consistent_iff.mpr ⟨clusterStar g C, hC.isModel_inducedAxioms_clusterStar⟩

/-- When `g : U → V` is surjective, `inducedTheory g` is consistent. -/
theorem consistent_inducedTheory (hg : Function.Surjective g) : Consistent (inducedTheory g) := by
  obtain ⟨C, hC⟩ := exists_isCluster hg
  exact consistent_iff.mpr ⟨clusterStar g C, hC.isModel_clusterStar⟩

/-- When `g : U → V` is surjective, `inducedTheory g` is a classical propositional theory. -/
theorem isTheory_inducedTheory (hg : Function.Surjective g) : IsTheory (inducedTheory g) :=
  isTheory_theoryClosure (consistent_inducedAxioms hg)

/-- Every nonempty model of `inducedTheory g` is a cluster. -/
theorem isCluster_of_isModel_of_nonempty {M : Set U} (hne : M.Nonempty)
    (hM : IsModel M (inducedTheory g)) : IsCluster g M :=
  ⟨hne, fun _ hp _ hq horth ↦ not_isModel_of_mem_orthogonal hp hq horth hM⟩

/-- When `g : U → V` is surjective, every model of `inducedTheory g` is nonempty and hence a
cluster. -/
theorem isCluster_of_isModel (hg : Function.Surjective g) {M : Set U}
    (hM : IsModel M (inducedTheory g)) : IsCluster g M := by
  obtain ⟨p, hp⟩ := hg ⊤
  have hmem : p ∈ M := by
    have hev := hM.eval_eq_true (subset_inducedTheory g (InducedAxiom.g1 hp))
    simpa using hev
  exact isCluster_of_isModel_of_nonempty ⟨p, hmem⟩ hM

/-- Every model `M` of `inducedTheory g` is closed under `clusterStar g`. -/
theorem clusterStar_of_isModel {M : Set U} (hM : IsModel M (inducedTheory g)) :
    clusterStar g M = M := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_) (subset_clusterStar g M)
  obtain ⟨p, hp, hpq⟩ := mem_clusterStar_iff.mp hq
  have hev := hM.eval_eq_true (subset_inducedTheory g (InducedAxiom.g3 hpq))
  simpa [hp] using hev

/-- Characterization of models of `inducedTheory g` when `g` is surjective: `M` models
`inducedTheory g` if and only if `M` is a cluster satisfying `clusterStar g M = M`. -/
theorem isModel_inducedTheory_iff (hg : Function.Surjective g) {M : Set U} :
    IsModel M (inducedTheory g) ↔ IsCluster g M ∧ clusterStar g M = M :=
  ⟨fun hM ↦ ⟨isCluster_of_isModel hg hM, clusterStar_of_isModel hM⟩,
   fun ⟨hC, hstar⟩ ↦ hstar ▸ hC.isModel_clusterStar⟩

/-- Nonempty characterization of models of `inducedTheory g` without requiring surjectivity of
`g`. -/
theorem isModel_inducedTheory_iff_of_nonempty {M : Set U} (hne : M.Nonempty) :
    IsModel M (inducedTheory g) ↔ IsCluster g M ∧ clusterStar g M = M :=
  ⟨fun hM ↦ ⟨isCluster_of_isModel_of_nonempty hne hM, clusterStar_of_isModel hM⟩,
   fun ⟨hC, hstar⟩ ↦ hstar ▸ hC.isModel_clusterStar⟩

/-- Material implication `p → ¬ q` belongs to `inducedTheory g` iff `Orthogonal (g p) (g q)`. -/
theorem imp_neg_mem_inducedTheory_iff (p q : U) :
    imp (.var p) (.neg (.var q)) ∈ inducedTheory g ↔ Orthogonal (g p) (g q) := by
  refine ⟨fun hmem ↦ ?_, fun horth ↦ subset_inducedTheory g (InducedAxiom.g4 horth)⟩
  by_contra horth
  have hC : IsCluster g {p, q} := isCluster_pair_of_not_orthogonal horth
  have hM := hC.isModel_clusterStar
  have hev := hM.eval_eq_true hmem
  have hp : p ∈ clusterStar g {p, q} := subset_clusterStar g {p, q} (Set.mem_insert p _)
  have hq : q ∈ clusterStar g {p, q} :=
    subset_clusterStar g {p, q} (Set.mem_insert_of_mem p (Set.mem_singleton q))
  simp [hp, hq] at hev

/-- Material implication `p → q` belongs to `inducedTheory g` iff `g p ≤ g q`. -/
theorem imp_mem_inducedTheory_iff (p q : U) :
    imp (.var p) (.var q) ∈ inducedTheory g ↔ g p ≤ g q := by
  refine ⟨fun hmem ↦ ?_, fun hle ↦ subset_inducedTheory g (InducedAxiom.g3 hle)⟩
  by_contra hle
  have hpbot : g p ≠ ⊥ := fun hbot ↦ hle (hbot ▸ bot_le)
  have hC : IsCluster g {p} := isCluster_singleton_of_ne_bot hpbot
  have hM := hC.isModel_clusterStar
  have hev := hM.eval_eq_true hmem
  have hp : p ∈ clusterStar g {p} := subset_clusterStar g {p} (Set.mem_singleton p)
  have hq : q ∉ clusterStar g {p} := by
    rintro hq'
    obtain ⟨r, hr, hrq⟩ := mem_clusterStar_iff.mp hq'
    rw [Set.mem_singleton_iff] at hr
    subst hr
    exact hle hrq
  simp [hp, hq] at hev

/-- An initial formula `.var p` belongs to `inducedTheory g` iff `g p = ⊤`. -/
theorem var_mem_inducedTheory_iff (p : U) :
    .var p ∈ inducedTheory g ↔ g p = ⊤ := by
  refine ⟨fun hmem ↦ ?_, fun htop ↦ subset_inducedTheory g (InducedAxiom.g1 htop)⟩
  by_contra htop
  by_cases htopEx : ∃ r : U, g r = ⊤
  · obtain ⟨r, hr⟩ := htopEx
    have hC : IsCluster g {r} :=
      isCluster_singleton_of_ne_bot (hr ▸ (PartialBooleanAlgebra.bot_ne_top V).symm)
    have hM := hC.isModel_clusterStar
    have hev := hM.eval_eq_true hmem
    have hp : p ∉ clusterStar g {r} := by
      rintro hp'
      obtain ⟨s, hs, hsp⟩ := mem_clusterStar_iff.mp hp'
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact htop (top_le_iff.mp (hr ▸ hsp))
    simp [hp] at hev
  · have hM : IsModel (∅ : Set U) (inducedAxioms g) := by
      rw [isModel_iff]
      intro φ hφ
      rcases mem_inducedAxioms_iff.mp hφ with
        @⟨r, hr⟩ | @⟨r, _⟩ | @⟨r, s, _⟩ | @⟨r, s, _⟩
      · exact False.elim (htopEx ⟨r, hr⟩)
      · simp
      · simp
      · simp
    have hev := (isModel_inducedTheory_iff_inducedAxioms.mpr hM).eval_eq_true hmem
    simp at hev

/-- A negated initial formula `.neg (.var p)` belongs to `inducedTheory g` iff `g p = ⊥`. -/
theorem neg_var_mem_inducedTheory_iff (p : U) :
    .neg (.var p) ∈ inducedTheory g ↔ g p = ⊥ := by
  refine ⟨fun hmem ↦ ?_, fun hbot ↦ subset_inducedTheory g (InducedAxiom.g2 hbot)⟩
  by_contra hbot
  have hC : IsCluster g {p} := isCluster_singleton_of_ne_bot hbot
  have hM := hC.isModel_clusterStar
  have hev := hM.eval_eq_true hmem
  have hp : p ∈ clusterStar g {p} := subset_clusterStar g {p} (Set.mem_singleton p)
  simp [hp] at hev

/-- Order of core classes in `Core (isTheory_inducedTheory hg)` agrees with order in `V`. -/
theorem core_mk_le_iff_map_le (hg : Function.Surjective g) (p q : U) :
    Core.mk (isTheory_inducedTheory hg) p ≤ Core.mk (isTheory_inducedTheory hg) q ↔
      g p ≤ g q := by
  rw [core_mk_le_iff, imp_mem_inducedTheory_iff]

/-- Equality of core classes `[p] = [q]` in `Core (isTheory_inducedTheory hg)` holds iff
`g p = g q`. -/
theorem core_mk_eq_iff_map_eq (hg : Function.Surjective g) (p q : U) :
    Core.mk (isTheory_inducedTheory hg) p = Core.mk (isTheory_inducedTheory hg) q ↔
      g p = g q := by
  rw [core_mk_eq_iff, (isTheory_inducedTheory hg).iff_iff_imp_and_imp,
    imp_mem_inducedTheory_iff, imp_mem_inducedTheory_iff, le_antisymm_iff]

/-- The upward closure `clusterStar g C` consists of all initial formulas implied from `C`
in `inducedTheory g`. -/
theorem clusterStar_eq_setOf_imp_mem (C : Set U) :
    clusterStar g C = {q : U | ∃ r ∈ C, imp (.var r) (.var q) ∈ inducedTheory g} := by
  ext q
  simp only [mem_clusterStar_iff, Set.mem_ofPred_eq, imp_mem_inducedTheory_iff]

/-- For every cluster `C`, `clusterStar g C` is idempotent under `clusterStar g`. -/
theorem IsCluster.clusterStar_idem {C : Set U} (hC : IsCluster g C) :
    arxiv_2608_09262.clusterStar g (arxiv_2608_09262.clusterStar g C) =
      arxiv_2608_09262.clusterStar g C :=
  clusterStar_of_isModel hC.isModel_clusterStar

/-- `clusterStar g` is monotone with respect to set inclusion. -/
theorem clusterStar_mono {C₁ C₂ : Set U} (hsub : C₁ ⊆ C₂) :
    clusterStar g C₁ ⊆ clusterStar g C₂ := by
  intro q hq
  obtain ⟨r, hr, hrq⟩ := mem_clusterStar_iff.mp hq
  exact mem_clusterStar_iff.mpr ⟨r, hsub hr, hrq⟩

/-- For `C₁ ⊆ C₂`, `clusterStar g C₁` is strictly contained in `clusterStar g C₂` iff some
element of `C₂` lies outside `clusterStar g C₁`. -/
theorem clusterStar_ssubset_iff {C₁ C₂ : Set U} (hsub : C₁ ⊆ C₂) :
    clusterStar g C₁ ⊂ clusterStar g C₂ ↔ ∃ q ∈ C₂, q ∉ clusterStar g C₁ := by
  refine ⟨fun hss ↦ ?_, fun ⟨q, hqC₂, hqnot⟩ ↦ ?_⟩
  · obtain ⟨x, hx₂, hx₁⟩ := Set.not_subset.mp hss.2
    obtain ⟨q, hqC₂, hqx⟩ := mem_clusterStar_iff.mp hx₂
    refine ⟨q, hqC₂, fun hq₁ ↦ hx₁ ?_⟩
    obtain ⟨r, hrC₁, hrq⟩ := mem_clusterStar_iff.mp hq₁
    exact mem_clusterStar_iff.mpr ⟨r, hrC₁, hrq.trans hqx⟩
  · refine ⟨clusterStar_mono hsub, fun h21 ↦ hqnot ?_⟩
    exact h21 (subset_clusterStar g C₂ hqC₂)

end ModelsAndClusters

/-! ### 4. Core Bijection and Partial Boolean Algebra Representation -/

section CoreRepresentation

variable {U : Type u} {V : Type v} [PartialBooleanAlgebra V] {g : U → V}

/-- Canonical bijection from `Core (isTheory_inducedTheory hg)` to `V` sending `[p]` to
`g p`. -/
noncomputable def coreToBase (hg : Function.Surjective g) :
    Core (isTheory_inducedTheory hg) ≃ V where
  toFun x := g (Classical.choose x.2)
  invFun v := Core.mk (isTheory_inducedTheory hg) (Classical.choose (hg v))
  left_inv x := by
    have hx : x = Core.mk (isTheory_inducedTheory hg) (Classical.choose x.2) :=
      Subtype.ext (Classical.choose_spec x.2)
    have hspec := Classical.choose_spec (hg (g (Classical.choose x.2)))
    have hmk :
        Core.mk (isTheory_inducedTheory hg)
            (Classical.choose (hg (g (Classical.choose x.2)))) =
          Core.mk (isTheory_inducedTheory hg) (Classical.choose x.2) :=
      (core_mk_eq_iff_map_eq hg _ _).mpr hspec
    exact hmk.trans hx.symm
  right_inv v := by
    have heq :
        Core.mk (isTheory_inducedTheory hg)
            (Classical.choose
              (Core.mk (isTheory_inducedTheory hg) (Classical.choose (hg v))).2) =
          Core.mk (isTheory_inducedTheory hg) (Classical.choose (hg v)) :=
      Subtype.ext
        (Classical.choose_spec
          (Core.mk (isTheory_inducedTheory hg) (Classical.choose (hg v))).2).symm
    have hg1 :
        g (Classical.choose
            (Core.mk (isTheory_inducedTheory hg) (Classical.choose (hg v))).2) =
          g (Classical.choose (hg v)) :=
      (core_mk_eq_iff_map_eq hg _ _).mp heq
    exact hg1.trans (Classical.choose_spec (hg v))

/-- `coreToBase hg` maps `Core.mk _ p` to `g p`. -/
@[simp, grind =]
theorem coreToBase_mk (hg : Function.Surjective g) (p : U) :
    coreToBase hg (Core.mk (isTheory_inducedTheory hg) p) = g p := by
  have heq :
      Core.mk (isTheory_inducedTheory hg)
          (Classical.choose (Core.mk (isTheory_inducedTheory hg) p).2) =
        Core.mk (isTheory_inducedTheory hg) p :=
    Subtype.ext (Classical.choose_spec (Core.mk (isTheory_inducedTheory hg) p).2).symm
  exact (core_mk_eq_iff_map_eq hg _ _).mp heq

/-- `(coreToBase hg).symm` maps `g p` to `Core.mk _ p`. -/
theorem coreToBase_symm_apply (hg : Function.Surjective g) (p : U) :
    (coreToBase hg).symm (g p) = Core.mk (isTheory_inducedTheory hg) p :=
  (coreToBase hg).symm_apply_eq.mpr (coreToBase_mk hg p).symm

/-- `coreToBase hg` preserves and reflects the partial order. -/
@[simp, grind =]
theorem coreToBase_le_iff (hg : Function.Surjective g)
    (x y : Core (isTheory_inducedTheory hg)) :
    coreToBase hg x ≤ coreToBase hg y ↔ x ≤ y := by
  induction x using Core.ind with | h p =>
  induction y using Core.ind with | h q =>
  rw [coreToBase_mk, coreToBase_mk, core_mk_le_iff_map_le hg]

/-- Order isomorphism `Core (isTheory_inducedTheory hg) ≃o V` induced by `coreToBase hg`. -/
noncomputable def coreToBaseOrderIso (hg : Function.Surjective g) :
    Core (isTheory_inducedTheory hg) ≃o V where
  toEquiv := coreToBase hg
  map_rel_iff' := coreToBase_le_iff hg _ _

/-- Pointwise evaluation of `coreToBaseOrderIso hg`. -/
@[simp, grind =]
theorem coreToBaseOrderIso_apply (hg : Function.Surjective g)
    (x : Core (isTheory_inducedTheory hg)) :
    coreToBaseOrderIso hg x = coreToBase hg x := by
  rfl

/-- Pointwise evaluation of `(coreToBaseOrderIso hg).symm`. -/
@[simp, grind =]
theorem coreToBaseOrderIso_symm_apply (hg : Function.Surjective g) (v : V) :
    (coreToBaseOrderIso hg).symm v = (coreToBase hg).symm v := by
  rfl

/-- The canonical partial Boolean algebra structure on `Core (isTheory_inducedTheory hg)`,
constructed via `PartialBooleanAlgebra.ofComponents` with `Core`'s inherited subtype partial
order `(· ≤ ·)` and components transported along `(coreToBase hg).symm`. -/
@[instance_reducible]
noncomputable def corePBA (hg : Function.Surjective g) :
    PartialBooleanAlgebra (Core (isTheory_inducedTheory hg)) :=
  let P0 := PartialBooleanAlgebra.ofEquiv (V₁ := V) (coreToBase hg).symm
  have hle : ∀ x y : Core (isTheory_inducedTheory hg),
      @LE.le _ P0.toLE x y ↔ x ≤ y := fun x y ↦
    (ofEquiv_le_iff (coreToBase hg).symm x y).trans (coreToBase_le_iff hg x y)
  PartialBooleanAlgebra.ofComponents
    P0.components
    P0.boolAlg
    (· ≤ ·)
    (fun _ ↦ le_rfl)
    (fun _ _ _ ↦ le_trans)
    (fun _ _ ↦ le_antisymm)
    ((coreToBase hg).symm ⊥)
    ((coreToBase hg).symm ⊤)
    (fun x ↦ by
      rw [← ofEquiv_bot (coreToBase hg).symm]
      exact (hle _ x).mp (@bot_le _ P0.toLE P0.toBoundedOrder.toOrderBot x))
    (fun x ↦ by
      rw [← ofEquiv_top (coreToBase hg).symm]
      exact (hle x _).mp (@le_top _ P0.toLE P0.toBoundedOrder.toOrderTop x))
    (fun x ↦ (coreToBase hg).symm (coreToBase hg x)ᶜ)
    (by
      rw [← ofEquiv_bot (coreToBase hg).symm, ← ofEquiv_top (coreToBase hg).symm]
      exact P0.bot_ne_top)
    P0.mem_component
    (fun hB ↦ by rw [← ofEquiv_bot (coreToBase hg).symm]; exact P0.bot_mem hB)
    (fun hB ↦ by rw [← ofEquiv_top (coreToBase hg).symm]; exact P0.top_mem hB)
    (fun hB ↦ by rw [← ofEquiv_bot (coreToBase hg).symm]; exact P0.coe_bot hB)
    (fun hB ↦ by rw [← ofEquiv_top (coreToBase hg).symm]; exact P0.coe_top hB)
    P0.inter_mem
    (fun hB ↦ (P0.coe_le_coe hB).trans (hle _ _))
    (fun hB x ↦ by
      rw [P0.coe_compl hB x, ofEquiv_compl]
      rfl)
    P0.coe_sup_of_subset
    P0.exists_component_of_pairwise_compatible
    (fun hxy ↦ P0.compatible_of_le ((hle _ _).mpr hxy))

/-- Components of `corePBA hg` are preimages of components of `V` under `coreToBase hg`. -/
theorem corePBA_components (hg : Function.Surjective g) :
    (corePBA hg).components = Set.image (coreToBase hg).symm '' components :=
  ofEquiv_components (coreToBase hg).symm

/-- The order of `corePBA hg` agrees with the inherited subtype order on `Core`. -/
theorem corePBA_le_iff (hg : Function.Surjective g)
    (x y : Core (isTheory_inducedTheory hg)) :
    @LE.le _ (corePBA hg).toLE x y ↔ x ≤ y :=
  Iff.rfl

/-- Bottom element of `corePBA hg`. -/
theorem corePBA_bot (hg : Function.Surjective g) :
    @Bot.bot _ (corePBA hg).toBot = (coreToBase hg).symm ⊥ := by
  rfl

/-- Top element of `corePBA hg`. -/
theorem corePBA_top (hg : Function.Surjective g) :
    @Top.top _ (corePBA hg).toTop = (coreToBase hg).symm ⊤ := by
  rfl

/-- Orthocomplement in `corePBA hg`. -/
theorem corePBA_compl (hg : Function.Surjective g)
    (x : Core (isTheory_inducedTheory hg)) :
    @Compl.compl _ (corePBA hg).toCompl x = (coreToBase hg).symm (coreToBase hg x)ᶜ := by
  rfl

/-- The bottom element of `corePBA hg` coerces to `⊥` in `Lindenbaum (isTheory_inducedTheory hg)`.
-/
theorem corePBA_coe_bot (hg : Function.Surjective g) :
    ((@Bot.bot _ (corePBA hg).toBot : Core (isTheory_inducedTheory hg)) :
      Lindenbaum (isTheory_inducedTheory hg)) = ⊥ := by
  rw [corePBA_bot]
  obtain ⟨p, hp⟩ := hg ⊥
  rw [← hp, coreToBase_symm_apply, core_mk_coe_eq_bot_iff]
  exact subset_inducedTheory g (InducedAxiom.g2 hp)

/-- The top element of `corePBA hg` coerces to `⊤` in `Lindenbaum (isTheory_inducedTheory hg)`. -/
theorem corePBA_coe_top (hg : Function.Surjective g) :
    ((@Top.top _ (corePBA hg).toTop : Core (isTheory_inducedTheory hg)) :
      Lindenbaum (isTheory_inducedTheory hg)) = ⊤ := by
  rw [corePBA_top]
  obtain ⟨p, hp⟩ := hg ⊤
  rw [← hp, coreToBase_symm_apply, core_mk_coe_eq_top_iff]
  exact subset_inducedTheory g (InducedAxiom.g1 hp)

/-- Compatibility in `corePBA hg` agrees with compatibility in `V` along `coreToBase hg`. -/
theorem corePBA_compatible_iff (hg : Function.Surjective g)
    (x y : Core (isTheory_inducedTheory hg)) :
    @Compatible _ (corePBA hg) x y ↔ Compatible (coreToBase hg x) (coreToBase hg y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨B', hB', hx, hy⟩ := @compatible_iff _ (corePBA hg) x y |>.mp h
    rw [corePBA_components] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact compatible_iff.mpr ⟨B, hB, ha, hb⟩
  · obtain ⟨B, hB, hx, hy⟩ := compatible_iff.mp h
    refine (@compatible_iff _ (corePBA hg) x y).mpr ?_
    exact ⟨(coreToBase hg).symm '' B, by rw [corePBA_components]; exact ⟨B, hB, rfl⟩,
      ⟨_, hx, (coreToBase hg).symm_apply_apply x⟩,
      ⟨_, hy, (coreToBase hg).symm_apply_apply y⟩⟩

/-- Compatibility of `Core.mk _ p` and `Core.mk _ q` in `corePBA hg` is `CompatInitial g p q`. -/
theorem corePBA_compatible_mk_iff (hg : Function.Surjective g) (p q : U) :
    @Compatible _ (corePBA hg) (Core.mk (isTheory_inducedTheory hg) p)
      (Core.mk (isTheory_inducedTheory hg) q) ↔ CompatInitial g p q := by
  rw [corePBA_compatible_iff, coreToBase_mk, coreToBase_mk, compatInitial_iff]

/-- Orthogonality in `corePBA hg` agrees with orthogonality in `V` along `coreToBase hg`. -/
theorem corePBA_orthogonal_iff (hg : Function.Surjective g)
    (x y : Core (isTheory_inducedTheory hg)) :
    @Orthogonal _ (corePBA hg) x y ↔ Orthogonal (coreToBase hg x) (coreToBase hg y) := by
  let _ := corePBA hg
  rw [orthogonal_iff, orthogonal_iff, corePBA_le_iff, corePBA_compl, ← coreToBase_le_iff hg,
    Equiv.apply_symm_apply]

/-- Orthogonality of `Core.mk _ p` and `Core.mk _ q` in `corePBA hg` holds iff
`Orthogonal (g p) (g q)`. -/
theorem corePBA_orthogonal_mk_iff (hg : Function.Surjective g) (p q : U) :
    @Orthogonal _ (corePBA hg) (Core.mk (isTheory_inducedTheory hg) p)
      (Core.mk (isTheory_inducedTheory hg) q) ↔ Orthogonal (g p) (g q) := by
  rw [corePBA_orthogonal_iff, coreToBase_mk, coreToBase_mk]

/-- Canonical partial Boolean algebra isomorphism `Core (isTheory_inducedTheory hg) ≃ V`. -/
noncomputable def coreIso (hg : Function.Surjective g) :
    @PartialBooleanAlgebraIso (Core (isTheory_inducedTheory hg)) V (corePBA hg) _ :=
  let _ := corePBA hg
  { toEquiv := coreToBase hg
    image_mem_components_iff' := fun {B'} ↦ by
      change (coreToBase hg '' B') ∈ components ↔ B' ∈ (corePBA hg).components
      rw [corePBA_components]
      refine ⟨fun hB ↦ ⟨coreToBase hg '' B', hB, ?_⟩, ?_⟩
      · rw [← Set.image_comp]
        simp
      · rintro ⟨B, hB, rfl⟩
        have himg : coreToBase hg '' ((coreToBase hg).symm '' B) = B := by
          rw [← Set.image_comp]
          simp
        rw [himg]
        exact hB
    map_le_map_iff_of_mem' := fun _ _ _ _ _ ↦ coreToBase_le_iff hg _ _ }

/-- Pointwise evaluation of `coreIso hg`. -/
@[simp, grind =]
theorem coreIso_apply (hg : Function.Surjective g)
    (x : Core (isTheory_inducedTheory hg)) :
    @DFunLike.coe
      (@PartialBooleanAlgebraIso (Core (isTheory_inducedTheory hg)) V (corePBA hg) _)
      (Core (isTheory_inducedTheory hg)) (fun _ ↦ V)
      (@EquivLike.toFunLike _ _ _ (@PartialBooleanAlgebraIso.instEquivLike _ _ (corePBA hg) _))
      (coreIso hg) x = coreToBase hg x :=
  (@PartialBooleanAlgebraIso.toEquiv_apply _ V (corePBA hg) _ (coreIso hg) x).symm

/-- `coreIso hg` maps `Core.mk _ p` to `g p`. -/
@[grind =]
theorem coreIso_mk (hg : Function.Surjective g) (p : U) :
    @DFunLike.coe
      (@PartialBooleanAlgebraIso (Core (isTheory_inducedTheory hg)) V (corePBA hg) _)
      (Core (isTheory_inducedTheory hg)) (fun _ ↦ V)
      (@EquivLike.toFunLike _ _ _ (@PartialBooleanAlgebraIso.instEquivLike _ _ (corePBA hg) _))
      (coreIso hg) (Core.mk (isTheory_inducedTheory hg) p) = g p := by
  rw [coreIso_apply, coreToBase_mk]

/-- Uniqueness of the partial Boolean algebra structure on `Core (isTheory_inducedTheory hg)`
making `[p] ↦ g p` an isomorphism onto `V`. -/
theorem corePBA_unique (hg : Function.Surjective g)
    (P : PartialBooleanAlgebra (Core (isTheory_inducedTheory hg)))
    (hiso : ∃ e : @PartialBooleanAlgebraIso (Core (isTheory_inducedTheory hg)) V P _,
      ∀ p : U, e (Core.mk (isTheory_inducedTheory hg) p) = g p) :
    P = corePBA hg := by
  obtain ⟨e, he⟩ := hiso
  have heq : ∀ x : Core (isTheory_inducedTheory hg), e x = coreToBase hg x := by
    intro x
    induction x using Core.ind with | h p =>
    rw [he p, coreToBase_mk]
  have hle : ∀ x y : Core (isTheory_inducedTheory hg), @LE.le _ P.toLE x y ↔ x ≤ y := by
    intro x y
    rw [← @PartialBooleanAlgebraIso.map_le_map_iff _ V P _ e x y, heq x, heq y,
      coreToBase_le_iff hg]
  refine PartialBooleanAlgebra.ext ?_ fun x y ↦ (hle x y).trans (corePBA_le_iff hg x y).symm
  ext B'
  rw [← (@PartialBooleanAlgebraIso.image_mem_components_iff _ V P _ e)]
  have himg : e '' B' = coreToBase hg '' B' := by
    ext v
    simp [heq]
  rw [himg, corePBA_components]
  refine ⟨fun hB ↦ ⟨coreToBase hg '' B', hB, ?_⟩, ?_⟩
  · rw [← Set.image_comp]
    simp
  · rintro ⟨B, hB, rfl⟩
    have himg2 : coreToBase hg '' ((coreToBase hg).symm '' B) = B := by
      rw [← Set.image_comp]
      simp
    rw [himg2]
    exact hB

end CoreRepresentation

/-! ### 5. Lindenbaum Algebra vs. Core Comparison -/

section CoreComparison

variable {U : Type u} {V : Type v} [PartialBooleanAlgebra V] {g : U → V}

/-- For compatible elements `x, y` of `Core (isTheory_inducedTheory hg)`, their Lindenbaum join
lies below their local core join `hc.sup`. -/
theorem lindenbaum_sup_le_core_sup_core (hg : Function.Surjective g)
    {x y : Core (isTheory_inducedTheory hg)} (hc : @Compatible _ (corePBA hg) x y) :
    (x : Lindenbaum (isTheory_inducedTheory hg)) ⊔
        (y : Lindenbaum (isTheory_inducedTheory hg)) ≤
      ((@Compatible.sup (Core (isTheory_inducedTheory hg)) (corePBA hg) _ _ hc :
          Core (isTheory_inducedTheory hg)) : Lindenbaum (isTheory_inducedTheory hg)) := by
  let _ := corePBA hg
  refine sup_le ?_ ?_
  · exact core_le_iff_coe.mp ((corePBA_le_iff hg _ _).mp hc.le_sup_left)
  · exact core_le_iff_coe.mp ((corePBA_le_iff hg _ _).mp hc.le_sup_right)

/-- For compatible initial formulas `p, q : U`, `[p ∨ q] ≤ [p] ⊔ [q]` in the Lindenbaum algebra
of `inducedTheory g`. -/
theorem lindenbaum_sup_le_core_sup (hg : Function.Surjective g) {p q : U}
    (hc : @Compatible _ (corePBA hg) (Core.mk (isTheory_inducedTheory hg) p)
      (Core.mk (isTheory_inducedTheory hg) q)) :
    Lindenbaum.mk (isTheory_inducedTheory hg) (.or (.var p) (.var q)) ≤
      ((@Compatible.sup (Core (isTheory_inducedTheory hg)) (corePBA hg) _ _ hc :
          Core (isTheory_inducedTheory hg)) : Lindenbaum (isTheory_inducedTheory hg)) := by
  rw [Lindenbaum.mk_or, ← Core.coe_mk, ← Core.coe_mk]
  exact lindenbaum_sup_le_core_sup_core hg hc

/-- For compatible elements `x, y` of `Core (isTheory_inducedTheory hg)`, their local core meet
`hc.inf` lies below their Lindenbaum meet. -/
theorem core_inf_le_lindenbaum_inf_core (hg : Function.Surjective g)
    {x y : Core (isTheory_inducedTheory hg)} (hc : @Compatible _ (corePBA hg) x y) :
    ((@Compatible.inf (Core (isTheory_inducedTheory hg)) (corePBA hg) _ _ hc :
        Core (isTheory_inducedTheory hg)) : Lindenbaum (isTheory_inducedTheory hg)) ≤
      (x : Lindenbaum (isTheory_inducedTheory hg)) ⊓
        (y : Lindenbaum (isTheory_inducedTheory hg)) := by
  let _ := corePBA hg
  refine le_inf ?_ ?_
  · exact core_le_iff_coe.mp ((corePBA_le_iff hg _ _).mp hc.inf_le_left)
  · exact core_le_iff_coe.mp ((corePBA_le_iff hg _ _).mp hc.inf_le_right)

/-- For compatible initial formulas `p, q : U`, `[p] ⊓ [q] ≤ [p ∧ q]` in the Lindenbaum algebra
of `inducedTheory g`. -/
theorem core_inf_le_lindenbaum_inf (hg : Function.Surjective g) {p q : U}
    (hc : @Compatible _ (corePBA hg) (Core.mk (isTheory_inducedTheory hg) p)
      (Core.mk (isTheory_inducedTheory hg) q)) :
    ((@Compatible.inf (Core (isTheory_inducedTheory hg)) (corePBA hg) _ _ hc :
        Core (isTheory_inducedTheory hg)) : Lindenbaum (isTheory_inducedTheory hg)) ≤
      Lindenbaum.mk (isTheory_inducedTheory hg) (.and (.var p) (.var q)) := by
  rw [Lindenbaum.mk_and, ← Core.coe_mk, ← Core.coe_mk]
  exact core_inf_le_lindenbaum_inf_core hg hc

/-- Core orthocomplement lies below Lindenbaum negation: `[p]ᶜ ≤ [¬ p]`. -/
theorem core_compl_le_lindenbaum_neg (hg : Function.Surjective g) (p : U) :
    ((@Compl.compl _ (corePBA hg).toCompl (Core.mk (isTheory_inducedTheory hg) p) :
        Core (isTheory_inducedTheory hg)) : Lindenbaum (isTheory_inducedTheory hg)) ≤
      Lindenbaum.mk (isTheory_inducedTheory hg) (.neg (.var p)) := by
  obtain ⟨q, hq⟩ := hg (g p)ᶜ
  have hc :
      @Compl.compl _ (corePBA hg).toCompl (Core.mk (isTheory_inducedTheory hg) p) =
        Core.mk (isTheory_inducedTheory hg) q := by
    rw [corePBA_compl, coreToBase_mk, ← hq, coreToBase_symm_apply]
  rw [hc, Core.coe_mk, Lindenbaum.mk_le_mk_iff]
  exact subset_inducedTheory g (InducedAxiom.g4 (orthogonal_iff.mpr hq.le))

/-- Any core element lying below `[¬ p]` in the Lindenbaum algebra lies below `[p]ᶜ` in the
core: `[r] ≤ [¬ p] → [r] ≤ [p]ᶜ`. -/
theorem le_core_compl_of_le_lindenbaum_neg (hg : Function.Surjective g) {r p : U}
    (h : (Core.mk (isTheory_inducedTheory hg) r : Lindenbaum (isTheory_inducedTheory hg)) ≤
      Lindenbaum.mk (isTheory_inducedTheory hg) (.neg (.var p))) :
    Core.mk (isTheory_inducedTheory hg) r ≤
      @Compl.compl _ (corePBA hg).toCompl (Core.mk (isTheory_inducedTheory hg) p) := by
  rw [Core.coe_mk, Lindenbaum.mk_le_mk_iff, imp_neg_mem_inducedTheory_iff] at h
  rw [← coreToBase_le_iff hg, coreToBase_mk, corePBA_compl, coreToBase_mk,
    Equiv.apply_symm_apply]
  exact le_compl_of_orthogonal h

/-- `[p]ᶜ` is the largest element of the core lying below `[¬ p]` in `Lindenbaum`. -/
theorem le_core_compl_iff_le_lindenbaum_neg (hg : Function.Surjective g) (r p : U) :
    Core.mk (isTheory_inducedTheory hg) r ≤
      @Compl.compl _ (corePBA hg).toCompl (Core.mk (isTheory_inducedTheory hg) p) ↔
      (Core.mk (isTheory_inducedTheory hg) r : Lindenbaum (isTheory_inducedTheory hg)) ≤
        Lindenbaum.mk (isTheory_inducedTheory hg) (.neg (.var p)) :=
  ⟨fun h ↦ (core_le_iff_coe.mp h).trans (core_compl_le_lindenbaum_neg hg p),
   le_core_compl_of_le_lindenbaum_neg hg⟩

end CoreComparison

end Papers.arxiv_2608_09262
