module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matthew Collinson,
"Topologically valued transition structures", arXiv:2604.14031v1,
https://arxiv.org/abs/2604.14031v1. Original paper copyright (c) 2026 Matthew Collinson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Papers.arxiv_2604_14031.Plots

/-!
# Relational and Topological Examples of Plot Maps and Lentile Morphisms

This module formalizes the relational and topological examples from Section 2.2 of Matthew
Collinson, *Topologically valued transition structures* (`arXiv:2604.14031v1`), comparing
discrete simulations, continuous maps, homeomorphisms, and lentile plot morphisms across flat,
discrete, indiscrete, Alexandroff, $T_1$, Euclidean real, Sierpinski, and fibred plots.

## Main declarations

- `PlotHom.isLentile_of_isSimulation`, `PlotHom.ofFlat`: every plot map induced by a discrete
  simulation is lentile, and continuous transition morphisms induce flat plot maps.
- `PlotHom.ofFlatDiscrete`, `PlotHom.isClosureLentile_flat_discrete_iff`,
  `PlotHom.isLentile_flat_discrete_iff`: on discrete target spaces, lentile and `IsClosureLentile`
  flat plot maps coincide with discrete simulations.
- `PlotHom.ofFlatIndiscrete`, `PlotHom.isUpLentile_flat_indiscrete_iff`,
  `PlotHom.isClosureLentile_flat_indiscrete_iff`, `PlotHom.isLentile_flat_indiscrete_iff`: on
  indiscrete target spaces, lentile flat plot maps coincide with dead-end-preserving maps.
- `Plot.alexandroffPlot`, `PlotHom.ofAlexandroff`, `PlotHom.isUpLentile_alexandroff`,
  `PlotHom.isClosureLentile_alexandroff_iff`, `PlotHom.isLentile_alexandroff_iff`: upper-set
  Alexandroff preorder plots and cofinality characterization of lentile maps.
- `PlotHom.isSimulation_of_isUpLentile_flat_t1`,
  `PlotHom.not_exists_flat_indiscrete_to_discrete_id_bool`: on $T_1$ flat targets, `IsUpLentile`
  forces a discrete simulation, while discrete simulations need not be continuous.
- `PlotHom.isSimulation_of_isClosureLentile_or_isUpLentile_realOrderPlot`,
  `Plot.realConstZeroHom`, `Plot.not_isClosureLentile_realConstZeroHom`: Intermediate Value Theorem
  characterization of lentile endomorphisms of `Plot.realOrderPlot`.
- `Plot.sierpinskiEmptyToSingleEdgeHom`, `Plot.not_isClosureLentile_sierpinskiEmptyToSingleEdgeHom`,
  `PlotHom.ofHomeomorph`, `PlotHom.isLentile_ofHomeomorph`, `PlotHom.isLentile_ofHomeomorph_symm`:
  homeomorphism plot maps that fail vs. satisfy the lentile property.
- `Plot.oneNodeLoopPlot`, `Plot.twoNodeBranchOverUnitPlot`, `Plot.oneNodeToTwoNodeHom`,
  `Plot.isLentile_oneNodeToTwoNodeHom`, `Plot.not_isSimulation_oneNodeToTwoNodeHom`: surjective
  fibred lentile plot map whose node map is not a discrete simulation.

## Source correspondence

- `Topsy-paper.tex` (`arXiv:2604.14031v1`, Section 2.2, Examples,
  lines 692–787): `PlotHom.isLentile_of_isSimulation`, `PlotHom.ofFlat`,
  `PlotHom.ofFlatDiscrete`, `PlotHom.isClosureLentile_flat_discrete_iff`,
  `PlotHom.isLentile_flat_discrete_iff`, `PlotHom.ofFlatIndiscrete`,
  `PlotHom.isUpLentile_flat_indiscrete_iff`, `PlotHom.isClosureLentile_flat_indiscrete_iff`,
  `PlotHom.isLentile_flat_indiscrete_iff`, `Plot.alexandroffPlot`,
  `Plot.continuous_alexandroff_iff_monotone`, `Plot.map_rel_ofPreorder_iff_monotone`,
  `PlotHom.ofAlexandroff`, `PlotHom.isUpLentile_alexandroff`,
  `PlotHom.isClosureLentile_alexandroff_iff`, `PlotHom.isLentile_alexandroff_iff`,
  `PlotHom.isSimulation_of_isUpLentile_flat_t1`,
  `Plot.not_continuous_id_indiscrete_to_discrete_bool`,
  `PlotHom.not_exists_flat_indiscrete_to_discrete_id_bool`,
  `Plot.isLentile_id_realOrderPlot`,
  `PlotHom.isSimulation_of_isClosureLentile_or_isUpLentile_realOrderPlot`,
  `Plot.realConstZeroHom`, `Plot.not_isClosureLentile_realConstZeroHom`,
  `Plot.sierpinskiEmptyPlot`, `Plot.sierpinskiIdHomeomorph`,
  `Plot.sierpinskiEmptyToSingleEdgeHom`,
  `Plot.not_isClosureLentile_sierpinskiEmptyToSingleEdgeHom`,
  `Plot.not_isLentile_sierpinskiEmptyToSingleEdgeHom`, `PlotHom.ofHomeomorph`,
  `PlotHom.isLentile_ofHomeomorph`, `PlotHom.isLentile_ofHomeomorph_symm`,
  `Plot.oneNodeLoopPlot`, `Plot.twoNodeBranchOverUnitPlot`, `Plot.oneNodeToTwoNodeHom`,
  `Plot.isLentile_oneNodeToTwoNodeHom`, `Plot.not_isSimulation_oneNodeToTwoNodeHom`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2604_14031

/-! ### Relational and topological examples of plot maps and lentile maps -/

section LentileExamples

universe u

namespace PlotHom

/-- (General) Every plot map whose underlying node morphism is a discrete simulation is lentile. -/
theorem isLentile_of_isSimulation {S T : Plot.{u}} {f : PlotHom S T}
    (hf : f.nodeMap.IsSimulation) : f.IsLentile := by
  intro P R hPR
  obtain ⟨Q, hPQ, rfl⟩ := TransitionHom.isSimulation_iff.mp hf P R hPR
  exact TopologicalSpace.subset_lensClosure _
    ⟨Q, TransitionStructure.mem_succ_iff.mpr hPQ, rfl⟩

/-- Construct a plot map between flat plots `Plot.flat S` and `Plot.flat T` from a continuous
transition morphism `Φ : TransitionHom S T`. -/
def ofFlat {S T : TransitionStructure.{u}} [TopologicalSpace S] [TopologicalSpace T]
    (Φ : TransitionHom S T) (hΦ : Continuous Φ) : PlotHom (Plot.flat S) (Plot.flat T) where
  spaceMap := ⟨Φ, hΦ⟩
  nodeMap := Φ
  comm' _ := rfl

@[simp]
theorem ofFlat_spaceMap_apply {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] (Φ : TransitionHom S T) (hΦ : Continuous Φ) (P : S) :
    (ofFlat Φ hΦ).spaceMap P = Φ P :=
  rfl

@[simp]
theorem ofFlat_nodeMap {S T : TransitionStructure.{u}} [TopologicalSpace S] [TopologicalSpace T]
    (Φ : TransitionHom S T) (hΦ : Continuous Φ) :
    (ofFlat Φ hΦ).nodeMap = Φ :=
  rfl

/-- For any plot map between flat plots, the underlying spatial function coincides with the
underlying node map. -/
theorem coe_spaceMap_eq_coe_nodeMap_of_flat {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] (f : PlotHom (Plot.flat S) (Plot.flat T)) :
    (f.spaceMap : S → T) = f.nodeMap :=
  funext f.comm

/-- (Discrete) When the source carries the discrete topology, every transition morphism `Φ : S → T`
induces a flat plot map `Plot.flat S → Plot.flat T`. -/
def ofFlatDiscrete {S T : TransitionStructure.{u}} [TopologicalSpace S] [DiscreteTopology S]
    [TopologicalSpace T] (Φ : TransitionHom S T) : PlotHom (Plot.flat S) (Plot.flat T) :=
  ofFlat Φ continuous_of_discreteTopology

/-- (Discrete) For flat plots with a discrete target topology, a plot map satisfies the
$(-)$-condition `IsClosureLentile` if and only if its node map is a simulation. -/
theorem isClosureLentile_flat_discrete_iff {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] [DiscreteTopology T] {f : PlotHom (Plot.flat S) (Plot.flat T)} :
    f.IsClosureLentile ↔ f.nodeMap.IsSimulation := by
  refine ⟨fun hf ↦ TransitionHom.isSimulation_iff.mpr fun P R hPR ↦ ?_,
    fun hf ↦ (isLentile_iff_isUpLentile_and_isClosureLentile.mp (isLentile_of_isSimulation hf)).2⟩
  obtain ⟨Q, hPQ, hQ⟩ :=
    hf P R ⟨({R} : Set T), isOpen_discrete ({R} : Set T)⟩ hPR (Set.mem_singleton R)
  refine ⟨Q, hPQ, ?_⟩
  have hQ' : (f.spaceMap Q : T) ∈ ({R} : Set T) := hQ
  have hcomm : (f.spaceMap Q : T) = f.nodeMap Q := f.comm Q
  rw [hcomm] at hQ'
  exact Set.mem_singleton_iff.mp hQ'

/-- (Discrete) For flat plots with a discrete target topology, a plot map is lentile if and only if
its node map is a simulation. -/
theorem isLentile_flat_discrete_iff {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] [DiscreteTopology T] {f : PlotHom (Plot.flat S) (Plot.flat T)} :
    f.IsLentile ↔ f.nodeMap.IsSimulation :=
  ⟨fun hf ↦ isClosureLentile_flat_discrete_iff.mp
      (isLentile_iff_isUpLentile_and_isClosureLentile.mp hf).2,
    isLentile_of_isSimulation⟩

/-- (Indiscrete) When the target carries the indiscrete topology, every transition morphism
`Φ : S → T` induces a flat plot map `Plot.flat S → Plot.flat T`. -/
def ofFlatIndiscrete {S T : TransitionStructure.{u}} [TopologicalSpace S] [TopologicalSpace T]
    [IndiscreteTopology T] (Φ : TransitionHom S T) : PlotHom (Plot.flat S) (Plot.flat T) :=
  ofFlat Φ continuous_of_indiscreteTopology

private lemma specLe_of_indiscrete {X : Type*} [TopologicalSpace X] [IndiscreteTopology X]
    (x y : X) : TopologicalSpace.SpecLe x y := by
  rw [TopologicalSpace.specLe_iff_forall_isOpen]
  intro U hU hxU
  rcases (IndiscreteTopology.isOpen_iff U).mp hU with rfl | rfl
  · cases hxU
  · trivial

/-- (Indiscrete) For flat plots with an indiscrete target space, `IsUpLentile` holds if and only if
the node map sends dead-ends (`S.succ P = ∅`) to dead-ends (`T.succ (f.nodeMap P) = ∅`). -/
theorem isUpLentile_flat_indiscrete_iff {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] [IndiscreteTopology T] {f : PlotHom (Plot.flat S) (Plot.flat T)} :
    f.IsUpLentile ↔ ∀ P : S, S.succ P = ∅ → T.succ (f.nodeMap P) = ∅ := by
  rw [isUpLentile_iff]
  refine ⟨fun hf P hP ↦ Set.eq_empty_iff_forall_notMem.mpr fun R hR ↦ ?_,
    fun hdead P R hPR ↦ ?_⟩
  · obtain ⟨Q, hPQ, -⟩ := hf P R (TransitionStructure.mem_succ_iff.mp hR)
    have hQ : Q ∈ S.succ P := TransitionStructure.mem_succ_iff.mpr hPQ
    rw [hP] at hQ
    exact hQ
  · have hne : T.succ (f.nodeMap P) ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨R, TransitionStructure.mem_succ_iff.mpr hPR⟩
    have hSne : (S.succ P).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hP ↦ hne (hdead P hP)
    obtain ⟨Q, hQ⟩ := hSne
    exact ⟨Q, TransitionStructure.mem_succ_iff.mp hQ, @specLe_of_indiscrete T _ ‹_› _ _⟩

/-- (Indiscrete) For flat plots with an indiscrete target space, `IsClosureLentile` holds if and
only if the node map sends dead-ends (`S.succ P = ∅`) to dead-ends (`T.succ (f.nodeMap P) = ∅`). -/
theorem isClosureLentile_flat_indiscrete_iff {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] [IndiscreteTopology T] {f : PlotHom (Plot.flat S) (Plot.flat T)} :
    f.IsClosureLentile ↔ ∀ P : S, S.succ P = ∅ → T.succ (f.nodeMap P) = ∅ := by
  rw [isClosureLentile_iff]
  refine ⟨fun hf P hP ↦ Set.eq_empty_iff_forall_notMem.mpr fun R hR ↦ ?_,
    fun hdead P R V hPR hRV ↦ ?_⟩
  · obtain ⟨Q, hPQ, -⟩ := hf P R ⊤ (TransitionStructure.mem_succ_iff.mp hR) trivial
    have hQ : Q ∈ S.succ P := TransitionStructure.mem_succ_iff.mpr hPQ
    rw [hP] at hQ
    exact hQ
  · let U : Set T := (V : Set (Plot.flat T).space)
    have hVopen : IsOpen U := V.isOpen
    rcases (IndiscreteTopology.isOpen_iff U).mp hVopen with hV | hV
    · have hmem : R ∈ U := hRV
      rw [hV] at hmem
      cases hmem
    · have hne : T.succ (f.nodeMap P) ≠ ∅ :=
        Set.nonempty_iff_ne_empty.mp ⟨R, TransitionStructure.mem_succ_iff.mpr hPR⟩
      have hSne : (S.succ P).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hP ↦ hne (hdead P hP)
      obtain ⟨Q, hQ⟩ := hSne
      refine ⟨Q, TransitionStructure.mem_succ_iff.mp hQ, ?_⟩
      change (f.spaceMap Q : T) ∈ U
      rw [hV]
      trivial

/-- (Indiscrete) For flat plots with an indiscrete target space, `IsLentile` holds if and only if
the node map sends dead-ends (`S.succ P = ∅`) to dead-ends (`T.succ (f.nodeMap P) = ∅`). -/
theorem isLentile_flat_indiscrete_iff {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] [IndiscreteTopology T] {f : PlotHom (Plot.flat S) (Plot.flat T)} :
    f.IsLentile ↔ ∀ P : S, S.succ P = ∅ → T.succ (f.nodeMap P) = ∅ := by
  rw [isLentile_iff_isUpLentile_and_isClosureLentile, isUpLentile_flat_indiscrete_iff,
    isClosureLentile_flat_indiscrete_iff, and_self]

end PlotHom

namespace Plot

/-- (Alexandroff) The flat plot on a preordered type `P` equipped with the upper-set Alexandroff
topology `Topology.WithUpperSet P` and transition relation `≤`. -/
def alexandroffPlot (P : Type u) [Preorder P] : Plot.{u} :=
  flat ⟨Topology.WithUpperSet P, {pq | pq.1 ≤ pq.2}⟩

/-- Every Alexandroff preorder plot is flat and therefore surjective. -/
theorem isSurjective_alexandroffPlot (P : Type u) [Preorder P] :
    (alexandroffPlot P).IsSurjective :=
  isSurjective_flat ⟨Topology.WithUpperSet P, {pq | pq.1 ≤ pq.2}⟩

/-- (Alexandroff) Between preorders equipped with the upper-set topology, continuity coincides with
monotonicity (`Continuous Φ ↔ Monotone Φ`). -/
theorem continuous_alexandroff_iff_monotone {P Q : Type u} [Preorder P] [TopologicalSpace P]
    [Topology.IsUpperSet P] [Preorder Q] [TopologicalSpace Q] [Topology.IsUpperSet Q]
    {Φ : P → Q} :
    Continuous Φ ↔ Monotone Φ :=
  Topology.IsUpperSet.monotone_iff_continuous.symm

/-- (Alexandroff) Between `TransitionStructure.ofPreorder P` and `TransitionStructure.ofPreorder Q`,
the transition-morphism condition coincides with monotonicity (`Monotone Φ`). -/
theorem map_rel_ofPreorder_iff_monotone {P Q : Type u} [Preorder P] [Preorder Q] {Φ : P → Q} :
    (∀ ⦃x y : P⦄, (x, y) ∈ (TransitionStructure.ofPreorder P).rel →
      (Φ x, Φ y) ∈ (TransitionStructure.ofPreorder Q).rel) ↔ Monotone Φ :=
  Iff.rfl

end Plot

namespace PlotHom

/-- (Alexandroff) Construct a plot map between `Plot.alexandroffPlot P` and `Plot.alexandroffPlot Q`
from a monotone map `Φ : P →o Q`. -/
def ofAlexandroff {P Q : Type u} [Preorder P] [Preorder Q] (Φ : P →o Q) :
    PlotHom (Plot.alexandroffPlot P) (Plot.alexandroffPlot Q) where
  spaceMap := ⟨Topology.WithUpperSet.map Φ, (Topology.WithUpperSet.map Φ).continuous⟩
  nodeMap :=
    { toFun := Topology.WithUpperSet.toUpperSet ∘ Φ ∘ Topology.WithUpperSet.ofUpperSet
      map_rel' := fun _ _ h ↦ Φ.monotone h }
  comm' _ := rfl

/-- (Alexandroff) Every plot map between flat preorder plots equipped with upper-set Alexandroff
topologies automatically satisfies the $(\uparrow)$-condition `IsUpLentile`. -/
theorem isUpLentile_alexandroff {P Q : Type u} [Preorder P] [TopologicalSpace P]
    [Preorder Q] [TopologicalSpace Q] [Topology.IsUpperSet Q]
    (f : PlotHom (Plot.flat ⟨P, {pq | pq.1 ≤ pq.2}⟩) (Plot.flat ⟨Q, {pq | pq.1 ≤ pq.2}⟩)) :
    f.IsUpLentile := by
  intro (p : P) (q : Q) hpq
  refine ⟨p, le_rfl, ?_⟩
  let φ : P → Q := f.spaceMap
  let Φ : P → Q := f.nodeMap
  have hcomm : φ p = Φ p := f.comm p
  have hpq' : Φ p ≤ q := hpq
  have hspec : TopologicalSpace.SpecLe (φ p) q := by
    rw [hcomm, TopologicalSpace.specLe_iff_specializes, Topology.IsUpperSet.specializes_iff_le]
    exact hpq'
  exact hspec

/-- (Alexandroff) For a plot map between flat preorder plots with upper-set Alexandroff topologies,
the $(-)$-condition `IsClosureLentile` holds if and only if
`Φ p ≤ q → (Set.Ici p ∩ Φ ⁻¹' Set.Ici q).Nonempty` for all `p` and `q`, where `Φ` is the
underlying node map `P → Q`. -/
theorem isClosureLentile_alexandroff_iff {P Q : Type u} [Preorder P] [TopologicalSpace P]
    [Preorder Q] [TopologicalSpace Q] [Topology.IsUpperSet Q]
    {f : PlotHom (Plot.flat ⟨P, {pq | pq.1 ≤ pq.2}⟩) (Plot.flat ⟨Q, {pq | pq.1 ≤ pq.2}⟩)} :
    f.IsClosureLentile ↔
      let Φ : P → Q := f.nodeMap
      ∀ (p : P) (q : Q), Φ p ≤ q → (Set.Ici p ∩ Φ ⁻¹' Set.Ici q).Nonempty := by
  rw [isClosureLentile_iff]
  let φ : P → Q := f.spaceMap
  let Φ : P → Q := f.nodeMap
  refine ⟨fun hf p q hpq ↦ ?_, fun h (p : P) (q : Q) V hpq hqV ↦ ?_⟩
  · let Sq : Set Q := Set.Ici q
    have hopen : IsOpen Sq :=
      Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici q)
    let Vq : Opens (Plot.flat ⟨Q, {pq | pq.1 ≤ pq.2}⟩).space := ⟨Sq, hopen⟩
    have hqmem : (Plot.flat ⟨Q, {pq | pq.1 ≤ pq.2}⟩).val q ∈ Vq :=
      show q ∈ Sq from Set.mem_Ici.mpr le_rfl
    obtain ⟨r : P, hpr, hr⟩ := hf p q Vq hpq hqmem
    have hcomm : φ r = Φ r := f.comm r
    have hr' : φ r ∈ Sq := hr
    rw [hcomm] at hr'
    exact ⟨r, hpr, hr'⟩
  · obtain ⟨r, hpr, hqr⟩ := h p q hpq
    let U : Set Q := (V : Set (Plot.flat ⟨Q, {pq | pq.1 ≤ pq.2}⟩).space)
    have hVopen : IsOpen U := V.isOpen
    have hupper : IsUpperSet U :=
      Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hVopen
    have hcomm : φ r = Φ r := f.comm r
    refine ⟨r, hpr, ?_⟩
    change φ r ∈ U
    rw [hcomm]
    exact hupper hqr hqV

/-- (Alexandroff) Since `IsUpLentile` holds unconditionally for upper-set Alexandroff preorder
plots, `IsLentile` is equivalent to `∀ p q, Φ p ≤ q → (Set.Ici p ∩ Φ ⁻¹' Set.Ici q).Nonempty`. -/
theorem isLentile_alexandroff_iff {P Q : Type u} [Preorder P] [TopologicalSpace P]
    [Preorder Q] [TopologicalSpace Q] [Topology.IsUpperSet Q]
    {f : PlotHom (Plot.flat ⟨P, {pq | pq.1 ≤ pq.2}⟩) (Plot.flat ⟨Q, {pq | pq.1 ≤ pq.2}⟩)} :
    f.IsLentile ↔
      let Φ : P → Q := f.nodeMap
      ∀ (p : P) (q : Q), Φ p ≤ q → (Set.Ici p ∩ Φ ⁻¹' Set.Ici q).Nonempty := by
  rw [isLentile_iff_isUpLentile_and_isClosureLentile, isClosureLentile_alexandroff_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isUpLentile_alexandroff f, h⟩⟩

/-- (Alexandroff) Direct characterization of `IsClosureLentile` for `PlotHom.ofFlat Φ hΦ` between
preorders with upper-set Alexandroff topologies. -/
theorem isClosureLentile_ofFlat_alexandroff_iff {P Q : Type u} [Preorder P] [TopologicalSpace P]
    [Preorder Q] [TopologicalSpace Q] [Topology.IsUpperSet Q]
    {Φ : TransitionHom ⟨P, {pq | pq.1 ≤ pq.2}⟩ ⟨Q, {pq | pq.1 ≤ pq.2}⟩} (hΦ : Continuous Φ) :
    (ofFlat Φ hΦ).IsClosureLentile ↔
      ∀ (p : P) (q : Q), Φ p ≤ q → (Set.Ici p ∩ Φ ⁻¹' Set.Ici q).Nonempty :=
  isClosureLentile_alexandroff_iff

/-- ($T_1$) For flat plots whose target space is $T_1$, every plot map satisfying the
$(\uparrow)$-condition `IsUpLentile` has a discrete simulation as its node map. -/
theorem isSimulation_of_isUpLentile_flat_t1 {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] [T1Space T] {f : PlotHom (Plot.flat S) (Plot.flat T)}
    (hf : f.IsUpLentile) : f.nodeMap.IsSimulation := by
  rw [TransitionHom.isSimulation_iff]
  intro P R hPR
  obtain ⟨Q, hPQ, hspec⟩ := hf P R hPR
  have hspec' : @TopologicalSpace.SpecLe T _ (f.spaceMap Q) R := hspec
  have heq : (f.spaceMap Q : T) = R := hspec'.eq
  have hcomm : (f.spaceMap Q : T) = f.nodeMap Q := f.comm Q
  exact ⟨Q, hPQ, hcomm.symm.trans heq⟩

end PlotHom

namespace Plot

/-- ($T_1$) Concrete witness that a discrete simulation need not be continuous: the identity on
`Bool` from the indiscrete topology `⊤` to the discrete $T_1$ topology `⊥` is not continuous. -/
theorem not_continuous_id_indiscrete_to_discrete_bool :
    ¬ @Continuous Bool Bool ⊤ ⊥ id := by
  intro hcont
  have hopen : IsOpen[⊤] ({true} : Set Bool) :=
    @IsOpen.preimage Bool Bool ⊤ ⊥ id hcont {true} (isOpen_discrete {true})
  rcases (TopologicalSpace.isOpen_top_iff ({true} : Set Bool)).mp hopen with h | h
  · exact Set.singleton_ne_empty true h
  · have hmem : false ∈ ({true} : Set Bool) := by
      rw [h]
      trivial
    cases Set.mem_singleton_iff.mp hmem

end Plot

namespace PlotHom

/-- ($T_1$) Although `TransitionHom.id ⟨Bool, ∅⟩` is a discrete simulation, no `PlotHom` from the
indiscrete flat plot on `Bool` to the discrete $T_1$ flat plot on `Bool` can realize it. -/
theorem not_exists_flat_indiscrete_to_discrete_id_bool :
    (TransitionHom.id ⟨Bool, ∅⟩).IsSimulation ∧
      ¬ ∃ f : PlotHom (@Plot.flat ⟨Bool, ∅⟩ ⊤) (@Plot.flat ⟨Bool, ∅⟩ ⊥),
          f.nodeMap = TransitionHom.id ⟨Bool, ∅⟩ := by
  refine ⟨TransitionHom.isSimulation_id _, ?_⟩
  rintro ⟨f, hf⟩
  have hfun : (fun b : Bool ↦ (f.spaceMap b : Bool)) = _root_.id := by
    ext b
    have hcomm : (f.spaceMap b : Bool) = f.nodeMap b := f.comm b
    rw [hcomm, hf]
    rfl
  have hcont : @Continuous Bool Bool ⊤ ⊥ (fun b : Bool ↦ (f.spaceMap b : Bool)) :=
    f.spaceMap.continuous
  rw [hfun] at hcont
  exact Plot.not_continuous_id_indiscrete_to_discrete_bool hcont

end PlotHom

namespace Plot

/-- ($\mathbb{R}$) The identity plot map on `Plot.realOrderPlot` is lentile. -/
theorem isLentile_id_realOrderPlot : (PlotHom.id realOrderPlot).IsLentile :=
  PlotHom.isLentile_id realOrderPlot

/-- ($\mathbb{R}$) The constant-$0$ endomorphism of `Plot.realOrderPlot`. -/
def realConstZeroHom : PlotHom realOrderPlot realOrderPlot where
  spaceMap := ContinuousMap.const _ ((0 : ℝ) : realOrderPlot.space)
  nodeMap :=
    { toFun := fun _ ↦ (0 : ℝ)
      map_rel' := fun _ _ _ ↦ le_refl (0 : ℝ) }
  comm' _ := rfl

end Plot

namespace PlotHom

/-- ($\mathbb{R}$) Every endomorphism of `Plot.realOrderPlot` satisfying either the $(-)$-condition
`IsClosureLentile` or the $(\uparrow)$-condition `IsUpLentile` is a discrete simulation. -/
theorem isSimulation_of_isClosureLentile_or_isUpLentile_realOrderPlot
    {f : PlotHom Plot.realOrderPlot Plot.realOrderPlot}
    (hf : f.IsClosureLentile ∨ f.IsUpLentile) : f.nodeMap.IsSimulation := by
  rcases hf with hcl | hup
  · rw [TransitionHom.isSimulation_iff]
    let φ : ℝ → ℝ := f.spaceMap
    let Φ : ℝ → ℝ := f.nodeMap
    intro (x : ℝ) (z : ℝ) hxz
    have hxz' : Φ x ≤ z := hxz
    have hxz1 : Φ x ≤ z + 1 := by linarith
    let Sz : Set ℝ := Set.Ioi z
    have hopen : IsOpen Sz := isOpen_Ioi
    let V : Opens Plot.realOrderPlot.space := ⟨Sz, hopen⟩
    have hz1V : Plot.realOrderPlot.val ((z + 1 : ℝ) : Plot.realOrderPlot.nodes) ∈ V :=
      show z < z + 1 from lt_add_one z
    obtain ⟨y₁ : ℝ, hxy₁, hy₁⟩ := hcl x ((z + 1 : ℝ) : Plot.realOrderPlot.nodes) V hxz1 hz1V
    have hxy₁' : x ≤ y₁ := hxy₁
    have hlt : z < φ y₁ := show φ y₁ ∈ Sz from hy₁
    have hzy₁ : z ≤ φ y₁ := hlt.le
    have hcommx : φ x = Φ x := f.comm x
    have hzx : φ x ≤ z := by
      rw [hcommx]
      exact hxz'
    have hcont : Continuous φ := f.spaceMap.continuous
    have hzmem : z ∈ φ '' Set.Icc x y₁ :=
      intermediate_value_Icc hxy₁' hcont.continuousOn ⟨hzx, hzy₁⟩
    obtain ⟨y, ⟨hxy, -⟩, hyz⟩ := hzmem
    have hcommy : φ y = Φ y := f.comm y
    rw [hcommy] at hyz
    exact ⟨y, hxy, hyz⟩
  · exact @isSimulation_of_isUpLentile_flat_t1
      ⟨ℝ, {pq | pq.1 ≤ pq.2}⟩ ⟨ℝ, {pq | pq.1 ≤ pq.2}⟩ _ _ _ f hup

end PlotHom

namespace Plot

/-- ($\mathbb{R}$) The constant-$0$ plot map on `Plot.realOrderPlot` does not satisfy the
$(-)$-condition `IsClosureLentile`. -/
theorem not_isClosureLentile_realConstZeroHom : ¬ realConstZeroHom.IsClosureLentile := by
  intro hcl
  have hsim :=
    PlotHom.isSimulation_of_isClosureLentile_or_isUpLentile_realOrderPlot (Or.inl hcl)
  obtain ⟨y, -, hy⟩ :=
    TransitionHom.isSimulation_iff.mp hsim ((0 : ℝ) : realOrderPlot.nodes)
      ((1 : ℝ) : realOrderPlot.nodes) (zero_le_one : (0 : ℝ) ≤ 1)
  change (0 : ℝ) = 1 at hy
  norm_num at hy

/-- (Sierpinski non-$(-)$ homeomorphism) Flat plot on `Bool` with `Plot.sierpinskiTopology` and the
empty transition relation `∅`. -/
def sierpinskiEmptyPlot : Plot.{0} :=
  @flat ⟨Bool, ∅⟩ sierpinskiTopology

/-- Identity homeomorphism between the underlying Sierpinski spaces of `Plot.sierpinskiEmptyPlot`
and `Plot.sierpinskiSingleEdgePlot`. -/
def sierpinskiIdHomeomorph :
    sierpinskiEmptyPlot.space ≃ₜ sierpinskiSingleEdgePlot.space :=
  Homeomorph.refl sierpinskiEmptyPlot.space

/-- Identity plot map from `Plot.sierpinskiEmptyPlot` to `Plot.sierpinskiSingleEdgePlot`, whose
spatial component is the homeomorphism `Plot.sierpinskiIdHomeomorph`. -/
def sierpinskiEmptyToSingleEdgeHom : PlotHom sierpinskiEmptyPlot sierpinskiSingleEdgePlot where
  spaceMap := ⟨sierpinskiIdHomeomorph, sierpinskiIdHomeomorph.continuous⟩
  nodeMap :=
    { toFun := id
      map_rel' := by rintro _ _ ⟨⟩ }
  comm' _ := rfl

/-- Although `Plot.sierpinskiEmptyToSingleEdgeHom` is a plot map induced by a homeomorphism, it
fails the $(-)$-condition `IsClosureLentile`. -/
theorem not_isClosureLentile_sierpinskiEmptyToSingleEdgeHom :
    ¬ sierpinskiEmptyToSingleEdgeHom.IsClosureLentile := by
  intro hcl
  obtain ⟨Q, hQ, -⟩ := hcl false true ⟨{true}, isOpen_singleton_true_sierpinski⟩ rfl rfl
  exact hQ

/-- `Plot.sierpinskiEmptyToSingleEdgeHom` is not lentile. -/
theorem not_isLentile_sierpinskiEmptyToSingleEdgeHom :
    ¬ sierpinskiEmptyToSingleEdgeHom.IsLentile := fun hl ↦
  not_isClosureLentile_sierpinskiEmptyToSingleEdgeHom
    (PlotHom.isLentile_iff_isUpLentile_and_isClosureLentile.mp hl).2

end Plot

namespace PlotHom

/-- (Lentile homeomorphism) Induced flat plot map associated with a homeomorphism `e : S ≃ₜ T`
preserving one-step transitions. -/
def ofHomeomorph {S T : TransitionStructure.{u}} [TopologicalSpace S] [TopologicalSpace T]
    (e : S ≃ₜ T) (he : ∀ ⦃P Q : S⦄, (P, Q) ∈ S.rel → (e P, e Q) ∈ T.rel) :
    PlotHom (Plot.flat S) (Plot.flat T) :=
  ofFlat ⟨e, he⟩ e.continuous

@[simp]
theorem ofHomeomorph_spaceMap_apply {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] (e : S ≃ₜ T)
    (he : ∀ ⦃P Q : S⦄, (P, Q) ∈ S.rel → (e P, e Q) ∈ T.rel) (P : S) :
    (ofHomeomorph e he).spaceMap P = e P :=
  rfl

@[simp]
theorem ofHomeomorph_nodeMap_apply {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] (e : S ≃ₜ T)
    (he : ∀ ⦃P Q : S⦄, (P, Q) ∈ S.rel → (e P, e Q) ∈ T.rel) (P : S) :
    (ofHomeomorph e he).nodeMap P = e P :=
  rfl

/-- (Lentile homeomorphism) If a homeomorphism `e : S ≃ₜ T` and its inverse `e.symm` both preserve
one-step transitions between flat plots, then the forward plot map `ofHomeomorph e he` is lentile.
-/
theorem isLentile_ofHomeomorph {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] (e : S ≃ₜ T)
    (he : ∀ ⦃P Q : S⦄, (P, Q) ∈ S.rel → (e P, e Q) ∈ T.rel)
    (hesymm : ∀ ⦃R W : T⦄, (R, W) ∈ T.rel → (e.symm R, e.symm W) ∈ S.rel) :
    (ofHomeomorph e he).IsLentile := by
  refine isLentile_of_isSimulation
    (TransitionHom.isSimulation_iff.mpr fun (P : S) (R : T) hPR ↦ ?_)
  refine ⟨e.symm R, ?_, e.apply_symm_apply R⟩
  have hPR' : (e P, R) ∈ T.rel := hPR
  have hmem : (e.symm (e P), e.symm R) ∈ S.rel := hesymm hPR'
  rwa [e.symm_apply_apply] at hmem

/-- (Lentile homeomorphism) Symmetric partner: under the same hypotheses, the inverse plot map
`ofHomeomorph e.symm hesymm` is also lentile. -/
theorem isLentile_ofHomeomorph_symm {S T : TransitionStructure.{u}} [TopologicalSpace S]
    [TopologicalSpace T] (e : S ≃ₜ T)
    (he : ∀ ⦃P Q : S⦄, (P, Q) ∈ S.rel → (e P, e Q) ∈ T.rel)
    (hesymm : ∀ ⦃R W : T⦄, (R, W) ∈ T.rel → (e.symm R, e.symm W) ∈ S.rel) :
    (ofHomeomorph e.symm hesymm).IsLentile :=
  isLentile_ofHomeomorph e.symm hesymm (by simpa using he)

end PlotHom

namespace Plot

/-- (Non-simulation surjective lentile map) One-node self-loop plot over the one-point space
`TopCat.of PUnit`. -/
def oneNodeLoopPlot : Plot.{0} where
  nodes := ⟨PUnit, {(PUnit.unit, PUnit.unit)}⟩
  space := TopCat.of PUnit
  val := id

/-- `Plot.oneNodeLoopPlot` has a surjective valuation. -/
theorem isSurjective_oneNodeLoopPlot : oneNodeLoopPlot.IsSurjective :=
  Function.surjective_id

/-- (Non-simulation surjective lentile map) Two-node plot on `Bool` with transitions
`(false, false)` and `(false, true)` valued over `TopCat.of PUnit`. -/
def twoNodeBranchOverUnitPlot : Plot.{0} where
  nodes := ⟨Bool, {(false, false), (false, true)}⟩
  space := TopCat.of PUnit
  val _ := PUnit.unit

/-- `Plot.twoNodeBranchOverUnitPlot` has a surjective valuation. -/
theorem isSurjective_twoNodeBranchOverUnitPlot : twoNodeBranchOverUnitPlot.IsSurjective :=
  fun ⟨⟩ ↦ ⟨false, rfl⟩

/-- Plot map from `Plot.oneNodeLoopPlot` to `Plot.twoNodeBranchOverUnitPlot` sending the unique
source node to `false` over `ContinuousMap.id (TopCat.of PUnit)`. -/
def oneNodeToTwoNodeHom : PlotHom oneNodeLoopPlot twoNodeBranchOverUnitPlot where
  spaceMap := ContinuousMap.id (TopCat.of PUnit)
  nodeMap :=
    { toFun := fun _ ↦ false
      map_rel' := fun _ _ _ ↦ Or.inl rfl }
  comm' _ := rfl

/-- `Plot.oneNodeToTwoNodeHom` satisfies `IsUpLentile`. -/
theorem isUpLentile_oneNodeToTwoNodeHom : oneNodeToTwoNodeHom.IsUpLentile :=
  fun _ _ _ ↦ ⟨PUnit.unit, Set.mem_singleton _, TopologicalSpace.specLe_refl PUnit.unit⟩

/-- `Plot.oneNodeToTwoNodeHom` satisfies `IsClosureLentile`. -/
theorem isClosureLentile_oneNodeToTwoNodeHom : oneNodeToTwoNodeHom.IsClosureLentile :=
  fun _ _ _ _ hRV ↦ ⟨PUnit.unit, Set.mem_singleton _, hRV⟩

/-- `Plot.oneNodeToTwoNodeHom` is lentile. -/
theorem isLentile_oneNodeToTwoNodeHom : oneNodeToTwoNodeHom.IsLentile :=
  PlotHom.isLentile_iff_isUpLentile_and_isClosureLentile.mpr
    ⟨isUpLentile_oneNodeToTwoNodeHom, isClosureLentile_oneNodeToTwoNodeHom⟩

/-- Despite being lentile between plots with surjective valuations, `Plot.oneNodeToTwoNodeHom` does
not have a discrete simulation as its node map. -/
theorem not_isSimulation_oneNodeToTwoNodeHom :
    ¬ oneNodeToTwoNodeHom.nodeMap.IsSimulation := by
  rw [TransitionHom.isSimulation_iff]
  intro hsim
  obtain ⟨_, -, hQ⟩ := hsim PUnit.unit true (Or.inr rfl)
  cases hQ

end Plot

end LentileExamples

end Papers.arxiv_2604_14031
