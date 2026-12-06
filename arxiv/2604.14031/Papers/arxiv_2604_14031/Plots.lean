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

public import PaperLib.Order.Frame.Subframe
public import Mathlib.Order.PrimeIdeal
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2604_14031.Beds
public import Papers.arxiv_2604_14031.Transitions

/-!
# Topologically Valued Transition Structures (Plots), Lentile Morphisms, and Lifted Topology Beds

This module formalizes the core theory of Section 2 of Matthew Collinson, *Topologically valued
transition structures* (`arXiv:2604.14031v1`):
- The discrete power-set bed `TransitionStructure.powerSetBed` associated with a transition
  structure, bundling `TransitionStructure.boxOp` as an `InfTopHom` and `TransitionStructure.diaOp`
  as a monotone companion `OrderHom`.
- Topologically valued transition structures (`Plot`), valuation surjectivity (`Plot.IsSurjective`
  and `SurjPlot`), flat plots (`Plot.flat`), canonical Boolean modal plots on prime filters with the
  Stone topology (`BooleanAlgebra.canonicalPlot`), Sierpinski two-point flat plots on `Bool`
  (`Plot.sierpinskiSingleEdgePlot` and `Plot.sierpinskiSpecPlot`), and order-based plots on `ℕ` in
  `ℝ` and on `ℝ` (`Plot.natInRealPlot` and `Plot.realOrderPlot`).
- Plot morphisms (`PlotHom`), the category `Plot`, the lentile condition (`PlotHom.IsLentile`) and
  its decomposition into specialization-lifting (`PlotHom.IsUpLentile`) and open-neighborhood
  lifting (`PlotHom.IsClosureLentile`), the open-preimage diamond characterization of
  `PlotHom.IsClosureLentile`, the categories of plots with lentile morphisms (`PlotL`, `SurjPlotL`),
  and fibre categories over a fixed topological space (`PlotFibre`, `PlotLFibre`).
- Lifting of the discrete power-set operators along the valuation preimage frame homomorphism
  `Plot.valPreimageFrameHom` via `FrameHom.rightAdjoint` to produce `Plot.boxLift`, `Plot.diaLift`,
  the enriched open-set bed `Plot.opensBed`, and the lax bed morphism `Plot.valPreimageBedHom`,
  together with the characterization `S.diaLift ⊥ = ⊥ ↔ DenseRange S.val` and lax preimage
  compatibilities along plot and lentile maps.

## Main declarations

- `TransitionStructure.boxInfTopHom`, `TransitionStructure.diaOrderHom`,
  `TransitionStructure.powerSetBed`: discrete power-set bed $\mathcal{P}(\mathbb{S})$ of a
  transition structure.
- `Plot`, `Plot.IsSurjective`, `SurjPlot`, `Plot.flat`, `BooleanAlgebra.canonicalPlot`,
  `Plot.sierpinskiTopology`, `Plot.sierpinskiSingleEdgePlot`, `Plot.sierpinskiSpecPlot`,
  `Plot.natInRealPlot`, `Plot.realOrderPlot`: topologically valued transition structures, valuation
  surjectivity, and canonical/topological examples.
- `PlotHom`, `Plot.instCategory`, `PlotHom.IsLentile`, `PlotHom.IsUpLentile`,
  `PlotHom.IsClosureLentile`, `PlotHom.isLentile_iff_isUpLentile_and_isClosureLentile`,
  `PlotHom.isClosureLentile_iff_preimage_diaOp_val_preimage`: plot morphisms, lentile
  decomposition, and open-preimage diamond characterization.
- `PlotL`, `PlotLHom`, `PlotL.instCategory`, `plotLToPlot`, `SurjPlotL`, `SurjPlotL.instCategory`,
  `surjPlotLToPlotL`, `PlotFibre`, `PlotLFibre`: lentile categories, surjective specialization, and
  spatial fibre categories.
- `Plot.valPreimageFrameHom`, `Plot.boxLift`, `Plot.diaLift`, `Plot.le_boxLift_iff`,
  `Plot.le_diaLift_iff`, `Plot.opensBed`, `Plot.valPreimageBedHom`,
  `Plot.diaLift_bot_eq_bot_iff_denseRange`, `Plot.IsSurjective.diaLift_bot`,
  `PlotHom.comap_boxLift_le`, `PlotHom.IsClosureLentile.comap_diaLift_le`,
  `PlotHom.IsLentile.comap_diaLift_le`: lifted modal operators, induced bed structure on
  $\mathcal{O}S$, and lax preimage comparisons.

## Source correspondence

- `Topsy-paper.tex` (`arXiv:2604.14031v1`, Section 2):
  - Section 2.1, Definition of topologically valued transition structures / plots and Examples
    (1)–(4) (lines 449–549): `Plot`, `Plot.IsSurjective`, `SurjPlot`, `Plot.flat`,
    `Plot.isSurjective_flat`, `BooleanAlgebra.basicStoneSet`, `BooleanAlgebra.stoneTopology`,
    `BooleanAlgebra.canonicalTransitionStructure`, `BooleanAlgebra.canonicalPlot`,
    `BooleanAlgebra.isOpen_basicStoneSet`, `BooleanAlgebra.isSurjective_canonicalPlot`,
    `Plot.sierpinskiTopology`, `Plot.isOpen_singleton_true_sierpinski`,
    `Plot.not_isOpen_singleton_false_sierpinski`, `Plot.specLe_sierpinskiTopology_iff`,
    `Plot.sierpinskiSingleEdgePlot`, `Plot.sierpinskiSpecPlot`,
    `TransitionStructure.ofPreorder`, `Plot.natInRealPlot`, `Plot.not_isSurjective_natInRealPlot`,
    `Plot.realOrderPlot`, `Plot.isSurjective_realOrderPlot`.
  - Section 2.2, `item-220-c`, Definitions of `Plot`, lentile maps, `PlotL`, Lemma `item-220-g`,
    and fibre remarks (lines 560–691, 789–808): `PlotHom`, `Plot.instCategory`,
    `PlotHom.IsLentile`, `PlotHom.IsUpLentile`, `PlotHom.IsClosureLentile`,
    `PlotHom.isLentile_iff_isUpLentile_and_isClosureLentile`,
    `PlotHom.isClosureLentile_iff_preimage_diaOp_val_preimage`, `PlotHom.isLentile_id`,
    `PlotHom.IsLentile.comp`, `PlotL`, `PlotLHom`, `PlotL.instCategory`, `plotLToPlot`,
    `SurjPlotL`, `SurjPlotL.instCategory`, `surjPlotLToPlotL`, `PlotFibre`, `PlotFibreHom`,
    `plotFibreToPlot`, `PlotLFibre`, `PlotLFibreHom`, `plotLFibreToPlotL`.
  - Section 2.3 (`subsec2.3`), Definition `item-220-i` and Theorem `item-220-j` (lines 809–870):
    `TransitionStructure.boxInfTopHom`, `TransitionStructure.diaOrderHom`,
    `TransitionStructure.powerSetBed`, `Plot.valPreimageFrameHom`, `Plot.boxLift`, `Plot.diaLift`,
    `Plot.le_boxLift_iff`, `Plot.le_diaLift_iff`, `Plot.val_preimage_boxLift_subset`,
    `Plot.val_preimage_diaLift_subset`, `Plot.opensBed`, `Plot.valPreimageBedHom`,
    `Plot.diaLift_bot_eq_bot_iff_denseRange`, `Plot.IsSurjective.diaLift_bot`,
    `Plot.natInRealPlot_diaLift_bot_ne_bot`, `PlotHom.comap_boxLift_le`,
    `PlotHom.IsClosureLentile.comap_diaLift_le`, `PlotHom.IsLentile.comap_diaLift_le`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2604_14031

/-! ### Power-set bed of a discrete transition structure -/

section PowerSetBed

universe u

namespace TransitionStructure

/-- The discrete necessity operator `S.boxOp` bundled as a meet-and-top homomorphism
`InfTopHom (Set S) (Set S)`. -/
def boxInfTopHom (S : TransitionStructure.{u}) : InfTopHom (Set S) (Set S) where
  toFun := S.boxOp
  map_inf' := S.boxOp_inter
  map_top' := S.boxOp_univ

/-- Definitional expansion of `TransitionStructure.boxInfTopHom` on underlying functions. -/
lemma boxInfTopHom_def (S : TransitionStructure.{u}) :
    ⇑S.boxInfTopHom = S.boxOp :=
  rfl

@[simp, grind =]
theorem boxInfTopHom_apply (S : TransitionStructure.{u}) (E : Set S) :
    S.boxInfTopHom E = S.boxOp E :=
  rfl

/-- The discrete possibility operator `S.diaOp` bundled as a monotone map `Set S →o Set S`. -/
def diaOrderHom (S : TransitionStructure.{u}) : Set S →o Set S where
  toFun := S.diaOp
  monotone' := S.diaOp_mono

/-- Definitional expansion of `TransitionStructure.diaOrderHom` on underlying functions. -/
lemma diaOrderHom_def (S : TransitionStructure.{u}) :
    ⇑S.diaOrderHom = S.diaOp :=
  rfl

@[simp, grind =]
theorem diaOrderHom_apply (S : TransitionStructure.{u}) (E : Set S) :
    S.diaOrderHom E = S.diaOp E :=
  rfl

/-- The enriched power-set frame (*bed*) $\mathcal{P}(\mathbb{S})$ of a discrete transition
structure `S`, furnished with `S.boxInfTopHom` and `S.diaOrderHom`. -/
def powerSetBed (S : TransitionStructure.{u}) : Bed.{u} where
  carrier := Set S
  box := S.boxInfTopHom
  dia := S.diaOrderHom
  companion := S.boxOp_inter_diaOp_subset

/-- Structural unfolding equation for `TransitionStructure.powerSetBed`. -/
lemma powerSetBed_def (S : TransitionStructure.{u}) :
    S.powerSetBed =
      { carrier := Set S
        box := S.boxInfTopHom
        dia := S.diaOrderHom
        companion := S.boxOp_inter_diaOp_subset } :=
  rfl

theorem powerSetBed_carrier (S : TransitionStructure.{u}) :
    (S.powerSetBed : Type u) = Set S :=
  rfl

@[simp]
theorem powerSetBed_box_apply (S : TransitionStructure.{u}) (E : S.powerSetBed) :
    S.powerSetBed.box E = S.boxOp E :=
  rfl

@[simp]
theorem powerSetBed_dia_apply (S : TransitionStructure.{u}) (E : S.powerSetBed) :
    S.powerSetBed.dia E = S.diaOp E :=
  rfl

/-- The transition structure on a preordered type `P` whose transitions `(x, y)` are given by
`x ≤ y`. -/
def ofPreorder (P : Type u) [Preorder P] : TransitionStructure.{u} where
  carrier := P
  rel := {pq | pq.1 ≤ pq.2}

/-- Definitional expansion of `TransitionStructure.ofPreorder`. -/
lemma ofPreorder_def (P : Type u) [Preorder P] :
    ofPreorder P = ⟨P, {pq | pq.1 ≤ pq.2}⟩ :=
  rfl

theorem ofPreorder_carrier (P : Type u) [Preorder P] :
    (ofPreorder P : Type u) = P :=
  rfl

@[simp, grind =]
theorem mem_ofPreorder_rel_iff {P : Type u} [Preorder P] {x y : P} :
    (x, y) ∈ (ofPreorder P).rel ↔ x ≤ y :=
  Iff.rfl

end TransitionStructure

end PowerSetBed

/-! ### Topologically valued transition structures (plots) and examples -/

section PlotsAndExamples

universe u

/-- A topologically valued transition structure (*plot*) $\mathfrak{S} = (\mathbb{S}, \sigma, S)$
consists of a discrete transition structure `nodes`, a value topological space `space`, and a
valuation map `val : nodes → space`. -/
structure Plot : Type (u + 1) where
  /-- The underlying discrete transition structure of nodes. -/
  nodes : TransitionStructure.{u}
  /-- The value topological space. -/
  space : TopCat.{u}
  /-- The valuation function assigning spatial values to transition nodes. -/
  val : nodes → space

namespace Plot

/-- Default one-point empty-relation plot. -/
instance instInhabited : Inhabited Plot.{u} :=
  ⟨⟨default, TopCat.of PUnit, fun _ ↦ PUnit.unit⟩⟩

/-- A plot `S` has a *surjective* valuation if `S.val : S.nodes → S.space` is surjective. -/
def IsSurjective (S : Plot.{u}) : Prop :=
  Function.Surjective S.val

/-- Definitional expansion of `Plot.IsSurjective`. -/
lemma isSurjective_def (S : Plot.{u}) :
    S.IsSurjective = Function.Surjective S.val :=
  rfl

@[simp, grind =]
theorem isSurjective_iff {S : Plot.{u}} :
    S.IsSurjective ↔ Function.Surjective S.val :=
  Iff.rfl

/-- The *flat* plot associated with a transition structure `S` whose carrier is equipped with a
topology, having `TopCat.of S` as value space and `id` as valuation. -/
def flat (S : TransitionStructure.{u}) [TopologicalSpace S] : Plot.{u} where
  nodes := S
  space := TopCat.of S
  val := id

theorem flat_nodes (S : TransitionStructure.{u}) [TopologicalSpace S] :
    (flat S).nodes = S :=
  rfl

theorem flat_space (S : TransitionStructure.{u}) [TopologicalSpace S] :
    (flat S).space = TopCat.of S :=
  rfl

@[simp]
theorem flat_val (S : TransitionStructure.{u}) [TopologicalSpace S] :
    (flat S).val = id :=
  rfl

/-- Every flat plot has a surjective valuation. -/
theorem isSurjective_flat (S : TransitionStructure.{u}) [TopologicalSpace S] :
    (flat S).IsSurjective :=
  Function.surjective_id

end Plot

/-- A plot equipped with a proof that its valuation map `val : nodes → space` is surjective. -/
structure SurjPlot : Type (u + 1) extends Plot.{u} where
  /-- Surjectivity of the valuation map of the underlying plot. -/
  isSurjective : toPlot.IsSurjective

namespace SurjPlot

/-- Default one-point surjective plot. -/
instance instInhabited : Inhabited SurjPlot.{u} :=
  ⟨⟨Plot.flat ⟨PUnit, ∅⟩, Plot.isSurjective_flat ⟨PUnit, ∅⟩⟩⟩

end SurjPlot

namespace BooleanAlgebra

/-- Basic Stone sub-basic open set $O_b = \{P \in \mathrm{spec}(B) \mid b \in P\}$ of prime filters
on a Boolean algebra `B` containing `b`. -/
def basicStoneSet {B : Type u} [BooleanAlgebra B] (b : B) :
    Set {P : Order.PFilter B // Order.PFilter.IsPrime P} :=
  {P | b ∈ P.1}

/-- Definitional expansion of `BooleanAlgebra.basicStoneSet`. -/
lemma basicStoneSet_def {B : Type u} [BooleanAlgebra B] (b : B) :
    basicStoneSet b = {P : {P : Order.PFilter B // Order.PFilter.IsPrime P} | b ∈ P.1} :=
  rfl

@[simp, grind =]
theorem mem_basicStoneSet_iff {B : Type u} [BooleanAlgebra B] {b : B}
    {P : {P : Order.PFilter B // Order.PFilter.IsPrime P}} :
    P ∈ basicStoneSet b ↔ b ∈ P.1 :=
  Iff.rfl

/-- The Stone topology on prime filters `{P : Order.PFilter B // Order.PFilter.IsPrime P}` of a
Boolean algebra `B`, generated by `{basicStoneSet b | b : B}`. -/
@[instance_reducible]
def stoneTopology (B : Type u) [BooleanAlgebra B] :
    TopologicalSpace {P : Order.PFilter B // Order.PFilter.IsPrime P} :=
  TopologicalSpace.generateFrom (Set.range fun b : B ↦ {P | b ∈ P.1})

attribute [scoped instance] stoneTopology

/-- Every basic Stone set $O_b = \{P \mid b \in P\}$ is open in `BooleanAlgebra.stoneTopology B`. -/
theorem isOpen_basicStoneSet {B : Type u} [BooleanAlgebra B] (b : B) :
    IsOpen (basicStoneSet b) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨b, rfl⟩

/-- The canonical modal transition structure on prime filters of a Boolean algebra `B` equipped
with a unary operator `box : B → B`, with `(P, Q) ∈ rel` iff `∀ b : B, box b ∈ P → b ∈ Q`. -/
def canonicalTransitionStructure (B : Type u) [BooleanAlgebra B] (box : B → B) :
    TransitionStructure.{u} where
  carrier := {P : Order.PFilter B // Order.PFilter.IsPrime P}
  rel := {PQ | ∀ b : B, box b ∈ PQ.1.1 → b ∈ PQ.2.1}

@[simp, grind =]
theorem mem_canonicalTransitionStructure_rel_iff {B : Type u} [BooleanAlgebra B] {box : B → B}
    {P Q : canonicalTransitionStructure B box} :
    (P, Q) ∈ (canonicalTransitionStructure B box).rel ↔ ∀ b : B, box b ∈ P.1 → b ∈ Q.1 :=
  Iff.rfl

/-- The canonical flat plot on prime filters `{P : Order.PFilter B // Order.PFilter.IsPrime P}` of
a Boolean algebra `B` with unary operator `box : B → B`, endowed with the Stone topology. -/
def canonicalPlot (B : Type u) [BooleanAlgebra B] (box : B → B) : Plot.{u} :=
  @Plot.flat (canonicalTransitionStructure B box) (stoneTopology B)

/-- The canonical Boolean modal plot is flat and therefore has a surjective valuation. -/
theorem isSurjective_canonicalPlot (B : Type u) [BooleanAlgebra B] (box : B → B) :
    (canonicalPlot B box).IsSurjective :=
  @Plot.isSurjective_flat (canonicalTransitionStructure B box) (stoneTopology B)

end BooleanAlgebra

namespace Plot

/-- The Sierpinski topology on `Bool`, induced from `Prop`'s `sierpinskiSpace` along `(· = true)`,
in which `{true}` is open and `{false}` is not open. -/
@[instance_reducible]
def sierpinskiTopology : TopologicalSpace Bool :=
  sierpinskiSpace.induced (· = true)

/-- Definitional expansion of `Plot.sierpinskiTopology`. -/
lemma sierpinskiTopology_def :
    sierpinskiTopology = sierpinskiSpace.induced (· = true) :=
  rfl

/-- `Plot.sierpinskiTopology` equals `TopologicalSpace.generateFrom {{true}}`. -/
theorem sierpinskiTopology_eq_generateFrom :
    sierpinskiTopology = TopologicalSpace.generateFrom {{true}} := by
  rw [sierpinskiTopology_def, sierpinskiSpace, induced_generateFrom_eq]
  congr 1
  ext b
  simp

/-- Characterization of open sets in `Plot.sierpinskiTopology` by upward closure (`false ∈ U →
true ∈ U`). -/
theorem isOpen_sierpinskiTopology_iff_imp {U : Set Bool} :
    IsOpen[sierpinskiTopology] U ↔ (false ∈ U → true ∈ U) := by
  rw [sierpinskiTopology_eq_generateFrom]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | basic V hV =>
      rw [Set.mem_singleton_iff] at hV
      subst hV
      intro hf
      cases hf
    | univ => exact fun _ ↦ trivial
    | inter U₁ U₂ _ _ ih₁ ih₂ => exact fun ⟨hf₁, hf₂⟩ ↦ ⟨ih₁ hf₁, ih₂ hf₂⟩
    | sUnion 𝒰 _ ih =>
      rintro ⟨V, hV, hfV⟩
      exact ⟨V, hV, ih V hV hfV⟩
  · by_cases hf : false ∈ U
    · have ht : true ∈ U := h hf
      have hU : U = Set.univ := by
        ext b
        cases b <;> simp [hf, ht]
      rw [hU]
      exact @isOpen_univ Bool (TopologicalSpace.generateFrom {{true}})
    · by_cases ht : true ∈ U
      · have hU : U = {true} := by
          ext b
          cases b <;> simp [hf, ht]
        rw [hU]
        exact TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton {true})
      · have hU : U = ∅ := by
          ext b
          cases b <;> simp [hf, ht]
        rw [hU]
        exact @isOpen_empty Bool (TopologicalSpace.generateFrom {{true}})

/-- Explicit three-open-set characterization of `Plot.sierpinskiTopology`: the open subsets of
`Bool` are `∅`, `{true}`, and `Set.univ`. -/
theorem isOpen_sierpinskiTopology_iff {U : Set Bool} :
    IsOpen[sierpinskiTopology] U ↔ U = ∅ ∨ U = {true} ∨ U = Set.univ := by
  rw [isOpen_sierpinskiTopology_iff_imp]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hf : false ∈ U
    · have ht : true ∈ U := h hf
      refine Or.inr (Or.inr ?_)
      ext b
      cases b <;> simp [hf, ht]
    · by_cases ht : true ∈ U
      · refine Or.inr (Or.inl ?_)
        ext b
        cases b <;> simp [hf, ht]
      · refine Or.inl ?_
        ext b
        cases b <;> simp [hf, ht]
  · rintro (rfl | rfl | rfl) <;> simp

/-- In `Plot.sierpinskiTopology` on `Bool`, `{true}` is open. -/
theorem isOpen_singleton_true_sierpinski :
    IsOpen[sierpinskiTopology] ({true} : Set Bool) :=
  isOpen_sierpinskiTopology_iff.mpr (Or.inr (Or.inl rfl))

/-- In `Plot.sierpinskiTopology` on `Bool`, `{false}` is not open. -/
theorem not_isOpen_singleton_false_sierpinski :
    ¬ IsOpen[sierpinskiTopology] ({false} : Set Bool) := by
  rw [isOpen_sierpinskiTopology_iff_imp]
  simp

/-- Specialization order on `Bool` under `Plot.sierpinskiTopology` coincides with implication
`x = true → y = true`. -/
theorem specLe_sierpinskiTopology_iff_imp {x y : Bool} :
    @TopologicalSpace.SpecLe Bool sierpinskiTopology x y ↔ (x = true → y = true) := by
  let _ : TopologicalSpace Bool := sierpinskiTopology
  rw [TopologicalSpace.specLe_iff_forall_isOpen]
  refine ⟨fun h hx ↦ ?_, fun h U hU hxU ↦ ?_⟩
  · subst hx
    exact Set.mem_singleton_iff.mp (h {true} isOpen_singleton_true_sierpinski rfl)
  · cases x with
    | false =>
      cases y with
      | false => exact hxU
      | true => exact (isOpen_sierpinskiTopology_iff_imp.mp hU) hxU
    | true =>
      have hy : y = true := h rfl
      subst hy
      exact hxU

/-- Specialization order on `Bool` under `Plot.sierpinskiTopology` coincides with the standard
order `x ≤ y` on `Bool`. -/
theorem specLe_sierpinskiTopology_iff {x y : Bool} :
    @TopologicalSpace.SpecLe Bool sierpinskiTopology x y ↔ x ≤ y := by
  rw [specLe_sierpinskiTopology_iff_imp]
  cases x <;> cases y <;> decide

/-- Flat plot on `Bool` with `Plot.sierpinskiTopology` and the single strict transition
`(false, true)`. -/
def sierpinskiSingleEdgePlot : Plot.{0} :=
  @flat ⟨Bool, {(false, true)}⟩ sierpinskiTopology

/-- `Plot.sierpinskiSingleEdgePlot` has a surjective valuation. -/
theorem isSurjective_sierpinskiSingleEdgePlot : sierpinskiSingleEdgePlot.IsSurjective :=
  @isSurjective_flat ⟨Bool, {(false, true)}⟩ sierpinskiTopology

/-- Flat plot on `Bool` with `Plot.sierpinskiTopology` whose transition relation is literally the
specialization order `TopologicalSpace.SpecLe`. -/
def sierpinskiSpecPlot : Plot.{0} :=
  @flat ⟨Bool, {xy | @TopologicalSpace.SpecLe Bool sierpinskiTopology xy.1 xy.2}⟩
    sierpinskiTopology

/-- `Plot.sierpinskiSpecPlot` has a surjective valuation. -/
theorem isSurjective_sierpinskiSpecPlot : sierpinskiSpecPlot.IsSurjective :=
  @isSurjective_flat _ sierpinskiTopology

/-- Plot with node carrier `ℕ` ordered by `≤`, Euclidean value space `ℝ`, and canonical cast
valuation `Nat.cast : ℕ → ℝ`. -/
def natInRealPlot : Plot.{0} where
  nodes := ⟨ℕ, {pq | pq.1 ≤ pq.2}⟩
  space := TopCat.of ℝ
  val := Nat.cast

/-- The natural-number inclusion plot `Plot.natInRealPlot` does not have a surjective valuation. -/
theorem not_isSurjective_natInRealPlot : ¬ natInRealPlot.IsSurjective := by
  rw [isSurjective_iff]
  intro h
  obtain ⟨n : ℕ, hn⟩ := h (-1 : ℝ)
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  change (n : ℝ) = -1 at hn
  linarith

/-- Flat plot on the real numbers `ℝ` with Euclidean topology and transition relation `≤`. -/
def realOrderPlot : Plot.{0} :=
  flat ⟨ℝ, {pq | pq.1 ≤ pq.2}⟩

/-- `Plot.realOrderPlot` is flat and therefore has a surjective valuation. -/
theorem isSurjective_realOrderPlot : realOrderPlot.IsSurjective :=
  isSurjective_flat ⟨ℝ, {pq | pq.1 ≤ pq.2}⟩

end Plot

end PlotsAndExamples

/-! ### Plot morphisms, lentile maps, categories, and spatial fibres -/

section PlotMorphismsAndCategories

universe u

/-- A *plot map* $(\phi, \Phi) : \mathfrak{S} \to \mathfrak{T}$ consists of a continuous map
`spaceMap : C(S.space, T.space)` between value spaces and a transition morphism
`nodeMap : TransitionHom S.nodes T.nodes` satisfying `spaceMap (S.val P) = T.val (nodeMap P)` for
every node `P : S.nodes`. -/
structure PlotHom (S T : Plot.{u}) : Type u where
  /-- The continuous spatial map $\phi : S \to T$. -/
  spaceMap : C(S.space, T.space)
  /-- The discrete transition morphism $\Phi : \mathbb{S} \to \mathbb{T}$. -/
  nodeMap : TransitionHom S.nodes T.nodes
  /-- Commutativity of the valuation square $(\phi \circ \sigma)(P) = (\tau \circ \Phi)(P)$. -/
  comm' : ∀ P : S.nodes, spaceMap (S.val P) = T.val (nodeMap P)

namespace PlotHom

variable {S T U V : Plot.{u}}

/-- Extensionality for plot morphisms: two plot maps are equal iff their spatial and node maps
coincide. -/
@[ext]
theorem ext {f g : PlotHom S T} (hspace : f.spaceMap = g.spaceMap)
    (hnode : f.nodeMap = g.nodeMap) : f = g := by
  cases f
  cases g
  congr

/-- Pointwise valuation commutativity `f.spaceMap (S.val P) = T.val (f.nodeMap P)`. -/
theorem comm (f : PlotHom S T) (P : S.nodes) :
    f.spaceMap (S.val P) = T.val (f.nodeMap P) :=
  f.comm' P

/-- Function-level valuation commutativity `⇑f.spaceMap ∘ S.val = T.val ∘ ⇑f.nodeMap`. -/
theorem comp_val_eq (f : PlotHom S T) :
    ⇑f.spaceMap ∘ S.val = T.val ∘ ⇑f.nodeMap :=
  funext f.comm

/-- Preimage commutativity $\sigma^{-1}(\phi^{-1}(E)) = \Phi^{-1}(\tau^{-1}(E))$ for any subset
$E \subseteq T$. -/
theorem preimage_val_preimage (f : PlotHom S T) (E : Set T.space) :
    S.val ⁻¹' (f.spaceMap ⁻¹' E) = f.nodeMap ⁻¹' (T.val ⁻¹' E) := by
  rw [← Set.preimage_comp, f.comp_val_eq, Set.preimage_comp]

/-- The identity plot morphism on a plot `S`. -/
def id (S : Plot.{u}) : PlotHom S S where
  spaceMap := ContinuousMap.id S.space
  nodeMap := TransitionHom.id S.nodes
  comm' _ := rfl

@[simp]
theorem id_spaceMap (S : Plot.{u}) :
    (PlotHom.id S).spaceMap = ContinuousMap.id S.space :=
  rfl

@[simp]
theorem id_nodeMap (S : Plot.{u}) :
    (PlotHom.id S).nodeMap = TransitionHom.id S.nodes :=
  rfl

/-- Functional composition `g.comp f` of plot morphisms `f : PlotHom S T` and `g : PlotHom T U`. -/
def comp (g : PlotHom T U) (f : PlotHom S T) : PlotHom S U where
  spaceMap := g.spaceMap.comp f.spaceMap
  nodeMap := g.nodeMap.comp f.nodeMap
  comm' P := by
    change g.spaceMap (f.spaceMap (S.val P)) = U.val (g.nodeMap (f.nodeMap P))
    rw [f.comm P, g.comm (f.nodeMap P)]

@[simp]
theorem comp_spaceMap (g : PlotHom T U) (f : PlotHom S T) :
    (g.comp f).spaceMap = g.spaceMap.comp f.spaceMap :=
  rfl

@[simp]
theorem comp_nodeMap (g : PlotHom T U) (f : PlotHom S T) :
    (g.comp f).nodeMap = g.nodeMap.comp f.nodeMap :=
  rfl

@[simp]
theorem id_comp (f : PlotHom S T) : (PlotHom.id T).comp f = f :=
  rfl

@[simp]
theorem comp_id (f : PlotHom S T) : f.comp (PlotHom.id S) = f :=
  rfl

@[simp]
theorem comp_assoc (h : PlotHom U V) (g : PlotHom T U) (f : PlotHom S T) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

end PlotHom

namespace Plot

/-- The category `Plot` of topologically valued transition structures and plot maps. -/
instance instCategory : Category Plot.{u} where
  Hom S T := PlotHom S T
  id := PlotHom.id
  comp f g := g.comp f

@[simp]
theorem id_spaceMap (S : Plot.{u}) :
    (𝟙 S : S ⟶ S).spaceMap = ContinuousMap.id S.space :=
  rfl

@[simp]
theorem id_nodeMap (S : Plot.{u}) :
    (𝟙 S : S ⟶ S).nodeMap = TransitionHom.id S.nodes :=
  rfl

@[simp]
theorem comp_spaceMap {S T U : Plot.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g : S ⟶ U).spaceMap = g.spaceMap.comp f.spaceMap :=
  rfl

@[simp]
theorem comp_nodeMap {S T U : Plot.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g : S ⟶ U).nodeMap = g.nodeMap.comp f.nodeMap :=
  rfl

/-- Unfolding of the categorical identity `𝟙 S` in `Plot` to `PlotHom.id S`. -/
lemma id_eq (S : Plot.{u}) : (𝟙 S : S ⟶ S) = PlotHom.id S :=
  rfl

/-- Unfolding of categorical composition `f ≫ g` in `Plot` to `g.comp f`. -/
lemma comp_eq {S T U : Plot.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g : S ⟶ U) = g.comp f :=
  rfl

end Plot

namespace PlotHom

variable {S T U : Plot.{u}}

/-- A plot map $f = (\phi, \Phi) : \mathfrak{S} \to \mathfrak{T}$ is *lentile* if for every node
$P \in \mathbb{S}$ and transition $\Phi(P) \to R$ in $\mathbb{T}$, the value $\tau(R)$ lies in the
lens closure $((\tau \circ \Phi)[P^{\to}])^{\ell}$. -/
def IsLentile (f : PlotHom S T) : Prop :=
  ∀ (P : S.nodes) (R : T.nodes), (f.nodeMap P, R) ∈ T.nodes.rel →
    T.val R ∈ TopologicalSpace.lensClosure ((T.val ∘ f.nodeMap) '' S.nodes.succ P)

/-- Definitional expansion of `PlotHom.IsLentile`. -/
lemma isLentile_def (f : PlotHom S T) :
    f.IsLentile =
      ∀ (P : S.nodes) (R : T.nodes), (f.nodeMap P, R) ∈ T.nodes.rel →
        T.val R ∈ TopologicalSpace.lensClosure ((T.val ∘ f.nodeMap) '' S.nodes.succ P) :=
  rfl

@[simp, grind =]
theorem isLentile_iff {f : PlotHom S T} :
    f.IsLentile ↔
      ∀ (P : S.nodes) (R : T.nodes), (f.nodeMap P, R) ∈ T.nodes.rel →
        T.val R ∈ TopologicalSpace.lensClosure ((T.val ∘ f.nodeMap) '' S.nodes.succ P) :=
  Iff.rfl

/-- The specialization-lifting condition $(\uparrow)$ for a plot map $f = (\phi, \Phi)$: every
target transition $\Phi(P) \to R$ admits a source transition $P \to Q$ with
$(\phi \circ \sigma)(Q) \sqsubseteq \tau(R)$. -/
def IsUpLentile (f : PlotHom S T) : Prop :=
  ∀ (P : S.nodes) (R : T.nodes), (f.nodeMap P, R) ∈ T.nodes.rel →
    ∃ Q : S.nodes, (P, Q) ∈ S.nodes.rel ∧ TopologicalSpace.SpecLe (f.spaceMap (S.val Q)) (T.val R)

/-- Definitional expansion of `PlotHom.IsUpLentile`. -/
lemma isUpLentile_def (f : PlotHom S T) :
    f.IsUpLentile =
      ∀ (P : S.nodes) (R : T.nodes), (f.nodeMap P, R) ∈ T.nodes.rel →
        ∃ Q : S.nodes, (P, Q) ∈ S.nodes.rel ∧
          TopologicalSpace.SpecLe (f.spaceMap (S.val Q)) (T.val R) :=
  rfl

@[simp, grind =]
theorem isUpLentile_iff {f : PlotHom S T} :
    f.IsUpLentile ↔
      ∀ (P : S.nodes) (R : T.nodes), (f.nodeMap P, R) ∈ T.nodes.rel →
        ∃ Q : S.nodes, (P, Q) ∈ S.nodes.rel ∧
          TopologicalSpace.SpecLe (f.spaceMap (S.val Q)) (T.val R) :=
  Iff.rfl

/-- The topological-closure lifting condition $(-)$ for a plot map $f = (\phi, \Phi)$: for every
target transition $\Phi(P) \to R$ and open neighborhood $V \in \mathcal{O}T$ of $\tau(R)$, there
exists a source transition $P \to Q$ with $(\phi \circ \sigma)(Q) \in V$. -/
def IsClosureLentile (f : PlotHom S T) : Prop :=
  ∀ (P : S.nodes) (R : T.nodes) (V : Opens T.space),
    (f.nodeMap P, R) ∈ T.nodes.rel → T.val R ∈ V →
      ∃ Q : S.nodes, (P, Q) ∈ S.nodes.rel ∧ f.spaceMap (S.val Q) ∈ V

/-- Definitional expansion of `PlotHom.IsClosureLentile`. -/
lemma isClosureLentile_def (f : PlotHom S T) :
    f.IsClosureLentile =
      ∀ (P : S.nodes) (R : T.nodes) (V : Opens T.space),
        (f.nodeMap P, R) ∈ T.nodes.rel → T.val R ∈ V →
          ∃ Q : S.nodes, (P, Q) ∈ S.nodes.rel ∧ f.spaceMap (S.val Q) ∈ V :=
  rfl

@[simp, grind =]
theorem isClosureLentile_iff {f : PlotHom S T} :
    f.IsClosureLentile ↔
      ∀ (P : S.nodes) (R : T.nodes) (V : Opens T.space),
        (f.nodeMap P, R) ∈ T.nodes.rel → T.val R ∈ V →
          ∃ Q : S.nodes, (P, Q) ∈ S.nodes.rel ∧ f.spaceMap (S.val Q) ∈ V :=
  Iff.rfl

/-- Decomposition of lentile plot maps: a plot map is lentile if and only if it satisfies both the
specialization-lifting condition `IsUpLentile` and the open-neighborhood lifting condition
`IsClosureLentile`. -/
theorem isLentile_iff_isUpLentile_and_isClosureLentile {f : PlotHom S T} :
    f.IsLentile ↔ f.IsUpLentile ∧ f.IsClosureLentile := by
  rw [isLentile_iff, isUpLentile_iff, isClosureLentile_iff]
  have himg : ∀ P : S.nodes,
      (T.val ∘ f.nodeMap) '' S.nodes.succ P = (⇑f.spaceMap ∘ S.val) '' S.nodes.succ P := by
    intro P
    rw [f.comp_val_eq]
  refine ⟨fun h ↦ ⟨fun P R hPR ↦ ?_, fun P R V hPR hRV ↦ ?_⟩, fun ⟨hup, hcl⟩ P R hPR ↦ ?_⟩
  · have hmem := h P R hPR
    rw [himg P, TopologicalSpace.mem_lensClosure_iff_specLe_and_forall_isOpen] at hmem
    obtain ⟨_, ⟨Q, hPQ, rfl⟩, hspec⟩ := hmem.1
    exact ⟨Q, TransitionStructure.mem_succ_iff.mp hPQ, hspec⟩
  · have hmem := h P R hPR
    rw [himg P, TopologicalSpace.mem_lensClosure_iff_specLe_and_forall_isOpen] at hmem
    obtain ⟨_, ⟨⟨Q, hPQ, rfl⟩, hQV⟩⟩ := hmem.2 V V.isOpen hRV
    exact ⟨Q, TransitionStructure.mem_succ_iff.mp hPQ, hQV⟩
  · rw [himg P, TopologicalSpace.mem_lensClosure_iff_specLe_and_forall_isOpen]
    refine ⟨?_, fun V hV hRV ↦ ?_⟩
    · obtain ⟨Q, hPQ, hspec⟩ := hup P R hPR
      exact ⟨f.spaceMap (S.val Q), ⟨Q, TransitionStructure.mem_succ_iff.mpr hPQ, rfl⟩, hspec⟩
    · obtain ⟨Q, hPQ, hQV⟩ := hcl P R ⟨V, hV⟩ hPR hRV
      exact ⟨f.spaceMap (S.val Q), ⟨⟨Q, TransitionStructure.mem_succ_iff.mpr hPQ, rfl⟩, hQV⟩⟩

/-- Algebraic characterization of the $(-)$-condition `PlotHom.IsClosureLentile` via commutation of
node preimages with the discrete $\Diamond$-operator on preimages of open sets:
$\Phi^{-1}(\langle\mathbb{T}\rangle(\tau^{-1}(V))) =
\langle\mathbb{S}\rangle(\sigma^{-1}(\phi^{-1}(V)))$ for all $V \in \mathcal{O}T$. -/
theorem isClosureLentile_iff_preimage_diaOp_val_preimage {f : PlotHom S T} :
    f.IsClosureLentile ↔
      ∀ V : Opens T.space,
        f.nodeMap ⁻¹' (T.nodes.diaOp (T.val ⁻¹' (V : Set T.space))) =
          S.nodes.diaOp (S.val ⁻¹' (f.spaceMap ⁻¹' (V : Set T.space))) := by
  rw [isClosureLentile_iff]
  refine ⟨fun h V ↦ Set.Subset.antisymm (fun P hP ↦ ?_) ?_, fun h P R V hPR hRV ↦ ?_⟩
  · obtain ⟨R, hRV, hPR⟩ := TransitionStructure.mem_diaOp_iff.mp hP
    obtain ⟨Q, hPQ, hQV⟩ := h P R V hPR hRV
    exact TransitionStructure.mem_diaOp_iff.mpr ⟨Q, hQV, hPQ⟩
  · rw [f.preimage_val_preimage]
    exact f.nodeMap.diaOp_preimage_subset (T.val ⁻¹' (V : Set T.space))
  · have hmem : P ∈ S.nodes.diaOp (S.val ⁻¹' (f.spaceMap ⁻¹' (V : Set T.space))) := by
      rw [← h V]
      exact TransitionStructure.mem_diaOp_iff.mpr ⟨R, hRV, hPR⟩
    obtain ⟨Q, hQV, hPQ⟩ := TransitionStructure.mem_diaOp_iff.mp hmem
    exact ⟨Q, hPQ, hQV⟩

/-- The identity plot map on any plot satisfies `IsUpLentile`. -/
theorem isUpLentile_id (S : Plot.{u}) : (PlotHom.id S).IsUpLentile :=
  fun _ R hPR ↦ ⟨R, hPR, TopologicalSpace.specLe_refl (S.val R)⟩

/-- `PlotHom.IsUpLentile` is closed under composition of plot maps. -/
theorem IsUpLentile.comp {g : PlotHom T U} {f : PlotHom S T}
    (hg : g.IsUpLentile) (hf : f.IsUpLentile) : (g.comp f).IsUpLentile := by
  intro P W hPW
  obtain ⟨R, hPR, hRW⟩ := hg (f.nodeMap P) W hPW
  obtain ⟨Q, hPQ, hQR⟩ := hf P R hPR
  exact ⟨Q, hPQ, (hQR.map g.spaceMap.continuous).trans hRW⟩

/-- The identity plot map on any plot satisfies `IsClosureLentile`. -/
theorem isClosureLentile_id (S : Plot.{u}) : (PlotHom.id S).IsClosureLentile :=
  fun _ R _ hPR hRV ↦ ⟨R, hPR, hRV⟩

/-- `PlotHom.IsClosureLentile` is closed under composition of plot maps. -/
theorem IsClosureLentile.comp {g : PlotHom T U} {f : PlotHom S T}
    (hg : g.IsClosureLentile) (hf : f.IsClosureLentile) : (g.comp f).IsClosureLentile := by
  intro P W V hPW hWV
  obtain ⟨R, hPR, hRV⟩ := hg (f.nodeMap P) W V hPW hWV
  obtain ⟨Q, hPQ, hQV⟩ := hf P R ⟨g.spaceMap ⁻¹' V, V.isOpen.preimage g.spaceMap.continuous⟩ hPR hRV
  exact ⟨Q, hPQ, hQV⟩

/-- The identity plot map on any plot is lentile. -/
theorem isLentile_id (S : Plot.{u}) : (PlotHom.id S).IsLentile :=
  isLentile_iff_isUpLentile_and_isClosureLentile.mpr ⟨isUpLentile_id S, isClosureLentile_id S⟩

/-- Lentile plot maps are closed under composition. -/
theorem IsLentile.comp {g : PlotHom T U} {f : PlotHom S T}
    (hg : g.IsLentile) (hf : f.IsLentile) : (g.comp f).IsLentile := by
  obtain ⟨hgUp, hgCl⟩ := isLentile_iff_isUpLentile_and_isClosureLentile.mp hg
  obtain ⟨hfUp, hfCl⟩ := isLentile_iff_isUpLentile_and_isClosureLentile.mp hf
  exact isLentile_iff_isUpLentile_and_isClosureLentile.mpr ⟨hgUp.comp hfUp, hgCl.comp hfCl⟩

end PlotHom

/-- Object wrapper for the category `PlotL` of plots equipped with lentile plot maps as morphisms.
-/
structure PlotL : Type (u + 1) where
  /-- The underlying plot. -/
  toPlot : Plot.{u}

namespace PlotL

/-- Default one-point plot in `PlotL`. -/
instance instInhabited : Inhabited PlotL.{u} :=
  ⟨⟨default⟩⟩

end PlotL

/-- Bundled lentile plot morphism between two objects of `PlotL`. -/
structure PlotLHom (S T : PlotL.{u}) : Type u where
  /-- The underlying plot morphism. -/
  toPlotHom : PlotHom S.toPlot T.toPlot
  /-- Proof that `toPlotHom` satisfies the lentile property. -/
  isLentile : toPlotHom.IsLentile

namespace PlotLHom

variable {S T U V : PlotL.{u}}

/-- Extensionality for bundled lentile plot morphisms. -/
@[ext]
theorem ext {f g : PlotLHom S T} (h : f.toPlotHom = g.toPlotHom) : f = g := by
  cases f
  cases g
  congr

/-- Identity lentile plot morphism on `S : PlotL`. -/
def id (S : PlotL.{u}) : PlotLHom S S where
  toPlotHom := PlotHom.id S.toPlot
  isLentile := PlotHom.isLentile_id S.toPlot

@[simp]
theorem id_toPlotHom (S : PlotL.{u}) :
    (PlotLHom.id S).toPlotHom = PlotHom.id S.toPlot :=
  rfl

/-- Composition of bundled lentile plot morphisms. -/
def comp (g : PlotLHom T U) (f : PlotLHom S T) : PlotLHom S U where
  toPlotHom := g.toPlotHom.comp f.toPlotHom
  isLentile := g.isLentile.comp f.isLentile

@[simp]
theorem comp_toPlotHom (g : PlotLHom T U) (f : PlotLHom S T) :
    (g.comp f).toPlotHom = g.toPlotHom.comp f.toPlotHom :=
  rfl

@[simp]
theorem id_comp (f : PlotLHom S T) : (PlotLHom.id T).comp f = f :=
  rfl

@[simp]
theorem comp_id (f : PlotLHom S T) : f.comp (PlotLHom.id S) = f :=
  rfl

@[simp]
theorem comp_assoc (h : PlotLHom U V) (g : PlotLHom T U) (f : PlotLHom S T) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

end PlotLHom

namespace PlotL

/-- Category instance on `PlotL` with lentile plot maps `PlotLHom` as morphisms. -/
instance instCategory : Category PlotL.{u} where
  Hom S T := PlotLHom S T
  id := PlotLHom.id
  comp f g := g.comp f

@[simp]
theorem id_toPlotHom (S : PlotL.{u}) :
    (𝟙 S : S ⟶ S).toPlotHom = 𝟙 S.toPlot :=
  rfl

@[simp]
theorem comp_toPlotHom {S T U : PlotL.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g : S ⟶ U).toPlotHom = (f.toPlotHom ≫ g.toPlotHom : S.toPlot ⟶ U.toPlot) :=
  rfl

end PlotL

/-- Forgetful inclusion functor from `PlotL` into `Plot`. -/
def plotLToPlot : PlotL.{u} ⥤ Plot.{u} where
  obj S := S.toPlot
  map f := f.toPlotHom

/-- `plotLToPlot` is faithful. -/
instance instFaithfulPlotLToPlot : Functor.Faithful plotLToPlot.{u} where
  map_injective h := PlotLHom.ext h

/-- Bundled object of the full subcategory `SurjPlotL` of `PlotL` spanned by plots with surjective
valuations. -/
structure SurjPlotL : Type (u + 1) where
  /-- The underlying object of `PlotL`. -/
  toPlotL : PlotL.{u}
  /-- Surjectivity of the underlying valuation map. -/
  isSurjective : toPlotL.toPlot.IsSurjective

namespace SurjPlotL

/-- Default one-point surjective plot in `SurjPlotL`. -/
instance instInhabited : Inhabited SurjPlotL.{u} :=
  ⟨⟨⟨Plot.flat ⟨PUnit, ∅⟩⟩, Plot.isSurjective_flat ⟨PUnit, ∅⟩⟩⟩

/-- Full subcategory structure on `SurjPlotL` induced from `PlotL`. -/
instance instCategory : Category SurjPlotL.{u} where
  Hom S T := S.toPlotL ⟶ T.toPlotL
  id S := 𝟙 S.toPlotL
  comp f g := f ≫ g

end SurjPlotL

/-- Full and faithful inclusion functor from `SurjPlotL` into `PlotL`. -/
def surjPlotLToPlotL : SurjPlotL.{u} ⥤ PlotL.{u} where
  obj S := S.toPlotL
  map f := f

/-- `surjPlotLToPlotL` is full. -/
instance instFullSurjPlotLToPlotL : Functor.Full surjPlotLToPlotL.{u} where
  map_surjective f := ⟨f, rfl⟩

/-- `surjPlotLToPlotL` is faithful. -/
instance instFaithfulSurjPlotLToPlotL : Functor.Faithful surjPlotLToPlotL.{u} where
  map_injective h := h

/-- An object of the spatial fibre category $\mathbf{Plot}_X$ over a fixed value space
`X : TopCat.{u}`, consisting of a discrete transition structure `nodes` valued in `X`. -/
structure PlotFibre (X : TopCat.{u}) : Type (u + 1) where
  /-- The discrete transition structure of nodes. -/
  nodes : TransitionStructure.{u}
  /-- The valuation map into the fixed base space `X`. -/
  val : nodes → X

namespace PlotFibre

/-- View an object of `PlotFibre X` as a `Plot` with value space `X`. -/
def toPlot {X : TopCat.{u}} (S : PlotFibre X) : Plot.{u} where
  nodes := S.nodes
  space := X
  val := S.val

@[simp]
theorem toPlot_nodes {X : TopCat.{u}} (S : PlotFibre X) :
    S.toPlot.nodes = S.nodes :=
  rfl

@[simp]
theorem toPlot_space {X : TopCat.{u}} (S : PlotFibre X) :
    S.toPlot.space = X :=
  rfl

@[simp]
theorem toPlot_val {X : TopCat.{u}} (S : PlotFibre X) :
    S.toPlot.val = S.val :=
  rfl

end PlotFibre

/-- A morphism in the fibre category $\mathbf{Plot}_X$ over `X`, i.e. a transition morphism
preserving valuations over the identity map `ContinuousMap.id X`. -/
structure PlotFibreHom {X : TopCat.{u}} (S T : PlotFibre X) : Type u where
  /-- The underlying transition morphism on nodes. -/
  nodeMap : TransitionHom S.nodes T.nodes
  /-- Preservation of node valuations (`S.val P = T.val (nodeMap P)`). -/
  comm' : ∀ P : S.nodes, S.val P = T.val (nodeMap P)

namespace PlotFibreHom

variable {X : TopCat.{u}} {S T U V : PlotFibre X}

/-- Extensionality for fibre plot morphisms over `X`. -/
@[ext]
theorem ext {f g : PlotFibreHom S T} (h : f.nodeMap = g.nodeMap) : f = g := by
  cases f
  cases g
  congr

/-- Valuation preservation `S.val P = T.val (f.nodeMap P)` for `f : PlotFibreHom S T`. -/
theorem comm (f : PlotFibreHom S T) (P : S.nodes) :
    S.val P = T.val (f.nodeMap P) :=
  f.comm' P

/-- Embed a fibre morphism `f : PlotFibreHom S T` as a `PlotHom S.toPlot T.toPlot` with spatial
component `ContinuousMap.id X`. -/
def toPlotHom (f : PlotFibreHom S T) : PlotHom S.toPlot T.toPlot where
  spaceMap := ContinuousMap.id X
  nodeMap := f.nodeMap
  comm' := f.comm'

@[simp]
theorem toPlotHom_spaceMap (f : PlotFibreHom S T) :
    f.toPlotHom.spaceMap = ContinuousMap.id X :=
  rfl

@[simp]
theorem toPlotHom_nodeMap (f : PlotFibreHom S T) :
    f.toPlotHom.nodeMap = f.nodeMap :=
  rfl

/-- Identity morphism in `PlotFibre X`. -/
def id (S : PlotFibre X) : PlotFibreHom S S where
  nodeMap := TransitionHom.id S.nodes
  comm' _ := rfl

/-- Composition of morphisms in `PlotFibre X`. -/
def comp (g : PlotFibreHom T U) (f : PlotFibreHom S T) : PlotFibreHom S U where
  nodeMap := g.nodeMap.comp f.nodeMap
  comm' P := (f.comm P).trans (g.comm (f.nodeMap P))

@[simp]
theorem id_toPlotHom (S : PlotFibre X) :
    (PlotFibreHom.id S).toPlotHom = PlotHom.id S.toPlot :=
  rfl

@[simp]
theorem comp_toPlotHom (g : PlotFibreHom T U) (f : PlotFibreHom S T) :
    (g.comp f).toPlotHom = g.toPlotHom.comp f.toPlotHom :=
  rfl

end PlotFibreHom

namespace PlotFibre

/-- Category structure on the $X$-based fibre `PlotFibre X`. -/
instance instCategory (X : TopCat.{u}) : Category (PlotFibre X) where
  Hom S T := PlotFibreHom S T
  id := PlotFibreHom.id
  comp f g := g.comp f

end PlotFibre

/-- Faithful embedding of the fibre category `PlotFibre X` into `Plot`. -/
def plotFibreToPlot (X : TopCat.{u}) : PlotFibre X ⥤ Plot.{u} where
  obj S := S.toPlot
  map f := f.toPlotHom

/-- `plotFibreToPlot X` is faithful. -/
instance instFaithfulPlotFibreToPlot (X : TopCat.{u}) :
    Functor.Faithful (plotFibreToPlot X) where
  map_injective h := PlotFibreHom.ext (congrArg PlotHom.nodeMap h)

/-- An object of the lentile spatial fibre category $\mathbf{PlotL}_X$ over `X : TopCat.{u}`. -/
structure PlotLFibre (X : TopCat.{u}) : Type (u + 1) where
  /-- The underlying object of `PlotFibre X`. -/
  toPlotFibre : PlotFibre X

namespace PlotLFibre

/-- View an object of `PlotLFibre X` as an object of `PlotL`. -/
def toPlotL {X : TopCat.{u}} (S : PlotLFibre X) : PlotL.{u} :=
  ⟨S.toPlotFibre.toPlot⟩

end PlotLFibre

/-- A lentile morphism in the spatial fibre category $\mathbf{PlotL}_X$ over `X`. -/
structure PlotLFibreHom {X : TopCat.{u}} (S T : PlotLFibre X) : Type u where
  /-- The underlying fibre plot morphism over `X`. -/
  toPlotFibreHom : PlotFibreHom S.toPlotFibre T.toPlotFibre
  /-- Proof that the induced plot map is lentile. -/
  isLentile : toPlotFibreHom.toPlotHom.IsLentile

namespace PlotLFibreHom

variable {X : TopCat.{u}} {S T U : PlotLFibre X}

/-- Extensionality for lentile fibre morphisms over `X`. -/
@[ext]
theorem ext {f g : PlotLFibreHom S T} (h : f.toPlotFibreHom = g.toPlotFibreHom) : f = g := by
  cases f
  cases g
  congr

/-- Embed a lentile fibre morphism as a morphism in `PlotL`. -/
def toPlotLHom (f : PlotLFibreHom S T) : PlotLHom S.toPlotL T.toPlotL where
  toPlotHom := f.toPlotFibreHom.toPlotHom
  isLentile := f.isLentile

/-- Identity lentile fibre morphism on `S : PlotLFibre X`. -/
def id (S : PlotLFibre X) : PlotLFibreHom S S where
  toPlotFibreHom := PlotFibreHom.id S.toPlotFibre
  isLentile := PlotHom.isLentile_id S.toPlotFibre.toPlot

/-- Composition of lentile fibre morphisms over `X`. -/
def comp (g : PlotLFibreHom T U) (f : PlotLFibreHom S T) : PlotLFibreHom S U where
  toPlotFibreHom := g.toPlotFibreHom.comp f.toPlotFibreHom
  isLentile := g.isLentile.comp f.isLentile

end PlotLFibreHom

namespace PlotLFibre

/-- Category structure on the lentile $X$-based fibre `PlotLFibre X`. -/
instance instCategory (X : TopCat.{u}) : Category (PlotLFibre X) where
  Hom S T := PlotLFibreHom S T
  id := PlotLFibreHom.id
  comp f g := g.comp f

end PlotLFibre

/-- Faithful embedding of the lentile fibre category `PlotLFibre X` into `PlotL`. -/
def plotLFibreToPlotL (X : TopCat.{u}) : PlotLFibre X ⥤ PlotL.{u} where
  obj S := S.toPlotL
  map f := f.toPlotLHom

/-- `plotLFibreToPlotL X` is faithful. -/
instance instFaithfulPlotLFibreToPlotL (X : TopCat.{u}) :
    Functor.Faithful (plotLFibreToPlotL X) where
  map_injective h :=
    PlotLFibreHom.ext (PlotFibreHom.ext (congrArg PlotHom.nodeMap (congrArg PlotLHom.toPlotHom h)))

end PlotMorphismsAndCategories

/-! ### Enriching the topology of a plot -/

section EnrichingTheTopology

universe u

namespace Plot

/-- The valuation preimage frame homomorphism $\sigma^{\leftarrow} : \mathcal{O}S \to
\mathcal{P}(\mathbb{S})$ sending an open set $U$ to $S.\mathrm{val}^{-1}(U)$. -/
def valPreimageFrameHom (S : Plot.{u}) : FrameHom (Opens S.space) (Set S.nodes) where
  toFun U := S.val ⁻¹' (U : Set S.space)
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' 𝒰 := by
    ext P
    simp [TopologicalSpace.Opens.coe_sSup]

/-- Definitional expansion of `Plot.valPreimageFrameHom` on underlying functions. -/
lemma valPreimageFrameHom_def (S : Plot.{u}) :
    ⇑S.valPreimageFrameHom = fun U : Opens S.space ↦ S.val ⁻¹' (U : Set S.space) :=
  rfl

@[simp, grind =]
theorem valPreimageFrameHom_apply (S : Plot.{u}) (U : Opens S.space) :
    S.valPreimageFrameHom U = S.val ⁻¹' (U : Set S.space) :=
  rfl

/-- The lifted $\Box$-operator $[\sigma] : \mathcal{O}S \to \mathcal{O}S$ on the open-set frame of a
plot `S`, defined via the right adjoint of `S.valPreimageFrameHom` composed with
`S.nodes.boxInfTopHom` and `S.valPreimageFrameHom`. -/
def boxLift (S : Plot.{u}) : InfTopHom (Opens S.space) (Opens S.space) :=
  (S.valPreimageFrameHom.rightAdjoint : InfTopHom (Set S.nodes) (Opens S.space)).comp
    (S.nodes.boxInfTopHom.comp (S.valPreimageFrameHom : InfTopHom (Opens S.space) (Set S.nodes)))

/-- Definitional expansion of `Plot.boxLift`. -/
lemma boxLift_def (S : Plot.{u}) :
    S.boxLift =
      (S.valPreimageFrameHom.rightAdjoint : InfTopHom (Set S.nodes) (Opens S.space)).comp
        (S.nodes.boxInfTopHom.comp
          (S.valPreimageFrameHom : InfTopHom (Opens S.space) (Set S.nodes))) :=
  rfl

/-- Pointwise evaluation formula for `Plot.boxLift` via `FrameHom.rightAdjoint`. -/
theorem boxLift_apply (S : Plot.{u}) (U : Opens S.space) :
    S.boxLift U =
      S.valPreimageFrameHom.rightAdjoint (S.nodes.boxOp (S.val ⁻¹' (U : Set S.space))) :=
  rfl

/-- The lifted $\Diamond$-operator $\langle\sigma\rangle : \mathcal{O}S \to \mathcal{O}S$ on the
open-set frame of a plot `S`, defined via the right adjoint of `S.valPreimageFrameHom` composed with
`S.nodes.diaOrderHom` and `S.valPreimageFrameHom`. -/
def diaLift (S : Plot.{u}) : Opens S.space →o Opens S.space :=
  ((S.valPreimageFrameHom.rightAdjoint : Set S.nodes →o Opens S.space).comp
    S.nodes.diaOrderHom).comp (S.valPreimageFrameHom : Opens S.space →o Set S.nodes)

/-- Definitional expansion of `Plot.diaLift`. -/
lemma diaLift_def (S : Plot.{u}) :
    S.diaLift =
      ((S.valPreimageFrameHom.rightAdjoint : Set S.nodes →o Opens S.space).comp
        S.nodes.diaOrderHom).comp (S.valPreimageFrameHom : Opens S.space →o Set S.nodes) :=
  rfl

/-- Pointwise evaluation formula for `Plot.diaLift` via `FrameHom.rightAdjoint`. -/
theorem diaLift_apply (S : Plot.{u}) (U : Opens S.space) :
    S.diaLift U =
      S.valPreimageFrameHom.rightAdjoint (S.nodes.diaOp (S.val ⁻¹' (U : Set S.space))) :=
  rfl

/-- Universal Galois-connection characterization of `Plot.boxLift`:
$V \le [\sigma](U) \iff \sigma^{-1}(V) \subseteq [\mathbb{S}](\sigma^{-1}(U))$. -/
@[simp]
theorem le_boxLift_iff {S : Plot.{u}} {V U : Opens S.space} :
    V ≤ S.boxLift U ↔ S.val ⁻¹' (V : Set S.space) ⊆ S.nodes.boxOp (S.val ⁻¹' (U : Set S.space)) :=
  S.valPreimageFrameHom.le_rightAdjoint_iff

/-- Universal Galois-connection characterization of `Plot.diaLift`:
$V \le \langle\sigma\rangle(U) \iff
\sigma^{-1}(V) \subseteq \langle\mathbb{S}\rangle(\sigma^{-1}(U))$. -/
@[simp]
theorem le_diaLift_iff {S : Plot.{u}} {V U : Opens S.space} :
    V ≤ S.diaLift U ↔ S.val ⁻¹' (V : Set S.space) ⊆ S.nodes.diaOp (S.val ⁻¹' (U : Set S.space)) :=
  S.valPreimageFrameHom.le_rightAdjoint_iff

/-- Counit inclusion $\sigma^{-1}([\sigma](U)) \subseteq [\mathbb{S}](\sigma^{-1}(U))$ for
`Plot.boxLift`. -/
theorem val_preimage_boxLift_subset (S : Plot.{u}) (U : Opens S.space) :
    S.val ⁻¹' (S.boxLift U : Set S.space) ⊆ S.nodes.boxOp (S.val ⁻¹' (U : Set S.space)) :=
  S.le_boxLift_iff.mp le_rfl

/-- Counit inclusion $\sigma^{-1}(\langle\sigma\rangle(U)) \subseteq
\langle\mathbb{S}\rangle(\sigma^{-1}(U))$ for `Plot.diaLift`. -/
theorem val_preimage_diaLift_subset (S : Plot.{u}) (U : Opens S.space) :
    S.val ⁻¹' (S.diaLift U : Set S.space) ⊆ S.nodes.diaOp (S.val ⁻¹' (U : Set S.space)) :=
  S.le_diaLift_iff.mp le_rfl

/-- Mixed companion law
$[\sigma](U) \cap \langle\sigma\rangle(W) \le \langle\sigma\rangle(U \cap W)$ on the open-set frame
of any plot `S`. -/
theorem boxLift_inf_diaLift_le (S : Plot.{u}) (U W : Opens S.space) :
    S.boxLift U ⊓ S.diaLift W ≤ S.diaLift (U ⊓ W) :=
  S.le_diaLift_iff.mpr <|
    (Set.inter_subset_inter (S.val_preimage_boxLift_subset U)
      (S.val_preimage_diaLift_subset W)).trans (S.nodes.boxOp_inter_diaOp_subset _ _)

/-- The open-set bed $(\mathcal{O}S, [\sigma], \langle\sigma\rangle)$ induced by lifting the
discrete power-set operators of a plot `S` across `S.valPreimageFrameHom`. -/
def opensBed (S : Plot.{u}) : Bed.{u} where
  carrier := Opens S.space
  box := S.boxLift
  dia := S.diaLift
  companion := S.boxLift_inf_diaLift_le

/-- Structural unfolding equation for `Plot.opensBed`. -/
lemma opensBed_def (S : Plot.{u}) :
    S.opensBed =
      { carrier := Opens S.space
        box := S.boxLift
        dia := S.diaLift
        companion := S.boxLift_inf_diaLift_le } :=
  rfl

theorem opensBed_carrier (S : Plot.{u}) :
    (S.opensBed : Type u) = Opens S.space :=
  rfl

@[simp]
theorem opensBed_box (S : Plot.{u}) :
    S.opensBed.box = S.boxLift :=
  rfl

@[simp]
theorem opensBed_dia (S : Plot.{u}) :
    S.opensBed.dia = S.diaLift :=
  rfl

/-- For every plot `S`, the valuation preimage map $\sigma^{\leftarrow} : \mathcal{O}S \to
\mathcal{P}(\mathbb{S})$ is a lax bed morphism from `S.opensBed` to `S.nodes.powerSetBed`. -/
def valPreimageBedHom (S : Plot.{u}) : BedHom S.opensBed S.nodes.powerSetBed where
  toFrameHom := S.valPreimageFrameHom
  map_box_le' := S.val_preimage_boxLift_subset
  map_dia_le' := S.val_preimage_diaLift_subset

/-- Structural unfolding equation for `Plot.valPreimageBedHom`. -/
lemma valPreimageBedHom_def (S : Plot.{u}) :
    S.valPreimageBedHom =
      { toFrameHom := S.valPreimageFrameHom
        map_box_le' := S.val_preimage_boxLift_subset
        map_dia_le' := S.val_preimage_diaLift_subset } :=
  rfl

@[simp]
theorem valPreimageBedHom_toFrameHom (S : Plot.{u}) :
    S.valPreimageBedHom.toFrameHom = S.valPreimageFrameHom :=
  rfl

@[simp]
theorem valPreimageBedHom_apply (S : Plot.{u}) (U : Opens S.space) :
    S.valPreimageBedHom U = S.val ⁻¹' (U : Set S.space) :=
  rfl

/-- The lifted possibility operator preserves bottom (`S.diaLift ⊥ = ⊥`) if and only if the
valuation map `S.val` has dense range in `S.space`. -/
theorem diaLift_bot_eq_bot_iff_denseRange (S : Plot.{u}) :
    S.diaLift ⊥ = ⊥ ↔ DenseRange S.val := by
  rw [DenseRange, dense_iff_inter_open]
  refine ⟨fun hbot U hU hUne ↦ ?_, fun hdense ↦ ?_⟩
  · by_contra hdisj
    have hempty : U ∩ Set.range S.val = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj
    have hpre : S.val ⁻¹' U ⊆ ∅ := by
      intro P hPU
      have hmem : S.val P ∈ U ∩ Set.range S.val := ⟨hPU, P, rfl⟩
      rw [hempty] at hmem
      exact hmem
    have hle : (⟨U, hU⟩ : Opens S.space) ≤ S.diaLift ⊥ := by
      rw [S.le_diaLift_iff, TopologicalSpace.Opens.coe_bot, Set.preimage_empty,
        S.nodes.diaOp_empty]
      exact hpre
    rw [hbot, le_bot_iff] at hle
    have hUeq : U = ∅ := congrArg SetLike.coe hle
    exact hUne.ne_empty hUeq
  · by_contra hne
    have hUne : ((S.diaLift ⊥ : Opens S.space) : Set S.space).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      exact hne (le_bot_iff.mp (SetLike.coe_subset_coe.mp hemp.subset))
    obtain ⟨_, hU, P, hP⟩ := hdense (S.diaLift ⊥) (S.diaLift ⊥).isOpen hUne
    have hmem : P ∈ S.val ⁻¹' (S.diaLift ⊥ : Set S.space) := by
      simpa [hP] using hU
    have hbot : P ∈ (∅ : Set S.nodes) := by
      have hsub := S.val_preimage_diaLift_subset ⊥
      rw [TopologicalSpace.Opens.coe_bot, Set.preimage_empty, S.nodes.diaOp_empty] at hsub
      exact hsub hmem
    exact hbot

/-- Whenever a plot `S` has a surjective valuation, `S.diaLift ⊥ = ⊥`. -/
theorem IsSurjective.diaLift_bot {S : Plot.{u}} (hS : S.IsSurjective) :
    S.diaLift ⊥ = ⊥ :=
  S.diaLift_bot_eq_bot_iff_denseRange.mpr hS.denseRange

/-- Concrete witness that without dense valuation range, `diaLift ⊥` can be strictly larger than
`⊥`: on `Plot.natInRealPlot`, `diaLift ⊥ ≠ ⊥`. -/
theorem natInRealPlot_diaLift_bot_ne_bot :
    natInRealPlot.diaLift ⊥ ≠ ⊥ := by
  intro hbot
  let S0 : Set ℝ := Set.Iio (0 : ℝ)
  have hopen : IsOpen S0 := isOpen_Iio
  let V : Opens natInRealPlot.space := ⟨S0, hopen⟩
  have hle : V ≤ natInRealPlot.diaLift ⊥ := by
    rw [natInRealPlot.le_diaLift_iff]
    intro (n : ℕ) hn
    have hlt : (n : ℝ) < 0 := show (n : ℝ) ∈ S0 from hn
    exact absurd hlt (not_lt.mpr (Nat.cast_nonneg n))
  rw [hbot, le_bot_iff] at hle
  have hmem : ((-1 : ℝ) : natInRealPlot.space) ∈ V := by
    change (-1 : ℝ) < 0
    norm_num
  rw [hle] at hmem
  exact hmem

end Plot

namespace PlotHom

variable {S T : Plot.{u}}

/-- Along every plot map `f : PlotHom S T`, open-set preimage `Opens.comap f.spaceMap` is lax with
respect to `Plot.boxLift`:
$\phi^{-1}([\tau](W)) \le [\sigma](\phi^{-1}(W))$. -/
theorem comap_boxLift_le (f : PlotHom S T) (W : Opens T.space) :
    TopologicalSpace.Opens.comap f.spaceMap (T.boxLift W) ≤
      S.boxLift (TopologicalSpace.Opens.comap f.spaceMap W) := by
  rw [S.le_boxLift_iff]
  change S.val ⁻¹' (f.spaceMap ⁻¹' (T.boxLift W : Set T.space)) ⊆
    S.nodes.boxOp (S.val ⁻¹' (f.spaceMap ⁻¹' (W : Set T.space)))
  rw [f.preimage_val_preimage, f.preimage_val_preimage]
  exact (Set.preimage_mono (T.val_preimage_boxLift_subset W)).trans
    (f.nodeMap.preimage_boxOp_subset _)

/-- Along a plot map `f : PlotHom S T` satisfying `IsClosureLentile`, open-set preimage
`Opens.comap f.spaceMap` is lax with respect to `Plot.diaLift`:
$\phi^{-1}(\langle\tau\rangle(W)) \le \langle\sigma\rangle(\phi^{-1}(W))$. -/
theorem IsClosureLentile.comap_diaLift_le {f : PlotHom S T} (hf : f.IsClosureLentile)
    (W : Opens T.space) :
    TopologicalSpace.Opens.comap f.spaceMap (T.diaLift W) ≤
      S.diaLift (TopologicalSpace.Opens.comap f.spaceMap W) := by
  rw [S.le_diaLift_iff]
  change S.val ⁻¹' (f.spaceMap ⁻¹' (T.diaLift W : Set T.space)) ⊆
    S.nodes.diaOp (S.val ⁻¹' (f.spaceMap ⁻¹' (W : Set T.space)))
  rw [f.preimage_val_preimage,
    ← (isClosureLentile_iff_preimage_diaOp_val_preimage.mp hf) W]
  exact Set.preimage_mono (T.val_preimage_diaLift_subset W)

/-- Along every lentile plot map `f : PlotHom S T`, open-set preimage `Opens.comap f.spaceMap` is
lax with respect to `Plot.diaLift`. -/
theorem IsLentile.comap_diaLift_le {f : PlotHom S T} (hf : f.IsLentile) (W : Opens T.space) :
    TopologicalSpace.Opens.comap f.spaceMap (T.diaLift W) ≤
      S.diaLift (TopologicalSpace.Opens.comap f.spaceMap W) :=
  (isLentile_iff_isUpLentile_and_isClosureLentile.mp hf).2.comap_diaLift_le W

end PlotHom

end EnrichingTheTopology

end Papers.arxiv_2604_14031

