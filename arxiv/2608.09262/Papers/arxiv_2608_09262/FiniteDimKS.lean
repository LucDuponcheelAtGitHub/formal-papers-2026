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

public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra
public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra.Subspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.BooleanAlgebra
public import Papers.arxiv_2608_09262.CoreTheory

import PaperLib.Order.BooleanAlgebra.Atomic
import Mathlib.Data.Finset.Grade

/-!
# Finite-Dimensional Partial Boolean Algebras, Certainty Models, and KS Property

This module formalizes §§8–10 of `arXiv:2608.09262v1` (*Quantum uncertainty in a macroscopic
domain* by Othman Q. Malhas and Bacim Alali) using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Atomic and `n`-dimensional partial Boolean algebras (§8)**: atom characterization, atomic
   PBAs, frames as maximal sets of pairwise orthogonal atoms, maximal components,
   `ComponentAtoms`, the structure `IsNDimPBA V n`, unique component assignment `frameComponent`
   of cardinality `2 ^ n`, atom decomposition `exists_finset_atoms_sup_eq`, Boolean realization
   `ofBooleanAlgebra (Finset (Fin n))`, Hilbert subspace realization
   `isNDimPBA_ofFiniteDimSubmodule` (specialized to `EuclideanSpace ℝ (Fin 3)` and
   `EuclideanSpace ℂ (Fin n)`), and existence of distinct frames when `2 ≤ Module.finrank 𝕜 E`.
2. **Certainty models and maximal models (§9)**: primitive formulæ, pure-state certainty models,
   support-state certainty models, maximal models, and the orthogonality criterion
   `isMaximalModel_iff`.
3. **Kochen–Specker property and model-theoretic criterion (§10)**: nontrivial `n`-dimensional
   PBAs, KS-functions, pre-frames, the intersection lemma `isModel_inter_isPreFrame_subsingleton`,
   KS cluster selection `isCluster_ksSelection`, `hasKSProperty_iff_exists_model_inter_preFrame`,
   and `not_hasKSProperty_iff`.
-/

public section

namespace Papers.arxiv_2608_09262

open PropositionalLogic PartialBooleanAlgebra

universe u v

/-! ### 1. Atomic and `n`-Dimensional Partial Boolean Algebras (§8) -/

section FiniteDimPBA

section BasicDefs

variable {V : Type u}

/-- Characterization of an atom in a partial Boolean algebra `V`: `x ≠ ⊥` and every `y ≤ x`
satisfies `y = ⊥` or `y = x`. -/
theorem isAtom_pba_iff [PartialBooleanAlgebra V] {x : V} :
    IsAtom x ↔ x ≠ ⊥ ∧ ∀ y : V, y ≤ x → y = ⊥ ∨ y = x :=
  ⟨fun hx ↦ ⟨hx.ne_bot, fun _ hy ↦ hx.le_iff.mp hy⟩,
   fun ⟨hbot, hle⟩ ↦ ⟨hbot, fun y hy ↦ (hle y hy.le).resolve_right hy.ne⟩⟩

/-- A partial Boolean algebra `V` is **atomic** if every nonzero element lies above an atom. -/
def IsAtomicPBA (V : Type u) [PartialBooleanAlgebra V] : Prop :=
  ∀ x : V, x ≠ ⊥ → ∃ a : V, IsAtom a ∧ a ≤ x

/-- Definitional expansion of `IsAtomicPBA`. -/
theorem isAtomicPBA_def (V : Type u) [PartialBooleanAlgebra V] :
    IsAtomicPBA V = ∀ x : V, x ≠ ⊥ → ∃ a : V, IsAtom a ∧ a ≤ x := by rfl

/-- Equivalence characterization of `IsAtomicPBA`. -/
@[simp, grind =]
theorem isAtomicPBA_iff (V : Type u) [PartialBooleanAlgebra V] :
    IsAtomicPBA V ↔ ∀ x : V, x ≠ ⊥ → ∃ a : V, IsAtom a ∧ a ≤ x := Iff.rfl

/-- A **frame** in a partial Boolean algebra `V` is a maximal set of pairwise orthogonal atoms. -/
def IsFrame (V : Type u) [PartialBooleanAlgebra V] (E : Set V) : Prop :=
  (∀ a ∈ E, IsAtom a) ∧ E.Pairwise Orthogonal ∧
    ∀ E' : Set V, (∀ a ∈ E', IsAtom a) → E'.Pairwise Orthogonal → E ⊆ E' → E' = E

/-- Definitional expansion of `IsFrame`. -/
theorem isFrame_def (V : Type u) [PartialBooleanAlgebra V] (E : Set V) :
    IsFrame V E = ((∀ a ∈ E, IsAtom a) ∧ E.Pairwise Orthogonal ∧
      ∀ E' : Set V, (∀ a ∈ E', IsAtom a) → E'.Pairwise Orthogonal → E ⊆ E' → E' = E) := by rfl

/-- Equivalence characterization of `IsFrame`. -/
@[simp, grind =]
theorem isFrame_iff [PartialBooleanAlgebra V] {E : Set V} :
    IsFrame V E ↔ (∀ a ∈ E, IsAtom a) ∧ E.Pairwise Orthogonal ∧
      ∀ E' : Set V, (∀ a ∈ E', IsAtom a) → E'.Pairwise Orthogonal → E ⊆ E' → E' = E := Iff.rfl

/-- Every element of a frame is an atom. -/
theorem IsFrame.isAtom [PartialBooleanAlgebra V] {E : Set V} (hE : IsFrame V E)
    {a : V} (ha : a ∈ E) : IsAtom a := hE.1 a ha

/-- Elements of a frame are pairwise orthogonal. -/
theorem IsFrame.pairwise_orthogonal [PartialBooleanAlgebra V] {E : Set V} (hE : IsFrame V E) :
    E.Pairwise Orthogonal := hE.2.1

/-- Distinct elements of a frame are orthogonal. -/
theorem IsFrame.orthogonal [PartialBooleanAlgebra V] {E : Set V} (hE : IsFrame V E) {a b : V}
    (ha : a ∈ E) (hb : b ∈ E) (hab : a ≠ b) : Orthogonal a b := hE.2.1 ha hb hab

/-- Maximality characterization of a frame: `E` is a frame iff `E` is a set of pairwise
orthogonal atoms and no atom outside `E` is orthogonal to every element of `E`. -/
theorem isFrame_iff_not_exists_atom [PartialBooleanAlgebra V] {E : Set V} :
    IsFrame V E ↔ (∀ a ∈ E, IsAtom a) ∧ E.Pairwise Orthogonal ∧
      ¬ ∃ a : V, IsAtom a ∧ a ∉ E ∧ ∀ b ∈ E, Orthogonal a b := by
  refine ⟨fun ⟨hat, horth, hmax⟩ ↦ ⟨hat, horth, ?_⟩,
    fun ⟨hat, horth, hno⟩ ↦ ⟨hat, horth, ?_⟩⟩
  · rintro ⟨a, ha, haE, haorth⟩
    have hE' : insert a E = E := hmax (insert a E)
      (fun x hx ↦ hx.elim (fun h ↦ h ▸ ha) (hat x))
      (horth.insert fun b hb _ ↦ ⟨haorth b hb, (haorth b hb).symm⟩)
      (Set.subset_insert a E)
    exact haE (hE' ▸ Set.mem_insert a E)
  · intro E' hat' horth' hsub
    refine Set.Subset.antisymm ?_ hsub
    intro a ha'
    by_contra haE
    exact hno ⟨a, hat' a ha', haE, fun b hb ↦
      horth' ha' (hsub hb) (fun hab ↦ haE (hab ▸ hb))⟩

/-- A Boolean component `B` is **maximal** in `V` if it is not strictly contained in any
component. -/
def IsMaximalComponent (V : Type u) [PartialBooleanAlgebra V] (B : Set V) : Prop :=
  B ∈ components ∧ ∀ B' ∈ components, B ⊆ B' → B' = B

/-- Definitional expansion of `IsMaximalComponent`. -/
theorem isMaximalComponent_def (V : Type u) [PartialBooleanAlgebra V] (B : Set V) :
    IsMaximalComponent V B = (B ∈ components ∧ ∀ B' ∈ components, B ⊆ B' → B' = B) := by rfl

/-- Equivalence characterization of `IsMaximalComponent`. -/
@[simp, grind =]
theorem isMaximalComponent_iff [PartialBooleanAlgebra V] {B : Set V} :
    IsMaximalComponent V B ↔ B ∈ components ∧ ∀ B' ∈ components, B ⊆ B' → B' = B := Iff.rfl

/-- Local `IsAtom` inside a Boolean component `B ∈ components`. -/
@[expose] def IsComponentAtom (V : Type u) [PartialBooleanAlgebra V]
    (B : Set V) (hB : B ∈ components) (a : B) : Prop :=
  let inst := boolAlg B hB
  @IsAtom B inst.toPartialOrder.toPreorder (@BooleanAlgebra.toBoundedOrder B inst).toOrderBot a

private lemma bool_eq_of_isAtom_le {α : Type*} (inst : BooleanAlgebra α) {a b : α}
    (ha : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot a)
    (hb : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot b)
    (hle : @LE.le α inst.toLE a b) : a = b := by
  let _ := inst; exact (hb.le_iff_eq ha.ne_bot).mp hle

private lemma bool_disjoint_of_isAtom_ne {α : Type*} (inst : BooleanAlgebra α) {a b : α}
    (ha : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot a)
    (hb : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot b) (hne : a ≠ b) :
    @Disjoint α inst.toPartialOrder (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot a b := by
  let _ := inst; exact ha.disjoint_of_ne hb hne

private lemma bool_le_compl_of_isAtom_ne {α : Type*} (inst : BooleanAlgebra α) {a b : α}
    (ha : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot a)
    (hb : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot b) (hne : a ≠ b) :
    @LE.le α inst.toLE a (@Compl.compl α inst.toCompl b) := by
  let _ := inst; exact le_compl_iff_disjoint_right.mpr (ha.disjoint_of_ne hb hne)

private lemma bool_isAtom_le_or_le_compl {α : Type*} (inst : BooleanAlgebra α) {b : α}
    (hb : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot b) (x : α) :
    @LE.le α inst.toLE b x ∨ @LE.le α inst.toLE b (@Compl.compl α inst.toCompl x) := by
  let _ := inst; exact (BooleanAlgebra.isAtom_iff_le_or_le_compl.mp hb).2 x

private lemma bool_le_left_and_disjoint_sdiff {α : Type*} (inst : BooleanAlgebra α) {a x y : α}
    (hane : a ≠ @Bot.bot α inst.toBot)
    (had : @LE.le α inst.toLE a (@SDiff.sdiff α inst.toSDiff x y)) :
    @LE.le α inst.toLE a x ∧ ¬ @LE.le α inst.toLE a y := by
  let _ := inst
  refine ⟨had.trans sdiff_le, fun hay ↦ hane ?_⟩
  exact ((disjoint_sdiff_self_left (x := y) (y := x)).mono_left had).eq_bot_of_le hay

private lemma bool_eq_finset_sup_of_sdiff_bot {α ι : Type*} (inst : BooleanAlgebra α)
    {x : α} {s : Finset ι} {f : ι → α}
    (hle : ∀ i ∈ s, @LE.le α inst.toLE (f i) x)
    (hsdiff : @SDiff.sdiff α inst.toSDiff x
      (@Finset.sup α ι inst.toSemilatticeSup
        (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot s f) =
      @Bot.bot α inst.toBot) :
    x = @Finset.sup α ι inst.toSemilatticeSup
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot s f := by
  let _ := inst; exact le_antisymm (sdiff_eq_bot_iff.mp hsdiff) (Finset.sup_le hle)

private lemma bool_le_finset_sup {α ι : Type*} (inst : BooleanAlgebra α)
    {s : Finset ι} {f : ι → α} {i : ι} (hi : i ∈ s) :
    @LE.le α inst.toLE (f i) (@Finset.sup α ι inst.toSemilatticeSup
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot s f) := by
  let _ := inst; exact Finset.le_sup hi

private lemma bool_isAtom_le_finset_sup_iff {α ι : Type*} (inst : BooleanAlgebra α)
    {s : Finset ι} {f : ι → α} {a : α}
    (ha : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot a) :
    @LE.le α inst.toLE a (@Finset.sup α ι inst.toSemilatticeSup
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot s f) ↔
      ∃ i ∈ s, @LE.le α inst.toLE a (f i) := by
  let _ := inst; exact BooleanAlgebra.isAtom_le_finset_sup_iff ha

private lemma bool_natCard_eq_two_pow_atoms {α : Type*} (inst : BooleanAlgebra α) [Finite α] :
    Nat.card α = 2 ^ Nat.card {a : α // @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot a} := by
  let _ := inst; exact BooleanAlgebra.natCard_eq_two_pow_natCard_atoms α

private lemma bool_isAtom_orderIso_iff {α β : Type*} [PartialOrder α] [OrderBot α]
    (instB : BooleanAlgebra β) (e : @OrderIso α β ‹PartialOrder α›.toLE instB.toLE) (a : α) :
    @IsAtom β instB.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder β instB).toOrderBot (e a) ↔ IsAtom a := by
  let _ := instB; exact OrderIso.isAtom_iff e a

private lemma isAtom_iff_of_le_bot {α : Type*} (po₁ : PartialOrder α)
    (ob₁ : @OrderBot α po₁.toLE) (po₂ : PartialOrder α) (ob₂ : @OrderBot α po₂.toLE)
    (hle : ∀ x y : α, @LE.le α po₁.toLE x y ↔ @LE.le α po₂.toLE x y)
    (hbot : @Bot.bot α ob₁.toBot = @Bot.bot α ob₂.toBot) (a : α) :
    @IsAtom α po₁.toPreorder ob₁ a ↔ @IsAtom α po₂.toPreorder ob₂ a := by
  have hlt : ∀ x y : α, @LT.lt α po₁.toLT x y ↔ @LT.lt α po₂.toLT x y := fun x y ↦ by
    rw [@lt_iff_le_not_ge α po₁.toPreorder, @lt_iff_le_not_ge α po₂.toPreorder, hle, hle]
  exact ⟨fun ⟨hne, h⟩ ↦
      ⟨by rwa [← hbot], fun b hba ↦ by rw [← hbot]; exact h b ((hlt b a).mpr hba)⟩,
    fun ⟨hne, h⟩ ↦ ⟨by rwa [hbot], fun b hba ↦ by rw [hbot]; exact h b ((hlt b a).mp hba)⟩⟩

/-- The set of ambient elements `a ∈ V` that are Boolean atoms inside a component `B`. -/
def ComponentAtoms (V : Type u) [PartialBooleanAlgebra V]
    (B : Set V) (hB : B ∈ components) : Set V :=
  {a : V | ∃ ha : a ∈ B, IsComponentAtom V B hB ⟨a, ha⟩}

/-- Definitional expansion of `ComponentAtoms`. -/
theorem componentAtoms_def (V : Type u) [PartialBooleanAlgebra V]
    (B : Set V) (hB : B ∈ components) :
    ComponentAtoms V B hB = {a : V | ∃ ha : a ∈ B, IsComponentAtom V B hB ⟨a, ha⟩} := by rfl

/-- Membership characterization of `ComponentAtoms`. -/
@[simp, grind =]
theorem mem_componentAtoms_iff [PartialBooleanAlgebra V]
    {B : Set V} {hB : B ∈ components} {a : V} :
    a ∈ ComponentAtoms V B hB ↔ ∃ ha : a ∈ B, IsComponentAtom V B hB ⟨a, ha⟩ := Iff.rfl

/-- Component atoms of any component are automatically pairwise orthogonal in `V`. -/
theorem componentAtoms_pairwise_orthogonal [PartialBooleanAlgebra V]
    {B : Set V} (hB : B ∈ components) :
    (ComponentAtoms V B hB).Pairwise Orthogonal := by
  intro a ha b hb hab
  obtain ⟨haB, haAt⟩ := mem_componentAtoms_iff.mp ha
  obtain ⟨hbB, hbAt⟩ := mem_componentAtoms_iff.mp hb
  have hle := bool_le_compl_of_isAtom_ne (boolAlg B hB) haAt hbAt
    (fun h ↦ hab (congrArg Subtype.val h))
  rw [coe_le_coe hB, coe_compl hB ⟨b, hbB⟩] at hle
  exact orthogonal_iff.mpr hle

/-- A partial Boolean algebra `V` is **`n`-dimensional** (`IsNDimPBA V n`, Definition 13 /
`def:finite-dimensional`) when it is atomic and satisfies the five frame-component axioms. -/
structure IsNDimPBA (V : Type u) [PartialBooleanAlgebra V] (n : ℕ) : Prop where
  /-- `V` is atomic. -/
  atomic : IsAtomicPBA V
  /-- Every set of pairwise orthogonal atoms is contained in a frame. -/
  subset_frame : ∀ S : Set V, (∀ a ∈ S, IsAtom a) → S.Pairwise Orthogonal →
    ∃ E : Set V, IsFrame V E ∧ S ⊆ E
  /-- Every frame has finitely many elements, with cardinality `n`. -/
  frame_ncard : ∀ E : Set V, IsFrame V E → E.Finite ∧ E.ncard = n
  /-- Every frame `E` determines a unique maximal component whose Boolean atoms are `E`. -/
  exists_unique_component : ∀ E : Set V, IsFrame V E →
    ∃! B : Set V, IsMaximalComponent V B ∧ ∃ hB : B ∈ components, ComponentAtoms V B hB = E
  /-- Every vertex belongs to the maximal component associated to some frame. -/
  exists_frame_mem : ∀ x : V, ∃ E : Set V, IsFrame V E ∧
    ∃ (B : Set V), IsMaximalComponent V B ∧
      (∃ hB : B ∈ components, ComponentAtoms V B hB = E) ∧ x ∈ B
  /-- Every component is contained in the maximal component associated to some frame. -/
  component_subset_frame : ∀ B ∈ components, ∃ E : Set V, IsFrame V E ∧
    ∃ (B' : Set V), IsMaximalComponent V B' ∧
      (∃ hB' : B' ∈ components, ComponentAtoms V B' hB' = E) ∧ B ⊆ B'

end BasicDefs

section NDimAPI

variable {V : Type u} [PartialBooleanAlgebra V] {n : ℕ}

/-- The unique maximal Boolean component `ℬ_E` associated with a frame `E` in an `n`-dimensional
partial Boolean algebra. -/
noncomputable def frameComponent (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) : Set V :=
  Classical.choose (hV.exists_unique_component E hE)

private lemma frameComponent_spec (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) :
    IsMaximalComponent V (frameComponent hV hE) ∧
      (∃ hB : frameComponent hV hE ∈ components,
        ComponentAtoms V (frameComponent hV hE) hB = E) ∧
      ∀ B' : Set V,
        (IsMaximalComponent V B' ∧ ∃ hB' : B' ∈ components, ComponentAtoms V B' hB' = E) →
        B' = frameComponent hV hE := by
  have hs := Classical.choose_spec (hV.exists_unique_component E hE)
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

/-- `frameComponent hV hE` is a maximal component of `V`. -/
theorem frameComponent_isMaximal (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) :
    IsMaximalComponent V (frameComponent hV hE) := (frameComponent_spec hV hE).1

/-- `frameComponent hV hE` belongs to `components`. -/
theorem frameComponent_mem (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) :
    frameComponent hV hE ∈ components := (frameComponent_isMaximal hV hE).1

/-- The Boolean atoms of `frameComponent hV hE` are precisely `E`. -/
theorem frameComponent_atoms (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) :
    ComponentAtoms V (frameComponent hV hE) (frameComponent_mem hV hE) = E :=
  (frameComponent_spec hV hE).2.1.2

/-- Uniqueness of `frameComponent hV hE`: any maximal component with Boolean atoms `E` equals
`frameComponent hV hE`. -/
theorem eq_frameComponent (hV : IsNDimPBA V n) {E B : Set V} (hE : IsFrame V E)
    (hBmax : IsMaximalComponent V B) (hB : B ∈ components)
    (hBat : ComponentAtoms V B hB = E) : B = frameComponent hV hE :=
  (frameComponent_spec hV hE).2.2 B ⟨hBmax, hB, hBat⟩

/-- Characterization of Boolean atoms inside `frameComponent hV hE`: `a` belongs to
`frameComponent hV hE` and is a Boolean atom of it iff `a ∈ E`. -/
theorem frameComponent_atom_iff (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) (a : V) :
    (∃ ha : a ∈ frameComponent hV hE,
      IsComponentAtom V (frameComponent hV hE) (frameComponent_mem hV hE) ⟨a, ha⟩) ↔
      a ∈ E := by
  rw [← mem_componentAtoms_iff, frameComponent_atoms hV hE]

/-- Every element of a frame `E` belongs to `frameComponent hV hE`. -/
theorem subset_frameComponent (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) :
    E ⊆ frameComponent hV hE :=
  fun a ha ↦ ((frameComponent_atom_iff hV hE a).mpr ha).1

/-- Every vertex `x : V` belongs to `frameComponent hV hE` for some frame `E`. -/
theorem exists_frame_mem_frameComponent (hV : IsNDimPBA V n) (x : V) :
    ∃ (E : Set V) (hE : IsFrame V E), x ∈ frameComponent hV hE := by
  obtain ⟨E, hE, B, hBmax, ⟨hB, hBat⟩, hx⟩ := hV.exists_frame_mem x
  exact ⟨E, hE, by rwa [← eq_frameComponent hV hE hBmax hB hBat]⟩

/-- Every component `B ∈ components` is contained in `frameComponent hV hE` for some frame `E`. -/
theorem exists_frame_subset_frameComponent (hV : IsNDimPBA V n) {B : Set V}
    (hB : B ∈ components) :
    ∃ (E : Set V) (hE : IsFrame V E), B ⊆ frameComponent hV hE := by
  obtain ⟨E, hE, B', hBmax, ⟨hB', hBat⟩, hsub⟩ := hV.component_subset_frame B hB
  exact ⟨E, hE, by rwa [← eq_frameComponent hV hE hBmax hB' hBat]⟩

/-- A frame is finite. -/
theorem frame_finite (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) : E.Finite :=
  (hV.frame_ncard E hE).1

/-- A frame in an `n`-dimensional PBA has cardinality `n`. -/
theorem frame_ncard_eq (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) : E.ncard = n :=
  (hV.frame_ncard E hE).2

/-- Dot-notation alias for `frame_finite`: every frame in an `n`-dimensional PBA is finite. -/
theorem IsFrame.finite {E : Set V} (hE : IsFrame V E) (hV : IsNDimPBA V n) : E.Finite :=
  frame_finite hV hE

/-- Dot-notation alias for `frame_ncard_eq`: every frame in an `n`-dimensional PBA has
`E.ncard = n`. -/
theorem IsFrame.ncard {E : Set V} (hE : IsFrame V E) (hV : IsNDimPBA V n) : E.ncard = n :=
  frame_ncard_eq hV hE

/-- Distinct elements of a frame `E` are disjoint inside `frameComponent hV hE`. -/
theorem frame_atoms_pair_disjoint (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) {a b : V}
    (ha : a ∈ E) (hb : b ∈ E) (hab : a ≠ b) :
    let inst := boolAlg (frameComponent hV hE) (frameComponent_mem hV hE)
    @Disjoint (frameComponent hV hE) inst.toPartialOrder
      (@BooleanAlgebra.toBoundedOrder _ inst).toOrderBot
      ⟨a, subset_frameComponent hV hE ha⟩ ⟨b, subset_frameComponent hV hE hb⟩ := by
  obtain ⟨_, haAt⟩ := (frameComponent_atom_iff hV hE a).mpr ha
  obtain ⟨_, hbAt⟩ := (frameComponent_atom_iff hV hE b).mpr hb
  exact bool_disjoint_of_isAtom_ne (boolAlg _ (frameComponent_mem hV hE)) haAt hbAt
    (fun h ↦ hab (congrArg Subtype.val h))

/-- Every frame is nonempty when `0 < n`. -/
theorem isFrame_nonempty_of_pos (hV : IsNDimPBA V n) (hn : 0 < n) {E : Set V} (hE : IsFrame V E) :
    E.Nonempty := by
  rw [← Set.ncard_pos (frame_finite hV hE), frame_ncard_eq hV hE]; exact hn

/-- In an `n`-dimensional partial Boolean algebra, `0 < n` (since `⊥ ≠ ⊤`). -/
theorem n_pos_of_isNDimPBA (hV : IsNDimPBA V n) : 0 < n := by
  obtain ⟨a, ha, -⟩ := hV.atomic ⊤ (PartialBooleanAlgebra.bot_ne_top V).symm
  obtain ⟨E, hE, haE⟩ := hV.subset_frame {a} (fun x hx ↦ by simpa using hx ▸ ha)
    (Set.pairwise_singleton _ _)
  rw [← frame_ncard_eq hV hE, Set.ncard_pos (frame_finite hV hE)]
  exact ⟨a, haE (Set.mem_singleton a)⟩

/-- The subtype of Boolean atoms of `frameComponent hV hE` is finite of cardinality `n`. -/
theorem frameComponent_natCard_atoms (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) :
    Nat.card {a : frameComponent hV hE // IsComponentAtom V _ (frameComponent_mem hV hE) a} =
      n := by
  have e : {a : frameComponent hV hE // IsComponentAtom V _ (frameComponent_mem hV hE) a} ≃ E :=
    { toFun := fun a ↦ ⟨a.1.1, (frameComponent_atom_iff hV hE a.1.1).mp ⟨a.1.2, a.2⟩⟩
      invFun := fun a ↦ ⟨⟨a.1, ((frameComponent_atom_iff hV hE a.1).mpr a.2).1⟩,
        ((frameComponent_atom_iff hV hE a.1).mpr a.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_coe_set_eq E, frame_ncard_eq hV hE]

private lemma eq_bot_of_not_exists_frame_le (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E)
    {x : V} (hxB : x ∈ frameComponent hV hE) (hno : ¬ ∃ a ∈ E, a ≤ x) : x = ⊥ := by
  let B := frameComponent hV hE
  let hB := frameComponent_mem hV hE
  by_contra hxbot
  obtain ⟨a, ha, hax⟩ := hV.atomic x hxbot
  have ha_orth : ∀ b ∈ E, Orthogonal a b := by
    intro b hbE
    obtain ⟨hbB, hbAt⟩ := (frameComponent_atom_iff hV hE b).mpr hbE
    rcases bool_isAtom_le_or_le_compl (boolAlg B hB) hbAt ⟨x, hxB⟩ with hbx | hbxc
    · exact False.elim (hno ⟨b, hbE, (coe_le_coe hB).mp hbx⟩)
    · have hleV : b ≤ xᶜ := by rw [compl_eq_component_compl hB hxB]; exact (coe_le_coe hB).mp hbxc
      exact orthogonal_iff.mpr (hax.trans (le_compl_iff_le_compl.mp hleV))
  have haE : a ∈ E := by
    by_contra haE
    exact (isFrame_iff_not_exists_atom.mp hE).2.2 ⟨a, ha, haE, ha_orth⟩
  exact hno ⟨a, haE, hax⟩

/-- In `frameComponent hV hE`, every element `x ∈ frameComponent hV hE` equals the finite local
supremum of `{a ∈ E | a ≤ x}`. -/
theorem exists_finset_atoms_sup_eq (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E)
    {x : V} (hx : x ∈ frameComponent hV hE) :
    let B := frameComponent hV hE
    let hB := frameComponent_mem hV hE
    let _ := boolAlg B hB
    let _ : Fintype E := (frame_finite hV hE).fintype
    let _ : DecidablePred (fun a : E ↦ a.1 ≤ x) := Classical.decPred _
    (⟨x, hx⟩ : B) =
      (Finset.univ.filter fun a : E ↦ a.1 ≤ x).sup
        (fun a ↦ (⟨a.1, subset_frameComponent hV hE a.2⟩ : B)) := by
  classical
  let B := frameComponent hV hE
  let hB := frameComponent_mem hV hE
  let inst := boolAlg B hB
  let _ : Fintype E := (frame_finite hV hE).fintype
  let s : Finset E := Finset.univ.filter fun a : E ↦ a.1 ≤ x
  let f : E → B := fun a ↦ ⟨a.1, subset_frameComponent hV hE a.2⟩
  let y : B := @Finset.sup B E inst.toSemilatticeSup
    (@BooleanAlgebra.toBoundedOrder B inst).toOrderBot s f
  let d : B := @SDiff.sdiff B inst.toSDiff ⟨x, hx⟩ y
  have hd_no : ¬ ∃ a ∈ E, a ≤ (d : V) := by
    rintro ⟨a, haE, had⟩
    have haB : a ∈ B := subset_frameComponent hV hE haE
    have hle1 : @LE.le B inst.toLE ⟨a, haB⟩ d := (coe_le_coe hB).mpr had
    have hane : (⟨a, haB⟩ : B) ≠ @Bot.bot B inst.toBot := fun h ↦
      (hE.isAtom haE).ne_bot (by rw [← coe_bot hB]; exact congrArg Subtype.val h)
    obtain ⟨hax, hnay⟩ := bool_le_left_and_disjoint_sdiff inst hane hle1
    have has : ⟨a, haE⟩ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (coe_le_coe hB).mp hax⟩
    exact hnay (bool_le_finset_sup inst (s := s) (f := f) has)
  have hd_bot : d = @Bot.bot B inst.toBot :=
    Subtype.ext (by rw [coe_bot hB]; exact eq_bot_of_not_exists_frame_le hV hE d.2 hd_no)
  exact bool_eq_finset_sup_of_sdiff_bot inst
    (fun a ha ↦ (coe_le_coe hB).mpr (Finset.mem_filter.mp ha).2) hd_bot

/-- Every maximal component `frameComponent hV hE` is finite. -/
theorem frameComponent_finite (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) :
    (frameComponent hV hE).Finite := by
  classical
  let B := frameComponent hV hE
  let _ := boolAlg B (frameComponent_mem hV hE)
  let _ : Fintype E := (frame_finite hV hE).fintype
  let φ : Finset E → B := fun s ↦ s.sup fun a ↦ (⟨a.1, subset_frameComponent hV hE a.2⟩ : B)
  have hsurj : Function.Surjective φ := fun ⟨x, hx⟩ ↦
    ⟨Finset.univ.filter fun a : E ↦ a.1 ≤ x, (exists_finset_atoms_sup_eq hV hE hx).symm⟩
  exact Set.finite_coe_iff.mp (Finite.of_surjective φ hsurj)

/-- The cardinality of `frameComponent hV hE` is `2 ^ n`. -/
theorem frameComponent_natCard (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) :
    Nat.card (frameComponent hV hE) = 2 ^ n := by
  have _ : Finite (frameComponent hV hE) := (frameComponent_finite hV hE).to_subtype
  rw [bool_natCard_eq_two_pow_atoms (boolAlg _ (frameComponent_mem hV hE))]
  exact congrArg (2 ^ ·) (frameComponent_natCard_atoms hV hE)

/-- Explicit characterization of membership in `frameComponent hV hE`: `x ∈ frameComponent hV hE`
iff `x` is realized inside `frameComponent hV hE` as the local supremum of `{a ∈ E | a ≤ x}`. -/
theorem mem_frameComponent_iff (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) (x : V) :
    x ∈ frameComponent hV hE ↔ ∃ (hx : x ∈ frameComponent hV hE),
      let _ := boolAlg (frameComponent hV hE) (frameComponent_mem hV hE)
      let _ : Fintype E := (frame_finite hV hE).fintype
      let _ : DecidablePred (fun a : E ↦ a.1 ≤ x) := Classical.decPred _
      (⟨x, hx⟩ : frameComponent hV hE) =
        (Finset.univ.filter fun a : E ↦ a.1 ≤ x).sup
          (fun a ↦ (⟨a.1, subset_frameComponent hV hE a.2⟩ : frameComponent hV hE)) :=
  ⟨fun hx ↦ ⟨hx, exists_finset_atoms_sup_eq hV hE hx⟩, fun ⟨hx, _⟩ ↦ hx⟩

/-- Injectivity of `s ↦ s.sup` from `Finset E` into `frameComponent hV hE`. -/
theorem frameComponent_sup_injective (hV : IsNDimPBA V n) {E : Set V} (hE : IsFrame V E) :
    let _ := boolAlg (frameComponent hV hE) (frameComponent_mem hV hE)
    Function.Injective fun s : Finset E ↦
      s.sup (fun a ↦ (⟨a.1, subset_frameComponent hV hE a.2⟩ : frameComponent hV hE)) := by
  classical
  let B := frameComponent hV hE
  let hB := frameComponent_mem hV hE
  intro inst s t hst
  have haAt : ∀ a : E, IsComponentAtom V B hB ⟨a.1, subset_frameComponent hV hE a.2⟩ :=
    fun a ↦ ((frameComponent_atom_iff hV hE a.1).mpr a.2).2
  have hmem : ∀ (a : E) (u : Finset E), a ∈ u ↔
      @LE.le B inst.toLE ⟨a.1, subset_frameComponent hV hE a.2⟩
        (@Finset.sup B E inst.toSemilatticeSup (@BooleanAlgebra.toBoundedOrder B inst).toOrderBot
          u fun b ↦ ⟨b.1, subset_frameComponent hV hE b.2⟩) := by
    intro a u
    rw [bool_isAtom_le_finset_sup_iff inst (haAt a)]
    refine ⟨fun ha ↦ ⟨a, ha, @le_rfl B inst.toPreorder _⟩, fun ⟨b, hbu, hab⟩ ↦ ?_⟩
    have heq : (⟨a.1, subset_frameComponent hV hE a.2⟩ : B) =
        ⟨b.1, subset_frameComponent hV hE b.2⟩ :=
      bool_eq_of_isAtom_le inst (haAt a) (haAt b) hab
    have hsub : a = b := Subtype.ext (congrArg (fun x : B ↦ x.1) heq)
    exact hsub ▸ hbu
  ext a
  have hst' :
      @Finset.sup B E inst.toSemilatticeSup (@BooleanAlgebra.toBoundedOrder B inst).toOrderBot
        s (fun b ↦ ⟨b.1, subset_frameComponent hV hE b.2⟩) =
      @Finset.sup B E inst.toSemilatticeSup (@BooleanAlgebra.toBoundedOrder B inst).toOrderBot
        t (fun b ↦ ⟨b.1, subset_frameComponent hV hE b.2⟩) := hst
  rw [hmem a s, hst', ← hmem a t]

end NDimAPI

end FiniteDimPBA

/-! ### 2. Examples: Finite Boolean Algebras and Hilbert Subspaces (§8.1) -/

section Examples

/-- The partial Boolean algebra `ofBooleanAlgebra (Finset (Fin n))` is `n`-dimensional for every
`1 ≤ n` (consistency witness). -/
theorem isNDimPBA_ofBooleanAlgebra_finset {n : ℕ} (hn : 1 ≤ n) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let _ : Nontrivial (Finset (Fin n)) :=
      ⟨⟨∅, Finset.univ, (Finset.univ_neq_empty (Fin n)).symm⟩⟩
    @IsNDimPBA (Finset (Fin n)) (ofBooleanAlgebra (Finset (Fin n))) n := by
  intro _ hnt
  let P := ofBooleanAlgebra (Finset (Fin n))
  let _ := P
  have hat_iff : ∀ s : Finset (Fin n),
      @IsAtom (Finset (Fin n)) P.toPartialOrder.toPreorder P.toOrderBot s ↔
        ∃ i : Fin n, s = {i} := fun s ↦
    (isAtom_iff_of_le_bot P.toPartialOrder P.toOrderBot Finset.instPartialOrder
      (Finset.instOrderBot (α := Fin n)) ofBooleanAlgebra_le_iff (ofBooleanAlgebra_bot _) s).trans
      (@Finset.isAtom_iff (Fin n) s)
  let E₀ : Set (Finset (Fin n)) := Set.range (fun i : Fin n ↦ ({i} : Finset (Fin n)))
  have hE₀_frame : IsFrame (Finset (Fin n)) E₀ := by
    refine isFrame_iff_not_exists_atom.mpr ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact (hat_iff {i}).mpr ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      rw [ofBooleanAlgebra_orthogonal_iff, Finset.disjoint_singleton]
      exact fun heq ↦ hij (by rw [heq])
    · rintro ⟨a, ha, haE, -⟩; obtain ⟨i, rfl⟩ := (hat_iff a).mp ha; exact haE ⟨i, rfl⟩
  have hframe_eq : ∀ E : Set (Finset (Fin n)),
      IsFrame (Finset (Fin n)) E → E = E₀ := fun E hE ↦ by
    refine Set.Subset.antisymm (fun a haE ↦ ?_) (fun a haE₀ ↦ ?_)
    · obtain ⟨i, rfl⟩ := (hat_iff a).mp (hE.isAtom haE); exact ⟨i, rfl⟩
    · obtain ⟨i, rfl⟩ := haE₀; by_contra hiE
      refine (isFrame_iff_not_exists_atom.mp hE).2.2
        ⟨{i}, (hat_iff {i}).mpr ⟨i, rfl⟩, hiE, fun b hbE ↦ ?_⟩
      obtain ⟨j, rfl⟩ := (hat_iff b).mp (hE.isAtom hbE)
      rw [ofBooleanAlgebra_orthogonal_iff, Finset.disjoint_singleton]
      intro hij; subst hij; exact hiE hbE
  have hE₀_fin : E₀.Finite := Set.finite_range _
  have hE₀_ncard : E₀.ncard = n := by
    rw [Set.ncard_range_of_injective (fun i j h ↦ Finset.singleton_injective h),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have huniv_mem : (Set.univ : Set (Finset (Fin n))) ∈ components := by
    rw [ofBooleanAlgebra_components]; exact ⟨⊤, rfl⟩
  have huniv_max : IsMaximalComponent (Finset (Fin n)) Set.univ :=
    ⟨huniv_mem, fun B' _ hsub ↦ Set.eq_univ_of_univ_subset hsub⟩
  have huniv_at : ComponentAtoms (Finset (Fin n)) Set.univ huniv_mem = E₀ := by
    ext a
    simp only [mem_componentAtoms_iff, Set.mem_univ, exists_true_left]
    let B := boolAlg (Set.univ : Set (Finset (Fin n))) huniv_mem
    let obU : @OrderBot (Set.univ : Set (Finset (Fin n))) (Subtype.partialOrder _).toLE :=
      { bot := ⟨∅, Set.mem_univ ∅⟩
        bot_le := fun x ↦ Finset.empty_subset x.1 }
    have hbot : @Bot.bot (Set.univ : Set (Finset (Fin n))) B.toBot = @Bot.bot _ obU.toBot :=
      Subtype.ext ((coe_bot huniv_mem).trans (ofBooleanAlgebra_bot _))
    let e : @OrderIso (Set.univ : Set (Finset (Fin n))) (Finset (Fin n))
        (Subtype.partialOrder _).toLE Finset.instPartialOrder.toLE :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, Set.mem_univ x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {x y} ↦
          ⟨fun h ↦ Subtype.coe_le_coe.mp h, fun h ↦ Subtype.coe_le_coe.mpr h⟩ }
    have hat_iso :
        IsComponentAtom (Finset (Fin n)) Set.univ huniv_mem ⟨a, Set.mem_univ a⟩ ↔
        @IsAtom (Finset (Fin n)) P.toPartialOrder.toPreorder P.toOrderBot a := by
      have h1 := isAtom_iff_of_le_bot B.toPartialOrder
        (@BooleanAlgebra.toBoundedOrder _ B).toOrderBot (Subtype.partialOrder _) obU
        (fun x y ↦ (coe_le_coe huniv_mem).trans (ofBooleanAlgebra_le_iff x.1 y.1))
        hbot ⟨a, Set.mem_univ a⟩
      have h2 := @OrderIso.isAtom_iff (Set.univ : Set (Finset (Fin n))) (Finset (Fin n))
        (Subtype.partialOrder _) Finset.instPartialOrder obU (Finset.instOrderBot (α := Fin n))
        e ⟨a, Set.mem_univ a⟩
      have h3 := isAtom_iff_of_le_bot Finset.instPartialOrder (Finset.instOrderBot (α := Fin n))
        P.toPartialOrder P.toOrderBot (fun x y ↦ (ofBooleanAlgebra_le_iff x y).symm)
        (ofBooleanAlgebra_bot _).symm a
      exact h1.trans (h2.symm.trans h3)
    rw [hat_iso, hat_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ≠ ∅ := by rwa [ofBooleanAlgebra_bot] at hx
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hx'
    exact ⟨{i}, (hat_iff {i}).mpr ⟨i, rfl⟩,
      (ofBooleanAlgebra_le_iff {i} x).mpr (Finset.singleton_subset_iff.mpr hi)⟩
  · intro S hSat _
    exact ⟨E₀, hE₀_frame, fun a ha ↦ by
      obtain ⟨i, rfl⟩ := (hat_iff a).mp (hSat a ha); exact ⟨i, rfl⟩⟩
  · intro E hE; rw [hframe_eq E hE]; exact ⟨hE₀_fin, hE₀_ncard⟩
  · intro E hE; rw [hframe_eq E hE]
    exact ⟨Set.univ, ⟨huniv_max, huniv_mem, huniv_at⟩,
      fun B ⟨hBmax, _, _⟩ ↦ (hBmax.2 Set.univ huniv_mem (Set.subset_univ B)).symm⟩
  · intro x; exact ⟨E₀, hE₀_frame, Set.univ, huniv_max, ⟨huniv_mem, huniv_at⟩, Set.mem_univ x⟩
  · intro B _
    exact ⟨E₀, hE₀_frame, Set.univ, huniv_max, ⟨huniv_mem, huniv_at⟩, Set.subset_univ B⟩

section SubspaceExamples

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] [Nontrivial E]

omit [FiniteDimensional 𝕜 E] [Nontrivial E] in
private lemma mem_span_orthonormalBasis_iff_mem {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (s : Set ι) (i : ι) :
    b i ∈ Submodule.span 𝕜 (b '' s) ↔ i ∈ s := by
  classical
  refine ⟨fun hi ↦ ?_, fun hi ↦ Submodule.subset_span (Set.mem_image_of_mem b hi)⟩
  by_contra his
  have hinner : ∀ x ∈ Submodule.span 𝕜 (b '' s), inner 𝕜 (b i) x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, hj, rfl⟩
      exact (orthonormal_iff_ite.mp b.orthonormal i j).trans
        (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj) his)
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_right, hx, hy]
    | smul _ _ _ hx => simp [inner_smul_right, hx]
  have h1 : inner 𝕜 (b i) (b i) = (1 : 𝕜) :=
    (orthonormal_iff_ite.mp b.orthonormal i i).trans (by simp)
  rw [hinner (b i) hi] at h1
  exact one_ne_zero h1.symm

omit [FiniteDimensional 𝕜 E] [Nontrivial E] in
private lemma orthonormalBasis_span_singleton_inj {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) : Function.Injective (fun i : ι ↦ 𝕜 ∙ b i) := by
  intro i j hij
  have hmem : b i ∈ 𝕜 ∙ b j := by
    change b i ∈ (fun k ↦ 𝕜 ∙ b k) j
    rw [← hij]; exact Submodule.mem_span_singleton_self (b i)
  have hmem' : b i ∈ Submodule.span 𝕜 (b '' ({j} : Set ι)) := by
    simpa [Set.image_singleton] using hmem
  exact Set.mem_singleton_iff.mp ((mem_span_orthonormalBasis_iff_mem b {j} i).mp hmem')

omit [FiniteDimensional 𝕜 E] [Nontrivial E] in
private lemma orthonormalBasis_span_singleton_pairwise_ortho {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) :
    (Set.range (fun i : ι ↦ 𝕜 ∙ b i)).Pairwise (· ⟂ ·) := by
  classical
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun h ↦ hne (by rw [h])
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨d, rfl⟩
  rw [inner_smul_left, inner_smul_right,
    (orthonormal_iff_ite.mp b.orthonormal i j).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hij),
    mul_zero, mul_zero]

private lemma basisComponent_isAtom_iff {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (U : Submodule 𝕜 E) :
    (∃ hU : U ∈ basisComponent b,
      @IsComponentAtom (Submodule 𝕜 E) (ofFiniteDimSubmodule 𝕜 E) (basisComponent b)
        (basisComponent_mem_ofFiniteDimSubmodule b) ⟨U, hU⟩) ↔
      ∃ i : ι, U = 𝕜 ∙ b i := by
  classical
  let _ := ofFiniteDimSubmodule 𝕜 E
  let hB := basisComponent_mem_ofFiniteDimSubmodule b
  let B := boolAlg (basisComponent b) hB
  let e : @OrderIso (Finset ι) (basisComponent b) Finset.instPartialOrder.toLE B.toLE :=
    { toFun := fun s ↦ ⟨Submodule.span 𝕜 (b '' (s : Set ι)),
        (mem_basisComponent_iff b _).mpr ⟨(s : Set ι), rfl⟩⟩
      invFun := fun W ↦ Finset.univ.filter fun i : ι ↦ b i ∈ W.1
      left_inv := fun s ↦ by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mem_span_orthonormalBasis_iff_mem b (s : Set ι) i
      right_inv := fun W ↦ by
        obtain ⟨s, hs⟩ := (mem_basisComponent_iff b W.1).mp W.2
        apply Subtype.ext
        change Submodule.span 𝕜 (b '' ((Finset.univ.filter fun i : ι ↦ b i ∈ W.1 : Finset ι) :
          Set ι)) = W.1
        have hset : (Finset.univ.filter fun i : ι ↦ b i ∈ W.1 : Set ι) = s := by
          ext i; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hs]
          exact mem_span_orthonormalBasis_iff_mem b s i
        rw [hset, ← hs]
      map_rel_iff' := fun {s t} ↦ by
        change @LE.le _ B.toLE
            ⟨Submodule.span 𝕜 (b '' (s : Set ι)), _⟩
            ⟨Submodule.span 𝕜 (b '' (t : Set ι)), _⟩ ↔ s ⊆ t
        rw [coe_le_coe hB, ofFiniteDimSubmodule_le_iff]
        refine ⟨fun hle i hi ↦ ?_, fun hsub ↦ Submodule.span_mono (Set.image_mono hsub)⟩
        exact (mem_span_orthonormalBasis_iff_mem b (t : Set ι) i).mp
          (hle (Submodule.subset_span (Set.mem_image_of_mem b hi))) }
  constructor
  · rintro ⟨hU, hAt⟩
    obtain ⟨s, hs⟩ := (mem_basisComponent_iff b U).mp hU
    let t : Finset ι := (Set.toFinite s).toFinset
    have ht : (t : Set ι) = s := Set.Finite.coe_toFinset _
    have hUeq : (⟨U, hU⟩ : basisComponent b) = e t :=
      Subtype.ext (by simp [e, ht, hs])
    have hAt' : IsAtom t := by
      rw [← bool_isAtom_orderIso_iff B e t, ← hUeq]
      exact hAt
    obtain ⟨i, hi⟩ := Finset.isAtom_iff.mp hAt'
    refine ⟨i, ?_⟩
    have hUval : U = (e t).1 := congrArg Subtype.val hUeq
    simpa [e, hi, Set.image_singleton] using hUval
  · rintro ⟨i, rfl⟩
    have hmem : (𝕜 ∙ b i) ∈ basisComponent b :=
      (mem_basisComponent_iff b _).mpr ⟨{i}, by simp [Set.image_singleton]⟩
    refine ⟨hmem, ?_⟩
    have hAt := (bool_isAtom_orderIso_iff B e ({i} : Finset ι)).mpr (Finset.isAtom_singleton i)
    have heq : e ({i} : Finset ι) = ⟨𝕜 ∙ b i, hmem⟩ :=
      Subtype.ext (by simp [e, Set.image_singleton])
    change IsComponentAtom (Submodule 𝕜 E) (basisComponent b) hB ⟨𝕜 ∙ b i, hmem⟩
    rwa [← heq]

private lemma natCard_basisComponent {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) : Nat.card (basisComponent b) = 2 ^ Fintype.card ι := by
  classical
  let _ := ofFiniteDimSubmodule 𝕜 E
  let hB := basisComponent_mem_ofFiniteDimSubmodule b
  let B := boolAlg (basisComponent b) hB
  let e : {a : basisComponent b // @IsAtom (basisComponent b) B.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder (basisComponent b) B).toOrderBot a} ≃ ι :=
    { toFun := fun a ↦ Classical.choose ((basisComponent_isAtom_iff b a.1.1).mp ⟨a.1.2, a.2⟩)
      invFun := fun i ↦ ⟨⟨𝕜 ∙ b i, ((basisComponent_isAtom_iff b (𝕜 ∙ b i)).mpr ⟨i, rfl⟩).1⟩,
        ((basisComponent_isAtom_iff b (𝕜 ∙ b i)).mpr ⟨i, rfl⟩).2⟩
      left_inv := fun a ↦ Subtype.ext (Subtype.ext
        (Classical.choose_spec ((basisComponent_isAtom_iff b a.1.1).mp ⟨a.1.2, a.2⟩)).symm)
      right_inv := fun i ↦ by
        have hspec := Classical.choose_spec
          ((basisComponent_isAtom_iff b (𝕜 ∙ b i)).mp
            ((basisComponent_isAtom_iff b (𝕜 ∙ b i)).mpr ⟨i, rfl⟩))
        exact (orthonormalBasis_span_singleton_inj b hspec).symm }
  have hfin : Finite (basisComponent b) := by
    let f : Finset ι → basisComponent b :=
      fun s ↦ ⟨Submodule.span 𝕜 (b '' (s : Set ι)), (mem_basisComponent_iff b _).mpr ⟨s, rfl⟩⟩
    exact Finite.of_surjective f fun ⟨W, hW⟩ ↦ by
      obtain ⟨s, hs⟩ := (mem_basisComponent_iff b W).mp hW
      exact ⟨(Set.toFinite s).toFinset, Subtype.ext (by simp [f, hs])⟩
  rw [bool_natCard_eq_two_pow_atoms B, Nat.card_congr e, Nat.card_eq_fintype_card]

private lemma isMaximalComponent_basisComponent
    (b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E) :
    @IsMaximalComponent (Submodule 𝕜 E) (ofFiniteDimSubmodule 𝕜 E) (basisComponent b) := by
  classical
  let _ := ofFiniteDimSubmodule 𝕜 E
  refine ⟨basisComponent_mem_ofFiniteDimSubmodule b, fun B' hB' hsub ↦ ?_⟩
  obtain ⟨b', hb'⟩ := ofFiniteDimSubmodule_component_subset_orthonormalBasis hB'
  have hfin' : (basisComponent b').Finite := by
    let f : Finset (Fin (Module.finrank 𝕜 E)) → Submodule 𝕜 E :=
      fun s ↦ Submodule.span 𝕜 (b' '' (s : Set (Fin (Module.finrank 𝕜 E))))
    refine (Set.finite_range f).subset fun W hW ↦ ?_
    obtain ⟨s, hs⟩ := (mem_basisComponent_iff b' W).mp hW
    exact ⟨(Set.toFinite s).toFinset, by simp [f, hs]⟩
  have hcard : (basisComponent b').ncard ≤ (basisComponent b).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      natCard_basisComponent b, natCard_basisComponent b']
  exact Set.Subset.antisymm
    (hb'.trans (Set.eq_of_subset_of_ncard_le (hsub.trans hb') hcard hfin').symm.subset) hsub

omit [Nontrivial E] in
private lemma exists_orthonormalBasis_of_pairwise_ortho_atoms (S : Set (Submodule 𝕜 E))
    (hS_at : ∀ K ∈ S, Module.finrank 𝕜 K = 1) (hS_orth : S.Pairwise (· ⟂ ·)) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      S ⊆ Set.range fun i ↦ 𝕜 ∙ b i := by
  classical
  have hchoice : ∀ K : S, ∃ v : E, ‖v‖ = 1 ∧ K.1 = 𝕜 ∙ v := by
    intro ⟨K, hKS⟩
    have hK1 : Module.finrank 𝕜 K = 1 := hS_at K hKS
    have hKne : K ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hK1; exact one_ne_zero hK1.symm
    obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
    let v : E := ((‖w‖ : 𝕜)⁻¹) • w
    have hv0 : v ≠ 0 :=
      smul_ne_zero (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hw0)) hw0
    have hKeq : 𝕜 ∙ v = K := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem v K).mpr (K.smul_mem _ hwK))
      (by rw [finrank_span_singleton hv0, hK1])
    exact ⟨v, norm_smul_inv_norm hw0, hKeq.symm⟩
  let u : S → E := fun K ↦ Classical.choose (hchoice K)
  have hu_norm : ∀ K : S, ‖u K‖ = 1 := fun K ↦ (Classical.choose_spec (hchoice K)).1
  have hu_span : ∀ K : S, K.1 = 𝕜 ∙ u K := fun K ↦ (Classical.choose_spec (hchoice K)).2
  have hu_inj : Function.Injective u := fun K₁ K₂ heq ↦
    Subtype.ext (by rw [hu_span K₁, hu_span K₂, heq])
  have hu_orth : Orthonormal 𝕜 ((↑) : Set.range u → E) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, K₁, rfl⟩ ⟨_, K₂, rfl⟩
    split_ifs with hij
    · have hK : K₁ = K₂ := hu_inj (Subtype.ext_iff.mp hij)
      subst hK; rw [inner_self_eq_norm_sq_to_K, hu_norm K₁]; norm_num
    · have hK : K₁ ≠ K₂ := fun h ↦ hij (Subtype.ext (congrArg u h))
      exact (Submodule.isOrtho_iff_inner_eq.mp (hS_orth K₁.2 K₂.2 (fun h ↦ hK (Subtype.ext h))))
        (u K₁) (by rw [hu_span K₁]; exact Submodule.mem_span_singleton_self _)
        (u K₂) (by rw [hu_span K₂]; exact Submodule.mem_span_singleton_self _)
  obtain ⟨U, b₀, hsub, hb₀⟩ := hu_orth.exists_orthonormalBasis_extension
  let e : U ≃ Fin (Module.finrank 𝕜 E) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀.toBasis).symm
  let b := b₀.reindex e
  refine ⟨b, fun K hK ↦ ?_⟩
  have hmemU : u ⟨K, hK⟩ ∈ U := Finset.mem_coe.mp (hsub ⟨⟨K, hK⟩, rfl⟩)
  refine ⟨e ⟨u ⟨K, hK⟩, hmemU⟩, ?_⟩
  have hbe : b (e ⟨u ⟨K, hK⟩, hmemU⟩) = b₀ ⟨u ⟨K, hK⟩, hmemU⟩ := by simp [b]
  change 𝕜 ∙ b (e ⟨u ⟨K, hK⟩, hmemU⟩) = K
  rw [hbe, hb₀]; exact (hu_span ⟨K, hK⟩).symm

/-- **Examples 2 & 3 (`main.tex:1024-1058`)**: The partial Boolean algebra
`ofFiniteDimSubmodule 𝕜 E` of subspaces of a nontrivial finite-dimensional inner product space `E`
over `𝕜` (`ℝ` or `ℂ`) is `Module.finrank 𝕜 E`-dimensional. -/
theorem isNDimPBA_ofFiniteDimSubmodule :
    @IsNDimPBA (Submodule 𝕜 E) (ofFiniteDimSubmodule 𝕜 E) (Module.finrank 𝕜 E) := by
  classical
  let P := ofFiniteDimSubmodule 𝕜 E
  let _ := P
  have hAtom_iff : ∀ K : Submodule 𝕜 E,
      @IsAtom (Submodule 𝕜 E) P.toPartialOrder.toPreorder P.toOrderBot K ↔
        Module.finrank 𝕜 K = 1 := fun K ↦
    (isAtom_iff_of_le_bot P.toPartialOrder P.toOrderBot Submodule.instPartialOrder
      Submodule.instOrderBot ofFiniteDimSubmodule_le_iff ofFiniteDimSubmodule_bot K).trans
      (ofFiniteDimSubmodule_isAtom_iff K)
  have hFrame_iff : ∀ E' : Set (Submodule 𝕜 E), IsFrame (Submodule 𝕜 E) E' ↔
      ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
        E' = Set.range (fun i ↦ 𝕜 ∙ b i) := fun E' ↦ by
    constructor
    · intro hE'
      obtain ⟨b, hbsub⟩ := exists_orthonormalBasis_of_pairwise_ortho_atoms E'
        (fun K hK ↦ (hAtom_iff K).mp (hE'.isAtom hK))
        (fun K hK L hL hKL ↦
          (ofFiniteDimSubmodule_orthogonal_iff K L).mp (hE'.orthogonal hK hL hKL))
      refine ⟨b, Set.Subset.antisymm hbsub ?_⟩
      rintro _ ⟨i, rfl⟩
      by_contra hmem
      have hK_at := (hAtom_iff _).mpr (finrank_span_singleton (b.orthonormal.ne_zero i))
      refine (isFrame_iff_not_exists_atom.mp hE').2.2 ⟨𝕜 ∙ b i, hK_at, hmem, fun L hLE' ↦ ?_⟩
      obtain ⟨j, rfl⟩ := hbsub hLE'
      rw [ofFiniteDimSubmodule_orthogonal_iff]
      exact orthonormalBasis_span_singleton_pairwise_ortho b ⟨i, rfl⟩ ⟨j, rfl⟩
        (fun heq ↦ (fun h ↦ hmem (by rw [h]; exact hLE'))
          (orthonormalBasis_span_singleton_inj b heq))
    · rintro ⟨b, rfl⟩
      refine isFrame_iff_not_exists_atom.mpr ⟨?_, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact (hAtom_iff _).mpr (finrank_span_singleton (b.orthonormal.ne_zero i))
      · intro K hK L hL hKL
        rw [ofFiniteDimSubmodule_orthogonal_iff]
        exact orthonormalBasis_span_singleton_pairwise_ortho b hK hL hKL
      · rintro ⟨K, hKat, -, hKorth⟩
        have hK1 : Module.finrank 𝕜 K = 1 := (hAtom_iff K).mp hKat
        have hKne : K ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hK1; exact one_ne_zero hK1.symm
        obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
        have hzero : ∀ i : Fin (Module.finrank 𝕜 E), inner 𝕜 (b i) v = 0 := fun i ↦ by
          have hor := (ofFiniteDimSubmodule_orthogonal_iff K (𝕜 ∙ b i)).mp (hKorth _ ⟨i, rfl⟩)
          have hvi : inner 𝕜 v (b i) = 0 :=
            (Submodule.isOrtho_iff_inner_eq.mp hor) v hvK (b i)
              (Submodule.mem_span_singleton_self (b i))
          rw [← inner_conj_symm, hvi, map_zero]
        exact hv0 (by rw [← b.sum_repr' v]; simp [hzero])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    have hU' : U ≠ ⊥ := by rwa [ofFiniteDimSubmodule_bot] at hU
    obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'
    exact ⟨𝕜 ∙ v, (hAtom_iff _).mpr (finrank_span_singleton hv0),
      (ofFiniteDimSubmodule_le_iff _ _).mpr ((Submodule.span_singleton_le_iff_mem v U).mpr hvU)⟩
  · intro S hSat hSorth
    obtain ⟨b, hbsub⟩ := exists_orthonormalBasis_of_pairwise_ortho_atoms S
      (fun K hK ↦ (hAtom_iff K).mp (hSat K hK))
      (fun K hK L hL hKL ↦ (ofFiniteDimSubmodule_orthogonal_iff K L).mp (hSorth hK hL hKL))
    exact ⟨Set.range (fun i ↦ 𝕜 ∙ b i), (hFrame_iff _).mpr ⟨b, rfl⟩, hbsub⟩
  · intro E' hE'; obtain ⟨b, rfl⟩ := (hFrame_iff E').mp hE'
    exact ⟨Set.finite_range _, by
      rw [Set.ncard_range_of_injective (orthonormalBasis_span_singleton_inj b),
        Nat.card_eq_fintype_card, Fintype.card_fin]⟩
  · intro E' hE'; obtain ⟨b, rfl⟩ := (hFrame_iff E').mp hE'
    have hBat : ComponentAtoms (Submodule 𝕜 E) (basisComponent b)
        (basisComponent_mem_ofFiniteDimSubmodule b) = Set.range (fun i ↦ 𝕜 ∙ b i) := by
      ext U; rw [mem_componentAtoms_iff, basisComponent_isAtom_iff]; simp [Set.mem_range, eq_comm]
    refine ⟨basisComponent b, ⟨isMaximalComponent_basisComponent b,
      basisComponent_mem_ofFiniteDimSubmodule b, hBat⟩, fun B' ⟨_, hB', hB'at⟩ ↦ ?_⟩
    have hsub : basisComponent b ⊆ B' := by
      intro U hU
      obtain ⟨s, rfl⟩ := (mem_basisComponent_iff b U).mp hU
      have hfin : s.Finite := Set.toFinite s
      rw [← hfin.coe_toFinset]
      induction hfin.toFinset using Finset.induction_on with
      | empty => simpa [ofFiniteDimSubmodule_bot] using bot_mem hB'
      | @insert i s _ ih =>
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
        have hiB' : (𝕜 ∙ b i) ∈ B' :=
          (mem_componentAtoms_iff.mp (by rw [hB'at]; exact ⟨i, rfl⟩)).1
        have hcomp : Compatible (𝕜 ∙ b i)
            (Submodule.span 𝕜 (b '' (s : Set (Fin (Module.finrank 𝕜 E))))) :=
          compatible_iff.mpr ⟨B', hB', hiB', ih⟩
        have hsup_eq : hcomp.sup =
            (𝕜 ∙ b i) ⊔ Submodule.span 𝕜 (b '' (s : Set (Fin (Module.finrank 𝕜 E)))) := by
          have hlub : @IsLUB _ P.toPartialOrder.toPreorder.toLE
              {(𝕜 ∙ b i), Submodule.span 𝕜 (b '' (s : Set (Fin (Module.finrank 𝕜 E))))}
              ((𝕜 ∙ b i) ⊔ Submodule.span 𝕜 (b '' (s : Set (Fin (Module.finrank 𝕜 E))))) := by
            refine ⟨?_, fun X hX ↦ ?_⟩
            · rintro X (rfl | rfl) <;> rw [ofFiniteDimSubmodule_le_iff]
              · exact le_sup_left
              · exact le_sup_right
            · rw [ofFiniteDimSubmodule_le_iff]
              exact sup_le ((ofFiniteDimSubmodule_le_iff _ _).mp (hX (Set.mem_insert _ _)))
                ((ofFiniteDimSubmodule_le_iff _ _).mp
                  (hX (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          exact @IsLUB.unique _ P.toPartialOrder _ _ _ hcomp.isLUB_sup hlub
        simpa [hsup_eq] using hcomp.sup_mem hB' hiB' ih
    exact (isMaximalComponent_basisComponent b).2 B' hB' hsub
  · intro U; obtain ⟨B, hB, hUB⟩ := mem_component U
    obtain ⟨b, hb⟩ := ofFiniteDimSubmodule_component_subset_orthonormalBasis hB
    have hBat : ComponentAtoms (Submodule 𝕜 E) (basisComponent b)
        (basisComponent_mem_ofFiniteDimSubmodule b) = Set.range (fun i ↦ 𝕜 ∙ b i) := by
      ext K; rw [mem_componentAtoms_iff, basisComponent_isAtom_iff]; simp [Set.mem_range, eq_comm]
    exact ⟨Set.range (fun i ↦ 𝕜 ∙ b i), (hFrame_iff _).mpr ⟨b, rfl⟩, basisComponent b,
      isMaximalComponent_basisComponent b, ⟨basisComponent_mem_ofFiniteDimSubmodule b, hBat⟩,
      hb hUB⟩
  · intro B hB; obtain ⟨b, hb⟩ := ofFiniteDimSubmodule_component_subset_orthonormalBasis hB
    have hBat : ComponentAtoms (Submodule 𝕜 E) (basisComponent b)
        (basisComponent_mem_ofFiniteDimSubmodule b) = Set.range (fun i ↦ 𝕜 ∙ b i) := by
      ext K; rw [mem_componentAtoms_iff, basisComponent_isAtom_iff]; simp [Set.mem_range, eq_comm]
    exact ⟨Set.range (fun i ↦ 𝕜 ∙ b i), (hFrame_iff _).mpr ⟨b, rfl⟩, basisComponent b,
      isMaximalComponent_basisComponent b, ⟨basisComponent_mem_ofFiniteDimSubmodule b, hBat⟩, hb⟩

/-- Specialization of `isNDimPBA_ofFiniteDimSubmodule` to `ℝ³` (`EuclideanSpace ℝ (Fin 3)`,
Example 2 in §8.1). -/
theorem isNDimPBA_euclideanSpace_real_three :
    @IsNDimPBA (Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 3))) 3 := by
  simpa [finrank_euclideanSpace_fin] using
    isNDimPBA_ofFiniteDimSubmodule (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))

/-- Specialization of `isNDimPBA_ofFiniteDimSubmodule` to `ℂⁿ` (`EuclideanSpace ℂ (Fin n)` for
`1 ≤ n`, Example 3 in §8.1). -/
theorem isNDimPBA_euclideanSpace_complex {n : ℕ} (hn : 1 ≤ n) :
    let _ : Nontrivial (EuclideanSpace ℂ (Fin n)) := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, by
      intro h; have := congrArg (· ⟨0, hn⟩) h; simp at this⟩⟩
    @IsNDimPBA (Submodule ℂ (EuclideanSpace ℂ (Fin n)))
      (ofFiniteDimSubmodule ℂ (EuclideanSpace ℂ (Fin n))) n := by
  intro _
  simpa [finrank_euclideanSpace_fin] using
    isNDimPBA_ofFiniteDimSubmodule (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n))

/-- Whenever `2 ≤ Module.finrank 𝕜 E`, `ofFiniteDimSubmodule 𝕜 E` possesses at least two distinct
frames (for example from an orthonormal basis `b` and a frame containing `𝕜 ∙ (b 0 + b 1)`). -/
theorem exists_two_distinct_frames_of_two_le_finrank
    (hdim : 2 ≤ Module.finrank 𝕜 E) :
    let _ := ofFiniteDimSubmodule 𝕜 E
    ∃ E₁ E₂ : Set (Submodule 𝕜 E),
      IsFrame (Submodule 𝕜 E) E₁ ∧ IsFrame (Submodule 𝕜 E) E₂ ∧ E₁ ≠ E₂ := by
  let P := ofFiniteDimSubmodule 𝕜 E
  let _ := P
  have hndim := isNDimPBA_ofFiniteDimSubmodule (𝕜 := 𝕜) (E := E)
  have hAtom_of : ∀ K : Submodule 𝕜 E, Module.finrank 𝕜 K = 1 →
      @IsAtom (Submodule 𝕜 E) P.toPartialOrder.toPreorder P.toOrderBot K := fun K hK ↦
    (isAtom_iff_of_le_bot P.toPartialOrder P.toOrderBot Submodule.instPartialOrder
      Submodule.instOrderBot ofFiniteDimSubmodule_le_iff ofFiniteDimSubmodule_bot K).mpr
      ((ofFiniteDimSubmodule_isAtom_iff K).mpr hK)
  let b := stdOrthonormalBasis 𝕜 E
  let i₀ : Fin (Module.finrank 𝕜 E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank 𝕜 E) := ⟨1, by omega⟩
  let E₁ : Set (Submodule 𝕜 E) := Set.range (fun i ↦ 𝕜 ∙ b i)
  have hE₁ : IsFrame (Submodule 𝕜 E) E₁ := by
    have hPair : E₁.Pairwise Orthogonal := fun K hK L hL hKL ↦ by
      rw [ofFiniteDimSubmodule_orthogonal_iff]
      exact orthonormalBasis_span_singleton_pairwise_ortho b hK hL hKL
    have hAt : ∀ K ∈ E₁,
        @IsAtom (Submodule 𝕜 E) P.toPartialOrder.toPreorder P.toOrderBot K := by
      rintro _ ⟨i, rfl⟩; exact hAtom_of _ (finrank_span_singleton (b.orthonormal.ne_zero i))
    obtain ⟨E', hE', hsub⟩ := hndim.subset_frame E₁ hAt hPair
    have hncard_le : E'.ncard ≤ E₁.ncard := by
      rw [frame_ncard_eq hndim hE',
        Set.ncard_range_of_injective (orthonormalBasis_span_singleton_inj b),
        Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (Set.eq_of_subset_of_ncard_le hsub hncard_le (frame_finite hndim hE')) ▸ hE'
  let v : E := b i₀ + b i₁
  have h00 : inner 𝕜 (b i₀) (b i₀) = (1 : 𝕜) :=
    (orthonormal_iff_ite.mp b.orthonormal i₀ i₀).trans (by simp)
  have h01 : inner 𝕜 (b i₀) (b i₁) = 0 :=
    (orthonormal_iff_ite.mp b.orthonormal i₀ i₁).trans
      (ite_eq_right_iff.mpr (by simp [i₀, i₁, Fin.ext_iff]))
  have h10 : inner 𝕜 (b i₁) (b i₀) = 0 :=
    (orthonormal_iff_ite.mp b.orthonormal i₁ i₀).trans
      (ite_eq_right_iff.mpr (by simp [i₀, i₁, Fin.ext_iff]))
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have hinner : inner 𝕜 (b i₀) v = 0 := by rw [h0, inner_zero_right]
    rw [inner_add_right, h00, h01, add_zero] at hinner
    exact one_ne_zero hinner
  have hvAt := hAtom_of _ (finrank_span_singleton hv0)
  obtain ⟨E₂, hE₂, hvE₂⟩ := hndim.subset_frame {𝕜 ∙ v}
    (fun K hK ↦ by simpa using hK ▸ hvAt) (Set.pairwise_singleton _ _)
  refine ⟨E₁, E₂, hE₁, hE₂, fun heq ↦ ?_⟩
  obtain ⟨i, hi⟩ := heq ▸ hvE₂ (Set.mem_singleton _)
  have hvbi : v ∈ 𝕜 ∙ b i := by
    have hsub : (𝕜 ∙ v) = 𝕜 ∙ b i := hi.symm
    rw [← hsub]; exact Submodule.mem_span_singleton_self v
  rcases Submodule.mem_span_singleton.mp hvbi with ⟨c, hc⟩
  by_cases hi₀ : i = i₀
  · subst hi₀
    have h1 : inner 𝕜 (b i₁) v = 1 := by simp [v, inner_add_right, h10]
    have h0 : inner 𝕜 (b i₁) v = 0 := by rw [← hc, inner_smul_right, h10, mul_zero]
    rw [h0] at h1; exact zero_ne_one h1
  · have h1 : inner 𝕜 (b i₀) v = 1 := by simp [v, inner_add_right, h01]
    have h0 : inner 𝕜 (b i₀) v = 0 := by
      rw [← hc, inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal i₀ i).trans
        (ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hi₀))), mul_zero]
    rw [h0] at h1; exact zero_ne_one h1

end SubspaceExamples

end Examples

/-! ### 3. Certainty Models and Maximal Models (§9) -/

section CertaintyAndMaximalModels

variable {U : Type u} {V : Type v} [PartialBooleanAlgebra V]

/-- An initial formula `e : U` is **primitive** relative to `g : U → V` when `g e` is an atom
of `V`. -/
def IsPrimitive (g : U → V) (e : U) : Prop :=
  IsAtom (g e)

/-- Definitional expansion of `IsPrimitive`. -/
theorem isPrimitive_def (g : U → V) (e : U) : IsPrimitive g e = IsAtom (g e) := by rfl

/-- Equivalence characterization of `IsPrimitive`. -/
@[simp, grind =]
theorem isPrimitive_iff {g : U → V} {e : U} : IsPrimitive g e ↔ IsAtom (g e) := Iff.rfl

/-- The **pure-state certainty model** `𝔐_e = {e}^* = {q | g e ≤ g q}` associated with an
initial formula `e : U`. -/
def pureCertaintyModel (g : U → V) (e : U) : Set U := clusterStar g {e}

/-- Definitional expansion of `pureCertaintyModel`. -/
theorem pureCertaintyModel_def (g : U → V) (e : U) :
    pureCertaintyModel g e = clusterStar g {e} := by rfl

/-- Membership characterization of `pureCertaintyModel g e`: `q ∈ pureCertaintyModel g e` iff
`g e ≤ g q`. -/
@[simp, grind =]
theorem mem_pureCertaintyModel_iff {g : U → V} {e q : U} :
    q ∈ pureCertaintyModel g e ↔ g e ≤ g q := by
  simp [pureCertaintyModel_def, mem_clusterStar_iff]

/-- Every pure-state certainty model based on a primitive formula `e` is a model of `𝒯_g`. -/
theorem isModel_pureCertaintyModel {g : U → V} {e : U} (he : IsPrimitive g e) :
    IsModel (pureCertaintyModel g e) (inducedTheory g) :=
  (isCluster_singleton_of_ne_bot he.ne_bot).isModel_clusterStar

/-- The **support-state certainty model** `𝔐_a = {a}^* = {q | g a ≤ g q}` associated with an
initial formula `a : U`. -/
def supportCertaintyModel (g : U → V) (a : U) : Set U := clusterStar g {a}

/-- Definitional expansion of `supportCertaintyModel`. -/
theorem supportCertaintyModel_def (g : U → V) (a : U) :
    supportCertaintyModel g a = clusterStar g {a} := by rfl

/-- Membership characterization of `supportCertaintyModel g a`: `q ∈ supportCertaintyModel g a`
iff `g a ≤ g q`. -/
@[simp, grind =]
theorem mem_supportCertaintyModel_iff {g : U → V} {a q : U} :
    q ∈ supportCertaintyModel g a ↔ g a ≤ g q := by
  simp [supportCertaintyModel_def, mem_clusterStar_iff]

/-- Every support-state certainty model with `g a ≠ ⊥` (in particular with `⊥ < g a` and
`¬ IsAtom (g a)`) is a model of `𝒯_g`. -/
theorem isModel_supportCertaintyModel {g : U → V} {a : U} (ha : g a ≠ ⊥) :
    IsModel (supportCertaintyModel g a) (inducedTheory g) :=
  (isCluster_singleton_of_ne_bot ha).isModel_clusterStar

/-- A model `M` of `inducedTheory g` is **maximal** if it is not a proper subset of any other
model of `inducedTheory g`. -/
def IsMaximalModel (g : U → V) (M : Set U) : Prop :=
  IsModel M (inducedTheory g) ∧ ∀ M' : Set U, IsModel M' (inducedTheory g) → M ⊆ M' → M' = M

/-- Definitional expansion of `IsMaximalModel`. -/
theorem isMaximalModel_def (g : U → V) (M : Set U) :
    IsMaximalModel g M =
      (IsModel M (inducedTheory g) ∧
        ∀ M' : Set U, IsModel M' (inducedTheory g) → M ⊆ M' → M' = M) := by rfl

/-- Equivalence characterization of `IsMaximalModel`. -/
@[simp, grind =]
theorem isMaximalModel_iff_def {g : U → V} {M : Set U} :
    IsMaximalModel g M ↔
      IsModel M (inducedTheory g) ∧
        ∀ M' : Set U, IsModel M' (inducedTheory g) → M ⊆ M' → M' = M := Iff.rfl

/-- **Corollary (`maxmod`, §9)** for any nonempty model `M`: `M` is maximal among models of
`inducedTheory g` if and only if every `p ∉ M` is orthogonal (via `g`) to some `q ∈ M`. -/
theorem isMaximalModel_iff_of_nonempty {g : U → V} {M : Set U}
    (hM : IsModel M (inducedTheory g)) (hne : M.Nonempty) :
    IsMaximalModel g M ↔ ∀ p ∉ M, ∃ q ∈ M, Orthogonal (g p) (g q) := by
  refine ⟨fun hmax p hpM ↦ ?_, fun horth ↦ ⟨hM, fun M' hM' hsub ↦ ?_⟩⟩
  · by_contra hno
    push Not at hno
    have hpbot : g p ≠ ⊥ := fun hbot ↦ by
      obtain ⟨q, hqM⟩ := hne
      exact hno q hqM (hbot ▸ orthogonal_bot_left (g q))
    have hC : IsCluster g (insert p M) := by
      rw [isCluster_iff]
      refine ⟨⟨p, Set.mem_insert p M⟩, fun x hx y hy ↦ ?_⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hxM <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyM
      · exact fun h ↦ hpbot (orthogonal_self_iff.mp h)
      · exact hno y hyM
      · exact fun h ↦ hno x hxM h.symm
      · exact fun h ↦ not_isModel_of_mem_orthogonal hxM hyM h hM
    have hM' : IsModel (clusterStar g (insert p M)) (inducedTheory g) := hC.isModel_clusterStar
    have hsub : M ⊆ clusterStar g (insert p M) :=
      (Set.subset_insert p M).trans (subset_clusterStar g (insert p M))
    have heq : clusterStar g (insert p M) = M := hmax.2 _ hM' hsub
    exact hpM (heq ▸ subset_clusterStar g (insert p M) (Set.mem_insert p M))
  · refine Set.Subset.antisymm (fun p hpM' ↦ ?_) hsub
    by_contra hpM
    obtain ⟨q, hqM, hpq⟩ := horth p hpM
    exact not_isModel_of_mem_orthogonal hpM' (hsub hqM) hpq hM'

/-- **Corollary (`maxmod`, §9)**: When `g : U → V` is surjective, a model `M` of
`inducedTheory g` is maximal if and only if every `p ∉ M` is orthogonal (via `g`) to some
`q ∈ M`. -/
theorem isMaximalModel_iff {g : U → V} (hg : Function.Surjective g) {M : Set U}
    (hM : IsModel M (inducedTheory g)) :
    IsMaximalModel g M ↔ ∀ p ∉ M, ∃ q ∈ M, Orthogonal (g p) (g q) :=
  isMaximalModel_iff_of_nonempty hM (isCluster_of_isModel hg hM).nonempty

end CertaintyAndMaximalModels

/-! ### 4. Kochen–Specker Property and Model-Theoretic Criterion (§10) -/

section KochenSpeckerProperty

section KSDefs

variable {U : Type u} {V : Type v}

/-- An `n`-dimensional partial Boolean algebra `V` is **nontrivial** (`IsNontrivialNDim V n`) if
it is `n`-dimensional and possesses at least two distinct frames. -/
def IsNontrivialNDim (V : Type v) [PartialBooleanAlgebra V] (n : ℕ) : Prop :=
  IsNDimPBA V n ∧ ∃ E₁ E₂ : Set V, IsFrame V E₁ ∧ IsFrame V E₂ ∧ E₁ ≠ E₂

/-- Definitional expansion of `IsNontrivialNDim`. -/
theorem isNontrivialNDim_def (V : Type v) [PartialBooleanAlgebra V] (n : ℕ) :
    IsNontrivialNDim V n =
      (IsNDimPBA V n ∧ ∃ E₁ E₂ : Set V, IsFrame V E₁ ∧ IsFrame V E₂ ∧ E₁ ≠ E₂) := by rfl

/-- Equivalence characterization of `IsNontrivialNDim`. -/
@[simp, grind =]
theorem isNontrivialNDim_iff [PartialBooleanAlgebra V] {n : ℕ} :
    IsNontrivialNDim V n ↔
      IsNDimPBA V n ∧ ∃ E₁ E₂ : Set V, IsFrame V E₁ ∧ IsFrame V E₂ ∧ E₁ ≠ E₂ := Iff.rfl

/-- Every `IsNontrivialNDim V n` carries `IsNDimPBA V n`. -/
theorem IsNontrivialNDim.isNDimPBA [PartialBooleanAlgebra V] {n : ℕ} (h : IsNontrivialNDim V n) :
    IsNDimPBA V n := h.1

/-- `ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 3))` is a nontrivial `3`-dimensional partial
Boolean algebra. -/
theorem isNontrivialNDim_euclideanSpace_real_three :
    let _ := ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 3))
    IsNontrivialNDim (Submodule ℝ (EuclideanSpace ℝ (Fin 3))) 3 := by
  let _ := ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 3))
  refine ⟨isNDimPBA_euclideanSpace_real_three, ?_⟩
  simpa using
    exists_two_distinct_frames_of_two_le_finrank (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
      (by simp)

/-- A **KS-function** (`def:ks`) on `V` is a `{false, true}`-valuation on the atoms of `V`
assigning `true` to one and only one atom of every frame. -/
def IsKSFunction (V : Type v) [PartialBooleanAlgebra V] (f : {a : V // IsAtom a} → Bool) : Prop :=
  ∀ E : Set V, IsFrame V E → ∃! a : {a : V // IsAtom a}, a.1 ∈ E ∧ f a = true

/-- Definitional expansion of `IsKSFunction`. -/
theorem isKSFunction_def (V : Type v) [PartialBooleanAlgebra V]
    (f : {a : V // IsAtom a} → Bool) :
    IsKSFunction V f =
      ∀ E : Set V, IsFrame V E → ∃! a : {a : V // IsAtom a}, a.1 ∈ E ∧ f a = true := by rfl

/-- Equivalence characterization of `IsKSFunction`. -/
@[simp, grind =]
theorem isKSFunction_iff [PartialBooleanAlgebra V] {f : {a : V // IsAtom a} → Bool} :
    IsKSFunction V f ↔
      ∀ E : Set V, IsFrame V E → ∃! a : {a : V // IsAtom a}, a.1 ∈ E ∧ f a = true := Iff.rfl

/-- A partial Boolean algebra `V` has the **KS-property** (`HasKSProperty V`, `def:ks`) if it
admits a KS-function. -/
def HasKSProperty (V : Type v) [PartialBooleanAlgebra V] : Prop :=
  ∃ f : {a : V // IsAtom a} → Bool, IsKSFunction V f

/-- Definitional expansion of `HasKSProperty`. -/
theorem hasKSProperty_def (V : Type v) [PartialBooleanAlgebra V] :
    HasKSProperty V = ∃ f : {a : V // IsAtom a} → Bool, IsKSFunction V f := by rfl

/-- Equivalence characterization of `HasKSProperty`. -/
@[simp, grind =]
theorem hasKSProperty_iff [PartialBooleanAlgebra V] :
    HasKSProperty V ↔ ∃ f : {a : V // IsAtom a} → Bool, IsKSFunction V f := Iff.rfl

/-- A **pre-frame** (`def:preframe`) relative to `g : U → V` is a set `F ⊆ U` of primitive
formulæ on which `g` is injective and whose image `g '' F` is a frame of `V`. -/
def IsPreFrame (V : Type v) [PartialBooleanAlgebra V] (g : U → V) (F : Set U) : Prop :=
  (∀ p ∈ F, IsPrimitive g p) ∧ Set.InjOn g F ∧ IsFrame V (g '' F)

/-- Definitional expansion of `IsPreFrame`. -/
theorem isPreFrame_def (V : Type v) [PartialBooleanAlgebra V] (g : U → V) (F : Set U) :
    IsPreFrame V g F = ((∀ p ∈ F, IsPrimitive g p) ∧ Set.InjOn g F ∧ IsFrame V (g '' F)) := by
  rfl

/-- Equivalence characterization of `IsPreFrame`. -/
@[simp, grind =]
theorem isPreFrame_iff [PartialBooleanAlgebra V] {g : U → V} {F : Set U} :
    IsPreFrame V g F ↔ (∀ p ∈ F, IsPrimitive g p) ∧ Set.InjOn g F ∧ IsFrame V (g '' F) := Iff.rfl

end KSDefs

variable {U : Type u} {V : Type v} [PartialBooleanAlgebra V]

/-- Every pre-frame in an `n`-dimensional partial Boolean algebra is finite of cardinality `n`. -/
theorem isPreFrame_finite {n : ℕ} (hV : IsNDimPBA V n) {g : U → V} {F : Set U}
    (hF : IsPreFrame V g F) : F.Finite :=
  (frame_finite hV hF.2.2).of_finite_image hF.2.1

/-- Every pre-frame in an `n`-dimensional partial Boolean algebra has `ncard = n`. -/
theorem isPreFrame_ncard {n : ℕ} (hV : IsNDimPBA V n) {g : U → V} {F : Set U}
    (hF : IsPreFrame V g F) : F.ncard = n := by
  rw [← hF.2.1.ncard_image, frame_ncard_eq hV hF.2.2]

/-- Every element of a pre-frame is primitive. -/
theorem IsPreFrame.isPrimitive {g : U → V} {F : Set U} (hF : IsPreFrame V g F) {p : U}
    (hp : p ∈ F) : IsPrimitive g p :=
  hF.1 p hp

/-- The image `g '' F` of a pre-frame is a frame. -/
theorem IsPreFrame.isFrame_image {g : U → V} {F : Set U} (hF : IsPreFrame V g F) :
    IsFrame V (g '' F) :=
  hF.2.2

/-- **Lemma (`lem:preKS`, §10)**: Every model `M` of `inducedTheory g` meets any pre-frame `F`
in at most one element (`(M ∩ F).Subsingleton`). -/
theorem isModel_inter_isPreFrame_subsingleton {g : U → V} {M F : Set U}
    (hM : IsModel M (inducedTheory g)) (hF : IsPreFrame V g F) :
    (M ∩ F).Subsingleton := by
  intro p ⟨hpM, hpF⟩ q ⟨hqM, hqF⟩
  by_contra hpq
  have hgpq : g p ≠ g q := fun h ↦ hpq (hF.2.1 hpF hqF h)
  have horth : Orthogonal (g p) (g q) :=
    hF.2.2.orthogonal (Set.mem_image_of_mem g hpF) (Set.mem_image_of_mem g hqF) hgpq
  exact not_isModel_of_mem_orthogonal hpM hqM horth hM

/-- Consequence of `lem:preKS`: for any model `M` and pre-frame `F`, `M ∩ F` is either empty or
a singleton. -/
theorem isModel_inter_isPreFrame_eq_empty_or_singleton {g : U → V} {M F : Set U}
    (hM : IsModel M (inducedTheory g)) (hF : IsPreFrame V g F) :
    M ∩ F = ∅ ∨ ∃ p : U, M ∩ F = {p} :=
  (isModel_inter_isPreFrame_subsingleton hM hF).eq_empty_or_singleton

/-- Unique selected primitive formula `a_F ∈ F` for a pre-frame `F` under a KS-function `f`. -/
private lemma existsUnique_ksSelection {f : {a : V // IsAtom a} → Bool} (hf : IsKSFunction V f)
    {g : U → V} {F : Set U} (hF : IsPreFrame V g F) :
    ∃! p : U, ∃ hpF : p ∈ F, f ⟨g p, isPrimitive_iff.mp (hF.isPrimitive hpF)⟩ = true := by
  obtain ⟨a, ⟨haE, hfa⟩, ha_uniq⟩ := hf (g '' F) hF.isFrame_image
  obtain ⟨p, hpF, hgp⟩ := haE
  have hfp : f ⟨g p, isPrimitive_iff.mp (hF.isPrimitive hpF)⟩ = true := by
    have ha_eq : (⟨g p, isPrimitive_iff.mp (hF.isPrimitive hpF)⟩ : {a : V // IsAtom a}) = a :=
      Subtype.ext hgp
    simpa [ha_eq] using hfa
  refine ⟨p, ⟨hpF, hfp⟩, fun q ⟨hqF, hfq⟩ ↦ ?_⟩
  have hq_eq : (⟨g q, isPrimitive_iff.mp (hF.isPrimitive hqF)⟩ : {a : V // IsAtom a}) = a :=
    ha_uniq ⟨g q, isPrimitive_iff.mp (hF.isPrimitive hqF)⟩ ⟨Set.mem_image_of_mem g hqF, hfq⟩
  have hval : g q = a.1 := congrArg Subtype.val hq_eq
  exact hF.2.1 hqF hpF (hval.trans hgp.symm)

/-- The canonical choice `a_F` selecting the unique `p ∈ F` with `f ⟨g p, _⟩ = true`. -/
noncomputable def ksSelection {f : {a : V // IsAtom a} → Bool} (hf : IsKSFunction V f)
    (g : U → V) (F : Set U) (hF : IsPreFrame V g F) : U :=
  Classical.choose (existsUnique_ksSelection hf hF)

/-- Defining property of `ksSelection`. -/
theorem ksSelection_mem {f : {a : V // IsAtom a} → Bool} (hf : IsKSFunction V f)
    {g : U → V} {F : Set U} (hF : IsPreFrame V g F) :
    ksSelection hf g F hF ∈ F :=
  (Classical.choose_spec (existsUnique_ksSelection hf hF)).1.1

/-- `f` assigns `true` to `g (ksSelection hf g F hF)`. -/
theorem ksSelection_eval {f : {a : V // IsAtom a} → Bool} (hf : IsKSFunction V f)
    {g : U → V} {F : Set U} (hF : IsPreFrame V g F) :
    f ⟨g (ksSelection hf g F hF), isPrimitive_iff.mp (hF.isPrimitive (ksSelection_mem hf hF))⟩ =
      true :=
  (Classical.choose_spec (existsUnique_ksSelection hf hF)).1.2

/-- **Lemma (`lem:aF`, §10)**: Given a KS-function `f`, an `n`-dimensional PBA `V`, and a
surjection `g : U → V`, the collection `C = {a_F | F pre-frame}` is a cluster for `g`. -/
theorem isCluster_ksSelection {n : ℕ} (hV : IsNDimPBA V n) {g : U → V}
    (hg : Function.Surjective g) {f : {a : V // IsAtom a} → Bool} (hf : IsKSFunction V f) :
    IsCluster g
      {p : U | ∃ (F : Set U) (hF : IsPreFrame V g F), p = ksSelection hf g F hF} := by
  classical
  rw [isCluster_iff]
  refine ⟨?_, fun p hp q hq horth ↦ ?_⟩
  · obtain ⟨a, ha, -⟩ := hV.atomic ⊤ (PartialBooleanAlgebra.bot_ne_top V).symm
    obtain ⟨E, hE, -⟩ := hV.subset_frame {a} (fun x hx ↦ by simpa using hx ▸ ha)
      (Set.pairwise_singleton _ _)
    let pick : E → U := fun e ↦ Classical.choose (hg e.1)
    have hpick : ∀ e : E, g (pick e) = e.1 := fun e ↦ Classical.choose_spec (hg e.1)
    let F : Set U := Set.range pick
    have hF : IsPreFrame V g F := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨e, rfl⟩
        rw [isPrimitive_iff, hpick e]
        exact hE.isAtom e.2
      · rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hge
        rw [hpick e₁, hpick e₂] at hge
        have : e₁ = e₂ := Subtype.ext hge
        rw [this]
      · have himg : g '' F = E := by
          ext b
          refine ⟨?_, fun hb ↦ ⟨pick ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩, hpick ⟨b, hb⟩⟩⟩
          rintro ⟨_, ⟨e, rfl⟩, rfl⟩
          rw [hpick e]; exact e.2
        rwa [himg]
    exact ⟨ksSelection hf g F hF, F, hF, rfl⟩
  · obtain ⟨F₁, hF₁, rfl⟩ := hp
    obtain ⟨F₂, hF₂, rfl⟩ := hq
    let p := ksSelection hf g F₁ hF₁
    let q := ksSelection hf g F₂ hF₂
    have hp_at : IsAtom (g p) := isPrimitive_iff.mp (hF₁.isPrimitive (ksSelection_mem hf hF₁))
    have hq_at : IsAtom (g q) := isPrimitive_iff.mp (hF₂.isPrimitive (ksSelection_mem hf hF₂))
    have hpair_at : ∀ x ∈ ({g p, g q} : Set V), IsAtom x := by
      rintro x (rfl | rfl)
      · exact hp_at
      · exact hq_at
    have hpair_orth : ({g p, g q} : Set V).Pairwise Orthogonal := by
      rintro x (rfl | rfl) y (rfl | rfl) hxy
      · exact absurd rfl hxy
      · exact horth
      · exact horth.symm
      · exact absurd rfl hxy
    obtain ⟨E, hE, hsub⟩ := hV.subset_frame {g p, g q} hpair_at hpair_orth
    have hpE : g p ∈ E := hsub (Set.mem_insert _ _)
    have hqE : g q ∈ E := hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    obtain ⟨a, _, ha_uniq⟩ := hf E hE
    have hpa : (⟨g p, hp_at⟩ : {a : V // IsAtom a}) = a :=
      ha_uniq ⟨g p, hp_at⟩ ⟨hpE, ksSelection_eval hf hF₁⟩
    have hqa : (⟨g q, hq_at⟩ : {a : V // IsAtom a}) = a :=
      ha_uniq ⟨g q, hq_at⟩ ⟨hqE, ksSelection_eval hf hF₂⟩
    have hgpq : g p = g q := congrArg Subtype.val (hpa.trans hqa.symm)
    rw [hgpq, orthogonal_self_iff] at horth
    exact hq_at.ne_bot horth

/-- **Theorem (`thm:ksmod`, §10)**: A nontrivial `n`-dimensional partial Boolean algebra `V` (or
any `n`-dimensional PBA `V`) has the KS-property if and only if there exists a model `M` of
`inducedTheory g` meeting every pre-frame in a singleton (`(M ∩ F).ncard = 1`). -/
theorem hasKSProperty_iff_exists_model_inter_preFrame {n : ℕ} (hV : IsNDimPBA V n)
    {g : U → V} (hg : Function.Surjective g) :
    HasKSProperty V ↔
      ∃ M : Set U, IsModel M (inducedTheory g) ∧
        ∀ F : Set U, IsPreFrame V g F → (M ∩ F).ncard = 1 := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨M, hM, hinter⟩ ↦ ?_⟩
  · let C : Set U :=
      {p : U | ∃ (F : Set U) (hF : IsPreFrame V g F), p = ksSelection hf g F hF}
    have hC : IsCluster g C := isCluster_ksSelection hV hg hf
    refine ⟨clusterStar g C, hC.isModel_clusterStar, fun F hF ↦ ?_⟩
    have hsub : (clusterStar g C ∩ F).Subsingleton :=
      isModel_inter_isPreFrame_subsingleton hC.isModel_clusterStar hF
    have hne : (clusterStar g C ∩ F).Nonempty :=
      ⟨ksSelection hf g F hF,
        subset_clusterStar g C ⟨F, hF, rfl⟩, ksSelection_mem hf hF⟩
    obtain ⟨p, hp⟩ := hsub.eq_empty_or_singleton.resolve_left hne.ne_empty
    rw [hp, Set.ncard_singleton]
  · let f : {a : V // IsAtom a} → Bool := fun a ↦
      if ∃ p ∈ M, g p = a.1 then true else false
    refine ⟨f, fun E hE ↦ ?_⟩
    let pick : E → U := fun e ↦ Classical.choose (hg e.1)
    have hpick : ∀ e : E, g (pick e) = e.1 := fun e ↦ Classical.choose_spec (hg e.1)
    let F : Set U := Set.range pick
    have hF : IsPreFrame V g F := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨e, rfl⟩
        rw [isPrimitive_iff, hpick e]
        exact hE.isAtom e.2
      · rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hge
        rw [hpick e₁, hpick e₂] at hge
        rw [Subtype.ext hge]
      · have himg : g '' F = E := by
          ext b
          refine ⟨?_, fun hb ↦ ⟨pick ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩, hpick ⟨b, hb⟩⟩⟩
          rintro ⟨_, ⟨e, rfl⟩, rfl⟩
          rw [hpick e]; exact e.2
        rwa [himg]
    obtain ⟨p, hpMF⟩ := Set.ncard_eq_one.mp (hinter F hF)
    have hpM : p ∈ M := (hpMF ▸ Set.mem_singleton p : p ∈ M ∩ F).1
    have hpF : p ∈ F := (hpMF ▸ Set.mem_singleton p : p ∈ M ∩ F).2
    have hgpE : g p ∈ E := by
      obtain ⟨e, he⟩ := hpF
      rw [← he, hpick e]
      exact e.2
    let a₀ : {a : V // IsAtom a} := ⟨g p, isPrimitive_iff.mp (hF.isPrimitive hpF)⟩
    have hfa₀ : f a₀ = true := ite_eq_left_iff.mpr fun h ↦ absurd ⟨p, hpM, rfl⟩ h
    refine ⟨a₀, ⟨hgpE, hfa₀⟩, fun a ⟨haE, hfa⟩ ↦ ?_⟩
    have hex : ∃ q ∈ M, g q = a.1 := by
      by_contra hno
      simp [f, hno] at hfa
    obtain ⟨q, hqM, hqa⟩ := hex
    by_contra hne
    have horth : Orthogonal (g q) (g p) := by
      rw [hqa]
      exact hE.orthogonal haE hgpE (fun h ↦ hne (Subtype.ext h))
    exact not_isModel_of_mem_orthogonal hqM hpM horth hM

/-- Nontrivial variant of `thm:ksmod` matching `IsNontrivialNDim V n`. -/
theorem hasKSProperty_iff_exists_model_inter_preFrame_of_nontrivial {n : ℕ}
    (hV : IsNontrivialNDim V n) {g : U → V} (hg : Function.Surjective g) :
    HasKSProperty V ↔
      ∃ M : Set U, IsModel M (inducedTheory g) ∧
        ∀ F : Set U, IsPreFrame V g F → (M ∩ F).ncard = 1 :=
  hasKSProperty_iff_exists_model_inter_preFrame hV.isNDimPBA hg

/-- **Corollary (`cor:noKS`, §10)**: A partial Boolean algebra fails to have the KS-property if
and only if every model `M` of `inducedTheory g` is disjoint from some pre-frame `F`. -/
theorem not_hasKSProperty_iff {n : ℕ} (hV : IsNDimPBA V n) {g : U → V}
    (hg : Function.Surjective g) :
    ¬ HasKSProperty V ↔
      ∀ M : Set U, IsModel M (inducedTheory g) → ∃ F : Set U, IsPreFrame V g F ∧ M ∩ F = ∅ := by
  rw [hasKSProperty_iff_exists_model_inter_preFrame hV hg]
  push Not
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ ?_⟩
  · obtain ⟨F, hF, hnc⟩ := h M hM
    refine ⟨F, hF, ?_⟩
    rcases isModel_inter_isPreFrame_eq_empty_or_singleton hM hF with hempty | ⟨p, hp⟩
    · exact hempty
    · exact False.elim (hnc (by rw [hp, Set.ncard_singleton]))
  · obtain ⟨F, hF, hempty⟩ := h M hM
    refine ⟨F, hF, ?_⟩
    rw [hempty, Set.ncard_empty]
    exact zero_ne_one

end KochenSpeckerProperty

end Papers.arxiv_2608_09262
