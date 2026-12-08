module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Agnew, "On Local Finiteness of
   Modal K4 Algebras", arXiv:2606.02941, https://arxiv.org/abs/2606.02941. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.KripkeSemantics
public import PaperLib.Order.BooleanAlgebra.Atomic

/-!
# Modal Subalgebras, General Frames, Tuned Partitions, and Local Finiteness

This module develops normal modal subalgebras of modal algebras, local finiteness of modal algebras,
general frames and their Jónsson–Tarski dual representation, set partitions and $R$-tuned
refinements, the Blok–Shapirovsky equivalence between general-frame tunability and local finiteness
of the dual modal algebra, finite $p$-morphic quotient frames induced by tuned partitions, and the
finite model property for locally finite modal algebras.

## Main declarations

- `ModalAlgebra.Subalgebra`, `ModalAlgebra.Subalgebra.closure`, `ModalHom.range`,
  `ModalHom.rangeRestrict`, `ModalHom.equivRange`: modal subalgebras, generated modal
  subalgebras, and image subalgebras.
- `ModalAlgebra.IsLocallyFinite`, `ModalEquiv.isLocallyFinite_iff`, `ModalAlgebra.IsK4`,
  `ModalAlgebra.isK4_iff_diamond_diamond_le`: local finiteness and the $K4$ transitivity axiom.
- `KripkeFrame.GeneralFrame`, `ModalAlgebra.canonicalGeneralFrame`,
  `ModalAlgebra.stoneGeneralFrameEquiv`: general frames on $(W, R)$ and Jónsson–Tarski isomorphism
  between every modal algebra and its canonical general frame.
- `KripkeFrame.IsSetPartition`, `KripkeFrame.IsPartitionRefinement`, `KripkeFrame.IsRTuned`,
  `KripkeFrame.GeneralFrame.IsTunable`, `KripkeFrame.IsTunable`: set partitions, partition
  refinements, $R$-tuned partitions, and tunability of general and Kripke frames.
- `KripkeFrame.GeneralFrame.isLocallyFinite_iff_isTunable`,
  `KripkeFrame.isLocallyFinite_complexAlgebra_iff_isTunable`: local finiteness of the dual modal
  algebra is equivalent to tunability of the frame.
- `KripkeFrame.IsSetPartition.blockOf`, `KripkeFrame.IsRTuned.quotientRel`,
  `KripkeFrame.IsRTuned.satisfies_quotientRel_iff`,
  `KripkeFrame.exists_finite_quotient_refuting_of_isTunable`: finite $p$-morphic quotient frames of
  tuned partitions and finite Kripke countermodels for tunable frames.
-/

@[expose] public section

open scoped Function

/-! ### Normal modal subalgebras and closure -/

namespace ModalAlgebra

/-- A modal subalgebra of a normal modal algebra `α` is a Boolean subalgebra closed under the
necessity operator `ModalAlgebra.box`. -/
protected structure Subalgebra (α : Type*) [ModalAlgebra α] extends BooleanSubalgebra α where
  /-- Closure under the necessity operator `ModalAlgebra.box`. -/
  box_mem' : ∀ {a : α}, a ∈ carrier → ModalAlgebra.box a ∈ carrier

namespace Subalgebra
section Basic
variable {α β : Type*} [ModalAlgebra α] [ModalAlgebra β]

/-- `SetLike` instance viewing a `ModalAlgebra.Subalgebra α` as a subset of `α`. -/
instance instSetLike : SetLike (ModalAlgebra.Subalgebra α) α where
  coe S := S.carrier
  coe_injective S T h := by
    obtain ⟨⟨⟨_, _, _⟩, _, _⟩, _⟩ := S; obtain ⟨⟨⟨_, _, _⟩, _, _⟩, _⟩ := T; congr

/-- Partial order on `ModalAlgebra.Subalgebra α` by set inclusion. -/
instance instPartialOrder : PartialOrder (ModalAlgebra.Subalgebra α) :=
  .ofSetLike (ModalAlgebra.Subalgebra α)

/-- Two modal subalgebras coincide iff they contain the same elements. -/
@[ext] theorem ext {S T : ModalAlgebra.Subalgebra α} (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T :=
  SetLike.ext h

@[simp, grind =] lemma mem_toBooleanSubalgebra {S : ModalAlgebra.Subalgebra α} {a : α} :
    a ∈ S.toBooleanSubalgebra ↔ a ∈ S := Iff.rfl

@[simp] lemma coe_toBooleanSubalgebra (S : ModalAlgebra.Subalgebra α) :
    (S.toBooleanSubalgebra : Set α) = S := rfl

@[simp, grind =] lemma mem_mk {B : BooleanSubalgebra α} {hbox} {a : α} :
    a ∈ mk B hbox ↔ a ∈ B := Iff.rfl

@[simp] lemma coe_mk (B : BooleanSubalgebra α) (hbox) : (mk B hbox : Set α) = B := rfl

/-- Every modal subalgebra contains `⊥`. -/
@[simp] theorem bot_mem (S : ModalAlgebra.Subalgebra α) : (⊥ : α) ∈ S :=
  S.toBooleanSubalgebra.bot_mem

/-- Every modal subalgebra contains `⊤`. -/
@[simp] theorem top_mem (S : ModalAlgebra.Subalgebra α) : (⊤ : α) ∈ S :=
  S.toBooleanSubalgebra.top_mem

/-- Modal subalgebras are closed under Boolean complement. -/
theorem compl_mem {S : ModalAlgebra.Subalgebra α} {a : α} (ha : a ∈ S) : aᶜ ∈ S :=
  S.toBooleanSubalgebra.compl_mem ha

@[simp, grind =] theorem compl_mem_iff {S : ModalAlgebra.Subalgebra α} {a : α} :
    aᶜ ∈ S ↔ a ∈ S := S.toBooleanSubalgebra.compl_mem_iff

/-- Modal subalgebras are closed under binary joins. -/
theorem sup_mem {S : ModalAlgebra.Subalgebra α} {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊔ b ∈ S := S.toBooleanSubalgebra.sup_mem ha hb

/-- Modal subalgebras are closed under binary meets. -/
theorem inf_mem {S : ModalAlgebra.Subalgebra α} {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊓ b ∈ S := S.toBooleanSubalgebra.inf_mem ha hb

/-- Modal subalgebras are closed under relative difference. -/
theorem sdiff_mem {S : ModalAlgebra.Subalgebra α} {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    a \ b ∈ S := S.toBooleanSubalgebra.sdiff_mem ha hb

/-- Modal subalgebras are closed under Heyting implication. -/
theorem himp_mem {S : ModalAlgebra.Subalgebra α} {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    a ⇨ b ∈ S := S.toBooleanSubalgebra.himp_mem ha hb

/-- Modal subalgebras are closed under finite `Finset.sup`. -/
theorem finset_sup_mem {ι : Type*} (S : ModalAlgebra.Subalgebra α) (s : Finset ι) (f : ι → α)
    (hf : ∀ i ∈ s, f i ∈ S) : s.sup f ∈ S :=
  Finset.sup_mem (S : Set α) S.bot_mem (fun _ ha _ hb ↦ S.sup_mem ha hb) s f hf

/-- Modal subalgebras are closed under finite `Finset.inf`. -/
theorem finset_inf_mem {ι : Type*} (S : ModalAlgebra.Subalgebra α) (s : Finset ι) (f : ι → α)
    (hf : ∀ i ∈ s, f i ∈ S) : s.inf f ∈ S :=
  Finset.inf_mem (S : Set α) S.top_mem (fun _ ha _ hb ↦ S.inf_mem ha hb) s f hf

/-- Modal subalgebras are closed under `ModalAlgebra.box`. -/
theorem box_mem {S : ModalAlgebra.Subalgebra α} {a : α} (ha : a ∈ S) : ModalAlgebra.box a ∈ S :=
  S.box_mem' ha

/-- Modal subalgebras are closed under the dual operator `ModalAlgebra.diamond`. -/
theorem diamond_mem {S : ModalAlgebra.Subalgebra α} {a : α} (ha : a ∈ S) :
    ModalAlgebra.diamond a ∈ S := by
  rw [ModalAlgebra.diamond_def]; exact S.compl_mem (S.box_mem (S.compl_mem ha))

/-- Induced `BooleanAlgebra` structure on the subtype `↥S` of a modal subalgebra `S`. -/
instance instBooleanAlgebraCoe (S : ModalAlgebra.Subalgebra α) : BooleanAlgebra S :=
  inferInstanceAs (BooleanAlgebra S.toBooleanSubalgebra)

/-- Induced `ModalAlgebra` structure on the subtype `↥S` of a modal subalgebra `S`. -/
instance instModalAlgebraCoe (S : ModalAlgebra.Subalgebra α) : ModalAlgebra S where
  box a := ⟨ModalAlgebra.box a.1, S.box_mem a.2⟩
  box_top := Subtype.ext ModalAlgebra.box_top
  box_inf a b := Subtype.ext (ModalAlgebra.box_inf a.1 b.1)

@[simp, norm_cast] lemma coe_bot (S : ModalAlgebra.Subalgebra α) : ((⊥ : S) : α) = ⊥ := rfl

@[simp, norm_cast] lemma coe_top (S : ModalAlgebra.Subalgebra α) : ((⊤ : S) : α) = ⊤ := rfl

@[simp, norm_cast] lemma coe_sup {S : ModalAlgebra.Subalgebra α} (a b : S) :
    ((a ⊔ b : S) : α) = (a : α) ⊔ b := rfl

@[simp, norm_cast] lemma coe_inf {S : ModalAlgebra.Subalgebra α} (a b : S) :
    ((a ⊓ b : S) : α) = (a : α) ⊓ b := rfl

@[simp, norm_cast] lemma coe_compl {S : ModalAlgebra.Subalgebra α} (a : S) :
    ((aᶜ : S) : α) = (a : α)ᶜ := rfl

@[simp, norm_cast] lemma coe_sdiff {S : ModalAlgebra.Subalgebra α} (a b : S) :
    ((a \ b : S) : α) = (a : α) \ b := rfl

@[simp, norm_cast] lemma coe_himp {S : ModalAlgebra.Subalgebra α} (a b : S) :
    ((a ⇨ b : S) : α) = (a : α) ⇨ b := rfl

@[simp, norm_cast] lemma coe_box {S : ModalAlgebra.Subalgebra α} (a : S) :
    ((ModalAlgebra.box a : S) : α) = ModalAlgebra.box (a : α) := rfl

@[simp, norm_cast] lemma coe_diamond {S : ModalAlgebra.Subalgebra α} (a : S) :
    ((ModalAlgebra.diamond a : S) : α) = ModalAlgebra.diamond (a : α) := by
  rw [ModalAlgebra.diamond_def, ModalAlgebra.diamond_def, coe_compl, coe_box, coe_compl]

@[simp, norm_cast] lemma coe_finset_sup {ι : Type*} {S : ModalAlgebra.Subalgebra α} (s : Finset ι)
    (f : ι → S) : ((s.sup f : S) : α) = s.sup (fun i ↦ (f i : α)) := by
  classical induction s using Finset.induction_on with | empty => rfl | insert _ _ _ ih => simp [ih]

@[simp, norm_cast] lemma coe_finset_inf {ι : Type*} {S : ModalAlgebra.Subalgebra α} (s : Finset ι)
    (f : ι → S) : ((s.inf f : S) : α) = s.inf (fun i ↦ (f i : α)) := by
  classical induction s using Finset.induction_on with | empty => rfl | insert _ _ _ ih => simp [ih]

/-- Canonical injective modal homomorphism `S → α` from a modal subalgebra into `α`. -/
def subtype (S : ModalAlgebra.Subalgebra α) : ModalHom S α where
  toBoundedLatticeHom := S.toBooleanSubalgebra.subtype
  map_box' _ := rfl

@[simp, grind =] lemma coe_subtype (S : ModalAlgebra.Subalgebra α) : ⇑S.subtype = Subtype.val :=
  rfl

@[simp, grind =] lemma subtype_apply (S : ModalAlgebra.Subalgebra α) (a : S) :
    S.subtype a = a.1 := rfl

/-- `S.subtype` is injective. -/
theorem subtype_injective (S : ModalAlgebra.Subalgebra α) : Function.Injective S.subtype :=
  Subtype.coe_injective

/-- Inclusion modal homomorphism `S → T` when `S ≤ T`. -/
def inclusion {S T : ModalAlgebra.Subalgebra α} (h : S ≤ T) : ModalHom S T where
  toBoundedLatticeHom := BooleanSubalgebra.inclusion h
  map_box' _ := rfl

@[simp, grind =] lemma coe_inclusion {S T : ModalAlgebra.Subalgebra α} (h : S ≤ T) :
    ⇑(inclusion h) = Set.inclusion h := rfl

@[simp, grind =] lemma inclusion_apply {S T : ModalAlgebra.Subalgebra α} (h : S ≤ T) (a : S) :
    inclusion h a = ⟨a.1, h a.2⟩ := rfl

/-- `ModalAlgebra.Subalgebra.inclusion h` is injective. -/
theorem inclusion_injective {S T : ModalAlgebra.Subalgebra α} (h : S ≤ T) :
    Function.Injective (inclusion h) := Set.inclusion_injective h

/-- The top modal subalgebra consisting of all elements of `α`. -/
instance instTop : Top (ModalAlgebra.Subalgebra α) where top := ⟨⊤, fun _ ↦ trivial⟩

@[simp, norm_cast] lemma coe_top_subalgebra :
    ((⊤ : ModalAlgebra.Subalgebra α) : Set α) = Set.univ := rfl

@[simp] lemma mem_top {a : α} : a ∈ (⊤ : ModalAlgebra.Subalgebra α) := trivial

/-- Modal isomorphism `(⊤ : ModalAlgebra.Subalgebra α) ≃ α`. -/
def topEquiv : ModalEquiv (⊤ : ModalAlgebra.Subalgebra α) α where
  toRelIso := BooleanSubalgebra.topEquiv
  map_box' _ := rfl

@[simp, grind =] lemma topEquiv_apply (a : (⊤ : ModalAlgebra.Subalgebra α)) :
    topEquiv a = a.1 := rfl

@[simp, grind =] lemma topEquiv_symm_apply (a : α) : topEquiv.symm a = ⟨a, trivial⟩ := rfl

/-- Binary intersection of modal subalgebras. -/
instance instInf : Min (ModalAlgebra.Subalgebra α) where
  min S T := ⟨S.toBooleanSubalgebra ⊓ T.toBooleanSubalgebra,
    fun ha ↦ ⟨S.box_mem ha.1, T.box_mem ha.2⟩⟩

@[simp, norm_cast] lemma coe_inf_subalgebra (S T : ModalAlgebra.Subalgebra α) :
    ((S ⊓ T : ModalAlgebra.Subalgebra α) : Set α) = (S : Set α) ∩ T := rfl

@[simp, grind =] lemma mem_inf {S T : ModalAlgebra.Subalgebra α} {a : α} :
    a ∈ S ⊓ T ↔ a ∈ S ∧ a ∈ T := Iff.rfl

/-- Arbitrary intersection of modal subalgebras. -/
instance instInfSet : InfSet (ModalAlgebra.Subalgebra α) where
  sInf 𝒮 :=
    { carrier := ⋂ S ∈ 𝒮, (S : Set α)
      bot_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.bot_mem
      compl_mem' := fun ha ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.compl_mem (Set.mem_iInter₂.mp ha S hS)
      supClosed' := supClosed_sInter <| Set.forall_mem_range.mpr fun S ↦
        supClosed_sInter <| Set.forall_mem_range.mpr fun _ ↦ S.toBooleanSubalgebra.supClosed
      infClosed' := infClosed_sInter <| Set.forall_mem_range.mpr fun S ↦
        infClosed_sInter <| Set.forall_mem_range.mpr fun _ ↦ S.toBooleanSubalgebra.infClosed
      box_mem' := fun ha ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.box_mem (Set.mem_iInter₂.mp ha S hS) }

@[simp, norm_cast] lemma coe_sInf (𝒮 : Set (ModalAlgebra.Subalgebra α)) :
    ((sInf 𝒮 : ModalAlgebra.Subalgebra α) : Set α) = ⋂ S ∈ 𝒮, (S : Set α) := rfl

@[simp, grind =] lemma mem_sInf {𝒮 : Set (ModalAlgebra.Subalgebra α)} {a : α} :
    a ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, a ∈ S := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]
  simp only [SetLike.mem_coe]

/-- Complete lattice structure on `ModalAlgebra.Subalgebra α` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (ModalAlgebra.Subalgebra α) :=
  { completeLatticeOfInf (ModalAlgebra.Subalgebra α) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    top := ⊤
    le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·)
    le_inf := fun _ _ _ h₁ h₂ _ ha ↦ ⟨h₁ ha, h₂ ha⟩
    inf_le_left := fun _ _ _ ↦ And.left
    inf_le_right := fun _ _ _ ↦ And.right }

/-- Default `Inhabited` instance on `ModalAlgebra.Subalgebra α` via `⊤`. -/
instance instInhabited : Inhabited (ModalAlgebra.Subalgebra α) := ⟨⊤⟩

/-- The modal subalgebra `ModalAlgebra.Subalgebra.closure s` generated by `s : Set α`. -/
def closure (s : Set α) : ModalAlgebra.Subalgebra α := sInf {S : ModalAlgebra.Subalgebra α | s ⊆ S}

lemma closure_def (s : Set α) :
    closure s = sInf {S : ModalAlgebra.Subalgebra α | s ⊆ S} := rfl

/-- Membership in `ModalAlgebra.Subalgebra.closure s` holds iff every modal subalgebra containing
`s` contains `a`. -/
theorem mem_closure {s : Set α} {a : α} :
    a ∈ closure s ↔ ∀ S : ModalAlgebra.Subalgebra α, s ⊆ S → a ∈ S := by
  rw [closure_def, mem_sInf]; rfl

/-- Every generator in `s` belongs to `ModalAlgebra.Subalgebra.closure s`. -/
@[simp] theorem subset_closure {s : Set α} : s ⊆ closure s :=
  fun _ ha ↦ mem_closure.mpr fun _ hS ↦ hS ha

/-- Elementwise form of `ModalAlgebra.Subalgebra.subset_closure`. -/
theorem mem_closure_of_mem {s : Set α} {a : α} (ha : a ∈ s) : a ∈ closure s := subset_closure ha

/-- Galois connection property of `ModalAlgebra.Subalgebra.closure`: `closure s ≤ S ↔ s ⊆ S`. -/
@[simp, grind =] theorem closure_le {s : Set α} {S : ModalAlgebra.Subalgebra α} :
    closure s ≤ S ↔ s ⊆ S := ⟨subset_closure.trans, fun h ↦ sInf_le h⟩

/-- Monotonicity of `ModalAlgebra.Subalgebra.closure`. -/
theorem closure_mono {s t : Set α} (hst : s ⊆ t) : closure s ≤ closure t :=
  closure_le.mpr (hst.trans subset_closure)

/-- Closing an already-closed modal subalgebra returns itself. -/
@[simp] theorem closure_eq (S : ModalAlgebra.Subalgebra α) : closure (S : Set α) = S :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) subset_closure

/-- Structural induction principle for `ModalAlgebra.Subalgebra.closure s`. -/
theorem closure_induction {s : Set α} {p : ∀ a ∈ closure s, Prop}
    (mem : ∀ a (ha : a ∈ s), p a (subset_closure ha)) (bot : p ⊥ (closure s).bot_mem)
    (sup : ∀ a ha b hb, p a ha → p b hb → p (a ⊔ b) ((closure s).sup_mem ha hb))
    (compl : ∀ a ha, p a ha → p aᶜ ((closure s).compl_mem ha))
    (box : ∀ a ha, p a ha → p (ModalAlgebra.box a) ((closure s).box_mem ha))
    {a : α} (ha : a ∈ closure s) : p a ha := by
  have inf ⦃x hx y hy⦄ (px : p x hx) (py : p y hy) : p (x ⊓ y) ((closure s).inf_mem hx hy) := by
    simpa [compl_sup] using compl _ _ (sup _ _ _ _ (compl x hx px) (compl y hy py))
  let S : ModalAlgebra.Subalgebra α :=
    { carrier := {x | ∃ hx : x ∈ closure s, p x hx}
      bot_mem' := ⟨(closure s).bot_mem, bot⟩
      compl_mem' := fun ⟨hx, px⟩ ↦ ⟨(closure s).compl_mem hx, compl _ hx px⟩
      supClosed' := fun _ ⟨hx, px⟩ _ ⟨hy, py⟩ ↦ ⟨(closure s).sup_mem hx hy, sup _ hx _ hy px py⟩
      infClosed' := fun _ ⟨hx, px⟩ _ ⟨hy, py⟩ ↦ ⟨(closure s).inf_mem hx hy, inf px py⟩
      box_mem' := fun ⟨hx, px⟩ ↦ ⟨(closure s).box_mem hx, box _ hx px⟩ }
  obtain ⟨_, px⟩ := closure_le (S := S).mpr (fun x hx ↦ ⟨subset_closure hx, mem x hx⟩) ha
  exact px

/-- Preimage of a modal subalgebra along a `ModalHom`. -/
def comap (f : ModalHom α β) (T : ModalAlgebra.Subalgebra β) : ModalAlgebra.Subalgebra α where
  toBooleanSubalgebra := T.toBooleanSubalgebra.comap f.toBoundedLatticeHom
  box_mem' ha := by change f (ModalAlgebra.box _) ∈ T; rw [map_box]; exact T.box_mem ha

@[simp, norm_cast] lemma coe_comap (f : ModalHom α β) (T : ModalAlgebra.Subalgebra β) :
    (T.comap f : Set α) = f ⁻¹' T := rfl

@[simp, grind =] lemma mem_comap {f : ModalHom α β} {T : ModalAlgebra.Subalgebra β} {a : α} :
    a ∈ T.comap f ↔ f a ∈ T := Iff.rfl

/-- Image of a modal subalgebra along a `ModalHom`. -/
def map (f : ModalHom α β) (S : ModalAlgebra.Subalgebra α) : ModalAlgebra.Subalgebra β where
  toBooleanSubalgebra := S.toBooleanSubalgebra.map f.toBoundedLatticeHom
  box_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨ModalAlgebra.box a, S.box_mem ha, map_box f a⟩

@[simp, norm_cast] lemma coe_map (f : ModalHom α β) (S : ModalAlgebra.Subalgebra α) :
    (S.map f : Set β) = f '' S := rfl

@[simp, grind =] lemma mem_map {f : ModalHom α β} {S : ModalAlgebra.Subalgebra α} {b : β} :
    b ∈ S.map f ↔ ∃ a ∈ S, f a = b := Iff.rfl

/-- `ModalAlgebra.Subalgebra.map f` commutes with `ModalAlgebra.Subalgebra.closure`. -/
theorem map_closure (f : ModalHom α β) (s : Set α) : (closure s).map f = closure (f '' s) := by
  refine le_antisymm ?_ (closure_le.mpr ?_)
  · rintro _ ⟨a, ha, rfl⟩
    exact (closure_le (S := (closure (f '' s)).comap f).mpr
      fun x hx ↦ subset_closure ⟨x, hx, rfl⟩) ha
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, subset_closure hx, rfl⟩
end Basic
end Subalgebra
end ModalAlgebra

namespace ModalHom
section Range
variable {α β : Type*} [ModalAlgebra α] [ModalAlgebra β]

/-- The image `ModalAlgebra.Subalgebra β` of a modal homomorphism `f : ModalHom α β`. -/
def range (f : ModalHom α β) : ModalAlgebra.Subalgebra β :=
  { toBooleanSubalgebra := ((⊤ : ModalAlgebra.Subalgebra α).map f).toBooleanSubalgebra.copy
      (Set.range f) (by simp)
    box_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨ModalAlgebra.box a, map_box f a⟩ }

@[simp, norm_cast] lemma coe_range (f : ModalHom α β) : (f.range : Set β) = Set.range f := rfl

@[simp, grind =] lemma mem_range {f : ModalHom α β} {b : β} : b ∈ f.range ↔ ∃ a : α, f a = b :=
  Iff.rfl

/-- Codomain restriction of `f : ModalHom α β` onto its image `f.range`. -/
def rangeRestrict (f : ModalHom α β) : ModalHom α f.range where
  toFun a := ⟨f a, ⟨a, rfl⟩⟩
  map_sup' a b := Subtype.ext (map_sup f a b)
  map_inf' a b := Subtype.ext (map_inf f a b)
  map_top' := Subtype.ext (map_top f)
  map_bot' := Subtype.ext (map_bot f)
  map_box' a := Subtype.ext (map_box f a)

@[simp, grind =] lemma coe_rangeRestrict_apply (f : ModalHom α β) (a : α) :
    (f.rangeRestrict a : β) = f a := rfl

/-- `f.rangeRestrict` is surjective onto `f.range`. -/
theorem rangeRestrict_surjective (f : ModalHom α β) : Function.Surjective f.rangeRestrict := by
  rintro ⟨_, ⟨a, rfl⟩⟩; exact ⟨a, rfl⟩

/-- Any injective modal homomorphism `f : ModalHom α β` induces `ModalEquiv α f.range`. -/
noncomputable def equivRange (f : ModalHom α β) (hf : Function.Injective f) :
    ModalEquiv α f.range :=
  ModalEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

@[simp, grind =] lemma coe_equivRange_apply (f : ModalHom α β) (hf : Function.Injective f)
    (a : α) : ((f.equivRange hf a : f.range) : β) = f a := rfl
end Range
end ModalHom

/-! ### Local finiteness and $K4$ modal algebras -/

namespace ModalAlgebra

/-- A modal algebra `α` is **locally finite** if every finite subset `s : Set α` generates a finite
modal subalgebra `ModalAlgebra.Subalgebra.closure s`. -/
class IsLocallyFinite (α : Type*) [ModalAlgebra α] : Prop where
  /-- Every finite subset generates a finite modal subalgebra. -/
  finite_closure : ∀ s : Set α, s.Finite → (ModalAlgebra.Subalgebra.closure s : Set α).Finite

@[simp, grind =] theorem isLocallyFinite_iff {α : Type*} [ModalAlgebra α] :
    IsLocallyFinite α ↔
      ∀ s : Set α, s.Finite → (ModalAlgebra.Subalgebra.closure s : Set α).Finite :=
  ⟨fun h ↦ h.finite_closure, fun h ↦ ⟨h⟩⟩

/-- Every finite modal algebra is locally finite. -/
instance instIsLocallyFiniteOfFinite (α : Type*) [ModalAlgebra α] [Finite α] :
    IsLocallyFinite α where finite_closure _ _ := Set.toFinite _

/-- Subtype finiteness for `ModalAlgebra.Subalgebra.closure s` in a locally finite modal
algebra. -/
theorem finite_coe_closure {α : Type*} [ModalAlgebra α] [IsLocallyFinite α] {s : Set α}
    (hs : s.Finite) : Finite ↥(ModalAlgebra.Subalgebra.closure s) :=
  (IsLocallyFinite.finite_closure s hs).to_subtype

end ModalAlgebra

namespace ModalAlgebra.Subalgebra

/-- Local finiteness is inherited by every modal subalgebra. -/
theorem isLocallyFinite {α : Type*} [ModalAlgebra α] [ModalAlgebra.IsLocallyFinite α]
    (S : ModalAlgebra.Subalgebra α) : ModalAlgebra.IsLocallyFinite S where
  finite_closure s hs := by
    have himg : ((ModalAlgebra.Subalgebra.closure s).map S.subtype : Set α) =
        S.subtype '' (ModalAlgebra.Subalgebra.closure s : Set S) := rfl
    rw [ModalAlgebra.Subalgebra.map_closure] at himg
    have hfin : (ModalAlgebra.Subalgebra.closure (S.subtype '' s) : Set α).Finite :=
      ModalAlgebra.IsLocallyFinite.finite_closure _ (hs.image S.subtype)
    rw [himg] at hfin
    exact hfin.of_finite_image S.subtype_injective.injOn

end ModalAlgebra.Subalgebra

namespace ModalEquiv

/-- Local finiteness transfers along modal isomorphisms. -/
theorem isLocallyFinite {α β : Type*} [ModalAlgebra α] [ModalAlgebra β]
    [ModalAlgebra.IsLocallyFinite α] (e : ModalEquiv α β) : ModalAlgebra.IsLocallyFinite β where
  finite_closure s hs := by
    have hmap := ModalAlgebra.Subalgebra.map_closure e.toModalHom (e.symm '' s)
    have himg : e.toModalHom '' (e.symm '' s) = s := by
      ext b; simp only [Set.mem_image, ModalEquiv.toModalHom_apply]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ by rw [← h, e.apply_symm_apply]; exact hx,
        fun hb ↦ ⟨e.symm b, ⟨b, hb, rfl⟩, e.apply_symm_apply b⟩⟩
    rw [himg] at hmap; rw [← hmap, ModalAlgebra.Subalgebra.coe_map]
    exact (ModalAlgebra.IsLocallyFinite.finite_closure _ (hs.image e.symm)).image e.toModalHom

/-- Modal isomorphisms preserve and reflect local finiteness. -/
theorem isLocallyFinite_iff {α β : Type*} [ModalAlgebra α] [ModalAlgebra β]
    (e : ModalEquiv α β) : ModalAlgebra.IsLocallyFinite α ↔ ModalAlgebra.IsLocallyFinite β :=
  ⟨fun _ ↦ e.isLocallyFinite, fun _ ↦ e.symm.isLocallyFinite⟩

end ModalEquiv

namespace ModalAlgebra

/-- A modal algebra `α` is a **$K4$ modal algebra** if it validates $\Box a \le \Box(\Box a)$ for
all $a \in \alpha$. -/
class IsK4 (α : Type*) [ModalAlgebra α] : Prop where
  /-- Transitivity of necessity: $\Box a \le \Box(\Box a)$ for all $a \in \alpha$. -/
  box_le_box_box : ∀ a : α, box a ≤ box (box a)

@[simp, grind =] theorem isK4_iff {α : Type*} [ModalAlgebra α] :
    IsK4 α ↔ ∀ a : α, box a ≤ box (box a) := ⟨fun h ↦ h.box_le_box_box, fun h ↦ ⟨h⟩⟩

/-- Dual $\Diamond$-characterization of $K4$ modal algebras:
`IsK4 α ↔ ∀ a : α, diamond (diamond a) ≤ diamond a`. -/
theorem isK4_iff_diamond_diamond_le {α : Type*} [ModalAlgebra α] :
    IsK4 α ↔ ∀ a : α, diamond (diamond a) ≤ diamond a := by
  rw [isK4_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · rw [diamond_def, diamond_def, compl_compl, compl_le_compl_iff_le]; exact h aᶜ
  · have ha := h aᶜ; rw [diamond_def, diamond_def, compl_compl, compl_le_compl_iff_le] at ha
    rwa [compl_compl] at ha

/-- In a $K4$ modal algebra, $\Diamond(\Diamond a) \le \Diamond a$ for all $a$. -/
theorem diamond_diamond_le_of_isK4 {α : Type*} [ModalAlgebra α] [IsK4 α] (a : α) :
    diamond (diamond a) ≤ diamond a := isK4_iff_diamond_diamond_le.mp ‹_› a

/-- For any $K4$ modal algebra `α`, `ultrafilterRel` on `PrimeFilter α` is transitive. -/
instance instIsTransUltrafilterRel {α : Type*} [ModalAlgebra α] [IsK4 α] :
    IsTrans (PrimeFilter α) (ultrafilterRel (α := α)) where
  trans P Q S hPQ hQS :=
    ultrafilterRel_trans_of_box_le_box_box IsK4.box_le_box_box P Q S hPQ hQS

end ModalAlgebra

namespace ModalAlgebra.Subalgebra

/-- Every modal subalgebra of a $K4$ modal algebra is a $K4$ modal algebra. -/
instance instIsK4 {α : Type*} [ModalAlgebra α] [ModalAlgebra.IsK4 α]
    (S : ModalAlgebra.Subalgebra α) : ModalAlgebra.IsK4 S where
  box_le_box_box a := ModalAlgebra.IsK4.box_le_box_box a.1

end ModalAlgebra.Subalgebra

namespace ModalEquiv

/-- Modal isomorphisms preserve and reflect `ModalAlgebra.IsK4`. -/
theorem isK4_iff {α β : Type*} [ModalAlgebra α] [ModalAlgebra β]
    (e : ModalEquiv α β) : ModalAlgebra.IsK4 α ↔ ModalAlgebra.IsK4 β := by
  simp only [ModalAlgebra.isK4_iff]
  refine ⟨fun h b ↦ ?_, fun h a ↦ ?_⟩
  · have ha := OrderIsoClass.map_le_map_iff e |>.mpr (h (e.symm b))
    simpa [map_box] using ha
  · have hb := h (e a)
    rw [← map_box e a, ← map_box e (ModalAlgebra.box a)] at hb
    exact (OrderIsoClass.map_le_map_iff e).mp hb

end ModalEquiv

namespace KripkeFrame.ComplexAlgebra

/-- On any transitive Kripke frame `(W, R)`, `ComplexAlgebra R` is a $K4$ modal algebra. -/
instance instIsK4 {W : Type*} (R : W → W → Prop) [IsTrans W R] :
    ModalAlgebra.IsK4 (KripkeFrame.ComplexAlgebra R) where
  box_le_box_box a :=
    (KripkeFrame.isTrans_iff_forall_boxRel_subset_boxRel (R := R)).mp ‹_›
      (KripkeFrame.ComplexAlgebra.ofSet.symm a)

/-- `ComplexAlgebra R` is a $K4$ modal algebra iff `R` is transitive. -/
theorem isK4_iff_isTrans {W : Type*} {R : W → W → Prop} :
    ModalAlgebra.IsK4 (KripkeFrame.ComplexAlgebra R) ↔ IsTrans W R := by
  rw [ModalAlgebra.isK4_iff, KripkeFrame.isTrans_iff_forall_boxRel_subset_boxRel]
  exact ⟨fun h X ↦ h (KripkeFrame.ComplexAlgebra.ofSet X),
    fun h a ↦ h (KripkeFrame.ComplexAlgebra.ofSet.symm a)⟩

end KripkeFrame.ComplexAlgebra

/-! ### General frames and Jónsson–Tarski general-frame duality -/

namespace KripkeFrame

/-- A **general frame** over `(W, R)` is a modal subalgebra `V` of `ComplexAlgebra R`. -/
abbrev GeneralFrame {W : Type*} (R : W → W → Prop) :=
  ModalAlgebra.Subalgebra (ComplexAlgebra R)

namespace GeneralFrame
section API
variable {W : Type*} {R : W → W → Prop}

/-- Predicate stating that `A : Set W` is an admissible proposition of the general frame `V`. -/
def MemSet (V : GeneralFrame R) (A : Set W) : Prop := ComplexAlgebra.ofSet (R := R) A ∈ V

@[simp, grind =] lemma memSet_iff {V : GeneralFrame R} {A : Set W} :
    V.MemSet A ↔ ComplexAlgebra.ofSet (R := R) A ∈ V := Iff.rfl

/-- Every general frame contains the empty set. -/
theorem empty_memSet (V : GeneralFrame R) : V.MemSet ∅ := V.bot_mem

/-- Every general frame contains `Set.univ`. -/
theorem univ_memSet (V : GeneralFrame R) : V.MemSet Set.univ := V.top_mem

/-- Admissible subsets are closed under set complement. -/
theorem compl_memSet {V : GeneralFrame R} {A : Set W} (hA : V.MemSet A) : V.MemSet Aᶜ :=
  V.compl_mem hA

/-- Admissible subsets are closed under binary union. -/
theorem union_memSet {V : GeneralFrame R} {A B : Set W} (hA : V.MemSet A) (hB : V.MemSet B) :
    V.MemSet (A ∪ B) := V.sup_mem hA hB

/-- Admissible subsets are closed under binary intersection. -/
theorem inter_memSet {V : GeneralFrame R} {A B : Set W} (hA : V.MemSet A) (hB : V.MemSet B) :
    V.MemSet (A ∩ B) := V.inf_mem hA hB

/-- Admissible subsets are closed under set difference. -/
theorem sdiff_memSet {V : GeneralFrame R} {A B : Set W} (hA : V.MemSet A) (hB : V.MemSet B) :
    V.MemSet (A \ B) := V.sdiff_mem hA hB

/-- Admissible subsets are closed under `boxRel R`. -/
theorem boxRel_memSet {V : GeneralFrame R} {A : Set W} (hA : V.MemSet A) :
    V.MemSet (boxRel R A) := V.box_mem hA

/-- Admissible subsets are closed under `diamondRel R`. -/
theorem diamondRel_memSet {V : GeneralFrame R} {A : Set W} (hA : V.MemSet A) :
    V.MemSet (diamondRel R A) := by
  have h := V.diamond_mem hA; rwa [ComplexAlgebra.diamond_ofSet] at h

/-- Admissible subsets are closed under finite unions over a `Finset`. -/
theorem biUnion_finset_memSet {ι : Type*} (V : GeneralFrame R) (s : Finset ι) (f : ι → Set W)
    (hf : ∀ i ∈ s, V.MemSet (f i)) : V.MemSet (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact V.union_memSet (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Admissible subsets are closed under finite intersections over a `Finset`. -/
theorem biInter_finset_memSet {ι : Type*} (V : GeneralFrame R) (s : Finset ι) (f : ι → Set W)
    (hf : ∀ i ∈ s, V.MemSet (f i)) : V.MemSet (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.set_biInter_insert]
    exact V.inter_memSet (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Admissible subsets are closed under `⋃₀` of a finite family of sets. -/
theorem sUnion_memSet {V : GeneralFrame R} {ℱ : Set (Set W)} (hfin : ℱ.Finite)
    (hV : ∀ A ∈ ℱ, V.MemSet A) : V.MemSet (⋃₀ ℱ) := by
  have heq : ⋃₀ ℱ = ⋃ A ∈ hfin.toFinset, A := by ext x; simp
  rw [heq]; exact V.biUnion_finset_memSet hfin.toFinset id fun A hA ↦ hV A (hfin.mem_toFinset.mp hA)

/-- Admissible subsets are closed under `⋂₀` of a finite family of sets. -/
theorem sInter_memSet {V : GeneralFrame R} {ℱ : Set (Set W)} (hfin : ℱ.Finite)
    (hV : ∀ A ∈ ℱ, V.MemSet A) : V.MemSet (⋂₀ ℱ) := by
  have heq : ⋂₀ ℱ = ⋂ A ∈ hfin.toFinset, A := by ext x; simp
  rw [heq]; exact V.biInter_finset_memSet hfin.toFinset id fun A hA ↦ hV A (hfin.mem_toFinset.mp hA)
end API
end GeneralFrame
end KripkeFrame

namespace ModalAlgebra

/-- The canonical general frame on `(PrimeFilter α, ultrafilterRel)` associated with `α`. -/
def canonicalGeneralFrame (α : Type*) [ModalAlgebra α] :
    KripkeFrame.GeneralFrame (ultrafilterRel (α := α)) := (stoneModalHom α).range

/-- **Jónsson–Tarski General-Frame Duality**: every modal algebra `α` is isomorphic via
`stoneModalHom α` to its canonical general frame `canonicalGeneralFrame α`. -/
noncomputable def stoneGeneralFrameEquiv (α : Type*) [ModalAlgebra α] :
    ModalEquiv α (canonicalGeneralFrame α) := (stoneModalHom α).equivRange stoneModalHom_injective

@[simp, grind =] theorem coe_stoneGeneralFrameEquiv_apply {α : Type*} [ModalAlgebra α] (a : α) :
    ((stoneGeneralFrameEquiv α a : canonicalGeneralFrame α) :
      KripkeFrame.ComplexAlgebra (ultrafilterRel (α := α))) = stoneModalHom α a := rfl

end ModalAlgebra

namespace UnimodalFormula

/-- Validity of a unimodal formula `φ` in a modal algebra `α`. -/
def AlgebraValid (α : Type*) [ModalAlgebra α] {P : Type*} (φ : UnimodalFormula P) : Prop :=
  ∀ v : P → α, evalModalAlgebra v φ = ⊤

lemma algebraValid_def (α : Type*) [ModalAlgebra α] {P : Type*} (φ : UnimodalFormula P) :
    AlgebraValid α φ = ∀ v : P → α, evalModalAlgebra v φ = ⊤ := rfl

@[simp, grind =] lemma algebraValid_iff {α : Type*} [ModalAlgebra α] {P : Type*}
    {φ : UnimodalFormula P} : AlgebraValid α φ ↔ ∀ v : P → α, evalModalAlgebra v φ = ⊤ := Iff.rfl

/-- Validity of a unimodal formula `φ` on a general frame `(W, R, V)`. -/
def GeneralFrameValid {W P : Type*} {R : W → W → Prop} (V : KripkeFrame.GeneralFrame R)
    (φ : UnimodalFormula P) : Prop :=
  ∀ v : P → Set W, (∀ p, V.MemSet (v p)) → ∀ w : W, satisfies R v w φ

lemma generalFrameValid_def {W P : Type*} {R : W → W → Prop} (V : KripkeFrame.GeneralFrame R)
    (φ : UnimodalFormula P) : GeneralFrameValid V φ =
      ∀ v : P → Set W, (∀ p, V.MemSet (v p)) → ∀ w : W, satisfies R v w φ := rfl

@[simp, grind =] lemma generalFrameValid_iff {W P : Type*} {R : W → W → Prop}
    {V : KripkeFrame.GeneralFrame R} {φ : UnimodalFormula P} :
    GeneralFrameValid V φ ↔
      ∀ v : P → Set W, (∀ p, V.MemSet (v p)) → ∀ w : W, satisfies R v w φ := Iff.rfl

end UnimodalFormula

namespace ModalEquiv

/-- Modal isomorphisms preserve and reflect `UnimodalFormula.AlgebraValid`. -/
theorem algebraValid_iff {α β P : Type*} [ModalAlgebra α] [ModalAlgebra β]
    (e : ModalEquiv α β) {φ : UnimodalFormula P} :
    UnimodalFormula.AlgebraValid α φ ↔ UnimodalFormula.AlgebraValid β φ := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := congrArg e.toModalHom (h (e.symm ∘ v))
    rw [UnimodalFormula.map_evalModalAlgebra, map_top] at hv
    have hcomp : (⇑e.toModalHom ∘ ⇑e.symm ∘ v) = v := funext fun p ↦ e.apply_symm_apply (v p)
    rwa [hcomp] at hv
  · apply e.injective
    change e.toModalHom (UnimodalFormula.evalModalAlgebra v φ) = e.toModalHom ⊤
    rw [UnimodalFormula.map_evalModalAlgebra, map_top]
    exact h (e ∘ v)

end ModalEquiv

namespace UnimodalFormula

/-- A general frame `(W, R, V)` and its dual modal algebra `↥V` validate the exact same unimodal
formulas. -/
theorem generalFrameValid_iff_algebraValid {W P : Type*} {R : W → W → Prop}
    (V : KripkeFrame.GeneralFrame R) (φ : UnimodalFormula P) :
    GeneralFrameValid V φ ↔ AlgebraValid V φ := by
  refine ⟨fun h v ↦ ?_, fun h v hv w ↦ ?_⟩
  · apply V.subtype_injective; rw [map_evalModalAlgebra, map_top]
    have hval : V.subtype ∘ v = fun p ↦ KripkeFrame.ComplexAlgebra.ofSet (R := R)
        (KripkeFrame.ComplexAlgebra.ofSet.symm (v p).1) := rfl
    rw [hval, ← ofSet_truthSet_eq_evalModalAlgebra]
    ext w
    exact ⟨fun _ ↦ trivial,
      fun _ ↦ h (fun p ↦ KripkeFrame.ComplexAlgebra.ofSet.symm (v p).1) (fun p ↦ (v p).2) w⟩
  · let v' : P → V := fun p ↦ ⟨KripkeFrame.ComplexAlgebra.ofSet (R := R) (v p), hv p⟩
    have heq := congrArg V.subtype (h v')
    rw [map_evalModalAlgebra, map_top] at heq
    have hcomp : V.subtype ∘ v' = fun p ↦ KripkeFrame.ComplexAlgebra.ofSet (R := R) (v p) := rfl
    rw [hcomp, ← ofSet_truthSet_eq_evalModalAlgebra] at heq
    have hw : w ∈ KripkeFrame.ComplexAlgebra.ofSet (R := R) (truthSet R v φ) := by
      rw [heq]; trivial
    exact hw

/-- Validity on the full general frame `⊤` coincides with Kripke frame validity `FrameValid R φ`. -/
@[grind =] theorem generalFrameValid_top_iff {W P : Type*} {R : W → W → Prop}
    {φ : UnimodalFormula P} :
    GeneralFrameValid (⊤ : KripkeFrame.GeneralFrame R) φ ↔ FrameValid R φ := by
  rw [generalFrameValid_iff, frameValid_iff]
  simp [KripkeFrame.GeneralFrame.MemSet]

/-- Kripke frame validity `FrameValid R φ` coincides with algebraic validity in
`ComplexAlgebra R`. -/
theorem frameValid_iff_algebraValid_complexAlgebra {W P : Type*} {R : W → W → Prop}
    {φ : UnimodalFormula P} :
    FrameValid R φ ↔ AlgebraValid (KripkeFrame.ComplexAlgebra R) φ := by
  rw [← generalFrameValid_top_iff, generalFrameValid_iff_algebraValid,
    ModalAlgebra.Subalgebra.topEquiv.algebraValid_iff]

end UnimodalFormula

/-! ### Partitions, refinements, $R$-tuned partitions, and tunability -/

namespace KripkeFrame
section Partitions
variable {W : Type*}

/-- `IsSetPartition P U` states that `P : Set (Set W)` is a partition of `U : Set W`: every block
in `P` is nonempty, distinct blocks are disjoint, and `⋃₀ P = U`. -/
structure IsSetPartition (P : Set (Set W)) (U : Set W) : Prop where
  /-- Every block of a partition is nonempty. -/
  nonempty_of_mem : ∀ {A : Set W}, A ∈ P → A.Nonempty
  /-- Distinct blocks of a partition are disjoint. -/
  pairwiseDisjoint : P.PairwiseDisjoint id
  /-- The union of all blocks equals `U`. -/
  sUnion_eq : ⋃₀ P = U

/-- Definitional characterization of `KripkeFrame.IsSetPartition`. -/
theorem isSetPartition_iff {P : Set (Set W)} {U : Set W} :
    IsSetPartition P U ↔ (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = U :=
  ⟨fun h ↦ ⟨fun _ hA ↦ h.nonempty_of_mem hA, h.pairwiseDisjoint, h.sUnion_eq⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨fun hA ↦ h₁ _ hA, h₂, h₃⟩⟩

namespace IsSetPartition

/-- Every block of a partition of `U` is a subset of `U`. -/
theorem subset_of_mem {P : Set (Set W)} {U A : Set W} (hP : IsSetPartition P U) (hA : A ∈ P) :
    A ⊆ U := hP.sUnion_eq ▸ Set.subset_sUnion_of_mem hA

/-- Every element of `U` belongs to some block of `P`. -/
theorem exists_mem_of_mem {P : Set (Set W)} {U : Set W} (hP : IsSetPartition P U) {x : W}
    (hx : x ∈ U) : ∃ A ∈ P, x ∈ A := by rwa [← hP.sUnion_eq, Set.mem_sUnion] at hx

/-- Blocks of a partition containing a common element are equal. -/
theorem eq_of_mem_of_mem {P : Set (Set W)} {U A B : Set W} (hP : IsSetPartition P U)
    (hA : A ∈ P) (hB : B ∈ P) {x : W} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hne; exact Set.disjoint_left.mp (hP.pairwiseDisjoint hA hB hne) hxA hxB

/-- Unique block existence for every element `x ∈ U`. -/
theorem existsUnique_mem {P : Set (Set W)} {U : Set W} (hP : IsSetPartition P U) {x : W}
    (hx : x ∈ U) : ∃! A : Set W, A ∈ P ∧ x ∈ A := by
  obtain ⟨A, hA, hxA⟩ := hP.exists_mem_of_mem hx
  exact ⟨A, ⟨hA, hxA⟩, fun B ⟨hB, hxB⟩ ↦ hP.eq_of_mem_of_mem hB hA hxB hxA⟩

/-- A partition of the empty set is empty. -/
theorem eq_empty_of_empty {P : Set (Set W)} (hP : IsSetPartition P ∅) : P = ∅ := by
  ext A; simp only [Set.mem_empty_iff_false, iff_false]; intro hA
  obtain ⟨x, hx⟩ := hP.nonempty_of_mem hA; exact hP.subset_of_mem hA hx

/-- A partition `P` of `U` is nonempty iff `U` is nonempty. -/
theorem nonempty_iff {P : Set (Set W)} {U : Set W} (hP : IsSetPartition P U) :
    P.Nonempty ↔ U.Nonempty := by
  refine ⟨fun ⟨A, hA⟩ ↦ (hP.nonempty_of_mem hA).mono (hP.subset_of_mem hA), fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨A, hA, -⟩ := hP.exists_mem_of_mem hx; exact ⟨A, hA⟩

end IsSetPartition

/-- `IsPartitionRefinement Q P` states that every element of `P` is a union of a subcollection of
elements of `Q`. -/
def IsPartitionRefinement (Q P : Set (Set W)) : Prop := ∀ A ∈ P, ∃ 𝒬 ⊆ Q, A = ⋃₀ 𝒬

lemma isPartitionRefinement_def (Q P : Set (Set W)) :
    IsPartitionRefinement Q P = ∀ A ∈ P, ∃ 𝒬 ⊆ Q, A = ⋃₀ 𝒬 := rfl

@[simp, grind =] lemma isPartitionRefinement_iff {Q P : Set (Set W)} :
    IsPartitionRefinement Q P ↔ ∀ A ∈ P, ∃ 𝒬 ⊆ Q, A = ⋃₀ 𝒬 := Iff.rfl

/-- Partition refinement is reflexive. -/
theorem IsPartitionRefinement.refl (P : Set (Set W)) : IsPartitionRefinement P P :=
  fun A hA ↦ ⟨{A}, Set.singleton_subset_iff.mpr hA, by simp⟩

/-- Partition refinement is transitive. -/
theorem IsPartitionRefinement.trans {R Q P : Set (Set W)} (hRQ : IsPartitionRefinement R Q)
    (hQP : IsPartitionRefinement Q P) : IsPartitionRefinement R P := by
  intro A hA
  obtain ⟨𝒬, h𝒬Q, rfl⟩ := hQP A hA
  refine ⟨{C ∈ R | ∃ B ∈ 𝒬, C ⊆ B}, fun _ hC ↦ hC.1, ?_⟩
  ext x; simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨B, hB𝒬, hxB⟩ ↦ ?_, fun ⟨C, ⟨_, B, hB𝒬, hCB⟩, hxC⟩ ↦ ⟨B, hB𝒬, hCB hxC⟩⟩
  obtain ⟨ℛ, hℛR, hB⟩ := hRQ B (h𝒬Q hB𝒬)
  rw [hB, Set.mem_sUnion] at hxB; obtain ⟨C, hCℛ, hxC⟩ := hxB
  exact ⟨C, ⟨hℛR hCℛ, B, hB𝒬, hB ▸ Set.subset_sUnion_of_mem hCℛ⟩, hxC⟩

/-- When `Q` and `P` partition `U`, `Q` refines `P` iff every block of `Q` lies in a block of
`P`. -/
theorem isPartitionRefinement_iff_forall_subset {Q P : Set (Set W)} {U : Set W}
    (hQ : IsSetPartition Q U) (hP : IsSetPartition P U) :
    IsPartitionRefinement Q P ↔ ∀ B ∈ Q, ∃ A ∈ P, B ⊆ A := by
  refine ⟨fun h B hB ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨x, hxB⟩ := hQ.nonempty_of_mem hB
    obtain ⟨A, hA, hxA⟩ := hP.exists_mem_of_mem (hQ.subset_of_mem hB hxB)
    refine ⟨A, hA, fun y hyB ↦ ?_⟩
    obtain ⟨𝒬, h𝒬Q, hAeq⟩ := h A hA
    obtain ⟨B', hB'𝒬, hxB'⟩ := Set.mem_sUnion.mp (hAeq ▸ hxA)
    have hBB' : B = B' := hQ.eq_of_mem_of_mem hB (h𝒬Q hB'𝒬) hxB hxB'
    rw [hAeq]; exact Set.mem_sUnion.mpr ⟨B', hB'𝒬, hBB' ▸ hyB⟩
  · refine ⟨{B ∈ Q | B ⊆ A}, fun _ hB ↦ hB.1, Set.Subset.antisymm (fun x hxA ↦ ?_) ?_⟩
    · obtain ⟨B, hBQ, hxB⟩ := hQ.exists_mem_of_mem (hP.subset_of_mem hA hxA)
      obtain ⟨A', hA'P, hBA'⟩ := h B hBQ
      have hAA' : A = A' := hP.eq_of_mem_of_mem hA hA'P hxA (hBA' hxB)
      exact Set.mem_sUnion.mpr ⟨B, ⟨hBQ, hAA' ▸ hBA'⟩, hxB⟩
    · exact Set.sUnion_subset fun _ hB ↦ hB.2

/-- A family `P : Set (Set W)` is **$R$-tuned** (`IsRTuned R P`) if whenever some $a \in A$ relates
to some $b \in B$ ($A, B \in P$), every $a' \in A$ relates to some $b' \in B$. -/
def IsRTuned (R : W → W → Prop) (P : Set (Set W)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, (∃ a ∈ A, ∃ b ∈ B, R a b) → ∀ a ∈ A, ∃ b ∈ B, R a b

lemma isRTuned_def (R : W → W → Prop) (P : Set (Set W)) :
    IsRTuned R P = ∀ A ∈ P, ∀ B ∈ P, (∃ a ∈ A, ∃ b ∈ B, R a b) → ∀ a ∈ A, ∃ b ∈ B, R a b := rfl

@[simp, grind =] lemma isRTuned_iff {R : W → W → Prop} {P : Set (Set W)} :
    IsRTuned R P ↔ ∀ A ∈ P, ∀ B ∈ P, (∃ a ∈ A, ∃ b ∈ B, R a b) → ∀ a ∈ A, ∃ b ∈ B, R a b :=
  Iff.rfl

/-- Equivalent $\Diamond_R$-formulation of `KripkeFrame.IsRTuned`. -/
theorem isRTuned_iff_diamondRel {R : W → W → Prop} {P : Set (Set W)} :
    IsRTuned R P ↔ ∀ A ∈ P, ∀ B ∈ P, (A ∩ diamondRel R B).Nonempty → A ⊆ diamondRel R B :=
  ⟨fun h A hA B hB ⟨a, haA, b, hbB, hab⟩ _ hxA ↦ h A hA B hB ⟨a, haA, b, hbB, hab⟩ _ hxA,
    fun h A hA B hB ⟨a, haA, b, hbB, hab⟩ _ hxA ↦ h A hA B hB ⟨a, haA, b, hbB, hab⟩ hxA⟩

/-- A general frame `(W, R, V)` is **tunable** if every finite partition `P ⊆ V` of `Set.univ`
admits a finite $R$-tuned partition refinement `Q ⊆ V` of `Set.univ`. -/
def GeneralFrame.IsTunable {R : W → W → Prop} (V : GeneralFrame R) : Prop :=
  ∀ P : Set (Set W), P.Finite → IsSetPartition P Set.univ → (∀ A ∈ P, V.MemSet A) →
    ∃ Q : Set (Set W), Q.Finite ∧ IsSetPartition Q Set.univ ∧ (∀ B ∈ Q, V.MemSet B) ∧
      IsPartitionRefinement Q P ∧ IsRTuned R Q

@[simp, grind =] lemma GeneralFrame.isTunable_iff {R : W → W → Prop} {V : GeneralFrame R} :
    V.IsTunable ↔
      ∀ P : Set (Set W), P.Finite → IsSetPartition P Set.univ → (∀ A ∈ P, V.MemSet A) →
        ∃ Q : Set (Set W), Q.Finite ∧ IsSetPartition Q Set.univ ∧ (∀ B ∈ Q, V.MemSet B) ∧
          IsPartitionRefinement Q P ∧ IsRTuned R Q := Iff.rfl

/-- A Kripke frame `(W, R)` is **tunable** if every finite partition `P` of `Set.univ` admits a
finite $R$-tuned partition refinement `Q`. -/
def IsTunable (R : W → W → Prop) : Prop :=
  ∀ P : Set (Set W), P.Finite → IsSetPartition P Set.univ →
    ∃ Q : Set (Set W), Q.Finite ∧ IsSetPartition Q Set.univ ∧
      IsPartitionRefinement Q P ∧ IsRTuned R Q

@[simp, grind =] lemma isTunable_iff {R : W → W → Prop} :
    IsTunable R ↔ ∀ P : Set (Set W), P.Finite → IsSetPartition P Set.univ →
      ∃ Q : Set (Set W), Q.Finite ∧ IsSetPartition Q Set.univ ∧
        IsPartitionRefinement Q P ∧ IsRTuned R Q := Iff.rfl

/-- Tunability of `(W, R)` coincides with tunability of `(⊤ : GeneralFrame R)`. -/
@[grind =] theorem GeneralFrame.isTunable_top_iff {R : W → W → Prop} :
    GeneralFrame.IsTunable (⊤ : GeneralFrame R) ↔ KripkeFrame.IsTunable R := by
  rw [GeneralFrame.isTunable_iff, KripkeFrame.isTunable_iff]
  simp [GeneralFrame.MemSet]
end Partitions

/-! ### Blok–Shapirovsky theorem: local finiteness iff tunability -/

section TunableIffLocallyFinite
variable {W : Type*} {R : W → W → Prop}

private lemma exists_tuned_atom_partition_of_finite (S : GeneralFrame R) [Finite S] :
    let Q : Set (Set W) :=
      (fun a : {a : S // IsAtom a} ↦ ComplexAlgebra.ofSet.symm a.1.1) '' Set.univ
    Q.Finite ∧ IsSetPartition Q Set.univ ∧ (∀ B ∈ Q, S.MemSet B) ∧
      (∀ x : S, ∃ 𝒬 ⊆ Q, ComplexAlgebra.ofSet.symm x.1 = ⋃₀ 𝒬) ∧ IsRTuned R Q := by
  intro Q
  have hQfin : Q.Finite := Set.finite_univ.image _
  have hQmem : ∀ B ∈ Q, S.MemSet B := by rintro _ ⟨a, -, rfl⟩; exact a.1.2
  have hdecomp : ∀ x : S, ∃ 𝒬 ⊆ Q, ComplexAlgebra.ofSet.symm x.1 = ⋃₀ 𝒬 := by
    intro x
    refine ⟨(fun a : {a : S // IsAtom a} ↦ ComplexAlgebra.ofSet.symm a.1.1) ''
        ↑(BooleanAlgebra.atomsBelow x), Set.image_mono (Set.subset_univ _), ?_⟩
    have hsup := congrArg (fun z : S ↦ ComplexAlgebra.ofSet.symm z.1)
      (BooleanAlgebra.sup_atomsBelow x).symm
    rw [ModalAlgebra.Subalgebra.coe_finset_sup] at hsup
    ext w; rw [hsup]
    simp only [Set.mem_sUnion, Set.mem_image, Finset.mem_coe, BooleanAlgebra.mem_atomsBelow]
    have hmem_sup : ∀ s : Finset {a : S // IsAtom a},
        w ∈ ComplexAlgebra.ofSet.symm (s.sup fun a ↦ a.1.1) ↔
          ∃ a ∈ s, w ∈ ComplexAlgebra.ofSet.symm a.1.1 := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.sup_insert, ComplexAlgebra.ofSet_symm_sup, Set.mem_union, ih]; simp
    rw [hmem_sup]; simp only [BooleanAlgebra.mem_atomsBelow]
    exact ⟨fun ⟨a, hax, hw⟩ ↦ ⟨_, ⟨a, hax, rfl⟩, hw⟩,
      fun ⟨_, ⟨a, hax, rfl⟩, hw⟩ ↦ ⟨a, hax, hw⟩⟩
  have hQpart : IsSetPartition Q Set.univ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨a, -, rfl⟩; by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact a.2.ne_bot (Subtype.ext (ComplexAlgebra.ofSet.symm.injective hempty))
    · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hne
      have hab : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr fun h ↦ hne (congrArg (fun z :
        {a : S // IsAtom a} ↦ ComplexAlgebra.ofSet.symm z.1.1) h)
      have hdisj : Disjoint a.1 b.1 := a.2.disjoint_of_ne b.2 hab
      have hbot : a.1.1 ⊓ b.1.1 = ⊥ := congrArg Subtype.val (disjoint_iff.mp hdisj)
      change Disjoint (ComplexAlgebra.ofSet.symm a.1.1) (ComplexAlgebra.ofSet.symm b.1.1)
      rw [Set.disjoint_iff_inter_eq_empty, ← ComplexAlgebra.ofSet_symm_inf, hbot]; rfl
    · obtain ⟨𝒬, h𝒬Q, htop⟩ := hdecomp ⊤
      refine Set.Subset.antisymm (Set.subset_univ _) ?_
      have huniv : (Set.univ : Set W) = ⋃₀ 𝒬 := htop
      rw [huniv]; exact Set.sUnion_mono h𝒬Q
  have hQtuned : IsRTuned R Q := by
    rw [isRTuned_iff_diamondRel]
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ ⟨w, hwa, hwb⟩
    let db : S := ModalAlgebra.diamond b.1
    rcases (BooleanAlgebra.isAtom_iff_le_or_disjoint.mp a.2).2 db with hle | hdisj
    · intro x hxa
      have h1 : a.1.1 ≤ (ModalAlgebra.diamond b.1 : S).1 := hle
      rw [ModalAlgebra.Subalgebra.coe_diamond, ← ComplexAlgebra.ofSet_symm_le_ofSet_symm,
        ComplexAlgebra.ofSet_symm_diamond] at h1
      exact h1 hxa
    · exfalso
      have h2 : a.1.1 ⊓ (ModalAlgebra.diamond b.1 : S).1 = ⊥ :=
        congrArg Subtype.val (disjoint_iff.mp hdisj)
      rw [ModalAlgebra.Subalgebra.coe_diamond] at h2
      have h3 := congrArg ComplexAlgebra.ofSet.symm h2
      rw [ComplexAlgebra.ofSet_symm_inf, ComplexAlgebra.ofSet_symm_diamond,
        ComplexAlgebra.ofSet_symm_bot] at h3
      have hmem : w ∈ ComplexAlgebra.ofSet.symm a.1.1 ∩
          diamondRel R (ComplexAlgebra.ofSet.symm b.1.1) := ⟨hwa, hwb⟩
      rw [h3] at hmem; exact hmem
  exact ⟨hQfin, hQpart, hQmem, hdecomp, hQtuned⟩

private def modalSubalgebraOfTunedPartition (Q : Set (Set W))
    (hQpart : IsSetPartition Q Set.univ) (hQtuned : IsRTuned R Q) : GeneralFrame R where
  carrier := {X : ComplexAlgebra R | ∃ 𝒬 ⊆ Q, ComplexAlgebra.ofSet.symm X = ⋃₀ 𝒬}
  bot_mem' := ⟨∅, Set.empty_subset _, by simp⟩
  compl_mem' := by
    rintro X ⟨𝒬, h𝒬Q, hX⟩
    refine ⟨Q \ 𝒬, Set.sdiff_subset, ?_⟩
    ext w
    simp only [ComplexAlgebra.ofSet_symm_compl, Set.mem_compl_iff, hX, Set.mem_sUnion,
      Set.mem_sdiff]
    refine ⟨fun hw ↦ ?_, fun ⟨B, ⟨hBQ, hBnot⟩, hwB⟩ ⟨C, hC𝒬, hwC⟩ ↦
      hBnot (hQpart.eq_of_mem_of_mem hBQ (h𝒬Q hC𝒬) hwB hwC ▸ hC𝒬)⟩
    obtain ⟨B, hBQ, hwB⟩ := hQpart.exists_mem_of_mem (Set.mem_univ w)
    exact ⟨B, ⟨hBQ, fun hB𝒬 ↦ hw ⟨B, hB𝒬, hwB⟩⟩, hwB⟩
  supClosed' := by
    rintro X ⟨𝒬₁, h₁, hX⟩ Y ⟨𝒬₂, h₂, hY⟩
    exact ⟨𝒬₁ ∪ 𝒬₂, Set.union_subset h₁ h₂,
      by rw [ComplexAlgebra.ofSet_symm_sup, hX, hY, Set.sUnion_union]⟩
  infClosed' := by
    rintro X ⟨𝒬₁, h₁, hX⟩ Y ⟨𝒬₂, h₂, hY⟩
    refine ⟨𝒬₁ ∩ 𝒬₂, Set.inter_subset_left.trans h₁, ?_⟩
    ext w; simp only [ComplexAlgebra.ofSet_symm_inf, Set.mem_inter_iff, hX, hY, Set.mem_sUnion]
    exact ⟨fun ⟨⟨A, hA₁, hwA⟩, ⟨B, hB₂, hwB⟩⟩ ↦
        ⟨A, ⟨hA₁, hQpart.eq_of_mem_of_mem (h₁ hA₁) (h₂ hB₂) hwA hwB ▸ hB₂⟩, hwA⟩,
      fun ⟨A, ⟨hA₁, hA₂⟩, hwA⟩ ↦ ⟨⟨A, hA₁, hwA⟩, ⟨A, hA₂, hwA⟩⟩⟩
  box_mem' := by
    rintro X ⟨𝒬, h𝒬Q, hX⟩
    have hdiam : ∀ ℛ ⊆ Q, ∃ 𝒮 ⊆ Q, diamondRel R (⋃₀ ℛ) = ⋃₀ 𝒮 := fun ℛ hℛQ ↦ by
      refine ⟨{A ∈ Q | (A ∩ diamondRel R (⋃₀ ℛ)).Nonempty}, fun _ hA ↦ hA.1, ?_⟩
      ext w; simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
      refine ⟨fun hw ↦ ?_, fun ⟨A, ⟨hAQ, ⟨a, haA, b, ⟨B, hBℛ, hbB⟩, hab⟩⟩, hwA⟩ ↦ ?_⟩
      · obtain ⟨A, hAQ, hwA⟩ := hQpart.exists_mem_of_mem (Set.mem_univ w)
        exact ⟨A, ⟨hAQ, ⟨w, hwA, hw⟩⟩, hwA⟩
      · obtain ⟨b', hb'B, hwb'⟩ := hQtuned A hAQ B (hℛQ hBℛ) ⟨a, haA, b, hbB, hab⟩ w hwA
        exact ⟨b', ⟨B, hBℛ, hb'B⟩, hwb'⟩
    have hXc : ComplexAlgebra.ofSet.symm Xᶜ = ⋃₀ (Q \ 𝒬) := by
      ext w
      simp only [ComplexAlgebra.ofSet_symm_compl, Set.mem_compl_iff, hX, Set.mem_sUnion,
        Set.mem_sdiff]
      refine ⟨fun hw ↦ ?_, fun ⟨B, ⟨hBQ, hBnot⟩, hwB⟩ ⟨C, hC𝒬, hwC⟩ ↦
        hBnot (hQpart.eq_of_mem_of_mem hBQ (h𝒬Q hC𝒬) hwB hwC ▸ hC𝒬)⟩
      obtain ⟨B, hBQ, hwB⟩ := hQpart.exists_mem_of_mem (Set.mem_univ w)
      exact ⟨B, ⟨hBQ, fun hB𝒬 ↦ hw ⟨B, hB𝒬, hwB⟩⟩, hwB⟩
    obtain ⟨𝒮, h𝒮Q, hdiam_eq⟩ := hdiam (Q \ 𝒬) Set.sdiff_subset
    refine ⟨Q \ 𝒮, Set.sdiff_subset, ?_⟩
    ext w
    have hbox_eq : ComplexAlgebra.ofSet.symm (ModalAlgebra.box X) =
        (diamondRel R (ComplexAlgebra.ofSet.symm Xᶜ))ᶜ := by
      rw [ComplexAlgebra.ofSet_symm_box, ComplexAlgebra.ofSet_symm_compl, compl_diamondRel_compl]
    rw [hbox_eq, hXc, hdiam_eq]
    simp only [Set.mem_compl_iff, Set.mem_sUnion, Set.mem_sdiff]
    refine ⟨fun hw ↦ ?_, fun ⟨B, ⟨hBQ, hBnot⟩, hwB⟩ ⟨C, hC𝒮, hwC⟩ ↦
      hBnot (hQpart.eq_of_mem_of_mem hBQ (h𝒮Q hC𝒮) hwB hwC ▸ hC𝒮)⟩
    obtain ⟨B, hBQ, hwB⟩ := hQpart.exists_mem_of_mem (Set.mem_univ w)
    exact ⟨B, ⟨hBQ, fun hB𝒮 ↦ hw ⟨B, hB𝒮, hwB⟩⟩, hwB⟩

private lemma finite_modalSubalgebraOfTunedPartition (Q : Set (Set W)) (hQfin : Q.Finite)
    (hQpart : IsSetPartition Q Set.univ) (hQtuned : IsRTuned R Q) :
    (modalSubalgebraOfTunedPartition Q hQpart hQtuned : Set (ComplexAlgebra R)).Finite := by
  refine (hQfin.powerset.image (fun 𝒬 ↦ ComplexAlgebra.ofSet (R := R) (⋃₀ 𝒬))).subset ?_
  rintro X ⟨𝒬, h𝒬Q, hX⟩
  exact ⟨𝒬, h𝒬Q, ComplexAlgebra.ofSet.symm.injective (by simpa using hX.symm)⟩

/-- **Blok–Shapirovsky General-Frame Local Finiteness Theorem**: the dual modal algebra of a
general frame `(W, R, V)` is locally finite if and only if `(W, R, V)` is tunable. -/
theorem GeneralFrame.isLocallyFinite_iff_isTunable (V : GeneralFrame R) :
    ModalAlgebra.IsLocallyFinite V ↔ V.IsTunable := by
  refine ⟨fun _ P hPfin hPpart hPV ↦ ?_, fun hTun ↦ ⟨fun s hsfin ↦ ?_⟩⟩
  · let sV : Set V := {x : V | ComplexAlgebra.ofSet.symm x.1 ∈ P}
    have hsV_fin : sV.Finite :=
      (hPfin.preimage fun _ _ _ _ hxy ↦
        Subtype.ext (ComplexAlgebra.ofSet.symm.injective hxy)).subset fun _ hx ↦ hx
    let C : ModalAlgebra.Subalgebra V := ModalAlgebra.Subalgebra.closure sV
    have : Finite C := (ModalAlgebra.IsLocallyFinite.finite_closure sV hsV_fin).to_subtype
    let S : GeneralFrame R := C.map V.subtype
    have : Finite S := ((Set.toFinite (C : Set V)).image V.subtype).to_subtype
    obtain ⟨hQfin, hQpart, hQmem, hdecomp, hQtuned⟩ := exists_tuned_atom_partition_of_finite S
    refine ⟨_, hQfin, hQpart, fun B hB ↦ ?_, fun A hA ↦ ?_, hQtuned⟩
    · obtain ⟨y, _, hyB⟩ := hQmem B hB
      have hBy : ComplexAlgebra.ofSet (R := R) B = y.1 := hyB.symm
      rw [GeneralFrame.memSet_iff, hBy]; exact y.2
    · let aV : V := ⟨ComplexAlgebra.ofSet (R := R) A, hPV A hA⟩
      exact hdecomp ⟨aV.1, ⟨aV, ModalAlgebra.Subalgebra.subset_closure hA, rfl⟩⟩
  · classical
    let n := s.ncard
    let : Fintype s := hsfin.fintype
    let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard s)).symm
    let x : Fin n → V := fun i ↦ (e i).1
    let M : Set (Set W) :=
      {A : Set W | A.Nonempty ∧ ∃ σ : Fin n → Bool,
        A = ComplexAlgebra.ofSet.symm (BooleanAlgebra.minterm x σ).1}
    have hMfin : M.Finite := by
      refine ((Set.finite_univ (α := Fin n → Bool)).image
        (fun σ ↦ ComplexAlgebra.ofSet.symm (BooleanAlgebra.minterm x σ).1)).subset ?_
      rintro A ⟨_, σ, rfl⟩
      exact ⟨σ, trivial, rfl⟩
    have hMV : ∀ A ∈ M, V.MemSet A := by rintro _ ⟨_, σ, rfl⟩; exact (BooleanAlgebra.minterm x σ).2
    have hMpart : IsSetPartition M Set.univ := by
      refine ⟨fun hA ↦ hA.1, ?_, ?_⟩
      · rintro A ⟨_, σ, rfl⟩ B ⟨_, τ, rfl⟩ hne
        have hbot : (BooleanAlgebra.minterm x σ).1 ⊓ (BooleanAlgebra.minterm x τ).1 = ⊥ :=
          congrArg Subtype.val (disjoint_iff.mp
            (BooleanAlgebra.disjoint_minterm_of_ne x (fun h ↦ hne (by subst h; rfl))))
        change Disjoint (ComplexAlgebra.ofSet.symm (BooleanAlgebra.minterm x σ).1)
          (ComplexAlgebra.ofSet.symm (BooleanAlgebra.minterm x τ).1)
        rw [Set.disjoint_iff_inter_eq_empty, ← ComplexAlgebra.ofSet_symm_inf, hbot]; rfl
      · ext w; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
        have htop := congrArg (fun z : V ↦ ComplexAlgebra.ofSet.symm z.1)
          (BooleanAlgebra.sup_univ_minterm x)
        rw [ModalAlgebra.Subalgebra.coe_finset_sup] at htop
        have hw : w ∈ ComplexAlgebra.ofSet.symm
            (Finset.univ.sup fun σ : Fin n → Bool ↦ (BooleanAlgebra.minterm x σ).1) := by
          rw [htop]; trivial
        have hmem_sup : ∀ u : Finset (Fin n → Bool),
            w ∈ ComplexAlgebra.ofSet.symm (u.sup fun σ ↦ (BooleanAlgebra.minterm x σ).1) →
              ∃ σ ∈ u, w ∈ ComplexAlgebra.ofSet.symm (BooleanAlgebra.minterm x σ).1 := fun u ↦ by
          induction u using Finset.induction_on with
          | empty => simp
          | insert σ u _ ih =>
            rw [Finset.sup_insert, ComplexAlgebra.ofSet_symm_sup, Set.mem_union]
            exact fun h ↦ h.elim (fun h₁ ↦ ⟨σ, Finset.mem_insert_self σ u, h₁⟩)
              fun h₂ ↦ let ⟨τ, hτ, hwτ⟩ := ih h₂; ⟨τ, Finset.mem_insert_of_mem hτ, hwτ⟩
        obtain ⟨σ, -, hwσ⟩ := hmem_sup Finset.univ hw
        exact ⟨_, ⟨⟨w, hwσ⟩, σ, rfl⟩, hwσ⟩
    obtain ⟨Q, hQfin, hQpart, _, hQref, hQtuned⟩ := hTun M hMfin hMpart hMV
    let T : GeneralFrame R := modalSubalgebraOfTunedPartition Q hQpart hQtuned
    let TV : ModalAlgebra.Subalgebra V := T.comap V.subtype
    refine ((finite_modalSubalgebraOfTunedPartition Q hQfin hQpart hQtuned).preimage
        V.subtype_injective.injOn).subset ?_
    change ModalAlgebra.Subalgebra.closure s ≤ TV
    refine ModalAlgebra.Subalgebra.closure_le.mpr fun y hy ↦ ?_
    let i : Fin n := e.symm ⟨y, hy⟩
    have hxi : x i = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    rw [← hxi, BooleanAlgebra.eq_sup_filter_minterm x i]
    refine TV.finset_sup_mem _ _ fun σ _ ↦ ?_
    change (BooleanAlgebra.minterm x σ).1 ∈ T
    by_cases hne : (ComplexAlgebra.ofSet.symm (BooleanAlgebra.minterm x σ).1).Nonempty
    · exact hQref _ ⟨hne, σ, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨∅, Set.empty_subset _, by simp [hne]⟩

/-- **Blok–Shapirovsky Complex-Algebra Theorem**: `ComplexAlgebra R` is locally finite if and only
if `(W, R)` is tunable. -/
theorem isLocallyFinite_complexAlgebra_iff_isTunable :
    ModalAlgebra.IsLocallyFinite (ComplexAlgebra R) ↔ IsTunable R := by
  rw [← (ModalAlgebra.Subalgebra.topEquiv (α := ComplexAlgebra R)).isLocallyFinite_iff,
    GeneralFrame.isLocallyFinite_iff_isTunable, GeneralFrame.isTunable_top_iff]

end TunableIffLocallyFinite

/-! ### Quotient $p$-morphic frames of tuned partitions and the finite model property -/

section QuotientAndFMP
variable {W : Type*} {R : W → W → Prop}

/-- Given a partition `Q` of `Set.univ`, `hQpart.blockOf w` returns the unique block in `Q`
containing `w : W`. -/
noncomputable def IsSetPartition.blockOf {Q : Set (Set W)} (hQpart : IsSetPartition Q Set.univ)
    (w : W) : Q :=
  ⟨Classical.choose (hQpart.exists_mem_of_mem (Set.mem_univ w)),
    (Classical.choose_spec (hQpart.exists_mem_of_mem (Set.mem_univ w))).1⟩

/-- Every world `w` belongs to `(hQpart.blockOf w).1`. -/
@[simp] theorem IsSetPartition.mem_blockOf {Q : Set (Set W)} (hQpart : IsSetPartition Q Set.univ)
    (w : W) : w ∈ (hQpart.blockOf w).1 :=
  (Classical.choose_spec (hQpart.exists_mem_of_mem (Set.mem_univ w))).2

/-- Characterization of `hQpart.blockOf w = B` by membership `w ∈ B.1`. -/
@[simp] theorem IsSetPartition.blockOf_eq_iff {Q : Set (Set W)}
    (hQpart : IsSetPartition Q Set.univ) {w : W} {B : Q} :
    hQpart.blockOf w = B ↔ w ∈ B.1 :=
  ⟨fun h ↦ h ▸ hQpart.mem_blockOf w, fun hwB ↦ Subtype.ext <|
    hQpart.eq_of_mem_of_mem (hQpart.blockOf w).2 B.2 (hQpart.mem_blockOf w) hwB⟩

/-- `hQpart.blockOf : W → Q` is surjective because every block in `Q` is nonempty. -/
theorem IsSetPartition.blockOf_surjective {Q : Set (Set W)} (hQpart : IsSetPartition Q Set.univ) :
    Function.Surjective hQpart.blockOf := fun B ↦
  let ⟨w, hwB⟩ := hQpart.nonempty_of_mem B.2; ⟨w, (hQpart.blockOf_eq_iff).mpr hwB⟩

/-- Induced accessibility relation $\bar{R}$ on the blocks of `Q`:
`quotientRel R Q A B ↔ ∃ a ∈ A.1, ∃ b ∈ B.1, R a b`. -/
def IsRTuned.quotientRel (R : W → W → Prop) (Q : Set (Set W)) (A B : Q) : Prop :=
  ∃ a ∈ A.1, ∃ b ∈ B.1, R a b

lemma IsRTuned.quotientRel_def (R : W → W → Prop) (Q : Set (Set W)) (A B : Q) :
    IsRTuned.quotientRel R Q A B = ∃ a ∈ A.1, ∃ b ∈ B.1, R a b := rfl

@[simp, grind =] lemma IsRTuned.quotientRel_iff {Q : Set (Set W)} {A B : Q} :
    IsRTuned.quotientRel R Q A B ↔ ∃ a ∈ A.1, ∃ b ∈ B.1, R a b := Iff.rfl

/-- Forth bounded-morphism condition: `R w u` implies `quotientRel R Q (blockOf w) (blockOf u)`. -/
theorem IsRTuned.quotientRel_of_rel {Q : Set (Set W)} (hQpart : IsSetPartition Q Set.univ)
    {w u : W} (hwu : R w u) :
    IsRTuned.quotientRel R Q (hQpart.blockOf w) (hQpart.blockOf u) :=
  ⟨w, hQpart.mem_blockOf w, u, hQpart.mem_blockOf u, hwu⟩

/-- Back bounded-morphism ($p$-morphism) condition for an $R$-tuned partition `Q`. -/
theorem IsRTuned.exists_rel_of_quotientRel {Q : Set (Set W)} (hQpart : IsSetPartition Q Set.univ)
    (hQtuned : IsRTuned R Q) {w : W} {B : Q}
    (hrel : IsRTuned.quotientRel R Q (hQpart.blockOf w) B) :
    ∃ u : W, R w u ∧ hQpart.blockOf u = B := by
  obtain ⟨u, huB, hwu⟩ := hQtuned (hQpart.blockOf w).1 (hQpart.blockOf w).2 B.1 B.2 hrel
    w (hQpart.mem_blockOf w)
  exact ⟨u, hwu, (hQpart.blockOf_eq_iff).mpr huB⟩

/-- If `Q` is $R$-tuned and `R` is transitive, then `IsRTuned.quotientRel R Q` is transitive. -/
theorem IsRTuned.quotientRel_trans {Q : Set (Set W)} (hQtuned : IsRTuned R Q) [IsTrans W R] :
    IsTrans Q (IsRTuned.quotientRel R Q) where
  trans A B C hAB hBC := by
    obtain ⟨a, haA, b, hbB, hab⟩ := hAB
    obtain ⟨c, hcC, hbc⟩ := hQtuned B.1 B.2 C.1 C.2 hBC b hbB
    exact ⟨a, haA, c, hcC, IsTrans.trans a b c hab hbc⟩

/-- If `Q` partitions `Set.univ` and `R` is reflexive, then `IsRTuned.quotientRel R Q` is
reflexive. -/
theorem IsRTuned.quotientRel_refl {Q : Set (Set W)} (hQpart : IsSetPartition Q Set.univ)
    [Std.Refl R] : Std.Refl (IsRTuned.quotientRel R Q) where
  refl A := let ⟨a, haA⟩ := hQpart.nonempty_of_mem A.2; ⟨a, haA, a, haA, refl a⟩

/-- **Bounded-Morphism Truth Preservation for Tuned Partitions**: pulling back `VQ` along `blockOf`
preserves satisfaction of every unimodal formula at every world. -/
theorem IsRTuned.satisfies_quotientRel_iff {P : Type*} {Q : Set (Set W)}
    (hQpart : IsSetPartition Q Set.univ) (hQtuned : IsRTuned R Q)
    (VQ : P → Set Q) (w : W) (φ : UnimodalFormula P) :
    UnimodalFormula.satisfies (IsRTuned.quotientRel R Q) VQ (hQpart.blockOf w) φ ↔
      UnimodalFormula.satisfies R (fun p ↦ hQpart.blockOf ⁻¹' VQ p) w φ := by
  induction φ generalizing w with
  | var _ | bot => rfl
  | imp α β ihα ihβ => simp only [UnimodalFormula.satisfies_imp, ihα w, ihβ w]
  | box χ ih =>
    simp only [UnimodalFormula.satisfies_box]
    refine ⟨fun h u hwu ↦ (ih u).mp (h (hQpart.blockOf u) (quotientRel_of_rel hQpart hwu)),
      fun h B hrel ↦ ?_⟩
    obtain ⟨u, hwu, rfl⟩ := exists_rel_of_quotientRel hQpart hQtuned hrel
    exact (ih u).mpr (h u hwu)

/-- Surjective bounded-morphism preservation of frame validity onto tuned quotients. -/
theorem IsRTuned.frameValid_quotientRel {P : Type*} {Q : Set (Set W)}
    (hQpart : IsSetPartition Q Set.univ) (hQtuned : IsRTuned R Q)
    {φ : UnimodalFormula P} (hvalid : UnimodalFormula.FrameValid R φ) :
    UnimodalFormula.FrameValid (IsRTuned.quotientRel R Q) φ := fun VQ B ↦ by
  obtain ⟨w, rfl⟩ := hQpart.blockOf_surjective B
  exact (satisfies_quotientRel_iff hQpart hQtuned VQ w φ).mpr
    (hvalid (fun p ↦ hQpart.blockOf ⁻¹' VQ p) w)

private def formulaVars {P : Type*} : UnimodalFormula P → List P
  | .var p => [p]
  | .bot => []
  | .imp φ ψ => formulaVars φ ++ formulaVars ψ
  | .box φ => formulaVars φ

private lemma satisfies_congr_formulaVars {P : Type*} {R : W → W → Prop} {V₁ V₂ : P → Set W}
    {φ : UnimodalFormula P} (h : ∀ p ∈ formulaVars φ, V₁ p = V₂ p) (w : W) :
    UnimodalFormula.satisfies R V₁ w φ ↔ UnimodalFormula.satisfies R V₂ w φ := by
  induction φ generalizing w with
  | var p => simp [h p (List.mem_singleton_self p)]
  | bot => rfl
  | imp α β ihα ihβ =>
    simp only [UnimodalFormula.satisfies_imp]
    rw [ihα (fun p hp ↦ h p (List.mem_append_left _ hp)) w,
      ihβ (fun p hp ↦ h p (List.mem_append_right _ hp)) w]
  | box χ ih =>
    simp only [UnimodalFormula.satisfies_box]
    exact forall_congr' fun u ↦ imp_congr_right fun _ ↦ ih h u

/-- **Finite Quotient Refutation for Tunable Frames**: if a tunable Kripke frame `(W, R)` refutes
`φ`, then `φ` is refuted on a finite $p$-morphic quotient `(Q, quotientRel R Q)` of `(W, R)` arising
from a finite $R$-tuned partition `Q` of `Set.univ`. -/
theorem exists_finite_quotient_refuting_of_isTunable {P : Type*} (hTun : IsTunable R)
    {φ : UnimodalFormula P} (hrefute : ¬ UnimodalFormula.FrameValid R φ) :
    ∃ (Q : Set (Set W)) (_ : Q.Finite) (_ : IsSetPartition Q Set.univ) (_ : IsRTuned R Q),
      ¬ UnimodalFormula.FrameValid (IsRTuned.quotientRel R Q) φ := by
  classical
  rw [UnimodalFormula.frameValid_iff] at hrefute; push Not at hrefute
  obtain ⟨V, w₀, hw₀⟩ := hrefute
  let vars : Finset P := (formulaVars φ).toFinset
  let n := Fintype.card ↥vars
  let e : Fin n ≃ ↥vars := (Fintype.equivFin ↥vars).symm
  let x : Fin n → Set W := fun i ↦ V (e i).1
  let M : Set (Set W) :=
    {A : Set W | A.Nonempty ∧ ∃ σ : Fin n → Bool, A = BooleanAlgebra.minterm x σ}
  have hMfin : M.Finite := by
    refine ((Set.finite_univ (α := Fin n → Bool)).image (BooleanAlgebra.minterm x)).subset ?_
    rintro A ⟨_, σ, rfl⟩
    exact ⟨σ, trivial, rfl⟩
  have hMpart : IsSetPartition M Set.univ := by
    refine ⟨fun hA ↦ hA.1, ?_, ?_⟩
    · rintro A ⟨_, σ, rfl⟩ B ⟨_, τ, rfl⟩ hne
      exact BooleanAlgebra.disjoint_minterm_of_ne x fun h ↦ hne (by subst h; rfl)
    · ext w; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      have hw : w ∈ (Finset.univ.sup (BooleanAlgebra.minterm x) : Set W) := by
        rw [BooleanAlgebra.sup_univ_minterm x]; trivial
      have hmem_sup : ∀ u : Finset (Fin n → Bool),
          w ∈ (u.sup (BooleanAlgebra.minterm x) : Set W) →
            ∃ σ ∈ u, w ∈ BooleanAlgebra.minterm x σ := fun u ↦ by
        induction u using Finset.induction_on with
        | empty => simp
        | insert σ u _ ih =>
          rw [Finset.sup_insert]
          exact fun h ↦ h.elim (fun h₁ ↦ ⟨σ, Finset.mem_insert_self σ u, h₁⟩)
            fun h₂ ↦ let ⟨τ, hτ, hwτ⟩ := ih h₂; ⟨τ, Finset.mem_insert_of_mem hτ, hwτ⟩
      obtain ⟨σ, -, hwσ⟩ := hmem_sup Finset.univ hw
      exact ⟨_, ⟨⟨w, hwσ⟩, σ, rfl⟩, hwσ⟩
  obtain ⟨Q, hQfin, hQpart, hQref, hQtuned⟩ := hTun M hMfin hMpart
  refine ⟨Q, hQfin, hQpart, hQtuned, fun hQvalid ↦ hw₀ ?_⟩
  let VQ : P → Set Q := fun p ↦ if _ : p ∈ vars then {B : Q | B.1 ⊆ V p} else ∅
  have hV_pull : ∀ p ∈ formulaVars φ, (hQpart.blockOf ⁻¹' VQ p) = V p := fun p hp_list ↦ by
    have hp : p ∈ vars := List.mem_toFinset.mpr hp_list
    ext w; simp only [Set.mem_preimage, VQ, hp, ↓reduceDIte, Set.mem_ofPred_eq]
    refine ⟨fun hsub ↦ hsub (hQpart.mem_blockOf w), fun hwp ↦ ?_⟩
    let i : Fin n := e.symm ⟨p, hp⟩
    have hxi : x i = V p := congrArg (fun q : vars ↦ V q.1) (e.apply_symm_apply ⟨p, hp⟩)
    obtain ⟨A, ⟨_, σ, rfl⟩, hBA⟩ := (isPartitionRefinement_iff_forall_subset hQpart hMpart).mp hQref
      (hQpart.blockOf w).1 (hQpart.blockOf w).2
    have hwσ : w ∈ BooleanAlgebra.minterm x σ := hBA (hQpart.mem_blockOf w)
    cases hσi : σ i with
    | true => exact hBA.trans (hxi ▸ BooleanAlgebra.minterm_le_of_eq_true x hσi)
    | false =>
      exact False.elim ((hxi ▸ BooleanAlgebra.minterm_le_compl_of_eq_false x hσi) hwσ hwp)
  exact (satisfies_congr_formulaVars hV_pull w₀).mp
    ((IsRTuned.satisfies_quotientRel_iff hQpart hQtuned VQ w₀ φ).mp
      (hQvalid VQ (hQpart.blockOf w₀)))
end QuotientAndFMP
end KripkeFrame

namespace ModalAlgebra

private def algFormulaVars {P : Type*} : UnimodalFormula P → List P
  | .var p => [p]
  | .bot => []
  | .imp ψ χ => algFormulaVars ψ ++ algFormulaVars χ
  | .box ψ => algFormulaVars ψ

/-- **Finite Model Property for Locally Finite Modal Algebras**: if `φ` is not valid in a locally
finite modal algebra `α`, then `φ` is refuted in a finite modal subalgebra of `α`. -/
theorem exists_finite_modalAlgebra_refuting_of_isLocallyFinite {α P : Type*} [ModalAlgebra α]
    [IsLocallyFinite α] {φ : UnimodalFormula P} (hrefute : ¬ UnimodalFormula.AlgebraValid α φ) :
    ∃ S : ModalAlgebra.Subalgebra α, Finite S ∧ ¬ UnimodalFormula.AlgebraValid S φ := by
  classical
  rw [UnimodalFormula.algebraValid_iff] at hrefute; push Not at hrefute
  obtain ⟨v, hv⟩ := hrefute
  let s : Set α := {a : α | ∃ p ∈ algFormulaVars φ, v p = a}
  have hsfin : s.Finite := by
    refine ((algFormulaVars φ).toFinset.finite_toSet.image v).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, List.mem_toFinset.mpr hp, rfl⟩
  let S : ModalAlgebra.Subalgebra α := ModalAlgebra.Subalgebra.closure s
  refine ⟨S, finite_coe_closure hsfin, fun hSvalid ↦ hv ?_⟩
  let vS : P → S := fun p ↦
    if hp : p ∈ algFormulaVars φ then
      ⟨v p, ModalAlgebra.Subalgebra.subset_closure ⟨p, hp, rfl⟩⟩
    else ⊥
  have heval : ∀ ψ : UnimodalFormula P, (∀ p ∈ algFormulaVars ψ, p ∈ algFormulaVars φ) →
      ((UnimodalFormula.evalModalAlgebra (α := S) vS ψ : S) : α) =
        UnimodalFormula.evalModalAlgebra v ψ := by
    intro ψ hsub; induction ψ with
    | var p =>
      have hp : p ∈ algFormulaVars φ := hsub p (List.mem_singleton_self p)
      simp [vS, hp]
    | bot => rfl
    | imp β γ ihβ ihγ =>
      simp only [UnimodalFormula.evalModalAlgebra_imp, ModalAlgebra.Subalgebra.coe_sup,
        ModalAlgebra.Subalgebra.coe_compl]
      rw [ihβ fun p hp ↦ hsub p (List.mem_append_left _ hp),
        ihγ fun p hp ↦ hsub p (List.mem_append_right _ hp)]
    | box χ ih =>
      simp only [UnimodalFormula.evalModalAlgebra_box, ModalAlgebra.Subalgebra.coe_box]
      rw [ih hsub]
  rw [← heval φ (fun _ hp ↦ hp), hSvalid vS]; rfl

end ModalAlgebra
