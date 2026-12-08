module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Lawrence
   S. Moss, "Modal Measurable Logics via a Modal Loomis-Sikorski Representation Theorem",
   arXiv:2606.31862, https://arxiv.org/abs/2606.31862, DOI: https://doi.org/10.4204/EPTCS.447.9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.ModalAlgebra
public import PaperLib.Order.SigmaBoolean.Basic

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# $\sigma$-Modal Algebras, Restricted Jónsson–Tarski Duality, and the Modal Loomis–Sikorski Theorem

This module develops normal modal algebras over $\sigma$-Boolean algebras ($\sigma$-modal algebras
and measurable $\sigma$-modal algebras), modal $\sigma$-ideals and symmetric-difference quotients,
modal $\sigma$-fields on Kripke frames, $\sigma$-modal spaces and measurable $\sigma$-modal spaces,
restricted Jónsson–Tarski duality, the modal Baire $\sigma$-field $\mathrm{Baire}(\mathbb{X})$ and
modal Baire null-set ideal, the Modal Loomis–Sikorski Representation Theorem, and concrete
positive and separation witnesses.

## Main declarations

- `PaperLib.SigmaModalAlgebra`, `PaperLib.SigmaModalAlgebra.box_cinf`,
  `PaperLib.MeasurableSigmaModalAlgebra`,
  `PaperLib.MeasurableSigmaModalAlgebra.cinf_ne_bot_of_cinf_diamond_finset_ne_bot`:
  $\sigma$-modal algebras, measurable $\sigma$-modal algebras (the Infinite Descending Chain
  condition), countable box distributivity, and the finite-intersection compactness reformulation.
- `PaperLib.ModalSigmaIdeal`, `PaperLib.ModalSigmaIdeal.symmDiff_diamond_le`,
  `PaperLib.ModalSigmaIdeal.instModalAlgebraBooleanQuotient`,
  `PaperLib.ModalSigmaIdeal.instSigmaModalAlgebraBooleanQuotient`,
  `PaperLib.ModalSigmaIdeal.mkModalSigmaQuotient`,
  `PaperLib.ModalSigmaIdeal.liftModalSigmaQuotient`: modal $\sigma$-ideals and quotient
  $\sigma$-modal algebras.
- `PaperLib.ModalSigmaField`, `PaperLib.ModalSigmaField.toMeasurableSpace`,
  `PaperLib.ModalSigmaField.instSigmaModalAlgebra`, `PaperLib.ModalSigmaField.generate`: modal
  $\sigma$-fields on Kripke frames and their complex $\sigma$-modal algebras.
- `PaperLib.IsModalSpace`, `PaperLib.IsSigmaModalSpace`, `PaperLib.IsMeasurableSigmaModalSpace`,
  `PaperLib.StoneSpectrum.instIsModalSpace`, `PaperLib.StoneSpectrum.instIsSigmaModalSpace`,
  `PaperLib.StoneSpectrum.instIsMeasurableSigmaModalSpace`,
  `PaperLib.SigmaModalAlgebra.ofStoneSpectrum`,
  `PaperLib.MeasurableSigmaModalAlgebra.ofStoneSpectrum`: restricted Jónsson–Tarski duality for
  $\sigma$-modal and measurable $\sigma$-modal algebras.
- `PaperLib.modalBaireField`, `PaperLib.modalBaireNullIdeal`,
  `PaperLib.existsUnique_clopen_symmDiff_mem_modalBaireNullIdeal`,
  `PaperLib.modalBaireQuotientModalEquiv`,
  `PaperLib.MeasurableSigmaModalAlgebra.exists_modalBaireQuotient_equiv`: the modal Baire
  $\sigma$-field, modal Baire null-set ideal, unique clopen representatives, and the Modal
  Loomis–Sikorski Representation Theorem.
- `PaperLib.exists_nontrivial_measurableSigmaModalAlgebra`,
  `PaperLib.exists_nontrivial_sigmaModalAlgebra_not_measurable`: nontrivial positive and separation
  witnesses.
-/

public section

namespace PaperLib

open scoped symmDiff
open Filter Set Topology TopologicalSpace

/-! ### $\sigma$-Modal algebras and measurable $\sigma$-modal algebras -/

/-- A *$\sigma$-modal algebra* is a normal modal algebra over a $\sigma$-Boolean algebra whose
possibility operator $\Diamond$ distributes over countable joins. -/
class SigmaModalAlgebra (α : Type*) extends ModalAlgebra α, SigmaBooleanAlgebra α where
  /-- Possibility distributes over countable joins:
  $\Diamond(\bigsqcup_{n \in \mathbb{N}} b_n) = \bigsqcup_{n \in \mathbb{N}} \Diamond b_n$. -/
  diamond_csup (b : ℕ → α) :
    ModalAlgebra.diamond (SigmaBooleanAlgebra.csup b) =
      SigmaBooleanAlgebra.csup (fun n ↦ ModalAlgebra.diamond (b n))

namespace SigmaModalAlgebra

variable {α : Type*} [SigmaModalAlgebra α]

/-- Possibility distributes over `SigmaBooleanAlgebra.csup`. -/
@[simp, grind =]
theorem diamond_csup_eq (b : ℕ → α) :
    ModalAlgebra.diamond (SigmaBooleanAlgebra.csup b) =
      SigmaBooleanAlgebra.csup (fun n ↦ ModalAlgebra.diamond (b n)) :=
  SigmaModalAlgebra.diamond_csup b

/-- Necessity $\Box$ distributes over countable meets in any $\sigma$-modal algebra:
$\Box(\bigsqcap_{n \in \mathbb{N}} b_n) = \bigsqcap_{n \in \mathbb{N}} \Box b_n$. -/
@[simp, grind =]
theorem box_cinf (b : ℕ → α) :
    ModalAlgebra.box (SigmaBooleanAlgebra.cinf b) =
      SigmaBooleanAlgebra.cinf (fun n ↦ ModalAlgebra.box (b n)) := by
  apply compl_injective
  rw [ModalAlgebra.compl_box, SigmaBooleanAlgebra.compl_cinf,
    diamond_csup_eq, SigmaBooleanAlgebra.compl_cinf]
  exact SigmaBooleanAlgebra.csup_congr fun n ↦ (ModalAlgebra.compl_box (b n)).symm

end SigmaModalAlgebra

/-- A *measurable $\sigma$-modal algebra* is a $\sigma$-modal algebra satisfying the Infinite
Descending Chain condition: whenever $(b_n)_{n \in \mathbb{N}}$ is antitone with
$\bigsqcap_{n \in \mathbb{N}} b_n = \bot$, one has
$\bigsqcap_{n \in \mathbb{N}} \Diamond b_n = \bot$. -/
class MeasurableSigmaModalAlgebra (α : Type*) extends SigmaModalAlgebra α where
  /-- Infinite Descending Chain condition: countable meets of diamonds along antitone sequences
  vanishing at infinity vanish. -/
  cinf_diamond_eq_bot_of_antitone (b : ℕ → α) (hant : Antitone b)
      (hbot : SigmaBooleanAlgebra.cinf b = ⊥) :
    SigmaBooleanAlgebra.cinf (fun n ↦ ModalAlgebra.diamond (b n)) = ⊥

namespace MeasurableSigmaModalAlgebra

variable {α : Type*} [MeasurableSigmaModalAlgebra α]

/-- Compactness reformulation of the Infinite Descending Chain condition: for any sequence
$(b_n)_{n \in \mathbb{N}}$, if
$\bigsqcap_{n \in \mathbb{N}} \Diamond(\bigsqcap_{k \le n} b_k) \ne \bot$,
then $\bigsqcap_{n \in \mathbb{N}} b_n \ne \bot$. -/
theorem cinf_ne_bot_of_cinf_diamond_finset_ne_bot (b : ℕ → α)
    (hfin : SigmaBooleanAlgebra.cinf
      (fun n ↦ ModalAlgebra.diamond ((Finset.range (n + 1)).inf b)) ≠ ⊥) :
    SigmaBooleanAlgebra.cinf b ≠ ⊥ := by
  intro hbot
  let c : ℕ → α := fun n ↦ (Finset.range (n + 1)).inf b
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun n ↦
    Finset.inf_mono (Finset.range_mono (Nat.le_succ _))
  have hc_bot : SigmaBooleanAlgebra.cinf c = ⊥ := by
    refine le_bot_iff.mp (hbot ▸ SigmaBooleanAlgebra.cinf_mono fun n ↦ ?_)
    exact Finset.inf_le (Finset.self_mem_range_succ n)
  exact hfin (cinf_diamond_eq_bot_of_antitone c hc_anti hc_bot)

end MeasurableSigmaModalAlgebra

/-! ### Modal $\sigma$-ideals and quotient $\sigma$-modal algebras -/

section ModalSigmaIdealsAndQuotients

/-- A *modal $\sigma$-ideal* of a $\sigma$-modal algebra `α` is a $\sigma$-ideal closed under
`ModalAlgebra.diamond`. -/
structure ModalSigmaIdeal (α : Type*) [SigmaModalAlgebra α] extends SigmaIdeal α where
  /-- Closure under `ModalAlgebra.diamond`. -/
  diamond_mem' : ∀ a : α, a ∈ carrier → ModalAlgebra.diamond a ∈ carrier

namespace ModalSigmaIdeal

variable {α β : Type*} [SigmaModalAlgebra α] [SigmaModalAlgebra β]

lemma toSigmaIdeal_injective : Function.Injective (toSigmaIdeal : ModalSigmaIdeal α → SigmaIdeal α)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `SetLike` instance for modal $\sigma$-ideals. -/
instance instSetLike : SetLike (ModalSigmaIdeal α) α where
  coe I := I.carrier
  coe_injective := SetLike.coe_injective.comp toSigmaIdeal_injective

@[simp, grind =] lemma mem_toSigmaIdeal {I : ModalSigmaIdeal α} {a : α} :
    a ∈ I.toSigmaIdeal ↔ a ∈ I := Iff.rfl

/-- Two modal $\sigma$-ideals are equal if they contain the same elements. -/
@[ext] theorem ext {I J : ModalSigmaIdeal α} (h : ∀ a : α, a ∈ I ↔ a ∈ J) : I = J :=
  SetLike.ext h

/-- Closure of a modal $\sigma$-ideal under `ModalAlgebra.diamond`. -/
theorem diamond_mem (I : ModalSigmaIdeal α) {a : α} (ha : a ∈ I) : ModalAlgebra.diamond a ∈ I :=
  I.diamond_mem' a ha

/-- Fundamental symmetric-difference bound for `ModalAlgebra.diamond`:
$(\Diamond a) \mathbin{\Delta} (\Diamond b) \le \Diamond(a \mathbin{\Delta} b)$. -/
theorem symmDiff_diamond_le (a b : α) :
    (ModalAlgebra.diamond a) ∆ (ModalAlgebra.diamond b) ≤ ModalAlgebra.diamond (a ∆ b) := by
  have h1 : ModalAlgebra.diamond a \ ModalAlgebra.diamond b ≤ ModalAlgebra.diamond (a \ b) := by
    rw [sdiff_le_iff, sup_comm, ← ModalAlgebra.diamond_sup]
    exact ModalAlgebra.diamond_mono le_sdiff_sup
  have h2 : ModalAlgebra.diamond b \ ModalAlgebra.diamond a ≤ ModalAlgebra.diamond (b \ a) := by
    rw [sdiff_le_iff, sup_comm, ← ModalAlgebra.diamond_sup]
    exact ModalAlgebra.diamond_mono le_sdiff_sup
  rw [symmDiff_def, symmDiff_def, ModalAlgebra.diamond_sup]
  exact sup_le_sup h1 h2

/-- Fundamental symmetric-difference bound for `ModalAlgebra.box`:
$(\Box a) \mathbin{\Delta} (\Box b) \le \Diamond(a \mathbin{\Delta} b)$. -/
theorem symmDiff_box_le (a b : α) :
    (ModalAlgebra.box a) ∆ (ModalAlgebra.box b) ≤ ModalAlgebra.diamond (a ∆ b) := by
  have hcompl : (ModalAlgebra.box a) ∆ (ModalAlgebra.box b) =
      (ModalAlgebra.diamond aᶜ) ∆ (ModalAlgebra.diamond bᶜ) := by
    rw [← compl_symmDiff_compl, ModalAlgebra.compl_box, ModalAlgebra.compl_box]
  rw [hcompl, ← compl_symmDiff_compl a b]
  exact symmDiff_diamond_le aᶜ bᶜ

/-- `ModalAlgebra.diamond` respects the symmetric-difference congruence of a modal
$\sigma$-ideal. -/
theorem symmDiffSetoid_diamond (I : ModalSigmaIdeal α) {a b : α}
    (h : I.toIdeal.symmDiffSetoid a b) :
    I.toIdeal.symmDiffSetoid (ModalAlgebra.diamond a) (ModalAlgebra.diamond b) :=
  I.toSigmaIdeal.lower (symmDiff_diamond_le a b) (I.diamond_mem h)

/-- `ModalAlgebra.box` respects the symmetric-difference congruence of a modal $\sigma$-ideal. -/
theorem symmDiffSetoid_box (I : ModalSigmaIdeal α) {a b : α}
    (h : I.toIdeal.symmDiffSetoid a b) :
    I.toIdeal.symmDiffSetoid (ModalAlgebra.box a) (ModalAlgebra.box b) :=
  I.toSigmaIdeal.lower (symmDiff_box_le a b) (I.diamond_mem h)

/-- Canonical `ModalAlgebra` instance on the symmetric-difference quotient
`I.toIdeal.BooleanQuotient` modulo a modal $\sigma$-ideal `I`. -/
instance instModalAlgebraBooleanQuotient (I : ModalSigmaIdeal α) :
    ModalAlgebra I.toIdeal.BooleanQuotient where
  __ := Order.Ideal.instBooleanAlgebraBooleanQuotient I.toIdeal
  box := Quotient.map ModalAlgebra.box fun _ _ h ↦ I.symmDiffSetoid_box h
  box_top := congrArg (Quotient.mk I.toIdeal.symmDiffSetoid) ModalAlgebra.box_top
  box_inf := Quotient.ind₂ fun a b ↦
    congrArg (Quotient.mk I.toIdeal.symmDiffSetoid) (ModalAlgebra.box_inf a b)

/-- Quotient projection commutes with `ModalAlgebra.box`. -/
@[simp, grind =]
theorem mkBooleanQuotient_box (I : ModalSigmaIdeal α) (a : α) :
    I.toIdeal.mkBooleanQuotient (ModalAlgebra.box a) =
      ModalAlgebra.box (I.toIdeal.mkBooleanQuotient a) := rfl

/-- Quotient projection commutes with `ModalAlgebra.diamond`. -/
@[simp, grind =]
theorem mkBooleanQuotient_diamond (I : ModalSigmaIdeal α) (a : α) :
    I.toIdeal.mkBooleanQuotient (ModalAlgebra.diamond a) =
      ModalAlgebra.diamond (I.toIdeal.mkBooleanQuotient a) := by
  rw [ModalAlgebra.diamond_def, ModalAlgebra.diamond_def, ← map_compl, ← mkBooleanQuotient_box,
    ← map_compl]

/-- Canonical `SigmaModalAlgebra` instance on `I.toIdeal.BooleanQuotient` modulo a modal
$\sigma$-ideal `I`. -/
noncomputable instance instSigmaModalAlgebraBooleanQuotient (I : ModalSigmaIdeal α) :
    SigmaModalAlgebra I.toIdeal.BooleanQuotient where
  __ := I.toSigmaIdeal.instSigmaBooleanAlgebraBooleanQuotient
  __ := I.instModalAlgebraBooleanQuotient
  diamond_csup q := by
    let toQ : I.toIdeal.BooleanQuotient → Quotient I.toIdeal.symmDiffSetoid := id
    have hq : q = fun n ↦ I.toSigmaIdeal.mkSigmaBooleanQuotient (Quotient.out (toQ (q n))) :=
      funext fun n ↦ (Quotient.out_eq (toQ (q n))).symm
    conv_lhs => rw [hq]
    rw [← map_csup I.toSigmaIdeal.mkSigmaBooleanQuotient,
      SigmaIdeal.mkSigmaBooleanQuotient_apply, ← mkBooleanQuotient_diamond,
      SigmaModalAlgebra.diamond_csup_eq (fun n ↦ Quotient.out (toQ (q n))),
      ← SigmaIdeal.mkSigmaBooleanQuotient_apply, map_csup]
    refine SigmaBooleanAlgebra.csup_congr fun n ↦ ?_
    rw [SigmaIdeal.mkSigmaBooleanQuotient_apply, mkBooleanQuotient_diamond]
    exact congrArg ModalAlgebra.diamond (Quotient.out_eq (toQ (q n)))

/-- Canonical surjective modal homomorphism `α → α / I` modulo a modal $\sigma$-ideal `I`. -/
@[expose] def mkModalSigmaQuotient (I : ModalSigmaIdeal α) :
    ModalHom α I.toIdeal.BooleanQuotient where
  toBoundedLatticeHom := I.toIdeal.mkBooleanQuotient
  map_box' _ := rfl

@[simp, grind =]
lemma coe_mkModalSigmaQuotient (I : ModalSigmaIdeal α) :
    ⇑I.mkModalSigmaQuotient = I.toIdeal.mkBooleanQuotient := rfl

@[simp, grind =]
lemma mkModalSigmaQuotient_apply (I : ModalSigmaIdeal α) (a : α) :
    I.mkModalSigmaQuotient a = I.toIdeal.mkBooleanQuotient a := rfl

/-- Universal descent of a modal homomorphism `f : ModalHom α β` vanishing on a modal
$\sigma$-ideal `I` to a modal homomorphism `α / I → β`. -/
@[expose] def liftModalSigmaQuotient (I : ModalSigmaIdeal α) (f : ModalHom α β)
    (hf : ∀ x ∈ I, f x = ⊥) : ModalHom I.toIdeal.BooleanQuotient β where
  toBoundedLatticeHom := I.toIdeal.liftBooleanQuotient f.toBoundedLatticeHom hf
  map_box' q := by
    induction q using Quotient.ind with | _ a =>
    change I.toIdeal.liftBooleanQuotient f.toBoundedLatticeHom hf
      (I.toIdeal.mkBooleanQuotient (ModalAlgebra.box a)) =
      ModalAlgebra.box (I.toIdeal.liftBooleanQuotient f.toBoundedLatticeHom hf
        (I.toIdeal.mkBooleanQuotient a))
    rw [Order.Ideal.liftBooleanQuotient_mk, Order.Ideal.liftBooleanQuotient_mk]
    change f (ModalAlgebra.box a) = ModalAlgebra.box (f a)
    rw [map_box]

@[simp, grind =]
lemma liftModalSigmaQuotient_mk (I : ModalSigmaIdeal α) (f : ModalHom α β)
    (hf : ∀ x ∈ I, f x = ⊥) (a : α) :
    I.liftModalSigmaQuotient f hf (I.toIdeal.mkBooleanQuotient a) = f a :=
  I.toIdeal.liftBooleanQuotient_mk f.toBoundedLatticeHom hf a

end ModalSigmaIdeal

end ModalSigmaIdealsAndQuotients

/-! ### Modal $\sigma$-fields on Kripke frames -/

section ModalSigmaFields

/-- A *modal $\sigma$-field* on a Kripke frame `(W, R)` is a $\sigma$-algebra of subsets of `W`
closed under `KripkeFrame.diamondRel R` (and hence `KripkeFrame.boxRel R`). -/
structure ModalSigmaField {W : Type*} (R : W → W → Prop) where
  /-- Underlying family of measurable subsets of `W`. -/
  carrier : Set (Set W)
  /-- The whole universe `Set.univ` belongs to the modal $\sigma$-field. -/
  univ_mem' : Set.univ ∈ carrier
  /-- Closure under set complements. -/
  compl_mem' : ∀ s ∈ carrier, sᶜ ∈ carrier
  /-- Closure under countable unions. -/
  iUnion_mem' : ∀ s : ℕ → Set W, (∀ n : ℕ, s n ∈ carrier) → (⋃ n : ℕ, s n) ∈ carrier
  /-- Closure under `KripkeFrame.diamondRel R`. -/
  diamondRel_mem' : ∀ s ∈ carrier, KripkeFrame.diamondRel R s ∈ carrier

namespace ModalSigmaField

variable {W : Type*} {R : W → W → Prop}

/-- `SetLike` instance for modal $\sigma$-fields. -/
instance instSetLike : SetLike (ModalSigmaField R) (Set W) where
  coe F := F.carrier
  coe_injective
    | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl => rfl

/-- Two modal $\sigma$-fields are equal if they have the same measurable subsets. -/
@[ext] theorem ext {F G : ModalSigmaField R} (h : ∀ s : Set W, s ∈ F ↔ s ∈ G) : F = G :=
  SetLike.ext h

@[simp] theorem univ_mem (F : ModalSigmaField R) : Set.univ ∈ F := F.univ_mem'

theorem compl_mem (F : ModalSigmaField R) {s : Set W} (hs : s ∈ F) : sᶜ ∈ F := F.compl_mem' s hs

theorem iUnion_mem (F : ModalSigmaField R) (s : ℕ → Set W) (hs : ∀ n : ℕ, s n ∈ F) :
    (⋃ n : ℕ, s n) ∈ F := F.iUnion_mem' s hs

theorem diamondRel_mem (F : ModalSigmaField R) {s : Set W} (hs : s ∈ F) :
    KripkeFrame.diamondRel R s ∈ F := F.diamondRel_mem' s hs

@[simp] theorem empty_mem (F : ModalSigmaField R) : (∅ : Set W) ∈ F := by
  simpa using F.compl_mem F.univ_mem

theorem iInter_mem (F : ModalSigmaField R) (s : ℕ → Set W) (hs : ∀ n : ℕ, s n ∈ F) :
    (⋂ n : ℕ, s n) ∈ F := by
  have heq : (⋂ n : ℕ, s n) = (⋃ n : ℕ, (s n)ᶜ)ᶜ := by
    rw [Set.compl_iUnion]
    simp only [compl_compl]
  rw [heq]
  exact F.compl_mem (F.iUnion_mem _ fun n ↦ F.compl_mem (hs n))

theorem union_mem (F : ModalSigmaField R) {s t : Set W} (hs : s ∈ F) (ht : t ∈ F) : s ∪ t ∈ F := by
  have heq : s ∪ t = ⋃ n : ℕ, if n = 0 then s else t := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨0, by simp [hx]⟩) (fun hx ↦ ⟨1, by simp [hx]⟩),
      fun ⟨n, hn⟩ ↦ by split_ifs at hn <;> simp [hn]⟩
  rw [heq]
  exact F.iUnion_mem _ fun n ↦ by split_ifs <;> assumption

theorem inter_mem (F : ModalSigmaField R) {s t : Set W} (hs : s ∈ F) (ht : t ∈ F) : s ∩ t ∈ F := by
  have heq : s ∩ t = (sᶜ ∪ tᶜ)ᶜ := by rw [Set.compl_union, compl_compl, compl_compl]
  rw [heq]
  exact F.compl_mem (F.union_mem (F.compl_mem hs) (F.compl_mem ht))

theorem sdiff_mem (F : ModalSigmaField R) {s t : Set W} (hs : s ∈ F) (ht : t ∈ F) : s \ t ∈ F := by
  rw [Set.sdiff_eq]
  exact F.inter_mem hs (F.compl_mem ht)

theorem symmDiff_mem (F : ModalSigmaField R) {s t : Set W} (hs : s ∈ F) (ht : t ∈ F) :
    s ∆ t ∈ F := by
  rw [symmDiff_def]
  exact F.union_mem (F.sdiff_mem hs ht) (F.sdiff_mem ht hs)

theorem boxRel_mem (F : ModalSigmaField R) {s : Set W} (hs : s ∈ F) :
    KripkeFrame.boxRel R s ∈ F := by
  rw [← KripkeFrame.compl_diamondRel_compl]
  exact F.compl_mem (F.diamondRel_mem (F.compl_mem hs))

/-- Forget the Kripke relation to obtain a Mathlib `MeasurableSpace W`. -/
@[expose, instance_reducible]
def toMeasurableSpace (F : ModalSigmaField R) : MeasurableSpace W where
  MeasurableSet' s := s ∈ F
  measurableSet_empty := F.empty_mem
  measurableSet_compl _ hs := F.compl_mem hs
  measurableSet_iUnion f hf := F.iUnion_mem f hf

@[simp]
theorem measurableSet_toMeasurableSpace_iff (F : ModalSigmaField R) {s : Set W} :
    @MeasurableSet W F.toMeasurableSpace s ↔ s ∈ F := Iff.rfl

/-- Construct a `ModalSigmaField R` from a `MeasurableSpace W` whose measurable sets are closed
under `KripkeFrame.diamondRel R`. -/
@[expose] def ofMeasurableSpace (m : MeasurableSpace W)
    (hdiam : ∀ s : Set W, @MeasurableSet W m s → @MeasurableSet W m (KripkeFrame.diamondRel R s)) :
    ModalSigmaField R where
  carrier := {s : Set W | @MeasurableSet W m s}
  univ_mem' := @MeasurableSet.univ W m
  compl_mem' _ hs := @MeasurableSet.compl W _ m hs
  iUnion_mem' f hf := @MeasurableSet.iUnion W ℕ m _ f hf
  diamondRel_mem' s hs := hdiam s hs

@[simp, grind =]
theorem mem_ofMeasurableSpace_iff (m : MeasurableSpace W)
    (hdiam : ∀ s : Set W, @MeasurableSet W m s → @MeasurableSet W m (KripkeFrame.diamondRel R s))
    {s : Set W} :
    s ∈ ofMeasurableSpace m hdiam ↔ @MeasurableSet W m s := Iff.rfl

/-- Underlying `ModalAlgebra` on a modal $\sigma$-field `F`. -/
@[expose, instance_reducible]
def toModalAlgebra (F : ModalSigmaField R) : ModalAlgebra F where
  __ := (inferInstance : PartialOrder F)
  sup s t := ⟨(s : Set W) ∪ t, F.union_mem s.2 t.2⟩
  inf s t := ⟨(s : Set W) ∩ t, F.inter_mem s.2 t.2⟩
  compl s := ⟨(s : Set W)ᶜ, F.compl_mem s.2⟩
  sdiff s t := ⟨(s : Set W) \ t, F.sdiff_mem s.2 t.2⟩
  himp s t := ⟨(t : Set W) ∪ (s : Set W)ᶜ, F.union_mem t.2 (F.compl_mem s.2)⟩
  top := ⟨Set.univ, F.univ_mem⟩
  bot := ⟨∅, F.empty_mem⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h1 h2 := Set.union_subset h1 h2
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h1 h2 := Set.subset_inter h1 h2
  le_sup_inf _ _ _ := Set.union_inter_distrib_left _ _ _ |>.superset
  inf_compl_le_bot _ := Set.inter_compl_self _ |>.subset
  top_le_sup_compl _ := Set.union_compl_self _ |>.superset
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _
  sdiff_eq s t := Subtype.ext (Set.sdiff_eq (s := (s : Set W)) (t := (t : Set W)))
  himp_eq _ _ := rfl
  box s := ⟨KripkeFrame.boxRel R s, F.boxRel_mem s.2⟩
  box_top := Subtype.ext (KripkeFrame.boxRel_univ R)
  box_inf s t := Subtype.ext (KripkeFrame.boxRel_inter R s t)

/-- Every modal $\sigma$-field `F` on `(W, R)` forms a `SigmaModalAlgebra` under set operations
and `KripkeFrame.boxRel R` / `KripkeFrame.diamondRel R`. -/
@[instance_reducible]
instance instSigmaModalAlgebra (F : ModalSigmaField R) : SigmaModalAlgebra F where
  toModalAlgebra := F.toModalAlgebra
  csup s := ⟨⋃ n : ℕ, (s n : Set W), F.iUnion_mem _ fun n ↦ (s n).2⟩
  le_csup s k _ hx := Set.mem_iUnion.mpr ⟨k, hx⟩
  csup_le h _ hx := let ⟨k, hk⟩ := Set.mem_iUnion.mp hx; h k hk
  diamond_csup s := by
    apply Subtype.ext
    change (KripkeFrame.boxRel R (⋃ n : ℕ, (s n : Set W))ᶜ)ᶜ =
      ⋃ n : ℕ, (KripkeFrame.boxRel R (s n : Set W)ᶜ)ᶜ
    simp only [KripkeFrame.compl_boxRel_compl, KripkeFrame.diamondRel_iUnion]

@[simp] theorem coe_top (F : ModalSigmaField R) : ((⊤ : F) : Set W) = Set.univ := rfl

@[simp] theorem coe_bot (F : ModalSigmaField R) : ((⊥ : F) : Set W) = ∅ := rfl

@[simp] theorem coe_sup (F : ModalSigmaField R) (s t : F) :
    ((s ⊔ t : F) : Set W) = (s : Set W) ∪ t := rfl

@[simp] theorem coe_inf (F : ModalSigmaField R) (s t : F) :
    ((s ⊓ t : F) : Set W) = (s : Set W) ∩ t := rfl

@[simp] theorem coe_compl (F : ModalSigmaField R) (s : F) :
    ((sᶜ : F) : Set W) = (s : Set W)ᶜ := rfl

@[simp] theorem coe_sdiff (F : ModalSigmaField R) (s t : F) :
    ((s \ t : F) : Set W) = (s : Set W) \ t := rfl

@[simp] theorem coe_symmDiff (F : ModalSigmaField R) (s t : F) :
    ((s ∆ t : F) : Set W) = (s : Set W) ∆ t := rfl

@[simp] theorem coe_csup (F : ModalSigmaField R) (s : ℕ → F) :
    ((SigmaBooleanAlgebra.csup s : F) : Set W) = ⋃ n : ℕ, (s n : Set W) := rfl

@[simp] theorem coe_cinf (F : ModalSigmaField R) (s : ℕ → F) :
    ((SigmaBooleanAlgebra.cinf s : F) : Set W) = ⋂ n : ℕ, (s n : Set W) := by
  simp only [SigmaBooleanAlgebra.cinf_def, coe_compl, coe_csup, Set.compl_iUnion, compl_compl]

@[simp] theorem coe_box (F : ModalSigmaField R) (s : F) :
    ((ModalAlgebra.box s : F) : Set W) = KripkeFrame.boxRel R s := rfl

@[simp] theorem coe_diamond (F : ModalSigmaField R) (s : F) :
    ((ModalAlgebra.diamond s : F) : Set W) = KripkeFrame.diamondRel R s := by
  rw [ModalAlgebra.diamond_def, coe_compl, coe_box]
  exact KripkeFrame.compl_boxRel_compl R (s : Set W)

/-- Arbitrary intersection of a family of modal $\sigma$-fields on `(W, R)`. -/
@[expose] def iInf {ι : Sort*} (F : ι → ModalSigmaField R) : ModalSigmaField R where
  carrier := ⋂ i, (F i : Set (Set W))
  univ_mem' := Set.mem_iInter.mpr fun i ↦ (F i).univ_mem
  compl_mem' _ hs := Set.mem_iInter.mpr fun i ↦ (F i).compl_mem (Set.mem_iInter.mp hs i)
  iUnion_mem' s hs := Set.mem_iInter.mpr fun i ↦
    (F i).iUnion_mem s fun n ↦ Set.mem_iInter.mp (hs n) i
  diamondRel_mem' _ hs := Set.mem_iInter.mpr fun i ↦
    (F i).diamondRel_mem (Set.mem_iInter.mp hs i)

/-- The modal $\sigma$-field on `(W, R)` generated by a collection `C : Set (Set W)`. -/
@[expose] def generate (C : Set (Set W)) : ModalSigmaField R :=
  iInf fun F : {F : ModalSigmaField R // C ⊆ F} ↦ F.1

theorem subset_generate (C : Set (Set W)) : C ⊆ generate (R := R) C := fun _ hs ↦
  Set.mem_iInter.mpr fun F ↦ F.2 hs

theorem generate_le {C : Set (Set W)} {G : ModalSigmaField R} (hCG : C ⊆ G) :
    (generate (R := R) C : Set (Set W)) ⊆ G := fun _ hs ↦
  Set.mem_iInter.mp hs ⟨G, hCG⟩

end ModalSigmaField

end ModalSigmaFields

/-! ### $\sigma$-Modal spaces, measurable $\sigma$-modal spaces, and restricted Jónsson–Tarski -/

section RestrictedJonssonTarski

/-- A *modal space* (descriptive general frame) is a Stone space `(X, τ)` equipped with a
point-closed accessibility relation `R` such that `KripkeFrame.diamondRel R` maps clopen subsets to
clopen subsets. -/
class IsModalSpace {X : Type*} [TopologicalSpace X] (R : X → X → Prop) : Prop
    extends CompactSpace X, T2Space X, TotallyDisconnectedSpace X where
  /-- Every point image `R[x]` is closed. -/
  isClosed_image (x : X) : IsClosed {y : X | R x y}
  /-- `KripkeFrame.diamondRel R` preserves clopenness. -/
  isClopen_diamondRel (a : TopologicalSpace.Clopens X) :
    IsClopen (KripkeFrame.diamondRel R a)

/-- A *$\sigma$-modal space* is a modal space `(X, τ, R)` over a $\sigma$-Stone space `(X, τ)`
satisfying $\Diamond_R(\overline{\bigcup_{n \in \mathbb{N}} a_n}) =
\overline{\Diamond_R(\bigcup_{n \in \mathbb{N}} a_n)}$ for every sequence of clopen sets. -/
class IsSigmaModalSpace {X : Type*} [TopologicalSpace X] [IsSigmaStoneSpace X]
    (R : X → X → Prop) : Prop extends IsModalSpace R where
  /-- $\Diamond_R$ commutes with closures of countable unions of clopen sets. -/
  diamondRel_closure_iUnion_clopens (a : ℕ → TopologicalSpace.Clopens X) :
    KripkeFrame.diamondRel R (closure (⋃ n : ℕ, (a n : Set X))) =
      closure (KripkeFrame.diamondRel R (⋃ n : ℕ, (a n : Set X)))

/-- A *measurable $\sigma$-modal space* is a $\sigma$-modal space `(X, τ, R)` such that
`KripkeFrame.diamondRel R` maps Baire null-sets to Baire null-sets. -/
class IsMeasurableSigmaModalSpace {X : Type*} [TopologicalSpace X] [IsSigmaStoneSpace X]
    (R : X → X → Prop) : Prop extends IsSigmaModalSpace R where
  /-- `KripkeFrame.diamondRel R` preserves Baire null-sets. -/
  isBaireNullSet_diamondRel {S : Set X} :
    IsBaireNullSet S → IsBaireNullSet (KripkeFrame.diamondRel R S)

section ModalSpaceClopens

variable {X : Type*} [TopologicalSpace X]

/-- The clopen algebra of a modal space `(X, R)` carries a canonical `ModalAlgebra` structure
with $\Box a = \Box_R a$ and $\Diamond a = \Diamond_R a$. -/
@[expose, instance_reducible]
def Clopens.modalAlgebraOfRel (R : X → X → Prop) [IsModalSpace R] :
    ModalAlgebra (TopologicalSpace.Clopens X) where
  box a := ⟨KripkeFrame.boxRel R a, by
    rw [← KripkeFrame.compl_diamondRel_compl]
    exact (IsModalSpace.isClopen_diamondRel aᶜ).compl⟩
  box_top := TopologicalSpace.Clopens.ext (KripkeFrame.boxRel_univ R)
  box_inf a b := TopologicalSpace.Clopens.ext (KripkeFrame.boxRel_inter R a b)

/-- The clopen algebra of a $\sigma$-modal space `(X, R)` carries a canonical `SigmaModalAlgebra`
structure. -/
@[expose, instance_reducible]
def Clopens.sigmaModalAlgebraOfRel [IsSigmaStoneSpace X]
    (R : X → X → Prop) [IsSigmaModalSpace R] :
    SigmaModalAlgebra (TopologicalSpace.Clopens X) where
  toModalAlgebra := Clopens.modalAlgebraOfRel R
  csup := (TopologicalSpace.Clopens.instSigmaBooleanAlgebra (X := X)).csup
  le_csup := (TopologicalSpace.Clopens.instSigmaBooleanAlgebra (X := X)).le_csup
  csup_le := (TopologicalSpace.Clopens.instSigmaBooleanAlgebra (X := X)).csup_le
  diamond_csup a := by
    apply TopologicalSpace.Clopens.ext
    simp only [ModalAlgebra.diamond_def, TopologicalSpace.Clopens.coe_compl,
      TopologicalSpace.Clopens.coe_csup]
    change (KripkeFrame.boxRel R (closure (⋃ n : ℕ, (a n : Set X)))ᶜ)ᶜ =
      closure (⋃ n : ℕ, (KripkeFrame.boxRel R (a n : Set X)ᶜ)ᶜ)
    simp only [KripkeFrame.compl_boxRel_compl, IsSigmaModalSpace.diamondRel_closure_iUnion_clopens,
      KripkeFrame.diamondRel_iUnion]

/-- Compactness intersection property for decreasing sequences of clopen sets in a modal space:
$\bigcap_{n \in \mathbb{N}} \Diamond_R a_n = \Diamond_R(\bigcap_{n \in \mathbb{N}} a_n)$. -/
theorem IsModalSpace.iInter_diamondRel_eq_diamondRel_iInter_of_antitone
    {R : X → X → Prop} [IsModalSpace R]
    (a : ℕ → TopologicalSpace.Clopens X) (hant : Antitone a) :
    (⋂ n : ℕ, KripkeFrame.diamondRel R (a n : Set X)) =
      KripkeFrame.diamondRel R (⋂ n : ℕ, (a n : Set X)) := by
  apply Set.Subset.antisymm
  · intro x hx
    let K : ℕ → Set X := fun n ↦ {y : X | R x y} ∩ (a n : Set X)
    have hK_anti : Antitone K := fun m n hmn ↦
      Set.inter_subset_inter_right _ (hant hmn)
    have hK_ne : ∀ n : ℕ, (K n).Nonempty := fun n ↦ by
      obtain ⟨y, hya, hxy⟩ := Set.mem_iInter.mp hx n
      exact ⟨y, hxy, hya⟩
    have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun n ↦
      (IsModalSpace.isClosed_image x).inter (a n).isClopen.isClosed
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K (fun i ↦ hK_anti (Nat.le_succ i)) hK_ne (hK_closed 0).isCompact hK_closed
    refine ⟨y, Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hy n).2,
      (Set.mem_iInter.mp hy 0).1⟩
  · exact Set.subset_iInter fun n ↦ KripkeFrame.diamondRel_mono (Set.iInter_subset _ n)

end ModalSpaceClopens

namespace StoneSpectrum

open _root_.StoneSpectrum

section ModalSpace

variable {α : Type*} [ModalAlgebra α]

/-- Canonical Jónsson–Tarski accessibility relation on `StoneSpectrum α`. -/
@[expose] def ultrafilterRel (P Q : StoneSpectrum α) : Prop :=
  ∀ a : α, ModalAlgebra.box a ∈ P.1 → a ∈ Q.1

@[grind =]
lemma ultrafilterRel_iff {P Q : StoneSpectrum α} :
    ultrafilterRel P Q ↔ ∀ a : α, ModalAlgebra.box a ∈ P.1 → a ∈ Q.1 := Iff.rfl

theorem box_mem_iff_forall_ultrafilterRel {P : StoneSpectrum α} {a : α} :
    ModalAlgebra.box a ∈ P.1 ↔ ∀ Q : StoneSpectrum α, ultrafilterRel P Q → a ∈ Q.1 := by
  rw [ModalAlgebra.box_mem_iff_forall_ultrafilterRel (α := α) (P := ⟨P.1, P.2⟩)]
  exact ⟨fun h Q hPQ ↦ h ⟨Q.1, Q.2⟩ hPQ, fun h Q hPQ ↦ h ⟨Q.1, Q.2⟩ hPQ⟩

theorem diamond_mem_iff_exists_ultrafilterRel {P : StoneSpectrum α} {a : α} :
    ModalAlgebra.diamond a ∈ P.1 ↔ ∃ Q : StoneSpectrum α, ultrafilterRel P Q ∧ a ∈ Q.1 := by
  rw [ModalAlgebra.diamond_mem_iff_exists_ultrafilterRel (α := α) (P := ⟨P.1, P.2⟩)]
  exact ⟨fun ⟨Q, hPQ, haQ⟩ ↦ ⟨⟨Q.1, Q.2⟩, hPQ, haQ⟩,
    fun ⟨Q, hPQ, haQ⟩ ↦ ⟨⟨Q.1, Q.2⟩, hPQ, haQ⟩⟩

/-- On `StoneSpectrum α`, `KripkeFrame.diamondRel ultrafilterRel` maps `basicSet a`
to `basicSet (ModalAlgebra.diamond a)`. -/
@[simp, grind =]
theorem diamondRel_ultrafilterRel_basicSet (a : α) :
    KripkeFrame.diamondRel (ultrafilterRel (α := α)) (basicSet a) =
      basicSet (ModalAlgebra.diamond a) := by
  ext P
  simp only [KripkeFrame.mem_diamondRel_iff, mem_basicSet]
  exact ⟨fun ⟨Q, haQ, hPQ⟩ ↦
      (diamond_mem_iff_exists_ultrafilterRel (P := P) (a := a)).mpr ⟨Q, hPQ, haQ⟩,
    fun h ↦ let ⟨Q, hPQ, haQ⟩ :=
      (diamond_mem_iff_exists_ultrafilterRel (P := P) (a := a)).mp h; ⟨Q, haQ, hPQ⟩⟩

/-- On `StoneSpectrum α`, `KripkeFrame.boxRel ultrafilterRel` maps `basicSet a`
to `basicSet (ModalAlgebra.box a)`. -/
@[simp, grind =]
theorem boxRel_ultrafilterRel_basicSet (a : α) :
    KripkeFrame.boxRel (ultrafilterRel (α := α)) (basicSet a) =
      basicSet (ModalAlgebra.box a) := by
  ext P
  simp only [KripkeFrame.mem_boxRel_iff, mem_basicSet]
  exact (box_mem_iff_forall_ultrafilterRel (P := P) (a := a)).symm

/-- The Stone spectrum of any `ModalAlgebra α` equipped with `ultrafilterRel` is a
modal space (`IsModalSpace`). -/
instance instIsModalSpace : IsModalSpace (ultrafilterRel (α := α)) where
  isClosed_image P := by
    have heq : {Q : StoneSpectrum α | ultrafilterRel P Q} =
        ⋂ (a : α) (_ : ModalAlgebra.box a ∈ P.1), basicSet a := by
      ext Q
      simp [ultrafilterRel_iff]
    rw [heq]
    exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ isClosed_basicSet a
  isClopen_diamondRel K := by
    obtain ⟨a, rfl⟩ := basicClopen_surjective K
    rw [coe_basicClopen, diamondRel_ultrafilterRel_basicSet]
    exact isClopen_basicSet (ModalAlgebra.diamond a)

end ModalSpace

section SigmaModalSpace

/-- Restricted Jónsson–Tarski duality (Theorem 1(1)): if `α` is a $\sigma$-modal algebra, then its
dual Stone space `(StoneSpectrum α, ultrafilterRel)` is a $\sigma$-modal space. -/
instance instIsSigmaModalSpace {α : Type*} [SigmaModalAlgebra α] :
    IsSigmaModalSpace (ultrafilterRel (α := α)) where
  diamondRel_closure_iUnion_clopens a := by
    let b : ℕ → α := fun n ↦ (clopensOrderIso α).symm (a n)
    have ha : ∀ n : ℕ, (a n : Set (StoneSpectrum α)) = basicSet (b n) := fun n ↦ by
      rw [← coe_basicClopen, ← clopensOrderIso_apply, OrderIso.apply_symm_apply]
    simp_rw [ha]
    rw [closure_iUnion_basicSet_eq_basicSet_csup, diamondRel_ultrafilterRel_basicSet,
      SigmaModalAlgebra.diamond_csup_eq b, ← closure_iUnion_basicSet_eq_basicSet_csup,
      KripkeFrame.diamondRel_iUnion]
    simp_rw [diamondRel_ultrafilterRel_basicSet]

/-- Restricted Jónsson–Tarski duality (Theorem 1(2)): if `α` is a measurable $\sigma$-modal algebra,
then `(StoneSpectrum α, ultrafilterRel)` is a measurable $\sigma$-modal space. -/
instance instIsMeasurableSigmaModalSpace {α : Type*} [MeasurableSigmaModalAlgebra α] :
    IsMeasurableSigmaModalSpace (ultrafilterRel (α := α)) where
  isBaireNullSet_diamondRel {S} hS := by
    obtain ⟨T, hT_basic, hST⟩ := hS
    have hsub : KripkeFrame.diamondRel (ultrafilterRel (α := α)) S ⊆
        ⋃ n : ℕ, KripkeFrame.diamondRel (ultrafilterRel (α := α)) (T n) := by
      rw [← KripkeFrame.diamondRel_iUnion]
      exact KripkeFrame.diamondRel_mono hST
    refine IsBaireNullSet.mono hsub (isBaireNullSet_iUnion fun n ↦ ?_)
    obtain ⟨a, hTn_eq, hTn_int⟩ := hT_basic n
    let a' : ℕ → TopologicalSpace.Clopens (StoneSpectrum α) :=
      Nat.rec (motive := fun _ ↦ TopologicalSpace.Clopens (StoneSpectrum α))
        (a 0) (fun k ih ↦ ih ⊓ a (k + 1))
    have ha'_succ : ∀ k : ℕ, a' (k + 1) ≤ a' k := fun k ↦ inf_le_left
    have ha'_anti : Antitone a' := antitone_nat_of_succ_le ha'_succ
    have ha'_inter : (⋂ k : ℕ, SetLike.coe (a' k)) = (⋂ k : ℕ, SetLike.coe (a k)) := by
      apply Set.Subset.antisymm
      · refine Set.subset_iInter fun k ↦ ?_
        cases k with
        | zero => exact Set.iInter_subset (fun j ↦ SetLike.coe (a' j)) 0
        | succ m =>
          refine (Set.iInter_subset (fun j ↦ SetLike.coe (a' j)) (m + 1)).trans ?_
          change SetLike.coe (a' m ⊓ a (m + 1)) ⊆ SetLike.coe (a (m + 1))
          rw [TopologicalSpace.Clopens.coe_inf]
          exact Set.inter_subset_right
      · refine Set.subset_iInter fun k x hx ↦ ?_
        induction k with
        | zero => exact Set.mem_iInter.mp hx 0
        | succ m ih => exact ⟨ih, Set.mem_iInter.mp hx (m + 1)⟩
    let b : ℕ → α := fun k ↦ (clopensOrderIso α).symm (a' k)
    have hb_anti : Antitone b := fun j k hjk ↦
      (clopensOrderIso α).symm.monotone (ha'_anti hjk)
    have ha'_basic : ∀ k : ℕ, SetLike.coe (a' k) = basicSet (b k) := fun k ↦ by
      rw [← coe_basicClopen, ← clopensOrderIso_apply, OrderIso.apply_symm_apply]
    have hb_cinf : SigmaBooleanAlgebra.cinf b = ⊥ := by
      apply basicClopen_injective
      apply TopologicalSpace.Clopens.ext
      rw [coe_basicClopen, coe_basicClopen, StoneSpectrum.basicSet_bot]
      have hcl_cinf : SetLike.coe (SigmaBooleanAlgebra.cinf a') =
          interior (⋂ k : ℕ, SetLike.coe (a' k)) :=
        TopologicalSpace.Clopens.coe_cinf a'
      rw [ha'_inter, hTn_int] at hcl_cinf
      have hmap := OrderIso.map_cinf (clopensOrderIso α) b
      have hba : (fun k ↦ clopensOrderIso α (b k)) = a' := funext fun k ↦
        (clopensOrderIso α).apply_symm_apply (a' k)
      rw [hba] at hmap
      have hset : SetLike.coe (clopensOrderIso α (SigmaBooleanAlgebra.cinf b)) = ∅ := by
        rw [hmap]
        exact hcl_cinf
      simpa using hset
    have hdiam_cinf : SigmaBooleanAlgebra.cinf (fun k ↦ ModalAlgebra.diamond (b k)) = ⊥ :=
      MeasurableSigmaModalAlgebra.cinf_diamond_eq_bot_of_antitone b hb_anti hb_cinf
    let d : ℕ → TopologicalSpace.Clopens (StoneSpectrum α) :=
      fun k ↦ basicClopen (ModalAlgebra.diamond (b k))
    have hd_inter : KripkeFrame.diamondRel (ultrafilterRel (α := α)) (T n) =
        ⋂ k : ℕ, SetLike.coe (d k) := by
      rw [hTn_eq, ← ha'_inter,
        ← IsModalSpace.iInter_diamondRel_eq_diamondRel_iInter_of_antitone a' ha'_anti]
      refine Set.iInter_congr fun k ↦ ?_
      rw [ha'_basic k, diamondRel_ultrafilterRel_basicSet, coe_basicClopen]
    refine IsBasicNullSet.isBaireNullSet ⟨d, hd_inter, ?_⟩
    have hmap_d : SigmaBooleanAlgebra.cinf d =
        basicClopen (SigmaBooleanAlgebra.cinf (fun k ↦ ModalAlgebra.diamond (b k))) :=
      (OrderIso.map_cinf (clopensOrderIso α) (fun k ↦ ModalAlgebra.diamond (b k))).symm
    rw [hdiam_cinf, ← clopensOrderIso_apply, BotHomClass.map_bot] at hmap_d
    have hset :=
      congrArg (fun K : TopologicalSpace.Clopens (StoneSpectrum α) ↦ SetLike.coe K) hmap_d
    rw [TopologicalSpace.Clopens.coe_cinf, TopologicalSpace.Clopens.coe_bot] at hset
    exact hset

end SigmaModalSpace

end StoneSpectrum

/-- Converse of restricted Jónsson–Tarski duality (Theorem 1(1)): if
`(StoneSpectrum α, ultrafilterRel)` is a $\sigma$-modal space, then `α` is a
$\sigma$-modal algebra. -/
@[expose, instance_reducible]
noncomputable def SigmaModalAlgebra.ofStoneSpectrum (α : Type*) [M : ModalAlgebra α]
    [IsSigmaStoneSpace (StoneSpectrum α)]
    [IsSigmaModalSpace (StoneSpectrum.ultrafilterRel (α := α))] :
    SigmaModalAlgebra α where
  toModalAlgebra := M
  csup b := (StoneSpectrum.clopensOrderIso α).symm
    (SigmaBooleanAlgebra.csup (fun n ↦ StoneSpectrum.basicClopen (b n)))
  le_csup b k := by
    rw [← StoneSpectrum.basicClopen_le_iff, ← StoneSpectrum.clopensOrderIso_apply,
      ← StoneSpectrum.clopensOrderIso_apply, OrderIso.apply_symm_apply]
    exact @SigmaBooleanAlgebra.le_csup (TopologicalSpace.Clopens (StoneSpectrum α))
      (TopologicalSpace.Clopens.instSigmaBooleanAlgebra)
      (fun n ↦ StoneSpectrum.basicClopen (b n)) k
  csup_le {b u} hu := by
    rw [← StoneSpectrum.basicClopen_le_iff, ← StoneSpectrum.clopensOrderIso_apply,
      ← StoneSpectrum.clopensOrderIso_apply, OrderIso.apply_symm_apply]
    exact @SigmaBooleanAlgebra.csup_le (TopologicalSpace.Clopens (StoneSpectrum α))
      (TopologicalSpace.Clopens.instSigmaBooleanAlgebra)
      (fun n ↦ StoneSpectrum.basicClopen (b n)) (StoneSpectrum.basicClopen u)
      fun k ↦ StoneSpectrum.basicClopen_le_iff.mpr (hu k)
  diamond_csup b := by
    apply StoneSpectrum.basicClopen_injective
    apply TopologicalSpace.Clopens.ext
    rw [StoneSpectrum.coe_basicClopen, ← StoneSpectrum.diamondRel_ultrafilterRel_basicSet]
    have hinner : StoneSpectrum.basicSet ((StoneSpectrum.clopensOrderIso α).symm
        (SigmaBooleanAlgebra.csup (fun n ↦ StoneSpectrum.basicClopen (b n)))) =
        closure (⋃ n : ℕ, (StoneSpectrum.basicClopen (b n) : Set (StoneSpectrum α))) := by
      rw [← StoneSpectrum.coe_basicClopen, ← StoneSpectrum.clopensOrderIso_apply,
        OrderIso.apply_symm_apply, TopologicalSpace.Clopens.coe_csup]
    rw [hinner, IsSigmaModalSpace.diamondRel_closure_iUnion_clopens,
      KripkeFrame.diamondRel_iUnion]
    change closure (⋃ n : ℕ, KripkeFrame.diamondRel (StoneSpectrum.ultrafilterRel (α := α))
        (StoneSpectrum.basicClopen (b n) : Set (StoneSpectrum α))) =
      StoneSpectrum.basicSet ((StoneSpectrum.clopensOrderIso α).symm
        (SigmaBooleanAlgebra.csup (fun n ↦
          StoneSpectrum.basicClopen (ModalAlgebra.diamond (b n)))))
    rw [← StoneSpectrum.coe_basicClopen, ← StoneSpectrum.clopensOrderIso_apply,
      OrderIso.apply_symm_apply, TopologicalSpace.Clopens.coe_csup]
    simp_rw [StoneSpectrum.coe_basicClopen, ← StoneSpectrum.diamondRel_ultrafilterRel_basicSet]

/-- Converse of restricted Jónsson–Tarski duality (Theorem 1(2)): if
`(StoneSpectrum α, ultrafilterRel)` is a measurable $\sigma$-modal space, then `α` is a
measurable $\sigma$-modal algebra. -/
@[expose, instance_reducible]
noncomputable def MeasurableSigmaModalAlgebra.ofStoneSpectrum (α : Type*) [M : ModalAlgebra α]
    [IsSigmaStoneSpace (StoneSpectrum α)]
    [IsMeasurableSigmaModalSpace (StoneSpectrum.ultrafilterRel (α := α))] :
    MeasurableSigmaModalAlgebra α where
  toSigmaModalAlgebra := SigmaModalAlgebra.ofStoneSpectrum α
  cinf_diamond_eq_bot_of_antitone b hant hbot := by
    let instSig : SigmaBooleanAlgebra α :=
      (SigmaModalAlgebra.ofStoneSpectrum α).toSigmaBooleanAlgebra
    let a : ℕ → TopologicalSpace.Clopens (StoneSpectrum α) :=
      fun n ↦ StoneSpectrum.basicClopen (b n)
    have ha_anti : Antitone a := fun m n hmn ↦
      StoneSpectrum.basicClopen_le_iff.mpr (hant hmn)
    have ha_int : interior (⋂ n : ℕ, (a n : Set (StoneSpectrum α))) = ∅ := by
      have hmap : SigmaBooleanAlgebra.cinf a =
          (StoneSpectrum.clopensOrderIso α)
            (@SigmaBooleanAlgebra.cinf α instSig b) :=
        (@OrderIso.map_cinf α (TopologicalSpace.Clopens (StoneSpectrum α)) instSig _
          (StoneSpectrum.clopensOrderIso α) b).symm
      rw [hbot, BotHomClass.map_bot] at hmap
      have hset := congrArg (fun K : TopologicalSpace.Clopens (StoneSpectrum α) ↦
        (K : Set (StoneSpectrum α))) hmap
      rw [TopologicalSpace.Clopens.coe_cinf] at hset
      exact hset
    have hnull : IsBaireNullSet (⋂ n : ℕ, (a n : Set (StoneSpectrum α))) :=
      IsBasicNullSet.isBaireNullSet ⟨a, rfl, ha_int⟩
    have hdiam_null : IsBaireNullSet (⋂ n : ℕ,
        (StoneSpectrum.basicClopen (ModalAlgebra.diamond (b n)) : Set (StoneSpectrum α))) := by
      have heq : (⋂ n : ℕ,
          (StoneSpectrum.basicClopen (ModalAlgebra.diamond (b n)) : Set (StoneSpectrum α))) =
          KripkeFrame.diamondRel (StoneSpectrum.ultrafilterRel (α := α))
            (⋂ n : ℕ, (a n : Set (StoneSpectrum α))) := by
        rw [← IsModalSpace.iInter_diamondRel_eq_diamondRel_iInter_of_antitone a ha_anti]
        refine Set.iInter_congr fun n ↦ ?_
        rw [StoneSpectrum.coe_basicClopen, StoneSpectrum.coe_basicClopen,
          StoneSpectrum.diamondRel_ultrafilterRel_basicSet]
      rw [heq]
      exact IsMeasurableSigmaModalSpace.isBaireNullSet_diamondRel hnull
    let c : TopologicalSpace.Clopens (StoneSpectrum α) :=
      StoneSpectrum.basicClopen
        (@SigmaBooleanAlgebra.cinf α instSig (fun n ↦ ModalAlgebra.diamond (b n)))
    have hc_set : (c : Set (StoneSpectrum α)) =
        interior (⋂ n : ℕ,
          (StoneSpectrum.basicClopen (ModalAlgebra.diamond (b n)) : Set (StoneSpectrum α))) := by
      have hmap : c =
          SigmaBooleanAlgebra.cinf
            (fun n ↦ StoneSpectrum.basicClopen (ModalAlgebra.diamond (b n))) :=
        @OrderIso.map_cinf α (TopologicalSpace.Clopens (StoneSpectrum α)) instSig _
          (StoneSpectrum.clopensOrderIso α) (fun n ↦ ModalAlgebra.diamond (b n))
      have hset := congrArg (fun K : TopologicalSpace.Clopens (StoneSpectrum α) ↦
        (K : Set (StoneSpectrum α))) hmap
      rw [TopologicalSpace.Clopens.coe_cinf] at hset
      exact hset
    have hc_null : IsBaireNullSet (c : Set (StoneSpectrum α)) :=
      hdiam_null.mono (hc_set ▸ interior_subset)
    have hc_empty : (c : Set (StoneSpectrum α)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      exact not_isBaireNullSet_of_isOpen_nonempty c.isClopen.isOpen ⟨x, hx⟩ hc_null
    apply StoneSpectrum.basicClopen_injective
    apply TopologicalSpace.Clopens.ext
    rw [StoneSpectrum.coe_basicClopen, StoneSpectrum.coe_basicClopen, StoneSpectrum.basicSet_bot]
    exact hc_empty

end RestrictedJonssonTarski

/-! ### Modal Baire sets, modal Baire null-sets, and the Modal Loomis–Sikorski Theorem -/

section ModalLoomisSikorski

section BaireFieldAndNullIdeal

variable {X : Type*} [TopologicalSpace X] [IsSigmaStoneSpace X] (R : X → X → Prop)

/-- The modal Baire $\sigma$-field $\mathrm{Baire}(\mathbb{X})$ generated by all clopen subsets
of `(X, τ)` on the Kripke frame `(X, R)`. -/
@[expose] def modalBaireField : ModalSigmaField R :=
  ModalSigmaField.generate {s : Set X | IsClopen s}

omit [IsSigmaStoneSpace X] in
/-- Every clopen subset of `X` belongs to `modalBaireField R`. -/
theorem isClopen_mem_modalBaireField {s : Set X} (hs : IsClopen s) : s ∈ modalBaireField R :=
  ModalSigmaField.subset_generate {s : Set X | IsClopen s} hs

/-- In a measurable $\sigma$-modal space `(X, R)`, the collection of modal Baire null-sets
(sets in `modalBaireField R` that are Baire null-sets) forms a `ModalSigmaIdeal` of
`modalBaireField R`. -/
@[expose] def modalBaireNullIdeal [IsMeasurableSigmaModalSpace R] :
    ModalSigmaIdeal (modalBaireField R) where
  carrier := {S : modalBaireField R | IsBaireNullSet (S : Set X)}
  lower' {_ _} hle hS := hS.mono fun _ hx ↦ hle hx
  nonempty' := ⟨⊥, by change IsBaireNullSet ((⊥ : modalBaireField R) : Set X); simp⟩
  directed' S₁ hS₁ S₂ hS₂ :=
    ⟨S₁ ⊔ S₂, by
      change IsBaireNullSet ((S₁ ⊔ S₂ : modalBaireField R) : Set X)
      rw [ModalSigmaField.coe_sup]
      exact isBaireNullSet_union hS₁ hS₂, le_sup_left, le_sup_right⟩
  csup_mem' S hS := by
    change IsBaireNullSet ((SigmaBooleanAlgebra.csup S : modalBaireField R) : Set X)
    rw [ModalSigmaField.coe_csup]
    exact isBaireNullSet_iUnion hS
  diamond_mem' S hS := by
    change IsBaireNullSet ((ModalAlgebra.diamond S : modalBaireField R) : Set X)
    rw [ModalSigmaField.coe_diamond]
    exact IsMeasurableSigmaModalSpace.isBaireNullSet_diamondRel hS

@[simp, grind =]
theorem mem_modalBaireNullIdeal_iff [IsMeasurableSigmaModalSpace R] {S : modalBaireField R} :
    S ∈ modalBaireNullIdeal R ↔ IsBaireNullSet (S : Set X) := Iff.rfl

/-- Unique clopen representative theorem: in a measurable $\sigma$-modal space `(X, R)`, every
modal Baire set $S \in \mathrm{Baire}(\mathbb{X})$ is equivalent modulo the modal Baire null-sets
to a unique clopen subset of `X`. -/
theorem existsUnique_clopen_symmDiff_mem_modalBaireNullIdeal [IsMeasurableSigmaModalSpace R]
    (S : modalBaireField R) :
    ∃! a : TopologicalSpace.Clopens X,
      IsBaireNullSet ((S : Set X) ∆ (a : Set X)) := by
  let F₀ : ModalSigmaField R :=
    { carrier := {s : Set X | ∃ a : TopologicalSpace.Clopens X, IsBaireNullSet (s ∆ (a : Set X))}
      univ_mem' := ⟨⊤, by simp⟩
      compl_mem' := fun s ⟨a, ha⟩ ↦ ⟨aᶜ, by
        rw [TopologicalSpace.Clopens.coe_compl, compl_symmDiff_compl]
        exact ha⟩
      iUnion_mem' := fun s hs ↦ by
        choose a ha using hs
        let a_sup : TopologicalSpace.Clopens X := SigmaBooleanAlgebra.csup a
        have h1 : IsBaireNullSet ((⋃ n : ℕ, s n) ∆ (⋃ n : ℕ, (a n : Set X))) := by
          refine (isBaireNullSet_iUnion ha).mono fun x hx ↦ ?_
          rcases Set.mem_symmDiff.mp hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx1
            exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hxn, fun hxa ↦ hx2 (Set.mem_iUnion.mpr ⟨n, hxa⟩)⟩⟩
          · obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx1
            exact Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hxn, fun hxs ↦ hx2 (Set.mem_iUnion.mpr ⟨n, hxs⟩)⟩⟩
        let d : ℕ → TopologicalSpace.Clopens X := fun n ↦ a_sup ⊓ (a n)ᶜ
        have hd_inter : (⋂ n : ℕ, (d n : Set X)) = (a_sup : Set X) \ (⋃ n : ℕ, (a n : Set X)) := by
          ext x
          simp only [d, TopologicalSpace.Clopens.coe_inf, TopologicalSpace.Clopens.coe_compl,
            Set.mem_iInter, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_iUnion,
            not_exists]
          exact ⟨fun h ↦ ⟨(h 0).1, fun n ↦ (h n).2⟩, fun ⟨h1, h2⟩ n ↦ ⟨h1, h2 n⟩⟩
        have hd_int : interior (⋂ n : ℕ, (d n : Set X)) = ∅ := by
          rw [hd_inter, Set.sdiff_eq, interior_inter, a_sup.isClopen.isOpen.interior_eq,
            interior_compl, TopologicalSpace.Clopens.coe_csup, Set.inter_compl_self]
        have hsub : (⋃ n : ℕ, (a n : Set X)) ⊆ (a_sup : Set X) :=
          Set.iUnion_subset fun n ↦ SigmaBooleanAlgebra.le_csup a n
        have h2 : IsBaireNullSet ((⋃ n : ℕ, (a n : Set X)) ∆ (a_sup : Set X)) := by
          rw [symmDiff_comm, symmDiff_of_ge hsub]
          exact IsBasicNullSet.isBaireNullSet ⟨d, hd_inter.symm, hd_int⟩
        refine ⟨a_sup, (isBaireNullSet_union h1 h2).mono ?_⟩
        exact symmDiff_triangle (⋃ n : ℕ, s n) (⋃ n : ℕ, (a n : Set X)) (a_sup : Set X)
      diamondRel_mem' := fun s ⟨a, ha⟩ ↦ by
        let da : TopologicalSpace.Clopens X :=
          ⟨KripkeFrame.diamondRel R a, IsModalSpace.isClopen_diamondRel a⟩
        refine ⟨da, ?_⟩
        have hda : (da : Set X) = KripkeFrame.diamondRel R a := rfl
        rw [hda]
        refine (IsMeasurableSigmaModalSpace.isBaireNullSet_diamondRel (R := R) ha).mono
          fun x hx ↦ ?_
        rcases Set.mem_symmDiff.mp hx with ⟨⟨y, hys, hxy⟩, hxa⟩ | ⟨⟨y, hya, hxy⟩, hxs⟩
        · exact ⟨y, Or.inl ⟨hys, fun hya ↦ hxa ⟨y, hya, hxy⟩⟩, hxy⟩
        · exact ⟨y, Or.inr ⟨hya, fun hys ↦ hxs ⟨y, hys, hxy⟩⟩, hxy⟩ }
  have hgen : (modalBaireField R : Set (Set X)) ⊆ F₀ :=
    ModalSigmaField.generate_le fun s hs ↦ ⟨⟨s, hs⟩, by simp⟩
  obtain ⟨a, ha⟩ := hgen S.2
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  have hab_null : IsBaireNullSet ((a : Set X) ∆ (b : Set X)) :=
    (isBaireNullSet_union ha hb).mono <| by
      rw [symmDiff_comm (S : Set X) (a : Set X)]
      exact symmDiff_triangle (a : Set X) (S : Set X) (b : Set X)
  have hab_open : IsOpen ((a : Set X) ∆ (b : Set X)) := by
    rw [symmDiff_def]
    exact (a.isClopen.isOpen.sdiff b.isClopen.isClosed).union
      (b.isClopen.isOpen.sdiff a.isClopen.isClosed)
  have hab_empty : (a : Set X) ∆ (b : Set X) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact not_isBaireNullSet_of_isOpen_nonempty hab_open ⟨x, hx⟩ hab_null
  rw [← Set.bot_eq_empty, symmDiff_comm] at hab_empty
  exact TopologicalSpace.Clopens.ext (symmDiff_eq_bot.mp hab_empty)

/-- In a measurable $\sigma$-modal space `(X, R)`, the quotient of the modal Baire $\sigma$-field
$\mathrm{Baire}(\mathbb{X})$ modulo the modal Baire null-sets is isomorphic as a $\sigma$-modal
algebra (`ModalEquiv` + `SigmaBooleanEquiv`) to `TopologicalSpace.Clopens X`. -/
noncomputable def modalBaireQuotientModalEquiv [IsMeasurableSigmaModalSpace R] :
    @ModalEquiv ((modalBaireNullIdeal R).toIdeal.BooleanQuotient) (TopologicalSpace.Clopens X)
      (ModalSigmaIdeal.instModalAlgebraBooleanQuotient (modalBaireNullIdeal R))
      (Clopens.modalAlgebraOfRel R) := by
  let _ : SigmaModalAlgebra (TopologicalSpace.Clopens X) :=
    Clopens.sigmaModalAlgebraOfRel R
  let rep : modalBaireField R → TopologicalSpace.Clopens X := fun S ↦
    (existsUnique_clopen_symmDiff_mem_modalBaireNullIdeal R S).choose
  have hrep_spec : ∀ S : modalBaireField R, IsBaireNullSet ((S : Set X) ∆ (rep S : Set X)) :=
    fun S ↦ (existsUnique_clopen_symmDiff_mem_modalBaireNullIdeal R S).choose_spec.1
  have hrep_uniq : ∀ (S : modalBaireField R) (a : TopologicalSpace.Clopens X),
      IsBaireNullSet ((S : Set X) ∆ (a : Set X)) → a = rep S :=
    fun S a ha ↦ (existsUnique_clopen_symmDiff_mem_modalBaireNullIdeal R S).choose_spec.2 a ha
  have hrep_clopen : ∀ a : TopologicalSpace.Clopens X,
      rep ⟨(a : Set X), isClopen_mem_modalBaireField R a.isClopen⟩ = a := fun a ↦
    (hrep_uniq _ a (by simp)).symm
  let fHom : ModalHom (modalBaireField R) (TopologicalSpace.Clopens X) :=
    { toFun := rep
      map_sup' := fun S₁ S₂ ↦ by
        refine (hrep_uniq (S₁ ⊔ S₂) (rep S₁ ⊔ rep S₂) ?_).symm
        rw [ModalSigmaField.coe_sup, TopologicalSpace.Clopens.coe_sup]
        exact (isBaireNullSet_union (hrep_spec S₁) (hrep_spec S₂)).mono
          (BooleanAlgebra.sup_symmDiff_sup_le _ _ _ _)
      map_inf' := fun S₁ S₂ ↦ by
        refine (hrep_uniq (S₁ ⊓ S₂) (rep S₁ ⊓ rep S₂) ?_).symm
        rw [ModalSigmaField.coe_inf, TopologicalSpace.Clopens.coe_inf]
        exact (isBaireNullSet_union (hrep_spec S₁) (hrep_spec S₂)).mono
          (BooleanAlgebra.inf_symmDiff_inf_le _ _ _ _)
      map_top' := (hrep_uniq ⊤ ⊤ (by simp)).symm
      map_bot' := (hrep_uniq ⊥ ⊥ (by simp)).symm
      map_box' := fun S ↦ by
        refine (hrep_uniq (ModalAlgebra.box S) (ModalAlgebra.box (rep S)) ?_).symm
        rw [ModalSigmaField.coe_box]
        change IsBaireNullSet
          ((KripkeFrame.boxRel R (S : Set X)) ∆ (KripkeFrame.boxRel R (rep S : Set X)))
        have hbox_sub :
            (KripkeFrame.boxRel R (S : Set X)) ∆ (KripkeFrame.boxRel R (rep S : Set X)) ⊆
            KripkeFrame.diamondRel R ((S : Set X) ∆ (rep S : Set X)) := by
          rw [← compl_symmDiff_compl, KripkeFrame.compl_boxRel,
            KripkeFrame.compl_boxRel, ← compl_symmDiff_compl (S : Set X) (rep S : Set X)]
          intro x hx
          rcases Set.mem_symmDiff.mp hx with ⟨⟨y, hys, hxy⟩, hxa⟩ | ⟨⟨y, hya, hxy⟩, hxs⟩
          · exact ⟨y, Or.inl ⟨hys, fun hya ↦ hxa ⟨y, hya, hxy⟩⟩, hxy⟩
          · exact ⟨y, Or.inr ⟨hya, fun hys ↦ hxs ⟨y, hys, hxy⟩⟩, hxy⟩
        exact (IsMeasurableSigmaModalSpace.isBaireNullSet_diamondRel (hrep_spec S)).mono hbox_sub }
  have hf_vanish : ∀ S ∈ modalBaireNullIdeal R, fHom S = ⊥ := fun S hS ↦ by
    change rep S = ⊥
    have hS' : IsBaireNullSet ((S : Set X) ∆ ((⊥ : TopologicalSpace.Clopens X) : Set X)) := by
      rw [TopologicalSpace.Clopens.coe_bot, ← Set.bot_eq_empty, symmDiff_bot]
      exact hS
    exact (hrep_uniq S ⊥ hS').symm
  let qHom :
      ModalHom ((modalBaireNullIdeal R).toIdeal.BooleanQuotient) (TopologicalSpace.Clopens X) :=
    ModalSigmaIdeal.liftModalSigmaQuotient (modalBaireNullIdeal R) fHom hf_vanish
  refine ModalEquiv.ofBijective qHom ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Quotient.ind with | _ S₁ =>
    induction q₂ using Quotient.ind with | _ S₂ =>
    apply Quotient.sound
    change (S₁ ∆ S₂ : modalBaireField R) ∈ modalBaireNullIdeal R
    rw [mem_modalBaireNullIdeal_iff, ModalSigmaField.coe_symmDiff]
    have hrep_eq : rep S₁ = rep S₂ := hq
    have htri : (S₁ : Set X) ∆ (S₂ : Set X) ⊆
        ((S₁ : Set X) ∆ (rep S₁ : Set X)) ∪ ((S₂ : Set X) ∆ (rep S₂ : Set X)) := by
      rw [hrep_eq, symmDiff_comm (S₂ : Set X) (rep S₂ : Set X)]
      exact symmDiff_triangle (S₁ : Set X) (rep S₂ : Set X) (S₂ : Set X)
    exact (isBaireNullSet_union (hrep_spec S₁) (hrep_spec S₂)).mono htri
  · intro a
    let S : modalBaireField R := ⟨(a : Set X), isClopen_mem_modalBaireField R a.isClopen⟩
    exact ⟨(modalBaireNullIdeal R).toIdeal.mkBooleanQuotient S, hrep_clopen a⟩

end BaireFieldAndNullIdeal

/-- **Modal Loomis–Sikorski Representation Theorem**: every measurable $\sigma$-modal algebra `α`
is isomorphic (via an order isomorphism commuting with `ModalAlgebra.box`, `ModalAlgebra.diamond`,
`SigmaBooleanAlgebra.csup`, and `SigmaBooleanAlgebra.cinf`) to a concrete modal $\sigma$-field on a
Kripke frame modulo a modal $\sigma$-ideal. -/
theorem MeasurableSigmaModalAlgebra.exists_modalBaireQuotient_equiv.{u}
    (α : Type u) [MeasurableSigmaModalAlgebra α] :
    ∃ (X : Type u) (R : X → X → Prop) (F : ModalSigmaField R) (I : ModalSigmaIdeal F)
      (e : α ≃o I.toIdeal.BooleanQuotient),
      (∀ a : α, e (ModalAlgebra.box a) = ModalAlgebra.box (e a)) ∧
      (∀ a : α, e (ModalAlgebra.diamond a) = ModalAlgebra.diamond (e a)) ∧
      (∀ b : ℕ → α, e (SigmaBooleanAlgebra.csup b) =
        SigmaBooleanAlgebra.csup (fun n ↦ e (b n))) ∧
      (∀ b : ℕ → α, e (SigmaBooleanAlgebra.cinf b) =
        SigmaBooleanAlgebra.cinf (fun n ↦ e (b n))) := by
  let X := StoneSpectrum α
  let R := StoneSpectrum.ultrafilterRel (α := α)
  let F := modalBaireField R
  let I := modalBaireNullIdeal R
  let instClp : ModalAlgebra (TopologicalSpace.Clopens X) :=
    Clopens.modalAlgebraOfRel R
  let e₁ : α ≃o TopologicalSpace.Clopens X := StoneSpectrum.clopensOrderIso α
  let e₂ := modalBaireQuotientModalEquiv R
  let e : α ≃o I.toIdeal.BooleanQuotient := e₁.trans e₂.symm.toRelIso
  have he₁_box : ∀ a : α, e₁ (ModalAlgebra.box a) =
      @ModalAlgebra.box (TopologicalSpace.Clopens X) instClp (e₁ a) := fun a ↦
    TopologicalSpace.Clopens.ext (StoneSpectrum.boxRel_ultrafilterRel_basicSet a).symm
  have he₂_symm_box : ∀ K : TopologicalSpace.Clopens X,
      e₂.symm (@ModalAlgebra.box (TopologicalSpace.Clopens X) instClp K) =
        ModalAlgebra.box (e₂.symm K) := fun K ↦
    e₂.symm.map_box' K
  have he_box : ∀ a : α, e (ModalAlgebra.box a) = ModalAlgebra.box (e a) := fun a ↦ by
    change e₂.symm (e₁ (ModalAlgebra.box a)) = ModalAlgebra.box (e₂.symm (e₁ a))
    rw [he₁_box, he₂_symm_box]
  refine ⟨X, R, F, I, e, he_box, fun a ↦ ?_, OrderIso.map_csup e, OrderIso.map_cinf e⟩
  rw [ModalAlgebra.diamond_def, ModalAlgebra.diamond_def, map_compl, he_box, map_compl]

end ModalLoomisSikorski

/-! ### Nontrivial positive and separation witnesses -/

section Witnesses

/-- Positive witness: `Set ℕ` equipped with the identity accessibility relation `R x y ↔ x = y`
is a nontrivial measurable $\sigma$-modal algebra. -/
theorem exists_nontrivial_measurableSigmaModalAlgebra :
    ∃ (α : Type) (_ : MeasurableSigmaModalAlgebra α), Nontrivial α := by
  let F : ModalSigmaField ((· = ·) : ℕ → ℕ → Prop) :=
    { carrier := Set.univ
      univ_mem' := trivial
      compl_mem' := fun _ _ ↦ trivial
      iUnion_mem' := fun _ _ ↦ trivial
      diamondRel_mem' := fun _ _ ↦ trivial }
  let instMeas : MeasurableSigmaModalAlgebra F :=
    { __ := F.instSigmaModalAlgebra
      cinf_diamond_eq_bot_of_antitone := fun b _ hbot ↦ by
        have hdiam_eq : ∀ n : ℕ, ModalAlgebra.diamond (b n) = b n := fun n ↦ by
          apply Subtype.ext
          ext x
          simp [ModalSigmaField.coe_diamond, KripkeFrame.mem_diamondRel_iff]
        simp_rw [hdiam_eq]
        exact hbot }
  refine ⟨F, instMeas, ⟨⟨⟨∅, trivial⟩, ⟨Set.univ, trivial⟩, fun h ↦ ?_⟩⟩⟩
  have h0 : (0 : ℕ) ∈ ((⟨Set.univ, trivial⟩ : F) : Set ℕ) := trivial
  rw [← h] at h0
  exact h0

/-- Separation witness: `Set ℕ` equipped with the universal accessibility relation `R _ _ := True`
is a nontrivial $\sigma$-modal algebra that fails `MeasurableSigmaModalAlgebra`. -/
theorem exists_nontrivial_sigmaModalAlgebra_not_measurable :
    ∃ (α : Type) (inst : SigmaModalAlgebra α),
      Nontrivial α ∧ ¬ ∃ m : MeasurableSigmaModalAlgebra α, m.toSigmaModalAlgebra = inst := by
  let F : ModalSigmaField (fun _ _ : ℕ ↦ True) :=
    { carrier := Set.univ
      univ_mem' := trivial
      compl_mem' := fun _ _ ↦ trivial
      iUnion_mem' := fun _ _ ↦ trivial
      diamondRel_mem' := fun _ _ ↦ trivial }
  refine ⟨F, F.instSigmaModalAlgebra, ⟨⟨⟨∅, trivial⟩, ⟨Set.univ, trivial⟩, fun h ↦ ?_⟩⟩, ?_⟩
  · have h0 : (0 : ℕ) ∈ ((⟨Set.univ, trivial⟩ : F) : Set ℕ) := trivial
    rw [← h] at h0
    exact h0
  · rintro ⟨m, hm⟩
    let b : ℕ → F := fun n ↦ ⟨{k : ℕ | n ≤ k}, trivial⟩
    have hclaim : ∀ (inst' : SigmaModalAlgebra F), inst' = F.instSigmaModalAlgebra →
        (∀ i j : ℕ, i ≤ j →
          @LE.le F (@SigmaModalAlgebra.toSigmaBooleanAlgebra F inst').toLE (b j) (b i)) ∧
        (@SigmaBooleanAlgebra.cinf F
          (@SigmaModalAlgebra.toSigmaBooleanAlgebra F inst') b = ⊥) ∧
        (@SigmaBooleanAlgebra.cinf F
          (@SigmaModalAlgebra.toSigmaBooleanAlgebra F inst')
          (fun n ↦ @ModalAlgebra.diamond F
            (@SigmaModalAlgebra.toModalAlgebra F inst') (b n)) ≠ ⊥) := by
      rintro _ rfl
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij k hk
        exact Nat.le_trans hij hk
      · apply Subtype.ext
        ext k
        simp only [ModalSigmaField.coe_cinf, ModalSigmaField.coe_bot, Set.mem_iInter,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le, b]
        exact ⟨k + 1, Nat.lt_succ_self k⟩
      · intro hbot
        have h0 : (0 : ℕ) ∈ ((@SigmaBooleanAlgebra.cinf F
            F.instSigmaModalAlgebra.toSigmaBooleanAlgebra
            (fun n ↦ @ModalAlgebra.diamond F F.instSigmaModalAlgebra.toModalAlgebra (b n)) :
            F) : Set ℕ) := by
          rw [ModalSigmaField.coe_cinf]
          refine Set.mem_iInter.mpr fun n ↦ ?_
          rw [ModalSigmaField.coe_diamond, KripkeFrame.mem_diamondRel_iff]
          exact ⟨n, Nat.le_refl n, trivial⟩
        rw [hbot, ModalSigmaField.coe_bot] at h0
        exact h0
    obtain ⟨hb_anti, hb_bot, hdiam_ne⟩ := hclaim m.toSigmaModalAlgebra hm
    exact hdiam_ne (m.cinf_diamond_eq_bot_of_antitone b hb_anti hb_bot)

end Witnesses

end PaperLib
