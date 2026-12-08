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
public import PaperLib.Order.BooleanAlgebra.Atomic
public import Mathlib.Data.List.TFAE
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Papers.arxiv_2608_09262.CoreTheory
public import Papers.arxiv_2608_09262.FiniteDimKS
import Mathlib.Tactic.TFAE

/-!
# Finite-Spectrum Observables, Uncertainty, Measurement Dynamics, and Dispersion-Free Models

This module formalizes §§11, 11.2, 13, 14, and 15.1 of `arXiv:2608.09262v1` (*Quantum uncertainty
in a macroscopic domain* by Othman Q. Malhas and Bacim Alali) using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. **Observables & PVM properties (§11)**: `Observable`, `Observable.ofFin`, `Observable.spec`,
   `Observable.rangeComponent`, `Observable.apply` (`apply_empty`, `apply_univ`, `apply_compl`,
   `apply_union`, `apply_inter`, `apply_iUnion`, `apply_singleton_eig`), `Observable.pushforward`,
   `AreCompatibleObs`, `compatible_of_areCompatibleObs`, `exists_observable_apply_eq`.
2. **Intrinsic & extrinsic formulæ (§11.2)**: `IntrinsicFormula`, `gHat`, `gHat_surjective`,
   induced axioms `(α1)–(α4)`, `IsSynonymous`, `gStar`, `exists_synonym`,
   `isSynonymous_iff_iff_mem_inducedTheory`.
3. **Pointer sets, uncertainty, & outcomes (§§13–14)**: `pointerSet`, `modelPointerSet`,
   `IsActualizable`, `uncertainty`, `IsSharp`, `obsPart`, `Outloc`, `outlocIntrinsic`,
   `eig_mem_pointerSet_iff`, `image_atom_outloc_eq_pointerSet`, `Outglob`, `measUpdate`,
   `sharp_measUpdate`, `outglob_measUpdate_eq_singleton`.
4. **Dispersion-free models (§15.1)**: `IsDispersionFree`, `IsDispersionFree.isSharp`,
   `IsDispersionFree.sharp_modelPointerSet`, `hasKSProperty_of_forall_sharp`, and
   `tfae_ksProperty_dispersionFree_twoValuedHom`.
-/

public section

namespace Papers.arxiv_2608_09262

open PropositionalLogic PartialBooleanAlgebra

universe u v w

/-! ### Local Boolean-Component Helpers -/

section LocalHelpers

variable {V : Type u} [PartialBooleanAlgebra V]

private abbrev boolSup {α ι : Type*} (inst : BooleanAlgebra α) (s : Finset ι) (f : ι → α) : α :=
  @Finset.sup α ι inst.toSemilatticeSup (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot s f
private lemma bool_inf_sup_distrib {α ι : Type*} (inst : BooleanAlgebra α) (x : α)
    (s : Finset ι) (f : ι → α) :
    @Min.min α inst.toMin x (boolSup inst s f) =
      boolSup inst s (fun i ↦ @Min.min α inst.toMin x (f i)) := by
  classical
  let _ := inst
  induction s using Finset.induction_on with
  | empty => simp [boolSup]
  | @insert i s _ ih => simp only [boolSup, Finset.sup_insert] at ih ⊢; rw [inf_sup_left, ih]
private lemma bool_sup_inf_sup_of_disjoint {α ι : Type*} (inst : BooleanAlgebra α) [DecidableEq ι]
    (s₁ s₂ : Finset ι) (f : ι → α)
    (hdisj : ∀ i j : ι, i ≠ j → @LE.le α inst.toLE (f i) (@Compl.compl α inst.toCompl (f j))) :
    @Min.min α inst.toMin (boolSup inst s₁ f) (boolSup inst s₂ f) =
      boolSup inst (s₁ ∩ s₂) f := by
  let _ := inst
  refine le_antisymm ?_
    (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
  rw [inf_comm, bool_inf_sup_distrib inst]
  refine Finset.sup_le fun a ha ↦ ?_
  rw [inf_comm, bool_inf_sup_distrib inst]
  refine Finset.sup_le fun b hb ↦ ?_
  by_cases hab : a = b
  · subst hab; exact inf_le_left.trans (Finset.le_sup (Finset.mem_inter.mpr ⟨ha, hb⟩))
  · rw [(le_compl_iff_disjoint_right.mp (hdisj a b hab)).eq_bot]; exact bot_le
private lemma bool_eq_compl_of_inf_sup {α : Type*} (inst : BooleanAlgebra α) {x y : α}
    (hinf : @Min.min α inst.toMin x y = @Bot.bot α inst.toBot)
    (hsup : @Max.max α inst.toMax x y = @Top.top α inst.toTop) :
    y = @Compl.compl α inst.toCompl x := by
  let _ := inst
  exact ((isCompl_compl (x := x)).right_unique
    ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩).symm
private lemma bool_le_compl_of_inf_eq_bot {α : Type*} (inst : BooleanAlgebra α) {x y : α}
    (hinf : @Min.min α inst.toMin x y = @Bot.bot α inst.toBot) :
    @LE.le α inst.toLE x (@Compl.compl α inst.toCompl y) := by
  let _ := inst; exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hinf)
private lemma bool_isAtom_le_finset_sup_iff {α ι : Type*} (inst : BooleanAlgebra α)
    {s : Finset ι} {f : ι → α} {a : α}
    (ha : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot a) :
    @LE.le α inst.toLE a (boolSup inst s f) ↔ ∃ i ∈ s, @LE.le α inst.toLE a (f i) := by
  let _ := inst; exact BooleanAlgebra.isAtom_le_finset_sup_iff ha
private lemma bool_isAtom_le_or_le_compl {α : Type*} (inst : BooleanAlgebra α) {a : α}
    (ha : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot a) (x : α) :
    @LE.le α inst.toLE a x ∨ @LE.le α inst.toLE a (@Compl.compl α inst.toCompl x) := by
  let _ := inst; exact (BooleanAlgebra.isAtom_iff_le_or_le_compl.mp ha).2 x
private lemma bool_isAtom_le_sup_iff {α : Type*} (inst : BooleanAlgebra α) {a x y : α}
    (ha : @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot a) :
    @LE.le α inst.toLE a (@Max.max α inst.toMax x y) ↔
      @LE.le α inst.toLE a x ∨ @LE.le α inst.toLE a y := by
  let _ := inst; exact BooleanAlgebra.isAtom_le_sup_iff ha
private lemma bool_eq_sup_filter_atoms {α ι : Type*} [Fintype ι] (inst : BooleanAlgebra α)
    {g : ι → α} (hg : ∀ i, @IsAtom α inst.toPartialOrder.toPreorder
      (@BooleanAlgebra.toBoundedOrder α inst).toOrderBot (g i))
    (htop : boolSup inst Finset.univ g = @Top.top α inst.toTop) (x : α) :
    x = boolSup inst
      (@Finset.filter ι (fun i ↦ @LE.le α inst.toLE (g i) x) (Classical.decPred _) Finset.univ)
      g := by
  let _ := inst; let _ : DecidablePred (fun i : ι ↦ g i ≤ x) := Classical.decPred _
  have h1 : x = Finset.univ.sup (fun i : ι ↦ x ⊓ g i) := by
    have hinf := bool_inf_sup_distrib inst x Finset.univ g
    rw [htop] at hinf; exact (inf_top_eq x).symm.trans hinf
  conv_lhs => rw [h1]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i hi ↦ ?_)
  · rcases (BooleanAlgebra.isAtom_iff_le_or_disjoint.mp (hg i)).2 x with hle | hd
    · exact inf_le_right.trans (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩))
    · rw [hd.symm.eq_bot]; exact bot_le
  · exact (le_inf (Finset.mem_filter.mp hi).2 le_rfl).trans
      (Finset.le_sup (f := fun j : ι ↦ x ⊓ g j) (Finset.mem_univ i))
private lemma isComponentAtom_of_isAtom {B : Set V} (hB : B ∈ components) {a : V}
    (haB : a ∈ B) (ha : IsAtom a) : IsComponentAtom V B hB ⟨a, haB⟩ := by
  let _ := boolAlg B hB
  refine ⟨fun h ↦ ha.ne_bot (by rw [← coe_bot hB]; exact congrArg Subtype.val h), fun b hba ↦
    Subtype.ext (by rw [coe_bot hB]; exact ha.2 b.1 ((coe_lt_coe hB).mp hba))⟩
private lemma coe_finset_sup_of_subset {ι : Type*} {B₁ B₂ : Set V}
    (h₁ : B₁ ∈ components) (h₂ : B₂ ∈ components) (hsub : B₁ ⊆ B₂) (s : Finset ι) (f : ι → B₁) :
    ((boolSup (boolAlg B₁ h₁) s f : B₁) : V) =
      ((boolSup (boolAlg B₂ h₂) s (fun i ↦ ⟨(f i).1, hsub (f i).2⟩) : B₂) : V) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (coe_bot h₁).trans (coe_bot h₂).symm
  | @insert i s _ ih =>
    have h1 : (boolSup (boolAlg B₁ h₁) (insert i s) f : B₁) =
        (let _ := boolAlg B₁ h₁; f i ⊔ boolSup (boolAlg B₁ h₁) s f) := by
      let _ := boolAlg B₁ h₁; exact Finset.sup_insert
    have h2 : (boolSup (boolAlg B₂ h₂) (insert i s) (fun j ↦ ⟨(f j).1, hsub (f j).2⟩) : B₂) =
        (let _ := boolAlg B₂ h₂; ⟨(f i).1, hsub (f i).2⟩ ⊔
          boolSup (boolAlg B₂ h₂) s (fun j ↦ ⟨(f j).1, hsub (f j).2⟩)) := by
      let _ := boolAlg B₂ h₂; exact Finset.sup_insert
    have hsub_eq : (⟨(boolSup (boolAlg B₁ h₁) s f : B₁).1, hsub (boolSup (boolAlg B₁ h₁) s f).2⟩ :
        B₂) = boolSup (boolAlg B₂ h₂) s (fun j ↦ ⟨(f j).1, hsub (f j).2⟩) := Subtype.ext ih
    rw [h1, h2, coe_sup_of_subset h₁ h₂ hsub (f i) (boolSup (boolAlg B₁ h₁) s f), hsub_eq]
private lemma coe_finset_sup_eq_of_mem {ι : Type*} {B₁ B₂ : Set V}
    (h₁ : B₁ ∈ components) (h₂ : B₂ ∈ components) (s : Finset ι) (f : ι → V)
    (hf₁ : ∀ i ∈ s, f i ∈ B₁) (hf₂ : ∀ i ∈ s, f i ∈ B₂) :
    ((boolSup (boolAlg B₁ h₁) s.attach (fun i ↦ ⟨f i.1, hf₁ i.1 i.2⟩) : B₁) : V) =
      ((boolSup (boolAlg B₂ h₂) s.attach (fun i ↦ ⟨f i.1, hf₂ i.1 i.2⟩) : B₂) : V) := by
  have h12 : B₁ ∩ B₂ ∈ components := inter_mem h₁ h₂
  exact (coe_finset_sup_of_subset h12 h₁ Set.inter_subset_left s.attach
    (fun i ↦ ⟨f i.1, hf₁ i.1 i.2, hf₂ i.1 i.2⟩)).symm.trans
    (coe_finset_sup_of_subset h12 h₂ Set.inter_subset_right s.attach
      (fun i ↦ ⟨f i.1, hf₁ i.1 i.2, hf₂ i.1 i.2⟩))
private lemma exists_preFrame_of_frame {U : Type w} {g : U → V} (hg : Function.Surjective g)
    {E : Set V} (hE : IsFrame V E) : ∃ F : Set U, IsPreFrame V g F ∧ g '' F = E := by
  let pick : E → U := fun e ↦ Classical.choose (hg e.1)
  have hpick : ∀ e : E, g (pick e) = e.1 := fun e ↦ Classical.choose_spec (hg e.1)
  have himg : g '' Set.range pick = E := by
    ext b; refine ⟨?_, fun hb ↦ ⟨pick ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩, hpick ⟨b, hb⟩⟩⟩
    rintro ⟨_, ⟨e, rfl⟩, rfl⟩; rw [hpick e]; exact e.2
  refine ⟨Set.range pick, isPreFrame_iff.mpr ⟨?_, ?_, himg.symm ▸ hE⟩, himg⟩
  · rintro _ ⟨e, rfl⟩; rw [isPrimitive_iff, hpick e]; exact hE.isAtom e.2
  · rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hge; rw [hpick e₁, hpick e₂] at hge; rw [Subtype.ext hge]

end LocalHelpers

/-! ### 1. Finite-Spectrum Observables & PVM Properties (§11) -/

section Observables

/-- A **finite-spectrum observable** (`def:obs`, §11) on `V`, given by a finite frame of pairwise
orthogonal atoms and an injective assignment of distinct real eigenvalues. -/
structure Observable (V : Type u) [PartialBooleanAlgebra V] where
  /-- Underlying finite frame `ℱ = {a₁, ..., aₙ}` of pairwise orthogonal atoms. -/
  frame : Finset V
  /-- Proof that `frame` is a frame in `V`. -/
  isFrame : IsFrame V (frame : Set V)
  /-- Real eigenvalue assigned to each atom of `frame`. -/
  eig : frame → ℝ
  /-- Distinct atoms in `frame` carry distinct eigenvalues. -/
  eig_inj : Function.Injective eig

variable {V : Type u} [PartialBooleanAlgebra V]

/-- Construct an `Observable V` from an indexed frame `a : Fin n → V` and distinct real
eigenvalues `lam : Fin n → ℝ`. -/
noncomputable def Observable.ofFin {n : ℕ} (a : Fin n → V) (hframe : IsFrame V (Set.range a))
    (lam : Fin n → ℝ) (hlam_inj : Function.Injective lam) : Observable V := by
  classical
  let s : Finset V := Finset.univ.image a
  have hs : (s : Set V) = Set.range a := by simp [s]
  have hmem : ∀ x : s, ∃ i : Fin n, a i = x.1 := fun x ↦ by
    have hx : x.1 ∈ (s : Set V) := Finset.mem_coe.mpr x.2
    rw [hs] at hx; exact hx
  refine ⟨s, hs ▸ hframe, fun x ↦ lam (Classical.choose (hmem x)), fun x y hxy ↦ ?_⟩
  have hi : Classical.choose (hmem x) = Classical.choose (hmem y) := hlam_inj hxy
  exact Subtype.ext ((Classical.choose_spec (hmem x)).symm.trans
    (by rw [hi]; exact Classical.choose_spec (hmem y)))

/-- The frame of `Observable.ofFin` as a set is `Set.range a`. -/
theorem Observable.ofFin_frame {n : ℕ} (a : Fin n → V) (hframe : IsFrame V (Set.range a))
    (lam : Fin n → ℝ) (hlam_inj : Function.Injective lam) :
    ((Observable.ofFin a hframe lam hlam_inj).frame : Set V) = Set.range a := by
  classical simp [Observable.ofFin]

/-- `eig` on an atom `a i` of `Observable.ofFin` recovers `lam i` when `a` is injective. -/
theorem Observable.ofFin_eig {n : ℕ} (a : Fin n → V) (ha_inj : Function.Injective a)
    (hframe : IsFrame V (Set.range a)) (lam : Fin n → ℝ) (hlam_inj : Function.Injective lam)
    (i : Fin n) (hi : a i ∈ (Observable.ofFin a hframe lam hlam_inj).frame) :
    (Observable.ofFin a hframe lam hlam_inj).eig ⟨a i, hi⟩ = lam i := by
  classical
  dsimp only [Observable.ofFin]
  exact congrArg lam (ha_inj (Classical.choose_spec (show ∃ j : Fin n, a j = a i from ⟨i, rfl⟩)))

/-- The finite spectrum `spec(P) = {λ₁, ..., λₙ} ⊆ ℝ` (`eq:finite-observable`). -/
noncomputable def Observable.spec (P : Observable V) : Finset ℝ := Finset.univ.image P.eig
/-- Definitional expansion of `Observable.spec`. -/
theorem Observable.spec_def (P : Observable V) : P.spec = Finset.univ.image P.eig := by rfl
/-- Membership characterization of `Observable.spec`. -/
@[simp, grind =]
theorem Observable.mem_spec_iff {P : Observable V} {r : ℝ} :
    r ∈ P.spec ↔ ∃ a : P.frame, P.eig a = r := by simp [Observable.spec_def]
/-- Every eigenvalue `P.eig a` belongs to `P.spec`. -/
theorem Observable.eig_mem_spec (P : Observable V) (a : P.frame) : P.eig a ∈ P.spec :=
  Observable.mem_spec_iff.mpr ⟨a, rfl⟩

/-- The unique atom `a_r ∈ P.frame` corresponding to an eigenvalue `r ∈ P.spec`. -/
noncomputable def Observable.atom_of_eig (P : Observable V) {r : ℝ} (hr : r ∈ P.spec) :
    P.frame := Classical.choose (Observable.mem_spec_iff.mp hr)
/-- `P.eig (P.atom_of_eig hr) = r`. -/
@[simp, grind =]
theorem Observable.eig_atom (P : Observable V) {r : ℝ} (hr : r ∈ P.spec) :
    P.eig (P.atom_of_eig hr) = r := Classical.choose_spec (Observable.mem_spec_iff.mp hr)
/-- `P.atom_of_eig` is left-inverse to `P.eig`. -/
@[simp, grind =]
theorem Observable.atom_of_eig_eig (P : Observable V) (a : P.frame) :
    P.atom_of_eig (P.eig_mem_spec a) = a := P.eig_inj (P.eig_atom (P.eig_mem_spec a))

/-- `Observable.ofFin` has spectrum `Finset.univ.image lam` when `a` is injective. -/
theorem Observable.ofFin_spec {n : ℕ} (a : Fin n → V) (ha_inj : Function.Injective a)
    (hframe : IsFrame V (Set.range a)) (lam : Fin n → ℝ) (hlam_inj : Function.Injective lam) :
    (Observable.ofFin a hframe lam hlam_inj).spec = Finset.univ.image lam := by
  classical
  ext r; simp only [Observable.mem_spec_iff, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨x, hx⟩, hrx⟩ ↦ ?_, fun ⟨i, hri⟩ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ : x ∈ Set.range a := by
      simpa [Observable.ofFin_frame] using Finset.mem_coe.mpr hx
    exact ⟨i, (Observable.ofFin_eig a ha_inj hframe lam hlam_inj i hx).symm.trans hrx⟩
  · have hi : a i ∈ (Observable.ofFin a hframe lam hlam_inj).frame :=
      Finset.mem_coe.mp (by rw [Observable.ofFin_frame]; exact ⟨i, rfl⟩)
    exact ⟨⟨a i, hi⟩, (Observable.ofFin_eig a ha_inj hframe lam hlam_inj i hi).trans hri⟩

private lemma Observable.exists_component (P : Observable V) :
    ∃ B ∈ components, (P.frame : Set V) ⊆ B := by
  refine exists_component_of_pairwise_compatible (s := P.frame) fun x hx y hy ↦ ?_
  by_cases hxy : x = y
  · subst hxy; exact compatible_iff.mp (Compatible.refl x)
  · exact compatible_iff.mp
      (P.isFrame.orthogonal (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy).compatible

/-- The **range component** `ℬ_P` of an observable `P`. -/
noncomputable def Observable.rangeComponent (P : Observable V) : Set V :=
  Classical.choose P.exists_component
/-- `P.rangeComponent` belongs to `components`. -/
theorem Observable.rangeComponent_mem (P : Observable V) : P.rangeComponent ∈ components :=
  (Classical.choose_spec P.exists_component).1
/-- Every atom of `P.frame` lies in `P.rangeComponent`. -/
theorem Observable.frame_subset_rangeComponent (P : Observable V) :
    (P.frame : Set V) ⊆ P.rangeComponent := (Classical.choose_spec P.exists_component).2
/-- Coercion of `a : P.frame` lies in `P.rangeComponent`. -/
theorem Observable.atom_mem_rangeComponent (P : Observable V) (a : P.frame) :
    (a : V) ∈ P.rangeComponent := P.frame_subset_rangeComponent (Finset.mem_coe.mpr a.2)
/-- Every atom of `P.frame` is a Boolean atom inside `P.rangeComponent`. -/
theorem Observable.isComponentAtom_frame (P : Observable V) (a : P.frame) :
    IsComponentAtom V P.rangeComponent P.rangeComponent_mem ⟨a.1, P.atom_mem_rangeComponent a⟩ :=
  isComponentAtom_of_isAtom P.rangeComponent_mem (P.atom_mem_rangeComponent a)
    (P.isFrame.isAtom (Finset.mem_coe.mpr a.2))

private lemma Observable.sup_frame_eq_top_in_component (hA : IsAtomicPBA V) (P : Observable V)
    {B : Set V} (hB : B ∈ components) (hsub : (P.frame : Set V) ⊆ B) :
    boolSup (boolAlg B hB) Finset.univ
      (fun a : P.frame ↦ (⟨a.1, hsub (Finset.mem_coe.mpr a.2)⟩ : B)) =
      @Top.top B (boolAlg B hB).toTop := by
  let inst := boolAlg B hB
  let g : P.frame → B := fun a ↦ ⟨a.1, hsub (Finset.mem_coe.mpr a.2)⟩
  let t : B := boolSup inst Finset.univ g
  by_contra hne
  have htc : (t : V)ᶜ ≠ ⊥ := fun hbot ↦
    hne (Subtype.ext ((compl_eq_bot.mp hbot).trans (coe_top hB).symm))
  obtain ⟨c, hcAt, hct⟩ := (isAtomicPBA_iff V).mp hA (t : V)ᶜ htc
  have hcorth : ∀ b ∈ (P.frame : Set V), Orthogonal c b := fun b hb ↦ by
    let b' : P.frame := ⟨b, Finset.mem_coe.mp hb⟩
    have hbt : @LE.le B inst.toLE (g b') t := by
      let _ := inst; exact Finset.le_sup (Finset.mem_univ b')
    exact orthogonal_iff.mpr (hct.trans (compl_anti ((coe_le_coe hB).mp hbt)))
  have hcnot : c ∉ (P.frame : Set V) := fun hcF ↦
    hcAt.ne_bot (orthogonal_self_iff.mp (hcorth c hcF))
  exact (isFrame_iff_not_exists_atom.mp P.isFrame).2.2 ⟨c, hcAt, hcnot, hcorth⟩

private lemma Observable.eq_sup_atoms_below_in_component (hA : IsAtomicPBA V) (P : Observable V)
    {B : Set V} (hB : B ∈ components) (hsub : (P.frame : Set V) ⊆ B) {x : V} (hx : x ∈ B) :
    (⟨x, hx⟩ : B) = boolSup (boolAlg B hB)
      (@Finset.filter P.frame (fun a ↦ a.1 ≤ x) (Classical.decPred _) Finset.univ)
      (fun a : P.frame ↦ (⟨a.1, hsub (Finset.mem_coe.mpr a.2)⟩ : B)) := by
  let inst := boolAlg B hB
  let g : P.frame → B := fun a ↦ ⟨a.1, hsub (Finset.mem_coe.mpr a.2)⟩
  have hfilt :
      @Finset.filter P.frame (fun a ↦ @LE.le B inst.toLE (g a) ⟨x, hx⟩)
        (Classical.decPred _) Finset.univ =
      @Finset.filter P.frame (fun a ↦ a.1 ≤ x) (Classical.decPred _) Finset.univ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, coe_le_coe hB]
  rw [← hfilt]
  exact bool_eq_sup_filter_atoms inst
    (fun a ↦ isComponentAtom_of_isAtom hB (hsub (Finset.mem_coe.mpr a.2))
      (P.isFrame.isAtom (Finset.mem_coe.mpr a.2)))
    (P.sup_frame_eq_top_in_component hA hB hsub) ⟨x, hx⟩

private noncomputable abbrev Observable.eigFilter (P : Observable V) (E : Set ℝ) :
    Finset P.frame :=
  @Finset.filter P.frame (fun a ↦ P.eig a ∈ E) (Classical.decPred _) Finset.univ

private noncomputable def Observable.applyLocal (P : Observable V) (E : Set ℝ) :
    P.rangeComponent :=
  boolSup (boolAlg P.rangeComponent P.rangeComponent_mem) (P.eigFilter E)
    (fun a : P.frame ↦ ⟨a.1, P.atom_mem_rangeComponent a⟩)

/-- Evaluate an observable `P` on `E ⊆ ℝ` (`eq:finite-observable`):
`P(E) = ⊔_{a ∈ frame, P.eig a ∈ E} a` inside `P.rangeComponent`. -/
noncomputable def Observable.apply (P : Observable V) (E : Set ℝ) : V := (P.applyLocal E : V)
/-- Every value `P.apply E` belongs to `P.rangeComponent`. -/
theorem Observable.apply_mem_rangeComponent (P : Observable V) (E : Set ℝ) :
    P.apply E ∈ P.rangeComponent := (P.applyLocal E).2
/-- Any two values `P.apply E` and `P.apply F` of the same observable are compatible. -/
theorem Observable.apply_compatible (P : Observable V) (E F : Set ℝ) :
    Compatible (P.apply E) (P.apply F) :=
  compatible_iff.mpr ⟨P.rangeComponent, P.rangeComponent_mem,
    P.apply_mem_rangeComponent E, P.apply_mem_rangeComponent F⟩

private lemma Observable.applyLocal_eq_of_filter_eq (P : Observable V) {E : Set ℝ}
    {s : Finset P.frame} (h : ∀ a : P.frame, P.eig a ∈ E ↔ a ∈ s) :
    P.applyLocal E =
      boolSup (boolAlg P.rangeComponent P.rangeComponent_mem) s
        (fun a : P.frame ↦ ⟨a.1, P.atom_mem_rangeComponent a⟩) := by
  unfold Observable.applyLocal
  have hfilt : P.eigFilter E = s := by ext a; simp [Observable.eigFilter, h a]
  rw [hfilt]

/-- `P.apply E` depends only on `E ∩ P.spec`. -/
theorem Observable.apply_eq_of_inter_spec_eq (P : Observable V) {E F : Set ℝ}
    (h : E ∩ (P.spec : Set ℝ) = F ∩ (P.spec : Set ℝ)) : P.apply E = P.apply F := by
  classical
  refine congrArg Subtype.val (P.applyLocal_eq_of_filter_eq (s := P.eigFilter F) fun a ↦ ?_)
  simp only [Observable.eigFilter, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsp : P.eig a ∈ (P.spec : Set ℝ) := Finset.mem_coe.mpr (P.eig_mem_spec a)
  exact ⟨fun hE ↦ (h ▸ Set.mem_inter hE hsp).1, fun hF ↦ (h.symm ▸ Set.mem_inter hF hsp).1⟩

/-- An atom `a : P.frame` lies below `P.apply E` iff `P.eig a ∈ E`. -/
theorem Observable.atom_le_apply_iff (P : Observable V) (a : P.frame) (E : Set ℝ) :
    (a : V) ≤ P.apply E ↔ P.eig a ∈ E := by
  classical
  let inst := boolAlg P.rangeComponent P.rangeComponent_mem
  change (a : V) ≤ (P.applyLocal E : V) ↔ P.eig a ∈ E
  rw [← coe_le_coe P.rangeComponent_mem (x := ⟨a.1, P.atom_mem_rangeComponent a⟩)]
  unfold Observable.applyLocal
  rw [bool_isAtom_le_finset_sup_iff inst (P.isComponentAtom_frame a)]
  refine ⟨fun ⟨b, hb, hab⟩ ↦ ?_, fun hmem ↦
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hmem⟩,
      @le_rfl P.rangeComponent inst.toPreorder _⟩⟩
  have hab' : a = b := Subtype.ext (((P.isFrame.isAtom (Finset.mem_coe.mpr b.2)).le_iff_eq
    (P.isFrame.isAtom (Finset.mem_coe.mpr a.2)).ne_bot).mp
    ((coe_le_coe P.rangeComponent_mem).mp hab))
  subst hab'; exact (Finset.mem_filter.mp hb).2

/-- An atom `a : P.frame` is non-orthogonal to `P.apply E` iff `P.eig a ∈ E`. -/
theorem Observable.not_orthogonal_apply_iff (P : Observable V) (a : P.frame) (E : Set ℝ) :
    ¬ Orthogonal (a : V) (P.apply E) ↔ P.eig a ∈ E := by
  let inst := boolAlg P.rangeComponent P.rangeComponent_mem
  rw [← P.atom_le_apply_iff a E]
  refine ⟨fun hnorth ↦ ?_, fun hle horth ↦
    (P.isFrame.isAtom (Finset.mem_coe.mpr a.2)).ne_bot
      (orthogonal_self_iff.mp (horth.of_le_right hle))⟩
  rcases bool_isAtom_le_or_le_compl inst (P.isComponentAtom_frame a) (P.applyLocal E) with
    hle | hlec
  · exact (coe_le_coe P.rangeComponent_mem).mp hle
  · exfalso; apply hnorth; rw [orthogonal_iff]
    have hV := (coe_le_coe P.rangeComponent_mem).mp hlec
    rwa [coe_compl P.rangeComponent_mem] at hV

/-- `P(∅) = ⊥`. -/
@[simp, grind =]
theorem Observable.apply_empty (P : Observable V) : P.apply ∅ = ⊥ :=
  (congrArg Subtype.val (P.applyLocal_eq_of_filter_eq (E := ∅) (s := ∅) (fun _ ↦ by simp))).trans
    (coe_bot P.rangeComponent_mem)
/-- `P({P.eig a}) = a`. -/
@[simp, grind =]
theorem Observable.apply_singleton_eig (P : Observable V) (a : P.frame) :
    P.apply {P.eig a} = (a : V) := by
  have h := P.applyLocal_eq_of_filter_eq (E := {P.eig a}) (s := {a})
    (fun b ↦ by simp [P.eig_inj.eq_iff])
  have hs : boolSup (boolAlg P.rangeComponent P.rangeComponent_mem) {a}
      (fun b : P.frame ↦ (⟨b.1, P.atom_mem_rangeComponent b⟩ : P.rangeComponent)) =
      ⟨a.1, P.atom_mem_rangeComponent a⟩ := by
    let _ := boolAlg P.rangeComponent P.rangeComponent_mem; exact Finset.sup_singleton
  exact congrArg Subtype.val (h.trans hs)
/-- `P({r}) = P.atom_of_eig hr` for `r ∈ P.spec`. -/
theorem Observable.apply_singleton_of_mem_spec (P : Observable V) {r : ℝ} (hr : r ∈ P.spec) :
    P.apply {r} = (P.atom_of_eig hr : V) := by
  conv_lhs => rw [← P.eig_atom hr]; exact P.apply_singleton_eig (P.atom_of_eig hr)

/-- `P(E ∪ F)` is the compatible join of `P(E)` and `P(F)`. -/
theorem Observable.apply_union (P : Observable V) (E F : Set ℝ) :
    (P.apply_compatible E F).sup = P.apply (E ∪ F) := by
  classical
  let inst := boolAlg P.rangeComponent P.rangeComponent_mem
  rw [(P.apply_compatible E F).sup_eq_component_sup P.rangeComponent_mem
    (P.apply_mem_rangeComponent E) (P.apply_mem_rangeComponent F)]
  have hEF := P.applyLocal_eq_of_filter_eq (E := E ∪ F)
    (s := P.eigFilter E ∪ P.eigFilter F) (fun a ↦ by simp [Observable.eigFilter])
  have hu : boolSup inst (P.eigFilter E ∪ P.eigFilter F)
      (fun a : P.frame ↦ (⟨a.1, P.atom_mem_rangeComponent a⟩ : P.rangeComponent)) =
      @Max.max P.rangeComponent inst.toMax (P.applyLocal E) (P.applyLocal F) := by
    let _ := inst; exact Finset.sup_union
  exact congrArg Subtype.val (hEF.trans hu).symm

/-- `P(E ∩ F)` is the compatible meet of `P(E)` and `P(F)`. -/
theorem Observable.apply_inter (P : Observable V) (E F : Set ℝ) :
    (P.apply_compatible E F).inf = P.apply (E ∩ F) := by
  classical
  let inst := boolAlg P.rangeComponent P.rangeComponent_mem
  rw [(P.apply_compatible E F).inf_eq_component_inf P.rangeComponent_mem
    (P.apply_mem_rangeComponent E) (P.apply_mem_rangeComponent F)]
  have hEF := P.applyLocal_eq_of_filter_eq (E := E ∩ F)
    (s := P.eigFilter E ∩ P.eigFilter F) (fun a ↦ by simp [Observable.eigFilter])
  have hdisj : ∀ a b : P.frame, a ≠ b →
      @LE.le P.rangeComponent inst.toLE ⟨a.1, P.atom_mem_rangeComponent a⟩
        (@Compl.compl P.rangeComponent inst.toCompl ⟨b.1, P.atom_mem_rangeComponent b⟩) := by
    intro a b hab
    rw [coe_le_coe P.rangeComponent_mem, coe_compl P.rangeComponent_mem]
    exact le_compl_of_orthogonal (P.isFrame.orthogonal (Finset.mem_coe.mpr a.2)
      (Finset.mem_coe.mpr b.2) (fun h ↦ hab (Subtype.ext h)))
  exact congrArg Subtype.val ((bool_sup_inf_sup_of_disjoint inst (P.eigFilter E) (P.eigFilter F)
    (fun a : P.frame ↦ (⟨a.1, P.atom_mem_rangeComponent a⟩ : P.rangeComponent)) hdisj).trans
    hEF.symm)

/-- Monotonicity of `P.apply`: `E ⊆ F → P(E) ≤ P(F)`. -/
theorem Observable.apply_mono (P : Observable V) {E F : Set ℝ} (h : E ⊆ F) :
    P.apply E ≤ P.apply F := by
  classical
  change (P.applyLocal E : V) ≤ (P.applyLocal F : V)
  rw [← coe_le_coe P.rangeComponent_mem]
  let _ := boolAlg P.rangeComponent P.rangeComponent_mem
  exact Finset.sup_mono fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, h (Finset.mem_filter.mp ha).2⟩

/-- Disjoint sets map to orthogonal vertices under `P.apply`. -/
theorem Observable.apply_orthogonal_of_disjoint (P : Observable V) {E F : Set ℝ}
    (h : Disjoint E F) : Orthogonal (P.apply E) (P.apply F) := by
  let inst := boolAlg P.rangeComponent P.rangeComponent_mem
  have hinf : @Min.min P.rangeComponent inst.toMin (P.applyLocal E) (P.applyLocal F) =
      @Bot.bot P.rangeComponent inst.toBot := Subtype.ext <| by
    change ((@Min.min P.rangeComponent inst.toMin ⟨P.apply E, P.apply_mem_rangeComponent E⟩
      ⟨P.apply F, P.apply_mem_rangeComponent F⟩ : P.rangeComponent) : V) = _
    rw [coe_bot P.rangeComponent_mem, ← (P.apply_compatible E F).inf_eq_component_inf
      P.rangeComponent_mem (P.apply_mem_rangeComponent E) (P.apply_mem_rangeComponent F),
      P.apply_inter, Set.disjoint_iff_inter_eq_empty.mp h, P.apply_empty]
  have hle := (coe_le_coe P.rangeComponent_mem).mp (bool_le_compl_of_inf_eq_bot inst hinf)
  rw [coe_compl P.rangeComponent_mem] at hle; exact orthogonal_iff.mpr hle

/-- In an atomic PBA, `P(ℝ) = ⊤`. -/
theorem Observable.apply_univ (hA : IsAtomicPBA V) (P : Observable V) : P.apply Set.univ = ⊤ := by
  have h := P.applyLocal_eq_of_filter_eq (E := Set.univ) (s := Finset.univ) (fun _ ↦ by simp)
  rw [P.sup_frame_eq_top_in_component hA P.rangeComponent_mem P.frame_subset_rangeComponent] at h
  exact (congrArg Subtype.val h).trans (coe_top P.rangeComponent_mem)
/-- In an atomic PBA, `P(spec(P)) = ⊤`. -/
theorem Observable.apply_spec (hA : IsAtomicPBA V) (P : Observable V) :
    P.apply (P.spec : Set ℝ) = ⊤ := by
  rw [P.apply_eq_of_inter_spec_eq (F := Set.univ) (by simp), P.apply_univ hA]

/-- In an atomic PBA, `P(Eᶜ) = (P E)ᶜ`. -/
theorem Observable.apply_compl (hA : IsAtomicPBA V) (P : Observable V) (E : Set ℝ) :
    P.apply Eᶜ = (P.apply E)ᶜ := by
  let inst := boolAlg P.rangeComponent P.rangeComponent_mem
  have hcomp := P.apply_compatible E Eᶜ
  have hsup : @Max.max P.rangeComponent inst.toMax (P.applyLocal E) (P.applyLocal Eᶜ) =
      @Top.top P.rangeComponent inst.toTop := Subtype.ext <| by
    change ((@Max.max P.rangeComponent inst.toMax ⟨P.apply E, P.apply_mem_rangeComponent E⟩
      ⟨P.apply Eᶜ, P.apply_mem_rangeComponent Eᶜ⟩ : P.rangeComponent) : V) = _
    rw [coe_top P.rangeComponent_mem, ← hcomp.sup_eq_component_sup P.rangeComponent_mem
      (P.apply_mem_rangeComponent E) (P.apply_mem_rangeComponent Eᶜ),
      P.apply_union, Set.union_compl_self, P.apply_univ hA]
  have hinf : @Min.min P.rangeComponent inst.toMin (P.applyLocal E) (P.applyLocal Eᶜ) =
      @Bot.bot P.rangeComponent inst.toBot := Subtype.ext <| by
    change ((@Min.min P.rangeComponent inst.toMin ⟨P.apply E, P.apply_mem_rangeComponent E⟩
      ⟨P.apply Eᶜ, P.apply_mem_rangeComponent Eᶜ⟩ : P.rangeComponent) : V) = _
    rw [coe_bot P.rangeComponent_mem, ← hcomp.inf_eq_component_inf P.rangeComponent_mem
      (P.apply_mem_rangeComponent E) (P.apply_mem_rangeComponent Eᶜ),
      P.apply_inter, Set.inter_compl_self, P.apply_empty]
  exact (congrArg Subtype.val (bool_eq_compl_of_inf_sup inst hinf hsup)).trans
    (coe_compl P.rangeComponent_mem (P.applyLocal E))

/-- Countable/arbitrary union property (`eq:finite-observable`): `P(⋃ i, E i)` is the least upper
bound in `V` of `{P(E i)}`. -/
theorem Observable.apply_iUnion (P : Observable V) {ι : Type*} (E : ι → Set ℝ) :
    IsLUB (Set.range fun i ↦ P.apply (E i)) (P.apply (⋃ i, E i)) := by
  classical
  refine ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ P.apply_mono (Set.subset_iUnion E i), fun u hu ↦ ?_⟩
  let s : Finset P.frame := P.eigFilter (⋃ i, E i)
  have hle_u : ∀ a ∈ s, (a : V) ≤ u := fun a ha ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (Finset.mem_filter.mp ha).2
    exact ((P.atom_le_apply_iff a (E i)).mpr hi).trans (hu ⟨i, rfl⟩)
  let t : Finset V := insert u (s.image Subtype.val)
  have ht_comp : ∀ x ∈ t, ∀ y ∈ t, ∃ B ∈ components, x ∈ B ∧ y ∈ B := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact compatible_iff.mp (Compatible.refl _)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy'
      exact compatible_iff.mp (Compatible.of_le (hle_u a ha)).symm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
      exact compatible_iff.mp (Compatible.of_le (hle_u a ha))
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'
      exact ⟨P.rangeComponent, P.rangeComponent_mem,
        P.atom_mem_rangeComponent a, P.atom_mem_rangeComponent b⟩
  obtain ⟨B, hB, htB⟩ := exists_component_of_pairwise_compatible ht_comp
  have huB : u ∈ B := htB (Finset.mem_coe.mpr (Finset.mem_insert_self u _))
  have hsB : ∀ a ∈ s, (a : V) ∈ B := fun a ha ↦
    htB (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)))
  have h1 : P.apply (⋃ i, E i) =
      ((boolSup (boolAlg P.rangeComponent P.rangeComponent_mem) s.attach
        (fun a ↦ ⟨a.1.1, P.atom_mem_rangeComponent a.1⟩) : P.rangeComponent) : V) := by
    unfold Observable.apply Observable.applyLocal
    congr 1; let _ := boolAlg P.rangeComponent P.rangeComponent_mem
    exact (Finset.sup_attach s fun a : P.frame ↦
      (⟨a.1, P.atom_mem_rangeComponent a⟩ : P.rangeComponent)).symm
  rw [h1, coe_finset_sup_eq_of_mem P.rangeComponent_mem hB s Subtype.val
    (fun a _ ↦ P.atom_mem_rangeComponent a) hsB, ← coe_le_coe hB (y := ⟨u, huB⟩)]
  let _ := boolAlg B hB
  exact Finset.sup_le fun a _ ↦ (coe_le_coe hB).mpr (hle_u a.1 a.2)

/-- For pairwise disjoint Borel sets `E : ℕ → Set ℝ`, only finitely many `P(E j)` are nonzero. -/
theorem Observable.finite_support_apply_iUnion (P : Observable V) (E : ℕ → Set ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint E)) : {j : ℕ | P.apply (E j) ≠ ⊥}.Finite := by
  classical
  have hpick : ∀ j : {j : ℕ // P.apply (E j) ≠ ⊥}, ∃ a : P.frame, P.eig a ∈ E j.1 := by
    intro ⟨j, hj⟩; by_contra hno; push Not at hno; apply hj
    exact (congrArg Subtype.val (P.applyLocal_eq_of_filter_eq (E := E j) (s := ∅)
      (fun a ↦ by simp [hno a]))).trans (coe_bot P.rangeComponent_mem)
  let f : {j : ℕ // P.apply (E j) ≠ ⊥} → P.frame := fun j ↦ Classical.choose (hpick j)
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    by_contra hne
    have h1 : P.eig (f j₁) ∈ E j₁.1 := Classical.choose_spec (hpick j₁)
    have h2 : P.eig (f j₁) ∈ E j₂.1 := heq ▸ Classical.choose_spec (hpick j₂)
    exact Set.disjoint_left.mp (hdisj (fun h ↦ hne (Subtype.ext h))) h1 h2
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)

/-- In an atomic PBA, every component containing `P.frame` equals `P.rangeComponent`. -/
theorem Observable.rangeComponent_eq_of_subset (hA : IsAtomicPBA V) (P : Observable V)
    {B : Set V} (hB : B ∈ components) (hsub : (P.frame : Set V) ⊆ B) : B = P.rangeComponent := by
  classical
  have hdir : ∀ (B₁ B₂ : Set V) (h₁ : B₁ ∈ components) (h₂ : B₂ ∈ components),
      (P.frame : Set V) ⊆ B₁ → (P.frame : Set V) ⊆ B₂ → B₁ ⊆ B₂ := by
    intro B₁ B₂ h₁ h₂ hs₁ hs₂ x hx₁
    have hx_eq := congrArg Subtype.val (P.eq_sup_atoms_below_in_component hA h₁ hs₁ hx₁)
    let s : Finset P.frame :=
      @Finset.filter P.frame (fun a ↦ a.1 ≤ x) (Classical.decPred _) Finset.univ
    have h1 : x = ((boolSup (boolAlg B₁ h₁) s.attach
        (fun a ↦ ⟨a.1.1, hs₁ (Finset.mem_coe.mpr a.1.2)⟩) : B₁) : V) := by
      refine hx_eq.trans ?_; congr 1; let _ := boolAlg B₁ h₁
      exact (Finset.sup_attach s fun a : P.frame ↦
        (⟨a.1, hs₁ (Finset.mem_coe.mpr a.2)⟩ : B₁)).symm
    rw [h1, coe_finset_sup_eq_of_mem h₁ h₂ s Subtype.val
      (fun a _ ↦ hs₁ (Finset.mem_coe.mpr a.2)) (fun a _ ↦ hs₂ (Finset.mem_coe.mpr a.2))]
    exact Subtype.coe_prop _
  exact Set.Subset.antisymm
    (hdir B P.rangeComponent hB P.rangeComponent_mem hsub P.frame_subset_rangeComponent)
    (hdir P.rangeComponent B P.rangeComponent_mem hB P.frame_subset_rangeComponent hsub)
/-- In an atomic PBA, `P.rangeComponent` is a maximal component. -/
theorem Observable.rangeComponent_isMaximal (hA : IsAtomicPBA V) (P : Observable V) :
    IsMaximalComponent V P.rangeComponent :=
  isMaximalComponent_iff.mpr ⟨P.rangeComponent_mem, fun _ hB' hsub ↦
    P.rangeComponent_eq_of_subset hA hB' (P.frame_subset_rangeComponent.trans hsub)⟩
/-- In an `n`-dimensional PBA, `P.rangeComponent = frameComponent hV P.isFrame`. -/
theorem Observable.rangeComponent_eq_frameComponent {n : ℕ} (hV : IsNDimPBA V n)
    (P : Observable V) : P.rangeComponent = frameComponent hV P.isFrame :=
  (P.rangeComponent_eq_of_subset hV.atomic (frameComponent_mem hV P.isFrame)
    (subset_frameComponent hV P.isFrame)).symm

/-- In an atomic PBA, the Boolean atoms of `P.rangeComponent` are precisely `P.frame`. -/
theorem Observable.rangeComponent_atoms (hA : IsAtomicPBA V) (P : Observable V) :
    ComponentAtoms V P.rangeComponent P.rangeComponent_mem = (P.frame : Set V) := by
  classical
  ext a; rw [mem_componentAtoms_iff]
  refine ⟨fun ⟨haB, haAt⟩ ↦ ?_, fun haF ↦
    ⟨P.frame_subset_rangeComponent haF, P.isComponentAtom_frame ⟨a, Finset.mem_coe.mp haF⟩⟩⟩
  let inst := boolAlg P.rangeComponent P.rangeComponent_mem
  have ha_eq := P.eq_sup_atoms_below_in_component hA P.rangeComponent_mem
    P.frame_subset_rangeComponent haB
  have hle : @LE.le P.rangeComponent inst.toLE ⟨a, haB⟩
      (boolSup inst (@Finset.filter P.frame (fun b ↦ b.1 ≤ a) (Classical.decPred _) Finset.univ)
        (fun b : P.frame ↦ ⟨b.1, P.atom_mem_rangeComponent b⟩)) := by
    rw [← ha_eq]; exact @le_rfl P.rangeComponent inst.toPreorder _
  obtain ⟨b, hb, hab⟩ := (bool_isAtom_le_finset_sup_iff inst haAt).mp hle
  have heq : a = b.1 := le_antisymm ((coe_le_coe P.rangeComponent_mem).mp hab)
    (Finset.mem_filter.mp hb).2
  exact heq ▸ Finset.mem_coe.mpr b.2

/-- Every element `x ∈ P.rangeComponent` is realized as `P.apply E` for a finite Borel set `E`. -/
theorem Observable.exists_finite_apply_eq_of_mem_rangeComponent (hA : IsAtomicPBA V)
    (P : Observable V) {x : V} (hx : x ∈ P.rangeComponent) :
    ∃ E : Set ℝ, E.Finite ∧ P.apply E = x := by
  classical
  let s : Finset P.frame :=
    @Finset.filter P.frame (fun a ↦ a.1 ≤ x) (Classical.decPred _) Finset.univ
  let E : Set ℝ := (s.image P.eig : Set ℝ)
  refine ⟨E, (s.image P.eig).finite_toSet, ?_⟩
  have hloc := P.applyLocal_eq_of_filter_eq (E := E) (s := s) fun a ↦ by
    simp only [E, Finset.mem_coe, Finset.mem_image]
    exact ⟨fun ⟨b, hb, hba⟩ ↦ P.eig_inj hba ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  exact congrArg Subtype.val (hloc.trans (P.eq_sup_atoms_below_in_component hA
    P.rangeComponent_mem P.frame_subset_rangeComponent hx).symm)

/-- Borel pushforward `φ(P)(E) = P(φ⁻¹(E))` of an observable `P` along `φ : ℝ → ℝ`. -/
noncomputable def Observable.pushforward (φ : ℝ → ℝ) (P : Observable V) (E : Set ℝ) : V :=
  P.apply (φ ⁻¹' E)
/-- Definitional expansion of `Observable.pushforward`. -/
theorem Observable.pushforward_def (φ : ℝ → ℝ) (P : Observable V) :
    P.pushforward φ = fun E ↦ P.apply (φ ⁻¹' E) := by rfl
/-- Evaluation of `Observable.pushforward`. -/
@[simp, grind =]
theorem Observable.pushforward_apply (φ : ℝ → ℝ) (P : Observable V) (E : Set ℝ) :
    P.pushforward φ E = P.apply (φ ⁻¹' E) := by rfl
/-- The range of `φ(P)` lies inside `P.rangeComponent`. -/
theorem Observable.pushforward_mem_rangeComponent (φ : ℝ → ℝ) (P : Observable V) (E : Set ℝ) :
    P.pushforward φ E ∈ P.rangeComponent := P.apply_mem_rangeComponent (φ ⁻¹' E)

/-- Two observables `X` and `Y` are **compatible** (`X ⇌ Y`, §11) if both factor through a common
observable `Z` via Borel functions `φ, ψ : ℝ → ℝ`. -/
def AreCompatibleObs (X Y : Observable V) : Prop :=
  ∃ (Z : Observable V) (φ ψ : ℝ → ℝ),
    Measurable φ ∧ Measurable ψ ∧
      (∀ E : Set ℝ, MeasurableSet E → X.apply E = Z.pushforward φ E) ∧
      (∀ E : Set ℝ, MeasurableSet E → Y.apply E = Z.pushforward ψ E)
/-- Definitional expansion of `AreCompatibleObs`. -/
theorem areCompatibleObs_def (X Y : Observable V) :
    AreCompatibleObs X Y =
      (∃ (Z : Observable V) (φ ψ : ℝ → ℝ),
        Measurable φ ∧ Measurable ψ ∧
          (∀ E : Set ℝ, MeasurableSet E → X.apply E = Z.pushforward φ E) ∧
          (∀ E : Set ℝ, MeasurableSet E → Y.apply E = Z.pushforward ψ E)) := by rfl
/-- Equivalence characterization of `AreCompatibleObs`. -/
@[simp, grind =]
theorem areCompatibleObs_iff {X Y : Observable V} :
    AreCompatibleObs X Y ↔
      ∃ (Z : Observable V) (φ ψ : ℝ → ℝ),
        Measurable φ ∧ Measurable ψ ∧
          (∀ E : Set ℝ, MeasurableSet E → X.apply E = Z.pushforward φ E) ∧
          (∀ E : Set ℝ, MeasurableSet E → Y.apply E = Z.pushforward ψ E) := Iff.rfl
/-- Reflexivity of `AreCompatibleObs`. -/
theorem areCompatibleObs_refl (X : Observable V) : AreCompatibleObs X X :=
  ⟨X, id, id, measurable_id, measurable_id, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- Symmetry of `AreCompatibleObs`. -/
theorem AreCompatibleObs.symm {X Y : Observable V} (h : AreCompatibleObs X Y) :
    AreCompatibleObs Y X :=
  let ⟨Z, φ, ψ, hφ, hψ, hX, hY⟩ := h; ⟨Z, ψ, φ, hψ, hφ, hY, hX⟩

/-- **Corollary (`cor:comobs`, §11)**: Compatible observables take compatible values on all Borel
sets `E, F`. -/
theorem compatible_of_areCompatibleObs {X Y : Observable V} (h : AreCompatibleObs X Y)
    {E F : Set ℝ} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Compatible (X.apply E) (Y.apply F) := by
  obtain ⟨Z, φ, ψ, _, _, hX, hY⟩ := h
  exact compatible_iff.mpr ⟨Z.rangeComponent, Z.rangeComponent_mem,
    hX E hE ▸ Z.pushforward_mem_rangeComponent φ E,
    hY F hF ▸ Z.pushforward_mem_rangeComponent ψ F⟩

/-- Every frame in an `n`-dimensional PBA is the frame of some finite-spectrum observable. -/
theorem exists_observable_of_frame {n : ℕ} (hV : IsNDimPBA V n) {F : Set V}
    (hF : IsFrame V F) : ∃ P : Observable V, (P.frame : Set V) = F := by
  classical
  let s : Finset V := (frame_finite hV hF).toFinset
  have hs : (s : Set V) = F := (frame_finite hV hF).coe_toFinset
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  exact ⟨⟨s, hs.symm ▸ hF, fun a ↦ (e a : ℝ),
    fun _ _ hab ↦ e.injective (Fin.ext (Nat.cast_injective hab))⟩, hs⟩

/-- **Proposition (`prop:vertex-as-event`, §11)**: Every vertex `x : V` of an `n`-dimensional PBA
is `P.apply E` for some observable `P` and Borel set `E`. -/
theorem exists_observable_apply_eq {n : ℕ} (hV : IsNDimPBA V n) (x : V) :
    ∃ (P : Observable V) (E : Set ℝ), MeasurableSet E ∧ P.apply E = x := by
  obtain ⟨F, hF, hxF⟩ := exists_frame_mem_frameComponent hV x
  obtain ⟨P, hPF⟩ := exists_observable_of_frame hV hF
  have hxP : x ∈ P.rangeComponent :=
    (P.rangeComponent_eq_of_subset hV.atomic (frameComponent_mem hV hF)
      (hPF.symm ▸ subset_frameComponent hV hF)) ▸ hxF
  obtain ⟨E, hEfin, hPE⟩ := P.exists_finite_apply_eq_of_mem_rangeComponent hV.atomic hxP
  exact ⟨P, E, hEfin.measurableSet, hPE⟩

end Observables

/-! ### 2. Intrinsic and Extrinsic Formulæ (§11.2) -/

section IntrinsicFormulas

/-- An **intrinsic formula** `(P, E)` (`subsec:intrinsic`, §11.2): a finite-spectrum observable
`P` paired with a Borel set `E ⊆ ℝ`. -/
structure IntrinsicFormula (V : Type u) [PartialBooleanAlgebra V] where
  /-- The observable `P`. -/
  obs : Observable V
  /-- The Borel subset `E ⊆ ℝ`. -/
  event : Set ℝ
  /-- Borel measurability of `event`. -/
  measurable_event : MeasurableSet event

/-- Canonical evaluation map `ĝ : IntrinsicFormula V → V`, `ĝ(P, E) = P(E)` (`eq:trans`). -/
noncomputable def gHat {V : Type u} [PartialBooleanAlgebra V] (φ : IntrinsicFormula V) : V :=
  φ.obs.apply φ.event

variable {U : Type w} {V : Type u} [PartialBooleanAlgebra V]

/-- Definitional expansion of `gHat`. -/
theorem gHat_def : gHat (V := V) = fun φ ↦ φ.obs.apply φ.event := by rfl
/-- Evaluation of `gHat` on an explicit intrinsic formula `⟨P, E, hE⟩`. -/
@[simp, grind =]
theorem gHat_apply (P : Observable V) (E : Set ℝ) (hE : MeasurableSet E) :
    gHat ⟨P, E, hE⟩ = P.apply E := by rfl

/-- `gHat` is surjective on every `n`-dimensional PBA (`prop:vertex-as-event`). -/
theorem gHat_surjective {n : ℕ} (hV : IsNDimPBA V n) : Function.Surjective (gHat (V := V)) :=
  fun x ↦ let ⟨P, E, hE, hPE⟩ := exists_observable_apply_eq hV x; ⟨⟨P, E, hE⟩, hPE⟩

/-- Induced axiom `(α1)`: `(P, ℝ) ∈ inducedTheory gHat`. -/
theorem gHat_axiom_univ (hA : IsAtomicPBA V) (P : Observable V) :
    .var ⟨P, Set.univ, MeasurableSet.univ⟩ ∈ inducedTheory (gHat (V := V)) :=
  subset_inducedTheory gHat <| mem_inducedAxioms_iff.mpr <|
    InducedAxiom.g1 (g := gHat) (p := ⟨P, Set.univ, MeasurableSet.univ⟩) (P.apply_univ hA)
/-- Induced axiom `(α2)`: `¬(P, ∅) ∈ inducedTheory gHat`. -/
theorem gHat_axiom_empty (P : Observable V) :
    .neg (.var ⟨P, ∅, MeasurableSet.empty⟩) ∈ inducedTheory (gHat (V := V)) :=
  subset_inducedTheory gHat <| mem_inducedAxioms_iff.mpr <|
    InducedAxiom.g2 (g := gHat) (p := ⟨P, ∅, MeasurableSet.empty⟩) P.apply_empty
/-- Induced axiom `(α3)`: `(P, E) → (Q, F) ∈ inducedTheory gHat` whenever `P(E) ≤ Q(F)`. -/
theorem gHat_axiom_le {φ ψ : IntrinsicFormula V} (h : gHat φ ≤ gHat ψ) :
    imp (.var φ) (.var ψ) ∈ inducedTheory (gHat (V := V)) :=
  subset_inducedTheory gHat (mem_inducedAxioms_iff.mpr (InducedAxiom.g3 h))
/-- Induced axiom `(α4)`: `(P, E) → ¬(Q, F) ∈ inducedTheory gHat` whenever `P(E) ⊥ Q(F)`. -/
theorem gHat_axiom_orthogonal {φ ψ : IntrinsicFormula V} (h : Orthogonal (gHat φ) (gHat ψ)) :
    imp (.var φ) (.neg (.var ψ)) ∈ inducedTheory (gHat (V := V)) :=
  subset_inducedTheory gHat (mem_inducedAxioms_iff.mpr (InducedAxiom.g4 h))
/-- Specialization of `(α3)`: `E ⊆ F` implies `(P, E) → (P, F) ∈ inducedTheory gHat`. -/
theorem gHat_axiom_mono (P : Observable V) {E F : Set ℝ}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hEF : E ⊆ F) :
    imp (.var ⟨P, E, hE⟩) (.var ⟨P, F, hF⟩) ∈ inducedTheory (gHat (V := V)) :=
  gHat_axiom_le (P.apply_mono hEF)
/-- Specialization of `(α4)`: `Disjoint E F` implies `(P, E) → ¬(P, F) ∈ inducedTheory gHat`. -/
theorem gHat_axiom_disjoint (P : Observable V) {E F : Set ℝ}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hEF : Disjoint E F) :
    imp (.var ⟨P, E, hE⟩) (.neg (.var ⟨P, F, hF⟩)) ∈ inducedTheory (gHat (V := V)) :=
  gHat_axiom_orthogonal (P.apply_orthogonal_of_disjoint hEF)

/-- **Definition (`def:syn`, §11.2)**: Extrinsic formula `p : U` is **synonymous** with intrinsic
formula `φ` relative to `g : U → V` if `g p = gHat φ`. -/
def IsSynonymous (g : U → V) (p : U) (φ : IntrinsicFormula V) : Prop := g p = gHat φ
/-- Definitional expansion of `IsSynonymous`. -/
theorem isSynonymous_def (g : U → V) (p : U) (φ : IntrinsicFormula V) :
    IsSynonymous g p φ = (g p = gHat φ) := by rfl
/-- Equivalence characterization of `IsSynonymous`. -/
@[simp, grind =]
theorem isSynonymous_iff {g : U → V} {p : U} {φ : IntrinsicFormula V} :
    IsSynonymous g p φ ↔ g p = gHat φ := Iff.rfl

/-- Combined map `g* : U ⊕ IntrinsicFormula V → V` restricting to `g` and `gHat`. -/
noncomputable def gStar (g : U → V) : Sum U (IntrinsicFormula V) → V := Sum.elim g gHat
/-- Definitional expansion of `gStar`. -/
theorem gStar_def (g : U → V) : gStar g = Sum.elim g gHat := by rfl
/-- Evaluation of `gStar` on extrinsic formulæ. -/
@[simp, grind =]
theorem gStar_inl (g : U → V) (p : U) : gStar g (Sum.inl p) = g p := by rfl
/-- Evaluation of `gStar` on intrinsic formulæ. -/
@[simp, grind =]
theorem gStar_inr (g : U → V) (φ : IntrinsicFormula V) : gStar g (Sum.inr φ) = gHat φ := by rfl

/-- Every extrinsic formula `p : U` has an intrinsic synonym in an `n`-dimensional PBA. -/
theorem exists_synonym {n : ℕ} (hV : IsNDimPBA V n) (g : U → V) (p : U) :
    ∃ φ : IntrinsicFormula V, IsSynonymous g p φ :=
  let ⟨φ, hφ⟩ := gHat_surjective hV (g p); ⟨φ, hφ.symm⟩

/-- Elements of `U ⊕ IntrinsicFormula V` share a `gStar` image iff their biconditional belongs to
`inducedTheory (gStar g)`. -/
theorem gStar_eq_iff_iff_mem_inducedTheory {n : ℕ} (hV : IsNDimPBA V n) (g : U → V)
    (x y : Sum U (IntrinsicFormula V)) :
    gStar g x = gStar g y ↔ iff (.var x) (.var y) ∈ inducedTheory (gStar g) := by
  have hsurj : Function.Surjective (gStar g) := fun v ↦
    let ⟨φ, hφ⟩ := gHat_surjective hV v; ⟨Sum.inr φ, hφ⟩
  rw [← core_mk_eq_iff_map_eq hsurj x y, core_mk_eq_iff]

/-- Synonymy between `p : U` and `φ : IntrinsicFormula V` is equivalent to logical equivalence in
`inducedTheory (gStar g)`. -/
theorem isSynonymous_iff_iff_mem_inducedTheory {n : ℕ} (hV : IsNDimPBA V n) (g : U → V)
    (p : U) (φ : IntrinsicFormula V) :
    IsSynonymous g p φ ↔
      iff (.var (Sum.inl p)) (.var (Sum.inr φ)) ∈ inducedTheory (gStar g) := by
  rw [isSynonymous_iff, ← gStar_inl g p, ← gStar_inr g φ,
    gStar_eq_iff_iff_mem_inducedTheory hV g]

end IntrinsicFormulas

/-! ### 3. Pointer Sets, Uncertainty, and Locally/Globally Admissible Outcomes (§§13–14) -/

section PointerAndOutcomes

variable {U : Type w} {V : Type u} [PartialBooleanAlgebra V]

/-- **Definition (`def:pointer`, §13)**: The **pointer set** `Δ_M(P)` of an observable `P` in an
intrinsic-language model `M ⊆ IntrinsicFormula V`. -/
noncomputable def pointerSet (M : Set (IntrinsicFormula V)) (P : Observable V) : Set ℝ :=
  ⋂ (E : Set ℝ) (hE : MeasurableSet E) (_ : ⟨P, E, hE⟩ ∈ M), E ∩ (P.spec : Set ℝ)
/-- Definitional expansion of `pointerSet`. -/
theorem pointerSet_def (M : Set (IntrinsicFormula V)) (P : Observable V) :
    pointerSet M P =
      ⋂ (E : Set ℝ) (hE : MeasurableSet E) (_ : ⟨P, E, hE⟩ ∈ M), E ∩ (P.spec : Set ℝ) := by rfl
/-- Membership characterization of `pointerSet`. -/
@[simp, grind =]
theorem mem_pointerSet_iff {M : Set (IntrinsicFormula V)} {P : Observable V} {r : ℝ} :
    r ∈ pointerSet M P ↔
      ∀ (E : Set ℝ) (hE : MeasurableSet E), ⟨P, E, hE⟩ ∈ M → r ∈ E ∧ r ∈ (P.spec : Set ℝ) := by
  simp only [pointerSet_def, Set.mem_iInter, Set.mem_inter_iff]

/-- Pointer set of an observable `P` relative to an arbitrary language `g : U → V` and `M ⊆ U`. -/
noncomputable def modelPointerSet (g : U → V) (M : Set U) (P : Observable V) : Set ℝ :=
  ⋂ (E : Set ℝ) (_ : MeasurableSet E) (_ : ∃ q ∈ M, g q = P.apply E), E ∩ (P.spec : Set ℝ)
/-- Definitional expansion of `modelPointerSet`. -/
theorem modelPointerSet_def (g : U → V) (M : Set U) (P : Observable V) :
    modelPointerSet g M P =
      ⋂ (E : Set ℝ) (_ : MeasurableSet E) (_ : ∃ q ∈ M, g q = P.apply E),
        E ∩ (P.spec : Set ℝ) := by rfl
/-- Membership characterization of `modelPointerSet`. -/
@[simp, grind =]
theorem mem_modelPointerSet_iff {g : U → V} {M : Set U} {P : Observable V} {r : ℝ} :
    r ∈ modelPointerSet g M P ↔
      ∀ (E : Set ℝ), MeasurableSet E → (∃ q ∈ M, g q = P.apply E) →
        r ∈ E ∧ r ∈ (P.spec : Set ℝ) := by
  simp only [modelPointerSet_def, Set.mem_iInter, Set.mem_inter_iff]

/-- For a model `M` of `inducedTheory gHat`, `modelPointerSet gHat M P = pointerSet M P`. -/
theorem modelPointerSet_gHat_eq_pointerSet {M : Set (IntrinsicFormula V)}
    (hM : IsModel M (inducedTheory (gHat (V := V)))) (P : Observable V) :
    modelPointerSet (gHat (V := V)) M P = pointerSet M P := by
  ext r; simp only [mem_modelPointerSet_iff, mem_pointerSet_iff]
  refine ⟨fun h E hE hmem ↦ h E hE ⟨⟨P, E, hE⟩, hmem, rfl⟩,
    fun h E hE ⟨q, hqM, hqeq⟩ ↦ h E hE ?_⟩
  rw [← clusterStar_of_isModel hM]; exact mem_clusterStar_iff.mpr ⟨q, hqM, le_of_eq hqeq⟩

/-- An observable `P` is **actualizable** in `M` (`def:pointer`) when `pointerSet M P` is
nonempty. -/
def IsActualizable (M : Set (IntrinsicFormula V)) (P : Observable V) : Prop :=
  (pointerSet M P).Nonempty
/-- Definitional expansion of `IsActualizable`. -/
theorem isActualizable_def (M : Set (IntrinsicFormula V)) (P : Observable V) :
    IsActualizable M P = (pointerSet M P).Nonempty := by rfl
/-- Equivalence characterization of `IsActualizable`. -/
@[simp, grind =]
theorem isActualizable_iff {M : Set (IntrinsicFormula V)} {P : Observable V} :
    IsActualizable M P ↔ (pointerSet M P).Nonempty := Iff.rfl

/-- The **uncertainty** `‖Δ_M(P)‖ = |Δ_M(P)| - 1` of `P` in `M` (`def:pointer`). -/
noncomputable def uncertainty (M : Set (IntrinsicFormula V)) (P : Observable V) : ℕ :=
  (pointerSet M P).ncard - 1
/-- Definitional expansion of `uncertainty`. -/
theorem uncertainty_def (M : Set (IntrinsicFormula V)) (P : Observable V) :
    uncertainty M P = (pointerSet M P).ncard - 1 := by rfl

/-- An observable `P` is **sharp** in `M` (`def:pointer`) when `|Δ_M(P)| = 1`. -/
def IsSharp (M : Set (IntrinsicFormula V)) (P : Observable V) : Prop := (pointerSet M P).ncard = 1
/-- Definitional expansion of `IsSharp`. -/
theorem isSharp_def (M : Set (IntrinsicFormula V)) (P : Observable V) :
    IsSharp M P = ((pointerSet M P).ncard = 1) := by rfl
/-- Equivalence characterization of `IsSharp`. -/
@[simp, grind =]
theorem isSharp_iff {M : Set (IntrinsicFormula V)} {P : Observable V} :
    IsSharp M P ↔ (pointerSet M P).ncard = 1 := Iff.rfl

/-- In an atomic PBA, `pointerSet M P ⊆ P.spec` for every model `M` of `inducedTheory gHat`. -/
theorem pointerSet_subset_spec (hA : IsAtomicPBA V) {M : Set (IntrinsicFormula V)}
    (hM : IsModel M (inducedTheory (gHat (V := V)))) (P : Observable V) :
    pointerSet M P ⊆ (P.spec : Set ℝ) := fun _ hr ↦
  ((mem_pointerSet_iff.mp hr) Set.univ MeasurableSet.univ
    (by simpa using hM.eval_eq_true (gHat_axiom_univ hA P))).2

/-- In an atomic PBA, `modelPointerSet g M P ⊆ P.spec` for any model `M` and surjective `g`. -/
theorem modelPointerSet_subset_spec (hA : IsAtomicPBA V) {g : U → V} (hg : Function.Surjective g)
    {M : Set U} (hM : IsModel M (inducedTheory g)) (P : Observable V) :
    modelPointerSet g M P ⊆ (P.spec : Set ℝ) := fun _ hr ↦ by
  obtain ⟨q, hq⟩ := hg ⊤
  have hax := mem_inducedAxioms_iff.mpr (InducedAxiom.g1 hq)
  have hqM : q ∈ M := by simpa using hM.eval_eq_true (subset_inducedTheory g hax)
  exact ((mem_modelPointerSet_iff.mp hr) Set.univ MeasurableSet.univ
    ⟨q, hqM, hq.trans (P.apply_univ hA).symm⟩).2

/-- `P` is sharp in `M` iff `P` is actualizable in `M` with uncertainty `0`. -/
theorem isSharp_iff_isActualizable_and_uncertainty_eq_zero (hA : IsAtomicPBA V)
    {M : Set (IntrinsicFormula V)} (hM : IsModel M (inducedTheory (gHat (V := V))))
    (P : Observable V) :
    IsSharp M P ↔ IsActualizable M P ∧ uncertainty M P = 0 := by
  have hfin : (pointerSet M P).Finite := P.spec.finite_toSet.subset (pointerSet_subset_spec hA hM P)
  rw [isSharp_iff, isActualizable_iff, uncertainty_def]
  exact ⟨fun h1 ↦ ⟨(Set.ncard_pos hfin).mp (by omega), by omega⟩,
    fun ⟨hne, h0⟩ ↦ by have := (Set.ncard_pos hfin).mpr hne; omega⟩

/-- The **`P`-part** `M_P = {P(E) | (P, E) ∈ M}` of an intrinsic model `M` (§13.2). -/
def obsPart (M : Set (IntrinsicFormula V)) (P : Observable V) : Set V :=
  {x : V | ∃ (E : Set ℝ) (hE : MeasurableSet E), ⟨P, E, hE⟩ ∈ M ∧ P.apply E = x}
/-- Definitional expansion of `obsPart`. -/
theorem obsPart_def (M : Set (IntrinsicFormula V)) (P : Observable V) :
    obsPart M P =
      {x : V | ∃ (E : Set ℝ) (hE : MeasurableSet E), ⟨P, E, hE⟩ ∈ M ∧ P.apply E = x} := by rfl
/-- Membership characterization of `obsPart`. -/
@[simp, grind =]
theorem mem_obsPart_iff {M : Set (IntrinsicFormula V)} {P : Observable V} {x : V} :
    x ∈ obsPart M P ↔ ∃ (E : Set ℝ) (hE : MeasurableSet E), ⟨P, E, hE⟩ ∈ M ∧ P.apply E = x :=
  Iff.rfl

/-- **Definition (`def:outcomes`, §13.2)**: Locally admissible outcomes of `P` in a general
`g`-model `M ⊆ U`. -/
def Outloc (g : U → V) (M : Set U) (P : Observable V) : Set V :=
  {a ∈ (P.frame : Set V) |
    ∀ (E : Set ℝ), MeasurableSet E → (∃ q ∈ M, g q = P.apply E) → ¬ Orthogonal a (P.apply E)}
/-- Definitional expansion of `Outloc`. -/
theorem outloc_def (g : U → V) (M : Set U) (P : Observable V) :
    Outloc g M P =
      {a ∈ (P.frame : Set V) |
        ∀ (E : Set ℝ), MeasurableSet E → (∃ q ∈ M, g q = P.apply E) →
          ¬ Orthogonal a (P.apply E)} := by rfl
/-- Membership characterization of `Outloc`. -/
@[simp, grind =]
theorem mem_outloc_iff {g : U → V} {M : Set U} {P : Observable V} {a : V} :
    a ∈ Outloc g M P ↔
      a ∈ (P.frame : Set V) ∧
        ∀ (E : Set ℝ), MeasurableSet E → (∃ q ∈ M, g q = P.apply E) →
          ¬ Orthogonal a (P.apply E) := Iff.rfl

/-- Locally admissible outcomes of `P` in an intrinsic model `M` (`def:outcomes`). -/
def outlocIntrinsic (M : Set (IntrinsicFormula V)) (P : Observable V) : Set V :=
  {a ∈ (P.frame : Set V) | ∀ x ∈ obsPart M P, ¬ Orthogonal a x}
/-- Definitional expansion of `outlocIntrinsic`. -/
theorem outlocIntrinsic_def (M : Set (IntrinsicFormula V)) (P : Observable V) :
    outlocIntrinsic M P = {a ∈ (P.frame : Set V) | ∀ x ∈ obsPart M P, ¬ Orthogonal a x} := by rfl
/-- Membership characterization of `outlocIntrinsic`. -/
@[simp, grind =]
theorem mem_outlocIntrinsic_iff {M : Set (IntrinsicFormula V)} {P : Observable V} {a : V} :
    a ∈ outlocIntrinsic M P ↔ a ∈ (P.frame : Set V) ∧ ∀ x ∈ obsPart M P, ¬ Orthogonal a x :=
  Iff.rfl

/-- For a model `M` of `inducedTheory gHat`, `Outloc gHat M P = outlocIntrinsic M P`. -/
theorem outloc_gHat_eq_outlocIntrinsic {M : Set (IntrinsicFormula V)}
    (hM : IsModel M (inducedTheory (gHat (V := V)))) (P : Observable V) :
    Outloc (gHat (V := V)) M P = outlocIntrinsic M P := by
  ext a; simp only [mem_outloc_iff, mem_outlocIntrinsic_iff, mem_obsPart_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ⟨E, hE, hmem, hPE⟩ ↦ ?_, fun h E hE ⟨q, hqM, hqeq⟩ ↦ ?_⟩
  · rw [← hPE]; exact h E hE ⟨⟨P, E, hE⟩, hmem, rfl⟩
  · have hmem : ⟨P, E, hE⟩ ∈ M := by
      rw [← clusterStar_of_isModel hM]; exact mem_clusterStar_iff.mpr ⟨q, hqM, le_of_eq hqeq⟩
    exact h (P.apply E) ⟨E, hE, hmem, rfl⟩

/-- Order characterization (`def:outcomes`): `a ∈ outlocIntrinsic M P` iff `a ∈ P.frame` and
`a ≤ x` for every `x ∈ obsPart M P`. -/
theorem mem_outlocIntrinsic_iff_le {M : Set (IntrinsicFormula V)} {P : Observable V} {a : V} :
    a ∈ outlocIntrinsic M P ↔ a ∈ (P.frame : Set V) ∧ ∀ x ∈ obsPart M P, a ≤ x := by
  rw [mem_outlocIntrinsic_iff]
  refine and_congr_right fun ha ↦ forall₂_congr fun x hx ↦ ?_
  obtain ⟨E, _, _, rfl⟩ := mem_obsPart_iff.mp hx
  have ha' : a = (⟨a, Finset.mem_coe.mp ha⟩ : P.frame).1 := rfl
  rw [ha', P.not_orthogonal_apply_iff, ← P.atom_le_apply_iff]

/-- Meet characterization (`def:outcomes`): `a ∈ outlocIntrinsic M P` iff `a ∈ P.frame` and
`a ⊓ x ≠ ⊥` for every `x ∈ obsPart M P`. -/
theorem mem_outlocIntrinsic_iff_inf_ne_bot {M : Set (IntrinsicFormula V)} {P : Observable V}
    {a : V} :
    a ∈ outlocIntrinsic M P ↔
      a ∈ (P.frame : Set V) ∧ ∀ x ∈ obsPart M P, ∃ h : Compatible a x, h.inf ≠ ⊥ := by
  rw [mem_outlocIntrinsic_iff_le]
  refine and_congr_right fun ha ↦ forall₂_congr fun x hx ↦ ?_
  obtain ⟨E, _, _, rfl⟩ := mem_obsPart_iff.mp hx
  have hcomp : Compatible a (P.apply E) := compatible_iff.mpr
    ⟨P.rangeComponent, P.rangeComponent_mem,
      P.frame_subset_rangeComponent ha, P.apply_mem_rangeComponent E⟩
  refine ⟨fun hle ↦ ⟨hcomp, fun hbot ↦ (P.isFrame.isAtom ha).ne_bot
      (le_bot_iff.mp (hbot ▸ hcomp.le_inf le_rfl hle))⟩, fun ⟨h', hne⟩ ↦ ?_⟩
  have ha' : a = (⟨a, Finset.mem_coe.mp ha⟩ : P.frame).1 := rfl
  rw [ha', P.atom_le_apply_iff, ← P.not_orthogonal_apply_iff]
  exact fun horth ↦ hne ((h'.inf_eq_of_compatible horth.compatible).trans horth.inf_eq_bot)

/-- **Proposition (`prop:outcount`, intrinsic)**: `P.eig a ∈ pointerSet M P` iff
`a ∈ outlocIntrinsic M P`. -/
theorem eig_mem_pointerSet_iff (M : Set (IntrinsicFormula V)) (P : Observable V) (a : P.frame) :
    P.eig a ∈ pointerSet M P ↔ (a : V) ∈ outlocIntrinsic M P := by
  rw [mem_pointerSet_iff, mem_outlocIntrinsic_iff]
  have haF : (a : V) ∈ (P.frame : Set V) := Finset.mem_coe.mpr a.2
  have hspec : P.eig a ∈ (P.spec : Set ℝ) := Finset.mem_coe.mpr (P.eig_mem_spec a)
  simp only [haF, hspec, and_true, true_and, mem_obsPart_iff]
  exact ⟨fun h x ⟨E, hE, hmem, hPE⟩ ↦ by rw [← hPE, P.not_orthogonal_apply_iff]; exact h E hE hmem,
    fun h E hE hmem ↦ (P.not_orthogonal_apply_iff a E).mp (h (P.apply E) ⟨E, hE, hmem, rfl⟩)⟩
/-- **Proposition (`prop:outcount`, general `g`)**: `P.eig a ∈ modelPointerSet g M P` iff
`a ∈ Outloc g M P`. -/
theorem eig_mem_modelPointerSet_iff (g : U → V) (M : Set U) (P : Observable V) (a : P.frame) :
    P.eig a ∈ modelPointerSet g M P ↔ (a : V) ∈ Outloc g M P := by
  rw [mem_modelPointerSet_iff, mem_outloc_iff]
  have haF : (a : V) ∈ (P.frame : Set V) := Finset.mem_coe.mpr a.2
  have hspec : P.eig a ∈ (P.spec : Set ℝ) := Finset.mem_coe.mpr (P.eig_mem_spec a)
  simp only [haF, hspec, and_true, true_and]
  exact forall₃_congr fun E _ _ ↦ (P.not_orthogonal_apply_iff a E).symm

/-- **Proposition (`prop:outcount`, image — intrinsic)**: `pointerSet M P` is the eigenvalue
image of `outlocIntrinsic M P`. -/
theorem image_atom_outloc_eq_pointerSet (hA : IsAtomicPBA V)
    {M : Set (IntrinsicFormula V)} (hM : IsModel M (inducedTheory (gHat (V := V))))
    (P : Observable V) :
    P.eig '' {a : P.frame | (a : V) ∈ outlocIntrinsic M P} = pointerSet M P := by
  ext r
  refine ⟨fun ⟨a, ha, hr⟩ ↦ hr ▸ (eig_mem_pointerSet_iff M P a).mpr ha, fun hr ↦ ?_⟩
  have hrspec : r ∈ P.spec := Finset.mem_coe.mp (pointerSet_subset_spec hA hM P hr)
  exact ⟨P.atom_of_eig hrspec,
    (eig_mem_pointerSet_iff M P (P.atom_of_eig hrspec)).mp (by rwa [P.eig_atom hrspec]),
    P.eig_atom hrspec⟩
/-- **Proposition (`prop:outcount`, image — general `g`)**: `modelPointerSet g M P` is the
eigenvalue image of `Outloc g M P`. -/
theorem image_atom_outloc_eq_modelPointerSet (hA : IsAtomicPBA V) {g : U → V}
    (hg : Function.Surjective g) {M : Set U} (hM : IsModel M (inducedTheory g))
    (P : Observable V) :
    P.eig '' {a : P.frame | (a : V) ∈ Outloc g M P} = modelPointerSet g M P := by
  ext r
  refine ⟨fun ⟨a, ha, hr⟩ ↦ hr ▸ (eig_mem_modelPointerSet_iff g M P a).mpr ha, fun hr ↦ ?_⟩
  have hrspec : r ∈ P.spec := Finset.mem_coe.mp (modelPointerSet_subset_spec hA hg hM P hr)
  exact ⟨P.atom_of_eig hrspec,
    (eig_mem_modelPointerSet_iff g M P (P.atom_of_eig hrspec)).mp (by rwa [P.eig_atom hrspec]),
    P.eig_atom hrspec⟩

private lemma ncard_image_eig_eq {P : Observable V} {T : Set V} (hT : T ⊆ (P.frame : Set V)) :
    (P.eig '' {a : P.frame | (a : V) ∈ T}).ncard = T.ncard := by
  let S : Set P.frame := {a : P.frame | (a : V) ∈ T}
  have hval : Subtype.val '' S = T := by
    ext x; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨_, _, hx, h⟩ ↦ h ▸ hx, fun hx ↦ ⟨x, Finset.mem_coe.mp (hT hx), hx, rfl⟩⟩
  calc (P.eig '' S).ncard = S.ncard := Set.ncard_image_of_injective S P.eig_inj
    _ = (Subtype.val '' S).ncard := (Set.ncard_image_of_injective S Subtype.val_injective).symm
    _ = T.ncard := by rw [hval]

/-- Cardinality equality `(pointerSet M P).ncard = (outlocIntrinsic M P).ncard`. -/
theorem pointerSet_ncard_eq_outlocIntrinsic_ncard (hA : IsAtomicPBA V)
    {M : Set (IntrinsicFormula V)} (hM : IsModel M (inducedTheory (gHat (V := V))))
    (P : Observable V) : (pointerSet M P).ncard = (outlocIntrinsic M P).ncard := by
  rw [← image_atom_outloc_eq_pointerSet hA hM P]; exact ncard_image_eig_eq fun _ h ↦ h.1
/-- Cardinality equality `(modelPointerSet g M P).ncard = (Outloc g M P).ncard`. -/
theorem modelPointerSet_ncard_eq_outloc_ncard (hA : IsAtomicPBA V) {g : U → V}
    (hg : Function.Surjective g) {M : Set U} (hM : IsModel M (inducedTheory g))
    (P : Observable V) : (modelPointerSet g M P).ncard = (Outloc g M P).ncard := by
  rw [← image_atom_outloc_eq_modelPointerSet hA hg hM P]; exact ncard_image_eig_eq fun _ h ↦ h.1
/-- **Proposition (`prop:outcount`, actualizability)**: `P` is actualizable in `M` iff
`outlocIntrinsic M P` is nonempty. -/
theorem isActualizable_iff_outloc_nonempty (hA : IsAtomicPBA V) {M : Set (IntrinsicFormula V)}
    (hM : IsModel M (inducedTheory (gHat (V := V)))) (P : Observable V) :
    IsActualizable M P ↔ (outlocIntrinsic M P).Nonempty := by
  rw [isActualizable_iff, ← image_atom_outloc_eq_pointerSet hA hM P, Set.image_nonempty]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, ha⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, Finset.mem_coe.mp hx.1⟩, hx⟩⟩
/-- **Proposition (`prop:outcount`, uncertainty)**:
`uncertainty M P = (outlocIntrinsic M P).ncard - 1`. -/
theorem uncertainty_eq_outloc_ncard_sub_one (hA : IsAtomicPBA V) {M : Set (IntrinsicFormula V)}
    (hM : IsModel M (inducedTheory (gHat (V := V)))) (P : Observable V) :
    uncertainty M P = (outlocIntrinsic M P).ncard - 1 := by
  rw [uncertainty_def, pointerSet_ncard_eq_outlocIntrinsic_ncard hA hM P]

/-- **Definition (`def:global-outcomes`, §14)**: Globally admissible outcomes `Outglob g M P`. -/
def Outglob (g : U → V) (M : Set U) (P : Observable V) : Set V :=
  {a ∈ (P.frame : Set V) | ∀ q ∈ M, ¬ Orthogonal a (g q)}
/-- Definitional expansion of `Outglob`. -/
theorem outglob_def (g : U → V) (M : Set U) (P : Observable V) :
    Outglob g M P = {a ∈ (P.frame : Set V) | ∀ q ∈ M, ¬ Orthogonal a (g q)} := by rfl
/-- Membership characterization of `Outglob`. -/
@[simp, grind =]
theorem mem_outglob_iff {g : U → V} {M : Set U} {P : Observable V} {a : V} :
    a ∈ Outglob g M P ↔ a ∈ (P.frame : Set V) ∧ ∀ q ∈ M, ¬ Orthogonal a (g q) := Iff.rfl
/-- Every globally admissible outcome is locally admissible (`Outglob ⊆ Outloc`). -/
theorem outglob_subset_outloc (g : U → V) (M : Set U) (P : Observable V) :
    Outglob g M P ⊆ Outloc g M P := fun _ ⟨haF, hglob⟩ ↦
  ⟨haF, fun _ _ ⟨q, hqM, hqeq⟩ ↦ hqeq ▸ hglob q hqM⟩

/-- Cluster characterization (`def:global-outcomes`): for `a ∈ P.frame` with `g e_a = a`,
`a ∈ Outglob g M P` iff `insert e_a M` is a cluster. -/
theorem mem_outglob_iff_isCluster_insert {g : U → V} {M : Set U}
    (hM : IsModel M (inducedTheory g)) (P : Observable V) {a : V} (ha : a ∈ (P.frame : Set V))
    {e_a : U} (he : g e_a = a) : a ∈ Outglob g M P ↔ IsCluster g (insert e_a M) := by
  rw [mem_outglob_iff, isCluster_iff]
  refine ⟨fun ⟨_, hglob⟩ ↦ ⟨⟨e_a, Set.mem_insert e_a M⟩, fun p hp q hq horth ↦ ?_⟩,
    fun ⟨_, hcl⟩ ↦ ⟨ha, fun q hqM horth ↦
      hcl e_a (Set.mem_insert e_a M) q (Set.mem_insert_of_mem e_a hqM) (he.symm ▸ horth)⟩⟩
  rcases Set.mem_insert_iff.mp hp with rfl | hpM <;>
    rcases Set.mem_insert_iff.mp hq with rfl | hqM
  · rw [he, orthogonal_self_iff] at horth; exact (P.isFrame.isAtom ha).ne_bot horth
  · exact hglob q hqM (he ▸ horth)
  · exact hglob p hpM (he ▸ horth.symm)
  · exact not_isModel_of_mem_orthogonal hpM hqM horth hM

/-- **Definition (`def:update`, §14)**: Measurement-update map `e_a ↦ {e_a}^*`. -/
def measUpdate (g : U → V) (e_a : U) : Set U := pureCertaintyModel g e_a
/-- Definitional expansion of `measUpdate`. -/
theorem measUpdate_def (g : U → V) (e_a : U) : measUpdate g e_a = pureCertaintyModel g e_a := by
  rfl
/-- Membership characterization of `measUpdate`. -/
@[simp, grind =]
theorem mem_measUpdate_iff {g : U → V} {e_a q : U} : q ∈ measUpdate g e_a ↔ g e_a ≤ g q :=
  mem_pureCertaintyModel_iff
/-- Whenever `g e_a ∈ P.frame`, `measUpdate g e_a` is a model of `inducedTheory g`. -/
theorem isModel_measUpdate {g : U → V} (P : Observable V) {e_a : U}
    (ha : g e_a ∈ (P.frame : Set V)) : IsModel (measUpdate g e_a) (inducedTheory g) :=
  isModel_pureCertaintyModel (isPrimitive_iff.mpr (P.isFrame.isAtom ha))

/-- **Proposition (`prop:repeat`, pointer set)**: In `measUpdate g e_a` with `g e_a = a`, the
pointer set of `P` is `{P.eig a}`. -/
theorem modelPointerSet_measUpdate {g : U → V} (P : Observable V) (a : P.frame) {e_a : U}
    (he : g e_a = (a : V)) : modelPointerSet g (measUpdate g e_a) P = {P.eig a} := by
  ext r; rw [mem_modelPointerSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hr ↦ Set.mem_singleton_iff.mp (hr {P.eig a} (MeasurableSet.singleton _)
    ⟨e_a, mem_measUpdate_iff.mpr le_rfl, he.trans (P.apply_singleton_eig a).symm⟩).1,
    fun hr E _ ⟨q, hq, hqeq⟩ ↦ hr ▸ ⟨(P.atom_le_apply_iff a E).mp
      (by rw [← hqeq, ← he]; exact mem_measUpdate_iff.mp hq),
      Finset.mem_coe.mpr (P.eig_mem_spec a)⟩⟩
/-- **Proposition (`prop:repeat`, sharpness — general `g`)**: `P` is sharp in
`measUpdate g e_a`. -/
theorem sharp_measUpdate {g : U → V} (P : Observable V) (a : P.frame) {e_a : U}
    (he : g e_a = (a : V)) : (modelPointerSet g (measUpdate g e_a) P).ncard = 1 := by
  rw [modelPointerSet_measUpdate P a he, Set.ncard_singleton]
/-- **Proposition (`prop:repeat`, intrinsic sharpness)**: For `e_a = ⟨P, {P.eig a}, _⟩`, `P` is
sharp in `measUpdate gHat e_a`. -/
theorem isSharp_measUpdate_gHat (P : Observable V) (a : P.frame) :
    IsSharp (measUpdate (gHat (V := V)) ⟨P, {P.eig a}, MeasurableSet.singleton _⟩) P := by
  let e_a : IntrinsicFormula V := ⟨P, {P.eig a}, MeasurableSet.singleton _⟩
  have he : gHat e_a = (a : V) := P.apply_singleton_eig a
  have hM := isModel_measUpdate (g := gHat) P (he.symm ▸ Finset.mem_coe.mpr a.2)
  rw [isSharp_iff, ← modelPointerSet_gHat_eq_pointerSet hM P]
  exact sharp_measUpdate P a he
/-- **Proposition (`prop:repeat`, global outcomes)**: In `measUpdate g e_a` with `g e_a = a`,
`Outglob g (measUpdate g e_a) P = {a}`. -/
theorem outglob_measUpdate_eq_singleton {g : U → V} (P : Observable V) (a : P.frame) {e_a : U}
    (he : g e_a = (a : V)) : Outglob g (measUpdate g e_a) P = {(a : V)} := by
  ext b; rw [mem_outglob_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hbF, hglob⟩ ↦ by_contra fun hba ↦ hglob e_a (mem_measUpdate_iff.mpr le_rfl)
    (he.symm ▸ P.isFrame.orthogonal hbF (Finset.mem_coe.mpr a.2) hba), fun hb ↦ hb ▸
    ⟨Finset.mem_coe.mpr a.2, fun q hq horth ↦ (P.isFrame.isAtom (Finset.mem_coe.mpr a.2)).ne_bot
      (orthogonal_self_iff.mp (horth.of_le_right (he ▸ mem_measUpdate_iff.mp hq)))⟩⟩

end PointerAndOutcomes

/-! ### 4. Dispersion-Free Models & Hidden-Variable Equivalences (§15.1) -/

section DispersionFreeModels

/-- **Definition (`def:dispersion-free`, §15.1)**: A model `M` of `inducedTheory g` is
**dispersion-free** if `|M ∩ F| = 1` for every pre-frame `F` of primitive formulæ. -/
def IsDispersionFree {U : Type w} (V : Type u) [PartialBooleanAlgebra V] (g : U → V)
    (M : Set U) : Prop :=
  IsModel M (inducedTheory g) ∧ ∀ F : Set U, IsPreFrame V g F → (M ∩ F).ncard = 1
/-- Definitional expansion of `IsDispersionFree`. -/
theorem isDispersionFree_def {U : Type w} (V : Type u) [PartialBooleanAlgebra V] (g : U → V)
    (M : Set U) :
    IsDispersionFree V g M =
      (IsModel M (inducedTheory g) ∧ ∀ F : Set U, IsPreFrame V g F → (M ∩ F).ncard = 1) := by
  rfl

variable {U : Type w} {V : Type u} [PartialBooleanAlgebra V]

/-- Equivalence characterization of `IsDispersionFree`. -/
@[simp, grind =]
theorem isDispersionFree_iff {g : U → V} {M : Set U} :
    IsDispersionFree V g M ↔
      IsModel M (inducedTheory g) ∧ ∀ F : Set U, IsPreFrame V g F → (M ∩ F).ncard = 1 := Iff.rfl

/-- **Proposition (`prop:disp-sharp`, intrinsic)**: Every dispersion-free model of
`inducedTheory gHat` makes every finite-spectrum observable sharp. -/
theorem IsDispersionFree.isSharp {M : Set (IntrinsicFormula V)}
    (hM : IsDispersionFree V (gHat (V := V)) M) (P : Observable V) : IsSharp M P := by
  let emb : P.frame → IntrinsicFormula V := fun a ↦ ⟨P, {P.eig a}, MeasurableSet.singleton _⟩
  let F : Set (IntrinsicFormula V) := Set.range emb
  have hF : IsPreFrame V (gHat (V := V)) F := by
    rw [isPreFrame_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      rw [isPrimitive_iff, gHat_apply, P.apply_singleton_eig]
      exact P.isFrame.isAtom (Finset.mem_coe.mpr a.2)
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ heq
      rw [gHat_apply, gHat_apply, P.apply_singleton_eig, P.apply_singleton_eig] at heq
      rw [Subtype.ext heq]
    · have himg : gHat '' F = (P.frame : Set V) := by
        ext x
        refine ⟨?_, fun hx ↦ ⟨emb ⟨x, Finset.mem_coe.mp hx⟩, ⟨⟨x, Finset.mem_coe.mp hx⟩, rfl⟩,
          P.apply_singleton_eig ⟨x, Finset.mem_coe.mp hx⟩⟩⟩
        rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        rw [gHat_apply, P.apply_singleton_eig]; exact Finset.mem_coe.mpr a.2
      exact himg.symm ▸ P.isFrame
  obtain ⟨φ, hφ⟩ := Set.ncard_eq_one.mp (hM.2 F hF)
  have hφM : φ ∈ M := (hφ ▸ Set.mem_singleton φ : φ ∈ M ∩ F).1
  obtain ⟨a₀, rfl⟩ := (hφ ▸ Set.mem_singleton φ : φ ∈ M ∩ F).2
  have hptr : pointerSet M P = {P.eig a₀} := by
    ext r; rw [mem_pointerSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hr ↦ Set.mem_singleton_iff.mp (hr {P.eig a₀} (MeasurableSet.singleton _) hφM).1,
      fun hr E hE hEM ↦ hr ▸ ⟨?_, Finset.mem_coe.mpr (P.eig_mem_spec a₀)⟩⟩
    rw [← P.not_orthogonal_apply_iff]
    exact fun horth ↦ not_isModel_of_mem_orthogonal hφM hEM
      (by simpa [emb, P.apply_singleton_eig] using horth) hM.1
  rw [isSharp_iff, hptr, Set.ncard_singleton]

/-- **Proposition (`prop:disp-sharp`, general `g`)**: Every dispersion-free model of
`inducedTheory g` (for surjective `g`) makes every finite-spectrum observable sharp. -/
theorem IsDispersionFree.sharp_modelPointerSet {g : U → V} (hg : Function.Surjective g)
    {M : Set U} (hM : IsDispersionFree V g M) (P : Observable V) :
    (modelPointerSet g M P).ncard = 1 := by
  obtain ⟨F, hF, hFg⟩ := exists_preFrame_of_frame hg P.isFrame
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp (hM.2 F hF)
  have hpM : p ∈ M := (hp ▸ Set.mem_singleton p : p ∈ M ∩ F).1
  let a₀ : P.frame := ⟨g p, Finset.mem_coe.mp
    (hFg ▸ Set.mem_image_of_mem g (hp ▸ Set.mem_singleton p : p ∈ M ∩ F).2)⟩
  have hptr : modelPointerSet g M P = {P.eig a₀} := by
    ext r; rw [mem_modelPointerSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hr ↦ Set.mem_singleton_iff.mp (hr {P.eig a₀} (MeasurableSet.singleton _)
      ⟨p, hpM, (P.apply_singleton_eig a₀).symm⟩).1,
      fun hr E _ ⟨q, hqM, hqeq⟩ ↦ hr ▸ ⟨?_, Finset.mem_coe.mpr (P.eig_mem_spec a₀)⟩⟩
    rw [← P.not_orthogonal_apply_iff]
    exact fun horth ↦ not_isModel_of_mem_orthogonal hpM hqM (by simpa [a₀, hqeq] using horth) hM.1
  rw [hptr, Set.ncard_singleton]

/-- **Theorem (`thm:sharp-implies-ks`, §15.1)**: If `V` is a nontrivial `n`-dimensional PBA and
`M` is a model of `inducedTheory g` (for surjective `g`) making every observable sharp, then `V`
has the KS-property. -/
theorem hasKSProperty_of_forall_sharp {n : ℕ} (hV : IsNontrivialNDim V n) {g : U → V}
    (hg : Function.Surjective g) {M : Set U} (hM : IsModel M (inducedTheory g))
    (hsharp : ∀ P : Observable V, (modelPointerSet g M P).ncard = 1) : HasKSProperty V := by
  classical
  have hNDim := hV.isNDimPBA
  have hA := hNDim.atomic
  let obsOf : ∀ {E : Set V}, IsFrame V E → Observable V :=
    fun hE ↦ Classical.choose (exists_observable_of_frame hNDim hE)
  have hobsOf_frame : ∀ {E : Set V} (hE : IsFrame V E), ((obsOf hE).frame : Set V) = E :=
    fun hE ↦ Classical.choose_spec (exists_observable_of_frame hNDim hE)
  have hout_eq_one : ∀ {E : Set V} (hE : IsFrame V E), (Outloc g M (obsOf hE)).ncard = 1 :=
    fun hE ↦ (modelPointerSet_ncard_eq_outloc_ncard hA hg hM (obsOf hE)).symm.trans
      (hsharp (obsOf hE))
  have hclaim : ∀ {E E' : Set V} (hE : IsFrame V E) (hE' : IsFrame V E') {a : V},
      a ∈ Outloc g M (obsOf hE) → a ∈ E' → a ∈ Outloc g M (obsOf hE') := by
    intro E E' hE hE' a haE haE'
    by_contra ha_not
    have haF' : a ∈ ((obsOf hE').frame : Set V) := (hobsOf_frame hE').symm ▸ haE'
    rw [mem_outloc_iff] at ha_not; push Not at ha_not
    obtain ⟨F, _, ⟨q, hqM, hqeq⟩, horth⟩ := ha_not haF'
    obtain ⟨r, hr⟩ := hg aᶜ
    have hrM : r ∈ M := by
      rw [← clusterStar_of_isModel hM]
      exact mem_clusterStar_iff.mpr
        ⟨q, hqM, hr.symm ▸ hqeq.symm ▸ le_compl_of_orthogonal horth.symm⟩
    let a₀ : (obsOf hE).frame := ⟨a, Finset.mem_coe.mp haE.1⟩
    have hcompl_eq : (obsOf hE).apply ({(obsOf hE).eig a₀}ᶜ) = aᶜ := by
      rw [(obsOf hE).apply_compl hA, (obsOf hE).apply_singleton_eig]
    have hnorth := haE.2 ({(obsOf hE).eig a₀}ᶜ) (MeasurableSet.singleton _).compl
      ⟨r, hrM, hr.trans hcompl_eq.symm⟩
    rw [hcompl_eq] at hnorth
    exact hnorth (orthogonal_compl_self a).symm
  let f : {a : V // IsAtom a} → Bool :=
    fun a ↦ if ∃ (E : Set V) (hE : IsFrame V E), a.1 ∈ Outloc g M (obsOf hE) then true else false
  refine hasKSProperty_iff.mpr ⟨f, isKSFunction_iff.mpr fun E hE ↦ ?_⟩
  obtain ⟨a₀, ha₀_eq⟩ := Set.ncard_eq_one.mp (hout_eq_one hE)
  have ha₀_out : a₀ ∈ Outloc g M (obsOf hE) := ha₀_eq ▸ Set.mem_singleton a₀
  have ha₀E : a₀ ∈ E := (hobsOf_frame hE) ▸ ha₀_out.1
  have hfa₀ : f ⟨a₀, hE.isAtom ha₀E⟩ = true :=
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨E, hE, ha₀_out⟩ h
  refine ⟨⟨a₀, hE.isAtom ha₀E⟩, ⟨ha₀E, hfa₀⟩, fun b ⟨hbE, hfb⟩ ↦ ?_⟩
  have hex : ∃ (E' : Set V) (hE' : IsFrame V E'), b.1 ∈ Outloc g M (obsOf hE') := by
    by_contra hno
    exact Bool.false_ne_true ((ite_eq_right_iff.mpr fun h ↦ absurd h hno).symm.trans hfb)
  obtain ⟨E', hE', hbE'⟩ := hex
  exact Subtype.ext (Set.mem_singleton_iff.mp (ha₀_eq ▸ hclaim hE' hE hbE' hbE))

/-- **Theorem (`thm:dispfree`, §15.1)**: For a nontrivial `n`-dimensional PBA `V` and surjective
`g : U → V`, the following are equivalent:
1. `V` has the KS-property (`HasKSProperty V`),
2. `inducedTheory g` admits a dispersion-free model,
3. `V` admits a two-valued homomorphism (`Nonempty (TwoValuedHom V)`). -/
theorem tfae_ksProperty_dispersionFree_twoValuedHom {n : ℕ} (hV : IsNontrivialNDim V n)
    {g : U → V} (hg : Function.Surjective g) :
    List.TFAE
      [ HasKSProperty V,
        ∃ M : Set U, IsDispersionFree V g M,
        Nonempty (TwoValuedHom V) ] := by
  classical
  have hNDim := hV.isNDimPBA
  tfae_have 1 → 2 := fun hKS ↦
    (hasKSProperty_iff_exists_model_inter_preFrame hNDim hg).mp hKS
  tfae_have 2 → 3 := by
    rintro ⟨M, hM⟩
    let h : V → Bool := fun x ↦ if ∃ p ∈ M, g p = x then true else false
    refine ⟨TwoValuedHom.ofComponentHom h fun B hB ↦ ?_⟩
    obtain ⟨E, hE, hBsub⟩ := exists_frame_subset_frameComponent hNDim hB
    let Bmax := frameComponent hNDim hE
    have hBmax : Bmax ∈ components := frameComponent_mem hNDim hE
    obtain ⟨F, hF, hFg⟩ := exists_preFrame_of_frame hg hE
    obtain ⟨p₀, hp₀⟩ := Set.ncard_eq_one.mp (hM.2 F hF)
    have hp₀M : p₀ ∈ M := (hp₀ ▸ Set.mem_singleton p₀ : p₀ ∈ M ∩ F).1
    have ha₀E : g p₀ ∈ E := hFg ▸ Set.mem_image_of_mem g (hp₀ ▸ Set.mem_singleton p₀ : p₀ ∈ M ∩ F).2
    obtain ⟨ha₀B, ha₀At⟩ := (frameComponent_atom_iff hNDim hE (g p₀)).mpr ha₀E
    have hh_iff : ∀ x ∈ Bmax, h x = true ↔ g p₀ ≤ x := fun x hx ↦ by
      refine ⟨fun hxtrue ↦ ?_, fun hle ↦ ?_⟩
      · have hex : ∃ q ∈ M, g q = x := by
          by_contra hno
          exact Bool.false_ne_true
            ((ite_eq_right_iff.mpr fun h' ↦ absurd h' hno).symm.trans hxtrue)
        obtain ⟨q, hqM, hqx⟩ := hex
        rcases bool_isAtom_le_or_le_compl (boolAlg Bmax hBmax) ha₀At ⟨x, hx⟩ with hle | hlec
        · exact (coe_le_coe hBmax).mp hle
        · exfalso
          have hleV : g p₀ ≤ xᶜ := by
            rw [compl_eq_component_compl hBmax hx]; exact (coe_le_coe hBmax).mp hlec
          exact not_isModel_of_mem_orthogonal hp₀M hqM
            (orthogonal_iff.mpr (hqx.symm ▸ hleV)) hM.1
      · obtain ⟨q, hq⟩ := hg x
        have hqM : q ∈ M := by
          rw [← clusterStar_of_isModel hM.1]
          exact mem_clusterStar_iff.mpr ⟨p₀, hp₀M, hq.symm ▸ hle⟩
        exact ite_eq_left_iff.mpr fun hno ↦ absurd ⟨q, hqM, hq⟩ hno
    let _ := boolAlg B hB
    let φ : BoundedLatticeHom B Bool :=
      { toFun := fun x ↦ if g p₀ ≤ (x : V) then true else false
        map_sup' := fun x y ↦ by
          have hiff : g p₀ ≤ ((x ⊔ y : B) : V) ↔ g p₀ ≤ x.1 ∨ g p₀ ≤ y.1 := by
            rw [coe_sup_of_subset hB hBmax hBsub x y, ← coe_le_coe hBmax (x := ⟨g p₀, ha₀B⟩),
              bool_isAtom_le_sup_iff (boolAlg Bmax hBmax) ha₀At,
              coe_le_coe hBmax, coe_le_coe hBmax]
          by_cases hx : g p₀ ≤ x.1 <;> by_cases hy : g p₀ ≤ y.1 <;> simp [hiff, hx, hy]
        map_inf' := fun x y ↦ by
          have hiff : g p₀ ≤ ((x ⊓ y : B) : V) ↔ g p₀ ≤ x.1 ∧ g p₀ ≤ y.1 := by
            rw [coe_inf_of_subset hB hBmax hBsub x y, ← coe_le_coe hBmax (x := ⟨g p₀, ha₀B⟩)]
            let _ := boolAlg Bmax hBmax
            rw [le_inf_iff, coe_le_coe hBmax, coe_le_coe hBmax]
          by_cases hx : g p₀ ≤ x.1 <;> by_cases hy : g p₀ ≤ y.1 <;> simp [hiff, hx, hy]
        map_top' := by
          change (if g p₀ ≤ ((⊤ : B) : V) then true else false) = true; rw [coe_top hB]; simp
        map_bot' := by
          change (if g p₀ ≤ ((⊥ : B) : V) then true else false) = false; rw [coe_bot hB]
          exact ite_eq_right_iff.mpr fun hle ↦ absurd (le_bot_iff.mp hle) (hE.isAtom ha₀E).ne_bot }
    refine ⟨φ, fun x ↦ ?_⟩
    have hx_iff := hh_iff x.1 (hBsub x.2)
    cases hfx : h x.1
    · rw [hfx] at hx_iff
      exact ite_eq_right_iff.mpr fun hle ↦ absurd (hx_iff.mpr hle) Bool.false_ne_true
    · rw [hfx] at hx_iff
      exact ite_eq_left_iff.mpr fun hle ↦ absurd (hx_iff.mp rfl) hle
  tfae_have 3 → 1 := by
    rintro ⟨φ⟩
    refine hasKSProperty_iff.mpr ⟨fun a ↦ φ a.1, isKSFunction_iff.mpr fun E hE ↦ ?_⟩
    let B := frameComponent hNDim hE
    have hB : B ∈ components := frameComponent_mem hNDim hE
    let _ := boolAlg B hB
    let _ : Fintype E := (frame_finite hNDim hE).fintype
    have htop_eq := exists_finset_atoms_sup_eq hNDim hE (top_mem hB)
    dsimp only at htop_eq
    have hfilt : @Finset.filter E (fun a ↦ a.1 ≤ (⊤ : V)) (Classical.decPred _) Finset.univ =
        Finset.univ := by ext a; simp
    rw [hfilt] at htop_eq
    have hsup_top : Finset.univ.sup
        (fun a : E ↦ (⟨a.1, subset_frameComponent hNDim hE a.2⟩ : B)) = ⊤ :=
      htop_eq.symm.trans (Subtype.ext (coe_top hB).symm)
    have hmap_top : (Finset.univ.sup fun a : E ↦ φ a.1) = true := by
      have h1 := congrArg (φ.componentHom hB) hsup_top
      rw [TopHomClass.map_top, map_finset_sup] at h1
      simpa [Function.comp_def, TwoValuedHom.componentHom_apply] using h1
    have hex : ∃ a : E, φ a.1 = true := by
      by_contra hno; push Not at hno
      have hbot : (Finset.univ.sup fun a : E ↦ φ a.1) = false :=
        le_bot_iff.mp (Finset.sup_le fun a _ ↦ le_of_eq (Bool.eq_false_iff.mpr (hno a)))
      exact Bool.false_ne_true (hbot.symm.trans hmap_top)
    obtain ⟨a₀, ha₀⟩ := hex
    refine ⟨⟨a₀.1, hE.isAtom a₀.2⟩, ⟨a₀.2, ha₀⟩, fun b ⟨hbE, hfb⟩ ↦ ?_⟩
    by_contra hne
    have hbot := φ.map_orthogonal (hE.orthogonal hbE a₀.2 (fun h ↦ hne (Subtype.ext h)))
    rw [hfb, ha₀] at hbot; exact Bool.noConfusion hbot
  tfae_finish

end DispersionFreeModels

end Papers.arxiv_2608_09262
