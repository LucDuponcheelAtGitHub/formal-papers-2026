module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kowalski, Katarzyna Słomczyńska,
   "A generic construction of free algebras in varieties of Hilbert algebras and Brouwerian
   semilattices", arXiv:2607.18852v1, https://arxiv.org/abs/2607.18852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18852.Defs
public import Papers.arxiv_2607_18852.SubtractiveOrderable
public import Papers.arxiv_2607_18852.MastingAndPure
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.FreeExtension

import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Meet Elimination, Jónsson's Lemma, and Subvariety Lattice Embeddings (`arXiv:2607.18852v1`)

Formalization of Section 3 (`H(t)`, `lem:f-charact`, `thm:subvariety-isom`, Jónsson's lemma) and
Section 7 zero-expanded analogues (`Λ(Bo) ↪ Λ(Ho)`) of Kowalski and Słomczyńska, *A generic
construction of free algebras in varieties of Hilbert algebras and Brouwerian semilattices*
(`arXiv:2607.18852v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `elimMeetList`, `elimMeetList_realize_iff`, `elimMeetZeroList`, `elimMeetZeroList_realize_iff`
- `jonsson_si_mem_sup_of_cd`
- `reductEqs`, `subvarietyEmbedBrHi`, `lem_f_charact`, `thm_subvariety_isom`
- `reductZeroEqs`, `subvarietyEmbedBoHo`, `lem_f_charact_zero`, `thm_subvariety_isom_zero`

## Source correspondence

Companion to `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`), Section 3 and Section 7 (`sec:zero`).
-/

public section

universe u v w w'

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice HilbertFilter HilbertCongruence)

/-! ### 1. Meet Elimination `H(t)` (`elimMeetList`, `elimMeetZeroList`) -/

section MeetElimination

private def listInf {B : Type*} [SemilatticeInf B] [OrderTop B] : List B → B
  | [] => ⊤ | x :: xs => x ⊓ listInf xs

private lemma listInf_append {B : Type*} [SemilatticeInf B] [OrderTop B] (L₁ L₂ : List B) :
    listInf (L₁ ++ L₂) = listInf L₁ ⊓ listInf L₂ := by induction L₁ <;> simp [*, listInf, inf_assoc]

private lemma listInf_eq_top_iff {B : Type*} [SemilatticeInf B] [OrderTop B] (L : List B) :
    listInf L = ⊤ ↔ ∀ x ∈ L, x = ⊤ := by induction L <;> simp [*, listInf, inf_eq_top_iff]

private lemma himp_listInf {B : Type*} [BrouwerianSemilattice B] (x : B) (L : List B) :
    x ⇨ listInf L = listInf (L.map (x ⇨ ·)) := by
  induction L <;> simp [*, listInf, BrouwerianSemilattice.himp_top,
    BrouwerianSemilattice.himp_inf_distrib]

private lemma realize_foldrImpTerm_of {L_H L_B : Language.{0, 0}} {α : Type*} {B : Type w}
    (sH : L_H.Structure B) (sB : L_B.Structure B) [BrouwerianSemilattice B]
    (impH : L_H.Term α → L_H.Term α → L_H.Term α) (reductT : L_H.Term α → L_B.Term α)
    (himp : ∀ a b : L_H.Term α, ∀ v : α → B, @Term.realize _ B sH _ v (impH a b) =
      @Term.realize _ B sH _ v a ⇨ @Term.realize _ B sH _ v b)
    (hred : ∀ h : L_H.Term α, ∀ v : α → B,
      @Term.realize _ B sH _ v h = @Term.realize _ B sB _ v (reductT h))
    (L : List (L_H.Term α)) (u : L_H.Term α) (v : α → B) :
    @Term.realize _ B sH _ v (foldrImpTerm impH L u) =
      listInf (L.map fun h ↦ @Term.realize _ B sB _ v (reductT h)) ⇨
        @Term.realize _ B sB _ v (reductT u) := by
  induction L with
  | nil => simp [listInf, BrouwerianSemilattice.top_himp, hred]
  | cons h tl ih =>
    rw [foldrImpTerm_cons, List.map_cons, listInf, himp, ih, hred h v,
      BrouwerianSemilattice.inf_himp]

/-- Meet-elimination translation `H(t)` sending a Brouwerian term to a list of Hilbert terms
such that `Br ⊨ (t = 1 ↔ ⋀_{h ∈ H(t)} h = 1)`. -/
def elimMeetList {α : Type*} : brouwerianLanguage.Term α → List (hilbertLanguage.Term α)
  | .var a => [.var a]
  | .func f ts => match f with
    | .one => [hilbertOneTerm]
    | .inf => elimMeetList (ts 0) ++ elimMeetList (ts 1)
    | .imp => (elimMeetList (ts 1)).map (foldrImpTerm hilbertImpTerm (elimMeetList (ts 0)))

@[simp] theorem elimMeetList_var {α : Type*} (a : α) : elimMeetList (.var a) = [.var a] := by rfl
@[simp] theorem elimMeetList_one {α : Type*} :
    elimMeetList (brouwerianOneTerm : brouwerianLanguage.Term α) = [hilbertOneTerm] := by
  rw [brouwerianOneTerm_def]; rfl
@[simp] theorem elimMeetList_inf {α : Type*} (t₁ t₂ : brouwerianLanguage.Term α) :
    elimMeetList (brouwerianInfTerm t₁ t₂) = elimMeetList t₁ ++ elimMeetList t₂ := by
  rw [brouwerianInfTerm_def]; rfl
@[simp] theorem elimMeetList_imp {α : Type*} (t₁ t₂ : brouwerianLanguage.Term α) :
    elimMeetList (brouwerianImpTerm t₁ t₂) =
      (elimMeetList t₂).map (foldrImpTerm hilbertImpTerm (elimMeetList t₁)) := by
  rw [brouwerianImpTerm_def]; rfl

private lemma realize_eq_listInf_elimMeetList {α : Type*} {B : Type w} [BrouwerianSemilattice B]
    (t : brouwerianLanguage.Term α) (v : α → B) :
    @Term.realize brouwerianLanguage B (brouwerianStructure B) α v t =
      listInf ((elimMeetList t).map fun h ↦ @Term.realize brouwerianLanguage B
        (brouwerianStructure B) α v (reductHilbertTerm h)) := by
  let _ := brouwerianStructure B; let _ := brouwerianHilbertReductStr B
  have hred := brouwerianHilbertReductStr_eq_hilbertStructure B
  induction t with
  | var a => rw [elimMeetList, List.map_singleton, listInf, listInf, inf_top_eq,
      ← realize_reductHilbertTerm (.var a) v]; rfl
  | @func n f ts ih => match n, f with
    | 0, .one =>
      let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
      rw [elimMeetList, List.map_singleton, listInf, listInf, inf_top_eq,
        ← realize_reductHilbertTerm hilbertOneTerm v, hred, realize_hilbertOneTerm]
      exact CompatibleBrouwerian.funMap_one _
    | 2, .inf =>
      rw [elimMeetList, List.map_append, listInf_append, ← ih 0, ← ih 1]
      exact CompatibleBrouwerian.funMap_inf _
    | 2, .imp =>
      refine (CompatibleBrouwerian.funMap_imp _).trans ?_
      rw [ih 0, ih 1, elimMeetList, List.map_map, himp_listInf, List.map_map]
      refine congrArg listInf (List.map_congr_left fun u _ ↦ ?_); dsimp only [Function.comp_def]
      rw [← realize_reductHilbertTerm (foldrImpTerm hilbertImpTerm (elimMeetList (ts 0)) u) v]
      exact (realize_foldrImpTerm_of (brouwerianHilbertReductStr B) (brouwerianStructure B)
        hilbertImpTerm reductHilbertTerm (fun a b w ↦ by rw [hilbertImpTerm_def]
                                                         exact Term.realize_functions_apply₂)
        (fun h w ↦ realize_reductHilbertTerm h w) (elimMeetList (ts 0)) u v).symm

/-- Over any Brouwerian semilattice, `t = 1` iff every `h ∈ elimMeetList t` evaluates to `⊤`. -/
theorem elimMeetList_realize_iff {α : Type*} {B : Type w} [BrouwerianSemilattice B]
    (t : brouwerianLanguage.Term α) (v : α → B) :
    (∀ h ∈ elimMeetList t, @Term.realize brouwerianLanguage B (brouwerianStructure B) α v
        (reductHilbertTerm h) = ⊤) ↔
      @Term.realize brouwerianLanguage B (brouwerianStructure B) α v t = ⊤ := by
  let _ := brouwerianStructure B; rw [realize_eq_listInf_elimMeetList t v, listInf_eq_top_iff]
  simp

private lemma exists_brouwerian_term_of_hilbert {α : Type*} (h : hilbertLanguage.Term α) :
    ∃ t : brouwerianLanguage.Term α, elimMeetList t = [h] ∧
      ∀ {B : Type w} [brouwerianLanguage.Structure B] (v : α → B),
        t.realize v = @Term.realize _ B (brouwerianHilbertReductStr B) _ v h := by
  induction h with
  | var a => exact ⟨.var a, rfl, fun _ ↦ rfl⟩
  | @func n f ts ih => match n, f with
    | 0, .one =>
      rw [show Term.func (L := hilbertLanguage) HilbertOp.one ts = hilbertOneTerm from by
        rw [hilbertOneTerm_def]; congr 1; exact Subsingleton.elim _ _]
      refine ⟨brouwerianOneTerm, elimMeetList_one, fun v ↦ ?_⟩
      rw [brouwerianOneTerm_def, hilbertOneTerm_def]
      exact congrArg (Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one)
        (Subsingleton.elim _ _)
    | 2, .imp =>
      rw [show Term.func (L := hilbertLanguage) HilbertOp.imp ts =
          hilbertImpTerm (ts 0) (ts 1) from by
        rw [hilbertImpTerm_def]; congr 1; funext i; fin_cases i <;> rfl]
      obtain ⟨t₀, he₀, hb₀⟩ := ih 0; obtain ⟨t₁, he₁, hb₁⟩ := ih 1
      refine ⟨brouwerianImpTerm t₀ t₁, by simp [he₀, he₁], fun v ↦ ?_⟩
      rw [brouwerianImpTerm_def, hilbertImpTerm_def]
      exact congrArg (Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp)
        (funext fun i ↦ by fin_cases i; exacts [hb₀ v, hb₁ v])

/-- Zero-expanded meet-elimination translation `H_0(t)` for `brouwerianZeroLanguage`. -/
def elimMeetZeroList {α : Type*} :
    brouwerianZeroLanguage.Term α → List (hilbertZeroLanguage.Term α)
  | .var a => [.var a]
  | .func f ts => match f with
    | .one => [hilbertZeroOneTerm] | .zero => [hilbertZeroTerm]
    | .inf => elimMeetZeroList (ts 0) ++ elimMeetZeroList (ts 1)
    | .imp => (elimMeetZeroList (ts 1)).map
        (foldrImpTerm hilbertZeroImpTerm (elimMeetZeroList (ts 0)))

@[simp] theorem elimMeetZeroList_var {α : Type*} (a : α) :
    elimMeetZeroList (.var a) = [.var a] := by rfl
@[simp] theorem elimMeetZeroList_one {α : Type*} :
    elimMeetZeroList (brouwerianZeroOneTerm : brouwerianZeroLanguage.Term α) =
      [hilbertZeroOneTerm] := by rw [brouwerianZeroOneTerm_def]; rfl
@[simp] theorem elimMeetZeroList_zero {α : Type*} :
    elimMeetZeroList (brouwerianZeroTerm : brouwerianZeroLanguage.Term α) =
      [hilbertZeroTerm] := by rw [brouwerianZeroTerm_def]; rfl
@[simp] theorem elimMeetZeroList_inf {α : Type*} (t₁ t₂ : brouwerianZeroLanguage.Term α) :
    elimMeetZeroList (brouwerianZeroInfTerm t₁ t₂) =
      elimMeetZeroList t₁ ++ elimMeetZeroList t₂ := by rw [brouwerianZeroInfTerm_def]; rfl
@[simp] theorem elimMeetZeroList_imp {α : Type*} (t₁ t₂ : brouwerianZeroLanguage.Term α) :
    elimMeetZeroList (brouwerianZeroImpTerm t₁ t₂) =
      (elimMeetZeroList t₂).map (foldrImpTerm hilbertZeroImpTerm (elimMeetZeroList t₁)) := by
  rw [brouwerianZeroImpTerm_def]; rfl

private lemma realize_eq_listInf_elimMeetZeroList {α : Type*} {B : Type w}
    [BrouwerianSemilattice B] [Bot B] (t : brouwerianZeroLanguage.Term α) (v : α → B) :
    @Term.realize brouwerianZeroLanguage B (brouwerianZeroStructure B) α v t =
      listInf ((elimMeetZeroList t).map fun h ↦ @Term.realize brouwerianZeroLanguage B
        (brouwerianZeroStructure B) α v (reductHilbertZeroTerm h)) := by
  let _ := brouwerianZeroStructure B; let _ := brouwerianZeroHilbertReductStr B
  have hred := brouwerianZeroHilbertReductStr_eq_hilbertZeroStructure B
  induction t with
  | var a => rw [elimMeetZeroList, List.map_singleton, listInf, listInf, inf_top_eq,
      ← realize_reductHilbertZeroTerm (.var a) v]; rfl
  | @func n f ts ih => match n, f with
    | 0, .one =>
      let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
      rw [elimMeetZeroList, List.map_singleton, listInf, listInf, inf_top_eq,
        ← realize_reductHilbertZeroTerm hilbertZeroOneTerm v, hred, realize_hilbertZeroOneTerm]
      exact CompatibleBrouwerianZero.funMap_one _
    | 0, .zero =>
      let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
      rw [elimMeetZeroList, List.map_singleton, listInf, listInf, inf_top_eq,
        ← realize_reductHilbertZeroTerm hilbertZeroTerm v, hred, realize_hilbertZeroTerm]
      exact CompatibleBrouwerianZero.funMap_zero _
    | 2, .inf =>
      rw [elimMeetZeroList, List.map_append, listInf_append, ← ih 0, ← ih 1]
      exact CompatibleBrouwerianZero.funMap_inf _
    | 2, .imp =>
      refine (CompatibleBrouwerianZero.funMap_imp _).trans ?_
      rw [ih 0, ih 1, elimMeetZeroList, List.map_map, himp_listInf, List.map_map]
      refine congrArg listInf (List.map_congr_left fun u _ ↦ ?_); dsimp only [Function.comp_def]
      rw [← realize_reductHilbertZeroTerm
        (foldrImpTerm hilbertZeroImpTerm (elimMeetZeroList (ts 0)) u) v]
      exact (realize_foldrImpTerm_of (brouwerianZeroHilbertReductStr B) (brouwerianZeroStructure B)
        hilbertZeroImpTerm reductHilbertZeroTerm
        (fun _ _ _ ↦ by rw [hilbertZeroImpTerm_def]; exact Term.realize_functions_apply₂)
        (fun h w ↦ realize_reductHilbertZeroTerm h w) (elimMeetZeroList (ts 0)) u v).symm

/-- Over any `B ∈ varBo`, `t = 1` iff every `h ∈ elimMeetZeroList t` evaluates to `⊤`. -/
theorem elimMeetZeroList_realize_iff {α : Type*} {B : Type w} [BrouwerianSemilattice B] [Bot B]
    (t : brouwerianZeroLanguage.Term α) (v : α → B) :
    (∀ h ∈ elimMeetZeroList t, @Term.realize brouwerianZeroLanguage B
        (brouwerianZeroStructure B) α v (reductHilbertZeroTerm h) = ⊤) ↔
      @Term.realize brouwerianZeroLanguage B (brouwerianZeroStructure B) α v t = ⊤ := by
  let _ := brouwerianZeroStructure B
  rw [realize_eq_listInf_elimMeetZeroList t v, listInf_eq_top_iff]; simp

private lemma exists_brouwerianZero_term_of_hilbertZero {α : Type*}
    (h : hilbertZeroLanguage.Term α) :
    ∃ t : brouwerianZeroLanguage.Term α, elimMeetZeroList t = [h] ∧
      ∀ {B : Type w} [brouwerianZeroLanguage.Structure B] (v : α → B),
        t.realize v = @Term.realize _ B (brouwerianZeroHilbertReductStr B) _ v h := by
  induction h with
  | var a => exact ⟨.var a, rfl, fun _ ↦ rfl⟩
  | @func n f ts ih => match n, f with
    | 0, .one =>
      rw [show Term.func (L := hilbertZeroLanguage) HilbertZeroOp.one ts =
          hilbertZeroOneTerm from by
        rw [hilbertZeroOneTerm_def]; congr 1; exact Subsingleton.elim _ _]
      refine ⟨brouwerianZeroOneTerm, elimMeetZeroList_one, fun v ↦ ?_⟩
      rw [brouwerianZeroOneTerm_def, hilbertZeroOneTerm_def]
      exact congrArg (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one)
        (Subsingleton.elim _ _)
    | 0, .zero =>
      rw [show Term.func (L := hilbertZeroLanguage) HilbertZeroOp.zero ts =
          hilbertZeroTerm from by
        rw [hilbertZeroTerm_def]; congr 1; exact Subsingleton.elim _ _]
      refine ⟨brouwerianZeroTerm, elimMeetZeroList_zero, fun v ↦ ?_⟩
      rw [brouwerianZeroTerm_def, hilbertZeroTerm_def]
      exact congrArg (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero)
        (Subsingleton.elim _ _)
    | 2, .imp =>
      rw [show Term.func (L := hilbertZeroLanguage) HilbertZeroOp.imp ts =
          hilbertZeroImpTerm (ts 0) (ts 1) from by
        rw [hilbertZeroImpTerm_def]; congr 1; funext i; fin_cases i <;> rfl]
      obtain ⟨t₀, he₀, hb₀⟩ := ih 0; obtain ⟨t₁, he₁, hb₁⟩ := ih 1
      refine ⟨brouwerianZeroImpTerm t₀ t₁, by simp [he₀, he₁], fun v ↦ ?_⟩
      rw [brouwerianZeroImpTerm_def, hilbertZeroImpTerm_def]
      exact congrArg (Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp)
        (funext fun i ↦ by fin_cases i; exacts [hb₀ v, hb₁ v])

end MeetElimination

/-! ### 4. Jónsson's Lemma for Congruence-Distributive Varieties -/

section Jonsson

private lemma isPrime_of_isCompletelyMeetIrred_distrib {α : Type*} [CompleteLattice α]
    [IsDistribLattice α] {θ : α} (hθ : IsCompletelyMeetIrred θ) (a b : α) (hab : a ⊓ b ≤ θ) :
    a ≤ θ ∨ b ≤ θ := by
  by_contra hno; push Not at hno
  have hs (x : α) (hx : ¬ x ≤ θ) : sInf {c : α | θ < c} ≤ θ ⊔ x :=
    sInf_le (lt_of_le_of_ne le_sup_left fun h ↦ hx (le_sup_right.trans_eq h.symm))
  exact (isCompletelyMeetIrred_iff_lt_sInf.mp hθ).not_ge
    ((le_inf (hs a hno.1) (hs b hno.2)).trans ((IsDistribLattice.le_sup_inf θ a b).trans
      (sup_le le_rfl hab)))

/-- **Jónsson's Lemma** for congruence-distributive variety joins: if `W₁`, `W₂` are varieties
and `classHSP (W₁ ∪ W₂)` is congruence-distributive, then every subdirectly irreducible member of
`classHSP (W₁ ∪ W₂)` already lies in `W₁ ∪ W₂`. -/
theorem jonsson_si_mem_sup_of_cd {L : Language.{u, v}} [L.IsAlgebraic]
    {W₁ W₂ : Set (Bundled.{max u w} L.Structure)}
    (hW₁ : IsEquationalVariety W₁) (hW₂ : IsEquationalVariety W₂)
    (hCD : IsCongruenceDistributiveClass (classHSP (W₁ ∪ W₂)))
    {D : Bundled.{max u w} L.Structure} (hD : D ∈ classHSP (W₁ ∪ W₂))
    (hSI : IsSubdirectlyIrreducible L D) : D ∈ W₁ ∪ W₂ := by
  obtain ⟨S₀, ⟨P₀, ⟨ι, A, hA, ⟨e₁⟩⟩, ⟨e₀⟩⟩, f, hf⟩ := hD
  have _ : IsDistribLattice (L.Congruence S₀) := isCongruenceDistributive_iff.mp
    (hCD S₀ (subset_classH _ (mem_classS_of_embedding ⟨ι, A, hA, ⟨e₁⟩⟩ e₀)))
  let e : S₀ ↪[L] ∀ i, A i := e₁.toEmbedding.comp e₀; let θ : L.Congruence S₀ := Congruence.ker f
  have eD : θ.Quotient ≃[L] D := Congruence.quotientKerEquivOfSurjective f hf
  have hθ : IsCompletelyMeetIrred θ :=
    Congruence.isSubdirectlyIrreducible_quotient_iff.mp (eD.isSubdirectlyIrreducible_iff.mpr hSI)
  let η : Set ι → L.Congruence S₀ := fun J ↦
    ⨅ j ∈ J, Congruence.ker ((Hom.proj L (fun i ↦ (A i : Type (max u w))) j).comp e.toHom)
  have hη_empty : η ∅ = ⊤ := by ext; simp [η]
  have hη_univ : η Set.univ = ⊥ := by
    ext x y; simp only [η, Set.mem_univ, iInf_pos, Congruence.iInf_rel, Congruence.ker_rel,
      Hom.comp_apply, Hom.proj_apply, Congruence.bot_rel]
    exact ⟨fun h ↦ e.injective (funext h), fun h i ↦ congrArg (fun p ↦ e p i) h⟩
  have hη_union (J₁ J₂ : Set ι) : η (J₁ ∪ J₂) = η J₁ ⊓ η J₂ := by
    ext; simp only [η, Set.mem_union, Congruence.inf_rel, Congruence.iInf_rel,
      Congruence.ker_rel, or_imp, forall_and]
  have hη_anti {J₁ J₂ : Set ι} (h : J₁ ⊆ J₂) : η J₂ ≤ η J₁ := fun x y hxy ↦ by
    simp only [η, Congruence.iInf_rel] at hxy ⊢; exact fun j hj ↦ hxy j (h hj)
  let F : Filter ι :=
    { sets := {J : Set ι | ¬ (η Jᶜ ≤ θ)}
      univ_sets := by change ¬ (η Set.univᶜ ≤ θ); simp [hη_empty, hθ.ne_top]
      sets_of_superset := fun hJ₁ hsub hle ↦
        hJ₁ ((hη_anti (Set.compl_subset_compl.mpr hsub)).trans hle)
      inter_sets := fun hJ₁ hJ₂ hle ↦ by
        rw [Set.compl_inter, hη_union] at hle
        exact (isPrime_of_isCompletelyMeetIrred_distrib hθ _ _ hle).elim hJ₁ hJ₂ }
  have hF_neBot : F.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    have hempty : (∅ : Set ι) ∈ F := hbot ▸ Filter.mem_bot
    change ¬ (η ∅ᶜ ≤ θ) at hempty; simp [hη_univ] at hempty
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  let ηU : L.Congruence S₀ := ⨆ J : {J : Set ι // J ∈ U}, η J.1
  have hηU_le_θ : ηU ≤ θ := iSup_le fun J ↦ by
    have hJc : J.1ᶜ ∉ F := fun h ↦ (Ultrafilter.compl_notMem_iff.mpr J.2) (hUF h)
    change ¬ ¬ (η (J.1ᶜ)ᶜ ≤ θ) at hJc; rwa [compl_compl, not_not] at hJc
  have hI_mem : {i : ι | A i ∈ W₁} ∈ U ∨ {i : ι | A i ∈ W₂} ∈ U := Ultrafilter.union_mem_iff.mp
    ((Set.eq_univ_of_forall fun i ↦ hA i : {i | A i ∈ W₁} ∪ {i | A i ∈ W₂} = Set.univ) ▸
      U.univ_mem)
  have hquot_mem (W : Set (Bundled.{max u w} L.Structure)) (hW : IsEquationalVariety W)
      (I : Set ι) (hIU : I ∈ U) (hIW : ∀ i ∈ I, A i ∈ W) : D ∈ W := by
    have hQ : Bundled.of (c := L.Structure) ηU.Quotient ∈ W := by
      rw [isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hW,
        mem_modelsFinEquations_iff]
      rintro ⟨n, t₁, t₂⟩ heq; rw [satisfiesEquation_iff]; intro v
      choose s hs using fun i ↦ ηU.quotMk_surjective (v i)
      rw [← show ηU.quotMk ∘ s = v from funext hs, ηU.realize_term_quotMk,
        ηU.realize_term_quotMk, ηU.quotMk_eq_iff]
      refine le_iSup (fun J : {J : Set ι // J ∈ U} ↦ η J.1) ⟨I, hIU⟩ ?_
      simp only [η, Congruence.iInf_rel, Congruence.ker_rel, Hom.comp_apply, Hom.proj_apply]
      intro i hi; let φi := (Hom.proj L (fun j ↦ (A j : Type (max u w))) i).comp e.toHom
      change φi (Term.realize s t₁) = φi (Term.realize s t₂)
      rw [← HomClass.realize_term φi, ← HomClass.realize_term φi]
      exact (satisfiesEquation_iff.mp (mem_finEquationalTheory_iff.mp heq _ (hIW i hi))) (φi ∘ s)
    exact (isEquationalVariety_iff_closed.mp hW).1 ⟨Bundled.of ηU.Quotient, hQ,
      eD.toHom.comp (ηU.lift θ.quotMk (hηU_le_θ.trans_eq θ.ker_quotMk.symm)),
      eD.surjective.comp ((Congruence.surjective_lift_iff _).mpr θ.quotMk_surjective)⟩
  exact hI_mem.elim (fun h ↦ Or.inl (hquot_mem W₁ hW₁ _ h fun _ hi ↦ hi))
    (fun h ↦ Or.inr (hquot_mem W₂ hW₂ _ h fun _ hi ↦ hi))

end Jonsson

/-! ### 5. Subvariety Lattice Embeddings (`lem:f-charact`, `thm:subvariety-isom`) -/

section SubvarietyEmbeddings

private lemma cep_quotient_bridge_of {L_B L_H : Language.{0, 0}} [L_H.IsAlgebraic]
    (toH : Bundled.{w} L_B.Structure → Bundled.{w} L_H.Structure)
    (toH_str : ∀ (M : Type w) [L_B.Structure M], L_H.Structure M)
    (htoh : ∀ B : Bundled.{w} L_B.Structure, toH B = ⟨B, @toH_str B B.str⟩)
    (B : Type w) (sB : L_B.Structure B) (sH_red sH_hi : L_H.Structure B) (hred : sH_red = sH_hi)
    (hcep : let _ := sH_hi; ∀ (S : L_H.Substructure B) (θS : L_H.Congruence S),
      ∃ θ : L_H.Congruence B, θ.restrict S = θS)
    (eCon : @Congruence L_H B sH_hi ≃o @Congruence L_B B sB)
    (heCon : ∀ θ x y, eCon θ x y ↔ θ x y)
    (hhom : ∀ (θB : @Congruence L_B B sB) (n : ℕ) (f : L_H.Functions n) (x : Fin n → B),
      let _ := sH_red; let _ := @toH_str (@Congruence.Quotient L_B B sB θB) _
      (@Congruence.quotMk L_B B sB θB) (Structure.funMap f x) =
        Structure.funMap f ((@Congruence.quotMk L_B B sB θB) ∘ x))
    (S : @Substructure L_H B sH_red)
    (θS : @Congruence L_H S (@Substructure.inducedStructure L_H B sH_red S)) :
    ∃ (θB : @Congruence L_B B sB) (θH : @Congruence L_H B sH_red),
      @Congruence.restrict L_H B sH_red θH S = θS ∧
      Nonempty (@Language.Equiv L_H (@Congruence.Quotient L_H B sH_red θH)
        (toH (Bundled.of (c := L_B.Structure) (@Congruence.Quotient L_B B sB θB))) _ _) := by
  let _ := sB; cases hred; obtain ⟨θ, hθ_res⟩ := hcep S θS; let θB := eCon θ
  let _ := sH_red; let _ := @toH_str (@Congruence.Quotient L_B B sB θB) _
  let homQ : @Hom L_H B (@Congruence.Quotient L_B B sB θB) sH_red _ :=
    ⟨@Congruence.quotMk L_B B sB θB, fun {n} f x ↦ hhom θB n f x, fun r _ ↦ isEmptyElim r⟩
  have hker : θ = Congruence.ker homQ := Congruence.ext fun x y ↦ (heCon θ x y).symm.trans <|
    by rw [Congruence.ker_rel]; exact (@Congruence.quotMk_eq_iff L_B B sB θB x y).symm
  exact ⟨θB, θ, hθ_res, ⟨(bundledEquivOfEq (htoh (Bundled.of (c := L_B.Structure)
    θB.Quotient)).symm).comp (hker ▸ Congruence.quotientKerEquivOfSurjective homQ
    θB.quotMk_surjective)⟩⟩

private lemma subvariety_charact_of {L_B L_H : Language.{0, 0}} [L_B.IsAlgebraic] [L_H.IsAlgebraic]
    {V_B : Set (Bundled.{w} L_B.Structure)} {V_H : Set (Bundled.{w} L_H.Structure)}
    (toH : Bundled.{w} L_B.Structure → Bundled.{w} L_H.Structure)
    (toH_str : ∀ (M : Type w) [L_B.Structure M], L_H.Structure M)
    (htoh : ∀ B : Bundled.{w} L_B.Structure, toH B = ⟨B, @toH_str B B.str⟩)
    (W : SubvarietyClass V_B) (embW : SubvarietyClass V_H) (eqs : Set L_H.FinEquation)
    (hAmod : ∀ A, A ∈ embW → A ∈ modelsFinEquations eqs) (hW_toH : ∀ {B}, B ∈ W → toH B ∈ embW)
    (impB : ∀ {α}, L_B.Term α → L_B.Term α → L_B.Term α)
    (impH : ∀ {α}, L_H.Term α → L_H.Term α → L_H.Term α) (oneH : ∀ {α}, L_H.Term α)
    (elim : ∀ {α}, L_B.Term α → List (L_H.Term α))
    (heqs : ∀ {n} {s t : L_B.Term (Fin n)} {h : L_H.Term (Fin n)},
      (⟨n, s, t⟩ : L_B.FinEquation) ∈ finEquationalTheory (W : Set _) →
      (h ∈ elim (impB s t) ∨ h ∈ elim (impB t s)) → (⟨n, h, oneH⟩ : L_H.FinEquation) ∈ eqs)
    (hlist : ∀ {n} {t₁ t₂ : L_B.Term (Fin n)} {h₁ h₂ : L_H.Term (Fin n)},
      elim t₁ = [h₁] → elim t₂ = [h₂] → impH h₁ h₂ ∈ elim (impB t₁ t₂))
    (hex : ∀ {n} (h : L_H.Term (Fin n)), ∃ t : L_B.Term (Fin n), elim t = [h] ∧
      ∀ (B : Type w) [L_B.Structure B] (v : Fin n → B),
        @Term.realize _ B _ _ v t = @Term.realize _ B (@toH_str B _) _ v h)
    (hsat : ∀ {A : Bundled.{w} L_H.Structure}, A ∈ embW → ∀ {n} (p q : L_H.Term (Fin n)),
      SatisfiesEquation A (impH p q) oneH → SatisfiesEquation A (impH q p) oneH →
      SatisfiesEquation A p q)
    (hpi : ∀ {ι : Type w} (B : ι → Bundled.{w} L_B.Structure),
      Nonempty (toH (Bundled.of (c := L_B.Structure) (∀ i, B i)) ≃[L_H] ∀ i, toH (B i)))
    (hcep : ∀ {B : Bundled.{w} L_B.Structure}, B ∈ W →
      ∀ (S : L_H.Substructure (toH B)) (θS : L_H.Congruence S),
        ∃ (θB : L_B.Congruence B) (θH : L_H.Congruence (toH B)), θH.restrict S = θS ∧
          Nonempty (θH.Quotient ≃[L_H] toH (Bundled.of (c := L_B.Structure) θB.Quotient))) :
    (embW : Set _) = classS (toH '' (W : Set _)) := by
  have hHSP : (embW : Set _) = classHSP (toH '' (W : Set _)) := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_) ?_
    · rw [← modelsFinEquations_finEquationalTheory_eq_classHSP, mem_modelsFinEquations_iff]
      rintro ⟨n, p, q⟩ hpq
      obtain ⟨sp, hlp, hp_b⟩ := hex p; obtain ⟨sq, hlq, hq_b⟩ := hex q
      have hred : (⟨n, sp, sq⟩ : L_B.FinEquation) ∈ finEquationalTheory (W : Set _) :=
        mem_finEquationalTheory_iff.mpr fun B hBW ↦ satisfiesEquation_iff.mpr fun v ↦ by
          let _ := B.str; have hsatB := mem_finEquationalTheory_iff.mp hpq (toH B) ⟨B, hBW, rfl⟩
          rw [htoh B] at hsatB
          exact (hp_b B v).trans ((satisfiesEquation_iff.mp hsatB v).trans (hq_b B v).symm)
      exact hsat hA p q
        (mem_modelsFinEquations_iff.mp (hAmod A hA) ⟨n, impH p q, oneH⟩
          (heqs hred (Or.inl (hlist hlp hlq))))
        (mem_modelsFinEquations_iff.mp (hAmod A hA) ⟨n, impH q p, oneH⟩
          (heqs hred (Or.inr (hlist hlq hlp))))
    · have hcl := isEquationalVariety_iff_closed.mp embW.isVariety
      exact classHSP_subset (fun _ ⟨_, hBW, hEq⟩ ↦ hEq ▸ hW_toH hBW) hcl.1 hcl.2.1 hcl.2.2
  refine hHSP.trans (Set.Subset.antisymm ?_
    ((classS_mono (subset_classP _)).trans (subset_classH _)))
  have hP_sub : classP (toH '' (W : Set _)) ⊆ classS (toH '' (W : Set _)) := by
    rintro D ⟨ι, A, hA, ⟨eD⟩⟩; choose B hBW hBA using hA
    have hPB := (isEquationalVariety_iff_closed.mp W.isVariety).2.2 (pi_mem_classP hBW)
    let e0 : (∀ i, A i) ≃[L_H] (∀ i, toH (B i)) :=
      ⟨Equiv.piCongrRight (fun i ↦ (bundledEquivOfEq (hBA i).symm).toEquiv),
        fun {_} fn xs ↦ funext fun i ↦
          (bundledEquivOfEq (hBA i).symm).map_fun fn (fun j ↦ xs j i), fun r _ ↦ isEmptyElim r⟩
    obtain ⟨ePi⟩ := hpi B
    exact mem_classS_of_embedding ⟨_, hPB, rfl⟩ ((ePi.symm.comp e0).toEmbedding.comp eD.toEmbedding)
  refine (classH_mono ((classS_mono hP_sub).trans (classS_idem _).subset)).trans ?_
  rintro A ⟨C, ⟨_, ⟨B, hBW, rfl⟩, ⟨emb⟩⟩, f, hf⟩
  let S : L_H.Substructure (toH B) := emb.toHom.range
  let f' : S →[L_H] A := f.comp emb.equivRange.symm.toHom
  obtain ⟨θB, θH, hθ_res, ⟨eQ⟩⟩ := hcep hBW S (Congruence.ker f')
  have heA : (θH.restrict S).Quotient ≃[L_H] A :=
    hθ_res ▸ Congruence.quotientKerEquivOfSurjective f' (hf.comp emb.equivRange.symm.surjective)
  exact mem_classS_of_embedding ⟨_, W.isVariety.quotient_mem hBW θB, rfl⟩
    (eQ.toEmbedding.comp ((S.map θH.quotMk).subtype.comp
      ((Congruence.secondIsoRange θH S).toEmbedding.comp heA.symm.toEmbedding)))

private lemma subvariety_embed_le_iff_of {L_B L_H : Language.{0, 0}}
    {V_B : Set (Bundled.{w} L_B.Structure)} {V_H : Set (Bundled.{w} L_H.Structure)}
    (toH : Bundled.{w} L_B.Structure → Bundled.{w} L_H.Structure)
    (emb : SubvarietyClass V_B → SubvarietyClass V_H)
    (hmem : ∀ W {B}, B ∈ V_B → (toH B ∈ emb W ↔ B ∈ W))
    (hchar : ∀ W, (emb W : Set _) = classS (toH '' (W : Set _)))
    {W₁ W₂ : SubvarietyClass V_B} : emb W₁ ≤ emb W₂ ↔ W₁ ≤ W₂ :=
  ⟨fun h _ hB ↦ (hmem W₂ (W₁.subset hB)).mp (h ((hmem W₁ (W₁.subset hB)).mpr hB)),
   fun h A hA ↦ by
     have h' : A ∈ (emb W₁ : Set _) := hA
     change A ∈ (emb W₂ : Set _); rw [hchar W₁] at h'; rw [hchar W₂]
     exact classS_mono (Set.image_mono h) h'⟩

private lemma subvariety_embed_inf_sup_of {L_B L_H : Language.{0, 0}}
    [L_B.IsAlgebraic] [L_H.IsAlgebraic]
    {V_B : Set (Bundled.{w} L_B.Structure)} {V_H : Set (Bundled.{w} L_H.Structure)}
    (hV_B : IsEquationalVariety V_B) (hV_H : IsEquationalVariety V_H)
    (hLF_H : IsLocallyFiniteClass V_H) (hCD_B : IsCongruenceDistributiveClass V_B)
    (toH : Bundled.{w} L_B.Structure → Bundled.{w} L_H.Structure)
    (emb : SubvarietyClass V_B → SubvarietyClass V_H)
    (hchar : ∀ W, (emb W : Set _) = classS (toH '' (W : Set _)))
    (hle : ∀ W₁ W₂, emb W₁ ≤ emb W₂ ↔ W₁ ≤ W₂)
    (hfree : ∀ A : Bundled.{w} L_H.Structure, A ∈ V_H → Finite A →
      ∃ FA : Bundled.{w} L_B.Structure,
        (∀ W : SubvarietyClass V_B, A ∈ classS (toH '' (W : Set _)) ↔ FA ∈ classS (W : Set _)) ∧
        (L_H.IsSubdirectlyIrreducible A → L_B.IsSubdirectlyIrreducible FA))
    (W₁ W₂ : SubvarietyClass V_B) :
    let _ := SubvarietyClass.lattice hV_B; let _ := SubvarietyClass.lattice hV_H
    emb (W₁ ⊓ W₂) = emb W₁ ⊓ emb W₂ ∧ emb (W₁ ⊔ W₂) = emb W₁ ⊔ emb W₂ := by
  let _ := SubvarietyClass.lattice hV_B; let _ := SubvarietyClass.lattice hV_H; constructor
  · refine le_antisymm (le_inf ((hle _ _).mpr inf_le_left) ((hle _ _).mpr inf_le_right))
      (subset_of_forall_finite_si_mem (emb W₁ ⊓ emb W₂).isVariety (emb (W₁ ⊓ W₂)).isVariety
        (hLF_H.mono (emb W₁ ⊓ emb W₂).subset) fun A ⟨hA₁, hA₂⟩ hAfin _ ↦ ?_)
    obtain ⟨FA, hFA, _⟩ := hfree A ((emb W₁).subset hA₁) hAfin
    have h1 : FA ∈ W₁ := (isEquationalVariety_iff_closed.mp W₁.isVariety).2.1
      ((hFA W₁).mp (by have : A ∈ (emb W₁ : Set _) := hA₁; rwa [← hchar W₁]))
    have h2 : FA ∈ W₂ := (isEquationalVariety_iff_closed.mp W₂.isVariety).2.1
      ((hFA W₂).mp (by have : A ∈ (emb W₂ : Set _) := hA₂; rwa [← hchar W₂]))
    change A ∈ (emb (W₁ ⊓ W₂) : Set _); rw [hchar (W₁ ⊓ W₂)]
    exact (hFA (W₁ ⊓ W₂)).mpr (subset_classS _ ⟨h1, h2⟩)
  · refine le_antisymm ?_ (sup_le ((hle _ _).mpr le_sup_left) ((hle _ _).mpr le_sup_right))
    refine subset_of_forall_finite_si_mem (emb (W₁ ⊔ W₂)).isVariety (emb W₁ ⊔ emb W₂).isVariety
      (hLF_H.mono (emb (W₁ ⊔ W₂)).subset) fun A hA hAfin hASI ↦ ?_
    obtain ⟨FA, hFA, hFASI⟩ := hfree A ((emb (W₁ ⊔ W₂)).subset hA) hAfin
    have hmem : FA ∈ classHSP (W₁.carrier ∪ W₂.carrier) :=
      (isEquationalVariety_iff_closed.mp (W₁ ⊔ W₂).isVariety).2.1 ((hFA (W₁ ⊔ W₂)).mp
        (by have : A ∈ (emb (W₁ ⊔ W₂) : Set _) := hA; rwa [← hchar (W₁ ⊔ W₂)]))
    have hCD : IsCongruenceDistributiveClass (classHSP (W₁.carrier ∪ W₂.carrier)) := fun M hM ↦
      hCD_B M (classHSP_subset (Set.union_subset W₁.subset W₂.subset)
        (isEquationalVariety_iff_closed.mp hV_B).1 (isEquationalVariety_iff_closed.mp hV_B).2.1
        (isEquationalVariety_iff_closed.mp hV_B).2.2 hM)
    rcases jonsson_si_mem_sup_of_cd W₁.isVariety W₂.isVariety hCD hmem (hFASI hASI) with h1 | h2
    · exact (le_sup_left : emb W₁ ≤ emb W₁ ⊔ emb W₂)
        (by change A ∈ (emb W₁ : Set _); rw [hchar W₁]; exact (hFA W₁).mpr (subset_classS _ h1))
    · exact (le_sup_right : emb W₂ ≤ emb W₁ ⊔ emb W₂)
        (by change A ∈ (emb W₂ : Set _); rw [hchar W₂]; exact (hFA W₂).mpr (subset_classS _ h2))

private lemma reduct_modelsFinEquations_iff_of {L_B L_H : Language.{0, 0}}
    {V_B : Set (Bundled.{w} L_B.Structure)} (W : SubvarietyClass V_B)
    (impB : ∀ {α}, L_B.Term α → L_B.Term α → L_B.Term α) (oneH : ∀ {α}, L_H.Term α)
    (elim : ∀ {α}, L_B.Term α → List (L_H.Term α)) (reductT : ∀ {α}, L_H.Term α → L_B.Term α)
    (eqs : Set L_H.FinEquation)
    (heqs : ∀ {n} (h r : L_H.Term (Fin n)), (⟨n, h, r⟩ : L_H.FinEquation) ∈ eqs ↔
      ∃ s t : L_B.Term (Fin n),
        (⟨n, s, t⟩ : L_B.FinEquation) ∈ finEquationalTheory (W : Set _) ∧ r = oneH ∧
        (h ∈ elim (impB s t) ∨ h ∈ elim (impB t s)))
    (B : Type w) (sB : L_B.Structure B) (sH : L_H.Structure B) [BrouwerianSemilattice B]
    (himpB : ∀ {n} (p q : L_B.Term (Fin n)) (v : Fin n → B), @Term.realize _ B sB _ v (impB p q) =
      @Term.realize _ B sB _ v p ⇨ @Term.realize _ B sB _ v q)
    (honeH : ∀ {n} (v : Fin n → B), @Term.realize _ B sH _ v oneH = ⊤)
    (hredT : ∀ {n} (h : L_H.Term (Fin n)) (v : Fin n → B),
      @Term.realize _ B sH _ v h = @Term.realize _ B sB _ v (reductT h))
    (helim : ∀ {n} (t : L_B.Term (Fin n)) (v : Fin n → B),
      (∀ h ∈ elim t, @Term.realize _ B sB _ v (reductT h) = ⊤) ↔ @Term.realize _ B sB _ v t = ⊤) :
    ({ α := B, str := sH } : Bundled.{w} L_H.Structure) ∈ modelsFinEquations eqs ↔
      ({ α := B, str := sB } : Bundled.{w} L_B.Structure) ∈ W := by
  let _ := sB; let _ := sH
  rw [SubvarietyClass.mem_iff,
    isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp W.isVariety,
    mem_modelsFinEquations_iff, mem_modelsFinEquations_iff]
  refine ⟨fun hmod ⟨n, s, t⟩ heq ↦ satisfiesEquation_iff.mpr fun (v : Fin n → B) ↦ ?_,
    fun hBW ⟨n, h, r⟩ heq ↦ ?_⟩
  · have hsat (p q : L_B.Term (Fin n))
        (hpq : (⟨n, p, q⟩ : L_B.FinEquation) ∈ finEquationalTheory (W : Set _)) :
        p.realize v ≤ q.realize v := by
      rw [← BrouwerianSemilattice.himp_eq_top_iff, ← himpB p q v, ← helim]; intro h hh
      have h1 :=
        satisfiesEquation_iff.mp (hmod _ ((heqs h oneH).mpr ⟨p, q, hpq, rfl, Or.inl hh⟩)) v
      exact (hredT h v).symm.trans (h1.trans (honeH v))
    exact le_antisymm (hsat s t heq) (hsat t s fun C hC ↦ (heq C hC).symm)
  · obtain ⟨s, t, hst, rfl, hh⟩ := (heqs h r).mp heq
    rw [satisfiesEquation_iff]; intro (v : Fin n → B)
    have heqB : s.realize v = t.realize v := satisfiesEquation_iff.mp (hBW _ hst) v
    have htop {p q : L_B.Term (Fin n)} (hpq : p.realize v = q.realize v)
        (hm : h ∈ elim (impB p q)) : (reductT h).realize v = ⊤ :=
      (helim (impB p q) v).mpr (by rw [himpB, hpq, BrouwerianSemilattice.himp_self]) _ hm
    exact (hredT h v).trans ((hh.elim (htop heqB) (htop heqB.symm)).trans (honeH v).symm)

/-- Hilbert-signature equational translation `Eq^→(W)` of a Brouwerian variety `W`. -/
def reductEqs (W : SubvarietyClass varBr.{w}) : Set hilbertLanguage.FinEquation :=
  {e | ∃ s t : brouwerianLanguage.Term (Fin e.1),
    (⟨e.1, s, t⟩ : brouwerianLanguage.FinEquation) ∈ finEquationalTheory (W : Set _) ∧
    e.2.2 = hilbertOneTerm ∧
    (e.2.1 ∈ elimMeetList (brouwerianImpTerm s t) ∨
     e.2.1 ∈ elimMeetList (brouwerianImpTerm t s))}

theorem reductEqs_def (W : SubvarietyClass varBr.{w}) :
    reductEqs W = {e | ∃ s t : brouwerianLanguage.Term (Fin e.1),
      (⟨e.1, s, t⟩ : brouwerianLanguage.FinEquation) ∈ finEquationalTheory (W : Set _) ∧
      e.2.2 = hilbertOneTerm ∧
      (e.2.1 ∈ elimMeetList (brouwerianImpTerm s t) ∨
       e.2.1 ∈ elimMeetList (brouwerianImpTerm t s))} := by rfl

/-- The subvariety map `f : Λ(Br) → Λ(Hi)` defined by `f(W) = Hi ∩ Mod(Eq^→(W))`. -/
def subvarietyEmbedBrHi (W : SubvarietyClass varBr.{w}) : SubvarietyClass varHi.{w} where
  carrier := varHi.{w} ∩ modelsFinEquations (reductEqs W)
  isVariety := SubvarietyClass.isEquationalVariety_inter isEquationalVariety_varHi
    (isEquationalVariety_modelsFinEquations _)
  subset := Set.inter_subset_left

theorem subvarietyEmbedBrHi_def (W : SubvarietyClass varBr.{w}) :
    (subvarietyEmbedBrHi W : Set (Bundled.{w} hilbertLanguage.Structure)) =
      varHi.{w} ∩ modelsFinEquations (reductEqs W) := by rfl

@[simp] theorem mem_subvarietyEmbedBrHi_iff {W : SubvarietyClass varBr.{w}}
    {A : Bundled.{w} hilbertLanguage.Structure} :
    A ∈ (subvarietyEmbedBrHi W).carrier ↔
      A ∈ varHi.{w} ∧ A ∈ modelsFinEquations (reductEqs W) := Iff.rfl

/-- For any `B ∈ varBr`, `B^→ ∈ subvarietyEmbedBrHi W ↔ B ∈ W`. -/
theorem brouwerianToHilbert_mem_subvarietyEmbedBrHi_iff {W : SubvarietyClass varBr.{w}}
    {B : Bundled.{w} brouwerianLanguage.Structure} (hB : B ∈ varBr.{w}) :
    brouwerianToHilbert B ∈ subvarietyEmbedBrHi W ↔ B ∈ W := by
  rcases B with ⟨B, bstr⟩; obtain ⟨instB, rfl⟩ := exists_brouwerianStr bstr (mem_varBr_iff.mp hB)
  let _ := instB; let _ := brouwerianStructure B
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra; let _ := hilbertStructure B
  have hred := brouwerianHilbertReductStr_eq_hilbertStructure B
  rw [SubvarietyClass.mem_iff, mem_subvarietyEmbedBrHi_iff,
    and_iff_right (mem_varHi_brouwerianToHilbert hB)]
  exact reduct_modelsFinEquations_iff_of W brouwerianImpTerm hilbertOneTerm elimMeetList
    reductHilbertTerm (reductEqs W) (fun {_ _ _} ↦ Iff.rfl) B (brouwerianStructure B)
    (brouwerianHilbertReductStr B) (fun _ _ _ ↦ realize_brouwerianImpTerm _ _ _)
    (fun v ↦ by change @Term.realize _ B (brouwerianHilbertReductStr B) _ v hilbertOneTerm = ⊤
                rw [hred, realize_hilbertOneTerm])
    (fun _ _ ↦ realize_reductHilbertTerm _ _) (fun _ _ ↦ elimMeetList_realize_iff _ _)

/-- **Lemma `lem:f-charact`**: for every subvariety `W` of `varBr`, `f(W) = S(W^→)`. -/
theorem lem_f_charact (W : SubvarietyClass varBr.{w}) :
    (subvarietyEmbedBrHi W : Set _) = classS (brouwerianToHilbert '' (W : Set _)) := by
  refine subvariety_charact_of brouwerianToHilbert (@brouwerianHilbertReductStr)
    brouwerianToHilbert_def W (subvarietyEmbedBrHi W) (reductEqs W) (fun _ h ↦ h.2)
    (fun {B} hBW ↦ (brouwerianToHilbert_mem_subvarietyEmbedBrHi_iff (W.subset hBW)).mpr hBW)
    brouwerianImpTerm hilbertImpTerm hilbertOneTerm elimMeetList
    (fun hred hm ↦ ⟨_, _, hred, rfl, hm⟩) (fun h1 h2 ↦ by simp [h1, h2])
    (fun h ↦ by
      obtain ⟨t, ht, hreal⟩ := exists_brouwerian_term_of_hilbert h
      exact ⟨t, ht, fun B _ v ↦ hreal v⟩)
    (fun {A} ⟨hAHi, _⟩ {n} p q h1 h2 ↦ by
      rcases A with ⟨A, astr⟩
      obtain ⟨instA, rfl⟩ := exists_hilbertStr astr (mem_varHi_iff.mp hAHi)
      let _ := instA; let _ := hilbertStructure A; rw [satisfiesEquation_iff]; intro v
      have e1 := satisfiesEquation_iff.mp h1 v; have e2 := satisfiesEquation_iff.mp h2 v
      rw [realize_hilbertImpTerm, realize_hilbertOneTerm] at e1 e2
      exact HilbertAlgebra.eq_of_himp_eq_top e1 e2)
    (fun B ↦ ⟨⟨Equiv.refl _, fun {_} fn xs ↦ funext fun i ↦ by cases fn <;> rfl,
      fun r _ ↦ isEmptyElim r⟩⟩) ?_
  intro ⟨B, bstr⟩ hBW S θS
  obtain ⟨instB, rfl⟩ := exists_brouwerianStr bstr (mem_varBr_iff.mp (W.subset hBW))
  let _ := instB; let _ := brouwerianStructure B
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra; let _ := hilbertStructure B
  refine cep_quotient_bridge_of brouwerianToHilbert (@brouwerianHilbertReductStr)
    brouwerianToHilbert_def B (brouwerianStructure B) (brouwerianHilbertReductStr B)
    (hilbertStructure B) (brouwerianHilbertReductStr_eq_hilbertStructure B) (hilbert_cep (A := B))
    ((hilbertFilterOrderIsoCongruence B).symm.trans (brouwerianFilterIsoCongruence B))
    (fun θ x y ↦ by
      rw [OrderIso.trans_apply, brouwerianFilterIsoCongruence_rel,
        ← hilbertFilterOrderIsoCongruence_rel,
        (hilbertFilterOrderIsoCongruence B).apply_symm_apply])
    (fun θB _ f xs ↦ by
      let _ := brouwerianHilbertReductStr B; let _ := brouwerianHilbertReductStr θB.Quotient
      cases f
      · exact (θB.quotMk : B →[brouwerianLanguage] θB.Quotient).map_fun BrouwerianOp.one xs
      · exact (θB.quotMk : B →[brouwerianLanguage] θB.Quotient).map_fun BrouwerianOp.imp xs) S θS

private lemma freeExtensionBr_pair (A : Bundled.{w} hilbertLanguage.Structure)
    (hA : A ∈ varHi.{w}) (_ : Finite A) :
    ∃ FA : Bundled.{w} brouwerianLanguage.Structure,
      (∀ W : SubvarietyClass varBr.{w},
        A ∈ classS (brouwerianToHilbert '' (W : Set _)) ↔ FA ∈ classS (W : Set _)) ∧
      (hilbertLanguage.IsSubdirectlyIrreducible A →
        brouwerianLanguage.IsSubdirectlyIrreducible FA) := by
  rcases A with ⟨A, astr⟩; obtain ⟨instA, rfl⟩ := exists_hilbertStr astr (mem_varHi_iff.mp hA)
  let _ := instA; let _ := hilbertStructure A
  let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
  refine ⟨freeExtensionBrBundled A, fun W ↦ mem_classS_reduct_iff_freeExtensionBr W.subset A,
    fun hASI ↦ ?_⟩
  obtain ⟨eCon⟩ := (lem_min_ext.{w, 0} A).2.1; let _ := (freeExtensionBrBundled A).str
  rw [(bundledEquivOfEq (freeExtensionBrBundled_def A)).isSubdirectlyIrreducible_iff,
    isSubdirectlyIrreducible_iff, ← eCon.map_bot, eCon.isCompletelyMeetIrred_iff]
  exact isSubdirectlyIrreducible_iff.mp hASI

/-- Order-preserving & reflecting characterization of `subvarietyEmbedBrHi`. -/
theorem subvarietyEmbedBrHi_le_iff {W₁ W₂ : SubvarietyClass varBr.{w}} :
    subvarietyEmbedBrHi W₁ ≤ subvarietyEmbedBrHi W₂ ↔ W₁ ≤ W₂ :=
  subvariety_embed_le_iff_of brouwerianToHilbert subvarietyEmbedBrHi
    (fun _ _ hB ↦ brouwerianToHilbert_mem_subvarietyEmbedBrHi_iff hB) lem_f_charact

/-- `subvarietyEmbedBrHi` is injective. -/
theorem subvarietyEmbedBrHi_injective : Function.Injective (subvarietyEmbedBrHi.{w}) := fun _ _ h ↦
  le_antisymm (subvarietyEmbedBrHi_le_iff.mp h.le) (subvarietyEmbedBrHi_le_iff.mp h.ge)

private lemma subvarietyEmbedBrHi_inf_sup (W₁ W₂ : SubvarietyClass varBr.{w}) :
    let _ := SubvarietyClass.lattice isEquationalVariety_varBr.{w}
    let _ := SubvarietyClass.lattice isEquationalVariety_varHi.{w}
    subvarietyEmbedBrHi (W₁ ⊓ W₂) = subvarietyEmbedBrHi W₁ ⊓ subvarietyEmbedBrHi W₂ ∧
    subvarietyEmbedBrHi (W₁ ⊔ W₂) = subvarietyEmbedBrHi W₁ ⊔ subvarietyEmbedBrHi W₂ :=
  subvariety_embed_inf_sup_of isEquationalVariety_varBr isEquationalVariety_varHi
    isLocallyFiniteClass_varHi isCongruenceDistributiveClass_varBr brouwerianToHilbert
    subvarietyEmbedBrHi lem_f_charact (fun _ _ ↦ subvarietyEmbedBrHi_le_iff)
    freeExtensionBr_pair W₁ W₂

/-- `subvarietyEmbedBrHi` preserves binary meets `⊓`. -/
theorem subvarietyEmbedBrHi_inf (W₁ W₂ : SubvarietyClass varBr.{w}) :
    let _ := SubvarietyClass.lattice isEquationalVariety_varBr.{w}
    let _ := SubvarietyClass.lattice isEquationalVariety_varHi.{w}
    subvarietyEmbedBrHi (W₁ ⊓ W₂) = subvarietyEmbedBrHi W₁ ⊓ subvarietyEmbedBrHi W₂ :=
  (subvarietyEmbedBrHi_inf_sup W₁ W₂).1

/-- `subvarietyEmbedBrHi` preserves binary joins `⊔`. -/
theorem subvarietyEmbedBrHi_sup (W₁ W₂ : SubvarietyClass varBr.{w}) :
    let _ := SubvarietyClass.lattice isEquationalVariety_varBr.{w}
    let _ := SubvarietyClass.lattice isEquationalVariety_varHi.{w}
    subvarietyEmbedBrHi (W₁ ⊔ W₂) = subvarietyEmbedBrHi W₁ ⊔ subvarietyEmbedBrHi W₂ :=
  (subvarietyEmbedBrHi_inf_sup W₁ W₂).2

/-- Bundled order embedding `SubvarietyClass varBr.{w} ↪o SubvarietyClass varHi.{w}`. -/
def subvarietyOrderEmbeddingBrHi : SubvarietyClass varBr.{w} ↪o SubvarietyClass varHi.{w} where
  toFun := subvarietyEmbedBrHi; inj' := subvarietyEmbedBrHi_injective
  map_rel_iff' := subvarietyEmbedBrHi_le_iff

/-- **Theorem `thm:subvariety-isom`**: `subvarietyEmbedBrHi` is an injective lattice embedding
of `Λ(Br)` into `Λ(Hi)` preserving `⊓` and `⊔`. -/
theorem thm_subvariety_isom :
    let _ := SubvarietyClass.lattice isEquationalVariety_varBr.{w}
    let _ := SubvarietyClass.lattice isEquationalVariety_varHi.{w}
    Function.Injective (subvarietyEmbedBrHi.{w}) ∧
    (∀ W₁ W₂ : SubvarietyClass varBr.{w},
      subvarietyEmbedBrHi W₁ ≤ subvarietyEmbedBrHi W₂ ↔ W₁ ≤ W₂) ∧
    (∀ W₁ W₂ : SubvarietyClass varBr.{w},
      subvarietyEmbedBrHi (W₁ ⊓ W₂) = subvarietyEmbedBrHi W₁ ⊓ subvarietyEmbedBrHi W₂) ∧
    (∀ W₁ W₂ : SubvarietyClass varBr.{w},
      subvarietyEmbedBrHi (W₁ ⊔ W₂) = subvarietyEmbedBrHi W₁ ⊔ subvarietyEmbedBrHi W₂) :=
  ⟨subvarietyEmbedBrHi_injective, fun _ _ ↦ subvarietyEmbedBrHi_le_iff,
    subvarietyEmbedBrHi_inf, subvarietyEmbedBrHi_sup⟩

/-! #### Zero-Expanded Subvariety Embedding (`Λ(Bo) ↪ Λ(Ho)`) -/

/-- Zero-expanded Hilbert-signature equational translation `Eq_0^→(W)` of `W ∈ Λ(Bo)`. -/
def reductZeroEqs (W : SubvarietyClass varBo.{w}) : Set hilbertZeroLanguage.FinEquation :=
  {e | ∃ s t : brouwerianZeroLanguage.Term (Fin e.1),
    (⟨e.1, s, t⟩ : brouwerianZeroLanguage.FinEquation) ∈ finEquationalTheory (W : Set _) ∧
    e.2.2 = hilbertZeroOneTerm ∧
    (e.2.1 ∈ elimMeetZeroList (brouwerianZeroImpTerm s t) ∨
     e.2.1 ∈ elimMeetZeroList (brouwerianZeroImpTerm t s))}

theorem reductZeroEqs_def (W : SubvarietyClass varBo.{w}) :
    reductZeroEqs W = {e | ∃ s t : brouwerianZeroLanguage.Term (Fin e.1),
      (⟨e.1, s, t⟩ : brouwerianZeroLanguage.FinEquation) ∈ finEquationalTheory (W : Set _) ∧
      e.2.2 = hilbertZeroOneTerm ∧
      (e.2.1 ∈ elimMeetZeroList (brouwerianZeroImpTerm s t) ∨
       e.2.1 ∈ elimMeetZeroList (brouwerianZeroImpTerm t s))} := by rfl

/-- The subvariety map `f_0 : Λ(Bo) → Λ(Ho)` defined by `f_0(W) = Ho ∩ Mod(Eq_0^→(W))`. -/
def subvarietyEmbedBoHo (W : SubvarietyClass varBo.{w}) : SubvarietyClass varHo.{w} where
  carrier := varHo.{w} ∩ modelsFinEquations (reductZeroEqs W)
  isVariety := SubvarietyClass.isEquationalVariety_inter isEquationalVariety_varHo
    (isEquationalVariety_modelsFinEquations _)
  subset := Set.inter_subset_left

theorem subvarietyEmbedBoHo_def (W : SubvarietyClass varBo.{w}) :
    (subvarietyEmbedBoHo W : Set (Bundled.{w} hilbertZeroLanguage.Structure)) =
      varHo.{w} ∩ modelsFinEquations (reductZeroEqs W) := by rfl

@[simp] theorem mem_subvarietyEmbedBoHo_iff {W : SubvarietyClass varBo.{w}}
    {A : Bundled.{w} hilbertZeroLanguage.Structure} :
    A ∈ (subvarietyEmbedBoHo W).carrier ↔
      A ∈ varHo.{w} ∧ A ∈ modelsFinEquations (reductZeroEqs W) :=
  Iff.rfl

/-- For any `B ∈ varBo`, `B^→ ∈ subvarietyEmbedBoHo W ↔ B ∈ W`. -/
theorem brouwerianZeroToHilbertZero_mem_subvarietyEmbedBoHo_iff {W : SubvarietyClass varBo.{w}}
    {B : Bundled.{w} brouwerianZeroLanguage.Structure} (hB : B ∈ varBo.{w}) :
    brouwerianZeroToHilbertZero B ∈ subvarietyEmbedBoHo W ↔ B ∈ W := by
  rcases B with ⟨B, bstr⟩
  obtain ⟨instB, instBot, rfl⟩ := exists_brouwerianZeroStr bstr (mem_varBo_iff.mp hB)
  let _ := instB; let _ := instBot; let _ := brouwerianZeroStructure B
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertZeroStructure B
  have hred := brouwerianZeroHilbertReductStr_eq_hilbertZeroStructure B
  rw [SubvarietyClass.mem_iff, mem_subvarietyEmbedBoHo_iff,
    and_iff_right (mem_varHo_brouwerianZeroToHilbertZero hB)]
  exact reduct_modelsFinEquations_iff_of W brouwerianZeroImpTerm hilbertZeroOneTerm
    elimMeetZeroList reductHilbertZeroTerm (reductZeroEqs W) (fun {_ _ _} ↦ Iff.rfl) B
    (brouwerianZeroStructure B) (brouwerianZeroHilbertReductStr B)
    (fun _ _ _ ↦ realize_brouwerianZeroImpTerm _ _ _)
    (fun v ↦ by change @Term.realize _ B (brouwerianZeroHilbertReductStr B) _ v
                  hilbertZeroOneTerm = ⊤
                rw [hred, realize_hilbertZeroOneTerm])
    (fun _ _ ↦ realize_reductHilbertZeroTerm _ _) (fun _ _ ↦ elimMeetZeroList_realize_iff _ _)

/-- Zero-expanded **Lemma `lem:f-charact`**: for `W ∈ Λ(Bo)`, `f_0(W) = S(W^→)`. -/
theorem lem_f_charact_zero (W : SubvarietyClass varBo.{w}) :
    (subvarietyEmbedBoHo W : Set _) = classS (brouwerianZeroToHilbertZero '' (W : Set _)) := by
  refine subvariety_charact_of brouwerianZeroToHilbertZero (@brouwerianZeroHilbertReductStr)
    brouwerianZeroToHilbertZero_def W (subvarietyEmbedBoHo W) (reductZeroEqs W) (fun _ h ↦ h.2)
    (fun {B} hBW ↦ (brouwerianZeroToHilbertZero_mem_subvarietyEmbedBoHo_iff
      (W.subset hBW)).mpr hBW)
    brouwerianZeroImpTerm hilbertZeroImpTerm hilbertZeroOneTerm elimMeetZeroList
    (fun hred hm ↦ ⟨_, _, hred, rfl, hm⟩) (fun h1 h2 ↦ by simp [h1, h2])
    (fun h ↦ by
      obtain ⟨t, ht, hreal⟩ := exists_brouwerianZero_term_of_hilbertZero h
      exact ⟨t, ht, fun B _ v ↦ hreal v⟩)
    (fun {A} ⟨hAHo, _⟩ {n} p q h1 h2 ↦ by
      rcases A with ⟨A, astr⟩
      obtain ⟨instA, instBotA, rfl⟩ := exists_hilbertZeroStr astr (mem_varHo_iff.mp hAHo)
      let _ := instA; let _ := instBotA; let _ := hilbertZeroStructure A
      rw [satisfiesEquation_iff]; intro v
      have e1 := satisfiesEquation_iff.mp h1 v; have e2 := satisfiesEquation_iff.mp h2 v
      rw [realize_hilbertZeroImpTerm, realize_hilbertZeroOneTerm] at e1 e2
      exact HilbertAlgebra.eq_of_himp_eq_top e1 e2)
    (fun B ↦ ⟨⟨Equiv.refl _, fun {_} fn xs ↦ funext fun i ↦ by cases fn <;> rfl,
      fun r _ ↦ isEmptyElim r⟩⟩) ?_
  intro B hBW S θS; have hBBo := mem_varBo_iff.mp (W.subset hBW); rcases B with ⟨B, bstr⟩
  obtain ⟨instB, instBotB, rfl⟩ := exists_brouwerianZeroStr bstr hBBo
  let _ := instB; let _ := instBotB; let _ := brouwerianZeroStructure B
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertZeroStructure B
  refine cep_quotient_bridge_of brouwerianZeroToHilbertZero (@brouwerianZeroHilbertReductStr)
    brouwerianZeroToHilbertZero_def B (brouwerianZeroStructure B)
    (brouwerianZeroHilbertReductStr B) (hilbertZeroStructure B)
    (brouwerianZeroHilbertReductStr_eq_hilbertZeroStructure B)
    (hilbertZero_cep fun x ↦ hBBo.zero_imp x)
    ((hilbertZeroFilterOrderIsoCongruence B).symm.trans (brouwerianZeroFilterOrderIsoCongruence B))
    (fun θ x y ↦ by
      rw [OrderIso.trans_apply, brouwerianZeroFilterOrderIsoCongruence_rel,
        ← hilbertZeroFilterOrderIsoCongruence_rel,
        (hilbertZeroFilterOrderIsoCongruence B).apply_symm_apply])
    (fun θB _ f xs ↦ by
      let _ := brouwerianZeroHilbertReductStr B
      let _ := brouwerianZeroHilbertReductStr θB.Quotient
      cases f
      · exact (θB.quotMk : B →[brouwerianZeroLanguage] θB.Quotient).map_fun
          BrouwerianZeroOp.one xs
      · exact (θB.quotMk : B →[brouwerianZeroLanguage] θB.Quotient).map_fun
          BrouwerianZeroOp.zero xs
      · exact (θB.quotMk : B →[brouwerianZeroLanguage] θB.Quotient).map_fun
          BrouwerianZeroOp.imp xs) S θS

private lemma freeExtensionBo_pair (A : Bundled.{w} hilbertZeroLanguage.Structure)
    (hA : A ∈ varHo.{w}) (_ : Finite A) :
    ∃ FA : Bundled.{w} brouwerianZeroLanguage.Structure,
      (∀ W : SubvarietyClass varBo.{w},
        A ∈ classS (brouwerianZeroToHilbertZero '' (W : Set _)) ↔ FA ∈ classS (W : Set _)) ∧
      (hilbertZeroLanguage.IsSubdirectlyIrreducible A →
        brouwerianZeroLanguage.IsSubdirectlyIrreducible FA) := by
  have hAHo := mem_varHo_iff.mp hA; rcases A with ⟨A, astr⟩
  obtain ⟨instA, instBotA, rfl⟩ := exists_hilbertZeroStr astr hAHo
  let _ := instA; let _ := instBotA; let _ := hilbertZeroStructure A
  let _ := freeExtensionBoStr A; have hzero : ∀ x : A, (⊥ : A) ⇨ x = ⊤ := fun x ↦ hAHo.zero_imp x
  refine ⟨freeExtensionBoBundled A,
    fun W ↦ mem_classS_reduct_zero_iff_freeExtensionBo W.subset A hzero, fun hASI ↦ ?_⟩
  obtain ⟨eCon⟩ := (lem_min_ext_zero.{w, 0} A hzero).2.1; let _ := (freeExtensionBoBundled A).str
  rw [(bundledEquivOfEq (freeExtensionBoBundled_def A)).isSubdirectlyIrreducible_iff,
    isSubdirectlyIrreducible_iff, ← eCon.map_bot, eCon.isCompletelyMeetIrred_iff]
  exact isSubdirectlyIrreducible_iff.mp hASI

/-- Order-preserving & reflecting characterization of `subvarietyEmbedBoHo`. -/
theorem subvarietyEmbedBoHo_le_iff {W₁ W₂ : SubvarietyClass varBo.{w}} :
    subvarietyEmbedBoHo W₁ ≤ subvarietyEmbedBoHo W₂ ↔ W₁ ≤ W₂ :=
  subvariety_embed_le_iff_of brouwerianZeroToHilbertZero subvarietyEmbedBoHo
    (fun _ _ hB ↦ brouwerianZeroToHilbertZero_mem_subvarietyEmbedBoHo_iff hB) lem_f_charact_zero

/-- `subvarietyEmbedBoHo` is injective. -/
theorem subvarietyEmbedBoHo_injective : Function.Injective (subvarietyEmbedBoHo.{w}) := fun _ _ h ↦
  le_antisymm (subvarietyEmbedBoHo_le_iff.mp h.le) (subvarietyEmbedBoHo_le_iff.mp h.ge)

private lemma subvarietyEmbedBoHo_inf_sup (W₁ W₂ : SubvarietyClass varBo.{w}) :
    let _ := SubvarietyClass.lattice isEquationalVariety_varBo.{w}
    let _ := SubvarietyClass.lattice isEquationalVariety_varHo.{w}
    subvarietyEmbedBoHo (W₁ ⊓ W₂) = subvarietyEmbedBoHo W₁ ⊓ subvarietyEmbedBoHo W₂ ∧
    subvarietyEmbedBoHo (W₁ ⊔ W₂) = subvarietyEmbedBoHo W₁ ⊔ subvarietyEmbedBoHo W₂ :=
  subvariety_embed_inf_sup_of isEquationalVariety_varBo isEquationalVariety_varHo
    isLocallyFiniteClass_varHo isCongruenceDistributiveClass_varBo brouwerianZeroToHilbertZero
    subvarietyEmbedBoHo lem_f_charact_zero (fun _ _ ↦ subvarietyEmbedBoHo_le_iff)
    freeExtensionBo_pair W₁ W₂

/-- `subvarietyEmbedBoHo` preserves binary meets `⊓`. -/
theorem subvarietyEmbedBoHo_inf (W₁ W₂ : SubvarietyClass varBo.{w}) :
    let _ := SubvarietyClass.lattice isEquationalVariety_varBo.{w}
    let _ := SubvarietyClass.lattice isEquationalVariety_varHo.{w}
    subvarietyEmbedBoHo (W₁ ⊓ W₂) = subvarietyEmbedBoHo W₁ ⊓ subvarietyEmbedBoHo W₂ :=
  (subvarietyEmbedBoHo_inf_sup W₁ W₂).1

/-- `subvarietyEmbedBoHo` preserves binary joins `⊔`. -/
theorem subvarietyEmbedBoHo_sup (W₁ W₂ : SubvarietyClass varBo.{w}) :
    let _ := SubvarietyClass.lattice isEquationalVariety_varBo.{w}
    let _ := SubvarietyClass.lattice isEquationalVariety_varHo.{w}
    subvarietyEmbedBoHo (W₁ ⊔ W₂) = subvarietyEmbedBoHo W₁ ⊔ subvarietyEmbedBoHo W₂ :=
  (subvarietyEmbedBoHo_inf_sup W₁ W₂).2

/-- Bundled order embedding `SubvarietyClass varBo.{w} ↪o SubvarietyClass varHo.{w}`. -/
def subvarietyOrderEmbeddingBoHo : SubvarietyClass varBo.{w} ↪o SubvarietyClass varHo.{w} where
  toFun := subvarietyEmbedBoHo; inj' := subvarietyEmbedBoHo_injective
  map_rel_iff' := subvarietyEmbedBoHo_le_iff

/-- Zero-expanded **Theorem `thm:subvariety-isom`**: `subvarietyEmbedBoHo` is an injective
lattice embedding of `Λ(Bo)` into `Λ(Ho)` preserving `⊓` and `⊔`. -/
theorem thm_subvariety_isom_zero :
    let _ := SubvarietyClass.lattice isEquationalVariety_varBo.{w}
    let _ := SubvarietyClass.lattice isEquationalVariety_varHo.{w}
    Function.Injective (subvarietyEmbedBoHo.{w}) ∧
    (∀ W₁ W₂ : SubvarietyClass varBo.{w},
      subvarietyEmbedBoHo W₁ ≤ subvarietyEmbedBoHo W₂ ↔ W₁ ≤ W₂) ∧
    (∀ W₁ W₂ : SubvarietyClass varBo.{w},
      subvarietyEmbedBoHo (W₁ ⊓ W₂) = subvarietyEmbedBoHo W₁ ⊓ subvarietyEmbedBoHo W₂) ∧
    (∀ W₁ W₂ : SubvarietyClass varBo.{w},
      subvarietyEmbedBoHo (W₁ ⊔ W₂) = subvarietyEmbedBoHo W₁ ⊔ subvarietyEmbedBoHo W₂) :=
  ⟨subvarietyEmbedBoHo_injective, fun _ _ ↦ subvarietyEmbedBoHo_le_iff,
    subvarietyEmbedBoHo_inf, subvarietyEmbedBoHo_sup⟩

end SubvarietyEmbeddings

end Papers.arxiv_2607_18852
