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
public import Papers.arxiv_2607_18852.AntichainRepresentation
public import Papers.arxiv_2607_18852.LayerPoset
public import Papers.arxiv_2607_18852.FreeExtension
public import Papers.arxiv_2607_18852.LayerPosetZero
public import Papers.arxiv_2607_18852.ZeroQuotientAndInterlacing
public import Papers.arxiv_2607_18852.BoundedHeightAndWidth
public import Papers.arxiv_2607_18852.SubvarietyLattice
public import Papers.arxiv_2607_18852.StructuralCompletenessCriteria
public import Papers.arxiv_2607_18852.StructuralCompletenessFree

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Ordinal Sums and Hereditary Structural Completeness (`arXiv:2607.18852v1`, Section 8.3)

Formalizes the ordinal sum construction `B ⊕ A` and the concrete hereditary structural completeness
applications of Section 8.3 of Kowalski and Słomczyńska, *A generic construction of free algebras in
varieties of Hilbert algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical
`Mathlib` and `PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `OrdSumHo`, `ordSumHoBundled`, `ordSumHoBundled_mem_varHo`,
  `ordSumHo_isHereditarilyStructurallyComplete_criterion`: ordinal sum `B ⊕ A` of a nontrivial
  Boolean algebra `B` below a Hilbert algebra `A` and its structural completeness criterion.
- `varHo_inter_H2_isHereditarilyStructurallyComplete`: hereditary structural completeness of
  `Ho ∩ Mod(H_2)`.
- `varHo_inter_B1_isHereditarilyStructurallyComplete`: hereditary structural completeness of
  `Ho ∩ Mod(B_1)`.
- `wemEq`, `varBoWEM`, `varHoWEM`, `heytingAlgebra_wem_iff`,
  `wemSubreducts_isHereditarilyStructurallyComplete`,
  `classS_wemSubreducts_isHereditarilyStructurallyComplete`: hereditary structural completeness for
  the `{0, →}`-subreducts of WEM Brouwerian semilattices.

## Source correspondence

Section 8.3 (Example `B ⊕ A`, `Ho ∩ Mod(H_2)`, `Hb_1 ∩ Ho`, and WEM subreducts) in
`free-hilbert-algebras-final.tex` (`arXiv:2607.18852v1`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice HilbertFilter)

/-! ### Local Private Helpers -/

section Helpers

private lemma local_structure_ext {L : Language.{u, v}} {A : Type w} [L.IsAlgebraic]
    {s₁ s₂ : L.Structure A} (h : ∀ {n} (f : L.Functions n) x, s₁.funMap f x = s₂.funMap f x) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr <;> [funext n f x; funext n r]; exacts [h f x, isEmptyElim r]

private def structureCongrCmPosetOrderIso {L : Language.{u, v}} {A : Type w}
    {s₁ s₂ : L.Structure A} (h : s₁ = s₂) : @CmPoset L A s₁ ≃o @CmPoset L A s₂ := by
  subst h; exact OrderIso.refl _

private lemma hilbertZeroStructure_of_isHilbertZero {A : Type w}
    (s : hilbertZeroLanguage.Structure A) [h : @IsHilbertZeroStructure A s] :
    @hilbertZeroStructure A (@hilbertZeroAlgebraOfStructure A s h)
      (@hilbertZeroBotOfStructure A s) = s :=
  local_structure_ext fun {n} f _ ↦ match n, f with
    | 0, .one | 0, .zero => congrArg (s.funMap _) (Subsingleton.elim _ _)
    | 2, .imp => congrArg (s.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma oneVal_hi (A : Type w) [HilbertAlgebra A] :
    @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ :=
  let _ := hilbertStructure A; (oneVal_def _ _).trans (realize_hilbertOneTerm _)

private lemma oneVal_ho (A : Type w) [HilbertAlgebra A] [Bot A] :
    @oneVal hilbertZeroLanguage hilbertZeroOneTerm A (hilbertZeroStructure A) = ⊤ :=
  let _ := hilbertZeroStructure A; (oneVal_def _ _).trans (realize_hilbertZeroOneTerm _)

private lemma bundled_hilbertZeroToHilbert_eq (D : Type w) [HilbertAlgebra D] [Bot D] :
    let _ := hilbertZeroStructure D
    @hilbertZeroToHilbert ⟨D, hilbertZeroStructure D⟩ =
      @Bundled.of hilbertLanguage.Structure D (hilbertStructure D) := by
  let _ := hilbertZeroStructure D; congr 1

private lemma map_bot_of_str {A B : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    [instB_alg : HilbertAlgebra B] [instB_bot : Bot B]
    {sA : hilbertZeroLanguage.Structure A} {sB : hilbertZeroLanguage.Structure B}
    (heqA : @hilbertZeroStructure A instA instB = sA)
    (heqB : @hilbertZeroStructure B instB_alg instB_bot = sB)
    (f : @Hom hilbertZeroLanguage A B sA sB) : f ⊥ = ⊥ := by
  subst heqA; subst heqB; let _ := hilbertZeroStructure A; let _ := hilbertZeroStructure B
  exact f.map_fun HilbertZeroOp.zero default

private lemma map_top_of_str {A B : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    [instB_alg : HilbertAlgebra B] [instB_bot : Bot B]
    {sA : hilbertZeroLanguage.Structure A} {sB : hilbertZeroLanguage.Structure B}
    (heqA : @hilbertZeroStructure A instA instB = sA)
    (heqB : @hilbertZeroStructure B instB_alg instB_bot = sB)
    (f : @Hom hilbertZeroLanguage A B sA sB) : f ⊤ = ⊤ := by
  subst heqA; subst heqB; let _ := hilbertZeroStructure A; let _ := hilbertZeroStructure B
  have h := HomClass.map_oneVal f hilbertZeroOneTerm; rwa [oneVal_ho A, oneVal_ho B] at h

private lemma map_himp_of_str {A B : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    [instB_alg : HilbertAlgebra B] [instB_bot : Bot B]
    {sA : hilbertZeroLanguage.Structure A} {sB : hilbertZeroLanguage.Structure B}
    (heqA : @hilbertZeroStructure A instA instB = sA)
    (heqB : @hilbertZeroStructure B instB_alg instB_bot = sB)
    (f : @Hom hilbertZeroLanguage A B sA sB) (x y : A) : f (x ⇨ y) = f x ⇨ f y := by
  subst heqA; subst heqB; let _ := hilbertZeroStructure A; let _ := hilbertZeroStructure B
  have hm := f.map_fun (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![x, y]
  rwa [show (⇑f ∘ ![x, y]) = ![f x, f y] from funext fun j ↦ by fin_cases j <;> rfl] at hm

private lemma zero_himp_of_str {A : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    {s : hilbertZeroLanguage.Structure A} (heq : @hilbertZeroStructure A instA instB = s)
    (hZ : @IsHilbertZeroStructure A s) (x : A) : (⊥ : A) ⇨ x = ⊤ := by
  subst heq; exact hZ.zero_imp x

private lemma himp_mem_substructure_of_str {A : Type w} [instA : HilbertAlgebra A]
    [instB : Bot A] {s : hilbertZeroLanguage.Structure A}
    (heq : @hilbertZeroStructure A instA instB = s) (S : @Substructure hilbertZeroLanguage A s)
    {u v : A} (hu : u ∈ S) (hv : v ∈ S) : u ⇨ v ∈ S := by
  subst heq; let _ := hilbertZeroStructure A
  exact S.fun_mem (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![u, v] fun j ↦ by
    fin_cases j; exacts [hu, hv]

private lemma foldr_himp_bot_mem_substructure {A : Type w} [instA : HilbertAlgebra A]
    [instB : Bot A] {s : hilbertZeroLanguage.Structure A}
    (heq : @hilbertZeroStructure A instA instB = s) (S : @Substructure hilbertZeroLanguage A s)
    (xs : List A) (hxs : ∀ x ∈ xs, x ∈ S) : xs.foldr (· ⇨ ·) ⊥ ∈ S := by
  subst heq; let _ := hilbertZeroStructure A
  induction xs with
  | nil =>
    exact S.fun_mem (HilbertZeroOp.zero : hilbertZeroLanguage.Functions 0) default
      (fun i ↦ Fin.elim0 i)
  | cons a tl ih =>
    exact himp_mem_substructure_of_str rfl S (hxs a List.mem_cons_self)
      (ih fun b hb ↦ hxs b (List.mem_cons_of_mem a hb))

private lemma local_hoCon_principal {A : Type w} [HilbertAlgebra A] [Bot A] (x : A) :
    let _ := hilbertZeroStructure A; let _ := hilbertStructure A
    ((hilbertZeroFilterOrderIsoCongruence A).symm.trans (hilbertFilterOrderIsoCongruence A))
      (Congruence.principal (L := hilbertZeroLanguage) (oneVal hilbertZeroOneTerm A) x) =
        Congruence.principal (L := hilbertLanguage) (oneVal hilbertOneTerm A) x := by
  dsimp only; let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  let e := (hilbertZeroFilterOrderIsoCongruence A).symm.trans (hilbertFilterOrderIsoCongruence A)
  rw [oneVal_ho A, oneVal_hi A]; refine le_antisymm ?_ ?_
  · rw [← e.symm.map_rel_iff, e.symm_apply_apply, Congruence.principal_le_iff]
    have h0 := Congruence.self_principal (L := hilbertLanguage) (⊤ : A) x
    rw [← (hilbertFilterOrderIsoCongruence A).apply_symm_apply (Congruence.principal (⊤ : A) x),
      hilbertFilterOrderIsoCongruence_rel] at h0
    change hilbertZeroFilterOrderIsoCongruence A _ ⊤ x
    rwa [hilbertZeroFilterOrderIsoCongruence_rel]
  · rw [Congruence.principal_le_iff]
    have h0 := Congruence.self_principal (L := hilbertZeroLanguage) (⊤ : A) x
    rw [← (hilbertZeroFilterOrderIsoCongruence A).apply_symm_apply
      (Congruence.principal (⊤ : A) x), hilbertZeroFilterOrderIsoCongruence_rel] at h0
    change hilbertFilterOrderIsoCongruence A _ ⊤ x
    rwa [hilbertFilterOrderIsoCongruence_rel]

private lemma ho_si_op_to_hi {D : Type w} (instD : HilbertAlgebra D) (instBot : Bot D)
    {s : hilbertZeroLanguage.Structure D} (heq : @hilbertZeroStructure D instD instBot = s)
    (hSI : @IsSubdirectlyIrreducible hilbertZeroLanguage D s) {op : D}
    (hop : @IsOpremum hilbertZeroLanguage hilbertZeroOneTerm D s op) :
    @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D) ∧
      @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op := by
  subst heq; let _ := hilbertZeroStructure D; let _ := hilbertStructure D
  let e := (hilbertZeroFilterOrderIsoCongruence D).symm.trans (hilbertFilterOrderIsoCongruence D)
  refine ⟨by rw [isSubdirectlyIrreducible_iff, ← map_bot e, e.isCompletelyMeetIrred_iff];
              exact isSubdirectlyIrreducible_iff.mp hSI, ?_⟩
  rw [isOpremum_iff] at hop ⊢
  refine ⟨by rw [oneVal_hi D, ← oneVal_ho D]; exact hop.1, fun x hx ↦ ?_⟩
  have hle := e.map_rel_iff.mpr (congLe_iff.mp (hop.2 x (by rwa [oneVal_ho D, ← oneVal_hi D])))
  rw [local_hoCon_principal x, local_hoCon_principal op] at hle; exact congLe_iff.mpr hle

private lemma isSimpleStructure_of_not_two_lt_card {L : Language.{0, 0}} (one : L.Term Empty)
    {D : Type w} [L.Structure D] [Nontrivial D] (hcard : ¬ (2 : Cardinal.{w}) < Cardinal.mk D)
    {op : D} (hop : IsOpremum one D op) : IsSimpleStructure L D := by
  have hop_ne : op ≠ oneVal one D := ((isOpremum_iff one D op).mp hop).1
  have hall (x : D) : x = oneVal one D ∨ x = op := by
    by_contra hno; push Not at hno
    have hf : Function.Injective (fun i : ULift.{w} (Fin 3) ↦ ![oneVal one D, op, x] i.down) :=
      fun ⟨i⟩ ⟨j⟩ hij ↦ congrArg ULift.up <| by
        fin_cases i <;> fin_cases j <;> dsimp only at hij <;>
          (first | rfl | exact absurd hij hop_ne.symm | exact absurd hij hop_ne |
            exact absurd hij hno.1.symm | exact absurd hij hno.1 |
            exact absurd hij hno.2.symm | exact absurd hij hno.2)
    exact hcard (lt_of_lt_of_le (by norm_num)
      (by simpa using Cardinal.mk_le_of_injective hf : (3 : Cardinal.{w}) ≤ Cardinal.mk D))
  refine ⟨inferInstance, fun c ↦ ?_⟩
  by_cases h : c op (oneVal one D)
  · right; refine Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
      (first | exact c.refl _ | exact h | exact c.symm h)
  · left; refine Congruence.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ (Congruence.bot_rel.mp hxy) ▸
      c.refl x⟩
    rw [Congruence.bot_rel]; rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
      (first | rfl | exact absurd hxy (fun h' ↦ h (c.symm h')) | exact absurd hxy h)

private def localCmPosetZeroOrderIso (A : Type w) [HilbertAlgebra A] [Bot A] :
    @CmPoset hilbertZeroLanguage A (hilbertZeroStructure A) ≃o
      @CmPoset hilbertLanguage A (hilbertStructure A) :=
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  let e := (hilbertZeroFilterOrderIsoCongruence A).symm.trans (hilbertFilterOrderIsoCongruence A)
  ⟨⟨fun μ ↦ ⟨e μ.1, e.isCompletelyMeetIrred_iff.mpr μ.2⟩,
    fun ν ↦ ⟨e.symm ν.1, e.symm.isCompletelyMeetIrred_iff.mpr ν.2⟩,
    fun μ ↦ Subtype.ext (e.symm_apply_apply μ.1),
    fun ν ↦ Subtype.ext (e.apply_symm_apply ν.1)⟩, e.le_iff_le⟩

private lemma local_isCompletelyMeetIrred_correspondence_symm {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (c : L.Congruence M) {ν : L.Congruence c.Quotient}
    (hν : IsCompletelyMeetIrred ν) : IsCompletelyMeetIrred (c.correspondence.symm ν).1 := by
  rw [isCompletelyMeetIrred_iff_lt_sInf] at hν ⊢
  refine lt_of_le_not_ge (le_sInf fun _ h ↦ h.le) fun hs ↦ hν.not_ge ?_
  rw [← c.correspondence.symm.le_iff_le]
  refine Subtype.coe_le_coe.mp (le_trans (le_sInf fun b (hb : _ < b) ↦ ?_) hs)
  have hlt : ν < c.correspondence ⟨b, (c.correspondence.symm ν).2.trans hb.le⟩ :=
    c.correspondence.symm.lt_iff_lt.mp (by rwa [c.correspondence.symm_apply_apply])
  exact (c.correspondence.symm.monotone (sInf_le (s := {η | ν < η}) hlt)).trans_eq
    (c.correspondence.symm_apply_apply _)

private def localQuotientBotEquiv {L : Language.{u, v}} [L.IsAlgebraic] (M : Type w)
    [L.Structure M] : (⊥ : L.Congruence M).Quotient ≃[L] M :=
  let f := (⊥ : L.Congruence M).lift (Hom.id L M) fun _ _ h ↦ Congruence.bot_rel.mp h
  ⟨⟨f, (⊥ : L.Congruence M).quotMk, fun x ↦ by
      obtain ⟨a, rfl⟩ := (⊥ : L.Congruence M).quotMk_surjective x
      exact congrArg (⊥ : L.Congruence M).quotMk ((⊥ : L.Congruence M).lift_quotMk _ _ a),
    fun a ↦ (⊥ : L.Congruence M).lift_quotMk _ _ a⟩, f.map_fun, fun r _ ↦ isEmptyElim r⟩

private lemma bot_ne_top_of_varHo {A : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    {s : hilbertZeroLanguage.Structure A} (heq : @hilbertZeroStructure A instA instB = s)
    (hZ : @IsHilbertZeroStructure A s) [Nontrivial A] : (⊥ : A) ≠ ⊤ := by
  subst heq; let _ := hilbertZeroStructure A; intro hbt
  obtain ⟨x₀, y₀, hxy⟩ := ‹Nontrivial A›
  have hx (z : A) : z = ⊤ := by
    have h : (⊥ : A) ⇨ z = ⊤ := hZ.zero_imp z; rwa [hbt, HilbertAlgebra.top_himp] at h
  exact hxy ((hx x₀).trans (hx y₀).symm)

end Helpers

/-! ### 1. Ordinal Sum `B ⊕ A` and Criterion -/

section OrdinalSum

/-- Ordinal sum `B ⊕ A` of a Boolean algebra `B` below a Hilbert algebra `A`, formed from
`{b : B // b ≠ ⊤} ⊕ A`. -/
@[ext] structure OrdSumHo (B A : Type*) [Top B] where
  /-- Underlying element of `{b : B // b ≠ ⊤} ⊕ A`. -/
  toSum : {b : B // b ≠ ⊤} ⊕ A
  deriving DecidableEq

namespace OrdSumHo

/-- Left injection `{b : B // b ≠ ⊤} → OrdSumHo B A`. -/
@[expose] def inl {B A : Type*} [Top B] (b : {b : B // b ≠ ⊤}) : OrdSumHo B A := ⟨Sum.inl b⟩
/-- Right injection `A → OrdSumHo B A`. -/
@[expose] def inr {B A : Type*} [Top B] (a : A) : OrdSumHo B A := ⟨Sum.inr a⟩

@[simp] theorem inl_inj {B A : Type*} [Top B] {b₁ b₂ : {b : B // b ≠ ⊤}} :
    (inl b₁ : OrdSumHo B A) = inl b₂ ↔ b₁ = b₂ :=
  ⟨fun h ↦ Sum.inl.inj (congrArg OrdSumHo.toSum h), congrArg inl⟩
@[simp] theorem inr_inj {B A : Type*} [Top B] {a₁ a₂ : A} :
    (inr a₁ : OrdSumHo B A) = inr a₂ ↔ a₁ = a₂ :=
  ⟨fun h ↦ Sum.inr.inj (congrArg OrdSumHo.toSum h), congrArg inr⟩
@[simp] theorem inl_ne_inr {B A : Type*} [Top B] (b : {b : B // b ≠ ⊤}) (a : A) :
    (inl b : OrdSumHo B A) ≠ inr a := fun h ↦ by cases congrArg OrdSumHo.toSum h
@[simp] theorem inr_ne_inl {B A : Type*} [Top B] (a : A) (b : {b : B // b ≠ ⊤}) :
    (inr a : OrdSumHo B A) ≠ inl b := fun h ↦ by cases congrArg OrdSumHo.toSum h

theorem eq_inl_or_inr {B A : Type*} [Top B] (x : OrdSumHo B A) :
    (∃ b, x = inl b) ∨ (∃ a, x = inr a) := by
  rcases x with ⟨b | a⟩; exacts [Or.inl ⟨b, rfl⟩, Or.inr ⟨a, rfl⟩]

instance instFinite {B A : Type*} [Top B] [Finite B] [Finite A] : Finite (OrdSumHo B A) := by
  let _ := Fintype.ofFinite B; let _ := Fintype.ofFinite A; classical
  let _ : Fintype ({b : B // b ≠ ⊤} ⊕ A) := instFintypeSum _ _
  exact Finite.of_equiv ({b : B // b ≠ ⊤} ⊕ A)
    ⟨OrdSumHo.mk, OrdSumHo.toSum, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instTop {B A : Type*} [Top B] [Top A] : Top (OrdSumHo B A) := ⟨inr ⊤⟩
theorem top_eq_inr {B A : Type*} [Top B] [Top A] : (⊤ : OrdSumHo B A) = inr ⊤ := by rfl
instance instBot {B A : Type*} [BooleanAlgebra B] [Nontrivial B] : Bot (OrdSumHo B A) :=
  ⟨inl ⟨⊥, bot_ne_top⟩⟩
theorem bot_eq_inl {B A : Type*} [BooleanAlgebra B] [Nontrivial B] :
    (⊥ : OrdSumHo B A) = inl ⟨⊥, bot_ne_top⟩ := by rfl

/-- Ordinal-sum implication on `OrdSumHo B A`. -/
@[expose] noncomputable def himpOp {B A : Type*} [BooleanAlgebra B] [Top A] [HImp A]
    (x y : OrdSumHo B A) : OrdSumHo B A :=
  match x.toSum, y.toSum with
  | .inl b₁, .inl b₂ => by
    classical exact if h : b₁.1 ≤ b₂.1 then ⊤
      else inl ⟨b₁.1 ⇨ b₂.1, fun heq ↦ h (himp_eq_top_iff.mp heq)⟩
  | .inl _, .inr _ => ⊤
  | .inr _, .inl b => inl b
  | .inr a₁, .inr a₂ => inr (a₁ ⇨ a₂)

noncomputable instance instHImp {B A : Type*} [BooleanAlgebra B] [Top A] [HImp A] :
    HImp (OrdSumHo B A) := ⟨himpOp⟩

@[simp] theorem inl_himp_inl {B A : Type*} [BooleanAlgebra B] [Top A] [HImp A]
    (b₁ b₂ : {b : B // b ≠ ⊤}) [Decidable (b₁.1 ≤ b₂.1)] :
    (inl b₁ : OrdSumHo B A) ⇨ inl b₂ = if h : b₁.1 ≤ b₂.1 then ⊤
      else inl ⟨b₁.1 ⇨ b₂.1, fun heq ↦ h (himp_eq_top_iff.mp heq)⟩ := by
  classical
  change himpOp (inl b₁) (inl b₂) = _; by_cases h : b₁.1 ≤ b₂.1 <;> simp [himpOp, inl, h]

private lemma inl_himp_inl_of_le {B A : Type*} [BooleanAlgebra B] [Top A] [HImp A]
    {b₁ b₂ : {b : B // b ≠ ⊤}} (h : b₁.1 ≤ b₂.1) : (inl b₁ : OrdSumHo B A) ⇨ inl b₂ = ⊤ := by
  classical
  change himpOp (inl b₁) (inl b₂) = ⊤; simp [himpOp, inl, h]

private lemma inl_himp_inl_of_not_le {B A : Type*} [BooleanAlgebra B] [Top A] [HImp A]
    {b₁ b₂ : {b : B // b ≠ ⊤}} (h : ¬ b₁.1 ≤ b₂.1) :
    (inl b₁ : OrdSumHo B A) ⇨ inl b₂ =
      inl ⟨b₁.1 ⇨ b₂.1, fun heq ↦ h (himp_eq_top_iff.mp heq)⟩ := by
  classical
  change himpOp (inl b₁) (inl b₂) = _; simp [himpOp, inl, h]

@[simp] theorem inl_himp_inr {B A : Type*} [BooleanAlgebra B] [Top A] [HImp A]
    (b : {b : B // b ≠ ⊤}) (a : A) : (inl b : OrdSumHo B A) ⇨ inr a = ⊤ := rfl
@[simp] theorem inr_himp_inl {B A : Type*} [BooleanAlgebra B] [Top A] [HImp A]
    (a : A) (b : {b : B // b ≠ ⊤}) : (inr a : OrdSumHo B A) ⇨ inl b = inl b := rfl
@[simp] theorem inr_himp_inr {B A : Type*} [BooleanAlgebra B] [Top A] [HImp A]
    (a₁ a₂ : A) : (inr a₁ : OrdSumHo B A) ⇨ inr a₂ = inr (a₁ ⇨ a₂) := rfl

private lemma top_himp_ord {B A : Type*} [BooleanAlgebra B] [HilbertAlgebra A]
    (x : OrdSumHo B A) : (⊤ : OrdSumHo B A) ⇨ x = x := by
  rcases eq_inl_or_inr x with ⟨b, rfl⟩ | ⟨a, rfl⟩
  exacts [inr_himp_inl ⊤ b, (inr_himp_inr ⊤ a).trans (congrArg inr (HilbertAlgebra.top_himp a))]

private lemma himp_top_ord {B A : Type*} [BooleanAlgebra B] [HilbertAlgebra A]
    (x : OrdSumHo B A) : x ⇨ (⊤ : OrdSumHo B A) = ⊤ := by
  rcases eq_inl_or_inr x with ⟨b, rfl⟩ | ⟨a, rfl⟩
  exacts [inl_himp_inr b ⊤, (inr_himp_inr a ⊤).trans (congrArg inr (HilbertAlgebra.himp_top a))]

private noncomputable def embedB {B A : Type*} [BooleanAlgebra B] [Top A] (b : B) :
    OrdSumHo B A :=
  by classical exact if h : b = ⊤ then ⊤ else inl ⟨b, h⟩
private lemma embedB_top {B A : Type*} [BooleanAlgebra B] [Top A] :
    (embedB ⊤ : OrdSumHo B A) = ⊤ := by classical simp [embedB]
private lemma embedB_of_ne {B A : Type*} [BooleanAlgebra B] [Top A] (b : {x : B // x ≠ ⊤}) :
    (embedB b.1 : OrdSumHo B A) = inl b := by classical simp [embedB, b.2]

private lemma embedB_himp {B A : Type*} [BooleanAlgebra B] [HilbertAlgebra A] (x y : B) :
    (embedB (x ⇨ y) : OrdSumHo B A) = embedB x ⇨ embedB y := by
  classical
  by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤
  · subst hx hy; rw [top_himp, embedB_top, top_himp_ord]
  · subst hx; rw [top_himp, embedB_top, top_himp_ord]
  · subst hy; rw [himp_top, embedB_top, himp_top_ord]
  · rw [show (embedB x : OrdSumHo B A) = inl ⟨x, hx⟩ by (simp [embedB, hx]),
      show (embedB y : OrdSumHo B A) = inl ⟨y, hy⟩ by (simp [embedB, hy])]
    by_cases hle : x ≤ y
    · rw [inl_himp_inl_of_le hle, himp_eq_top_iff.mpr hle, embedB_top]
    · rw [inl_himp_inl_of_not_le hle]; simp [embedB, mt himp_eq_top_iff.mp hle]

private lemma inr_himp_embedB {B A : Type*} [BooleanAlgebra B] [HilbertAlgebra A]
    (a : A) (b : B) : inr a ⇨ (embedB b : OrdSumHo B A) = embedB b := by
  classical
  by_cases hb : b = ⊤ <;> simp [embedB, hb, himp_top_ord]

/-- Hilbert algebra structure on `OrdSumHo B A`. -/
noncomputable instance instHilbertAlgebra {B A : Type*} [BooleanAlgebra B] [HilbertAlgebra A] :
    HilbertAlgebra (OrdSumHo B A) where
  himp_self x := by
    rcases eq_inl_or_inr x with ⟨b, rfl⟩ | ⟨a, rfl⟩
    · exact inl_himp_inl_of_le le_rfl
    · rw [inr_himp_inr, HilbertAlgebra.himp_self, top_eq_inr]
  top_himp x := by exact top_himp_ord x
  himp_distrib x y z := by
    let _ : HilbertAlgebra B := HilbertAlgebra.ofGeneralizedHeytingAlgebra
    rcases eq_inl_or_inr x with ⟨b₁, rfl⟩ | ⟨a₁, rfl⟩ <;>
      rcases eq_inl_or_inr y with ⟨b₂, rfl⟩ | ⟨a₂, rfl⟩ <;>
      rcases eq_inl_or_inr z with ⟨b₃, rfl⟩ | ⟨a₃, rfl⟩
    · simp only [← embedB_of_ne, ← embedB_himp]
      exact congrArg embedB (HilbertAlgebra.himp_distrib b₁.1 b₂.1 b₃.1)
    · simp only [inl_himp_inr, himp_top_ord]
    · simp only [inl_himp_inr, inr_himp_inl, top_himp_ord]
    · simp only [inr_himp_inr, inl_himp_inr, top_himp_ord]
    · simp only [← embedB_of_ne, ← embedB_himp, inr_himp_embedB]
    · simp only [inl_himp_inr, inr_himp_inl, inr_himp_inr, himp_top_ord]
    · simp only [inr_himp_inl, inr_himp_inr]
    · simp only [inr_himp_inr]; exact congrArg inr (HilbertAlgebra.himp_distrib a₁ a₂ a₃)
  himp_comm_antisymm x y := by
    let _ : HilbertAlgebra B := HilbertAlgebra.ofGeneralizedHeytingAlgebra
    rcases eq_inl_or_inr x with ⟨b₁, rfl⟩ | ⟨a₁, rfl⟩ <;>
      rcases eq_inl_or_inr y with ⟨b₂, rfl⟩ | ⟨a₂, rfl⟩
    · simp only [← embedB_of_ne, ← embedB_himp]
      exact congrArg embedB (HilbertAlgebra.himp_comm_antisymm b₁.1 b₂.1)
    · rw [inl_himp_inr, inr_himp_inl, top_himp_ord, top_himp_ord, inl_himp_inr,
        ← embedB_of_ne, ← embedB_himp, HilbertAlgebra.himp_self, embedB_top]
    · rw [inr_himp_inl, inl_himp_inr, top_himp_ord, top_himp_ord, inl_himp_inr,
        ← embedB_of_ne, ← embedB_himp, HilbertAlgebra.himp_self, embedB_top]
    · simp only [inr_himp_inr]; exact congrArg inr (HilbertAlgebra.himp_comm_antisymm a₁ a₂)

noncomputable instance instHilbertZeroLanguageStructure {B A : Type*}
    [BooleanAlgebra B] [Nontrivial B] [HilbertAlgebra A] :
    hilbertZeroLanguage.Structure (OrdSumHo B A) := hilbertZeroStructure (OrdSumHo B A)

theorem zero_imp {B A : Type*} [BooleanAlgebra B] [Nontrivial B] [HilbertAlgebra A]
    (x : OrdSumHo B A) : (⊥ : OrdSumHo B A) ⇨ x = ⊤ := by
  rcases eq_inl_or_inr x with ⟨b, rfl⟩ | ⟨a, rfl⟩
  · rw [bot_eq_inl (B := B) (A := A)]; exact inl_himp_inl_of_le bot_le
  · rw [bot_eq_inl (B := B) (A := A)]; exact inl_himp_inr _ a

end OrdSumHo

/-- Bundled `hilbertZeroLanguage.Structure` on `OrdSumHo B A`. -/
@[expose] noncomputable def ordSumHoBundled (B A : Type w) [BooleanAlgebra B] [Nontrivial B]
    [HilbertAlgebra A] : Bundled.{w} hilbertZeroLanguage.Structure := Bundled.of (OrdSumHo B A)

theorem ordSumHoBundled_mem_varHo (B A : Type w) [BooleanAlgebra B] [Nontrivial B]
    [HilbertAlgebra A] : ordSumHoBundled B A ∈ varHo.{w} :=
  (@mem_varHo_iff (ordSumHoBundled B A)).mpr
    ⟨@HilbertAlgebra.himp_self (OrdSumHo B A) _, @HilbertAlgebra.top_himp (OrdSumHo B A) _,
     @HilbertAlgebra.himp_distrib (OrdSumHo B A) _,
     @HilbertAlgebra.himp_comm_antisymm (OrdSumHo B A) _, fun x ↦ OrdSumHo.zero_imp x⟩

private lemma foldr_ordSumHo_inr {B A : Type*} [BooleanAlgebra B]
    [HilbertAlgebra A] (as : List A) (t : OrdSumHo B A)
    (ht0 : ∀ a : A, OrdSumHo.inr a ⇨ t = t) : (as.map OrdSumHo.inr).foldr (· ⇨ ·) t = t := by
  induction as with
  | nil => rfl
  | cons a tl ih => rw [List.map_cons, List.foldr_cons, ih, ht0 a]

private lemma foldr_ordSumHo_inl_bot {B A : Type*} [BooleanAlgebra B] [Nontrivial B]
    [HilbertAlgebra A] (bs : List {b : B // b ≠ ⊤})
    (hm : (bs.map Subtype.val).foldr (· ⊓ ·) ⊤ ≠ ⊥) :
    (bs.map OrdSumHo.inl : List (OrdSumHo B A)).foldr (· ⇨ ·) ⊥ =
      OrdSumHo.inl ⟨((bs.map Subtype.val).foldr (· ⊓ ·) ⊤)ᶜ,
        fun h ↦ hm (by simpa using congrArg (·ᶜ) h)⟩ := by
  induction bs with
  | nil => simp [OrdSumHo.bot_eq_inl]
  | cons b tl ih =>
    have hm' : b.1 ⊓ (tl.map Subtype.val).foldr (· ⊓ ·) ⊤ ≠ ⊥ := by simpa using hm
    have htl : (tl.map Subtype.val).foldr (· ⊓ ·) ⊤ ≠ ⊥ := fun h ↦ hm' (by rw [h, inf_bot_eq])
    have hnot : ¬ (b.1 ≤ ((tl.map Subtype.val).foldr (· ⊓ ·) ⊤)ᶜ) := fun hle ↦
      hm' (disjoint_iff.mp (le_compl_iff_disjoint_right.mp hle))
    simp only [List.map_cons, List.foldr_cons, ih htl]
    rw [OrdSumHo.inl_himp_inl_of_not_le hnot]
    congr 1; apply Subtype.ext; dsimp only; rw [himp_eq, compl_inf, sup_comm]

/-- **Ordinal Sum Criterion** (Section 8.3): if every finite subdirectly irreducible algebra in
`V ⊆ varHo` is isomorphic to `OrdSumHo B A` for some finite nontrivial Boolean algebra `B` and
finite Hilbert algebra `A`, then `V` is hereditarily structurally complete. -/
theorem ordSumHo_isHereditarilyStructurallyComplete_criterion
    {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)} (hV : IsEquationalVariety V)
    (hVsub : V ⊆ varHo.{w})
    (hord : ∀ D : Bundled.{w} hilbertZeroLanguage.Structure, D ∈ V → Finite D →
      IsSubdirectlyIrreducible hilbertZeroLanguage D →
      ∃ (B : Type w) (_ : BooleanAlgebra B) (_ : Nontrivial B) (_ : Finite B)
        (A : Type w) (_ : HilbertAlgebra A) (_ : Finite A),
        Nonempty (D ≃[hilbertZeroLanguage] OrdSumHo B A)) :
    IsHereditarilyStructurallyComplete V := by
  classical
  refine thm_generators hV hVsub fun D hDV hDfin hDSI op _ ↦ ?_
  obtain ⟨B, instBool, instNt, instBfin, A, instHA, instAfin, ⟨e⟩⟩ := hord D hDV hDfin hDSI
  let _ := instBool; let _ := instNt; let _ := instBfin; let _ := instHA; let _ := instAfin
  let _ := Fintype.ofFinite B; let _ := Fintype.ofFinite A
  obtain ⟨p, hp⟩ := (Finset.univ.filter (· ≠ (⊥ : B))).exists_minimal
    ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ ⊤, top_ne_bot⟩⟩
  have hp_ne : p ≠ (⊥ : B) := (Finset.mem_filter.mp hp.1).2
  have hp_atom : IsAtom p := ⟨hp_ne, fun x hx ↦ by_contra fun hnot ↦
    hx.not_ge (hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnot⟩) hx.le)⟩
  let bList : List {b : B // b ≠ ⊤} :=
    (Finset.univ.filter (fun b : {b : B // b ≠ ⊤} ↦ p ≤ b.1)).toList
  let aList : List A := Finset.univ.toList
  let xs : List (OrdSumHo B A) := bList.map OrdSumHo.inl ++ aList.map OrdSumHo.inr
  have _ : IsHilbertZeroStructure D := mem_varHo_iff.mp (hVsub hDV)
  let instD := hilbertZeroAlgebraOfStructure D; let instBotD := hilbertZeroBotOfStructure D
  have heqD : @hilbertZeroStructure D instD instBotD = D.str :=
    hilbertZeroStructure_of_isHilbertZero _
  let _ := instD; let _ := instBotD
  have he_bot : e.symm (⊥ : OrdSumHo B A) = ⊥ := map_bot_of_str rfl heqD e.symm.toHom
  have he_top : e.symm (⊤ : OrdSumHo B A) = ⊤ := map_top_of_str rfl heqD e.symm.toHom
  have he_himp (u v : OrdSumHo B A) : e.symm (u ⇨ v) = e.symm u ⇨ e.symm v :=
    map_himp_of_str rfl heqD e.symm.toHom u v
  refine ⟨xs.length, fun i ↦ e.symm (xs.get i), ?_, ?_⟩
  · let S := Substructure.closure hilbertZeroLanguage
      (insert op (Set.range fun i ↦ e.symm (xs.get i)))
    have hbot_S : e.symm ⊥ ∈ S :=
      he_bot ▸ foldr_himp_bot_mem_substructure heqD S [] (fun _ h ↦ by cases h)
    have hmem_xs {y : OrdSumHo B A} (hy : y ∈ xs) : e.symm y ∈ S :=
      let ⟨k, hk⟩ := List.mem_iff_get.mp hy; hk ▸ Substructure.subset_closure (Or.inr ⟨k, rfl⟩)
    refine eq_top_iff.mpr fun d _ ↦ ?_; rw [← e.symm_apply_apply d]
    rcases OrdSumHo.eq_inl_or_inr (e d) with ⟨b, hb⟩ | ⟨a, ha⟩
    · rw [hb]; by_cases hb0 : b.1 = ⊥
      · obtain rfl : b = ⟨⊥, bot_ne_top⟩ := Subtype.ext hb0; exact hbot_S
      · by_cases hpb : p ≤ b.1
        · exact hmem_xs (List.mem_append_left _ (List.mem_map.mpr ⟨b, Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpb⟩), rfl⟩))
        · have hpc : p ≤ b.1ᶜ := le_compl_iff_disjoint_right.mpr <| disjoint_iff.mpr <|
            (hp_atom.le_iff.mp inf_le_left).resolve_right fun hpeq ↦ hpb (hpeq ▸ inf_le_right)
          let bc : {x : B // x ≠ ⊤} := ⟨b.1ᶜ, fun h ↦ hb0 (by simpa using congrArg (·ᶜ) h)⟩
          have hbc_mem : e.symm (OrdSumHo.inl bc) ∈ S := hmem_xs (List.mem_append_left _
            (List.mem_map.mpr ⟨bc, Finset.mem_toList.mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_univ bc, hpc⟩), rfl⟩))
          have hnot_le : ¬ (b.1ᶜ ≤ ⊥) := fun hle ↦
            b.2 (by rw [← compl_compl b.1, compl_eq_top]; exact le_bot_iff.mp hle)
          have heq_b : (OrdSumHo.inl bc : OrdSumHo B A) ⇨ ⊥ = OrdSumHo.inl b := by
            rw [OrdSumHo.bot_eq_inl, OrdSumHo.inl_himp_inl_of_not_le hnot_le]
            congr 1; apply Subtype.ext; dsimp only; rw [himp_eq, bot_sup_eq, compl_compl]
          rw [← heq_b, he_himp]; exact himp_mem_substructure_of_str heqD S hbc_mem hbot_S
    · rw [ha]; exact hmem_xs (List.mem_append_right _ (List.mem_map.mpr
        ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩))
  · have hfold (L : List (OrdSumHo B A)) :
        (L.map e.symm).foldr (· ⇨ ·) (e.symm ⊥) = e.symm (L.foldr (· ⇨ ·) ⊥) := by
      induction L with
      | nil => rfl
      | cons u tl ih => rw [List.map_cons, List.foldr_cons, List.foldr_cons, ih, he_himp]
    have hmap_xs : ((List.finRange xs.length).map fun i ↦ e.symm (xs.get i)).foldr (· ⇨ ·) ⊥ =
        e.symm (xs.foldr (· ⇨ ·) ⊥) := by
      rw [← he_bot, show ((List.finRange xs.length).map fun i ↦ e.symm (xs.get i)) =
        xs.map e.symm from List.ext_get (by simp) fun k _ _ ↦ by simp, hfold]
    have hfold_le (L : List {b : B // b ≠ ⊤}) (hL : ∀ b ∈ L, p ≤ b.1) :
        p ≤ (L.map Subtype.val).foldr (· ⊓ ·) ⊤ := by
      induction L with
      | nil => exact le_top
      | cons b tl ih =>
        rw [List.map_cons, List.foldr_cons]
        exact le_inf (hL b List.mem_cons_self) (ih fun b' hb' ↦ hL b' (List.mem_cons_of_mem b hb'))
    have hm_ne : (bList.map Subtype.val).foldr (· ⊓ ·) ⊤ ≠ ⊥ := fun h ↦ hp_ne <|
      le_antisymm (h ▸ hfold_le bList fun b hb ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2)
        bot_le
    have hxs_eq : xs.foldr (· ⇨ ·) ⊥ = OrdSumHo.inl
        ⟨((bList.map Subtype.val).foldr (· ⊓ ·) ⊤)ᶜ,
          fun h ↦ hm_ne (by simpa using congrArg (·ᶜ) h)⟩ := by
      change (bList.map OrdSumHo.inl ++ aList.map OrdSumHo.inr).foldr (· ⇨ ·) ⊥ = _
      rw [List.foldr_append, foldr_ordSumHo_inr _ ⊥ fun a ↦ OrdSumHo.inr_himp_inl a _]
      exact foldr_ordSumHo_inl_bot bList hm_ne
    intro htop; rw [hmap_xs, hxs_eq, ← he_top] at htop
    exact OrdSumHo.inl_ne_inr _ ⊤ (e.symm.injective htop)

end OrdinalSum

/-! ### 2. Applications: `Ho ∩ Mod(H_2)`, `Ho ∩ Mod(B_1)`, and WEM Subreducts -/

section Applications

@[ext] private structure BoolTwo : Type w where
  val : ULift.{w} Bool
  deriving DecidableEq

private noncomputable instance : BooleanAlgebra BoolTwo.{w} :=
  Equiv.booleanAlgebra ⟨fun x ↦ x.val.down, fun b ↦ ⟨ULift.up b⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private instance : Nontrivial BoolTwo.{w} :=
  ⟨⟨ULift.up false⟩, ⟨ULift.up true⟩, fun h ↦ by cases congrArg (fun x ↦ x.val.down) h⟩
private instance : Finite BoolTwo.{w} :=
  Finite.of_equiv (ULift.{w} Bool) ⟨BoolTwo.mk, BoolTwo.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma boolTwo_eq_bot_or_top (b : BoolTwo.{w}) : b = ⊥ ∨ b = ⊤ := by
  rcases b with ⟨⟨_ | _⟩⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma twoHo_equiv_ordSum_punit :
    Nonempty (TwoHo.{w} ≃[hilbertZeroLanguage] OrdSumHo BoolTwo.{w} PUnit.{w + 1}) := by
  let f : TwoHo.{w} → OrdSumHo BoolTwo.{w} PUnit.{w + 1} := fun x ↦ if x.toBool.down then ⊤ else ⊥
  let g : OrdSumHo BoolTwo.{w} PUnit.{w + 1} → TwoHo.{w} := fun y ↦
    match y.toSum with | .inl _ => TwoHi.zero | .inr _ => TwoHi.one
  have hB_eq (b : {b : BoolTwo.{w} // b ≠ ⊤}) : b = ⟨⊥, bot_ne_top⟩ :=
    Subtype.ext ((boolTwo_eq_bot_or_top b.1).resolve_right b.2)
  refine ⟨⟨⟨f, g, fun x ↦ by rcases TwoHi.eq_zero_or_one x with rfl | rfl <;> rfl,
    fun y ↦ by
      rcases OrdSumHo.eq_inl_or_inr y with ⟨b, rfl⟩ | ⟨⟨⟩, rfl⟩
      · rw [hB_eq b]; rfl
      · rfl⟩,
    fun {n} fn xs ↦ ?_, fun r _ ↦ isEmptyElim r⟩⟩
  cases fn with
  | one | zero => rfl
  | imp =>
    change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
    rcases TwoHi.eq_zero_or_one (xs 0) with h0 | h0 <;>
      rcases TwoHi.eq_zero_or_one (xs 1) with h1 | h1 <;> rw [h0, h1]
    exacts [(OrdSumHo.zero_imp (⊥ : OrdSumHo BoolTwo.{w} PUnit.{w + 1})).symm,
      (OrdSumHo.zero_imp (⊤ : OrdSumHo BoolTwo.{w} PUnit.{w + 1})).symm,
      (HilbertAlgebra.top_himp (⊥ : OrdSumHo BoolTwo.{w} PUnit.{w + 1})).symm,
      (HilbertAlgebra.himp_self (⊤ : OrdSumHo BoolTwo.{w} PUnit.{w + 1})).symm]

private lemma ordSum_boolTwo_of_ne_bot_imp_eq_bot {D : Type w} [HilbertAlgebra D] [Bot D]
    [Finite D] (hz : ∀ x : D, (⊥ : D) ⇨ x = ⊤) (hnot_bot : ∀ x : D, x ≠ ⊥ → x ⇨ ⊥ = ⊥)
    (h2lt : (2 : Cardinal.{w}) < Cardinal.mk D) :
    let _ := hilbertZeroStructure D
    ∃ (A : Type w) (_ : HilbertAlgebra A) (_ : Finite A),
      Nonempty (D ≃[hilbertZeroLanguage] OrdSumHo BoolTwo.{w} A) := by
  classical
  let _ := hilbertZeroStructure D
  have hbot_ne_top : (⊥ : D) ≠ ⊤ := fun hbt ↦ by
    have hle := Cardinal.mk_le_of_surjective (f := fun _ : PUnit.{w + 1} ↦ (⊥ : D)) fun x ↦
      ⟨PUnit.unit, by
        have h := hz x; rw [hbt, HilbertAlgebra.top_himp] at h; exact hbt.trans h.symm⟩
    rw [Cardinal.mk_fintype PUnit.{w + 1}, Fintype.card_punit] at hle
    exact not_lt_of_ge (hle.trans one_le_two) h2lt
  have h_imp_ne_bot {x y : D} (hx : x ≠ ⊥) (hy : y ≠ ⊥) : x ⇨ y ≠ ⊥ := fun heq ↦
    hy (HilbertAlgebra.eq_of_himp_eq_top
      (by rw [← heq]; exact HilbertAlgebra.himp_self_right y x) (hz y))
  let A : Type w := {x : D // x ≠ ⊥}
  let instHA : HilbertAlgebra A :=
    { top := ⟨⊤, hbot_ne_top.symm⟩, himp x y := ⟨x.1 ⇨ y.1, h_imp_ne_bot x.2 y.2⟩
      himp_self _ := Subtype.ext (HilbertAlgebra.himp_self _)
      top_himp _ := Subtype.ext (HilbertAlgebra.top_himp _)
      himp_distrib _ _ _ := Subtype.ext (HilbertAlgebra.himp_distrib _ _ _)
      himp_comm_antisymm _ _ := Subtype.ext (HilbertAlgebra.himp_comm_antisymm _ _) }
  let f : D → OrdSumHo BoolTwo.{w} A := fun x ↦ if hx : x = ⊥ then ⊥ else OrdSumHo.inr ⟨x, hx⟩
  let g : OrdSumHo BoolTwo.{w} A → D := fun y ↦
    match y.toSum with | .inl _ => ⊥ | .inr a => a.1
  have hif0 : f ⊥ = ⊥ := by simp [f]
  have hif1 : f ⊤ = ⊤ :=
    (dite_eq_right hbot_ne_top.symm : f ⊤ = OrdSumHo.inr ⟨⊤, hbot_ne_top.symm⟩)
  have hif_ne {z : D} (hz' : z ≠ ⊥) : f z = OrdSumHo.inr ⟨z, hz'⟩ := by simp [f, hz']
  refine ⟨A, instHA, inferInstance, ⟨⟨⟨f, g, fun x ↦ ?_, fun y ↦ ?_⟩,
    fun {n} fn xs ↦ ?_, fun r _ ↦ isEmptyElim r⟩⟩⟩
  · dsimp only [f, g]; split_ifs with hx <;> [exact hx.symm; rfl]
  · rcases OrdSumHo.eq_inl_or_inr y with ⟨b, rfl⟩ | ⟨a, rfl⟩
    · obtain rfl : b = ⟨⊥, bot_ne_top⟩ :=
        Subtype.ext ((boolTwo_eq_bot_or_top b.1).resolve_right b.2)
      rw [← OrdSumHo.bot_eq_inl]; exact hif0
    · exact hif_ne a.2
  · cases fn with
    | one => exact hif1
    | zero => exact hif0
    | imp =>
      change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
      by_cases h0 : xs 0 = ⊥ <;> by_cases h1 : xs 1 = ⊥
      · rw [h0, h1, hz ⊥, hif1, hif0, OrdSumHo.zero_imp]
      · rw [h0, hz (xs 1), hif1, hif0, hif_ne h1, OrdSumHo.zero_imp]
      · rw [h1, hnot_bot _ h0, hif0, hif_ne h0, OrdSumHo.bot_eq_inl, OrdSumHo.inr_himp_inl]
      · rw [hif_ne (h_imp_ne_bot h0 h1), hif_ne h0, hif_ne h1, OrdSumHo.inr_himp_inr]; rfl

private lemma not_two_lt_card_ordSumHo {D : Type w} [HilbertAlgebra D] [Bot D]
    (hD : let _ := hilbertZeroStructure D
      Bundled.of (c := hilbertZeroLanguage.Structure) D ∈ varHo.{w})
    (hDSI : let _ := hilbertZeroStructure D
      IsSubdirectlyIrreducible hilbertZeroLanguage D)
    (hcard : ¬ (2 : Cardinal.{w}) < Cardinal.mk D) :
    let _ := hilbertZeroStructure D
    ∃ (B : Type w) (_ : BooleanAlgebra B) (_ : Nontrivial B) (_ : Finite B)
      (A : Type w) (_ : HilbertAlgebra A) (_ : Finite A),
      Nonempty (D ≃[hilbertZeroLanguage] OrdSumHo B A) := by
  let _ := hilbertZeroStructure D
  obtain ⟨op, hop⟩ := (lemma_1_fregean_si hilbertZeroOneTerm isFregean_varHo hD).mp hDSI
  have _ : Nontrivial (Bundled.of (c := hilbertZeroLanguage.Structure) D) := hDSI.nontrivial
  obtain ⟨e⟩ := simple_varHo_equiv_twoHo hD
    (isSimpleStructure_of_not_two_lt_card hilbertZeroOneTerm hcard hop)
  obtain ⟨e2⟩ := twoHo_equiv_ordSum_punit.{w}
  exact ⟨BoolTwo.{w}, inferInstance, inferInstance, inferInstance,
    PUnit.{w + 1}, inferInstance, inferInstance, ⟨e2.comp e⟩⟩

private lemma ordSum_boolTwo_of_ne_bot_imp_eq_bot_or_simple {D : Type w} [HilbertAlgebra D] [Bot D]
    [Finite D]
    (hD : let _ := hilbertZeroStructure D
      Bundled.of (c := hilbertZeroLanguage.Structure) D ∈ varHo.{w})
    (hDSI : let _ := hilbertZeroStructure D
      IsSubdirectlyIrreducible hilbertZeroLanguage D)
    (hnot_bot : (2 : Cardinal.{w}) < Cardinal.mk D → ∀ x : D, x ≠ ⊥ → x ⇨ ⊥ = ⊥) :
    let _ := hilbertZeroStructure D
    ∃ (B : Type w) (_ : BooleanAlgebra B) (_ : Nontrivial B) (_ : Finite B)
      (A : Type w) (_ : HilbertAlgebra A) (_ : Finite A),
      Nonempty (D ≃[hilbertZeroLanguage] OrdSumHo B A) := by
  by_cases hcard : (2 : Cardinal.{w}) < Cardinal.mk D
  · have hz : ∀ x : D, (⊥ : D) ⇨ x = ⊤ :=
      zero_himp_of_str rfl (mem_varHo_iff.mp hD)
    obtain ⟨A, instHA, instAfin, ⟨e⟩⟩ := ordSum_boolTwo_of_ne_bot_imp_eq_bot
      hz (hnot_bot hcard) hcard
    exact ⟨BoolTwo.{w}, inferInstance, inferInstance, inferInstance, A, instHA, instAfin, ⟨e⟩⟩
  · exact not_two_lt_card_ordSumHo hD hDSI hcard

private lemma isEquationalVariety_varHo_inter_H2 :
    IsEquationalVariety (varHo.{w} ∩ {A | hilbertZeroToHilbert A ∈ varHik.{w} 2}) := by
  have h : (varHo.{w} ∩ {A | hilbertZeroToHilbert A ∈ varHik.{w} 2}) =
      zeroLiftVariety (varHik.{w} 2) := by ext A; simp [zeroLiftVariety_def]
  exact h ▸ isEquationalVariety_zeroLiftVariety (isEquationalVariety_varHik 2)

private lemma isEquationalVariety_varHo_inter_B1 :
    IsEquationalVariety (varHo.{w} ∩ {A | hilbertZeroToHilbert A ∈ varHbk.{w} 1}) := by
  have h : (varHo.{w} ∩ {A | hilbertZeroToHilbert A ∈ varHbk.{w} 1}) =
      zeroLiftVariety (varHbk.{w} 1) := by ext A; simp [zeroLiftVariety_def]
  exact h ▸ isEquationalVariety_zeroLiftVariety (isEquationalVariety_varHbk 1)

private lemma not_rel_bot_of_cmPoset_hi {S : Type w} [HilbertAlgebra S] [Bot S]
    (hz : ∀ x : S, (⊥ : S) ⇨ x = ⊤) (μ : @CmPoset hilbertLanguage S (hilbertStructure S)) :
    ¬ μ.1 (⊤ : S) (⊥ : S) := by
  let _ := hilbertStructure S; intro hrel
  have htop (x : S) : μ.1 x ⊤ := by
    have h1 := μ.1.fun_equiv (f := HilbertOp.imp) (x := ![⊤, x]) (y := ![⊥, x]) fun i ↦ by
      fin_cases i; exacts [hrel, μ.1.refl x]
    change μ.1 (⊤ ⇨ x) (⊥ ⇨ x) at h1; rwa [HilbertAlgebra.top_himp, hz x] at h1
  exact (lt_cmCover μ).ne_top (Congruence.ext fun x y ↦
    ⟨fun _ ↦ trivial, fun _ ↦ μ.1.trans (htop x) (μ.1.symm (htop y))⟩)

private lemma discrete_hilbert_equiv_boolean {S : Type w} [HilbertAlgebra S] [Bot S] [Finite S]
    [Nontrivial S] (hz : ∀ x : S, (⊥ : S) ⇨ x = ⊤)
    (hdisc : ∀ μ ν : @CmPoset hilbertLanguage S (hilbertStructure S), μ ≤ ν → μ = ν) :
    let _ := hilbertZeroStructure S
    ∃ (B : Type w) (_ : BooleanAlgebra B) (_ : Nontrivial B) (_ : Finite B),
      let _ : HilbertAlgebra B := HilbertAlgebra.ofGeneralizedHeytingAlgebra
      let _ := hilbertZeroStructure B
      Nonempty (S ≃[hilbertZeroLanguage] B) := by
  let _ := hilbertStructure S; let _ := hilbertZeroStructure S
  let P := CmPoset hilbertLanguage S; let _ := cmPoset_finite_of_finite hilbertLanguage S
  let _ : HilbertAlgebra (Set P) := HilbertAlgebra.ofGeneralizedHeytingAlgebra
  let _ := hilbertZeroStructure (Set P)
  have hPne : Nonempty P := by
    obtain ⟨_, _, hxy⟩ := ‹Nontrivial S›
    obtain ⟨μ₀, hμ₀⟩ := Congruence.exists_maximal_not_rel (L := hilbertLanguage) hxy
    exact ⟨⟨μ₀, Congruence.isCompletelyMeetIrred_of_maximal_not_rel hμ₀⟩⟩
  have hNtB : Nontrivial (Set P) :=
    ⟨Set.univ, ∅, fun h ↦ by obtain ⟨p⟩ := hPne; exact (Set.ext_iff.mp h p).mp trivial⟩
  have hcov_top (μ : P) : cmCover μ.1 = ⊤ := by
    rw [cmCover_eq_sInf_cmPoset μ]
    have : IsEmpty {ν : P // μ < ν} := ⟨fun ν ↦ ν.2.ne (hdisc μ ν.1 ν.2.le)⟩
    exact iInf_of_empty _
  have hS_bot : (cmMapS S (⊥ : S) : Set P) = Set.univ := by
    ext μ; rw [SetLike.mem_coe, mem_cmMapS_iff, mem_cmMapSSet_iff, oneVal_hi S]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hlt : μ.1 < μ.1 ⊔ Congruence.principal (⊤ : S) ⊥ := lt_of_le_of_ne le_sup_left fun heq ↦
      not_rel_bot_of_cmPoset_hi hz μ ((heq ▸ le_sup_right) (Congruence.self_principal (⊤ : S) ⊥))
    exact (top_unique (hcov_top μ ▸ cmCover_le_of_lt hlt)).trans (hcov_top μ).symm
  have hS_top : (cmMapS S (⊤ : S) : Set P) = ∅ := by rw [cmMapS_top, AcAlg.coe_top]
  have hS_himp (a b : S) : (cmMapS S (a ⇨ b) : Set P) = (cmMapS S b : Set P) \ cmMapS S a := by
    ext μ; rw [SetLike.mem_coe, cmMapS_himp, AcAlg.mem_himp_iff, Set.mem_sdiff, SetLike.mem_coe,
      SetLike.mem_coe]
    exact ⟨fun ⟨hμb, hnot⟩ ↦ ⟨hμb, fun hμa ↦ hnot μ hμa le_rfl⟩,
      fun ⟨hμb, hμa⟩ ↦ ⟨hμb, fun ν hν hle ↦ hμa (hdisc μ ν hle ▸ hν)⟩⟩
  let φ : S → Set P := fun a ↦ (cmMapS S a : Set P)ᶜ
  refine ⟨Set P, inferInstance, hNtB, inferInstance, ⟨Language.Equiv.ofBijective
    ⟨φ, fun {m} fn xs ↦ ?_, fun r _ ↦ isEmptyElim r⟩
    ⟨fun a b hab ↦ cmMapS_injective S (SetLike.coe_injective (compl_injective hab)), fun Y ↦ by
      obtain ⟨b, hb⟩ := thm_transit_hi (⊥ : S) (L := Yᶜ) fun p _ ↦ by
        rw [← mem_cmMapS_iff]; exact (Set.ext_iff.mp hS_bot p).mpr trivial
      exact ⟨b, by change φ b = Y; dsimp only [φ]; rw [hb, compl_compl]⟩⟩⟩⟩
  cases fn with
  | one => change φ ⊤ = ⊤; dsimp only [φ]; rw [hS_top, Set.compl_empty]; rfl
  | zero => change φ ⊥ = ⊥; dsimp only [φ]; rw [hS_bot, Set.compl_univ]; rfl
  | imp =>
    change φ (xs 0 ⇨ xs 1) = φ (xs 0) ⇨ φ (xs 1)
    dsimp only [φ]; rw [hS_himp, Set.compl_sdiff, himp_eq, compl_compl, sup_comm]

private noncomputable def mastingEquivOrdSumHo {S B : Type w} [HilbertAlgebra S] [Bot S]
    [BooleanAlgebra B] [Nontrivial B]
    (e : @Language.Equiv hilbertZeroLanguage S B (hilbertZeroStructure S)
      (@hilbertZeroStructure B (@HilbertAlgebra.ofGeneralizedHeytingAlgebra B _) _)) :
    @Language.Equiv hilbertZeroLanguage (Masting S) (OrdSumHo B TwoHi.{w})
      (@hilbertZeroStructure (Masting S) _ mastingBot) _ := by
  let _ := hilbertZeroStructure S; let _ : Bot (Masting S) := mastingBot (A := S)
  let _ := hilbertZeroStructure (Masting S)
  let _ : HilbertAlgebra B := HilbertAlgebra.ofGeneralizedHeytingAlgebra
  let _ := hilbertZeroStructure B
  have he_bot : e ⊥ = ⊥ := map_bot_of_str rfl rfl e.toHom
  have he_top : e ⊤ = ⊤ := map_top_of_str rfl rfl e.toHom
  have he_himp (x y : S) : e (x ⇨ y) = e x ⇨ e y := map_himp_of_str rfl rfl e.toHom x y
  classical
  let f : Masting S → OrdSumHo B TwoHi.{w} := fun x ↦
    x.toOption.elim ⊤ fun s ↦ if h : e s = ⊤ then OrdSumHo.inr TwoHi.zero else OrdSumHo.inl ⟨e s, h⟩
  let g : OrdSumHo B TwoHi.{w} → Masting S := fun y ↦ match y.toSum with
    | .inl b => Masting.of (e.symm b.1) | .inr a => if a = TwoHi.one then ⊤ else Masting.op
  have hf_top : f ⊤ = ⊤ := by dsimp only [f]; rw [Masting.toOption_top, Option.elim_none]
  have hf_of_top {s : S} (hs : e s = ⊤) : f (Masting.of s) = OrdSumHo.inr TwoHi.zero := by
    dsimp only [f]; rw [Masting.toOption_of, Option.elim_some]; split_ifs; rfl
  have hf_of_ne {s : S} (hs : e s ≠ ⊤) : f (Masting.of s) = OrdSumHo.inl ⟨e s, hs⟩ := by
    dsimp only [f]; rw [Masting.toOption_of, Option.elim_some]; exact dite_eq_right hs
  have hg_inl (b : {b : B // b ≠ ⊤}) : g (OrdSumHo.inl b) = Masting.of (e.symm b.1) := rfl
  have hg_zero : g (OrdSumHo.inr TwoHi.zero) = Masting.op := by
    change (if TwoHi.zero = TwoHi.one then ⊤ else Masting.op) = Masting.op
    exact ite_eq_right_iff.mpr fun h ↦ absurd h TwoHi.zero_ne_one
  have hg_one : g (OrdSumHo.inr TwoHi.one) = ⊤ := by
    change (if TwoHi.one = TwoHi.one then ⊤ else Masting.op) = ⊤
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  refine ⟨⟨f, g, fun x ↦ ?_, fun y ↦ ?_⟩, fun {m} fn xs ↦ ?_, fun r _ ↦ isEmptyElim r⟩
  · rcases Masting.eq_top_or_exists_of x with rfl | ⟨s, rfl⟩
    · rw [hf_top, OrdSumHo.top_eq_inr, TwoHi.top_eq_one, hg_one]
    · by_cases hs : e s = ⊤
      · rw [hf_of_top hs, hg_zero, Masting.op_def, ← Masting.of_def,
          e.injective (hs.trans he_top.symm)]
      · rw [hf_of_ne hs, hg_inl, e.symm_apply_apply]
  · rcases OrdSumHo.eq_inl_or_inr y with ⟨⟨b, hb⟩, rfl⟩ | ⟨a, rfl⟩
    · have hb' : e (e.symm b) ≠ ⊤ := fun h ↦ hb (by rwa [e.apply_symm_apply] at h)
      rw [hg_inl, hf_of_ne hb']; exact congrArg OrdSumHo.inl (Subtype.ext (e.apply_symm_apply b))
    · rcases TwoHi.eq_zero_or_one a with rfl | rfl
      · rw [hg_zero, Masting.op_def, ← Masting.of_def, hf_of_top he_top]
      · rw [hg_one, hf_top, OrdSumHo.top_eq_inr, TwoHi.top_eq_one]
  · cases fn with
    | one => exact hf_top
    | zero =>
      change f (Masting.of (⊥ : S)) = ⊥
      rw [hf_of_ne (he_bot ▸ bot_ne_top), OrdSumHo.bot_eq_inl]
      exact congrArg OrdSumHo.inl (Subtype.ext he_bot)
    | imp =>
      change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
      rcases Masting.eq_top_or_exists_of (xs 0) with h0 | ⟨a, h0⟩ <;>
        rcases Masting.eq_top_or_exists_of (xs 1) with h1 | ⟨b, h1⟩ <;> rw [h0, h1]
      · rw [HilbertAlgebra.himp_top, hf_top, HilbertAlgebra.himp_top]
      · rw [HilbertAlgebra.top_himp, hf_top, HilbertAlgebra.top_himp]
      · rw [HilbertAlgebra.himp_top, hf_top, HilbertAlgebra.himp_top]
      · have hiff : a ⇨ b = ⊤ ↔ e a ≤ e b := by
          rw [← himp_eq_top_iff, ← he_himp]
          exact ⟨fun h ↦ h ▸ he_top, fun h ↦ e.injective (h.trans he_top.symm)⟩
        by_cases hle : e a ≤ e b
        · rw [Masting.of_himp_of_eq_top (hiff.mpr hle), hf_top]
          by_cases ha : e a = ⊤ <;> by_cases hb : e b = ⊤
          · rw [hf_of_top ha, hf_of_top hb, OrdSumHo.inr_himp_inr, TwoHi.himp_eq]; rfl
          · exact absurd (top_unique (ha ▸ hle)) hb
          · rw [hf_of_ne ha, hf_of_top hb, OrdSumHo.inl_himp_inr]
          · rw [hf_of_ne ha, hf_of_ne hb, OrdSumHo.inl_himp_inl_of_le hle]
        · have hab : a ⇨ b ≠ ⊤ := fun h ↦ hle (hiff.mp h)
          have hb : e b ≠ ⊤ := fun h ↦ hle (h ▸ le_top)
          have heab : e (a ⇨ b) ≠ ⊤ := fun h ↦ hle (himp_eq_top_iff.mp (he_himp a b ▸ h))
          rw [Masting.of_himp_of, ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
            hf_of_ne heab, hf_of_ne hb]
          by_cases ha : e a = ⊤
          · rw [hf_of_top ha, OrdSumHo.inr_himp_inl]
            exact congrArg OrdSumHo.inl (Subtype.ext ((he_himp a b).trans (by rw [ha, top_himp])))
          · rw [hf_of_ne ha, OrdSumHo.inl_himp_inl_of_not_le hle]
            exact congrArg OrdSumHo.inl (Subtype.ext (he_himp a b))

/-- **Height-2 Application** (Section 8.3): `Ho ∩ Mod(H_2)` is hereditarily structurally
complete. -/
theorem varHo_inter_H2_isHereditarilyStructurallyComplete :
    IsHereditarilyStructurallyComplete
      (varHo.{w} ∩ {A | hilbertZeroToHilbert A ∈ varHik.{w} 2}) := by
  refine ordSumHo_isHereditarilyStructurallyComplete_criterion isEquationalVariety_varHo_inter_H2
    Set.inter_subset_left fun ⟨D, dstr⟩ hD hDfin hDSI ↦ ?_
  obtain ⟨instD, instBotD, rfl⟩ := exists_hilbertZeroStr dstr (mem_varHo_iff.mp hD.1)
  by_cases hcard : (2 : Cardinal.{w}) < Cardinal.mk D
  · let _ := instD; let _ := instBotD; let _ := hilbertZeroStructure D
    let μ : CmPoset hilbertZeroLanguage D := ⟨⊥, isSubdirectlyIrreducible_iff.mp hDSI⟩
    let γ := cmCover μ.1
    have hγ_ne : γ ≠ ⊤ := fun hγ_top ↦ by
      have hS : IsSimpleStructure hilbertZeroLanguage D := ⟨hDSI.nontrivial, fun c ↦ by
        by_cases hc : c = ⊥; · exact Or.inl hc
        exact Or.inr (top_unique (hγ_top ▸ cmCover_le_of_lt (lt_of_le_of_ne bot_le (Ne.symm hc))))⟩
      obtain ⟨e⟩ := simple_varHo_equiv_twoHo hD.1 hS
      have hmk := Cardinal.mk_congr e.toEquiv
      rw [Cardinal.mk_fintype TwoHo.{w}, show Fintype.card TwoHo.{w} = 2 from rfl] at hmk
      exact not_lt_of_ge hmk.le hcard
    have _ : Finite γ.Quotient := Finite.of_surjective γ.quotMk γ.quotMk_surjective
    have _ : Nontrivial γ.Quotient := (Congruence.nontrivial_quotient_iff γ).mpr hγ_ne
    have hS_ho := isEquationalVariety_varHo.quotient_mem hD.1 γ
    let instS := quotHilbertZeroAlgebra hD.1 γ; let instBotS := quotHilbertZeroBot γ
    have heqS : @hilbertZeroStructure γ.Quotient instS instBotS = γ.instStructureQuotient :=
      hilbertZeroStructure_quotHilbertZeroAlgebra hD.1 γ
    let _ := instS; let _ := instBotS
    have hdisc : ∀ ν₁ ν₂ : @CmPoset hilbertLanguage γ.Quotient (hilbertStructure γ.Quotient),
        ν₁ ≤ ν₂ → ν₁ = ν₂ := fun ν₁ ν₂ h12 ↦ by
      by_contra hne
      let eS := (structureCongrCmPosetOrderIso heqS.symm).trans
        (localCmPosetZeroOrderIso γ.Quotient)
      let ρ₁ : @CmPoset hilbertZeroLanguage D (hilbertZeroStructure D) :=
        ⟨(γ.correspondence.symm (eS.symm ν₁).1).1,
          local_isCompletelyMeetIrred_correspondence_symm γ (eS.symm ν₁).2⟩
      let ρ₂ : @CmPoset hilbertZeroLanguage D (hilbertZeroStructure D) :=
        ⟨(γ.correspondence.symm (eS.symm ν₂).1).1,
          local_isCompletelyMeetIrred_correspondence_symm γ (eS.symm ν₂).2⟩
      have hlt1 : μ < ρ₁ := Subtype.mk_lt_mk.mpr
        ((lt_cmCover μ).trans_le (γ.correspondence.symm (eS.symm ν₁).1).2)
      have hlt2 : ρ₁ < ρ₂ := Subtype.coe_lt_coe.mpr
        (γ.correspondence.symm.lt_iff_lt.mpr (eS.symm.lt_iff_lt.mpr (lt_of_le_of_ne h12 hne)))
      let eD := localCmPosetZeroOrderIso D; let _ := hilbertStructure D
      have hH2 : Bundled.of (c := hilbertLanguage.Structure) D ∈ varHik.{w} 2 := by
        have h2 := hD.2; dsimp only [Set.mem_ofPred_eq] at h2
        rwa [bundled_hilbertZeroToHilbert_eq D] at h2
      have hlen := (cmPosetHeightLe_def _ _).mp ((mem_varHik_iff_cmPosetHeightLe
        (mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure D)) 2).mp hH2) 3
        ![eD μ, eD ρ₁, eD ρ₂] fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> (first | contradiction | exact eD.lt_iff_lt.mpr hlt1 |
            exact eD.lt_iff_lt.mpr (hlt1.trans hlt2) | exact eD.lt_iff_lt.mpr hlt2)
      omega
    obtain ⟨B, instBool, instNt, instBfin, ⟨eSB⟩⟩ :=
      discrete_hilbert_equiv_boolean (zero_himp_of_str heqS (mem_varHo_iff.mp hS_ho)) hdisc
    let _ := instBool; let _ := instNt; let _ := instBfin
    obtain ⟨eMast, _⟩ := masting_quot_equiv_of_cm_ho hD.1 μ
    let _ := mastingBot (A := γ.Quotient); let _ := hilbertZeroStructure (Masting γ.Quotient)
    exact ⟨B, instBool, instNt, instBfin, TwoHi.{w}, inferInstance, inferInstance,
      ⟨((mastingEquivOrdSumHo eSB).comp eMast).comp (localQuotientBotEquiv D).symm⟩⟩
  · exact not_two_lt_card_ordSumHo hD.1 hDSI hcard

/-- **Bounded-Width-1 Application** (Section 8.3): `Ho ∩ Mod(B_1)` (linear Hilbert algebras with
zero) is hereditarily structurally complete. -/
theorem varHo_inter_B1_isHereditarilyStructurallyComplete :
    IsHereditarilyStructurallyComplete
      (varHo.{w} ∩ {A | hilbertZeroToHilbert A ∈ varHbk.{w} 1}) := by
  refine ordSumHo_isHereditarilyStructurallyComplete_criterion isEquationalVariety_varHo_inter_B1
    Set.inter_subset_left fun ⟨D, dstr⟩ hD hDfin hDSI ↦ ?_
  have hZD := mem_varHo_iff.mp hD.1
  obtain ⟨instD, instBotD, rfl⟩ := exists_hilbertZeroStr dstr hZD
  refine ordSum_boolTwo_of_ne_bot_imp_eq_bot_or_simple hD.1 hDSI fun _ ↦ ?_
  let _ := instD; let _ := instBotD; let _ := hilbertZeroStructure D; let _ := hilbertStructure D
  have hB1 : Bundled.of (c := hilbertLanguage.Structure) D ∈ varHbk.{w} 1 := by
    have h1 := hD.2; dsimp only [Set.mem_ofPred_eq] at h1
    rwa [bundled_hilbertZeroToHilbert_eq D] at h1
  have hbw := (mem_varHbk_iff_cmPosetBoundedWidth (mem_varHi_iff.mpr
    (instIsHilbertStructureOfHilbertStructure D)) 1).mp hB1
  let lb : CmPoset hilbertLanguage D :=
    localCmPosetZeroOrderIso D ⟨⊥, isSubdirectlyIrreducible_iff.mp hDSI⟩
  have hlb (ρ : CmPoset hilbertLanguage D) : lb ≤ ρ := by
    rw [← (localCmPosetZeroOrderIso D).apply_symm_apply ρ]
    exact (localCmPosetZeroOrderIso D).le_iff_le.mpr (Subtype.mk_le_mk.mpr bot_le)
  have hlin (μ ν : CmPoset hilbertLanguage D) : μ ≤ ν ∨ ν ≤ μ := by
    by_contra hno; push Not at hno
    have hm := (cmPosetBoundedWidth_def _ _).mp hbw 2 ![μ, ν] lb (fun i ↦ hlb _)
      fun i j _ ↦ by fin_cases i <;> fin_cases j <;> (first | contradiction | exact hno.1 |
        exact hno.2)
    omega
  let _ := hDSI.nontrivial
  obtain ⟨m, hm⟩ : (cmMapS D (⊥ : D) : Set (CmPoset hilbertLanguage D)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hemp
    exact bot_ne_top_of_varHo rfl hZD (cmMapS_injective D (SetLike.coe_injective (by
      rw [hemp, cmMapS_top, AcAlg.coe_top])))
  have hm_top (ρ : CmPoset hilbertLanguage D) : ρ ≤ m := by
    rcases hlin ρ m with hle | hle; · exact hle
    by_cases heq : m = ρ; · exact heq ▸ le_rfl
    have hcov : m.1 ⊔ Congruence.principal (L := hilbertLanguage) (⊤ : D) ⊥ = cmCover m.1 := by
      rw [← oneVal_hi D, ← mem_cmMapSSet_iff, ← mem_cmMapS_iff]; exact hm
    have hpri : Congruence.principal (L := hilbertLanguage) (⊤ : D) ⊥ ≤ ρ.1 :=
      le_sup_right.trans
        (hcov.trans_le (cmCover_le_of_lt (lt_of_le_of_ne hle (mt Subtype.ext heq))))
    exact absurd (hpri (Congruence.self_principal _ _)) (not_rel_bot_of_cmPoset_hi hZD.zero_imp ρ)
  have hbot_sing (ρ : CmPoset hilbertLanguage D) (hρ : ρ ∈ cmMapS D (⊥ : D)) : ρ = m :=
    (cmMapS D (⊥ : D)).toAntichain.isAntichain.eq
      (AcAlg.mem_coe_antichain.mpr hρ) (AcAlg.mem_coe_antichain.mpr hm) (hm_top ρ)
  intro x hx
  by_cases hmx : m ∈ cmMapS D x
  · exfalso; apply hx; apply HilbertAlgebra.eq_of_himp_eq_top _ (hZD.zero_imp x)
    apply cmMapS_injective D; apply SetLike.coe_injective; rw [cmMapS_top, AcAlg.coe_top]; ext ρ
    simp only [SetLike.mem_coe, cmMapS_himp, AcAlg.mem_himp_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun _ hfor ↦ hfor m hmx (hm_top ρ)
  · apply cmMapS_injective D; apply SetLike.coe_injective; ext ρ
    simp only [SetLike.mem_coe, cmMapS_himp, AcAlg.mem_himp_iff]
    refine ⟨fun ⟨hρbot, _⟩ ↦ (hbot_sing ρ hρbot).symm ▸ hm, fun hρbot ↦ ?_⟩
    obtain rfl : ρ = m := hbot_sing ρ hρbot
    exact ⟨hm, fun ν hν hle ↦ hmx (le_antisymm (hm_top ν) hle ▸ hν)⟩

/-- Weak excluded middle equation `((x ⇨ 0) ⇨ y) ⊓ (((x ⇨ 0) ⇨ 0) ⇨ y) = y` in
`brouwerianZeroLanguage`. -/
def wemEq : brouwerianZeroLanguage.FinEquation :=
  ⟨2, brouwerianZeroInfTerm
      (brouwerianZeroImpTerm (brouwerianZeroImpTerm (.var 0) brouwerianZeroTerm) (.var 1))
      (brouwerianZeroImpTerm
        (brouwerianZeroImpTerm (brouwerianZeroImpTerm (.var 0) brouwerianZeroTerm)
          brouwerianZeroTerm) (.var 1)), .var 1⟩

theorem wemEq_def : wemEq = ⟨2, brouwerianZeroInfTerm
    (brouwerianZeroImpTerm (brouwerianZeroImpTerm (.var 0) brouwerianZeroTerm) (.var 1))
    (brouwerianZeroImpTerm
      (brouwerianZeroImpTerm (brouwerianZeroImpTerm (.var 0) brouwerianZeroTerm)
        brouwerianZeroTerm) (.var 1)), .var 1⟩ := by rfl

/-- The variety `Bo ∩ Mod(wemEq)` of bounded Brouwerian semilattices satisfying the weak excluded
middle law. -/
def varBoWEM : SubvarietyClass varBo.{w} where
  carrier := varBo.{w} ∩ modelsFinEquations.{0, 0, w} {wemEq}
  isVariety := SubvarietyClass.isEquationalVariety_inter isEquationalVariety_varBo
    (isEquationalVariety_modelsFinEquations {wemEq})
  subset := Set.inter_subset_left

theorem varBoWEM_def :
    (varBoWEM.{w} : Set (Bundled.{w} brouwerianZeroLanguage.Structure)) =
      varBo.{w} ∩ modelsFinEquations.{0, 0, w} {wemEq} := by rfl

@[simp] theorem mem_varBoWEM_iff {B : Bundled.{w} brouwerianZeroLanguage.Structure} :
    B ∈ (varBoWEM.{w}).carrier ↔ B ∈ varBo.{w} ∧ SatisfiesEquation B wemEq.2.1 wemEq.2.2 := by
  change B ∈ varBo.{w} ∩ modelsFinEquations.{0, 0, w} {wemEq} ↔ _
  simp

/-- The subvariety `f_0(varBoWEM) = Ho ∩ Mod(Eq_0^→(varBoWEM))` of `{0, →}`-subreducts of WEM
algebras. -/
def varHoWEM : SubvarietyClass varHo.{w} := subvarietyEmbedBoHo varBoWEM.{w}

theorem varHoWEM_def : varHoWEM.{w} = subvarietyEmbedBoHo varBoWEM.{w} := by rfl

/-- On any `HeytingAlgebra`, the weak excluded middle law `xᶜ ⊔ xᶜᶜ = ⊤` is equivalent to the
meet-implication equation `wemEq`. -/
theorem heytingAlgebra_wem_iff (B : Type w) [HeytingAlgebra B] :
    (∀ x : B, xᶜ ⊔ xᶜᶜ = ⊤) ↔
      (∀ x y : B, ((x ⇨ ⊥) ⇨ y) ⊓ (((x ⇨ ⊥) ⇨ ⊥) ⇨ y) = y) := by
  have himp_sup (a b y : B) : (a ⇨ y) ⊓ (b ⇨ y) = (a ⊔ b) ⇨ y :=
    eq_of_forall_le_iff fun z ↦ by simp only [le_inf_iff, le_himp_iff, inf_sup_left, sup_le_iff]
  refine ⟨fun h x y ↦ ?_, fun h x ↦ ?_⟩
  · rw [himp_sup, himp_bot, himp_bot, h x, top_himp]
  · have hx := h x (xᶜ ⊔ xᶜᶜ); rw [himp_sup, himp_bot, himp_bot, himp_self] at hx; exact hx.symm

/-- **WEM Subreducts Application** (Section 8.3): the variety `varHoWEM` (equivalently, the
`{0, →}`-subreducts of `varBoWEM`) is hereditarily structurally complete. -/
theorem wemSubreducts_isHereditarilyStructurallyComplete :
    IsHereditarilyStructurallyComplete
      (varHoWEM.{w} : Set (Bundled.{w} hilbertZeroLanguage.Structure)) := by
  refine ordSumHo_isHereditarilyStructurallyComplete_criterion varHoWEM.isVariety varHoWEM.subset
    fun ⟨D, dstr⟩ hD hDfin hDSI ↦ ?_
  have hD' := mem_subvarietyEmbedBoHo_iff.mp hD; have hZD := mem_varHo_iff.mp hD'.1
  obtain ⟨instD, instBotD, rfl⟩ := exists_hilbertZeroStr dstr hZD
  refine ordSum_boolTwo_of_ne_bot_imp_eq_bot_or_simple hD'.1 hDSI fun _ ↦ ?_
  let _ := instD; let _ := instBotD; let _ := hilbertZeroStructure D; let _ := hilbertStructure D
  obtain ⟨op, hop⟩ := (lemma_1_fregean_si hilbertZeroOneTerm isFregean_varHo hD'.1).mp hDSI
  obtain ⟨_, hop_hi⟩ := ho_si_op_to_hi instD instBotD rfl hDSI hop
  have hop_ne : op ≠ (⊤ : D) := oneVal_hi D ▸ ((isOpremum_iff _ _ _).mp hop_hi).1
  have hle_op (z : D) (hz : z ≠ ⊤) : z ⇨ op = ⊤ := (congLe_hilbertAlgebra_iff z op).mp
    (((isOpremum_iff _ _ _).mp hop_hi).2 z (oneVal_hi D ▸ hz))
  let t1 : hilbertZeroLanguage.Term (Fin 2) :=
    hilbertZeroImpTerm (hilbertZeroImpTerm (.var 0) hilbertZeroTerm) (.var 1)
  let t2 : hilbertZeroLanguage.Term (Fin 2) := hilbertZeroImpTerm
    (hilbertZeroImpTerm (hilbertZeroImpTerm (.var 0) hilbertZeroTerm) hilbertZeroTerm) (.var 1)
  let eWEM : hilbertZeroLanguage.FinEquation :=
    ⟨2, hilbertZeroImpTerm t1 (hilbertZeroImpTerm t2 (.var 1)), hilbertZeroOneTerm⟩
  let sWEM : brouwerianZeroLanguage.Term (Fin 2) := brouwerianZeroInfTerm
    (brouwerianZeroImpTerm (brouwerianZeroImpTerm (.var 0) brouwerianZeroTerm) (.var 1))
    (brouwerianZeroImpTerm (brouwerianZeroImpTerm
      (brouwerianZeroImpTerm (.var 0) brouwerianZeroTerm) brouwerianZeroTerm) (.var 1))
  have heWEM_mem : eWEM ∈ reductZeroEqs varBoWEM.{w} := by
    rw [reductZeroEqs_def]
    refine ⟨sWEM, .var 1, mem_finEquationalTheory_iff.mpr fun B hBWEM ↦ ?_, rfl, Or.inl ?_⟩
    · have hB := (mem_varBoWEM_iff.mp hBWEM).2; rwa [wemEq_def] at hB
    · dsimp only [eWEM, t1, t2, sWEM]
      simp only [elimMeetZeroList_imp, elimMeetZeroList_inf, elimMeetZeroList_var,
        elimMeetZeroList_zero, List.singleton_append, List.map_singleton, foldrImpTerm_cons,
        foldrImpTerm_nil, List.mem_singleton]
  have hsat := (mem_modelsFinEquations_iff.mp hD'.2) eWEM heWEM_mem
  intro x hx
  have hev := satisfiesEquation_iff.mp hsat ![x, op]
  simp only [eWEM, t1, t2, realize_hilbertZeroImpTerm, realize_hilbertZeroTerm,
    realize_hilbertZeroOneTerm, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hev
  change ((x ⇨ ⊥) ⇨ op) ⇨ ((((x ⇨ ⊥) ⇨ ⊥) ⇨ op) ⇨ op) = ⊤ at hev
  have hor : x ⇨ ⊥ = ⊤ ∨ (x ⇨ ⊥) ⇨ ⊥ = ⊤ := by
    by_contra hno; push Not at hno
    rw [hle_op _ hno.1, hle_op _ hno.2, HilbertAlgebra.top_himp, HilbertAlgebra.top_himp] at hev
    exact hop_ne hev
  rcases hor with hx1 | hx2
  · exact absurd (HilbertAlgebra.eq_of_himp_eq_top hx1 (hZD.zero_imp x)) hx
  · exact HilbertAlgebra.eq_of_himp_eq_top hx2 (hZD.zero_imp (x ⇨ ⊥))

/-- Equivalent formulation of `wemSubreducts_isHereditarilyStructurallyComplete` in terms of
`classS (brouwerianZeroToHilbertZero '' varBoWEM)`. -/
theorem classS_wemSubreducts_isHereditarilyStructurallyComplete :
    IsHereditarilyStructurallyComplete
      (classS (brouwerianZeroToHilbertZero '' (varBoWEM.{w} : Set _))) := by
  rw [← lem_f_charact_zero varBoWEM.{w}]
  exact wemSubreducts_isHereditarilyStructurallyComplete

end Applications

end Papers.arxiv_2607_18852
