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

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-!
# Inductive Layer Poset Constructions for Free Hilbert Algebras (`arXiv:2607.18852v1`)

Formalizes Section 6.1 of Kowalski and Słomczyńska, *A generic construction of free algebras in
varieties of Hilbert algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical
`Mathlib` and `PaperLib` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `TwoHi`, `TwoHo`, `nontrivial_var_contains_two_hi`, `nontrivial_var_contains_two_ho`,
  `finite_freeAlgebra_hi`, `finite_freeAlgebra_ho`, `finite_congruence`
- `lem_P1_hi`, `muNextHi`, `lem_layers_gen_hi`, `lem_layers_hi`

## Source correspondence

Section 6.1 in `free-hilbert-algebras-final.tex`
(`arXiv:2607.18852v1`).
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra HilbertFilter ThreeVHilbert)

/-! ### 1. Two-Element Algebras, Subvariety Containment, and Local Finiteness -/

section TwoAndFiniteness

/-- Free `n`-generated algebra `F_V(n)` for a class `V` of `hilbertLanguage`-structures. -/
abbrev FreeHi (V : Set (Bundled.{w} hilbertLanguage.Structure)) (n : ℕ) : Type w :=
  FreeAlgebra V (ULift.{w} (Fin n))
/-- Free `n`-generated algebra `F_{V_0}(n)` for a class `V₀` of `hilbertZeroLanguage`-structures. -/
abbrev FreeHo (V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)) (n : ℕ) : Type w :=
  FreeAlgebra V₀ (ULift.{w} (Fin n))

/-- Two-element Hilbert algebra `2 = {0, 1}` in universe `w`. -/
@[ext] structure TwoHi : Type w where
  /-- Underlying `ULift Bool` value (`false` is `0`, `true` is `1`). -/
  toBool : ULift.{w} Bool
  deriving DecidableEq
/-- Two-element Hilbert algebra with zero `2 = {0, 1}` in universe `w`. -/
abbrev TwoHo : Type w := TwoHi.{w}

namespace TwoHi
/-- Bottom `0` of `TwoHi`. -/ @[expose] def zero : TwoHi.{w} := ⟨ULift.up false⟩
/-- Top `1` of `TwoHi`. -/ @[expose] def one : TwoHi.{w} := ⟨ULift.up true⟩
instance instInhabited : Inhabited TwoHi.{w} := ⟨one⟩
instance instTop : Top TwoHi.{w} := ⟨one⟩
instance instBot : Bot TwoHi.{w} := ⟨zero⟩
instance instHImp : HImp TwoHi.{w} := ⟨fun x y ↦ ⟨ULift.up ((!x.toBool.down) || y.toBool.down)⟩⟩
instance instFintype : Fintype TwoHi.{w} :=
  Fintype.ofEquiv Bool ⟨fun b ↦ ⟨ULift.up b⟩, (·.toBool.down), fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instNontrivial : Nontrivial TwoHi.{w} :=
  ⟨zero, one, fun h ↦ Bool.false_ne_true (congrArg (·.toBool.down) h)⟩
@[simp] theorem top_eq_one : (⊤ : TwoHi.{w}) = one := rfl
@[simp] theorem bot_eq_zero : (⊥ : TwoHi.{w}) = zero := rfl
@[simp] theorem zero_ne_one : (zero : TwoHi.{w}) ≠ one :=
  fun h ↦ Bool.false_ne_true (congrArg (·.toBool.down) h)
theorem himp_eq (x y : TwoHi.{w}) :
    x ⇨ y = ⟨ULift.up ((!x.toBool.down) || y.toBool.down)⟩ := rfl
instance instHilbertAlgebra : HilbertAlgebra TwoHi.{w} :=
  ⟨by rintro ⟨⟨_ | _⟩⟩ <;> rfl, by rintro ⟨⟨_ | _⟩⟩ <;> rfl,
   by rintro ⟨⟨_ | _⟩⟩ ⟨⟨_ | _⟩⟩ ⟨⟨_ | _⟩⟩ <;> rfl, by rintro ⟨⟨_ | _⟩⟩ ⟨⟨_ | _⟩⟩ <;> rfl⟩
instance instHilbertLanguageStructure : hilbertLanguage.Structure TwoHi.{w} :=
  hilbertStructure TwoHi.{w}
instance instHilbertZeroLanguageStructure : hilbertZeroLanguage.Structure TwoHi.{w} :=
  hilbertZeroStructure TwoHi.{w}
instance instIsHilbertZeroStructure : IsHilbertZeroStructure TwoHi.{w} :=
  ⟨HilbertAlgebra.himp_self, HilbertAlgebra.top_himp, HilbertAlgebra.himp_distrib,
   HilbertAlgebra.himp_comm_antisymm, by rintro ⟨⟨_ | _⟩⟩ <;> rfl⟩
theorem eq_zero_or_one (x : TwoHi.{w}) : x = zero ∨ x = one := by
  rcases x with ⟨⟨_ | _⟩⟩; exacts [Or.inl rfl, Or.inr rfl]
end TwoHi

/-- Canonical bundled `TwoHi` in `hilbertLanguage`. -/
def twoHiBundled : Bundled.{w} hilbertLanguage.Structure := Bundled.of TwoHi.{w}
/-- Canonical bundled `TwoHo` in `hilbertZeroLanguage`. -/
def twoHoBundled : Bundled.{w} hilbertZeroLanguage.Structure := Bundled.of TwoHo.{w}
theorem twoHiBundled_mem_varHi : twoHiBundled.{w} ∈ varHi.{w} :=
  (@mem_varHi_iff twoHiBundled.{w}).mpr (instIsHilbertStructureOfHilbertStructure TwoHi.{w})
theorem twoHoBundled_mem_varHo : twoHoBundled.{w} ∈ varHo.{w} :=
  (@mem_varHo_iff twoHoBundled.{w}).mpr TwoHi.instIsHilbertZeroStructure

private lemma isSimple_of_two {L : Language.{u, v}} {T : Type w} [L.Structure T] [Nontrivial T]
    {z o : T} (hall : ∀ x : T, x = z ∨ x = o) : IsSimpleStructure L T := ⟨inferInstance, fun c ↦ by
  by_cases h : c z o
  · right; refine Congruence.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
      first | exact c.refl _ | exact h | exact c.symm h
  · left; refine Congruence.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ (Congruence.bot_rel.mp hxy) ▸
      c.refl x⟩
    rw [Congruence.bot_rel]; rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;>
      first | rfl | exact absurd hxy h | exact absurd (c.symm hxy) h⟩

/-- `TwoHi` is a simple `hilbertLanguage`-structure. -/
theorem isSimpleStructure_twoHi : IsSimpleStructure hilbertLanguage TwoHi.{w} :=
  isSimple_of_two TwoHi.eq_zero_or_one
/-- `TwoHo` is a simple `hilbertZeroLanguage`-structure. -/
theorem isSimpleStructure_twoHo : IsSimpleStructure hilbertZeroLanguage TwoHo.{w} :=
  isSimple_of_two TwoHi.eq_zero_or_one

/-- `TwoHi` is isomorphic to `Masting PUnit`. -/
theorem nonempty_twoHi_equiv_masting_punit :
    let _ := hilbertStructure (Masting PUnit.{w + 1})
    Nonempty (TwoHi.{w} ≃[hilbertLanguage] Masting PUnit.{w + 1}) := by
  let _ := hilbertStructure (Masting PUnit.{w + 1})
  let f : TwoHi.{w} → Masting PUnit.{w + 1} := fun x ↦ if x.toBool.down then ⊤ else Masting.op
  let g : Masting PUnit.{w + 1} → TwoHi.{w} :=
    fun y ↦ match y.toOption with | none => TwoHi.one | some _ => TwoHi.zero
  refine ⟨⟨⟨f, g, by rintro ⟨⟨_ | _⟩⟩; exacts
    [(by change g Masting.op = _; rw [Masting.op_def]; rfl), rfl],
    by rintro ⟨_ | _⟩; exacts [rfl, Masting.op_def]⟩, fun {_} fn xs ↦ ?_,
    fun r _ ↦ isEmptyElim r⟩⟩
  cases fn; · rfl
  change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
  rcases TwoHi.eq_zero_or_one (xs 0) with h0 | h0 <;>
    rcases TwoHi.eq_zero_or_one (xs 1) with h1 | h1 <;> rw [h0, h1]
  · change f TwoHi.one = Masting.op ⇨ Masting.op; rw [HilbertAlgebra.himp_self]; rfl
  · change f TwoHi.one = Masting.op ⇨ ⊤; rw [HilbertAlgebra.himp_top]; rfl
  · change f TwoHi.zero = ⊤ ⇨ Masting.op; rw [HilbertAlgebra.top_himp]; rfl
  · change f TwoHi.one = ⊤ ⇨ ⊤; rw [HilbertAlgebra.himp_self]; rfl

private lemma structure_ext {L : Language.{u, v}} {A : Type w} [L.IsAlgebraic]
    {s₁ s₂ : L.Structure A} (h : ∀ {n} (f : L.Functions n) x, s₁.funMap f x = s₂.funMap f x) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr <;> [funext n f x; funext n r]; exacts [h f x, isEmptyElim r]
private lemma exists_hilbertStr {M : Type w} (s : hilbertLanguage.Structure M)
    (h : @IsHilbertStructure M s) : ∃ inst : HilbertAlgebra M, @hilbertStructure M inst = s :=
  ⟨@hilbertAlgebraOfStructure M s h, @hilbertStructure_hilbertAlgebraOfStructure M s h⟩
private lemma exists_hilbertZeroStr {A : Type w} (s : hilbertZeroLanguage.Structure A)
    (h : @IsHilbertZeroStructure A s) :
    ∃ (inst : HilbertAlgebra A) (instB : Bot A), @hilbertZeroStructure A inst instB = s :=
  ⟨@hilbertZeroAlgebraOfStructure A s h, @hilbertZeroBotOfStructure A s,
    @structure_ext _ A _ _ s fun {n} f _ ↦ match n, f with
      | 0, .one | 0, .zero => congrArg (s.funMap _) (Subsingleton.elim _ _)
      | 2, .imp => congrArg (s.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)⟩
private lemma oneVal_hi (A : Type w) [HilbertAlgebra A] :
    @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ :=
  let _ := hilbertStructure A; (oneVal_def _ _).trans (realize_hilbertOneTerm _)
private lemma oneVal_ho (A : Type w) [HilbertAlgebra A] [Bot A] :
    @oneVal hilbertZeroLanguage hilbertZeroOneTerm A (hilbertZeroStructure A) = ⊤ :=
  let _ := hilbertZeroStructure A; (oneVal_def _ _).trans (realize_hilbertZeroOneTerm _)

private lemma hilbert_si_monolith_op {D : Type w} [HilbertAlgebra D]
    (hSI : @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D)) :
    let _ := hilbertStructure D
    ∀ {mon : hilbertLanguage.Congruence D}, mon.IsMonolith →
      ∃ op : D, op ≠ ⊤ ∧ (∀ x : D, mon ⊤ x ↔ x = ⊤ ∨ x = op) ∧
        (∀ a : D, ¬ mon ⊤ a → ∀ x : D, mon a x ↔ x = a) ∧ IsOpremum hilbertOneTerm D op := by
  dsimp only; let _ := hilbertStructure D; intro mon hmon
  have hD : Bundled.of (c := hilbertLanguage.Structure) D ∈ varHi.{w} :=
    (@mem_varHi_iff (Bundled.of D)).mpr (instIsHilbertStructureOfHilbertStructure D)
  let B : Bundled.{w} hilbertLanguage.Structure := Bundled.of D
  obtain ⟨⟨op, ⟨hop_ne, hop_iff⟩, _⟩, hsing⟩ := ((lemma_1_orderable_si hilbertOneTerm
    isEquationalVariety_varHi).mp isCongruenceOrderable_varHi) B hD hSI mon hmon
  have h1 : @oneVal hilbertLanguage hilbertOneTerm B B.str = (⊤ : D) := oneVal_hi D
  rw [h1] at hop_ne hop_iff hsing
  exact ⟨op, hop_ne, hop_iff, hsing, (isOpremum_iff _ _ _).mpr ⟨oneVal_hi D ▸ hop_ne, fun x hx ↦ by
    rw [congLe_iff_rel]; exact hmon.le_of_ne_bot (fun hb ↦ hx (Congruence.bot_rel.mp
      (hb ▸ Congruence.self_principal _ _)).symm) (oneVal_hi D ▸ (hop_iff op).mpr (Or.inr rfl))⟩⟩

/-- `{→, 1}`-reduct of a `hilbertZeroLanguage.Structure`. -/
@[expose, instance_reducible]
def hilbertZeroToHilbertStr (A : Type*) [hilbertZeroLanguage.Structure A] :
    hilbertLanguage.Structure A where
  funMap {n} f x := match n, f with
    | 0, .one => Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one x
    | 2, .imp => Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp x
  RelMap {_} r := Empty.elim r

/-- Bundled `{→, 1}`-reduct of a `hilbertZeroLanguage` structure. -/
@[expose] def hilbertZeroToHilbert (A : Bundled.{w} hilbertZeroLanguage.Structure) :
    Bundled.{w} hilbertLanguage.Structure := ⟨A, @hilbertZeroToHilbertStr A A.str⟩

theorem mem_varHi_hilbertZeroToHilbert {A : Bundled.{w} hilbertZeroLanguage.Structure}
    (hA : A ∈ varHo.{w}) : hilbertZeroToHilbert A ∈ varHi.{w} :=
  let hz := mem_varHo_iff.mp hA
  (@mem_varHi_iff (hilbertZeroToHilbert A)).mpr
    ⟨hz.imp_self, hz.one_imp, hz.imp_distrib, hz.imp_comm_antisymm⟩

/-- `hilbertZeroLanguage.Congruence A ≃o hilbertLanguage.Congruence A`. -/
def hilbertZeroCongruenceOrderIsoHilbert (A : Type w) [hilbertZeroLanguage.Structure A] :
    hilbertZeroLanguage.Congruence A ≃o
      @Congruence hilbertLanguage A (hilbertZeroToHilbertStr A) :=
  let _ : hilbertLanguage.Structure A := hilbertZeroToHilbertStr A
  { toFun := fun c ↦ ⟨c.toSetoid, fun {n} f {_ _} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := HilbertZeroOp.one) h
      | 2, .imp => c.fun_equiv (f := HilbertZeroOp.imp) h⟩
    invFun := fun c ↦ ⟨c.toSetoid, fun {n} f {x y} h ↦ match n, f with
      | 0, .one => c.fun_equiv (f := HilbertOp.one) h
      | 0, .zero => Subsingleton.elim x y ▸ c.refl _
      | 2, .imp => c.fun_equiv (f := HilbertOp.imp) h⟩
    left_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl
    right_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl, map_rel_iff' := Iff.rfl }

/-- Order isomorphism `CmPoset hilbertZeroLanguage A ≃o CmPoset hilbertLanguage A`. -/
def cmPosetHoOrderIsoHi (A : Type w) [hilbertZeroLanguage.Structure A] :
    CmPoset hilbertZeroLanguage A ≃o @CmPoset hilbertLanguage A (hilbertZeroToHilbertStr A) :=
  let _ : hilbertLanguage.Structure A := hilbertZeroToHilbertStr A
  let e := hilbertZeroCongruenceOrderIsoHilbert A
  { toFun := fun μ ↦ ⟨e μ.1, e.isCompletelyMeetIrred_iff.mpr μ.2⟩
    invFun := fun μ ↦ ⟨e.symm μ.1, e.symm.isCompletelyMeetIrred_iff.mpr μ.2⟩
    left_inv := fun μ ↦ Subtype.ext (e.symm_apply_apply μ.1)
    right_inv := fun μ ↦ Subtype.ext (e.apply_symm_apply μ.1)
    map_rel_iff' := fun {a b} ↦ e.map_rel_iff (a := a.1) (b := b.1) }

private lemma bot_ne_top_of_zero {A : Type w} [HilbertAlgebra A] [Bot A] [hnt : Nontrivial A]
    (hz : ∀ z : A, (⊥ : A) ⇨ z = ⊤) : (⊥ : A) ≠ ⊤ := fun hbt ↦
  let ⟨x, y, hxy⟩ := hnt
  hxy (((HilbertAlgebra.top_himp x).symm.trans (hbt ▸ hz x)).trans
    ((HilbertAlgebra.top_himp y).symm.trans (hbt ▸ hz y)).symm)

private def twoHi_embed_of_ne {A : Type w} [HilbertAlgebra A] {a : A} (ha : a ≠ ⊤) :
    let _ := hilbertStructure A; TwoHi.{w} ↪[hilbertLanguage] A :=
  let _ := hilbertStructure A; let f : TwoHi.{w} → A := fun x ↦ if x.toBool.down then ⊤ else a
  ⟨⟨f, fun x y hxy ↦ by
    rcases TwoHi.eq_zero_or_one x with rfl | rfl <;> rcases TwoHi.eq_zero_or_one y with rfl | rfl
    exacts [rfl, absurd hxy ha, absurd hxy.symm ha, rfl]⟩, fun {_} fn xs ↦ by
    cases fn; · rfl
    change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
    rcases TwoHi.eq_zero_or_one (xs 0) with h0 | h0 <;> rcases TwoHi.eq_zero_or_one (xs 1) with
      h1 | h1 <;> rw [h0, h1] <;> simp [f, TwoHi.himp_eq, TwoHi.zero, TwoHi.one,
        HilbertAlgebra.himp_self, HilbertAlgebra.himp_top, HilbertAlgebra.top_himp],
    fun r _ ↦ isEmptyElim r⟩

/-- Every nontrivial subvariety `V ⊆ varHi` contains `TwoHi`. -/
theorem nontrivial_var_contains_two_hi {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (hnt : ∃ A ∈ V, Nontrivial A) :
    Bundled.of (c := hilbertLanguage.Structure) TwoHi.{w} ∈ V := by
  rcases hnt with ⟨⟨A, astr⟩, hAV, _⟩
  obtain ⟨instA, rfl⟩ := exists_hilbertStr astr (mem_varHi_iff.mp (hVsub hAV))
  let _ := hilbertStructure A; obtain ⟨a, ha⟩ := exists_ne (⊤ : A)
  exact (isEquationalVariety_iff_closed.mp hV).2.1
    (mem_classS_of_embedding hAV (twoHi_embed_of_ne ha))

/-- Every nontrivial subvariety `V₀ ⊆ varHo` contains `TwoHo`. -/
theorem nontrivial_var_contains_two_ho {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (hnt : ∃ A ∈ V₀, Nontrivial A) :
    Bundled.of (c := hilbertZeroLanguage.Structure) TwoHo.{w} ∈ V₀ := by
  rcases hnt with ⟨⟨A, astr⟩, hAV, hAnt⟩; have hZ := mem_varHo_iff.mp (hV₀sub hAV)
  obtain ⟨instA, instB, rfl⟩ := exists_hilbertZeroStr astr hZ; let _ := hilbertZeroStructure A
  let _ := hilbertStructure A
  let e := twoHi_embed_of_ne (@bot_ne_top_of_zero A _ _ hAnt hZ.zero_imp)
  exact (isEquationalVariety_iff_closed.mp hV₀).2.1 (mem_classS_of_embedding hAV
    ⟨e.toEmbedding, fun {n} fn xs ↦ by
      cases fn with
      | one | zero => rfl
      | imp => exact e.map_fun (HilbertOp.imp : hilbertLanguage.Functions 2) xs,
      fun r _ ↦ isEmptyElim r⟩)

/-- Every simple algebra in `varHi` is isomorphic to `TwoHi`. -/
theorem simple_varHi_equiv_twoHi {A : Bundled.{w} hilbertLanguage.Structure} (hA : A ∈ varHi.{w})
    (hS : IsSimpleStructure hilbertLanguage A) : Nonempty (A ≃[hilbertLanguage] TwoHi.{w}) := by
  rcases A with ⟨A, astr⟩
  obtain ⟨instA, rfl⟩ := exists_hilbertStr astr (mem_varHi_iff.mp hA); let _ := hilbertStructure A
  obtain ⟨op, hop_ne, hop_iff, _, _⟩ :=
    hilbert_si_monolith_op hS.isSubdirectlyIrreducible hS.top_isMonolith
  have hall (x : A) : x = ⊤ ∨ x = op :=
    (hop_iff x).mp (show (⊤ : hilbertLanguage.Congruence A) ⊤ x from trivial)
  let _ := Classical.propDecidable
  let f : A → TwoHi.{w} := fun x ↦ if x = ⊤ then TwoHi.one else TwoHi.zero
  let g : TwoHi.{w} → A := fun y ↦ if y.toBool.down then ⊤ else op
  refine ⟨⟨⟨f, g, fun x ↦ by rcases hall x with rfl | rfl <;> simp [f, g, hop_ne, TwoHi.zero,
      TwoHi.one], fun y ↦ by rcases TwoHi.eq_zero_or_one y with rfl | rfl <;> simp [f, g, hop_ne,
      TwoHi.zero, TwoHi.one]⟩, fun {_} fn xs ↦ ?_, fun r _ ↦ isEmptyElim r⟩⟩
  cases fn; · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
  rcases hall (xs 0) with h0 | h0 <;> rcases hall (xs 1) with h1 | h1 <;> rw [h0, h1] <;>
    simp [f, hop_ne, HilbertAlgebra.himp_self, HilbertAlgebra.top_himp,
      HilbertAlgebra.himp_top, TwoHi.himp_eq, TwoHi.zero, TwoHi.one]

/-- Every simple algebra in `varHo` is isomorphic to `TwoHo`. -/
theorem simple_varHo_equiv_twoHo {A : Bundled.{w} hilbertZeroLanguage.Structure}
    (hA : A ∈ varHo.{w}) (hS : IsSimpleStructure hilbertZeroLanguage A) :
    Nonempty (A ≃[hilbertZeroLanguage] TwoHo.{w}) := by
  rcases A with ⟨A, astr⟩; have hZ := mem_varHo_iff.mp hA
  obtain ⟨instA, instB, rfl⟩ := exists_hilbertZeroStr astr hZ
  let _ := hilbertZeroStructure A; let _ : hilbertLanguage.Structure A := hilbertZeroToHilbertStr A
  let eC := (hilbertZeroCongruenceOrderIsoHilbert A).symm
  have hShi : IsSimpleStructure hilbertLanguage A := ⟨hS.nontrivial, fun c ↦
    (hS.eq_bot_or_eq_top (eC c)).imp (fun h ↦ eC.injective (h.trans (map_bot eC).symm))
      (fun h ↦ eC.injective (h.trans (map_top eC).symm))⟩
  obtain ⟨e⟩ := simple_varHi_equiv_twoHi (mem_varHi_hilbertZeroToHilbert hA) hShi
  have he_bot : e (⊥ : A) = TwoHi.zero := (TwoHi.eq_zero_or_one _).resolve_right fun h1 ↦
    (@bot_ne_top_of_zero A _ _ hS.nontrivial hZ.zero_imp) (e.injective (h1.trans
      (e.map_fun (HilbertOp.one : hilbertLanguage.Functions 0) default).symm))
  exact ⟨⟨e.toEquiv, fun {n} fn xs ↦ match n, fn with
    | 0, .one => e.map_fun (HilbertOp.one : hilbertLanguage.Functions 0) default
    | 0, .zero => he_bot | 2, .imp => e.map_fun (HilbertOp.imp : hilbertLanguage.Functions 2) xs,
    fun r _ ↦ isEmptyElim r⟩⟩

theorem freeAlgebra_mem_of_variety {L : Language.{0, 0}} [L.IsAlgebraic]
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) (n : ℕ) :
    Bundled.of (c := L.Structure) (FreeAlgebra V (ULift.{w} (Fin n))) ∈ V :=
  have hcl := isEquationalVariety_iff_closed.mp hV
  hcl.2.1 (mem_classS_of_embedding (hcl.2.2 (pi_mem_classP fun j ↦
    FreeAlgebra.separatingStruct_mem V _ j)) (FreeAlgebra.residualEmbedding V _))

/-- Every finitely generated free algebra in a subvariety `V ⊆ varHi` is finite. -/
theorem finite_freeAlgebra_hi {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (n : ℕ) : Finite (FreeHi V n) :=
  isLocallyFiniteClass_varHi.finite_of_isFinitelyGenerated (hVsub (freeAlgebra_mem_of_variety hV n))
    ⟨Set.range (FreeAlgebra.iot V _), Set.finite_range _, FreeAlgebra.closure_range_iot V _⟩

/-- Every finitely generated free algebra in a subvariety `V₀ ⊆ varHo` is finite. -/
theorem finite_freeAlgebra_ho {V₀ : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV₀ : IsEquationalVariety V₀) (hV₀sub : V₀ ⊆ varHo.{w}) (n : ℕ) : Finite (FreeHo V₀ n) :=
  isLocallyFiniteClass_varHo.finite_of_isFinitelyGenerated
    (hV₀sub (freeAlgebra_mem_of_variety hV₀ n))
    ⟨Set.range (FreeAlgebra.iot V₀ _), Set.finite_range _, FreeAlgebra.closure_range_iot V₀ _⟩

/-- Congruence lattice of a finite structure is finite. -/
theorem finite_congruence {L : Language.{u, v}} {M : Type w} [L.Structure M] [Finite M] :
    Finite (L.Congruence M) := Finite.of_injective (fun c (p : M × M) ↦ c p.1 p.2)
  fun _ _ h ↦ Congruence.ext fun x y ↦ iff_of_eq (congr_fun h (x, y))

/-- Canonical `Fintype` instance on `CmPoset L M` for finite `M`. -/
@[instance_reducible]
noncomputable def fintypeCmPoset {L : Language.{u, v}} {M : Type w} [L.Structure M] [Finite M] :
    Fintype (CmPoset L M) :=
  let _ : Finite (L.Congruence M) := finite_congruence; Fintype.ofFinite (CmPoset L M)

end TwoAndFiniteness

/-! ### 2. Poset Depth, Covers, and Meet-Primality Helpers -/

section PosetHelpers

private lemma isCompletelyMeetIrred_correspondence_symm {L : Language.{u, v}} {M : Type w}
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

private lemma isCompletelyMeetIrred_correspondence {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (c : L.Congruence M) {d : L.Congruence M} (hcd : c ≤ d)
    (hd : IsCompletelyMeetIrred d) : IsCompletelyMeetIrred (c.correspondence ⟨d, hcd⟩) := by
  rw [isCompletelyMeetIrred_iff_lt_sInf] at hd ⊢
  have hc : c ≤ sInf {b : L.Congruence M | d < b} := le_sInf fun b hb ↦ hcd.trans hb.le
  refine lt_of_le_not_ge (le_sInf fun _ h ↦ h.le) fun hs ↦ hd.not_ge <|
    (Subtype.mk_le_mk (hx := hc) (hy := hcd)).mp <| c.correspondence.le_iff_le.mp <|
      le_trans (le_sInf fun η (hη : c.correspondence ⟨d, hcd⟩ < η) ↦ ?_) hs
  have hlt : ⟨d, hcd⟩ < c.correspondence.symm η := by
    have h1 := c.correspondence.symm.lt_iff_lt.mpr hη
    rwa [c.correspondence.symm_apply_apply] at h1
  exact (c.correspondence.monotone (Subtype.mk_le_mk.mpr
    (sInf_le (s := {b : L.Congruence M | d < b}) (Subtype.coe_lt_coe.mpr hlt)))).trans_eq
    (c.correspondence.apply_symm_apply η)

private lemma isUpperChain_tail {P : Type*} [PartialOrder P] {m : ℕ} (hm : 2 ≤ m)
    {x : P} {f : Fin m → P} (hf : Order.IsUpperChain x f) :
    Order.IsUpperChain (f ⟨1, by omega⟩) (fun i : Fin (m - 1) ↦ f ⟨i.1 + 1, by omega⟩) :=
  ⟨fun i ↦ if hi : i.1 = 0 then by simp [hi] else (hf.2 (Fin.mk_lt_mk.mpr (by omega))).le,
   fun _ _ hij ↦ hf.2 (Fin.mk_lt_mk.mpr (by omega))⟩

private lemma posetPointDepth_eq_one_iff {P : Type*} [PartialOrder P] [Fintype P] {x : P} :
    Order.posetPointDepth x = 1 ↔ ∀ y : P, ¬ x < y :=
  ⟨fun hx y hxy ↦ by
    have := Order.posetPointDepth_strict_anti hxy; have := Order.one_le_posetPointDepth y; omega,
   fun hmax ↦ le_antisymm (csSup_le (Order.posetPointDepth_set_nonempty x) fun m ⟨_, f, hf⟩ ↦
     by_contra fun hm ↦ hmax (f ⟨1, by omega⟩) (lt_of_le_of_lt (hf.1 ⟨0, by omega⟩)
       (hf.2 (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ from Nat.zero_lt_one))))
     (Order.one_le_posetPointDepth x)⟩

theorem exists_gt_posetPointDepth_pred {P : Type*} [PartialOrder P] [Fintype P]
    {x : P} {k : ℕ} (hk : 2 ≤ k) (hx : Order.posetPointDepth x = k) :
    ∃ y : P, x < y ∧ Order.posetPointDepth y = k - 1 := by
  obtain ⟨_, f, hf⟩ := (hx ▸ Order.posetPointDepth_def x) ▸ Nat.sSup_mem
    (Order.posetPointDepth_set_nonempty x) (Order.posetPointDepth_set_bddAbove x)
  have h1 : x < f ⟨1, by omega⟩ := lt_of_le_of_lt (hf.1 ⟨0, by omega⟩)
    (hf.2 (show (⟨0, by omega⟩ : Fin _) < ⟨1, by omega⟩ from Nat.zero_lt_one))
  exact ⟨f ⟨1, by omega⟩, h1, le_antisymm (by have := Order.posetPointDepth_strict_anti h1; omega)
    (Order.le_posetPointDepth_of_isUpperChain (isUpperChain_tail (by omega) hf))⟩

theorem posetPointDepth_eq_of_lt_iff_mem {P : Type*} [PartialOrder P] [Fintype P]
    {k : ℕ} (hk : 2 ≤ k) {μ : P} {G : Set P}
    (hG : G ⊆ ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer P r)
    (hGne : (G ∩ Order.depthLayer P (k - 1)).Nonempty) (hup : ∀ ν : P, μ < ν ↔ ν ∈ G) :
    Order.posetPointDepth μ = k := by
  refine le_antisymm (csSup_le (Order.posetPointDepth_set_nonempty μ) fun m ⟨_, f, hf⟩ ↦ ?_) ?_
  · by_cases hm : m ≤ 1; · omega
    obtain ⟨r, hr, hfr⟩ := Set.mem_iUnion₂.mp (hG ((hup _).mp (lt_of_le_of_lt (hf.1 ⟨0, by omega⟩)
      (hf.2 (show (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ from Nat.zero_lt_one)))))
    have := (Finset.mem_Icc.mp hr).2
    have := Order.le_posetPointDepth_of_isUpperChain (isUpperChain_tail (by omega) hf)
    rw [Order.mem_depthLayer_iff] at hfr; omega
  · obtain ⟨ν, hνG, hνl⟩ := hGne; have := Order.posetPointDepth_strict_anti ((hup ν).mpr hνG)
    rw [Order.mem_depthLayer_iff] at hνl; omega

private lemma orderIso_posetPointDepth_le {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : P ≃o Q) (x : P) :
    Order.posetPointDepth x ≤ Order.posetPointDepth (e x) :=
  csSup_le (Order.posetPointDepth_set_nonempty _) fun _ ⟨_, _, hf⟩ ↦
    Order.le_posetPointDepth_of_isUpperChain ⟨fun i ↦ e.le_iff_le.mpr (hf.1 i), fun _ _ h ↦
      e.lt_iff_lt.mpr (hf.2 h)⟩
theorem orderIso_posetPointDepth {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : P ≃o Q) (x : P) :
    Order.posetPointDepth (e x) = Order.posetPointDepth x :=
  le_antisymm (by simpa using orderIso_posetPointDepth_le e.symm (e x))
    (orderIso_posetPointDepth_le e x)
private lemma orderIso_posetDepth_le {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : P ≃o Q) : Order.posetDepth P ≤ Order.posetDepth Q := by
  rcases Nat.eq_zero_or_pos (Order.posetDepth P) with h0 | hpos; · exact h0 ▸ Nat.zero_le _
  let _ : NeZero (Order.posetDepth P) := ⟨hpos.ne'⟩
  obtain ⟨_, f, hf⟩ := (Order.posetDepth_def P) ▸ Nat.sSup_mem
    (Order.posetDepth_set_nonempty P) (Order.posetDepth_set_bddAbove P)
  exact (Order.posetPointDepth_le_posetDepth (e (f 0))).trans' <| by
    rw [orderIso_posetPointDepth e]
    exact Order.le_posetPointDepth_of_isUpperChain ⟨fun i ↦ hf.monotone (Fin.zero_le i), hf⟩
theorem orderIso_posetDepth {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Fintype P] [Fintype Q] (e : P ≃o Q) : Order.posetDepth Q = Order.posetDepth P :=
  le_antisymm (orderIso_posetDepth_le e.symm) (orderIso_posetDepth_le e)

theorem cmCover_eq_sInf_cmPoset {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (μ : CmPoset L M) : cmCover μ.1 = ⨅ ν : {ν : CmPoset L M // μ < ν}, ν.1.1 := by
  have hlt : μ.1 < cmCover μ.1 := cmCover_def μ.1 ▸ isCompletelyMeetIrred_iff_lt_sInf.mp μ.2
  rw [cmCover_def]; refine le_antisymm (le_iInf fun ν ↦ sInf_le ν.2) ?_
  rw [← cmCover_def μ.1]; conv_rhs => rw [Congruence.eq_sInf_isCompletelyMeetIrred (cmCover μ.1)]
  exact le_sInf fun c ⟨hc_cov, hc_cm⟩ ↦
    iInf_le (fun ν : {ν : CmPoset L M // μ < ν} ↦ ν.1.1) ⟨⟨c, hc_cm⟩, hlt.trans_le hc_cov⟩

private lemma correspondence_eq_bot_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {μ d : L.Congruence M} (hμd : μ ≤ d) : μ.correspondence ⟨d, hμd⟩ = ⊥ ↔ d = μ :=
  ⟨fun h ↦ congrArg Subtype.val (μ.correspondence.injective
    (h.trans (Congruence.correspondence_bot μ).symm)),
   fun h ↦ by subst h; exact Congruence.correspondence_bot d⟩

theorem posetPointDepth_eq_one_iff_isSimpleStructure {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (μ : CmPoset L M) [Fintype (CmPoset L M)] :
    Order.posetPointDepth μ = 1 ↔ IsSimpleStructure L μ.1.Quotient := by
  rw [posetPointDepth_eq_one_iff]
  refine ⟨fun hmax ↦ ⟨(Congruence.nontrivial_quotient_iff _).mpr μ.2.ne_top, fun c ↦ ?_⟩,
    fun hS ν hlt ↦ ?_⟩
  · by_cases hc : c = ⊥; · exact Or.inl hc
    right; have hμlt : μ.1 < (μ.1.correspondence.symm c).1 :=
      lt_of_le_of_ne (μ.1.correspondence.symm c).2 fun heq ↦ hc <| μ.1.correspondence.symm.injective
        ((Subtype.ext heq.symm).trans (Congruence.correspondence_symm_bot μ.1).symm)
    have hcov : cmCover μ.1 = ⊤ := by
      rw [cmCover_eq_sInf_cmPoset μ]
      have : IsEmpty {ν : CmPoset L M // μ < ν} := ⟨fun ν ↦ hmax ν.1 ν.2⟩; exact iInf_of_empty _
    exact μ.1.correspondence.symm.injective ((Subtype.ext (top_unique
      ((hcov ▸ cmCover_def μ.1) ▸ sInf_le hμlt))).trans
      (Congruence.correspondence_symm_top μ.1).symm)
  · have hne : μ.1.correspondence ⟨ν.1, hlt.le⟩ ≠ ⊥ := fun h ↦
      hlt.ne (Subtype.ext ((correspondence_eq_bot_iff hlt.le).mp h).symm)
    exact ν.2.ne_top <| congrArg Subtype.val <| μ.1.correspondence.injective <|
      ((hS.eq_bot_or_eq_top _).resolve_left hne).trans (μ.1.correspondence_top).symm

private lemma cmCover_monolith {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (μ : CmPoset L M) (hμ : μ.1 ≤ cmCover μ.1) :
    (μ.1.correspondence ⟨cmCover μ.1, hμ⟩).IsMonolith := by
  refine ⟨fun hb ↦ (cmCover_def μ.1 ▸ isCompletelyMeetIrred_iff_lt_sInf.mp μ.2).ne
    ((correspondence_eq_bot_iff hμ).mp hb).symm, fun c hc ↦ ?_⟩
  have hμd : μ.1 < (μ.1.correspondence.symm c).1 :=
    lt_of_le_of_ne (μ.1.correspondence.symm c).2 fun heq ↦ hc <| μ.1.correspondence.symm.injective
      ((Subtype.ext heq.symm).trans (Congruence.correspondence_symm_bot μ.1).symm)
  have hsub := (@RelIso.map_rel_iff _ _ _ _ μ.1.correspondence ⟨cmCover μ.1, hμ⟩
    ⟨_, hμd.le⟩).mpr (Subtype.mk_le_mk.mpr (cmCover_def μ.1 ▸ sInf_le hμd))
  rwa [μ.1.correspondence.apply_symm_apply] at hsub

private lemma cmCover_eq_correspondence_symm_monolith {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {μ : L.Congruence M} {mon : L.Congruence μ.Quotient}
    (hmon : mon.IsMonolith) : cmCover μ = (μ.correspondence.symm mon).1 := by
  have hμγ : μ < (μ.correspondence.symm mon).1 :=
    lt_of_le_of_ne (μ.correspondence.symm mon).2 fun heq ↦ hmon.ne_bot <|
      μ.correspondence.symm.injective
        ((Subtype.ext heq.symm).trans (Congruence.correspondence_symm_bot μ).symm)
  rw [cmCover_def]; refine le_antisymm (sInf_le hμγ) (le_sInf fun d hμd ↦ ?_)
  have hne : μ.correspondence ⟨d, hμd.le⟩ ≠ ⊥ := fun h ↦
    hμd.ne ((correspondence_eq_bot_iff hμd.le).mp h).symm
  have hsub := (μ.correspondence.symm.map_rel_iff).mpr (hmon.le_of_ne_bot hne)
  rw [μ.correspondence.symm_apply_apply] at hsub; exact Subtype.mk_le_mk.mp hsub

private lemma exists_le_of_iInf_mem_le_of_isDistrib {α β : Type*} [CompleteLattice α]
    (hd : IsDistribLattice α) {p : α} (hp : InfIrred p) [Finite β] {S : Set β}
    (hSne : S.Nonempty) (f : β → α) (hle : (⨅ b ∈ S, f b) ≤ p) : ∃ b ∈ S, f b ≤ p := by
  let _ := Classical.propDecidable; have := Fintype.ofFinite β
  let _ : DistribLattice α := hd.toDistribLattice
  suffices hfin : ∀ t : Finset β, (ht : t.Nonempty) → t.inf' ht f ≤ p → ∃ b ∈ t, f b ≤ p by
    obtain ⟨b, hb, hbp⟩ := hfin (Set.toFinset S) (Set.toFinset_nonempty.mpr hSne)
      (le_trans (le_iInf fun b ↦ le_iInf fun hb ↦ Finset.inf'_le f (Set.mem_toFinset.mpr hb)) hle)
    exact ⟨b, Set.mem_toFinset.mp hb, hbp⟩
  intro t; induction t using Finset.induction_on with
  | empty => exact fun ht _ ↦ (Finset.not_nonempty_empty ht).elim
  | @insert a t' _ ih =>
    intro _ hle'; by_cases ht' : t'.Nonempty
    · rw [Finset.inf'_insert ht'] at hle'
      rcases hp.2 (by rw [← sup_inf_right, sup_eq_right.mpr hle']) with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a t', le_sup_left.trans h1.le⟩
      · obtain ⟨i, hi, hip⟩ := ih ht' (le_sup_left.trans h2.le)
        exact ⟨i, Finset.mem_insert_of_mem hi, hip⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ht'
      exact ⟨a, Finset.mem_singleton_self a, by simpa using hle'⟩

theorem card_chain_ssubset_le {m n : ℕ} (s : Fin m → Finset (Fin n)) (hs : StrictMono s)
    (hm : 0 < m) : m - 1 ≤ (s ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).card := by
  have hb : ∀ k : ℕ, (hk : k < m) → k ≤ (s ⟨k, hk⟩).card := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have := ih (by omega)
      have := Finset.card_lt_card (hs (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k) :
        (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩)); omega
  exact hb (m - 1) (Nat.sub_lt hm Nat.one_pos)

private lemma mem_cmMapSSet_iff_not_rel_and_forall_gt {L : Language.{u, v}} (one : L.Term Empty)
    {M : Type w} [L.Structure M] (a : M) (μ : CmPoset L M) :
    μ ∈ cmMapSSet L one a ↔
      ¬ μ.1 (oneVal one M) a ∧ ∀ ν : CmPoset L M, μ < ν → ν.1 (oneVal one M) a := by
  rw [mem_cmMapSSet_iff]; refine ⟨fun heq ↦ ⟨fun hrel ↦ ?_, fun ν hμν ↦ ?_⟩, fun ⟨hnot, hall⟩ ↦ ?_⟩
  · rw [sup_of_le_left (Congruence.principal_le_iff.mpr hrel)] at heq
    exact (cmCover_def μ.1 ▸ isCompletelyMeetIrred_iff_lt_sInf.mp μ.2).ne heq
  · exact Congruence.principal_le_iff.mp <| (le_sup_right : Congruence.principal (L := L)
      (oneVal one M) a ≤ _).trans (heq ▸ cmCover_def μ.1 ▸ sInf_le hμν)
  · have hlt : μ.1 < μ.1 ⊔ Congruence.principal (L := L) (oneVal one M) a :=
      lt_of_le_of_ne le_sup_left fun heq ↦
        hnot ((heq ▸ le_sup_right) (Congruence.self_principal (oneVal one M) a))
    refine le_antisymm (sup_le (cmCover_def μ.1 ▸ isCompletelyMeetIrred_iff_lt_sInf.mp μ.2).le ?_)
      (cmCover_def μ.1 ▸ sInf_le hlt)
    rw [cmCover_eq_sInf_cmPoset μ]
    exact le_iInf fun ν ↦ Congruence.principal_le_iff.mpr (hall ν.1 ν.2)

private lemma hilbert_op_himp_eq_self {D : Type w} [HilbertAlgebra D]
    (hSI : @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D))
    {op : D} (hop : @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op) :
    ∀ {b : D}, b ≠ ⊤ → b ≠ op → op ⇨ b = b := by
  let _ := hilbertStructure D
  obtain ⟨mon, hmon⟩ := isSubdirectlyIrreducible_iff_exists_monolith.mp hSI
  obtain ⟨op', _, hop'_iff, hsing, hop'⟩ := hilbert_si_monolith_op hSI hmon
  obtain rfl : op' = op := IsOpremum.unique (isCongruenceOrderableOn_hilbertAlgebra D) hop' hop
  intro b hb1 hbop; have hnb : ¬ mon ⊤ b := fun h ↦ ((hop'_iff b).mp h).elim hb1 hbop
  have h := mon.fun_equiv (f := HilbertOp.imp) (x := ![op', b]) (y := ![⊤, b]) fun i ↦ by
    fin_cases i; exacts [mon.symm ((hop'_iff op').mpr (Or.inr rfl)), mon.refl b]
  change mon (op' ⇨ b) (⊤ ⇨ b) at h
  exact (hsing b hnb _).mp (mon.symm (by simpa [HilbertAlgebra.top_himp] using h))

theorem hilbert_ne_op_closed' {D : Type w} [HilbertAlgebra D]
    (hSI : @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D))
    {op : D} (hop : @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op) :
    ∀ x y : D, x ≠ op → y ≠ op → x ⇨ y ≠ op := by
  let _ := hilbertStructure D
  have hop_ne : op ≠ ⊤ := oneVal_hi D ▸ ((isOpremum_iff _ _ _).mp hop).1
  intro x y _ hy heq; have hy1 : y ≠ ⊤ := by rintro rfl; exact hop_ne (by simpa using heq.symm)
  exact hop_ne (heq.symm.trans (by
    rw [← hilbert_op_himp_eq_self hSI hop hy1 hy, HilbertAlgebra.himp_left_comm, heq,
      HilbertAlgebra.himp_self]))

theorem muLayer1_isCompletelyMeetIrred_of_surj {L : Language.{0, 0}} [L.IsAlgebraic]
    {M N : Type w} [L.Structure M] [L.Structure N] (hS : IsSimpleStructure L N)
    {φ : M →[L] N} (hφ : Function.Surjective φ) : IsCompletelyMeetIrred (Congruence.ker φ) :=
  Congruence.isSubdirectlyIrreducible_quotient_iff.mp <|
    (Language.Equiv.isSubdirectlyIrreducible_iff (Congruence.quotientKerEquivOfSurjective φ hφ)).mpr
      hS.isSubdirectlyIrreducible

theorem muLayer1_mem_depthLayer_one_of_surj {L : Language.{0, 0}} [L.IsAlgebraic]
    {M N : Type w} [L.Structure M] [L.Structure N]
    (hS : IsSimpleStructure L N) {φ : M →[L] N} (hφ : Function.Surjective φ)
    [Fintype (CmPoset L M)] :
    (⟨Congruence.ker φ, muLayer1_isCompletelyMeetIrred_of_surj hS hφ⟩ : CmPoset L M) ∈
      Order.depthLayer (CmPoset L M) 1 := by
  rw [Order.mem_depthLayer_iff, posetPointDepth_eq_one_iff_isSimpleStructure]
  exact (Language.Equiv.isSimpleStructure_iff (Congruence.quotientKerEquivOfSurjective φ hφ)).mpr hS

end PosetHelpers

/-! ### 3. First Layer `P_1(n)` for Subvarieties of `Hi` (`lem:P1`) -/

section LayerOneHi

/-- Canonical valuation `f_J : ULift (Fin n) → TwoHi` mapping `i ∈ J` to `1` and `i ∉ J` to `0`. -/
@[expose] noncomputable def fJHi {n : ℕ} (J : Set (Fin n)) (u : ULift.{w} (Fin n)) : TwoHi.{w} :=
  let _ := Classical.propDecidable; if u.down ∈ J then TwoHi.one else TwoHi.zero
theorem fJHi_def {n : ℕ} (J : Set (Fin n)) (u : ULift.{w} (Fin n)) :
    fJHi J u = let _ := Classical.propDecidable; if u.down ∈ J then TwoHi.one else TwoHi.zero :=
  rfl
@[simp] theorem fJHi_apply_mem {n : ℕ} {J : Set (Fin n)} {i : Fin n} (hi : i ∈ J) :
    fJHi J (ULift.up.{w} i) = TwoHi.one := by classical simp [fJHi_def, hi]
@[simp] theorem fJHi_apply_notMem {n : ℕ} {J : Set (Fin n)} {i : Fin n} (hi : i ∉ J) :
    fJHi J (ULift.up.{w} i) = TwoHi.zero := by classical simp [fJHi_def, hi]

/-- Unique homomorphism `FreeHi V n →[hilbertLanguage] TwoHi` extending `fJHi`. -/
noncomputable def liftFJHi {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (hnt : ∃ A ∈ V, Nontrivial A)
    {n : ℕ} (J : Set (Fin n)) : FreeHi V n →[hilbertLanguage] TwoHi.{w} :=
  FreeAlgebra.liftOfMem (nontrivial_var_contains_two_hi hV hVsub hnt) (fJHi J)

/-- Kernel congruence `μ_J = ker (liftFJHi J)` on `FreeHi V n`. -/
noncomputable def muLayer1Hi (V : Set (Bundled.{w} hilbertLanguage.Structure))
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (hnt : ∃ A ∈ V, Nontrivial A)
    (n : ℕ) (J : Set (Fin n)) : hilbertLanguage.Congruence (FreeHi V n) :=
  Congruence.ker (liftFJHi hV hVsub hnt J)

theorem muLayer1Hi_one_iot_iff {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (hnt : ∃ A ∈ V, Nontrivial A)
    {n : ℕ} (J : Set (Fin n)) (i : Fin n) :
    muLayer1Hi V hV hVsub hnt n J (oneVal hilbertOneTerm (FreeHi V n))
      (FreeAlgebra.iot V (ULift.{w} (Fin n)) (ULift.up i)) ↔ i ∈ J := by
  rw [muLayer1Hi, Congruence.ker_rel, HomClass.map_oneVal, oneVal_hi TwoHi.{w}, TwoHi.top_eq_one,
    liftFJHi, FreeAlgebra.liftOfMem_iot]
  let _ := Classical.propDecidable
  by_cases hi : i ∈ J <;> simp [fJHi_def, hi, TwoHi.zero_ne_one.symm]

theorem hi_congruence_eq_top_of_one_iot {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    {n : ℕ} (hF : Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w})
    (c : hilbertLanguage.Congruence (FreeHi V n))
    (hall : ∀ i : Fin n, c (oneVal hilbertOneTerm _) (FreeAlgebra.iot V _ (ULift.up i))) :
    c = ⊤ := by
  let F := FreeHi V n
  have hone : oneVal hilbertOneTerm F =
      Structure.funMap (L := hilbertLanguage) HilbertOp.one default := by
    rw [oneVal_def, hilbertOneTerm_def]
    exact Term.realize_constants.trans
      (congrArg (Structure.funMap (L := hilbertLanguage) HilbertOp.one) (Subsingleton.elim _ _))
  let S : hilbertLanguage.Substructure F :=
    ⟨{x : F | c (oneVal hilbertOneTerm F) x}, fun {_} fn xs hxs ↦ by
      cases fn
      · change c _ _; rw [Subsingleton.elim xs default, ← hone]; exact c.refl _
      · change c (oneVal hilbertOneTerm F) _
        have h11 := ((mem_varHi_iff.mp hF).imp_self (oneVal hilbertOneTerm F)).trans hone.symm
        conv_lhs => rw [← h11]
        exact c.fun_equiv (f := HilbertOp.imp) (x := ![oneVal hilbertOneTerm F,
          oneVal hilbertOneTerm F]) (y := xs) fun i ↦ by fin_cases i <;> exact hxs _⟩
  have hS : S = ⊤ := eq_top_iff.mpr <| (FreeAlgebra.closure_range_iot V _).symm.trans_le
    (Substructure.closure_le.mpr fun _ ⟨⟨i⟩, hi⟩ ↦ hi ▸ hall i)
  exact eq_top_iff.mpr fun x y _ ↦ c.trans (c.symm (show x ∈ S from hS ▸ Substructure.mem_top x))
    (show y ∈ S from hS ▸ Substructure.mem_top y)

private lemma liftFJHi_surjective {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (hnt : ∃ A ∈ V, Nontrivial A)
    {n : ℕ} {J : Set (Fin n)} (hJ : J ≠ Set.univ) :
    Function.Surjective (liftFJHi hV hVsub hnt J) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ ∉ J := by_contra fun h ↦ by
    push Not at h; exact hJ (Set.eq_univ_iff_forall.mpr h)
  rintro y; rcases TwoHi.eq_zero_or_one y with rfl | rfl
  · exact ⟨FreeAlgebra.iot V _ (ULift.up i₀), by rw [liftFJHi, FreeAlgebra.liftOfMem_iot,
      fJHi_apply_notMem hi₀]⟩
  · exact ⟨oneVal hilbertOneTerm _, by rw [HomClass.map_oneVal, oneVal_hi TwoHi.{w},
      TwoHi.top_eq_one]⟩

/-- Every proper subset `J ⊂ Fin n` yields a completely meet-irreducible congruence `muLayer1Hi J`
of depth `1` (`lem:P1`). -/
theorem muLayer1Hi_isCompletelyMeetIrred {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (hnt : ∃ A ∈ V, Nontrivial A)
    {n : ℕ} {J : Set (Fin n)} (hJ : J ≠ Set.univ) :
    IsCompletelyMeetIrred (muLayer1Hi V hV hVsub hnt n J) :=
  muLayer1_isCompletelyMeetIrred_of_surj isSimpleStructure_twoHi
    (liftFJHi_surjective hV hVsub hnt hJ)

theorem muLayer1Hi_mem_depthLayer_one {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (hnt : ∃ A ∈ V, Nontrivial A)
    {n : ℕ} [Fintype (CmPoset hilbertLanguage (FreeHi V n))] {J : Set (Fin n)}
    (hJ : J ≠ Set.univ) :
    (⟨muLayer1Hi V hV hVsub hnt n J, muLayer1Hi_isCompletelyMeetIrred hV hVsub hnt hJ⟩ :
      CmPoset hilbertLanguage (FreeHi V n)) ∈
      Order.depthLayer (CmPoset hilbertLanguage (FreeHi V n)) 1 :=
  let _ := finite_freeAlgebra_hi hV hVsub n
  muLayer1_mem_depthLayer_one_of_surj isSimpleStructure_twoHi (liftFJHi_surjective hV hVsub hnt hJ)

theorem muLayer1Hi_injOn {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (hnt : ∃ A ∈ V, Nontrivial A) (n : ℕ) :
    Set.InjOn (muLayer1Hi V hV hVsub hnt n) {J : Set (Fin n) | J ≠ Set.univ} := fun J₁ _ J₂ _ h ↦
  Set.ext fun i ↦ by rw [← muLayer1Hi_one_iot_iff hV hVsub hnt J₁ i,
    ← muLayer1Hi_one_iot_iff hV hVsub hnt J₂ i, h]

/-- **Lemma `lem:P1`**: for any nontrivial subvariety `V ⊆ varHi`, `P_1(n)` consists precisely of
`muLayer1Hi J` for proper subsets `J ⊂ Fin n`, and therefore has cardinality `2 ^ n - 1`. -/
theorem lem_P1_hi {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (hnt : ∃ A ∈ V, Nontrivial A)
    (n : ℕ) [Fintype (CmPoset hilbertLanguage (FreeHi V n))] :
    Order.depthLayer (CmPoset hilbertLanguage (FreeHi V n)) 1 =
      {μ : CmPoset hilbertLanguage (FreeHi V n) |
        ∃ J : Set (Fin n), J ≠ Set.univ ∧ μ.1 = muLayer1Hi V hV hVsub hnt n J} ∧
    Nat.card (Order.depthLayer (CmPoset hilbertLanguage (FreeHi V n)) 1) = 2 ^ n - 1 := by
  have _ := finite_freeAlgebra_hi hV hVsub n; have hFV := hVsub (freeAlgebra_mem_of_variety hV n)
  have hset : Order.depthLayer (CmPoset hilbertLanguage (FreeHi V n)) 1 =
      {μ : CmPoset hilbertLanguage (FreeHi V n) |
        ∃ J : Set (Fin n), J ≠ Set.univ ∧ μ.1 = muLayer1Hi V hV hVsub hnt n J} := by
    ext μ; refine ⟨fun hμ ↦ ?_, fun ⟨J, hJ, hμ⟩ ↦ ?_⟩
    · rw [Order.mem_depthLayer_iff, posetPointDepth_eq_one_iff_isSimpleStructure] at hμ
      obtain ⟨e⟩ := simple_varHi_equiv_twoHi (isEquationalVariety_varHi.quotient_mem hFV μ.1) hμ
      let φ : FreeHi V n →[hilbertLanguage] TwoHi.{w} := e.toHom.comp μ.1.quotMk
      let J : Set (Fin n) := {i | φ (FreeAlgebra.iot V _ (ULift.up i)) = TwoHi.one}
      have hφ_eq : φ = liftFJHi hV hVsub hnt J := FreeAlgebra.hom_ext fun u ↦ by
        rw [liftFJHi, FreeAlgebra.liftOfMem_iot]; by_cases hu : u.down ∈ J
        exacts [(fJHi_apply_mem hu).trans hu.symm |>.symm,
          (fJHi_apply_notMem hu).trans ((TwoHi.eq_zero_or_one _).resolve_right hu).symm |>.symm]
      have hker : Congruence.ker φ = μ.1 :=
        (Congruence.ker_comp_of_injective e.toHom μ.1.quotMk e.injective).trans μ.1.ker_quotMk
      refine ⟨J, fun hJuniv ↦ μ.2.ne_top (hi_congruence_eq_top_of_one_iot hFV μ.1 fun i ↦ ?_),
        by rw [muLayer1Hi, ← hφ_eq, hker]⟩
      rw [← hker, Congruence.ker_rel, HomClass.map_oneVal, oneVal_hi TwoHi.{w}, TwoHi.top_eq_one]
      exact (hJuniv ▸ Set.mem_univ i).symm
    · have he : μ = ⟨muLayer1Hi V hV hVsub hnt n J, muLayer1Hi_isCompletelyMeetIrred
          hV hVsub hnt hJ⟩ := Subtype.ext hμ
      rw [he]; exact muLayer1Hi_mem_depthLayer_one hV hVsub hnt hJ
  refine ⟨hset, ?_⟩; rw [hset]; let _ := Classical.propDecidable
  refine (Nat.card_congr (Equiv.ofBijective
    (fun J : {J : Set (Fin n) // J ≠ Set.univ} ↦ ⟨⟨muLayer1Hi V hV hVsub hnt n J.1,
      muLayer1Hi_isCompletelyMeetIrred hV hVsub hnt J.2⟩, ⟨J.1, J.2, rfl⟩⟩)
    ⟨fun J₁ J₂ h ↦ Subtype.ext (muLayer1Hi_injOn hV hVsub hnt n J₁.2 J₂.2
        (congrArg (·.1.1) h)),
      fun ⟨_, J, hJ, hμ⟩ ↦ ⟨⟨J, hJ⟩, Subtype.ext (Subtype.ext hμ.symm)⟩⟩)).symm.trans ?_
  have h1 : Fintype.card {J : Set (Fin n) // J = Set.univ} = 1 := by simp
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_set, Fintype.card_fin, h1]

end LayerOneHi

/-! ### 4. Inductive Layers `P_k(n)` for `V ⊆ varHi` (`lem:layers-gen`, `lem:layers`) -/

section LayersHi

/-- Canonical `Order.HilbertAlgebra` on `c.Quotient` when `Bundled.of M ∈ varHi`. -/
@[instance_reducible]
noncomputable def quotHilbertAlgebra {M : Type w} [hilbertLanguage.Structure M]
    (hM : Bundled.of (c := hilbertLanguage.Structure) M ∈ varHi.{w})
    (c : hilbertLanguage.Congruence M) : HilbertAlgebra c.Quotient :=
  @hilbertAlgebraOfStructure c.Quotient c.instStructureQuotient
    (mem_varHi_iff.mp (isEquationalVariety_varHi.quotient_mem hM c))

theorem hilbertStructure_quotHilbertAlgebra {M : Type w} [hilbertLanguage.Structure M]
    (hM : Bundled.of (c := hilbertLanguage.Structure) M ∈ varHi.{w})
    (c : hilbertLanguage.Congruence M) :
    @hilbertStructure c.Quotient (quotHilbertAlgebra hM c) = c.instStructureQuotient :=
  @hilbertStructure_hilbertAlgebraOfStructure c.Quotient c.instStructureQuotient
    (mem_varHi_iff.mp (isEquationalVariety_varHi.quotient_mem hM c))

theorem quotHilbertAlgebra_top {M : Type w} [hilbertLanguage.Structure M]
    (hM : Bundled.of (c := hilbertLanguage.Structure) M ∈ varHi.{w})
    (c : hilbertLanguage.Congruence M) :
    @Top.top c.Quotient (quotHilbertAlgebra hM c).toTop =
      @oneVal hilbertLanguage hilbertOneTerm c.Quotient c.instStructureQuotient := by
  have h1 := @oneVal_hi c.Quotient (quotHilbertAlgebra hM c)
  rw [hilbertStructure_quotHilbertAlgebra hM c] at h1; exact h1.symm

private lemma mastingCollapse_hilbert_exists {A : Type w} [sA : hilbertLanguage.Structure A]
    [instA : HilbertAlgebra A] (hsA : @hilbertStructure A instA = sA) :
    let _ : hilbertLanguage.Structure (Masting A) := hilbertStructure (Masting A)
    ∃ (c : Masting A →[hilbertLanguage] A), Function.Surjective c ∧ c ⊤ = ⊤ ∧ c Masting.op = ⊤ ∧
      (∀ a : A, c (Masting.of a) = a) ∧ (Congruence.ker c).IsMonolith := by
  rcases hsA with rfl; let _ := hilbertStructure A; let _ := hilbertStructure (Masting A)
  let f : Masting A → A := fun x ↦ match x.toOption with | none => ⊤ | some a => a
  have hf_of (a : A) : f (Masting.of a) = a := Masting.of_def a ▸ rfl
  let c : Masting A →[hilbertLanguage] A := ⟨f, fun {_} fn xs ↦ by
    cases fn; · rfl
    change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
    rcases Masting.eq_top_or_exists_of (xs 0) with h0 | ⟨a, h0⟩ <;>
      rcases Masting.eq_top_or_exists_of (xs 1) with h1 | ⟨b, h1⟩ <;> first
      | (simp [h0, h1, f, HilbertAlgebra.himp_self, HilbertAlgebra.top_himp,
          HilbertAlgebra.himp_top]; done)
      | (simp only [h0, h1, hf_of]; let _ := Classical.propDecidable; rw [Masting.of_himp_of]
         by_cases hab : a ⇨ b = ⊤ <;> simp only [hab, ↓reduceIte] <;> [exact rfl; exact hf_of _]),
    fun r _ ↦ isEmptyElim r⟩
  have hSI := isSubdirectlyIrreducible_masting_hilbert A
  obtain ⟨mon, hmon⟩ := isSubdirectlyIrreducible_iff_exists_monolith.mp hSI
  obtain ⟨op', _, hop'_iff, _, hop'⟩ := hilbert_si_monolith_op hSI hmon
  obtain rfl : op' = Masting.op := IsOpremum.unique
    (isCongruenceOrderableOn_hilbertAlgebra (Masting A)) hop' (isOpremum_masting_hilbert A)
  have hof_top : (Masting.of (⊤ : A) : Masting A) = Masting.op :=
    (Masting.of_def _).trans Masting.op_def.symm
  have hker_ne : Congruence.ker c ≠ ⊥ := fun hbot ↦ Masting.op_ne_top.symm <| Congruence.bot_rel.mp
    (hbot ▸ (Congruence.ker_rel c).mpr (by change f ⊤ = f Masting.op; rw [← hof_top, hf_of]))
  refine ⟨c, fun a ↦ ⟨Masting.of a, hf_of a⟩, rfl, hof_top ▸ hf_of ⊤, hf_of, le_antisymm
    (fun x y hxy ↦ by
      rw [Congruence.ker_rel] at hxy
      rcases Masting.eq_top_or_exists_of x with rfl | ⟨a, rfl⟩ <;>
        rcases Masting.eq_top_or_exists_of y with rfl | ⟨b, rfl⟩
      exacts [mon.refl ⊤,
        (by obtain rfl : b = ⊤ := ((show (⊤ : A) = f (Masting.of b) from hxy).trans
              (hf_of b)).symm; rw [hof_top]; exact (hop'_iff Masting.op).mpr (Or.inr rfl)),
        (by obtain rfl : a = ⊤ := (hf_of a).symm.trans hxy
            rw [hof_top]; exact mon.symm ((hop'_iff Masting.op).mpr (Or.inr rfl))),
        (by obtain rfl : a = b := (hf_of a).symm.trans (hxy.trans (hf_of b)); exact mon.refl _)])
    (hmon.le_of_ne_bot hker_ne) ▸ hmon⟩

private lemma mastingEquivOfMonolithHom {D Q : Type w} [HilbertAlgebra D] [HilbertAlgebra Q]
    [sD : hilbertLanguage.Structure D] [sQ : hilbertLanguage.Structure Q]
    (hsD : @hilbertStructure D _ = sD) (hsQ : @hilbertStructure Q _ = sQ)
    (hSI : IsSubdirectlyIrreducible hilbertLanguage D) {mon : hilbertLanguage.Congruence D}
    (hmon : mon.IsMonolith) (qHom : D →[hilbertLanguage] Q) (hq_surj : Function.Surjective qHom)
    (hq_ker : Congruence.ker qHom = mon) :
    let _ : hilbertLanguage.Structure (Masting Q) := hilbertStructure (Masting Q)
    ∃ e : D ≃[hilbertLanguage] Masting Q, ∀ x : D, e x = let _ := Classical.propDecidable
      if x = ⊤ then ⊤ else if mon ⊤ x then Masting.op else Masting.of (qHom x) := by
  rcases hsD with rfl; rcases hsQ with rfl
  let _ := hilbertStructure D; let _ := hilbertStructure Q; let _ := hilbertStructure (Masting Q)
  obtain ⟨op, hop_ne, hop_iff, hsing, hop_oprem⟩ := hilbert_si_monolith_op hSI hmon
  have ha_op (a : D) (ha : a ≠ ⊤) : a ⇨ op = ⊤ := (congLe_hilbertAlgebra_iff a op).mp
    (((isOpremum_iff _ _ _).mp hop_oprem).2 a (oneVal_hi D ▸ ha))
  have hq_top : qHom ⊤ = ⊤ := qHom.map_fun (HilbertOp.one : hilbertLanguage.Functions 0) Fin.elim0
  have hq_himp (a b : D) : qHom (a ⇨ b) = qHom a ⇨ qHom b :=
    (qHom.map_fun (HilbertOp.imp : hilbertLanguage.Functions 2) ![a, b]).trans
      (congrArg (Structure.funMap (L := hilbertLanguage) HilbertOp.imp)
        (funext fun i ↦ by fin_cases i <;> rfl))
  have hmon_top (x : D) : mon ⊤ x ↔ qHom x = ⊤ := by
    rw [← hq_ker, Congruence.ker_rel, hq_top, eq_comm]
  let _ := Classical.propDecidable
  let f : D → Masting Q := fun x ↦
    if x = ⊤ then ⊤ else if mon ⊤ x then Masting.op else Masting.of (qHom x)
  let g : Masting Q → D := fun y ↦ match y.toOption with
    | none => ⊤ | some r => if r = ⊤ then op else Classical.choose (hq_surj r)
  have hf_top : f ⊤ = ⊤ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hf_op : f op = Masting.op := by simp [f, hop_ne, (hop_iff op).mpr (Or.inr rfl)]
  have hf_of {x : D} (hx : ¬ mon ⊤ x) : f x = Masting.of (qHom x) := by
    have hx1 : x ≠ ⊤ := fun h ↦ hx (h ▸ mon.refl ⊤); simp [f, hx1, hx]
  have hof_top : (Masting.of (⊤ : Q) : Masting Q) = Masting.op :=
    (Masting.of_def _).trans Masting.op_def.symm
  refine ⟨⟨⟨f, g, fun x ↦ ?_, fun y ↦ ?_⟩, fun {_} fn xs ↦ ?_, fun r _ ↦ isEmptyElim r⟩,
    fun _ ↦ rfl⟩
  · by_cases hx1 : x = ⊤; · simp [f, g, hx1]
    by_cases hm : mon ⊤ x
    · simp only [f, hx1, hm, ↓reduceIte]
      simp only [g, Masting.toOption_op, ↓reduceIte]
      exact (((hop_iff x).mp hm).resolve_left hx1).symm
    · rw [hf_of hm]; simp only [g, Masting.toOption_of, (hmon_top x).not.mp hm, ↓reduceIte]
      exact (hsing x hm _).mp (hq_ker ▸ (Congruence.ker_rel qHom).mpr
        (Classical.choose_spec (hq_surj (qHom x))).symm)
  · rcases Masting.eq_top_or_exists_of y with rfl | ⟨r, rfl⟩; · simp [g, hf_top]
    by_cases hr : r = ⊤; · subst hr; simp [hof_top, g, hf_op]
    · have hspec := Classical.choose_spec (hq_surj r)
      simp only [g, Masting.toOption_of, hr, ↓reduceIte]
      rw [hf_of (fun h ↦ hr (hspec.symm.trans ((hmon_top _).mp h))), hspec]
  · cases fn; · exact hf_top
    change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
    by_cases h1 : xs 1 = ⊤; · simp [h1, HilbertAlgebra.himp_top, hf_top]
    by_cases h0 : xs 0 = ⊤; · simp [h0, HilbertAlgebra.top_himp, hf_top]
    by_cases hop1 : xs 1 = op
    · rw [hop1, ha_op _ h0, hf_top, hf_op, ← hof_top]
      rcases eq_or_ne (xs 0) op with rfl | h0op
      · rw [hf_op, ← hof_top]; exact (Masting.of_himp_of_eq_top (HilbertAlgebra.himp_top _)).symm
      · rw [hf_of (fun hm ↦ ((hop_iff _).mp hm).elim h0 h0op)]
        exact (Masting.of_himp_of_eq_top (HilbertAlgebra.himp_top _)).symm
    have hm1 : ¬ mon ⊤ (xs 1) := fun hm ↦ ((hop_iff _).mp hm).elim h1 hop1
    by_cases hop0 : xs 0 = op
    · rw [hop0, hilbert_op_himp_eq_self hSI hop_oprem h1 hop1, hf_op, hf_of hm1, ← hof_top,
        Masting.of_himp_of, HilbertAlgebra.top_himp,
        ite_eq_right_iff.mpr fun h ↦ absurd h fun hq ↦ hm1 ((hmon_top _).mpr hq)]
    have hm0 : ¬ mon ⊤ (xs 0) := fun hm ↦ ((hop_iff _).mp hm).elim h0 hop0
    have hne := hilbert_ne_op_closed' hSI hop_oprem (xs 0) (xs 1) hop0 hop1
    rw [hf_of hm0, hf_of hm1, Masting.of_himp_of, ← hq_himp]
    by_cases htop : xs 0 ⇨ xs 1 = ⊤; · simp [htop, hq_top, hf_top]
    · have hnt : ¬ mon ⊤ (xs 0 ⇨ xs 1) := fun h ↦ ((hop_iff _).mp h).elim htop hne
      rw [hf_of hnt, ite_eq_right_iff.mpr fun h ↦ absurd h fun hq ↦ hnt ((hmon_top _).mpr hq)]

theorem masting_quot_equiv_of_cm {M : Type w} [hilbertLanguage.Structure M]
    (hM : Bundled.of (c := hilbertLanguage.Structure) M ∈ varHi.{w})
    (μ : CmPoset hilbertLanguage M) :
    let γ := cmCover μ.1; let _ := quotHilbertAlgebra hM γ
    let _ := hilbertStructure (Masting γ.Quotient)
    ∃ e : μ.1.Quotient ≃[hilbertLanguage] Masting γ.Quotient, ∀ x : M, e (μ.1.quotMk x) =
      let _ := Classical.propDecidable
      if μ.1 (oneVal hilbertOneTerm M) x then ⊤
      else if γ (oneVal hilbertOneTerm M) x then Masting.op else Masting.of (γ.quotMk x) := by
  dsimp only; let γ := cmCover μ.1; let _ := quotHilbertAlgebra hM μ.1
  let _ := quotHilbertAlgebra hM γ; let _ := hilbertStructure (Masting γ.Quotient)
  have hμγ : μ.1 ≤ cmCover μ.1 := by rw [cmCover_eq_sInf_cmPoset μ]; exact le_iInf fun ν ↦ ν.2.le
  let qHom : μ.1.Quotient →[hilbertLanguage] γ.Quotient :=
    μ.1.lift γ.quotMk (hμγ.trans_eq γ.ker_quotMk.symm)
  have hq_ker : Congruence.ker qHom = μ.1.correspondence ⟨γ, hμγ⟩ := Congruence.ext fun a b ↦ by
    obtain ⟨x, rfl⟩ := μ.1.quotMk_surjective a; obtain ⟨y, rfl⟩ := μ.1.quotMk_surjective b
    rw [Congruence.ker_rel, Congruence.correspondence_apply, Congruence.quotCongruence_quotMk]
    exact γ.quotMk_eq_iff
  obtain ⟨e, he⟩ := @mastingEquivOfMonolithHom μ.1.Quotient γ.Quotient
    (quotHilbertAlgebra hM μ.1) (quotHilbertAlgebra hM γ) μ.1.instStructureQuotient
    γ.instStructureQuotient (hilbertStructure_quotHilbertAlgebra hM μ.1)
    (hilbertStructure_quotHilbertAlgebra hM γ)
    (Congruence.isSubdirectlyIrreducible_quotient_iff.mpr μ.2) (μ.1.correspondence ⟨γ, hμγ⟩)
    (cmCover_monolith μ hμγ) qHom (fun q ↦ ⟨μ.1.quotMk (Classical.choose (γ.quotMk_surjective q)),
      Classical.choose_spec (γ.quotMk_surjective q)⟩) hq_ker
  refine ⟨e, fun x ↦ ?_⟩; rw [he]
  have h1 : (μ.1.quotMk x = (⊤ : μ.1.Quotient)) ↔ μ.1 (oneVal hilbertOneTerm M) x := by
    rw [quotHilbertAlgebra_top hM μ.1, ← HomClass.map_oneVal μ.1.quotMk hilbertOneTerm,
      eq_comm, μ.1.quotMk_eq_iff]
  have h2 : (μ.1.correspondence ⟨γ, hμγ⟩) (⊤ : μ.1.Quotient) (μ.1.quotMk x) ↔
      γ (oneVal hilbertOneTerm M) x := by
    rw [quotHilbertAlgebra_top hM μ.1, ← HomClass.map_oneVal μ.1.quotMk hilbertOneTerm,
      Congruence.correspondence_apply, Congruence.quotCongruence_quotMk]
  let _ := Classical.propDecidable; simp only [h1, h2]; rfl

theorem freeAlgebra_mem_varHi {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (n : ℕ) :
    Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w} :=
  hVsub (freeAlgebra_mem_of_variety hV n)

theorem mastingQuot_mem_varHi {M : Type w} [hilbertLanguage.Structure M]
    (hM : Bundled.of (c := hilbertLanguage.Structure) M ∈ varHi.{w})
    (c : hilbertLanguage.Congruence M) :
    let _ := quotHilbertAlgebra hM c; let _ := hilbertStructure (Masting c.Quotient)
    Bundled.of (c := hilbertLanguage.Structure) (Masting c.Quotient) ∈ varHi.{w} :=
  let _ := quotHilbertAlgebra hM c; let _ := hilbertStructure (Masting c.Quotient)
  (@mem_varHi_iff (Bundled.of (Masting c.Quotient))).mpr
    (instIsHilbertStructureOfHilbertStructure (Masting c.Quotient))

/-- `X_one c = {i : Fin n | c 1 x_i}` for a congruence `c` on `FreeHi V n`. -/
def freeOneSetHi {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    (c : hilbertLanguage.Congruence (FreeHi V n)) : Set (Fin n) :=
  {i : Fin n | c (oneVal hilbertOneTerm (FreeHi V n)) (FreeAlgebra.iot V _ (ULift.up i))}

@[simp] theorem mem_freeOneSetHi_iff {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    {c : hilbertLanguage.Congruence (FreeHi V n)} {i : Fin n} :
    i ∈ freeOneSetHi c ↔
      c (oneVal hilbertOneTerm (FreeHi V n)) (FreeAlgebra.iot V _ (ULift.up i)) := Iff.rfl

/-- Generator map `f_L^G` on `ULift (Fin n)` into `Masting γ.Quotient`. -/
noncomputable def fLGHi {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w})
    (γ : hilbertLanguage.Congruence (FreeHi V n))
    (L : Set (Fin n)) (u : ULift.{w} (Fin n)) : Masting γ.Quotient :=
  let _ := Classical.propDecidable; let _ := quotHilbertAlgebra hF γ
  if u.down ∈ L then ⊤ else if u.down ∈ freeOneSetHi γ then Masting.op
  else Masting.of (γ.quotMk (FreeAlgebra.iot V _ u))

/-- Homomorphic extension `f̄_L^γ : FreeHi V n →[hilbertLanguage] Masting γ.Quotient`. -/
noncomputable def liftFLGHi {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w})
    (γ : hilbertLanguage.Congruence (FreeHi V n)) (L : Set (Fin n))
    (hMast : let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V) :
    let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
    FreeHi V n →[hilbertLanguage] Masting γ.Quotient :=
  let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
  FreeAlgebra.liftOfMem (B := Masting γ.Quotient) hMast (fLGHi hF γ L)

@[simp] theorem liftFLGHi_iot {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w})
    (γ : hilbertLanguage.Congruence (FreeHi V n)) (L : Set (Fin n))
    (hMast : let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V)
    (u : ULift.{w} (Fin n)) :
    liftFLGHi hF γ L hMast (FreeAlgebra.iot V _ u) = fLGHi hF γ L u :=
  let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
  FreeAlgebra.liftOfMem_iot (B := Masting γ.Quotient) hMast (fLGHi hF γ L) u

/-- Next-layer congruence `μ_L^G = ker (f̄_L^G)` in `FreeHi V n`. -/
noncomputable def muNextHi {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w})
    (G : UpperSet (CmPoset hilbertLanguage (FreeHi V n))) (L : Set (Fin n))
    (hMast : let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertLanguage (FreeHi V n))), μ.1
      let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V) :
    hilbertLanguage.Congruence (FreeHi V n) :=
  let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertLanguage (FreeHi V n))), μ.1
  let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
  Congruence.ker (liftFLGHi hF γ L hMast)

theorem liftFLG_surjective_core {M : Type w} [hilbertLanguage.Structure M]
    (hM : Bundled.of (c := hilbertLanguage.Structure) M ∈ varHi.{w})
    {γ : hilbertLanguage.Congruence M} {S : Set M}
    (hgen : Substructure.closure hilbertLanguage S = ⊤)
    [sM : hilbertLanguage.Structure (Masting γ.Quotient)]
    (hsM : @hilbertStructure (Masting γ.Quotient)
      (@Masting.instHilbertAlgebra γ.Quotient (quotHilbertAlgebra hM γ)) = sM)
    (φ : M →[hilbertLanguage] Masting γ.Quotient)
    (hop : @Masting.op γ.Quotient (quotHilbertAlgebra hM γ).toTop ∈ φ.range)
    (hs : ∀ x ∈ S, ¬ γ (oneVal hilbertOneTerm M) x → Masting.of (γ.quotMk x) ∈ φ.range) :
    Function.Surjective φ := by
  rcases hsM with rfl
  let _ := quotHilbertAlgebra hM γ; let _ := hilbertStructure (Masting γ.Quotient)
  have h1 : (⊤ : Masting γ.Quotient) ∈ φ.range :=
    ⟨oneVal hilbertOneTerm M, by rw [HomClass.map_oneVal, oneVal_hi (Masting γ.Quotient)]⟩
  have hof_top : (Masting.of (⊤ : γ.Quotient) : Masting γ.Quotient) = Masting.op :=
    (Masting.of_def _).trans Masting.op_def.symm
  let T : hilbertLanguage.Substructure γ.Quotient :=
    { carrier := {q | Masting.of q ∈ φ.range}
      fun_mem := fun {_} fn xs hxs ↦ by
        cases fn
        · have h1q : Structure.funMap (L := hilbertLanguage) HilbertOp.one xs = (⊤ : γ.Quotient) :=
            by rw [← hilbertStructure_quotHilbertAlgebra hM γ]; rfl
          change Masting.of (Structure.funMap (L := hilbertLanguage) HilbertOp.one xs) ∈ φ.range
          rw [h1q, hof_top]; exact hop
        · change Masting.of (Structure.funMap (L := hilbertLanguage) HilbertOp.imp xs) ∈ φ.range
          rw [show Structure.funMap (L := hilbertLanguage) HilbertOp.imp xs = xs 0 ⇨ xs 1 from
            by rw [← hilbertStructure_quotHilbertAlgebra hM γ]; rfl]
          by_cases htop : xs 0 ⇨ xs 1 = ⊤; · rw [htop, hof_top]; exact hop
          · have hmul : Masting.of (xs 0) ⇨ Masting.of (xs 1) ∈ φ.range := φ.range.fun_mem
              (HilbertOp.imp : hilbertLanguage.Functions 2) ![Masting.of (xs 0), Masting.of (xs 1)]
              fun i ↦ by fin_cases i <;> exact hxs _
            let _ := Classical.propDecidable
            rwa [Masting.of_himp_of, ite_eq_right_iff.mpr fun h ↦ absurd h htop] at hmul }
  have hT : T = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨x, rfl⟩ := γ.quotMk_surjective q
    refine (Substructure.closure_le (S := T.comap γ.quotMk)).mpr (fun s hsS ↦ ?_)
      (hgen.symm ▸ Substructure.mem_top x)
    change Masting.of (γ.quotMk s) ∈ φ.range; by_cases hγ : γ (oneVal hilbertOneTerm M) s
    · rw [show γ.quotMk s = ⊤ from quotHilbertAlgebra_top hM γ ▸
        (HomClass.map_oneVal γ.quotMk hilbertOneTerm).symm ▸ (Congruence.quotMk_eq_iff.mpr hγ).symm,
        hof_top]; exact hop
    · exact hs s hsS hγ
  exact fun y ↦ by
    rcases Masting.eq_top_or_exists_of y with rfl | ⟨q, rfl⟩
    exacts [h1, show q ∈ T from hT ▸ Substructure.mem_top q]

private lemma liftFLGHi_surjective {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w})
    {γ : hilbertLanguage.Congruence (FreeHi V n)} {L : Set (Fin n)} (hLsub : L ⊆ freeOneSetHi γ)
    (hLne : L ≠ freeOneSetHi γ)
    (hMast : let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V) :
    let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
    Function.Surjective (liftFLGHi hF γ L hMast) := by
  let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
  obtain ⟨i₀, hi₀γ, hi₀L⟩ : ∃ i₀ : Fin n, i₀ ∈ freeOneSetHi γ ∧ i₀ ∉ L := by
    by_contra h; push Not at h; exact hLne (Set.Subset.antisymm hLsub fun i hi ↦ h i hi)
  refine liftFLG_surjective_core hF (FreeAlgebra.closure_range_iot V _) rfl (liftFLGHi hF γ L hMast)
    ⟨FreeAlgebra.iot V _ (ULift.up i₀), by rw [liftFLGHi_iot]; simp [fLGHi, hi₀γ, hi₀L]⟩ ?_
  rintro _ ⟨⟨i⟩, rfl⟩ hi; refine ⟨FreeAlgebra.iot V _ (ULift.up i), ?_⟩
  rw [liftFLGHi_iot]; have hiL : i ∉ L := fun h ↦ hi (hLsub h)
  simp [fLGHi, mem_freeOneSetHi_iff.not.mpr hi, hiL]

theorem muNext_core_props {M : Type w} [hilbertLanguage.Structure M]
    (hM : Bundled.of (c := hilbertLanguage.Structure) M ∈ varHi.{w})
    [instFin : Fintype (CmPoset hilbertLanguage M)] {k : ℕ} (hk : 2 ≤ k)
    {G : UpperSet (CmPoset hilbertLanguage M)}
    (hG : (G : Set (CmPoset hilbertLanguage M)) ⊆
      ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer (CmPoset hilbertLanguage M) r)
    (hGne : ((G : Set (CmPoset hilbertLanguage M)) ∩
      Order.depthLayer (CmPoset hilbertLanguage M) (k - 1)).Nonempty)
    {γ : hilbertLanguage.Congruence M} (hγ : γ = ⨅ ν ∈ (G : Set (CmPoset hilbertLanguage M)), ν.1)
    [sM : hilbertLanguage.Structure (Masting γ.Quotient)]
    (hsM : @hilbertStructure (Masting γ.Quotient)
      (@Masting.instHilbertAlgebra γ.Quotient (quotHilbertAlgebra hM γ)) = sM)
    (φ : M →[hilbertLanguage] Masting γ.Quotient) (hφ_surj : Function.Surjective φ)
    (hc_hom : ∀ (c : @Hom hilbertLanguage (Masting γ.Quotient) γ.Quotient sM
        γ.instStructureQuotient),
      c ⊤ = @oneVal hilbertLanguage hilbertOneTerm γ.Quotient γ.instStructureQuotient →
      c (@Masting.op γ.Quotient (quotHilbertAlgebra hM γ).toTop) =
        @oneVal hilbertLanguage hilbertOneTerm γ.Quotient γ.instStructureQuotient →
      (∀ a : γ.Quotient, c (Masting.of a) = a) → ∀ x : M, c (φ x) = γ.quotMk x) :
    ∃ (hμ : IsCompletelyMeetIrred (Congruence.ker φ)), cmCover (Congruence.ker φ) = γ ∧
      (∀ ν : CmPoset hilbertLanguage M, Congruence.ker φ < ν.1 ↔ ν ∈ G) ∧
      Order.posetPointDepth (⟨Congruence.ker φ, hμ⟩ : CmPoset hilbertLanguage M) = k := by
  rcases hsM with rfl; let _ := quotHilbertAlgebra hM γ
  let _ := hilbertStructure (Masting γ.Quotient); let μ := Congruence.ker φ
  let he := Congruence.quotientKerEquivOfSurjective φ hφ_surj
  have hμ_cm : IsCompletelyMeetIrred μ := Congruence.isSubdirectlyIrreducible_quotient_iff.mp <|
    (Language.Equiv.isSubdirectlyIrreducible_iff he).mpr
      (isSubdirectlyIrreducible_masting_hilbert _)
  obtain ⟨c, _, hc_top, hc_op, hc_of, hc_mon⟩ :=
    mastingCollapse_hilbert_exists (hilbertStructure_quotHilbertAlgebra hM γ)
  have hcφ : ∀ x : M, c (φ x) = γ.quotMk x := hc_hom c
    (hc_top.trans (quotHilbertAlgebra_top hM γ)) (hc_op.trans (quotHilbertAlgebra_top hM γ)) hc_of
  have hμγ : μ ≤ γ := fun x y hxy ↦
    γ.quotMk_eq_iff.mp (hcφ x ▸ hcφ y ▸ congrArg c ((Congruence.ker_rel φ).mp hxy))
  have hmon_eq : he.congruenceOrderIso.symm (Congruence.ker c) = μ.correspondence ⟨γ, hμγ⟩ :=
    Congruence.ext fun a b ↦ by
      obtain ⟨x, rfl⟩ := μ.quotMk_surjective a; obtain ⟨y, rfl⟩ := μ.quotMk_surjective b
      rw [Equiv.congruenceOrderIso_symm_apply_rel, Congruence.ker_rel,
        Congruence.correspondence_apply, Congruence.quotCongruence_quotMk,
        Congruence.quotientKerEquivOfSurjective_quotMk φ hφ_surj,
        Congruence.quotientKerEquivOfSurjective_quotMk φ hφ_surj, hcφ, hcφ, γ.quotMk_eq_iff]
  have hcov : cmCover μ = γ := by
    rw [cmCover_eq_correspondence_symm_monolith (hmon_eq ▸
      he.symm.isMonolith_congruenceOrderIso_iff.mpr hc_mon), μ.correspondence.symm_apply_apply]
  have hup : ∀ ν : CmPoset hilbertLanguage M, μ < ν.1 ↔ ν ∈ G := fun ν ↦ ⟨fun hlt ↦ by
    have _ : Finite (CmPoset hilbertLanguage M) := @Fintype.finite _ instFin
    obtain ⟨ρ, hρG, hρν⟩ := exists_le_of_iInf_mem_le_of_isDistrib
      (isCongruenceDistributive_iff.mp (isCongruenceDistributiveClass_varHi (Bundled.of M) hM))
      ν.2.infIrred ⟨hGne.some, hGne.some_mem.1⟩ (fun ρ : CmPoset hilbertLanguage M ↦ ρ.1)
      (hγ ▸ hcov ▸ cmCover_def μ ▸ sInf_le hlt)
    exact G.upper hρν hρG, fun hνG ↦
    lt_of_lt_of_le (hcov ▸ cmCover_def μ ▸ isCompletelyMeetIrred_iff_lt_sInf.mp hμ_cm)
      (hγ ▸ iInf₂_le ν hνG)⟩
  exact ⟨hμ_cm, hcov, hup, posetPointDepth_eq_of_lt_iff_mem hk hG hGne
    (μ := (⟨μ, hμ_cm⟩ : CmPoset _ _)) fun ν ↦ Subtype.mk_lt_mk.trans (hup ν)⟩

private lemma muNextHi_props {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n k : ℕ}
    (hk : 2 ≤ k) (hF : Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w})
    [Fintype (CmPoset hilbertLanguage (FreeHi V n))]
    {G : UpperSet (CmPoset hilbertLanguage (FreeHi V n))}
    (hG : (G : Set (CmPoset hilbertLanguage (FreeHi V n))) ⊆
      ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer (CmPoset hilbertLanguage _) r)
    (hGne : ((G : Set (CmPoset hilbertLanguage (FreeHi V n))) ∩
      Order.depthLayer (CmPoset hilbertLanguage _) (k - 1)).Nonempty) {L : Set (Fin n)}
    (hLsub : L ⊆ freeOneSetHi (⨅ μ ∈ (G : Set (CmPoset hilbertLanguage (FreeHi V n))), μ.1))
    (hLne : L ≠ freeOneSetHi (⨅ μ ∈ (G : Set (CmPoset hilbertLanguage (FreeHi V n))), μ.1))
    (hMast : let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertLanguage (FreeHi V n))), μ.1
      let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
      Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V) :
    let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertLanguage (FreeHi V n))), μ.1
    let μ := muNextHi hF G L hMast
    ∃ (hμ : IsCompletelyMeetIrred μ), cmCover μ = γ ∧
      (∀ ν : CmPoset hilbertLanguage (FreeHi V n), μ < ν.1 ↔ ν ∈ G) ∧
      Order.posetPointDepth (⟨μ, hμ⟩ : CmPoset _ _) = k ∧ freeOneSetHi μ = L := by
  dsimp only; let γ := ⨅ μ ∈ (G : Set (CmPoset hilbertLanguage (FreeHi V n))), μ.1
  let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
  let φ := liftFLGHi hF γ L hMast; change ∃ hμ, _
  obtain ⟨hμ_cm, hcov, hup, hdepth⟩ := muNext_core_props hF hk hG hGne rfl rfl φ
    (liftFLGHi_surjective hF hLsub hLne hMast) fun c hc_top hc_op hc_of x ↦
      DFunLike.congr_fun (show c.comp φ = γ.quotMk from FreeAlgebra.hom_ext fun ⟨i⟩ ↦ by
        change c (φ (FreeAlgebra.iot V _ (ULift.up i))) = γ.quotMk _
        rw [liftFLGHi_iot hF γ L hMast _, fLGHi]; let _ := Classical.propDecidable
        split_ifs with h1 h2
        · exact hc_top.trans (HomClass.map_oneVal γ.quotMk hilbertOneTerm ▸
            (Congruence.quotMk_eq_iff.mpr (hLsub h1)))
        · exact hc_op.trans (HomClass.map_oneVal γ.quotMk hilbertOneTerm ▸
            (Congruence.quotMk_eq_iff.mpr h2))
        · exact hc_of _) x
  refine ⟨hμ_cm, hcov, hup, hdepth, Set.ext fun i ↦ ?_⟩
  change Congruence.ker φ _ _ ↔ _; rw [Congruence.ker_rel, HomClass.map_oneVal,
    oneVal_hi (Masting γ.Quotient), liftFLGHi_iot hF γ L hMast _]
  by_cases hiL : i ∈ L <;> by_cases hiγ : i ∈ freeOneSetHi γ <;>
    simp [fLGHi, hiL, hiγ, Masting.op_ne_top.symm, Masting.top_ne_of]

private lemma freeOneSetHi_ne_of_cover {V : Set (Bundled.{w} hilbertLanguage.Structure)} {n : ℕ}
    (hF : Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w})
    (μ : CmPoset hilbertLanguage (FreeHi V n))
    (γ : hilbertLanguage.Congruence (FreeHi V n)) (hγ : γ = cmCover μ.1) :
    let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
    (freeOneSetHi μ.1 ≠ freeOneSetHi γ) ∧
      ∃ e : μ.1.Quotient ≃[hilbertLanguage] Masting γ.Quotient, ∀ x, e (μ.1.quotMk x) =
        let _ := Classical.propDecidable
        if μ.1 (oneVal hilbertOneTerm _) x then ⊤
        else if γ (oneVal hilbertOneTerm _) x then Masting.op else Masting.of (γ.quotMk x) := by
  subst hγ; dsimp only; let γ := cmCover μ.1
  let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
  obtain ⟨e, he⟩ := masting_quot_equiv_of_cm hF μ; refine ⟨fun heq ↦ ?_, e, he⟩
  let S : hilbertLanguage.Substructure (Masting γ.Quotient) :=
    ⟨{y | y ≠ Masting.op}, fun {_} fn xs hxs ↦ by
      cases fn; · exact Masting.op_ne_top.symm
      exact hilbert_ne_op_closed' (isSubdirectlyIrreducible_masting_hilbert γ.Quotient)
        (isOpremum_masting_hilbert γ.Quotient) (xs 0) (xs 1) (hxs 0) (hxs 1)⟩
  have hle : Substructure.closure hilbertLanguage (Set.range (FreeAlgebra.iot V _)) ≤
      S.comap (e.toHom.comp μ.1.quotMk) := Substructure.closure_le.mpr (by
    rintro _ ⟨⟨i⟩, rfl⟩; change e (μ.1.quotMk (FreeAlgebra.iot V _ (ULift.up i))) ≠ Masting.op
    rw [he, ← mem_freeOneSetHi_iff (c := μ.1), ← mem_freeOneSetHi_iff (c := γ)]
    let _ := Classical.propDecidable
    by_cases h1 : i ∈ freeOneSetHi μ.1; · simp [h1, Masting.op_ne_top.symm]
    have h2 : i ∉ freeOneSetHi γ := fun h ↦ h1 (heq ▸ h); simp only [h1, h2, ↓reduceIte]
    intro heq_op; rw [Masting.op_def.trans (Masting.of_def _).symm, Masting.of_inj,
      quotHilbertAlgebra_top hF γ, ← HomClass.map_oneVal γ.quotMk hilbertOneTerm,
      eq_comm, γ.quotMk_eq_iff] at heq_op
    exact h2 heq_op)
  rw [FreeAlgebra.closure_range_iot] at hle
  obtain ⟨x, hx⟩ := (e.surjective.comp μ.1.quotMk_surjective) (Masting.op : Masting γ.Quotient)
  exact (show Masting.op ∈ S from hx ▸ hle (Substructure.mem_top x)) rfl

private lemma depth_le_of_freeOneSetHi_ssubset {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    {n : ℕ} (hF : Bundled.of (c := hilbertLanguage.Structure) (FreeHi V n) ∈ varHi.{w})
    [Fintype (CmPoset hilbertLanguage (FreeHi V n))]
    (hstep : ∀ μ ν : CmPoset hilbertLanguage (FreeHi V n),
      μ < ν → freeOneSetHi μ.1 ⊂ freeOneSetHi ν.1) :
    Order.posetDepth (CmPoset hilbertLanguage (FreeHi V n)) ≤ n := by
  refine csSup_le (Order.posetDepth_set_nonempty _) fun m ⟨_, f, hf⟩ ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm; · exact Nat.zero_le _
  let _ := Classical.propDecidable
  let s (i : Fin m) : Finset (Fin n) := (freeOneSetHi (f i).1).toFinset
  have hlt : StrictMono s := fun i j hij ↦ Finset.ssubset_iff_subset_ne.mpr
    ⟨fun a ha ↦ Set.mem_toFinset.mpr ((hstep _ _ (hf hij)).1 (Set.mem_toFinset.mp ha)), fun heq ↦
      (hstep _ _ (hf hij)).ne (Set.ext fun a ↦ by simpa [s] using Finset.ext_iff.mp heq a)⟩
  have hlast_ne : s ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ≠ Finset.univ := fun huniv ↦
    (f ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).2.ne_top (hi_congruence_eq_top_of_one_iot hF _ fun i ↦ by
      have : i ∈ s ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := huniv ▸ Finset.mem_univ i
      exact Set.mem_toFinset.mp this)
  have hcard_lt : (s ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).card < n :=
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, hlast_ne⟩)).trans_eq (Finset.card_fin n)
  have hlt_n : m - 1 < n := lt_of_le_of_lt (card_chain_ssubset_le s hlt hm) hcard_lt
  exact Nat.le_of_lt_succ (Nat.sub_lt_iff_lt_add hm |>.mp hlt_n)

/-- **Lemma `lem:layers-gen`**: inductive characterization of layers `P_k(n)` (`k ≥ 2`) and upper
height bound `min n (posetDepth (CmPoset _ F))` for an arbitrary subvariety `V ⊆ varHi`. -/
theorem lem_layers_gen_hi {V : Set (Bundled.{w} hilbertLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHi.{w}) (n : ℕ)
    [Fintype (CmPoset hilbertLanguage (FreeHi V n))] :
    let C := CmPoset hilbertLanguage (FreeHi V n); let hF := freeAlgebra_mem_varHi hV hVsub n
    (∀ k : ℕ, 2 ≤ k →
      (∀ (G : UpperSet C) (L : Set (Fin n)),
        (G : Set C) ⊆ ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer C r →
        ((G : Set C) ∩ Order.depthLayer C (k - 1)).Nonempty →
        let γ := ⨅ μ ∈ (G : Set C), μ.1
        L ⊆ freeOneSetHi γ → L ≠ freeOneSetHi γ →
        (hMast : let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
          Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V) →
        ∃ (hμ : IsCompletelyMeetIrred (muNextHi hF G L hMast)),
          Order.posetPointDepth (⟨muNextHi hF G L hMast, hμ⟩ : C) = k ∧
          cmCover (muNextHi hF G L hMast) = γ ∧ freeOneSetHi (muNextHi hF G L hMast) = L) ∧
      (∀ μ ∈ Order.depthLayer C k,
        let G : UpperSet C := ⟨{ν | μ < ν}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
        let γ := ⨅ ν ∈ (G : Set C), ν.1; let L := freeOneSetHi μ.1
        (G : Set C) ⊆ ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer C r ∧
        ((G : Set C) ∩ Order.depthLayer C (k - 1)).Nonempty ∧
        L ⊆ freeOneSetHi γ ∧ L ≠ freeOneSetHi γ ∧
        (∀ ν : C, μ < ν → ∃ i : Fin n, i ∈ freeOneSetHi ν.1 ∧ i ∉ L) ∧
        ∃ (hMast : let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
          Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V),
          μ.1 = muNextHi hF G L hMast)) ∧
    Order.posetDepth C ≤ n ∧
      (∀ r : ℕ, min n (Order.posetDepth C) < r → Order.depthLayer C r = ∅) := by
  dsimp only; have hF := freeAlgebra_mem_varHi hV hVsub n
  have hFV := freeAlgebra_mem_of_variety hV n
  have hstep_sub : ∀ μ ν : CmPoset hilbertLanguage (FreeHi V n),
      μ < ν → freeOneSetHi μ.1 ⊂ freeOneSetHi ν.1 := fun μ ν hμν ↦
    ⟨fun _ hi ↦ hμν.le hi, fun hsub ↦ (freeOneSetHi_ne_of_cover hF μ _ rfl).1 <|
      Set.Subset.antisymm (fun _ hi ↦ (cmCover_def μ.1 ▸ isCompletelyMeetIrred_iff_lt_sInf.mp
        μ.2).le hi) fun _ hi ↦ hsub ((cmCover_def μ.1 ▸ sInf_le hμν) hi)⟩
  refine ⟨fun k hk ↦ ⟨fun G L hG hGne hLsub hLne hMast ↦ ?_, fun μ hμ ↦ ?_⟩,
    depth_le_of_freeOneSetHi_ssubset hF hstep_sub,
    fun r hr ↦ Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_⟩
  · obtain ⟨hμ, hcov, _, hdepth, hone⟩ := muNextHi_props hk hF hG hGne hLsub hLne hMast
    exact ⟨hμ, hdepth, hcov, hone⟩
  · rw [Order.mem_depthLayer_iff] at hμ
    let G : UpperSet (CmPoset hilbertLanguage (FreeHi V n)) :=
      ⟨{ν | μ < ν}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
    let γ := ⨅ ν ∈ (G : Set (CmPoset hilbertLanguage (FreeHi V n))), ν.1; let L := freeOneSetHi μ.1
    have hG_sub : (G : Set (CmPoset hilbertLanguage (FreeHi V n))) ⊆ ⋃ r ∈ Finset.Icc 1 (k - 1),
        Order.depthLayer (CmPoset hilbertLanguage (FreeHi V n)) r := fun ν hν ↦
      Set.mem_iUnion₂.mpr ⟨Order.posetPointDepth ν, Finset.mem_Icc.mpr
        ⟨Order.one_le_posetPointDepth ν,
          by have := Order.posetPointDepth_strict_anti (show μ < ν from hν); omega⟩,
        Order.mem_depthLayer_iff.mpr rfl⟩
    have hG_ne : ((G : Set (CmPoset hilbertLanguage (FreeHi V n))) ∩
        Order.depthLayer (CmPoset hilbertLanguage (FreeHi V n)) (k - 1)).Nonempty :=
      let ⟨ν, hμν, hνd⟩ := exists_gt_posetPointDepth_pred hk hμ
      ⟨ν, hμν, Order.mem_depthLayer_iff.mpr hνd⟩
    have hγ_cov : γ = cmCover μ.1 := by
      rw [cmCover_eq_sInf_cmPoset μ]
      exact le_antisymm (le_iInf fun ⟨ν, hν⟩ ↦ iInf₂_le ν hν)
        (le_iInf fun ν ↦ le_iInf fun hν ↦ iInf_le (fun ρ : {ρ : CmPoset hilbertLanguage
          (FreeHi V n) // μ < ρ} ↦ ρ.1.1) ⟨ν, hν⟩)
    have hLsub : L ⊆ freeOneSetHi γ := fun _ hi ↦
      (hγ_cov ▸ (cmCover_def μ.1 ▸ isCompletelyMeetIrred_iff_lt_sInf.mp μ.2).le) hi
    have ⟨hLne, e, he⟩ := freeOneSetHi_ne_of_cover hF μ γ hγ_cov
    let _ := quotHilbertAlgebra hF γ; let _ := hilbertStructure (Masting γ.Quotient)
    have hMast : Bundled.of (c := hilbertLanguage.Structure) (Masting γ.Quotient) ∈ V :=
      (isEquationalVariety_iff_closed.mp hV).2.1 (mem_classS_of_embedding (hV.quotient_mem hFV μ.1)
        (e.symm.toEmbedding : Masting γ.Quotient ↪[hilbertLanguage] μ.1.Quotient))
    have hhom_eq : e.toHom.comp μ.1.quotMk = liftFLGHi hF γ L hMast :=
      FreeAlgebra.hom_ext fun ⟨i⟩ ↦ by
        rw [Hom.comp_apply, Equiv.coe_toHom, liftFLGHi_iot, he, fLGHi]
        let _ := Classical.propDecidable
        simp only [← mem_freeOneSetHi_iff (c := μ.1), ← mem_freeOneSetHi_iff (c := γ)]
        change (if i ∈ L then _ else _) = _; split_ifs <;> rfl
    exact ⟨hG_sub, hG_ne, hLsub, hLne, fun ν hμν ↦ Set.not_subset.mp (hstep_sub μ ν hμν).2,
      ⟨hMast, by rw [muNextHi, ← hhom_eq]; exact ((Congruence.ker_comp_of_injective
        e.toHom μ.1.quotMk e.injective).trans μ.1.ker_quotMk).symm⟩⟩
  · rw [Order.mem_depthLayer_iff] at hμ
    have := Order.posetPointDepth_le_posetDepth μ
    have := depth_le_of_freeOneSetHi_ssubset hF hstep_sub; omega

/-- **Lemma `lem:layers`**: specialization of `lem_layers_gen_hi` to `V = varHi`, where
`Masting γ.Quotient ∈ varHi` holds unconditionally and `posetDepth = n`. -/
theorem lem_layers_hi (n : ℕ) [Fintype (CmPoset hilbertLanguage (FreeHi varHi.{w} n))] :
    let C := CmPoset hilbertLanguage (FreeHi varHi.{w} n)
    let hF := freeAlgebra_mem_varHi isEquationalVariety_varHi Set.Subset.rfl n
    (∀ k : ℕ, 2 ≤ k →
      (∀ (G : UpperSet C) (L : Set (Fin n)),
        (G : Set C) ⊆ ⋃ r ∈ Finset.Icc 1 (k - 1), Order.depthLayer C r →
        ((G : Set C) ∩ Order.depthLayer C (k - 1)).Nonempty →
        let γ := ⨅ μ ∈ (G : Set C), μ.1; L ⊆ freeOneSetHi γ → L ≠ freeOneSetHi γ →
        ∃ (hμ : IsCompletelyMeetIrred (muNextHi hF G L (mastingQuot_mem_varHi hF γ))),
          Order.posetPointDepth (⟨muNextHi hF G L (mastingQuot_mem_varHi hF γ), hμ⟩ : C) = k ∧
          cmCover (muNextHi hF G L (mastingQuot_mem_varHi hF γ)) = γ ∧
          freeOneSetHi (muNextHi hF G L (mastingQuot_mem_varHi hF γ)) = L) ∧
      (∀ μ ∈ Order.depthLayer C k,
        let G : UpperSet C := ⟨{ν | μ < ν}, fun _ _ hle hlt ↦ lt_of_lt_of_le hlt hle⟩
        let γ := ⨅ ν ∈ (G : Set C), ν.1
        μ.1 = muNextHi hF G (freeOneSetHi μ.1) (mastingQuot_mem_varHi hF γ))) ∧
    Order.posetDepth C = n ∧ (∀ r : ℕ, n < r → Order.depthLayer C r = ∅) := by
  dsimp only; have hF := freeAlgebra_mem_varHi isEquationalVariety_varHi Set.Subset.rfl n
  obtain ⟨hgen, hle, hvanish⟩ := lem_layers_gen_hi isEquationalVariety_varHi Set.Subset.rfl n
  have hnt : ∃ A ∈ varHi.{w}, Nontrivial A := ⟨Bundled.of TwoHi.{w}, twoHiBundled_mem_varHi,
    TwoHi.instNontrivial⟩
  have hchain : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ μ ∈ Order.depthLayer (CmPoset hilbertLanguage (FreeHi varHi.{w} n)) k,
        freeOneSetHi μ.1 = {i : Fin n | k ≤ i.1} := fun k hk1 hkn ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; let J : Set (Fin n) := {i : Fin n | 1 ≤ i.1}
        have hJ : J ≠ Set.univ := fun heq ↦
          absurd (show (⟨0, hkn⟩ : Fin n) ∈ J from heq ▸ Set.mem_univ _) (by simp [J])
        exact ⟨⟨muLayer1Hi varHi.{w} isEquationalVariety_varHi Set.Subset.rfl hnt n J,
          muLayer1Hi_isCompletelyMeetIrred isEquationalVariety_varHi Set.Subset.rfl hnt hJ⟩,
          muLayer1Hi_mem_depthLayer_one isEquationalVariety_varHi Set.Subset.rfl hnt hJ,
          Set.ext fun i ↦ muLayer1Hi_one_iot_iff _ Set.Subset.rfl hnt J i⟩
      · obtain ⟨ck, hck_layer, hck_one⟩ := ih (by omega) (by omega)
        let G : UpperSet (CmPoset hilbertLanguage (FreeHi varHi.{w} n)) := UpperSet.Ici ck
        have hG : (G : Set (CmPoset hilbertLanguage (FreeHi varHi.{w} n))) ⊆ ⋃ r ∈ Finset.Icc 1 k,
            Order.depthLayer (CmPoset hilbertLanguage (FreeHi varHi.{w} n)) r := fun ν hν ↦
          Set.mem_iUnion₂.mpr ⟨Order.posetPointDepth ν, Finset.mem_Icc.mpr
            ⟨Order.one_le_posetPointDepth ν,
              (Order.mem_depthLayer_iff.mp hck_layer) ▸ Order.posetPointDepth_antitone hν⟩,
            Order.mem_depthLayer_iff.mpr rfl⟩
        let γ := ⨅ ν ∈ (G : Set (CmPoset hilbertLanguage (FreeHi varHi.{w} n))), ν.1
        have hγ_eq : γ = ck.1 := le_antisymm
          (iInf₂_le ck (UpperSet.mem_Ici_iff.mpr (le_rfl : ck ≤ ck))) (le_iInf fun _ ↦ le_iInf id)
        let L : Set (Fin n) := {i : Fin n | k + 1 ≤ i.1}
        have hLsub : L ⊆ freeOneSetHi γ := fun i hi ↦ hγ_eq ▸ hck_one ▸ Nat.le_of_succ_le hi
        have hLne : L ≠ freeOneSetHi γ := fun heq ↦ Nat.not_succ_le_self k <| by
          have : (⟨k, hkn⟩ : Fin n) ∈ L := heq ▸ (by rw [hγ_eq, hck_one]; exact Nat.le_refl k)
          exact this
        obtain ⟨hμ, hdepth, _, hone⟩ := (hgen (k + 1) (by omega)).1 G L hG
          ⟨ck, (UpperSet.mem_Ici_iff.mpr (le_rfl : ck ≤ ck)), hck_layer⟩ hLsub hLne
          (mastingQuot_mem_varHi hF γ)
        exact ⟨⟨muNextHi hF G L (mastingQuot_mem_varHi hF γ), hμ⟩,
          Order.mem_depthLayer_iff.mpr hdepth, hone⟩
  have hdepth_eq : Order.posetDepth (CmPoset hilbertLanguage (FreeHi varHi.{w} n)) = n := by
    refine le_antisymm hle ?_; rcases Nat.eq_zero_or_pos n with rfl | hn; · exact Nat.zero_le _
    obtain ⟨cn, hcn, _⟩ := hchain n hn le_rfl
    exact (Order.mem_depthLayer_iff.mp hcn).symm.trans_le (Order.posetPointDepth_le_posetDepth cn)
  refine ⟨fun k hk ↦ ⟨fun G L hG hGne hLsub hLne ↦ (hgen k hk).1 G L hG hGne hLsub hLne
    (mastingQuot_mem_varHi hF _), fun μ hμ ↦ ?_⟩, hdepth_eq,
    fun r hr ↦ hvanish r (by rw [min_eq_right hle, hdepth_eq]; exact hr)⟩
  obtain ⟨_, _, _, _, _, _, hker⟩ := (hgen k hk).2 μ hμ; exact hker

end LayersHi

end Papers.arxiv_2607_18852
