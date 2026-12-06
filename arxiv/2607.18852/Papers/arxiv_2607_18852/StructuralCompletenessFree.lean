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
public import Papers.arxiv_2607_18852.StructuralCompletenessCriteria

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Structural Completeness via Free Algebras and Generators (`arXiv:2607.18852v1`, Section 8.3)

Formalizes the free-algebra structural completeness lemmas and generating-set criterion of
Section 8.3 of Kowalski and Słomczyńska, *A generic construction of free algebras in varieties of
Hilbert algebras and Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and
`PaperLib` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `lem_1_holds_on_free`: every Cintula–Metcalfe quasi-identity `W'_n` holds in `FreeHo V m`.
- `uniqueFreeNegTerm`, `lem_unique_term`: uniqueness of the irreducible term
  `ℓ = {x_0, ..., x_{n-1}} → 0` with `ℓ(1̄) = 0` in `FreeHo V n`, and projectivity of quotients
  omitting `ℓ` from `1 / ψ`.
- `thm_generators`: sufficient generating-set criterion for hereditary structural completeness in
  subvarieties of `varHo`.

## Source correspondence

Section 8.3 (`lem:1-holds-on-free`, `lem:unique-term`, `thm:generators`) in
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

private def structureCongrOrderIso {L : Language.{u, v}} {A : Type w}
    {s₁ s₂ : L.Structure A} (h : s₁ = s₂) : @Congruence L A s₁ ≃o @Congruence L A s₂ := by
  subst h; exact OrderIso.refl _

private def structureCongrCmPosetOrderIso {L : Language.{u, v}} {A : Type w}
    {s₁ s₂ : L.Structure A} (h : s₁ = s₂) : @CmPoset L A s₁ ≃o @CmPoset L A s₂ := by
  subst h; exact OrderIso.refl _

private lemma mem_structureCongrCmPosetOrderIso_cmMapSSet {L : Language.{0, 0}}
    (one : L.Term Empty) {A : Type w} {s₁ s₂ : L.Structure A} (h : s₁ = s₂) (a : A)
    (μ : @CmPoset L A s₁) : structureCongrCmPosetOrderIso h μ ∈ @cmMapSSet L one A s₂ a ↔
      μ ∈ @cmMapSSet L one A s₁ a := by subst h; rfl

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

private lemma oneVal_of_str {A : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    {s : hilbertZeroLanguage.Structure A} (heq : @hilbertZeroStructure A instA instB = s) :
    @oneVal hilbertZeroLanguage hilbertZeroOneTerm A s = ⊤ := by subst heq; exact oneVal_ho A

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

private lemma hilbertZero_substructure_bot_top {A : Type w} [instA : HilbertAlgebra A]
    [instB : Bot A] {s : hilbertZeroLanguage.Structure A}
    (heq : @hilbertZeroStructure A instA instB = s) (hZ : @IsHilbertZeroStructure A s) :
    ∃ S : @Substructure hilbertZeroLanguage A s, (S : Set A) = {y : A | y = ⊥ ∨ y = ⊤} := by
  subst heq; let _ := hilbertZeroStructure A
  refine ⟨⟨{y : A | y = ⊥ ∨ y = ⊤}, fun {m} fn xs hxs ↦ ?_⟩, rfl⟩
  cases fn with
  | one => exact Or.inr rfl
  | zero => exact Or.inl rfl
  | imp =>
    change xs 0 ⇨ xs 1 = ⊥ ∨ xs 0 ⇨ xs 1 = ⊤
    rcases hxs 0 with h0 | h0 <;> rcases hxs 1 with h1 | h1
    · rw [h0, h1]; exact Or.inr (hZ.zero_imp ⊥)
    · rw [h1]; exact Or.inr (HilbertAlgebra.himp_top _)
    · rw [h0, h1]; exact Or.inl (HilbertAlgebra.top_himp ⊥)
    · rw [h0, h1]; exact Or.inr (HilbertAlgebra.himp_self ⊤)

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

private lemma op_himp_eq_self {D : Type w} [HilbertAlgebra D]
    (hSI : @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D))
    {op : D} (hop : @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op) :
    ∀ {b : D}, b ≠ ⊤ → b ≠ op → op ⇨ b = b := by
  let _ := hilbertStructure D
  let B : Bundled.{w} hilbertLanguage.Structure := ⟨D, hilbertStructure D⟩
  have hBHi : B ∈ varHi.{w} :=
    (@mem_varHi_iff B).mpr (instIsHilbertStructureOfHilbertStructure D)
  obtain ⟨op', μ, _, hop', hμ, hμiff, _⟩ :=
    exists_masting_equiv_of_si_hilbert isEquationalVariety_varHi Set.Subset.rfl hBHi hSI
  obtain rfl : op = op' := IsOpremum.unique (isCongruenceOrderable_varHi B hBHi) hop hop'
  let μD : hilbertLanguage.Congruence D := μ
  have hμiff' (x : D) : μD ⊤ x ↔ x = ⊤ ∨ x = op := by
    have hx := hμiff x
    change μD (oneVal hilbertOneTerm D) x ↔ x = oneVal hilbertOneTerm D ∨ x = op at hx
    rwa [oneVal_hi D] at hx
  intro b hb1 hbop
  have hμb : ¬ μD ⊤ b := by
    rw [hμiff']; rintro (rfl | rfl) <;> contradiction
  have h := μD.fun_equiv (f := HilbertOp.imp) (x := ![op, b]) (y := ![⊤, b]) fun i ↦ by
    fin_cases i <;> [exact μD.symm ((hμiff' op).mpr (Or.inr rfl)); exact μD.refl b]
  change μD (op ⇨ b) (⊤ ⇨ b) at h
  rw [HilbertAlgebra.top_himp] at h
  exact (((isCongruenceOrderable_varHi B hBHi).monolith_card hμ).2 b (oneVal_hi D ▸ hμb) _
    (μD.symm h)).symm

private lemma eq_bot_or_top_of_bot_eq_op {D : Type w} (instD : HilbertAlgebra D) (instBot : Bot D)
    {s : hilbertZeroLanguage.Structure D} (heq : @hilbertZeroStructure D instD instBot = s)
    (hZ : @IsHilbertZeroStructure D s) {op : D}
    (hop : @IsOpremum hilbertZeroLanguage hilbertZeroOneTerm D s op)
    (h0 : (⊥ : D) = op) (x : D) : x = ⊥ ∨ x = ⊤ := by
  by_cases hx : x = ⊤; · exact Or.inr hx
  left; subst heq; let _ := hilbertZeroStructure D; let _ := hilbertStructure D
  have hle := ((hilbertZeroFilterOrderIsoCongruence D).symm.trans
    (hilbertFilterOrderIsoCongruence D)).le_iff_le.mpr
    (congLe_iff.mp (((isOpremum_iff _ _ _).mp hop).2 x (by rwa [oneVal_ho D])))
  rw [local_hoCon_principal x, local_hoCon_principal op] at hle
  exact HilbertAlgebra.eq_of_himp_eq_top
    (h0 ▸ (congLe_hilbertAlgebra_iff x op).mp (congLe_iff.mpr hle)) (hZ.zero_imp x)

private lemma bot_ne_op_of_two_lt_card {D : Type w} (instD : HilbertAlgebra D) (instBot : Bot D)
    {s : hilbertZeroLanguage.Structure D} (heq : @hilbertZeroStructure D instD instBot = s)
    (hZ : @IsHilbertZeroStructure D s) (hcard : (2 : Cardinal.{w}) < Cardinal.mk D) {op : D}
    (hop : @IsOpremum hilbertZeroLanguage hilbertZeroOneTerm D s op) : (⊥ : D) ≠ op := fun h0 ↦ by
  classical
  have hle := Cardinal.mk_le_of_surjective (f := fun b : ULift.{w} Bool ↦
    if b.down then (⊤ : D) else ⊥) fun x ↦
    (eq_bot_or_top_of_bot_eq_op instD instBot heq hZ hop h0 x).elim
      (fun h ↦ ⟨ULift.up false, by simp [h]⟩) (fun h ↦ ⟨ULift.up true, by simp [h]⟩)
  rw [Cardinal.mk_fintype (ULift.{w} Bool), Fintype.card_ulift, Fintype.card_bool] at hle
  exact not_lt_of_ge hle hcard

private lemma varHo_si_ne_op_closed_aux {D : Type w} (instD : HilbertAlgebra D) (instBot : Bot D)
    {s : hilbertZeroLanguage.Structure D} (heq : @hilbertZeroStructure D instD instBot = s)
    (hZ : @IsHilbertZeroStructure D s) (hSI : @IsSubdirectlyIrreducible hilbertZeroLanguage D s)
    (hcard : (2 : Cardinal.{w}) < Cardinal.mk D) {op : D}
    (hop : @IsOpremum hilbertZeroLanguage hilbertZeroOneTerm D s op)
    {m : ℕ} (f : hilbertZeroLanguage.Functions m) (xs : Fin m → D) (hxs : ∀ i, xs i ≠ op) :
    @Structure.funMap hilbertZeroLanguage D s m f xs ≠ op := by
  have hbot := bot_ne_op_of_two_lt_card instD instBot heq hZ hcard hop
  obtain ⟨hSI_hi, hop_hi⟩ := ho_si_op_to_hi instD instBot heq hSI hop
  subst heq; let _ := hilbertZeroStructure D; let _ := hilbertStructure D
  have hop_ne : op ≠ ⊤ := oneVal_ho D ▸ ((isOpremum_iff _ _ _).mp hop).1
  cases f with
  | one => exact hop_ne.symm
  | zero => exact hbot
  | imp => exact hilbert_ne_op_closed' hSI_hi hop_hi (xs 0) (xs 1) (hxs 0) (hxs 1)

private lemma foldr_himp_eq_self_of_forall_eq_top {A : Type*} [HilbertAlgebra A]
    {L : List A} (hL : ∀ x ∈ L, x = ⊤) (s : A) : L.foldr (· ⇨ ·) s = s := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [List.foldr_cons, hL a List.mem_cons_self, HilbertAlgebra.top_himp,
      ih fun b hb ↦ hL b (List.mem_cons_of_mem a hb)]

private lemma foldr_himp_ne_op {D : Type w} [HilbertAlgebra D] {op b : D}
    (hSI : @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D))
    (hop : @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op)
    (hb : b ≠ op) (xs : List D) : xs.foldr (· ⇨ ·) b ≠ op := by
  let _ := hilbertStructure D
  have hop_ne : op ≠ ⊤ := oneVal_hi D ▸ ((isOpremum_iff _ _ _).mp hop).1
  induction xs with
  | nil => exact hb
  | cons x tl ih =>
    rw [List.foldr_cons]; by_cases hxop : x = op
    · subst hxop; by_cases ht1 : tl.foldr (· ⇨ ·) b = ⊤
      · rw [ht1, HilbertAlgebra.himp_top]; exact hop_ne.symm
      · rw [op_himp_eq_self hSI hop ht1 ih]; exact ih
    · exact hilbert_ne_op_closed' hSI hop x (tl.foldr (· ⇨ ·) b) hxop ih

private lemma exists_principal_of_supIrred_hilbert {A : Type w} [HilbertAlgebra A] [Finite A]
    {J : @Congruence hilbertLanguage A (hilbertStructure A)} (hJ : SupIrred J) :
    ∃ a ∈ irrElements A,
      J = @Congruence.principal hilbertLanguage A (hilbertStructure A) (⊤ : A) a := by
  let _ := hilbertStructure A; let _ := Fintype.ofFinite A
  let _ : DistribLattice (hilbertLanguage.Congruence A) :=
    { (inferInstance : Lattice (hilbertLanguage.Congruence A)) with
      le_sup_inf := (isCongruenceDistributive_iff.mp (isCongruenceDistributiveClass_varHi
        ⟨A, hilbertStructure A⟩
        (mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure A)))).le_sup_inf }
  let _ := Classical.decPred (fun x : A ↦ J (oneVal hilbertOneTerm A) x)
  let _ := Classical.decEq (hilbertLanguage.Congruence A)
  let S : Finset A := Finset.univ.filter (fun x : A ↦ J (oneVal hilbertOneTerm A) x)
  have hJ_eq : J = S.sup (fun x ↦ Congruence.principal (L := hilbertLanguage) (⊤ : A) x) := by
    refine le_antisymm ?_ (Finset.sup_le fun x hx ↦ Congruence.principal_le_iff.mpr
      (by have h := (Finset.mem_filter.mp hx).2; rwa [oneVal_hi A] at h))
    rw [isOneRegularOn_iff_eq_biSup_principal.mp (isOneRegularOn_hilbertAlgebra A) J]
    exact iSup₂_le fun x hx ↦ by
      simpa only [oneVal_hi A] using Finset.le_sup
        (f := fun y ↦ Congruence.principal (L := hilbertLanguage) (⊤ : A) y)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  obtain ⟨a, haS, hJK⟩ := (hJ.supPrime.le_finset_sup (s := S)
    (f := fun x ↦ Congruence.principal (L := hilbertLanguage) (⊤ : A) x)).mp hJ_eq.le
  have heq : J = Congruence.principal (L := hilbertLanguage) (⊤ : A) a := le_antisymm hJK
    (Congruence.principal_le_iff.mpr
      (by have h := (Finset.mem_filter.mp haS).2; rwa [oneVal_hi A] at h))
  exact ⟨a, by rw [mem_irrElements_iff]; dsimp only; rwa [oneVal_hi A, ← heq], heq⟩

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

private lemma local_cmPoset_zero_cmMapS_iff {A : Type w} [HilbertAlgebra A] [Bot A] (a : A)
    (μ : @CmPoset hilbertZeroLanguage A (hilbertZeroStructure A)) :
    μ ∈ @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm A (hilbertZeroStructure A) a ↔
      localCmPosetZeroOrderIso A μ ∈ cmMapS A a := by
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  let e := (hilbertZeroFilterOrderIsoCongruence A).symm.trans (hilbertFilterOrderIsoCongruence A)
  have he_cov : e (cmCover μ.1) = cmCover (e μ.1) := by
    rw [cmCover_def, cmCover_def, map_sInf]; congr 1; ext c; simp only [Set.mem_image,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨d, hd, hdc⟩ ↦ hdc ▸ e.lt_iff_lt.mpr hd,
      fun hc ↦ ⟨e.symm c, e.lt_iff_lt.mp (by simpa), e.apply_symm_apply c⟩⟩
  rw [mem_cmMapSSet_iff, mem_cmMapS_iff, mem_cmMapSSet_iff]
  change μ.1 ⊔ Congruence.principal (oneVal hilbertZeroOneTerm A) a = cmCover μ.1 ↔
    e μ.1 ⊔ Congruence.principal (oneVal hilbertOneTerm A) a = cmCover (e μ.1)
  rw [← e.apply_eq_iff_eq, map_sup, local_hoCon_principal a, he_cov]

end Helpers

/-! ### 1. Cintula–Metcalfe Quasi-Identities and Unique Irreducible Term `ℓ` -/

section UniqueTerm

/-- **Lemma `lem:1-holds-on-free`**: every Cintula–Metcalfe quasi-identity `W'_n` holds in the
finitely generated free algebra `FreeHo V m` of any subvariety `V ⊆ varHo`. -/
theorem lem_1_holds_on_free {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHo.{w}) (n m : ℕ) :
    (quasiIdWn n).Holds (FreeHo V m) :=
  quasiIdWn_holds_freeHo hV hVsub (ULift.{w} (Fin m)) n

/-- Canonical irreducible term `ℓ(x_0, ..., x_{n-1}) = {x_0, ..., x_{n-1}} → 0` in `FreeHo V n`. -/
noncomputable def uniqueFreeNegTerm (V : Set (Bundled.{w} hilbertZeroLanguage.Structure))
    (n : ℕ) : FreeHo V n :=
  (List.finRange n).foldr
    (fun i acc ↦ Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
      ![FreeAlgebra.iot V _ (ULift.up i), acc])
    (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default)

theorem uniqueFreeNegTerm_def (V : Set (Bundled.{w} hilbertZeroLanguage.Structure)) (n : ℕ) :
    uniqueFreeNegTerm V n =
      (List.finRange n).foldr
        (fun i acc ↦ Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp
          ![FreeAlgebra.iot V _ (ULift.up i), acc])
        (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default) := by rfl

private lemma map_uniqueFreeNegTerm {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    {A : Type w} [instA : HilbertAlgebra A] [instB : Bot A] {s : hilbertZeroLanguage.Structure A}
    (heq : @hilbertZeroStructure A instA instB = s) (n : ℕ)
    (f : @Hom hilbertZeroLanguage (FreeHo V n) A _ s) :
    f (uniqueFreeNegTerm V n) =
      ((List.finRange n).map fun i ↦ f (FreeAlgebra.iot V _ (ULift.up i))).foldr (· ⇨ ·) ⊥ := by
  subst heq; let _ := hilbertZeroStructure A
  have hf_zero : f (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero default) = ⊥ :=
    f.map_fun HilbertZeroOp.zero default
  have hf_imp (x y : FreeHo V n) :
      f (Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp ![x, y]) = f x ⇨ f y := by
    have hm := f.map_fun (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) ![x, y]
    rwa [show (⇑f ∘ ![x, y]) = ![f x, f y] from funext fun j ↦ by fin_cases j <;> rfl] at hm
  rw [uniqueFreeNegTerm_def]; induction List.finRange n with
  | nil => exact hf_zero
  | cons i tl ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, hf_imp, ih]

private lemma const_one_endo_bot_or_top {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV : IsEquationalVariety V) (n : ℕ) {instF : HilbertAlgebra (FreeHo V n)}
    {instBotF : Bot (FreeHo V n)}
    (heqF : @hilbertZeroStructure (FreeHo V n) instF instBotF =
      FreeAlgebra.instStructureFreeAlgebra V _)
    (hZ : IsHilbertZeroStructure (FreeHo V n)) (x : FreeHo V n) :
    constOneEndo hilbertZeroOneTerm hV n x = ⊥ ∨
      constOneEndo hilbertZeroOneTerm hV n x = ⊤ := by
  obtain ⟨S₀₁, hS₀₁⟩ := hilbertZero_substructure_bot_top heqF hZ
  let c := constOneEndo hilbertZeroOneTerm hV n
  have hle : Substructure.closure hilbertZeroLanguage (Set.range (FreeAlgebra.iot V _)) ≤
      S₀₁.comap c := Substructure.closure_le.mpr fun _ ⟨u, hu⟩ ↦ by
    rw [← hu]; change c (FreeAlgebra.iot V _ u) ∈ (S₀₁ : Set _)
    rw [hS₀₁, constOneEndo_iot, oneVal_of_str heqF]; exact Or.inr rfl
  have hx : c x ∈ (S₀₁ : Set _) :=
    hle (FreeAlgebra.closure_range_iot V _ ▸ Substructure.mem_top x)
  rwa [hS₀₁] at hx

private def localHoToHiCongr {A : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    {s : hilbertZeroLanguage.Structure A} (heq : @hilbertZeroStructure A instA instB = s) :
    let _ := hilbertStructure A
    @Congruence hilbertZeroLanguage A s ≃o @Congruence hilbertLanguage A (hilbertStructure A) :=
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  (structureCongrOrderIso heq.symm).trans
    ((hilbertZeroFilterOrderIsoCongruence A).symm.trans (hilbertFilterOrderIsoCongruence A))

private lemma principal_le_localHoToHiCongr {A : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    {s : hilbertZeroLanguage.Structure A} (heq : @hilbertZeroStructure A instA instB = s)
    (ψ : @Congruence hilbertZeroLanguage A s) (u : A)
    (hJu : let _ := hilbertStructure A
      Congruence.principal (L := hilbertLanguage) (⊤ : A) u ≤ localHoToHiCongr heq ψ) :
    ψ (@oneVal hilbertZeroLanguage hilbertZeroOneTerm A s) u := by
  subst heq; let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  refine Congruence.principal_le_iff.mp ((localHoToHiCongr rfl).le_iff_le.mp ?_)
  change ((hilbertZeroFilterOrderIsoCongruence A).symm.trans (hilbertFilterOrderIsoCongruence A))
    (Congruence.principal (oneVal hilbertZeroOneTerm A) u) ≤ localHoToHiCongr rfl ψ
  rwa [local_hoCon_principal u, oneVal_hi A]

private lemma rel_of_localHoToHiCongr_le {A : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    {s : hilbertZeroLanguage.Structure A} (heq : @hilbertZeroStructure A instA instB = s)
    (ψ : @Congruence hilbertZeroLanguage A s) (Fc : HilbertFilter A)
    (hle : let _ := hilbertStructure A
      localHoToHiCongr heq ψ ≤ hilbertFilterOrderIsoCongruence A Fc)
    (a : A) (ha : ψ (@oneVal hilbertZeroLanguage hilbertZeroOneTerm A s) a) :
    (⊤ : A) ⇨ a ∈ Fc := by
  subst heq; let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  have hF : (hilbertZeroFilterOrderIsoCongruence A).symm ψ ≤ Fc :=
    (hilbertFilterOrderIsoCongruence A).le_iff_le.mp hle
  rw [← (hilbertZeroFilterOrderIsoCongruence A).apply_symm_apply ψ, oneVal_ho A,
    hilbertZeroFilterOrderIsoCongruence_rel] at ha
  exact hF ha.1

private lemma twoHo_equiv_op_eq_zero {D : Type w} [hilbertZeroLanguage.Structure D]
    (e : D ≃[hilbertZeroLanguage] TwoHo.{w}) {op : D} (hop : IsOpremum hilbertZeroOneTerm D op) :
    e (oneVal hilbertZeroOneTerm D) = TwoHi.one ∧ e op = TwoHi.zero := by
  have h1 : e (oneVal hilbertZeroOneTerm D) = TwoHi.one :=
    (HomClass.map_oneVal e hilbertZeroOneTerm).trans ((oneVal_ho TwoHo.{w}).trans TwoHi.top_eq_one)
  exact ⟨h1, (TwoHi.eq_zero_or_one _).resolve_right fun h ↦
    ((isOpremum_iff _ _ _).mp hop).1 (e.injective (h.trans h1.symm))⟩

/-- **Lemma `lem:unique-term`**: in `FreeHo V n` for a nontrivial subvariety `V ⊆ varHo`,
`ℓ := uniqueFreeNegTerm V n` is the unique element of `irrElements (FreeHo V n)` satisfying
`ℓ(1̄) = 0`, and `FreeHo V n / ψ` is projective in `V` whenever `ℓ ∉ 1 / ψ`. -/
theorem lem_unique_term {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHo.{w}) (hnt : ∃ A ∈ V, Nontrivial A)
    (n : ℕ) :
    let F := FreeHo V n
    have _ : IsHilbertZeroStructure F := mem_varHo_iff.mp (hVsub (freeAlgebra_mem_of_variety hV n))
    let _ := hilbertZeroAlgebraOfStructure F
    let _ := hilbertZeroBotOfStructure F
    let ℓ := uniqueFreeNegTerm V n
    constOneEndo hilbertZeroOneTerm hV n ℓ = ⊥ ∧
    ℓ ∈ irrElements F ∧
    (∀ a ∈ irrElements F, constOneEndo hilbertZeroOneTerm hV n a = ⊥ → a = ℓ) ∧
    (∀ ψ : hilbertZeroLanguage.Congruence F,
      ¬ ψ (oneVal hilbertZeroOneTerm F) ℓ → IsProjectiveIn ψ.Quotient V) := by
  dsimp only; let F := FreeHo V n
  let FB : Bundled.{w} hilbertZeroLanguage.Structure :=
    ⟨F, FreeAlgebra.instStructureFreeAlgebra V _⟩
  have hFHo : FB ∈ varHo.{w} := hVsub (freeAlgebra_mem_of_variety hV n)
  have hZ : IsHilbertZeroStructure F := mem_varHo_iff.mp hFHo
  let instF := hilbertZeroAlgebraOfStructure F; let instBotF := hilbertZeroBotOfStructure F
  have heqF : @hilbertZeroStructure F instF instBotF = FreeAlgebra.instStructureFreeAlgebra V _ :=
    hilbertZeroStructure_of_isHilbertZero _
  let _ : HilbertAlgebra F := instF; let _ : Bot F := instBotF
  have _ : Finite F := finite_freeAlgebra_ho hV hVsub n
  let _ : Fintype (CmPoset hilbertZeroLanguage F) := fintypeCmPoset
  let ℓ := uniqueFreeNegTerm V n
  have hℓ_const : constOneEndo hilbertZeroOneTerm hV n ℓ = ⊥ := by
    rw [map_uniqueFreeNegTerm heqF]
    exact foldr_himp_eq_self_of_forall_eq_top (fun z hz ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; rw [constOneEndo_iot, oneVal_of_str heqF]) ⊥
  let μUniv : CmPoset hilbertZeroLanguage F :=
    ⟨muLayer1Ho V hV hVsub hnt n Set.univ, muLayer1Ho_isCompletelyMeetIrred hV hVsub hnt⟩
  have hDHoUniv := isEquationalVariety_varHo.quotient_mem hFHo μUniv.1
  have hDSIUniv := Congruence.isSubdirectlyIrreducible_quotient_iff.mpr μUniv.2
  have hd1Univ : Order.posetPointDepth μUniv = 1 :=
    Order.mem_depthLayer_iff.mp (muLayer1Ho_mem_depthLayer_one hV hVsub hnt Set.univ)
  obtain ⟨eUniv⟩ := simple_varHo_equiv_twoHo hDHoUniv
    ((posetPointDepth_eq_one_iff_isSimpleStructure μUniv).mp hd1Univ)
  let φUniv : F →[hilbertZeroLanguage] TwoHo.{w} := eUniv.toHom.comp μUniv.1.quotMk
  have hφUniv_iot (u : ULift.{w} (Fin n)) : φUniv (FreeAlgebra.iot V _ u) = TwoHi.one := by
    have hrel := (muLayer1Ho_one_iot_iff hV hVsub hnt Set.univ u.down).mpr (Set.mem_univ _)
    have hq := (μUniv.1.quotMk_eq_iff.mpr (μUniv.1.symm hrel)).trans
      (HomClass.map_oneVal μUniv.1.quotMk hilbertZeroOneTerm)
    exact (congrArg eUniv hq).trans ((HomClass.map_oneVal eUniv hilbertZeroOneTerm).trans
      ((oneVal_ho TwoHo.{w}).trans TwoHi.top_eq_one))
  have hcm_ℓ : ∀ μ : CmPoset hilbertZeroLanguage F,
      μ ∈ cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm ℓ ↔ μ = μUniv := by
    intro μ
    have hDHo := isEquationalVariety_varHo.quotient_mem hFHo μ.1
    have hDSI := Congruence.isSubdirectlyIrreducible_quotient_iff.mpr μ.2
    obtain ⟨op, hop⟩ := (lemma_1_fregean_si hilbertZeroOneTerm isFregean_varHo hDHo).mp hDSI
    rw [mem_cmMapSSet_iff_quotMk_eq_opremum hilbertZeroOneTerm isEquationalVariety_varHo
      isFregean_varHo hFHo μ hop ℓ]
    rcases Nat.eq_or_lt_of_le (Order.one_le_posetPointDepth μ) with hd1 | hd2
    · obtain ⟨J, hJeq⟩ := (lem_P1_ho hV hVsub hnt n).1.subset
        (Order.mem_depthLayer_iff.mpr hd1.symm)
      obtain ⟨e⟩ := simple_varHo_equiv_twoHo hDHo
        ((posetPointDepth_eq_one_iff_isSimpleStructure μ).mp hd1.symm)
      let φ : F →[hilbertZeroLanguage] TwoHo.{w} := e.toHom.comp μ.1.quotMk
      obtain ⟨he_top, he_op⟩ := twoHo_equiv_op_eq_zero e hop
      have hφ_iot (i : Fin n) : φ (FreeAlgebra.iot V _ (ULift.up i)) = fJHo J (ULift.up i) := by
        by_cases hi : i ∈ J
        · have hrel := hJeq ▸ (muLayer1Ho_one_iot_iff hV hVsub hnt J i).mpr hi
          rw [fJHo_apply_mem hi]; exact (congrArg e ((μ.1.quotMk_eq_iff.mpr (μ.1.symm hrel)).trans
            (HomClass.map_oneVal μ.1.quotMk hilbertZeroOneTerm))).trans he_top
        · have hnot : ¬ μ.1 (oneVal hilbertZeroOneTerm F) (FreeAlgebra.iot V _ (ULift.up i)) := by
            rw [hJeq]; exact mt (muLayer1Ho_one_iot_iff hV hVsub hnt J i).mp hi
          have hne1 : φ (FreeAlgebra.iot V _ (ULift.up i)) ≠ TwoHi.one := fun h1 ↦ hnot <|
            μ.1.quotMk_eq_iff.mp <| (HomClass.map_oneVal μ.1.quotMk hilbertZeroOneTerm).trans <|
              e.injective (he_top.trans h1.symm)
          rw [fJHo_apply_notMem hi]; exact (TwoHi.eq_zero_or_one _).resolve_right hne1
      have hφ_ℓ : φ ℓ = ((List.finRange n).map fun i ↦ fJHo J (ULift.up i)).foldr
          (· ⇨ ·) TwoHi.zero := by
        rw [map_uniqueFreeNegTerm (rfl : hilbertZeroStructure TwoHo.{w} = _)]
        exact congrArg (List.foldr (· ⇨ ·) TwoHi.zero) (List.map_congr_left fun i _ ↦ hφ_iot i)
      constructor
      · intro hℓop
        have hJ_univ : J = Set.univ := by
          by_contra hne
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ ∉ J := by
            by_contra hall; push Not at hall; exact hne (Set.eq_univ_iff_forall.mpr hall)
          let vals : List TwoHo.{w} := (List.finRange n).map fun i ↦ fJHo J (ULift.up i)
          have h1 : vals.foldr (· ⇨ ·) TwoHi.zero = TwoHi.one :=
            HilbertAlgebra.foldr_himp_eq_top_of_mem (L := vals)
              (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, fJHo_apply_notMem hi₀⟩)
          have h0 : φ ℓ = TwoHi.zero := (congrArg e hℓop).trans he_op
          exact TwoHi.zero_ne_one (h0.symm.trans (hφ_ℓ.trans h1))
        subst hJ_univ; exact Subtype.ext hJeq
      · rintro rfl
        obtain rfl := muLayer1Ho_inj hV hVsub hnt n hJeq.symm
        have htop : φ ℓ = TwoHi.zero := hφ_ℓ ▸ foldr_himp_eq_self_of_forall_eq_top (fun z hz ↦ by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; exact fJHo_apply_mem (Set.mem_univ i)) _
        exact e.injective (htop.trans he_op.symm)
    · refine ⟨fun hℓop ↦ False.elim ?_, fun h ↦ absurd (h ▸ hd1Univ) (Nat.ne_of_gt hd2)⟩
      let _ : Nontrivial μ.1.Quotient := hDSI.nontrivial
      have hcard : (2 : Cardinal.{w}) < Cardinal.mk μ.1.Quotient := by
        by_contra hno; exact Nat.ne_of_gt hd2
          ((posetPointDepth_eq_one_iff_isSimpleStructure μ).mpr
            (isSimpleStructure_of_not_two_lt_card hilbertZeroOneTerm hno hop))
      have hZD := mem_varHo_iff.mp hDHo
      obtain ⟨instD, instBotD, heqD⟩ := exists_hilbertZeroStr μ.1.instStructureQuotient hZD
      have hbot_ne := bot_ne_op_of_two_lt_card instD instBotD heqD hZD hcard hop
      obtain ⟨hSI_hi, hop_hi⟩ := ho_si_op_to_hi instD instBotD heqD hDSI hop
      let _ := instD; let _ := instBotD
      have hfold := map_uniqueFreeNegTerm heqD n μ.1.quotMk
      rw [hℓop] at hfold; exact foldr_himp_ne_op hSI_hi hop_hi hbot_ne _ hfold.symm
  let eCm := (structureCongrCmPosetOrderIso heqF.symm).trans (localCmPosetZeroOrderIso F)
  have heCm_iff (a : F) (ν : @CmPoset hilbertLanguage F (hilbertStructure F)) :
      ν ∈ cmMapS F a ↔ eCm.symm ν ∈ cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm a := by
    have h1 := mem_structureCongrCmPosetOrderIso_cmMapSSet hilbertZeroOneTerm heqF.symm a
      (eCm.symm ν)
    have h2 := local_cmPoset_zero_cmMapS_iff a ((localCmPosetZeroOrderIso F).symm ν)
    rw [show structureCongrCmPosetOrderIso heqF.symm (eCm.symm ν) =
      (localCmPosetZeroOrderIso F).symm ν from
      (structureCongrCmPosetOrderIso heqF.symm).apply_symm_apply _] at h1
    rw [(localCmPosetZeroOrderIso F).apply_symm_apply] at h2
    exact h2.symm.trans h1
  have hcm_ℓ_hi : cmMapS F ℓ = AcAlg.singleton (eCm μUniv) := by
    apply SetLike.ext; intro ν; rw [heCm_iff, hcm_ℓ, AcAlg.mem_singleton_iff, eCm.symm_apply_eq]
  have hℓ_irr : ℓ ∈ irrElements F := by
    obtain ⟨a', ha', ha'eq⟩ : AcAlg.singleton (eCm μUniv) ∈ cmMapS F '' irrElements F := by
      rw [thm_repres_singleton F]; exact ⟨eCm μUniv, rfl⟩
    rwa [cmMapS_injective F (ha'eq.trans hcm_ℓ_hi.symm)] at ha'
  have huniq : ∀ a ∈ irrElements F, constOneEndo hilbertZeroOneTerm hV n a = ⊥ → a = ℓ := by
    intro a ha ha1
    have hcomp : φUniv.comp (constOneEndo hilbertZeroOneTerm hV n) = φUniv :=
      FreeAlgebra.hom_ext fun u ↦ by rw [Hom.comp_apply, constOneEndo_iot,
        HomClass.map_oneVal, oneVal_ho TwoHo.{w}, TwoHi.top_eq_one, hφUniv_iot u]
    have hφa : φUniv a = TwoHi.zero := by
      have h1 := DFunLike.congr_fun hcomp a
      rw [Hom.comp_apply, ha1] at h1; rw [← h1]; exact map_bot_of_str heqF rfl φUniv
    have hμa : μUniv ∈ cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm a := by
      obtain ⟨op, hop⟩ := (lemma_1_fregean_si hilbertZeroOneTerm isFregean_varHo hDHoUniv).mp
        hDSIUniv
      rw [mem_cmMapSSet_iff_quotMk_eq_opremum hilbertZeroOneTerm isEquationalVariety_varHo
        isFregean_varHo hFHo μUniv hop a]
      exact eUniv.injective ((hφa : eUniv (μUniv.1.quotMk a) = TwoHi.zero).trans
        (twoHo_equiv_op_eq_zero eUniv hop).2.symm)
    obtain ⟨ν, hν⟩ : cmMapS F a ∈ {C | ∃ ν, C = AcAlg.singleton ν} := by
      rw [← thm_repres_singleton F]; exact ⟨a, ha, rfl⟩
    have hmem_sing : eCm μUniv ∈ AcAlg.singleton ν := by
      rw [← hν, heCm_iff, eCm.symm_apply_apply]; exact hμa
    exact cmMapS_injective F
      (hν.trans ((AcAlg.mem_singleton_iff.mp hmem_sing).symm ▸ hcm_ℓ_hi.symm))
  refine ⟨hℓ_const, hℓ_irr, huniq, fun ψ hψℓ ↦ ?_⟩
  let _ : Finite (Σ m, hilbertZeroLanguage.Functions m) := Finite.of_surjective
    ![⟨0, .one⟩, ⟨0, .zero⟩, ⟨2, .imp⟩]
    (by rintro ⟨_, _ | _ | _⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])
  refine lem_criteria hilbertZeroOneTerm (hilbertZeroImpTerm (.var 0) (.var 1)) hV
    (fun M hM ↦ isFregean_varHo M (hVsub hM)) (fun ⟨M, s⟩ hM ↦ by
      obtain ⟨instM, instB, rfl⟩ := exists_hilbertZeroStr s (mem_varHo_iff.mp (hVsub hM))
      let _ := hilbertZeroStructure M; rw [isPointedSubtractiveTermOn_iff]
      exact ⟨fun _ ↦ by simp [HilbertAlgebra.himp_self, oneVal_def],
        fun _ ↦ by simp [HilbertAlgebra.top_himp, oneVal_def]⟩)
    (fun D hDV hSI hcard op hop _ f xs hxs ↦ by
      obtain ⟨instD, instBotD, heqD⟩ :=
        exists_hilbertZeroStr D.str (mem_varHo_iff.mp (hVsub hDV))
      exact varHo_si_ne_op_closed_aux instD instBotD heqD (mem_varHo_iff.mp (hVsub hDV))
        hSI hcard hop f xs hxs) ψ fun a ha ↦ ?_
  let c := constOneEndo hilbertZeroOneTerm hV n
  have hc_top : c ⊤ = ⊤ := map_top_of_str heqF heqF c
  have hc_himp (x y : F) : c (x ⇨ y) = c x ⇨ c y := map_himp_of_str heqF heqF c x y
  let Fc : HilbertFilter F :=
    { carrier := {x : F | c x = ⊤}, top_mem' := hc_top
      imp_mem' := fun {x y} hx hxy ↦ by
        rw [Set.mem_ofPred_eq] at hx hxy ⊢; rwa [hc_himp, hx, HilbertAlgebra.top_himp] at hxy }
  let _ := hilbertStructure F; let θc := hilbertFilterOrderIsoCongruence F Fc
  have _ : Finite (hilbertLanguage.Congruence F) := congruence_finite_of_finite hilbertLanguage F
  obtain ⟨S, hS_eq, hS_irr⟩ := exists_supIrred_decomposition (localHoToHiCongr heqF ψ)
  have hle_θc : localHoToHiCongr heqF ψ ≤ θc := by
    rw [← hS_eq]; refine Finset.sup_le fun J hJ ↦ ?_
    obtain ⟨u, hu_irr, rfl⟩ := exists_principal_of_supIrred_hilbert (hS_irr hJ)
    have hψu := principal_le_localHoToHiCongr heqF ψ u (hS_eq ▸ Finset.le_sup (f := id) hJ)
    have hcu : c u = ⊤ := (const_one_endo_bot_or_top hV n heqF hZ u).resolve_left
      fun hc0 ↦ by rw [huniq u hu_irr hc0] at hψu; exact hψℓ hψu
    change Congruence.principal (L := hilbertLanguage) (⊤ : F) u ≤ θc
    rw [Congruence.principal_le_iff, hilbertFilterOrderIsoCongruence_rel, HilbertAlgebra.top_himp,
      HilbertAlgebra.himp_top]
    exact ⟨hcu, Fc.top_mem⟩
  have hca : (⊤ : F) ⇨ a ∈ Fc := rel_of_localHoToHiCongr_le heqF ψ Fc hle_θc a ha
  change c ((⊤ : F) ⇨ a) = ⊤ at hca; rw [hc_himp, hc_top, HilbertAlgebra.top_himp] at hca
  exact hca.trans (oneVal_of_str heqF).symm

end UniqueTerm

/-! ### 2. Generating Set Criterion `thm_generators` -/

section GeneratorsCriterion

private lemma two_free_zero_eq_bot_or_top {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (hV : IsEquationalVariety V) (hVsub : V ⊆ varHo.{w}) :
    let F := FreeHo V 0
    have _ : IsHilbertZeroStructure F := mem_varHo_iff.mp (hVsub (freeAlgebra_mem_of_variety hV 0))
    let _ := hilbertZeroAlgebraOfStructure F
    let _ := hilbertZeroBotOfStructure F
    ∀ x : F, x = ⊥ ∨ x = ⊤ := by
  intro F hZ _ _ x
  obtain ⟨S, hS⟩ := hilbertZero_substructure_bot_top
    (hilbertZeroStructure_of_isHilbertZero (FreeAlgebra.instStructureFreeAlgebra V _)) hZ
  have hS₀ : (Set.range (FreeAlgebra.iot V (ULift.{w} (Fin 0))) : Set F) = ∅ :=
    Set.range_eq_empty_iff.mpr ⟨fun u ↦ Fin.elim0 u.down⟩
  have hxS : x ∈ S := (Substructure.closure_le (L := hilbertZeroLanguage) (S := S)).mpr
    (hS₀ ▸ Set.empty_subset _) (FreeAlgebra.closure_range_iot V _ ▸ Substructure.mem_top x)
  rwa [← SetLike.mem_coe, hS] at hxS

private lemma bot_ne_top_of_varHo {A : Type w} [instA : HilbertAlgebra A] [instB : Bot A]
    {s : hilbertZeroLanguage.Structure A} (heq : @hilbertZeroStructure A instA instB = s)
    (hZ : @IsHilbertZeroStructure A s) [Nontrivial A] : (⊥ : A) ≠ ⊤ := by
  subst heq; let _ := hilbertZeroStructure A; intro hbt
  obtain ⟨x₀, y₀, hxy⟩ := ‹Nontrivial A›
  have hx (z : A) : z = ⊤ := by
    have h : (⊥ : A) ⇨ z = ⊤ := hZ.zero_imp z; rwa [hbt, HilbertAlgebra.top_himp] at h
  exact hxy ((hx x₀).trans (hx y₀).symm)

private lemma thm_generators_sc_aux {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (_hV : IsEquationalVariety V) (hVsub : V ⊆ varHo.{w})
    (hgen : ∀ (A : Bundled.{w} hilbertZeroLanguage.Structure) (hA : A ∈ V), Finite A →
      IsSubdirectlyIrreducible hilbertZeroLanguage A →
      ∀ (op : A), IsOpremum hilbertZeroOneTerm A op →
        let _ : IsHilbertZeroStructure A := mem_varHo_iff.mp (hVsub hA)
        let _ := hilbertZeroAlgebraOfStructure A
        let _ := hilbertZeroBotOfStructure A
        ∃ (m : ℕ) (b : Fin m → A),
          Substructure.closure hilbertZeroLanguage (insert op (Set.range b)) = ⊤ ∧
          ((List.finRange m).map b).foldr (· ⇨ ·) ⊥ ≠ ⊤) :
    ∀ W : Set (Bundled.{w} hilbertZeroLanguage.Structure),
      W ⊆ V → IsEquationalVariety W → IsStructurallyComplete W := by
  classical
  intro W hWsub hW
  have hWho : W ⊆ varHo.{w} := hWsub.trans hVsub
  refine isStructurallyComplete_of_forall_finite_si hW (isLocallyFiniteClass_varHo.mono hWho)
    fun A hAW hAfin hASI q hq ↦ ?_
  have hntW : ∃ M ∈ W, Nontrivial M := ⟨A, hAW, hASI.nontrivial⟩
  suffices hAproj : IsProjectiveIn A W by
    let _ := Fintype.ofFinite A; let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    have _ := hASI.nontrivial
    let g : FreeAlgebra W (ULift.{w} ℕ) →[hilbertZeroLanguage] A :=
      FreeAlgebra.liftOfMem hAW fun u ↦
        if h : u.down < Fintype.card A then e.symm ⟨u.down, h⟩ else Classical.arbitrary A
    obtain ⟨h, hh⟩ := ((isProjectiveIn_iff (↑A) W).mp hAproj).2
      (Bundled.of (FreeAlgebra W (ULift.{w} ℕ))) A (freeAlgebra_mem_of_variety' hW (ULift.{w} ℕ))
      hAW g (fun a ↦ ⟨FreeAlgebra.iot W _ (ULift.up (e a).1), by
        rw [FreeAlgebra.liftOfMem_iot]; simp [(e a).isLt]⟩) (Hom.id _ A)
    exact QuasiIdentity.Holds.of_injective h (fun x y hxy ↦ by
      simpa only [Hom.comp_apply, Hom.id_apply] using
        (DFunLike.congr_fun hh x).symm.trans ((congrArg g hxy).trans (DFunLike.congr_fun hh y))) hq
  have hAHo := hWho hAW; have hZ : IsHilbertZeroStructure A := mem_varHo_iff.mp hAHo
  obtain ⟨op, hop⟩ := (lemma_1_fregean_si hilbertZeroOneTerm isFregean_varHo hAHo).mp hASI
  obtain ⟨m, b, hb_gen, hb_ne⟩ := hgen A (hWsub hAW) hAfin hASI op hop
  let instA := hilbertZeroAlgebraOfStructure A; let instBotA := hilbertZeroBotOfStructure A
  have heqA : @hilbertZeroStructure A instA instBotA = A.str :=
    hilbertZeroStructure_of_isHilbertZero _
  let _ : HilbertAlgebra A := instA; let _ : Bot A := instBotA
  let y : A := ((List.finRange m).map b).foldr (· ⇨ ·) ⊥
  have hproj_of_surj (k : ℕ) (f : FreeHo W k →[hilbertZeroLanguage] A)
      (hfsurj : Function.Surjective f) (hfℓ : f (uniqueFreeNegTerm W k) ≠ ⊤) :
      IsProjectiveIn A W := by
    have hnot : ¬ (Congruence.ker f) (oneVal hilbertZeroOneTerm (FreeHo W k))
        (uniqueFreeNegTerm W k) := fun hrel ↦ by
      rw [Congruence.ker_rel, HomClass.map_oneVal, oneVal_of_str heqA] at hrel; exact hfℓ hrel.symm
    exact ((lem_unique_term hW hWho hntW k).2.2.2 (Congruence.ker f) hnot).of_equiv hW
      (Congruence.quotientKerEquivOfSurjective f hfsurj)
  by_cases hyop : y = op
  · rcases Nat.eq_zero_or_pos m with rfl | _
    · let _ := hASI.nontrivial; have hbot_ne_top : (⊥ : A) ≠ ⊤ := bot_ne_top_of_varHo heqA hZ
      have hA_eq := eq_bot_or_top_of_bot_eq_op instA instBotA heqA hZ hop hyop
      let f₀ : FreeHo W 0 →[hilbertZeroLanguage] A :=
        FreeAlgebra.liftOfMem hAW fun u ↦ Fin.elim0 u.down
      have _ : IsHilbertZeroStructure (FreeHo W 0) :=
        mem_varHo_iff.mp (hWho (freeAlgebra_mem_of_variety hW 0))
      let instF0 := hilbertZeroAlgebraOfStructure (FreeHo W 0)
      let instBotF0 := hilbertZeroBotOfStructure (FreeHo W 0)
      have heqF0 : @hilbertZeroStructure (FreeHo W 0) instF0 instBotF0 =
          FreeAlgebra.instStructureFreeAlgebra W _ := hilbertZeroStructure_of_isHilbertZero _
      have hbot_map : f₀ (@Bot.bot _ instBotF0) = ⊥ := map_bot_of_str heqF0 heqA f₀
      have htop_map : f₀ (@Top.top _ instF0.toTop) = ⊤ := map_top_of_str heqF0 heqA f₀
      refine (freeAlgebra_isProjectiveIn hW (ULift.{w} (Fin 0))).of_equiv hW
        (Language.Equiv.ofBijective f₀ ⟨fun u v huv ↦ by
          rcases two_free_zero_eq_bot_or_top hW hWho u with rfl | rfl <;>
            rcases two_free_zero_eq_bot_or_top hW hWho v with rfl | rfl
          exacts [rfl, absurd (hbot_map.symm.trans (huv.trans htop_map)) hbot_ne_top,
            absurd (htop_map.symm.trans (huv.trans hbot_map)) hbot_ne_top.symm, rfl],
          fun x ↦ by rcases hA_eq x with rfl | rfl; exacts [⟨_, hbot_map⟩, ⟨_, htop_map⟩]⟩)
    · let S := Substructure.closure hilbertZeroLanguage (Set.range b)
      have hy_mem : y ∈ S := foldr_himp_bot_mem_substructure heqA S ((List.finRange m).map b)
        fun z hz ↦ let ⟨i, _, hi⟩ := List.mem_map.mp hz; hi ▸ Substructure.subset_closure ⟨i, rfl⟩
      have hS_top : S = ⊤ := eq_top_iff.mpr <| hb_gen.symm.trans_le <|
        Substructure.closure_le.mpr (Set.insert_subset_iff.mpr ⟨hyop ▸ hy_mem,
          Substructure.subset_closure⟩)
      let f : FreeHo W m →[hilbertZeroLanguage] A := FreeAlgebra.liftOfMem hAW fun u ↦ b u.down
      have hle : S ≤ f.range := Substructure.closure_le.mpr fun _ ⟨i, hi⟩ ↦
        ⟨FreeAlgebra.iot W _ (ULift.up i), by rw [FreeAlgebra.liftOfMem_iot, hi]⟩
      exact hproj_of_surj m f (fun a ↦ hle (hS_top ▸ Substructure.mem_top a)) (by
        rw [map_uniqueFreeNegTerm heqA]; dsimp only [f]; simp only [FreeAlgebra.liftOfMem_iot]
        exact hb_ne)
  · let b' : Fin (m + 1) → A := Fin.cons op b
    let f : FreeHo W (m + 1) →[hilbertZeroLanguage] A :=
      FreeAlgebra.liftOfMem hAW fun u ↦ b' u.down
    have hf_surj : Function.Surjective f := fun a ↦
      (Substructure.closure_le.mpr (Set.insert_subset_iff.mpr
        ⟨⟨FreeAlgebra.iot W _ (ULift.up 0), FreeAlgebra.liftOfMem_iot _ _ _⟩,
          fun _ ⟨i, hi⟩ ↦ ⟨FreeAlgebra.iot W _ (ULift.up i.succ),
            by rw [FreeAlgebra.liftOfMem_iot, ← hi]; rfl⟩⟩) :
        Substructure.closure hilbertZeroLanguage (insert op (Set.range b)) ≤ f.range)
        (hb_gen ▸ Substructure.mem_top a)
    have hf_ℓ : f (uniqueFreeNegTerm W (m + 1)) = y := by
      rw [map_uniqueFreeNegTerm heqA, List.finRange_succ, List.map_cons, List.foldr_cons,
        List.map_map]
      dsimp only [f]; simp only [FreeAlgebra.liftOfMem_iot, b', Fin.cons_zero]
      obtain ⟨hSI_hi, hop_hi⟩ := ho_si_op_to_hi instA instBotA heqA hASI hop
      exact op_himp_eq_self hSI_hi hop_hi hb_ne hyop
    exact hproj_of_surj (m + 1) f hf_surj (hf_ℓ ▸ hb_ne)

/-- **Theorem `thm:generators`** (Section 8.3): if every finite subdirectly irreducible algebra
`A ∈ V` (for a variety `V ⊆ varHo`) has a generating set `{op, b_0, ..., b_{m-1}}` (where `op` is
the opremum of `A`) satisfying `{b_0, ..., b_{m-1}} → 0 ≠ 1`, then `V` is hereditarily
structurally complete. -/
theorem thm_generators {V : Set (Bundled.{w} hilbertZeroLanguage.Structure)}
    (_hV : IsEquationalVariety V) (hVsub : V ⊆ varHo.{w})
    (hgen : ∀ (A : Bundled.{w} hilbertZeroLanguage.Structure) (hA : A ∈ V), Finite A →
      IsSubdirectlyIrreducible hilbertZeroLanguage A →
      ∀ (op : A), IsOpremum hilbertZeroOneTerm A op →
        let _ : IsHilbertZeroStructure A := mem_varHo_iff.mp (hVsub hA)
        let _ := hilbertZeroAlgebraOfStructure A
        let _ := hilbertZeroBotOfStructure A
        ∃ (m : ℕ) (b : Fin m → A),
          Substructure.closure hilbertZeroLanguage (insert op (Set.range b)) = ⊤ ∧
          ((List.finRange m).map b).foldr (· ⇨ ·) ⊥ ≠ ⊤) :
    IsHereditarilyStructurallyComplete V :=
  (isHereditarilyStructurallyComplete_iff V).mpr (thm_generators_sc_aux _hV hVsub hgen)

end GeneratorsCriterion

end Papers.arxiv_2607_18852
