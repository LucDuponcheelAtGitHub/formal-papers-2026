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

import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Free Brouwerian Extensions of Hilbert Algebras (`arXiv:2607.18852v1`)

Formalization of Section 3 (`lem:min-ext`, congruence distributivity, CEP, and the universal free
Brouwerian extension `⟨A⟩`) and Section 7 zero-expanded analogues (`varHo`/`varBo`) of Kowalski
and Słomczyńska, *A generic construction of free algebras in varieties of Hilbert algebras and
Brouwerian semilattices* (`arXiv:2607.18852v1`), under standard Lean axioms.

## Main declarations

- `isCongruenceDistributiveClass_varHo`, `isCongruenceDistributiveClass_varBo`
- `hilbert_cep`, `hilbertZero_cep`
- `freeExtensionBr`, `freeExtensionBrBundled`, `lem_min_ext`, `lem_min_ext_uniqueness`,
  `mem_classS_reduct_iff_freeExtensionBr`
- `acBot`, `freeExtensionBo`, `freeExtensionBoStr`, `freeExtensionBoBundled`, `cmMapS_ho`,
  `cmMapSEmbedding_ho`, `lem_min_ext_zero`, `lem_min_ext_zero_uniqueness`,
  `mem_classS_reduct_zero_iff_freeExtensionBo`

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

/-! ### 1. Congruence Distributivity (`varHo`, `varBo`) and Congruence Extension Property -/

section HelpersAndCEP

private lemma structure_ext {L : Language.{u, v}} {A : Type w} [L.IsAlgebraic]
    {s₁ s₂ : L.Structure A} (h : ∀ {n} (f : L.Functions n) x, s₁.funMap f x = s₂.funMap f x) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr <;> [funext n f x; funext n r]; exacts [h f x, isEmptyElim r]

/-- Language equivalence induced by an equality of bundled structures. -/
def bundledEquivOfEq {L : Language.{0, 0}} {B₁ B₂ : Bundled.{w} L.Structure}
    (h : B₁ = B₂) : B₁ ≃[L] B₂ := by subst h; exact Language.Equiv.refl L B₁

/-- Extract canonical `HilbertAlgebra` witness from an `IsHilbertStructure`. -/
lemma exists_hilbertStr {M : Type*} (s : hilbertLanguage.Structure M)
    (h : @IsHilbertStructure M s) : ∃ i : HilbertAlgebra M, @hilbertStructure M i = s :=
  ⟨@hilbertAlgebraOfStructure M s h, @hilbertStructure_hilbertAlgebraOfStructure M s h⟩

/-- Extract canonical `BrouwerianSemilattice` witness from an `IsBrouwerianStructure`. -/
lemma exists_brouwerianStr {M : Type*} (s : brouwerianLanguage.Structure M)
    (h : @IsBrouwerianStructure M s) :
    ∃ i : BrouwerianSemilattice M, @brouwerianStructure M i = s :=
  ⟨@brouwerianSemilatticeOfStructure M s h,
    @brouwerianStructure_brouwerianSemilatticeOfStructure M s h⟩

/-- Extract canonical `HilbertAlgebra`/`Bot` witnesses from an `IsHilbertZeroStructure`. -/
lemma exists_hilbertZeroStr {A : Type*} (s : hilbertZeroLanguage.Structure A)
    (h : @IsHilbertZeroStructure A s) :
    ∃ (i : HilbertAlgebra A) (b : Bot A), @hilbertZeroStructure A i b = s :=
  ⟨@hilbertZeroAlgebraOfStructure A s h, @hilbertZeroBotOfStructure A s,
    @structure_ext _ A _ _ s fun {n} f _ ↦ match n, f with
      | 0, .one | 0, .zero => congrArg (s.funMap _) (Subsingleton.elim _ _)
      | 2, .imp => congrArg (s.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)⟩

/-- Extract canonical `BrouwerianSemilattice`/`Bot` witnesses from `IsBrouwerianZeroStructure`. -/
lemma exists_brouwerianZeroStr {B : Type*} (s : brouwerianZeroLanguage.Structure B)
    (h : @IsBrouwerianZeroStructure B s) :
    ∃ (i : BrouwerianSemilattice B) (b : Bot B), @brouwerianZeroStructure B i b = s :=
  ⟨@brouwerianZeroSemilatticeOfStructure B s h, @brouwerianZeroBotOfStructure B s,
    @structure_ext _ B _ _ s fun {n} f _ ↦ match n, f with
      | 0, .one | 0, .zero => congrArg (s.funMap _) (Subsingleton.elim _ _)
      | 2, .inf | 2, .imp => congrArg (s.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)⟩

private lemma brouwerian_inf_cong {B : Type*} [BrouwerianSemilattice B]
    (c : @HilbertCongruence B BrouwerianSemilattice.toHilbertAlgebra)
    {x y : Fin 2 → B} (h : ∀ i, c (x i) (y i)) : c (x 0 ⊓ x 1) (y 0 ⊓ y 1) := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  have hs (u₁ u₂ v₁ v₂ : B) (hu : c (u₁ ⇨ u₂) ⊤) (hv : c (v₁ ⇨ v₂) ⊤) :
      c ((u₁ ⊓ v₁) ⇨ (u₂ ⊓ v₂)) ⊤ := c.mem_toFilter.mp <| by
    have hl {p q : B} (hpq : p ≤ q) : HilbertAlgebra.hilbertLe p q :=
      (HilbertAlgebra.hilbertLe_iff _ _).mpr
        ((BrouwerianSemilattice.le_iff_himp_eq_top _ _).mp hpq)
    rw [BrouwerianSemilattice.himp_inf_distrib]
    exact HilbertFilter.inf_mem _ (c.toFilter.mem_of_hilbertLe
      (HilbertAlgebra.himp_anti_left (hl inf_le_left) u₂) (c.mem_toFilter.mpr hu))
      (c.toFilter.mem_of_hilbertLe (HilbertAlgebra.himp_anti_left (hl inf_le_right) v₂)
        (c.mem_toFilter.mpr hv))
  have hx := (c.rel_iff_himp_top (x 0) (y 0)).mp (h 0)
  have hy := (c.rel_iff_himp_top (x 1) (y 1)).mp (h 1)
  exact (c.rel_iff_himp_top _ _).mpr ⟨hs _ _ _ _ hx.1 hy.1, hs _ _ _ _ hx.2 hy.2⟩

private abbrev filterOrderIsoOf {L : Language.{u, v}} {A : Type w} [L.Structure A]
    [HilbertAlgebra A] (imp : L.Functions 2)
    (himp : ∀ x y : A, Structure.funMap imp ![x, y] = x ⇨ y)
    (h1 : ∀ (c : HilbertCongruence A) {n} (f : L.Functions n) {x y : Fin n → A},
      (∀ i, c (x i) (y i)) → c (Structure.funMap f x) (Structure.funMap f y)) :
    HilbertFilter A ≃o L.Congruence A :=
  (HilbertFilter.congruenceOrderIso A).trans ⟨⟨fun c ↦ ⟨c.toSetoid, fun {_} f {_ _} h ↦ h1 c f h⟩,
    fun (c : L.Congruence A) ↦ ⟨c.toSetoid, fun hx hy ↦ by
      rw [← himp _ _, ← himp _ _]; exact c.fun_equiv (f := imp)
        (x := ![_, _]) (y := ![_, _]) fun i ↦ by fin_cases i <;> assumption⟩,
    fun _ ↦ HilbertCongruence.ext fun _ _ ↦ Iff.rfl,
    fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl⟩, Iff.rfl⟩

/-- Filter-congruence order isomorphism on a `BrouwerianSemilattice`. -/
def brouwerianFilterIsoCongruence (B : Type*) [BrouwerianSemilattice B] :
    @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra ≃o
      @Congruence brouwerianLanguage B (brouwerianStructure B) :=
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianStructure B
  filterOrderIsoOf BrouwerianOp.imp (fun _ _ ↦ rfl) fun c {_} f {_ _} h ↦ by
    cases f <;> [exact c.refl ⊤; exact brouwerian_inf_cong c h; exact c.himp_equiv (h 0) (h 1)]

theorem brouwerianFilterIsoCongruence_rel (B : Type*) [BrouwerianSemilattice B]
    (F : @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra) (x y : B) :
    brouwerianFilterIsoCongruence B F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F :=
  @HilbertFilter.congruenceOrderIso_apply B BrouwerianSemilattice.toHilbertAlgebra F x y

/-- Filter-congruence order isomorphism on a Hilbert algebra with `0`. -/
def hilbertZeroFilterOrderIsoCongruence (A : Type*) [HilbertAlgebra A] [Bot A] :
    HilbertFilter A ≃o @Congruence hilbertZeroLanguage A (hilbertZeroStructure A) :=
  let _ := hilbertZeroStructure A; filterOrderIsoOf HilbertZeroOp.imp (fun _ _ ↦ rfl)
    fun c {_} f {_ _} h ↦ by
      cases f <;> [exact c.refl ⊤; exact c.refl ⊥; exact c.himp_equiv (h 0) (h 1)]

theorem hilbertZeroFilterOrderIsoCongruence_rel (A : Type*) [HilbertAlgebra A] [Bot A]
    (F : HilbertFilter A) (x y : A) :
    hilbertZeroFilterOrderIsoCongruence A F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F :=
  HilbertFilter.congruenceOrderIso_apply F x y

/-- Filter-congruence order isomorphism on a Brouwerian semilattice with `0`. -/
def brouwerianZeroFilterOrderIsoCongruence (B : Type*) [BrouwerianSemilattice B] [Bot B] :
    @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra ≃o
      @Congruence brouwerianZeroLanguage B (brouwerianZeroStructure B) :=
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianZeroStructure B
  filterOrderIsoOf BrouwerianZeroOp.imp (fun _ _ ↦ rfl) fun c {_} f {_ _} h ↦ by
    cases f <;> [exact c.refl ⊤; exact c.refl ⊥; exact brouwerian_inf_cong c h;
      exact c.himp_equiv (h 0) (h 1)]

theorem brouwerianZeroFilterOrderIsoCongruence_rel (B : Type*) [BrouwerianSemilattice B] [Bot B]
    (F : @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra) (x y : B) :
    brouwerianZeroFilterOrderIsoCongruence B F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F :=
  @HilbertFilter.congruenceOrderIso_apply B BrouwerianSemilattice.toHilbertAlgebra F x y

private lemma oneVal_hi (A : Type w) [HilbertAlgebra A] :
    @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ :=
  let _ := hilbertStructure A; (oneVal_def _ _).trans (realize_hilbertOneTerm _)
private lemma oneVal_ho (A : Type w) [HilbertAlgebra A] [Bot A] :
    @oneVal hilbertZeroLanguage hilbertZeroOneTerm A (hilbertZeroStructure A) = ⊤ :=
  let _ := hilbertZeroStructure A; (oneVal_def _ _).trans (realize_hilbertZeroOneTerm _)

/-- Reduct structure on a `BrouwerianSemilattice` equals `hilbertStructure`. -/
theorem brouwerianHilbertReductStr_eq_hilbertStructure (B : Type w) [BrouwerianSemilattice B] :
    @brouwerianHilbertReductStr B (brouwerianStructure B) =
      @hilbertStructure B BrouwerianSemilattice.toHilbertAlgebra :=
  structure_ext fun {n} f _ ↦ by cases f <;> rfl

/-- Zero-expanded reduct structure on a `BrouwerianSemilattice` equals `hilbertZeroStructure`. -/
theorem brouwerianZeroHilbertReductStr_eq_hilbertZeroStructure (B : Type w)
    [BrouwerianSemilattice B] [Bot B] :
    @brouwerianZeroHilbertReductStr B (brouwerianZeroStructure B) =
      @hilbertZeroStructure B BrouwerianSemilattice.toHilbertAlgebra _ :=
  structure_ext fun {n} f _ ↦ by cases f <;> rfl

private lemma cd_of_hilbertCongrIso {L : Language.{0, 0}} {M : Type w} [L.Structure M]
    {A : Type w} [HilbertAlgebra A]
    (e : L.Congruence M ≃o @Congruence hilbertLanguage A (hilbertStructure A)) :
    IsCongruenceDistributive L M := by
  let _ := hilbertStructure A
  have hCD := isCongruenceDistributiveClass_varHi ⟨A, hilbertStructure A⟩
    (mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure A))
  refine isCongruenceDistributive_iff.mpr ⟨fun x y z ↦ ?_⟩
  rw [← e.le_iff_le, map_inf, map_sup, map_sup, map_sup, map_inf]
  exact (isCongruenceDistributive_iff.mp hCD).le_sup_inf (e x) (e y) (e z)

/-- `varHo` is congruence distributive. -/
theorem isCongruenceDistributiveClass_varHo : IsCongruenceDistributiveClass varHo.{w} := by
  rintro ⟨A, astr⟩ hA
  obtain ⟨instA, instBot, rfl⟩ := exists_hilbertZeroStr astr (mem_varHo_iff.mp hA)
  let _ := @hilbertZeroStructure A instA instBot; let _ := @hilbertStructure A instA
  exact cd_of_hilbertCongrIso
    ((hilbertZeroFilterOrderIsoCongruence A).symm.trans (hilbertFilterOrderIsoCongruence A))

/-- `varBo` is congruence distributive. -/
theorem isCongruenceDistributiveClass_varBo : IsCongruenceDistributiveClass varBo.{w} := by
  rintro ⟨B, bstr⟩ hB
  obtain ⟨instB, instBot, rfl⟩ := exists_brouwerianZeroStr bstr (mem_varBo_iff.mp hB)
  let _ : HilbertAlgebra B := @BrouwerianSemilattice.toHilbertAlgebra B instB
  let _ := @brouwerianZeroStructure B instB instBot; let _ := @hilbertStructure B _
  exact cd_of_hilbertCongrIso
    ((brouwerianZeroFilterOrderIsoCongruence B).symm.trans (hilbertFilterOrderIsoCongruence B))

private lemma filter_mem_closure_emb_iff {A S : Type w} [HilbertAlgebra A] [HilbertAlgebra S]
    (ι : S → A) (hinj : Function.Injective ι) (htop : ι ⊤ = ⊤)
    (himp : ∀ x y : S, ι (x ⇨ y) = ι x ⇨ ι y) (F : HilbertFilter S) (s : S) :
    ι s ∈ HilbertFilter.closure (ι '' (F : Set S)) ↔ s ∈ F := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ HilbertFilter.subset_closure _ ⟨s, hs, rfl⟩⟩
  obtain ⟨L, hLF, hLtop⟩ := HilbertFilter.mem_closure_iff.mp hs
  have hred (M : List A) : (∀ u ∈ M, u ∈ ι '' (F : Set S)) →
      ∃ t : S, M.foldr (· ⇨ ·) (ι s) = ι t ∧ (t ∈ F → s ∈ F) := by
    induction M with | nil => exact fun _ ↦ ⟨s, rfl, id⟩ | cons u tl ih =>
      intro hM; obtain ⟨a, ha, rfl⟩ := hM u List.mem_cons_self
      obtain ⟨t, htEq, htF⟩ := ih fun v hv ↦ hM v (List.mem_cons_of_mem _ hv)
      exact ⟨a ⇨ t, by simp [htEq, himp], fun hat ↦ htF (F.imp_mem ha hat)⟩
  obtain ⟨t, htEq, htF⟩ := hred L hLF
  exact htF ((hinj (htEq.symm.trans (hLtop.trans htop.symm))) ▸ F.top_mem)

private lemma cep_of_filterIso {L : Language.{0, 0}} (one : L.Term Empty)
    (imp : L.Functions 2) {A : Type w} [L.Structure A] [HilbertAlgebra A]
    (honeA : oneVal one A = (⊤ : A)) (himpA : ∀ x y : A, Structure.funMap imp ![x, y] = x ⇨ y)
    (eA : HilbertFilter A ≃o L.Congruence A) (heA : ∀ F x y, eA F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F)
    (S : L.Substructure A) {sS : L.Structure S} (hsS : sS = Substructure.inducedStructure)
    [HilbertAlgebra S] (honeS : @oneVal L one S sS = (⊤ : S))
    (himpS : ∀ x y : S, @Structure.funMap L S sS 2 imp ![x, y] = x ⇨ y)
    (eS : HilbertFilter S ≃o @Congruence L S sS) (heS : ∀ F x y, eS F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F)
    (hregS : @IsOneRegularOn L one S sS) (θS : @Congruence L S Substructure.inducedStructure) :
    ∃ θ : L.Congruence A, θ.restrict S = θS := by
  cases hsS
  have htop : (⊤ : S).1 = (⊤ : A) := by simpa [honeA, honeS] using HomClass.map_oneVal S.subtype one
  have himp (x y : S) : (x ⇨ y).1 = x.1 ⇨ y.1 := by
    have h1 := S.subtype.toHom.map_fun imp ![x, y]
    rwa [show (⇑S.subtype.toHom ∘ ![x, y]) = ![x.1, y.1] from funext fun i ↦ by
      fin_cases i <;> rfl, himpS, himpA] at h1
  let FS := eS.symm θS; let F := HilbertFilter.closure (Subtype.val '' (FS : Set S))
  refine ⟨eA F, hregS _ θS fun x ↦ ?_⟩; rw [Congruence.restrict_rel, honeS]
  have hs : θS (⊤ : S) x ↔ x ∈ FS := by
    rw [← eS.apply_symm_apply θS, heS, HilbertAlgebra.top_himp, HilbertAlgebra.himp_top,
      and_iff_left FS.top_mem]
  rw [htop, heA, HilbertAlgebra.top_himp, HilbertAlgebra.himp_top, and_iff_left F.top_mem,
    filter_mem_closure_emb_iff Subtype.val Subtype.val_injective htop himp FS x, hs]

/-- Congruence extension property for Hilbert algebras. -/
theorem hilbert_cep {A : Type w} [HilbertAlgebra A] :
    let _ := hilbertStructure A
    ∀ (S : hilbertLanguage.Substructure A) (θS : hilbertLanguage.Congruence S),
      ∃ θ : hilbertLanguage.Congruence A, θ.restrict S = θS := fun S θS ↦ by
  let _ := hilbertStructure A
  have hSV : Bundled.of (c := hilbertLanguage.Structure) S ∈ varHi.{w} :=
    (isEquationalVariety_iff_closed.mp isEquationalVariety_varHi).2.1
      ⟨Bundled.of A, mem_varHi_iff.mpr (instIsHilbertStructureOfHilbertStructure A), ⟨S.subtype⟩⟩
  obtain ⟨instS, heqS⟩ :=
    exists_hilbertStr (M := S) Substructure.inducedStructure (mem_varHi_iff.mp hSV)
  exact @cep_of_filterIso hilbertLanguage hilbertOneTerm HilbertOp.imp A (hilbertStructure A)
    inferInstance (oneVal_hi A) (fun _ _ ↦ rfl) (hilbertFilterOrderIsoCongruence A)
    hilbertFilterOrderIsoCongruence_rel S (@hilbertStructure S instS) heqS instS
    (@oneVal_hi S instS) (fun _ _ ↦ rfl) (@hilbertFilterOrderIsoCongruence S instS)
    (@hilbertFilterOrderIsoCongruence_rel S instS) (@isOneRegularOn_hilbertAlgebra S instS) θS

/-- Congruence extension property for Hilbert algebras with `0`. -/
theorem hilbertZero_cep {A : Type w} [HilbertAlgebra A] [Bot A]
    (hzero : ∀ x : A, (⊥ : A) ⇨ x = ⊤) :
    let _ := hilbertZeroStructure A
    ∀ (S : hilbertZeroLanguage.Substructure A) (θS : hilbertZeroLanguage.Congruence S),
      ∃ θ : hilbertZeroLanguage.Congruence A, θ.restrict S = θS := fun S θS ↦ by
  let _ := hilbertZeroStructure A
  have hAV : (⟨A, hilbertZeroStructure A⟩ : Bundled.{w} hilbertZeroLanguage.Structure) ∈
      varHo.{w} :=
    mem_varHo_iff.mpr ⟨HilbertAlgebra.himp_self, HilbertAlgebra.top_himp,
      HilbertAlgebra.himp_distrib, HilbertAlgebra.himp_comm_antisymm, hzero⟩
  have hSV : Bundled.of (c := hilbertZeroLanguage.Structure) S ∈ varHo.{w} :=
    (isEquationalVariety_iff_closed.mp isEquationalVariety_varHo).2.1 ⟨⟨A, _⟩, hAV, ⟨S.subtype⟩⟩
  obtain ⟨instS, instBotS, heqS⟩ :=
    exists_hilbertZeroStr (A := S) Substructure.inducedStructure (mem_varHo_iff.mp hSV)
  exact @cep_of_filterIso hilbertZeroLanguage hilbertZeroOneTerm HilbertZeroOp.imp A
    (hilbertZeroStructure A) inferInstance (oneVal_ho A) (fun _ _ ↦ rfl)
    (hilbertZeroFilterOrderIsoCongruence A)
    (fun F x y ↦ HilbertFilter.congruenceOrderIso_apply F x y)
    S (@hilbertZeroStructure S instS instBotS) heqS instS (@oneVal_ho S instS instBotS)
    (fun _ _ ↦ rfl) (@hilbertZeroFilterOrderIsoCongruence S instS instBotS)
    (fun F x y ↦ @HilbertFilter.congruenceOrderIso_apply S instS F x y)
    (heqS ▸ (isFregean_varHo (Bundled.of S) hSV).isOneRegularOn) θS

end HelpersAndCEP

/-! ### 2. Free Extension $\langle A \rangle$ (`lem:min-ext`) and Zero-Expanded Analogue -/

section FreeExtension

private lemma foldr_himp_eq_foldr_inf_himp {P B : Type*} [BrouwerianSemilattice B]
    (g : P → B) (M : List P) (b : B) :
    M.foldr (fun μ acc ↦ g μ ⇨ acc) b = (M.foldr (fun μ acc ↦ g μ ⊓ acc) ⊤) ⇨ b := by
  induction M <;> simp [*, BrouwerianSemilattice.top_himp, BrouwerianSemilattice.inf_himp]

private lemma foldr_inf_eq_finset_inf {P B : Type*} [SemilatticeInf B] [OrderTop B]
    (s : Finset P) (g : P → B) : s.toList.foldr (fun μ acc ↦ g μ ⊓ acc) ⊤ = s.inf g := by
  have h1 (M : List P) : ∀ μ ∈ M, M.foldr (fun ν a ↦ g ν ⊓ a) ⊤ ≤ g μ := by
    induction M with | nil => simp | cons ν tl ih =>
      rintro μ hμ; rcases List.mem_cons.mp hμ with rfl | h
      exacts [inf_le_left, inf_le_right.trans (ih _ h)]
  have h2 (M : List P) : (∀ μ ∈ M, s.inf g ≤ g μ) → s.inf g ≤ M.foldr (fun ν a ↦ g ν ⊓ a) ⊤ := by
    induction M with | nil => exact fun _ ↦ le_top | cons ν tl ih =>
      exact fun h ↦ le_inf (h _ List.mem_cons_self) (ih fun _ m ↦ h _ (List.mem_cons_of_mem _ m))
  exact le_antisymm (Finset.le_inf fun μ hμ ↦ h1 _ _ (Finset.mem_toList.mpr hμ))
    (h2 _ fun μ hμ ↦ Finset.inf_le (Finset.mem_toList.mp hμ))

/-- Canonical Brouwerian semilattice free extension `AcAlg (CmPoset hilbertLanguage A)`
associated to a Hilbert algebra `A`. -/
abbrev freeExtensionBr (A : Type w) [HilbertAlgebra A] : Type w :=
  AcAlg (@CmPoset hilbertLanguage A (hilbertStructure A))

/-- Bundled `brouwerianLanguage.Structure` on `freeExtensionBr A`. -/
noncomputable def freeExtensionBrBundled (A : Type w) [HilbertAlgebra A] :
    Bundled.{w} brouwerianLanguage.Structure := ⟨freeExtensionBr A, acBrouwerianStr _⟩

theorem freeExtensionBrBundled_def (A : Type w) [HilbertAlgebra A] :
    freeExtensionBrBundled A = ⟨freeExtensionBr A, acBrouwerianStr _⟩ := by rfl

/-- `freeExtensionBrBundled A` always belongs to `varBr`. -/
theorem freeExtensionBrBundled_mem_varBr (A : Type w) [HilbertAlgebra A] :
    freeExtensionBrBundled A ∈ varBr.{w} := acBrouwerianBundled_mem_varBr _

private noncomputable def irrRepOfFinite (A : Type w) [HilbertAlgebra A] [Finite A]
    (μ : @CmPoset hilbertLanguage A (hilbertStructure A)) : A :=
  ((thm_repres_singleton A).symm ▸ (⟨μ, rfl⟩ : _ ∈ {C : AcAlg _ | ∃ ν, C = AcAlg.singleton ν})
    : AcAlg.singleton μ ∈ cmMapS A '' irrElements A).choose

private lemma irrRepOfFinite_map (A : Type w) [HilbertAlgebra A] [Finite A]
    (μ : @CmPoset hilbertLanguage A (hilbertStructure A)) :
    cmMapS A (irrRepOfFinite A μ) = AcAlg.singleton μ :=
  ((thm_repres_singleton A).symm ▸ (⟨μ, rfl⟩ : _ ∈ {C : AcAlg _ | ∃ ν, C = AcAlg.singleton ν})
    : AcAlg.singleton μ ∈ cmMapS A '' irrElements A).choose_spec.2

private lemma irrRepOfFinite_ne_top (A : Type w) [HilbertAlgebra A] [Finite A]
    (μ : @CmPoset hilbertLanguage A (hilbertStructure A)) : irrRepOfFinite A μ ≠ ⊤ := fun h ↦ by
  have hm : μ ∈ ((⊤ : AcAlg (@CmPoset hilbertLanguage A (hilbertStructure A))) : Set _) :=
    (irrRepOfFinite_map A μ ▸ h ▸ cmMapS_top A : AcAlg.singleton μ = ⊤) ▸
      AcAlg.mem_singleton_iff.mpr rfl
  rw [AcAlg.coe_top] at hm; exact hm

private lemma emb_hi_top {A : Type w} {C : Type w'} [HilbertAlgebra A] [BrouwerianSemilattice C]
    (φ : @Embedding hilbertLanguage A C (hilbertStructure A)
      (@hilbertStructure C BrouwerianSemilattice.toHilbertAlgebra)) : φ ⊤ = ⊤ :=
  let _ := hilbertStructure A; let _ : HilbertAlgebra C := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertStructure C; φ.map_fun (HilbertOp.one : hilbertLanguage.Functions 0) Fin.elim0

private lemma emb_hi_himp {A : Type w} {C : Type w'} [HilbertAlgebra A] [BrouwerianSemilattice C]
    (φ : @Embedding hilbertLanguage A C (hilbertStructure A)
      (@hilbertStructure C BrouwerianSemilattice.toHilbertAlgebra)) (x y : A) :
    φ (x ⇨ y) = φ x ⇨ φ y := by
  let _ := hilbertStructure A; let _ : HilbertAlgebra C := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertStructure C; have h := φ.map_fun HilbertOp.imp ![x, y]
  rwa [show (⇑φ ∘ ![x, y]) = ![φ x, φ y] from funext fun i ↦ by fin_cases i <;> rfl] at h

/-- Canonical extension `freeExtensionBr A ↪[brouwerianLanguage] C` of a Hilbert-algebra
embedding `φ : A ↪[hilbertLanguage] brouwerianToHilbert C` for finite `A` and `C ∈ varBr`. -/
noncomputable def lem_min_ext_lift {A : Type w} [HilbertAlgebra A] [Finite A]
    {C : Type w'} [BrouwerianSemilattice C]
    (φ : @Embedding hilbertLanguage A C (hilbertStructure A)
      (@hilbertStructure C BrouwerianSemilattice.toHilbertAlgebra)) :
    @Embedding brouwerianLanguage (freeExtensionBr A) C
      (acBrouwerianStr _) (brouwerianStructure C) := by
  classical
  let _ := hilbertStructure A; let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
  let _ := brouwerianStructure C; let _ := cmPoset_finite_of_finite hilbertLanguage A
  let _ : HilbertAlgebra C := BrouwerianSemilattice.toHilbertAlgebra; let _ := hilbertStructure C
  let g : CmPoset hilbertLanguage A → C := fun μ ↦ φ (irrRepOfFinite A μ)
  let finK (K : freeExtensionBr A) := (K : Set (CmPoset hilbertLanguage A)).toFinite.toFinset
  let f : freeExtensionBr A → C := fun K ↦ (finK K).inf g
  have hmem (K : freeExtensionBr A) (μ) : μ ∈ finK K ↔ μ ∈ K := Set.Finite.mem_toFinset _
  have hg_anti {μ ν : CmPoset hilbertLanguage A} (hμν : μ ≤ ν) : g ν ≤ g μ := by
    rw [← BrouwerianSemilattice.himp_eq_top_iff]; change φ (irrRepOfFinite A ν) ⇨ _ = ⊤
    rw [← emb_hi_himp φ, ← emb_hi_top φ]
    exact congrArg φ (cmMapS_injective A <| by simpa [cmMapS_himp, cmMapS_top, irrRepOfFinite_map,
      BrouwerianSemilattice.himp_eq_top_iff, AcAlg.singleton_le_singleton_iff])
  have hf_inf (K₁ K₂ : freeExtensionBr A) : f (K₁ ⊓ K₂) = f K₁ ⊓ f K₂ := by
    dsimp only [f]; rw [← Finset.inf_union]; refine le_antisymm (Finset.le_inf fun x hx ↦ ?_) ?_
    · obtain ⟨m, hxm, hm⟩ := Order.Antichain.exists_le_maximal_union (A := K₁.toAntichain)
        (B := K₂.toAntichain) ((Finset.mem_union.mp hx).imp ((hmem _ _).mp) ((hmem _ _).mp))
      exact (Finset.inf_le ((hmem _ _).mpr hm)).trans (hg_anti hxm)
    · exact Finset.le_inf fun m hm ↦ (AcAlg.mem_inf_iff.mp ((hmem _ _).mp hm)).1.elim
        (fun h ↦ Finset.inf_le (Finset.mem_union_left _ ((hmem _ _).mpr h)))
        (fun h ↦ Finset.inf_le (Finset.mem_union_right _ ((hmem _ _).mpr h)))
  have hf_mono {K₁ K₂ : freeExtensionBr A} (hle : K₁ ≤ K₂) : f K₁ ≤ f K₂ :=
    (congrArg f (inf_eq_left.mpr hle).symm).trans_le ((hf_inf K₁ K₂).trans_le inf_le_right)
  have hf_himp_s (K : freeExtensionBr A) (ν) (hno : ∀ μ ∈ K, ¬ ν ≤ μ) : f K ⇨ g ν = g ν := by
    have hfold (L : List _) (hL : ∀ μ ∈ L, ¬ ν ≤ μ) : L.foldr (g · ⇨ ·) (g ν) = g ν := by
      induction L with | nil => rfl | cons μ tl ih =>
        rw [List.foldr_cons, ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)]
        dsimp only [g]; rw [← emb_hi_himp φ]; exact congrArg φ (cmMapS_injective A <| by
          simp [cmMapS_himp, irrRepOfFinite_map, AcAlg.himp_singleton_singleton,
            hL μ List.mem_cons_self])
    have h1 := hfold (finK K).toList fun μ hμ ↦ hno μ ((hmem K μ).mp (Finset.mem_toList.mp hμ))
    rwa [foldr_himp_eq_foldr_inf_himp, foldr_inf_eq_finset_inf] at h1
  have hf_himp (K₁ K₂ : freeExtensionBr A) : f (K₁ ⇨ K₂) = f K₁ ⇨ f K₂ := by
    refine le_antisymm ?_ (Finset.le_inf fun ν hν ↦ ?_)
    · rw [BrouwerianSemilattice.le_himp_iff, ← hf_inf]
      exact hf_mono ((AcAlg.le_himp_iff (K₁ ⇨ K₂) K₁ K₂).mp le_rfl)
    · rw [hmem, AcAlg.mem_himp_iff] at hν
      exact ((BrouwerianSemilattice.le_himp_iff _ _ _).mpr ((BrouwerianSemilattice.himp_inf_le
        (f K₁) (f K₂)).trans (Finset.inf_le ((hmem K₂ ν).mpr hν.1)))).trans_eq
        (hf_himp_s K₁ ν hν.2)
  have hf_le_iff (K₁ K₂ : freeExtensionBr A) : f K₁ ≤ f K₂ ↔ K₁ ≤ K₂ := by
    refine ⟨fun hle ↦ ?_, hf_mono⟩; rw [AcAlg.le_iff_forall]; intro ν hνK₂; by_contra hno
    push Not at hno; exact irrRepOfFinite_ne_top A ν (φ.injective (by
      rw [emb_hi_top φ, ← (BrouwerianSemilattice.himp_eq_top_iff _ _).mpr
        (hle.trans (Finset.inf_le ((hmem K₂ ν).mpr hνK₂))), hf_himp_s K₁ ν hno]))
  exact ⟨⟨f, fun _ _ h ↦ le_antisymm ((hf_le_iff _ _).mp h.le) ((hf_le_iff _ _).mp h.ge)⟩,
    fun {_} fn xs ↦ by cases fn with
      | one =>
        change f ⊤ = ⊤; dsimp only [f]
        rw [show finK ⊤ = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ by
          have h : μ ∈ ((⊤ : freeExtensionBr A) : Set _) := (hmem ⊤ μ).mp hμ
          rwa [AcAlg.coe_top] at h, Finset.inf_empty]
      | inf => exact hf_inf (xs 0) (xs 1)
      | imp => exact hf_himp (xs 0) (xs 1), fun r _ ↦ isEmptyElim r⟩

/-- Evaluation of `lem_min_ext_lift` on `cmMapS A a` recovers `φ a`. -/
theorem lem_min_ext_lift_comp {A : Type w} [HilbertAlgebra A] [Finite A]
    {C : Type w'} [BrouwerianSemilattice C]
    (φ : @Embedding hilbertLanguage A C (hilbertStructure A)
      (@hilbertStructure C BrouwerianSemilattice.toHilbertAlgebra)) (a : A) :
    lem_min_ext_lift φ (cmMapS A a) = φ a := by
  let _ := hilbertStructure A; let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
  let _ := brouwerianStructure C; let _ := cmPoset_finite_of_finite hilbertLanguage A
  let _ : HilbertAlgebra C := BrouwerianSemilattice.toHilbertAlgebra; let _ := hilbertStructure C
  let _ := Classical.decEq (CmPoset hilbertLanguage A)
  let s := ((cmMapS A a : Set (CmPoset hilbertLanguage A))).toFinite.toFinset
  change s.inf (fun μ ↦ φ (irrRepOfFinite A μ)) = φ a
  refine le_antisymm ?_ (Finset.le_inf fun μ hμ ↦ ?_)
  · have hmap (L : List _) : cmMapS A (L.foldr (irrRepOfFinite A · ⇨ ·) a) =
        L.foldr (AcAlg.singleton · ⇨ ·) (cmMapS A a) := by
      induction L <;> simp [*, cmMapS_himp, irrRepOfFinite_map]
    have hmapC (L : List _) : φ (L.foldr (irrRepOfFinite A · ⇨ ·) a) =
        L.foldr (fun μ acc ↦ φ (irrRepOfFinite A μ) ⇨ acc) (φ a) := by
      induction L <;> simp [*, emb_hi_himp φ]
    have hfold : cmMapS A (s.toList.foldr (irrRepOfFinite A · ⇨ ·) a) = ⊤ := by
      rw [hmap, foldr_himp_eq_foldr_inf_himp, foldr_inf_eq_finset_inf,
        AcAlg.eq_finset_inf_singleton, BrouwerianSemilattice.himp_self]
    have htopC : s.toList.foldr (fun μ acc ↦ φ (irrRepOfFinite A μ) ⇨ acc) (φ a) = ⊤ := by
      rw [← hmapC, cmMapS_injective A (hfold.trans (cmMapS_top A).symm), emb_hi_top φ]
    rwa [foldr_himp_eq_foldr_inf_himp, foldr_inf_eq_finset_inf,
      BrouwerianSemilattice.himp_eq_top_iff] at htopC
  · rw [← BrouwerianSemilattice.himp_eq_top_iff]; change φ a ⇨ φ (irrRepOfFinite A μ) = ⊤
    rw [← emb_hi_himp φ, ← emb_hi_top φ]; refine congrArg φ (cmMapS_injective A ?_)
    rw [cmMapS_himp, cmMapS_top, irrRepOfFinite_map, BrouwerianSemilattice.himp_eq_top_iff,
      AcAlg.le_iff_forall]
    exact fun x hx ↦ ⟨μ, (Set.Finite.mem_toFinset _).mp hμ, (AcAlg.mem_singleton_iff.mp hx).le⟩

/-- Uniqueness of any `brouwerianLanguage`-homomorphism extending `φ` along `cmMapS A`. -/
theorem lem_min_ext_lift_unique {A : Type w} [HilbertAlgebra A] [Finite A]
    {C : Type w'} [BrouwerianSemilattice C]
    (φ : @Embedding hilbertLanguage A C (hilbertStructure A)
      (@hilbertStructure C BrouwerianSemilattice.toHilbertAlgebra))
    (ψ : @Hom brouwerianLanguage (freeExtensionBr A) C (acBrouwerianStr _)
      (brouwerianStructure C)) (hψ : ∀ a : A, ψ (cmMapS A a) = φ a) :
    ψ = @Embedding.toHom brouwerianLanguage (freeExtensionBr A) C
      (acBrouwerianStr _) (brouwerianStructure C) (lem_min_ext_lift φ) := by
  let _ := hilbertStructure A; let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
  let _ := brouwerianStructure C; let _ := cmPoset_finite_of_finite hilbertLanguage A
  let _ : HilbertAlgebra C := BrouwerianSemilattice.toHilbertAlgebra; let _ := hilbertStructure C
  let _ := Classical.decEq (CmPoset hilbertLanguage A)
  have hmap_inf (ψ' : freeExtensionBr A →[brouwerianLanguage] C)
      (s : Finset (CmPoset hilbertLanguage A)) (g : _ → freeExtensionBr A) :
      ψ' (s.inf g) = s.inf (fun μ ↦ ψ' (g μ)) := by
    induction s using Finset.induction_on with
    | empty => exact ψ'.map_fun (BrouwerianOp.one : brouwerianLanguage.Functions 0) Fin.elim0
    | insert μ s _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert, ← ih]
      have h2 := ψ'.map_fun BrouwerianOp.inf ![g μ, s.inf g]
      rwa [show (⇑ψ' ∘ ![g μ, s.inf g]) = ![ψ' (g μ), ψ' (s.inf g)] from
        funext fun i ↦ by fin_cases i <;> rfl] at h2
  have hK (K : freeExtensionBr A) :
      K = ((K : Set _).toFinite.toFinset).inf (fun μ ↦ cmMapS A (irrRepOfFinite A μ)) := by
    rw [Finset.inf_congr rfl fun μ _ ↦ irrRepOfFinite_map A μ, AcAlg.eq_finset_inf_singleton]
  apply Hom.ext; intro K; conv_lhs => rw [hK K]
  conv_rhs => rw [hK K]
  rw [hmap_inf ψ, hmap_inf (lem_min_ext_lift φ).toHom]
  exact Finset.inf_congr rfl fun μ _ ↦ by rw [hψ, Embedding.coe_toHom, lem_min_ext_lift_comp]

/-- **Lemma `lem:min-ext`**: every finite Hilbert algebra `A` embeds into `(freeExtensionBr A)^→`
with `Con A ≃o Con (freeExtensionBr A)`, and every Hilbert-algebra embedding `A ↪ C^→` into a
Brouwerian semilattice `C ∈ varBr` lifts uniquely to a Brouwerian embedding
`freeExtensionBr A ↪ C`. -/
theorem lem_min_ext (A : Type w) [HilbertAlgebra A] [Finite A] :
    freeExtensionBrBundled A ∈ varBr.{w} ∧
    Nonempty (@Congruence hilbertLanguage A (hilbertStructure A) ≃o
      @Congruence brouwerianLanguage (freeExtensionBr A) (acBrouwerianStr _)) ∧
    ∀ (C : Bundled.{w'} brouwerianLanguage.Structure), C ∈ varBr.{w'} →
      ∀ φ : @Embedding hilbertLanguage A (brouwerianToHilbert C)
          (hilbertStructure A) (brouwerianToHilbert C).str,
        ∃! φBar : @Embedding brouwerianLanguage (freeExtensionBr A) C (acBrouwerianStr _) C.str,
          ∀ a : A, φBar (cmMapS A a) = φ a := by
  let _ := hilbertStructure A; let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
  refine ⟨freeExtensionBrBundled_mem_varBr A, ⟨(thm_repres_congruence_iso A).2.2.some.symm⟩,
    fun C hC φ ↦ ?_⟩
  rcases C with ⟨C, cstr⟩; obtain ⟨instC, rfl⟩ := exists_brouwerianStr cstr (mem_varBr_iff.mp hC)
  let _ := instC; let _ := brouwerianStructure C
  let _ : HilbertAlgebra C := BrouwerianSemilattice.toHilbertAlgebra; let _ := hilbertStructure C
  let heq := brouwerianHilbertReductStr_eq_hilbertStructure C
  let φ' : @Embedding hilbertLanguage A C (hilbertStructure A)
      (@hilbertStructure C BrouwerianSemilattice.toHilbertAlgebra) := heq ▸ φ
  refine ⟨lem_min_ext_lift φ', fun a ↦ by have h := lem_min_ext_lift_comp φ' a; cases heq; exact h,
    fun ψ hψ ↦ Embedding.ext fun x ↦ DFunLike.congr_fun
      (lem_min_ext_lift_unique φ' ψ.toHom fun a ↦ by have ha := hψ a; cases heq; exact ha) x⟩

private lemma universal_ext_uniqueness_reduct {L_B L_H : Language.{0, 0}}
    [∀ n, IsEmpty (L_B.Relations n)] {V_B : Set (Bundled.{w} L_B.Structure)}
    (toH_str : ∀ (M : Type w) [L_B.Structure M], L_H.Structure M)
    {A FA : Type w} (sA : L_H.Structure A) (B FA_bun : Bundled.{w} L_B.Structure)
    (hB : B ∈ V_B) (hFA_mem : FA_bun ∈ V_B) [sFA : L_B.Structure FA]
    (hFA_eq : FA_bun = Bundled.of (c := L_B.Structure) FA)
    (sH_FA : L_H.Structure FA) (hred : sH_FA = @toH_str FA sFA)
    (ιFA_emb : @Embedding L_H A FA sA sH_FA) (ιB : @Embedding L_H A B sA (@toH_str B B.str))
    (hlem : ∀ C ∈ V_B, ∀ φ : @Embedding L_H A C sA (@toH_str C C.str),
      ∃! φBar : @Embedding L_B FA C sFA C.str, ∀ a, φBar (ιFA_emb a) = φ a)
    (huniv : ∀ C ∈ V_B, ∀ φ : @Embedding L_H A C sA (@toH_str C C.str),
      ∃! φBar : @Embedding L_B B C B.str C.str, ∀ a, φBar (ιB a) = φ a) :
    Nonempty (B ≃[L_B] FA_bun) := by
  subst hFA_eq; cases hred; let _ := B.str; let _ := sA; let _ := @toH_str FA sFA
  obtain ⟨f, hf, _⟩ := huniv (Bundled.of FA) hFA_mem ιFA_emb; obtain ⟨g, hg, _⟩ := hlem B hB ιB
  obtain ⟨_, _, hidB⟩ := huniv B hB ιB
  obtain ⟨_, _, hidFA⟩ := hlem (Bundled.of FA) hFA_mem ιFA_emb
  have hgf : g.comp f = Embedding.refl L_B B :=
    (hidB _ fun a ↦ by change g (f (ιB a)) = ιB a; rw [hf a, hg a]).trans
      (hidB (Embedding.refl _ B) fun _ ↦ rfl).symm
  have hfg : f.comp g = Embedding.refl L_B FA :=
    (hidFA _ fun a ↦ by change f (g (ιFA_emb a)) = ιFA_emb a; rw [hg a, hf a]).trans
      (hidFA (Embedding.refl _ FA) fun _ ↦ rfl).symm
  exact ⟨⟨⟨f, g, fun b ↦ DFunLike.congr_fun hgf b, fun x ↦ DFunLike.congr_fun hfg x⟩,
    f.map_fun', fun r _ ↦ isEmptyElim r⟩⟩

private lemma mem_classS_reduct_iff_of {L_B L_H : Language.{0, 0}}
    [∀ n, IsEmpty (L_H.Relations n)] {V_B : Set (Bundled.{w} L_B.Structure)}
    {W : Set (Bundled.{w} L_B.Structure)} (hW : W ⊆ V_B)
    (toH : Bundled.{w} L_B.Structure → Bundled.{w} L_H.Structure)
    (toH_str : ∀ (M : Type w) [L_B.Structure M], L_H.Structure M)
    (htoh : toH = fun B : Bundled.{w} L_B.Structure ↦ ⟨B, @toH_str B B.str⟩)
    (hhom : ∀ {M N : Type w} [L_B.Structure M] [L_B.Structure N] (e : M →[L_B] N)
      (n : ℕ) (f : L_H.Functions n) (x : Fin n → M),
      e (@Structure.funMap L_H M (@toH_str M _) n f x) =
        @Structure.funMap L_H N (@toH_str N _) n f (e ∘ x))
    {A FA : Type w} (sA : L_H.Structure A) [sFA : L_B.Structure FA]
    (FA_bun : Bundled.{w} L_B.Structure) (hFA_eq : FA_bun = Bundled.of (c := L_B.Structure) FA)
    (sH_FA : L_H.Structure FA) (hred : sH_FA = @toH_str FA sFA)
    (ι_emb : @Embedding L_H A FA sA sH_FA)
    (hlem : ∀ C ∈ V_B, ∀ φ : @Embedding L_H A C sA (@toH_str C C.str),
      ∃! φBar : @Embedding L_B FA C sFA C.str, ∀ a, φBar (ι_emb a) = φ a) :
    Bundled.of (c := L_H.Structure) A ∈ classS (toH '' W) ↔ FA_bun ∈ classS W := by
  subst htoh; subst hFA_eq; cases hred; let _ := sA; let _ := @toH_str FA sFA; constructor
  · rintro ⟨_, ⟨C, hCW, rfl⟩, ⟨φ⟩⟩
    obtain ⟨φBar, _, _⟩ := hlem C (hW hCW) φ; exact ⟨C, hCW, ⟨φBar⟩⟩
  · rintro ⟨C, hCW, ⟨ψ⟩⟩; let _ := C.str; let _ := @toH_str C C.str
    let ψH : @Embedding L_H FA C (@toH_str FA sFA) (@toH_str C C.str) :=
      ⟨ψ.toEmbedding, fun {n} f x ↦ hhom ψ.toHom n f x, fun r _ ↦ isEmptyElim r⟩
    exact ⟨⟨C, @toH_str C C.str⟩, ⟨C, hCW, rfl⟩, ⟨ψH.comp ι_emb⟩⟩

private noncomputable def localCmMapSEmbedding (A : Type w) [HilbertAlgebra A] :
    @Embedding hilbertLanguage A (freeExtensionBr A) (hilbertStructure A)
      (acHilbertStr (@CmPoset hilbertLanguage A (hilbertStructure A))) :=
  let _ := hilbertStructure A; let _ := acHilbertStr (@CmPoset hilbertLanguage A _)
  ⟨⟨cmMapS A, cmMapS_injective A⟩, fun {_} f xs ↦ by
    cases f; exacts [cmMapS_top A, cmMapS_himp (xs 0) (xs 1)], fun r _ ↦ isEmptyElim r⟩

/-- **Uniqueness in `lem:min-ext`**: any `B ∈ varBr` with the universal free-extension property
over `A` is `brouwerianLanguage`-isomorphic to `freeExtensionBrBundled A`. -/
theorem lem_min_ext_uniqueness (A : Type w) [HilbertAlgebra A] [Finite A]
    (B : Bundled.{w} brouwerianLanguage.Structure) (hB : B ∈ varBr.{w})
    (ι : @Embedding hilbertLanguage A (brouwerianToHilbert B)
      (hilbertStructure A) (brouwerianToHilbert B).str)
    (huniv : ∀ (C : Bundled.{w} brouwerianLanguage.Structure), C ∈ varBr.{w} →
      ∀ φ : @Embedding hilbertLanguage A (brouwerianToHilbert C)
          (hilbertStructure A) (brouwerianToHilbert C).str,
        ∃! φBar : @Embedding brouwerianLanguage B C B.str C.str, ∀ a : A, φBar (ι a) = φ a) :
    Nonempty (B ≃[brouwerianLanguage] freeExtensionBrBundled A) :=
  let _ := hilbertStructure A; let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
  universal_ext_uniqueness_reduct (@brouwerianHilbertReductStr)
    (hilbertStructure A) B (freeExtensionBrBundled A) hB
    (freeExtensionBrBundled_mem_varBr A) (freeExtensionBrBundled_def A) (acHilbertStr _)
    (brouwerianHilbertReductStr_eq_hilbertStructure (freeExtensionBr A)).symm
    (localCmMapSEmbedding A) ι (lem_min_ext.{w, w} A).2.2 huniv

/-- For any finite Hilbert algebra `A` and `W ⊆ varBr`, `A ∈ S(W^→)` iff `⟨A⟩ ∈ S(W)`. -/
theorem mem_classS_reduct_iff_freeExtensionBr
    {W : Set (Bundled.{w} brouwerianLanguage.Structure)} (hW : W ⊆ varBr.{w})
    (A : Type w) [HilbertAlgebra A] [Finite A] :
    @Bundled.of hilbertLanguage.Structure A (hilbertStructure A) ∈
        classS (brouwerianToHilbert '' W) ↔
      freeExtensionBrBundled A ∈ classS W :=
  let _ := hilbertStructure A; let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
  mem_classS_reduct_iff_of hW brouwerianToHilbert (@brouwerianHilbertReductStr)
    (funext brouwerianToHilbert_def) (fun e _ f xs ↦ by
      cases f; exacts [e.map_fun BrouwerianOp.one xs, e.map_fun BrouwerianOp.imp xs])
    (hilbertStructure A) (freeExtensionBrBundled A) (freeExtensionBrBundled_def A)
    (acHilbertStr _) (brouwerianHilbertReductStr_eq_hilbertStructure (freeExtensionBr A)).symm
    (localCmMapSEmbedding A) (lem_min_ext.{w, w} A).2.2

/-! #### Zero-Expanded Free Extension (`Ho` / `Bo`) -/

/-- Least antichain `{μ : P | IsMax μ}` on a poset `P` (giving `⊥` on finite `AcAlg P`). -/
@[expose, instance_reducible]
def acBot (P : Type*) [PartialOrder P] : Bot (AcAlg P) :=
  ⟨⟨⟨{μ : P | IsMax μ}, fun _ h _ _ hne hle ↦ hne (le_antisymm hle (h hle))⟩⟩⟩

@[simp] theorem mem_acBot_iff {P : Type*} [PartialOrder P] {μ : P} :
    μ ∈ (acBot P).bot ↔ IsMax μ := Iff.rfl

private lemma acBot_le_of_finite {P : Type*} [PartialOrder P] [Finite P] (C : AcAlg P) :
    (acBot P).bot ≤ C := by
  classical
  rw [AcAlg.le_iff_forall]; intro ν _
  obtain ⟨μ, hm⟩ := Finset.exists_maximal (s := ({x : P | ν ≤ x} : Set P).toFinite.toFinset)
    ⟨ν, (Set.Finite.mem_toFinset _).mpr le_rfl⟩
  exact ⟨μ, fun ρ hμρ ↦ hm.le_of_ge ((Set.Finite.mem_toFinset _).mpr
    (((Set.Finite.mem_toFinset _).mp hm.prop).trans hμρ)) hμρ,
    (Set.Finite.mem_toFinset _).mp hm.prop⟩

/-- Zero-expanded free extension `AcAlg (CmPoset hilbertZeroLanguage A)`. -/
abbrev freeExtensionBo (A : Type w) [HilbertAlgebra A] [Bot A] : Type w :=
  AcAlg (@CmPoset hilbertZeroLanguage A (hilbertZeroStructure A))

/-- Canonical `brouwerianZeroLanguage.Structure` on `freeExtensionBo A` using `acBot`. -/
@[expose, instance_reducible]
noncomputable def freeExtensionBoStr (A : Type w) [HilbertAlgebra A] [Bot A] :
    brouwerianZeroLanguage.Structure (freeExtensionBo A) :=
  @brouwerianZeroStructure (freeExtensionBo A) AcAlg.instBrouwerianSemilattice (acBot _)

/-- Bundled `brouwerianZeroLanguage.Structure` on `freeExtensionBo A`. -/
noncomputable def freeExtensionBoBundled (A : Type w) [HilbertAlgebra A] [Bot A] :
    Bundled.{w} brouwerianZeroLanguage.Structure := ⟨freeExtensionBo A, freeExtensionBoStr A⟩

theorem freeExtensionBoBundled_def (A : Type w) [HilbertAlgebra A] [Bot A] :
    freeExtensionBoBundled A = ⟨freeExtensionBo A, freeExtensionBoStr A⟩ := by rfl

/-- When `A` is finite, `freeExtensionBoBundled A` belongs to `varBo`. -/
theorem freeExtensionBoBundled_mem_varBo (A : Type w) [HilbertAlgebra A] [Bot A] [Finite A] :
    freeExtensionBoBundled A ∈ varBo.{w} := by
  let _ := hilbertZeroStructure A; let _ := cmPoset_finite_of_finite hilbertZeroLanguage A
  let _ : Bot (freeExtensionBo A) := acBot _; let _ := freeExtensionBoStr A
  rw [freeExtensionBoBundled_def]
  exact (@mem_varBo_iff ⟨freeExtensionBo A, freeExtensionBoStr A⟩).mpr
    ⟨fun _ _ _ ↦ inf_assoc _ _ _, fun _ _ ↦ inf_comm _ _, fun _ ↦ inf_idem _,
      BrouwerianSemilattice.himp_self, BrouwerianSemilattice.inf_himp_eq_inf,
      BrouwerianSemilattice.inf_himp, fun C ↦
        (BrouwerianSemilattice.himp_eq_top_iff _ _).mpr (acBot_le_of_finite C)⟩

/-- Representation map `S_Ho : A → freeExtensionBo A` over `hilbertZeroLanguage`. -/
def cmMapS_ho (A : Type w) [HilbertAlgebra A] [Bot A] (a : A) : freeExtensionBo A :=
  let _ := hilbertZeroStructure A
  ⟨⟨cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm a,
    cmPoset_isAntichain_cmMapSSet hilbertZeroOneTerm a⟩⟩

theorem cmMapS_ho_def (A : Type w) [HilbertAlgebra A] [Bot A] (a : A) :
    cmMapS_ho A a =
      ⟨⟨@cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm A (hilbertZeroStructure A) a,
        @cmPoset_isAntichain_cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm A
          (hilbertZeroStructure A) a⟩⟩ := by rfl

@[simp] theorem mem_cmMapS_ho_iff {A : Type w} [HilbertAlgebra A] [Bot A] {a : A}
    {μ : @CmPoset hilbertZeroLanguage A (hilbertZeroStructure A)} :
    μ ∈ cmMapS_ho A a ↔
      μ ∈ @cmMapSSet hilbertZeroLanguage hilbertZeroOneTerm A (hilbertZeroStructure A) a :=
  by rfl

/-- Order isomorphism `CmPoset hilbertZeroLanguage A ≃o CmPoset hilbertLanguage A`. -/
def cmPosetZeroOrderIso (A : Type w) [HilbertAlgebra A] [Bot A] :
    @CmPoset hilbertZeroLanguage A (hilbertZeroStructure A) ≃o
      @CmPoset hilbertLanguage A (hilbertStructure A) :=
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  let e := (hilbertZeroFilterOrderIsoCongruence A).symm.trans (hilbertFilterOrderIsoCongruence A)
  ⟨⟨fun μ ↦ ⟨e μ.1, e.isCompletelyMeetIrred_iff.mpr μ.2⟩,
    fun ν ↦ ⟨e.symm ν.1, e.symm.isCompletelyMeetIrred_iff.mpr ν.2⟩,
    fun μ ↦ Subtype.ext (e.symm_apply_apply μ.1),
    fun ν ↦ Subtype.ext (e.apply_symm_apply ν.1)⟩, e.le_iff_le⟩

/-- Brouwerian semilattice isomorphism `AcAlg P₀ ≃[brouwerianLanguage] AcAlg P₁` induced by an
order isomorphism `e : P₀ ≃o P₁`. -/
noncomputable def acAlgEquivOfOrderIso {P₀ : Type w} {P₁ : Type w'}
    [PartialOrder P₀] [PartialOrder P₁] (e : P₀ ≃o P₁) :
    @Equiv brouwerianLanguage (AcAlg P₀) (AcAlg P₁)
      (acBrouwerianStr P₀) (acBrouwerianStr P₁) := by
  let _ := acBrouwerianStr P₀; let _ := acBrouwerianStr P₁
  let mapA := Order.Antichain.mapOrderIso e
  let f : AcAlg P₀ → AcAlg P₁ := fun C ↦ ⟨mapA C.toAntichain⟩
  let g : AcAlg P₁ → AcAlg P₀ := fun D ↦ ⟨mapA.symm D.toAntichain⟩
  have hgf : ∀ D, f (g D) = D := fun D ↦ AcAlg.ext (mapA.apply_symm_apply _)
  have hord : ∀ C₁ C₂, f C₁ ≤ f C₂ ↔ C₁ ≤ C₂ := fun C₁ C₂ ↦ by
    rw [AcAlg.le_iff_antichain, AcAlg.le_iff_antichain]; exact mapA.le_iff_le
  exact ⟨⟨f, g, fun C ↦ AcAlg.ext (mapA.symm_apply_apply _), hgf⟩, fun {_} fn xs ↦ by
    cases fn
    · exact AcAlg.ext (map_bot mapA)
    · exact AcAlg.ext (map_sup mapA _ _)
    · change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1); refine eq_of_forall_le_iff fun X ↦ ?_
      rw [← hgf X, BrouwerianSemilattice.le_himp_iff, hord,
        ← (AcAlg.ext (map_sup mapA _ _) : f (g X ⊓ xs 0) = f (g X) ⊓ f (xs 0)), hord,
        BrouwerianSemilattice.le_himp_iff], fun r _ ↦ isEmptyElim r⟩

private lemma filterOrderIso_principal {L : Language.{0, 0}} {A : Type w} [L.Structure A]
    [HilbertAlgebra A] (e : HilbertFilter A ≃o L.Congruence A)
    (he : ∀ F x y, e F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F) (a : A) :
    e (HilbertFilter.principal a) = Congruence.principal (L := L) (⊤ : A) a := by
  refine le_antisymm ?_ ?_
  · rw [← e.symm.map_rel_iff, e.symm_apply_apply, HilbertFilter.principal_le_iff]
    have h := (he _ (⊤ : A) a).mp (e.apply_symm_apply (Congruence.principal (L := L) (⊤ : A) a) ▸
      Congruence.self_principal (L := L) (⊤ : A) a)
    rw [HilbertAlgebra.top_himp] at h; exact h.1
  · rw [Congruence.principal_le_iff, he, HilbertAlgebra.top_himp, HilbertAlgebra.himp_top]
    exact ⟨HilbertFilter.self_mem_principal a, (HilbertFilter.principal a).top_mem⟩

private lemma acAlgEquiv_cmMapS_ho (A : Type w) [HilbertAlgebra A] [Bot A] (a : A) :
    acAlgEquivOfOrderIso (cmPosetZeroOrderIso A) (cmMapS_ho A a) = cmMapS A a := by
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  let e := (hilbertZeroFilterOrderIsoCongruence A).symm.trans (hilbertFilterOrderIsoCongruence A)
  have he_pri (x : A) :
      e (Congruence.principal (L := hilbertZeroLanguage) (oneVal hilbertZeroOneTerm A) x) =
        Congruence.principal (L := hilbertLanguage) (oneVal hilbertOneTerm A) x := by
    dsimp [e]; rw [oneVal_ho A, oneVal_hi A,
      ← filterOrderIso_principal (hilbertZeroFilterOrderIsoCongruence A)
        (fun F x y ↦ HilbertFilter.congruenceOrderIso_apply F x y) x,
      OrderIso.symm_apply_apply, filterOrderIso_principal (hilbertFilterOrderIsoCongruence A)
        hilbertFilterOrderIsoCongruence_rel x]
  have he_cov (μ : hilbertZeroLanguage.Congruence A) : e (cmCover μ) = cmCover (e μ) := by
    rw [cmCover_def, cmCover_def, map_sInf]; congr 1; ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨d, hd, hdc⟩ ↦ hdc ▸ e.lt_iff_lt.mpr hd,
      fun hc ↦ ⟨e.symm c, e.lt_iff_lt.mp (by simpa), e.apply_symm_apply c⟩⟩
  apply SetLike.ext; intro ν
  have hmem : ν ∈ acAlgEquivOfOrderIso (cmPosetZeroOrderIso A) (cmMapS_ho A a) ↔
      (cmPosetZeroOrderIso A).symm ν ∈ cmMapS_ho A a := Order.Antichain.mem_map_iff
  rw [hmem, mem_cmMapS_ho_iff, mem_cmMapSSet_iff, mem_cmMapS_iff, mem_cmMapSSet_iff]
  change e.symm ν.1 ⊔ Congruence.principal (oneVal hilbertZeroOneTerm A) a = cmCover (e.symm ν.1) ↔
    ν.1 ⊔ Congruence.principal (oneVal hilbertOneTerm A) a = cmCover ν.1
  rw [← e.apply_eq_iff_eq, map_sup, e.apply_symm_apply, he_pri a, he_cov, e.apply_symm_apply]

private lemma not_rel_bot_of_cmPoset_ho {A : Type w} [HilbertAlgebra A] [Bot A]
    (hzero : ∀ x : A, (⊥ : A) ⇨ x = ⊤)
    (μ : @CmPoset hilbertZeroLanguage A (hilbertZeroStructure A)) : ¬ μ.1 (⊤ : A) (⊥ : A) := by
  let _ := hilbertZeroStructure A; intro hrel
  have htop (x : A) : μ.1 x ⊤ := by
    have h1 := μ.1.fun_equiv (f := HilbertZeroOp.imp) (x := ![⊤, x]) (y := ![⊥, x]) fun i ↦ by
      fin_cases i; exacts [hrel, μ.1.refl x]
    change μ.1 (⊤ ⇨ x) (⊥ ⇨ x) at h1; rwa [HilbertAlgebra.top_himp, hzero x] at h1
  exact (lt_cmCover μ).ne_top (Congruence.ext fun x y ↦
    ⟨fun _ ↦ trivial, fun _ ↦ μ.1.trans (htop x) (μ.1.symm (htop y))⟩)

/-- Under `0 ⇨ x = 1`, `cmMapS_ho A ⊥` equals `(acBot _).bot`. -/
theorem cmMapS_ho_bot_eq {A : Type w} [HilbertAlgebra A] [Bot A]
    (hzero : ∀ x : A, (⊥ : A) ⇨ x = ⊤) : cmMapS_ho A ⊥ = (acBot _).bot := by
  let _ := hilbertZeroStructure A; apply SetLike.ext; intro μ
  rw [mem_cmMapS_ho_iff, mem_cmMapSSet_iff, mem_acBot_iff, oneVal_ho A]; constructor
  · intro hcov ν hμν; by_contra hnot
    have hpri : Congruence.principal (L := hilbertZeroLanguage) (⊤ : A) ⊥ ≤ ν.1 :=
      (le_sup_right.trans_eq hcov).trans (cmCover_le_of_lt (lt_of_le_not_ge hμν hnot))
    exact not_rel_bot_of_cmPoset_ho hzero ν (hpri (Congruence.self_principal _ _))
  · intro hmax; have hnot := not_rel_bot_of_cmPoset_ho hzero μ
    have hcov_bot : cmCover μ.1 (⊤ : A) (⊥ : A) := by
      by_contra hno
      obtain ⟨ν, hν⟩ := Congruence.exists_maximal_ge_not_rel (c₀ := cmCover μ.1) hno
      exact (Subtype.mk_lt_mk.mpr (lt_of_lt_of_le (lt_cmCover μ) hν.prop.1) :
        μ < ⟨ν, Congruence.isCompletelyMeetIrred_of_maximal_ge_not_rel hν⟩).not_ge
        (hmax (Subtype.mk_lt_mk.mpr (lt_of_lt_of_le (lt_cmCover μ) hν.prop.1)).le)
    exact le_antisymm (sup_le (lt_cmCover μ).le (Congruence.principal_le_iff.mpr hcov_bot))
      (cmCover_le_of_lt (Congruence.lt_sup_principal_of_not_rel hnot))

/-- Zero-expanded representation embedding `A ↪[hilbertZeroLanguage] freeExtensionBo A`. -/
noncomputable def cmMapSEmbedding_ho (A : Type w) [HilbertAlgebra A] [Bot A]
    (hzero : ∀ x : A, (⊥ : A) ⇨ x = ⊤) :
    @Embedding hilbertZeroLanguage A (freeExtensionBo A) (hilbertZeroStructure A)
      (@brouwerianZeroHilbertReductStr _ (freeExtensionBoStr A)) := by
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  let _ := freeExtensionBoStr A; let _ := brouwerianZeroHilbertReductStr (freeExtensionBo A)
  let _ := acBrouwerianStr (CmPoset hilbertZeroLanguage A)
  let _ := acBrouwerianStr (CmPoset hilbertLanguage A); let _ : Bot (freeExtensionBo A) := acBot _
  let Φ := acAlgEquivOfOrderIso (cmPosetZeroOrderIso A)
  have hinj : Function.Injective (cmMapS_ho A) := fun a b hab ↦
    cmMapS_injective A (by rw [← acAlgEquiv_cmMapS_ho A a, ← acAlgEquiv_cmMapS_ho A b, hab])
  refine ⟨⟨cmMapS_ho A, hinj⟩, fun {_} fn xs ↦ ?_, fun r _ ↦ isEmptyElim r⟩; cases fn
  · change cmMapS_ho A ⊤ = ⊤; apply Φ.injective; rw [acAlgEquiv_cmMapS_ho, cmMapS_top]
    exact (Φ.map_fun (BrouwerianOp.one : brouwerianLanguage.Functions 0) Fin.elim0).symm
  · change cmMapS_ho A ⊥ = (acBot _).bot; exact cmMapS_ho_bot_eq hzero
  · change cmMapS_ho A (xs 0 ⇨ xs 1) = cmMapS_ho A (xs 0) ⇨ cmMapS_ho A (xs 1)
    apply Φ.injective; rw [acAlgEquiv_cmMapS_ho, cmMapS_himp, ← acAlgEquiv_cmMapS_ho A (xs 0),
      ← acAlgEquiv_cmMapS_ho A (xs 1)]
    have h2 := Φ.map_fun BrouwerianOp.imp ![cmMapS_ho A (xs 0), cmMapS_ho A (xs 1)]
    rw [show (⇑Φ ∘ ![cmMapS_ho A (xs 0), cmMapS_ho A (xs 1)]) =
      ![Φ (cmMapS_ho A (xs 0)), Φ (cmMapS_ho A (xs 1))] from
      funext fun i ↦ by fin_cases i <;> rfl] at h2
    exact (h2 : Φ (_ ⇨ _) = Φ _ ⇨ Φ _).symm

@[simp] theorem cmMapSEmbedding_ho_apply {A : Type w} [HilbertAlgebra A] [Bot A]
    (hzero : ∀ x : A, (⊥ : A) ⇨ x = ⊤) (a : A) :
    cmMapSEmbedding_ho A hzero a = cmMapS_ho A a := by rfl

/-- Zero-expanded **Lemma `lem:min-ext`** for `Ho` / `Bo`. -/
theorem lem_min_ext_zero (A : Type w) [HilbertAlgebra A] [Bot A] [Finite A]
    (hzero : ∀ x : A, (⊥ : A) ⇨ x = ⊤) :
    freeExtensionBoBundled A ∈ varBo.{w} ∧
    Nonempty (@Congruence hilbertZeroLanguage A (hilbertZeroStructure A) ≃o
      @Congruence brouwerianZeroLanguage (freeExtensionBo A) (freeExtensionBoStr A)) ∧
    ∀ (C : Bundled.{w'} brouwerianZeroLanguage.Structure), C ∈ varBo.{w'} →
      ∀ φ : @Embedding hilbertZeroLanguage A (brouwerianZeroToHilbertZero C)
          (hilbertZeroStructure A) (brouwerianZeroToHilbertZero C).str,
        ∃! φBar : @Embedding brouwerianZeroLanguage (freeExtensionBo A) C
            (freeExtensionBoStr A) C.str,
          ∀ a : A, φBar (cmMapS_ho A a) = φ a := by
  let _ := hilbertZeroStructure A; let _ := hilbertStructure A
  let _ := freeExtensionBoStr A; let _ : Bot (freeExtensionBo A) := acBot _
  let _ := acBrouwerianStr (CmPoset hilbertZeroLanguage A)
  let _ := acBrouwerianStr (CmPoset hilbertLanguage A)
  let Φ := acAlgEquivOfOrderIso (cmPosetZeroOrderIso A)
  have hcon : Nonempty (@Congruence hilbertZeroLanguage A (hilbertZeroStructure A) ≃o
      @Congruence brouwerianZeroLanguage (freeExtensionBo A) (freeExtensionBoStr A)) :=
    ⟨((hilbertZeroFilterOrderIsoCongruence A).symm.trans (hilbertFilterOrderIsoCongruence A)).trans
      ((lem_min_ext.{w, 0} A).2.1.some.trans (Φ.symm.congruenceOrderIso.trans
        ((brouwerianFilterOrderIsoCongruence (freeExtensionBo A)).symm.trans
          (brouwerianZeroFilterOrderIsoCongruence (freeExtensionBo A)))))⟩
  refine ⟨freeExtensionBoBundled_mem_varBo A, hcon, fun C hC φ ↦ ?_⟩
  rcases C with ⟨C, cstr⟩
  obtain ⟨instC, instBotC, rfl⟩ := exists_brouwerianZeroStr cstr (mem_varBo_iff.mp hC)
  let _ := instC; let _ := instBotC; let _ := brouwerianZeroStructure C
  let _ := brouwerianStructure C
  let _ : HilbertAlgebra C := BrouwerianSemilattice.toHilbertAlgebra
  let _ := hilbertStructure C; let _ := @hilbertZeroStructure C _ instBotC
  let heq := brouwerianZeroHilbertReductStr_eq_hilbertZeroStructure C
  let φ0 : @Embedding hilbertZeroLanguage A C (hilbertZeroStructure A)
      (@hilbertZeroStructure C BrouwerianSemilattice.toHilbertAlgebra instBotC) := heq ▸ φ
  let φ_hi : @Embedding hilbertLanguage A C (hilbertStructure A)
      (@hilbertStructure C BrouwerianSemilattice.toHilbertAlgebra) :=
    ⟨φ0.toEmbedding, fun {_} fn xs ↦ by
      cases fn; exacts [φ0.map_fun HilbertZeroOp.one xs, φ0.map_fun HilbertZeroOp.imp xs],
      fun r _ ↦ isEmptyElim r⟩
  let φ_br := (lem_min_ext_lift φ_hi).comp Φ.toEmbedding
  have hbot : φ_br (acBot _).bot = ⊥ := by
    rw [← cmMapS_ho_bot_eq hzero]; change (lem_min_ext_lift φ_hi) (Φ (cmMapS_ho A ⊥)) = ⊥
    rw [acAlgEquiv_cmMapS_ho, lem_min_ext_lift_comp]
    exact φ0.map_fun (HilbertZeroOp.zero : hilbertZeroLanguage.Functions 0) Fin.elim0
  let φBar : @Embedding brouwerianZeroLanguage (freeExtensionBo A) C
      (freeExtensionBoStr A) (brouwerianZeroStructure C) :=
    ⟨φ_br.toEmbedding, fun {_} fn xs ↦ by
      cases fn; exacts [φ_br.map_fun BrouwerianOp.one xs, hbot,
        φ_br.map_fun BrouwerianOp.inf xs, φ_br.map_fun BrouwerianOp.imp xs],
      fun r _ ↦ isEmptyElim r⟩
  refine ⟨φBar, fun a ↦ ?_, fun ψ hψ ↦ Embedding.ext fun K ↦ ?_⟩
  · have hcomp : φBar (cmMapS_ho A a) = φ0 a := by
      change (lem_min_ext_lift φ_hi) (Φ (cmMapS_ho A a)) = φ_hi a
      rw [acAlgEquiv_cmMapS_ho, lem_min_ext_lift_comp]
    cases heq; exact hcomp
  · let ψ_hm : @Hom brouwerianZeroLanguage (freeExtensionBo A) C
        (freeExtensionBoStr A) (brouwerianZeroStructure C) := ψ.toHom
    let ψ0 : @Hom brouwerianLanguage (freeExtensionBo A) C
        (acBrouwerianStr _) (brouwerianStructure C) :=
      ⟨ψ_hm, fun {_} fn xs ↦ by
        cases fn; exacts [ψ_hm.map_fun BrouwerianZeroOp.one xs,
          ψ_hm.map_fun BrouwerianZeroOp.inf xs, ψ_hm.map_fun BrouwerianZeroOp.imp xs],
       fun r _ ↦ isEmptyElim r⟩
    have huniq := lem_min_ext_lift_unique φ_hi (ψ0.comp Φ.symm.toHom) fun a ↦ by
      change ψ (Φ.symm (cmMapS A a)) = φ0 a
      rw [← acAlgEquiv_cmMapS_ho A a, Φ.symm_apply_apply]; have ha := hψ a; cases heq; exact ha
    have hK := DFunLike.congr_fun huniq (Φ K)
    change ψ (Φ.symm (Φ K)) = lem_min_ext_lift φ_hi (Φ K) at hK; rwa [Φ.symm_apply_apply] at hK

/-- Uniqueness up to `brouwerianZeroLanguage`-isomorphism in `lem_min_ext_zero`. -/
theorem lem_min_ext_zero_uniqueness (A : Type w) [HilbertAlgebra A] [Bot A] [Finite A]
    (hzero : ∀ x : A, (⊥ : A) ⇨ x = ⊤)
    (B : Bundled.{w} brouwerianZeroLanguage.Structure) (hB : B ∈ varBo.{w})
    (ι : @Embedding hilbertZeroLanguage A (brouwerianZeroToHilbertZero B)
      (hilbertZeroStructure A) (brouwerianZeroToHilbertZero B).str)
    (huniv : ∀ (C : Bundled.{w} brouwerianZeroLanguage.Structure), C ∈ varBo.{w} →
      ∀ φ : @Embedding hilbertZeroLanguage A (brouwerianZeroToHilbertZero C)
          (hilbertZeroStructure A) (brouwerianZeroToHilbertZero C).str,
        ∃! φBar : @Embedding brouwerianZeroLanguage B C B.str C.str, ∀ a : A, φBar (ι a) = φ a) :
    Nonempty (B ≃[brouwerianZeroLanguage] freeExtensionBoBundled A) :=
  let _ := hilbertZeroStructure A; let _ := freeExtensionBoStr A
  let _ : Bot (freeExtensionBo A) := acBot _
  universal_ext_uniqueness_reduct (@brouwerianZeroHilbertReductStr)
    (hilbertZeroStructure A) B (freeExtensionBoBundled A)
    hB (freeExtensionBoBundled_mem_varBo A) (freeExtensionBoBundled_def A)
    (brouwerianZeroHilbertReductStr _) rfl (cmMapSEmbedding_ho A hzero) ι
    (lem_min_ext_zero.{w, w} A hzero).2.2 huniv

/-- For finite `A ∈ varHo` and `W ⊆ varBo`, `A ∈ S(W^→)` iff `freeExtensionBoBundled A ∈ S(W)`. -/
theorem mem_classS_reduct_zero_iff_freeExtensionBo
    {W : Set (Bundled.{w} brouwerianZeroLanguage.Structure)} (hW : W ⊆ varBo.{w})
    (A : Type w) [HilbertAlgebra A] [Bot A] [Finite A] (hzero : ∀ x : A, (⊥ : A) ⇨ x = ⊤) :
    @Bundled.of hilbertZeroLanguage.Structure A (hilbertZeroStructure A) ∈
        classS (brouwerianZeroToHilbertZero '' W) ↔
      freeExtensionBoBundled A ∈ classS W :=
  let _ := hilbertZeroStructure A; let _ := freeExtensionBoStr A
  let _ : Bot (freeExtensionBo A) := acBot _
  mem_classS_reduct_iff_of hW brouwerianZeroToHilbertZero (@brouwerianZeroHilbertReductStr)
    (funext brouwerianZeroToHilbertZero_def) (fun e _ f xs ↦ by
      cases f; exacts [e.map_fun BrouwerianZeroOp.one xs,
        e.map_fun BrouwerianZeroOp.zero xs, e.map_fun BrouwerianZeroOp.imp xs])
    (hilbertZeroStructure A) (freeExtensionBoBundled A) (freeExtensionBoBundled_def A)
    (brouwerianZeroHilbertReductStr _) rfl (cmMapSEmbedding_ho A hzero)
    (lem_min_ext_zero.{w, w} A hzero).2.2

end FreeExtension


end Papers.arxiv_2607_18852
