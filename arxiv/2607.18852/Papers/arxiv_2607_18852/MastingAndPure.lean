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
public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Masting, Local Finiteness, Prime Filters, and Pure Hilbert Algebras (`arXiv:2607.18852v1`)

Formalizes Sections 3 and 3.1 (plus local finiteness from Section 8.3) of Kowalski and
Słomczyńska, *A generic construction of free algebras in varieties of Hilbert algebras and
Brouwerian semilattices* (`arXiv:2607.18852v1`), over canonical `Mathlib` and `PaperLib` carriers
under standard Lean axioms.

## Main declarations

- `isFregean_varHi`, `isFregean_varBr`, `isFregean_varHo`, `isFregean_varBo`,
  `hasEDPC_varHi`, `hasEDPC_varBr`: congruence orderability, $1$-regularity, Fregeanity,
  subtractivity, and EDPC.
- `Masting`, `isSubdirectlyIrreducible_masting_hilbert`, `exists_masting_equiv_of_si_hilbert`,
  `exists_masting_equiv_of_si_brouwerian`: masting $\mathbf{A}^\oplus$ and `thm:Hi-si`.
- `isLocallyFiniteClass_of_isFregean_subuniverse`, `isLocallyFiniteClass_varHi`,
  `isLocallyFiniteClass_varBr`, `isLocallyFiniteClass_varHo`, `isLocallyFiniteClass_varBo`.
- `exists_cm_mem_filter_not_mem_hilbert`, `exists_cm_filter_subset_not_mem_hilbert`,
  `not_primeFilter_multi_varHi`, `not_primeFilter_multi_varBr`: `thm:PrimeFilter` repairs and
  counterexamples on `Order.ThreeVHilbert` and `Bool × Bool`.
- `PureHilbert`, `varPureHi`, `thm_pure_base`, `not_surjective_brouwerianToHilbert_varPureHi`.

## Source correspondence & errata

Sections 3, 3.1, and `[Slo12]` Thm 4.1 in `arXiv:2607.18852v1`.
See `Papers/arxiv-2607.18852/README.md` (`## Formalization Notes`) regarding `thm:PrimeFilter`.
-/

public section

universe u v w

open CategoryTheory (Bundled)
open FirstOrder (Language)
open FirstOrder.Language
open scoped FirstOrder

namespace Papers.arxiv_2607_18852

open Order (HilbertAlgebra BrouwerianSemilattice HilbertFilter HilbertCongruence ThreeVHilbert)

/-! ### 1. Orderability, 1-Regularity, Fregeanity, and EDPC -/

section FregeanAndEDPC

private lemma structure_ext {L : Language.{u, v}} {A : Type w} [L.IsAlgebraic]
    {s₁ s₂ : L.Structure A} (h : ∀ {n} (f : L.Functions n) x, s₁.funMap f x = s₂.funMap f x) :
    s₁ = s₂ := by
  cases s₁; cases s₂; congr <;> [funext n f x; funext n r]; exacts [h f x, isEmptyElim r]

private lemma exists_hilbertStr {M : Type*} (s : hilbertLanguage.Structure M)
    (h : @IsHilbertStructure M s) : ∃ inst : HilbertAlgebra M, @hilbertStructure M inst = s :=
  ⟨@hilbertAlgebraOfStructure M s h, @hilbertStructure_hilbertAlgebraOfStructure M s h⟩
private lemma exists_brouwerianStr {M : Type*} (s : brouwerianLanguage.Structure M)
    (h : @IsBrouwerianStructure M s) :
    ∃ inst : BrouwerianSemilattice M, @brouwerianStructure M inst = s :=
  ⟨@brouwerianSemilatticeOfStructure M s h,
    @brouwerianStructure_brouwerianSemilatticeOfStructure M s h⟩
private lemma exists_hilbertZeroStr {A : Type*} (s : hilbertZeroLanguage.Structure A)
    (h : @IsHilbertZeroStructure A s) :
    ∃ (inst : HilbertAlgebra A) (instB : Bot A), @hilbertZeroStructure A inst instB = s :=
  ⟨@hilbertZeroAlgebraOfStructure A s h, @hilbertZeroBotOfStructure A s,
    @structure_ext _ A _ _ s fun {n} f x ↦ match n, f with
      | 0, .one | 0, .zero => congrArg (s.funMap _) (Subsingleton.elim _ _)
      | 2, .imp => congrArg (s.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)⟩
private lemma exists_brouwerianZeroStr {B : Type*} (s : brouwerianZeroLanguage.Structure B)
    (h : @IsBrouwerianZeroStructure B s) :
    ∃ (inst : BrouwerianSemilattice B) (instB : Bot B),
      @brouwerianZeroStructure B inst instB = s :=
  ⟨@brouwerianZeroSemilatticeOfStructure B s h, @brouwerianZeroBotOfStructure B s,
    @structure_ext _ B _ _ s fun {n} f x ↦ match n, f with
      | 0, .one | 0, .zero => congrArg (s.funMap _) (Subsingleton.elim _ _)
      | 2, .inf | 2, .imp => congrArg (s.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)⟩

private lemma brouwerian_inf_cong {B : Type*} [BrouwerianSemilattice B]
    (c : @HilbertCongruence B BrouwerianSemilattice.toHilbertAlgebra)
    {x y : Fin 2 → B} (h : ∀ i, c (x i) (y i)) : c (x 0 ⊓ x 1) (y 0 ⊓ y 1) := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  have hstep (u₁ u₂ v₁ v₂ : B) (hu : c (u₁ ⇨ u₂) ⊤) (hv : c (v₁ ⇨ v₂) ⊤) :
      c ((u₁ ⊓ v₁) ⇨ (u₂ ⊓ v₂)) ⊤ := by
    have hl {p q : B} (hpq : p ≤ q) : HilbertAlgebra.hilbertLe p q :=
      (HilbertAlgebra.hilbertLe_iff _ _).mpr
        ((BrouwerianSemilattice.le_iff_himp_eq_top _ _).mp hpq)
    have h12 : ((u₁ ⊓ v₁) ⇨ u₂) ⊓ ((u₁ ⊓ v₁) ⇨ v₂) ∈ c.toFilter := HilbertFilter.inf_mem
      c.toFilter (c.toFilter.mem_of_hilbertLe (HilbertAlgebra.himp_anti_left (hl inf_le_left) u₂)
        (c.mem_toFilter.mpr hu)) (c.toFilter.mem_of_hilbertLe
          (HilbertAlgebra.himp_anti_left (hl inf_le_right) v₂) (c.mem_toFilter.mpr hv))
    exact c.mem_toFilter.mp (by rwa [← BrouwerianSemilattice.himp_inf_distrib] at h12)
  have hx := (c.rel_iff_himp_top (x 0) (y 0)).mp (h 0)
  have hy := (c.rel_iff_himp_top (x 1) (y 1)).mp (h 1)
  exact (c.rel_iff_himp_top _ _).mpr ⟨hstep _ _ _ _ hx.1 hy.1, hstep _ _ _ _ hx.2 hy.2⟩

private def filterOrderIsoOf {L : Language.{u, v}} {A : Type w} [L.Structure A] [HilbertAlgebra A]
    (imp : L.Functions 2) (himp : ∀ x y : A, Structure.funMap imp ![x, y] = x ⇨ y)
    (h1 : ∀ (c : HilbertCongruence A) {n} (f : L.Functions n) {x y : Fin n → A},
      (∀ i, c (x i) (y i)) → c (Structure.funMap f x) (Structure.funMap f y)) :
    HilbertFilter A ≃o L.Congruence A :=
  (HilbertFilter.congruenceOrderIso A).trans ⟨⟨fun c ↦ ⟨c.toSetoid, fun {_} f {_ _} h ↦ h1 c f h⟩,
    fun (c : L.Congruence A) ↦ ⟨c.toSetoid, fun hx hy ↦ by
      rw [← himp _ _, ← himp _ _]; exact c.fun_equiv (f := imp)
        (x := ![_, _]) (y := ![_, _]) fun i ↦ by fin_cases i <;> assumption⟩,
    fun _ ↦ HilbertCongruence.ext fun _ _ ↦ Iff.rfl,
    fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl⟩, Iff.rfl⟩

private def localBrouwerianFilterOrderIsoCongruence (B : Type*) [BrouwerianSemilattice B] :
    @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra ≃o
      @Congruence brouwerianLanguage B (brouwerianStructure B) :=
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianStructure B
  filterOrderIsoOf BrouwerianOp.imp (fun _ _ ↦ rfl) fun c {_} f {_ _} h ↦ by
    cases f <;> [exact c.refl ⊤; exact brouwerian_inf_cong c h; exact c.himp_equiv (h 0) (h 1)]
private def hilbertZeroFilterOrderIsoCongruence (A : Type*) [HilbertAlgebra A] [Bot A] :
    HilbertFilter A ≃o @Congruence hilbertZeroLanguage A (hilbertZeroStructure A) :=
  let _ := hilbertZeroStructure A; filterOrderIsoOf HilbertZeroOp.imp (fun _ _ ↦ rfl)
    fun c {_} f {_ _} h ↦ by
      cases f <;> [exact c.refl ⊤; exact c.refl ⊥; exact c.himp_equiv (h 0) (h 1)]
private def brouwerianZeroFilterOrderIsoCongruence (B : Type*) [BrouwerianSemilattice B] [Bot B] :
    @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra ≃o
      @Congruence brouwerianZeroLanguage B (brouwerianZeroStructure B) :=
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianZeroStructure B; filterOrderIsoOf BrouwerianZeroOp.imp (fun _ _ ↦ rfl)
    fun c {_} f {_ _} h ↦ by cases f <;> [exact c.refl ⊤; exact c.refl ⊥;
      exact brouwerian_inf_cong c h; exact c.himp_equiv (h 0) (h 1)]

section FilterIso
variable {L : Language.{u, v}} {A : Type w} [L.Structure A] [HilbertAlgebra A]
  (e : HilbertFilter A ≃o L.Congruence A) (he : ∀ F x y, e F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F)
include e he
private lemma filterIso_symm_mem_iff (θ : L.Congruence A) (x : A) : x ∈ e.symm θ ↔ θ ⊤ x := by
  have h1 := he (e.symm θ) ⊤ x
  rw [e.apply_symm_apply, HilbertAlgebra.top_himp, HilbertAlgebra.himp_top] at h1
  exact ⟨fun hx ↦ h1.mpr ⟨hx, (e.symm θ).top_mem⟩, fun hθ ↦ (h1.mp hθ).1⟩
private lemma filterIso_principal (one : L.Term Empty) (hone : oneVal one A = (⊤ : A)) (a : A) :
    e (HilbertFilter.principal a) = Congruence.principal (L := L) (oneVal one A) a :=
  le_antisymm (by rw [← e.symm.map_rel_iff, e.symm_apply_apply, HilbertFilter.principal_le_iff,
      filterIso_symm_mem_iff e he, ← hone]; exact Congruence.self_principal _ a)
    (by rw [Congruence.principal_le_iff, he, hone, HilbertAlgebra.top_himp,
        HilbertAlgebra.himp_top]; exact ⟨HilbertFilter.self_mem_principal a,
          (HilbertFilter.principal a).top_mem⟩)
private lemma filterIso_congLe_iff (one : L.Term Empty) (hone : oneVal one A = (⊤ : A))
    (a b : A) : congLe L one a b ↔ a ⇨ b = ⊤ := by
  rw [congLe_iff, ← filterIso_principal e he one hone a, ← filterIso_principal e he one hone b,
    e.le_iff_le, HilbertFilter.principal_le_iff, HilbertFilter.mem_principal]
private lemma filterIso_isFregeanOn (one : L.Term Empty) (hone : oneVal one A = (⊤ : A)) :
    IsFregeanOn L one A :=
  ⟨fun θ₁ θ₂ h1 ↦ e.symm.injective (HilbertFilter.ext fun x ↦ by
    rw [filterIso_symm_mem_iff e he, filterIso_symm_mem_iff e he, ← hone]; exact h1 x),
   fun a b hab ↦ HilbertAlgebra.eq_of_himp_eq_top
     ((filterIso_congLe_iff e he one hone a b).mp (by rw [congLe_iff, hab]))
     ((filterIso_congLe_iff e he one hone b a).mp (by rw [congLe_iff, hab]))⟩
private lemma filterIso_principal_rel_iff (a b c d : A) :
    Congruence.principal (L := L) a b c d ↔
      (a ⇨ b) ⇨ ((b ⇨ a) ⇨ (c ⇨ d)) = ⊤ ∧ (a ⇨ b) ⇨ ((b ⇨ a) ⇨ (d ⇨ c)) = ⊤ := by
  have hsymm : e.symm (Congruence.principal (L := L) a b) =
      HilbertFilter.principal (a ⇨ b) ⊔ HilbertFilter.principal (b ⇨ a) := le_antisymm
    (by rw [← e.map_rel_iff, e.apply_symm_apply, Congruence.principal_le_iff, he]
        exact ⟨IsConcreteLE.le_iff.mp le_sup_left (HilbertFilter.self_mem_principal _),
          IsConcreteLE.le_iff.mp le_sup_right (HilbertFilter.self_mem_principal _)⟩)
    (sup_le (HilbertFilter.principal_le_iff.mpr
        ((he _ a b).mp (e.apply_symm_apply _ ▸ Congruence.self_principal a b)).1)
      (HilbertFilter.principal_le_iff.mpr
        ((he _ a b).mp (e.apply_symm_apply _ ▸ Congruence.self_principal a b)).2))
  have h1 := he (e.symm (Congruence.principal (L := L) a b)) c d
  rw [e.apply_symm_apply, hsymm, HilbertFilter.mem_sup_principal, HilbertFilter.mem_sup_principal,
    HilbertFilter.mem_principal, HilbertFilter.mem_principal] at h1; exact h1
end FilterIso

private lemma filterIso_si_and_op {L₁ L₂ : Language.{0, 0}} (one₁ : L₁.Term Empty)
    (one₂ : L₂.Term Empty) {D : Type w} (s₁ : L₁.Structure D) (s₂ : L₂.Structure D)
    [HilbertAlgebra D] (h1 : @oneVal L₁ one₁ D s₁ = ⊤) (h2 : @oneVal L₂ one₂ D s₂ = ⊤)
    (e₁ : HilbertFilter D ≃o @Congruence L₁ D s₁)
    (he₁ : ∀ F x y, e₁ F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F)
    (e₂ : HilbertFilter D ≃o @Congruence L₂ D s₂)
    (he₂ : ∀ F x y, e₂ F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F)
    (hSI : @IsSubdirectlyIrreducible L₁ D s₁) {op : D} (hop : @IsOpremum L₁ one₁ D s₁ op) :
    @IsSubdirectlyIrreducible L₂ D s₂ ∧ @IsOpremum L₂ one₂ D s₂ op := by
  let e := e₁.symm.trans e₂
  refine ⟨by rw [isSubdirectlyIrreducible_iff, ← map_bot e, e.isCompletelyMeetIrred_iff]; exact
    isSubdirectlyIrreducible_iff.mp hSI, ?_⟩
  rw [isOpremum_iff] at hop ⊢; refine ⟨by rw [h2, ← h1]; exact hop.1, fun x hx ↦ ?_⟩
  rw [@filterIso_congLe_iff L₂ D s₂ _ e₂ he₂ one₂ h2,
    ← @filterIso_congLe_iff L₁ D s₁ _ e₁ he₁ one₁ h1]; exact hop.2 x (by rwa [h1, ← h2])

private lemma oneVal_hi (A : Type w) [HilbertAlgebra A] :
    @oneVal hilbertLanguage hilbertOneTerm A (hilbertStructure A) = ⊤ :=
  let _ := hilbertStructure A; (oneVal_def _ _).trans (realize_hilbertOneTerm _)
private lemma oneVal_br (B : Type w) [BrouwerianSemilattice B] :
    @oneVal brouwerianLanguage brouwerianOneTerm B (brouwerianStructure B) = ⊤ :=
  let _ := brouwerianStructure B; (oneVal_def _ _).trans (realize_brouwerianOneTerm _)
private lemma oneVal_ho (A : Type w) [HilbertAlgebra A] [Bot A] :
    @oneVal hilbertZeroLanguage hilbertZeroOneTerm A (hilbertZeroStructure A) = ⊤ :=
  let _ := hilbertZeroStructure A; (oneVal_def _ _).trans (realize_hilbertZeroOneTerm _)
private lemma oneVal_bo (B : Type w) [BrouwerianSemilattice B] [Bot B] :
    @oneVal brouwerianZeroLanguage brouwerianZeroOneTerm B (brouwerianZeroStructure B) = ⊤ :=
  let _ := brouwerianZeroStructure B; (oneVal_def _ _).trans (realize_brouwerianZeroOneTerm _)

private lemma isFregeanOn_hilbertAlgebra (A : Type w) [HilbertAlgebra A] :
    @IsFregeanOn hilbertLanguage hilbertOneTerm A (hilbertStructure A) :=
  let _ := hilbertStructure A; filterIso_isFregeanOn (hilbertFilterOrderIsoCongruence A)
    hilbertFilterOrderIsoCongruence_rel hilbertOneTerm (oneVal_hi A)
/-- Congruence orderability for any `HilbertAlgebra A` under `hilbertStructure A`. -/
theorem isCongruenceOrderableOn_hilbertAlgebra (A : Type w) [HilbertAlgebra A] :
    @IsCongruenceOrderableOn hilbertLanguage hilbertOneTerm A (hilbertStructure A) :=
  let _ := hilbertStructure A; (isFregeanOn_hilbertAlgebra A).isCongruenceOrderableOn
/-- Congruence $1$-regularity for any `HilbertAlgebra A` under `hilbertStructure A`. -/
theorem isOneRegularOn_hilbertAlgebra (A : Type w) [HilbertAlgebra A] :
    @IsOneRegularOn hilbertLanguage hilbertOneTerm A (hilbertStructure A) :=
  let _ := hilbertStructure A; (isFregeanOn_hilbertAlgebra A).isOneRegularOn
/-- Congruence order characterization `congLe ↔ x ⇨ y = ⊤` on any `HilbertAlgebra A`. -/
theorem congLe_hilbertAlgebra_iff {A : Type w} [HilbertAlgebra A] (a b : A) :
    @congLe hilbertLanguage hilbertOneTerm A (hilbertStructure A) a b ↔ a ⇨ b = ⊤ :=
  let _ := hilbertStructure A; filterIso_congLe_iff (hilbertFilterOrderIsoCongruence A)
    hilbertFilterOrderIsoCongruence_rel hilbertOneTerm (oneVal_hi A) a b
/-- Congruence order characterization `congLe ↔ a ≤ b` on any `BrouwerianSemilattice B`. -/
theorem congLe_brouwerianSemilattice_iff {B : Type w} [BrouwerianSemilattice B] (a b : B) :
    @congLe brouwerianLanguage brouwerianOneTerm B (brouwerianStructure B) a b ↔ a ≤ b := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianStructure B
  rw [filterIso_congLe_iff (localBrouwerianFilterOrderIsoCongruence B)
    (fun F x y ↦ @HilbertFilter.congruenceOrderIso_apply B _ F x y) brouwerianOneTerm
    (oneVal_br B) a b]; exact BrouwerianSemilattice.himp_eq_top_iff a b

/-- The variety `varHi` of Hilbert algebras is Fregean with respect to `hilbertOneTerm`. -/
theorem isFregean_varHi : IsFregean hilbertLanguage hilbertOneTerm varHi.{w} := by
  rintro ⟨M, mstr⟩ hM; obtain ⟨instH, rfl⟩ := exists_hilbertStr mstr (mem_varHi_iff.mp hM)
  exact @isFregeanOn_hilbertAlgebra M instH
/-- `varHi` is congruence orderable. -/
theorem isCongruenceOrderable_varHi :
    IsCongruenceOrderable hilbertLanguage hilbertOneTerm varHi.{w} :=
  isFregean_varHi.isCongruenceOrderable
/-- `varHi` is congruence $1$-regular. -/
theorem isOneRegular_varHi : IsOneRegular hilbertLanguage hilbertOneTerm varHi.{w} :=
  isFregean_varHi.isOneRegular
/-- The variety `varBr` of Brouwerian semilattices is Fregean. -/
theorem isFregean_varBr : IsFregean brouwerianLanguage brouwerianOneTerm varBr.{w} := by
  rintro ⟨M, mstr⟩ hM; obtain ⟨instB, rfl⟩ := exists_brouwerianStr mstr (mem_varBr_iff.mp hM)
  let _ : HilbertAlgebra M := @BrouwerianSemilattice.toHilbertAlgebra M instB
  let _ := @brouwerianStructure M instB
  exact filterIso_isFregeanOn (localBrouwerianFilterOrderIsoCongruence M) (fun F x y ↦
    @HilbertFilter.congruenceOrderIso_apply M _ F x y) brouwerianOneTerm (oneVal_br M)
/-- `varBr` is congruence orderable. -/
theorem isCongruenceOrderable_varBr :
    IsCongruenceOrderable brouwerianLanguage brouwerianOneTerm varBr.{w} :=
  isFregean_varBr.isCongruenceOrderable
/-- `varBr` is congruence $1$-regular. -/
theorem isOneRegular_varBr : IsOneRegular brouwerianLanguage brouwerianOneTerm varBr.{w} :=
  isFregean_varBr.isOneRegular
/-- The variety `varHo` of bounded Hilbert algebras is Fregean. -/
theorem isFregean_varHo : IsFregean hilbertZeroLanguage hilbertZeroOneTerm varHo.{w} := by
  rintro ⟨M, mstr⟩ hM
  obtain ⟨instH, instBot, rfl⟩ := exists_hilbertZeroStr mstr (mem_varHo_iff.mp hM)
  let _ := @hilbertZeroStructure M instH instBot
  exact filterIso_isFregeanOn (hilbertZeroFilterOrderIsoCongruence M) (fun F x y ↦
    HilbertFilter.congruenceOrderIso_apply F x y) hilbertZeroOneTerm (oneVal_ho M)
/-- `varHo` is congruence orderable. -/
theorem isCongruenceOrderable_varHo :
    IsCongruenceOrderable hilbertZeroLanguage hilbertZeroOneTerm varHo.{w} :=
  isFregean_varHo.isCongruenceOrderable
/-- `varHo` is congruence $1$-regular. -/
theorem isOneRegular_varHo : IsOneRegular hilbertZeroLanguage hilbertZeroOneTerm varHo.{w} :=
  isFregean_varHo.isOneRegular
/-- The variety `varBo` of bounded Brouwerian semilattices is Fregean. -/
theorem isFregean_varBo : IsFregean brouwerianZeroLanguage brouwerianZeroOneTerm varBo.{w} := by
  rintro ⟨M, mstr⟩ hM
  obtain ⟨instB, instBot, rfl⟩ := exists_brouwerianZeroStr mstr (mem_varBo_iff.mp hM)
  let _ : HilbertAlgebra M := @BrouwerianSemilattice.toHilbertAlgebra M instB
  let _ := @brouwerianZeroStructure M instB instBot
  exact filterIso_isFregeanOn (brouwerianZeroFilterOrderIsoCongruence M) (fun F x y ↦
    @HilbertFilter.congruenceOrderIso_apply M _ F x y) brouwerianZeroOneTerm (oneVal_bo M)
/-- `varBo` is congruence orderable. -/
theorem isCongruenceOrderable_varBo :
    IsCongruenceOrderable brouwerianZeroLanguage brouwerianZeroOneTerm varBo.{w} :=
  isFregean_varBo.isCongruenceOrderable
/-- `varBo` is congruence $1$-regular. -/
theorem isOneRegular_varBo :
    IsOneRegular brouwerianZeroLanguage brouwerianZeroOneTerm varBo.{w} :=
  isFregean_varBo.isOneRegular

/-- `varHi` is subtractive via `s(x, y) := x → y`. -/
theorem isSubtractive_varHi : IsPointedSubtractive hilbertLanguage hilbertOneTerm varHi.{w} := by
  refine ⟨hilbertImpTerm (Term.var 0) (Term.var 1), fun ⟨M, mstr⟩ hM ↦ ?_⟩
  obtain ⟨instH, rfl⟩ := exists_hilbertStr mstr (mem_varHi_iff.mp hM)
  let _ := @hilbertStructure M instH; rw [isPointedSubtractiveTermOn_iff]
  exact ⟨fun _ ↦ by simp [HilbertAlgebra.himp_self, oneVal_def],
    fun _ ↦ by simp [HilbertAlgebra.top_himp, oneVal_def]⟩
/-- `varBr` is subtractive via `s(x, y) := x → y`. -/
theorem isSubtractive_varBr :
    IsPointedSubtractive brouwerianLanguage brouwerianOneTerm varBr.{w} := by
  refine ⟨brouwerianImpTerm (Term.var 0) (Term.var 1), fun ⟨M, mstr⟩ hM ↦ ?_⟩
  obtain ⟨instB, rfl⟩ := exists_brouwerianStr mstr (mem_varBr_iff.mp hM)
  let _ := @brouwerianStructure M instB; rw [isPointedSubtractiveTermOn_iff]
  exact ⟨fun _ ↦ by simp [BrouwerianSemilattice.himp_self, oneVal_def],
    fun _ ↦ by simp [BrouwerianSemilattice.top_himp, oneVal_def]⟩

private def edpcTerms {L : Language.{0, 0}}
    (imp : L.Term (Fin 4) → L.Term (Fin 4) → L.Term (Fin 4)) : Fin 2 → L.Term (Fin 4)
  | 0 => imp (imp (.var 0) (.var 1)) (imp (imp (.var 1) (.var 0)) (imp (.var 2) (.var 3)))
  | 1 => imp (imp (.var 0) (.var 1)) (imp (imp (.var 1) (.var 0)) (imp (.var 3) (.var 2)))

/-- `varHi` has equationally definable principal congruences (`EDPC`). -/
theorem hasEDPC_varHi : HasEDPC varHi.{w} := by
  refine ⟨2, by decide, edpcTerms hilbertImpTerm, fun _ ↦ hilbertOneTerm, fun ⟨M, s⟩ hM ↦ ?_⟩
  obtain ⟨instH, rfl⟩ := exists_hilbertStr s (mem_varHi_iff.mp hM)
  let _ := @hilbertStructure M instH; rw [definesPrincipalCongruencesOn_iff]; intro a b c d
  rw [filterIso_principal_rel_iff (hilbertFilterOrderIsoCongruence M)
    hilbertFilterOrderIsoCongruence_rel]; simp [Fin.forall_fin_two, edpcTerms]
/-- `varBr` has equationally definable principal congruences (`EDPC`). -/
theorem hasEDPC_varBr : HasEDPC varBr.{w} := by
  refine ⟨2, by decide, edpcTerms brouwerianImpTerm, fun _ ↦ brouwerianOneTerm,
    fun ⟨M, s⟩ hM ↦ ?_⟩
  obtain ⟨instB, rfl⟩ := exists_brouwerianStr s (mem_varBr_iff.mp hM)
  let _ : HilbertAlgebra M := @BrouwerianSemilattice.toHilbertAlgebra M instB
  let _ := @brouwerianStructure M instB; rw [definesPrincipalCongruencesOn_iff]; intro a b c d
  rw [filterIso_principal_rel_iff (localBrouwerianFilterOrderIsoCongruence M)
    fun F x y ↦ @HilbertFilter.congruenceOrderIso_apply M _ F x y]
  simp only [Fin.forall_fin_two, edpcTerms, realize_brouwerianImpTerm, realize_brouwerianOneTerm,
    Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    BrouwerianSemilattice.toHilbertAlgebra_himp, BrouwerianSemilattice.toHilbertAlgebra_top]
/-- `varHi` is congruence distributive. -/
theorem isCongruenceDistributiveClass_varHi :
    IsCongruenceDistributiveClass varHi.{w} := fun _ hM ↦
  isCongruenceDistributive_iff.mpr
    (isEquationalVariety_varHi.isDistribLattice_congruence_of_hasEDPC hasEDPC_varHi hM)
/-- `varBr` is congruence distributive. -/
theorem isCongruenceDistributiveClass_varBr :
    IsCongruenceDistributiveClass varBr.{w} := fun _ hM ↦
  isCongruenceDistributive_iff.mpr
    (isEquationalVariety_varBr.isDistribLattice_congruence_of_hasEDPC hasEDPC_varBr hM)

end FregeanAndEDPC

/-! ### 2. Masting Construction `A^⊕` and Subdirectly Irreducible Algebras (`thm:Hi-si`) -/

section MastingConstruction

/-- Masting (ordinal sum `A ⊕ 2` with new top `1` above `A` and old top renamed to $\bigstar$). -/
@[ext] structure Masting (A : Type*) where
  /-- Underlying `Option A` representation (`none` is the new top element `1`). -/
  toOption : Option A
  deriving DecidableEq

namespace Masting

/-- Embed `a : A` into `Masting A`. -/
def of {A : Type*} (a : A) : Masting A := ⟨some a⟩
theorem of_def {A : Type*} (a : A) : of a = ⟨some a⟩ := by rfl
/-- The opremum element $\bigstar$ (`some ⊤`) of `Masting A`. -/
def op {A : Type*} [Top A] : Masting A := ⟨some ⊤⟩
theorem op_def {A : Type*} [Top A] : (op : Masting A) = ⟨some ⊤⟩ := by rfl

instance instInhabited (A : Type*) : Inhabited (Masting A) := ⟨⟨none⟩⟩
instance instTop (A : Type*) : Top (Masting A) := ⟨⟨none⟩⟩
instance instFintype {A : Type*} [Fintype A] : Fintype (Masting A) :=
  Fintype.ofEquiv (Option A) ⟨Masting.mk, Masting.toOption, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instNontrivial {A : Type*} [Top A] : Nontrivial (Masting A) :=
  ⟨op, ⊤, fun h ↦ by cases congrArg Masting.toOption h⟩

@[simp] theorem toOption_of {A : Type*} (a : A) : (of a).toOption = some a := by rfl
@[simp] theorem toOption_op {A : Type*} [Top A] : (op : Masting A).toOption = some ⊤ := by rfl
@[simp] theorem toOption_top (A : Type*) : (⊤ : Masting A).toOption = none := by rfl
@[simp] theorem of_inj {A : Type*} {a b : A} : of a = of b ↔ a = b :=
  ⟨fun h ↦ Option.some.inj (congrArg Masting.toOption h), congrArg of⟩
theorem of_ne_top {A : Type*} (a : A) : of a ≠ ⊤ := fun h ↦ by cases congrArg Masting.toOption h
theorem top_ne_of {A : Type*} (a : A) : (⊤ : Masting A) ≠ of a := (of_ne_top a).symm
theorem op_ne_top {A : Type*} [Top A] : (op : Masting A) ≠ ⊤ := of_ne_top ⊤
theorem eq_top_or_exists_of {A : Type*} (x : Masting A) : x = ⊤ ∨ ∃ a : A, x = of a := by
  rcases x with ⟨_ | a⟩; exacts [Or.inl rfl, Or.inr ⟨a, rfl⟩]

/-- Shared masting implication operation on `Masting A` for `[Top A] [HImp A]`. -/
noncomputable def himpOp {A : Type*} [Top A] [HImp A] (x y : Masting A) : Masting A :=
  match x.toOption, y.toOption with
  | _, none => ⊤ | none, some b => of b
  | some a, some b => by classical exact if a ⇨ b = ⊤ then ⊤ else of (a ⇨ b)

noncomputable instance instHImp {A : Type*} [Top A] [HImp A] : HImp (Masting A) := ⟨himpOp⟩

private lemma himp_top_m {A : Type*} [Top A] [HImp A] (x : Masting A) : x ⇨ ⊤ = ⊤ := by
  rcases x with ⟨_ | _⟩ <;> rfl
private lemma top_himp_m {A : Type*} [Top A] [HImp A] (y : Masting A) :
    (⊤ : Masting A) ⇨ y = y := by rcases y with ⟨_ | _⟩ <;> rfl
@[simp] theorem of_himp_of {A : Type*} [Top A] [HImp A] (a b : A) [Decidable (a ⇨ b = ⊤)] :
    of a ⇨ of b = if a ⇨ b = ⊤ then (⊤ : Masting A) else of (a ⇨ b) := by
  classical
  change himpOp (of a) (of b) = _; by_cases h : a ⇨ b = ⊤ <;> simp [himpOp, of, h]
theorem of_himp_of_eq_top {A : Type*} [Top A] [HImp A] {a b : A} (h : a ⇨ b = ⊤) :
    of a ⇨ of b = (⊤ : Masting A) := by
  let _ := Classical.propDecidable; rw [of_himp_of, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Hilbert algebra structure on `Masting A` for any `HilbertAlgebra A`. -/
noncomputable instance instHilbertAlgebra {A : Type*} [HilbertAlgebra A] :
    HilbertAlgebra (Masting A) where
  top_himp y := by exact top_himp_m y
  himp_self x := by
    let _ := Classical.propDecidable
    rcases eq_top_or_exists_of x with rfl | ⟨_, rfl⟩ <;>
      simp [top_himp_m, HilbertAlgebra.himp_self]
  himp_distrib x y z := by
    let _ := Classical.propDecidable
    rcases eq_top_or_exists_of x with rfl | ⟨a, rfl⟩ <;> rcases eq_top_or_exists_of y with
      rfl | ⟨b, rfl⟩ <;> rcases eq_top_or_exists_of z with rfl | ⟨c, rfl⟩ <;>
      first | (simp [top_himp_m, himp_top_m]; done) | simp only [of_himp_of]
    by_cases hbc : b ⇨ c = ⊤
    · have hle := (HilbertAlgebra.hilbertLe_iff _ _).mp
        (HilbertAlgebra.himp_mono_right a ((HilbertAlgebra.hilbertLe_iff b c).mpr hbc))
      by_cases hab : a ⇨ b = ⊤ <;> by_cases hac : a ⇨ c = ⊤ <;>
        simp only [hbc, hab, hac, ↓reduceIte, top_himp_m, himp_top_m, of_himp_of, hle]
      exact absurd (by rwa [hab, HilbertAlgebra.top_himp] at hle) hac
    · have hd := HilbertAlgebra.himp_distrib a b c
      by_cases hac : a ⇨ c = ⊤ <;> by_cases hab : a ⇨ b = ⊤ <;> simp [hbc, hac, hab, hd,
        HilbertAlgebra.himp_top, HilbertAlgebra.top_himp, top_himp_m, himp_top_m]
  himp_comm_antisymm x y := by
    let _ := Classical.propDecidable
    rcases eq_top_or_exists_of x with rfl | ⟨a, rfl⟩ <;> rcases eq_top_or_exists_of y with
      rfl | ⟨b, rfl⟩ <;> first | (simp [top_himp_m, himp_top_m]; done) | simp only [of_himp_of]
    have h4 := HilbertAlgebra.himp_comm_antisymm a b
    by_cases hab : a ⇨ b = ⊤ <;> by_cases hba : b ⇨ a = ⊤
    · simp [HilbertAlgebra.eq_of_himp_eq_top hab hba]
    · rw [hab, HilbertAlgebra.top_himp] at h4; simp [hab, hba, top_himp_m, h4]
    · rw [hba, HilbertAlgebra.top_himp] at h4; simp [hab, hba, top_himp_m, h4]
    · by_cases h1 : (b ⇨ a) ⇨ a = ⊤ <;> by_cases h2 : (a ⇨ b) ⇨ b = ⊤ <;>
        simp only [hab, hba, h1, h2, ↓reduceIte, of_himp_of, himp_top_m]
      · simp [(show (b ⇨ a) ⇨ ((a ⇨ b) ⇨ b) = ⊤ by rw [← h4, h1, HilbertAlgebra.himp_top])]
      · simp [(show (a ⇨ b) ⇨ ((b ⇨ a) ⇨ a) = ⊤ by rw [h4, h2, HilbertAlgebra.himp_top])]
      · simp [h4]

/-- Order relation on `Masting B` for `[LE B]`. -/
def leRel {B : Type*} [LE B] (x y : Masting B) : Prop :=
  match x.toOption, y.toOption with
  | _, none => True | none, some _ => False | some a, some b => a ≤ b
/-- Meet operation on `Masting B` for `[Min B]`. -/
def infOp {B : Type*} [Min B] (x y : Masting B) : Masting B :=
  match x.toOption, y.toOption with
  | none, _ => y | _, none => x | some a, some b => of (a ⊓ b)

/-- Brouwerian semilattice structure on `Masting B` for any `BrouwerianSemilattice B`. -/
noncomputable instance instBrouwerianSemilattice {B : Type*} [BrouwerianSemilattice B] :
    BrouwerianSemilattice (Masting B) where
  le := leRel; inf := infOp
  le_refl := by rintro ⟨_ | a⟩ <;> [trivial; exact le_rfl]
  le_trans := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ h₁ h₂ <;> first | trivial | exact h₁.trans h₂
  le_antisymm := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ h₁ h₂ <;> first | trivial | exact congrArg of (le_antisymm h₁ h₂)
  inf_le_left := by rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> first | trivial | exact le_rfl | exact inf_le_left
  inf_le_right := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> first | trivial | exact le_rfl | exact inf_le_right
  le_inf := by rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ h₁ h₂ <;> first | trivial | exact le_inf h₁ h₂
  le_top := by rintro ⟨_ | _⟩ <;> trivial
  le_himp_iff x y z := by
    let _ := Classical.propDecidable; change leRel _ (himpOp _ _) ↔ leRel (infOp _ _) _
    rcases z with ⟨_ | c⟩
    · rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> simp [leRel, himpOp]
    rcases y with ⟨_ | b⟩; · rcases x with ⟨_ | _⟩ <;> simp [leRel, himpOp, infOp, Masting.of]
    rcases x with ⟨_ | a⟩ <;>
      simp only [leRel, himpOp, infOp, BrouwerianSemilattice.himp_eq_top_iff]
    · by_cases hbc : b ≤ c <;> simp [hbc, Masting.of]
    · by_cases hbc : b ≤ c <;> simp only [hbc, ↓reduceIte, Masting.of]
      exacts [(by simp [inf_le_right.trans hbc]), @BrouwerianSemilattice.le_himp_iff B _ a b c]

@[simp] theorem of_le_of {B : Type*} [BrouwerianSemilattice B] (a b : B) :
    of a ≤ of b ↔ a ≤ b := Iff.rfl
@[simp] theorem of_inf_of {B : Type*} [BrouwerianSemilattice B] (a b : B) :
    of a ⊓ of b = of (a ⊓ b) := by rfl

end Masting

/-- The masting `Masting A` carries an opremum `Masting.op`. -/
theorem isOpremum_masting_hilbert (A : Type w) [HilbertAlgebra A] :
    @IsOpremum hilbertLanguage hilbertOneTerm (Masting A) (hilbertStructure (Masting A))
      Masting.op := by
  let _ := hilbertStructure (Masting A)
  refine (isOpremum_iff _ _ _).mpr ⟨oneVal_hi (Masting A) ▸ Masting.op_ne_top, fun x hx ↦ ?_⟩
  rw [congLe_hilbertAlgebra_iff]; rcases Masting.eq_top_or_exists_of x with rfl | ⟨a, rfl⟩
  exacts [absurd (oneVal_hi (Masting A)).symm hx,
    Masting.of_himp_of_eq_top (HilbertAlgebra.himp_top a)]

/-- `Masting A` is subdirectly irreducible in `hilbertLanguage`. -/
theorem isSubdirectlyIrreducible_masting_hilbert (A : Type w) [HilbertAlgebra A] :
    @IsSubdirectlyIrreducible hilbertLanguage (Masting A) (hilbertStructure (Masting A)) :=
  let _ := hilbertStructure (Masting A)
  (isFregean_varHi ⟨Masting A, _⟩ ((@mem_varHi_iff ⟨Masting A, _⟩).mpr
    (instIsHilbertStructureOfHilbertStructure _))).isSubdirectlyIrreducible_iff_exists_isOpremum
    |>.mpr ⟨Masting.op, (isOpremum_iff _ _ _).mp (isOpremum_masting_hilbert A)⟩

/-- The masting `Masting B` carries an opremum `Masting.op` in `brouwerianLanguage`. -/
theorem isOpremum_masting_brouwerian (B : Type w) [BrouwerianSemilattice B] :
    @IsOpremum brouwerianLanguage brouwerianOneTerm (Masting B)
      (brouwerianStructure (Masting B)) Masting.op := by
  let _ := brouwerianStructure (Masting B)
  refine (isOpremum_iff _ _ _).mpr ⟨oneVal_br (Masting B) ▸ Masting.op_ne_top, fun x hx ↦ ?_⟩
  rw [congLe_brouwerianSemilattice_iff]; rcases Masting.eq_top_or_exists_of x with rfl | ⟨a, rfl⟩
  exacts [absurd (oneVal_br (Masting B)).symm hx, (Masting.of_le_of a ⊤).mpr le_top]

/-- `Masting B` is subdirectly irreducible in `brouwerianLanguage`. -/
theorem isSubdirectlyIrreducible_masting_brouwerian (B : Type w) [BrouwerianSemilattice B] :
    @IsSubdirectlyIrreducible brouwerianLanguage (Masting B) (brouwerianStructure (Masting B)) :=
  let _ := brouwerianStructure (Masting B)
  (isFregean_varBr ⟨Masting B, _⟩ ((@mem_varBr_iff ⟨Masting B, _⟩).mpr
    (instIsBrouwerianStructureOfBrouwerianStructure _)))
    |>.isSubdirectlyIrreducible_iff_exists_isOpremum.mpr
    ⟨Masting.op, (isOpremum_iff _ _ _).mp (isOpremum_masting_brouwerian B)⟩

private lemma op_eq_of_monolith_and_isOpremum {L : Language.{u, v}} (one : L.Term Empty)
    {D : Type w} [L.Structure D] (hF : IsFregeanOn L one D)
    {μ : L.Congruence D} (hμ : μ.IsMonolith) {op : D} (hop : IsOpremum one D op) :
    μ (oneVal one D) op ∧ ∀ x : D, μ (oneVal one D) x ↔ x = oneVal one D ∨ x = op := by
  obtain ⟨⟨op', ⟨hop'_ne, hop'_iff⟩, _⟩, _⟩ := hF.isCongruenceOrderableOn.monolith_card hμ
  have hμop' : μ = Congruence.principal (L := L) (oneVal one D) op' := le_antisymm
    (hμ.le_of_ne_bot fun hb ↦
      hop'_ne (Congruence.bot_rel.mp (hb ▸ Congruence.self_principal _ _)).symm)
    (Congruence.principal_le_iff.mpr ((hop'_iff op').mpr (Or.inr rfl)))
  have hle2 : congLe L one op op' := by
    rw [congLe_iff, ← hμop']; exact hμ.le_of_ne_bot fun hb ↦ ((isOpremum_iff one D op).mp hop).1
      (Congruence.bot_rel.mp (hb ▸ Congruence.self_principal _ _)).symm
  obtain rfl : op = op' := hF.isCongruenceOrderableOn op op' (le_antisymm
    (congLe_iff.mp (((isOpremum_iff one D op).mp hop).2 op' hop'_ne)) (congLe_iff.mp hle2))
  exact ⟨(hop'_iff op).mpr (Or.inr rfl), hop'_iff⟩

private lemma si_op_monolith {L : Language.{u, v}} (one : L.Term Empty) {D : Type w}
    [L.Structure D] (hF : IsFregeanOn L one D) (hSI : IsSubdirectlyIrreducible L D) :
    ∃ (op : D) (μ : L.Congruence D), IsOpremum one D op ∧ μ.IsMonolith ∧
      μ (oneVal one D) op ∧ ∀ x : D, μ (oneVal one D) x ↔ x = oneVal one D ∨ x = op := by
  obtain ⟨op, hop0⟩ := hF.isSubdirectlyIrreducible_iff_exists_isOpremum.mp hSI
  obtain ⟨μ, hμ⟩ := isSubdirectlyIrreducible_iff_exists_monolith.mp hSI
  have hop := (isOpremum_iff one D op).mpr hop0
  obtain ⟨h1, h2⟩ := op_eq_of_monolith_and_isOpremum one hF hμ hop; exact ⟨op, μ, hop, hμ, h1, h2⟩

private lemma op_himp_eq_self {D : Type w} [HilbertAlgebra D]
    (hSI : @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D))
    {op : D} (hop : @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op) :
    ∀ {b : D}, b ≠ ⊤ → b ≠ op → op ⇨ b = b := by
  let _ := hilbertStructure D; have hF := isFregeanOn_hilbertAlgebra D
  obtain ⟨μ, hμ⟩ := isSubdirectlyIrreducible_iff_exists_monolith.mp hSI
  obtain ⟨_, hμiff⟩ := op_eq_of_monolith_and_isOpremum hilbertOneTerm hF hμ hop
  rw [oneVal_hi D] at hμiff; intro b hb1 hbop
  have hμb : ¬ μ ⊤ b := by rw [hμiff]; rintro (rfl | rfl) <;> contradiction
  have h := μ.fun_equiv (f := HilbertOp.imp) (x := ![op, b]) (y := ![⊤, b]) fun i ↦ by
    fin_cases i <;> [exact μ.symm ((hμiff op).mpr (Or.inr rfl)); exact μ.refl b]
  change μ (op ⇨ b) (⊤ ⇨ b) at h; rw [HilbertAlgebra.top_himp] at h
  exact ((hF.isCongruenceOrderableOn.monolith_card hμ).2 b (oneVal_hi D ▸ hμb) _ (μ.symm h)).symm

private lemma hilbert_ne_op_closed {D : Type w} [HilbertAlgebra D]
    (hSI : @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D))
    {op : D} (hop : @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op) :
    ∀ x y : D, x ≠ op → y ≠ op → x ⇨ y ≠ op := by
  let _ := hilbertStructure D
  have hop_ne : op ≠ ⊤ := oneVal_hi D ▸ ((isOpremum_iff _ _ _).mp hop).1
  intro x y _ hy heq
  have hy1 : y ≠ ⊤ := by rintro rfl; exact hop_ne (by simpa using heq.symm)
  exact hop_ne (heq.symm.trans (calc
    x ⇨ y = x ⇨ (op ⇨ y) := by rw [op_himp_eq_self hSI hop hy1 hy]
    _ = x ⇨ ((x ⇨ y) ⇨ y) := by rw [heq]
    _ = (x ⇨ y) ⇨ (x ⇨ y) := HilbertAlgebra.himp_left_comm x (x ⇨ y) y
    _ = ⊤ := HilbertAlgebra.himp_self _))

private lemma br_si_op_to_hi {D : Type w} [BrouwerianSemilattice D]
    (hSI : @IsSubdirectlyIrreducible brouwerianLanguage D (brouwerianStructure D)) {op : D}
    (hop : @IsOpremum brouwerianLanguage brouwerianOneTerm D (brouwerianStructure D) op) :
    let _ : HilbertAlgebra D := BrouwerianSemilattice.toHilbertAlgebra
    @IsSubdirectlyIrreducible hilbertLanguage D (hilbertStructure D) ∧
      @IsOpremum hilbertLanguage hilbertOneTerm D (hilbertStructure D) op :=
  let _ : HilbertAlgebra D := BrouwerianSemilattice.toHilbertAlgebra
  filterIso_si_and_op brouwerianOneTerm hilbertOneTerm (brouwerianStructure D)
    (hilbertStructure D) (oneVal_br D) (oneVal_hi D) (localBrouwerianFilterOrderIsoCongruence D)
    (fun F x y ↦ @HilbertFilter.congruenceOrderIso_apply D _ F x y)
    (hilbertFilterOrderIsoCongruence D) hilbertFilterOrderIsoCongruence_rel hSI hop

private lemma brouwerian_ne_op_closed {D : Type w} [BrouwerianSemilattice D]
    (hSI : @IsSubdirectlyIrreducible brouwerianLanguage D (brouwerianStructure D)) {op : D}
    (hop : @IsOpremum brouwerianLanguage brouwerianOneTerm D (brouwerianStructure D) op) :
    (∀ x y : D, x ≠ op → y ≠ op → x ⊓ y ≠ op) ∧ (∀ x y : D, x ≠ op → y ≠ op → x ⇨ y ≠ op) := by
  let _ : HilbertAlgebra D := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianStructure D; let _ := hilbertStructure D
  obtain ⟨hSI', hop'⟩ := br_si_op_to_hi hSI hop
  refine ⟨fun x y hx hy heq ↦ ?_, hilbert_ne_op_closed hSI' hop'⟩
  have hle (z : D) (hz : z ≠ op) (hle : op ≤ z) : z = ⊤ := by_contra fun _ ↦
    hz (le_antisymm ((congLe_brouwerianSemilattice_iff z op).mp
      (((isOpremum_iff _ _ _).mp hop).2 z (oneVal_br D ▸ ‹_›))) hle)
  have hx1 := hle x hx (heq ▸ inf_le_left); have hy1 := hle y hy (heq ▸ inf_le_right)
  subst hx1 hy1; rw [top_inf_eq] at heq
  exact (oneVal_br D ▸ ((isOpremum_iff _ _ _).mp hop).1) heq.symm

private noncomputable def substructureEquivQuotientOfMonolith {L : Language.{u, v}}
    [L.IsAlgebraic] (one : L.Term Empty) {D : Type w} [L.Structure D]
    (hF : IsFregeanOn L one D) {μ : L.Congruence D} (hμ : μ.IsMonolith) {op : D}
    (hop : IsOpremum one D op) (S : L.Substructure D) (hS : (S : Set D) = {x : D | x ≠ op}) :
    S ≃[L] μ.Quotient := by
  obtain ⟨hμop, hμiff⟩ := op_eq_of_monolith_and_isOpremum one hF hμ hop
  refine Language.Equiv.ofBijective (μ.quotMk.comp S.subtype.toHom) ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩
  · have hμxy := μ.quotMk_eq_iff.mp hxy; by_cases hx1 : μ (oneVal one D) x.1
    · exact Subtype.ext ((((hμiff x.1).mp hx1).resolve_right
        ((Set.ext_iff.mp hS x.1).mp x.2)).trans ((((hμiff y.1).mp (μ.trans hx1
          hμxy)).resolve_right ((Set.ext_iff.mp hS y.1).mp y.2)).symm))
    · exact Subtype.ext ((hF.isCongruenceOrderableOn.monolith_card hμ).2 x.1 hx1 y.1 hμxy)
  · induction q using Congruence.induction_on with | h d
    by_cases hd : d = op
    · exact ⟨⟨oneVal one D, (Set.ext_iff.mp hS _).mpr ((isOpremum_iff one D op).mp hop).1.symm⟩,
        μ.quotMk_eq_iff.mpr (hd ▸ hμop)⟩
    · exact ⟨⟨d, (Set.ext_iff.mp hS d).mpr hd⟩, rfl⟩

private lemma masting_hilbert_equiv_aux {D : Type w} [HilbertAlgebra D] {op : D}
    (hop_ne : op ≠ ⊤) (ha_op : ∀ a : D, a ≠ ⊤ → a ⇨ op = ⊤)
    (hop_b : ∀ {b : D}, b ≠ ⊤ → b ≠ op → op ⇨ b = b) [HilbertAlgebra {x : D | x ≠ op}]
    (hcoe_top : (⊤ : {x : D | x ≠ op}).1 = ⊤)
    (hcoe_himp : ∀ x y : {x : D | x ≠ op}, (x ⇨ y).1 = x.1 ⇨ y.1) :
    ∃ e : Masting {x : D | x ≠ op} ≃ D, e ⊤ = ⊤ ∧
      ∀ x y : Masting {x : D | x ≠ op}, e (x ⇨ y) = e x ⇨ e y := by
  let _ := Classical.propDecidable
  let f : Masting {x : D | x ≠ op} → D := fun x ↦ match x.toOption with
    | none => ⊤ | some s => if s.1 = ⊤ then op else s.1
  let g : D → Masting {x : D | x ≠ op} := fun d ↦ if d = ⊤ then ⊤
    else if hd : d = op then Masting.of ⊤ else Masting.of ⟨d, hd⟩
  have hf_top : f ⊤ = ⊤ := rfl
  have hf_top_of {s : {x : D | x ≠ op}} (hs : s.1 = ⊤) : f (Masting.of s) = op := by
    simp [f, Masting.of, hs]
  have hf_ne_of {s : {x : D | x ≠ op}} (hs : s.1 ≠ ⊤) : f (Masting.of s) = s.1 := by
    simp [f, Masting.of, hs]
  have hst {s : {x : D | x ≠ op}} (hs : s.1 = ⊤) : s = ⊤ := Subtype.ext (hs.trans hcoe_top.symm)
  refine ⟨⟨f, g, ?_, fun d ↦ by by_cases hd1 : d = ⊤ <;> by_cases hd2 : d = op <;>
    simp [g, hd1, hd2, f, Masting.of, hcoe_top, hop_ne]⟩, rfl, fun x y ↦ ?_⟩
  · rintro ⟨_ | s⟩; · simp [f, g]; rfl
    change g (f (Masting.of s)) = Masting.of s; by_cases hs1 : s.1 = ⊤
    · rw [hf_top_of hs1]; simpa [g, hop_ne] using congrArg Masting.of (hst hs1).symm
    · rw [hf_ne_of hs1]; simp [g, hs1, show s.1 ≠ op from s.2, Masting.of]
  · change f (x ⇨ y) = f x ⇨ f y
    rcases Masting.eq_top_or_exists_of x with rfl | ⟨a, rfl⟩ <;>
      rcases Masting.eq_top_or_exists_of y with rfl | ⟨b, rfl⟩
    · exact (HilbertAlgebra.himp_self ⊤).symm
    · exact (HilbertAlgebra.top_himp _).symm
    · exact (HilbertAlgebra.himp_top _).symm
    · by_cases ha1 : a.1 = ⊤ <;> by_cases hb1 : b.1 = ⊤
      · obtain rfl := hst ha1; obtain rfl := hst hb1
        rw [Masting.of_himp_of_eq_top (HilbertAlgebra.himp_self _), hf_top, hf_top_of ha1,
          HilbertAlgebra.himp_self]
      · obtain rfl := hst ha1; rw [Masting.of_himp_of, HilbertAlgebra.top_himp,
          ite_eq_right_iff.mpr (fun h ↦ absurd ((congrArg Subtype.val h).trans hcoe_top) hb1),
          hf_top_of ha1, hf_ne_of hb1, hop_b hb1 b.2]
      · obtain rfl := hst hb1; rw [Masting.of_himp_of_eq_top (HilbertAlgebra.himp_top _), hf_top,
          hf_ne_of ha1, hf_top_of hb1, ha_op a.1 ha1]
      · by_cases hab : a ⇨ b = ⊤
        · rw [Masting.of_himp_of_eq_top hab, hf_top, hf_ne_of ha1, hf_ne_of hb1, ← hcoe_himp,
            hab, hcoe_top]
        · have hne : (a ⇨ b).1 ≠ ⊤ := fun h ↦ hab (hst h)
          rw [Masting.of_himp_of, ite_eq_right_iff.mpr (fun h ↦ absurd h hab), hf_ne_of ha1,
            hf_ne_of hb1, hf_ne_of hne, hcoe_himp]

/-- **Theorem `thm:Hi-si` (Hilbert algebra case)**: in any subvariety `V ⊆ varHi`, every
subdirectly irreducible `D ∈ V` has a subuniverse `S = D \ {op}` in `V` such that
`Masting S ≃ D` and `S ≃ D / μ` for the monolith `μ` with `1 / μ = {1, op}`. -/
theorem exists_masting_equiv_of_si_hilbert
    {V : Set (Bundled.{w} hilbertLanguage.Structure)} (hV : IsEquationalVariety V)
    (hVsub : V ⊆ varHi.{w}) {D : Bundled.{w} hilbertLanguage.Structure} (hD : D ∈ V)
    (hSI : IsSubdirectlyIrreducible hilbertLanguage D) :
    ∃ (op : D) (μ : hilbertLanguage.Congruence D) (S : hilbertLanguage.Substructure D),
      IsOpremum hilbertOneTerm D op ∧ μ.IsMonolith ∧
      (∀ x : D, μ (oneVal hilbertOneTerm D) x ↔ x = oneVal hilbertOneTerm D ∨ x = op) ∧
      (S : Set D) = {x : D | x ≠ op} ∧ Bundled.of (c := hilbertLanguage.Structure) S ∈ V ∧
      (∃ _ : HilbertAlgebra S,
        let _ : hilbertLanguage.Structure (Masting S) := hilbertStructure (Masting S)
        Nonempty (Masting S ≃[hilbertLanguage] D)) ∧
      Nonempty (S ≃[hilbertLanguage] μ.Quotient) := by
  rcases D with ⟨D, dstr⟩
  obtain ⟨instD, rfl⟩ := exists_hilbertStr dstr (mem_varHi_iff.mp (hVsub hD))
  let _ := hilbertStructure D; have hF := isFregeanOn_hilbertAlgebra D
  obtain ⟨op, μ, hop, hμ, _, hμiff⟩ := si_op_monolith hilbertOneTerm hF hSI
  have hop_ne : op ≠ ⊤ := oneVal_hi D ▸ ((isOpremum_iff _ _ _).mp hop).1
  let S : hilbertLanguage.Substructure D := ⟨{x : D | x ≠ op}, fun {_} f xs hxs ↦ by
    cases f <;> [exact hop_ne.symm; exact hilbert_ne_op_closed hSI hop _ _ (hxs 0) (hxs 1)]⟩
  have _ : IsHilbertStructure S := ⟨fun _ ↦ Subtype.ext (HilbertAlgebra.himp_self _),
    fun _ ↦ Subtype.ext (HilbertAlgebra.top_himp _),
    fun _ _ _ ↦ Subtype.ext (HilbertAlgebra.himp_distrib _ _ _),
    fun _ _ ↦ Subtype.ext (HilbertAlgebra.himp_comm_antisymm _ _)⟩
  let instS : HilbertAlgebra S := hilbertAlgebraOfStructure S
  obtain ⟨e, he_top, he_himp⟩ := @masting_hilbert_equiv_aux D _ op hop_ne (fun a ha ↦
    (congLe_hilbertAlgebra_iff a op).mp (((isOpremum_iff _ _ _).mp hop).2 a (oneVal_hi D ▸ ha)))
    (op_himp_eq_self hSI hop) instS rfl (fun _ _ ↦ rfl)
  let _ := @Masting.instHilbertAlgebra S instS; let _ := hilbertStructure (Masting S)
  exact ⟨op, μ, S, hop, hμ, hμiff, rfl,
    (isEquationalVariety_iff_closed.mp hV).2.1 ⟨⟨D, hilbertStructure D⟩, hD, ⟨S.subtype⟩⟩,
    ⟨instS, ⟨⟨e, fun {_} fn xs ↦ by
      cases fn; exacts [he_top.trans (CompatibleHilbert.funMap_one _).symm, he_himp _ _],
      fun r _ ↦ isEmptyElim r⟩⟩⟩,
    ⟨substructureEquivQuotientOfMonolith hilbertOneTerm hF hμ hop S rfl⟩⟩

/-- **Theorem `thm:Hi-si` (Brouwerian semilattice case)**: in any subvariety `W ⊆ varBr`, every
subdirectly irreducible `D ∈ W` has a subuniverse `S = D \ {op}` in `W` such that
`Masting S ≃ D` and `S ≃ D / μ` for the monolith `μ` with `1 / μ = {1, op}`. -/
theorem exists_masting_equiv_of_si_brouwerian
    {W : Set (Bundled.{w} brouwerianLanguage.Structure)} (hW : IsEquationalVariety W)
    (hWsub : W ⊆ varBr.{w}) {D : Bundled.{w} brouwerianLanguage.Structure} (hD : D ∈ W)
    (hSI : IsSubdirectlyIrreducible brouwerianLanguage D) :
    ∃ (op : D) (μ : brouwerianLanguage.Congruence D) (S : brouwerianLanguage.Substructure D),
      IsOpremum brouwerianOneTerm D op ∧ μ.IsMonolith ∧
      (∀ x : D, μ (oneVal brouwerianOneTerm D) x ↔ x = oneVal brouwerianOneTerm D ∨ x = op) ∧
      (S : Set D) = {x : D | x ≠ op} ∧ Bundled.of (c := brouwerianLanguage.Structure) S ∈ W ∧
      (∃ _ : BrouwerianSemilattice S,
        let _ : brouwerianLanguage.Structure (Masting S) := brouwerianStructure (Masting S)
        Nonempty (Masting S ≃[brouwerianLanguage] D)) ∧
      Nonempty (S ≃[brouwerianLanguage] μ.Quotient) := by
  rcases D with ⟨D, dstr⟩
  obtain ⟨instD, rfl⟩ := exists_brouwerianStr dstr (mem_varBr_iff.mp (hWsub hD))
  let _ : HilbertAlgebra D := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianStructure D; let _ := hilbertStructure D
  have hF : IsFregeanOn brouwerianLanguage brouwerianOneTerm D := filterIso_isFregeanOn
    (localBrouwerianFilterOrderIsoCongruence D)
    (fun F x y ↦ @HilbertFilter.congruenceOrderIso_apply D _ F x y)
    brouwerianOneTerm (oneVal_br D)
  obtain ⟨op, μ, hop, hμ, _, hμiff⟩ := si_op_monolith brouwerianOneTerm hF hSI
  have hop_ne : op ≠ ⊤ := oneVal_br D ▸ ((isOpremum_iff _ _ _).mp hop).1
  let S : brouwerianLanguage.Substructure D := ⟨{x : D | x ≠ op}, fun {_} f xs hxs ↦ by
    cases f; exacts [hop_ne.symm, (brouwerian_ne_op_closed hSI hop).1 _ _ (hxs 0) (hxs 1),
      (brouwerian_ne_op_closed hSI hop).2 _ _ (hxs 0) (hxs 1)]⟩
  have _ : IsBrouwerianStructure S := ⟨fun _ _ _ ↦ Subtype.ext (_root_.inf_assoc _ _ _),
    fun _ _ ↦ Subtype.ext (_root_.inf_comm _ _), fun _ ↦ Subtype.ext (_root_.inf_idem _),
    fun _ ↦ Subtype.ext (BrouwerianSemilattice.himp_self _),
    fun _ _ ↦ Subtype.ext (BrouwerianSemilattice.inf_himp_eq_inf _ _),
    fun _ _ _ ↦ Subtype.ext (BrouwerianSemilattice.inf_himp _ _ _)⟩
  let instS : BrouwerianSemilattice S := brouwerianSemilatticeOfStructure S
  obtain ⟨hSI', hop'⟩ := br_si_op_to_hi hSI hop
  obtain ⟨e, he_top, he_himp⟩ := @masting_hilbert_equiv_aux D
    BrouwerianSemilattice.toHilbertAlgebra op hop_ne (fun a ha ↦
      (@congLe_hilbertAlgebra_iff D BrouwerianSemilattice.toHilbertAlgebra a op).mp
        (((isOpremum_iff _ _ _).mp hop').2 a (oneVal_hi D ▸ ha)))
    (op_himp_eq_self hSI' hop') (@BrouwerianSemilattice.toHilbertAlgebra S instS) rfl
    (fun _ _ ↦ rfl)
  let _ := @Masting.instBrouwerianSemilattice S instS; let _ := brouwerianStructure (Masting S)
  let eOrd : Masting S ≃o D := ⟨e, fun {x y} ↦ by
    change e x ≤ e y ↔ x ≤ y; rw [BrouwerianSemilattice.le_iff_himp_eq_top (e x) (e y),
      BrouwerianSemilattice.le_iff_himp_eq_top x y, ← he_himp, ← he_top, e.apply_eq_iff_eq]⟩
  exact ⟨op, μ, S, hop, hμ, hμiff, rfl,
    (isEquationalVariety_iff_closed.mp hW).2.1 ⟨⟨D, brouwerianStructure D⟩, hD, ⟨S.subtype⟩⟩,
    ⟨instS, ⟨⟨e, fun {_} fn xs ↦ by
      cases fn; exacts [he_top.trans (CompatibleBrouwerian.funMap_one _).symm,
        (by rw [CompatibleBrouwerian.funMap_inf, CompatibleBrouwerian.funMap_inf]; exact
          eOrd.map_inf _ _), he_himp _ _], fun r _ ↦ isEmptyElim r⟩⟩⟩,
    ⟨substructureEquivQuotientOfMonolith brouwerianOneTerm hF hμ hop S rfl⟩⟩

end MastingConstruction

/-! ### 3. General Local Finiteness (`[Slo12]`, Thm 4.1) and Applications -/

section LocalFiniteness

private lemma finite_and_card_le_two_of_not_two_lt_mk {S : Type w}
    (h : ¬ ((2 : Cardinal.{w}) < Cardinal.mk S)) : Finite S ∧ Nat.card S ≤ 2 := by
  have hfin := Cardinal.lt_aleph0_iff_finite.mp
    (lt_of_le_of_lt (le_of_not_gt h) Cardinal.natCast_lt_aleph0)
  let instF : Fintype S := @Fintype.ofFinite S hfin
  exact ⟨hfin, Nat.cast_le (α := Cardinal.{w}).mp <| by
    rw [@Nat.card_eq_fintype_card S instF, ← @Cardinal.mk_fintype S instF]; exact le_of_not_gt h⟩

private lemma zero_op_closed_helper {L₀ L₁ : Language.{0, 0}} (one₀ : L₀.Term Empty)
    (one₁ : L₁.Term Empty) {S : Type w} (s₀ : L₀.Structure S) (s₁ : L₁.Structure S)
    [HilbertAlgebra S] [Bot S] (h0 : @oneVal L₀ one₀ S s₀ = ⊤) (h1 : @oneVal L₁ one₁ S s₁ = ⊤)
    (e₀ : HilbertFilter S ≃o @Congruence L₀ S s₀)
    (he₀ : ∀ F x y, e₀ F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F)
    (e₁ : HilbertFilter S ≃o @Congruence L₁ S s₁)
    (he₁ : ∀ F x y, e₁ F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F) (hz : ∀ x : S, (⊥ : S) ⇨ x = ⊤)
    (hSI : @IsSubdirectlyIrreducible L₀ S s₀) (hcard : (2 : Cardinal.{w}) < Cardinal.mk S)
    {op : S} (hop : @IsOpremum L₀ one₀ S s₀ op) : (⊤ : S) ≠ op ∧ (⊥ : S) ≠ op ∧
      @IsSubdirectlyIrreducible L₁ S s₁ ∧ @IsOpremum L₁ one₁ S s₁ op := by
  let _ := Classical.propDecidable
  have hopx (x : S) (hx : x ≠ ⊤) : x ⇨ op = ⊤ := (@filterIso_congLe_iff L₀ S s₀ _ e₀ he₀ one₀ h0 x
    op).mp (((isOpremum_iff _ _ _).mp hop).2 x (h0 ▸ hx))
  have hbot : (⊥ : S) ≠ op := fun heq ↦ by
    have hle := Cardinal.mk_le_of_surjective (f := fun b : ULift.{w} Bool ↦
      if b.down then (⊤ : S) else ⊥) fun x ↦ if hx : x = ⊤ then ⟨ULift.up true, by simp [hx]⟩
        else ⟨ULift.up false, by simp [HilbertAlgebra.eq_of_himp_eq_top (heq ▸ hopx x hx) (hz x)]⟩
    rw [Cardinal.mk_fintype (ULift.{w} Bool), Fintype.card_ulift, Fintype.card_bool] at hle
    exact not_lt_of_ge hle hcard
  have h2 := filterIso_si_and_op one₀ one₁ s₀ s₁ h0 h1 e₀ he₀ e₁ he₁ hSI hop
  exact ⟨(h0 ▸ ((isOpremum_iff one₀ S op).mp hop).1).symm, hbot, h2.1, h2.2⟩

private lemma finite_structure_fin (L : Language.{0, 0}) [L.IsAlgebraic]
    [Finite (Σ m, L.Functions m)] (k : ℕ) : Finite (L.Structure (Fin k)) := by
  refine Finite.of_injective (fun (s : L.Structure (Fin k)) (p : Σ m, L.Functions m) xs ↦
    @Structure.funMap L (Fin k) s p.1 p.2 xs) fun s₁ s₂ h ↦ ?_
  cases s₁; cases s₂; congr 1
  exacts [funext fun m ↦ funext fun f ↦ funext fun xs ↦ congr_fun (congr_fun h ⟨m, f⟩) xs,
    funext fun _ ↦ funext fun r ↦ isEmptyElim r]

private lemma finite_freeAlgebra_of_si_bound {L : Language.{0, 0}} [L.IsAlgebraic]
    [Finite (Σ m, L.Functions m)] {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    {n B : ℕ} (hB : ∀ S ∈ V, IsSubdirectlyIrreducible L S → IsGeneratedByCardLe L S n →
      Finite S ∧ Nat.card S ≤ B) : Finite (FreeAlgebra V (ULift.{w} (Fin n))) := by
  let _ := Classical.propDecidable; let F := FreeAlgebra V (ULift.{w} (Fin n))
  have hFV : Bundled.of (c := L.Structure) F ∈ V := (isEquationalVariety_iff_closed.mp hV).2.1
    ⟨_, (isEquationalVariety_iff_closed.mp hV).2.2 (pi_mem_classP fun j ↦
      FreeAlgebra.separatingStruct_mem V _ j), ⟨FreeAlgebra.residualEmbedding V _⟩⟩
  have hFgen : IsGeneratedByCardLe L F n :=
    ⟨Finset.univ.image (FreeAlgebra.iot V _ ∘ ULift.up), Finset.card_image_le.trans (by simp),
      by convert FreeAlgebra.closure_range_iot V (ULift.{w} (Fin n)); ext; simp⟩
  let _ (k : ℕ) := finite_structure_fin L k
  let I := {t : Σ (k : Fin (B + 1)), Σ (_ : L.Structure (Fin k.1)), (Fin n → Fin k.1) //
    ∃ φ : @Hom L F (Fin t.1.1) _ t.2.1, ∀ i, φ (FreeAlgebra.iot V _ (ULift.up i)) = t.2.2 i}
  refine Finite.of_injective (fun (x : F) (t : I) ↦ t.2.choose x) fun x y hxy ↦ ?_
  by_contra hne; obtain ⟨c, hc⟩ := Congruence.exists_maximal_not_rel (L := L) hne
  have hcSI := Congruence.isSubdirectlyIrreducible_quotient_of_maximal_not_rel hc
  obtain ⟨hcfin, hkB⟩ :=
    hB _ (hV.quotient_mem hFV c) hcSI (hFgen.of_surjective c.quotMk c.quotMk_surjective)
  let e₀ := Nat.equivFinOfCardPos (@Nat.card_pos c.Quotient hcSI.nontrivial.to_nonempty hcfin).ne'
  let s : L.Structure (Fin (Nat.card c.Quotient)) :=
    ⟨fun f xs ↦ e₀ (Structure.funMap f (e₀.symm ∘ xs)), fun r _ ↦ isEmptyElim r⟩
  let e : @Language.Equiv L c.Quotient (Fin (Nat.card c.Quotient)) _ s := ⟨e₀, fun {_} f xs ↦
    congrArg e₀ (congrArg (Structure.funMap f) (funext fun i ↦ (e₀.symm_apply_apply _).symm)),
    fun r _ ↦ isEmptyElim r⟩
  let φ : @Hom L F (Fin (Nat.card c.Quotient)) _ s := e.toHom.comp c.quotMk
  let t : I := ⟨⟨⟨Nat.card c.Quotient, Nat.lt_succ_of_le hkB⟩, s,
    fun i ↦ φ (FreeAlgebra.iot V _ (ULift.up i))⟩, ⟨φ, fun _ ↦ rfl⟩⟩
  let _ := s
  have hhom : t.2.choose = φ := FreeAlgebra.hom_ext fun u ↦ by simpa using t.2.choose_spec u.down
  exact hc.1 (c.quotMk_eq_iff.mp (e.injective (hhom ▸ congrArg (fun g ↦ g t) hxy : φ x = φ y)))

/-- **Theorem 4.1 of [Slo12]**: a Fregean variety `V` in a finite algebraic signature is locally
finite whenever `S \ {op}` is a subuniverse for every subdirectly irreducible `S ∈ V` with
`2 < |S|`. -/
theorem isLocallyFiniteClass_of_isFregean_subuniverse
    {L : Language.{0, 0}} [L.IsAlgebraic] [Finite (Σ n, L.Functions n)]
    (one : L.Term Empty) {V : Set (Bundled.{w} L.Structure)}
    (hV : IsEquationalVariety V) (hF : IsFregean L one V)
    (hsub : ∀ (S : Bundled.{w} L.Structure), S ∈ V → IsSubdirectlyIrreducible L S →
      (2 : Cardinal.{w}) < Cardinal.mk S → ∀ op : S, IsOpremum one S op →
      ∀ {m : ℕ} (f : L.Functions m) (xs : Fin m → S),
        (∀ i, xs i ≠ op) → Structure.funMap f xs ≠ op) :
    IsLocallyFiniteClass V := by
  let _ := Classical.propDecidable
  have hSIbound : ∀ n : ℕ, ∃ B : ℕ, ∀ S ∈ V, IsSubdirectlyIrreducible L S →
      IsGeneratedByCardLe L S n → Finite S ∧ Nat.card S ≤ B := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨2, fun S hSV hSI hgen ↦ finite_and_card_le_two_of_not_two_lt_mk fun hc ↦ ?_⟩
      obtain ⟨op, hop0⟩ := (hF S hSV).isSubdirectlyIrreducible_iff_exists_isOpremum.mp hSI
      exact (Substructure.closure_le.mpr (Set.empty_subset _) : _ ≤ (⟨{x | x ≠ op},
        hsub S hSV hSI hc op ((isOpremum_iff _ _ _).mpr hop0)⟩ : L.Substructure S))
        ((by simpa [Set.range_eq_empty] using hgen.closure_range_elim0_eq_top :
          Substructure.closure L (∅ : Set S) = ⊤) ▸ Substructure.mem_top op) rfl
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih; let F := FreeAlgebra V (ULift.{w} (Fin n))
      have _ := finite_freeAlgebra_of_si_bound hV hB
      refine ⟨Nat.card F + 2, fun S hSV hSI hgen ↦ ?_⟩
      by_cases hcard : (2 : Cardinal.{w}) < Cardinal.mk S
      · obtain ⟨op, μ, hop, hμ, hμop, hμiff⟩ := si_op_monolith one (hF S hSV) hSI
        obtain ⟨v, hv⟩ := @IsGeneratedByCardLe.exists_tuple_closure_eq_top L S _ (n + 1) hgen
          hSI.nontrivial.to_nonempty
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), v i₀ = op := by_contra fun hno ↦
          (Substructure.closure_le.mpr (by rintro _ ⟨i, rfl⟩ h; exact hno ⟨i, h⟩) : _ ≤
            (⟨{x : S | x ≠ op}, hsub S hSV hSI hcard op hop⟩ : L.Substructure S))
            (hv ▸ Substructure.mem_top op) rfl
        let φ : F →[L] μ.Quotient := FreeAlgebra.liftOfMem (hV.quotient_mem hSV μ)
          (fun u ↦ μ.quotMk (v (i₀.succAbove u.down)))
        have hφ : Function.Surjective φ := fun q ↦ by
          induction q using Congruence.induction_on with | h x
          refine (Substructure.closure_le (S := φ.range.comap μ.quotMk).mpr ?_)
            (hv ▸ Substructure.mem_top x)
          rintro _ ⟨i, rfl⟩; change μ.quotMk (v i) ∈ φ.range; by_cases hi : i = i₀
          · subst hi; rw [hi₀, ← μ.quotMk_eq_iff.mpr hμop]; refine ⟨one.realize Empty.elim, ?_⟩
            rw [← HomClass.realize_term φ, oneVal_def, ← HomClass.realize_term μ.quotMk]
            exact congrArg one.realize (funext fun e ↦ Empty.elim e)
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            exact ⟨FreeAlgebra.iot V _ (ULift.up j), FreeAlgebra.liftOfMem_iot _ _ _⟩
        let ι : S → Option μ.Quotient := fun x ↦ if x = op then none else some (μ.quotMk x)
        have hι : Function.Injective ι := fun x y hxy ↦ by
          by_cases hx : x = op <;> by_cases hy : y = op <;>
            simp only [ι, hx, hy, ↓reduceIte, reduceCtorEq] at hxy; · exact hx.trans hy.symm
          have hq := μ.quotMk_eq_iff.mp (Option.some.inj hxy); by_cases hx1 : μ (oneVal one S) x
          · exact (((hμiff x).mp hx1).resolve_right hx).trans
              ((((hμiff y).mp (μ.trans hx1 hq)).resolve_right hy).symm)
          · exact ((hF S hSV).isCongruenceOrderableOn.monolith_card hμ).2 x hx1 y hq
        let _ := @Fintype.ofFinite _ (Finite.of_surjective φ hφ)
        refine ⟨Finite.of_injective ι hι, (@Nat.card_le_card_of_injective S (Option μ.Quotient)
          inferInstance ι hι).trans ?_⟩
        rw [@Nat.card_eq_fintype_card (Option μ.Quotient) instFintypeOption, Fintype.card_option,
          ← @Nat.card_eq_fintype_card μ.Quotient _]
        exact (Nat.add_le_add_right (Nat.card_le_card_of_surjective φ hφ) 1).trans (Nat.le_succ _)
      · have h2 := finite_and_card_le_two_of_not_two_lt_mk hcard
        exact ⟨h2.1, h2.2.trans (Nat.le_add_left 2 _)⟩
  rw [isLocallyFiniteClass_iff_forall_isFinitelyGenerated_finite
    (isEquationalVariety_iff_closed.mp hV).2.1]
  intro A hAV hfg; obtain ⟨n, hgen⟩ := isFinitelyGenerated_iff_exists_isGeneratedByCardLe.mp hfg
  by_cases hne : Nonempty A
  · obtain ⟨v, hv⟩ := @IsGeneratedByCardLe.exists_tuple_closure_eq_top L A _ n hgen hne
    have _ := finite_freeAlgebra_of_si_bound hV (hSIbound n).choose_spec
    let φ : FreeAlgebra V (ULift.{w} (Fin n)) →[L] A := FreeAlgebra.liftOfMem hAV (v ·.down)
    exact Finite.of_surjective φ fun a ↦ (Substructure.closure_le (S := φ.range).mpr (by
      rintro _ ⟨i, rfl⟩; exact ⟨FreeAlgebra.iot V _ (ULift.up i),
        FreeAlgebra.liftOfMem_iot _ _ _⟩)) (hv ▸ Substructure.mem_top a)
  · exact @Finite.of_fintype A (@Fintype.ofIsEmpty A (not_nonempty_iff.mp hne))

/-- Local finiteness of `varHi`. -/
theorem isLocallyFiniteClass_varHi : IsLocallyFiniteClass varHi.{w} := by
  let _ : Finite (Σ n, hilbertLanguage.Functions n) := Finite.of_surjective
    ![⟨0, .one⟩, ⟨2, .imp⟩] (by rintro ⟨_, _ | _⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩])
  refine isLocallyFiniteClass_of_isFregean_subuniverse hilbertOneTerm isEquationalVariety_varHi
    isFregean_varHi fun ⟨S, sstr⟩ hSV hSI _ op hop {m} f xs hxs ↦ ?_
  obtain ⟨instS, rfl⟩ := exists_hilbertStr sstr (mem_varHi_iff.mp hSV)
  let _ := hilbertStructure S; cases f
  exacts [(oneVal_hi S ▸ ((isOpremum_iff hilbertOneTerm S op).mp hop).1).symm,
    hilbert_ne_op_closed hSI hop (xs 0) (xs 1) (hxs 0) (hxs 1)]

/-- Local finiteness of `varBr`. -/
theorem isLocallyFiniteClass_varBr : IsLocallyFiniteClass varBr.{w} := by
  let _ : Finite (Σ n, brouwerianLanguage.Functions n) := Finite.of_surjective
    ![⟨0, .one⟩, ⟨2, .inf⟩, ⟨2, .imp⟩]
    (by rintro ⟨_, _ | _ | _⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])
  refine isLocallyFiniteClass_of_isFregean_subuniverse brouwerianOneTerm isEquationalVariety_varBr
    isFregean_varBr fun ⟨S, sstr⟩ hSV hSI _ op hop {m} f xs hxs ↦ ?_
  obtain ⟨instS, rfl⟩ := exists_brouwerianStr sstr (mem_varBr_iff.mp hSV)
  let _ := brouwerianStructure S; cases f
  exacts [(oneVal_br S ▸ ((isOpremum_iff brouwerianOneTerm S op).mp hop).1).symm,
    (brouwerian_ne_op_closed hSI hop).1 (xs 0) (xs 1) (hxs 0) (hxs 1),
    (brouwerian_ne_op_closed hSI hop).2 (xs 0) (xs 1) (hxs 0) (hxs 1)]

/-- Local finiteness of `varHo`. -/
theorem isLocallyFiniteClass_varHo : IsLocallyFiniteClass varHo.{w} := by
  let _ : Finite (Σ n, hilbertZeroLanguage.Functions n) := Finite.of_surjective
    ![⟨0, .one⟩, ⟨0, .zero⟩, ⟨2, .imp⟩]
    (by rintro ⟨_, _ | _ | _⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])
  refine isLocallyFiniteClass_of_isFregean_subuniverse hilbertZeroOneTerm
    isEquationalVariety_varHo isFregean_varHo fun ⟨S, sstr⟩ hSV hSI hcard op hop {m} f xs hxs ↦ ?_
  have hH := mem_varHo_iff.mp hSV; obtain ⟨instS, instBot, rfl⟩ := exists_hilbertZeroStr sstr hH
  let _ := @hilbertZeroStructure S instS instBot; let _ := hilbertStructure S
  obtain ⟨h1, h0, hSI', hop'⟩ := zero_op_closed_helper hilbertZeroOneTerm hilbertOneTerm
    (hilbertZeroStructure S) (hilbertStructure S) (oneVal_ho S) (oneVal_hi S)
    (hilbertZeroFilterOrderIsoCongruence S) (fun F x y ↦
      HilbertFilter.congruenceOrderIso_apply F x y) (hilbertFilterOrderIsoCongruence S)
    hilbertFilterOrderIsoCongruence_rel (fun x ↦ hH.zero_imp x) hSI hcard hop
  cases f; exacts [h1, h0, hilbert_ne_op_closed hSI' hop' (xs 0) (xs 1) (hxs 0) (hxs 1)]

/-- Local finiteness of `varBo`. -/
theorem isLocallyFiniteClass_varBo : IsLocallyFiniteClass varBo.{w} := by
  let _ : Finite (Σ n, brouwerianZeroLanguage.Functions n) := Finite.of_surjective
    ![⟨0, .one⟩, ⟨0, .zero⟩, ⟨2, .inf⟩, ⟨2, .imp⟩] (by rintro ⟨_, _ | _ | _ | _⟩ <;>
      [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩])
  refine isLocallyFiniteClass_of_isFregean_subuniverse brouwerianZeroOneTerm
    isEquationalVariety_varBo isFregean_varBo fun ⟨S, sstr⟩ hSV hSI hcard op hop {m} f xs hxs ↦ ?_
  have hB := mem_varBo_iff.mp hSV
  obtain ⟨instS, instBot, rfl⟩ := exists_brouwerianZeroStr sstr hB
  let _ : HilbertAlgebra S := BrouwerianSemilattice.toHilbertAlgebra
  let _ := @brouwerianZeroStructure S instS instBot; let _ := brouwerianStructure S
  obtain ⟨h1, h0, hSI', hop'⟩ := zero_op_closed_helper brouwerianZeroOneTerm brouwerianOneTerm
    (brouwerianZeroStructure S) (brouwerianStructure S) (oneVal_bo S) (oneVal_br S)
    (brouwerianZeroFilterOrderIsoCongruence S)
    (fun F x y ↦ @HilbertFilter.congruenceOrderIso_apply S _ F x y)
    (localBrouwerianFilterOrderIsoCongruence S)
    (fun F x y ↦ @HilbertFilter.congruenceOrderIso_apply S _ F x y)
    (fun x ↦ hB.zero_imp x) hSI hcard hop
  cases f; exacts [h1, h0, (brouwerian_ne_op_closed hSI' hop').1 (xs 0) (xs 1) (hxs 0) (hxs 1),
    (brouwerian_ne_op_closed hSI' hop').2 (xs 0) (xs 1) (hxs 0) (hxs 1)]

end LocalFiniteness

/-! ### 4. Prime Filter Theorem (`thm:PrimeFilter`): Repairs and Counterexamples -/

section PrimeFilterTheorem

private lemma exists_cm_filter_subset_not_mem_aux {L : Language.{0, 0}} (one : L.Term Empty)
    {A : Type w} [L.Structure A] [HilbertAlgebra A] (hone : oneVal one A = (⊤ : A))
    (e : HilbertFilter A ≃o L.Congruence A) (he : ∀ F x y, e F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F)
    (F : HilbertFilter A) {a : A} (ha : a ∉ F) :
    ∃ μ : CmPoset L A, (∀ x ∈ F, μ.1 (oneVal one A) x) ∧ ¬ μ.1 (oneVal one A) a := by
  have hnot : ¬ (e F) (oneVal one A) a := fun h ↦
    ha <| by simpa [hone, HilbertAlgebra.top_himp] using ((he F (oneVal one A) a).mp h).1
  obtain ⟨μ, hμ⟩ := Congruence.exists_maximal_ge_not_rel (c₀ := e F) hnot
  exact ⟨⟨μ, Congruence.isCompletelyMeetIrred_of_maximal_ge_not_rel hμ⟩, fun x hx ↦ hμ.prop.1
    ((he F _ x).mpr ⟨by rw [hone, HilbertAlgebra.top_himp]; exact hx,
      by rw [hone, HilbertAlgebra.himp_top]; exact F.top_mem⟩), hμ.prop.2⟩

/-- Dual multi-element separation repair for `thm:PrimeFilter` in Hilbert algebras. -/
theorem exists_cm_filter_subset_not_mem_hilbert {A : Type w} [HilbertAlgebra A]
    (F : HilbertFilter A) {a : A} (ha : a ∉ F) :
    let _ : hilbertLanguage.Structure A := hilbertStructure A
    ∃ μ : CmPoset hilbertLanguage A,
      (∀ x ∈ F, μ.1 (oneVal hilbertOneTerm A) x) ∧ ¬ μ.1 (oneVal hilbertOneTerm A) a :=
  let _ := hilbertStructure A; exists_cm_filter_subset_not_mem_aux hilbertOneTerm (oneVal_hi A)
    (hilbertFilterOrderIsoCongruence A) hilbertFilterOrderIsoCongruence_rel F ha

/-- Dual multi-element separation repair for `thm:PrimeFilter` in Brouwerian semilattices. -/
theorem exists_cm_filter_subset_not_mem_brouwerian {B : Type w} [BrouwerianSemilattice B]
    (F : @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra) {b : B} (hb : b ∉ F) :
    let _ : brouwerianLanguage.Structure B := brouwerianStructure B
    ∃ μ : CmPoset brouwerianLanguage B,
      (∀ x ∈ F, μ.1 (oneVal brouwerianOneTerm B) x) ∧ ¬ μ.1 (oneVal brouwerianOneTerm B) b :=
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let _ := brouwerianStructure B; exists_cm_filter_subset_not_mem_aux brouwerianOneTerm
    (oneVal_br B) (localBrouwerianFilterOrderIsoCongruence B)
    (fun F x y ↦ @HilbertFilter.congruenceOrderIso_apply B _ F x y) F hb

/-- Singleton separation repair for `thm:PrimeFilter` in Hilbert algebras. -/
theorem exists_cm_mem_filter_not_mem_hilbert {A : Type w} [HilbertAlgebra A]
    {a b : A} (hab : a ⇨ b ≠ ⊤) :
    let _ : hilbertLanguage.Structure A := hilbertStructure A
    ∃ μ : CmPoset hilbertLanguage A,
      μ.1 (oneVal hilbertOneTerm A) a ∧ ¬ μ.1 (oneVal hilbertOneTerm A) b :=
  let ⟨μ, hs, hn⟩ := exists_cm_filter_subset_not_mem_hilbert (HilbertFilter.principal a)
    (by rwa [HilbertFilter.mem_principal])
  ⟨μ, hs a (HilbertFilter.self_mem_principal a), hn⟩

/-- Singleton separation repair for `thm:PrimeFilter` in Brouwerian semilattices. -/
theorem exists_cm_mem_filter_not_mem_brouwerian {B : Type w} [BrouwerianSemilattice B]
    {a b : B} (hab : ¬ a ≤ b) :
    let _ : brouwerianLanguage.Structure B := brouwerianStructure B
    ∃ μ : CmPoset brouwerianLanguage B,
      μ.1 (oneVal brouwerianOneTerm B) a ∧ ¬ μ.1 (oneVal brouwerianOneTerm B) b :=
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  let ⟨μ, hs, hn⟩ := exists_cm_filter_subset_not_mem_brouwerian (HilbertFilter.principal a) (by
    rwa [HilbertFilter.mem_principal, BrouwerianSemilattice.toHilbertAlgebra_himp,
      BrouwerianSemilattice.toHilbertAlgebra_top, BrouwerianSemilattice.himp_eq_top_iff])
  ⟨μ, hs a (HilbertFilter.self_mem_principal a), hn⟩

private lemma exists_ne_top_rel_of_pair_inf_eq_bot {L : Language.{0, 0}} (one : L.Term Empty)
    {A : Type w} [L.Structure A] [HilbertAlgebra A] (hone : oneVal one A = (⊤ : A))
    (hreg : IsOneRegularOn L one A) (e : HilbertFilter A ≃o L.Congruence A)
    (he : ∀ F x y, e F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F) {a b : A} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hinf : HilbertFilter.principal a ⊓ HilbertFilter.principal b = ⊥) (μ : CmPoset L A) :
    ∃ x : A, x ≠ ⊤ ∧ μ.1 (oneVal one A) x := by
  have hc_ne {u : A} (hu : u ≠ ⊤) : e (HilbertFilter.principal u) ≠ ⊥ := fun h ↦ hu <| by
    have hr := (he _ ⊤ u).mpr ⟨by rw [HilbertAlgebra.top_himp]; exact
      HilbertFilter.self_mem_principal u,
      by rw [HilbertAlgebra.himp_top]; exact (HilbertFilter.principal u).top_mem⟩
    exact (Congruence.bot_rel.mp (h ▸ hr)).symm
  have hμ_ne : μ.1 ≠ ⊥ := fun h ↦ by
    rcases μ.2 {e (HilbertFilter.principal a), e (HilbertFilter.principal b)}
      (by rw [sInf_pair, ← map_inf e, hinf, map_bot e, h]) with h1 | h2
    exacts [hc_ne ha (h1.symm.trans h), hc_ne hb (h2.symm.trans h)]
  by_contra hno; push Not at hno
  exact hμ_ne (hreg μ.1 ⊥ fun x ↦ by rw [Congruence.bot_rel]; exact ⟨fun hx ↦ by_contra fun hne ↦
    hno x (fun heq ↦ hne (hone.trans heq.symm)) hx, fun hx ↦ hx ▸ hone ▸ μ.1.refl _⟩)

private lemma threeV_not_hilbertLe_lr : ¬ HilbertAlgebra.hilbertLe ThreeVHilbert.left .right :=
  fun h ↦ ThreeVHilbert.not_exists_common_lower_bound ⟨.left, HilbertAlgebra.hilbertLe_refl _, h⟩
private lemma threeV_not_hilbertLe_rl : ¬ HilbertAlgebra.hilbertLe ThreeVHilbert.right .left :=
  fun h ↦ ThreeVHilbert.not_exists_common_lower_bound ⟨.right, h, HilbertAlgebra.hilbertLe_refl _⟩
private lemma threeV_left_ne_top : (ThreeVHilbert.left : ThreeVHilbert) ≠ ⊤ :=
  fun h ↦ threeV_not_hilbertLe_rl (h ▸ HilbertAlgebra.hilbertLe_top _)
private lemma threeV_right_ne_top : (ThreeVHilbert.right : ThreeVHilbert) ≠ ⊤ :=
  fun h ↦ threeV_not_hilbertLe_lr (h ▸ HilbertAlgebra.hilbertLe_top _)
private lemma threeV_top_eq : (⊤ : ThreeVHilbert) = .top := by
  rcases h : (⊤ : ThreeVHilbert) with _ | _ | _
  exacts [absurd h.symm threeV_left_ne_top, absurd h.symm threeV_right_ne_top, rfl]
private lemma threeV_himp_incomp {a b : ThreeVHilbert} (h1 : ¬ HilbertAlgebra.hilbertLe a b)
    (h2 : ¬ HilbertAlgebra.hilbertLe b a) (hb : b ≠ .top) : a ⇨ b = b := by
  have ha : a ≠ .top := fun ht ↦
    h2 (by rw [ht, ← threeV_top_eq]; exact HilbertAlgebra.hilbertLe_top b)
  have hab : a ≠ b := fun he ↦ h1 (he ▸ HilbertAlgebra.hilbertLe_refl _)
  rcases h : a ⇨ b with _ | _ | _
  · rcases b with _ | _ | _
    · rfl
    · have hal : a = .left := by
        rcases a with _ | _ | _; exacts [rfl, absurd rfl hab, absurd rfl ha]
      exact absurd (hal ▸ h ▸ HilbertAlgebra.hilbertLe_himp_right _ _) h2
    · exact absurd rfl hb
  · rcases b with _ | _ | _
    · have har : a = .right := by
        rcases a with _ | _ | _; exacts [absurd rfl hab, rfl, absurd rfl ha]
      exact absurd (har ▸ h ▸ HilbertAlgebra.hilbertLe_himp_right _ _) h2
    · rfl
    · exact absurd rfl hb
  · exact absurd ((HilbertAlgebra.hilbertLe_iff _ _).mpr (h.trans threeV_top_eq.symm)) h1

/-- Canonical bundled `ThreeVHilbert` structure in `hilbertLanguage`. -/
def threeVHilbertBundled : Bundled.{0} hilbertLanguage.Structure :=
  ⟨ThreeVHilbert, hilbertStructure ThreeVHilbert⟩
/-- `threeVHilbertBundled` belongs to `varHi`. -/
theorem threeVHilbertBundled_mem_varHi : threeVHilbertBundled ∈ varHi.{0} :=
  (@mem_varHi_iff threeVHilbertBundled).mpr
    (instIsHilbertStructureOfHilbertStructure ThreeVHilbert)

/-- On `ThreeVHilbert`, taking `a = ⊤` and `X = {.left, .right}` refutes multi-element
`thm:PrimeFilter`. -/
theorem threeVHilbert_refutes_primeFilter_multi :
    let X : Set ThreeVHilbert := {.left, .right}
    {x : ThreeVHilbert | @congLe hilbertLanguage hilbertOneTerm ThreeVHilbert
      (hilbertStructure _) .top x} ∩ X = ∅ ∧
    ∀ μ : @CmPoset hilbertLanguage ThreeVHilbert (hilbertStructure _), ∃ x ∈ X,
      μ.1 (@oneVal hilbertLanguage hilbertOneTerm ThreeVHilbert (hilbertStructure _)) x := by
  let _ := hilbertStructure ThreeVHilbert
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxX⟩ ↦ ?_, fun μ ↦ ?_⟩
  · change congLe hilbertLanguage hilbertOneTerm .top x at hx
    rw [← threeV_top_eq, congLe_hilbertAlgebra_iff, HilbertAlgebra.top_himp] at hx
    rcases hxX with rfl | rfl <;> [exact threeV_left_ne_top hx; exact threeV_right_ne_top hx]
  · have hlr := threeV_himp_incomp threeV_not_hilbertLe_lr threeV_not_hilbertLe_rl (by decide)
    have hrl := threeV_himp_incomp threeV_not_hilbertLe_rl threeV_not_hilbertLe_lr (by decide)
    have hinf : HilbertFilter.principal ThreeVHilbert.left ⊓ HilbertFilter.principal .right = ⊥ :=
      HilbertFilter.ext fun x ↦ by
        simp only [HilbertFilter.mem_inf, HilbertFilter.mem_principal, HilbertFilter.mem_bot]
        rcases x with _ | _ | _; exacts [⟨fun h ↦ absurd (hrl ▸ h.2) threeV_left_ne_top,
            fun h ↦ absurd h threeV_left_ne_top⟩, ⟨fun h ↦ absurd (hlr ▸ h.1) threeV_right_ne_top,
            fun h ↦ absurd h threeV_right_ne_top⟩, (by rw [← threeV_top_eq]; simp)]
    obtain ⟨x, hx_ne, hx_rel⟩ := exists_ne_top_rel_of_pair_inf_eq_bot hilbertOneTerm
      (oneVal_hi ThreeVHilbert) (isOneRegularOn_hilbertAlgebra ThreeVHilbert)
      (hilbertFilterOrderIsoCongruence ThreeVHilbert) hilbertFilterOrderIsoCongruence_rel
      threeV_left_ne_top threeV_right_ne_top hinf μ
    rcases x with _ | _ | _; exacts [⟨.left, Or.inl rfl, hx_rel⟩, ⟨.right, Or.inr rfl, hx_rel⟩,
      absurd threeV_top_eq.symm hx_ne]

/-- Refutation of the stated multi-element `thm:PrimeFilter` in `varHi`. -/
theorem not_primeFilter_multi_varHi :
    ¬ (∀ (A : Bundled.{0} hilbertLanguage.Structure), A ∈ varHi.{0} → ∀ (a : A) (X : Set A),
        {x : A | congLe hilbertLanguage hilbertOneTerm a x} ∩ X = ∅ →
        ∃ μ : CmPoset hilbertLanguage A,
          μ.1 (oneVal hilbertOneTerm A) a ∧ ∀ x ∈ X, ¬ μ.1 (oneVal hilbertOneTerm A) x) :=
  fun h ↦ let ⟨hdisj, hall⟩ := threeVHilbert_refutes_primeFilter_multi
    let ⟨μ, _, hnot⟩ := h threeVHilbertBundled threeVHilbertBundled_mem_varHi
      (.top : ThreeVHilbert) {.left, .right} hdisj
    let ⟨x, hxX, hxμ⟩ := hall μ; hnot x hxX hxμ

/-- Canonical `BrouwerianSemilattice` structure on `Bool × Bool`. -/
@[expose, instance_reducible]
noncomputable def boolProdBrouwerian : BrouwerianSemilattice (Bool × Bool) :=
  @BrouwerianSemilattice.instProd Bool Bool BrouwerianSemilattice.ofGeneralizedHeytingAlgebra
    BrouwerianSemilattice.ofGeneralizedHeytingAlgebra
/-- Canonical bundled `Bool × Bool` structure in `brouwerianLanguage`. -/
noncomputable def boolProdBrouwerianBundled : Bundled.{0} brouwerianLanguage.Structure :=
  ⟨Bool × Bool, @brouwerianStructure (Bool × Bool) boolProdBrouwerian⟩
/-- `boolProdBrouwerianBundled` belongs to `varBr`. -/
theorem boolProdBrouwerianBundled_mem_varBr : boolProdBrouwerianBundled ∈ varBr.{0} :=
  (@mem_varBr_iff boolProdBrouwerianBundled).mpr
    (@instIsBrouwerianStructureOfBrouwerianStructure (Bool × Bool) boolProdBrouwerian)

/-- On `Bool × Bool`, taking `a = (true, true)` and `X = {(true, false), (false, true)}`
refutes multi-element `thm:PrimeFilter`. -/
theorem boolProd_refutes_primeFilter_multi :
    let X : Set (Bool × Bool) := {(true, false), (false, true)}
    {x : Bool × Bool | @congLe brouwerianLanguage brouwerianOneTerm (Bool × Bool)
      (@brouwerianStructure (Bool × Bool) boolProdBrouwerian) (true, true) x} ∩ X = ∅ ∧
    ∀ μ : @CmPoset brouwerianLanguage (Bool × Bool)
      (@brouwerianStructure (Bool × Bool) boolProdBrouwerian), ∃ x ∈ X, μ.1 (@oneVal
        brouwerianLanguage brouwerianOneTerm (Bool × Bool)
        (@brouwerianStructure (Bool × Bool) boolProdBrouwerian)) x := by
  let _ := boolProdBrouwerian; let _ := BrouwerianSemilattice.toHilbertAlgebra (B := Bool × Bool)
  let _ := brouwerianStructure (Bool × Bool)
  have htop_eq : (⊤ : Bool × Bool) = (true, true) := rfl
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxX⟩ ↦ ?_, fun μ ↦ ?_⟩
  · change congLe brouwerianLanguage brouwerianOneTerm (true, true) x at hx
    rw [congLe_brouwerianSemilattice_iff] at hx
    rcases hxX with rfl | rfl <;> cases le_antisymm le_top hx
  · have hinf : HilbertFilter.principal ((true, false) : Bool × Bool) ⊓
        HilbertFilter.principal (false, true) = ⊥ := HilbertFilter.ext fun ⟨x₁, x₂⟩ ↦ by
      simp only [HilbertFilter.mem_inf, HilbertFilter.mem_principal,
        BrouwerianSemilattice.toHilbertAlgebra_himp, BrouwerianSemilattice.toHilbertAlgebra_top,
        BrouwerianSemilattice.himp_eq_top_iff, HilbertFilter.mem_bot, Prod.le_def]
      cases x₁ <;> cases x₂ <;> decide
    let e := localBrouwerianFilterOrderIsoCongruence (Bool × Bool)
    have he (F) (u v : Bool × Bool) : e F u v ↔ u ⇨ v ∈ F ∧ v ⇨ u ∈ F :=
      @HilbertFilter.congruenceOrderIso_apply (Bool × Bool) _ F u v
    obtain ⟨⟨x₁, x₂⟩, hx_ne, hx_rel⟩ := exists_ne_top_rel_of_pair_inf_eq_bot brouwerianOneTerm
      (oneVal_br (Bool × Bool)) (isFregean_varBr boolProdBrouwerianBundled
        boolProdBrouwerianBundled_mem_varBr).isOneRegularOn e he
      (fun h ↦ by cases h.trans htop_eq) (fun h ↦ by cases h.trans htop_eq) hinf μ
    cases x₁ <;> cases x₂
    · exact ⟨(true, false), Or.inl rfl, oneVal_br (Bool × Bool) ▸
        (filterIso_symm_mem_iff e he μ.1 _).mp <| (e.symm μ.1).mem_of_hilbertLe
          ((BrouwerianSemilattice.toHilbertAlgebra_hilbertLe_iff _ _).mpr
            (⟨Bool.false_le true, le_rfl⟩ : ((false, false) : Bool × Bool) ≤ (true, false)))
          ((filterIso_symm_mem_iff e he μ.1 _).mpr (oneVal_br (Bool × Bool) ▸ hx_rel))⟩
    exacts [⟨(false, true), Or.inr rfl, hx_rel⟩, ⟨(true, false), Or.inl rfl, hx_rel⟩,
      absurd htop_eq.symm hx_ne]

/-- Refutation of the stated multi-element `thm:PrimeFilter` in `varBr`. -/
theorem not_primeFilter_multi_varBr :
    ¬ (∀ (B : Bundled.{0} brouwerianLanguage.Structure), B ∈ varBr.{0} → ∀ (b : B) (X : Set B),
        {x : B | congLe brouwerianLanguage brouwerianOneTerm b x} ∩ X = ∅ →
        ∃ μ : CmPoset brouwerianLanguage B, μ.1 (oneVal brouwerianOneTerm B) b ∧
          ∀ x ∈ X, ¬ μ.1 (oneVal brouwerianOneTerm B) x) :=
  fun h ↦ let ⟨hdisj, hall⟩ := boolProd_refutes_primeFilter_multi
    let ⟨μ, _, hnot⟩ := h boolProdBrouwerianBundled boolProdBrouwerianBundled_mem_varBr
      ((true, true) : Bool × Bool) {(true, false), (false, true)} hdisj
    let ⟨x, hxX, hxμ⟩ := hall μ; hnot x hxX hxμ

end PrimeFilterTheorem

/-! ### 5. Pure Hilbert Algebras, Equational Base `(P)` (`thm:pure-base`), and Non-Surjectivity -/

section PureHilbertAlgebras

/-- Pure Hilbert algebra $\overline{P} = P \uplus \{1\}$ associated to a poset `P`. -/
@[ext] structure PureHilbert (P : Type*) where
  /-- Underlying `Option P` representation (`none` is the top element `1`). -/
  toOption : Option P
  deriving DecidableEq

namespace PureHilbert
/-- Embed `p : P` into `PureHilbert P`. -/
def of {P : Type*} (p : P) : PureHilbert P := ⟨some p⟩
theorem of_def {P : Type*} (p : P) : of p = ⟨some p⟩ := by rfl
instance instInhabited (P : Type*) : Inhabited (PureHilbert P) := ⟨⟨none⟩⟩
instance instTop (P : Type*) : Top (PureHilbert P) := ⟨⟨none⟩⟩
instance instFintype {P : Type*} [Fintype P] : Fintype (PureHilbert P) :=
  Fintype.ofEquiv (Option P) ⟨mk, toOption, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem toOption_of {P : Type*} (p : P) : (of p).toOption = some p := by rfl
@[simp] theorem toOption_top (P : Type*) : (⊤ : PureHilbert P).toOption = none := by rfl
@[simp] theorem of_inj {P : Type*} {p q : P} : of p = of q ↔ p = q :=
  ⟨fun h ↦ Option.some.inj (congrArg toOption h), congrArg of⟩
theorem of_ne_top {P : Type*} (p : P) : of p ≠ ⊤ := fun h ↦ by cases congrArg toOption h
theorem top_ne_of {P : Type*} (p : P) : (⊤ : PureHilbert P) ≠ of p := (of_ne_top p).symm
theorem eq_top_or_exists_of {P : Type*} (x : PureHilbert P) : x = ⊤ ∨ ∃ p : P, x = of p := by
  rcases x with ⟨_ | p⟩; exacts [Or.inl rfl, Or.inr ⟨p, rfl⟩]

/-- Implication on `PureHilbert P`: `x ⇨ y = ⊤` if `x ≤ y` (including `y = ⊤`), else `y`. -/
noncomputable def himpOp {P : Type*} [LE P] (x y : PureHilbert P) : PureHilbert P :=
  match x.toOption, y.toOption with
  | _, none => ⊤ | none, some _ => y
  | some a, some b => by classical exact if a ≤ b then ⊤ else y
noncomputable instance instHImp {P : Type*} [LE P] : HImp (PureHilbert P) := ⟨himpOp⟩
private lemma top_himp_p {P : Type*} [LE P] (y : PureHilbert P) :
    (⊤ : PureHilbert P) ⇨ y = y := by rcases y with ⟨_ | _⟩ <;> rfl
private lemma himp_top_p {P : Type*} [LE P] (x : PureHilbert P) : x ⇨ ⊤ = ⊤ := by
  rcases x with ⟨_ | _⟩ <;> rfl
@[simp] theorem of_himp_of {P : Type*} [LE P] (a b : P) [Decidable (a ≤ b)] :
    of a ⇨ of b = if a ≤ b then (⊤ : PureHilbert P) else of b := by
  classical
  change himpOp (of a) (of b) = _; by_cases h : a ≤ b <;> simp [himpOp, of, h]

/-- Canonical `HilbertAlgebra` structure on `PureHilbert P` for any `[PartialOrder P]`. -/
noncomputable instance instHilbertAlgebra {P : Type*} [PartialOrder P] :
    HilbertAlgebra (PureHilbert P) where
  top_himp y := by exact top_himp_p y
  himp_self x := by
    let _ := Classical.propDecidable
    rcases eq_top_or_exists_of x with rfl | ⟨_, rfl⟩ <;> simp [top_himp_p]
  himp_distrib x y z := by
    let _ := Classical.propDecidable
    rcases eq_top_or_exists_of x with rfl | ⟨a, rfl⟩ <;> rcases eq_top_or_exists_of y with
      rfl | ⟨b, rfl⟩ <;> rcases eq_top_or_exists_of z with rfl | ⟨c, rfl⟩ <;>
      first | (simp [top_himp_p, himp_top_p]; done) |
        (by_cases hac : a ≤ c <;> by_cases hbc : b ≤ c <;> by_cases hab : a ≤ b <;> first
          | (simp [hac, hbc, hab, top_himp_p, himp_top_p]; done)
          | (simp only [of_himp_of, hac, hbc, hab, ↓reduceIte, top_himp_p, himp_top_p]
             exact absurd (hab.trans hbc) hac))
  himp_comm_antisymm x y := by
    let _ := Classical.propDecidable
    rcases eq_top_or_exists_of x with rfl | ⟨a, rfl⟩ <;> rcases eq_top_or_exists_of y with
      rfl | ⟨b, rfl⟩ <;> first | (simp [top_himp_p, himp_top_p]; done) |
        (by_cases hab : a ≤ b <;> by_cases hba : b ≤ a <;> first
          | (simp [hab, hba, top_himp_p, himp_top_p]; done)
          | (simp only [of_himp_of, hab, hba, ↓reduceIte, top_himp_p]
             exact congrArg of (le_antisymm hab hba)))

/-- Every pair in `PureHilbert P` satisfies the pure dichotomy `x ⇨ y = ⊤ ∨ x ⇨ y = y`. -/
theorem himp_eq_top_or_eq_right {P : Type*} [PartialOrder P] (x y : PureHilbert P) :
    x ⇨ y = ⊤ ∨ x ⇨ y = y := by
  let _ := Classical.propDecidable
  rcases eq_top_or_exists_of x with rfl | ⟨a, rfl⟩ <;> rcases eq_top_or_exists_of y with
    rfl | ⟨b, rfl⟩ <;> first
    | (simp [HilbertAlgebra.himp_self, HilbertAlgebra.top_himp, HilbertAlgebra.himp_top]; done)
    | (by_cases h : a ≤ b <;> simp [h])
end PureHilbert

/-- Left-hand side `((x → y) → z) → ((((x → y) → y) → z) → z)` of identity `(P)`. -/
def pureHilbertEqLHS : hilbertLanguage.Term (Fin 3) :=
  let xy := hilbertImpTerm (.var 0) (.var 1)
  hilbertImpTerm (hilbertImpTerm xy (.var 2))
    (hilbertImpTerm (hilbertImpTerm (hilbertImpTerm xy (.var 1)) (.var 2)) (.var 2))
theorem pureHilbertEqLHS_def : pureHilbertEqLHS =
    hilbertImpTerm (hilbertImpTerm (hilbertImpTerm (.var 0) (.var 1)) (.var 2)) (hilbertImpTerm
      (hilbertImpTerm (hilbertImpTerm (hilbertImpTerm (.var 0) (.var 1)) (.var 1)) (.var 2))
      (.var 2)) := by rfl
/-- Finitary equational axiom `(P)` defining the variety generated by pure Hilbert algebras. -/
def pureHilbertEq : hilbertLanguage.FinEquation := ⟨3, pureHilbertEqLHS, hilbertOneTerm⟩
theorem pureHilbertEq_def : pureHilbertEq = ⟨3, pureHilbertEqLHS, hilbertOneTerm⟩ := by rfl
/-- Subvariety of `varHi` cut out by `(P)`. -/
def varPureHi : Set (Bundled.{w} hilbertLanguage.Structure) :=
  varHi.{w} ∩ modelsFinEquations.{0, 0, w} {pureHilbertEq}
theorem varPureHi_def :
    varPureHi.{w} = varHi.{w} ∩ modelsFinEquations.{0, 0, w} {pureHilbertEq} := by rfl
/-- Membership characterization of `varPureHi`. -/
theorem mem_varPureHi_iff {A : Bundled.{w} hilbertLanguage.Structure} :
    A ∈ varPureHi.{w} ↔ A ∈ varHi.{w} ∧ SatisfiesEquation A pureHilbertEqLHS hilbertOneTerm := by
  rw [varPureHi_def, Set.mem_inter_iff, mem_modelsFinEquations_iff]; simp [pureHilbertEq]
/-- `varPureHi` is an equational variety. -/
theorem isEquationalVariety_varPureHi : IsEquationalVariety varPureHi.{w} :=
  SubvarietyClass.isEquationalVariety_inter isEquationalVariety_varHi
    (isEquationalVariety_modelsFinEquations {pureHilbertEq})

/-- Every pure Hilbert algebra `PureHilbert P` satisfies `(P)`. -/
theorem satisfiesEquation_pureHilbert_of_pure (P : Type w) [PartialOrder P] :
    let _ : hilbertLanguage.Structure (PureHilbert P) := hilbertStructure (PureHilbert P)
    SatisfiesEquation (PureHilbert P) pureHilbertEqLHS hilbertOneTerm := by
  let _ := hilbertStructure (PureHilbert P); rw [satisfiesEquation_iff]; intro v
  simp only [pureHilbertEqLHS, realize_hilbertImpTerm, realize_hilbertOneTerm, Term.realize_var]
  rcases PureHilbert.himp_eq_top_or_eq_right (v 0) (v 1) with h | h
  · simp only [h, HilbertAlgebra.top_himp]; exact HilbertAlgebra.himp_self_right _ _
  · simp [h]

/-- Bundled `PureHilbert P` structure in `hilbertLanguage`. -/
noncomputable def pureHilbertBundled (P : Type w) [PartialOrder P] :
    Bundled.{w} hilbertLanguage.Structure := ⟨PureHilbert P, hilbertStructure (PureHilbert P)⟩
theorem pureHilbertBundled_def (P : Type w) [PartialOrder P] :
    pureHilbertBundled P = ⟨PureHilbert P, hilbertStructure (PureHilbert P)⟩ := by rfl
/-- Every `pureHilbertBundled P` belongs to `varPureHi`. -/
theorem pureHilbertBundled_mem_varPureHi (P : Type w) [PartialOrder P] :
    pureHilbertBundled P ∈ varPureHi.{w} := by
  let _ := hilbertStructure (PureHilbert P)
  rw [mem_varPureHi_iff, pureHilbertBundled_def, mem_varHi_iff]
  exact ⟨instIsHilbertStructureOfHilbertStructure _, satisfiesEquation_pureHilbert_of_pure P⟩

/-- Subdirectly irreducible part of **Theorem `thm:pure-base`**: every subdirectly irreducible
`A ∈ varPureHi` is isomorphic to `PureHilbert P` for some poset `P`. -/
theorem thm_pure_base_si {A : Bundled.{w} hilbertLanguage.Structure}
    (hA : A ∈ varPureHi.{w}) (hSI : IsSubdirectlyIrreducible hilbertLanguage A) :
    ∃ (P : Type w) (_ : PartialOrder P),
      Nonempty (A ≃[hilbertLanguage] pureHilbertBundled P) := by
  rcases A with ⟨A, astr⟩; have ⟨hAHi, hAP⟩ := mem_varPureHi_iff.mp hA
  obtain ⟨instA, rfl⟩ := exists_hilbertStr astr (mem_varHi_iff.mp hAHi)
  let _ := hilbertStructure A; obtain ⟨op, hop0⟩ :=
    (isFregeanOn_hilbertAlgebra A).isSubdirectlyIrreducible_iff_exists_isOpremum.mp hSI
  have hle_op (x : A) (hx : x ≠ ⊤) : x ⇨ op = ⊤ :=
    (congLe_hilbertAlgebra_iff x op).mp (hop0.2 (by exact oneVal_hi A ▸ hx))
  have hdich (a b : A) : a ⇨ b = ⊤ ∨ a ⇨ b = b := by_contra fun hno ↦ by
    push Not at hno; have heq := (satisfiesEquation_iff.mp hAP) ![a, b, op]
    simp only [pureHilbertEqLHS, realize_hilbertImpTerm, realize_hilbertOneTerm, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
    rw [hle_op _ hno.1, hle_op _ fun ht ↦ hno.2 (HilbertAlgebra.eq_of_himp_eq_top ht
      (HilbertAlgebra.himp_self_right b a)), HilbertAlgebra.top_himp,
      HilbertAlgebra.top_himp] at heq; exact (oneVal_hi A ▸ hop0.1) heq
  let P : Type w := {x : A // x ≠ ⊤}; let _ := Classical.propDecidable
  let _ : PartialOrder P := @PartialOrder.lift P A (@HilbertAlgebra.toPartialOrder A instA)
    Subtype.val Subtype.val_injective
  let f : A → PureHilbert P := fun x ↦ if hx : x = ⊤ then ⊤ else PureHilbert.of ⟨x, hx⟩
  let g : PureHilbert P → A := fun y ↦ match y.toOption with | none => ⊤ | some p => p.1
  let _ := PureHilbert.instHilbertAlgebra (P := P); let _ := hilbertStructure (PureHilbert P)
  refine ⟨P, inferInstance, ?_⟩; rw [pureHilbertBundled_def]
  refine ⟨⟨⟨f, g, fun x ↦ by by_cases hx : x = ⊤ <;> simp [f, hx, g], fun y ↦ by
    rcases PureHilbert.eq_top_or_exists_of y with rfl | ⟨p, rfl⟩
    exacts [(by simp [g, f]), (by simp [g, f, p.2])]⟩, fun {_} fn xs ↦ ?_,
    fun r _ ↦ isEmptyElim r⟩⟩
  cases fn; · rw [CompatibleHilbert.funMap_one, CompatibleHilbert.funMap_one]; simp [f]
  change f (xs 0 ⇨ xs 1) = f (xs 0) ⇨ f (xs 1)
  by_cases h0 : xs 0 = ⊤ <;> by_cases h1 : xs 1 = ⊤ <;> first
    | (simp [f, h0, h1, HilbertAlgebra.top_himp, HilbertAlgebra.himp_top]; done)
    | simp only [f, h0, h1, ↓reduceDIte, PureHilbert.of_himp_of]
  have hle : (⟨xs 0, h0⟩ : P) ≤ ⟨xs 1, h1⟩ ↔ xs 0 ⇨ xs 1 = ⊤ :=
    @HilbertAlgebra.toPartialOrder_le_iff A instA (xs 0) (xs 1)
  rcases hdich (xs 0) (xs 1) with htop | hself
  · simp [htop, hle.mpr htop]
  · have hne : xs 0 ⇨ xs 1 ≠ ⊤ := fun h ↦ h1 (hself ▸ h)
    simp only [hne, ↓reduceDIte, ite_eq_right_iff.mpr (fun h ↦ absurd (hle.mp h) hne)]
    exact congrArg PureHilbert.of (Subtype.ext hself)

/-- Class of all pure Hilbert algebras in universe `w`. -/
def pureHilbertClass : Set (Bundled.{w} hilbertLanguage.Structure) :=
  {A | ∃ (P : Type w) (_ : PartialOrder P), A = pureHilbertBundled P}
theorem pureHilbertClass_def : pureHilbertClass.{w} =
    {A | ∃ (P : Type w) (_ : PartialOrder P), A = pureHilbertBundled P} := by rfl

/-- **Theorem `thm:pure-base`**: `varPureHi` equals the variety generated by pure Hilbert
algebras. -/
theorem thm_pure_base : varPureHi.{w} = classHSP pureHilbertClass.{w} := by
  refine le_antisymm ?_ ?_
  · intro ⟨A, astr⟩ hA; let _ := astr
    obtain ⟨ι, c, e, hSI, _, _⟩ := exists_subdirect_representation hilbertLanguage A
    refine (classS_classHSP _).symm ▸ mem_classS_of_embedding ((classP_classHSP _).symm ▸
      pi_mem_classP (A := fun i ↦ Bundled.of (c := hilbertLanguage.Structure) (c i).Quotient)
        fun i ↦ ?_) e
    obtain ⟨P, instP, ⟨eP⟩⟩ :=
      thm_pure_base_si (isEquationalVariety_varPureHi.quotient_mem hA (c i)) (hSI i)
    exact (mem_classHSP_congr eP).mpr (subset_classHSP pureHilbertClass.{w} ⟨P, instP, rfl⟩)
  · have hcl := isEquationalVariety_iff_closed.mp isEquationalVariety_varPureHi
    exact classHSP_subset (by rintro A ⟨P, _, rfl⟩; exact pureHilbertBundled_mem_varPureHi P)
      hcl.1 hcl.2.1 hcl.2.2

private def prelinTerm : hilbertLanguage.Term (Fin 3) :=
  hilbertImpTerm (hilbertImpTerm (hilbertImpTerm (.var 0) (.var 1)) (.var 2))
    (hilbertImpTerm (hilbertImpTerm (hilbertImpTerm (.var 1) (.var 0)) (.var 2)) (.var 2))

private lemma si_prelin_of_reduct_varPureHi {W : Set (Bundled.{w} brouwerianLanguage.Structure)}
    (hWsub : W ⊆ varBr.{w}) (hPure : ∀ B ∈ W,
      (⟨B, @brouwerianHilbertReductStr B B.str⟩ : Bundled.{w} hilbertLanguage.Structure) ∈
        varPureHi.{w}) {B : Bundled.{w} brouwerianLanguage.Structure} (hBW : B ∈ W)
    (hBSI : IsSubdirectlyIrreducible brouwerianLanguage B) :
    SatisfiesEquation (⟨B, @brouwerianHilbertReductStr B B.str⟩ :
      Bundled.{w} hilbertLanguage.Structure) prelinTerm hilbertOneTerm := by
  rcases B with ⟨B, bstr⟩
  obtain ⟨instB, rfl⟩ := exists_brouwerianStr bstr (mem_varBr_iff.mp (hWsub hBW))
  let _ := instB; let _ := brouwerianStructure B; obtain ⟨op, hop0⟩ :=
    (isFregean_varBr ⟨B, _⟩ (hWsub hBW)).isSubdirectlyIrreducible_iff_exists_isOpremum.mp hBSI
  have hle_op (x : B) (hx : x ≠ ⊤) : x ⇨ op = ⊤ := (BrouwerianSemilattice.le_iff_himp_eq_top _
    _).mp ((congLe_brouwerianSemilattice_iff x op).mp (hop0.2 (by exact oneVal_br B ▸ hx)))
  have hBP := (mem_varPureHi_iff.mp (hPure ⟨B, brouwerianStructure B⟩ hBW)).2
  let _ := brouwerianHilbertReductStr B
  let _ : @CompatibleHilbert B instB.toTop instB.toHImp (brouwerianHilbertReductStr B) :=
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hlin (a b : B) : a ≤ b ∨ b ≤ a := by_contra fun hno ↦ by
    have h1 : a ⇨ (a ⊓ b) = a ⇨ b := by
      rw [BrouwerianSemilattice.himp_inf_distrib, BrouwerianSemilattice.himp_self, top_inf_eq]
    have h2 := hle_op _ fun ht ↦ hno (Or.inl
      ((BrouwerianSemilattice.himp_eq_top_iff a b).mp (h1 ▸ ht)))
    have h3 := hle_op ((a ⇨ (a ⊓ b)) ⇨ (a ⊓ b)) fun ht ↦ hno (Or.inr <| by
      rw [h1, BrouwerianSemilattice.himp_eq_top_iff] at ht
      exact (BrouwerianSemilattice.le_himp a b).trans (ht.trans inf_le_left))
    have heq := (satisfiesEquation_iff.mp hBP) ![a, a ⊓ b, op]
    simp only [pureHilbertEqLHS, realize_hilbertImpTerm, realize_hilbertOneTerm, Term.realize_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2, h3,
      BrouwerianSemilattice.top_himp] at heq; exact (oneVal_br B ▸ hop0.1) heq
  rw [satisfiesEquation_iff]; intro v
  simp only [prelinTerm, realize_hilbertImpTerm, realize_hilbertOneTerm, Term.realize_var]
  rcases hlin (v 0) (v 1) with h | h <;>
    rw [(BrouwerianSemilattice.le_iff_himp_eq_top _ _).mp h, BrouwerianSemilattice.top_himp]
  exacts [(BrouwerianSemilattice.le_iff_himp_eq_top _ _).mp (BrouwerianSemilattice.le_himp _ _),
    (by rw [BrouwerianSemilattice.himp_self, BrouwerianSemilattice.himp_top])]

/-- Non-surjectivity of the implication-reduct map `W ↦ S(W^→)` from subvarieties of `varBr`
onto subvarieties of `varHi`: `varPureHi` is not of the form `classS (brouwerianToHilbert '' W)`. -/
theorem not_surjective_brouwerianToHilbert_varPureHi :
    ∀ W : Set (Bundled.{w} brouwerianLanguage.Structure),
      IsEquationalVariety W → W ⊆ varBr.{w} →
      varPureHi.{w} ≠ classS (brouwerianToHilbert '' W) := by
  intro W hW hWsub hEq
  let _ : PartialOrder (ULift.{w} ThreeVHilbert) := @PartialOrder.lift (ULift.{w} ThreeVHilbert)
    ThreeVHilbert (@HilbertAlgebra.toPartialOrder ThreeVHilbert _) ULift.down ULift.down_injective
  rcases hEq ▸ pureHilbertBundled_mem_varPureHi (ULift.{w} ThreeVHilbert) with
    ⟨_, ⟨B, hBW, rfl⟩, ⟨e⟩⟩
  obtain ⟨ι, c, eB, hCSI, _, _⟩ := exists_subdirect_representation brouwerianLanguage B
  let eBH : brouwerianToHilbert B ↪[hilbertLanguage]
      ∀ i : ι, brouwerianToHilbert
        (Bundled.of (c := brouwerianLanguage.Structure) (c i).Quotient) :=
    ⟨⟨eB, eB.injective⟩, fun {_} fn xs ↦ by
      cases fn; exacts [eB.map_fun BrouwerianOp.one xs, eB.map_fun BrouwerianOp.imp xs],
      fun r _ ↦ isEmptyElim r⟩
  let _ := hilbertStructure (PureHilbert (ULift.{w} ThreeVHilbert))
  have hpi : SatisfiesEquation
      (∀ i : ι, brouwerianToHilbert
        (Bundled.of (c := brouwerianLanguage.Structure) (c i).Quotient))
      prelinTerm hilbertOneTerm := SatisfiesEquation.pi fun i ↦
    si_prelin_of_reduct_varPureHi hWsub (fun C hC ↦ hEq ▸ subset_classS (brouwerianToHilbert '' W)
      ⟨C, hC, rfl⟩) (hW.quotient_mem hBW (c i)) (hCSI i)
  have hcex := (satisfiesEquation_iff.mp (by
    rw [pureHilbertBundled_def] at e; exact e.satisfiesEquation (eBH.satisfiesEquation hpi)))
    ![PureHilbert.of (ULift.up ThreeVHilbert.left), PureHilbert.of (ULift.up ThreeVHilbert.right),
      PureHilbert.of (ULift.up ThreeVHilbert.top)]
  let _ := Classical.propDecidable
  have hf (x y : ThreeVHilbert) : PureHilbert.of (ULift.up.{w} x) ⇨ PureHilbert.of (ULift.up y) =
      if HilbertAlgebra.hilbertLe x y then ⊤ else PureHilbert.of (ULift.up y) := by
    rw [PureHilbert.of_himp_of]; exact if_congr ((HilbertAlgebra.hilbertLe_iff _ _).trans
      (@HilbertAlgebra.toPartialOrder_le_iff _ _ x y).symm) rfl rfl
  simp only [prelinTerm, realize_hilbertImpTerm, realize_hilbertOneTerm, Term.realize_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hf, threeV_not_hilbertLe_lr,
    threeV_not_hilbertLe_rl, ↓reduceIte, threeV_top_eq ▸ HilbertAlgebra.hilbertLe_top _,
    HilbertAlgebra.top_himp] at hcex
  exact PureHilbert.of_ne_top (ULift.up ThreeVHilbert.top) hcex

end PureHilbertAlgebras

end Papers.arxiv_2607_18852
